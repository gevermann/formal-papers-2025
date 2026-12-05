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
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import Papers.arxiv_2504_06254.HazardPointers

/-!
# SCOT for Harris' Linked List: Operational Semantics and Specifications

Defines the sequential ordered-set specification (via `CslibFrontier`'s `SeqSpec`), the explicit
safe-memory-reclamation heap with node retirement and adversarial address recycling (ABA), and the
fine-grained concurrent operational semantics of Harris' linked list augmented with Safe Concurrent
Optimistic Traversals (SCOT) and 4 hazard pointers (`Hp0`–`Hp3`) from `arXiv:2504.06254` (§2.4,
Fig. 2 `alg:harris`, `main.tex:210-299`; §4.1–4.2, Fig. 4 `alg:scotlist`, `main.tex:324-410`).

## Main definitions

* `Papers.arxiv_2504_06254.SetOp`, `Papers.arxiv_2504_06254.setStep`,
  `Papers.arxiv_2504_06254.setSeqSpec`: sequential set specification (`search`, `insert`,
  `delete`) using `Cslib.Distributed.ConcurrentObjects.SeqSpec.ofMachine`.
* `Papers.arxiv_2504_06254.MarkedPtr`, `Papers.arxiv_2504_06254.ListNode`,
  `Papers.arxiv_2504_06254.SlotStatus`, `Papers.arxiv_2504_06254.HeapSlot`: marked-pointer
  linked-list nodes and SMR heap cells supporting `unallocated`, `live`, `retired` (limbo), and
  `freed` (reclaimed and eligible for ABA recycling) states.
* `Papers.arxiv_2504_06254.ScotPhase`, `Papers.arxiv_2504_06254.ScotState`,
  `Papers.arxiv_2504_06254.ScotLabel`, `Papers.arxiv_2504_06254.scotLTS`: full fine-grained
  concurrent transition system for `Init`, `Search`, `Insert`, `Delete`, and SCOT `Do_Find`
  interleaved with adversarial asynchronous reclamation and address reuse.
* `Papers.arxiv_2504_06254.DerefAddrs`, `Papers.arxiv_2504_06254.ValidSpine`,
  `Papers.arxiv_2504_06254.MarkedPath`, `Papers.arxiv_2504_06254.spineKeys`: heap dereference
  footprint, reachable spine predicate, marked-chain reachability, and abstract key-set abstraction.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Sequential Ordered-Set Specification -/

/-- Operations on a concurrent ordered set over key type `K` (`main.tex:225, 239, 291`). -/
inductive SetOp (K : Type u) where
  /-- Read-only membership test `Search(key)`. -/
  | search (key : K)
  /-- Insert `key` if absent (`Insert(key)`), returning `true` iff newly inserted. -/
  | insert (key : K)
  /-- Remove `key` if present (`Delete(key)`), returning `true` iff removed. -/
  | delete (key : K)
  deriving @[expose] DecidableEq

/-- Deterministic sequential ordered-set transition function on `Finset K`. -/
@[expose]
def setStep {K : Type u} [DecidableEq K] (S : Finset K) : SetOp K → Finset K × Bool
  | .search k => (S, decide (k ∈ S))
  | .insert k => if k ∈ S then (S, false) else (insert k S, true)
  | .delete k => if k ∈ S then (S.erase k, true) else (S, false)

/-- Sequential specification of an ordered set over `K` initialized to `∅` (`Obj = Unit`). -/
@[expose]
def setSeqSpec (P K : Type u) [DecidableEq K] :
    SeqSpec P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool) () :=
  SeqSpec.ofMachine () (∅ : Finset K) setStep

/-! ### Marked Pointers, List Nodes, and SMR Heap Cells -/

/-- Bit-stolen marked pointer pairing an optional heap address with a logical-deletion mark bit
(`main.tex:182, 245, 267, 274`). -/
@[ext]
structure MarkedPtr where
  /-- Target node address (`none` represents `nullptr`). -/
  addr : Option ℕ
  /-- Logical deletion mark bit (`true` iff logically deleted). -/
  marked : Bool
  deriving @[expose] DecidableEq

namespace MarkedPtr

/-- Unmarked null pointer `nullptr`. -/
@[expose]
def null : MarkedPtr := ⟨none, false⟩

/-- Construct an unmarked pointer to `a`. -/
@[expose]
def unmarked (a : Option ℕ) : MarkedPtr := ⟨a, false⟩

/-- Construct a marked pointer to `a` (`getMarked`). -/
@[expose]
def mkMarked (a : Option ℕ) : MarkedPtr := ⟨a, true⟩

end MarkedPtr

/-- Sentinel head node address created by `Init()` (`main.tex:220-224`). -/
@[expose]
def headAddr : ℕ := 0

/-- Linked-list node `node_t` (`main.tex:214-217`), using `key = none` for the permanent sentinel
`Head` (`-∞`) and `key = some k` for real key-carrying nodes. -/
@[ext]
structure ListNode (K : Type u) where
  /-- Key stored in the node (`none` for sentinel `Head`, `some k` for real nodes). -/
  key : Option K
  /-- Next pointer with stolen logical-deletion mark bit. -/
  next : MarkedPtr
  deriving @[expose] DecidableEq

/-- Key ordering on `Option K` treating sentinel `none` as `-∞` strictly below every `some k`. -/
@[expose]
def keyLt {K : Type u} [LinearOrder K] : Option K → Option K → Prop
  | none, some _ => True
  | some k₁, some k₂ => k₁ < k₂
  | _, none => False

/-- Strict key comparison `nodeKey < some k` (`keyLt nodeKey (some k)`). -/
@[expose]
def keyLtVal {K : Type u} [LinearOrder K] (nk : Option K) (k : K) : Bool :=
  match nk with
  | none => true
  | some ck => decide (ck < k)

/-- Safe memory reclamation lifecycle status of a heap cell (`main.tex:154-156`). -/
inductive SlotStatus (K : Type u) where
  /-- Never allocated yet. -/
  | unallocated
  /-- Currently allocated and not yet retired. -/
  | live (node : ListNode K)
  /-- Retired via `smr_retire` and sitting in the limbo list (still readable if HP-protected). -/
  | retired (node : ListNode K)
  /-- Reclaimed and returned to the OS; dereferencing causes use-after-free, and `malloc` may
  recycle this address (ABA). -/
  | freed
  deriving @[expose] DecidableEq

/-- A heap cell pairing its SMR status with a ghost allocation generation counter `ver` (incremented
on every allocation/recycling and never inspected by the algorithm). -/
@[ext]
structure HeapSlot (K : Type u) where
  /-- SMR allocation status of this address. -/
  status : SlotStatus K
  /-- Ghost allocation generation counter (invisible to algorithm code). -/
  ver : ℕ
  deriving @[expose] DecidableEq

/-- Predicate asserting a heap slot is allocated and not reclaimed (`live` or `retired`), so
dereferencing it is memory-safe (no use-after-free). -/
@[expose]
def HeapSlot.IsLiveOrRetired {K : Type u} (slot : HeapSlot K) : Prop :=
  ∃ nd, slot.status = .live nd ∨ slot.status = .retired nd

/-- Predicate asserting a heap slot is currently `live` (allocated and not yet retired). -/
@[expose]
def HeapSlot.IsLive {K : Type u} (slot : HeapSlot K) : Prop :=
  ∃ nd, slot.status = .live nd

/-- Extract the stored `ListNode` when a heap slot is `live` or `retired`. -/
@[expose]
def HeapSlot.node? {K : Type u} (slot : HeapSlot K) : Option (ListNode K) :=
  match slot.status with
  | .live nd => some nd
  | .retired nd => some nd
  | .unallocated => none
  | .freed => none

/-- Read the `next` field of a heap slot (returning `MarkedPtr.null` if unallocated/freed). -/
@[expose]
def HeapSlot.nextOrNull {K : Type u} (slot : HeapSlot K) : MarkedPtr :=
  match slot.node? with
  | some nd => nd.next
  | none => MarkedPtr.null

/-- Read the `key` field of a heap slot (returning `none` if unallocated/freed). -/
@[expose]
def HeapSlot.keyOrNone {K : Type u} (slot : HeapSlot K) : Option K :=
  match slot.node? with
  | some nd => nd.key
  | none => none

/-- Update the `next` pointer of a `live` or `retired` slot in place (preserving status & `ver`). -/
@[expose]
def HeapSlot.setNext {K : Type u} (slot : HeapSlot K) (p : MarkedPtr) : HeapSlot K :=
  match slot.status with
  | .live nd => { slot with status := .live { nd with next := p } }
  | .retired nd => { slot with status := .retired { nd with next := p } }
  | _ => slot

/-- Transition a `live` slot to `retired` (`smr_retire`). -/
@[expose]
def HeapSlot.retire {K : Type u} (slot : HeapSlot K) : HeapSlot K :=
  match slot.status with
  | .live nd => { slot with status := .retired nd }
  | _ => slot

/-- Transition a slot to `freed` (reclamation or `free(new)`). -/
@[expose]
def HeapSlot.free {K : Type u} (slot : HeapSlot K) : HeapSlot K :=
  { slot with status := .freed }

/-- Allocate (or recycle) a heap slot with `nd`, incrementing ghost generation `ver`. -/
@[expose]
def HeapSlot.alloc {K : Type u} (slot : HeapSlot K) (nd : ListNode K) : HeapSlot K :=
  { status := .live nd, ver := slot.ver + 1 }

/-! ### Fine-Grained SCOT Harris' List Control Phases and Global State -/

/-- Caller operation being served by `Do_Find` (`main.tex:225-294`). -/
inductive OpKind (K : Type u) where
  /-- Read-only `Search(key)` (`is_search = true`). -/
  | search (key : K)
  /-- `Insert(key)` owning freshly allocated unlinked node `newNode` (`is_search = false`). -/
  | insert (key : K) (newNode : ℕ)
  /-- `Delete(key)` (`is_search = false`). -/
  | delete (key : K)
  deriving @[expose] DecidableEq

/-- Target key of an `OpKind`. -/
@[expose]
def OpKind.key {K : Type u} : OpKind K → K
  | .search k => k
  | .insert k _ => k
  | .delete k => k

/-- Whether `Do_Find` is invoked in read-only search mode (`is_search`, `main.tex:257, 345`). -/
@[expose]
def OpKind.isSearch {K : Type u} : OpKind K → Bool
  | .search _ => true
  | .insert _ _ => false
  | .delete _ => false

/-- External `SetOp` corresponding to an `OpKind`. -/
@[expose]
def OpKind.toSetOp {K : Type u} : OpKind K → SetOp K
  | .search k => .search k
  | .insert k _ => .insert k
  | .delete k => .delete k

/-- Fine-grained local control phase of a thread executing SCOT Harris' list
(Figure 2 `alg:harris` + Figure 4 `alg:scotlist`, `main.tex:210-299, 341-403`). -/
inductive ScotPhase (K : Type u) where
  /-- Idle: no pending operation. -/
  | idle
  /-- `Insert(k)` entry (`main.tex:226`): ready to `malloc` a fresh or recycled node. -/
  | insertAlloc (k : K)
  /-- Entry/restart label `againscot:` of `Do_Find` (`main.tex:347-349`): protect sentinel `Head`
  in `Hp1`. -/
  | findStart (op : OpKind K)
  /-- Iteration 0 at sentinel `Head`: ready to read `Head->Next` and publish into `Hp0`. -/
  | findAtHead (op : OpKind K)
  /-- Iteration 0 at sentinel `Head`: ready to validate `Head->Next == p` (`hp.protect`) and
  advance to the first real node with `Hp2 := Head`, `Hp3 := p.addr`, `Hp1 := p.addr`. -/
  | findAtHeadVal (op : OpKind K) (p : MarkedPtr)
  /-- Loop body at real node `curr` (`main.tex:354`): read `curr->Next` and publish into `Hp0`. -/
  | findProtectRead (op : OpKind K) (prev prevNext curr : ℕ)
  /-- Loop body at real node `curr` (`main.tex:354-363`): validate `curr->Next == p`; if unmarked,
  check `curr->Key ≥ key` or advance `prev`/`prev_next` with ascending `hp.duplicate`; if marked,
  enter the dangerous zone (`findScotCheck`). -/
  | findProtectVal (op : OpKind K) (prev prevNext curr : ℕ) (p : MarkedPtr)
  /-- SCOT dangerous-zone validation (`main.tex:365-368`): validate `*prev == prev_next`,
  restarting at `findStart` on failure or advancing `curr := p.addr` with `Hp0 → Hp1` on
  success. -/
  | findScotCheck (op : OpKind K) (prev prevNext curr : ℕ) (p : MarkedPtr)
  /-- Post-loop cleanup & dispatch (`main.tex:377-390`): if `!is_search && prev_next ≠ curr`,
  attempt `CAS(prev, prev_next, curr)` and enter `findRetireLoop`; otherwise return from
  `Do_Find`. -/
  | findAfterLoop (op : OpKind K) (prev : ℕ) (prevNext curr : Option ℕ) (nextPtr : MarkedPtr)
  /-- Chain retirement loop (`main.tex:381-385`): read `walk->Next`, call `smr_retire(walk)`, and
  advance until `walk == curr`. -/
  | findRetireLoop (op : OpKind K) (prev : ℕ) (curr : Option ℕ) (nextPtr : MarkedPtr) (walk : ℕ)
  /-- `Insert` L16 (`main.tex:235`): `new->Next` has been set to `curr`; attempt
  `CAS(prev, curr, new)`. -/
  | insertCAS (k : K) (newNode prev : ℕ) (curr : Option ℕ)
  /-- `Delete` L25 (`main.tex:245`): attempt logical deletion `CAS(&curr->Next, next, marked)`. -/
  | deleteMark (k : K) (prev curr : ℕ) (nextPtr : MarkedPtr)
  /-- `Delete` L26 (`main.tex:247-248`): attempt single-node physical unlink `CAS(prev, curr, next)`
  and `smr_retire(curr)` if successful. -/
  | deleteUnlink (prev curr : ℕ) (nextAddr : Option ℕ)
  /-- Operation has finished executing and is ready to emit its response event and return to
  `idle`. -/
  | returning (res : Bool)
  deriving @[expose] DecidableEq

/-- Global configuration of SCOT Harris' linked list with 4 hazard pointers per thread, explicit
SMR heap lifecycle, and external concurrent history. -/
@[ext]
structure ScotState (P K : Type u) where
  /-- Heap mapping addresses `ℕ` to SMR cells. -/
  heap : ℕ → HeapSlot K
  /-- Per-thread 4-slot hazard pointer table (`Hp0`–`Hp3`). -/
  hp : HpTable P 4
  /-- Per-thread fine-grained control phase. -/
  threads : P → ScotPhase K
  /-- Recorded external concurrent invocation/response history (`Obj = Unit`). -/
  history : History P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)

/-- Initial configuration after `Init()` (`main.tex:220-224`): sentinel node `0` is allocated and
live with `key = none` and `next = null`; all other slots are `unallocated`, all hazard pointers
are `none`, and all threads are `idle`. -/
@[expose]
def scotInit (P K : Type u) : ScotState P K where
  heap := fun a =>
    if a = headAddr then { status := .live ⟨none, MarkedPtr.null⟩, ver := 0 }
    else { status := .unallocated, ver := 0 }
  hp := fun _ _ => none
  threads := fun _ => .idle
  history := []

/-- Clear all 4 hazard pointer slots of thread `p`. -/
@[expose]
def clearHp {P : Type u} [DecidableEq P] (hp : HpTable P 4) (p : P) : HpTable P 4 :=
  Function.update hp p (fun _ => none)

/-- Set a single hazard pointer slot `idx` of thread `p` to `val`. -/
@[expose]
def setHp {P : Type u} [DecidableEq P] (hp : HpTable P 4) (p : P) (idx : ScotHpIdx)
    (val : Option ℕ) : HpTable P 4 :=
  Function.update hp p (Function.update (hp p) idx val)

/-- Duplicate slot `src` to slot `dst` for thread `p` (`hp.duplicate(src, dst)`). -/
@[expose]
def dupHp {P : Type u} [DecidableEq P] (hp : HpTable P 4) (p : P) (src dst : ScotHpIdx) :
    HpTable P 4 :=
  setHp hp p dst (hp p src)

/-- Dispatch the post-`Do_Find` continuation (`main.tex:230-235, 242-245, 289-294, 390`) once
`Do_Find` has finished any required chain unlinking/retirement. -/
@[expose]
def finishDoFind {P K : Type u} [DecidableEq P] [DecidableEq K]
    (s : ScotState P K) (p : P) (op : OpKind K) (prev : ℕ) (curr : Option ℕ)
    (nextPtr : MarkedPtr) : ScotState P K :=
  let found : Bool := match curr with
    | some c => decide ((s.heap c).keyOrNone = some op.key)
    | none => false
  match op with
  | .search _ =>
    { s with
      hp := clearHp s.hp p
      threads := Function.update s.threads p (.returning found) }
  | .insert k newNode =>
    if found then
      { s with
        heap := Function.update s.heap newNode (s.heap newNode).free
        hp := clearHp s.hp p
        threads := Function.update s.threads p (.returning false) }
    else
      { s with
        heap := Function.update s.heap newNode
          ((s.heap newNode).setNext (MarkedPtr.unmarked curr))
        threads := Function.update s.threads p (.insertCAS k newNode prev curr) }
  | .delete k =>
    match curr with
    | some c =>
      if found then
        { s with threads := Function.update s.threads p (.deleteMark k prev c nextPtr) }
      else
        { s with
          hp := clearHp s.hp p
          threads := Function.update s.threads p (.returning false) }
    | none =>
      { s with
        hp := clearHp s.hp p
        threads := Function.update s.threads p (.returning false) }

/-- Transition labels of the full adversarial SCOT Harris' list LTS. -/
inductive ScotLabel (P K : Type u) where
  /-- Idle thread `p` invokes `op`. -/
  | invoke (p : P) (op : SetOp K)
  /-- Thread `p` allocates address `addr` (either `unallocated` or recycled `freed`) in
  `Insert(k)`. -/
  | alloc (p : P) (addr : ℕ)
  /-- Thread `p` executes one deterministic local/atomic step (non-allocation). -/
  | step (p : P)
  /-- Adversarial SMR environment reclaims unprotected retired node `addr` (`retired → freed`). -/
  | reclaim (addr : ℕ)
  deriving @[expose] DecidableEq

/-- Deterministic non-allocation step function of thread `p` in SCOT Harris' list, returning
`(nextState, completed)`. -/
@[expose]
def scotStep {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotState P K) (p : P) : ScotState P K × Bool :=
  match s.threads p with
  | .idle | .insertAlloc _ => (s, false)
  | .findStart op =>
    -- L1-L3 (`main.tex:347-349`): protect sentinel `Head` in `Hp1`, clearing other slots.
    let hp' := setHp (clearHp s.hp p) p hp1 (some headAddr)
    ({ s with
        hp := hp'
        threads := Function.update s.threads p (.findAtHead op) }, false)
  | .findAtHead op =>
    -- Iteration 0 L8: read `Head->Next` and publish in `Hp0`.
    let ptr := (s.heap headAddr).nextOrNull
    ({ s with
        hp := setHp s.hp p hp0 ptr.addr
        threads := Function.update s.threads p (.findAtHeadVal op ptr) }, false)
  | .findAtHeadVal op ptr =>
    -- Iteration 0 L8-L18: validate `Head->Next == ptr`; sentinel is never marked and `< key`.
    if (s.heap headAddr).nextOrNull ≠ ptr then
      ({ s with threads := Function.update s.threads p (.findAtHead op) }, false)
    else
      -- Ascending `hp.duplicate`: `Hp1 → Hp2`, `Hp0 → Hp3`, `Hp0 → Hp1`.
      let hp1' := dupHp s.hp p hp1 hp2
      let hp2' := dupHp hp1' p hp0 hp3
      let hp3' := dupHp hp2' p hp0 hp1
      match ptr.addr with
      | none =>
        ({ s with
            hp := hp3'
            threads := Function.update s.threads p
              (.findAfterLoop op headAddr none none ptr) }, false)
      | some nxt =>
        ({ s with
            hp := hp3'
            threads := Function.update s.threads p
              (.findProtectRead op headAddr nxt nxt) }, false)
  | .findProtectRead op prev prevNext curr =>
    -- Loop L8 (`main.tex:354`): read `curr->Next` and publish unmarked address into `Hp0`.
    let ptr := (s.heap curr).nextOrNull
    ({ s with
        hp := setHp s.hp p hp0 ptr.addr
        threads := Function.update s.threads p
          (.findProtectVal op prev prevNext curr ptr) }, false)
  | .findProtectVal op prev prevNext curr ptr =>
    -- Loop L8-L18 (`main.tex:354-368`): validate `curr->Next == ptr`.
    if (s.heap curr).nextOrNull ≠ ptr then
      ({ s with
          threads := Function.update s.threads p (.findProtectRead op prev prevNext curr) }, false)
    else if !ptr.marked then
      -- `!isMarked(next)` branch (`main.tex:355-362`).
      if !keyLtVal (s.heap curr).keyOrNone op.key then
        -- `curr->Key ≥ key`: break out of loop (`main.tex:356-357`).
        ({ s with
            threads := Function.update s.threads p
              (.findAfterLoop op prev (some prevNext) (some curr) ptr) }, false)
      else
        -- Advance safe anchor `prev := curr`, `prev_next := next`, ascending `hp.duplicate`.
        let hp1' := dupHp s.hp p hp1 hp2
        let hp2' := dupHp hp1' p hp0 hp3
        let hp3' := dupHp hp2' p hp0 hp1
        match ptr.addr with
        | none =>
          ({ s with
              hp := hp3'
              threads := Function.update s.threads p
                (.findAfterLoop op curr none none ptr) }, false)
        | some nxt =>
          ({ s with
              hp := hp3'
              threads := Function.update s.threads p
                (.findProtectRead op curr nxt nxt) }, false)
    else
      -- Marked node: enter dangerous zone (`main.tex:363-366`).
      ({ s with
          threads := Function.update s.threads p
            (.findScotCheck op prev prevNext curr ptr) }, false)
  | .findScotCheck op prev prevNext _curr ptr =>
    -- SCOT validation L16 (`main.tex:365-368`): check `*prev == prev_next`.
    if (s.heap prev).nextOrNull ≠ MarkedPtr.unmarked (some prevNext) then
      ({ s with threads := Function.update s.threads p (.findStart op) }, false)
    else
      let hp' := dupHp s.hp p hp0 hp1
      match ptr.addr with
      | none =>
        ({ s with
            hp := hp'
            threads := Function.update s.threads p
              (.findAfterLoop op prev (some prevNext) none ptr) }, false)
      | some nxt =>
        ({ s with
            hp := hp'
            threads := Function.update s.threads p
              (.findProtectRead op prev prevNext nxt) }, false)
  | .findAfterLoop op prev prevNext curr nextPtr =>
    -- L18-L19 (`main.tex:377-380`): unlink deleted chain for `Insert`/`Delete`.
    if !op.isSearch && prevNext ≠ curr then
      match prevNext with
      | none =>
        ({ s with threads := Function.update s.threads p (.findStart op) }, false)
      | some pn =>
        if (s.heap prev).nextOrNull = MarkedPtr.unmarked (some pn) then
          let heap' := Function.update s.heap prev
            ((s.heap prev).setNext (MarkedPtr.unmarked curr))
          ({ s with
              heap := heap'
              threads := Function.update s.threads p
                (.findRetireLoop op prev curr nextPtr pn) }, false)
        else
          ({ s with threads := Function.update s.threads p (.findStart op) }, false)
    else
      (finishDoFind s p op prev curr nextPtr, false)
  | .findRetireLoop op prev curr nextPtr walk =>
    -- L20-L24 (`main.tex:381-385`): read `walk->Next`, retire `walk`, advance until `curr`.
    let nxt := (s.heap walk).nextOrNull.addr
    let sRet := { s with heap := Function.update s.heap walk (s.heap walk).retire }
    if nxt = curr then
      (finishDoFind sRet p op prev curr nextPtr, false)
    else
      match nxt with
      | some w' =>
        ({ sRet with
            threads := Function.update sRet.threads p
              (.findRetireLoop op prev curr nextPtr w') }, false)
      | none =>
        (finishDoFind sRet p op prev curr nextPtr, false)
  | .insertCAS k newNode prev curr =>
    -- `Insert` L16 (`main.tex:235-236`): `CAS(prev, curr, new)`.
    if (s.heap prev).nextOrNull = MarkedPtr.unmarked curr then
      let heap' := Function.update s.heap prev
        ((s.heap prev).setNext (MarkedPtr.unmarked (some newNode)))
      ({ s with
          heap := heap'
          hp := clearHp s.hp p
          threads := Function.update s.threads p (.returning true) }, false)
    else
      ({ s with threads := Function.update s.threads p (.findStart (.insert k newNode)) }, false)
  | .deleteMark k prev curr nextPtr =>
    -- `Delete` L25 (`main.tex:245-246`): `CAS(&curr->Next, next, getMarked(next))`.
    if (s.heap curr).nextOrNull = MarkedPtr.unmarked nextPtr.addr then
      let heap' := Function.update s.heap curr
        ((s.heap curr).setNext (MarkedPtr.mkMarked nextPtr.addr))
      ({ s with
          heap := heap'
          threads := Function.update s.threads p
            (.deleteUnlink prev curr nextPtr.addr) }, false)
    else
      ({ s with threads := Function.update s.threads p (.findStart (.delete k)) }, false)
  | .deleteUnlink prev curr nextAddr =>
    -- `Delete` L26-L27 (`main.tex:247-249`): `CAS(prev, curr, next); smr_retire(curr)`.
    if (s.heap prev).nextOrNull = MarkedPtr.unmarked (some curr) then
      let heap1 := Function.update s.heap prev
        ((s.heap prev).setNext (MarkedPtr.unmarked nextAddr))
      let heap2 := Function.update heap1 curr (heap1 curr).retire
      ({ s with
          heap := heap2
          hp := clearHp s.hp p
          threads := Function.update s.threads p (.returning true) }, false)
    else
      ({ s with
          hp := clearHp s.hp p
          threads := Function.update s.threads p (.returning true) }, false)
  | .returning res =>
    ({ s with
        hp := clearHp s.hp p
        threads := Function.update s.threads p .idle
        history := s.history ++ [.resp p () res] }, true)

/-- Full fine-grained concurrent `Cslib.LTS` for SCOT Harris' linked list with adversarial
asynchronous SMR reclamation (`retired → freed`) and adversarial address recycling
(`unallocated | freed → live`, modeling ABA). -/
@[expose]
def scotLTS (P K : Type u) [DecidableEq P] [LinearOrder K] :
    LTS (ScotState P K) (ScotLabel P K) where
  Tr s lbl s' :=
    match lbl with
    | .invoke p op =>
      s.threads p = .idle ∧
        let nextPh : ScotPhase K := match op with
          | .search k => .findStart (.search k)
          | .insert k => .insertAlloc k
          | .delete k => .findStart (.delete k)
        s' = { s with
          threads := Function.update s.threads p nextPh
          history := s.history ++ [.inv p () op] }
    | .alloc p addr =>
      ∃ k, s.threads p = .insertAlloc k ∧
        ((s.heap addr).status = .unallocated ∨ (s.heap addr).status = .freed) ∧
        s' = { s with
          heap := Function.update s.heap addr ((s.heap addr).alloc ⟨some k, MarkedPtr.null⟩)
          threads := Function.update s.threads p (.findStart (.insert k addr)) }
    | .step p =>
      s.threads p ≠ .idle ∧ (∀ k, s.threads p ≠ .insertAlloc k) ∧
        s' = (scotStep s p).1
    | .reclaim addr =>
      (∃ nd, (s.heap addr).status = .retired nd) ∧
        ¬ IsProtected s.hp addr ∧
        s' = { s with heap := Function.update s.heap addr (s.heap addr).free }

/-! ### Dereference Footprint, Reachable Spine, Marked Chains, and Abstract Set -/

/-- Exact set of heap addresses dereferenced (read, CAS'd, or retired) by thread `p` in its current
control phase `s.threads p`. Memory safety asserts every such address is `live` or `retired`
(never `freed` or `unallocated`). -/
@[expose]
def DerefAddrs {P K : Type u} (s : ScotState P K) (p : P) : Set ℕ :=
  match s.threads p with
  | .idle | .insertAlloc _ | .findStart _ | .returning _ => ∅
  | .findAtHead _ | .findAtHeadVal _ _ => {headAddr}
  | .findProtectRead _ _ _ curr | .findProtectVal _ _ _ curr _ => {curr}
  | .findScotCheck _ prev _ _ _ => {prev}
  | .findAfterLoop _ prev _ curr _ => {prev} ∪ {c | curr = some c}
  | .findRetireLoop _ _ curr _ walk => {walk} ∪ {c | curr = some c}
  | .insertCAS _ newNode prev _ => {prev, newNode}
  | .deleteMark _ prev curr _ => {prev, curr}
  | .deleteUnlink prev curr _ => {prev, curr}

/-- `ValidSpine heap ptr spine` holds when following `.next.addr` from `ptr` visits the exact
sequence of `live` heap addresses `spine` and terminates at `none`. -/
@[expose]
def ValidSpine {K : Type u} (heap : ℕ → HeapSlot K) : Option ℕ → List ℕ → Prop
  | none, [] => True
  | some a, hd :: rest =>
    a = hd ∧ ∃ nd : ListNode K, (heap a).status = .live nd ∧ ValidSpine heap nd.next.addr rest
  | _, _ => False

/-- `SortedSpine heap spine` asserts keys strictly increase along `spine` (with sentinel `none`
strictly below every `some k`). -/
@[expose]
def SortedSpine {K : Type u} [LinearOrder K] (heap : ℕ → HeapSlot K) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => keyLt (heap a).keyOrNone (heap b).keyOrNone ∧ SortedSpine heap (b :: rest)

/-- `MarkedPath heap a tgt` holds when `tgt` is reachable from `a` in `heap` via `0` or more
marked `live` edges (all traversed nodes except possibly `tgt` are `live` and marked). -/
inductive MarkedPath {K : Type u} (heap : ℕ → HeapSlot K) : ℕ → Option ℕ → Prop where
  /-- Zero-step marked path from `a` to `some a`. -/
  | refl (a : ℕ) : MarkedPath heap a (some a)
  /-- Step along a marked `live` edge `a → nd.next.addr` (when `nd.next.marked = true`). -/
  | step_none {a : ℕ} {nd : ListNode K} :
      (heap a).status = .live nd → nd.next = MarkedPtr.mkMarked none →
      MarkedPath heap a none
  /-- Cons a marked `live` edge `a → some b` onto a marked path from `b` to `tgt`. -/
  | step_some {a b : ℕ} {tgt : Option ℕ} {nd : ListNode K} :
      (heap a).status = .live nd → nd.next = MarkedPtr.mkMarked (some b) →
      MarkedPath heap b tgt →
      MarkedPath heap a tgt

/-- Abstract set of keys represented by a spine `spine` in `heap`: keys of all unmarked `live`
non-sentinel nodes in `spine`. -/
@[expose]
def spineKeys {K : Type u} [DecidableEq K] (heap : ℕ → HeapSlot K)
    (spine : List ℕ) : Finset K :=
  (spine.filterMap fun a =>
    match (heap a).status with
    | .live nd => if !nd.next.marked then nd.key else none
    | _ => none).toFinset

/-- Predicate asserting thread `p`'s next step invokes `smr_retire` on address `a`. -/
@[expose]
def WillRetire {P K : Type u} (s : ScotState P K) (p : P) (a : ℕ) : Prop :=
  match s.threads p with
  | .findRetireLoop _ _ _ _ walk => a = walk
  | .deleteUnlink prev curr _ =>
    a = curr ∧ (s.heap prev).nextOrNull = MarkedPtr.unmarked (some curr)
  | _ => False

/-! ### Semantic API Lemmas -/

section SemanticAPI

/-- Sequential `search` leaves the set unchanged and returns membership. -/
@[simp]
theorem setStep_search {K : Type u} [DecidableEq K] (S : Finset K) (k : K) :
    setStep S (.search k) = (S, decide (k ∈ S)) := rfl

/-- Sequential `insert` inserts `k` iff absent. -/
@[simp]
theorem setStep_insert {K : Type u} [DecidableEq K] (S : Finset K) (k : K) :
    setStep S (.insert k) = if k ∈ S then (S, false) else (insert k S, true) := rfl

/-- Sequential `delete` erases `k` iff present. -/
@[simp]
theorem setStep_delete {K : Type u} [DecidableEq K] (S : Finset K) (k : K) :
    setStep S (.delete k) = if k ∈ S then (S.erase k, true) else (S, false) := rfl

/-- Characterization of `(setSeqSpec P K).allowed` via `SeqSpec.ofMachine`. -/
theorem mem_setSeqSpec_allowed {P K : Type u} [DecidableEq K]
    (H : History P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)) :
    H ∈ (setSeqSpec P K).allowed ↔
      H ∈ (SeqSpec.ofMachine () (∅ : Finset K) setStep).allowed := Iff.rfl

@[simp] theorem MarkedPtr.null_addr : MarkedPtr.null.addr = none := rfl
@[simp] theorem MarkedPtr.null_marked : MarkedPtr.null.marked = false := rfl
@[simp] theorem MarkedPtr.unmarked_addr (a : Option ℕ) : (MarkedPtr.unmarked a).addr = a := rfl
@[simp] theorem MarkedPtr.unmarked_marked (a : Option ℕ) :
    (MarkedPtr.unmarked a).marked = false := rfl
@[simp] theorem MarkedPtr.mkMarked_addr (a : Option ℕ) : (MarkedPtr.mkMarked a).addr = a := rfl
@[simp] theorem MarkedPtr.mkMarked_marked (a : Option ℕ) :
    (MarkedPtr.mkMarked a).marked = true := rfl

/-- `MarkedPtr.null` equals `MarkedPtr.unmarked none`. -/
theorem MarkedPtr.null_eq_unmarked : MarkedPtr.null = MarkedPtr.unmarked none := rfl

@[simp]
theorem MarkedPtr.unmarked_inj {a b : Option ℕ} :
    MarkedPtr.unmarked a = MarkedPtr.unmarked b ↔ a = b := by
  constructor
  · intro h; exact congrArg MarkedPtr.addr h
  · rintro rfl; rfl

@[simp]
theorem MarkedPtr.mkMarked_inj {a b : Option ℕ} :
    MarkedPtr.mkMarked a = MarkedPtr.mkMarked b ↔ a = b := by
  constructor
  · intro h; exact congrArg MarkedPtr.addr h
  · rintro rfl; rfl

@[simp]
theorem MarkedPtr.unmarked_ne_mkMarked (a b : Option ℕ) :
    MarkedPtr.unmarked a ≠ MarkedPtr.mkMarked b := by
  intro h
  have hm := congrArg MarkedPtr.marked h
  simp only [MarkedPtr.unmarked_marked, MarkedPtr.mkMarked_marked, Bool.false_eq_true] at hm

@[simp]
theorem MarkedPtr.mkMarked_ne_unmarked (a b : Option ℕ) :
    MarkedPtr.mkMarked a ≠ MarkedPtr.unmarked b :=
  (MarkedPtr.unmarked_ne_mkMarked b a).symm

/-- Value of the sentinel head address `headAddr`. -/
theorem headAddr_eq_zero : headAddr = 0 := rfl

@[simp] theorem keyLt_none_some {K : Type u} [LinearOrder K] (k : K) :
    keyLt (none : Option K) (some k) := trivial

@[simp] theorem keyLt_some_some {K : Type u} [LinearOrder K] (k₁ k₂ : K) :
    keyLt (some k₁) (some k₂) ↔ k₁ < k₂ := Iff.rfl

@[simp] theorem keyLt_none_none {K : Type u} [LinearOrder K] :
    ¬ keyLt (none : Option K) (none : Option K) := not_false

@[simp] theorem keyLt_some_none {K : Type u} [LinearOrder K] (k : K) :
    ¬ keyLt (some k) (none : Option K) := not_false

@[simp] theorem keyLtVal_none {K : Type u} [LinearOrder K] (k : K) :
    keyLtVal (none : Option K) k = true := rfl

@[simp] theorem keyLtVal_some {K : Type u} [LinearOrder K] (ck k : K) :
    keyLtVal (some ck) k = decide (ck < k) := rfl

/-- Characterization of `HeapSlot.IsLive`. -/
theorem HeapSlot.isLive_iff {K : Type u} (slot : HeapSlot K) :
    slot.IsLive ↔ ∃ nd, slot.status = .live nd := Iff.rfl

/-- Characterization of `HeapSlot.IsLiveOrRetired`. -/
theorem HeapSlot.isLiveOrRetired_iff {K : Type u} (slot : HeapSlot K) :
    slot.IsLiveOrRetired ↔ ∃ nd, slot.status = .live nd ∨ slot.status = .retired nd := Iff.rfl

@[simp] theorem HeapSlot.node?_live {K : Type u} (nd : ListNode K) (v : ℕ) :
    (HeapSlot.mk (.live nd) v).node? = some nd := rfl

@[simp] theorem HeapSlot.node?_retired {K : Type u} (nd : ListNode K) (v : ℕ) :
    (HeapSlot.mk (.retired nd) v).node? = some nd := rfl

@[simp] theorem HeapSlot.node?_unallocated {K : Type u} (v : ℕ) :
    (HeapSlot.mk (.unallocated : SlotStatus K) v).node? = none := rfl

@[simp] theorem HeapSlot.node?_freed {K : Type u} (v : ℕ) :
    (HeapSlot.mk (.freed : SlotStatus K) v).node? = none := rfl

theorem HeapSlot.node?_of_live {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .live nd) : slot.node? = some nd := by
  cases slot; cases h; rfl

theorem HeapSlot.node?_of_retired {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .retired nd) : slot.node? = some nd := by
  cases slot; cases h; rfl

theorem HeapSlot.node?_of_unallocated {K : Type u} {slot : HeapSlot K}
    (h : slot.status = .unallocated) : slot.node? = none := by
  cases slot; cases h; rfl

theorem HeapSlot.node?_of_freed {K : Type u} {slot : HeapSlot K}
    (h : slot.status = .freed) : slot.node? = none := by
  cases slot; cases h; rfl

@[simp] theorem HeapSlot.nextOrNull_live {K : Type u} (nd : ListNode K) (v : ℕ) :
    (HeapSlot.mk (.live nd) v).nextOrNull = nd.next := rfl

@[simp] theorem HeapSlot.nextOrNull_retired {K : Type u} (nd : ListNode K) (v : ℕ) :
    (HeapSlot.mk (.retired nd) v).nextOrNull = nd.next := rfl

@[simp] theorem HeapSlot.nextOrNull_unallocated {K : Type u} (v : ℕ) :
    (HeapSlot.mk (.unallocated : SlotStatus K) v).nextOrNull = MarkedPtr.null := rfl

@[simp] theorem HeapSlot.nextOrNull_freed {K : Type u} (v : ℕ) :
    (HeapSlot.mk (.freed : SlotStatus K) v).nextOrNull = MarkedPtr.null := rfl

theorem HeapSlot.nextOrNull_of_live {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .live nd) : slot.nextOrNull = nd.next := by
  cases slot; cases h; rfl

theorem HeapSlot.nextOrNull_of_retired {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .retired nd) : slot.nextOrNull = nd.next := by
  cases slot; cases h; rfl

theorem HeapSlot.nextOrNull_of_unallocated {K : Type u} {slot : HeapSlot K}
    (h : slot.status = .unallocated) : slot.nextOrNull = MarkedPtr.null := by
  cases slot; cases h; rfl

theorem HeapSlot.nextOrNull_of_freed {K : Type u} {slot : HeapSlot K}
    (h : slot.status = .freed) : slot.nextOrNull = MarkedPtr.null := by
  cases slot; cases h; rfl

@[simp] theorem HeapSlot.keyOrNone_live {K : Type u} (nd : ListNode K) (v : ℕ) :
    (HeapSlot.mk (.live nd) v).keyOrNone = nd.key := rfl

@[simp] theorem HeapSlot.keyOrNone_retired {K : Type u} (nd : ListNode K) (v : ℕ) :
    (HeapSlot.mk (.retired nd) v).keyOrNone = nd.key := rfl

@[simp] theorem HeapSlot.keyOrNone_unallocated {K : Type u} (v : ℕ) :
    (HeapSlot.mk (.unallocated : SlotStatus K) v).keyOrNone = none := rfl

@[simp] theorem HeapSlot.keyOrNone_freed {K : Type u} (v : ℕ) :
    (HeapSlot.mk (.freed : SlotStatus K) v).keyOrNone = none := rfl

theorem HeapSlot.keyOrNone_of_live {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .live nd) : slot.keyOrNone = nd.key := by
  cases slot; cases h; rfl

theorem HeapSlot.keyOrNone_of_retired {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .retired nd) : slot.keyOrNone = nd.key := by
  cases slot; cases h; rfl

@[simp] theorem HeapSlot.setNext_live {K : Type u} (nd : ListNode K) (v : ℕ) (p : MarkedPtr) :
    (HeapSlot.mk (.live nd) v).setNext p = ⟨.live { nd with next := p }, v⟩ := rfl

@[simp] theorem HeapSlot.setNext_retired {K : Type u} (nd : ListNode K) (v : ℕ) (p : MarkedPtr) :
    (HeapSlot.mk (.retired nd) v).setNext p = ⟨.retired { nd with next := p }, v⟩ := rfl

@[simp] theorem HeapSlot.setNext_unallocated {K : Type u} (v : ℕ) (p : MarkedPtr) :
    (HeapSlot.mk (.unallocated : SlotStatus K) v).setNext p = ⟨.unallocated, v⟩ := rfl

@[simp] theorem HeapSlot.setNext_freed {K : Type u} (v : ℕ) (p : MarkedPtr) :
    (HeapSlot.mk (.freed : SlotStatus K) v).setNext p = ⟨.freed, v⟩ := rfl

theorem HeapSlot.setNext_status_of_live {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .live nd) (p : MarkedPtr) :
    (slot.setNext p).status = .live { nd with next := p } := by
  cases slot; cases h; rfl

theorem HeapSlot.setNext_status_of_retired {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .retired nd) (p : MarkedPtr) :
    (slot.setNext p).status = .retired { nd with next := p } := by
  cases slot; cases h; rfl

@[simp] theorem HeapSlot.setNext_ver {K : Type u} (slot : HeapSlot K) (p : MarkedPtr) :
    (slot.setNext p).ver = slot.ver := by
  rcases slot with ⟨st, v⟩; cases st <;> rfl

@[simp] theorem HeapSlot.setNext_keyOrNone {K : Type u} (slot : HeapSlot K) (p : MarkedPtr) :
    (slot.setNext p).keyOrNone = slot.keyOrNone := by
  rcases slot with ⟨st, v⟩; cases st <;> rfl

@[simp] theorem HeapSlot.retire_live {K : Type u} (nd : ListNode K) (v : ℕ) :
    (HeapSlot.mk (.live nd) v).retire = ⟨.retired nd, v⟩ := rfl

@[simp] theorem HeapSlot.retire_retired {K : Type u} (nd : ListNode K) (v : ℕ) :
    (HeapSlot.mk (.retired nd) v).retire = ⟨.retired nd, v⟩ := rfl

@[simp] theorem HeapSlot.retire_unallocated {K : Type u} (v : ℕ) :
    (HeapSlot.mk (.unallocated : SlotStatus K) v).retire = ⟨.unallocated, v⟩ := rfl

@[simp] theorem HeapSlot.retire_freed {K : Type u} (v : ℕ) :
    (HeapSlot.mk (.freed : SlotStatus K) v).retire = ⟨.freed, v⟩ := rfl

theorem HeapSlot.retire_status_of_live {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .live nd) : slot.retire.status = .retired nd := by
  cases slot; cases h; rfl

theorem HeapSlot.retire_status_of_retired {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .retired nd) : slot.retire.status = .retired nd := by
  cases slot; cases h; rfl

@[simp] theorem HeapSlot.retire_ver {K : Type u} (slot : HeapSlot K) :
    slot.retire.ver = slot.ver := by
  rcases slot with ⟨st, v⟩; cases st <;> rfl

@[simp] theorem HeapSlot.retire_nextOrNull {K : Type u} (slot : HeapSlot K) :
    slot.retire.nextOrNull = slot.nextOrNull := by
  rcases slot with ⟨st, v⟩; cases st <;> rfl

@[simp] theorem HeapSlot.retire_keyOrNone {K : Type u} (slot : HeapSlot K) :
    slot.retire.keyOrNone = slot.keyOrNone := by
  rcases slot with ⟨st, v⟩; cases st <;> rfl

@[simp] theorem HeapSlot.free_status {K : Type u} (slot : HeapSlot K) :
    slot.free.status = .freed := rfl

@[simp] theorem HeapSlot.free_ver {K : Type u} (slot : HeapSlot K) :
    slot.free.ver = slot.ver := rfl

@[simp] theorem HeapSlot.alloc_status {K : Type u} (slot : HeapSlot K) (nd : ListNode K) :
    (slot.alloc nd).status = .live nd := rfl

@[simp] theorem HeapSlot.alloc_ver {K : Type u} (slot : HeapSlot K) (nd : ListNode K) :
    (slot.alloc nd).ver = slot.ver + 1 := rfl

@[simp] theorem OpKind.key_search {K : Type u} (k : K) : (OpKind.search k).key = k := rfl
@[simp] theorem OpKind.key_insert {K : Type u} (k : K) (n : ℕ) : (OpKind.insert k n).key = k := rfl
@[simp] theorem OpKind.key_delete {K : Type u} (k : K) : (OpKind.delete k).key = k := rfl

@[simp] theorem OpKind.isSearch_search {K : Type u} (k : K) :
    (OpKind.search k).isSearch = true := rfl
@[simp] theorem OpKind.isSearch_insert {K : Type u} (k : K) (n : ℕ) :
    (OpKind.insert k n).isSearch = false := rfl
@[simp] theorem OpKind.isSearch_delete {K : Type u} (k : K) :
    (OpKind.delete k).isSearch = false := rfl

@[simp] theorem OpKind.toSetOp_search {K : Type u} (k : K) :
    (OpKind.search k).toSetOp = .search k := rfl
@[simp] theorem OpKind.toSetOp_insert {K : Type u} (k : K) (n : ℕ) :
    (OpKind.insert k n).toSetOp = .insert k := rfl
@[simp] theorem OpKind.toSetOp_delete {K : Type u} (k : K) :
    (OpKind.delete k).toSetOp = .delete k := rfl

@[simp] theorem scotInit_heap_head (P K : Type u) :
    (scotInit P K).heap headAddr = { status := .live ⟨none, MarkedPtr.null⟩, ver := 0 } := by
  simp [scotInit]

@[simp] theorem scotInit_heap_ne (P K : Type u) {a : ℕ} (h : a ≠ headAddr) :
    (scotInit P K).heap a = { status := .unallocated, ver := 0 } := by
  simp [scotInit, h]

@[simp] theorem scotInit_hp (P K : Type u) (p : P) (i : Fin 4) :
    (scotInit P K).hp p i = none := rfl

@[simp] theorem scotInit_threads (P K : Type u) (p : P) :
    (scotInit P K).threads p = .idle := rfl

@[simp] theorem scotInit_history (P K : Type u) :
    (scotInit P K).history = [] := rfl

@[simp] theorem clearHp_self {P : Type u} [DecidableEq P] (hp : HpTable P 4) (p : P)
    (i : ScotHpIdx) : clearHp hp p p i = none := by
  simp [clearHp]

@[simp] theorem clearHp_ne {P : Type u} [DecidableEq P] (hp : HpTable P 4) {p q : P}
    (h : q ≠ p) (i : ScotHpIdx) : clearHp hp p q i = hp q i := by
  simp [clearHp, Function.update_of_ne h]

@[simp] theorem setHp_self_same {P : Type u} [DecidableEq P] (hp : HpTable P 4) (p : P)
    (idx : ScotHpIdx) (v : Option ℕ) : setHp hp p idx v p idx = v := by
  simp [setHp]

@[simp] theorem setHp_self_ne {P : Type u} [DecidableEq P] (hp : HpTable P 4) (p : P)
    {idx j : ScotHpIdx} (h : j ≠ idx) (v : Option ℕ) : setHp hp p idx v p j = hp p j := by
  simp [setHp, Function.update_of_ne h]

@[simp] theorem setHp_ne {P : Type u} [DecidableEq P] (hp : HpTable P 4) {p q : P}
    (h : q ≠ p) (idx : ScotHpIdx) (v : Option ℕ) (j : ScotHpIdx) :
    setHp hp p idx v q j = hp q j := by
  simp [setHp, Function.update_of_ne h]

@[simp] theorem dupHp_self_same {P : Type u} [DecidableEq P] (hp : HpTable P 4) (p : P)
    (src dst : ScotHpIdx) : dupHp hp p src dst p dst = hp p src := by
  simp [dupHp]

@[simp] theorem dupHp_self_ne {P : Type u} [DecidableEq P] (hp : HpTable P 4) (p : P)
    (src : ScotHpIdx) {dst j : ScotHpIdx} (h : j ≠ dst) :
    dupHp hp p src dst p j = hp p j := by
  simp [dupHp, h]

@[simp] theorem dupHp_ne {P : Type u} [DecidableEq P] (hp : HpTable P 4) {p q : P}
    (h : q ≠ p) (src dst j : ScotHpIdx) : dupHp hp p src dst q j = hp q j := by
  simp [dupHp, h]

theorem finishDoFind_search {P K : Type u} [DecidableEq P] [DecidableEq K]
    (s : ScotState P K) (p : P) (k : K) (prev : ℕ) (curr : Option ℕ) (nextPtr : MarkedPtr) :
    finishDoFind s p (.search k) prev curr nextPtr =
      { s with
        hp := clearHp s.hp p
        threads := Function.update s.threads p (.returning
          (match curr with | some c => decide ((s.heap c).keyOrNone = some k) | none => false)) } :=
  rfl

theorem finishDoFind_insert {P K : Type u} [DecidableEq P] [DecidableEq K]
    (s : ScotState P K) (p : P) (k : K) (newNode prev : ℕ) (curr : Option ℕ)
    (nextPtr : MarkedPtr) :
    finishDoFind s p (.insert k newNode) prev curr nextPtr =
      if (match curr with | some c => decide ((s.heap c).keyOrNone = some k) | none => false) then
        { s with
          heap := Function.update s.heap newNode (s.heap newNode).free
          hp := clearHp s.hp p
          threads := Function.update s.threads p (.returning false) }
      else
        { s with
          heap := Function.update s.heap newNode
            ((s.heap newNode).setNext (MarkedPtr.unmarked curr))
          threads := Function.update s.threads p (.insertCAS k newNode prev curr) } :=
  rfl

theorem finishDoFind_delete_some {P K : Type u} [DecidableEq P] [DecidableEq K]
    (s : ScotState P K) (p : P) (k : K) (prev c : ℕ) (nextPtr : MarkedPtr) :
    finishDoFind s p (.delete k) prev (some c) nextPtr =
      if decide ((s.heap c).keyOrNone = some k) then
        { s with threads := Function.update s.threads p (.deleteMark k prev c nextPtr) }
      else
        { s with
          hp := clearHp s.hp p
          threads := Function.update s.threads p (.returning false) } :=
  rfl

theorem finishDoFind_delete_none {P K : Type u} [DecidableEq P] [DecidableEq K]
    (s : ScotState P K) (p : P) (k : K) (prev : ℕ) (nextPtr : MarkedPtr) :
    finishDoFind s p (.delete k) prev none nextPtr =
      { s with
        hp := clearHp s.hp p
        threads := Function.update s.threads p (.returning false) } :=
  rfl

theorem scotStep_of_idle {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} (h : s.threads p = .idle) :
    scotStep s p = (s, false) := by
  simp [scotStep, h]

theorem scotStep_of_insertAlloc {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {k : K} (h : s.threads p = .insertAlloc k) :
    scotStep s p = (s, false) := by
  simp [scotStep, h]

theorem scotStep_of_findStart {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {op : OpKind K} (h : s.threads p = .findStart op) :
    scotStep s p =
      ({ s with
          hp := setHp (clearHp s.hp p) p hp1 (some headAddr)
          threads := Function.update s.threads p (.findAtHead op) }, false) := by
  simp [scotStep, h]

theorem scotStep_of_findAtHead {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {op : OpKind K} (h : s.threads p = .findAtHead op) :
    scotStep s p =
      ({ s with
          hp := setHp s.hp p hp0 (s.heap headAddr).nextOrNull.addr
          threads := Function.update s.threads p
            (.findAtHeadVal op (s.heap headAddr).nextOrNull) }, false) := by
  simp [scotStep, h]

theorem scotStep_of_findAtHeadVal {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {op : OpKind K} {ptr : MarkedPtr}
    (h : s.threads p = .findAtHeadVal op ptr) :
    scotStep s p =
      if (s.heap headAddr).nextOrNull ≠ ptr then
        ({ s with threads := Function.update s.threads p (.findAtHead op) }, false)
      else
        let hp3' := dupHp (dupHp (dupHp s.hp p hp1 hp2) p hp0 hp3) p hp0 hp1
        match ptr.addr with
        | none =>
          ({ s with
              hp := hp3'
              threads := Function.update s.threads p
                (.findAfterLoop op headAddr none none ptr) }, false)
        | some nxt =>
          ({ s with
              hp := hp3'
              threads := Function.update s.threads p
                (.findProtectRead op headAddr nxt nxt) }, false) := by
  simp [scotStep, h]

theorem scotStep_of_findProtectRead {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {op : OpKind K} {prev prevNext curr : ℕ}
    (h : s.threads p = .findProtectRead op prev prevNext curr) :
    scotStep s p =
      ({ s with
          hp := setHp s.hp p hp0 (s.heap curr).nextOrNull.addr
          threads := Function.update s.threads p
            (.findProtectVal op prev prevNext curr (s.heap curr).nextOrNull) }, false) := by
  simp [scotStep, h]

theorem scotStep_of_findProtectVal {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {op : OpKind K} {prev prevNext curr : ℕ} {ptr : MarkedPtr}
    (h : s.threads p = .findProtectVal op prev prevNext curr ptr) :
    scotStep s p =
      if (s.heap curr).nextOrNull ≠ ptr then
        ({ s with
            threads := Function.update s.threads p (.findProtectRead op prev prevNext curr) },
          false)
      else if !ptr.marked then
        if !keyLtVal (s.heap curr).keyOrNone op.key then
          ({ s with
              threads := Function.update s.threads p
                (.findAfterLoop op prev (some prevNext) (some curr) ptr) }, false)
        else
          let hp3' := dupHp (dupHp (dupHp s.hp p hp1 hp2) p hp0 hp3) p hp0 hp1
          match ptr.addr with
          | none =>
            ({ s with
                hp := hp3'
                threads := Function.update s.threads p
                  (.findAfterLoop op curr none none ptr) }, false)
          | some nxt =>
            ({ s with
                hp := hp3'
                threads := Function.update s.threads p
                  (.findProtectRead op curr nxt nxt) }, false)
      else
        ({ s with
            threads := Function.update s.threads p
              (.findScotCheck op prev prevNext curr ptr) }, false) := by
  simp [scotStep, h]

theorem scotStep_of_findScotCheck {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {op : OpKind K} {prev prevNext curr : ℕ} {ptr : MarkedPtr}
    (h : s.threads p = .findScotCheck op prev prevNext curr ptr) :
    scotStep s p =
      if (s.heap prev).nextOrNull ≠ MarkedPtr.unmarked (some prevNext) then
        ({ s with threads := Function.update s.threads p (.findStart op) }, false)
      else
        let hp' := dupHp s.hp p hp0 hp1
        match ptr.addr with
        | none =>
          ({ s with
              hp := hp'
              threads := Function.update s.threads p
                (.findAfterLoop op prev (some prevNext) none ptr) }, false)
        | some nxt =>
          ({ s with
              hp := hp'
              threads := Function.update s.threads p
                (.findProtectRead op prev prevNext nxt) }, false) := by
  simp [scotStep, h]

theorem scotStep_of_findAfterLoop {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {op : OpKind K} {prev : ℕ} {prevNext curr : Option ℕ}
    {nextPtr : MarkedPtr} (h : s.threads p = .findAfterLoop op prev prevNext curr nextPtr) :
    scotStep s p =
      if !op.isSearch && prevNext ≠ curr then
        match (generalizing := false) prevNext with
        | none =>
          ({ s with threads := Function.update s.threads p (.findStart op) }, false)
        | some pn =>
          if (s.heap prev).nextOrNull = MarkedPtr.unmarked (some pn) then
            ({ s with
                heap := Function.update s.heap prev
                  ((s.heap prev).setNext (MarkedPtr.unmarked curr))
                threads := Function.update s.threads p
                  (.findRetireLoop op prev curr nextPtr pn) }, false)
          else
            ({ s with threads := Function.update s.threads p (.findStart op) }, false)
      else
        (finishDoFind s p op prev curr nextPtr, false) := by
  simp [scotStep, h]

theorem scotStep_of_findRetireLoop {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {op : OpKind K} {prev : ℕ} {curr : Option ℕ}
    {nextPtr : MarkedPtr} {walk : ℕ}
    (h : s.threads p = .findRetireLoop op prev curr nextPtr walk) :
    scotStep s p =
      let nxt := (s.heap walk).nextOrNull.addr
      let sRet := { s with heap := Function.update s.heap walk (s.heap walk).retire }
      if nxt = curr then
        (finishDoFind sRet p op prev curr nextPtr, false)
      else
        match nxt with
        | some w' =>
          ({ sRet with
              threads := Function.update sRet.threads p
                (.findRetireLoop op prev curr nextPtr w') }, false)
        | none =>
          (finishDoFind sRet p op prev curr nextPtr, false) := by
  simp [scotStep, h]

theorem scotStep_of_insertCAS {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {k : K} {newNode prev : ℕ} {curr : Option ℕ}
    (h : s.threads p = .insertCAS k newNode prev curr) :
    scotStep s p =
      if (s.heap prev).nextOrNull = MarkedPtr.unmarked curr then
        ({ s with
            heap := Function.update s.heap prev
              ((s.heap prev).setNext (MarkedPtr.unmarked (some newNode)))
            hp := clearHp s.hp p
            threads := Function.update s.threads p (.returning true) }, false)
      else
        ({ s with threads := Function.update s.threads p (.findStart (.insert k newNode)) },
          false) := by
  simp [scotStep, h]

theorem scotStep_of_deleteMark {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {k : K} {prev curr : ℕ} {nextPtr : MarkedPtr}
    (h : s.threads p = .deleteMark k prev curr nextPtr) :
    scotStep s p =
      if (s.heap curr).nextOrNull = MarkedPtr.unmarked nextPtr.addr then
        ({ s with
            heap := Function.update s.heap curr
              ((s.heap curr).setNext (MarkedPtr.mkMarked nextPtr.addr))
            threads := Function.update s.threads p
              (.deleteUnlink prev curr nextPtr.addr) }, false)
      else
        ({ s with threads := Function.update s.threads p (.findStart (.delete k)) }, false) := by
  simp [scotStep, h]

theorem scotStep_of_deleteUnlink {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {prev curr : ℕ} {nextAddr : Option ℕ}
    (h : s.threads p = .deleteUnlink prev curr nextAddr) :
    scotStep s p =
      if (s.heap prev).nextOrNull = MarkedPtr.unmarked (some curr) then
        let heap1 := Function.update s.heap prev
          ((s.heap prev).setNext (MarkedPtr.unmarked nextAddr))
        ({ s with
            heap := Function.update heap1 curr (heap1 curr).retire
            hp := clearHp s.hp p
            threads := Function.update s.threads p (.returning true) }, false)
      else
        ({ s with
            hp := clearHp s.hp p
            threads := Function.update s.threads p (.returning true) }, false) := by
  simp [scotStep, h]

theorem scotStep_of_returning {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {res : Bool} (h : s.threads p = .returning res) :
    scotStep s p =
      ({ s with
          hp := clearHp s.hp p
          threads := Function.update s.threads p .idle
          history := s.history ++ [.resp p () res] }, true) := by
  simp [scotStep, h]

theorem DerefAddrs_of_idle {P K : Type u} {s : ScotState P K} {p : P}
    (h : s.threads p = .idle) : DerefAddrs s p = ∅ := by simp [DerefAddrs, h]

theorem DerefAddrs_of_insertAlloc {P K : Type u} {s : ScotState P K} {p : P} {k : K}
    (h : s.threads p = .insertAlloc k) : DerefAddrs s p = ∅ := by simp [DerefAddrs, h]

theorem DerefAddrs_of_findStart {P K : Type u} {s : ScotState P K} {p : P} {op : OpKind K}
    (h : s.threads p = .findStart op) : DerefAddrs s p = ∅ := by simp [DerefAddrs, h]

theorem DerefAddrs_of_returning {P K : Type u} {s : ScotState P K} {p : P} {res : Bool}
    (h : s.threads p = .returning res) : DerefAddrs s p = ∅ := by simp [DerefAddrs, h]

theorem DerefAddrs_of_findAtHead {P K : Type u} {s : ScotState P K} {p : P} {op : OpKind K}
    (h : s.threads p = .findAtHead op) : DerefAddrs s p = {headAddr} := by simp [DerefAddrs, h]

theorem DerefAddrs_of_findAtHeadVal {P K : Type u} {s : ScotState P K} {p : P} {op : OpKind K}
    {ptr : MarkedPtr} (h : s.threads p = .findAtHeadVal op ptr) :
    DerefAddrs s p = {headAddr} := by simp [DerefAddrs, h]

theorem DerefAddrs_of_findProtectRead {P K : Type u} {s : ScotState P K} {p : P} {op : OpKind K}
    {prev prevNext curr : ℕ} (h : s.threads p = .findProtectRead op prev prevNext curr) :
    DerefAddrs s p = {curr} := by simp [DerefAddrs, h]

theorem DerefAddrs_of_findProtectVal {P K : Type u} {s : ScotState P K} {p : P} {op : OpKind K}
    {prev prevNext curr : ℕ} {ptr : MarkedPtr}
    (h : s.threads p = .findProtectVal op prev prevNext curr ptr) :
    DerefAddrs s p = {curr} := by simp [DerefAddrs, h]

theorem DerefAddrs_of_findScotCheck {P K : Type u} {s : ScotState P K} {p : P} {op : OpKind K}
    {prev prevNext curr : ℕ} {ptr : MarkedPtr}
    (h : s.threads p = .findScotCheck op prev prevNext curr ptr) :
    DerefAddrs s p = {prev} := by simp [DerefAddrs, h]

theorem DerefAddrs_of_findAfterLoop {P K : Type u} {s : ScotState P K} {p : P} {op : OpKind K}
    {prev : ℕ} {prevNext curr : Option ℕ} {nextPtr : MarkedPtr}
    (h : s.threads p = .findAfterLoop op prev prevNext curr nextPtr) :
    DerefAddrs s p = {prev} ∪ {c | curr = some c} := by simp [DerefAddrs, h]

theorem DerefAddrs_of_findRetireLoop {P K : Type u} {s : ScotState P K} {p : P} {op : OpKind K}
    {prev : ℕ} {curr : Option ℕ} {nextPtr : MarkedPtr} {walk : ℕ}
    (h : s.threads p = .findRetireLoop op prev curr nextPtr walk) :
    DerefAddrs s p = {walk} ∪ {c | curr = some c} := by simp [DerefAddrs, h]

theorem DerefAddrs_of_insertCAS {P K : Type u} {s : ScotState P K} {p : P} {k : K}
    {newNode prev : ℕ} {curr : Option ℕ} (h : s.threads p = .insertCAS k newNode prev curr) :
    DerefAddrs s p = {prev, newNode} := by simp [DerefAddrs, h]

theorem DerefAddrs_of_deleteMark {P K : Type u} {s : ScotState P K} {p : P} {k : K}
    {prev curr : ℕ} {nextPtr : MarkedPtr} (h : s.threads p = .deleteMark k prev curr nextPtr) :
    DerefAddrs s p = {prev, curr} := by simp [DerefAddrs, h]

theorem DerefAddrs_of_deleteUnlink {P K : Type u} {s : ScotState P K} {p : P}
    {prev curr : ℕ} {nextAddr : Option ℕ} (h : s.threads p = .deleteUnlink prev curr nextAddr) :
    DerefAddrs s p = {prev, curr} := by simp [DerefAddrs, h]

theorem WillRetire_of_findRetireLoop {P K : Type u} {s : ScotState P K} {p : P} {op : OpKind K}
    {prev : ℕ} {curr : Option ℕ} {nextPtr : MarkedPtr} {walk a : ℕ}
    (h : s.threads p = .findRetireLoop op prev curr nextPtr walk) :
    WillRetire s p a ↔ a = walk := by simp [WillRetire, h]

theorem WillRetire_of_deleteUnlink {P K : Type u} {s : ScotState P K} {p : P}
    {prev curr : ℕ} {nextAddr : Option ℕ} {a : ℕ}
    (h : s.threads p = .deleteUnlink prev curr nextAddr) :
    WillRetire s p a ↔ a = curr ∧ (s.heap prev).nextOrNull = MarkedPtr.unmarked (some curr) := by
  simp [WillRetire, h]

theorem WillRetire_of_ne {P K : Type u} {s : ScotState P K} {p : P} {a : ℕ}
    (h1 : ∀ op prev curr nextPtr walk, s.threads p ≠ .findRetireLoop op prev curr nextPtr walk)
    (h2 : ∀ prev curr nextAddr, s.threads p ≠ .deleteUnlink prev curr nextAddr) :
    ¬ WillRetire s p a := by
  unfold WillRetire
  cases hph : s.threads p with
  | findRetireLoop op prev curr nextPtr walk => exact absurd hph (h1 op prev curr nextPtr walk)
  | deleteUnlink prev curr nextAddr => exact absurd hph (h2 prev curr nextAddr)
  | _ => exact not_false

/-- Membership characterization of `spineKeys`. -/
theorem mem_spineKeys_iff {K : Type u} [DecidableEq K] (heap : ℕ → HeapSlot K)
    (spine : List ℕ) (k : K) :
    k ∈ spineKeys heap spine ↔
      ∃ a ∈ spine, ∃ nd, (heap a).status = .live nd ∧ nd.next.marked = false ∧
        nd.key = some k := by
  simp only [spineKeys, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hfm⟩
    cases hst : (heap a).status with
    | live nd =>
      rw [hst] at hfm
      by_cases hm : nd.next.marked = true
      · simp [hm] at hfm
      · simp only [Bool.not_eq_true] at hm
        simp only [hm, Bool.not_false, ↓reduceIte] at hfm
        exact ⟨a, ha, nd, hst, hm, hfm⟩
    | _ => rw [hst] at hfm; simp at hfm
  · rintro ⟨a, ha, nd, hst, hm, hk⟩
    exact ⟨a, ha, by simp [hst, hm, hk]⟩

end SemanticAPI

end Papers.arxiv_2504_06254
