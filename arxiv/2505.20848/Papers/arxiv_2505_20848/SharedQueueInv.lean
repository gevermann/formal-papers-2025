module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Caires, "Thread and Memory-Safe
   Programming with CLASS", arXiv:2505.20848, https://arxiv.org/abs/2505.20848, DOI:
   https://doi.org/10.4204/EPTCS.420.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20848.MutableListAndWallet
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Mutable Shared Concurrent Queue: Section 1.10

This module formalizes the concurrent shared mutable queue (`EnqI`, `DeqI`, `Aint`, `Opt(A)`,
`Ptr`, `None`, `Some`, `free`, `deq`, `enq`, `lqueue`, `deqop`, `enqop`) of `arXiv:2505.20848`
§1.10 (`main.tex:1115–1294`), modeled as a fine-grained concurrent `Cslib.LTS` (`queueLTS`)
capturing:

- Separate mutable pointer cells `hd` and `tl` (`Ptr`) with explicit mutexes (`take`/`put`);
- Mutable sentinel-terminated `Node(lint)` heap (`LListHeap ℤ`) with per-cell locks and dynamic
  reference counts;
- Asynchronous `share nn` writer threads (`take sn; put sn(cons(v, nn)); drop sn; discard lp`)
  interleaving arbitrarily with `enq`, `deq`, and `free(hp)`;
- Recursive affine cell disposal when `refCount` reaches `0` after `drop`.

Note on source discrepancies documented in `README.md` (`## Formalization Notes`):
1. `main.tex:1118` describes `lqueue` as a "LIFO queue", whereas `enq` appends at the tail
   sentinel `tl` and `deq` pops from the head `hd` (FIFO). We prove both general FIFO
   linearizability (`queue_fifo_linearizable`) and the explicit counterexample `lqueue_not_lifo`.
2. `main.tex:1129, 1137` declare `#Drop : wait` in `EnqI`/`DeqI`, while `deqop`/`enqop`
   (`main.tex:1271, 1285`) match `#End : wait`; both denote disposal (`enqDrop`/`deqDrop`).

## Main definitions

- `Papers.arxiv_2505_20848.DeqPhase`, `EnqPhase`, `WriterTask`, `QueueState`, `QueueAction`,
  `lqueueInit`, `QueueStep`, `queueLTS`: Fine-grained concurrent LTS for `lqueue`.
- `Papers.arxiv_2505_20848.liveRefs`, `QueueInv`: Exact per-cell reference-count accounting,
  lock-hierarchy invariant, and FIFO heap invariant.

## Main results

- `Papers.arxiv_2505_20848.enqITy_unfold`, `deqITy_unfold`: Co-inductive interface unfoldings.
- `Papers.arxiv_2505_20848.lqueueInit_inv`: `lqueueInit` satisfies `QueueInv`.
- `Papers.arxiv_2505_20848.queue_inv_tr`, `queue_inv_mtr`: Single-step and multi-step invariance
  of `QueueInv` across all 14 fine-grained concurrent transitions of `queueLTS`.
-/

public section

namespace Papers.arxiv_2505_20848

open Cslib

/-! ### Co-inductive Queue Interface Unfoldings (`main.tex:1126–1138`) -/

/-- One-step co-inductive unfolding of `EnqI` (`main.tex:1126–1130`). -/
theorem enqITy_unfold :
    SessTy.unfoldNu (.offer [
      ("Enq", .recv aintTy.dual (.tvar 0)),
      ("Drop", .wait)
    ]) =
    .offer [
      ("Enq", .recv aintTy.dual enqITy),
      ("Drop", .wait)
    ] := by
  rfl

/-- One-step co-inductive unfolding of `DeqI` (`main.tex:1134–1138`). -/
theorem deqITy_unfold :
    SessTy.unfoldNu (.offer [
      ("Deq", .send (optTy aintTy) (.tvar 0)),
      ("Drop", .wait)
    ]) =
    .offer [
      ("Deq", .send (optTy aintTy) deqITy),
      ("Drop", .wait)
    ] := by
  rfl

/-! ### Fine-Grained Concurrent `lqueue` LTS (`main.tex:1175–1294`) -/

/-- Fine-grained execution phase of the `deqop`/`deq` server thread (`main.tex:1205–1218, 1263`). -/
inductive DeqPhase : Type where
  /-- Waiting for a client `#Deq` or `#Drop`/`#End` request on `DeqI`. -/
  | idle
  /-- Accepted `#Deq`, about to execute `take hd(hp)`. -/
  | starting
  /-- Acquired `hd` lock (`take hd(hp)`), about to execute `take hp(lh)`. -/
  | tookHd (hp : ℕ)
  /-- Acquired `hp` lock and observed `#Nil`; about to `put hp(nil); put hd(hp); return None`. -/
  | tookHpNil (hp : ℕ)
  /-- Acquired `hp` lock and observed `#Next (val, lh)`; about to `put hd(lh); free(hp)`. -/
  | tookHpNext (hp : ℕ) (val : ℤ) (lh : ℕ)
  /-- Client closed `DeqI` (`#Drop`/`#End`) and `deqop` executed `drop hd`. -/
  | dropped
deriving DecidableEq, Repr

/-- Fine-grained execution phase of the `enqop`/`enq` server thread (`main.tex:1222–1235, 1278`). -/
inductive EnqPhase : Type where
  /-- Waiting for a client `#Enq` or `#Drop`/`#End` request on `EnqI`. -/
  | idle
  /-- Received `#Enq v`, about to allocate fresh sentinel `nn` and execute `take tl(sn)`. -/
  | allocating (v : ℤ)
  /-- Allocated `nn` and took `tl(sn)`, about to `share nn` (fork writer and `put tl(nn)`). -/
  | holdingTl (v : ℤ) (sn nn : ℕ)
  /-- Client closed `EnqI` (`#Drop`/`#End`) and `enqop` executed `drop tl`. -/
  | dropped
deriving DecidableEq, Repr

/-- Asynchronous writer forked by `share nn` inside `enq` (`main.tex:1228–1231`):
`take sn(lp); put sn(c. cons<lint>(v, nn, c)); drop sn; discard lp`. -/
@[ext]
structure WriterTask : Type where
  /-- Previous tail sentinel cell `sn` to be updated in place. -/
  sn : ℕ
  /-- Enqueued integer value `v`. -/
  val : ℤ
  /-- Newly allocated successor sentinel cell `nn`. -/
  nn : ℕ
  /-- `false` before `take sn(lp)`; `true` while holding the mutex on `sn`. -/
  locked : Bool
deriving DecidableEq, Repr

/-- Fine-grained concurrent configuration of `lqueue` (`main.tex:1175–1294`). -/
@[ext]
structure QueueState : Type where
  /-- Mutable heap of `Node(lint)` cells with per-cell lock state and dynamic reference counts. -/
  heap : LListHeap ℤ
  /-- Next fresh cell address for `cell nn (c. nil<lint>(c))`. -/
  nextAddr : ℕ
  /-- Current cell address stored in `hd : Ptr`. -/
  hdPtr : ℕ
  /-- Whether `hd` mutex is currently taken by `deq`. -/
  hdLocked : Bool
  /-- Whether `hd` cell is still live (`false` after `deqop` executes `drop hd`). -/
  hdAlive : Bool
  /-- Current cell address stored in `tl : Ptr`. -/
  tlPtr : ℕ
  /-- Whether `tl` mutex is currently taken by `enq`. -/
  tlLocked : Bool
  /-- Whether `tl` cell is still live (`false` after `enqop` executes `drop tl`). -/
  tlAlive : Bool
  /-- Phase of the `deqop`/`deq` thread. -/
  deqPhase : DeqPhase
  /-- Phase of the `enqop`/`enq` thread. -/
  enqPhase : EnqPhase
  /-- Pool of concurrently executing forked `share nn` writer threads. -/
  writers : List WriterTask
  /-- Ghost FIFO history of all values committed by `enq` (`put tl(nn)`). -/
  enqLog : List ℤ
  /-- Ghost history of all values returned by `deq` (`#Some val`). -/
  deqLog : List ℤ

/-- Observable and internal concurrent micro-steps of `lqueue`. -/
inductive QueueAction : Type where
  /-- Client invokes `#Enq v` on `EnqI`. -/
  | enqInvoke (v : ℤ)
  /-- `enq` allocates fresh sentinel `nn` and executes `take tl(sn)`. -/
  | enqAllocTakeTl
  /-- `enq` executes `share nn`, forks writer `(sn, v, nn)`, and executes `put tl(nn)`. -/
  | enqCommit (v : ℤ)
  /-- Forked writer acquires `take sn(lp)`. -/
  | writerTake (sn : ℕ)
  /-- Forked writer executes `put sn(cons(v, nn)); drop sn; discard lp`. -/
  | writerPutDrop (sn : ℕ)
  /-- Client invokes `#Deq` on `DeqI`. -/
  | deqInvoke
  /-- `deq` executes `take hd(hp)`. -/
  | deqTakeHd
  /-- `deq` executes `take hp(lh)` and observes `#Nil`. -/
  | deqTakeHpNil
  /-- `deq` finishes `#Nil`: `put hp(nil); put hd(hp)` and returns `#None`. -/
  | deqReturnNone
  /-- `deq` executes `take hp(lh)` and observes `#Next (val, lh)`. -/
  | deqTakeHpNext
  /-- `deq` finishes `#Next`: `put hd(lh); free(hp)` and returns `#Some val`. -/
  | deqReturnSome (val : ℤ)
  /-- Client closes `EnqI` (`#Drop`/`#End`), executing `drop tl`. -/
  | enqDrop
  /-- Client closes `DeqI` (`#Drop`/`#End`), executing `drop hd`. -/
  | deqDrop
  /-- Affine cell disposal cascading from a cell whose `refCount` reached `0`. -/
  | gcDispose (cell : ℕ)
deriving DecidableEq, Repr

/-- Initial empty queue state created by `lqueue` (`main.tex:1247–1255`): a single sentinel node `0`
holding `#Nil` with `refCount = 2` (shared between `hd` and `tl`). -/
@[expose] def lqueueInit : QueueState where
  heap := fun c => if c = 0 then some ⟨some .nil, 2⟩ else none
  nextAddr := 1
  hdPtr := 0
  hdLocked := false
  hdAlive := true
  tlPtr := 0
  tlLocked := false
  tlAlive := true
  deqPhase := .idle
  enqPhase := .idle
  writers := []
  enqLog := []
  deqLog := []

/-- Fine-grained concurrent transition relation for `lqueue` (`main.tex:1175–1294`). -/
inductive QueueStep : QueueState → QueueAction → QueueState → Prop where
  /-- `#Enq`: client sends `v` to `enqop`. -/
  | enqInvoke (s : QueueState) (v : ℤ)
      (hph : s.enqPhase = .idle) (halive : s.tlAlive = true) :
      QueueStep s (.enqInvoke v) { s with enqPhase := .allocating v }
  /-- `cell nn (c. nil<lint>(c)); take tl(sn)`. -/
  | enqAllocTakeTl (s : QueueState) (v : ℤ)
      (hph : s.enqPhase = .allocating v) (halive : s.tlAlive = true)
      (hunl : s.tlLocked = false) :
      QueueStep s .enqAllocTakeTl
        { s with
          heap := s.heap.set s.nextAddr ⟨some .nil, 2⟩
          nextAddr := s.nextAddr + 1
          tlLocked := true
          enqPhase := .holdingTl v s.tlPtr s.nextAddr }
  /-- `share nn { writer(sn, v, nn) || put tl(nn); fwd tl tlo }`. -/
  | enqCommit (s : QueueState) (v : ℤ) (sn nn : ℕ)
      (hph : s.enqPhase = .holdingTl v sn nn) (hlk : s.tlLocked = true) :
      QueueStep s (.enqCommit v)
        { s with
          tlPtr := nn
          tlLocked := false
          enqPhase := .idle
          writers := ⟨sn, v, nn, false⟩ :: s.writers
          enqLog := s.enqLog ++ [v] }
  /-- Forked writer acquires `take sn(lp)`. -/
  | writerTake (s : QueueState) (pre post : List WriterTask) (sn nn : ℕ) (v : ℤ) (rc : ℕ)
      (hw : s.writers = pre ++ ⟨sn, v, nn, false⟩ :: post)
      (hc : s.heap sn = some ⟨some .nil, rc⟩) :
      QueueStep s (.writerTake sn)
        { s with
          heap := s.heap.set sn ⟨none, rc⟩
          writers := pre ++ ⟨sn, v, nn, true⟩ :: post }
  /-- Forked writer executes `put sn(c. cons<lint>(v, nn, c)); drop sn; discard lp`. -/
  | writerPutDrop (s : QueueState) (pre post : List WriterTask) (sn nn : ℕ) (v : ℤ) (rc : ℕ)
      (hw : s.writers = pre ++ ⟨sn, v, nn, true⟩ :: post)
      (hc : s.heap sn = some ⟨none, rc⟩) (hpos : rc ≥ 1) :
      QueueStep s (.writerPutDrop sn)
        { s with
          heap := s.heap.set sn ⟨some (.next v nn), rc - 1⟩
          writers := pre ++ post }
  /-- `#Deq`: client invokes dequeue on `deqop`. -/
  | deqInvoke (s : QueueState) (hph : s.deqPhase = .idle) (halive : s.hdAlive = true) :
      QueueStep s .deqInvoke { s with deqPhase := .starting }
  /-- `take hd(hp)`. -/
  | deqTakeHd (s : QueueState) (hph : s.deqPhase = .starting) (halive : s.hdAlive = true)
      (hunl : s.hdLocked = false) :
      QueueStep s .deqTakeHd
        { s with hdLocked := true, deqPhase := .tookHd s.hdPtr }
  /-- `take hp(lh)` matching `#Nil`. -/
  | deqTakeHpNil (s : QueueState) (hp : ℕ) (rc : ℕ)
      (hph : s.deqPhase = .tookHd hp) (hc : s.heap hp = some ⟨some .nil, rc⟩) :
      QueueStep s .deqTakeHpNil
        { s with
          heap := s.heap.set hp ⟨none, rc⟩
          deqPhase := .tookHpNil hp }
  /-- `#Nil`: `wait lh; put hp(nil); put hd(hp); return None`. -/
  | deqReturnNone (s : QueueState) (hp : ℕ) (rc : ℕ)
      (hph : s.deqPhase = .tookHpNil hp) (hc : s.heap hp = some ⟨none, rc⟩) :
      QueueStep s .deqReturnNone
        { s with
          heap := s.heap.set hp ⟨some .nil, rc⟩
          hdLocked := false
          deqPhase := .idle }
  /-- `take hp(lh)` matching `#Next (val, lh)`. -/
  | deqTakeHpNext (s : QueueState) (hp lh : ℕ) (val : ℤ) (rc : ℕ)
      (hph : s.deqPhase = .tookHd hp) (hc : s.heap hp = some ⟨some (.next val lh), rc⟩) :
      QueueStep s .deqTakeHpNext
        { s with
          heap := s.heap.set hp ⟨none, rc⟩
          deqPhase := .tookHpNext hp val lh }
  /-- `#Next`: `put hd(lh); free(hp); return Some val`. -/
  | deqReturnSome (s : QueueState) (hp lh : ℕ) (val : ℤ) (rc : ℕ)
      (hph : s.deqPhase = .tookHpNext hp val lh) (hc : s.heap hp = some ⟨none, rc⟩)
      (hpos : rc ≥ 1) :
      QueueStep s (.deqReturnSome val)
        { s with
          heap := s.heap.set hp ⟨some .nil, rc - 1⟩
          hdPtr := lh
          hdLocked := false
          deqPhase := .idle
          deqLog := s.deqLog ++ [val] }
  /-- `#Drop`/`#End` on `EnqI`: `wait enqi; drop tl`. -/
  | enqDrop (s : QueueState) (p : Option (LNodeVal ℤ)) (rc : ℕ)
      (hph : s.enqPhase = .idle) (halive : s.tlAlive = true) (hunl : s.tlLocked = false)
      (hc : s.heap s.tlPtr = some ⟨p, rc⟩) (hpos : rc ≥ 1) :
      QueueStep s .enqDrop
        { s with
          heap := s.heap.set s.tlPtr ⟨p, rc - 1⟩
          tlAlive := false
          enqPhase := .dropped }
  /-- `#Drop`/`#End` on `DeqI`: `wait deci; drop hd`. -/
  | deqDrop (s : QueueState) (p : Option (LNodeVal ℤ)) (rc : ℕ)
      (hph : s.deqPhase = .idle) (halive : s.hdAlive = true) (hunl : s.hdLocked = false)
      (hc : s.heap s.hdPtr = some ⟨p, rc⟩) (hpos : rc ≥ 1) :
      QueueStep s .deqDrop
        { s with
          heap := s.heap.set s.hdPtr ⟨p, rc - 1⟩
          hdAlive := false
          deqPhase := .dropped }
  /-- Recursive affine cell disposal: when a cell `c` reaches `refCount = 0` while holding a
  successor reference `#Next (val, nxt)`, disposing its affine payload drops `nxt`. -/
  | gcDispose (s : QueueState) (c nxt : ℕ) (val : ℤ) (p : Option (LNodeVal ℤ)) (rc : ℕ)
      (hc : s.heap c = some ⟨some (.next val nxt), 0⟩)
      (hnxt : s.heap nxt = some ⟨p, rc⟩) (hpos : rc ≥ 1) (hne : nxt ≠ c) :
      QueueStep s (.gcDispose c)
        { s with heap := (s.heap.set c ⟨some .nil, 0⟩).set nxt ⟨p, rc - 1⟩ }

/-- Fine-grained concurrent LTS for `lqueue` (`main.tex:1115–1294`). -/
@[expose] def queueLTS : LTS QueueState QueueAction where
  Tr := QueueStep

/-! ### Exact Reference-Count Accounting and Concurrency Invariant -/

/-- Exact count of all live references to cell `c` across `hd`, `tl`, active `deq`/`enq` handles,
concurrent `share nn` writers, and `#Next` links in the heap. -/
@[expose] def liveRefs (s : QueueState) (c : ℕ) : ℕ :=
  (if s.hdAlive = true ∧ s.hdPtr = c then 1 else 0) +
  (if s.tlAlive = true ∧ s.tlPtr = c then 1 else 0) +
  (match s.deqPhase with | .tookHpNext _ _ lh => if lh = c then 1 else 0 | _ => 0) +
  (match s.enqPhase with | .holdingTl _ _ nn => if nn = c then 2 else 0 | _ => 0) +
  (s.writers.countP fun w => w.sn == c) +
  (s.writers.countP fun w => w.nn == c) +
  (if c > 0 then
    match s.heap (c - 1) with
    | some ⟨some (.next _ nxt), _⟩ => if nxt = c then 1 else 0
    | _ => 0
   else 0)

/-- Structural concurrency, lock-discipline, reference-count, and FIFO invariant for `queueLTS`. -/
@[expose] def QueueInv (s : QueueState) : Prop :=
  -- 1. Pointer ordering & log lengths
  s.hdPtr ≤ s.tlPtr ∧
  s.tlPtr = s.enqLog.length ∧
  s.hdPtr = s.deqLog.length ∧
  s.deqLog = s.enqLog.take s.deqLog.length ∧
  -- 2. Allocator & `enqPhase` / `tl` consistency
  (match s.enqPhase with
   | .holdingTl _ sn nn =>
       s.tlAlive = true ∧ s.tlLocked = true ∧ sn = s.tlPtr ∧ nn = s.tlPtr + 1 ∧
       s.nextAddr = s.tlPtr + 2
   | .dropped =>
       s.tlAlive = false ∧ s.tlLocked = false ∧ s.nextAddr = s.tlPtr + 1
   | _ =>
       s.tlAlive = true ∧ s.tlLocked = false ∧ s.nextAddr = s.tlPtr + 1) ∧
  -- 3. `deqPhase` / `hd` consistency
  (match s.deqPhase with
   | .idle | .starting => s.hdAlive = true ∧ s.hdLocked = false
   | .tookHd hp => s.hdAlive = true ∧ s.hdLocked = true ∧ hp = s.hdPtr
   | .tookHpNil hp =>
       s.hdAlive = true ∧ s.hdLocked = true ∧ hp = s.hdPtr ∧
       (hp < s.tlPtr → ∃ w ∈ s.writers, w.sn = hp)
   | .tookHpNext hp val lh =>
       s.hdAlive = true ∧ s.hdLocked = true ∧ hp = s.hdPtr ∧
       hp < s.tlPtr ∧ lh = hp + 1 ∧ s.enqLog[hp]? = some val ∧
       (∀ w ∈ s.writers, w.sn ≠ hp)
   | .dropped => s.hdAlive = false ∧ s.hdLocked = false) ∧
  -- 4. Writer well-formedness & pairwise distinctness
  (s.writers.map WriterTask.sn).Nodup ∧
  (∀ w ∈ s.writers,
    w.sn < s.tlPtr ∧ w.nn = w.sn + 1 ∧ s.enqLog[w.sn]? = some w.val ∧ s.hdPtr ≤ w.sn) ∧
  -- 5. Unallocated addresses above `nextAddr`
  (∀ c, s.nextAddr ≤ c → s.heap c = none) ∧
  -- 6. Every allocated cell `c < nextAddr`: exact `refCount = liveRefs`, lock exclusivity, payload
  (∀ c, c < s.nextAddr → ∃ pay rc, s.heap c = some ⟨pay, rc⟩ ∧ rc = liveRefs s c ∧
    (pay = none ↔
      (∃ w ∈ s.writers, w.sn = c ∧ w.locked = true) ∨
      s.deqPhase = .tookHpNil c ∨
      ∃ val lh, s.deqPhase = .tookHpNext c val lh) ∧
    (∀ w ∈ s.writers, w.sn = c → w.locked = true →
      s.deqPhase ≠ .tookHpNil c ∧ ∀ val lh, s.deqPhase ≠ .tookHpNext c val lh) ∧
    (∀ node, pay = some node →
      (c < s.hdPtr → node = .nil) ∧
      (s.tlPtr ≤ c → node = .nil) ∧
      (s.hdPtr ≤ c → c < s.tlPtr →
        ((∃ w ∈ s.writers, w.sn = c) → node = .nil) ∧
        ((∀ w ∈ s.writers, w.sn ≠ c) →
          (s.hdAlive = true → ∃ val, node = .next val (c + 1) ∧ s.enqLog[c]? = some val) ∧
          (node = .nil ∨ ∃ val, node = .next val (c + 1) ∧ s.enqLog[c]? = some val)))))

private theorem countP_sn_nodup {ws : List WriterTask} (hnd : (ws.map WriterTask.sn).Nodup)
    (c : ℕ) :
    (ws.countP fun w => w.sn == c) = if ∃ w ∈ ws, w.sn = c then 1 else 0 := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases hnd with ⟨hnm, hnd'⟩
    simp only [List.countP_cons, ih hnd']
    by_cases hwc : w.sn = c
    · have hnot : ¬ ∃ w' ∈ ws, w'.sn = c := by
        rintro ⟨w', hw', hsn⟩
        exact hnm ⟨w', hw', hsn.trans hwc.symm⟩
      simp [hwc, hnot]
    · have hbeq : (w.sn == c) = false := beq_false_of_ne hwc
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases hex : ∃ w' ∈ ws, w'.sn = c
      · simp [hex]
      · simp [hwc, hex]

private theorem countP_nn_nodup {ws : List WriterTask} (hnd : (ws.map WriterTask.sn).Nodup)
    (hsucc : ∀ w ∈ ws, w.nn = w.sn + 1) (c : ℕ) :
    (ws.countP fun w => w.nn == c) = if ∃ w ∈ ws, w.nn = c then 1 else 0 := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases hnd with ⟨hnm, hnd'⟩
    have hsucc' : ∀ w' ∈ ws, w'.nn = w'.sn + 1 := fun w' hw' =>
      hsucc w' (List.mem_cons_of_mem _ hw')
    simp only [List.countP_cons, ih hnd' hsucc']
    by_cases hwc : w.nn = c
    · have hnot : ¬ ∃ w' ∈ ws, w'.nn = c := by
        rintro ⟨w', hw', hnn⟩
        have h1 := hsucc w (List.mem_cons_self ..)
        have h2 := hsucc' w' hw'
        exact hnm ⟨w', hw', by omega⟩
      simp [hwc, hnot]
    · have hbeq : (w.nn == c) = false := beq_false_of_ne hwc
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases hex : ∃ w' ∈ ws, w'.nn = c
      · simp [hex]
      · simp [hwc, hex]

private theorem countP_append_replace {α : Type*} (p : α → Bool) (pre post : List α) (a b : α)
    (h : p a = p b) :
    (pre ++ b :: post).countP p = (pre ++ a :: post).countP p := by
  simp [List.countP_append, List.countP_cons, h]

private theorem countP_append_remove {α : Type*} (p : α → Bool) (pre post : List α) (a : α) :
    (pre ++ a :: post).countP p = (pre ++ post).countP p + if p a then 1 else 0 := by
  simp [List.countP_append, List.countP_cons]
  omega

private theorem nodup_map_replace {pre post : List WriterTask} {a b : WriterTask}
    (hnd : ((pre ++ a :: post).map WriterTask.sn).Nodup) (heq : b.sn = a.sn) :
    ((pre ++ b :: post).map WriterTask.sn).Nodup := by
  simpa [List.map_append, List.map_cons, heq] using hnd

private theorem nodup_map_remove {pre post : List WriterTask} {a : WriterTask}
    (hnd : ((pre ++ a :: post).map WriterTask.sn).Nodup) :
    ((pre ++ post).map WriterTask.sn).Nodup := by
  have h1 : (pre.map WriterTask.sn ++ a.sn :: post.map WriterTask.sn).Nodup := by
    simpa [List.map_append, List.map_cons] using hnd
  have h2 := List.Nodup.sublist (List.sublist_append_left _ _ |>.trans
    (List.Sublist.refl _)) h1
  -- Direct proof via `List.nodup_append`:
  rw [List.map_append]
  rw [List.nodup_append] at h1 ⊢
  rcases h1 with ⟨hpre, hcons, hdisj⟩
  rw [List.nodup_cons] at hcons
  exact ⟨hpre, hcons.2, fun x hx y hy => hdisj x hx y (List.mem_cons_of_mem _ hy)⟩

private theorem mem_pre_post_ne_sn {pre post : List WriterTask} {a w : WriterTask}
    (hnd : ((pre ++ a :: post).map WriterTask.sn).Nodup)
    (hw : w ∈ pre ++ post) : w.sn ≠ a.sn := by
  have h1 : (pre.map WriterTask.sn ++ a.sn :: post.map WriterTask.sn).Nodup := by
    simpa [List.map_append, List.map_cons] using hnd
  rw [List.nodup_append] at h1
  rcases h1 with ⟨_, hcons, hdisj⟩
  rw [List.nodup_cons] at hcons
  rcases List.mem_append.1 hw with hpre | hpost
  · exact hdisj w.sn (List.mem_map.2 ⟨w, hpre, rfl⟩) a.sn (List.mem_cons_self ..)
  · intro heq
    exact hcons.1 (heq ▸ List.mem_map.2 ⟨w, hpost, rfl⟩)

private theorem liveRefs_set_self_same_kind (s : QueueState) (p c : ℕ)
    (old new : LCell ℤ) (hold : s.heap p = some old)
    (hkind : (match old.payload with | some (.next _ nxt) => some nxt | _ => none) =
             (match new.payload with | some (.next _ nxt) => some nxt | _ => none)) :
    liveRefs { s with heap := s.heap.set p new } c = liveRefs s c := by
  dsimp only [liveRefs]
  congr 1
  split_ifs with hc
  · by_cases hpc : c - 1 = p
    · rw [hpc]
      simp only [LListHeap.set_self, hold]
      rcases old with ⟨op, orc⟩; rcases new with ⟨np, nrc⟩
      cases op with
      | none =>
        cases np with
        | none => rfl
        | some v2 => cases v2 <;> [rfl; simp at hkind]
      | some v1 =>
        cases v1 with
        | nil =>
          cases np with
          | none => rfl
          | some v2 => cases v2 <;> [rfl; simp at hkind]
        | next _ nxt1 =>
          cases np with
          | none => simp only [Option.some_ne_none] at hkind
          | some v2 =>
            cases v2 with
            | nil => simp only [Option.some_ne_none] at hkind
            | next _ nxt2 => injection hkind with heq; subst heq; rfl
    · simp [hpc]
  · rfl

private theorem nextAddr_gt_tlPtr {s : QueueState} (hinv : QueueInv s) :
    s.tlPtr < s.nextAddr := by
  have henq := hinv.2.2.2.2.1
  cases h' : s.enqPhase <;> rw [h'] at henq <;> dsimp only at henq <;> omega

private theorem queue_hdAlive_liveRefs_pos (s : QueueState) (hinv : QueueInv s)
    (halive : s.hdAlive = true) :
    ∀ c, s.hdPtr ≤ c → c < s.nextAddr → liveRefs s c ≥ 1 := by
  rcases hinv with ⟨hht, htl, hhd, _, henq, hdeq, _, hwinfo, _, hcells⟩
  intro c hge hlt
  by_cases hceq : c = s.hdPtr
  · dsimp only [liveRefs]; simp only [halive, hceq, and_self, ↓reduceIte]; omega
  · have hcgt : c > 0 := by omega
    have hcm1_ge : s.hdPtr ≤ c - 1 := by omega
    by_cases hcm1_tl : c - 1 < s.tlPtr
    · by_cases hexw : ∃ w ∈ s.writers, w.sn = c - 1
      · rcases hexw with ⟨w, hwmem, hwsn⟩
        have hwnn : w.nn = c := by have := (hwinfo w hwmem).2.1; omega
        have hcnt : 0 < s.writers.countP (fun w => w.nn == c) := by
          rw [List.countP_pos_iff]; exact ⟨w, hwmem, by simp [hwnn]⟩
        dsimp only [liveRefs]; omega
      · push Not at hexw
        obtain ⟨pay, rc, hcell, _, hnone, _, hsome⟩ := hcells (c - 1) (by omega)
        cases pay with
        | none =>
          rcases hnone.1 rfl with ⟨w, hwmem, hwsn, _⟩ | hnil | ⟨val, lh, hnxt⟩
          · exact absurd hwsn (hexw w hwmem)
          · rw [hnil] at hdeq; dsimp only at hdeq
            rcases hdeq.2.2.2 hcm1_tl with ⟨w, hw, hwsn⟩; exact absurd hwsn (hexw w hw)
          · rw [hnxt] at hdeq; dsimp only at hdeq
            have hlheq : lh = c := hdeq.2.2.2.2.1.trans (Nat.sub_add_cancel hcgt)
            dsimp only [liveRefs]; rw [hnxt, hlheq]; simp only [↓reduceIte]; omega
        | some node =>
          obtain ⟨val, hnode, _⟩ := ((hsome node rfl).2.2 hcm1_ge hcm1_tl).2 hexw |>.1 halive
          dsimp only [liveRefs]; rw [Nat.sub_add_cancel hcgt] at hnode
          simp only [hcgt, ↓reduceIte, hcell, hnode]; omega
    · cases henqP : s.enqPhase with
      | holdingTl v sn nn =>
        rw [henqP] at henq; dsimp only at henq
        have hcnn : nn = c := by clear hcells hdeq hwinfo; omega
        dsimp only [liveRefs]; rw [henqP, hcnn]; simp only [↓reduceIte]; omega
      | idle | allocating _ | dropped => rw [henqP] at henq; dsimp only at henq; omega

/-- `lqueueInit` satisfies `QueueInv`. -/
theorem lqueueInit_inv : QueueInv lqueueInit := by
  refine ⟨Nat.le_refl 0, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, List.nodup_nil,
    by simp [lqueueInit], ?_, ?_⟩
  · intro c hc
    have hne : c ≠ 0 := by dsimp [lqueueInit] at hc; omega
    simp [lqueueInit, hne]
  · intro c hc
    have hc0 : c = 0 := by dsimp [lqueueInit] at hc; omega
    subst hc0
    refine ⟨some .nil, 2, by simp [lqueueInit], by decide, ?_, by simp [lqueueInit], ?_⟩
    · simp [lqueueInit]
    · intro node hnode
      injection hnode with hnil; subst hnil
      exact ⟨fun h => by dsimp [lqueueInit] at h; omega, fun _ => rfl,
        fun _ hlt => by simp [lqueueInit] at hlt⟩

/-- `QueueInv` is a single-step invariant of `queueLTS`. -/
theorem queue_inv_tr : queueLTS.TrInv QueueInv := by
  intro s a s' hstep hinv
  have hfullInv := hinv
  have htlLt := nextAddr_gt_tlPtr hinv
  rcases hinv with ⟨hht, htl, hhd, hpref, henq, hdeq, hnd, hwinfo, hnoneHi, hcells⟩
  cases hstep with
  | enqInvoke v hph halive =>
    rw [hph] at henq
    refine ⟨hht, htl, hhd, hpref, henq, hdeq, hnd, hwinfo, hnoneHi, ?_⟩
    intro c hc
    obtain ⟨pay, rc, hcell, hrc, hlk, hdisj, hpay⟩ := hcells c hc
    have hlr : liveRefs { s with enqPhase := .allocating v } c = liveRefs s c := by
      dsimp only [liveRefs]; rw [hph]
    exact ⟨pay, rc, hcell, by rw [hlr]; exact hrc, hlk, hdisj, hpay⟩
  | enqAllocTakeTl v hph halive hunl =>
    rw [hph] at henq
    rcases henq with ⟨_, _, hna⟩
    have hna' : s.nextAddr = s.tlPtr + 1 := hna
    let s1 : QueueState :=
      { s with
        heap := s.heap.set s.nextAddr ⟨some .nil, 2⟩
        nextAddr := s.nextAddr + 1
        tlLocked := true
        enqPhase := .holdingTl v s.tlPtr s.nextAddr }
    refine ⟨hht, htl, hhd, hpref, ⟨halive, rfl, rfl, hna', by dsimp only; omega⟩,
      hdeq, hnd, hwinfo, ?_, ?_⟩
    · intro c hc
      dsimp only at hc
      have hne : c ≠ s.nextAddr := by omega
      simp [hne, hnoneHi c (by omega)]
    · intro c hc
      dsimp only at hc
      by_cases hceq : c = s.nextAddr
      · subst c
        have hlr : liveRefs s1 s.nextAddr = 2 := by
          dsimp only [liveRefs, s1]
          have hhdne : s.hdPtr ≠ s.nextAddr := by omega
          have htlne : s.tlPtr ≠ s.nextAddr := by omega
          have hsn0 : s.writers.countP (fun w => w.sn == s.nextAddr) = 0 := by
            rw [List.countP_eq_zero]; intro w hw
            have := (hwinfo w hw).1; simp [show w.sn ≠ s.nextAddr by omega]
          have hnn0 : s.writers.countP (fun w => w.nn == s.nextAddr) = 0 := by
            rw [List.countP_eq_zero]; intro w hw
            have h1 := (hwinfo w hw).1; have h2 := (hwinfo w hw).2.1
            simp [show w.nn ≠ s.nextAddr by omega]
          have hne_prev : s.nextAddr - 1 ≠ s.nextAddr := by omega
          have hcell_prev : (match (s.heap.set s.nextAddr ⟨some .nil, 2⟩) (s.nextAddr - 1) with
              | some ⟨some (.next _ nxt), _⟩ => if nxt = s.nextAddr then 1 else 0
              | _ => 0) = 0 := by
            rw [LListHeap.set_of_ne _ _ hne_prev]
            obtain ⟨pay, rc, hcell, _, _, _, hpay⟩ := hcells (s.nextAddr - 1) (by omega)
            rw [hcell]
            cases pay with
            | none => rfl
            | some node => rw [(hpay node rfl).2.1 (by omega)]
          have hpos : s.nextAddr > 0 := by omega
          cases hdp : s.deqPhase with
          | tookHpNext hp val lh =>
            rw [hdp] at hdeq; dsimp only at hdeq
            have hne_lh : lh ≠ s.nextAddr := by omega
            simp only [hhdne, htlne, hsn0, hnn0, hne_lh, hpos, and_false, ↓reduceIte,
              Nat.add_zero, Nat.zero_add]
            exact congrArg (2 + ·) hcell_prev
          | idle | starting | tookHd _ | tookHpNil _ | dropped =>
            simp only [hhdne, htlne, hsn0, hnn0, hpos, and_false, ↓reduceIte,
              Nat.add_zero, Nat.zero_add]
            exact congrArg (2 + ·) hcell_prev
        refine ⟨some .nil, 2, by simp, by exact hlr.symm, ?_, ?_, ?_⟩
        · constructor
          · intro h; cases h
          · rintro (⟨w, hw, hsn, _⟩ | hnil | ⟨val, lh, hnxt⟩)
            · have := (hwinfo w hw).1; omega
            · rw [hnil] at hdeq; dsimp only at hdeq; omega
            · rw [hnxt] at hdeq; dsimp only at hdeq; omega
        · intro w hw hsn; have := (hwinfo w hw).1; omega
        · intro node hnode
          injection hnode with hnil; subst hnil
          exact ⟨fun h => by dsimp only at h; omega, fun _ => rfl,
            fun _ hlt => by dsimp only at hlt; omega⟩
      · have hclt : c < s.nextAddr := by omega
        obtain ⟨pay, rc, hcell, hrc, hlk, hdisj, hpay⟩ := hcells c hclt
        have hlr : liveRefs s1 c = liveRefs s c := by
          dsimp only [liveRefs, s1]
          rw [hph]
          have hne_nn : s.nextAddr ≠ c := Ne.symm hceq
          have hne_prev : c - 1 ≠ s.nextAddr := by omega
          simp [hne_nn, hne_prev]
        exact ⟨pay, rc, by simp [hceq, hcell],
          by exact hrc.trans hlr.symm, hlk, hdisj, hpay⟩
  | enqCommit v sn nn hph hlk =>
    rw [hph] at henq
    rcases henq with ⟨halive, _, hsnEq, hnnEq, hna⟩
    have hsn_nmem : sn ∉ s.writers.map WriterTask.sn := by
      intro hm
      rcases List.mem_map.1 hm with ⟨w, hw, hwsn⟩
      have := (hwinfo w hw).1; omega
    have hnd' : ((⟨sn, v, nn, false⟩ :: s.writers).map WriterTask.sn).Nodup := by
      simp [List.nodup_cons, hsn_nmem, hnd]
    have hpref' : s.deqLog = (s.enqLog ++ [v]).take s.deqLog.length := by
      rw [List.take_append_of_le_length (by omega)]
      exact hpref
    refine ⟨by dsimp only; omega, by dsimp only; simp [htl, hnnEq], hhd, hpref',
      ⟨halive, rfl, by dsimp only; omega⟩, ?_, hnd', ?_, hnoneHi, ?_⟩
    · cases hdp : s.deqPhase <;> rw [hdp] at hdeq <;> dsimp only at hdeq ⊢
      · exact hdeq
      · exact hdeq
      · exact hdeq
      · rcases hdeq with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, h3, fun hlt => ?_⟩
        by_cases hlt0 : s.hdPtr < s.tlPtr
        · rcases h4 (h3 ▸ hlt0) with ⟨w, hw, hwsn⟩
          exact ⟨w, List.mem_cons_of_mem _ hw, hwsn⟩
        · exact ⟨⟨sn, v, nn, false⟩, List.mem_cons_self .., by dsimp only; omega⟩
      · rcases hdeq with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        refine ⟨h1, h2, h3, by omega, h5, ?_, ?_⟩
        · rw [List.getElem?_append_left (by omega)]; exact h6
        · intro w hw
          rcases List.mem_cons.1 hw with rfl | hw'
          · dsimp only; omega
          · exact h7 w hw'
      · exact hdeq
    · intro w hw
      dsimp only at hw ⊢
      rcases List.mem_cons.1 hw with rfl | hw'
      · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, by dsimp only; omega⟩
        dsimp only
        rw [hsnEq, htl, List.getElem?_append_right (Nat.le_refl _)]
        simp
      · rcases hwinfo w hw' with ⟨h1, h2, h3, h4⟩
        exact ⟨by omega, h2, by rw [List.getElem?_append_left (by omega)]; exact h3, h4⟩
    · intro c hc
      obtain ⟨pay, rc, hcell, hrc, hlkc, hdisjc, hpay⟩ := hcells c hc
      have hlr : liveRefs
          { s with
            tlPtr := nn, tlLocked := false, enqPhase := .idle,
            writers := ⟨sn, v, nn, false⟩ :: s.writers, enqLog := s.enqLog ++ [v] } c =
          liveRefs s c := by
        dsimp only [liveRefs]
        rw [hph, List.countP_cons, List.countP_cons]
        by_cases hcsn : c = sn
        · subst c
          have hne : nn ≠ sn := by omega
          have hne2 : nn ≠ s.tlPtr := by omega
          simp [halive, hsnEq, hne2]
          omega
        · by_cases hcnn : c = nn
          · subst c
            have hne : sn ≠ nn := by omega
            have hne2 : s.tlPtr ≠ nn := by omega
            simp [halive, hne2, hne]
            omega
          · have h1 : (sn == c) = false := beq_false_of_ne (Ne.symm hcsn)
            have h2 : (nn == c) = false := beq_false_of_ne (Ne.symm hcnn)
            have h3 : s.tlPtr ≠ c := by omega
            simp [h1, h2, h3, Ne.symm hcnn]
      refine ⟨pay, rc, hcell, by rw [hlr]; exact hrc, ?_, ?_, ?_⟩
      · rw [hlkc]
        constructor
        · rintro (⟨w, hw, hwsn, hwlk⟩ | h)
          · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, hwsn, hwlk⟩
          · exact Or.inr h
        · rintro (⟨w, hw, hwsn, hwlk⟩ | h)
          · rcases List.mem_cons.1 hw with rfl | hw'
            · simp at hwlk
            · exact Or.inl ⟨w, hw', hwsn, hwlk⟩
          · exact Or.inr h
      · intro w hw hwsn hwlk
        rcases List.mem_cons.1 hw with rfl | hw'
        · simp at hwlk
        · exact hdisjc w hw' hwsn hwlk
      · intro node hnode
        rcases hpay node hnode with ⟨hlo, hhi, hmid⟩
        refine ⟨hlo, fun hge => hhi (by dsimp only at hge; omega), fun hge hlt => ?_⟩
        dsimp only at hge hlt
        by_cases hcsn : c = sn
        · subst c
          refine ⟨fun _ => hhi (by omega), fun hno => absurd rfl (hno _ (List.mem_cons_self ..))⟩
        · have hclt : c < s.tlPtr := by omega
          refine ⟨fun hex => ?_, fun hno => ?_⟩
          · rcases hex with ⟨w, hw, hwsn⟩
            rcases List.mem_cons.1 hw with rfl | hw'
            · exact absurd hwsn.symm hcsn
            · exact (hmid hge hclt).1 ⟨w, hw', hwsn⟩
          · have hno' : ∀ w ∈ s.writers, w.sn ≠ c := fun w hw =>
              hno w (List.mem_cons_of_mem _ hw)
            have hm := (hmid hge hclt).2 hno'
            refine ⟨fun hal => ?_, ?_⟩
            · obtain ⟨val, hndv, hget⟩ := hm.1 hal
              exact ⟨val, hndv, by rw [List.getElem?_append_left (by omega)]; exact hget⟩
            · rcases hm.2 with rfl | ⟨val, hndv, hget⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨val, hndv, by rw [List.getElem?_append_left (by omega)]; exact hget⟩
  | writerTake pre post sn nn v rc hw hc =>
    have hmem_old : ⟨sn, v, nn, false⟩ ∈ s.writers := by rw [hw]; simp
    have hsn_info := hwinfo _ hmem_old
    dsimp only at hsn_info
    have hnd_hw : ((pre ++ ⟨sn, v, nn, false⟩ :: post).map WriterTask.sn).Nodup := by
      rwa [← hw]
    have hnd' : ((pre ++ ⟨sn, v, nn, true⟩ :: post).map WriterTask.sn).Nodup :=
      nodup_map_replace hnd_hw rfl
    have hdeq' : match s.deqPhase with
        | .idle | .starting => s.hdAlive = true ∧ s.hdLocked = false
        | .tookHd hp => s.hdAlive = true ∧ s.hdLocked = true ∧ hp = s.hdPtr
        | .tookHpNil hp =>
            s.hdAlive = true ∧ s.hdLocked = true ∧ hp = s.hdPtr ∧
            (hp < s.tlPtr → ∃ w ∈ pre ++ ⟨sn, v, nn, true⟩ :: post, w.sn = hp)
        | .tookHpNext hp val lh =>
            s.hdAlive = true ∧ s.hdLocked = true ∧ hp = s.hdPtr ∧
            hp < s.tlPtr ∧ lh = hp + 1 ∧ s.enqLog[hp]? = some val ∧
            (∀ w ∈ pre ++ ⟨sn, v, nn, true⟩ :: post, w.sn ≠ hp)
        | .dropped => s.hdAlive = false ∧ s.hdLocked = false := by
      cases hdp : s.deqPhase <;> rw [hdp] at hdeq <;> dsimp only at hdeq ⊢
      · exact hdeq
      · exact hdeq
      · exact hdeq
      · rcases hdeq with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, h3, fun hlt => ?_⟩
        rcases h4 hlt with ⟨w, hwm, hwsn⟩
        rw [hw] at hwm
        rcases List.mem_append.1 hwm with h1' | h2'
        · exact ⟨w, by simp [h1'], hwsn⟩
        · rcases List.mem_cons.1 h2' with rfl | h3'
          · exact ⟨⟨sn, v, nn, true⟩, by simp, hwsn⟩
          · exact ⟨w, by simp [h3'], hwsn⟩
      · rcases hdeq with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        refine ⟨h1, h2, h3, h4, h5, h6, fun w hwm => ?_⟩
        rcases List.mem_append.1 hwm with h1' | h2'
        · exact h7 w (by rw [hw]; simp [h1'])
        · rcases List.mem_cons.1 h2' with rfl | h3'
          · exact h7 ⟨sn, v, nn, false⟩ hmem_old
          · exact h7 w (by rw [hw]; simp [h3'])
      · exact hdeq
    have hsn_not_deq : s.deqPhase ≠ .tookHpNil sn ∧
        ∀ val lh, s.deqPhase ≠ .tookHpNext sn val lh := by
      obtain ⟨pay, rc', hcell', _, hlk', _, _⟩ := hcells sn (by omega)
      rw [hc] at hcell'; injection hcell' with hceq; injection hceq with hpEq _
      constructor
      · intro hnil; have := hlk'.2 (Or.inr (Or.inl hnil)); rw [← hpEq] at this; cases this
      · intro val lh hnxt
        have := hlk'.2 (Or.inr (Or.inr ⟨val, lh, hnxt⟩)); rw [← hpEq] at this; cases this
    refine ⟨hht, htl, hhd, hpref, henq, hdeq', hnd', ?_, ?_, ?_⟩
    · intro w hwm
      rcases List.mem_append.1 hwm with h1' | h2'
      · exact hwinfo w (by rw [hw]; simp [h1'])
      · rcases List.mem_cons.1 h2' with rfl | h3'
        · exact hsn_info
        · exact hwinfo w (by rw [hw]; simp [h3'])
    · intro c hge
      dsimp only at hge
      have hne : c ≠ sn := by omega
      simp [hne, hnoneHi c hge]
    · intro c hlt
      have hlr : liveRefs
          { s with
            heap := s.heap.set sn ⟨none, rc⟩,
            writers := pre ++ ⟨sn, v, nn, true⟩ :: post } c = liveRefs s c := by
        have h1 : liveRefs
            { s with
              heap := s.heap.set sn ⟨none, rc⟩,
              writers := pre ++ ⟨sn, v, nn, true⟩ :: post } c =
            liveRefs { s with heap := s.heap.set sn ⟨none, rc⟩ } c := by
          dsimp only [liveRefs]
          rw [hw,
              countP_append_replace (fun w => w.sn == c) pre post
                ⟨sn, v, nn, false⟩ ⟨sn, v, nn, true⟩ rfl,
              countP_append_replace (fun w => w.nn == c) pre post
                ⟨sn, v, nn, false⟩ ⟨sn, v, nn, true⟩ rfl]
        rw [h1]
        exact liveRefs_set_self_same_kind s sn c ⟨some .nil, rc⟩ ⟨none, rc⟩ hc rfl
      by_cases hcsn : c = sn
      · subst c
        obtain ⟨pay, rc', hcell', hrc', _, _, _⟩ := hcells sn hlt
        rw [hc] at hcell'; injection hcell' with hceq; injection hceq with _ hrcEq
        refine ⟨none, rc, by simp, by rw [hlr, hrcEq]; exact hrc', ?_, ?_,
          fun _ h => by cases h⟩
        · simp only [true_iff]
          exact Or.inl ⟨⟨sn, v, nn, true⟩, by simp, rfl, rfl⟩
        · intro _ _ _ _; exact hsn_not_deq
      · obtain ⟨pay, rc', hcell', hrc', hlk', hdisj', hpay'⟩ := hcells c hlt
        refine ⟨pay, rc', by simp [hcsn, hcell'],
          by rw [hlr]; exact hrc', ?_, ?_, ?_⟩
        · rw [hlk']
          constructor
          · rintro (⟨w, hwm, hwsn, hwlk⟩ | h)
            · rw [hw] at hwm
              rcases List.mem_append.1 hwm with h1' | h2'
              · exact Or.inl ⟨w, by simp [h1'], hwsn, hwlk⟩
              · rcases List.mem_cons.1 h2' with rfl | h3'
                · exact absurd hwsn.symm hcsn
                · exact Or.inl ⟨w, by simp [h3'], hwsn, hwlk⟩
            · exact Or.inr h
          · rintro (⟨w, hwm, hwsn, hwlk⟩ | h)
            · rcases List.mem_append.1 hwm with h1' | h2'
              · exact Or.inl ⟨w, by rw [hw]; simp [h1'], hwsn, hwlk⟩
              · rcases List.mem_cons.1 h2' with rfl | h3'
                · exact absurd hwsn.symm hcsn
                · exact Or.inl ⟨w, by rw [hw]; simp [h3'], hwsn, hwlk⟩
            · exact Or.inr h
        · intro w hwm hwsn hwlk
          rcases List.mem_append.1 hwm with h1' | h2'
          · exact hdisj' w (by rw [hw]; simp [h1']) hwsn hwlk
          · rcases List.mem_cons.1 h2' with rfl | h3'
            · exact absurd hwsn.symm hcsn
            · exact hdisj' w (by rw [hw]; simp [h3']) hwsn hwlk
        · intro node hnode
          rcases hpay' node hnode with ⟨h1, h2, h3⟩
          refine ⟨h1, h2, fun hge hlt' => ⟨fun hex => ?_, fun hno => ?_⟩⟩
          · rcases hex with ⟨w, hwm, hwsn⟩
            rcases List.mem_append.1 hwm with h1' | h2'
            · exact (h3 hge hlt').1 ⟨w, by rw [hw]; simp [h1'], hwsn⟩
            · rcases List.mem_cons.1 h2' with rfl | h3'
              · exact absurd hwsn.symm hcsn
              · exact (h3 hge hlt').1 ⟨w, by rw [hw]; simp [h3'], hwsn⟩
          · refine (h3 hge hlt').2 fun w hwm => ?_
            rw [hw] at hwm
            rcases List.mem_append.1 hwm with h1' | h2'
            · exact hno w (by simp [h1'])
            · rcases List.mem_cons.1 h2' with rfl | h3'
              · exact Ne.symm hcsn
              · exact hno w (by simp [h3'])
  | writerPutDrop pre post sn nn v rc hw hc hpos =>
    have hmem_old : ⟨sn, v, nn, true⟩ ∈ s.writers := by rw [hw]; simp
    have hsn_info := hwinfo _ hmem_old
    dsimp only at hsn_info
    have hnd_hw : ((pre ++ ⟨sn, v, nn, true⟩ :: post).map WriterTask.sn).Nodup := by
      rwa [← hw]
    have hnd' : ((pre ++ post).map WriterTask.sn).Nodup := nodup_map_remove hnd_hw
    have hdeq' : match s.deqPhase with
        | .idle | .starting => s.hdAlive = true ∧ s.hdLocked = false
        | .tookHd hp => s.hdAlive = true ∧ s.hdLocked = true ∧ hp = s.hdPtr
        | .tookHpNil hp =>
            s.hdAlive = true ∧ s.hdLocked = true ∧ hp = s.hdPtr ∧
            (hp < s.tlPtr → ∃ w ∈ pre ++ post, w.sn = hp)
        | .tookHpNext hp val lh =>
            s.hdAlive = true ∧ s.hdLocked = true ∧ hp = s.hdPtr ∧
            hp < s.tlPtr ∧ lh = hp + 1 ∧ s.enqLog[hp]? = some val ∧
            (∀ w ∈ pre ++ post, w.sn ≠ hp)
        | .dropped => s.hdAlive = false ∧ s.hdLocked = false := by
      cases hdp : s.deqPhase <;> rw [hdp] at hdeq <;> dsimp only at hdeq ⊢
      · exact hdeq
      · exact hdeq
      · exact hdeq
      · rcases hdeq with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, h3, fun hlt => ?_⟩
        rcases h4 hlt with ⟨w, hwm, hwsn⟩
        rw [hw] at hwm
        rcases List.mem_append.1 hwm with h1' | h2'
        · exact ⟨w, by simp [h1'], hwsn⟩
        · rcases List.mem_cons.1 h2' with rfl | h3'
          · obtain ⟨_, _, _, _, _, hdisj_sn, _⟩ := hcells sn (by omega)
            dsimp only at hwsn
            have hdp_sn : s.deqPhase = .tookHpNil sn := hwsn ▸ hdp
            exact absurd hdp_sn (hdisj_sn _ hmem_old rfl rfl).1
          · exact ⟨w, by simp [h3'], hwsn⟩
      · rcases hdeq with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact ⟨h1, h2, h3, h4, h5, h6, fun w hwm => h7 w (by
          rw [hw]; rcases List.mem_append.1 hwm with h' | h' <;> simp [h'])⟩
      · exact hdeq
    refine ⟨hht, htl, hhd, hpref, henq, hdeq', hnd', ?_, ?_, ?_⟩
    · intro w hwm
      exact hwinfo w (by rw [hw]; rcases List.mem_append.1 hwm with h' | h' <;> simp [h'])
    · intro c hge
      dsimp only at hge
      have hne : c ≠ sn := by omega
      simp [hne, hnoneHi c hge]
    · intro c hlt
      by_cases hcsn : c = sn
      · subst c
        obtain ⟨pay, rc', hcell', hrc', _, hdisj', _⟩ := hcells sn hlt
        rw [hc] at hcell'; injection hcell' with hceq; injection hceq with _ hrcEq
        have hdisj_sn := hdisj' _ hmem_old rfl rfl
        have hlr : liveRefs
            { s with
              heap := s.heap.set sn ⟨some (.next v nn), rc - 1⟩,
              writers := pre ++ post } sn + 1 = liveRefs s sn := by
          dsimp only [liveRefs]
          rw [hw, countP_append_remove (fun w => w.sn == sn) pre post ⟨sn, v, nn, true⟩,
              countP_append_remove (fun w => w.nn == sn) pre post ⟨sn, v, nn, true⟩]
          have hnn_ne : (nn == sn) = false := beq_false_of_ne (by omega)
          by_cases hgt : sn > 0
          · simp [hgt, hnn_ne, show sn - 1 ≠ sn by omega]
            omega
          · simp [hgt, hnn_ne]
            omega
        refine ⟨some (.next v nn), rc - 1, by simp, by omega, ?_, ?_, ?_⟩
        · constructor
          · intro h; cases h
          · rintro (⟨w, hwm, hwsn, _⟩ | hnil | ⟨val, lh, hnxt⟩)
            · exact absurd hwsn (mem_pre_post_ne_sn hnd_hw hwm)
            · exact absurd hnil hdisj_sn.1
            · exact absurd hnxt (hdisj_sn.2 val lh)
        · intro w hwm hwsn; exact absurd hwsn (mem_pre_post_ne_sn hnd_hw hwm)
        · intro node hnode
          injection hnode with hne; subst hne
          refine ⟨fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
            fun _ _ => ⟨fun hex => ?_, fun _ => ?_⟩⟩
          · rcases hex with ⟨w, hwm, hwsn⟩
            exact absurd hwsn (mem_pre_post_ne_sn hnd_hw hwm)
          · have hpair : ∃ val, LNodeVal.next v nn = .next val (sn + 1) ∧
                s.enqLog[sn]? = some val :=
              ⟨v, by rw [hsn_info.2.1], hsn_info.2.2.1⟩
            exact ⟨fun _ => hpair, Or.inr hpair⟩
      · obtain ⟨pay, rc', hcell', hrc', hlk', hdisj', hpay'⟩ := hcells c hlt
        have hlr : liveRefs
            { s with
              heap := s.heap.set sn ⟨some (.next v nn), rc - 1⟩,
              writers := pre ++ post } c = liveRefs s c := by
          dsimp only [liveRefs]
          rw [hw, countP_append_remove (fun w => w.sn == c) pre post ⟨sn, v, nn, true⟩,
              countP_append_remove (fun w => w.nn == c) pre post ⟨sn, v, nn, true⟩]
          have hsn_ne : (sn == c) = false := beq_false_of_ne (Ne.symm hcsn)
          by_cases hcnn : c = nn
          · subst c
            have hpos_nn : nn > 0 := by omega
            have hsub : nn - 1 = sn := by omega
            simp [hsn_ne, hpos_nn, hsub, hc]
            omega
          · have hnn_ne : (nn == c) = false := beq_false_of_ne (Ne.symm hcnn)
            by_cases hgt : c > 0
            · simp [hgt, hsn_ne, hnn_ne, show c - 1 ≠ sn by omega]
            · simp [hgt, hsn_ne, hnn_ne]
        refine ⟨pay, rc', by simp [hcsn, hcell'],
          by rw [hlr]; exact hrc', ?_, ?_, ?_⟩
        · rw [hlk']
          constructor
          · rintro (⟨w, hwm, hwsn, hwlk⟩ | h)
            · rw [hw] at hwm
              rcases List.mem_append.1 hwm with h1' | h2'
              · exact Or.inl ⟨w, by simp [h1'], hwsn, hwlk⟩
              · rcases List.mem_cons.1 h2' with rfl | h3'
                · exact absurd hwsn.symm hcsn
                · exact Or.inl ⟨w, by simp [h3'], hwsn, hwlk⟩
            · exact Or.inr h
          · rintro (⟨w, hwm, hwsn, hwlk⟩ | h)
            · exact Or.inl ⟨w, by rw [hw]; rcases List.mem_append.1 hwm with h' | h' <;>
                simp [h'], hwsn, hwlk⟩
            · exact Or.inr h
        · intro w hwm hwsn hwlk
          exact hdisj' w (by rw [hw]; rcases List.mem_append.1 hwm with h' | h' <;>
            simp [h']) hwsn hwlk
        · intro node hnode
          rcases hpay' node hnode with ⟨h1, h2, h3⟩
          refine ⟨h1, h2, fun hge hlt' => ⟨fun hex => ?_, fun hno => ?_⟩⟩
          · rcases hex with ⟨w, hwm, hwsn⟩
            exact (h3 hge hlt').1 ⟨w, by rw [hw]; rcases List.mem_append.1 hwm with h' | h' <;>
              simp [h'], hwsn⟩
          · refine (h3 hge hlt').2 fun w hwm => ?_
            rw [hw] at hwm
            rcases List.mem_append.1 hwm with h1' | h2'
            · exact hno w (by simp [h1'])
            · rcases List.mem_cons.1 h2' with rfl | h3'
              · exact Ne.symm hcsn
              · exact hno w (by simp [h3'])
  | deqInvoke hph halive =>
    rw [hph] at hdeq
    refine ⟨hht, htl, hhd, hpref, henq, hdeq, hnd, hwinfo, hnoneHi, ?_⟩
    intro c hc
    obtain ⟨pay, rc, hcell, hrc, hlk, hdisj, hpay⟩ := hcells c hc
    have hlr : liveRefs { s with deqPhase := .starting } c = liveRefs s c := by
      dsimp only [liveRefs]; rw [hph]
    refine ⟨pay, rc, hcell, by rw [hlr]; exact hrc, ?_, ?_, hpay⟩
    · rw [hlk, hph]; simp
    · intro w hw hwsn hwlk; simp
  | deqTakeHd hph halive hunl =>
    rw [hph] at hdeq
    refine ⟨hht, htl, hhd, hpref, henq, ⟨halive, rfl, rfl⟩, hnd, hwinfo, hnoneHi, ?_⟩
    intro c hc
    obtain ⟨pay, rc, hcell, hrc, hlk, hdisj, hpay⟩ := hcells c hc
    have hlr : liveRefs { s with hdLocked := true, deqPhase := .tookHd s.hdPtr } c =
        liveRefs s c := by
      dsimp only [liveRefs]; rw [hph]
    refine ⟨pay, rc, hcell, by rw [hlr]; exact hrc, ?_, ?_, hpay⟩
    · rw [hlk, hph]; simp
    · intro w hw hwsn hwlk; simp
  | deqTakeHpNil hp rc hph hc =>
    rw [hph] at hdeq
    rcases hdeq with ⟨halive, hlk_hd, hpeq⟩
    have hhp_lt : hp < s.nextAddr := by omega
    obtain ⟨pay0, rc0, hcell0, hrc0, hlk0, _, hpay0⟩ := hcells hp hhp_lt
    rw [hc] at hcell0; injection hcell0 with hceq; injection hceq with hpayEq hrcEq
    have hno_wlk : ∀ w ∈ s.writers, w.sn = hp → w.locked = false := by
      intro w hw hwsn
      by_contra hne
      have ht : w.locked = true := by
        cases h' : w.locked with | true => rfl | false => exact absurd h' hne
      have := hlk0.2 (Or.inl ⟨w, hw, hwsn, ht⟩)
      rw [← hpayEq] at this; cases this
    have hnil_has_writer : hp < s.tlPtr → ∃ w ∈ s.writers, w.sn = hp := by
      intro hlt_tl
      by_contra hnow
      push Not at hnow
      obtain ⟨val, hnxt, _⟩ := ((hpay0 .nil hpayEq.symm).2.2 (by omega) hlt_tl).2 hnow |>.1 halive
      cases hnxt
    refine ⟨hht, htl, hhd, hpref, henq, ⟨halive, hlk_hd, hpeq, hnil_has_writer⟩,
      hnd, hwinfo, ?_, ?_⟩
    · intro c hge
      dsimp only at hge
      have hne : c ≠ hp := by omega
      simp [hne, hnoneHi c hge]
    · intro c hlt
      dsimp only at hlt
      have hlr : liveRefs
          { s with
            heap := s.heap.set hp ⟨none, rc⟩,
            deqPhase := .tookHpNil hp } c = liveRefs s c := by
        have h1 : liveRefs
            { s with
              heap := s.heap.set hp ⟨none, rc⟩,
              deqPhase := .tookHpNil hp } c =
            liveRefs { s with heap := s.heap.set hp ⟨none, rc⟩ } c := by
          dsimp only [liveRefs]; rw [hph]
        rw [h1]
        exact liveRefs_set_self_same_kind s hp c ⟨some .nil, rc⟩ ⟨none, rc⟩ hc rfl
      by_cases hchp : c = hp
      · subst c
        refine ⟨none, rc, by simp, by rw [hlr, hrcEq]; exact hrc0, ?_, ?_,
          fun _ h => by cases h⟩
        · simp
        · intro w hw hwsn hwlk
          have := hno_wlk w hw hwsn; rw [hwlk] at this; cases this
      · obtain ⟨pay, rc', hcell', hrc', hlk', hdisj', hpay'⟩ := hcells c hlt
        refine ⟨pay, rc', by simp [hchp, hcell'],
          by rw [hlr]; exact hrc', ?_, ?_, hpay'⟩
        · rw [hlk', hph]; simp [Ne.symm hchp]
        · intro w hw hwsn hwlk; simp [Ne.symm hchp]
  | deqReturnNone hp rc hph hc =>
    rw [hph] at hdeq
    rcases hdeq with ⟨halive, _, hpeq, hnil_w⟩
    have hhp_lt : hp < s.nextAddr := by omega
    obtain ⟨pay0, rc0, hcell0, hrc0, _, hdisj0, _⟩ := hcells hp hhp_lt
    rw [hc] at hcell0; injection hcell0 with hceq; injection hceq with _ hrcEq
    refine ⟨hht, htl, hhd, hpref, henq, ⟨halive, rfl⟩, hnd, hwinfo, ?_, ?_⟩
    · intro c hge
      dsimp only at hge
      have hne : c ≠ hp := by omega
      simp [hne, hnoneHi c hge]
    · intro c hlt
      dsimp only at hlt
      have hlr : liveRefs
          { s with
            heap := s.heap.set hp ⟨some .nil, rc⟩,
            hdLocked := false, deqPhase := .idle } c = liveRefs s c := by
        have h1 : liveRefs
            { s with
              heap := s.heap.set hp ⟨some .nil, rc⟩,
              hdLocked := false, deqPhase := .idle } c =
            liveRefs { s with heap := s.heap.set hp ⟨some .nil, rc⟩ } c := by
          dsimp only [liveRefs]; rw [hph]
        rw [h1]
        exact liveRefs_set_self_same_kind s hp c ⟨none, rc⟩ ⟨some .nil, rc⟩ hc rfl
      by_cases hchp : c = hp
      · subst c
        refine ⟨some .nil, rc, by simp, by rw [hlr, hrcEq]; exact hrc0, ?_,
          fun _ _ _ _ => by simp, ?_⟩
        · constructor
          · intro h; cases h
          · rintro (⟨w, hw, hwsn, hwlk⟩ | h1 | ⟨_, _, h2⟩)
            · exact absurd hph (hdisj0 w hw hwsn hwlk).1
            · cases h1
            · cases h2
        · intro node hnode
          injection hnode with hnil; subst hnil
          refine ⟨fun _ => rfl, fun _ => rfl, fun _ hlt' => ⟨fun _ => rfl, fun hno => ?_⟩⟩
          rcases hnil_w hlt' with ⟨w, hw, hwsn⟩
          exact absurd hwsn (hno w hw)
      · obtain ⟨pay, rc', hcell', hrc', hlk', hdisj', hpay'⟩ := hcells c hlt
        refine ⟨pay, rc', by simp [hchp, hcell'],
          by rw [hlr]; exact hrc', ?_, fun _ _ _ _ => by simp, hpay'⟩
        rw [hlk', hph]; simp [Ne.symm hchp]
  | deqTakeHpNext hp lh val rc hph hc =>
    rw [hph] at hdeq
    rcases hdeq with ⟨halive, hlk_hd, hpeq⟩
    have hhp_lt : hp < s.nextAddr := by omega
    obtain ⟨pay0, rc0, hcell0, hrc0, hlk0, _, hpay0⟩ := hcells hp hhp_lt
    rw [hc] at hcell0; injection hcell0 with hceq; injection hceq with hpayEq hrcEq
    have hpay_hp := hpay0 (.next val lh) hpayEq.symm
    have hhp_lt_tl : hp < s.tlPtr := by
      by_contra hge; have := hpay_hp.2.1 (by omega); cases this
    have hno_w_hp : ∀ w ∈ s.writers, w.sn ≠ hp := by
      intro w hw hwsn
      have := (hpay_hp.2.2 (by omega) hhp_lt_tl).1 ⟨w, hw, hwsn⟩
      cases this
    obtain ⟨val', hnextEq, hgetEq⟩ :=
      ((hpay_hp.2.2 (by omega) hhp_lt_tl).2 hno_w_hp).1 halive
    injection hnextEq with hvalEq hlhEq
    subst hvalEq; subst hlhEq
    refine ⟨hht, htl, hhd, hpref, henq,
      ⟨halive, hlk_hd, hpeq, hhp_lt_tl, rfl, hgetEq, hno_w_hp⟩, hnd, hwinfo, ?_, ?_⟩
    · intro c hge
      dsimp only at hge
      have hne : c ≠ hp := by omega
      simp [hne, hnoneHi c hge]
    · intro c hlt
      dsimp only at hlt
      have hlr : liveRefs
          { s with
            heap := s.heap.set hp ⟨none, rc⟩,
            deqPhase := .tookHpNext hp val (hp + 1) } c = liveRefs s c := by
        dsimp only [liveRefs]
        rw [hph]
        by_cases hc1 : c = hp + 1
        · subst c
          have hpos : hp + 1 > 0 := by omega
          have hsub : hp + 1 - 1 = hp := by omega
          simp [hpos, hsub, hc]
          omega
        · have hne1 : hp + 1 ≠ c := Ne.symm hc1
          simp only [hne1, ↓reduceIte]
          congr 1
          split_ifs with hgt
          · simp [show c - 1 ≠ hp by omega]
          · rfl
      by_cases hchp : c = hp
      · subst c
        refine ⟨none, rc, by simp, by rw [hlr, hrcEq]; exact hrc0, ?_, ?_,
          fun _ h => by cases h⟩
        · simp only [true_iff]
          exact Or.inr (Or.inr ⟨val, hp + 1, rfl⟩)
        · intro w hw hwsn; exact absurd hwsn (hno_w_hp w hw)
      · obtain ⟨pay, rc', hcell', hrc', hlk', hdisj', hpay'⟩ := hcells c hlt
        refine ⟨pay, rc', by simp [hchp, hcell'],
          by rw [hlr]; exact hrc', ?_, ?_, hpay'⟩
        · rw [hlk', hph]; simp [Ne.symm hchp]
        · intro w hw hwsn hwlk; simp [Ne.symm hchp]
  | deqReturnSome hp lh val rc hph hc hpos =>
    rw [hph] at hdeq
    rcases hdeq with ⟨halive, _, hpeq, hhp_lt_tl, hlhEq, hgetEq, hno_w_hp⟩
    have hhp_lt : hp < s.nextAddr := by omega
    obtain ⟨pay0, rc0, hcell0, hrc0, _, hdisj0, _⟩ := hcells hp hhp_lt
    rw [hc] at hcell0; injection hcell0 with hceq; injection hceq with _ hrcEq
    have hpref' : s.deqLog ++ [val] = s.enqLog.take (s.deqLog ++ [val]).length := by
      have hlen : (s.deqLog ++ [val]).length = s.deqLog.length + 1 := by simp
      rw [hlen, List.take_add_one, ← hpref, ← hhd, ← hpeq, hgetEq]
      simp
    refine ⟨by dsimp only; omega, htl, by dsimp only; simp [hhd, hlhEq, hpeq], hpref', henq,
      ⟨halive, rfl⟩, hnd, ?_, ?_, ?_⟩
    · intro w hw
      dsimp only at hw ⊢
      rcases hwinfo w hw with ⟨h1, h2, h3, h4⟩
      have hne : w.sn ≠ hp := hno_w_hp w hw
      exact ⟨h1, h2, h3, by omega⟩
    · intro c hge
      dsimp only at hge
      have hne : c ≠ hp := by omega
      simp [hne, hnoneHi c hge]
    · intro c hlt
      dsimp only at hlt
      by_cases hchp : c = hp
      · subst c
        have hlr : liveRefs
            { s with
              heap := s.heap.set hp ⟨some .nil, rc - 1⟩,
              hdPtr := lh, hdLocked := false, deqPhase := .idle, deqLog := s.deqLog ++ [val] } hp +
            1 = liveRefs s hp := by
          dsimp only [liveRefs]
          rw [hph]
          have hne_lh : lh ≠ hp := by omega
          by_cases hgt : hp > 0
          · have hne_prev : hp - 1 ≠ hp := by omega
            simp only [halive, hpeq.symm, hne_lh, ↓reduceIte, and_self, and_false,
              hgt, LListHeap.set_of_ne _ _ hne_prev]
            omega
          · simp only [halive, hpeq.symm, hne_lh, ↓reduceIte, and_self, and_false, hgt]
            omega
        refine ⟨some .nil, rc - 1, by simp, by omega, ?_,
          fun _ _ _ _ => by simp, ?_⟩
        · constructor
          · intro h; cases h
          · rintro (⟨w, hw, hwsn, _⟩ | h1 | ⟨_, _, h2⟩)
            · exact absurd hwsn (hno_w_hp w hw)
            · cases h1
            · cases h2
        · intro node hnode
          injection hnode with hnil; subst hnil
          exact ⟨fun _ => rfl, fun _ => rfl, fun hge _ => by dsimp only at hge; omega⟩
      · obtain ⟨pay, rc', hcell', hrc', hlk', hdisj', hpay'⟩ := hcells c hlt
        have hlr : liveRefs
            { s with
              heap := s.heap.set hp ⟨some .nil, rc - 1⟩,
              hdPtr := lh, hdLocked := false, deqPhase := .idle, deqLog := s.deqLog ++ [val] } c =
            liveRefs s c := by
          dsimp only [liveRefs]
          rw [hph]
          by_cases hclh : c = lh
          · subst c
            by_cases hgt : lh > 0
            · have hsub : lh - 1 = hp := by omega
              simp [hgt, hsub, halive, show s.hdPtr ≠ lh by omega, hc]
              omega
            · omega
          · by_cases hgt : c > 0
            · have hne_cp : c - 1 ≠ hp := by omega
              simp [hgt, halive, show s.hdPtr ≠ c by omega, Ne.symm hclh, hne_cp]
            · simp [hgt, halive, show s.hdPtr ≠ c by omega, Ne.symm hclh]
        refine ⟨pay, rc', by simp [hchp, hcell'],
          by rw [hlr]; exact hrc', ?_, fun _ _ _ _ => by simp, ?_⟩
        · rw [hlk', hph]; simp [Ne.symm hchp]
        · intro node hnode
          rcases hpay' node hnode with ⟨hlo, hhi, hmid⟩
          refine ⟨fun hlt_lh => hlo (by
            dsimp only at hlt_lh
            rw [hlhEq] at hlt_lh
            rw [← hpeq]
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hlt_lh) hchp),
            hhi, fun hge hlt' => hmid (by dsimp only at hge; clear hcells hwinfo; omega) hlt'⟩
  | enqDrop p rc hph halive hunl hc hpos =>
    rw [hph] at henq
    rcases henq with ⟨_, _, hna⟩
    have htl_lt : s.tlPtr < s.nextAddr := by omega
    obtain ⟨pay0, rc0, hcell0, hrc0, hlk0, hdisj0, hpay0⟩ := hcells s.tlPtr htl_lt
    rw [hc] at hcell0; injection hcell0 with hceq; injection hceq with hpayEq hrcEq
    refine ⟨hht, htl, hhd, hpref, ⟨rfl, hunl, hna⟩, hdeq, hnd, hwinfo, ?_, ?_⟩
    · intro c hge
      dsimp only at hge
      have hne : c ≠ s.tlPtr := by omega
      simp [hne, hnoneHi c hge]
    · intro c hlt
      dsimp only at hlt
      by_cases hctl : c = s.tlPtr
      · subst c
        have hlr : liveRefs
            { s with
              heap := s.heap.set s.tlPtr ⟨p, rc - 1⟩,
              tlAlive := false, enqPhase := .dropped } s.tlPtr + 1 = liveRefs s s.tlPtr := by
          have h1 : liveRefs
              { s with
                heap := s.heap.set s.tlPtr ⟨p, rc - 1⟩,
                tlAlive := false, enqPhase := .dropped } s.tlPtr + 1 =
              liveRefs { s with heap := s.heap.set s.tlPtr ⟨p, rc - 1⟩ } s.tlPtr := by
            dsimp only [liveRefs]; rw [hph]; simp [halive]; omega
          rw [h1]
          exact liveRefs_set_self_same_kind s s.tlPtr s.tlPtr ⟨p, rc⟩ ⟨p, rc - 1⟩ hc rfl
        refine ⟨p, rc - 1, by simp, by omega,
          by rw [hpayEq]; exact hlk0, hdisj0, by rw [hpayEq]; exact hpay0⟩
      · obtain ⟨pay, rc', hcell', hrc', hlk', hdisj', hpay'⟩ := hcells c hlt
        have hlr : liveRefs
            { s with
              heap := s.heap.set s.tlPtr ⟨p, rc - 1⟩,
              tlAlive := false, enqPhase := .dropped } c = liveRefs s c := by
          have h1 : liveRefs
              { s with
                heap := s.heap.set s.tlPtr ⟨p, rc - 1⟩,
                tlAlive := false, enqPhase := .dropped } c =
              liveRefs { s with heap := s.heap.set s.tlPtr ⟨p, rc - 1⟩ } c := by
            dsimp only [liveRefs]; rw [hph]; simp [Ne.symm hctl]
          rw [h1]
          exact liveRefs_set_self_same_kind s s.tlPtr c ⟨p, rc⟩ ⟨p, rc - 1⟩ hc rfl
        exact ⟨pay, rc', by simp [hctl, hcell'],
          by rw [hlr]; exact hrc', hlk', hdisj', hpay'⟩
  | deqDrop p rc hph halive hunl hc hpos =>
    rw [hph] at hdeq
    have hhd_lt : s.hdPtr < s.nextAddr := by omega
    obtain ⟨pay0, rc0, hcell0, hrc0, hlk0, hdisj0, hpay0⟩ := hcells s.hdPtr hhd_lt
    rw [hc] at hcell0; injection hcell0 with hceq; injection hceq with hpayEq hrcEq
    refine ⟨hht, htl, hhd, hpref, henq, ⟨rfl, hunl⟩, hnd, hwinfo, ?_, ?_⟩
    · intro c hge
      dsimp only at hge
      have hne : c ≠ s.hdPtr := by omega
      simp [hne, hnoneHi c hge]
    · intro c hlt
      dsimp only at hlt
      by_cases hchd : c = s.hdPtr
      · subst c
        have hlr : liveRefs
            { s with
              heap := s.heap.set s.hdPtr ⟨p, rc - 1⟩,
              hdAlive := false, deqPhase := .dropped } s.hdPtr + 1 = liveRefs s s.hdPtr := by
          have h1 : liveRefs
              { s with
                heap := s.heap.set s.hdPtr ⟨p, rc - 1⟩,
                hdAlive := false, deqPhase := .dropped } s.hdPtr + 1 =
              liveRefs { s with heap := s.heap.set s.hdPtr ⟨p, rc - 1⟩ } s.hdPtr := by
            dsimp only [liveRefs]; rw [hph]; simp [halive]; omega
          rw [h1]
          exact liveRefs_set_self_same_kind s s.hdPtr s.hdPtr ⟨p, rc⟩ ⟨p, rc - 1⟩ hc rfl
        refine ⟨p, rc - 1, by simp, by omega, ?_, fun _ _ _ _ => by simp, ?_⟩
        · rw [hpayEq, hlk0, hph]; simp
        · intro node hnode
          rcases hpay0 node (hpayEq.symm.trans hnode) with ⟨hlo, hhi, hmid⟩
          refine ⟨hlo, hhi, fun hge hlt' => ⟨(hmid hge hlt').1, fun hno =>
            ⟨(fun hf => nomatch hf), ((hmid hge hlt').2 hno).2⟩⟩⟩
      · obtain ⟨pay, rc', hcell', hrc', hlk', hdisj', hpay'⟩ := hcells c hlt
        have hlr : liveRefs
            { s with
              heap := s.heap.set s.hdPtr ⟨p, rc - 1⟩,
              hdAlive := false, deqPhase := .dropped } c = liveRefs s c := by
          have h1 : liveRefs
              { s with
                heap := s.heap.set s.hdPtr ⟨p, rc - 1⟩,
                hdAlive := false, deqPhase := .dropped } c =
              liveRefs { s with heap := s.heap.set s.hdPtr ⟨p, rc - 1⟩ } c := by
            dsimp only [liveRefs]; rw [hph]; simp [Ne.symm hchd]
          rw [h1]
          exact liveRefs_set_self_same_kind s s.hdPtr c ⟨p, rc⟩ ⟨p, rc - 1⟩ hc rfl
        refine ⟨pay, rc', by simp [hchd, hcell'],
          by rw [hlr]; exact hrc', ?_, fun _ _ _ _ => by simp, ?_⟩
        · rw [hlk', hph]; simp
        · intro node hnode
          rcases hpay' node hnode with ⟨hlo, hhi, hmid⟩
          refine ⟨hlo, hhi, fun hge hlt' => ⟨(hmid hge hlt').1, fun hno =>
            ⟨(fun hf => nomatch hf), ((hmid hge hlt').2 hno).2⟩⟩⟩
  | gcDispose c nxt val p rc hc hnxt hpos hne =>
    have hc_lt : c < s.nextAddr := by
      by_contra hge; have := hnoneHi c (by omega); rw [hc] at this; cases this
    obtain ⟨payc, rcc, hcellc, hrcc, hlkc, hdisjc, hpayc⟩ := hcells c hc_lt
    rw [hc] at hcellc; injection hcellc with hceq; injection hceq with hpaycEq hrccEq
    have hpay_c := hpayc (.next val nxt) hpaycEq.symm
    have hc_ge_hd : s.hdPtr ≤ c := by
      by_contra hlt; have := hpay_c.1 (by omega); cases this
    have hc_lt_tl : c < s.tlPtr := by
      by_contra hge; have := hpay_c.2.1 (by omega); cases this
    have hhdF : s.hdAlive = false := by
      by_contra hne_al
      have hal : s.hdAlive = true := by
        cases h' : s.hdAlive with | true => rfl | false => exact absurd h' hne_al
      have hpos_lr := queue_hdAlive_liveRefs_pos s hfullInv hal c hc_ge_hd hc_lt
      omega
    have hnow_c : ∀ w ∈ s.writers, w.sn ≠ c := by
      intro w hw hwsn
      have := (hpay_c.2.2 hc_ge_hd hc_lt_tl).1 ⟨w, hw, hwsn⟩
      cases this
    have hnxtEq : nxt = c + 1 := by
      rcases ((hpay_c.2.2 hc_ge_hd hc_lt_tl).2 hnow_c).2 with h1 | ⟨val', h2, _⟩
      · cases h1
      · injection h2
    subst hnxtEq
    have hnxt_lt : c + 1 < s.nextAddr := by omega
    let hp' : LListHeap ℤ := (s.heap.set c ⟨some .nil, 0⟩).set (c + 1) ⟨p, rc - 1⟩
    refine ⟨hht, htl, hhd, hpref, henq, hdeq, hnd, hwinfo, ?_, ?_⟩
    · intro k hge
      dsimp only at hge
      have h1 : k ≠ c + 1 := by omega
      have h2 : k ≠ c := by omega
      simp [h1, h2, hnoneHi k hge]
    · intro k hlt
      dsimp only at hlt
      by_cases hk1 : k = c + 1
      · subst k
        obtain ⟨payn, rcn, hcelln, hrcn, hlkn, hdisjn, hpayn⟩ := hcells (c + 1) hlt
        rw [hnxt] at hcelln; injection hcelln with hneq; injection hneq with hpEq hrcnEq
        have hlr : liveRefs { s with heap := hp' } (c + 1) + 1 = liveRefs s (c + 1) := by
          dsimp only [liveRefs, hp']
          have hpos1 : c + 1 > 0 := by omega
          have hsub1 : c + 1 - 1 = c := by omega
          simp [hpos1, hsub1, hc]
        refine ⟨p, rc - 1, by simp,
          by exact (by omega : rc - 1 = liveRefs { s with heap := hp' } (c + 1)),
          by rw [hpEq]; exact hlkn, hdisjn, by rw [hpEq]; exact hpayn⟩
      · by_cases hkc : k = c
        · subst k
          have hlr : liveRefs { s with heap := hp' } c = liveRefs s c := by
            dsimp only [liveRefs, hp']
            congr 1
            split_ifs with hpos_c
            · have hne2 : c - 1 ≠ c := by omega
              simp [hne2]
            · rfl
          refine ⟨some .nil, 0, by simp, by rw [hlr, hrccEq]; exact hrcc,
            ?_, hdisjc, ?_⟩
          · constructor
            · intro h; cases h
            · intro h; have := hlkc.2 h; rw [← hpaycEq] at this; cases this
          · intro node hnode
            injection hnode with hnil; subst hnil
            exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => ⟨fun _ => rfl, fun _ =>
              ⟨fun hal => (by rw [hhdF] at hal; cases hal), Or.inl rfl⟩⟩⟩
        · obtain ⟨payk, rck, hcellk, hrck, hlkk, hdisjk, hpayk⟩ := hcells k hlt
          have hlr : liveRefs { s with heap := hp' } k = liveRefs s k := by
            dsimp only [liveRefs, hp']
            congr 1
            split_ifs with hpos_k
            · by_cases hkm1 : k - 1 = c + 1
              · rw [hkm1]
                simp only [LListHeap.set_self, hnxt]
                cases p with
                | none => rfl
                | some v => cases v <;> rfl
              · have hne2 : k - 1 ≠ c := by omega
                simp [hkm1, hne2]
            · rfl
          exact ⟨payk, rck,
            by simp [hk1, hkc, hcellk],
            by rw [hlr]; exact hrck, hlkk, hdisjk, hpayk⟩

/-- Initial heap lookup at sentinel address `0`. -/
@[simp]
theorem lqueueInit_heap_zero : lqueueInit.heap 0 = some ⟨some .nil, 2⟩ := rfl

/-- Any pending writer task contributes at least one live reference to its target cell `w.sn`. -/
theorem liveRefs_pos_of_mem_writers {s : QueueState} {w : WriterTask} (hw : w ∈ s.writers) :
    liveRefs s w.sn ≥ 1 := by
  have hcnt : 0 < s.writers.countP (fun u => u.sn == w.sn) := by
    rw [List.countP_pos_iff]; exact ⟨w, hw, by simp⟩
  dsimp only [liveRefs]; omega

/-- When `DeqI` is alive, `hdPtr` holds at least one live reference. -/
theorem liveRefs_pos_of_hdAlive {s : QueueState} (halive : s.hdAlive = true) :
    liveRefs s s.hdPtr ≥ 1 := by
  dsimp only [liveRefs]; simp only [halive, and_self, ↓reduceIte]; omega

/-- A `#Next` pointer from cell `k` to `k + 1` adds at least one live reference to `k + 1`. -/
theorem liveRefs_pos_of_pred_next {s : QueueState} {k rc : ℕ} {val : ℤ}
    (hc : s.heap k = some ⟨some (.next val (k + 1)), rc⟩) : liveRefs s (k + 1) ≥ 1 := by
  dsimp only [liveRefs]
  have hpos : k + 1 > 0 := by omega
  have hsub : k + 1 - 1 = k := by omega
  simp only [hpos, hsub, ↓reduceIte, hc]; omega

/-- When both endpoints are dropped, no writers remain, and any predecessor cell holds `#Nil`,
`liveRefs s k = 0`. -/
theorem liveRefs_eq_zero_of_dropped {s : QueueState} {k : ℕ}
    (hhd : s.hdAlive = false) (htl : s.tlAlive = false)
    (hdp : s.deqPhase = .dropped) (hep : s.enqPhase = .dropped) (hws : s.writers = [])
    (hpred : k > 0 → s.heap (k - 1) = some ⟨some .nil, 0⟩) : liveRefs s k = 0 := by
  dsimp only [liveRefs]; rw [hhd, htl, hdp, hep, hws]
  by_cases hpos : k > 0
  · simp [hpos, hpred hpos]
  · simp [hpos]

/-- `QueueInv` is a multi-step invariant of `queueLTS`. -/
theorem queue_inv_mtr : queueLTS.MTrInv QueueInv :=
  queueLTS.mtrInv_of_trInv queue_inv_tr

end Papers.arxiv_2505_20848
