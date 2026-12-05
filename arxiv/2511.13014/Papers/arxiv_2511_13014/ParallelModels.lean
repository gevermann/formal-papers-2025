module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Maximal Palindromes in
   MPC: Simple and Optimal", arXiv:2511.13014, https://arxiv.org/abs/2511.13014. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.FinRange

/-!
# Operational MPC and AMPC Models

Defines genuine, self-contained operational models for:

1. **Massively Parallel Computation (MPC)** (Section 1, `sec:intro`): synchronous rounds of
   local computation followed by all-to-all message routing across `M` machines (`Fin M`), with
   explicit per-machine state sizes, sent/received message word counts, local memory, total memory,
   and total local work.
2. **Adaptive MPC (AMPC)** (Section 1, `sec:intro`): extends MPC with a read-only distributed
   shared memory written at the end of round `r - 1` and queried adaptively during round `r` via
   explicit `AdaptiveProc` query trees.

## Main definitions

* `Papers.arxiv_2511_13014.MPCRound`, `MPCProtocol`, `RandomizedMPCProtocol`.
* `Papers.arxiv_2511_13014.AdaptiveProc`, `AMPCRound`, `AMPCProtocol`, `RandomizedAMPCProtocol`.

## Main results

* `Papers.arxiv_2511_13014.MPCRound.sum_recvWords_eq_sum_sentWords`: conservation of message
  volume across an MPC round.
* `Papers.arxiv_2511_13014.maxTotalMemRounds_le_mul_maxLocalMemRounds`: total MPC memory
  bounded by `M` times peak local memory.
* `Papers.arxiv_2511_13014.applySharedWrites_of_mem_nodup`: exact lookup semantics for
  disjoint shared-memory writes in AMPC.
-/

public section

namespace Papers.arxiv_2511_13014

/-! ### Part 1: Operational MPC Model -/

/-- A single synchronous round of an MPC protocol on `M` machines (`Fin M`).
Each machine `x` runs `localStep x (st x)` on its own local state, producing an intermediate state,
a list of addressed outgoing messages `(dest, payload)`, and its local computation step count.
All messages addressed to `y` are then delivered in `inbox` and integrated by `recvStep y`. -/
structure MPCRound (M : ℕ) (State Msg : Type*) where
  /-- Local pre-communication computation: `(postCompState, outgoingMsgs, compSteps)`. -/
  localStep : Fin M → State → State × List (Fin M × Msg) × ℕ
  /-- Local post-communication update integrating received `(src, payload)` messages:
  `(nextState, recvSteps)`. -/
  recvStep : Fin M → State → List (Fin M × Msg) → State × ℕ

/-- Outgoing messages emitted by machine `x` in round `r`. -/
@[expose] def MPCRound.outgoing {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (st : Fin M → State) (x : Fin M) : List (Fin M × Msg) :=
  (r.localStep x (st x)).2.1

/-- Messages delivered to machine `y` in round `r` from all machines `x : Fin M`. -/
@[expose] def MPCRound.inbox {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (st : Fin M → State) (y : Fin M) : List (Fin M × Msg) :=
  (List.finRange M).flatMap fun x =>
    ((r.outgoing st x).filter fun m => m.1 == y).map fun m => (x, m.2)

/-- One full synchronous MPC round transition on the machine state vector `st`. -/
@[expose] def MPCRound.step {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (st : Fin M → State) : Fin M → State :=
  fun y => (r.recvStep y (r.localStep y (st y)).1 (r.inbox st y)).1

/-- Total words sent by machine `x` in round `r`. -/
@[expose] def MPCRound.sentWords {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (msgWords : Msg → ℕ) (st : Fin M → State) (x : Fin M) : ℕ :=
  ((r.outgoing st x).map fun m => msgWords m.2).sum

/-- Total words received by machine `y` in round `r`. -/
@[expose] def MPCRound.recvWords {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (msgWords : Msg → ℕ) (st : Fin M → State) (y : Fin M) : ℕ :=
  ((r.inbox st y).map fun m => msgWords m.2).sum

/-- Peak local memory (in words) used by machine `x` during round `r`, covering pre-round state,
post-computation state, post-receive state, total sent words, and total received words. -/
@[expose] def MPCRound.localMem {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (stateWords : State → ℕ) (msgWords : Msg → ℕ)
    (st : Fin M → State) (x : Fin M) : ℕ :=
  max (stateWords (st x))
    (max (stateWords (r.localStep x (st x)).1)
      (max (stateWords (r.step st x))
        (max (r.sentWords msgWords st x) (r.recvWords msgWords st x))))

/-- Total local work (in elementary steps) performed by machine `x` during round `r`. -/
@[expose] def MPCRound.localWork {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (msgWords : Msg → ℕ) (st : Fin M → State) (x : Fin M) : ℕ :=
  (r.localStep x (st x)).2.2 +
    (r.recvStep x (r.localStep x (st x)).1 (r.inbox st x)).2 +
    r.sentWords msgWords st x + r.recvWords msgWords st x

/-- Characterization of outgoing messages in an MPC round. -/
theorem MPCRound.outgoing_eq {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (st : Fin M → State) (x : Fin M) :
    r.outgoing st x = (r.localStep x (st x)).2.1 := rfl

/-- Characterization of the delivered inbox in an MPC round. -/
theorem MPCRound.inbox_eq_flatMap {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (st : Fin M → State) (y : Fin M) :
    r.inbox st y =
      (List.finRange M).flatMap fun x =>
        ((r.outgoing st x).filter fun m => m.1 == y).map fun m => (x, m.2) := rfl

/-- Pointwise state transition of an MPC round. -/
theorem MPCRound.step_apply {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (st : Fin M → State) (y : Fin M) :
    r.step st y = (r.recvStep y (r.localStep y (st y)).1 (r.inbox st y)).1 := rfl

/-- Characterization of total words sent by a machine in an MPC round. -/
theorem MPCRound.sentWords_eq_sum {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (msgWords : Msg → ℕ) (st : Fin M → State) (x : Fin M) :
    r.sentWords msgWords st x = ((r.outgoing st x).map fun m => msgWords m.2).sum := rfl

/-- Characterization of total words received by a machine in an MPC round. -/
theorem MPCRound.recvWords_eq_sum {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (msgWords : Msg → ℕ) (st : Fin M → State) (y : Fin M) :
    r.recvWords msgWords st y = ((r.inbox st y).map fun m => msgWords m.2).sum := rfl

/-- If every machine emits no messages in an MPC round, every inbox is empty. -/
theorem MPCRound.inbox_eq_nil_of_outgoing_nil {M : ℕ} {State Msg : Type*}
    {r : MPCRound M State Msg} {st : Fin M → State}
    (h : ∀ x, r.outgoing st x = []) (y : Fin M) :
    r.inbox st y = [] := by
  rw [MPCRound.inbox_eq_flatMap]
  simp [h]

/-- Peak local memory characterization for an MPC round. -/
theorem MPCRound.localMem_eq {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (stateWords : State → ℕ) (msgWords : Msg → ℕ)
    (st : Fin M → State) (x : Fin M) :
    r.localMem stateWords msgWords st x =
      max (stateWords (st x))
        (max (stateWords (r.localStep x (st x)).1)
          (max (stateWords (r.step st x))
            (max (r.sentWords msgWords st x) (r.recvWords msgWords st x)))) := rfl

/-- Peak local memory bound for a single machine in an MPC round. -/
theorem MPCRound.localMem_le {M : ℕ} {State Msg : Type*}
    {r : MPCRound M State Msg} {stateWords : State → ℕ} {msgWords : Msg → ℕ}
    {st : Fin M → State} {x : Fin M} {B : ℕ}
    (h1 : stateWords (st x) ≤ B)
    (h2 : stateWords (r.localStep x (st x)).1 ≤ B)
    (h3 : stateWords (r.step st x) ≤ B)
    (h4 : r.sentWords msgWords st x ≤ B)
    (h5 : r.recvWords msgWords st x ≤ B) :
    r.localMem stateWords msgWords st x ≤ B :=
  max_le h1 (max_le h2 (max_le h3 (max_le h4 h5)))

/-- Local work characterization for an MPC round. -/
theorem MPCRound.localWork_eq {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (msgWords : Msg → ℕ) (st : Fin M → State) (x : Fin M) :
    r.localWork msgWords st x =
      (r.localStep x (st x)).2.2 +
        (r.recvStep x (r.localStep x (st x)).1 (r.inbox st x)).2 +
        r.sentWords msgWords st x + r.recvWords msgWords st x := rfl

/-- Conservation of message volume across a round: sum of received words equals sum of sent
words across all machines. -/
theorem MPCRound.sum_recvWords_eq_sum_sentWords {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (msgWords : Msg → ℕ) (st : Fin M → State) :
    ∑ y : Fin M, r.recvWords msgWords st y = ∑ x : Fin M, r.sentWords msgWords st x := by
  have h1 : ∀ y : Fin M,
      r.recvWords msgWords st y =
        ∑ x : Fin M,
          (((r.outgoing st x).filter fun m => m.1 == y).map fun m => msgWords m.2).sum := by
    intro y
    have hsum_flatMap : ∀ (l : List (Fin M)) (f : Fin M → List ℕ),
        (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
      intro l f
      induction l with
      | nil => rfl
      | cons a tl ih => simp [List.sum_append, ih]
    unfold MPCRound.recvWords MPCRound.inbox
    rw [List.map_flatMap, hsum_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [List.map_map]
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold MPCRound.sentWords
  generalize r.outgoing st x = l
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hsplit : ∀ y : Fin M,
        (((if (hd.1 == y) = true then hd :: tl.filter fun m => m.1 == y
          else tl.filter fun m => m.1 == y).map fun m => msgWords m.2).sum) =
        (if hd.1 = y then msgWords hd.2 else 0) +
          ((tl.filter fun m => m.1 == y).map fun m => msgWords m.2).sum := by
      intro y
      by_cases hy : hd.1 = y
      · simp [hy]
      · simp [hy]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih]
    simp

/-- A deterministic multi-round MPC protocol on `M` machines. -/
structure MPCProtocol (M : ℕ) (Input Output State Msg : Type*) where
  /-- Word-size measure on local machine states. -/
  stateWords : State → ℕ
  /-- Word-size measure on message payloads. -/
  msgWords : Msg → ℕ
  /-- Initial distribution of the input across the `M` machines. -/
  init : Input → Fin M → State
  /-- Sequence of synchronous MPC rounds. -/
  rounds : List (MPCRound M State Msg)
  /-- Extraction of the final output from the terminal machine states. -/
  collect : (Fin M → State) → Output

/-- Execute a list of MPC rounds starting from state vector `st`. -/
@[expose] def runMPCRounds {M : ℕ} {State Msg : Type*} :
    List (MPCRound M State Msg) → (Fin M → State) → (Fin M → State)
  | [], st => st
  | r :: rs, st => runMPCRounds rs (r.step st)

/-- Running zero MPC rounds leaves the state unchanged. -/
@[simp] theorem runMPCRounds_nil {M : ℕ} {State Msg : Type*} (st : Fin M → State) :
    runMPCRounds ([] : List (MPCRound M State Msg)) st = st := rfl

/-- Running a cons list of MPC rounds steps the head round first. -/
@[simp] theorem runMPCRounds_cons {M : ℕ} {State Msg : Type*}
    (r : MPCRound M State Msg) (rs : List (MPCRound M State Msg)) (st : Fin M → State) :
    runMPCRounds (r :: rs) st = runMPCRounds rs (r.step st) := rfl

/-- Append law for `runMPCRounds`. -/
theorem runMPCRounds_append {M : ℕ} {State Msg : Type*}
    (rs₁ rs₂ : List (MPCRound M State Msg)) (st : Fin M → State) :
    runMPCRounds (rs₁ ++ rs₂) st = runMPCRounds rs₂ (runMPCRounds rs₁ st) := by
  induction rs₁ generalizing st with
  | nil => rfl
  | cons r rs ih => exact ih (r.step st)

/-- Output produced by `P` on `inp`. -/
@[expose] def MPCProtocol.eval {M : ℕ} {Input Output State Msg : Type*}
    (P : MPCProtocol M Input Output State Msg) (inp : Input) : Output :=
  P.collect (runMPCRounds P.rounds (P.init inp))

/-- Output equation for `MPCProtocol.eval`. -/
theorem MPCProtocol.eval_eq {M : ℕ} {Input Output State Msg : Type*}
    (P : MPCProtocol M Input Output State Msg) (inp : Input) :
    P.eval inp = P.collect (runMPCRounds P.rounds (P.init inp)) := rfl

/-- Number of communication rounds of `P`. -/
@[expose] def MPCProtocol.numRounds {M : ℕ} {Input Output State Msg : Type*}
    (P : MPCProtocol M Input Output State Msg) : ℕ :=
  P.rounds.length

/-- Round-count equation for `MPCProtocol.numRounds`. -/
theorem MPCProtocol.numRounds_eq {M : ℕ} {Input Output State Msg : Type*}
    (P : MPCProtocol M Input Output State Msg) :
    P.numRounds = P.rounds.length := rfl

/-- Peak local memory across all machines and all rounds starting from `st`. -/
@[expose] def maxLocalMemRounds {M : ℕ} {State Msg : Type*}
    (stateWords : State → ℕ) (msgWords : Msg → ℕ) :
    List (MPCRound M State Msg) → (Fin M → State) → ℕ
  | [], st => (List.finRange M).foldl (fun acc x => max acc (stateWords (st x))) 0
  | r :: rs, st =>
    let cur := (List.finRange M).foldl
      (fun acc x => max acc (r.localMem stateWords msgWords st x)) 0
    max cur (maxLocalMemRounds stateWords msgWords rs (r.step st))

/-- Peak local memory across zero MPC rounds. -/
@[simp] theorem maxLocalMemRounds_nil {M : ℕ} {State Msg : Type*}
    (stateWords : State → ℕ) (msgWords : Msg → ℕ) (st : Fin M → State) :
    maxLocalMemRounds stateWords msgWords ([] : List (MPCRound M State Msg)) st =
      (List.finRange M).foldl (fun acc x => max acc (stateWords (st x))) 0 := rfl

/-- Peak local memory across a cons list of MPC rounds. -/
@[simp] theorem maxLocalMemRounds_cons {M : ℕ} {State Msg : Type*}
    (stateWords : State → ℕ) (msgWords : Msg → ℕ)
    (r : MPCRound M State Msg) (rs : List (MPCRound M State Msg)) (st : Fin M → State) :
    maxLocalMemRounds stateWords msgWords (r :: rs) st =
      max ((List.finRange M).foldl
            (fun acc x => max acc (r.localMem stateWords msgWords st x)) 0)
        (maxLocalMemRounds stateWords msgWords rs (r.step st)) := rfl

/-- Peak total memory (summed across all `M` machines) over all rounds starting from `st`. -/
@[expose] def maxTotalMemRounds {M : ℕ} {State Msg : Type*}
    (stateWords : State → ℕ) (msgWords : Msg → ℕ) :
    List (MPCRound M State Msg) → (Fin M → State) → ℕ
  | [], st => ∑ x : Fin M, stateWords (st x)
  | r :: rs, st =>
    let cur := ∑ x : Fin M, r.localMem stateWords msgWords st x
    max cur (maxTotalMemRounds stateWords msgWords rs (r.step st))

/-- Total work summed across all machines and all rounds starting from `st`. -/
@[expose] def totalWorkRounds {M : ℕ} {State Msg : Type*}
    (msgWords : Msg → ℕ) :
    List (MPCRound M State Msg) → (Fin M → State) → ℕ
  | [], _ => 0
  | r :: rs, st =>
    (∑ x : Fin M, r.localWork msgWords st x) + totalWorkRounds msgWords rs (r.step st)

/-- Total work across zero MPC rounds is `0`. -/
@[simp] theorem totalWorkRounds_nil {M : ℕ} {State Msg : Type*}
    (msgWords : Msg → ℕ) (st : Fin M → State) :
    totalWorkRounds msgWords ([] : List (MPCRound M State Msg)) st = 0 := rfl

/-- Total work across a cons list of MPC rounds. -/
@[simp] theorem totalWorkRounds_cons {M : ℕ} {State Msg : Type*}
    (msgWords : Msg → ℕ) (r : MPCRound M State Msg) (rs : List (MPCRound M State Msg))
    (st : Fin M → State) :
    totalWorkRounds msgWords (r :: rs) st =
      (∑ x : Fin M, r.localWork msgWords st x) + totalWorkRounds msgWords rs (r.step st) := rfl

/-- Peak per-machine local memory of `P` on `inp`. -/
@[expose] def MPCProtocol.maxLocalMem {M : ℕ} {Input Output State Msg : Type*}
    (P : MPCProtocol M Input Output State Msg) (inp : Input) : ℕ :=
  maxLocalMemRounds P.stateWords P.msgWords P.rounds (P.init inp)

/-- Equation for `MPCProtocol.maxLocalMem`. -/
theorem MPCProtocol.maxLocalMem_eq {M : ℕ} {Input Output State Msg : Type*}
    (P : MPCProtocol M Input Output State Msg) (inp : Input) :
    P.maxLocalMem inp = maxLocalMemRounds P.stateWords P.msgWords P.rounds (P.init inp) := rfl

/-- Peak total memory of `P` on `inp`. -/
@[expose] def MPCProtocol.maxTotalMem {M : ℕ} {Input Output State Msg : Type*}
    (P : MPCProtocol M Input Output State Msg) (inp : Input) : ℕ :=
  maxTotalMemRounds P.stateWords P.msgWords P.rounds (P.init inp)

/-- Equation for `MPCProtocol.maxTotalMem`. -/
theorem MPCProtocol.maxTotalMem_eq {M : ℕ} {Input Output State Msg : Type*}
    (P : MPCProtocol M Input Output State Msg) (inp : Input) :
    P.maxTotalMem inp = maxTotalMemRounds P.stateWords P.msgWords P.rounds (P.init inp) := rfl

/-- Total running time (work across all machines plus input loading) of `P` on `inp`. -/
@[expose] def MPCProtocol.totalTime {M : ℕ} {Input Output State Msg : Type*}
    (P : MPCProtocol M Input Output State Msg) (inp : Input) : ℕ :=
  (∑ x : Fin M, P.stateWords (P.init inp x)) + totalWorkRounds P.msgWords P.rounds (P.init inp)

/-- Equation for `MPCProtocol.totalTime`. -/
theorem MPCProtocol.totalTime_eq {M : ℕ} {Input Output State Msg : Type*}
    (P : MPCProtocol M Input Output State Msg) (inp : Input) :
    P.totalTime inp =
      (∑ x : Fin M, P.stateWords (P.init inp x)) +
        totalWorkRounds P.msgWords P.rounds (P.init inp) := rfl

/-- Helper lemma: bounding a foldl-max over `List.finRange M`. -/
theorem foldl_max_finRange_le {M B : ℕ} {f : Fin M → ℕ}
    (hf : ∀ x : Fin M, f x ≤ B) :
    (List.finRange M).foldl (fun acc x => max acc (f x)) 0 ≤ B := by
  have hgen : ∀ (l : List (Fin M)) (init : ℕ), init ≤ B →
      l.foldl (fun acc x => max acc (f x)) init ≤ B := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons a tl ih =>
      intro init h
      exact ih (max init (f a)) (max_le h (hf a))
  exact hgen (List.finRange M) 0 (Nat.zero_le _)

/-- Peak total memory is bounded by `M` times peak local memory. -/
theorem maxTotalMemRounds_le_mul_maxLocalMemRounds {M : ℕ} {State Msg : Type*}
    (stateWords : State → ℕ) (msgWords : Msg → ℕ)
    (rs : List (MPCRound M State Msg)) (st : Fin M → State) {B : ℕ}
    (hB : maxLocalMemRounds stateWords msgWords rs st ≤ B) :
    maxTotalMemRounds stateWords msgWords rs st ≤ M * B := by
  have hfold_ge : ∀ (l : List (Fin M)) (f : Fin M → ℕ) (init : ℕ) (x : Fin M),
      x ∈ l → f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
    intro l f
    induction l with
    | nil => intro _ _ hx; simp at hx
    | cons a tl ih =>
      intro init x hx
      have hmono : ∀ (l' : List (Fin M)) (u v : ℕ), u ≤ v →
          l'.foldl (fun acc y => max acc (f y)) u ≤ l'.foldl (fun acc y => max acc (f y)) v := by
        intro l'
        induction l' with
        | nil => intro u v huv; exact huv
        | cons b tl' ih' => intro u v huv; exact ih' _ _ (max_le_max_right _ huv)
      have hge_init : ∀ (l' : List (Fin M)) (u : ℕ),
          u ≤ l'.foldl (fun acc y => max acc (f y)) u := by
        intro l'
        induction l' with
        | nil => intro u; exact le_rfl
        | cons b tl' ih' => intro u; exact le_trans (le_max_left u (f b)) (ih' _)
      rcases List.mem_cons.mp hx with rfl | htl
      · exact le_trans (le_max_right init (f x)) (hge_init tl _)
      · exact ih _ x htl
  induction rs generalizing st with
  | nil =>
    unfold maxTotalMemRounds
    unfold maxLocalMemRounds at hB
    calc
      ∑ x : Fin M, stateWords (st x) ≤ ∑ _x : Fin M, B :=
        Finset.sum_le_sum fun x _ =>
          (hfold_ge (List.finRange M) (fun y => stateWords (st y)) 0 x
            (List.mem_finRange x)).trans hB
      _ = M * B := by simp
  | cons r rs ih =>
    unfold maxTotalMemRounds
    unfold maxLocalMemRounds at hB
    have hcur_le : (List.finRange M).foldl
        (fun acc x => max acc (r.localMem stateWords msgWords st x)) 0 ≤ B :=
      le_trans (le_max_left _ _) hB
    have htail_le : maxLocalMemRounds stateWords msgWords rs (r.step st) ≤ B :=
      le_trans (le_max_right _ _) hB
    refine max_le ?_ (ih (r.step st) htail_le)
    calc
      ∑ x : Fin M, r.localMem stateWords msgWords st x ≤ ∑ _x : Fin M, B :=
        Finset.sum_le_sum fun x _ =>
          (hfold_ge (List.finRange M) (fun y => r.localMem stateWords msgWords st y) 0 x
            (List.mem_finRange x)).trans hcur_le
      _ = M * B := by simp

/-- Append bound for `maxLocalMemRounds`. -/
theorem maxLocalMemRounds_append_le {M : ℕ} {State Msg : Type*}
    (stateWords : State → ℕ) (msgWords : Msg → ℕ)
    (rs₁ rs₂ : List (MPCRound M State Msg)) (st : Fin M → State) {B : ℕ}
    (h1 : maxLocalMemRounds stateWords msgWords rs₁ st ≤ B)
    (h2 : maxLocalMemRounds stateWords msgWords rs₂ (runMPCRounds rs₁ st) ≤ B) :
    maxLocalMemRounds stateWords msgWords (rs₁ ++ rs₂) st ≤ B := by
  induction rs₁ generalizing st with
  | nil => exact h2
  | cons r rs ih =>
    unfold maxLocalMemRounds at h1 ⊢
    exact max_le (le_trans (le_max_left _ _) h1)
      (ih (r.step st) (le_trans (le_max_right _ _) h1) h2)

/-- Append identity for `totalWorkRounds`. -/
theorem totalWorkRounds_append {M : ℕ} {State Msg : Type*}
    (msgWords : Msg → ℕ) (rs₁ rs₂ : List (MPCRound M State Msg)) (st : Fin M → State) :
    totalWorkRounds msgWords (rs₁ ++ rs₂) st =
      totalWorkRounds msgWords rs₁ st + totalWorkRounds msgWords rs₂ (runMPCRounds rs₁ st) := by
  induction rs₁ generalizing st with
  | nil => simp [totalWorkRounds, runMPCRounds]
  | cons r rs ih =>
    simp only [List.cons_append, totalWorkRounds, runMPCRounds]
    rw [ih (r.step st), add_assoc]

/-- A randomized MPC protocol with finite random seed space `Ω` and distribution `seedDist`. -/
structure RandomizedMPCProtocol (M : ℕ) (Ω Input Output State Msg : Type*) where
  /-- Distribution over random seeds `Ω` (e.g., uniform Karp–Rabin key). -/
  seedDist : PMF Ω
  /-- Concrete MPC protocol executed for each sampled seed `ω : Ω`. -/
  protocol : Ω → MPCProtocol M Input Output State Msg

/-- Bound for `maxLocalMemRounds` on an empty list of rounds. -/
theorem maxLocalMemRounds_nil_le {M : ℕ} {State Msg : Type*}
    (stateWords : State → ℕ) (msgWords : Msg → ℕ) (st : Fin M → State) {B : ℕ}
    (h : ∀ x : Fin M, stateWords (st x) ≤ B) :
    maxLocalMemRounds stateWords msgWords ([] : List (MPCRound M State Msg)) st ≤ B :=
  foldl_max_finRange_le h

/-- Bound for `maxLocalMemRounds` on a cons list of rounds. -/
theorem maxLocalMemRounds_cons_le {M : ℕ} {State Msg : Type*}
    (stateWords : State → ℕ) (msgWords : Msg → ℕ)
    (r : MPCRound M State Msg) (rs : List (MPCRound M State Msg)) (st : Fin M → State) {B : ℕ}
    (hcur : ∀ x : Fin M, r.localMem stateWords msgWords st x ≤ B)
    (htail : maxLocalMemRounds stateWords msgWords rs (r.step st) ≤ B) :
    maxLocalMemRounds stateWords msgWords (r :: rs) st ≤ B :=
  max_le (foldl_max_finRange_le hcur) htail

/-- Exact success probability of a randomized MPC protocol on input `inp` against `spec`. -/
@[expose]
noncomputable def RandomizedMPCProtocol.successProb {M : ℕ} {Ω Input Output State Msg : Type*}
    (P : RandomizedMPCProtocol M Ω Input Output State Msg) (inp : Input) (spec : Output) : ℝ :=
  (P.seedDist.toOuterMeasure {ω | (P.protocol ω).eval inp = spec}).toReal

/-- Equation for `RandomizedMPCProtocol.successProb`. -/
theorem RandomizedMPCProtocol.successProb_eq {M : ℕ} {Ω Input Output State Msg : Type*}
    (P : RandomizedMPCProtocol M Ω Input Output State Msg) (inp : Input) (spec : Output) :
    P.successProb inp spec =
      (P.seedDist.toOuterMeasure {ω | (P.protocol ω).eval inp = spec}).toReal := rfl

/-! ### Part 2: Operational AMPC Model -/

/-- An adaptive shared-memory computation tree: at each internal node a machine reads address
`addr` from the previous round's read-only distributed storage and branches adaptively on the
returned `Option Val`. -/
inductive AdaptiveProc (Addr Val Res : Type*) where
  /-- Terminate with result `res` after `steps` local computation steps. -/
  | done (res : Res) (steps : ℕ) : AdaptiveProc Addr Val Res
  /-- Adaptively read `addr` from read-only shared memory and continue with `k`. -/
  | read (addr : Addr) (k : Option Val → AdaptiveProc Addr Val Res) : AdaptiveProc Addr Val Res

/-- Evaluate an `AdaptiveProc` against read-only shared memory `mem`. -/
@[expose] def AdaptiveProc.eval {Addr Val Res : Type*} (mem : Addr → Option Val) :
    AdaptiveProc Addr Val Res → Res
  | .done res _ => res
  | .read addr k => (k (mem addr)).eval mem

/-- Evaluation of a terminating `AdaptiveProc.done`. -/
@[simp] theorem AdaptiveProc.eval_done {Addr Val Res : Type*} (mem : Addr → Option Val)
    (res : Res) (steps : ℕ) :
    (AdaptiveProc.done res steps).eval mem = res := rfl

/-- Evaluation of a read step `AdaptiveProc.read`. -/
@[simp] theorem AdaptiveProc.eval_read {Addr Val Res : Type*} (mem : Addr → Option Val)
    (addr : Addr) (k : Option Val → AdaptiveProc Addr Val Res) :
    (AdaptiveProc.read addr k).eval mem = (k (mem addr)).eval mem := rfl

/-- Number of adaptive shared-memory reads made by an `AdaptiveProc` on `mem`. -/
@[expose] def AdaptiveProc.reads {Addr Val Res : Type*} (mem : Addr → Option Val) :
    AdaptiveProc Addr Val Res → ℕ
  | .done _ _ => 0
  | .read addr k => 1 + (k (mem addr)).reads mem

/-- Read count of `AdaptiveProc.done` is `0`. -/
@[simp] theorem AdaptiveProc.reads_done {Addr Val Res : Type*} (mem : Addr → Option Val)
    (res : Res) (steps : ℕ) :
    (AdaptiveProc.done res steps).reads mem = 0 := rfl

/-- Read count of `AdaptiveProc.read` adds `1`. -/
@[simp] theorem AdaptiveProc.reads_read {Addr Val Res : Type*} (mem : Addr → Option Val)
    (addr : Addr) (k : Option Val → AdaptiveProc Addr Val Res) :
    (AdaptiveProc.read addr k).reads mem = 1 + (k (mem addr)).reads mem := rfl

/-- Total work (local steps plus adaptive shared-memory reads) of an `AdaptiveProc` on `mem`. -/
@[expose] def AdaptiveProc.work {Addr Val Res : Type*} (mem : Addr → Option Val) :
    AdaptiveProc Addr Val Res → ℕ
  | .done _ steps => steps
  | .read addr k => 1 + (k (mem addr)).work mem

/-- Work of `AdaptiveProc.done` equals its local step count. -/
@[simp] theorem AdaptiveProc.work_done {Addr Val Res : Type*} (mem : Addr → Option Val)
    (res : Res) (steps : ℕ) :
    (AdaptiveProc.done res steps).work mem = steps := rfl

/-- Work of `AdaptiveProc.read` adds `1` for the shared-memory access. -/
@[simp] theorem AdaptiveProc.work_read {Addr Val Res : Type*} (mem : Addr → Option Val)
    (addr : Addr) (k : Option Val → AdaptiveProc Addr Val Res) :
    (AdaptiveProc.read addr k).work mem = 1 + (k (mem addr)).work mem := rfl

/-- Add `extra` local computation steps to every leaf of an `AdaptiveProc`. -/
@[expose] def AdaptiveProc.addSteps {Addr Val Res : Type*} (extra : ℕ) :
    AdaptiveProc Addr Val Res → AdaptiveProc Addr Val Res
  | .done res steps => .done res (extra + steps)
  | .read addr k => .read addr fun v => addSteps extra (k v)

/-- Sequential composition (`seq`) of adaptive procedures keeping exact read and work accounting. -/
@[expose] def AdaptiveProc.seq {Addr Val A B : Type*} (p : AdaptiveProc Addr Val A)
    (f : A → AdaptiveProc Addr Val B) : AdaptiveProc Addr Val B :=
  match p with
  | .done res steps => AdaptiveProc.addSteps steps (f res)
  | .read addr k => .read addr fun v => (k v).seq f

/-- Evaluation of `AdaptiveProc.addSteps` is unchanged. -/
theorem AdaptiveProc.eval_addSteps {Addr Val Res : Type*} (mem : Addr → Option Val) (extra : ℕ)
    (p : AdaptiveProc Addr Val Res) :
    (AdaptiveProc.addSteps extra p).eval mem = p.eval mem := by
  induction p with
  | done _ _ => rfl
  | read addr k ih => exact ih (mem addr)

/-- Reads of `AdaptiveProc.addSteps` are unchanged. -/
theorem AdaptiveProc.reads_addSteps {Addr Val Res : Type*} (mem : Addr → Option Val) (extra : ℕ)
    (p : AdaptiveProc Addr Val Res) :
    (AdaptiveProc.addSteps extra p).reads mem = p.reads mem := by
  induction p with
  | done _ _ => rfl
  | read addr k ih => exact congrArg (1 + ·) (ih (mem addr))

/-- Work of `AdaptiveProc.addSteps` increases by `extra`. -/
theorem AdaptiveProc.work_addSteps {Addr Val Res : Type*} (mem : Addr → Option Val) (extra : ℕ)
    (p : AdaptiveProc Addr Val Res) :
    (AdaptiveProc.addSteps extra p).work mem = extra + p.work mem := by
  induction p with
  | done _ _ => rfl
  | read addr k ih =>
    simp only [addSteps, work, ih (mem addr)]
    omega

/-- Evaluation law for `AdaptiveProc.seq`. -/
theorem AdaptiveProc.eval_seq {Addr Val A B : Type*} (mem : Addr → Option Val)
    (p : AdaptiveProc Addr Val A) (f : A → AdaptiveProc Addr Val B) :
    (p.seq f).eval mem = (f (p.eval mem)).eval mem := by
  induction p with
  | done res steps => exact eval_addSteps mem steps (f res)
  | read addr k ih => exact ih (mem addr)

/-- Read-count law for `AdaptiveProc.seq`. -/
theorem AdaptiveProc.reads_seq {Addr Val A B : Type*} (mem : Addr → Option Val)
    (p : AdaptiveProc Addr Val A) (f : A → AdaptiveProc Addr Val B) :
    (p.seq f).reads mem = p.reads mem + (f (p.eval mem)).reads mem := by
  induction p with
  | done res steps =>
    simp only [seq, reads, Nat.zero_add]
    exact reads_addSteps mem steps (f res)
  | read addr k ih =>
    simp only [seq, reads, eval, ih (mem addr)]
    omega

/-- Work law for `AdaptiveProc.seq`. -/
theorem AdaptiveProc.work_seq {Addr Val A B : Type*} (mem : Addr → Option Val)
    (p : AdaptiveProc Addr Val A) (f : A → AdaptiveProc Addr Val B) :
    (p.seq f).work mem = p.work mem + (f (p.eval mem)).work mem := by
  induction p with
  | done res steps => exact work_addSteps mem steps (f res)
  | read addr k ih =>
    simp only [seq, work, eval, ih (mem addr)]
    omega

/-- Install a list of key-value writes into a read-only shared memory map. -/
@[expose] def applySharedWrites {Addr Val : Type*} [DecidableEq Addr]
    (mem : Addr → Option Val) : List (Addr × Val) → (Addr → Option Val)
  | [] => mem
  | (a, v) :: ws => applySharedWrites (fun b => if b = a then some v else mem b) ws

/-- Lookup after `applySharedWrites`: if `(a, v)` appears in `ws` and no later entry in `ws`
overwrites `a`, the result is `some v`; if `a` never appears in `ws`, `mem a` is preserved. -/
theorem applySharedWrites_of_not_mem {Addr Val : Type*} [DecidableEq Addr]
    (mem : Addr → Option Val) (ws : List (Addr × Val)) {a : Addr}
    (hnot : ∀ p ∈ ws, p.1 ≠ a) :
    applySharedWrites mem ws a = mem a := by
  induction ws generalizing mem with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hk : k ≠ a := hnot (k, v) List.mem_cons_self
    have htl : ∀ p ∈ tl, p.1 ≠ a := fun p hp => hnot p (List.mem_cons_of_mem _ hp)
    rw [applySharedWrites, ih _ htl]
    simp [Ne.symm hk]

/-- Lookup after `applySharedWrites` when `ws` has unique keys (`Nodup` on `Prod.fst`). -/
theorem applySharedWrites_of_mem_nodup {Addr Val : Type*} [DecidableEq Addr]
    (mem : Addr → Option Val) (ws : List (Addr × Val)) (hnodup : (ws.map Prod.fst).Nodup)
    {a : Addr} {v : Val} (hmem : (a, v) ∈ ws) :
    applySharedWrites mem ws a = some v := by
  induction ws generalizing mem with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, w⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hknot, htl_nodup⟩ := hnodup
    rcases List.mem_cons.mp hmem with hEq | htl
    · injection hEq with hka hwv
      subst hka; subst hwv
      rw [applySharedWrites, applySharedWrites_of_not_mem]
      · simp
      · intro p hp heq
        exact hknot (heq ▸ List.mem_map_of_mem hp)
    · rw [applySharedWrites]
      exact ih _ htl_nodup htl

/-- A single synchronous round of an AMPC protocol on `M` machines with shared read-only storage
`Addr → Option Val`. Each machine runs an adaptive query tree against the current shared memory
and emits its next local state and a list of key-value writes for the next round's storage. -/
structure AMPCRound (M : ℕ) (State Addr Val : Type*) where
  /-- Adaptive computation of machine `x` given its local state. -/
  run : Fin M → State → AdaptiveProc Addr Val (State × List (Addr × Val))

/-- All writes emitted in round `r` across all `M` machines. -/
@[expose] def AMPCRound.allWrites {M : ℕ} {State Addr Val : Type*}
    (r : AMPCRound M State Addr Val) (st : Fin M → State) (mem : Addr → Option Val) :
    List (Addr × Val) :=
  (List.finRange M).flatMap fun x => ((r.run x (st x)).eval mem).2

/-- One full AMPC round transition updating both the machine states and the shared memory. -/
@[expose] def AMPCRound.step {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (r : AMPCRound M State Addr Val) (st : Fin M → State) (mem : Addr → Option Val) :
    (Fin M → State) × (Addr → Option Val) :=
  (fun x => ((r.run x (st x)).eval mem).1, applySharedWrites mem (r.allWrites st mem))

/-- Words written by machine `x` in AMPC round `r`. -/
@[expose] def AMPCRound.writeWords {M : ℕ} {State Addr Val : Type*}
    (r : AMPCRound M State Addr Val) (valWords : Val → ℕ)
    (st : Fin M → State) (mem : Addr → Option Val) (x : Fin M) : ℕ :=
  (((r.run x (st x)).eval mem).2.map fun p => 1 + valWords p.2).sum

/-- Peak local memory of machine `x` in AMPC round `r` (covering states, reads, and writes). -/
@[expose] def AMPCRound.localMem {M : ℕ} {State Addr Val : Type*}
    (r : AMPCRound M State Addr Val) (stateWords : State → ℕ) (valWords : Val → ℕ)
    (st : Fin M → State) (mem : Addr → Option Val) (x : Fin M) : ℕ :=
  max (stateWords (st x))
    (max (stateWords ((r.run x (st x)).eval mem).1)
      (max ((r.run x (st x)).reads mem) (r.writeWords valWords st mem x)))

/-- Local work performed by machine `x` in AMPC round `r`. -/
@[expose] def AMPCRound.localWork {M : ℕ} {State Addr Val : Type*}
    (r : AMPCRound M State Addr Val) (valWords : Val → ℕ)
    (st : Fin M → State) (mem : Addr → Option Val) (x : Fin M) : ℕ :=
  (r.run x (st x)).work mem + r.writeWords valWords st mem x

/-- Characterization of all writes emitted in an AMPC round. -/
theorem AMPCRound.allWrites_eq_flatMap {M : ℕ} {State Addr Val : Type*}
    (r : AMPCRound M State Addr Val) (st : Fin M → State) (mem : Addr → Option Val) :
    r.allWrites st mem = (List.finRange M).flatMap fun x => ((r.run x (st x)).eval mem).2 := rfl

/-- Characterization of an AMPC round step. -/
theorem AMPCRound.step_eq {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (r : AMPCRound M State Addr Val) (st : Fin M → State) (mem : Addr → Option Val) :
    r.step st mem =
      (fun x => ((r.run x (st x)).eval mem).1, applySharedWrites mem (r.allWrites st mem)) := rfl

/-- Next-state projection of an AMPC round step. -/
@[simp] theorem AMPCRound.step_fst {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (r : AMPCRound M State Addr Val) (st : Fin M → State) (mem : Addr → Option Val) :
    (r.step st mem).1 = fun x => ((r.run x (st x)).eval mem).1 := rfl

/-- Next-memory projection of an AMPC round step. -/
@[simp] theorem AMPCRound.step_snd {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (r : AMPCRound M State Addr Val) (st : Fin M → State) (mem : Addr → Option Val) :
    (r.step st mem).2 = applySharedWrites mem (r.allWrites st mem) := rfl

/-- Characterization of words written by a machine in an AMPC round. -/
theorem AMPCRound.writeWords_eq_sum {M : ℕ} {State Addr Val : Type*}
    (r : AMPCRound M State Addr Val) (valWords : Val → ℕ)
    (st : Fin M → State) (mem : Addr → Option Val) (x : Fin M) :
    r.writeWords valWords st mem x =
      (((r.run x (st x)).eval mem).2.map fun p => 1 + valWords p.2).sum := rfl

/-- Peak local memory characterization for an AMPC round. -/
theorem AMPCRound.localMem_eq {M : ℕ} {State Addr Val : Type*}
    (r : AMPCRound M State Addr Val) (stateWords : State → ℕ) (valWords : Val → ℕ)
    (st : Fin M → State) (mem : Addr → Option Val) (x : Fin M) :
    r.localMem stateWords valWords st mem x =
      max (stateWords (st x))
        (max (stateWords ((r.run x (st x)).eval mem).1)
          (max ((r.run x (st x)).reads mem) (r.writeWords valWords st mem x))) := rfl

/-- Peak local memory bound for a single machine in an AMPC round. -/
theorem AMPCRound.localMem_le {M : ℕ} {State Addr Val : Type*}
    {r : AMPCRound M State Addr Val} {stateWords : State → ℕ} {valWords : Val → ℕ}
    {st : Fin M → State} {mem : Addr → Option Val} {x : Fin M} {B : ℕ}
    (h1 : stateWords (st x) ≤ B)
    (h2 : stateWords ((r.run x (st x)).eval mem).1 ≤ B)
    (h3 : (r.run x (st x)).reads mem ≤ B)
    (h4 : r.writeWords valWords st mem x ≤ B) :
    r.localMem stateWords valWords st mem x ≤ B :=
  max_le h1 (max_le h2 (max_le h3 h4))

/-- Local work characterization for an AMPC round. -/
theorem AMPCRound.localWork_eq {M : ℕ} {State Addr Val : Type*}
    (r : AMPCRound M State Addr Val) (valWords : Val → ℕ)
    (st : Fin M → State) (mem : Addr → Option Val) (x : Fin M) :
    r.localWork valWords st mem x =
      (r.run x (st x)).work mem + r.writeWords valWords st mem x := rfl

/-- A deterministic multi-round AMPC protocol on `M` machines. -/
structure AMPCProtocol (M : ℕ) (Input Output State Addr Val : Type*) [DecidableEq Addr] where
  /-- Word-size measure on local machine states. -/
  stateWords : State → ℕ
  /-- Word-size measure on shared-memory values. -/
  valWords : Val → ℕ
  /-- Initial local state distribution across `M` machines. -/
  initState : Input → Fin M → State
  /-- Initial shared read-only memory (together with its initial stored word count). -/
  initMem : Input → (Addr → Option Val)
  /-- Word count of initial shared memory. -/
  initSharedWords : Input → ℕ
  /-- Ordered list of AMPC rounds. -/
  rounds : List (AMPCRound M State Addr Val)
  /-- Extraction of the final output from terminal states and shared memory. -/
  collect : (Fin M → State) → (Addr → Option Val) → Output

/-- Execute a list of AMPC rounds. -/
@[expose] def runAMPCRounds {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr] :
    List (AMPCRound M State Addr Val) → (Fin M → State) → (Addr → Option Val) →
      (Fin M → State) × (Addr → Option Val)
  | [], st, mem => (st, mem)
  | r :: rs, st, mem =>
    let next := r.step st mem
    runAMPCRounds rs next.1 next.2

/-- Running zero AMPC rounds leaves state and shared memory unchanged. -/
@[simp] theorem runAMPCRounds_nil {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (st : Fin M → State) (mem : Addr → Option Val) :
    runAMPCRounds ([] : List (AMPCRound M State Addr Val)) st mem = (st, mem) := rfl

/-- Running a cons list of AMPC rounds steps the head round first. -/
@[simp] theorem runAMPCRounds_cons {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (r : AMPCRound M State Addr Val) (rs : List (AMPCRound M State Addr Val))
    (st : Fin M → State) (mem : Addr → Option Val) :
    runAMPCRounds (r :: rs) st mem =
      runAMPCRounds rs (r.step st mem).1 (r.step st mem).2 := rfl

/-- Append law for `runAMPCRounds`. -/
theorem runAMPCRounds_append {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (rs₁ rs₂ : List (AMPCRound M State Addr Val)) (st : Fin M → State) (mem : Addr → Option Val) :
    runAMPCRounds (rs₁ ++ rs₂) st mem =
      let mid := runAMPCRounds rs₁ st mem
      runAMPCRounds rs₂ mid.1 mid.2 := by
  induction rs₁ generalizing st mem with
  | nil => rfl
  | cons r rs ih => exact ih (r.step st mem).1 (r.step st mem).2

/-- Output of `P` on `inp`. -/
@[expose] def AMPCProtocol.eval {M : ℕ} {Input Output State Addr Val : Type*} [DecidableEq Addr]
    (P : AMPCProtocol M Input Output State Addr Val) (inp : Input) : Output :=
  let res := runAMPCRounds P.rounds (P.initState inp) (P.initMem inp)
  P.collect res.1 res.2

/-- Output equation for `AMPCProtocol.eval`. -/
theorem AMPCProtocol.eval_eq {M : ℕ} {Input Output State Addr Val : Type*} [DecidableEq Addr]
    (P : AMPCProtocol M Input Output State Addr Val) (inp : Input) :
    P.eval inp =
      P.collect (runAMPCRounds P.rounds (P.initState inp) (P.initMem inp)).1
        (runAMPCRounds P.rounds (P.initState inp) (P.initMem inp)).2 := rfl

/-- Number of AMPC rounds of `P`. -/
@[expose] def AMPCProtocol.numRounds {M : ℕ} {Input Output State Addr Val : Type*}
    [DecidableEq Addr] (P : AMPCProtocol M Input Output State Addr Val) : ℕ :=
  P.rounds.length

/-- Round-count equation for `AMPCProtocol.numRounds`. -/
theorem AMPCProtocol.numRounds_eq {M : ℕ} {Input Output State Addr Val : Type*}
    [DecidableEq Addr] (P : AMPCProtocol M Input Output State Addr Val) :
    P.numRounds = P.rounds.length := rfl

/-- Peak per-machine local memory across all AMPC rounds. -/
@[expose] def ampcMaxLocalMemRounds {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (stateWords : State → ℕ) (valWords : Val → ℕ) :
    List (AMPCRound M State Addr Val) → (Fin M → State) → (Addr → Option Val) → ℕ
  | [], st, _ => (List.finRange M).foldl (fun acc x => max acc (stateWords (st x))) 0
  | r :: rs, st, mem =>
    let cur := (List.finRange M).foldl
      (fun acc x => max acc (r.localMem stateWords valWords st mem x)) 0
    let next := r.step st mem
    max cur (ampcMaxLocalMemRounds stateWords valWords rs next.1 next.2)

/-- Peak local memory across zero AMPC rounds. -/
@[simp] theorem ampcMaxLocalMemRounds_nil {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (stateWords : State → ℕ) (valWords : Val → ℕ)
    (st : Fin M → State) (mem : Addr → Option Val) :
    ampcMaxLocalMemRounds stateWords valWords ([] : List (AMPCRound M State Addr Val)) st mem =
      (List.finRange M).foldl (fun acc x => max acc (stateWords (st x))) 0 := rfl

/-- Peak local memory across a cons list of AMPC rounds. -/
@[simp] theorem ampcMaxLocalMemRounds_cons {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (stateWords : State → ℕ) (valWords : Val → ℕ)
    (r : AMPCRound M State Addr Val) (rs : List (AMPCRound M State Addr Val))
    (st : Fin M → State) (mem : Addr → Option Val) :
    ampcMaxLocalMemRounds stateWords valWords (r :: rs) st mem =
      max ((List.finRange M).foldl
            (fun acc x => max acc (r.localMem stateWords valWords st mem x)) 0)
        (ampcMaxLocalMemRounds stateWords valWords rs (r.step st mem).1 (r.step st mem).2) := rfl

/-- Bound for `ampcMaxLocalMemRounds` on an empty list of rounds. -/
theorem ampcMaxLocalMemRounds_nil_le {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (stateWords : State → ℕ) (valWords : Val → ℕ)
    (st : Fin M → State) (mem : Addr → Option Val) {B : ℕ}
    (h : ∀ x : Fin M, stateWords (st x) ≤ B) :
    ampcMaxLocalMemRounds stateWords valWords ([] : List (AMPCRound M State Addr Val)) st mem ≤
      B :=
  foldl_max_finRange_le h

/-- Bound for `ampcMaxLocalMemRounds` on a cons list of rounds. -/
theorem ampcMaxLocalMemRounds_cons_le {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (stateWords : State → ℕ) (valWords : Val → ℕ)
    (r : AMPCRound M State Addr Val) (rs : List (AMPCRound M State Addr Val))
    (st : Fin M → State) (mem : Addr → Option Val) {B : ℕ}
    (hcur : ∀ x : Fin M, r.localMem stateWords valWords st mem x ≤ B)
    (htail : ampcMaxLocalMemRounds stateWords valWords rs
      (r.step st mem).1 (r.step st mem).2 ≤ B) :
    ampcMaxLocalMemRounds stateWords valWords (r :: rs) st mem ≤ B :=
  max_le (foldl_max_finRange_le hcur) htail

/-- Total shared-memory words written across all AMPC rounds. -/
@[expose] def ampcSharedWordsRounds {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (valWords : Val → ℕ) :
    List (AMPCRound M State Addr Val) → (Fin M → State) → (Addr → Option Val) → ℕ
  | [], _, _ => 0
  | r :: rs, st, mem =>
    let next := r.step st mem
    (∑ x : Fin M, r.writeWords valWords st mem x) +
      ampcSharedWordsRounds valWords rs next.1 next.2

/-- Total shared-memory words across zero AMPC rounds is `0`. -/
@[simp] theorem ampcSharedWordsRounds_nil {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (valWords : Val → ℕ) (st : Fin M → State) (mem : Addr → Option Val) :
    ampcSharedWordsRounds valWords ([] : List (AMPCRound M State Addr Val)) st mem = 0 := rfl

/-- Total shared-memory words across a cons list of AMPC rounds. -/
@[simp] theorem ampcSharedWordsRounds_cons {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (valWords : Val → ℕ) (r : AMPCRound M State Addr Val) (rs : List (AMPCRound M State Addr Val))
    (st : Fin M → State) (mem : Addr → Option Val) :
    ampcSharedWordsRounds valWords (r :: rs) st mem =
      (∑ x : Fin M, r.writeWords valWords st mem x) +
        ampcSharedWordsRounds valWords rs (r.step st mem).1 (r.step st mem).2 := rfl

/-- Total work across all machines and all AMPC rounds. -/
@[expose] def ampcTotalWorkRounds {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (valWords : Val → ℕ) :
    List (AMPCRound M State Addr Val) → (Fin M → State) → (Addr → Option Val) → ℕ
  | [], _, _ => 0
  | r :: rs, st, mem =>
    let next := r.step st mem
    (∑ x : Fin M, r.localWork valWords st mem x) +
      ampcTotalWorkRounds valWords rs next.1 next.2

/-- Total work across zero AMPC rounds is `0`. -/
@[simp] theorem ampcTotalWorkRounds_nil {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (valWords : Val → ℕ) (st : Fin M → State) (mem : Addr → Option Val) :
    ampcTotalWorkRounds valWords ([] : List (AMPCRound M State Addr Val)) st mem = 0 := rfl

/-- Total work across a cons list of AMPC rounds. -/
@[simp] theorem ampcTotalWorkRounds_cons {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (valWords : Val → ℕ) (r : AMPCRound M State Addr Val) (rs : List (AMPCRound M State Addr Val))
    (st : Fin M → State) (mem : Addr → Option Val) :
    ampcTotalWorkRounds valWords (r :: rs) st mem =
      (∑ x : Fin M, r.localWork valWords st mem x) +
        ampcTotalWorkRounds valWords rs (r.step st mem).1 (r.step st mem).2 := rfl

/-- Peak local memory per machine of an AMPC protocol. -/
@[expose]
def AMPCProtocol.maxLocalMem {M : ℕ} {Input Output State Addr Val : Type*} [DecidableEq Addr]
    (P : AMPCProtocol M Input Output State Addr Val) (inp : Input) : ℕ :=
  ampcMaxLocalMemRounds P.stateWords P.valWords P.rounds (P.initState inp) (P.initMem inp)

/-- Equation for `AMPCProtocol.maxLocalMem`. -/
theorem AMPCProtocol.maxLocalMem_eq {M : ℕ} {Input Output State Addr Val : Type*} [DecidableEq Addr]
    (P : AMPCProtocol M Input Output State Addr Val) (inp : Input) :
    P.maxLocalMem inp =
      ampcMaxLocalMemRounds P.stateWords P.valWords P.rounds (P.initState inp) (P.initMem inp) :=
  rfl

/-- Total memory (sum of peak local memories plus total shared memory) of an AMPC protocol. -/
@[expose] def AMPCProtocol.totalMem {M : ℕ} {Input Output State Addr Val : Type*} [DecidableEq Addr]
    (P : AMPCProtocol M Input Output State Addr Val) (inp : Input) : ℕ :=
  M * P.maxLocalMem inp + P.initSharedWords inp +
    ampcSharedWordsRounds P.valWords P.rounds (P.initState inp) (P.initMem inp)

/-- Equation for `AMPCProtocol.totalMem`. -/
theorem AMPCProtocol.totalMem_eq {M : ℕ} {Input Output State Addr Val : Type*} [DecidableEq Addr]
    (P : AMPCProtocol M Input Output State Addr Val) (inp : Input) :
    P.totalMem inp =
      M * P.maxLocalMem inp + P.initSharedWords inp +
        ampcSharedWordsRounds P.valWords P.rounds (P.initState inp) (P.initMem inp) := rfl

/-- Total running time across all machines of an AMPC protocol. -/
@[expose]
def AMPCProtocol.totalTime {M : ℕ} {Input Output State Addr Val : Type*} [DecidableEq Addr]
    (P : AMPCProtocol M Input Output State Addr Val) (inp : Input) : ℕ :=
  (∑ x : Fin M, P.stateWords (P.initState inp x)) + P.initSharedWords inp +
    ampcTotalWorkRounds P.valWords P.rounds (P.initState inp) (P.initMem inp)

/-- Equation for `AMPCProtocol.totalTime`. -/
theorem AMPCProtocol.totalTime_eq {M : ℕ} {Input Output State Addr Val : Type*} [DecidableEq Addr]
    (P : AMPCProtocol M Input Output State Addr Val) (inp : Input) :
    P.totalTime inp =
      (∑ x : Fin M, P.stateWords (P.initState inp x)) + P.initSharedWords inp +
        ampcTotalWorkRounds P.valWords P.rounds (P.initState inp) (P.initMem inp) := rfl

/-- Append bound for `ampcMaxLocalMemRounds`. -/
theorem ampcMaxLocalMemRounds_append_le {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (stateWords : State → ℕ) (valWords : Val → ℕ)
    (rs₁ rs₂ : List (AMPCRound M State Addr Val)) (st : Fin M → State) (mem : Addr → Option Val)
    {B : ℕ}
    (h1 : ampcMaxLocalMemRounds stateWords valWords rs₁ st mem ≤ B)
    (h2 : ampcMaxLocalMemRounds stateWords valWords rs₂
      (runAMPCRounds rs₁ st mem).1 (runAMPCRounds rs₁ st mem).2 ≤ B) :
    ampcMaxLocalMemRounds stateWords valWords (rs₁ ++ rs₂) st mem ≤ B := by
  induction rs₁ generalizing st mem with
  | nil => exact h2
  | cons r rs ih =>
    unfold ampcMaxLocalMemRounds at h1 ⊢
    exact max_le (le_trans (le_max_left _ _) h1)
      (ih (r.step st mem).1 (r.step st mem).2 (le_trans (le_max_right _ _) h1) h2)

/-- Append identity for `ampcSharedWordsRounds`. -/
theorem ampcSharedWordsRounds_append {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (valWords : Val → ℕ) (rs₁ rs₂ : List (AMPCRound M State Addr Val))
    (st : Fin M → State) (mem : Addr → Option Val) :
    ampcSharedWordsRounds valWords (rs₁ ++ rs₂) st mem =
      ampcSharedWordsRounds valWords rs₁ st mem +
        ampcSharedWordsRounds valWords rs₂
          (runAMPCRounds rs₁ st mem).1 (runAMPCRounds rs₁ st mem).2 := by
  induction rs₁ generalizing st mem with
  | nil => simp [ampcSharedWordsRounds, runAMPCRounds]
  | cons r rs ih =>
    simp only [List.cons_append, ampcSharedWordsRounds, runAMPCRounds]
    rw [ih (r.step st mem).1 (r.step st mem).2, add_assoc]

/-- Append identity for `ampcTotalWorkRounds`. -/
theorem ampcTotalWorkRounds_append {M : ℕ} {State Addr Val : Type*} [DecidableEq Addr]
    (valWords : Val → ℕ) (rs₁ rs₂ : List (AMPCRound M State Addr Val))
    (st : Fin M → State) (mem : Addr → Option Val) :
    ampcTotalWorkRounds valWords (rs₁ ++ rs₂) st mem =
      ampcTotalWorkRounds valWords rs₁ st mem +
        ampcTotalWorkRounds valWords rs₂
          (runAMPCRounds rs₁ st mem).1 (runAMPCRounds rs₁ st mem).2 := by
  induction rs₁ generalizing st mem with
  | nil => simp [ampcTotalWorkRounds, runAMPCRounds]
  | cons r rs ih =>
    simp only [List.cons_append, ampcTotalWorkRounds, runAMPCRounds]
    rw [ih (r.step st mem).1 (r.step st mem).2, add_assoc]

/-- A randomized AMPC protocol over finite seed space `Ω`. -/
structure RandomizedAMPCProtocol (M : ℕ) (Ω Input Output State Addr Val : Type*)
    [DecidableEq Addr] where
  /-- Seed distribution. -/
  seedDist : PMF Ω
  /-- Concrete AMPC protocol executed for each sampled seed `ω : Ω`. -/
  protocol : Ω → AMPCProtocol M Input Output State Addr Val

/-- Exact success probability of a randomized AMPC protocol on `inp` against `spec`. -/
@[expose] noncomputable def RandomizedAMPCProtocol.successProb
    {M : ℕ} {Ω Input Output State Addr Val : Type*} [DecidableEq Addr]
    (P : RandomizedAMPCProtocol M Ω Input Output State Addr Val)
    (inp : Input) (spec : Output) : ℝ :=
  (P.seedDist.toOuterMeasure {ω | (P.protocol ω).eval inp = spec}).toReal

/-- Equation for `RandomizedAMPCProtocol.successProb`. -/
theorem RandomizedAMPCProtocol.successProb_eq
    {M : ℕ} {Ω Input Output State Addr Val : Type*} [DecidableEq Addr]
    (P : RandomizedAMPCProtocol M Ω Input Output State Addr Val)
    (inp : Input) (spec : Output) :
    P.successProb inp spec =
      (P.seedDist.toOuterMeasure {ω | (P.protocol ω).eval inp = spec}).toReal := rfl


end Papers.arxiv_2511_13014
