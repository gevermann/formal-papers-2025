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

public import Papers.arxiv_2505_20848.Types
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Concurrent Barrier for `N` Threads: Section 1.7

This module formalizes the generic `N`-thread concurrent barrier (`Cont`, `BState`, `Barrier`,
`init`, `barrier`, `awakeAll`, `bwait`, `thread`, `spawnall`, `mainb`) of `arXiv:2505.20848` §1.7
(`main.tex:840–967`), modeled as a fine-grained concurrent `Cslib.LTS` (`barrierLTS N`) capturing
cell mutex acquisition (`take`/`put`), dynamic reference counting (`share`/`drop`), and concurrent
wake-up (`par { awakeAll(ws) || ... }`).

## Main definitions

- `Papers.arxiv_2505_20848.ThreadPhase`, `BarrierState`, `BarrierAction`, `barrierInit`,
  `BarrierStep`, `barrierLTS`: Fine-grained concurrent LTS for `mainb(; N)`.
- `Papers.arxiv_2505_20848.BarrierModeInv`, `BarrierInv`: Four-mode concurrency and reference-
  counting invariant for `barrierLTS N`.

## Main results

- `Papers.arxiv_2505_20848.barrier_inv_tr`, `barrier_inv_mtr`: Invariance of `BarrierInv`.
- `Papers.arxiv_2505_20848.barrier_sync_property`: No thread wakes or runs post-barrier work
  until all `N` threads have arrived at the barrier.
- `Papers.arxiv_2505_20848.barrier_deadlock_free`: Every reachable non-terminal state steps.
- `Papers.arxiv_2505_20848.barrierLTS_terminating`, `barrier_terminating`: Strong normalization
  (livelock freedom) for all `N : ℕ`.
- `Papers.arxiv_2505_20848.barrier_memory_safe`: Every reachable terminal state has
  `refCount = 0` (cell deallocated with zero leaks), empty wake-up queue, and all threads done.
- `Papers.arxiv_2505_20848.barrier_witness_two_threads`: Concrete two-thread non-vacuity trace.
-/

public section

namespace Papers.arxiv_2505_20848

open Cslib

/-- Execution phase of each worker thread `i : Fin N` in `mainb(; N)` (`main.tex:896–962`). -/
inductive ThreadPhase : Type where
  /-- Thread not yet spawned by `spawnall`. -/
  | unspawned
  /-- Thread spawned and executing pre-barrier work (`sleep 99`); owns one `Barrier` handle. -/
  | beforeWork
  /-- Thread executed `take b(ws)` and holds the barrier mutex with state `(rem, ws)`. -/
  | holding (rem : ℕ) (ws : List ℕ)
  /-- Last arriving thread (`n == 1`) has forked `awakeAll(ws)` and must still `put`/`drop b`. -/
  | lastReleasing
  /-- Non-last thread executed `put b(nw); drop b` and is blocked on `wait cont`. -/
  | waiting
  /-- Thread received `close cont` and is executing post-barrier work (`sleep 101`). -/
  | woken
  /-- Thread finished post-barrier work and terminated (`[]`). -/
  | done
deriving DecidableEq, Repr

/-- Fine-grained concurrent configuration of `mainb(; N)` (`main.tex:864–962`). -/
@[ext]
structure BarrierState (N : ℕ) : Type where
  /-- Current phase of each thread `i : Fin N`. -/
  phase : Fin N → ThreadPhase
  /-- Barrier cell contents: `some (rem, ws)` when unlocked, `none` when locked by `take b`. -/
  cell : Option (ℕ × List ℕ)
  /-- Dynamic reference count of live shared handles to barrier cell `b`. -/
  refCount : ℕ
  /-- Number of threads spawned so far by `spawnall`. -/
  spawned : ℕ
  /-- Whether `spawnall` still owns a shared reference to `b`. -/
  spawnerActive : Bool
  /-- Waiting continuation list currently being traversed concurrently by `awakeAll`. -/
  awakening : List ℕ

/-- Observable fine-grained concurrency actions of `mainb(; N)`. -/
inductive BarrierAction (N : ℕ) : Type where
  /-- `spawnall` shares `b` and forks thread `i`. -/
  | spawn (i : Fin N)
  /-- `spawnall` reaches `n == 0` and executes `drop b`. -/
  | spawnDrop
  /-- Thread `i` acquires the barrier cell mutex via `take b(ws)`. -/
  | takeCell (i : Fin N)
  /-- Non-last thread `i` (`rem > 1`) updates the barrier state (`put b`) and drops `b`. -/
  | putAndDrop (i : Fin N)
  /-- Last thread `i` (`rem = 1`) forks `awakeAll(ws)` in parallel with release. -/
  | lastFork (i : Fin N)
  /-- Last thread `i` executes `put b(init 0); close cont; drop b` (written `release b` at
  `main.tex:903`). -/
  | lastPutAndDrop (i : Fin N)
  /-- Concurrent `awakeAll` process closes continuation `w`, waking thread `w`. -/
  | awake (w : Fin N)
  /-- Thread `i` completes post-barrier work and terminates. -/
  | finish (i : Fin N)
deriving DecidableEq, Repr

/-- Initial state of `mainb(; N)` after allocating `cell c(r. init(r; N))` (`main.tex:957–962`). -/
@[expose] def barrierInit (N : ℕ) : BarrierState N where
  phase := fun _ => .unspawned
  cell := some (N, [])
  refCount := 1
  spawned := 0
  spawnerActive := true
  awakening := []

/-- Fine-grained concurrent step relation of `mainb(; N)` (`main.tex:864–962`). -/
inductive BarrierStep {N : ℕ} : BarrierState N → BarrierAction N → BarrierState N → Prop where
  /-- `share b { thread(b; i) || spawnall(b; i+1, n-1) }`. -/
  | spawn (s : BarrierState N) (hact : s.spawnerActive = true) (hlt : s.spawned < N)
      (hu : s.phase ⟨s.spawned, hlt⟩ = .unspawned) :
      BarrierStep s (.spawn ⟨s.spawned, hlt⟩)
        { s with
          phase := Function.update s.phase ⟨s.spawned, hlt⟩ .beforeWork
          refCount := s.refCount + 1
          spawned := s.spawned + 1 }
  /-- `if n == 0 then { drop b }`. -/
  | spawnDrop (s : BarrierState N) (hact : s.spawnerActive = true) (heq : s.spawned = N) :
      BarrierStep s .spawnDrop
        { s with
          refCount := s.refCount - 1
          spawnerActive := false }
  /-- `take b(ws)` inside `bwait(b, cont)`. -/
  | takeCell (s : BarrierState N) (i : Fin N) (rem : ℕ) (ws : List ℕ)
      (hp : s.phase i = .beforeWork) (hc : s.cell = some (rem, ws)) :
      BarrierStep s (.takeCell i)
        { s with
          phase := Function.update s.phase i (.holding rem ws)
          cell := none }
  /-- `else` branch of `bwait`: `put b(nw); drop b` when `rem > 1`. -/
  | putAndDrop (s : BarrierState N) (i : Fin N) (rem : ℕ) (ws : List ℕ)
      (hp : s.phase i = .holding rem ws) (hgt : rem > 1) :
      BarrierStep s (.putAndDrop i)
        { s with
          phase := Function.update s.phase i .waiting
          cell := some (rem - 1, i.val :: ws)
          refCount := s.refCount - 1 }
  /-- `then` branch of `bwait` (`n == 1`): fork `par { awakeAll(ws) || ... }`. -/
  | lastFork (s : BarrierState N) (i : Fin N) (ws : List ℕ)
      (hp : s.phase i = .holding 1 ws) :
      BarrierStep s (.lastFork i)
        { s with
          phase := Function.update s.phase i .lastReleasing
          awakening := ws }
  /-- Right branch of `par` in `bwait`: `put b(init 0); close cont; drop b`. -/
  | lastPutAndDrop (s : BarrierState N) (i : Fin N)
      (hp : s.phase i = .lastReleasing) :
      BarrierStep s (.lastPutAndDrop i)
        { s with
          phase := Function.update s.phase i .woken
          cell := some (0, [])
          refCount := s.refCount - 1 }
  /-- One step of `awakeAll`: `#Cons: recv ws(w); close w; awakeAll(ws)`. -/
  | awake (s : BarrierState N) (w : Fin N) (ws : List ℕ)
      (ha : s.awakening = w.val :: ws) (hp : s.phase w = .waiting) :
      BarrierStep s (.awake w)
        { s with
          phase := Function.update s.phase w .woken
          awakening := ws }
  /-- Post-barrier work completion: `sleep 101; println(...); []`. -/
  | finish (s : BarrierState N) (i : Fin N) (hp : s.phase i = .woken) :
      BarrierStep s (.finish i)
        { s with phase := Function.update s.phase i .done }

/-- Fine-grained concurrent LTS for `mainb(; N)` (`main.tex:840–967`). -/
@[expose] def barrierLTS (N : ℕ) : LTS (BarrierState N) (BarrierAction N) where
  Tr := BarrierStep

/-- Predicate testing whether a thread currently holds a shared reference to the barrier cell. -/
@[expose] def ThreadPhase.holdsHandle : ThreadPhase → Bool
  | .beforeWork | .holding _ _ | .lastReleasing => true
  | .unspawned | .waiting | .woken | .done => false

/-- Predicate testing whether a thread has not yet executed `take b`. -/
@[expose] def ThreadPhase.isUnarrived : ThreadPhase → Bool
  | .unspawned | .beforeWork => true
  | .holding _ _ | .lastReleasing | .waiting | .woken | .done => false

/-- Predicate testing whether a thread is currently in the `.holding` phase. -/
@[expose] def ThreadPhase.isHolding : ThreadPhase → Bool
  | .holding _ _ => true
  | _ => false

/-- Number of threads currently holding a shared handle to the barrier cell. -/
def BarrierState.handleCount {N : ℕ} (s : BarrierState N) : ℕ :=
  (Finset.univ.filter fun i : Fin N => (s.phase i).holdsHandle = true).card

/-- Number of threads that have not yet arrived at the barrier (`take b`). -/
def BarrierState.unarrivedCount {N : ℕ} (s : BarrierState N) : ℕ :=
  (Finset.univ.filter fun i : Fin N => (s.phase i).isUnarrived = true).card

/-- Four-mode structural invariant of the concurrent `N`-thread barrier (`main.tex:840–967`). -/
def BarrierModeInv {N : ℕ} (s : BarrierState N) : Prop :=
  (∃ rem ws,
    s.cell = some (rem, ws) ∧ s.awakening = [] ∧ ws.Nodup ∧
    (∀ w ∈ ws, w < N) ∧
    (∀ i : Fin N, s.phase i = .waiting ↔ i.val ∈ ws) ∧
    (∀ i : Fin N, (s.phase i).isHolding = false ∧ s.phase i ≠ .lastReleasing ∧
      s.phase i ≠ .woken ∧ s.phase i ≠ .done) ∧
    rem = s.unarrivedCount ∧ (rem = 0 → N = 0)) ∨
  (∃ (h : Fin N) (rem : ℕ) (ws : List ℕ),
    s.cell = none ∧ s.awakening = [] ∧ s.phase h = .holding rem ws ∧
    rem ≥ 1 ∧ ws.Nodup ∧ (∀ w ∈ ws, w < N) ∧
    (∀ i : Fin N, s.phase i = .waiting ↔ i.val ∈ ws) ∧
    (∀ i : Fin N, i ≠ h → (s.phase i).isHolding = false) ∧
    (∀ i : Fin N, s.phase i ≠ .lastReleasing ∧ s.phase i ≠ .woken ∧ s.phase i ≠ .done) ∧
    rem - 1 = s.unarrivedCount) ∨
  (∃ (h : Fin N),
    s.cell = none ∧ s.phase h = .lastReleasing ∧ s.awakening.Nodup ∧
    (∀ w ∈ s.awakening, w < N) ∧
    (∀ i : Fin N, s.phase i = .waiting ↔ i.val ∈ s.awakening) ∧
    (∀ i : Fin N, (s.phase i).isUnarrived = false ∧ (s.phase i).isHolding = false) ∧
    (∀ i : Fin N, i ≠ h → s.phase i ≠ .lastReleasing)) ∨
  (s.cell = some (0, []) ∧ s.awakening.Nodup ∧
    (∀ w ∈ s.awakening, w < N) ∧
    (∀ i : Fin N, s.phase i = .waiting ↔ i.val ∈ s.awakening) ∧
    (∀ i : Fin N, (s.phase i).isUnarrived = false ∧ (s.phase i).isHolding = false ∧
      s.phase i ≠ .lastReleasing))

/-- Full concurrency and memory-safety invariant for `barrierLTS N`. -/
def BarrierInv {N : ℕ} (s : BarrierState N) : Prop :=
  s.spawned ≤ N ∧
  (∀ i : Fin N, s.phase i = .unspawned ↔ s.spawned ≤ i.val) ∧
  (s.spawnerActive = false → s.spawned = N) ∧
  s.refCount = (if s.spawnerActive then 1 else 0) + s.handleCount ∧
  BarrierModeInv s

private theorem filter_card_update_same {N : ℕ} (f : Fin N → ThreadPhase) (p : ThreadPhase → Bool)
    (i : Fin N) (v : ThreadPhase) (h : p v = p (f i)) :
    (Finset.univ.filter fun j : Fin N => p (Function.update f i v j) = true).card =
      (Finset.univ.filter fun j : Fin N => p (f j) = true).card := by
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update]
  split_ifs with hj
  · subst hj; exact Iff.of_eq (congrArg (· = true) h)
  · rfl

private theorem filter_card_update_inc {N : ℕ} (f : Fin N → ThreadPhase) (p : ThreadPhase → Bool)
    (i : Fin N) (v : ThreadPhase) (h0 : p (f i) = false) (h1 : p v = true) :
    (Finset.univ.filter fun j : Fin N => p (Function.update f i v j) = true).card =
      (Finset.univ.filter fun j : Fin N => p (f j) = true).card + 1 := by
  have heq : (Finset.univ.filter fun j : Fin N => p (Function.update f i v j) = true) =
      insert i (Finset.univ.filter fun j : Fin N => p (f j) = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Function.update]
    by_cases hj : j = i
    · subst hj; simp [h1]
    · simp [hj]
  rw [heq, Finset.card_insert_of_notMem]
  simp [h0]

private theorem filter_card_update_dec {N : ℕ} (f : Fin N → ThreadPhase) (p : ThreadPhase → Bool)
    (i : Fin N) (v : ThreadPhase) (h0 : p (f i) = true) (h1 : p v = false) :
    (Finset.univ.filter fun j : Fin N => p (Function.update f i v j) = true).card + 1 =
      (Finset.univ.filter fun j : Fin N => p (f j) = true).card := by
  have heq : (Finset.univ.filter fun j : Fin N => p (f j) = true) =
      insert i (Finset.univ.filter fun j : Fin N => p (Function.update f i v j) = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Function.update]
    by_cases hj : j = i
    · subst hj; simp [h0]
    · simp [hj]
  rw [heq, Finset.card_insert_of_notMem]
  simp [h1]

/-- `barrierInit N` satisfies `BarrierInv`. -/
theorem barrierInit_inv (N : ℕ) : BarrierInv (barrierInit N) := by
  refine ⟨Nat.zero_le N, ?_, ?_, ?_, ?_⟩
  · intro i; simp [barrierInit]
  · intro h; simp [barrierInit] at h
  · simp [barrierInit, BarrierState.handleCount, ThreadPhase.holdsHandle]
  · left
    refine ⟨N, [], rfl, rfl, List.nodup_nil, by simp, ?_, ?_, ?_, fun h => h⟩
    · intro i; simp [barrierInit]
    · intro i; simp [barrierInit, ThreadPhase.isHolding]
    · simp [barrierInit, BarrierState.unarrivedCount, ThreadPhase.isUnarrived]

/-- `BarrierInv` is a single-step invariant of `barrierLTS N`. -/
theorem barrier_inv_tr (N : ℕ) : (barrierLTS N).TrInv BarrierInv := by
  intro s a s' hstep hinv
  rcases hinv with ⟨hspLe, hunsp, hactEq, hrc, hmode⟩
  cases hstep with
  | spawn hact hlt hu =>
    set i : Fin N := ⟨s.spawned, hlt⟩
    have hi_unsp : s.phase i = .unspawned := hu
    have hhc : (BarrierState.mk (Function.update s.phase i .beforeWork) s.cell (s.refCount + 1)
        (s.spawned + 1) s.spawnerActive s.awakening).handleCount = s.handleCount + 1 := by
      dsimp only [BarrierState.handleCount]
      exact filter_card_update_inc s.phase ThreadPhase.holdsHandle i .beforeWork
        (by simp [hi_unsp, ThreadPhase.holdsHandle]) rfl
    have hua : (BarrierState.mk (Function.update s.phase i .beforeWork) s.cell (s.refCount + 1)
        (s.spawned + 1) s.spawnerActive s.awakening).unarrivedCount = s.unarrivedCount := by
      dsimp only [BarrierState.unarrivedCount]
      exact filter_card_update_same s.phase ThreadPhase.isUnarrived i .beforeWork
        (by simp [hi_unsp, ThreadPhase.isUnarrived])
    refine ⟨hlt, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [i]
      · have hne : j.val ≠ s.spawned := fun heq => hj (Fin.ext heq)
        simp only [Function.update_of_ne hj, hunsp j]
        omega
    · intro hf; simp [hact] at hf
    · dsimp only; rw [hhc, hrc]; omega
    · rcases hmode with hA | hB | hC | hD
      · left
        rcases hA with ⟨rem, ws, hcell, haw, hnd, hltws, hwait, hno, hrem, hzero⟩
        refine ⟨rem, ws, hcell, haw, hnd, hltws, ?_, ?_, by rw [hua]; exact hrem, hzero⟩
        · intro j
          by_cases hj : j = i
          · subst hj
            have hnw : i.val ∉ ws := fun hm => by
              have := (hwait i).2 hm; rw [hi_unsp] at this; cases this
            simp [hnw]
          · simp [Function.update_of_ne hj, hwait j]
        · intro j
          by_cases hj : j = i
          · subst hj; simp [ThreadPhase.isHolding]
          · simp [Function.update_of_ne hj, hno j]
      · right; left
        rcases hB with ⟨h, rem, ws, hcell, haw, hph, hge, hnd, hltws, hwait, hnoh, hno, hrem⟩
        have hne : h ≠ i := fun heq => by subst heq; rw [hi_unsp] at hph; cases hph
        refine ⟨h, rem, ws, hcell, haw, by simp [Function.update_of_ne hne, hph], hge, hnd, hltws,
          ?_, ?_, ?_, by rw [hua]; exact hrem⟩
        · intro j
          by_cases hj : j = i
          · subst hj
            have hnw : i.val ∉ ws := fun hm => by
              have := (hwait i).2 hm; rw [hi_unsp] at this; cases this
            simp [hnw]
          · simp [Function.update_of_ne hj, hwait j]
        · intro j hjh
          by_cases hj : j = i
          · subst hj; simp [ThreadPhase.isHolding]
          · simp [Function.update_of_ne hj, hnoh j hjh]
        · intro j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj, hno j]
      · rcases hC with ⟨_, _, _, _, _, _, hno, _⟩
        have := (hno i).1; rw [hi_unsp] at this; simp [ThreadPhase.isUnarrived] at this
      · rcases hD with ⟨_, _, _, _, hno⟩
        have := (hno i).1; rw [hi_unsp] at this; simp [ThreadPhase.isUnarrived] at this
  | spawnDrop hact heq =>
    refine ⟨hspLe, hunsp, fun _ => heq, ?_, hmode⟩
    simp only [BarrierState.handleCount, Bool.false_eq_true, ↓reduceIte, zero_add] at hrc ⊢
    rw [hact] at hrc; simp only [↓reduceIte] at hrc; omega
  | takeCell i rem ws hp hc =>
    have hhc : (BarrierState.mk (Function.update s.phase i (.holding rem ws)) none s.refCount
        s.spawned s.spawnerActive s.awakening).handleCount = s.handleCount := by
      dsimp only [BarrierState.handleCount]
      exact filter_card_update_same s.phase ThreadPhase.holdsHandle i (.holding rem ws)
        (by simp [hp, ThreadPhase.holdsHandle])
    have hua : (BarrierState.mk (Function.update s.phase i (.holding rem ws)) none s.refCount
        s.spawned s.spawnerActive s.awakening).unarrivedCount + 1 = s.unarrivedCount := by
      dsimp only [BarrierState.unarrivedCount]
      exact filter_card_update_dec s.phase ThreadPhase.isUnarrived i (.holding rem ws)
        (by simp [hp, ThreadPhase.isUnarrived]) rfl
    have hni_unsp : ¬ s.spawned ≤ i.val := fun hle => by
      have := (hunsp i).2 hle; rw [hp] at this; cases this
    refine ⟨hspLe, ?_, hactEq, by rw [hhc]; exact hrc, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [hni_unsp]
      · simp [Function.update_of_ne hj, hunsp j]
    · rcases hmode with hA | hB | hC | hD
      · right; left
        rcases hA with ⟨rem', ws', hcell, haw, hnd, hltws, hwait, hno, hrem, _⟩
        rw [hc] at hcell; injection hcell with hpair; injection hpair with hr hw
        subst hr; subst hw
        have hrem_pos : rem ≥ 1 := by omega
        refine ⟨i, rem, ws, rfl, haw, by simp, hrem_pos, hnd, hltws, ?_, ?_, ?_, by omega⟩
        · intro j
          by_cases hj : j = i
          · subst hj
            have hnw : j.val ∉ ws := fun hm => by
              have := (hwait j).2 hm; rw [hp] at this; cases this
            simp [hnw]
          · simp [Function.update_of_ne hj, hwait j]
        · intro j hji
          simp [Function.update_of_ne hji, (hno j).1]
        · intro j
          by_cases hj : j = i
          · subst hj; simp
          · have hnoj := hno j; simp [Function.update_of_ne hj, hnoj.2]
      · rcases hB with ⟨_, _, _, hcell, _⟩; rw [hc] at hcell; cases hcell
      · rcases hC with ⟨_, hcell, _⟩; rw [hc] at hcell; cases hcell
      · rcases hD with ⟨_, _, _, _, hno⟩
        have := (hno i).1; rw [hp] at this; simp [ThreadPhase.isUnarrived] at this
  | putAndDrop i rem ws hp hgt =>
    have hhc : (BarrierState.mk (Function.update s.phase i .waiting) (some (rem - 1, i.val :: ws))
        (s.refCount - 1) s.spawned s.spawnerActive s.awakening).handleCount + 1 =
        s.handleCount := by
      dsimp only [BarrierState.handleCount]
      exact filter_card_update_dec s.phase ThreadPhase.holdsHandle i .waiting
        (by simp [hp, ThreadPhase.holdsHandle]) rfl
    have hua : (BarrierState.mk (Function.update s.phase i .waiting) (some (rem - 1, i.val :: ws))
        (s.refCount - 1) s.spawned s.spawnerActive s.awakening).unarrivedCount =
        s.unarrivedCount := by
      dsimp only [BarrierState.unarrivedCount]
      exact filter_card_update_same s.phase ThreadPhase.isUnarrived i .waiting
        (by simp [hp, ThreadPhase.isUnarrived])
    have hni_unsp : ¬ s.spawned ≤ i.val := fun hle => by
      have := (hunsp i).2 hle; rw [hp] at this; cases this
    refine ⟨hspLe, ?_, hactEq, by dsimp only; omega, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [hni_unsp]
      · simp [Function.update_of_ne hj, hunsp j]
    · rcases hmode with hA | hB | hC | hD
      · rcases hA with ⟨_, _, _, _, _, _, _, hno, _, _⟩
        have := (hno i).1; rw [hp] at this; simp [ThreadPhase.isHolding] at this
      · left
        rcases hB with ⟨h, rem', ws', _, haw, hph, _, hnd, hltws, hwait, hnoh, hno, hrem⟩
        have hhi : i = h := by
          by_contra hne
          have := hnoh i hne; rw [hp] at this; simp [ThreadPhase.isHolding] at this
        subst hhi
        rw [hp] at hph; injection hph with hr hw; subst hr; subst hw
        have hnw : i.val ∉ ws := fun hm => by
          have := (hwait i).2 hm; rw [hp] at this; cases this
        refine ⟨rem - 1, i.val :: ws, rfl, haw, List.nodup_cons.2 ⟨hnw, hnd⟩, ?_, ?_, ?_,
          by rw [hua]; exact hrem, fun hz => by omega⟩
        · intro w hw
          rcases List.mem_cons.1 hw with rfl | hmem
          · exact i.isLt
          · exact hltws w hmem
        · intro j
          by_cases hj : j = i
          · subst hj; simp
          · have hneval : j.val ≠ i.val := fun heq => hj (Fin.ext heq)
            simp [Function.update_of_ne hj, List.mem_cons, hneval, hwait j]
        · intro j
          by_cases hj : j = i
          · subst hj; simp [ThreadPhase.isHolding]
          · simp [Function.update_of_ne hj, hnoh j hj, hno j]
      · rcases hC with ⟨_, _, _, _, _, _, hno, _⟩
        have := (hno i).2; rw [hp] at this; simp [ThreadPhase.isHolding] at this
      · rcases hD with ⟨_, _, _, _, hno⟩
        have := (hno i).2.1; rw [hp] at this; simp [ThreadPhase.isHolding] at this
  | lastFork i ws hp =>
    have hhc : (BarrierState.mk (Function.update s.phase i .lastReleasing) s.cell s.refCount
        s.spawned s.spawnerActive ws).handleCount = s.handleCount := by
      dsimp only [BarrierState.handleCount]
      exact filter_card_update_same s.phase ThreadPhase.holdsHandle i .lastReleasing
        (by simp [hp, ThreadPhase.holdsHandle])
    have hni_unsp : ¬ s.spawned ≤ i.val := fun hle => by
      have := (hunsp i).2 hle; rw [hp] at this; cases this
    refine ⟨hspLe, ?_, hactEq, by rw [hhc]; exact hrc, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [hni_unsp]
      · simp [Function.update_of_ne hj, hunsp j]
    · rcases hmode with hA | hB | hC | hD
      · rcases hA with ⟨_, _, _, _, _, _, _, hno, _, _⟩
        have := (hno i).1; rw [hp] at this; simp [ThreadPhase.isHolding] at this
      · right; right; left
        rcases hB with ⟨h, rem', ws', hcell, _, hph, _, hnd, hltws, hwait, hnoh, hno, hrem⟩
        have hhi : i = h := by
          by_contra hne
          have := hnoh i hne; rw [hp] at this; simp [ThreadPhase.isHolding] at this
        subst hhi
        rw [hp] at hph; injection hph with hr hw; subst hr; subst hw
        have hun0 : s.unarrivedCount = 0 := by omega
        have hno_unarr : ∀ j : Fin N, (s.phase j).isUnarrived = false := by
          intro j
          by_contra hne
          have htrue : (s.phase j).isUnarrived = true := by
            cases h' : (s.phase j).isUnarrived <;> simp_all
          have hmem : j ∈ Finset.univ.filter (fun k : Fin N => (s.phase k).isUnarrived = true) := by
            simp [htrue]
          have hpos : 0 < s.unarrivedCount := Finset.card_pos.2 ⟨j, hmem⟩
          omega
        refine ⟨i, hcell, by simp, hnd, hltws, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst hj
            have hnw : j.val ∉ ws := fun hm => by
              have := (hwait j).2 hm; rw [hp] at this; cases this
            simp [hnw]
          · simp [Function.update_of_ne hj, hwait j]
        · intro j
          by_cases hj : j = i
          · subst hj; simp [ThreadPhase.isUnarrived, ThreadPhase.isHolding]
          · simp [Function.update_of_ne hj, hno_unarr j, hnoh j hj]
        · intro j hji
          simp [Function.update_of_ne hji, (hno j).1]
      · rcases hC with ⟨_, _, _, _, _, _, hno, _⟩
        have := (hno i).2; rw [hp] at this; simp [ThreadPhase.isHolding] at this
      · rcases hD with ⟨_, _, _, _, hno⟩
        have := (hno i).2.1; rw [hp] at this; simp [ThreadPhase.isHolding] at this
  | lastPutAndDrop i hp =>
    have hhc : (BarrierState.mk (Function.update s.phase i .woken) (some (0, []))
        (s.refCount - 1) s.spawned s.spawnerActive s.awakening).handleCount + 1 =
        s.handleCount := by
      dsimp only [BarrierState.handleCount]
      exact filter_card_update_dec s.phase ThreadPhase.holdsHandle i .woken
        (by simp [hp, ThreadPhase.holdsHandle]) rfl
    have hni_unsp : ¬ s.spawned ≤ i.val := fun hle => by
      have := (hunsp i).2 hle; rw [hp] at this; cases this
    refine ⟨hspLe, ?_, hactEq, by dsimp only; omega, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [hni_unsp]
      · simp [Function.update_of_ne hj, hunsp j]
    · rcases hmode with hA | hB | hC | hD
      · rcases hA with ⟨_, _, _, _, _, _, _, hno, _, _⟩
        exact absurd hp (hno i).2.1
      · rcases hB with ⟨_, _, _, _, _, _, _, _, _, _, _, hno, _⟩
        exact absurd hp (hno i).1
      · right; right; right
        rcases hC with ⟨h, _, hph, hnd, hltaw, hwait, hno, hnol⟩
        have hhi : i = h := by
          by_contra hne; exact hnol i hne hp
        subst hhi
        refine ⟨rfl, hnd, hltaw, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst hj
            have hnw : j.val ∉ s.awakening := fun hm => by
              have := (hwait j).2 hm; rw [hp] at this; cases this
            simp [hnw]
          · simp [Function.update_of_ne hj, hwait j]
        · intro j
          by_cases hj : j = i
          · subst hj; simp [ThreadPhase.isUnarrived, ThreadPhase.isHolding]
          · simp [Function.update_of_ne hj, (hno j).1, (hno j).2, hnol j hj]
      · rcases hD with ⟨_, _, _, _, hno⟩
        exact absurd hp (hno i).2.2
  | awake w ws ha hp =>
    have hhc : (BarrierState.mk (Function.update s.phase w .woken) s.cell s.refCount
        s.spawned s.spawnerActive ws).handleCount = s.handleCount := by
      dsimp only [BarrierState.handleCount]
      exact filter_card_update_same s.phase ThreadPhase.holdsHandle w .woken
        (by simp [hp, ThreadPhase.holdsHandle])
    have hnw_unsp : ¬ s.spawned ≤ w.val := fun hle => by
      have := (hunsp w).2 hle; rw [hp] at this; cases this
    refine ⟨hspLe, ?_, hactEq, by rw [hhc]; exact hrc, ?_⟩
    · intro j
      by_cases hj : j = w
      · subst hj; simp [hnw_unsp]
      · simp [Function.update_of_ne hj, hunsp j]
    · rcases hmode with hA | hB | hC | hD
      · rcases hA with ⟨_, _, _, haw, _⟩; rw [ha] at haw; cases haw
      · rcases hB with ⟨_, _, _, _, haw, _⟩; rw [ha] at haw; cases haw
      · right; right; left
        rcases hC with ⟨h, hcell, hph, hnd, hltaw, hwait, hno, hnol⟩
        rw [ha] at hnd hltaw hwait
        rcases List.nodup_cons.1 hnd with ⟨hnmem, hnd'⟩
        have hne : h ≠ w := fun heq => by subst heq; rw [hp] at hph; cases hph
        refine ⟨h, hcell, by simp [Function.update_of_ne hne, hph], hnd',
          fun u hu => hltaw u (List.mem_cons_of_mem _ hu), ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = w
          · subst hj; simp [hnmem]
          · have hneval : j.val ≠ w.val := fun heq => hj (Fin.ext heq)
            simp [Function.update_of_ne hj, hwait j, List.mem_cons, hneval]
        · intro j
          by_cases hj : j = w
          · subst hj; simp [ThreadPhase.isUnarrived, ThreadPhase.isHolding]
          · simp [Function.update_of_ne hj, hno j]
        · intro j hjh
          by_cases hj : j = w
          · subst hj; simp
          · simp [Function.update_of_ne hj, hnol j hjh]
      · right; right; right
        rcases hD with ⟨hcell, hnd, hltaw, hwait, hno⟩
        rw [ha] at hnd hltaw hwait
        rcases List.nodup_cons.1 hnd with ⟨hnmem, hnd'⟩
        refine ⟨hcell, hnd', fun u hu => hltaw u (List.mem_cons_of_mem _ hu), ?_, ?_⟩
        · intro j
          by_cases hj : j = w
          · subst hj; simp [hnmem]
          · have hneval : j.val ≠ w.val := fun heq => hj (Fin.ext heq)
            simp [Function.update_of_ne hj, hwait j, List.mem_cons, hneval]
        · intro j
          by_cases hj : j = w
          · subst hj; simp [ThreadPhase.isUnarrived, ThreadPhase.isHolding]
          · simp [Function.update_of_ne hj, hno j]
  | finish i hp =>
    have hhc : (BarrierState.mk (Function.update s.phase i .done) s.cell s.refCount
        s.spawned s.spawnerActive s.awakening).handleCount = s.handleCount := by
      dsimp only [BarrierState.handleCount]
      exact filter_card_update_same s.phase ThreadPhase.holdsHandle i .done
        (by simp [hp, ThreadPhase.holdsHandle])
    have hni_unsp : ¬ s.spawned ≤ i.val := fun hle => by
      have := (hunsp i).2 hle; rw [hp] at this; cases this
    refine ⟨hspLe, ?_, hactEq, by rw [hhc]; exact hrc, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [hni_unsp]
      · simp [Function.update_of_ne hj, hunsp j]
    · rcases hmode with hA | hB | hC | hD
      · rcases hA with ⟨_, _, _, _, _, _, _, hno, _, _⟩
        exact absurd hp (hno i).2.2.1
      · rcases hB with ⟨_, _, _, _, _, _, _, _, _, _, _, hno, _⟩
        exact absurd hp (hno i).2.1
      · right; right; left
        rcases hC with ⟨h, hcell, hph, hnd, hltaw, hwait, hno, hnol⟩
        have hne : h ≠ i := fun heq => by subst heq; rw [hp] at hph; cases hph
        refine ⟨h, hcell, by simp [Function.update_of_ne hne, hph], hnd, hltaw, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst hj
            have hnw : j.val ∉ s.awakening := fun hm => by
              have := (hwait j).2 hm; rw [hp] at this; cases this
            simp [hnw]
          · simp [Function.update_of_ne hj, hwait j]
        · intro j
          by_cases hj : j = i
          · subst hj; simp [ThreadPhase.isUnarrived, ThreadPhase.isHolding]
          · simp [Function.update_of_ne hj, hno j]
        · intro j hjh
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj, hnol j hjh]
      · right; right; right
        rcases hD with ⟨hcell, hnd, hltaw, hwait, hno⟩
        refine ⟨hcell, hnd, hltaw, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst hj
            have hnw : j.val ∉ s.awakening := fun hm => by
              have := (hwait j).2 hm; rw [hp] at this; cases this
            simp [hnw]
          · simp [Function.update_of_ne hj, hwait j]
        · intro j
          by_cases hj : j = i
          · subst hj; simp [ThreadPhase.isUnarrived, ThreadPhase.isHolding]
          · simp [Function.update_of_ne hj, hno j]

/-- `BarrierInv` is a multi-step invariant of `barrierLTS N`. -/
theorem barrier_inv_mtr (N : ℕ) : (barrierLTS N).MTrInv BarrierInv :=
  (barrierLTS N).mtrInv_of_trInv (barrier_inv_tr N)

/-- §1.7 (`main.tex:840–967`): **Barrier synchronization property**. Along every concurrent
interleaving of `mainb(; N)`, if any thread `i` has been woken or finished post-barrier work, then
all `N` threads have already reached the barrier (none remain `unspawned` or `beforeWork`). -/
theorem barrier_sync_property (N : ℕ) (μs : List (BarrierAction N)) (s : BarrierState N)
    (hreach : (barrierLTS N).MTr (barrierInit N) μs s)
    (i : Fin N) (hw : s.phase i = .woken ∨ s.phase i = .done) :
    ∀ j : Fin N, s.phase j ≠ .unspawned ∧ s.phase j ≠ .beforeWork := by
  have hinv := barrier_inv_mtr N (barrierInit N) μs s hreach (barrierInit_inv N)
  rcases hinv.2.2.2.2 with hA | hB | hC | hD
  · rcases hA with ⟨_, _, _, _, _, _, _, hno, _, _⟩
    rcases hw with h | h
    · exact absurd h (hno i).2.2.1
    · exact absurd h (hno i).2.2.2
  · rcases hB with ⟨_, _, _, _, _, _, _, _, _, _, _, hno, _⟩
    rcases hw with h | h
    · exact absurd h (hno i).2.1
    · exact absurd h (hno i).2.2
  · rcases hC with ⟨_, _, _, _, _, _, hno, _⟩
    intro j
    have hu := (hno j).1
    constructor <;> intro h <;> rw [h] at hu <;> simp [ThreadPhase.isUnarrived] at hu
  · rcases hD with ⟨_, _, _, _, hno⟩
    intro j
    have hu := (hno j).1
    constructor <;> intro h <;> rw [h] at hu <;> simp [ThreadPhase.isUnarrived] at hu

/-- Terminal predicate for `mainb(; N)`: spawner finished, no pending wakeups, all threads done. -/
@[expose] def BarrierState.isTerminal {N : ℕ} (s : BarrierState N) : Prop :=
  s.spawnerActive = false ∧ s.awakening = [] ∧ ∀ i : Fin N, s.phase i = .done

/-- §1.7 (`main.tex:967`): **Deadlock freedom** of `mainb(; N)`. Every reachable non-terminal
configuration can take a concurrent transition. -/
theorem barrier_deadlock_free (N : ℕ) (μs : List (BarrierAction N)) (s : BarrierState N)
    (hreach : (barrierLTS N).MTr (barrierInit N) μs s)
    (hnt : ¬ s.isTerminal) :
    ∃ a s', (barrierLTS N).Tr s a s' := by
  have hinv := barrier_inv_mtr N (barrierInit N) μs s hreach (barrierInit_inv N)
  rcases hinv with ⟨hspLe, hunsp, hactEq, _, hmode⟩
  by_cases hsp : s.spawnerActive = true
  · by_cases hlt : s.spawned < N
    · exact ⟨.spawn ⟨s.spawned, hlt⟩, _,
        BarrierStep.spawn s hsp hlt ((hunsp ⟨s.spawned, hlt⟩).2 (Nat.le_refl _))⟩
    · exact ⟨.spawnDrop, _, BarrierStep.spawnDrop s hsp (by omega)⟩
  · have hspF : s.spawnerActive = false := by cases h' : s.spawnerActive <;> simp_all
    have hspN : s.spawned = N := hactEq hspF
    have hno_unsp : ∀ i : Fin N, s.phase i ≠ .unspawned := fun i h => by
      have := (hunsp i).1 h; omega
    rcases hmode with hA | hB | hC | hD
    · rcases hA with ⟨rem, ws, hcell, haw, _, _, _, _, hrem, hzero⟩
      by_cases hr0 : rem = 0
      · have hN0 : N = 0 := hzero hr0
        exfalso; apply hnt
        exact ⟨hspF, haw, fun i => absurd i.isLt (by omega)⟩
      · have hpos : 0 < s.unarrivedCount := by omega
        obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hbw : s.phase i = .beforeWork := by
          cases hp : s.phase i <;> simp [hp, ThreadPhase.isUnarrived] at hi
          · exact absurd hp (hno_unsp i)
          · rfl
        exact ⟨.takeCell i, _, BarrierStep.takeCell s i rem ws hbw hcell⟩
    · rcases hB with ⟨h, rem, ws, _, _, hph, hge, _⟩
      by_cases h1 : rem = 1
      · subst h1; exact ⟨.lastFork h, _, BarrierStep.lastFork s h ws hph⟩
      · exact ⟨.putAndDrop h, _, BarrierStep.putAndDrop s h rem ws hph (by omega)⟩
    · rcases hC with ⟨h, _, hph, _⟩
      exact ⟨.lastPutAndDrop h, _, BarrierStep.lastPutAndDrop s h hph⟩
    · rcases hD with ⟨_, _, hltaw, hwait, hno⟩
      cases haw : s.awakening with
      | cons w ws =>
        have hwlt : w < N := hltaw w (by simp [haw])
        let wf : Fin N := ⟨w, hwlt⟩
        have hpw : s.phase wf = .waiting := (hwait wf).2 (by simp [haw, wf])
        exact ⟨.awake wf, _, BarrierStep.awake s wf ws haw hpw⟩
      | nil =>
        have hnw : ∀ i : Fin N, s.phase i ≠ .waiting := fun i h => by
          have := (hwait i).1 h; simp [haw] at this
        have hex : ∃ i : Fin N, s.phase i ≠ .done := by
          by_contra hall
          push Not at hall
          exact hnt ⟨hspF, haw, hall⟩
        obtain ⟨i, hi⟩ := hex
        have hwok : s.phase i = .woken := by
          have hnoi := hno i
          cases hp : s.phase i
          · exact absurd hp (hno_unsp i)
          · rw [hp] at hnoi; simp [ThreadPhase.isUnarrived] at hnoi
          · rw [hp] at hnoi; simp [ThreadPhase.isHolding] at hnoi
          · exact absurd hp hnoi.2.2
          · exact absurd hp (hnw i)
          · rfl
          · exact absurd hp hi
        exact ⟨.finish i, _, BarrierStep.finish s i hwok⟩

private def phaseRank : ThreadPhase → ℕ
  | .unspawned => 6
  | .beforeWork => 5
  | .holding _ _ => 4
  | .lastReleasing => 3
  | .waiting => 2
  | .woken => 1
  | .done => 0

private def barrierMeasure {N : ℕ} (s : BarrierState N) : ℕ :=
  (if s.spawnerActive then 1 else 0) + ∑ i : Fin N, phaseRank (s.phase i)

private theorem sum_update_lt {N : ℕ} (f : Fin N → ThreadPhase) (i : Fin N) (v : ThreadPhase)
    (hlt : phaseRank v < phaseRank (f i)) :
    (∑ j : Fin N, phaseRank (Function.update f i v j)) < ∑ j : Fin N, phaseRank (f j) := by
  have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin N => phaseRank (Function.update f i v j))
    (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j : Fin N => phaseRank (f j))
    (Finset.mem_univ i)
  have heq : ∑ j ∈ Finset.univ.erase i, phaseRank (Function.update f i v j) =
      ∑ j ∈ Finset.univ.erase i, phaseRank (f j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← h1, ← h2, heq, Function.update_self]
  omega

private theorem barrierStep_decreases {N : ℕ} {s s' : BarrierState N} {a : BarrierAction N}
    (hstep : BarrierStep s a s') : barrierMeasure s' < barrierMeasure s := by
  cases hstep with
  | spawn _ hlt hu =>
    dsimp only [barrierMeasure]
    have hlt' := sum_update_lt s.phase ⟨s.spawned, hlt⟩ .beforeWork (by simp [hu, phaseRank])
    omega
  | spawnDrop hact _ =>
    dsimp only [barrierMeasure]
    rw [hact]
    simp
  | takeCell i rem ws hp _ =>
    dsimp only [barrierMeasure]
    have hlt' := sum_update_lt s.phase i (.holding rem ws) (by simp [hp, phaseRank])
    omega
  | putAndDrop i rem ws hp _ =>
    dsimp only [barrierMeasure]
    have hlt' := sum_update_lt s.phase i .waiting (by simp [hp, phaseRank])
    omega
  | lastFork i ws hp =>
    dsimp only [barrierMeasure]
    have hlt' := sum_update_lt s.phase i .lastReleasing (by simp [hp, phaseRank])
    omega
  | lastPutAndDrop i hp =>
    dsimp only [barrierMeasure]
    have hlt' := sum_update_lt s.phase i .woken (by simp [hp, phaseRank])
    omega
  | awake w _ _ hp =>
    dsimp only [barrierMeasure]
    have hlt' := sum_update_lt s.phase w .woken (by simp [hp, phaseRank])
    omega
  | finish i hp =>
    dsimp only [barrierMeasure]
    have hlt' := sum_update_lt s.phase i .done (by simp [hp, phaseRank])
    omega

private theorem barrier_sn {N : ℕ} (s : BarrierState N) :
    Relation.SN (barrierLTS N).UnlabelledTr s := by
  suffices h : ∀ n : ℕ, ∀ st : BarrierState N, barrierMeasure st = n →
      Relation.SN (barrierLTS N).UnlabelledTr st from
    h (barrierMeasure s) s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro st hst
    refine Acc.intro st ?_
    rintro st' ⟨a, hstep⟩
    exact ih (barrierMeasure st') (hst ▸ barrierStep_decreases hstep) st' rfl

/-- §1.7 (`main.tex:967`): **Strong normalization / livelock freedom** (`Cslib.LTS.Terminating`)
of `barrierLTS N` from every state. -/
theorem barrierLTS_terminating (N : ℕ) : (barrierLTS N).Terminating :=
  ⟨⟨barrier_sn⟩⟩

/-- §1.7 (`main.tex:967`): `mainb(; N)` is strongly normalizing in `barrierLTS N`. -/
theorem barrier_terminating (N : ℕ) :
    Relation.SN (barrierLTS N).UnlabelledTr (barrierInit N) :=
  barrier_sn (barrierInit N)

/-- §1.7 (`main.tex:967`): **Memory safety on termination**. Every reachable terminal state of
`mainb(; N)` has `refCount = 0` (the barrier cell is deallocated with zero leaks), empty wake-up
queue, and all `N` threads finished. -/
theorem barrier_memory_safe (N : ℕ) (μs : List (BarrierAction N)) (s : BarrierState N)
    (hreach : (barrierLTS N).MTr (barrierInit N) μs s)
    (hterm : s.isTerminal) :
    s.refCount = 0 ∧ s.awakening = [] ∧ ∀ i : Fin N, s.phase i = .done := by
  have hinv := barrier_inv_mtr N (barrierInit N) μs s hreach (barrierInit_inv N)
  rcases hterm with ⟨hspF, haw, hdone⟩
  have hhc0 : s.handleCount = 0 := by
    dsimp only [BarrierState.handleCount]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp [hdone i, ThreadPhase.holdsHandle]
  have hrc0 : s.refCount = 0 := by
    have hrc := hinv.2.2.2.1
    rw [hspF, hhc0] at hrc
    simpa using hrc
  exact ⟨hrc0, haw, hdone⟩

/-- Non-vacuity witness for §1.7: concrete complete concurrent execution of `mainb(; 2)` reaching a
terminal, memory-safe (`refCount = 0`) configuration where both threads synchronize and finish. -/
theorem barrier_witness_two_threads :
    ∃ μs s, (barrierLTS 2).MTr (barrierInit 2) μs s ∧ s.isTerminal ∧ s.refCount = 0 := by
  let t0 : Fin 2 := ⟨0, by decide⟩
  let t1 : Fin 2 := ⟨1, by decide⟩
  let s0 := barrierInit 2
  let s1 : BarrierState 2 :=
    { s0 with phase := Function.update s0.phase t0 .beforeWork, refCount := 2, spawned := 1 }
  let s2 : BarrierState 2 :=
    { s1 with phase := Function.update s1.phase t1 .beforeWork, refCount := 3, spawned := 2 }
  let s3 : BarrierState 2 := { s2 with refCount := 2, spawnerActive := false }
  let s4 : BarrierState 2 :=
    { s3 with phase := Function.update s3.phase t0 (.holding 2 []), cell := none }
  let s5 : BarrierState 2 :=
    { s4 with phase := Function.update s4.phase t0 .waiting, cell := some (1, [0]), refCount := 1 }
  let s6 : BarrierState 2 :=
    { s5 with phase := Function.update s5.phase t1 (.holding 1 [0]), cell := none }
  let s7 : BarrierState 2 :=
    { s6 with phase := Function.update s6.phase t1 .lastReleasing, awakening := [0] }
  let s8 : BarrierState 2 :=
    { s7 with phase := Function.update s7.phase t0 .woken, awakening := [] }
  let s9 : BarrierState 2 :=
    { s8 with phase := Function.update s8.phase t1 .woken, cell := some (0, []), refCount := 0 }
  let s10 : BarrierState 2 := { s9 with phase := Function.update s9.phase t0 .done }
  let s11 : BarrierState 2 := { s10 with phase := Function.update s10.phase t1 .done }
  refine ⟨[.spawn t0, .spawn t1, .spawnDrop, .takeCell t0, .putAndDrop t0,
    .takeCell t1, .lastFork t1, .awake t0, .lastPutAndDrop t1, .finish t0, .finish t1],
    s11, ?_, ⟨rfl, rfl, fun i => ?_⟩, rfl⟩
  · refine .stepL (BarrierStep.spawn s0 rfl (by decide) rfl) ?_
    refine .stepL (BarrierStep.spawn s1 rfl (by decide) (by decide)) ?_
    refine .stepL (BarrierStep.spawnDrop s2 rfl rfl) ?_
    refine .stepL (BarrierStep.takeCell s3 t0 2 [] (by decide) rfl) ?_
    refine .stepL (BarrierStep.putAndDrop s4 t0 2 [] (by decide) (by decide)) ?_
    refine .stepL (BarrierStep.takeCell s5 t1 1 [0] (by decide) rfl) ?_
    refine .stepL (BarrierStep.lastFork s6 t1 [0] (by decide)) ?_
    refine .stepL (BarrierStep.awake s7 t0 [] rfl (by decide)) ?_
    refine .stepL (BarrierStep.lastPutAndDrop s8 t1 (by decide)) ?_
    refine .stepL (BarrierStep.finish s9 t0 (by decide)) ?_
    exact .stepL (BarrierStep.finish s10 t1 (by decide)) .refl
  · cases i using Fin.cases with
    | zero => decide
    | succ i =>
      cases i using Fin.cases with
      | zero => decide
      | succ i => exact i.elim0

end Papers.arxiv_2505_20848
