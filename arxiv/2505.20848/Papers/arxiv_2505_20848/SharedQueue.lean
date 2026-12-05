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

public import Papers.arxiv_2505_20848.SharedQueueInv

/-!
# Mutable Shared Concurrent Queue — Headline Theorems: Section 1.10

This module proves the headline thread-safety, $O(1)$ step-bound, FIFO linearizability, memory-
safety, and LIFO-counterexample theorems for the concurrent shared mutable queue `lqueue` of
`arXiv:2505.20848` §1.10 (`main.tex:1115–1294`), building on `SharedQueueInv`.

## Main results

- `Papers.arxiv_2505_20848.queue_fifo_linearizable`: Across all concurrent interleavings,
  dequeued values form a FIFO prefix of enqueued values and quiescent chains match `enqLog.drop`.
- `Papers.arxiv_2505_20848.queue_deadlock_free`: Every reachable configuration with an active
  `enq`, active `deq`, or pending `share nn` writer can make progress.
- `Papers.arxiv_2505_20848.queue_enq_const_steps`, `queue_deq_const_steps`: $O(1)$ micro-step
  bounds independent of queue length (`main.tex:1118`).
- `Papers.arxiv_2505_20848.queue_memory_safe_on_drop`: After both `EnqI` and `DeqI` drop,
  draining pending writers and affine disposal frees every allocated cell (`refCount = 0`).
- `Papers.arxiv_2505_20848.lqueue_not_lifo`: Public counterexample proving `lqueue` is FIFO,
  not LIFO (`main.tex:1118`).
-/

public section

namespace Papers.arxiv_2505_20848

open Cslib

/-! ### Headline Theorems for Section 1.10 (`main.tex:1115–1294`) -/

/-- Auxiliary chain extraction: in any quiescent state (`writers = []`, `hdAlive = true`,
`deqPhase = .idle`), the mutable heap cells `[k, k + 1, ..., tlPtr]` hold the exact FIFO tail
`enqLog.drop k` ending at the sentinel `#Nil` cell `tlPtr`. -/
private theorem queue_heap_chain_aux (s : QueueState) (hinv : QueueInv s)
    (halive : s.hdAlive = true) (hnow : s.writers = []) (hidle : s.deqPhase = .idle) :
    ∀ k, s.hdPtr ≤ k → k ≤ s.tlPtr →
      (k = s.tlPtr → ∃ rc, s.heap k = some ⟨some .nil, rc⟩) ∧
      (k < s.tlPtr → ∃ v rc, s.heap k = some ⟨some (.next v (k + 1)), rc⟩ ∧
        s.enqLog[k]? = some v) := by
  rcases hinv with ⟨hht, htl, hhd, _, henq, hdeq, _, _, _, hcells⟩
  intro k hge hle
  have hk_lt : k < s.nextAddr := by
    cases h' : s.enqPhase <;> rw [h'] at henq <;> dsimp only at henq <;> omega
  obtain ⟨pay, rc, hcell, _, hlk, _, hpay⟩ := hcells k hk_lt
  have hnotnone : pay ≠ none := by
    intro hnone
    rcases hlk.1 hnone with ⟨w, hw, _, _⟩ | hnil | ⟨_, _, hnxt⟩
    · simp [hnow] at hw
    · rw [hidle] at hnil; cases hnil
    · rw [hidle] at hnxt; cases hnxt
  cases pay with
  | none => exact absurd rfl hnotnone
  | some node =>
    constructor
    · intro heq
      have hnil := (hpay node rfl).2.1 (by omega)
      exact ⟨rc, by rw [← hnil]; exact hcell⟩
    · intro hlt
      obtain ⟨val, hnode, hget⟩ :=
        ((hpay node rfl).2.2 hge hlt).2 (by simp [hnow]) |>.1 halive
      exact ⟨val, rc, by rw [← hnode]; exact hcell, hget⟩

/-- §1.10 (`main.tex:1115–1294`): **Concurrent FIFO linearizability**. Across EVERY concurrent
interleaving of `enq`, `deq`, and arbitrarily delayed/reordered `share nn` writers from
`lqueueInit`:
1. The sequence of dequeued values `s.deqLog` is always a prefix of the enqueued values `s.enqLog`
   (`s.deqLog = s.enqLog.take s.deqLog.length` and `s.deqLog.length ≤ s.enqLog.length`);
2. Whenever `deq` is idle (`hdAlive = true`, `deqPhase = .idle`) and pending writers have settled
   (`writers = []`), the mutable heap chain from `hdPtr` to `tlPtr` stores the exact un-dequeued
   FIFO suffix `s.enqLog.drop s.deqLog.length` ending at sentinel `tlPtr`. -/
theorem queue_fifo_linearizable (μs : List QueueAction) (s : QueueState)
    (hreach : queueLTS.MTr lqueueInit μs s) :
    s.deqLog = s.enqLog.take s.deqLog.length ∧
    s.deqLog.length ≤ s.enqLog.length ∧
    (s.hdAlive = true → s.writers = [] → s.deqPhase = .idle →
      (∃ rc, s.heap s.tlPtr = some ⟨some .nil, rc⟩) ∧
      ∀ k, s.hdPtr ≤ k → k < s.tlPtr →
        ∃ v rc, s.heap k = some ⟨some (.next v (k + 1)), rc⟩ ∧ s.enqLog[k]? = some v) := by
  have hinv := queue_inv_mtr lqueueInit μs s hreach lqueueInit_inv
  have hle : s.deqLog.length ≤ s.enqLog.length := by
    have h1 := hinv.1; have h2 := hinv.2.1; have h3 := hinv.2.2.1; omega
  refine ⟨hinv.2.2.2.1, hle, fun halive hnow hidle => ?_⟩
  have hchain := queue_heap_chain_aux s hinv halive hnow hidle
  exact ⟨(hchain s.tlPtr hinv.1 (Nat.le_refl _)).1 rfl,
    fun k hge hlt => (hchain k hge (Nat.le_of_lt hlt)).2 hlt⟩

/-- §1.10 (`main.tex:1293–1294`): **Deadlock freedom** of `lqueue`. From every reachable state
where at least one operation is in progress (`enqPhase` active, `deqPhase` active, or a `share nn`
writer pending), some concurrent thread can immediately take a step — even when `hdPtr = tlPtr`
and `deq` competes with a writer on the sentinel node. -/
theorem queue_deadlock_free (μs : List QueueAction) (s : QueueState)
    (hreach : queueLTS.MTr lqueueInit μs s)
    (hactive : (s.enqPhase ≠ .idle ∧ s.enqPhase ≠ .dropped) ∨
               (s.deqPhase ≠ .idle ∧ s.deqPhase ≠ .dropped) ∨
               s.writers ≠ []) :
    ∃ a s', queueLTS.Tr s a s' := by
  have hinv := queue_inv_mtr lqueueInit μs s hreach lqueueInit_inv
  have hfull := hinv
  rcases hinv with ⟨hht, htl, hhd, _, henq, hdeq, hnd, hwinfo, _, hcells⟩
  -- 1. If any writer is already holding its lock, it can immediately `writerPutDrop`!
  by_cases hlockedW : ∃ w ∈ s.writers, w.locked = true
  · rcases hlockedW with ⟨w, hwm, hwlk⟩
    rcases List.append_of_mem hwm with ⟨pre, post, hwEq⟩
    have hw_lt : w.sn < s.nextAddr := by
      have := (hwinfo w hwm).1
      cases h' : s.enqPhase <;> rw [h'] at henq <;> dsimp only at henq <;> omega
    obtain ⟨pay, rc, hcell, hrc, hlk, _, _⟩ := hcells w.sn hw_lt
    have hpNone : pay = none := hlk.2 (Or.inl ⟨w, hwm, rfl, hwlk⟩)
    subst hpNone
    have hrcPos : rc ≥ 1 := hrc ▸ liveRefs_pos_of_mem_writers hwm
    have hwMk : w = ⟨w.sn, w.val, w.nn, true⟩ := WriterTask.ext rfl rfl rfl hwlk
    rw [hwMk] at hwEq
    exact ⟨.writerPutDrop w.sn, _, QueueStep.writerPutDrop s pre post w.sn w.nn w.val rc
      hwEq hcell hrcPos⟩
  · push Not at hlockedW
    -- 2. Check active `enqPhase`
    cases henqP : s.enqPhase with
    | allocating v =>
      rw [henqP] at henq
      exact ⟨.enqAllocTakeTl, _, QueueStep.enqAllocTakeTl s v henqP henq.1 henq.2.1⟩
    | holdingTl v sn nn =>
      rw [henqP] at henq
      exact ⟨.enqCommit v, _, QueueStep.enqCommit s v sn nn henqP henq.2.1⟩
    | idle | dropped =>
      -- 3. Check active `deqPhase`
      cases hdeqP : s.deqPhase with
      | starting =>
        rw [hdeqP] at hdeq
        exact ⟨.deqTakeHd, _, QueueStep.deqTakeHd s hdeqP hdeq.1 hdeq.2⟩
      | tookHd hp =>
        rw [hdeqP] at hdeq
        have hhp_lt : hp < s.nextAddr := by
          cases h' : s.enqPhase <;> rw [h'] at henq <;> dsimp only at henq <;> omega
        obtain ⟨pay, rc, hcell, _, hlk, _, _⟩ := hcells hp hhp_lt
        have hpNotNone : pay ≠ none := by
          intro hnone
          rcases hlk.1 hnone with ⟨w, hwm, _, hwlk⟩ | hnil | ⟨_, _, hnxt⟩
          · exact hlockedW w hwm hwlk
          · rw [hdeqP] at hnil; cases hnil
          · rw [hdeqP] at hnxt; cases hnxt
        cases pay with
        | none => exact absurd rfl hpNotNone
        | some node =>
          cases node with
          | nil => exact ⟨.deqTakeHpNil, _, QueueStep.deqTakeHpNil s hp rc hdeqP hcell⟩
          | next val lh =>
            exact ⟨.deqTakeHpNext, _, QueueStep.deqTakeHpNext s hp lh val rc hdeqP hcell⟩
      | tookHpNil hp =>
        rw [hdeqP] at hdeq
        have hhp_lt : hp < s.nextAddr := by
          cases h' : s.enqPhase <;> rw [h'] at henq <;> dsimp only at henq <;> omega
        obtain ⟨pay, rc, hcell, _, hlk, _, _⟩ := hcells hp hhp_lt
        have hpNone : pay = none := hlk.2 (Or.inr (Or.inl hdeqP))
        subst hpNone
        exact ⟨.deqReturnNone, _, QueueStep.deqReturnNone s hp rc hdeqP hcell⟩
      | tookHpNext hp val lh =>
        rw [hdeqP] at hdeq
        have hhp_lt : hp < s.nextAddr := by
          cases h' : s.enqPhase <;> rw [h'] at henq <;> dsimp only at henq <;> omega
        obtain ⟨pay, rc, hcell, hrc, hlk, _, _⟩ := hcells hp hhp_lt
        have hpNone : pay = none := hlk.2 (Or.inr (Or.inr ⟨val, lh, hdeqP⟩))
        subst hpNone
        have hrcPos : rc ≥ 1 := by
          rw [hrc, hdeq.2.2.1]; exact liveRefs_pos_of_hdAlive hdeq.1
        exact ⟨.deqReturnSome val, _,
          QueueStep.deqReturnSome s hp lh val rc hdeqP hcell hrcPos⟩
      | idle | dropped =>
        -- 4. Both `enq` and `deq` are idle/dropped, so `writers ≠ []`!
        have hwne : s.writers ≠ [] := by
          rcases hactive with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
          · rw [henqP] at h1 h2; simp at h1 h2
          · rw [hdeqP] at h1 h2; simp at h1 h2
          · exact h3
        cases hws : s.writers with
        | nil => exact absurd hws hwne
        | cons w ws =>
          have hwm : w ∈ s.writers := by simp [hws]
          have hwF : w.locked = false := by
            cases h' : w.locked with
            | false => rfl
            | true => exact absurd h' (hlockedW w hwm)
          have hw_lt : w.sn < s.nextAddr := by
            have := (hwinfo w hwm).1
            cases h' : s.enqPhase <;> rw [h'] at henq <;> dsimp only at henq <;> omega
          obtain ⟨pay, rc, hcell, _, hlk, _, hpay⟩ := hcells w.sn hw_lt
          have hpNotNone : pay ≠ none := by
            intro hnone
            rcases hlk.1 hnone with ⟨u, hum, _, hulk⟩ | hnil | ⟨_, _, hnxt⟩
            · exact hlockedW u hum hulk
            · rw [hdeqP] at hnil; cases hnil
            · rw [hdeqP] at hnxt; cases hnxt
          cases pay with
          | none => exact absurd rfl hpNotNone
          | some node =>
            have hinfo := hwinfo w hwm
            have hnil : node = .nil :=
              ((hpay node rfl).2.2 hinfo.2.2.2 hinfo.1).1 ⟨w, hwm, rfl⟩
            subst hnil
            have hwMk : w = ⟨w.sn, w.val, w.nn, false⟩ := WriterTask.ext rfl rfl rfl hwF
            rw [hwMk] at hws
            exact ⟨.writerTake w.sn, _,
              QueueStep.writerTake s [] ws w.sn w.nn w.val rc (by simpa using hws) hcell⟩

/-- §1.10 (`main.tex:1118`): **$O(1)$ enqueue step bound**. From any reachable state with
`enqPhase = .idle` and `tlAlive = true`, enqueueing any `v : ℤ` completes at the `EnqI` interface
in exactly `3` steps (independent of queue length `s.enqLog.length`), committing `v` to `enqLog`. -/
theorem queue_enq_const_steps (μs : List QueueAction) (s : QueueState)
    (hreach : queueLTS.MTr lqueueInit μs s)
    (hidle : s.enqPhase = .idle) (halive : s.tlAlive = true) (v : ℤ) :
    ∃ s', queueLTS.MTr s [.enqInvoke v, .enqAllocTakeTl, .enqCommit v] s' ∧
      s'.enqPhase = .idle ∧ s'.enqLog = s.enqLog ++ [v] := by
  have hinv := queue_inv_mtr lqueueInit μs s hreach lqueueInit_inv
  have henq := hinv.2.2.2.2.1
  rw [hidle] at henq
  refine ⟨_, .stepL (QueueStep.enqInvoke s v hidle halive)
    (.stepL (QueueStep.enqAllocTakeTl _ v rfl halive henq.2.1)
      (.stepL (QueueStep.enqCommit _ v s.tlPtr s.nextAddr rfl rfl) .refl)), rfl, rfl⟩

/-- §1.10 (`main.tex:1118`): **$O(1)$ dequeue step bound**. From any reachable state with
`deqPhase = .idle`, `hdAlive = true`, and no writer currently locking `hdPtr`, a full dequeue
completes in exactly `4` micro-steps (independent of queue length), returning either `#None` or
`#Some val` where `val` is the FIFO head. -/
theorem queue_deq_const_steps (μs : List QueueAction) (s : QueueState)
    (hreach : queueLTS.MTr lqueueInit μs s)
    (hidle : s.deqPhase = .idle) (halive : s.hdAlive = true)
    (hunlocked : ∀ w ∈ s.writers, w.sn = s.hdPtr → w.locked = false) :
    ∃ (act : QueueAction × QueueAction) (s' : QueueState),
      queueLTS.MTr s [.deqInvoke, .deqTakeHd, act.1, act.2] s' ∧
      s'.deqPhase = .idle ∧
      ((act.2 = .deqReturnNone ∧ s'.deqLog = s.deqLog) ∨
       (∃ val, act.2 = .deqReturnSome val ∧ s'.deqLog = s.deqLog ++ [val])) := by
  have hinv := queue_inv_mtr lqueueInit μs s hreach lqueueInit_inv
  rcases hinv with ⟨hht, htl, hhd, _, henq, hdeq, _, _, _, hcells⟩
  rw [hidle] at hdeq
  have hhd_lt : s.hdPtr < s.nextAddr := by
    cases h' : s.enqPhase <;> rw [h'] at henq <;> dsimp only at henq <;> omega
  obtain ⟨pay, rc, hcell, hrc, hlk, _, _⟩ := hcells s.hdPtr hhd_lt
  have hpNotNone : pay ≠ none := by
    intro hnone
    rcases hlk.1 hnone with ⟨w, hwm, hwsn, hwlk⟩ | hnil | ⟨_, _, hnxt⟩
    · have := hunlocked w hwm hwsn; rw [hwlk] at this; cases this
    · rw [hidle] at hnil; cases hnil
    · rw [hidle] at hnxt; cases hnxt
  cases pay with
  | none => exact absurd rfl hpNotNone
  | some node =>
    cases node with
    | nil =>
      refine ⟨(.deqTakeHpNil, .deqReturnNone), _,
        .stepL (QueueStep.deqInvoke s hidle halive)
          (.stepL (QueueStep.deqTakeHd _ rfl halive hdeq.2)
            (.stepL (QueueStep.deqTakeHpNil _ s.hdPtr rc rfl hcell)
              (.stepL (QueueStep.deqReturnNone _ s.hdPtr rc rfl (by simp)) .refl))),
        rfl, Or.inl ⟨rfl, rfl⟩⟩
    | next val lh =>
      have hrcPos : rc ≥ 1 := hrc ▸ liveRefs_pos_of_hdAlive halive
      refine ⟨(.deqTakeHpNext, .deqReturnSome val), _,
        .stepL (QueueStep.deqInvoke s hidle halive)
          (.stepL (QueueStep.deqTakeHd _ rfl halive hdeq.2)
            (.stepL (QueueStep.deqTakeHpNext _ s.hdPtr lh val rc rfl hcell)
              (.stepL (QueueStep.deqReturnSome _ s.hdPtr lh val rc rfl
                (by simp) hrcPos) .refl))),
        rfl, Or.inr ⟨val, rfl, rfl⟩⟩

private theorem mtr_trans_q {s₁ s₂ s₃ : QueueState} {μs₁ μs₂ : List QueueAction}
    (h₁ : queueLTS.MTr s₁ μs₁ s₂) (h₂ : queueLTS.MTr s₂ μs₂ s₃) :
    queueLTS.MTr s₁ (μs₁ ++ μs₂) s₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | stepL hstep _ ih => exact .stepL hstep (ih h₂)

private theorem queue_drain_writers (n : ℕ) :
    ∀ s : QueueState, QueueInv s → s.hdAlive = false → s.tlAlive = false →
      s.writers.length = n →
      ∃ μs s', queueLTS.MTr s μs s' ∧ QueueInv s' ∧
        s'.hdAlive = false ∧ s'.tlAlive = false ∧ s'.writers = [] := by
  induction n with
  | zero =>
    intro s hinv hhdF htlF hlen
    exact ⟨[], s, .refl, hinv, hhdF, htlF, List.eq_nil_of_length_eq_zero hlen⟩
  | succ n ih =>
    intro s hinv hhdF htlF hlen
    cases hws : s.writers with
    | nil => simp [hws] at hlen
    | cons w ws =>
      have hlen' : ws.length = n := by
        rw [hws, List.length_cons] at hlen; exact Nat.succ.inj hlen
      have hdeqD : s.deqPhase = .dropped := by
        have h := hinv.2.2.2.2.2.1
        cases h' : s.deqPhase <;> rw [h'] at h <;> simp_all
      have henqD : s.enqPhase = .dropped := by
        have h := hinv.2.2.2.2.1
        cases h' : s.enqPhase <;> rw [h'] at h <;> simp_all
      have hw_lt : w.sn < s.nextAddr := by
        have h1 := (hinv.2.2.2.2.2.2.2.1 w (by simp [hws])).1
        have h2 := hinv.2.2.2.2.1; rw [henqD] at h2; omega
      obtain ⟨pay, rc, hcell, hrc, hlk, _, hpay⟩ := hinv.2.2.2.2.2.2.2.2.2 w.sn hw_lt
      have hrcPos : rc ≥ 1 := hrc ▸ liveRefs_pos_of_mem_writers (by simp [hws])
      cases hlkW : w.locked with
      | true =>
        have hpNone : pay = none := hlk.2 (Or.inl ⟨w, by simp [hws], rfl, hlkW⟩)
        subst hpNone
        have hwMk : w = ⟨w.sn, w.val, w.nn, true⟩ := WriterTask.ext rfl rfl rfl hlkW
        rw [hwMk] at hws
        have hstep := QueueStep.writerPutDrop s [] ws w.sn w.nn w.val rc
          (by simpa using hws) hcell hrcPos
        have hinv1 := queue_inv_tr s (.writerPutDrop w.sn) _ hstep hinv
        obtain ⟨μs, s', htr, hinv', h1, h2, h3⟩ := ih _ hinv1 hhdF htlF hlen'
        exact ⟨.writerPutDrop w.sn :: μs, s', .stepL hstep htr, hinv', h1, h2, h3⟩
      | false =>
        have hpNotNone : pay ≠ none := by
          intro hnone
          rcases hlk.1 hnone with ⟨u, hum, husn, hulk⟩ | hnil | ⟨_, _, hnxt⟩
          · rw [hws] at hum
            rcases List.mem_cons.1 hum with rfl | huws
            · rw [hlkW] at hulk; cases hulk
            · have hnd := hinv.2.2.2.2.2.2.1
              rw [hws, List.map_cons, List.nodup_cons] at hnd
              exact hnd.1 (List.mem_map.2 ⟨u, huws, husn⟩)
          · rw [hdeqD] at hnil; cases hnil
          · rw [hdeqD] at hnxt; cases hnxt
        cases pay with
        | none => exact absurd rfl hpNotNone
        | some node =>
          have hinfo := hinv.2.2.2.2.2.2.2.1 w (by simp [hws])
          have hnil : node = .nil :=
            ((hpay node rfl).2.2 hinfo.2.2.2 hinfo.1).1 ⟨w, by simp [hws], rfl⟩
          subst hnil
          have hwMk : w = ⟨w.sn, w.val, w.nn, false⟩ := WriterTask.ext rfl rfl rfl hlkW
          rw [hwMk] at hws
          let s1 : QueueState :=
            { s with
              heap := s.heap.set w.sn ⟨none, rc⟩,
              writers := [] ++ ⟨w.sn, w.val, w.nn, true⟩ :: ws }
          have hstep1 : queueLTS.Tr s (.writerTake w.sn) s1 :=
            QueueStep.writerTake s [] ws w.sn w.nn w.val rc (by simpa using hws) hcell
          have hinv1 := queue_inv_tr s (.writerTake w.sn) s1 hstep1 hinv
          have hstep2 := QueueStep.writerPutDrop s1 [] ws w.sn w.nn w.val rc
            rfl (by simp [s1]) hrcPos
          have hinv2 := queue_inv_tr s1 (.writerPutDrop w.sn) _ hstep2 hinv1
          obtain ⟨μs, s', htr, hinv', h1, h2, h3⟩ := ih _ hinv2 hhdF htlF hlen'
          exact ⟨.writerTake w.sn :: .writerPutDrop w.sn :: μs, s',
            .stepL hstep1 (.stepL hstep2 htr), hinv', h1, h2, h3⟩

private theorem queue_gc_sweep (k : ℕ) :
    ∀ s : QueueState, QueueInv s → s.hdAlive = false → s.tlAlive = false →
      s.writers = [] → k ≤ s.nextAddr →
      ∃ μs s', queueLTS.MTr s μs s' ∧ QueueInv s' ∧
        s'.hdAlive = false ∧ s'.tlAlive = false ∧ s'.writers = [] ∧
        s'.nextAddr = s.nextAddr ∧
        ∀ c, c < k → s'.heap c = some ⟨some .nil, 0⟩ := by
  induction k with
  | zero =>
    intro s hinv hhdF htlF hnow _
    exact ⟨[], s, .refl, hinv, hhdF, htlF, hnow, rfl, fun _ h => by omega⟩
  | succ k ih =>
    intro s hinv hhdF htlF hnow hkle
    obtain ⟨μs, s₁, htr, hinv₁, hhd₁, htl₁, hnow₁, hna₁, hlow⟩ :=
      ih s hinv hhdF htlF hnow (by omega)
    have hdeqD : s₁.deqPhase = .dropped := by
      have h := hinv₁.2.2.2.2.2.1
      cases h' : s₁.deqPhase <;> rw [h'] at h <;> simp_all
    have henqD : s₁.enqPhase = .dropped := by
      have h := hinv₁.2.2.2.2.1
      cases h' : s₁.enqPhase <;> rw [h'] at h <;> simp_all
    have hk_lt : k < s₁.nextAddr := by omega
    obtain ⟨pay, rc, hcell, hrc, hlk, _, hpay⟩ := hinv₁.2.2.2.2.2.2.2.2.2 k hk_lt
    have hrc0 : rc = 0 :=
      hrc.trans (liveRefs_eq_zero_of_dropped hhd₁ htl₁ hdeqD henqD hnow₁
        (fun hpos => hlow (k - 1) (by omega)))
    subst hrc0
    have hpNotNone : pay ≠ none := by
      intro hnone
      rcases hlk.1 hnone with ⟨w, hw, _, _⟩ | hnil | ⟨_, _, hnxt⟩
      · simp [hnow₁] at hw
      · rw [hdeqD] at hnil; cases hnil
      · rw [hdeqD] at hnxt; cases hnxt
    cases pay with
    | none => exact absurd rfl hpNotNone
    | some node =>
      cases node with
      | nil =>
        refine ⟨μs, s₁, htr, hinv₁, hhd₁, htl₁, hnow₁, hna₁, fun c hc => ?_⟩
        by_cases hck : c = k
        · subst hck; exact hcell
        · exact hlow c (by omega)
      | next val nxt =>
        have hk_lt_tl : k < s₁.tlPtr := by
          by_contra hge; have := (hpay _ rfl).2.1 (by omega); cases this
        have hk_ge_hd : s₁.hdPtr ≤ k := by
          by_contra hlt; have := (hpay _ rfl).1 (by omega); cases this
        have hnxtEq : nxt = k + 1 := by
          rcases ((hpay _ rfl).2.2 hk_ge_hd hk_lt_tl).2 (by simp [hnow₁]) |>.2 with h1 | ⟨_, h2, _⟩
          · cases h1
          · injection h2
        subst hnxtEq
        have hnxt_lt : k + 1 < s₁.nextAddr := by
          have h := hinv₁.2.2.2.2.1; rw [henqD] at h; omega
        obtain ⟨payn, rcn, hcelln, hrcn, _, _, _⟩ := hinv₁.2.2.2.2.2.2.2.2.2 (k + 1) hnxt_lt
        have hrcnPos : rcn ≥ 1 := hrcn ▸ liveRefs_pos_of_pred_next hcell
        have hstep : queueLTS.Tr s₁ (.gcDispose k)
            { s₁ with
              heap := (s₁.heap.set k ⟨some .nil, 0⟩).set (k + 1) ⟨payn, rcn - 1⟩ } :=
          QueueStep.gcDispose s₁ k (k + 1) val payn rcn hcell hcelln hrcnPos (by omega)
        have hinv₂ := queue_inv_tr s₁ (.gcDispose k) _ hstep hinv₁
        refine ⟨μs ++ [.gcDispose k], _, mtr_trans_q htr (.stepL hstep .refl),
          hinv₂, hhd₁, htl₁, hnow₁, hna₁, fun c hc => ?_⟩
        by_cases hck : c = k
        · subst c
          simp
        · have hne1 : c ≠ k + 1 := by omega
          simp [hne1, hck, hlow c (by omega)]

/-- §1.10 (`main.tex:1293–1294`): **Complete memory safety on drop**. From ANY reachable state of
`lqueue` where both `EnqI` and `DeqI` have been dropped (`hdAlive = false ∧ tlAlive = false`),
draining any remaining `share nn` writers and affine cell disposal reaches a state where EVERY
allocated cell `c < s'.nextAddr` has `refCount = 0` and payload `some .nil` (zero leaked cells,
zero dangling pointers). -/
theorem queue_memory_safe_on_drop (μs : List QueueAction) (s : QueueState)
    (hreach : queueLTS.MTr lqueueInit μs s)
    (hhdF : s.hdAlive = false) (htlF : s.tlAlive = false) :
    ∃ μs' s', queueLTS.MTr s μs' s' ∧
      s'.writers = [] ∧
      ∀ c, c < s'.nextAddr → s'.heap c = some ⟨some .nil, 0⟩ := by
  have hinv := queue_inv_mtr lqueueInit μs s hreach lqueueInit_inv
  obtain ⟨μs₁, s₁, htr₁, hinv₁, hhd₁, htl₁, hnow₁⟩ :=
    queue_drain_writers s.writers.length s hinv hhdF htlF rfl
  obtain ⟨μs₂, s₂, htr₂, _, _, _, hnow₂, hna₂, hall⟩ :=
    queue_gc_sweep s₁.nextAddr s₁ hinv₁ hhd₁ htl₁ hnow₁ (Nat.le_refl _)
  exact ⟨μs₁ ++ μs₂, s₂, mtr_trans_q htr₁ htr₂, hnow₂, hna₂ ▸ hall⟩

/-! ### Formalization Note Counterexample: `lqueue` Is FIFO, Not LIFO (`main.tex:1118`) -/

/-- §1.10 (`main.tex:1118`, Formalization Note): **Counterexample refuting the prose "LIFO" claim**.
Starting from `lqueueInit`, enqueueing `1`, then enqueueing `2`, completing both `share nn`
writers, and dequeueing returns `some 1` (first-in, first-out) rather than `some 2` (last-in,
first-out), and `some (1 : ℤ) ≠ some 2`. Moreover, by `queue_fifo_linearizable`, NO concurrent
execution of `lqueue` after enqueueing `[1, 2]` can ever dequeue `2` before `1`. -/
theorem lqueue_not_lifo :
    (∃ μs s, queueLTS.MTr lqueueInit μs s ∧
      s.enqLog = [1, 2] ∧ s.deqLog = [1] ∧ (some (1 : ℤ) ≠ some 2)) ∧
    (∀ μs s, queueLTS.MTr lqueueInit μs s → s.enqLog = [1, 2] → s.deqLog.length = 1 →
      s.deqLog = [1]) := by
  constructor
  · let s0 := lqueueInit
    let s1 : QueueState := { s0 with enqPhase := .allocating 1 }
    let s2 : QueueState :=
      { s1 with
        heap := s1.heap.set 1 ⟨some .nil, 2⟩, nextAddr := 2, tlLocked := true,
        enqPhase := .holdingTl 1 0 1 }
    let s3 : QueueState :=
      { s2 with
        tlPtr := 1, tlLocked := false, enqPhase := .idle,
        writers := [⟨0, 1, 1, false⟩], enqLog := [1] }
    let s4 : QueueState :=
      { s3 with heap := s3.heap.set 0 ⟨none, 2⟩, writers := [⟨0, 1, 1, true⟩] }
    let s5 : QueueState :=
      { s4 with heap := s4.heap.set 0 ⟨some (.next 1 1), 1⟩, writers := [] }
    let s6 : QueueState := { s5 with enqPhase := .allocating 2 }
    let s7 : QueueState :=
      { s6 with
        heap := s6.heap.set 2 ⟨some .nil, 2⟩, nextAddr := 3, tlLocked := true,
        enqPhase := .holdingTl 2 1 2 }
    let s8 : QueueState :=
      { s7 with
        tlPtr := 2, tlLocked := false, enqPhase := .idle,
        writers := [⟨1, 2, 2, false⟩], enqLog := [1, 2] }
    let s9 : QueueState :=
      { s8 with heap := s8.heap.set 1 ⟨none, 2⟩, writers := [⟨1, 2, 2, true⟩] }
    let s10 : QueueState :=
      { s9 with heap := s9.heap.set 1 ⟨some (.next 2 2), 1⟩, writers := [] }
    let s11 : QueueState := { s10 with deqPhase := .starting }
    let s12 : QueueState := { s11 with hdLocked := true, deqPhase := .tookHd 0 }
    let s13 : QueueState :=
      { s12 with heap := s12.heap.set 0 ⟨none, 1⟩, deqPhase := .tookHpNext 0 1 1 }
    let s14 : QueueState :=
      { s13 with
        heap := s13.heap.set 0 ⟨some .nil, 0⟩, hdPtr := 1, hdLocked := false,
        deqPhase := .idle, deqLog := [1] }
    refine ⟨[.enqInvoke 1, .enqAllocTakeTl, .enqCommit 1, .writerTake 0, .writerPutDrop 0,
      .enqInvoke 2, .enqAllocTakeTl, .enqCommit 2, .writerTake 1, .writerPutDrop 1,
      .deqInvoke, .deqTakeHd, .deqTakeHpNext, .deqReturnSome 1], s14, ?_, rfl, rfl, by decide⟩
    refine .stepL (QueueStep.enqInvoke s0 1 rfl rfl) ?_
    refine .stepL (QueueStep.enqAllocTakeTl s1 1 rfl rfl rfl) ?_
    refine .stepL (QueueStep.enqCommit s2 1 0 1 rfl rfl) ?_
    refine .stepL (QueueStep.writerTake s3 [] [] 0 1 1 2 rfl
      (by simp [s3, s2, s1, s0])) ?_
    refine .stepL (QueueStep.writerPutDrop s4 [] [] 0 1 1 2 rfl
      (by simp [s4]) (by decide)) ?_
    refine .stepL (QueueStep.enqInvoke s5 2 rfl rfl) ?_
    refine .stepL (QueueStep.enqAllocTakeTl s6 2 rfl rfl rfl) ?_
    refine .stepL (QueueStep.enqCommit s7 2 1 2 rfl rfl) ?_
    refine .stepL (QueueStep.writerTake s8 [] [] 1 2 2 2 rfl
      (by simp [s8, s7, s6, s5, s4, s3, s2])) ?_
    refine .stepL (QueueStep.writerPutDrop s9 [] [] 1 2 2 2 rfl
      (by simp [s9]) (by decide)) ?_
    refine .stepL (QueueStep.deqInvoke s10 rfl rfl) ?_
    refine .stepL (QueueStep.deqTakeHd s11 rfl rfl rfl) ?_
    refine .stepL (QueueStep.deqTakeHpNext s12 0 1 1 1 rfl
      (by simp [s12, s11, s10, s9, s8, s7, s6, s5])) ?_
    exact .stepL (QueueStep.deqReturnSome s13 0 1 1 1 rfl
      (by simp [s13]) (by decide)) .refl
  · intro μs s hreach henq hlen
    have hpref := (queue_fifo_linearizable μs s hreach).1
    rw [henq, hlen] at hpref
    exact hpref

end Papers.arxiv_2505_20848
