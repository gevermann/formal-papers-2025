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
public import Papers.arxiv_2504_06254.HarrisMichael
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Unsafe Traversal Counterexamples: Naive HP and SCOT Without `Hp3`

Formalizes the linked-list incompatibility and ablation results from `arXiv:2504.06254`
(§2.4, Fig. 1 `fig:SCOT_HL_HP`, `main.tex:195-207, 304`; §4.2, `main.tex:334-335`):

1. **Naive Hazard Pointers on Harris' Linked List** (`naiveHarrisLTS`):
   - Accessing the *first* logically deleted node `N2` immediately following an unmarked node `N1`
     is memory-safe because `N2`'s hazard pointer reservation is validated against the unmarked
     pointer `N1.next` prior to `N2`'s physical unlinking (`naiveHP_first_deleted_node_safe`).
   - Traversing to a *second* consecutive logically deleted node `N3` admits a reachable
     use-after-free where `N2` and `N3` are unlinked and retired, SMR reclaims unprotected `N3`,
     and naive HP validation against the still-intact marked pointer `N2.next` falsely succeeds
     (`naiveHP_second_deleted_node_use_after_free`).
2. **Necessity of `Hp3` in SCOT** (`scotNoHp3LTS`):
   - Running SCOT's `*prev == prev_next` pointer check with only 3 hazard pointers (omitting
     `Hp3`, which protects the first unsafe node `prev_next`) admits a reachable ABA
     use-after-free: once `prev_next` is unlinked, reclaimed, and recycled at the same address
     under `prev`, pointer equality falsely succeeds while a downstream node in the unlinked chain
     is already freed (`scot_without_hp3_aba_use_after_free`).

## Main definitions

* `Papers.arxiv_2504_06254.NaiveHarrisPhase`, `Papers.arxiv_2504_06254.NaiveHarrisState`,
  `Papers.arxiv_2504_06254.naiveHarrisInit`, `Papers.arxiv_2504_06254.NaiveHarrisLabel`,
  `Papers.arxiv_2504_06254.naiveHarrisStep`, `Papers.arxiv_2504_06254.naiveHarrisLTS`,
  `Papers.arxiv_2504_06254.NaiveDerefAddrs`: concurrent Harris list with optimistic traversal
  and naive 3-HP protection.
* `Papers.arxiv_2504_06254.ScotNoHp3Phase`, `Papers.arxiv_2504_06254.ScotNoHp3State`,
  `Papers.arxiv_2504_06254.scotNoHp3Init`, `Papers.arxiv_2504_06254.ScotNoHp3Label`,
  `Papers.arxiv_2504_06254.scotNoHp3Step`, `Papers.arxiv_2504_06254.scotNoHp3LTS`,
  `Papers.arxiv_2504_06254.ScotNoHp3DerefAddrs`: SCOT traversal checking `*prev == prev_next`
  without protecting `prev_next` in `Hp3`.

## Main results

* `Papers.arxiv_2504_06254.naiveHP_first_deleted_node_safe`
* `Papers.arxiv_2504_06254.naiveHP_second_deleted_node_use_after_free`
* `Papers.arxiv_2504_06254.scot_without_hp3_aba_use_after_free`
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib

universe u

/-! ### Part 1: Naive Hazard Pointers on Harris' Linked List (`main.tex:195-207, 304`) -/

/-- Local traversal phase for Harris' optimistic traversal with naive 3-HP protection
(`main.tex:195, 199, 206`).

`fromUnmarked = true` means `curr` was validated via an unmarked edge (`N1.next`), covering
unmarked nodes and the *first* logically deleted node `N2`; `fromUnmarked = false` means `curr`
was reached via a marked edge (`N2.next`), i.e., a *second or subsequent* deleted node `N3`. -/
inductive NaiveHarrisPhase (K : Type u) where
  /-- Thread is idle (holding no hazard pointers). -/
  | idle
  /-- Thread is at `curr` (in `hp1`) and about to dereference `curr.next`. -/
  | atNode (key : K) (prev : ℕ) (curr : ℕ) (fromUnmarked : Bool)
  /-- Thread read `curr.next = ⟨some nxt, marked⟩`, wrote `nxt` into `hp0`, and must run naive
  HP validation checking `curr.next == ⟨some nxt, marked⟩`. -/
  | validate (key : K) (prev : ℕ) (curr : ℕ) (nxt : ℕ) (marked : Bool)
      (currFromUnmarked : Bool)
  deriving DecidableEq

/-- Global state of Harris' linked list with naive 3-HP optimistic traversal. -/
@[ext]
structure NaiveHarrisState (P K : Type u) where
  /-- Explicit SMR heap with node retirement and address freeing. -/
  heap : ℕ → HeapSlot K
  /-- Three hazard pointer slots per thread. -/
  hp : HpTable P 3
  /-- Per-thread traversal control state. -/
  threads : P → NaiveHarrisPhase K

/-- Initial state of `naiveHarrisLTS` (empty list with only sentinel `Head = 0`). -/
def naiveHarrisInit (P K : Type u) : NaiveHarrisState P K where
  heap := emptyListHeap K
  hp := fun _ _ => none
  threads := fun _ => .idle

/-- Transition labels of `naiveHarrisLTS`. -/
inductive NaiveHarrisLabel (P K : Type u) where
  /-- Thread `p` begins a traversal for `key` at sentinel `Head`. -/
  | start (p : P) (key : K)
  /-- Thread `p` dereferences `curr` to read `curr.next`. -/
  | readNext (p : P)
  /-- Thread `p` performs naive HP validation (`curr.next == expected`). -/
  | validateNext (p : P)
  /-- Thread `p` finishes traversal and releases its hazard pointers. -/
  | finish (p : P)
  /-- Atomic insertion of a new node at address `addr` with key `k` after unmarked live `prev`. -/
  | insertAfter (p : P) (prev addr : ℕ) (k : K)
  /-- Logical deletion: marks `addr.next` while `addr` is `.live` and `addr ≠ headAddr`. -/
  | markNode (p : P) (addr : ℕ)
  /-- Physical unlinking of a consecutive marked chain between unmarked live `prev` and `destOpt`,
  retiring every node in `chain`. -/
  | unlinkChain (p : P) (prev : ℕ) (chain : List ℕ) (destOpt : Option ℕ)
  /-- Adversarial SMR reclamation of an unprotected `.retired` slot `addr` to `.freed`. -/
  | reclaim (addr : ℕ)
  deriving DecidableEq

/-- Transition relation for Harris' list with naive 3-HP optimistic traversal. -/
inductive naiveHarrisStep {P K : Type u} [DecidableEq P] :
    NaiveHarrisState P K → NaiveHarrisLabel P K → NaiveHarrisState P K → Prop where
  | start {s : NaiveHarrisState P K} {p : P} {key : K}
      (hidle : s.threads p = .idle) :
      naiveHarrisStep s (.start p key)
        { s with
          hp := setHp3 (setHp3 (clearHp3 s.hp p) p hmHp1 (some headAddr)) p hmHp2 (some headAddr)
          threads := Function.update s.threads p (.atNode key headAddr headAddr true) }
  | readNext_some {s : NaiveHarrisState P K} {p : P} {key : K} {prev curr nxt : ℕ}
      {marked fromU : Bool}
      (hth : s.threads p = .atNode key prev curr fromU)
      (hnext : (s.heap curr).nextOrNull = ⟨some nxt, marked⟩) :
      naiveHarrisStep s (.readNext p)
        { s with
          hp := setHp3 s.hp p hmHp0 (some nxt)
          threads := Function.update s.threads p (.validate key prev curr nxt marked fromU) }
  | readNext_none {s : NaiveHarrisState P K} {p : P} {key : K} {prev curr : ℕ}
      {fromU marked : Bool}
      (hth : s.threads p = .atNode key prev curr fromU)
      (hnext : (s.heap curr).nextOrNull = ⟨none, marked⟩) :
      naiveHarrisStep s (.readNext p)
        { s with
          hp := clearHp3 s.hp p
          threads := Function.update s.threads p .idle }
  | validate_ok {s : NaiveHarrisState P K} {p : P} {key : K} {prev curr nxt : ℕ}
      {marked fromU : Bool}
      (hth : s.threads p = .validate key prev curr nxt marked fromU)
      (hval : (s.heap curr).nextOrNull = ⟨some nxt, marked⟩) :
      naiveHarrisStep s (.validateNext p)
        { s with
          hp :=
            if !marked then
              setHp3 (setHp3 s.hp p hmHp2 (some curr)) p hmHp1 (some nxt)
            else
              setHp3 s.hp p hmHp1 (some nxt)
          threads := Function.update s.threads p
            (.atNode key (if !marked then curr else prev) nxt (!marked)) }
  | validate_fail {s : NaiveHarrisState P K} {p : P} {key : K} {prev curr nxt : ℕ}
      {marked fromU : Bool}
      (hth : s.threads p = .validate key prev curr nxt marked fromU)
      (hval : (s.heap curr).nextOrNull ≠ ⟨some nxt, marked⟩) :
      naiveHarrisStep s (.validateNext p)
        { s with
          hp := setHp3 (setHp3 (clearHp3 s.hp p) p hmHp1 (some headAddr)) p hmHp2 (some headAddr)
          threads := Function.update s.threads p (.atNode key headAddr headAddr true) }
  | finish {s : NaiveHarrisState P K} {p : P} {key : K} {prev curr : ℕ} {fromU : Bool}
      (hth : s.threads p = .atNode key prev curr fromU) :
      naiveHarrisStep s (.finish p)
        { s with
          hp := clearHp3 s.hp p
          threads := Function.update s.threads p .idle }
  | insertAfter {s : NaiveHarrisState P K} {p : P} {prev addr : ℕ} {k : K} {nxt : Option ℕ}
      {ndp : ListNode K}
      (hprev_live : (s.heap prev).status = .live ndp)
      (hprev_next : ndp.next = MarkedPtr.unmarked nxt)
      (hfree : (s.heap addr).status = .unallocated ∨ (s.heap addr).status = .freed)
      (hne : addr ≠ prev) :
      naiveHarrisStep s (.insertAfter p prev addr k)
        { s with
          heap := fun a =>
            if a = addr then
              { status := .live ⟨some k, MarkedPtr.unmarked nxt⟩, ver := (s.heap addr).ver + 1 }
            else if a = prev then
              setLiveNext (s.heap prev) (MarkedPtr.unmarked (some addr))
            else s.heap a }
  | markNode {s : NaiveHarrisState P K} {p : P} {addr : ℕ} {nxt : Option ℕ} {nd : ListNode K}
      (hne : addr ≠ headAddr)
      (hlive : (s.heap addr).status = .live nd)
      (hnext : nd.next = MarkedPtr.unmarked nxt) :
      naiveHarrisStep s (.markNode p addr)
        { s with
          heap := Function.update s.heap addr
            { s.heap addr with status := .live { nd with next := MarkedPtr.mkMarked nxt } } }
  | unlinkChain {s : NaiveHarrisState P K} {p : P} {prev first : ℕ} {rest : List ℕ}
      {destOpt : Option ℕ} {ndp : ListNode K}
      (hprev_live : (s.heap prev).status = .live ndp)
      (hprev_next : ndp.next = MarkedPtr.unmarked (some first))
      (hchain : MarkedChain s.heap first (first :: rest) destOpt)
      (hprev_notin : prev ∉ first :: rest) :
      naiveHarrisStep s (.unlinkChain p prev (first :: rest) destOpt)
        { s with
          heap := fun a =>
            if a = prev then setLiveNext (s.heap prev) (MarkedPtr.unmarked destOpt)
            else retireChainHeap s.heap (first :: rest) a }
  | reclaim {s : NaiveHarrisState P K} {addr : ℕ} {nd : ListNode K}
      (hret : (s.heap addr).status = .retired nd)
      (hunprot : ¬ IsProtected s.hp addr) :
      naiveHarrisStep s (.reclaim addr)
        { s with heap := Function.update s.heap addr { s.heap addr with status := .freed } }

/-- The labeled transition system for Harris' linked list with naive 3-HP protection. -/
def naiveHarrisLTS (P K : Type u) [DecidableEq P] :
    LTS (NaiveHarrisState P K) (NaiveHarrisLabel P K) where
  Tr := naiveHarrisStep

/-- Heap addresses dereferenced by a transition of `naiveHarrisLTS`. -/
def NaiveDerefAddrs {P K : Type u} (s : NaiveHarrisState P K) :
    NaiveHarrisLabel P K → Set ℕ
  | .readNext p =>
      match s.threads p with
      | .atNode _ _ curr _ => {curr}
      | _ => ∅
  | .validateNext p =>
      match s.threads p with
      | .validate _ _ curr _ _ _ => {curr}
      | _ => ∅
  | _ => ∅

private structure NaiveSpineInv {P K : Type u} (s : NaiveHarrisState P K) : Prop where
  spine : ∃ sp, LiveSpine s.heap sp
  head_unmarked : (s.heap headAddr).nextOrNull.marked = false
  retired_marked : ∀ a nd, (s.heap a).status = .retired nd → nd.next.marked = true
  first_safe : ∀ p key prev curr,
    s.threads p = .atNode key prev curr true →
    s.hp p hmHp1 = some curr ∧ (s.heap curr).IsLiveOrRetired
  val_safe : ∀ p key prev curr nxt marked,
    s.threads p = .validate key prev curr nxt marked true →
    s.hp p hmHp1 = some curr ∧ (s.heap curr).IsLiveOrRetired

private theorem naiveSpineInv_init (P K : Type u) :
    NaiveSpineInv (naiveHarrisInit P K) where
  spine := ⟨[headAddr], {
    head_eq := rfl
    nodup := List.nodup_singleton headAddr
    live_iff := fun a => by
      by_cases h : a = headAddr <;> simp [naiveHarrisInit, HeapSlot.isLive_iff, h]
    step := fun i hi => by simp at hi
    tail_none := fun last hl => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      simp [naiveHarrisInit]
  }⟩
  head_unmarked := by
    simp [naiveHarrisInit]
  retired_marked a nd ha := by
    by_cases h : a = headAddr <;> simp [naiveHarrisInit, h] at ha
  first_safe p key prev curr hth := by simp [naiveHarrisInit] at hth
  val_safe p key prev curr nxt marked hth := by simp [naiveHarrisInit] at hth

private theorem naiveSpineInv_step {P K : Type u} [DecidableEq P]
    {s s' : NaiveHarrisState P K} {lbl : NaiveHarrisLabel P K}
    (inv : NaiveSpineInv s) (hstep : naiveHarrisStep s lbl s') :
    NaiveSpineInv s' := by
  rcases inv with ⟨⟨sp, hsp⟩, hhd_unm, hret_m, hfirst, hval⟩
  have hhd_live : (s.heap headAddr).IsLive :=
    (hsp.live_iff headAddr).mpr (List.mem_of_head? hsp.head_eq)
  cases hstep with
  | start hidle =>
    rename_i p key
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, ?_, ?_⟩
    · intro q k' pr c hth
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, NaiveHarrisPhase.atNode.injEq] at hth
        rcases hth with ⟨_, _, rfl, _⟩
        exact ⟨by simp, hhd_live.toLiveOrRetired⟩
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hfirst q k' pr c hth
        exact ⟨by simp [hqp, hhp], hst⟩
    · intro q k' pr c nx mk hth
      by_cases hqp : q = p
      · subst hqp; simp at hth
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hval q k' pr c nx mk hth
        exact ⟨by simp [hqp, hhp], hst⟩
  | readNext_some hth_p hnext =>
    rename_i p key prev curr nxt marked fromU
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, ?_, ?_⟩
    · intro q k' pr c hth
      by_cases hqp : q = p
      · subst hqp; simp at hth
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hfirst q k' pr c hth
        exact ⟨by simp [hqp, hhp], hst⟩
    · intro q k' pr c nx mk hth
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, NaiveHarrisPhase.validate.injEq] at hth
        rcases hth with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hhp, hst⟩ := hfirst q key prev curr hth_p
        exact ⟨by dsimp only; rw [setHp3_ne_idx _ _ (by decide)]; exact hhp, hst⟩
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hval q k' pr c nx mk hth
        exact ⟨by simp [hqp, hhp], hst⟩
  | readNext_none hth_p hnext =>
    rename_i p key prev curr fromU marked
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, ?_, ?_⟩
    · intro q k' pr c hth
      by_cases hqp : q = p
      · subst hqp; simp at hth
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hfirst q k' pr c hth
        exact ⟨by simp [hqp, hhp], hst⟩
    · intro q k' pr c nx mk hth
      by_cases hqp : q = p
      · subst hqp; simp at hth
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hval q k' pr c nx mk hth
        exact ⟨by simp [hqp, hhp], hst⟩
  | validate_ok hth_p hval_eq =>
    rename_i p key prev curr nxt marked fromU
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, ?_, ?_⟩
    · intro q k' pr c hth
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, NaiveHarrisPhase.atNode.injEq] at hth
        rcases hth with ⟨_, _, rfl, hmk⟩
        have hmk_f : marked = false := by simpa using hmk
        subst hmk_f
        have hcurr_live : (s.heap curr).IsLive := status_live_of_unmarked_some hret_m hval_eq
        have hc_live : (s.heap nxt).IsLive := hsp.next_live hcurr_live (by rw [hval_eq])
        exact ⟨by simp, hc_live.toLiveOrRetired⟩
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hfirst q k' pr c hth
        refine ⟨?_, hst⟩
        split_ifs <;> simp [hqp, hhp]
    · intro q k' pr c nx mk hth
      by_cases hqp : q = p
      · subst hqp; simp at hth
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hval q k' pr c nx mk hth
        refine ⟨?_, hst⟩
        split_ifs <;> simp [hqp, hhp]
  | validate_fail hth_p hfail =>
    rename_i p key prev curr nxt marked fromU
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, ?_, ?_⟩
    · intro q k' pr c hth
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, NaiveHarrisPhase.atNode.injEq] at hth
        rcases hth with ⟨_, _, rfl, _⟩
        exact ⟨by simp, hhd_live.toLiveOrRetired⟩
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hfirst q k' pr c hth
        exact ⟨by simp [hqp, hhp], hst⟩
    · intro q k' pr c nx mk hth
      by_cases hqp : q = p
      · subst hqp; simp at hth
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hval q k' pr c nx mk hth
        exact ⟨by simp [hqp, hhp], hst⟩
  | finish hth_p =>
    rename_i p key prev curr fromU
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, ?_, ?_⟩
    · intro q k' pr c hth
      by_cases hqp : q = p
      · subst hqp; simp at hth
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hfirst q k' pr c hth
        exact ⟨by simp [hqp, hhp], hst⟩
    · intro q k' pr c nx mk hth
      by_cases hqp : q = p
      · subst hqp; simp at hth
      · simp only [Function.update_of_ne hqp] at hth
        obtain ⟨hhp, hst⟩ := hval q k' pr c nx mk hth
        exact ⟨by simp [hqp, hhp], hst⟩
  | insertAfter hprev_live hprev_next hfree hne =>
    rename_i p prev addr k nxt ndp
    have haddr_nlive : ¬ (s.heap addr).IsLive := by
      rintro ⟨nd, hnd⟩
      rcases hfree with h | h <;> rw [h] at hnd <;> cases hnd
    have haddr_ne_hd : addr ≠ headAddr := fun h => haddr_nlive (h ▸ hhd_live)
    have hmono : ∀ a, (s.heap a).IsLiveOrRetired →
        (if a = addr then
           { status := .live ⟨some k, MarkedPtr.unmarked nxt⟩, ver := (s.heap addr).ver + 1 }
         else if a = prev then
           setLiveNext (s.heap prev) (MarkedPtr.unmarked (some addr))
         else s.heap a).IsLiveOrRetired := by
      intro a ha
      split_ifs with h1 h2
      · exact ⟨⟨some k, MarkedPtr.unmarked nxt⟩, Or.inl rfl⟩
      · exact ⟨{ ndp with next := MarkedPtr.unmarked (some addr) },
          Or.inl (setLiveNext_status_of_live hprev_live _)⟩
      · exact ha
    refine ⟨liveSpine_insertAfter hsp hprev_live hprev_next haddr_nlive, ?_, ?_, ?_, ?_⟩
    · dsimp only; simp only [haddr_ne_hd.symm, ↓reduceIte]
      split_ifs with hp
      · simp [setLiveNext_nextOrNull_of_live hprev_live]
      · exact hhd_unm
    · intro a nd ha
      dsimp only at ha
      by_cases h1 : a = addr
      · simp [h1] at ha
      · by_cases h2 : a = prev
        · subst h2
          simp only [hne.symm, ↓reduceIte, setLiveNext_status_of_live hprev_live] at ha; cases ha
        · simp only [h1, h2, ↓reduceIte] at ha; exact hret_m a nd ha
    · intro q k' pr c hth
      obtain ⟨hhp, hst⟩ := hfirst q k' pr c hth
      exact ⟨hhp, hmono c hst⟩
    · intro q k' pr c nx mk hth
      obtain ⟨hhp, hst⟩ := hval q k' pr c nx mk hth
      exact ⟨hhp, hmono c hst⟩
  | markNode hne hlive hnext =>
    rename_i p addr nxt nd
    have hmono : ∀ a, (s.heap a).IsLiveOrRetired →
        (Function.update s.heap addr
            { s.heap addr with
              status := .live { nd with next := MarkedPtr.mkMarked nxt } } a).IsLiveOrRetired := by
      intro a ha
      by_cases h : a = addr
      · subst h; exact ⟨{ nd with next := MarkedPtr.mkMarked nxt }, Or.inl (by simp)⟩
      · simpa [Function.update_of_ne h] using ha
    refine ⟨⟨sp, {
      head_eq := hsp.head_eq
      nodup := hsp.nodup
      live_iff := fun a => by
        dsimp only
        by_cases ha : a = addr
        · subst ha
          have hmem : a ∈ sp := (hsp.live_iff a).mp ⟨nd, hlive⟩
          simp [Function.update_self, HeapSlot.isLive_iff, hmem]
        · simpa [Function.update_of_ne ha] using hsp.live_iff a
      step := fun i hi => by
        dsimp only
        by_cases ha : sp[i] = addr
        · rw [ha, Function.update_self]
          have hst := hsp.step i hi
          rw [ha, HeapSlot.nextOrNull_of_live hlive, hnext, MarkedPtr.unmarked_addr] at hst
          rw [HeapSlot.nextOrNull_of_live rfl, MarkedPtr.mkMarked_addr]; exact hst
        · rw [Function.update_of_ne ha]; exact hsp.step i hi
      tail_none := fun last hl => by
        dsimp only
        by_cases ha : last = addr
        · rw [ha, Function.update_self]
          have htn := hsp.tail_none last hl
          rw [ha, HeapSlot.nextOrNull_of_live hlive, hnext, MarkedPtr.unmarked_addr] at htn
          rw [HeapSlot.nextOrNull_of_live rfl, MarkedPtr.mkMarked_addr]; exact htn
        · rw [Function.update_of_ne ha]; exact hsp.tail_none last hl
    }⟩, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [Function.update_of_ne hne.symm]; exact hhd_unm
    · intro a nd' ha
      dsimp only at ha
      by_cases h : a = addr
      · subst h; simp at ha
      · rw [Function.update_of_ne h] at ha; exact hret_m a nd' ha
    · intro q k' pr c hth
      obtain ⟨hhp, hst⟩ := hfirst q k' pr c hth
      exact ⟨hhp, hmono c hst⟩
    · intro q k' pr c nx mk hth
      obtain ⟨hhp, hst⟩ := hval q k' pr c nx mk hth
      exact ⟨hhp, hmono c hst⟩
  | unlinkChain hprev_live hprev_next hchain hprev_notin =>
    rename_i p prev first rest destOpt ndp
    have hhd_notin : headAddr ∉ first :: rest := hchain.head_ne_mem hhd_unm
    have hmono : ∀ a, (s.heap a).IsLiveOrRetired →
        (if a = prev then setLiveNext (s.heap prev) (MarkedPtr.unmarked destOpt)
         else retireChainHeap s.heap (first :: rest) a).IsLiveOrRetired := by
      intro a ha
      split_ifs with hp
      · exact ⟨{ ndp with next := MarkedPtr.unmarked destOpt },
          Or.inl (setLiveNext_status_of_live hprev_live _)⟩
      · by_cases hm : a ∈ first :: rest
        · rw [retireChainHeap_of_mem hm]; exact retireSlot_isLiveOrRetired ha
        · rw [retireChainHeap_of_not_mem hm]; exact ha
    refine ⟨liveSpine_unlinkChain hsp hprev_live hprev_next hchain, ?_, ?_, ?_, ?_⟩
    · dsimp only; split_ifs with hp
      · simp [setLiveNext_nextOrNull_of_live hprev_live]
      · rw [retireChainHeap_of_not_mem hhd_notin]; exact hhd_unm
    · intro a nd ha
      dsimp only at ha; split_ifs at ha with hp
      · rw [setLiveNext_status_of_live hprev_live] at ha; cases ha
      · by_cases hm : a ∈ first :: rest
        · rw [retireChainHeap_of_mem hm] at ha
          obtain ⟨nd', hnd', hm'⟩ := hchain.all_marked a hm
          rw [retireSlot_status_of_live hnd'] at ha
          injection ha with hnd_eq; exact hnd_eq ▸ hm'
        · rw [retireChainHeap_of_not_mem hm] at ha; exact hret_m a nd ha
    · intro q k' pr c hth
      obtain ⟨hhp, hst⟩ := hfirst q k' pr c hth
      exact ⟨hhp, hmono c hst⟩
    · intro q k' pr c nx mk hth
      obtain ⟨hhp, hst⟩ := hval q k' pr c nx mk hth
      exact ⟨hhp, hmono c hst⟩
  | reclaim hret hunprot =>
    rename_i addr nd
    have hne_hd : addr ≠ headAddr := fun h => by
      subst h
      rcases hhd_live with ⟨ndh, hndh⟩
      rw [hndh] at hret; cases hret
    refine ⟨⟨sp, {
      head_eq := hsp.head_eq
      nodup := hsp.nodup
      live_iff := fun a => by
        dsimp only
        by_cases ha : a = addr
        · subst ha
          simp only [Function.update_self, HeapSlot.isLive_iff, reduceCtorEq, exists_false,
            false_iff]
          intro hmem
          rcases (hsp.live_iff a).mpr hmem with ⟨ndl, hndl⟩
          rw [hndl] at hret; cases hret
        · simpa [Function.update_of_ne ha] using hsp.live_iff a
      step := fun i hi => by
        dsimp only
        have hne : sp[i] ≠ addr := fun h => by
          rcases (hsp.live_iff sp[i]).mpr (List.getElem_mem _) with ⟨ndl, hndl⟩
          rw [h, hret] at hndl; cases hndl
        rw [Function.update_of_ne hne]; exact hsp.step i hi
      tail_none := fun last hl => by
        dsimp only
        have hne : last ≠ addr := fun h => by
          rcases (hsp.live_iff last).mpr (List.mem_of_getLast? hl) with ⟨ndl, hndl⟩
          rw [h, hret] at hndl; cases hndl
        rw [Function.update_of_ne hne]; exact hsp.tail_none last hl
    }⟩, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [Function.update_of_ne hne_hd.symm]; exact hhd_unm
    · intro a nd' ha
      dsimp only at ha
      by_cases h : a = addr
      · subst h; simp at ha
      · rw [Function.update_of_ne h] at ha; exact hret_m a nd' ha
    · intro q k' pr c hth
      obtain ⟨hhp, hst⟩ := hfirst q k' pr c hth
      have hne : c ≠ addr := fun h => hunprot ⟨q, hmHp1, h ▸ hhp⟩
      exact ⟨hhp, by simpa [Function.update_of_ne hne] using hst⟩
    · intro q k' pr c nx mk hth
      obtain ⟨hhp, hst⟩ := hval q k' pr c nx mk hth
      have hne : c ≠ addr := fun h => hunprot ⟨q, hmHp1, h ▸ hhp⟩
      exact ⟨hhp, by simpa [Function.update_of_ne hne] using hst⟩

private theorem naiveSpineInv_mtr {P K : Type u} [DecidableEq P]
    {tr : List (NaiveHarrisLabel P K)} {s₀ s : NaiveHarrisState P K}
    (hreach : (naiveHarrisLTS P K).MTr s₀ tr s) (h0 : NaiveSpineInv s₀) :
    NaiveSpineInv s := by
  induction hreach with
  | refl => exact h0
  | stepL hstep _ ih => exact ih (naiveSpineInv_step h0 hstep)

private theorem naiveSpineInv_reachable {P K : Type u} [DecidableEq P]
    {tr : List (NaiveHarrisLabel P K)} {s : NaiveHarrisState P K}
    (hreach : (naiveHarrisLTS P K).MTr (naiveHarrisInit P K) tr s) :
    NaiveSpineInv s :=
  naiveSpineInv_mtr hreach (naiveSpineInv_init P K)

/-- **First logically deleted node safety under naive HP** (`main.tex:195, 199, 206`):
In every reachable state of `naiveHarrisLTS`, whenever a thread reaches a node `curr` via an
unmarked edge (`fromUnmarked = true` — covering every unmarked node and the *first* logically
deleted node `N2` immediately following `N1`), `curr` is protected in `hp1` and is guaranteed to
be `.live` or `.retired` (`HeapSlot.IsLiveOrRetired`, never `.freed` or `.unallocated`) when
dereferenced, even if another thread concurrently unlinks and retires `curr`. -/
theorem naiveHP_first_deleted_node_safe {P K : Type u} [DecidableEq P]
    {tr : List (NaiveHarrisLabel P K)} {s : NaiveHarrisState P K}
    (hreach : (naiveHarrisLTS P K).MTr (naiveHarrisInit P K) tr s) :
    ∀ p key prev curr,
      s.threads p = .atNode key prev curr true →
      s.hp p hmHp1 = some curr ∧ (s.heap curr).IsLiveOrRetired :=
  (naiveSpineInv_reachable hreach).first_safe

/-- **Second logically deleted node use-after-free under naive HP**
(`main.tex:195, 206, 304`, Fig. 1 `fig:SCOT_HL_HP`):
Starting from the empty initial list `naiveHarrisInit (Fin 2) ℕ`, there is a reachable state `s`
and transition `s →[lbl] s'` where Thread 0 traverses `Head(0) → N1(1) → N2(2, marked) → N3(3,
marked) → N4(4)`, Thread 1 unlinks and retires `N2–N3`, SMR frees unprotected `N3(3)`, naive HP
validation against the intact marked edge `N2.next` falsely succeeds, and Thread 0 dereferences
the already-freed node `N3(3)`. -/
theorem naiveHP_second_deleted_node_use_after_free :
    ∃ (tr : List (NaiveHarrisLabel (Fin 2) ℕ)) (s s' : NaiveHarrisState (Fin 2) ℕ)
      (lbl : NaiveHarrisLabel (Fin 2) ℕ) (addr : ℕ),
      (naiveHarrisLTS (Fin 2) ℕ).MTr (naiveHarrisInit (Fin 2) ℕ) tr s ∧
      (naiveHarrisLTS (Fin 2) ℕ).Tr s lbl s' ∧
      addr ∈ NaiveDerefAddrs s lbl ∧
      (s.heap addr).status = .freed := by
  let p0 : Fin 2 := 0
  let p1 : Fin 2 := 1
  let mkH (h0 h1 h2 h3 h4 : HeapSlot ℕ) : ℕ → HeapSlot ℕ := fun a =>
    match a with
    | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4
    | _ => { status := .unallocated, ver := 0 }
  let mkHp (a0 a1 a2 : Option ℕ) : HpTable (Fin 2) 3 := fun p i =>
    if p = p0 then
      match i.val with | 0 => a0 | 1 => a1 | _ => a2
    else none
  let mkTh (t0 : NaiveHarrisPhase ℕ) : Fin 2 → NaiveHarrisPhase ℕ := fun p =>
    if p = p0 then t0 else .idle
  let un : HeapSlot ℕ := { status := .unallocated, ver := 0 }
  let h0_4 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 4)⟩, ver := 1 }
  let h0_3 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 3)⟩, ver := 1 }
  let h0_2 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 2)⟩, ver := 1 }
  let h0_1 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 1)⟩, ver := 1 }
  let h4_l : HeapSlot ℕ := { status := .live ⟨some 40, MarkedPtr.null⟩, ver := 1 }
  let h3_u : HeapSlot ℕ := { status := .live ⟨some 30, MarkedPtr.unmarked (some 4)⟩, ver := 1 }
  let h3_m : HeapSlot ℕ := { status := .live ⟨some 30, MarkedPtr.mkMarked (some 4)⟩, ver := 1 }
  let h3_r : HeapSlot ℕ := { status := .retired ⟨some 30, MarkedPtr.mkMarked (some 4)⟩, ver := 1 }
  let h3_f : HeapSlot ℕ := { status := .freed, ver := 1 }
  let h2_u : HeapSlot ℕ := { status := .live ⟨some 20, MarkedPtr.unmarked (some 3)⟩, ver := 1 }
  let h2_m : HeapSlot ℕ := { status := .live ⟨some 20, MarkedPtr.mkMarked (some 3)⟩, ver := 1 }
  let h2_r : HeapSlot ℕ := { status := .retired ⟨some 20, MarkedPtr.mkMarked (some 3)⟩, ver := 1 }
  let h1_2 : HeapSlot ℕ := { status := .live ⟨some 10, MarkedPtr.unmarked (some 2)⟩, ver := 1 }
  let h1_4 : HeapSlot ℕ := { status := .live ⟨some 10, MarkedPtr.unmarked (some 4)⟩, ver := 1 }
  let s0 : NaiveHarrisState (Fin 2) ℕ := naiveHarrisInit (Fin 2) ℕ
  let s1 : NaiveHarrisState (Fin 2) ℕ := ⟨mkH h0_4 un un un h4_l, mkHp none none none, mkTh .idle⟩
  let s2 : NaiveHarrisState (Fin 2) ℕ := ⟨mkH h0_3 un un h3_u h4_l, mkHp none none none, mkTh .idle⟩
  let s3 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_2 un h2_u h3_u h4_l, mkHp none none none, mkTh .idle⟩
  let s4 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_2 h2_u h3_u h4_l, mkHp none none none, mkTh .idle⟩
  let s5 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_2 h2_m h3_u h4_l, mkHp none none none, mkTh .idle⟩
  let s6 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_2 h2_m h3_m h4_l, mkHp none none none, mkTh .idle⟩
  let s7 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_2 h2_m h3_m h4_l, mkHp none (some 0) (some 0), mkTh (.atNode 40 0 0 true)⟩
  let s8 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_2 h2_m h3_m h4_l, mkHp (some 1) (some 0) (some 0),
     mkTh (.validate 40 0 0 1 false true)⟩
  let s9 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_2 h2_m h3_m h4_l, mkHp (some 1) (some 1) (some 0), mkTh (.atNode 40 0 1 true)⟩
  let s10 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_2 h2_m h3_m h4_l, mkHp (some 2) (some 1) (some 0),
     mkTh (.validate 40 0 1 2 false true)⟩
  let s11 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_2 h2_m h3_m h4_l, mkHp (some 2) (some 2) (some 1), mkTh (.atNode 40 1 2 true)⟩
  let s12 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_4 h2_r h3_r h4_l, mkHp (some 2) (some 2) (some 1), mkTh (.atNode 40 1 2 true)⟩
  let s13 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_4 h2_r h3_f h4_l, mkHp (some 2) (some 2) (some 1), mkTh (.atNode 40 1 2 true)⟩
  let s14 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_4 h2_r h3_f h4_l, mkHp (some 3) (some 2) (some 1),
     mkTh (.validate 40 1 2 3 true true)⟩
  let s15 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_4 h2_r h3_f h4_l, mkHp (some 3) (some 3) (some 1), mkTh (.atNode 40 1 3 false)⟩
  let s16 : NaiveHarrisState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_4 h2_r h3_f h4_l, mkHp none none none, mkTh .idle⟩
  have h1 : naiveHarrisStep s0 (.insertAfter p1 0 4 40) s1 := by
    convert naiveHarrisStep.insertAfter (s := s0) (p := p1) (prev := 0) (addr := 4) (k := 40)
      (nxt := none) (ndp := ⟨none, MarkedPtr.null⟩) rfl rfl (Or.inl rfl) (by decide) using 1
    refine NaiveHarrisState.ext ?_ ?_ ?_
    · have he0 : emptyListHeap ℕ 0 = { status := .live ⟨none, MarkedPtr.null⟩, ver := 1 } :=
        emptyListHeap_head ℕ
      have hes : ∀ m, emptyListHeap ℕ (m + 1) = un :=
        fun m => emptyListHeap_of_ne ℕ (by rw [headAddr_eq_zero]; omega)
      funext a; rcases a with _ | _ | _ | _ | _ | a <;>
        simp [s0, s1, naiveHarrisInit, mkH, h0_4, h4_l, un, he0, hes,
          MarkedPtr.null_eq_unmarked]
    · funext a i; fin_cases i <;> simp [s0, s1, naiveHarrisInit, mkHp]
    · funext a; simp [s0, s1, naiveHarrisInit, mkTh]
  have h2 : naiveHarrisStep s1 (.insertAfter p1 0 3 30) s2 := by
    convert naiveHarrisStep.insertAfter (s := s1) (p := p1) (prev := 0) (addr := 3) (k := 30)
      (nxt := some 4) (ndp := ⟨none, MarkedPtr.unmarked (some 4)⟩) rfl rfl (Or.inl rfl)
      (by decide) using 1
    refine NaiveHarrisState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | a <;>
      simp [s1, s2, mkH, h0_4, h0_3, h3_u, h4_l, un]
  have h3 : naiveHarrisStep s2 (.insertAfter p1 0 2 20) s3 := by
    convert naiveHarrisStep.insertAfter (s := s2) (p := p1) (prev := 0) (addr := 2) (k := 20)
      (nxt := some 3) (ndp := ⟨none, MarkedPtr.unmarked (some 3)⟩) rfl rfl (Or.inl rfl)
      (by decide) using 1
    refine NaiveHarrisState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | a <;>
      simp [s2, s3, mkH, h0_3, h0_2, h2_u, h3_u, h4_l, un]
  have h4 : naiveHarrisStep s3 (.insertAfter p1 0 1 10) s4 := by
    convert naiveHarrisStep.insertAfter (s := s3) (p := p1) (prev := 0) (addr := 1) (k := 10)
      (nxt := some 2) (ndp := ⟨none, MarkedPtr.unmarked (some 2)⟩) rfl rfl (Or.inl rfl)
      (by decide) using 1
    refine NaiveHarrisState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | a <;>
      simp [s3, s4, mkH, h0_2, h0_1, h1_2, h2_u, h3_u, h4_l, un]
  have h5 : naiveHarrisStep s4 (.markNode p1 2) s5 := by
    convert naiveHarrisStep.markNode (s := s4) (p := p1) (addr := 2) (nxt := some 3)
      (nd := ⟨some 20, MarkedPtr.unmarked (some 3)⟩) (by decide) rfl rfl using 1
    refine NaiveHarrisState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | a <;> simp [s4, s5, mkH, h2_u, h2_m]
  have h6 : naiveHarrisStep s5 (.markNode p1 3) s6 := by
    convert naiveHarrisStep.markNode (s := s5) (p := p1) (addr := 3) (nxt := some 4)
      (nd := ⟨some 30, MarkedPtr.unmarked (some 4)⟩) (by decide) rfl rfl using 1
    refine NaiveHarrisState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | a <;> simp [s5, s6, mkH, h3_u, h3_m]
  have h7 : naiveHarrisStep s6 (.start p0 40) s7 := by
    convert naiveHarrisStep.start (s := s6) (p := p0) (key := 40) rfl using 1
    refine NaiveHarrisState.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;>
        simp [s6, s7, mkHp, p0, hmHp1_eq_one, hmHp2_eq_two, headAddr_eq_zero]
    · funext a; fin_cases a <;> simp [s6, s7, mkTh, p0, headAddr_eq_zero]
  have h8 : naiveHarrisStep s7 (.readNext p0) s8 := by
    convert naiveHarrisStep.readNext_some (s := s7) (p := p0) (key := 40) (prev := 0) (curr := 0)
      (nxt := 1) (marked := false) (fromU := true) rfl rfl using 1
    refine NaiveHarrisState.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s7, s8, mkHp, p0, hmHp0_eq_zero]
    · funext a; fin_cases a <;> simp [s7, s8, mkTh, p0]
  have h9 : naiveHarrisStep s8 (.validateNext p0) s9 := by
    convert naiveHarrisStep.validate_ok (s := s8) (p := p0) (key := 40) (prev := 0) (curr := 0)
      (nxt := 1) (marked := false) (fromU := true) rfl rfl using 1
    refine NaiveHarrisState.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;>
        simp [s8, s9, mkHp, p0, hmHp1_eq_one, hmHp2_eq_two]
    · funext a; fin_cases a <;> simp [s8, s9, mkTh, p0]
  have h10 : naiveHarrisStep s9 (.readNext p0) s10 := by
    convert naiveHarrisStep.readNext_some (s := s9) (p := p0) (key := 40) (prev := 0) (curr := 1)
      (nxt := 2) (marked := false) (fromU := true) rfl rfl using 1
    refine NaiveHarrisState.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s9, s10, mkHp, p0, hmHp0_eq_zero]
    · funext a; fin_cases a <;> simp [s9, s10, mkTh, p0]
  have h11 : naiveHarrisStep s10 (.validateNext p0) s11 := by
    convert naiveHarrisStep.validate_ok (s := s10) (p := p0) (key := 40) (prev := 0) (curr := 1)
      (nxt := 2) (marked := false) (fromU := true) rfl rfl using 1
    refine NaiveHarrisState.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;>
        simp [s10, s11, mkHp, p0, hmHp1_eq_one, hmHp2_eq_two]
    · funext a; fin_cases a <;> simp [s10, s11, mkTh, p0]
  have hchain23 : MarkedChain s11.heap 2 [2, 3] (some 4) :=
    MarkedChain.cons 2 3 [3] (some 4) ⟨some 20, MarkedPtr.mkMarked (some 3)⟩ rfl rfl
      (MarkedChain.single 3 (some 4) ⟨some 30, MarkedPtr.mkMarked (some 4)⟩ rfl rfl)
  have h12 : naiveHarrisStep s11 (.unlinkChain p1 1 [2, 3] (some 4)) s12 := by
    convert naiveHarrisStep.unlinkChain (s := s11) (p := p1) (prev := 1) (first := 2)
      (rest := [3]) (destOpt := some 4) (ndp := ⟨some 10, MarkedPtr.unmarked (some 2)⟩)
      rfl rfl hchain23 (by decide) using 1
    refine NaiveHarrisState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | a <;>
      simp [s11, s12, mkH, retireChainHeap_of_mem, retireChainHeap_of_not_mem, h1_2, h1_4, h2_m,
        h2_r, h3_m, h3_r]
  have hunprot3 : ¬ IsProtected s12.hp 3 := by
    rintro ⟨q, i, hq⟩
    fin_cases q <;> fin_cases i <;> simp [s12, mkHp, p0] at hq
  have h13 : naiveHarrisStep s12 (.reclaim 3) s13 := by
    convert naiveHarrisStep.reclaim (s := s12) (addr := 3)
      (nd := ⟨some 30, MarkedPtr.mkMarked (some 4)⟩) rfl hunprot3 using 1
    refine NaiveHarrisState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | a <;> simp [s12, s13, mkH, h3_r, h3_f]
  have h14 : naiveHarrisStep s13 (.readNext p0) s14 := by
    convert naiveHarrisStep.readNext_some (s := s13) (p := p0) (key := 40) (prev := 1) (curr := 2)
      (nxt := 3) (marked := true) (fromU := true) rfl rfl using 1
    refine NaiveHarrisState.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s13, s14, mkHp, p0, hmHp0_eq_zero]
    · funext a; fin_cases a <;> simp [s13, s14, mkTh, p0]
  have h15 : naiveHarrisStep s14 (.validateNext p0) s15 := by
    convert naiveHarrisStep.validate_ok (s := s14) (p := p0) (key := 40) (prev := 1) (curr := 2)
      (nxt := 3) (marked := true) (fromU := true) rfl rfl using 1
    refine NaiveHarrisState.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s14, s15, mkHp, p0, hmHp1_eq_one]
    · funext a; fin_cases a <;> simp [s14, s15, mkTh, p0]
  have h16 : naiveHarrisStep s15 (.readNext p0) s16 := by
    convert naiveHarrisStep.readNext_none (s := s15) (p := p0) (key := 40) (prev := 1) (curr := 3)
      (fromU := false) (marked := false) rfl rfl using 1
    refine NaiveHarrisState.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s15, s16, mkHp, p0]
    · funext a; fin_cases a <;> simp [s15, s16, mkTh, p0]
  have hreach : (naiveHarrisLTS (Fin 2) ℕ).MTr s0
      [.insertAfter p1 0 4 40, .insertAfter p1 0 3 30, .insertAfter p1 0 2 20,
       .insertAfter p1 0 1 10, .markNode p1 2, .markNode p1 3, .start p0 40,
       .readNext p0, .validateNext p0, .readNext p0, .validateNext p0,
       .unlinkChain p1 1 [2, 3] (some 4), .reclaim 3, .readNext p0, .validateNext p0] s15 :=
    LTS.MTr.stepL h1 <| LTS.MTr.stepL h2 <| LTS.MTr.stepL h3 <| LTS.MTr.stepL h4 <|
      LTS.MTr.stepL h5 <| LTS.MTr.stepL h6 <| LTS.MTr.stepL h7 <| LTS.MTr.stepL h8 <|
      LTS.MTr.stepL h9 <| LTS.MTr.stepL h10 <| LTS.MTr.stepL h11 <| LTS.MTr.stepL h12 <|
      LTS.MTr.stepL h13 <| LTS.MTr.stepL h14 <| LTS.MTr.stepL h15 LTS.MTr.refl
  exact ⟨_, s15, s16, .readNext p0, 3, hreach, h16, by simp [NaiveDerefAddrs, s15, mkTh], rfl⟩

/-! ### Part 2: Necessity of `Hp3` — ABA Use-After-Free (`main.tex:334-335`) -/

/-- Local traversal phase for the ablated SCOT algorithm that runs SCOT's `*prev == prev_next`
pointer-equality check in the dangerous zone, but uses only 3 hazard pointers (`Hp0..Hp2`) and
omits `Hp3` (leaving `prev_next` unprotected once `curr` advances past it, `main.tex:334-335`). -/
inductive ScotNoHp3Phase (K : Type u) where
  /-- Thread is idle. -/
  | idle
  /-- Thread is at `curr` (`hp2 = some prev`, `hp1 = some curr`), remembering `prevNext` by raw
  pointer value without protecting it in a 4th hazard pointer. -/
  | atNode (key : K) (prev : ℕ) (prevNext : Option ℕ) (curr : ℕ)
  /-- Thread read `curr.next = ⟨some nxt, marked⟩` and wrote `nxt` into `hp0`; if `marked`, it
  will execute SCOT's pointer check `*prev == unmarked prevNext`. -/
  | validate (key : K) (prev : ℕ) (prevNext : Option ℕ) (curr : ℕ) (nxt : ℕ) (marked : Bool)
  deriving DecidableEq

/-- Global state of SCOT for Harris' list without `Hp3` (only 3 hazard pointers per thread). -/
@[ext]
structure ScotNoHp3State (P K : Type u) where
  /-- Explicit SMR heap with node retirement and ABA address recycling (`ver` increments). -/
  heap : ℕ → HeapSlot K
  /-- Only three hazard pointer slots per thread (omitting `Hp3`). -/
  hp : HpTable P 3
  /-- Per-thread traversal control state. -/
  threads : P → ScotNoHp3Phase K

/-- Initial state of `scotNoHp3LTS`. -/
def scotNoHp3Init (P K : Type u) : ScotNoHp3State P K where
  heap := emptyListHeap K
  hp := fun _ _ => none
  threads := fun _ => .idle

/-- Transition labels of `scotNoHp3LTS`. -/
inductive ScotNoHp3Label (P K : Type u) where
  /-- Thread `p` starts SCOT traversal at `Head`. -/
  | start (p : P) (key : K)
  /-- Thread `p` dereferences `curr` to read `curr.next`. -/
  | readNext (p : P)
  /-- Thread `p` validates (`curr.next` if unmarked, SCOT `*prev == prevNext` if marked). -/
  | validateNext (p : P)
  /-- Atomic insertion (allocating a `.unallocated` or recycled `.freed` slot) after live `prev`. -/
  | insertAfter (p : P) (prev addr : ℕ) (k : K)
  /-- Logical deletion marking `addr.next`. -/
  | markNode (p : P) (addr : ℕ)
  /-- Physical unlinking and retirement of a marked chain after live `prev`. -/
  | unlinkChain (p : P) (prev : ℕ) (chain : List ℕ) (destOpt : Option ℕ)
  /-- Adversarial SMR reclamation of an unprotected `.retired` slot to `.freed`. -/
  | reclaim (addr : ℕ)
  deriving DecidableEq

/-- Transition relation of SCOT without `Hp3` (`main.tex:334-335`). -/
inductive scotNoHp3Step {P K : Type u} [DecidableEq P] :
    ScotNoHp3State P K → ScotNoHp3Label P K → ScotNoHp3State P K → Prop where
  | start {s : ScotNoHp3State P K} {p : P} {key : K} (hidle : s.threads p = .idle) :
      scotNoHp3Step s (.start p key)
        { s with
          hp := setHp3 (setHp3 (clearHp3 s.hp p) p hmHp1 (some headAddr)) p hmHp2 (some headAddr)
          threads := Function.update s.threads p (.atNode key headAddr none headAddr) }
  | readNext_some {s : ScotNoHp3State P K} {p : P} {key : K} {prev curr nxt : ℕ}
      {prevNext : Option ℕ} {marked : Bool}
      (hth : s.threads p = .atNode key prev prevNext curr)
      (hnext : (s.heap curr).nextOrNull = ⟨some nxt, marked⟩) :
      scotNoHp3Step s (.readNext p)
        { s with
          hp := setHp3 s.hp p hmHp0 (some nxt)
          threads := Function.update s.threads p (.validate key prev prevNext curr nxt marked) }
  | readNext_none {s : ScotNoHp3State P K} {p : P} {key : K} {prev curr : ℕ}
      {prevNext : Option ℕ} {marked : Bool}
      (hth : s.threads p = .atNode key prev prevNext curr)
      (hnext : (s.heap curr).nextOrNull = ⟨none, marked⟩) :
      scotNoHp3Step s (.readNext p)
        { s with
          hp := clearHp3 s.hp p
          threads := Function.update s.threads p .idle }
  | validate_unmarked_ok {s : ScotNoHp3State P K} {p : P} {key : K} {prev curr nxt : ℕ}
      {prevNext : Option ℕ}
      (hth : s.threads p = .validate key prev prevNext curr nxt false)
      (hval : (s.heap curr).nextOrNull = MarkedPtr.unmarked (some nxt)) :
      scotNoHp3Step s (.validateNext p)
        { s with
          hp := setHp3 (setHp3 s.hp p hmHp2 (some curr)) p hmHp1 (some nxt)
          threads := Function.update s.threads p (.atNode key curr (some nxt) nxt) }
  | validate_marked_scot_ok {s : ScotNoHp3State P K} {p : P} {key : K} {prev curr nxt : ℕ}
      {prevNext : Option ℕ}
      (hth : s.threads p = .validate key prev prevNext curr nxt true)
      (hscot : (s.heap prev).nextOrNull = MarkedPtr.unmarked prevNext) :
      scotNoHp3Step s (.validateNext p)
        { s with
          hp := setHp3 s.hp p hmHp1 (some nxt)
          threads := Function.update s.threads p (.atNode key prev prevNext nxt) }
  | validate_fail {s : ScotNoHp3State P K} {p : P} {key : K} {prev curr nxt : ℕ}
      {prevNext : Option ℕ} {marked : Bool}
      (hth : s.threads p = .validate key prev prevNext curr nxt marked)
      (hfail : if marked then (s.heap prev).nextOrNull ≠ MarkedPtr.unmarked prevNext
               else (s.heap curr).nextOrNull ≠ MarkedPtr.unmarked (some nxt)) :
      scotNoHp3Step s (.validateNext p)
        { s with
          hp := setHp3 (setHp3 (clearHp3 s.hp p) p hmHp1 (some headAddr)) p hmHp2 (some headAddr)
          threads := Function.update s.threads p (.atNode key headAddr none headAddr) }
  | insertAfter {s : ScotNoHp3State P K} {p : P} {prev addr : ℕ} {k : K} {nxt : Option ℕ}
      {ndp : ListNode K}
      (hprev_live : (s.heap prev).status = .live ndp)
      (hprev_next : ndp.next = MarkedPtr.unmarked nxt)
      (hfree : (s.heap addr).status = .unallocated ∨ (s.heap addr).status = .freed)
      (hne : addr ≠ prev) :
      scotNoHp3Step s (.insertAfter p prev addr k)
        { s with
          heap := fun a =>
            if a = addr then
              { status := .live ⟨some k, MarkedPtr.unmarked nxt⟩, ver := (s.heap addr).ver + 1 }
            else if a = prev then
              setLiveNext (s.heap prev) (MarkedPtr.unmarked (some addr))
            else s.heap a }
  | markNode {s : ScotNoHp3State P K} {p : P} {addr : ℕ} {nxt : Option ℕ} {nd : ListNode K}
      (hne : addr ≠ headAddr)
      (hlive : (s.heap addr).status = .live nd)
      (hnext : nd.next = MarkedPtr.unmarked nxt) :
      scotNoHp3Step s (.markNode p addr)
        { s with
          heap := Function.update s.heap addr
            { s.heap addr with status := .live { nd with next := MarkedPtr.mkMarked nxt } } }
  | unlinkChain {s : ScotNoHp3State P K} {p : P} {prev first : ℕ} {rest : List ℕ}
      {destOpt : Option ℕ} {ndp : ListNode K}
      (hprev_live : (s.heap prev).status = .live ndp)
      (hprev_next : ndp.next = MarkedPtr.unmarked (some first))
      (hchain : MarkedChain s.heap first (first :: rest) destOpt)
      (hprev_notin : prev ∉ first :: rest) :
      scotNoHp3Step s (.unlinkChain p prev (first :: rest) destOpt)
        { s with
          heap := fun a =>
            if a = prev then setLiveNext (s.heap prev) (MarkedPtr.unmarked destOpt)
            else retireChainHeap s.heap (first :: rest) a }
  | reclaim {s : ScotNoHp3State P K} {addr : ℕ} {nd : ListNode K}
      (hret : (s.heap addr).status = .retired nd)
      (hunprot : ¬ IsProtected s.hp addr) :
      scotNoHp3Step s (.reclaim addr)
        { s with heap := Function.update s.heap addr { s.heap addr with status := .freed } }

/-- The labeled transition system for SCOT without `Hp3`. -/
def scotNoHp3LTS (P K : Type u) [DecidableEq P] :
    LTS (ScotNoHp3State P K) (ScotNoHp3Label P K) where
  Tr := scotNoHp3Step

/-- Heap addresses dereferenced by a transition of `scotNoHp3LTS`. -/
def ScotNoHp3DerefAddrs {P K : Type u} (s : ScotNoHp3State P K) :
    ScotNoHp3Label P K → Set ℕ
  | .readNext p =>
      match s.threads p with
      | .atNode _ _ _ curr => {curr}
      | _ => ∅
  | .validateNext p =>
      match s.threads p with
      | .validate _ prev _ curr _ marked => if marked then {prev} else {curr}
      | _ => ∅
  | _ => ∅

/-- **Necessity of `Hp3` — ABA use-after-free when `Hp3` is omitted** (`main.tex:334-335`):
In `scotNoHp3LTS` (SCOT's `*prev == prev_next` check with only 3 HPs and no `Hp3` protecting
`prev_next`), there is a reachable 2-thread execution from `scotNoHp3Init (Fin 2) ℕ` in which:
1. Nodes `N2(1)`, `N3(2)`, `N4(3)` are inserted after `Head(0)` and logically marked.
2. Thread 0 advances from `N2(1)` to `N3(2)`, dropping protection on `N2(1)` (`prevNext = some 1`).
3. Thread 1 unlinks and retires `1, 2, 3`; SMR frees unprotected `1` and `3`.
4. Thread 1 recycles freed address `1` (`ver` increments from `1` to `2`) and links it back at
   `Head(0).next = unmarked (some 1)` (ABA).
5. Thread 0 reads `N3(2).next = mkMarked (some 3)`, falsely passes SCOT's `*prev == prev_next`
   pointer comparison due to ABA on address `1`, and dereferences the already-freed node `N4(3)`. -/
theorem scot_without_hp3_aba_use_after_free :
    ∃ (tr : List (ScotNoHp3Label (Fin 2) ℕ)) (s s' : ScotNoHp3State (Fin 2) ℕ)
      (lbl : ScotNoHp3Label (Fin 2) ℕ) (abaAddr freedAddr : ℕ),
      (scotNoHp3LTS (Fin 2) ℕ).MTr (scotNoHp3Init (Fin 2) ℕ) tr s ∧
      (scotNoHp3LTS (Fin 2) ℕ).Tr s lbl s' ∧
      (s.heap abaAddr).ver = 2 ∧
      (s.heap headAddr).nextOrNull = MarkedPtr.unmarked (some abaAddr) ∧
      freedAddr ∈ ScotNoHp3DerefAddrs s lbl ∧
      (s.heap freedAddr).status = .freed := by
  let p0 : Fin 2 := 0
  let p1 : Fin 2 := 1
  let mkH (h0 h1 h2 h3 : HeapSlot ℕ) : ℕ → HeapSlot ℕ := fun a =>
    match a with
    | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3
    | _ => { status := .unallocated, ver := 0 }
  let mkHp (a0 a1 a2 : Option ℕ) : HpTable (Fin 2) 3 := fun p i =>
    if p = p0 then
      match i.val with | 0 => a0 | 1 => a1 | _ => a2
    else none
  let mkTh (t0 : ScotNoHp3Phase ℕ) : Fin 2 → ScotNoHp3Phase ℕ := fun p =>
    if p = p0 then t0 else .idle
  let un : HeapSlot ℕ := { status := .unallocated, ver := 0 }
  let h0_0 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.null⟩, ver := 1 }
  let h0_3 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 3)⟩, ver := 1 }
  let h0_2 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 2)⟩, ver := 1 }
  let h0_1 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 1)⟩, ver := 1 }
  let h3_u : HeapSlot ℕ := { status := .live ⟨some 30, MarkedPtr.null⟩, ver := 1 }
  let h3_m : HeapSlot ℕ := { status := .live ⟨some 30, MarkedPtr.mkMarked none⟩, ver := 1 }
  let h3_r : HeapSlot ℕ := { status := .retired ⟨some 30, MarkedPtr.mkMarked none⟩, ver := 1 }
  let h3_f : HeapSlot ℕ := { status := .freed, ver := 1 }
  let h2_u : HeapSlot ℕ := { status := .live ⟨some 20, MarkedPtr.unmarked (some 3)⟩, ver := 1 }
  let h2_m : HeapSlot ℕ := { status := .live ⟨some 20, MarkedPtr.mkMarked (some 3)⟩, ver := 1 }
  let h2_r : HeapSlot ℕ := { status := .retired ⟨some 20, MarkedPtr.mkMarked (some 3)⟩, ver := 1 }
  let h1_u : HeapSlot ℕ := { status := .live ⟨some 10, MarkedPtr.unmarked (some 2)⟩, ver := 1 }
  let h1_m : HeapSlot ℕ := { status := .live ⟨some 10, MarkedPtr.mkMarked (some 2)⟩, ver := 1 }
  let h1_r : HeapSlot ℕ := { status := .retired ⟨some 10, MarkedPtr.mkMarked (some 2)⟩, ver := 1 }
  let h1_f : HeapSlot ℕ := { status := .freed, ver := 1 }
  let h1_aba : HeapSlot ℕ := { status := .live ⟨some 5, MarkedPtr.null⟩, ver := 2 }
  let s0 : ScotNoHp3State (Fin 2) ℕ := scotNoHp3Init (Fin 2) ℕ
  let s1 : ScotNoHp3State (Fin 2) ℕ := ⟨mkH h0_3 un un h3_u, mkHp none none none, mkTh .idle⟩
  let s2 : ScotNoHp3State (Fin 2) ℕ := ⟨mkH h0_2 un h2_u h3_u, mkHp none none none, mkTh .idle⟩
  let s3 : ScotNoHp3State (Fin 2) ℕ := ⟨mkH h0_1 h1_u h2_u h3_u, mkHp none none none, mkTh .idle⟩
  let s4 : ScotNoHp3State (Fin 2) ℕ := ⟨mkH h0_1 h1_m h2_u h3_u, mkHp none none none, mkTh .idle⟩
  let s5 : ScotNoHp3State (Fin 2) ℕ := ⟨mkH h0_1 h1_m h2_m h3_u, mkHp none none none, mkTh .idle⟩
  let s6 : ScotNoHp3State (Fin 2) ℕ := ⟨mkH h0_1 h1_m h2_m h3_m, mkHp none none none, mkTh .idle⟩
  let s7 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_m h2_m h3_m, mkHp none (some 0) (some 0), mkTh (.atNode 40 0 none 0)⟩
  let s8 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_m h2_m h3_m, mkHp (some 1) (some 0) (some 0),
     mkTh (.validate 40 0 none 0 1 false)⟩
  let s9 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_m h2_m h3_m, mkHp (some 1) (some 1) (some 0), mkTh (.atNode 40 0 (some 1) 1)⟩
  let s10 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_m h2_m h3_m, mkHp (some 2) (some 1) (some 0),
     mkTh (.validate 40 0 (some 1) 1 2 true)⟩
  let s11 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_m h2_m h3_m, mkHp (some 2) (some 2) (some 0), mkTh (.atNode 40 0 (some 1) 2)⟩
  let s12 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_0 h1_r h2_r h3_r, mkHp (some 2) (some 2) (some 0), mkTh (.atNode 40 0 (some 1) 2)⟩
  let s13 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_0 h1_f h2_r h3_r, mkHp (some 2) (some 2) (some 0), mkTh (.atNode 40 0 (some 1) 2)⟩
  let s14 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_0 h1_f h2_r h3_f, mkHp (some 2) (some 2) (some 0), mkTh (.atNode 40 0 (some 1) 2)⟩
  let s15 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_aba h2_r h3_f, mkHp (some 2) (some 2) (some 0), mkTh (.atNode 40 0 (some 1) 2)⟩
  let s16 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_aba h2_r h3_f, mkHp (some 3) (some 2) (some 0),
     mkTh (.validate 40 0 (some 1) 2 3 true)⟩
  let s17 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_aba h2_r h3_f, mkHp (some 3) (some 3) (some 0), mkTh (.atNode 40 0 (some 1) 3)⟩
  let s18 : ScotNoHp3State (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_aba h2_r h3_f, mkHp none none none, mkTh .idle⟩
  have h1 : scotNoHp3Step s0 (.insertAfter p1 0 3 30) s1 := by
    convert scotNoHp3Step.insertAfter (s := s0) (p := p1) (prev := 0) (addr := 3) (k := 30)
      (nxt := none) (ndp := ⟨none, MarkedPtr.null⟩) rfl rfl (Or.inl rfl) (by decide) using 1
    refine ScotNoHp3State.ext ?_ ?_ ?_
    · have he0 : emptyListHeap ℕ 0 = { status := .live ⟨none, MarkedPtr.null⟩, ver := 1 } :=
        emptyListHeap_head ℕ
      have hes : ∀ m, emptyListHeap ℕ (m + 1) = un :=
        fun m => emptyListHeap_of_ne ℕ (by rw [headAddr_eq_zero]; omega)
      funext a; rcases a with _ | _ | _ | _ | a <;>
        simp [s0, s1, scotNoHp3Init, mkH, h0_3, h3_u, un, he0, hes,
          MarkedPtr.null_eq_unmarked]
    · funext a i; fin_cases i <;> simp [s0, s1, scotNoHp3Init, mkHp]
    · funext a; simp [s0, s1, scotNoHp3Init, mkTh]
  have h2 : scotNoHp3Step s1 (.insertAfter p1 0 2 20) s2 := by
    convert scotNoHp3Step.insertAfter (s := s1) (p := p1) (prev := 0) (addr := 2) (k := 20)
      (nxt := some 3) (ndp := ⟨none, MarkedPtr.unmarked (some 3)⟩) rfl rfl (Or.inl rfl)
      (by decide) using 1
    refine ScotNoHp3State.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | a <;>
      simp [s1, s2, mkH, h0_3, h0_2, h2_u, h3_u, un]
  have h3 : scotNoHp3Step s2 (.insertAfter p1 0 1 10) s3 := by
    convert scotNoHp3Step.insertAfter (s := s2) (p := p1) (prev := 0) (addr := 1) (k := 10)
      (nxt := some 2) (ndp := ⟨none, MarkedPtr.unmarked (some 2)⟩) rfl rfl (Or.inl rfl)
      (by decide) using 1
    refine ScotNoHp3State.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | a <;>
      simp [s2, s3, mkH, h0_2, h0_1, h1_u, h2_u, h3_u, un]
  have h4 : scotNoHp3Step s3 (.markNode p1 1) s4 := by
    convert scotNoHp3Step.markNode (s := s3) (p := p1) (addr := 1) (nxt := some 2)
      (nd := ⟨some 10, MarkedPtr.unmarked (some 2)⟩) (by decide) rfl rfl using 1
    refine ScotNoHp3State.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | a <;> simp [s3, s4, mkH, h1_u, h1_m]
  have h5 : scotNoHp3Step s4 (.markNode p1 2) s5 := by
    convert scotNoHp3Step.markNode (s := s4) (p := p1) (addr := 2) (nxt := some 3)
      (nd := ⟨some 20, MarkedPtr.unmarked (some 3)⟩) (by decide) rfl rfl using 1
    refine ScotNoHp3State.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | a <;> simp [s4, s5, mkH, h2_u, h2_m]
  have h6 : scotNoHp3Step s5 (.markNode p1 3) s6 := by
    convert scotNoHp3Step.markNode (s := s5) (p := p1) (addr := 3) (nxt := none)
      (nd := ⟨some 30, MarkedPtr.null⟩) (by decide) rfl rfl using 1
    refine ScotNoHp3State.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | a <;>
      simp [s5, s6, mkH, h3_u, h3_m]
  have h7 : scotNoHp3Step s6 (.start p0 40) s7 := by
    convert scotNoHp3Step.start (s := s6) (p := p0) (key := 40) rfl using 1
    refine ScotNoHp3State.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;>
        simp [s6, s7, mkHp, p0, hmHp1_eq_one, hmHp2_eq_two, headAddr_eq_zero]
    · funext a; fin_cases a <;> simp [s6, s7, mkTh, p0, headAddr_eq_zero]
  have h8 : scotNoHp3Step s7 (.readNext p0) s8 := by
    convert scotNoHp3Step.readNext_some (s := s7) (p := p0) (key := 40) (prev := 0)
      (prevNext := none) (curr := 0) (nxt := 1) (marked := false) rfl rfl using 1
    refine ScotNoHp3State.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s7, s8, mkHp, p0, hmHp0_eq_zero]
    · funext a; fin_cases a <;> simp [s7, s8, mkTh, p0]
  have h9 : scotNoHp3Step s8 (.validateNext p0) s9 := by
    convert scotNoHp3Step.validate_unmarked_ok (s := s8) (p := p0) (key := 40) (prev := 0)
      (prevNext := none) (curr := 0) (nxt := 1) rfl rfl using 1
    refine ScotNoHp3State.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;>
        simp [s8, s9, mkHp, p0, hmHp1_eq_one, hmHp2_eq_two]
    · funext a; fin_cases a <;> simp [s8, s9, mkTh, p0]
  have h10 : scotNoHp3Step s9 (.readNext p0) s10 := by
    convert scotNoHp3Step.readNext_some (s := s9) (p := p0) (key := 40) (prev := 0)
      (prevNext := some 1) (curr := 1) (nxt := 2) (marked := true) rfl rfl using 1
    refine ScotNoHp3State.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s9, s10, mkHp, p0, hmHp0_eq_zero]
    · funext a; fin_cases a <;> simp [s9, s10, mkTh, p0]
  have h11 : scotNoHp3Step s10 (.validateNext p0) s11 := by
    convert scotNoHp3Step.validate_marked_scot_ok (s := s10) (p := p0) (key := 40) (prev := 0)
      (prevNext := some 1) (curr := 1) (nxt := 2) rfl rfl using 1
    refine ScotNoHp3State.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s10, s11, mkHp, p0, hmHp1_eq_one]
    · funext a; fin_cases a <;> simp [s10, s11, mkTh, p0]
  have hchain123 : MarkedChain s11.heap 1 [1, 2, 3] none :=
    MarkedChain.cons 1 2 [2, 3] none ⟨some 10, MarkedPtr.mkMarked (some 2)⟩ rfl rfl
      (MarkedChain.cons 2 3 [3] none ⟨some 20, MarkedPtr.mkMarked (some 3)⟩ rfl rfl
        (MarkedChain.single 3 none ⟨some 30, MarkedPtr.mkMarked none⟩ rfl rfl))
  have h12 : scotNoHp3Step s11 (.unlinkChain p1 0 [1, 2, 3] none) s12 := by
    convert scotNoHp3Step.unlinkChain (s := s11) (p := p1) (prev := 0) (first := 1)
      (rest := [2, 3]) (destOpt := none) (ndp := ⟨none, MarkedPtr.unmarked (some 1)⟩)
      rfl rfl hchain123 (by decide) using 1
    refine ScotNoHp3State.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | a <;>
      simp [s11, s12, mkH, retireChainHeap_of_mem, retireChainHeap_of_not_mem, h0_1, h0_0, h1_m,
        h1_r, h2_m, h2_r, h3_m, h3_r, MarkedPtr.null_eq_unmarked]
  have hunprot1 : ¬ IsProtected s12.hp 1 := by
    rintro ⟨q, i, hq⟩
    fin_cases q <;> fin_cases i <;> simp [s12, mkHp, p0] at hq
  have h13 : scotNoHp3Step s12 (.reclaim 1) s13 := by
    convert scotNoHp3Step.reclaim (s := s12) (addr := 1)
      (nd := ⟨some 10, MarkedPtr.mkMarked (some 2)⟩) rfl hunprot1 using 1
    refine ScotNoHp3State.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | a <;> simp [s12, s13, mkH, h1_r, h1_f]
  have hunprot3 : ¬ IsProtected s13.hp 3 := by
    rintro ⟨q, i, hq⟩
    fin_cases q <;> fin_cases i <;> simp [s13, mkHp, p0] at hq
  have h14 : scotNoHp3Step s13 (.reclaim 3) s14 := by
    convert scotNoHp3Step.reclaim (s := s13) (addr := 3)
      (nd := ⟨some 30, MarkedPtr.mkMarked none⟩) rfl hunprot3 using 1
    refine ScotNoHp3State.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | a <;> simp [s13, s14, mkH, h3_r, h3_f]
  have h15 : scotNoHp3Step s14 (.insertAfter p1 0 1 5) s15 := by
    convert scotNoHp3Step.insertAfter (s := s14) (p := p1) (prev := 0) (addr := 1) (k := 5)
      (nxt := none) (ndp := ⟨none, MarkedPtr.null⟩) rfl rfl (Or.inr rfl) (by decide) using 1
    refine ScotNoHp3State.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | a <;>
      simp [s14, s15, mkH, h0_0, h0_1, h1_f, h1_aba, MarkedPtr.null_eq_unmarked]
  have h16 : scotNoHp3Step s15 (.readNext p0) s16 := by
    convert scotNoHp3Step.readNext_some (s := s15) (p := p0) (key := 40) (prev := 0)
      (prevNext := some 1) (curr := 2) (nxt := 3) (marked := true) rfl rfl using 1
    refine ScotNoHp3State.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s15, s16, mkHp, p0, hmHp0_eq_zero]
    · funext a; fin_cases a <;> simp [s15, s16, mkTh, p0]
  have h17 : scotNoHp3Step s16 (.validateNext p0) s17 := by
    convert scotNoHp3Step.validate_marked_scot_ok (s := s16) (p := p0) (key := 40) (prev := 0)
      (prevNext := some 1) (curr := 2) (nxt := 3) rfl rfl using 1
    refine ScotNoHp3State.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s16, s17, mkHp, p0, hmHp1_eq_one]
    · funext a; fin_cases a <;> simp [s16, s17, mkTh, p0]
  have h18 : scotNoHp3Step s17 (.readNext p0) s18 := by
    convert scotNoHp3Step.readNext_none (s := s17) (p := p0) (key := 40) (prev := 0)
      (prevNext := some 1) (curr := 3) (marked := false) rfl rfl using 1
    refine ScotNoHp3State.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s17, s18, mkHp, p0]
    · funext a; fin_cases a <;> simp [s17, s18, mkTh, p0]
  have hreach : (scotNoHp3LTS (Fin 2) ℕ).MTr s0
      [.insertAfter p1 0 3 30, .insertAfter p1 0 2 20, .insertAfter p1 0 1 10,
       .markNode p1 1, .markNode p1 2, .markNode p1 3, .start p0 40,
       .readNext p0, .validateNext p0, .readNext p0, .validateNext p0,
       .unlinkChain p1 0 [1, 2, 3] none, .reclaim 1, .reclaim 3,
       .insertAfter p1 0 1 5, .readNext p0, .validateNext p0] s17 :=
    LTS.MTr.stepL h1 <| LTS.MTr.stepL h2 <| LTS.MTr.stepL h3 <| LTS.MTr.stepL h4 <|
      LTS.MTr.stepL h5 <| LTS.MTr.stepL h6 <| LTS.MTr.stepL h7 <| LTS.MTr.stepL h8 <|
      LTS.MTr.stepL h9 <| LTS.MTr.stepL h10 <| LTS.MTr.stepL h11 <| LTS.MTr.stepL h12 <|
      LTS.MTr.stepL h13 <| LTS.MTr.stepL h14 <| LTS.MTr.stepL h15 <| LTS.MTr.stepL h16 <|
      LTS.MTr.stepL h17 LTS.MTr.refl
  exact ⟨_, s17, s18, .readNext p0, 1, 3, hreach, h18, rfl, rfl,
    by simp [ScotNoHp3DerefAddrs, s17, mkTh], rfl⟩

end Papers.arxiv_2504_06254
