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

public import Papers.arxiv_2504_06254.ScotHarrisProgDef

/-!
# Non-Wait-Freedom of SCOT Harris' Linked List via Traversal Restarts

Formalizes the negative progress result in §5.3 (`arXiv:2504.06254`, `main.tex:453-458`): because
SCOT optimistic traversals must restart (`goto againscot`) whenever a concurrent unlinking breaks
the `*prev != prev_next` invariant, SCOT Harris' linked list guarantees lock-freedom
(`scotHarrisProgressSystem_isLockFree`) but **not** wait-freedom.

Over any `[Nontrivial P]` and `[Nonempty K]`, we construct an explicit 24-step periodic starvation
execution in which a fast thread repeatedly executes `Insert k₀` and `Delete k₀`, letting a slow
`Search k₀` thread enter the logically deleted node and reach `findScotCheck` right before the
fast thread physically unlinks `a` from `Head`, forcing `slow` to fail SCOT's `*prev != prev_next`
check and jump back to `findStart` infinitely often without ever completing.

## Main results

* `Papers.arxiv_2504_06254.scotHarrisProgressSystem_not_isWaitFree`: `scotHarrisProgressSystem`
  is not wait-free over `[Nontrivial P]` and `[Nonempty K]`.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib
open Cslib.Distributed.ConcurrentObjects

universe u

section NonWaitFreeProof

/-- Boundary invariant at the start of every 24-step starvation cycle:
`slow` is at `.findStart (.search k₀)`, `fast` is `.idle`, `headAddr` points to `null`,
and all addresses `≥ s.nextFresh` (`≥ 1`) are `.unallocated`. -/
private def CycleStart {P K : Type u} (k₀ : K) (slow fast : P) (s : ScotProgState P K) : Prop :=
  s.base.threads slow = .findStart (.search k₀) ∧
  s.base.threads fast = .idle ∧
  (s.base.heap headAddr).status = .live ⟨none, MarkedPtr.unmarked none⟩ ∧
  1 ≤ s.nextFresh ∧
  ∀ b ≥ s.nextFresh, (s.base.heap b).status = .unallocated

private def invokeFast {P K : Type u} [DecidableEq P] (fast : P) (op : SetOp K)
    (s : ScotProgState P K) : ScotProgState P K :=
  { base :=
      { s.base with
        threads := Function.update s.base.threads fast
          (match op with
          | .search k => .findStart (.search k)
          | .insert k => .insertAlloc k
          | .delete k => .findStart (.delete k))
        history := s.base.history ++ [.inv fast () op] }
    nextFresh := s.nextFresh }

/-- One step of the 24-step starvation cycle at phase `r < 24`. -/
private def cycleAdvance {P K : Type u} [DecidableEq P] [LinearOrder K]
    (k₀ : K) (slow fast : P) (r : ℕ) (s : ScotProgState P K) :
    ScotProgState P K × StepLabel P :=
  if r = 0 then (invokeFast fast (.insert k₀) s, .invoke fast)
  else if r < 7 then ((scotProgStep s fast).1, .exec fast false)
  else if r = 7 then ((scotProgStep s fast).1, .exec fast true)
  else if r = 8 then (invokeFast fast (.delete k₀) s, .invoke fast)
  else if r < 16 then ((scotProgStep s fast).1, .exec fast false)
  else if r < 21 then ((scotProgStep s slow).1, .exec slow false)
  else if r = 21 then ((scotProgStep s fast).1, .exec fast false)
  else if r = 22 then ((scotProgStep s fast).1, .exec fast true)
  else ((scotProgStep s slow).1, .exec slow false)

private def cycleIter {P K : Type u} [DecidableEq P] [LinearOrder K]
    (k₀ : K) (slow fast : P) (s : ScotProgState P K) : ℕ → ScotProgState P K
  | 0 => s
  | r + 1 => (cycleAdvance k₀ slow fast r (cycleIter k₀ slow fast s r)).1

private theorem cycleIter_succ {P K : Type u} [DecidableEq P] [LinearOrder K]
    (k₀ : K) (slow fast : P) (s : ScotProgState P K) (r : ℕ) :
    cycleIter k₀ slow fast s (r + 1) =
      (cycleAdvance k₀ slow fast r (cycleIter k₀ slow fast s r)).1 := rfl

private theorem tr_exec_of_eq {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotProgState P K} {p : P} {done : Bool}
    (hact : s.base.threads p ≠ .idle) (hd : (scotProgStep s p).2 = done) :
    (scotHarrisProgressSystem P K).lts.Tr s (.exec p done) (scotProgStep s p).1 :=
  ⟨hact, Prod.ext rfl hd⟩

/-- Step invariant bundled cleanly so each phase is verified independently without unfolding
earlier transitions. -/
private theorem cycle_step_0_to_8 {P K : Type u} [DecidableEq P] [LinearOrder K]
    {k₀ : K} {slow fast : P} (hne : slow ≠ fast) {s : ScotProgState P K}
    (hs : CycleStart k₀ slow fast s) :
    let u := cycleIter k₀ slow fast s
    let a := s.nextFresh
    (∀ r < 8, (scotHarrisProgressSystem P K).lts.Tr (u r) (cycleAdvance k₀ slow fast r (u r)).2
      (u (r + 1))) ∧
    (u 8).base.threads slow = .findStart (.search k₀) ∧
    (u 8).base.threads fast = .idle ∧
    ((u 8).base.heap headAddr).status = .live ⟨none, MarkedPtr.unmarked (some a)⟩ ∧
    ((u 8).base.heap a).status = .live ⟨some k₀, MarkedPtr.unmarked none⟩ ∧
    (u 8).nextFresh = a + 1 ∧
    ∀ b ≥ a + 1, ((u 8).base.heap b).status = .unallocated := by
  dsimp only
  obtain ⟨hs_slow, hs_fast, hs_hd, hs_nf, hs_un⟩ := hs
  let a := s.nextFresh
  have ha0 : a ≠ headAddr := by rw [headAddr_eq_zero]; omega
  have h0a : headAddr ≠ a := ha0.symm
  -- Step 0: u0 → u1 (fast invokes Insert k₀)
  have e1 : cycleIter k₀ slow fast s 1 = invokeFast fast (.insert k₀) s := rfl
  generalize hu1 : cycleIter k₀ slow fast s 1 = u1 at e1 ⊢
  have htr0 : (scotHarrisProgressSystem P K).lts.Tr s (.invoke fast) u1 :=
    ⟨.insert k₀, ⟨hs_fast, by rw [e1]; rfl⟩, by rw [e1]; rfl⟩
  have h1_sl : u1.base.threads slow = .findStart (.search k₀) := by
    rw [e1]; simp [invokeFast, Function.update_of_ne hne, hs_slow]
  have h1_fa : u1.base.threads fast = .insertAlloc k₀ := by
    rw [e1]; simp [invokeFast, Function.update_self]
  have h1_hp : u1.base.heap = s.base.heap := by rw [e1]; rfl
  have h1_nf : u1.nextFresh = a := by rw [e1]; rfl
  -- Step 1: u1 → u2 (fast allocates `a`)
  have e2 : cycleIter k₀ slow fast s 2 = (scotProgStep u1 fast).1 := by
    rw [cycleIter_succ, hu1]; rfl
  generalize hu2 : cycleIter k₀ slow fast s 2 = u2 at e2 ⊢
  have hst1 := scotProgStep_of_insertAlloc h1_fa
  have htr1 : (scotHarrisProgressSystem P K).lts.Tr u1 (.exec fast false) u2 :=
    e2 ▸ tr_exec_of_eq (by simp [h1_fa]) (by rw [hst1])
  have h2_sl : u2.base.threads slow = .findStart (.search k₀) := by
    rw [e2, hst1]; simp [Function.update_of_ne hne, h1_sl]
  have h2_fa : u2.base.threads fast = .findStart (.insert k₀ a) := by
    rw [e2, hst1]; simp [h1_nf, Function.update_self]
  have h2_hd : (u2.base.heap headAddr).status = .live ⟨none, MarkedPtr.unmarked none⟩ := by
    rw [e2, hst1]; simp [h1_nf, h1_hp, Function.update_of_ne h0a, hs_hd]
  have h2_a : (u2.base.heap a).status = .live ⟨some k₀, MarkedPtr.null⟩ := by
    rw [e2, hst1]; simp [h1_nf, Function.update_self]
  have h2_un : ∀ b ≥ a + 1, (u2.base.heap b).status = .unallocated := fun b hb => by
    have hba : b ≠ a := by omega
    rw [e2, hst1]; simp [h1_nf, h1_hp, Function.update_of_ne hba, hs_un b (by omega)]
  have h2_nf : u2.nextFresh = a + 1 := by rw [e2, hst1]; simp [h1_nf]
  -- Step 2: u2 → u3 (fast findStart → findAtHead)
  have e3 : cycleIter k₀ slow fast s 3 = (scotProgStep u2 fast).1 := by
    rw [cycleIter_succ, hu2]; rfl
  generalize hu3 : cycleIter k₀ slow fast s 3 = u3 at e3 ⊢
  have hst2 := scotProgStep_of_other (s := u2) (p := fast) (by simp [h2_fa]) (by simp [h2_fa])
  rw [scotStep_of_findStart h2_fa] at hst2
  have htr2 : (scotHarrisProgressSystem P K).lts.Tr u2 (.exec fast false) u3 :=
    e3 ▸ tr_exec_of_eq (by simp [h2_fa]) (by rw [hst2])
  have h3_sl : u3.base.threads slow = .findStart (.search k₀) := by
    rw [e3, hst2]; simp [Function.update_of_ne hne, h2_sl]
  have h3_fa : u3.base.threads fast = .findAtHead (.insert k₀ a) := by
    rw [e3, hst2]; simp [Function.update_self]
  have h3_hp : u3.base.heap = u2.base.heap := by rw [e3, hst2]
  have h3_nf : u3.nextFresh = a + 1 := by rw [e3, hst2]; exact h2_nf
  -- Step 3: u3 → u4 (fast findAtHead → findAtHeadVal)
  have hhd_nx2 : (u2.base.heap headAddr).nextOrNull = MarkedPtr.unmarked none :=
    HeapSlot.nextOrNull_of_live h2_hd
  have e4 : cycleIter k₀ slow fast s 4 = (scotProgStep u3 fast).1 := by
    rw [cycleIter_succ, hu3]; rfl
  generalize hu4 : cycleIter k₀ slow fast s 4 = u4 at e4 ⊢
  have hst3 := scotProgStep_of_other (s := u3) (p := fast) (by simp [h3_fa]) (by simp [h3_fa])
  rw [scotStep_of_findAtHead h3_fa, h3_hp, hhd_nx2] at hst3; dsimp only at hst3
  have htr3 : (scotHarrisProgressSystem P K).lts.Tr u3 (.exec fast false) u4 :=
    e4 ▸ tr_exec_of_eq (by simp [h3_fa]) (by rw [hst3])
  have h4_sl : u4.base.threads slow = .findStart (.search k₀) := by
    rw [e4, hst3]; simp [Function.update_of_ne hne, h3_sl]
  have h4_fa : u4.base.threads fast = .findAtHeadVal (.insert k₀ a) (MarkedPtr.unmarked none) := by
    rw [e4, hst3]; simp [Function.update_self]
  have h4_hp : u4.base.heap = u2.base.heap := by rw [e4, hst3]
  have h4_nf : u4.nextFresh = a + 1 := by rw [e4, hst3]; exact h3_nf
  -- Step 4: u4 → u5 (fast findAtHeadVal → findAfterLoop)
  have e5 : cycleIter k₀ slow fast s 5 = (scotProgStep u4 fast).1 := by
    rw [cycleIter_succ, hu4]; rfl
  generalize hu5 : cycleIter k₀ slow fast s 5 = u5 at e5 ⊢
  have hst4 : scotProgStep u4 fast =
      ({ base := { u4.base with
          hp := dupHp (dupHp (dupHp u4.base.hp fast hp1 hp2) fast hp0 hp3) fast hp0 hp1
          threads := Function.update u4.base.threads fast
            (.findAfterLoop (.insert k₀ a) headAddr none none (MarkedPtr.unmarked none)) }
         nextFresh := u4.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h4_fa]) (by simp [h4_fa]),
      scotStep_of_findAtHeadVal h4_fa]
    simp [h4_hp, hhd_nx2]
  have htr4 : (scotHarrisProgressSystem P K).lts.Tr u4 (.exec fast false) u5 :=
    e5 ▸ tr_exec_of_eq (by simp [h4_fa]) (by rw [hst4])
  have h5_sl : u5.base.threads slow = .findStart (.search k₀) := by
    rw [e5, hst4]; simp [Function.update_of_ne hne, h4_sl]
  have h5_fa : u5.base.threads fast =
      .findAfterLoop (.insert k₀ a) headAddr none none (MarkedPtr.unmarked none) := by
    rw [e5, hst4]; simp [Function.update_self]
  have h5_hp : u5.base.heap = u2.base.heap := by rw [e5, hst4]; exact h4_hp
  have h5_nf : u5.nextFresh = a + 1 := by rw [e5, hst4]; exact h4_nf
  -- Step 5: u5 → u6 (fast findAfterLoop → insertCAS)
  have e6 : cycleIter k₀ slow fast s 6 = (scotProgStep u5 fast).1 := by
    rw [cycleIter_succ, hu5]; rfl
  generalize hu6 : cycleIter k₀ slow fast s 6 = u6 at e6 ⊢
  have hst5 : scotProgStep u5 fast =
      ({ base := { u5.base with
          heap := Function.update u5.base.heap a
            ((u5.base.heap a).setNext (MarkedPtr.unmarked none))
          threads := Function.update u5.base.threads fast (.insertCAS k₀ a headAddr none) }
         nextFresh := u5.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h5_fa]) (by simp [h5_fa]),
      scotStep_of_findAfterLoop h5_fa]
    simp [finishDoFind_insert]
  have htr5 : (scotHarrisProgressSystem P K).lts.Tr u5 (.exec fast false) u6 :=
    e6 ▸ tr_exec_of_eq (by simp [h5_fa]) (by rw [hst5])
  have h6_sl : u6.base.threads slow = .findStart (.search k₀) := by
    rw [e6, hst5]; simp [Function.update_of_ne hne, h5_sl]
  have h6_fa : u6.base.threads fast = .insertCAS k₀ a headAddr none := by
    rw [e6, hst5]; simp [Function.update_self]
  have h6_hd : (u6.base.heap headAddr).status = .live ⟨none, MarkedPtr.unmarked none⟩ := by
    rw [e6, hst5]; simp [h5_hp, Function.update_of_ne h0a, h2_hd]
  have h6_a : (u6.base.heap a).status = .live ⟨some k₀, MarkedPtr.unmarked none⟩ := by
    rw [e6, hst5]; dsimp only
    rw [h5_hp, Function.update_self, HeapSlot.setNext_status_of_live h2_a]
  have h6_un : ∀ b ≥ a + 1, (u6.base.heap b).status = .unallocated := fun b hb => by
    have hba : b ≠ a := by omega
    rw [e6, hst5]; simp [h5_hp, Function.update_of_ne hba, h2_un b hb]
  have h6_nf : u6.nextFresh = a + 1 := by rw [e6, hst5]; exact h5_nf
  -- Step 6: u6 → u7 (fast insertCAS succeeds: `Head.next := unmarked (some a)`)
  have hhd_nx6 : (u6.base.heap headAddr).nextOrNull = MarkedPtr.unmarked none :=
    HeapSlot.nextOrNull_of_live h6_hd
  have e7 : cycleIter k₀ slow fast s 7 = (scotProgStep u6 fast).1 := by
    rw [cycleIter_succ, hu6]; rfl
  generalize hu7 : cycleIter k₀ slow fast s 7 = u7 at e7 ⊢
  have hst6 : scotProgStep u6 fast =
      ({ base := { u6.base with
          heap := Function.update u6.base.heap headAddr
            ((u6.base.heap headAddr).setNext (MarkedPtr.unmarked (some a)))
          hp := clearHp u6.base.hp fast
          threads := Function.update u6.base.threads fast (.returning true) }
         nextFresh := u6.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h6_fa]) (by simp [h6_fa]),
      scotStep_of_insertCAS h6_fa]
    simp [hhd_nx6]
  have htr6 : (scotHarrisProgressSystem P K).lts.Tr u6 (.exec fast false) u7 :=
    e7 ▸ tr_exec_of_eq (by simp [h6_fa]) (by rw [hst6])
  have h7_sl : u7.base.threads slow = .findStart (.search k₀) := by
    rw [e7, hst6]; simp [Function.update_of_ne hne, h6_sl]
  have h7_fa : u7.base.threads fast = .returning true := by
    rw [e7, hst6]; simp [Function.update_self]
  have h7_hd : (u7.base.heap headAddr).status = .live ⟨none, MarkedPtr.unmarked (some a)⟩ := by
    rw [e7, hst6]; dsimp only
    rw [Function.update_self, HeapSlot.setNext_status_of_live h6_hd]
  have h7_a : (u7.base.heap a).status = .live ⟨some k₀, MarkedPtr.unmarked none⟩ := by
    rw [e7, hst6]; simp [Function.update_of_ne ha0, h6_a]
  have h7_un : ∀ b ≥ a + 1, (u7.base.heap b).status = .unallocated := fun b hb => by
    have hb0 : b ≠ headAddr := by rw [headAddr_eq_zero]; omega
    rw [e7, hst6]; simp [Function.update_of_ne hb0, h6_un b hb]
  have h7_nf : u7.nextFresh = a + 1 := by rw [e7, hst6]; exact h6_nf
  -- Step 7: u7 → u8 (fast returning true → idle)
  have e8 : cycleIter k₀ slow fast s 8 = (scotProgStep u7 fast).1 := by
    rw [cycleIter_succ, hu7]; rfl
  generalize hu8 : cycleIter k₀ slow fast s 8 = u8 at e8 ⊢
  have hst7 := scotProgStep_of_other (s := u7) (p := fast) (by simp [h7_fa]) (by simp [h7_fa])
  rw [scotStep_of_returning h7_fa] at hst7
  have htr7 : (scotHarrisProgressSystem P K).lts.Tr u7 (.exec fast true) u8 :=
    e8 ▸ tr_exec_of_eq (by simp [h7_fa]) (by rw [hst7])
  have h8_sl : u8.base.threads slow = .findStart (.search k₀) := by
    rw [e8, hst7]; simp [Function.update_of_ne hne, h7_sl]
  have h8_fa : u8.base.threads fast = .idle := by
    rw [e8, hst7]; simp [Function.update_self]
  have h8_hp : u8.base.heap = u7.base.heap := by rw [e8, hst7]
  have h8_nf : u8.nextFresh = a + 1 := by rw [e8, hst7]; exact h7_nf
  refine ⟨fun r hr => ?_, h8_sl, h8_fa, h8_hp ▸ h7_hd, h8_hp ▸ h7_a, h8_nf, h8_hp ▸ h7_un⟩
  match r with
  | 0 => simpa [cycleIter, cycleAdvance, hu1, e1] using htr0
  | 1 => simpa [hu1, hu2, cycleAdvance] using htr1
  | 2 => simpa [hu2, hu3, cycleAdvance] using htr2
  | 3 => simpa [hu3, hu4, cycleAdvance] using htr3
  | 4 => simpa [hu4, hu5, cycleAdvance] using htr4
  | 5 => simpa [hu5, hu6, cycleAdvance] using htr5
  | 6 => simpa [hu6, hu7, cycleAdvance] using htr6
  | 7 => simpa [hu7, hu8, cycleAdvance] using htr7
  | _ + 8 => omega

private theorem cycle_step_8_to_16 {P K : Type u} [DecidableEq P] [LinearOrder K]
    {k₀ : K} {slow fast : P} (hne : slow ≠ fast) {s : ScotProgState P K} {a : ℕ}
    (ha0 : a ≠ headAddr)
    (h8_sl : (cycleIter k₀ slow fast s 8).base.threads slow = .findStart (.search k₀))
    (h8_fa : (cycleIter k₀ slow fast s 8).base.threads fast = .idle)
    (h8_hd : ((cycleIter k₀ slow fast s 8).base.heap headAddr).status =
      .live ⟨none, MarkedPtr.unmarked (some a)⟩)
    (h8_a : ((cycleIter k₀ slow fast s 8).base.heap a).status =
      .live ⟨some k₀, MarkedPtr.unmarked none⟩)
    (h8_nf : (cycleIter k₀ slow fast s 8).nextFresh = a + 1)
    (h8_un : ∀ b ≥ a + 1, ((cycleIter k₀ slow fast s 8).base.heap b).status = .unallocated) :
    let u := cycleIter k₀ slow fast s
    (∀ r, 8 ≤ r → r < 16 →
      (scotHarrisProgressSystem P K).lts.Tr (u r) (cycleAdvance k₀ slow fast r (u r)).2
        (u (r + 1))) ∧
    (u 16).base.threads slow = .findStart (.search k₀) ∧
    (u 16).base.threads fast = .deleteUnlink headAddr a none ∧
    ((u 16).base.heap headAddr).status = .live ⟨none, MarkedPtr.unmarked (some a)⟩ ∧
    ((u 16).base.heap a).status = .live ⟨some k₀, MarkedPtr.mkMarked none⟩ ∧
    (u 16).nextFresh = a + 1 ∧
    ∀ b ≥ a + 1, ((u 16).base.heap b).status = .unallocated := by
  dsimp only
  have h0a : headAddr ≠ a := ha0.symm
  generalize hu8 : cycleIter k₀ slow fast s 8 = u8 at h8_sl h8_fa h8_hd h8_a h8_nf h8_un ⊢
  have hhd_nx8 : (u8.base.heap headAddr).nextOrNull = MarkedPtr.unmarked (some a) :=
    HeapSlot.nextOrNull_of_live h8_hd
  have ha_nx8 : (u8.base.heap a).nextOrNull = MarkedPtr.unmarked none :=
    HeapSlot.nextOrNull_of_live h8_a
  have ha_key8 : (u8.base.heap a).keyOrNone = some k₀ :=
    HeapSlot.keyOrNone_of_live h8_a
  -- Step 8: fast invokes Delete k₀
  have e9 : cycleIter k₀ slow fast s 9 = invokeFast fast (.delete k₀) u8 := by
    rw [cycleIter_succ, hu8]; rfl
  generalize hu9 : cycleIter k₀ slow fast s 9 = u9 at e9 ⊢
  have htr8 : (scotHarrisProgressSystem P K).lts.Tr u8 (.invoke fast) u9 :=
    ⟨.delete k₀, ⟨h8_fa, by rw [e9]; rfl⟩, by rw [e9]; rfl⟩
  have h9_sl : u9.base.threads slow = .findStart (.search k₀) := by
    rw [e9]; simp [invokeFast, Function.update_of_ne hne, h8_sl]
  have h9_fa : u9.base.threads fast = .findStart (.delete k₀) := by
    rw [e9]; simp [invokeFast, Function.update_self]
  have h9_hp : u9.base.heap = u8.base.heap := by rw [e9]; rfl
  have h9_nf : u9.nextFresh = a + 1 := by rw [e9]; exact h8_nf
  -- Step 9: fast findStart → findAtHead
  have e10 : cycleIter k₀ slow fast s 10 = (scotProgStep u9 fast).1 := by
    rw [cycleIter_succ, hu9]; rfl
  generalize hu10 : cycleIter k₀ slow fast s 10 = u10 at e10 ⊢
  have hst9 := scotProgStep_of_other (s := u9) (p := fast) (by simp [h9_fa]) (by simp [h9_fa])
  rw [scotStep_of_findStart h9_fa] at hst9
  have htr9 : (scotHarrisProgressSystem P K).lts.Tr u9 (.exec fast false) u10 :=
    e10 ▸ tr_exec_of_eq (by simp [h9_fa]) (by rw [hst9])
  have h10_sl : u10.base.threads slow = .findStart (.search k₀) := by
    rw [e10, hst9]; simp [Function.update_of_ne hne, h9_sl]
  have h10_fa : u10.base.threads fast = .findAtHead (.delete k₀) := by
    rw [e10, hst9]; simp [Function.update_self]
  have h10_hp : u10.base.heap = u8.base.heap := by rw [e10, hst9]; exact h9_hp
  have h10_nf : u10.nextFresh = a + 1 := by rw [e10, hst9]; exact h9_nf
  -- Step 10: fast findAtHead → findAtHeadVal
  have e11 : cycleIter k₀ slow fast s 11 = (scotProgStep u10 fast).1 := by
    rw [cycleIter_succ, hu10]; rfl
  generalize hu11 : cycleIter k₀ slow fast s 11 = u11 at e11 ⊢
  have hst10 := scotProgStep_of_other (s := u10) (p := fast) (by simp [h10_fa]) (by simp [h10_fa])
  rw [scotStep_of_findAtHead h10_fa, h10_hp, hhd_nx8] at hst10; dsimp only at hst10
  have htr10 : (scotHarrisProgressSystem P K).lts.Tr u10 (.exec fast false) u11 :=
    e11 ▸ tr_exec_of_eq (by simp [h10_fa]) (by rw [hst10])
  have h11_sl : u11.base.threads slow = .findStart (.search k₀) := by
    rw [e11, hst10]; simp [Function.update_of_ne hne, h10_sl]
  have h11_fa : u11.base.threads fast =
      .findAtHeadVal (.delete k₀) (MarkedPtr.unmarked (some a)) := by
    rw [e11, hst10]; simp [Function.update_self]
  have h11_hp : u11.base.heap = u8.base.heap := by rw [e11, hst10]
  have h11_nf : u11.nextFresh = a + 1 := by rw [e11, hst10]; exact h10_nf
  -- Step 11: fast findAtHeadVal → findProtectRead
  have e12 : cycleIter k₀ slow fast s 12 = (scotProgStep u11 fast).1 := by
    rw [cycleIter_succ, hu11]; rfl
  generalize hu12 : cycleIter k₀ slow fast s 12 = u12 at e12 ⊢
  have hst11 : scotProgStep u11 fast =
      ({ base := { u11.base with
          hp := dupHp (dupHp (dupHp u11.base.hp fast hp1 hp2) fast hp0 hp3) fast hp0 hp1
          threads := Function.update u11.base.threads fast
            (.findProtectRead (.delete k₀) headAddr a a) }
         nextFresh := u11.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h11_fa]) (by simp [h11_fa]),
      scotStep_of_findAtHeadVal h11_fa]
    simp [h11_hp, hhd_nx8]
  have htr11 : (scotHarrisProgressSystem P K).lts.Tr u11 (.exec fast false) u12 :=
    e12 ▸ tr_exec_of_eq (by simp [h11_fa]) (by rw [hst11])
  have h12_sl : u12.base.threads slow = .findStart (.search k₀) := by
    rw [e12, hst11]; simp [Function.update_of_ne hne, h11_sl]
  have h12_fa : u12.base.threads fast = .findProtectRead (.delete k₀) headAddr a a := by
    rw [e12, hst11]; simp [Function.update_self]
  have h12_hp : u12.base.heap = u8.base.heap := by rw [e12, hst11]; exact h11_hp
  have h12_nf : u12.nextFresh = a + 1 := by rw [e12, hst11]; exact h11_nf
  -- Step 12: fast findProtectRead → findProtectVal
  have e13 : cycleIter k₀ slow fast s 13 = (scotProgStep u12 fast).1 := by
    rw [cycleIter_succ, hu12]; rfl
  generalize hu13 : cycleIter k₀ slow fast s 13 = u13 at e13 ⊢
  have hst12 := scotProgStep_of_other (s := u12) (p := fast) (by simp [h12_fa]) (by simp [h12_fa])
  rw [scotStep_of_findProtectRead h12_fa, h12_hp, ha_nx8] at hst12; dsimp only at hst12
  have htr12 : (scotHarrisProgressSystem P K).lts.Tr u12 (.exec fast false) u13 :=
    e13 ▸ tr_exec_of_eq (by simp [h12_fa]) (by rw [hst12])
  have h13_sl : u13.base.threads slow = .findStart (.search k₀) := by
    rw [e13, hst12]; simp [Function.update_of_ne hne, h12_sl]
  have h13_fa : u13.base.threads fast =
      .findProtectVal (.delete k₀) headAddr a a (MarkedPtr.unmarked none) := by
    rw [e13, hst12]; simp [Function.update_self]
  have h13_hp : u13.base.heap = u8.base.heap := by rw [e13, hst12]
  have h13_nf : u13.nextFresh = a + 1 := by rw [e13, hst12]; exact h12_nf
  -- Step 13: fast findProtectVal → findAfterLoop
  have e14 : cycleIter k₀ slow fast s 14 = (scotProgStep u13 fast).1 := by
    rw [cycleIter_succ, hu13]; rfl
  generalize hu14 : cycleIter k₀ slow fast s 14 = u14 at e14 ⊢
  have hst13 : scotProgStep u13 fast =
      ({ base := { u13.base with
          threads := Function.update u13.base.threads fast
            (.findAfterLoop (.delete k₀) headAddr (some a) (some a) (MarkedPtr.unmarked none)) }
         nextFresh := u13.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h13_fa]) (by simp [h13_fa]),
      scotStep_of_findProtectVal h13_fa]
    simp [h13_hp, ha_nx8, ha_key8]
  have htr13 : (scotHarrisProgressSystem P K).lts.Tr u13 (.exec fast false) u14 :=
    e14 ▸ tr_exec_of_eq (by simp [h13_fa]) (by rw [hst13])
  have h14_sl : u14.base.threads slow = .findStart (.search k₀) := by
    rw [e14, hst13]; simp [Function.update_of_ne hne, h13_sl]
  have h14_fa : u14.base.threads fast =
      .findAfterLoop (.delete k₀) headAddr (some a) (some a) (MarkedPtr.unmarked none) := by
    rw [e14, hst13]; simp [Function.update_self]
  have h14_hp : u14.base.heap = u8.base.heap := by rw [e14, hst13]; exact h13_hp
  have h14_nf : u14.nextFresh = a + 1 := by rw [e14, hst13]; exact h13_nf
  -- Step 14: fast findAfterLoop → deleteMark
  have e15 : cycleIter k₀ slow fast s 15 = (scotProgStep u14 fast).1 := by
    rw [cycleIter_succ, hu14]; rfl
  generalize hu15 : cycleIter k₀ slow fast s 15 = u15 at e15 ⊢
  have hst14 : scotProgStep u14 fast =
      ({ base := { u14.base with
          threads := Function.update u14.base.threads fast
            (.deleteMark k₀ headAddr a (MarkedPtr.unmarked none)) }
         nextFresh := u14.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h14_fa]) (by simp [h14_fa]),
      scotStep_of_findAfterLoop h14_fa]
    simp [finishDoFind_delete_some, h14_hp, ha_key8]
  have htr14 : (scotHarrisProgressSystem P K).lts.Tr u14 (.exec fast false) u15 :=
    e15 ▸ tr_exec_of_eq (by simp [h14_fa]) (by rw [hst14])
  have h15_sl : u15.base.threads slow = .findStart (.search k₀) := by
    rw [e15, hst14]; simp [Function.update_of_ne hne, h14_sl]
  have h15_fa : u15.base.threads fast =
      .deleteMark k₀ headAddr a (MarkedPtr.unmarked none) := by
    rw [e15, hst14]; simp [Function.update_self]
  have h15_hp : u15.base.heap = u8.base.heap := by rw [e15, hst14]; exact h14_hp
  have h15_nf : u15.nextFresh = a + 1 := by rw [e15, hst14]; exact h14_nf
  -- Step 15: fast deleteMark succeeds (`a.next := mkMarked none`)
  have e16 : cycleIter k₀ slow fast s 16 = (scotProgStep u15 fast).1 := by
    rw [cycleIter_succ, hu15]; rfl
  generalize hu16 : cycleIter k₀ slow fast s 16 = u16 at e16 ⊢
  have hst15 : scotProgStep u15 fast =
      ({ base := { u15.base with
          heap := Function.update u8.base.heap a
            ((u8.base.heap a).setNext (MarkedPtr.mkMarked none))
          threads := Function.update u15.base.threads fast (.deleteUnlink headAddr a none) }
         nextFresh := u15.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h15_fa]) (by simp [h15_fa]),
      scotStep_of_deleteMark h15_fa]
    simp [h15_hp, ha_nx8]
  have htr15 : (scotHarrisProgressSystem P K).lts.Tr u15 (.exec fast false) u16 :=
    e16 ▸ tr_exec_of_eq (by simp [h15_fa]) (by rw [hst15])
  have h16_sl : u16.base.threads slow = .findStart (.search k₀) := by
    rw [e16, hst15]; simp [Function.update_of_ne hne, h15_sl]
  have h16_fa : u16.base.threads fast = .deleteUnlink headAddr a none := by
    rw [e16, hst15]; simp [Function.update_self]
  have h16_hd : (u16.base.heap headAddr).status = .live ⟨none, MarkedPtr.unmarked (some a)⟩ := by
    rw [e16, hst15]; simp [Function.update_of_ne h0a, h8_hd]
  have h16_a : (u16.base.heap a).status = .live ⟨some k₀, MarkedPtr.mkMarked none⟩ := by
    rw [e16, hst15]; dsimp only
    rw [Function.update_self, HeapSlot.setNext_status_of_live h8_a]
  have h16_un : ∀ b ≥ a + 1, (u16.base.heap b).status = .unallocated := fun b hb => by
    have hba : b ≠ a := by omega
    rw [e16, hst15]; simp [Function.update_of_ne hba, h8_un b hb]
  have h16_nf : u16.nextFresh = a + 1 := by rw [e16, hst15]; exact h15_nf
  refine ⟨fun r hr1 hr2 => ?_, h16_sl, h16_fa, h16_hd, h16_a, h16_nf, h16_un⟩
  match r with
  | 8 => simpa [hu8, hu9, cycleAdvance] using htr8
  | 9 => simpa [hu9, hu10, cycleAdvance] using htr9
  | 10 => simpa [hu10, hu11, cycleAdvance] using htr10
  | 11 => simpa [hu11, hu12, cycleAdvance] using htr11
  | 12 => simpa [hu12, hu13, cycleAdvance] using htr12
  | 13 => simpa [hu13, hu14, cycleAdvance] using htr13
  | 14 => simpa [hu14, hu15, cycleAdvance] using htr14
  | 15 => simpa [hu15, hu16, cycleAdvance] using htr15
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 16 => omega

private theorem cycle_step_16_to_20 {P K : Type u} [DecidableEq P] [LinearOrder K]
    {k₀ : K} {slow fast : P} (hne : slow ≠ fast) {s : ScotProgState P K} {a : ℕ}
    (h16_sl : (cycleIter k₀ slow fast s 16).base.threads slow = .findStart (.search k₀))
    (h16_fa : (cycleIter k₀ slow fast s 16).base.threads fast = .deleteUnlink headAddr a none)
    (h16_hd : ((cycleIter k₀ slow fast s 16).base.heap headAddr).status =
      .live ⟨none, MarkedPtr.unmarked (some a)⟩)
    (h16_a : ((cycleIter k₀ slow fast s 16).base.heap a).status =
      .live ⟨some k₀, MarkedPtr.mkMarked none⟩)
    (h16_nf : (cycleIter k₀ slow fast s 16).nextFresh = a + 1)
    (h16_un : ∀ b ≥ a + 1, ((cycleIter k₀ slow fast s 16).base.heap b).status = .unallocated) :
    let u := cycleIter k₀ slow fast s
    (∀ r, 16 ≤ r → r < 20 →
      (scotHarrisProgressSystem P K).lts.Tr (u r) (cycleAdvance k₀ slow fast r (u r)).2
        (u (r + 1))) ∧
    (u 20).base.threads slow = .findProtectVal (.search k₀) headAddr a a (MarkedPtr.mkMarked none) ∧
    (u 20).base.threads fast = .deleteUnlink headAddr a none ∧
    ((u 20).base.heap headAddr).status = .live ⟨none, MarkedPtr.unmarked (some a)⟩ ∧
    ((u 20).base.heap a).status = .live ⟨some k₀, MarkedPtr.mkMarked none⟩ ∧
    (u 20).nextFresh = a + 1 ∧
    (∀ b ≥ a + 1, ((u 20).base.heap b).status = .unallocated) := by
  dsimp only
  have hfs : fast ≠ slow := hne.symm
  generalize hu16 : cycleIter k₀ slow fast s 16 = u16 at h16_sl h16_fa h16_hd h16_a h16_nf h16_un ⊢
  have hhd_nx16 : (u16.base.heap headAddr).nextOrNull = MarkedPtr.unmarked (some a) :=
    HeapSlot.nextOrNull_of_live h16_hd
  have ha_nx16 : (u16.base.heap a).nextOrNull = MarkedPtr.mkMarked none :=
    HeapSlot.nextOrNull_of_live h16_a
  -- Step 16: slow findStart → findAtHead
  have e17 : cycleIter k₀ slow fast s 17 = (scotProgStep u16 slow).1 := by
    rw [cycleIter_succ, hu16]; rfl
  generalize hu17 : cycleIter k₀ slow fast s 17 = u17 at e17 ⊢
  have hst16 : scotProgStep u16 slow =
      ({ base := { u16.base with
          hp := setHp (clearHp u16.base.hp slow) slow hp1 (some headAddr)
          threads := Function.update u16.base.threads slow (.findAtHead (.search k₀)) }
         nextFresh := u16.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h16_sl]) (by simp [h16_sl]),
      scotStep_of_findStart h16_sl]
  have htr16 : (scotHarrisProgressSystem P K).lts.Tr u16 (.exec slow false) u17 :=
    e17 ▸ tr_exec_of_eq (by simp [h16_sl]) (by rw [hst16])
  have h17_sl : u17.base.threads slow = .findAtHead (.search k₀) := by
    rw [e17, hst16]; simp [Function.update_self]
  have h17_fa : u17.base.threads fast = .deleteUnlink headAddr a none := by
    rw [e17, hst16]; simp [Function.update_of_ne hfs, h16_fa]
  have h17_hp : u17.base.heap = u16.base.heap := by rw [e17, hst16]
  have h17_nf : u17.nextFresh = a + 1 := by rw [e17, hst16]; exact h16_nf
  -- Step 17: slow findAtHead → findAtHeadVal
  have e18 : cycleIter k₀ slow fast s 18 = (scotProgStep u17 slow).1 := by
    rw [cycleIter_succ, hu17]; rfl
  generalize hu18 : cycleIter k₀ slow fast s 18 = u18 at e18 ⊢
  have hst17 : scotProgStep u17 slow =
      ({ base := { u17.base with
          hp := setHp u17.base.hp slow hp0 (some a)
          threads := Function.update u17.base.threads slow
            (.findAtHeadVal (.search k₀) (MarkedPtr.unmarked (some a))) }
         nextFresh := u17.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h17_sl]) (by simp [h17_sl]),
      scotStep_of_findAtHead h17_sl, h17_hp, hhd_nx16]
    simp [h17_hp]
  have htr17 : (scotHarrisProgressSystem P K).lts.Tr u17 (.exec slow false) u18 :=
    e18 ▸ tr_exec_of_eq (by simp [h17_sl]) (by rw [hst17])
  have h18_sl : u18.base.threads slow =
      .findAtHeadVal (.search k₀) (MarkedPtr.unmarked (some a)) := by
    rw [e18, hst17]; simp [Function.update_self]
  have h18_fa : u18.base.threads fast = .deleteUnlink headAddr a none := by
    rw [e18, hst17]; simp [Function.update_of_ne hfs, h17_fa]
  have h18_hp : u18.base.heap = u16.base.heap := by rw [e18, hst17]; exact h17_hp
  have h18_nf : u18.nextFresh = a + 1 := by rw [e18, hst17]; exact h17_nf
  -- Step 18: slow findAtHeadVal → findProtectRead
  have e19 : cycleIter k₀ slow fast s 19 = (scotProgStep u18 slow).1 := by
    rw [cycleIter_succ, hu18]; rfl
  generalize hu19 : cycleIter k₀ slow fast s 19 = u19 at e19 ⊢
  have hst18 : scotProgStep u18 slow =
      ({ base := { u18.base with
          hp := dupHp (dupHp (dupHp u18.base.hp slow hp1 hp2) slow hp0 hp3) slow hp0 hp1
          threads := Function.update u18.base.threads slow
            (.findProtectRead (.search k₀) headAddr a a) }
         nextFresh := u18.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h18_sl]) (by simp [h18_sl]),
      scotStep_of_findAtHeadVal h18_sl]
    simp [h18_hp, hhd_nx16]
  have htr18 : (scotHarrisProgressSystem P K).lts.Tr u18 (.exec slow false) u19 :=
    e19 ▸ tr_exec_of_eq (by simp [h18_sl]) (by rw [hst18])
  have h19_sl : u19.base.threads slow = .findProtectRead (.search k₀) headAddr a a := by
    rw [e19, hst18]; simp [Function.update_self]
  have h19_fa : u19.base.threads fast = .deleteUnlink headAddr a none := by
    rw [e19, hst18]; simp [Function.update_of_ne hfs, h18_fa]
  have h19_hp : u19.base.heap = u16.base.heap := by rw [e19, hst18]; exact h18_hp
  have h19_nf : u19.nextFresh = a + 1 := by rw [e19, hst18]; exact h18_nf
  -- Step 19: slow findProtectRead → findProtectVal
  have e20 : cycleIter k₀ slow fast s 20 = (scotProgStep u19 slow).1 := by
    rw [cycleIter_succ, hu19]; rfl
  generalize hu20 : cycleIter k₀ slow fast s 20 = u20 at e20 ⊢
  have hst19 : scotProgStep u19 slow =
      ({ base := { u19.base with
          hp := setHp u19.base.hp slow hp0 none
          threads := Function.update u19.base.threads slow
            (.findProtectVal (.search k₀) headAddr a a (MarkedPtr.mkMarked none)) }
         nextFresh := u19.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h19_sl]) (by simp [h19_sl]),
      scotStep_of_findProtectRead h19_sl, h19_hp, ha_nx16]
    simp [h19_hp]
  have htr19 : (scotHarrisProgressSystem P K).lts.Tr u19 (.exec slow false) u20 :=
    e20 ▸ tr_exec_of_eq (by simp [h19_sl]) (by rw [hst19])
  have h20_sl : u20.base.threads slow =
      .findProtectVal (.search k₀) headAddr a a (MarkedPtr.mkMarked none) := by
    rw [e20, hst19]; simp [Function.update_self]
  have h20_fa : u20.base.threads fast = .deleteUnlink headAddr a none := by
    rw [e20, hst19]; simp [Function.update_of_ne hfs, h19_fa]
  have h20_hp : u20.base.heap = u16.base.heap := by rw [e20, hst19]; exact h19_hp
  have h20_nf : u20.nextFresh = a + 1 := by rw [e20, hst19]; exact h19_nf
  refine ⟨fun r hr1 hr2 => ?_, h20_sl, h20_fa, h20_hp ▸ h16_hd, h20_hp ▸ h16_a, h20_nf,
    fun b hb => h20_hp ▸ h16_un b hb⟩
  have hr : r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 := by omega
  rcases hr with rfl | rfl | rfl | rfl
  · simpa [hu16, hu17, cycleAdvance] using htr16
  · simpa [hu17, hu18, cycleAdvance] using htr17
  · simpa [hu18, hu19, cycleAdvance] using htr18
  · simpa [hu19, hu20, cycleAdvance] using htr19

private theorem cycle_step_20_to_24 {P K : Type u} [DecidableEq P] [LinearOrder K]
    {k₀ : K} {slow fast : P} (hne : slow ≠ fast) {s : ScotProgState P K} {a : ℕ}
    (ha0 : a ≠ headAddr)
    (h20_sl : (cycleIter k₀ slow fast s 20).base.threads slow =
      .findProtectVal (.search k₀) headAddr a a (MarkedPtr.mkMarked none))
    (h20_fa : (cycleIter k₀ slow fast s 20).base.threads fast = .deleteUnlink headAddr a none)
    (h20_hd : ((cycleIter k₀ slow fast s 20).base.heap headAddr).status =
      .live ⟨none, MarkedPtr.unmarked (some a)⟩)
    (h20_a : ((cycleIter k₀ slow fast s 20).base.heap a).status =
      .live ⟨some k₀, MarkedPtr.mkMarked none⟩)
    (h20_nf : (cycleIter k₀ slow fast s 20).nextFresh = a + 1)
    (h20_un : ∀ b ≥ a + 1, ((cycleIter k₀ slow fast s 20).base.heap b).status = .unallocated) :
    let u := cycleIter k₀ slow fast s
    (∀ r, 20 ≤ r → r < 24 →
      (scotHarrisProgressSystem P K).lts.Tr (u r) (cycleAdvance k₀ slow fast r (u r)).2
        (u (r + 1))) ∧
    CycleStart k₀ slow fast (u 24) := by
  dsimp only
  have h0a : headAddr ≠ a := ha0.symm
  have hfs : fast ≠ slow := hne.symm
  generalize hu20 : cycleIter k₀ slow fast s 20 = u20 at h20_sl h20_fa h20_hd h20_a h20_nf h20_un ⊢
  have hhd_nx20 : (u20.base.heap headAddr).nextOrNull = MarkedPtr.unmarked (some a) :=
    HeapSlot.nextOrNull_of_live h20_hd
  have ha_nx20 : (u20.base.heap a).nextOrNull = MarkedPtr.mkMarked none :=
    HeapSlot.nextOrNull_of_live h20_a
  -- Step 20: slow findProtectVal → findScotCheck
  have e21 : cycleIter k₀ slow fast s 21 = (scotProgStep u20 slow).1 := by
    rw [cycleIter_succ, hu20]; rfl
  generalize hu21 : cycleIter k₀ slow fast s 21 = u21 at e21 ⊢
  have hst20 : scotProgStep u20 slow =
      ({ base := { u20.base with
          threads := Function.update u20.base.threads slow
            (.findScotCheck (.search k₀) headAddr a a (MarkedPtr.mkMarked none)) }
         nextFresh := u20.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h20_sl]) (by simp [h20_sl]),
      scotStep_of_findProtectVal h20_sl]
    simp [ha_nx20]
  have htr20 : (scotHarrisProgressSystem P K).lts.Tr u20 (.exec slow false) u21 :=
    e21 ▸ tr_exec_of_eq (by simp [h20_sl]) (by rw [hst20])
  have h21_sl : u21.base.threads slow =
      .findScotCheck (.search k₀) headAddr a a (MarkedPtr.mkMarked none) := by
    rw [e21, hst20]; simp [Function.update_self]
  have h21_fa : u21.base.threads fast = .deleteUnlink headAddr a none := by
    rw [e21, hst20]; simp [Function.update_of_ne hfs, h20_fa]
  have h21_hp : u21.base.heap = u20.base.heap := by rw [e21, hst20]
  have h21_nf : u21.nextFresh = a + 1 := by rw [e21, hst20]; exact h20_nf
  -- Step 21: fast physically unlinks `a` (`Head.next := unmarked none`) → returning true
  have e22 : cycleIter k₀ slow fast s 22 = (scotProgStep u21 fast).1 := by
    rw [cycleIter_succ, hu21]; rfl
  generalize hu22 : cycleIter k₀ slow fast s 22 = u22 at e22 ⊢
  let hp22 := Function.update u20.base.heap headAddr
    ((u20.base.heap headAddr).setNext (MarkedPtr.unmarked none))
  have hst21 : scotProgStep u21 fast =
      ({ base := { u21.base with
          heap := Function.update hp22 a (hp22 a).retire
          hp := clearHp u21.base.hp fast
          threads := Function.update u21.base.threads fast (.returning true) }
         nextFresh := u21.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h21_fa]) (by simp [h21_fa]),
      scotStep_of_deleteUnlink h21_fa]
    simp [hp22, h21_hp, hhd_nx20]
  have htr21 : (scotHarrisProgressSystem P K).lts.Tr u21 (.exec fast false) u22 :=
    e22 ▸ tr_exec_of_eq (by simp [h21_fa]) (by rw [hst21])
  have h22_sl : u22.base.threads slow =
      .findScotCheck (.search k₀) headAddr a a (MarkedPtr.mkMarked none) := by
    rw [e22, hst21]; simp [Function.update_of_ne hne, h21_sl]
  have h22_fa : u22.base.threads fast = .returning true := by
    rw [e22, hst21]; simp [Function.update_self]
  have h22_hd : (u22.base.heap headAddr).status = .live ⟨none, MarkedPtr.unmarked none⟩ := by
    rw [e22, hst21]; dsimp only [hp22]
    rw [Function.update_of_ne h0a, Function.update_self,
      HeapSlot.setNext_status_of_live h20_hd]
  have h22_un : ∀ b ≥ a + 1, (u22.base.heap b).status = .unallocated := fun b hb => by
    have hba : b ≠ a := by omega
    have hb0 : b ≠ headAddr := by rw [headAddr_eq_zero]; omega
    rw [e22, hst21]; simp [hp22, Function.update_of_ne hba, Function.update_of_ne hb0, h20_un b hb]
  have h22_nf : u22.nextFresh = a + 1 := by rw [e22, hst21]; exact h21_nf
  -- Step 22: fast completes Delete k₀ (returning true → idle)
  have e23 : cycleIter k₀ slow fast s 23 = (scotProgStep u22 fast).1 := by
    rw [cycleIter_succ, hu22]; rfl
  generalize hu23 : cycleIter k₀ slow fast s 23 = u23 at e23 ⊢
  have hst22 := scotProgStep_of_other (s := u22) (p := fast) (by simp [h22_fa]) (by simp [h22_fa])
  rw [scotStep_of_returning h22_fa] at hst22; dsimp only at hst22
  have htr22 : (scotHarrisProgressSystem P K).lts.Tr u22 (.exec fast true) u23 :=
    e23 ▸ tr_exec_of_eq (by simp [h22_fa]) (by rw [hst22])
  have h23_sl : u23.base.threads slow =
      .findScotCheck (.search k₀) headAddr a a (MarkedPtr.mkMarked none) := by
    rw [e23, hst22]; simp [Function.update_of_ne hne, h22_sl]
  have h23_fa : u23.base.threads fast = .idle := by
    rw [e23, hst22]; simp [Function.update_self]
  have h23_hp : u23.base.heap = u22.base.heap := by rw [e23, hst22]
  have h23_nf : u23.nextFresh = a + 1 := by rw [e23, hst22]; exact h22_nf
  -- Step 23: slow fails SCOT check (`*prev != prev_next`) → findStart!
  have hhd_nx22 : (u22.base.heap headAddr).nextOrNull = MarkedPtr.unmarked none :=
    HeapSlot.nextOrNull_of_live h22_hd
  have hscot_fail : (u23.base.heap headAddr).nextOrNull ≠ MarkedPtr.unmarked (some a) := by
    rw [h23_hp, hhd_nx22]; simp
  have e24 : cycleIter k₀ slow fast s 24 = (scotProgStep u23 slow).1 := by
    rw [cycleIter_succ, hu23]; rfl
  generalize hu24 : cycleIter k₀ slow fast s 24 = u24 at e24 ⊢
  have hst23 : scotProgStep u23 slow =
      ({ base := { u23.base with
          threads := Function.update u23.base.threads slow (.findStart (.search k₀)) }
         nextFresh := u23.nextFresh }, false) := by
    rw [scotProgStep_of_other (by simp [h23_sl]) (by simp [h23_sl]),
      scotStep_of_findScotCheck h23_sl]
    simp [hscot_fail]
  have htr23 : (scotHarrisProgressSystem P K).lts.Tr u23 (.exec slow false) u24 :=
    e24 ▸ tr_exec_of_eq (by simp [h23_sl]) (by rw [hst23])
  have h24_sl : u24.base.threads slow = .findStart (.search k₀) := by
    rw [e24, hst23]; simp [Function.update_self]
  have h24_fa : u24.base.threads fast = .idle := by
    rw [e24, hst23]; simp [Function.update_of_ne hfs, h23_fa]
  have h24_hd : (u24.base.heap headAddr).status = .live ⟨none, MarkedPtr.unmarked none⟩ := by
    rw [e24, hst23]; dsimp only; rw [h23_hp]; exact h22_hd
  have h24_un : ∀ b ≥ a + 1, (u24.base.heap b).status = .unallocated := fun b hb => by
    rw [e24, hst23]; dsimp only; rw [h23_hp]; exact h22_un b hb
  have h24_nf : u24.nextFresh = a + 1 := by rw [e24, hst23]; exact h23_nf
  refine ⟨fun r hr1 hr2 => ?_, h24_sl, h24_fa, h24_hd, by omega, by rw [h24_nf]; exact h24_un⟩
  have hr : r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 := by omega
  rcases hr with rfl | rfl | rfl | rfl
  · simpa [hu20, hu21, cycleAdvance] using htr20
  · simpa [hu21, hu22, cycleAdvance] using htr21
  · simpa [hu22, hu23, cycleAdvance] using htr22
  · simpa [hu23, hu24, cycleAdvance] using htr23

private theorem cycle_valid_and_preserves {P K : Type u} [DecidableEq P] [LinearOrder K]
    {k₀ : K} {slow fast : P} (hne : slow ≠ fast) {s : ScotProgState P K}
    (hs : CycleStart k₀ slow fast s) :
    (∀ r < 24,
      (scotHarrisProgressSystem P K).lts.Tr
        (cycleIter k₀ slow fast s r)
        (cycleAdvance k₀ slow fast r (cycleIter k₀ slow fast s r)).2
        (cycleIter k₀ slow fast s (r + 1))) ∧
    CycleStart k₀ slow fast (cycleIter k₀ slow fast s 24) := by
  have ha0 : s.nextFresh ≠ headAddr := by
    dsimp only [CycleStart] at hs
    have h1 : 1 ≤ s.nextFresh := hs.2.2.2.1
    rw [headAddr_eq_zero]; omega
  obtain ⟨htrA, h8_sl, h8_fa, h8_hd, h8_a, h8_nf, h8_un⟩ := cycle_step_0_to_8 hne hs
  obtain ⟨htrB, h16_sl, h16_fa, h16_hd, h16_a, h16_nf, h16_un⟩ :=
    cycle_step_8_to_16 hne ha0 h8_sl h8_fa h8_hd h8_a h8_nf h8_un
  obtain ⟨htrC, h20_sl, h20_fa, h20_hd, h20_a, h20_nf, h20_un⟩ :=
    cycle_step_16_to_20 hne h16_sl h16_fa h16_hd h16_a h16_nf h16_un
  obtain ⟨htrD, h24_cs⟩ :=
    cycle_step_20_to_24 hne ha0 h20_sl h20_fa h20_hd h20_a h20_nf h20_un
  refine ⟨fun r hr => ?_, h24_cs⟩
  by_cases h1 : r < 8
  · exact htrA r h1
  · by_cases h2 : r < 16
    · exact htrB r (by omega) h2
    · by_cases h3 : r < 20
      · exact htrC r (by omega) h3
      · exact htrD r (by omega) hr

private def cycleBase {P K : Type u} [DecidableEq P] [LinearOrder K]
    (k₀ : K) (slow fast : P) (s₀ : ScotProgState P K) : ℕ → ScotProgState P K
  | 0 => s₀
  | m + 1 => cycleIter k₀ slow fast (cycleBase k₀ slow fast s₀ m) 24

end NonWaitFreeProof

/-- **Non-wait-freedom of SCOT Harris' Linked List** (`arXiv:2504.06254`, §5.3, `main.tex:453-458`):
over any `[Nontrivial P]` and `[Nonempty K]`, `scotHarrisProgressSystem P K` is **not wait-free**
because concurrent insertions and deletions by a fast thread force a slow `Search` thread to enter
the logically deleted node and repeatedly fail SCOT's `*prev != prev_next` check (`findScotCheck`),
restarting (`goto againscot`) infinitely often without ever completing. -/
theorem scotHarrisProgressSystem_not_isWaitFree (P K : Type u)
    [DecidableEq P] [Nontrivial P] [LinearOrder K] [Nonempty K] :
    ¬ (scotHarrisProgressSystem P K).IsWaitFree := by
  obtain ⟨slow, fast, hne⟩ := exists_pair_ne P
  obtain ⟨k₀⟩ := ‹Nonempty K›
  intro hwf
  let s₀ : ScotProgState P K :=
    { base :=
        { (scotInit P K) with
          threads := Function.update (scotInit P K).threads slow (.findStart (.search k₀))
          history := [.inv slow () (.search k₀)] }
      nextFresh := 1 }
  have hreach₀ : (scotHarrisProgressSystem P K).Reachable s₀ :=
    (ProgressSystem.Reachable.init _).step (lbl := .invoke slow) ⟨.search k₀, ⟨rfl, rfl⟩, rfl⟩
  have hcs₀ : CycleStart k₀ slow fast s₀ :=
    ⟨by simp [s₀, Function.update_self],
     by simp [s₀, Function.update_of_ne hne.symm],
     by simp [s₀, MarkedPtr.null_eq_unmarked],
     Nat.le_refl 1,
     fun b hb => by
       dsimp only [s₀] at hb
       have hb0 : b ≠ headAddr := by rw [headAddr_eq_zero]; omega
       simp [s₀, hb0]⟩
  have hcs_all : ∀ m, CycleStart k₀ slow fast (cycleBase k₀ slow fast s₀ m) := by
    intro m
    induction m with
    | zero => exact hcs₀
    | succ m ih => exact (cycle_valid_and_preserves hne ih).2
  let stateAt (n : ℕ) : ScotProgState P K :=
    cycleIter k₀ slow fast (cycleBase k₀ slow fast s₀ (n / 24)) (n % 24)
  let labelAt (n : ℕ) : StepLabel P :=
    (cycleAdvance k₀ slow fast (n % 24) (stateAt n)).2
  have hvalid : ∀ n, (scotHarrisProgressSystem P K).lts.Tr (stateAt n) (labelAt n)
      (stateAt (n + 1)) := by
    intro n
    have hlt : n % 24 < 24 := Nat.mod_lt n (by omega)
    have hstep := (cycle_valid_and_preserves hne (hcs_all (n / 24))).1 (n % 24) hlt
    by_cases hlast : n % 24 = 23
    · have hdiv : (n + 1) / 24 = n / 24 + 1 := by omega
      have hmod : (n + 1) % 24 = 0 := by omega
      have hnext : stateAt (n + 1) =
          cycleIter k₀ slow fast (cycleBase k₀ slow fast s₀ (n / 24)) (n % 24 + 1) := by
        simp only [stateAt, hdiv, hmod, hlast, cycleIter, cycleBase]
      simpa only [stateAt, labelAt, hnext] using hstep
    · have hdiv : (n + 1) / 24 = n / 24 := by omega
      have hmod : (n + 1) % 24 = n % 24 + 1 := by omega
      have hnext : stateAt (n + 1) =
          cycleIter k₀ slow fast (cycleBase k₀ slow fast s₀ (n / 24)) (n % 24 + 1) := by
        simp only [stateAt, hdiv, hmod]
      simpa only [stateAt, labelAt, hnext] using hstep
  let exec : (scotHarrisProgressSystem P K).InfiniteExec :=
    { states := stateAt
      labels := labelAt
      reachable_zero := hreach₀
      valid := hvalid }
  have hact₀ : (scotHarrisProgressSystem P K).Active (exec.states 0) slow := by
    rw [scotHarrisProgressSystem_active_iff]
    simp [cycleIter, cycleBase, s₀, Function.update_self]
  have hinf_slow : ∀ M ≥ 0, ∃ n ≥ M,
      (exec.labels n).isExec = true ∧ (exec.labels n).proc = slow := by
    intro M _
    refine ⟨24 * M + 16, by omega, ?_, ?_⟩
    · have hm : (24 * M + 16) % 24 = 16 := by omega
      simp [exec, labelAt, hm, cycleAdvance]
    · have hm : (24 * M + 16) % 24 = 16 := by omega
      simp [exec, labelAt, hm, cycleAdvance]
  obtain ⟨n, _, hdone⟩ := hwf exec slow 0 hact₀ hinf_slow
  have hne_done : labelAt n ≠ .exec slow true := by
    dsimp only [labelAt, cycleAdvance]
    split_ifs <;> simp [hne.symm]
  exact hne_done hdone

end Papers.arxiv_2504_06254
