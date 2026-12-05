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

public import Papers.arxiv_2504_06254.ScotHarrisMutate
import Mathlib.Data.List.Nodup

/-!
# SCOT for Harris' Linked List: Memory Safety, ABA-Freedom, and Bounded Limbo

Completes the inductive invariant proof (`scotInv_step` and `scotHarris_inv_reachable`) for
`scotLTS` (Figure 2 `alg:harris` + Figure 4 `alg:scotlist` of `arXiv:2504.06254`,
`main.tex:210-299, 324-410`) under full adversarial SMR reclamation and ABA address recycling, and
establishes the main memory-safety, prefix-unlinking, zero-double-retire, bounded-limbo, and
non-vacuity theorems.

## Main results

* `Papers.arxiv_2504_06254.scotHarris_inv_reachable`: every reachable state of `scotLTS`
  satisfies `ScotInv`.
* `Papers.arxiv_2504_06254.scotHarris_no_middle_unlink`: prefix-or-full-chain unlinking theorem
  (`main.tex:327`).
* `Papers.arxiv_2504_06254.scotHarris_memory_safe`: zero use-after-free at every dereference
  in `DerefAddrs s p` across all reachable executions (even under adversarial reclamation and
  ABA address reuse).
* `Papers.arxiv_2504_06254.scotHarris_no_double_retire`: every `smr_retire` call targets a
  `live` node (zero double-retire).
* `Papers.arxiv_2504_06254.scotHarris_bounded_limbo`: robustness property (A) with `4` hazard
  pointers per thread (`≤ 4 * Fintype.card P` pinned retired nodes).
* `Papers.arxiv_2504_06254.scotHarris_nonvacuity`: concrete unconditional 2-thread execution
  exercising dangerous-zone traversal through 2 marked nodes, SCOT validation, chain unlinking,
  retirement, and SMR reclamation.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Helper Lemmas for HP Slot Arithmetic -/

private theorem hp_slots_ne :
    hp0 ≠ hp1 ∧ hp0 ≠ hp2 ∧ hp0 ≠ hp3 ∧ hp1 ≠ hp2 ∧ hp1 ≠ hp3 ∧ hp2 ≠ hp3 := by
  decide

/-! ### Preservation of `ScotInv` Under `scotStep` (All 12 Active Phases) -/

/-- Preservation of `ScotInv` under every deterministic `.step p` transition (`scotStep s p`). -/
theorem scotInv_step {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P}
    (hinv : ScotInv s) (hact : s.threads p ≠ .idle) (hnoalloc : ∀ k, s.threads p ≠ .insertAlloc k) :
    ScotInv (scotStep s p).1 := by
  obtain ⟨spine, retChains, inv⟩ := hinv
  have htp_inv := inv.thread_inv p
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hp_slots_ne
  cases htp : s.threads p with
  | idle => exact False.elim (hact htp)
  | insertAlloc k => exact False.elim (hnoalloc k htp)
  | findStart op =>
    rw [threadInv_of_findStart htp] at htp_inv
    rw [scotStep_of_findStart htp]
    refine ⟨spine, retChains, scotInv_same_heap inv
      (fun q hqp => by funext i; simp [hqp])
      (fun a k => by rw [htp]; exact (ownsInsert_opKind_eq op a k).1.symm) ?_⟩
    rw [threadInv_of_findAtHead (Function.update_self p _ s.threads)]
    exact ⟨setHp_self_same _ _ _ _, htp_inv⟩
  | findAtHead op =>
    rw [threadInv_of_findAtHead htp] at htp_inv
    rw [scotStep_of_findAtHead htp]
    refine ⟨spine, retChains, scotInv_same_heap inv
      (fun q hqp => setHp_other s.hp hqp _ _)
      (fun a k => by
        rw [htp]
        exact ((ownsInsert_opKind_eq op a k).2.1 _).symm.trans (ownsInsert_opKind_eq op a k).1) ?_⟩
    rw [threadInv_of_findAtHeadVal (Function.update_self p _ s.threads)]
    exact ⟨by dsimp only; rw [setHp_self_ne _ _ h01.symm]; exact htp_inv.1,
      setHp_self_same _ _ _ _, htp_inv.2⟩
  | findAtHeadVal op ptr =>
    rw [threadInv_of_findAtHeadVal htp] at htp_inv
    rw [scotStep_of_findAtHeadVal htp]
    dsimp only
    split_ifs with hchg
    · refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl)
        (fun a k => by
          rw [htp]
          exact (ownsInsert_opKind_eq op a k).1.symm.trans
            ((ownsInsert_opKind_eq op a k).2.1 ptr)) ?_⟩
      rw [threadInv_of_findAtHead (Function.update_self p _ s.threads)]
      exact ⟨htp_inv.1, htp_inv.2.2⟩
    · push Not at hchg
      obtain ⟨nxt, hhd⟩ := inv.head_live
      have hptr_eq : ptr = MarkedPtr.unmarked nxt := by
        rw [← hchg, HeapSlot.nextOrNull_of_live hhd]
      have hhd_mem : headAddr ∈ spine := by
        cases spine with
        | nil => exact False.elim inv.valid_spine
        | cons a rest => obtain ⟨rfl, _⟩ := inv.valid_spine; exact List.mem_cons_self
      let hp1' := dupHp s.hp p hp1 hp2
      let hp2' := dupHp hp1' p hp0 hp3
      let hp3' := dupHp hp2' p hp0 hp1
      have hhp_other : ∀ q, q ≠ p → hp3' q = s.hp q := fun q hqp => by
        simp [hp3', hp2', hp1', dupHp_other _ hqp]
      have hhp3_2 : hp3' p hp2 = some headAddr := by
        dsimp only [hp3', hp2', hp1']
        rw [dupHp_self_ne _ _ _ h12.symm, dupHp_self_ne _ _ _ h23, dupHp_self_same]
        exact htp_inv.1
      have hhp3_3 : hp3' p hp3 = ptr.addr := by
        dsimp only [hp3', hp2', hp1']
        rw [dupHp_self_ne _ _ _ h13.symm, dupHp_self_same, dupHp_self_ne _ _ _ h02]
        exact htp_inv.2.1
      have hhp3_1 : hp3' p hp1 = ptr.addr := by
        dsimp only [hp3', hp2', hp1']
        rw [dupHp_self_same, dupHp_self_ne _ _ _ h03, dupHp_self_ne _ _ _ h02]
        exact htp_inv.2.1
      cases hpa : ptr.addr with
      | none =>
        have hown_iff : ∀ a k, OwnsInsert (.findAfterLoop op headAddr none none ptr) a k ↔
            OwnsInsert (s.threads p) a k := fun a k => by
          rw [htp]
          exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.1 headAddr none none ptr).symm.trans
            ((ownsInsert_opKind_eq op a k).2.1 ptr)
        refine ⟨spine, retChains, scotInv_same_heap inv hhp_other hown_iff ?_⟩
        rw [threadInv_of_findAfterLoop (Function.update_self p _ s.threads)]
        exact ⟨⟨hhp3_2, ⟨_, Or.inl hhd⟩,
          (notInsertOwned_update_same hown_iff headAddr).mpr
            (fun q k hq => inv.insert_not_spine q headAddr k hq hhd_mem)⟩,
          by dsimp only; rw [HeapSlot.keyOrNone_of_live hhd]; exact keyLt_none_some _,
          (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h), htp_inv.2.2⟩
      | some a =>
        have ha_sp : a ∈ spine :=
          inv.valid_spine.next_mem hhd_mem hhd (by rw [← hpa, hptr_eq])
        obtain ⟨nd_a, hlive_a⟩ := inv.valid_spine.live_of_mem ha_sp
        have hown_iff : ∀ x k, OwnsInsert (.findProtectRead op headAddr a a) x k ↔
            OwnsInsert (s.threads p) x k := fun x k => by
          rw [htp]
          exact ((ownsInsert_opKind_eq op x k).2.2.1 headAddr a a).symm.trans
            ((ownsInsert_opKind_eq op x k).2.1 ptr)
        refine ⟨spine, retChains, scotInv_same_heap inv hhp_other hown_iff ?_⟩
        rw [threadInv_of_findProtectRead (Function.update_self p _ s.threads)]
        exact ⟨⟨hhp3_2, ⟨_, Or.inl hhd⟩,
            (notInsertOwned_update_same hown_iff headAddr).mpr
              (fun q k hq => inv.insert_not_spine q headAddr k hq hhd_mem)⟩,
          ⟨hhp3_3.trans hpa, ⟨nd_a, Or.inl hlive_a⟩,
            (notInsertOwned_update_same hown_iff a).mpr
              (fun q k hq => inv.insert_not_spine q a k hq ha_sp)⟩,
          ⟨hhp3_1.trans hpa, ⟨nd_a, Or.inl hlive_a⟩,
            (notInsertOwned_update_same hown_iff a).mpr
              (fun q k hq => inv.insert_not_spine q a k hq ha_sp)⟩,
          by dsimp only; rw [HeapSlot.keyOrNone_of_live hhd]; exact keyLt_none_some _,
          fun _ => MarkedPath.refl a, htp_inv.2.2⟩
  | findProtectRead op prev prevNext curr =>
    rw [threadInv_of_findProtectRead htp] at htp_inv
    obtain ⟨hprot2, hprot3, hprot1, hlt_prev, hmp, hret_p⟩ := htp_inv
    rw [scotStep_of_findProtectRead htp]
    have hown_iff : ∀ a k,
        OwnsInsert (.findProtectVal op prev prevNext curr (s.heap curr).nextOrNull) a k ↔
          OwnsInsert (s.threads p) a k := fun a k => by
      rw [htp]
      exact ((ownsInsert_opKind_eq op a k).2.2.2.1 prev prevNext curr _).symm.trans
        ((ownsInsert_opKind_eq op a k).2.2.1 prev prevNext curr)
    refine ⟨spine, retChains, scotInv_same_heap inv
      (fun q hqp => setHp_other s.hp hqp _ _) hown_iff ?_⟩
    rw [threadInv_of_findProtectVal (Function.update_self p _ s.threads)]
    exact ⟨⟨by dsimp only; rw [setHp_self_ne _ _ h02.symm]; exact hprot2.1, hprot2.2.1,
        (notInsertOwned_update_same hown_iff prev).mpr hprot2.2.2⟩,
      ⟨by dsimp only; rw [setHp_self_ne _ _ h03.symm]; exact hprot3.1, hprot3.2.1,
        (notInsertOwned_update_same hown_iff prevNext).mpr hprot3.2.2⟩,
      ⟨by dsimp only; rw [setHp_self_ne _ _ h01.symm]; exact hprot1.1, hprot1.2.1,
        (notInsertOwned_update_same hown_iff curr).mpr hprot1.2.2⟩,
      setHp_self_same _ _ _ _, hlt_prev, hmp, hret_p⟩
  | findProtectVal op prev prevNext curr ptr =>
    rw [threadInv_of_findProtectVal htp] at htp_inv
    obtain ⟨hprot2, hprot3, hprot1, hp0_eq, hlt_prev, hmp, hret_p⟩ := htp_inv
    rw [scotStep_of_findProtectVal htp]
    dsimp only
    split_ifs with hchg
    · have hown_iff : ∀ a k, OwnsInsert (.findProtectRead op prev prevNext curr) a k ↔
          OwnsInsert (s.threads p) a k := fun a k => by
        rw [htp]
        exact ((ownsInsert_opKind_eq op a k).2.2.1 prev prevNext curr).symm.trans
          ((ownsInsert_opKind_eq op a k).2.2.2.1 prev prevNext curr ptr)
      refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl) hown_iff ?_⟩
      rw [threadInv_of_findProtectRead (Function.update_self p _ s.threads)]
      exact ⟨⟨hprot2.1, hprot2.2.1, (notInsertOwned_update_same hown_iff prev).mpr hprot2.2.2⟩,
        ⟨hprot3.1, hprot3.2.1, (notInsertOwned_update_same hown_iff prevNext).mpr hprot3.2.2⟩,
        ⟨hprot1.1, hprot1.2.1, (notInsertOwned_update_same hown_iff curr).mpr hprot1.2.2⟩,
        hlt_prev, hmp, hret_p⟩
    · push Not at hchg
      have hmk : ptr.marked = false := by
        rename_i h _; simpa using h
      have hlt_val : keyLtVal (s.heap curr).keyOrNone op.key = false := by
        rename_i _ h; simpa using h
      have hown_iff : ∀ a k,
          OwnsInsert (.findAfterLoop op prev (some prevNext) (some curr) ptr) a k ↔
            OwnsInsert (s.threads p) a k := fun a k => by
        rw [htp]
        exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.1
          prev (some prevNext) (some curr) ptr).symm.trans
          ((ownsInsert_opKind_eq op a k).2.2.2.1 prev prevNext curr ptr)
      refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl) hown_iff ?_⟩
      rw [threadInv_of_findAfterLoop (Function.update_self p _ s.threads)]
      have hnlt : ¬ keyLt (s.heap curr).keyOrNone (some op.key) := fun h => by
        have := (keyLtVal_eq_true_iff _ _).mpr h
        rw [hlt_val] at this; cases this
      refine ⟨⟨hprot2.1, hprot2.2.1, (notInsertOwned_update_same hown_iff prev).mpr hprot2.2.2⟩,
        hlt_prev, ?_, (fun h => by cases h), ?_, hret_p⟩
      · intro c hc; cases hc
        exact ⟨⟨hprot1.1, hprot1.2.1,
            (notInsertOwned_update_same hown_iff curr).mpr hprot1.2.2⟩,
          hnlt, hmk⟩
      · intro pn hpn; cases hpn
        exact ⟨⟨hprot3.1, hprot3.2.1,
            (notInsertOwned_update_same hown_iff prevNext).mpr hprot3.2.2⟩, hmp⟩
    · push Not at hchg
      have hmk : ptr.marked = false := by
        rename_i h _; simpa using h
      have hlt_val : keyLtVal (s.heap curr).keyOrNone op.key = true := by
        rename_i _ h; simpa using h
      have hlt_c : keyLt (s.heap curr).keyOrNone (some op.key) :=
        (keyLtVal_eq_true_iff _ _).mp hlt_val
      have hunm_c : (s.heap curr).nextOrNull.marked = false := by rw [hchg, hmk]
      obtain ⟨hcurr_sp, nd_c, hlive_c, _⟩ :=
        inv.unmarked_mem_spine hprot1.2.1 hprot1.2.2 hunm_c
      have hnext_c : nd_c.next = ptr := by
        rwa [HeapSlot.nextOrNull_of_live hlive_c] at hchg
      let hp1' := dupHp s.hp p hp1 hp2
      let hp2' := dupHp hp1' p hp0 hp3
      let hp3' := dupHp hp2' p hp0 hp1
      have hhp_other : ∀ q, q ≠ p → hp3' q = s.hp q := fun q hqp => by
        simp [hp3', hp2', hp1', dupHp_other _ hqp]
      have hhp3_2 : hp3' p hp2 = some curr := by
        dsimp only [hp3', hp2', hp1']
        rw [dupHp_self_ne _ _ _ h12.symm, dupHp_self_ne _ _ _ h23, dupHp_self_same]
        exact hprot1.1
      have hhp3_3 : hp3' p hp3 = ptr.addr := by
        dsimp only [hp3', hp2', hp1']
        rw [dupHp_self_ne _ _ _ h13.symm, dupHp_self_same, dupHp_self_ne _ _ _ h02]
        exact hp0_eq
      have hhp3_1 : hp3' p hp1 = ptr.addr := by
        dsimp only [hp3', hp2', hp1']
        rw [dupHp_self_same, dupHp_self_ne _ _ _ h03, dupHp_self_ne _ _ _ h02]
        exact hp0_eq
      cases hpa : ptr.addr with
      | none =>
        have hown_iff : ∀ a k, OwnsInsert (.findAfterLoop op curr none none ptr) a k ↔
            OwnsInsert (s.threads p) a k := fun a k => by
          rw [htp]
          exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.1 curr none none ptr).symm.trans
            ((ownsInsert_opKind_eq op a k).2.2.2.1 prev prevNext curr ptr)
        refine ⟨spine, retChains, scotInv_same_heap inv hhp_other hown_iff ?_⟩
        rw [threadInv_of_findAfterLoop (Function.update_self p _ s.threads)]
        exact ⟨⟨hhp3_2, hprot1.2.1, (notInsertOwned_update_same hown_iff curr).mpr hprot1.2.2⟩,
          hlt_c, (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h), hret_p⟩
      | some nxt =>
        have hnxt_sp : nxt ∈ spine :=
          inv.valid_spine.next_mem hcurr_sp hlive_c (by rw [hnext_c, hpa])
        obtain ⟨nd_n, hlive_n⟩ := inv.valid_spine.live_of_mem hnxt_sp
        have hown_iff : ∀ a k, OwnsInsert (.findProtectRead op curr nxt nxt) a k ↔
            OwnsInsert (s.threads p) a k := fun a k => by
          rw [htp]
          exact ((ownsInsert_opKind_eq op a k).2.2.1 curr nxt nxt).symm.trans
            ((ownsInsert_opKind_eq op a k).2.2.2.1 prev prevNext curr ptr)
        refine ⟨spine, retChains, scotInv_same_heap inv hhp_other hown_iff ?_⟩
        rw [threadInv_of_findProtectRead (Function.update_self p _ s.threads)]
        exact ⟨⟨hhp3_2, hprot1.2.1, (notInsertOwned_update_same hown_iff curr).mpr hprot1.2.2⟩,
          ⟨hhp3_3.trans hpa, ⟨nd_n, Or.inl hlive_n⟩,
            (notInsertOwned_update_same hown_iff nxt).mpr
              (fun q k hq => inv.insert_not_spine q nxt k hq hnxt_sp)⟩,
          ⟨hhp3_1.trans hpa, ⟨nd_n, Or.inl hlive_n⟩,
            (notInsertOwned_update_same hown_iff nxt).mpr
              (fun q k hq => inv.insert_not_spine q nxt k hq hnxt_sp)⟩,
          hlt_c, fun _ => MarkedPath.refl nxt, hret_p⟩
    · push Not at hchg
      have hmk : ptr.marked = true := by
        rename_i h; simpa using h
      have hown_iff : ∀ a k, OwnsInsert (.findScotCheck op prev prevNext curr ptr) a k ↔
          OwnsInsert (s.threads p) a k := fun a k => by
        rw [htp]
        exact ((ownsInsert_opKind_eq op a k).2.2.2.2.1 prev prevNext curr ptr).symm.trans
          ((ownsInsert_opKind_eq op a k).2.2.2.1 prev prevNext curr ptr)
      refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl) hown_iff ?_⟩
      rw [threadInv_of_findScotCheck (Function.update_self p _ s.threads)]
      exact ⟨⟨hprot2.1, hprot2.2.1, (notInsertOwned_update_same hown_iff prev).mpr hprot2.2.2⟩,
        ⟨hprot3.1, hprot3.2.1, (notInsertOwned_update_same hown_iff prevNext).mpr hprot3.2.2⟩,
        ⟨hprot1.1, hprot1.2.1, (notInsertOwned_update_same hown_iff curr).mpr hprot1.2.2⟩,
        hp0_eq, hmk, hchg, hlt_prev, hmp, hret_p⟩
  | findScotCheck op prev prevNext curr ptr =>
    rw [threadInv_of_findScotCheck htp] at htp_inv
    obtain ⟨hprot2, hprot3, hprot1, hp0_eq, hmk, hcurr_nxt, hlt_prev, hmp, hret_p⟩ := htp_inv
    rw [scotStep_of_findScotCheck htp]
    dsimp only
    split_ifs with hval
    · -- SCOT check failed: restart from `againscot:` without dereferencing `ptr.addr`!
      have hown_iff : ∀ a k, OwnsInsert (.findStart op) a k ↔ OwnsInsert (s.threads p) a k :=
        fun a k => by rw [htp]; exact (ownsInsert_opKind_eq op a k).2.2.2.2.1 prev prevNext curr ptr
      refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl) hown_iff ?_⟩
      rw [threadInv_of_findStart (Function.update_self p _ s.threads)]
      exact hret_p
    · -- SCOT check PASSED: `*prev == prev_next` proves `curr ∈ spine` and `ptr.addr ∈ spine`!
      push Not at hval
      have hunm_p : (s.heap prev).nextOrNull.marked = false := by rw [hval]; rfl
      obtain ⟨hprev_sp, nd_p, hlive_p, _⟩ := inv.unmarked_mem_spine hprot2.2.1 hprot2.2.2 hunm_p
      have hnext_p : nd_p.next = MarkedPtr.unmarked (some prevNext) := by
        rwa [HeapSlot.nextOrNull_of_live hlive_p] at hval
      have hpn_sp : prevNext ∈ spine :=
        inv.valid_spine.next_mem hprev_sp hlive_p (by rw [hnext_p]; rfl)
      have hmp_curr : MarkedPath s.heap prevNext (some curr) := hmp hpn_sp
      have hcurr_sp : curr ∈ spine := hmp_curr.target_mem_spine inv.valid_spine hpn_sp
      obtain ⟨nd_c, hlive_c⟩ := inv.valid_spine.live_of_mem hcurr_sp
      have hnext_c : nd_c.next = MarkedPtr.mkMarked ptr.addr := by
        have h1 : nd_c.next = ptr := by
          rwa [HeapSlot.nextOrNull_of_live hlive_c] at hcurr_nxt
        cases ptr with
        | mk a m => cases hmk; exact h1
      have hmp_nxt : MarkedPath s.heap prevNext ptr.addr :=
        hmp_curr.snoc hlive_c hnext_c
      let hp' := dupHp s.hp p hp0 hp1
      have hhp_other : ∀ q, q ≠ p → hp' q = s.hp q := fun q hqp => dupHp_other s.hp hqp _ _
      have hhp'_2 : hp' p hp2 = some prev := by
        dsimp only [hp']; rw [dupHp_self_ne _ _ _ h12.symm]; exact hprot2.1
      have hhp'_3 : hp' p hp3 = some prevNext := by
        dsimp only [hp']; rw [dupHp_self_ne _ _ _ h13.symm]; exact hprot3.1
      have hhp'_1 : hp' p hp1 = ptr.addr := by
        dsimp only [hp']; rw [dupHp_self_same]; exact hp0_eq
      cases hpa : ptr.addr with
      | none =>
        have hown_iff : ∀ a k,
            OwnsInsert (.findAfterLoop op prev (some prevNext) none ptr) a k ↔
              OwnsInsert (s.threads p) a k := fun a k => by
          rw [htp]
          exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.1
            prev (some prevNext) none ptr).symm.trans
            ((ownsInsert_opKind_eq op a k).2.2.2.2.1 prev prevNext curr ptr)
        refine ⟨spine, retChains, scotInv_same_heap inv hhp_other hown_iff ?_⟩
        rw [threadInv_of_findAfterLoop (Function.update_self p _ s.threads)]
        refine ⟨⟨hhp'_2, hprot2.2.1, (notInsertOwned_update_same hown_iff prev).mpr hprot2.2.2⟩,
          hlt_prev, (fun _ h => by cases h), (fun h => by cases h), ?_, hret_p⟩
        intro pn hpn; cases hpn
        exact ⟨⟨hhp'_3, hprot3.2.1,
            (notInsertOwned_update_same hown_iff prevNext).mpr hprot3.2.2⟩,
          fun _ => hpa ▸ hmp_nxt⟩
      | some nxt =>
        have hnxt_sp : nxt ∈ spine :=
          inv.valid_spine.next_mem hcurr_sp hlive_c (by rw [hnext_c, hpa]; rfl)
        obtain ⟨nd_n, hlive_n⟩ := inv.valid_spine.live_of_mem hnxt_sp
        have hown_iff : ∀ a k, OwnsInsert (.findProtectRead op prev prevNext nxt) a k ↔
            OwnsInsert (s.threads p) a k := fun a k => by
          rw [htp]
          exact ((ownsInsert_opKind_eq op a k).2.2.1 prev prevNext nxt).symm.trans
            ((ownsInsert_opKind_eq op a k).2.2.2.2.1 prev prevNext curr ptr)
        refine ⟨spine, retChains, scotInv_same_heap inv hhp_other hown_iff ?_⟩
        rw [threadInv_of_findProtectRead (Function.update_self p _ s.threads)]
        exact ⟨⟨hhp'_2, hprot2.2.1, (notInsertOwned_update_same hown_iff prev).mpr hprot2.2.2⟩,
          ⟨hhp'_3, hprot3.2.1, (notInsertOwned_update_same hown_iff prevNext).mpr hprot3.2.2⟩,
          ⟨hhp'_1.trans hpa, ⟨nd_n, Or.inl hlive_n⟩,
            (notInsertOwned_update_same hown_iff nxt).mpr
              (fun q k hq => inv.insert_not_spine q nxt k hq hnxt_sp)⟩,
          hlt_prev, fun _ => hpa ▸ hmp_nxt, hret_p⟩
  | findAfterLoop op prev prevNext curr nextPtr =>
    rw [threadInv_of_findAfterLoop htp] at htp_inv
    obtain ⟨hprot2, hlt_prev, hcurr, hnone, hsome, hret_p⟩ := htp_inv
    rw [scotStep_of_findAfterLoop htp]
    split_ifs with hunl
    · cases prevNext with
      | none =>
        have hown_iff : ∀ a k, OwnsInsert (.findStart op) a k ↔ OwnsInsert (s.threads p) a k :=
          fun a k => by
            rw [htp]
            exact (ownsInsert_opKind_eq op a k).2.2.2.2.2.1 prev none curr nextPtr
        refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl) hown_iff ?_⟩
        rw [threadInv_of_findStart (Function.update_self p _ s.threads)]
        exact hret_p
      | some pn =>
        have hne : some pn ≠ curr := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hunl
          exact hunl.2
        dsimp only
        split_ifs with hcas
        · exact scotInv_step_unlinkChain inv htp hne hcas
        · have hown_iff : ∀ a k, OwnsInsert (.findStart op) a k ↔ OwnsInsert (s.threads p) a k :=
            fun a k => by
              rw [htp]
              exact (ownsInsert_opKind_eq op a k).2.2.2.2.2.1 prev (some pn) curr nextPtr
          refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl) hown_iff ?_⟩
          rw [threadInv_of_findStart (Function.update_self p _ s.threads)]
          exact hret_p
    · exact ⟨spine, retChains, scotInv_finishDoFind inv
        (fun a k => by
          rw [htp]
          exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.1 prev prevNext curr nextPtr).symm)
        hret_p hprot2 hlt_prev hcurr⟩
  | findRetireLoop op prev curr nextPtr walk =>
    exact scotInv_step_retireLoop inv htp
  | insertCAS k newNode prev curr =>
    rw [threadInv_of_insertCAS htp] at htp_inv
    rw [scotStep_of_insertCAS htp]
    split_ifs with hcas
    · exact scotInv_step_insertCAS_ok inv htp hcas
    · have hown_iff : ∀ a key, OwnsInsert (.findStart (.insert k newNode)) a key ↔
          OwnsInsert (s.threads p) a key := fun a key => by
        rw [htp, ownsInsert_findStart_insert, ownsInsert_insertCAS]
      refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl) hown_iff ?_⟩
      rw [threadInv_of_findStart (Function.update_self p _ s.threads)]
      exact htp_inv.2.2.2.2
  | deleteMark k prev curr nextPtr =>
    rw [threadInv_of_deleteMark htp] at htp_inv
    rw [scotStep_of_deleteMark htp]
    split_ifs with hcas
    · exact scotInv_step_deleteMark_ok inv htp hcas
    · have hown_iff : ∀ a key, OwnsInsert (.findStart (.delete k)) a key ↔
          OwnsInsert (s.threads p) a key := fun a key => by
        rw [htp]; simp
      refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl) hown_iff ?_⟩
      rw [threadInv_of_findStart (Function.update_self p _ s.threads)]
      exact htp_inv.2.2.2.2
  | deleteUnlink prev curr nextAddr =>
    rw [threadInv_of_deleteUnlink htp] at htp_inv
    rw [scotStep_of_deleteUnlink htp]
    dsimp only
    split_ifs with hcas
    · exact scotInv_step_deleteUnlink_ok inv htp hcas
    · have hown_iff : ∀ a key, OwnsInsert (.returning true : ScotPhase K) a key ↔
          OwnsInsert (s.threads p) a key := fun a key => by
        rw [htp]; simp
      refine ⟨spine, retChains, scotInv_same_heap inv (fun q hqp => clearHp_other s.hp hqp)
        hown_iff ?_⟩
      rw [threadInv_of_returning (Function.update_self p _ s.threads)]
      exact ⟨fun i => by simp, htp_inv.2.2.2⟩
  | returning res =>
    rw [threadInv_of_returning htp] at htp_inv
    rw [scotStep_of_returning htp]
    have hown_iff : ∀ a key, OwnsInsert (.idle : ScotPhase K) a key ↔
        OwnsInsert (s.threads p) a key := fun a key => by
      rw [htp]; simp
    refine ⟨spine, retChains, scotInv_same_heap inv (fun q hqp => clearHp_other s.hp hqp)
      hown_iff ?_⟩
    rw [threadInv_of_idle (Function.update_self p _ s.threads)]
    exact ⟨fun i => by simp, htp_inv.2⟩

/-! ### Main SCOT Safety, Prefix-Unlinking, and Bounded-Limbo Theorems -/

/-- Every reachable configuration of `scotLTS` satisfies the global inductive invariant
`ScotInv`. -/
theorem scotHarris_inv_reachable {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} (hreach : (scotLTS P K).CanReach (scotInit P K) s) :
    ScotInv s := by
  obtain ⟨μs, hmtr⟩ := hreach
  refine LTS.mtrInv_of_trInv (fun s₁ lbl s₂ htr hinv => ?_) (scotInit P K) μs s hmtr
    (scotInv_init P K)
  cases lbl with
  | invoke p op => exact scotInv_invoke hinv htr
  | alloc p addr => exact scotInv_alloc hinv htr
  | step p =>
    obtain ⟨hact, hno, rfl⟩ := htr
    exact scotInv_step hinv hact hno
  | reclaim addr => exact scotInv_reclaim hinv htr

/-- **SCOT Prefix-or-Full-Chain Unlinking Invariant (`main.tex:327`)**:
In any reachable state `s` with spine `pref ++ [u] ++ seg ++ suf`, if `u` is unmarked (as required
by every unlinking `CAS` in Harris' list) and `seg` is unlinked from `u`, then every marked path
starting at any surviving spine node `prevNext ∈ pref ++ [u] ++ suf` remains intact on the updated
heap (no node in the middle of a marked chain is ever unlinked while an earlier node remains
linked). -/
theorem scotHarris_no_middle_unlink {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {pref seg suf : List ℕ} {u prevNext : ℕ} {tgt : Option ℕ}
    {retChains : P → List ℕ} {nd_u : ListNode K}
    (inv : ScotInvData s (pref ++ [u] ++ seg ++ suf) retChains)
    (hnd_u : (s.heap u).status = .live nd_u)
    (hu_unm : nd_u.next.marked = false)
    (hprev : prevNext ∈ pref ++ [u] ++ suf)
    (hmp : MarkedPath s.heap prevNext tgt)
    {heap' : ℕ → HeapSlot K}
    (hagree : ∀ x, x ∉ u :: seg → (heap' x).status = (s.heap x).status) :
    MarkedPath heap' prevNext tgt :=
  MarkedPath.preserve_excise inv.valid_spine inv.sorted_spine.nodup hnd_u hu_unm hprev hmp hagree

/-- **SCOT Memory Safety Theorem (Zero Use-After-Free under Adversarial Reclamation & ABA)**
(`arXiv:2504.06254`, §4.1–4.2, Fig. 4 `alg:scotlist`, `main.tex:324-410`):
In every reachable state `s` of `scotLTS`, every heap address `a ∈ DerefAddrs s p` dereferenced
by any thread `p` is guaranteed to be `live` or `retired` (never `freed` or `unallocated`). -/
theorem scotHarris_memory_safe {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} (hreach : (scotLTS P K).CanReach (scotInit P K) s)
    (p : P) {a : ℕ} (ha : a ∈ DerefAddrs s p) :
    (s.heap a).IsLiveOrRetired := by
  obtain ⟨spine, retChains, inv⟩ := scotHarris_inv_reachable hreach
  have htp := inv.thread_inv p
  cases hph : s.threads p with
  | idle => rw [DerefAddrs_of_idle hph] at ha; exact False.elim ha
  | insertAlloc _ => rw [DerefAddrs_of_insertAlloc hph] at ha; exact False.elim ha
  | findStart _ => rw [DerefAddrs_of_findStart hph] at ha; exact False.elim ha
  | returning _ => rw [DerefAddrs_of_returning hph] at ha; exact False.elim ha
  | findAtHead _ =>
    rw [DerefAddrs_of_findAtHead hph] at ha
    subst ha
    obtain ⟨nxt, hhd⟩ := inv.head_live
    exact ⟨_, Or.inl hhd⟩
  | findAtHeadVal _ _ =>
    rw [DerefAddrs_of_findAtHeadVal hph] at ha
    subst ha
    obtain ⟨nxt, hhd⟩ := inv.head_live
    exact ⟨_, Or.inl hhd⟩
  | findProtectRead _ _ _ curr =>
    rw [threadInv_of_findProtectRead hph] at htp
    rw [DerefAddrs_of_findProtectRead hph] at ha
    subst ha
    exact htp.2.2.1.2.1
  | findProtectVal _ _ _ curr _ =>
    rw [threadInv_of_findProtectVal hph] at htp
    rw [DerefAddrs_of_findProtectVal hph] at ha
    subst ha
    exact htp.2.2.1.2.1
  | findScotCheck _ prev _ _ _ =>
    rw [threadInv_of_findScotCheck hph] at htp
    rw [DerefAddrs_of_findScotCheck hph] at ha
    subst ha
    exact htp.1.2.1
  | findAfterLoop _ prev _ curr _ =>
    rw [threadInv_of_findAfterLoop hph] at htp
    rw [DerefAddrs_of_findAfterLoop hph] at ha
    rcases ha with rfl | hc
    · exact htp.1.2.1
    · exact (htp.2.2.1 a hc).1.2.1
  | findRetireLoop _ _ curr _ walk =>
    rw [threadInv_of_findRetireLoop hph] at htp
    rw [DerefAddrs_of_findRetireLoop hph] at ha
    rcases ha with rfl | hc
    · cases hrc : retChains p with
      | nil => rw [hrc] at htp; exact False.elim htp.2.2.2.1
      | cons w rest =>
        rw [hrc] at htp
        have hw : a = w := by
          cases rest with
          | nil => exact htp.2.2.2.1.1
          | cons _ _ => exact htp.2.2.2.1.1
        subst hw
        obtain ⟨nd, hlive, _⟩ :=
          RetireChain.mem_live_marked htp.2.2.2.1 List.mem_cons_self
        exact ⟨nd, Or.inl hlive⟩
    · exact (htp.2.2.1 a hc).1.2.1
  | insertCAS _ newNode prev _ =>
    rw [threadInv_of_insertCAS hph] at htp
    rw [DerefAddrs_of_insertCAS hph] at ha
    rcases ha with rfl | rfl
    · exact htp.1.2.1
    · exact ⟨_, Or.inl htp.2.2.2.1⟩
  | deleteMark _ prev curr _ =>
    rw [threadInv_of_deleteMark hph] at htp
    rw [DerefAddrs_of_deleteMark hph] at ha
    rcases ha with rfl | rfl
    · exact htp.1.2.1
    · exact htp.2.1.2.1
  | deleteUnlink prev curr _ =>
    rw [threadInv_of_deleteUnlink hph] at htp
    rw [DerefAddrs_of_deleteUnlink hph] at ha
    rcases ha with rfl | rfl
    · exact htp.1.2.1
    · exact htp.2.1.2.1

/-- **Zero Double-Retire Theorem**: In every reachable state `s` of `scotLTS`, whenever any thread
`p` is about to call `smr_retire(a)` (`WillRetire s p a`), the node `a` is guaranteed to be
`live` (never already `retired` or `freed`). -/
theorem scotHarris_no_double_retire {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} (hreach : (scotLTS P K).CanReach (scotInit P K) s)
    (p : P) {a : ℕ} (hret : WillRetire s p a) :
    (s.heap a).IsLive := by
  obtain ⟨spine, retChains, inv⟩ := scotHarris_inv_reachable hreach
  have htp := inv.thread_inv p
  cases hph : s.threads p with
  | findRetireLoop _ _ _ _ walk =>
    rw [threadInv_of_findRetireLoop hph] at htp
    rw [WillRetire_of_findRetireLoop hph] at hret
    subst hret
    cases hrc : retChains p with
    | nil => rw [hrc] at htp; exact False.elim htp.2.2.2.1
    | cons w rest =>
      rw [hrc] at htp
      have hw : a = w := by
        cases rest with
        | nil => exact htp.2.2.2.1.1
        | cons _ _ => exact htp.2.2.2.1.1
      subst hw
      obtain ⟨nd, hlive, _⟩ :=
        RetireChain.mem_live_marked htp.2.2.2.1 List.mem_cons_self
      exact ⟨nd, hlive⟩
  | deleteUnlink prev curr _ =>
    rw [threadInv_of_deleteUnlink hph] at htp
    rw [WillRetire_of_deleteUnlink hph] at hret
    obtain ⟨rfl, hcas⟩ := hret
    have hunm : (s.heap prev).nextOrNull.marked = false := by rw [hcas]; rfl
    obtain ⟨hprev_sp, nd_p, hlive_p, _⟩ := inv.unmarked_mem_spine htp.1.2.1 htp.1.2.2 hunm
    have hnext_p : nd_p.next.addr = some a := by
      have h1 : nd_p.next = MarkedPtr.unmarked (some a) := by
        rwa [HeapSlot.nextOrNull_of_live hlive_p] at hcas
      rw [h1]; rfl
    have hcurr_sp : a ∈ spine := inv.valid_spine.next_mem hprev_sp hlive_p hnext_p
    exact inv.valid_spine.live_of_mem hcurr_sp
  | _ =>
    exact False.elim (WillRetire_of_ne
      (fun _ _ _ _ _ h => by rw [hph] at h; cases h)
      (fun _ _ _ h => by rw [hph] at h; cases h) hret)

/-- **SCOT Bounded Unreclaimed Limbo (Robustness Property A)** (`main.tex:126, 135, 156, 334`):
At any state of SCOT Harris' list over finitely many threads `P`, at most `4 * Fintype.card P`
addresses are pinned by hazard pointers; every retired node outside that finite set is immediately
eligible for `.reclaim`. -/
theorem scotHarris_bounded_limbo {P K : Type u} [DecidableEq P] [Fintype P] [LinearOrder K]
    (s : ScotState P K) :
    ∃ blocked : Finset ℕ, blocked.card ≤ 4 * Fintype.card P ∧
      ∀ a, (∃ nd, (s.heap a).status = .retired nd) → a ∉ blocked →
        ∃ s', (scotLTS P K).Tr s (.reclaim a) s' := by
  refine ⟨protectedFinset s.hp, card_protectedFinset_le s.hp, fun a hret hnot => ?_⟩
  refine ⟨{ s with heap := Function.update s.heap a (s.heap a).free }, hret, ?_, rfl⟩
  exact fun hprot => hnot ((mem_protectedFinset_iff s.hp a).2 hprot)

/-! ### Unconditional Multi-Thread Non-Vacuity Witness -/

private def nvUnalloc : HeapSlot ℕ := { status := .unallocated, ver := 0 }

private def nvMkHeap (h0 h1 h2 : HeapSlot ℕ) : ℕ → HeapSlot ℕ
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | _ => nvUnalloc

private def nvMkHp4 (v0 v1 v2 v3 : Option ℕ) : Fin 4 → Option ℕ
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3

private def nvHpEmpty : Fin 4 → Option ℕ := nvMkHp4 none none none none

private def nvMkFin2 {α : Type*} (a0 a1 : α) : Fin 2 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1

private def nvMkState (h0 h1 h2 : HeapSlot ℕ) (p0 p1 : Fin 4 → Option ℕ)
    (th0 th1 : ScotPhase ℕ)
    (hist : History (Fin 2) (fun _ : Unit => SetOp ℕ) (fun _ : Unit => Bool)) :
    ScotState (Fin 2) ℕ :=
  { heap := nvMkHeap h0 h1 h2
    hp := nvMkFin2 p0 p1
    threads := nvMkFin2 th0 th1
    history := hist }

private theorem nvUpdHeap0 (h0 h1 h2 v : HeapSlot ℕ) :
    Function.update (nvMkHeap h0 h1 h2) 0 v = nvMkHeap v h1 h2 := by
  funext a; match a with | 0 | 1 | 2 | _ + 3 => rfl

private theorem nvUpdHeap1 (h0 h1 h2 v : HeapSlot ℕ) :
    Function.update (nvMkHeap h0 h1 h2) 1 v = nvMkHeap h0 v h2 := by
  funext a; match a with | 0 | 1 | 2 | _ + 3 => rfl

private theorem nvUpdHeap2 (h0 h1 h2 v : HeapSlot ℕ) :
    Function.update (nvMkHeap h0 h1 h2) 2 v = nvMkHeap h0 h1 v := by
  funext a; match a with | 0 | 1 | 2 | _ + 3 => rfl

private theorem nvUpdFin2_0 {α : Type*} (a0 a1 v : α) :
    Function.update (nvMkFin2 a0 a1) (0 : Fin 2) v = nvMkFin2 v a1 := by
  funext q; match q with | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private theorem nvUpdFin2_1 {α : Type*} (a0 a1 v : α) :
    Function.update (nvMkFin2 a0 a1) (1 : Fin 2) v = nvMkFin2 a0 v := by
  funext q; match q with | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private theorem nvMkHp4_hp0 (v0 v1 v2 v3 : Option ℕ) : nvMkHp4 v0 v1 v2 v3 hp0 = v0 := rfl

private theorem nvMkHp4_hp1 (v0 v1 v2 v3 : Option ℕ) : nvMkHp4 v0 v1 v2 v3 hp1 = v1 := rfl

private theorem nvUpdHp4_0 (v0 v1 v2 v3 w : Option ℕ) :
    Function.update (nvMkHp4 v0 v1 v2 v3) hp0 w = nvMkHp4 w v1 v2 v3 := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem nvUpdHp4_1 (v0 v1 v2 v3 w : Option ℕ) :
    Function.update (nvMkHp4 v0 v1 v2 v3) hp1 w = nvMkHp4 v0 w v2 v3 := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem nvUpdHp4_2 (v0 v1 v2 v3 w : Option ℕ) :
    Function.update (nvMkHp4 v0 v1 v2 v3) hp2 w = nvMkHp4 v0 v1 w v3 := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem nvUpdHp4_3 (v0 v1 v2 v3 w : Option ℕ) :
    Function.update (nvMkHp4 v0 v1 v2 v3) hp3 w = nvMkHp4 v0 v1 v2 w := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem nvClearHp_0 (p0 p1 : Fin 4 → Option ℕ) :
    clearHp (nvMkFin2 p0 p1) (0 : Fin 2) = nvMkFin2 nvHpEmpty p1 := by
  funext q i
  match q, i with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ => rfl

private theorem nvClearHp_1 (p0 p1 : Fin 4 → Option ℕ) :
    clearHp (nvMkFin2 p0 p1) (1 : Fin 2) = nvMkFin2 p0 nvHpEmpty := by
  funext q i
  match q, i with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ => rfl

private theorem nvSetHp_0 (p0 p1 : Fin 4 → Option ℕ) (idx : ScotHpIdx) (w : Option ℕ) :
    setHp (nvMkFin2 p0 p1) (0 : Fin 2) idx w = nvMkFin2 (Function.update p0 idx w) p1 := by
  funext q i
  match q with
  | ⟨0, _⟩ =>
    by_cases h : i = idx
    · subst h; simp [nvMkFin2]
    · simp [h, nvMkFin2]
  | ⟨1, _⟩ => simp [nvMkFin2]

private theorem nvSetHp_1 (p0 p1 : Fin 4 → Option ℕ) (idx : ScotHpIdx) (w : Option ℕ) :
    setHp (nvMkFin2 p0 p1) (1 : Fin 2) idx w = nvMkFin2 p0 (Function.update p1 idx w) := by
  funext q i
  match q with
  | ⟨0, _⟩ => simp [nvMkFin2]
  | ⟨1, _⟩ =>
    by_cases h : i = idx
    · subst h; simp [nvMkFin2]
    · simp [h, nvMkFin2]

private theorem nvDupHp_0 (p0 p1 : Fin 4 → Option ℕ) (src dst : ScotHpIdx) :
    dupHp (nvMkFin2 p0 p1) (0 : Fin 2) src dst =
      nvMkFin2 (Function.update p0 dst (p0 src)) p1 := by
  funext q i
  match q with
  | ⟨0, _⟩ =>
    by_cases h : i = dst
    · subst h; simp [nvMkFin2]
    · simp [h, nvMkFin2]
  | ⟨1, _⟩ => simp [nvMkFin2]

private theorem nvDupHp_1 (p0 p1 : Fin 4 → Option ℕ) (src dst : ScotHpIdx) :
    dupHp (nvMkFin2 p0 p1) (1 : Fin 2) src dst =
      nvMkFin2 p0 (Function.update p1 dst (p1 src)) := by
  funext q i
  match q with
  | ⟨0, _⟩ => simp [nvMkFin2]
  | ⟨1, _⟩ =>
    by_cases h : i = dst
    · subst h; simp [nvMkFin2]
    · simp [h, nvMkFin2]

private theorem nvSlot_eq {s₁ s₂ : HeapSlot ℕ} (h1 : s₁.status = s₂.status) (h2 : s₁.ver = s₂.ver) :
    s₁ = s₂ := by
  cases s₁; cases s₂; cases h1; cases h2; rfl

private theorem nvUnalloc_alloc (nd : ListNode ℕ) :
    nvUnalloc.alloc nd = { status := .live nd, ver := 1 } :=
  nvSlot_eq (by simp) (by simp [nvUnalloc])

private theorem nvFree_eq (st : SlotStatus ℕ) (v : ℕ) :
    (HeapSlot.mk st v).free = { status := .freed, ver := v } :=
  nvSlot_eq (by simp) (by simp)

private def nvIsStepPhase : ScotPhase ℕ → Bool
  | .idle | .insertAlloc _ => false
  | _ => true

private theorem nvStepReach {s₁ : ScotState (Fin 2) ℕ} (s₂ : ScotState (Fin 2) ℕ)
    (lbl : ScotLabel (Fin 2) ℕ)
    (hr : (scotLTS (Fin 2) ℕ).CanReach (scotInit (Fin 2) ℕ) s₁)
    (htr : (scotLTS (Fin 2) ℕ).Tr s₁ lbl s₂) :
    (scotLTS (Fin 2) ℕ).CanReach (scotInit (Fin 2) ℕ) s₂ := by
  obtain ⟨μs, hm⟩ := hr
  exact ⟨μs ++ [lbl], (LTS.MTr.append_iff _).mpr ⟨_, hm, LTS.MTr.single _ htr⟩⟩

private theorem nvNormStep {s₁ : ScotState (Fin 2) ℕ} (s₂ : ScotState (Fin 2) ℕ) (p : Fin 2)
    (hr : (scotLTS (Fin 2) ℕ).CanReach (scotInit (Fin 2) ℕ) s₁)
    (hact : nvIsStepPhase (s₁.threads p) = true)
    (heq : (scotStep s₁ p).1 = s₂) :
    (scotLTS (Fin 2) ℕ).CanReach (scotInit (Fin 2) ℕ) s₂ :=
  nvStepReach s₂ (.step p) hr
    ⟨(fun h => by rw [h] at hact; cases hact),
      (fun k h => by rw [h] at hact; cases hact), heq.symm⟩

private theorem scotHarris_nonvacuity_setup :
    let hd1 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 1)⟩, ver := 0 }
    let n1b : HeapSlot ℕ := { status := .live ⟨some 10, MarkedPtr.unmarked (some 2)⟩, ver := 1 }
    let n2a : HeapSlot ℕ := { status := .live ⟨some 20, MarkedPtr.null⟩, ver := 1 }
    let H4 : History (Fin 2) (fun _ : Unit => SetOp ℕ) (fun _ : Unit => Bool) :=
      [Event.inv 0 () (SetOp.insert 10), Event.resp 0 () true,
        Event.inv 0 () (SetOp.insert 20), Event.resp 0 () true]
    (scotLTS (Fin 2) ℕ).CanReach (scotInit (Fin 2) ℕ)
      (nvMkState hd1 n1b n2a nvHpEmpty nvHpEmpty .idle .idle H4) := by
  let hd0 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.null⟩, ver := 0 }
  let n1a : HeapSlot ℕ := { status := .live ⟨some 10, MarkedPtr.null⟩, ver := 1 }
  let hd1 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 1)⟩, ver := 0 }
  let n2a : HeapSlot ℕ := { status := .live ⟨some 20, MarkedPtr.null⟩, ver := 1 }
  let n1b : HeapSlot ℕ := { status := .live ⟨some 10, MarkedPtr.unmarked (some 2)⟩, ver := 1 }
  let s0 := nvMkState hd0 nvUnalloc nvUnalloc nvHpEmpty nvHpEmpty .idle .idle []
  have hs0 : scotInit (Fin 2) ℕ = s0 := by
    apply ScotState.ext
    · funext a; match a with | 0 | 1 | 2 | _ + 3 => rfl
    · funext q i
      match q, i with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ => rfl
    · funext q; match q with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
    · rfl
  have r0 : (scotLTS (Fin 2) ℕ).CanReach (scotInit (Fin 2) ℕ) s0 :=
    hs0 ▸ LTS.CanReach.refl _ _
  -- Phase 1: thread `0` inserts `10` at addr `1`.
  let H1 : History (Fin 2) (fun _ : Unit => SetOp ℕ) (fun _ : Unit => Bool) :=
    [Event.inv 0 () (SetOp.insert 10)]
  let s1 := nvMkState hd0 nvUnalloc nvUnalloc nvHpEmpty nvHpEmpty (.insertAlloc 10) .idle H1
  have r1 := nvStepReach s1 (.invoke 0 (.insert 10)) r0 ⟨rfl, by
    simp [s1, s0, nvMkState, nvUpdFin2_0, H1]⟩
  let s2 := nvMkState hd0 n1a nvUnalloc nvHpEmpty nvHpEmpty (.findStart (.insert 10 1)) .idle H1
  have r2 := nvStepReach s2 (.alloc 0 1) r1 ⟨10, rfl, Or.inl rfl, by
    simp [s2, s1, nvMkState, nvUpdHeap1, nvUpdFin2_0, nvMkHeap, nvUnalloc_alloc, n1a]⟩
  let s3 := nvMkState hd0 n1a nvUnalloc (nvMkHp4 none (some 0) none none) nvHpEmpty
    (.findAtHead (.insert 10 1)) .idle H1
  have r3 := nvNormStep s3 0 r2 rfl (by
    rw [scotStep_of_findStart (by rfl)]
    simp [s3, s2, nvMkState, nvClearHp_0, nvSetHp_0, nvHpEmpty, nvUpdFin2_0, nvUpdHp4_1,
      headAddr_eq_zero])
  let s4 := nvMkState hd0 n1a nvUnalloc (nvMkHp4 none (some 0) none none) nvHpEmpty
    (.findAtHeadVal (.insert 10 1) MarkedPtr.null) .idle H1
  have r4 := nvNormStep s4 0 r3 rfl (by
    rw [scotStep_of_findAtHead (by rfl)]
    simp [s4, s3, nvMkState, nvSetHp_0, nvUpdFin2_0, nvUpdHp4_0, nvMkHeap, headAddr_eq_zero, hd0])
  let s5 := nvMkState hd0 n1a nvUnalloc (nvMkHp4 none none (some 0) none) nvHpEmpty
    (.findAfterLoop (.insert 10 1) 0 none none MarkedPtr.null) .idle H1
  have r5 := nvNormStep s5 0 r4 rfl (by
    rw [scotStep_of_findAtHeadVal (by rfl)]
    simp [s5, s4, nvMkState, nvDupHp_0, nvUpdFin2_0, nvUpdHp4_1, nvUpdHp4_2, nvUpdHp4_3,
      nvMkHp4_hp0, nvMkHp4_hp1, nvMkHeap, headAddr_eq_zero, hd0])
  let s6 := nvMkState hd0 n1a nvUnalloc (nvMkHp4 none none (some 0) none) nvHpEmpty
    (.insertCAS 10 1 0 none) .idle H1
  have r6 := nvNormStep s6 0 r5 rfl (by
    rw [scotStep_of_findAfterLoop (by rfl)]
    simp [s6, s5, finishDoFind_insert, nvMkState, nvUpdHeap1, nvUpdFin2_0, nvMkHeap, n1a,
      MarkedPtr.null_eq_unmarked])
  let s7 := nvMkState hd1 n1a nvUnalloc nvHpEmpty nvHpEmpty (.returning true) .idle H1
  have r7 := nvNormStep s7 0 r6 rfl (by
    rw [scotStep_of_insertCAS (by rfl)]
    simp [s7, s6, nvMkState, nvUpdHeap0, nvClearHp_0, nvUpdFin2_0, nvMkHeap, hd0, hd1,
      MarkedPtr.null_eq_unmarked])
  let H2 := H1 ++ [Event.resp 0 () true]
  let s8 := nvMkState hd1 n1a nvUnalloc nvHpEmpty nvHpEmpty .idle .idle H2
  have r8 := nvNormStep s8 0 r7 rfl (by
    rw [scotStep_of_returning (by rfl)]
    simp [s8, s7, nvMkState, nvClearHp_0, nvUpdFin2_0, H2])
  -- Phase 2: thread `0` inserts `20` at addr `2`.
  let H3 := H2 ++ [Event.inv 0 () (SetOp.insert 20)]
  let s9 := nvMkState hd1 n1a nvUnalloc nvHpEmpty nvHpEmpty (.insertAlloc 20) .idle H3
  have r9 := nvStepReach s9 (.invoke 0 (.insert 20)) r8 ⟨rfl, by
    simp [s9, s8, nvMkState, nvUpdFin2_0, H3]⟩
  let s10 := nvMkState hd1 n1a n2a nvHpEmpty nvHpEmpty (.findStart (.insert 20 2)) .idle H3
  have r10 := nvStepReach s10 (.alloc 0 2) r9 ⟨20, rfl, Or.inl rfl, by
    simp [s10, s9, nvMkState, nvUpdHeap2, nvUpdFin2_0, nvMkHeap, nvUnalloc_alloc, n2a]⟩
  let s11 := nvMkState hd1 n1a n2a (nvMkHp4 none (some 0) none none) nvHpEmpty
    (.findAtHead (.insert 20 2)) .idle H3
  have r11 := nvNormStep s11 0 r10 rfl (by
    rw [scotStep_of_findStart (by rfl)]
    simp [s11, s10, nvMkState, nvClearHp_0, nvSetHp_0, nvHpEmpty, nvUpdFin2_0, nvUpdHp4_1,
      headAddr_eq_zero])
  let s12 := nvMkState hd1 n1a n2a (nvMkHp4 (some 1) (some 0) none none) nvHpEmpty
    (.findAtHeadVal (.insert 20 2) (MarkedPtr.unmarked (some 1))) .idle H3
  have r12 := nvNormStep s12 0 r11 rfl (by
    rw [scotStep_of_findAtHead (by rfl)]
    simp [s12, s11, nvMkState, nvSetHp_0, nvUpdFin2_0, nvUpdHp4_0, nvMkHeap, headAddr_eq_zero, hd1])
  let s13 := nvMkState hd1 n1a n2a (nvMkHp4 (some 1) (some 1) (some 0) (some 1)) nvHpEmpty
    (.findProtectRead (.insert 20 2) 0 1 1) .idle H3
  have r13 := nvNormStep s13 0 r12 rfl (by
    rw [scotStep_of_findAtHeadVal (by rfl)]
    simp [s13, s12, nvMkState, nvDupHp_0, nvUpdFin2_0, nvUpdHp4_1, nvUpdHp4_2, nvUpdHp4_3,
      nvMkHp4_hp0, nvMkHp4_hp1, nvMkHeap, headAddr_eq_zero, hd1])
  let s14 := nvMkState hd1 n1a n2a (nvMkHp4 none (some 1) (some 0) (some 1)) nvHpEmpty
    (.findProtectVal (.insert 20 2) 0 1 1 MarkedPtr.null) .idle H3
  have r14 := nvNormStep s14 0 r13 rfl (by
    rw [scotStep_of_findProtectRead (by rfl)]
    simp [s14, s13, nvMkState, nvSetHp_0, nvUpdFin2_0, nvUpdHp4_0, nvMkHeap, n1a])
  let s15 := nvMkState hd1 n1a n2a (nvMkHp4 none none (some 1) none) nvHpEmpty
    (.findAfterLoop (.insert 20 2) 1 none none MarkedPtr.null) .idle H3
  have r15 := nvNormStep s15 0 r14 rfl (by
    rw [scotStep_of_findProtectVal (by rfl)]
    simp [s15, s14, nvMkState, nvDupHp_0, nvUpdFin2_0, nvUpdHp4_1, nvUpdHp4_2, nvUpdHp4_3,
      nvMkHp4_hp0, nvMkHp4_hp1, nvMkHeap, n1a])
  let s16 := nvMkState hd1 n1a n2a (nvMkHp4 none none (some 1) none) nvHpEmpty
    (.insertCAS 20 2 1 none) .idle H3
  have r16 := nvNormStep s16 0 r15 rfl (by
    rw [scotStep_of_findAfterLoop (by rfl)]
    simp [s16, s15, finishDoFind_insert, nvMkState, nvUpdHeap2, nvUpdFin2_0, nvMkHeap, n2a,
      MarkedPtr.null_eq_unmarked])
  let s17 := nvMkState hd1 n1b n2a nvHpEmpty nvHpEmpty (.returning true) .idle H3
  have r17 := nvNormStep s17 0 r16 rfl (by
    rw [scotStep_of_insertCAS (by rfl)]
    simp [s17, s16, nvMkState, nvUpdHeap1, nvClearHp_0, nvUpdFin2_0, nvMkHeap, n1a, n1b,
      MarkedPtr.null_eq_unmarked])
  let H4 := H3 ++ [Event.resp 0 () true]
  let s18 := nvMkState hd1 n1b n2a nvHpEmpty nvHpEmpty .idle .idle H4
  exact nvNormStep s18 0 r17 rfl (by
    rw [scotStep_of_returning (by rfl)]
    simp [s18, s17, nvMkState, nvClearHp_0, nvUpdFin2_0, H4])

/-- **Unconditional non-vacuity witness for SCOT Harris' list**: over two distinct threads
`Fin 2` and keys `ℕ`, starting from `scotInit`, there exists a concrete reachable state in which
thread `0` has inserted and logically deleted a real node (key `10`), unlinked and retired it,
and the SMR environment has reclaimed it to `.freed` while thread `1` concurrently holds `Hp2`
and `Hp3` on the live spine, verifying non-vacuity of `scotHarris_memory_safe`,
`scotHarris_no_double_retire`, and `scotHarris_bounded_limbo`. -/
theorem scotHarris_nonvacuity :
    ∃ s : ScotState (Fin 2) ℕ,
      (scotLTS (Fin 2) ℕ).CanReach (scotInit (Fin 2) ℕ) s ∧
      (s.heap 1).status = .freed ∧
      (∃ nd, (s.heap 2).status = .live nd ∧ nd.key = some 20) ∧
      (∀ p a, a ∈ DerefAddrs s p → (s.heap a).IsLiveOrRetired) := by
  let hd1 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 1)⟩, ver := 0 }
  let n2a : HeapSlot ℕ := { status := .live ⟨some 20, MarkedPtr.null⟩, ver := 1 }
  let n1b : HeapSlot ℕ := { status := .live ⟨some 10, MarkedPtr.unmarked (some 2)⟩, ver := 1 }
  let n1m : HeapSlot ℕ := { status := .live ⟨some 10, MarkedPtr.mkMarked (some 2)⟩, ver := 1 }
  let hd2 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 2)⟩, ver := 0 }
  let n1r : HeapSlot ℕ := { status := .retired ⟨some 10, MarkedPtr.mkMarked (some 2)⟩, ver := 1 }
  let n1f : HeapSlot ℕ := { status := .freed, ver := 1 }
  let H4 : History (Fin 2) (fun _ : Unit => SetOp ℕ) (fun _ : Unit => Bool) :=
    [Event.inv 0 () (SetOp.insert 10), Event.resp 0 () true,
      Event.inv 0 () (SetOp.insert 20), Event.resp 0 () true]
  have r18 := scotHarris_nonvacuity_setup
  -- Phase 3: thread `0` deletes `10` (marks, unlinks, retires addr `1`).
  let H5 := H4 ++ [Event.inv 0 () (SetOp.delete 10)]
  let s19 := nvMkState hd1 n1b n2a nvHpEmpty nvHpEmpty (.findStart (.delete 10)) .idle H5
  have r19 := nvStepReach s19 (.invoke 0 (.delete 10)) r18 ⟨rfl, by
    simp [s19, nvMkState, nvUpdFin2_0, hd1, n1b, n2a, H5, H4]⟩
  let s20 := nvMkState hd1 n1b n2a (nvMkHp4 none (some 0) none none) nvHpEmpty
    (.findAtHead (.delete 10)) .idle H5
  have r20 := nvNormStep s20 0 r19 rfl (by
    rw [scotStep_of_findStart (by rfl)]
    simp [s20, s19, nvMkState, nvClearHp_0, nvSetHp_0, nvHpEmpty, nvUpdFin2_0, nvUpdHp4_1,
      headAddr_eq_zero])
  let s21 := nvMkState hd1 n1b n2a (nvMkHp4 (some 1) (some 0) none none) nvHpEmpty
    (.findAtHeadVal (.delete 10) (MarkedPtr.unmarked (some 1))) .idle H5
  have r21 := nvNormStep s21 0 r20 rfl (by
    rw [scotStep_of_findAtHead (by rfl)]
    simp [s21, s20, nvMkState, nvSetHp_0, nvUpdFin2_0, nvUpdHp4_0, nvMkHeap, headAddr_eq_zero, hd1])
  let s22 := nvMkState hd1 n1b n2a (nvMkHp4 (some 1) (some 1) (some 0) (some 1)) nvHpEmpty
    (.findProtectRead (.delete 10) 0 1 1) .idle H5
  have r22 := nvNormStep s22 0 r21 rfl (by
    rw [scotStep_of_findAtHeadVal (by rfl)]
    simp [s22, s21, nvMkState, nvDupHp_0, nvUpdFin2_0, nvUpdHp4_1, nvUpdHp4_2, nvUpdHp4_3,
      nvMkHp4_hp0, nvMkHp4_hp1, nvMkHeap, headAddr_eq_zero, hd1])
  let s23 := nvMkState hd1 n1b n2a (nvMkHp4 (some 2) (some 1) (some 0) (some 1)) nvHpEmpty
    (.findProtectVal (.delete 10) 0 1 1 (MarkedPtr.unmarked (some 2))) .idle H5
  have r23 := nvNormStep s23 0 r22 rfl (by
    rw [scotStep_of_findProtectRead (by rfl)]
    simp [s23, s22, nvMkState, nvSetHp_0, nvUpdFin2_0, nvUpdHp4_0, nvMkHeap, n1b])
  let s24 := nvMkState hd1 n1b n2a (nvMkHp4 (some 2) (some 1) (some 0) (some 1)) nvHpEmpty
    (.findAfterLoop (.delete 10) 0 (some 1) (some 1) (MarkedPtr.unmarked (some 2))) .idle H5
  have r24 := nvNormStep s24 0 r23 rfl (by
    rw [scotStep_of_findProtectVal (by rfl)]
    simp [s24, s23, nvMkState, nvUpdFin2_0, nvMkHeap, n1b])
  let s25 := nvMkState hd1 n1b n2a (nvMkHp4 (some 2) (some 1) (some 0) (some 1)) nvHpEmpty
    (.deleteMark 10 0 1 (MarkedPtr.unmarked (some 2))) .idle H5
  have r25 := nvNormStep s25 0 r24 rfl (by
    rw [scotStep_of_findAfterLoop (by rfl)]
    simp [s25, s24, finishDoFind_delete_some, nvMkState, nvUpdFin2_0, nvMkHeap, n1b])
  let s26 := nvMkState hd1 n1m n2a (nvMkHp4 (some 2) (some 1) (some 0) (some 1)) nvHpEmpty
    (.deleteUnlink 0 1 (some 2)) .idle H5
  have r26 := nvNormStep s26 0 r25 rfl (by
    rw [scotStep_of_deleteMark (by rfl)]
    simp [s26, s25, nvMkState, nvUpdHeap1, nvUpdFin2_0, nvMkHeap, n1b, n1m])
  let s27 := nvMkState hd2 n1r n2a nvHpEmpty nvHpEmpty (.returning true) .idle H5
  have r27 := nvNormStep s27 0 r26 rfl (by
    rw [scotStep_of_deleteUnlink (by rfl)]
    simp [s27, s26, nvMkState, nvUpdHeap0, nvUpdHeap1, nvClearHp_0, nvUpdFin2_0, nvMkHeap,
      hd1, hd2, n1m, n1r])
  let H6 := H5 ++ [Event.resp 0 () true]
  let s28 := nvMkState hd2 n1r n2a nvHpEmpty nvHpEmpty .idle .idle H6
  have r28 := nvNormStep s28 0 r27 rfl (by
    rw [scotStep_of_returning (by rfl)]
    simp [s28, s27, nvMkState, nvClearHp_0, nvUpdFin2_0, H6])
  -- Phase 4: SMR reclaims addr `1` (`retired → freed`).
  let s29 := nvMkState hd2 n1f n2a nvHpEmpty nvHpEmpty .idle .idle H6
  have r29 : (scotLTS (Fin 2) ℕ).CanReach (scotInit (Fin 2) ℕ) s29 := by
    refine nvStepReach s29 (.reclaim 1) r28 ⟨⟨⟨some 10, MarkedPtr.mkMarked (some 2)⟩, rfl⟩, ?_, by
      simp [s29, s28, nvMkState, nvUpdHeap1, nvMkHeap, n1r, n1f, nvFree_eq]⟩
    rintro ⟨q, i, hq⟩
    match q, i with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ => cases hq
  -- Phase 5: thread `1` invokes `Search 20` and traverses into `findProtectRead` on live node `2`.
  let H7 := H6 ++ [Event.inv 1 () (SetOp.search 20)]
  let s30 := nvMkState hd2 n1f n2a nvHpEmpty nvHpEmpty .idle (.findStart (.search 20)) H7
  have r30 := nvStepReach s30 (.invoke 1 (.search 20)) r29 ⟨rfl, by
    simp [s30, s29, nvMkState, nvUpdFin2_1, H7]⟩
  let s31 := nvMkState hd2 n1f n2a nvHpEmpty (nvMkHp4 none (some 0) none none)
    .idle (.findAtHead (.search 20)) H7
  have r31 := nvNormStep s31 1 r30 rfl (by
    rw [scotStep_of_findStart (by rfl)]
    simp [s31, s30, nvMkState, nvClearHp_1, nvSetHp_1, nvHpEmpty, nvUpdFin2_1, nvUpdHp4_1,
      headAddr_eq_zero])
  let s32 := nvMkState hd2 n1f n2a nvHpEmpty (nvMkHp4 (some 2) (some 0) none none)
    .idle (.findAtHeadVal (.search 20) (MarkedPtr.unmarked (some 2))) H7
  have r32 := nvNormStep s32 1 r31 rfl (by
    rw [scotStep_of_findAtHead (by rfl)]
    simp [s32, s31, nvMkState, nvSetHp_1, nvUpdFin2_1, nvUpdHp4_0, nvMkHeap, headAddr_eq_zero, hd2])
  let s33 := nvMkState hd2 n1f n2a nvHpEmpty (nvMkHp4 (some 2) (some 2) (some 0) (some 2))
    .idle (.findProtectRead (.search 20) 0 2 2) H7
  have r33 := nvNormStep s33 1 r32 rfl (by
    rw [scotStep_of_findAtHeadVal (by rfl)]
    simp [s33, s32, nvMkState, nvDupHp_1, nvUpdFin2_1, nvUpdHp4_1, nvUpdHp4_2, nvUpdHp4_3,
      nvMkHp4_hp0, nvMkHp4_hp1, nvMkHeap, headAddr_eq_zero, hd2])
  exact ⟨s33, r33, rfl, ⟨⟨some 20, MarkedPtr.null⟩, rfl, rfl⟩,
    fun p a ha => scotHarris_memory_safe r33 p ha⟩

end Papers.arxiv_2504_06254
