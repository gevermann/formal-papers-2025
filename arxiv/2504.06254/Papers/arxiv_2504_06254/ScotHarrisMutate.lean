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

public import Papers.arxiv_2504_06254.ScotHarrisStep
import Mathlib.Data.List.Nodup

/-!
# SCOT for Harris' Linked List: Mutating Step Invariant Preservation

Proves preservation of `ScotInv` across the five heap-mutating transitions of `scotStep`
(`findRetireLoop`, chain-unlinking `CAS` in `findAfterLoop`, `insertCAS` success, `deleteMark`
success, and `deleteUnlink` success) for `arXiv:2504.06254` (Fig. 2 `alg:harris` and Fig. 4
`alg:scotlist`).

## Main results

* `Papers.arxiv_2504_06254.scotInv_step_retireLoop`
* `Papers.arxiv_2504_06254.scotInv_step_unlinkChain`
* `Papers.arxiv_2504_06254.scotInv_step_insertCAS_ok`
* `Papers.arxiv_2504_06254.scotInv_step_deleteMark_ok`
* `Papers.arxiv_2504_06254.scotInv_step_deleteUnlink_ok`
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib

universe u

/-- `ScotInv` is preserved across a `.findRetireLoop` retirement step. -/
theorem scotInv_step_retireLoop {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    (inv : ScotInvData s spine retChains) {p : P} {op : OpKind K} {prev : ℕ}
    {curr : Option ℕ} {nextPtr : MarkedPtr} {walk : ℕ}
    (htp : s.threads p = .findRetireLoop op prev curr nextPtr walk) :
    ScotInv (scotStep s p).1 := by
  obtain ⟨hprot2, hlt_prev, hcurr, hchain, hnd_rc⟩ :=
    (threadInv_of_findRetireLoop htp).mp (inv.thread_inv p)
  have hwalk_in_rc : walk ∈ retChains p := by
    cases hrc : retChains p with
    | nil => rw [hrc] at hchain; exact False.elim hchain
    | cons w rest =>
      rw [hrc] at hchain
      cases rest with
      | nil => rw [hchain.1]; exact List.mem_cons_self
      | cons _ _ => rw [hchain.1]; exact List.mem_cons_self
  have hwalk_not_sp : walk ∉ spine := inv.ret_not_spine p walk hwalk_in_rc
  have hwalk_not_hd : walk ≠ headAddr := fun h => by
    subst h
    cases spine with
    | nil => exact False.elim inv.valid_spine
    | cons a rest => obtain ⟨rfl, _⟩ := inv.valid_spine; exact hwalk_not_sp List.mem_cons_self
  have hwalk_not_ins : ∀ q k, ¬ OwnsInsert (s.threads q) walk k := fun q k hq =>
    inv.insert_not_ret q p walk k hq hwalk_in_rc
  have hwalk_not_other_rc : ∀ q, q ≠ p → walk ∉ retChains q := fun q hqp hmem =>
    inv.ret_disj p q walk hqp.symm hwalk_in_rc hmem
  -- Helper: retiring `walk` transitions `walk` from `.live` (marked) to `.retired` (marked),
  -- preserving `ScotInvData` with `retChains' := Function.update retChains p tail`.
  have hret_step : ∀ (nd_w : ListNode K) (tail : List ℕ),
      (s.heap walk).status = .live nd_w → nd_w.next.marked = true →
      retChains p = walk :: tail →
      (∀ q, q ≠ p → ThreadInv { s with heap := Function.update s.heap walk (s.heap walk).retire }
        spine (Function.update retChains p tail) q) ∧
      (∀ a nd, (Function.update s.heap walk (s.heap walk).retire a).status = .live nd →
        a ∈ spine ∨ (∃ q k, OwnsInsert (s.threads q) a k) ∨
        (∃ q, a ∈ Function.update retChains p tail q)) := by
    intro nd_w tail hlive_w hmk_w hrc_eq
    have hwalk_not_tail : walk ∉ tail := (List.nodup_cons.mp (hrc_eq ▸ hnd_rc)).1
    have hret_w :
        (Function.update s.heap walk (s.heap walk).retire walk).status = .retired nd_w := by
      rw [Function.update_self, HeapSlot.retire_status_of_live hlive_w]
    constructor
    · intro q hqp
      refine threadInv_frame_other (inv.thread_inv q) rfl rfl
        (Function.update_of_ne hqp _ _) (fun _ h => h)
        (fun a hlr _ => by
          by_cases haw : a = walk
          · subst haw
            dsimp only
            rw [Function.update_self]
            refine ⟨⟨nd_w, Or.inr (HeapSlot.retire_status_of_live hlive_w)⟩,
              HeapSlot.retire_keyOrNone _, fun _ => HeapSlot.retire_nextOrNull _⟩
          · dsimp only
            rw [Function.update_of_ne haw]
            exact ⟨hlr, rfl, fun _ => rfl⟩)
        (fun k a hq => by
          have haw : a ≠ walk := fun h => hwalk_not_ins q k (h ▸ hq)
          simp [Function.update_of_ne haw])
        (fun a ha => by
          have haw : a ≠ walk := fun h => hwalk_not_other_rc q hqp (h ▸ ha)
          simp [Function.update_of_ne haw])
        (fun pn tgt _ _ hmp hmem =>
          (hmp hmem).congr_of_spine inv.valid_spine hmem fun x hx nd hnd _ => by
            have hxw : x ≠ walk := fun h => hwalk_not_sp (h ▸ hx)
            simp [Function.update_of_ne hxw, hnd])
    · intro a nd hlive
      by_cases haw : a = walk
      · subst haw; rw [hret_w] at hlive; cases hlive
      · simp only [Function.update_of_ne haw] at hlive
        rcases inv.live_partition a nd hlive with h1 | h2 | ⟨q, h3⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · by_cases hqp : q = p
          · subst hqp
            rw [hrc_eq] at h3
            rcases List.mem_cons.mp h3 with rfl | hmem
            · exact False.elim (haw rfl)
            · exact Or.inr (Or.inr ⟨q, by simp [Function.update_self, hmem]⟩)
          · exact Or.inr (Or.inr ⟨q, by simp [Function.update_of_ne hqp, h3]⟩)
  cases hrc_eq : retChains p with
  | nil => rw [hrc_eq] at hchain; exact False.elim hchain
  | cons w rest =>
    rw [hrc_eq] at hchain hnd_rc
    cases rest with
    | nil =>
      obtain ⟨hw_eq, nd_w, hlive_w, hnext_w⟩ := hchain
      subst w
      have hnxt_eq : (s.heap walk).nextOrNull.addr = curr := by
        rw [HeapSlot.nextOrNull_of_live hlive_w, hnext_w]; rfl
      rw [scotStep_of_findRetireLoop htp]
      dsimp only
      rw [hnxt_eq]
      simp only [↓reduceIte]
      obtain ⟨hother_q, hlive_part⟩ := hret_step nd_w [] hlive_w (by rw [hnext_w]; rfl) hrc_eq
      let sRet : ScotState P K :=
        { s with heap := Function.update s.heap walk (s.heap walk).retire }
      have hprot_ret : ∀ slot a, ProtectedNode s p slot a → ProtectedNode sRet p slot a := by
        intro slot a ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        by_cases haw : a = walk
        · subst a
          exact ⟨nd_w, Or.inr (by
            dsimp only [sRet]; rw [Function.update_self, HeapSlot.retire_status_of_live hlive_w])⟩
        · simpa [sRet, Function.update_of_ne haw] using h2
      have hkey_ret : ∀ a, (sRet.heap a).keyOrNone = (s.heap a).keyOrNone := by
        intro a
        by_cases haw : a = walk
        · subst a
          dsimp only [sRet]; rw [Function.update_self, HeapSlot.retire_keyOrNone]
        · simp [sRet, Function.update_of_ne haw]
      have hinv_sRet_after :
          ScotInvData
            { sRet with
              threads := Function.update sRet.threads p (.findStart op) }
            spine (Function.update retChains p []) := by
        have hown_iff : ∀ a k, OwnsInsert (.findStart op) a k ↔
            OwnsInsert (s.threads p) a k := fun a k => by
          rw [htp]
          exact (ownsInsert_opKind_eq op a k).2.2.2.2.2.2 prev curr nextPtr walk
        have hown_all : ∀ q a k,
            OwnsInsert (Function.update s.threads p (.findStart op) q) a k ↔
              OwnsInsert (s.threads q) a k := by
          intro q a k
          by_cases hqp : q = p
          · subst q; simp only [Function.update_self]; exact hown_iff a k
          · simp only [Function.update_of_ne hqp]
        refine
          { head_live := by
              obtain ⟨nxt, hhd⟩ := inv.head_live
              exact ⟨nxt, by simp [sRet, Function.update_of_ne hwalk_not_hd.symm, hhd]⟩
            valid_spine := inv.valid_spine.congr_heap fun a ha => by
              have hne : a ≠ walk := fun h => hwalk_not_sp (h ▸ ha)
              simp [sRet, Function.update_of_ne hne]
            sorted_spine := inv.sorted_spine.congr_keys fun a _ => hkey_ret a
            spine_keys_some := fun a ha hne_hd => by
              rw [hkey_ret a]; exact inv.spine_keys_some a ha hne_hd
            retired_marked := fun a nd hret => by
              by_cases haw : a = walk
              · subst a
                dsimp only [sRet] at hret
                rw [Function.update_self, HeapSlot.retire_status_of_live hlive_w] at hret
                have heq := SlotStatus.retired.inj hret
                rw [← heq, hnext_w]; rfl
              · simp only [sRet, Function.update_of_ne haw] at hret
                exact inv.retired_marked a nd hret
            live_partition := fun a nd hlive => by
              rcases hlive_part a nd hlive with h1 | ⟨q, k, h2⟩ | h3
              · exact Or.inl h1
              · exact Or.inr (Or.inl ⟨q, k, (hown_all q a k).mpr h2⟩)
              · exact Or.inr (Or.inr h3)
            insert_live := fun q a k hq => by
              have hq' := (hown_all q a k).mp hq
              have haw : a ≠ walk := fun h => hwalk_not_ins q k (h ▸ hq')
              simpa [sRet, Function.update_of_ne haw] using inv.insert_live q a k hq'
            insert_not_spine := fun q a k hq =>
              inv.insert_not_spine q a k ((hown_all q a k).mp hq)
            insert_not_ret := fun q r a k hq => by
              have hq' := (hown_all q a k).mp hq
              by_cases hrp : r = p
              · subst r; simp [Function.update_self]
              · simp only [Function.update_of_ne hrp]
                exact inv.insert_not_ret q r a k hq'
            insert_uniq := fun q₁ q₂ a k₁ k₂ h₁ h₂ =>
              inv.insert_uniq q₁ q₂ a k₁ k₂ ((hown_all q₁ a k₁).mp h₁) ((hown_all q₂ a k₂).mp h₂)
            ret_not_spine := fun q a ha => by
              by_cases hqp : q = p
              · subst q; simp [Function.update_self] at ha
              · simp only [Function.update_of_ne hqp] at ha
                exact inv.ret_not_spine q a ha
            ret_disj := fun q₁ q₂ a hne ha => by
              by_cases hq₁ : q₁ = p
              · subst q₁; simp [Function.update_self] at ha
              · simp only [Function.update_of_ne hq₁] at ha
                by_cases hq₂ : q₂ = p
                · subst q₂; simp [Function.update_self]
                · simp only [Function.update_of_ne hq₂]
                  exact inv.ret_disj q₁ q₂ a hne ha
            thread_inv := fun q => by
              by_cases hqp : q = p
              · subst q
                rw [threadInv_of_findStart (Function.update_self p _ sRet.threads)]
                exact Function.update_self p [] retChains
              · exact threadInv_frame_other (hother_q q hqp)
                  (Function.update_of_ne hqp _ _) rfl rfl
                  (fun a ha => (notInsertOwned_update_same hown_iff a).mpr ha)
                  (fun _ hlr _ => ⟨hlr, rfl, fun _ => rfl⟩)
                  (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ hmp => hmp) }
      have heq_fin : finishDoFind sRet p op prev curr nextPtr =
          finishDoFind
            { sRet with threads := Function.update sRet.threads p (.findStart op) }
            p op prev curr nextPtr := by
        cases op with
        | search k =>
          rw [finishDoFind_search, finishDoFind_search]; simp [Function.update_idem]
        | insert k newNode =>
          rw [finishDoFind_insert, finishDoFind_insert]; simp [Function.update_idem]
        | delete k =>
          cases curr with
          | none =>
            rw [finishDoFind_delete_none, finishDoFind_delete_none]; simp [Function.update_idem]
          | some c =>
            rw [finishDoFind_delete_some, finishDoFind_delete_some]
            by_cases hf : (sRet.heap c).keyOrNone = some k
            · simp [hf, Function.update_idem]
            · simp [hf, Function.update_idem]
      rw [heq_fin]
      refine ⟨spine, Function.update retChains p [],
        scotInv_finishDoFind hinv_sRet_after (fun a k => by simp only [Function.update_self])
          (Function.update_self p [] retChains) ?_ ?_ ?_⟩
      · have hp2' := hprot_ret hp2 prev hprot2
        exact ⟨hp2'.1, hp2'.2.1, (notInsertOwned_update_same (fun a k => by
          rw [htp]
          exact (ownsInsert_opKind_eq op a k).2.2.2.2.2.2
            prev curr nextPtr walk) prev).mpr hp2'.2.2⟩
      · simpa only [hkey_ret prev] using hlt_prev
      · intro c hc
        obtain ⟨hp1_c, hnlt_c, hnm⟩ := hcurr c hc
        have hp1' := hprot_ret hp1 c hp1_c
        exact ⟨⟨hp1'.1, hp1'.2.1, (notInsertOwned_update_same (fun a k => by
          rw [htp]
          exact (ownsInsert_opKind_eq op a k).2.2.2.2.2.2
            prev curr nextPtr walk) c).mpr hp1'.2.2⟩,
          by simpa only [hkey_ret c] using hnlt_c, hnm⟩
    | cons w' tail' =>
      obtain ⟨hw_eq, hne_w'c, ⟨nd_w, hlive_w, hnext_w⟩, hchain_rest⟩ := hchain
      subst w
      have hnxt_eq : (s.heap walk).nextOrNull.addr = some w' := by
        rw [HeapSlot.nextOrNull_of_live hlive_w, hnext_w]; rfl
      rw [scotStep_of_findRetireLoop htp]
      dsimp only
      rw [hnxt_eq]
      simp only [hne_w'c, ↓reduceIte]
      obtain ⟨hother_q, hlive_part⟩ :=
        hret_step nd_w (w' :: tail') hlive_w (by rw [hnext_w]; rfl) hrc_eq
      obtain ⟨hw_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd_rc
      have hown_iff : ∀ a k, OwnsInsert (.findRetireLoop op prev curr nextPtr w') a k ↔
          OwnsInsert (s.threads p) a k := fun a k => by
        rw [htp]
        exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.2 prev curr nextPtr w').symm.trans
          ((ownsInsert_opKind_eq op a k).2.2.2.2.2.2 prev curr nextPtr walk)
      have hown_all : ∀ q a k,
          OwnsInsert (Function.update s.threads p (.findRetireLoop op prev curr nextPtr w') q) a k ↔
            OwnsInsert (s.threads q) a k := by
        intro q a k
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]; exact hown_iff a k
        · simp only [Function.update_of_ne hqp]
      have hkey_ret : ∀ a, (Function.update s.heap walk (s.heap walk).retire a).keyOrNone =
          (s.heap a).keyOrNone := by
        intro a
        by_cases haw : a = walk
        · subst a; rw [Function.update_self, HeapSlot.retire_keyOrNone]
        · simp [Function.update_of_ne haw]
      refine ⟨spine, Function.update retChains p (w' :: tail'),
        { head_live := by
            obtain ⟨nxt, hhd⟩ := inv.head_live
            exact ⟨nxt, by simp [Function.update_of_ne hwalk_not_hd.symm, hhd]⟩
          valid_spine := inv.valid_spine.congr_heap fun a ha => by
            have hne : a ≠ walk := fun h => hwalk_not_sp (h ▸ ha)
            simp [Function.update_of_ne hne]
          sorted_spine := inv.sorted_spine.congr_keys fun a _ => hkey_ret a
          spine_keys_some := fun a ha hne_hd => by
            rw [hkey_ret a]; exact inv.spine_keys_some a ha hne_hd
          retired_marked := fun a nd hret => by
            by_cases haw : a = walk
            · subst a
              dsimp only at hret
              rw [Function.update_self, HeapSlot.retire_status_of_live hlive_w] at hret
              have heq := SlotStatus.retired.inj hret
              rw [← heq, hnext_w]; rfl
            · simp only [Function.update_of_ne haw] at hret
              exact inv.retired_marked a nd hret
          live_partition := fun a nd hlive => by
            rcases hlive_part a nd hlive with h1 | ⟨q, k, h2⟩ | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl ⟨q, k, (hown_all q a k).mpr h2⟩)
            · exact Or.inr (Or.inr h3)
          insert_live := fun q a k hq => by
            have hq' := (hown_all q a k).mp hq
            have haw : a ≠ walk := fun h => hwalk_not_ins q k (h ▸ hq')
            simpa [Function.update_of_ne haw] using inv.insert_live q a k hq'
          insert_not_spine := fun q a k hq =>
            inv.insert_not_spine q a k ((hown_all q a k).mp hq)
          insert_not_ret := fun q r a k hq => by
            have hq' := (hown_all q a k).mp hq
            by_cases hrp : r = p
            · subst r
              simp only [Function.update_self]
              intro hmem
              exact inv.insert_not_ret q p a k hq'
                (by rw [hrc_eq]; exact List.mem_cons_of_mem _ hmem)
            · simp only [Function.update_of_ne hrp]
              exact inv.insert_not_ret q r a k hq'
          insert_uniq := fun q₁ q₂ a k₁ k₂ h₁ h₂ =>
            inv.insert_uniq q₁ q₂ a k₁ k₂ ((hown_all q₁ a k₁).mp h₁) ((hown_all q₂ a k₂).mp h₂)
          ret_not_spine := fun q a ha => by
            by_cases hqp : q = p
            · subst q
              simp only [Function.update_self] at ha
              exact inv.ret_not_spine p a (by rw [hrc_eq]; exact List.mem_cons_of_mem _ ha)
            · simp only [Function.update_of_ne hqp] at ha
              exact inv.ret_not_spine q a ha
          ret_disj := fun q₁ q₂ a hne ha => by
            by_cases hq₁ : q₁ = p
            · subst q₁
              simp only [Function.update_self] at ha
              simp only [Function.update_of_ne hne.symm]
              exact inv.ret_disj p q₂ a hne (by rw [hrc_eq]; exact List.mem_cons_of_mem _ ha)
            · simp only [Function.update_of_ne hq₁] at ha
              by_cases hq₂ : q₂ = p
              · subst q₂
                simp only [Function.update_self]
                intro hmem
                exact inv.ret_disj q₁ p a hne ha (by rw [hrc_eq]; exact List.mem_cons_of_mem _ hmem)
              · simp only [Function.update_of_ne hq₂]
                exact inv.ret_disj q₁ q₂ a hne ha
          thread_inv := fun q => by
            by_cases hqp : q = p
            · subst q
              rw [threadInv_of_findRetireLoop (Function.update_self p _ s.threads)]
              simp only [Function.update_self]
              have hprot_ret : ∀ slot a, ProtectedNode s p slot a →
                  ProtectedNode
                    { s with
                      heap := Function.update s.heap walk (s.heap walk).retire
                      threads := Function.update s.threads p
                        (.findRetireLoop op prev curr nextPtr w') }
                    p slot a := by
                intro slot a ⟨h1, h2, h3⟩
                refine ⟨h1, ?_, (notInsertOwned_update_same hown_iff a).mpr h3⟩
                by_cases haw : a = walk
                · subst a
                  exact ⟨nd_w, Or.inr (by
                    dsimp only
                    rw [Function.update_self, HeapSlot.retire_status_of_live hlive_w])⟩
                · simpa [Function.update_of_ne haw] using h2
              refine ⟨hprot_ret hp2 prev hprot2,
                by rw [hkey_ret prev]; exact hlt_prev, ?_, ?_, hnd_rest⟩
              · intro c hc
                obtain ⟨hp1_c, hnlt_c, hnm⟩ := hcurr c hc
                exact ⟨hprot_ret hp1 c hp1_c, by rw [hkey_ret c]; exact hnlt_c, hnm⟩
              · exact hchain_rest.congr_heap fun a ha => by
                  have haw : a ≠ walk := fun h => hw_not_rest (h ▸ ha)
                  simp [Function.update_of_ne haw]
            · exact threadInv_frame_other (hother_q q hqp)
                (Function.update_of_ne hqp _ _) rfl rfl
                (fun a ha => (notInsertOwned_update_same hown_iff a).mpr ha)
                (fun _ hlr _ => ⟨hlr, rfl, fun _ => rfl⟩)
                (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ hmp => hmp) }⟩

/-- `ScotInv` is preserved across a successful chain-unlinking `CAS` in `.findAfterLoop`. -/
theorem scotInv_step_unlinkChain {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    (inv : ScotInvData s spine retChains) {p : P} {op : OpKind K} {prev pn : ℕ}
    {curr : Option ℕ} {nextPtr : MarkedPtr}
    (htp : s.threads p = .findAfterLoop op prev (some pn) curr nextPtr)
    (hne : some pn ≠ curr)
    (hcas : (s.heap prev).nextOrNull = MarkedPtr.unmarked (some pn)) :
    ScotInv { s with
      heap := Function.update s.heap prev ((s.heap prev).setNext (MarkedPtr.unmarked curr))
      threads := Function.update s.threads p (.findRetireLoop op prev curr nextPtr pn) } := by
  obtain ⟨hp2, hlt_prev, hcurr, _, hsome, hret_p⟩ :=
    (threadInv_of_findAfterLoop htp).mp (inv.thread_inv p)
  obtain ⟨hp3, hmp_pn⟩ := hsome pn rfl
  -- Step 1: `prev` is unmarked and not Insert-owned → `prev ∈ spine`!
  have hunm_prev : (s.heap prev).nextOrNull.marked = false := by rw [hcas]; rfl
  obtain ⟨hprev_sp, nd_p, hlive_p, hnm_p⟩ :=
    inv.unmarked_mem_spine hp2.2.1 hp2.2.2 hunm_prev
  have hnext_p : nd_p.next = MarkedPtr.unmarked (some pn) := by
    rw [HeapSlot.nextOrNull_of_live hlive_p] at hcas; exact hcas
  -- Step 2: split `spine = pref ++ [prev] ++ tail` and `tail = seg ++ suf` via `MarkedPath`.
  obtain ⟨pref, tail, nd_p', hsp_eq, hlive_p', htail_sp⟩ := inv.valid_spine.split_at hprev_sp
  have heq_ndp : nd_p' = nd_p := SlotStatus.live.inj (hlive_p'.symm.trans hlive_p)
  subst heq_ndp
  rw [hnext_p] at htail_sp
  have hnodup_sp : spine.Nodup := inv.sorted_spine.nodup
  have hnodup_tail : tail.Nodup := by
    rw [hsp_eq] at hnodup_sp
    exact (List.nodup_append.mp hnodup_sp).2.1
  have hpn_sp : pn ∈ spine := inv.valid_spine.next_mem hprev_sp hlive_p (by rw [hnext_p]; rfl)
  obtain ⟨seg, suf, htail_eq, hsuf_sp, hseg_m, hrc_fn⟩ :=
    (hmp_pn hpn_sp).split_validSpine htail_sp hnodup_tail
  have hrc_seg : RetireChain s.heap pn curr seg := hrc_fn hne
  have hsp_full : spine = pref ++ [prev] ++ seg ++ suf := by
    rw [hsp_eq, htail_eq]; simp [List.append_assoc]
  have hnodup_full : (pref ++ [prev] ++ seg ++ suf).Nodup := hsp_full ▸ hnodup_sp
  have hprev_notin_pref : prev ∉ pref := by
    have h1 := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnodup_full).1).1)
    exact fun h => h1.2.2 prev h prev List.mem_cons_self rfl
  have hprev_notin_suf : prev ∉ suf := by
    have h1 := List.nodup_append.mp hnodup_full
    exact fun h => h1.2.2 prev (by simp) prev h rfl
  have hprev_notin_seg : prev ∉ seg := by
    have h1 := List.nodup_append.mp (List.nodup_append.mp hnodup_full).1
    exact fun h => h1.2.2 prev (by simp) prev h rfl
  have hnodup_seg : seg.Nodup := by
    have h1 := List.nodup_append.mp (List.nodup_append.mp hnodup_full).1
    exact h1.2.1
  have hseg_disj_new : ∀ a ∈ seg, a ∉ pref ++ [prev] ++ suf := by
    intro a ha hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (h1 | rfl) | h2
    · have hd := List.nodup_append.mp (List.nodup_append.mp hnodup_full).1
      exact hd.2.2 a (by simp [h1]) a ha rfl
    · exact hprev_notin_seg ha
    · have hd := List.nodup_append.mp hnodup_full
      exact hd.2.2 a (by simp [ha]) a h2 rfl
  -- Step 3: construct `ScotInvData` with `spine' = pref ++ [prev] ++ suf`, `retChains' p = seg`!
  let heap' := Function.update s.heap prev ((s.heap prev).setNext (MarkedPtr.unmarked curr))
  let spine' := pref ++ [prev] ++ suf
  let retChains' := Function.update retChains p seg
  have hown_iff : ∀ a k, OwnsInsert (.findRetireLoop op prev curr nextPtr pn) a k ↔
      OwnsInsert (s.threads p) a k := fun a k => by
    rw [htp]
    exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.2 prev curr nextPtr pn).symm.trans
      ((ownsInsert_opKind_eq op a k).2.2.2.2.2.1 prev (some pn) curr nextPtr)
  have hown_all : ∀ q a k,
      OwnsInsert (Function.update s.threads p (.findRetireLoop op prev curr nextPtr pn) q) a k ↔
        OwnsInsert (s.threads q) a k := by
    intro q a k
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self]; exact hown_iff a k
    · simp only [Function.update_of_ne hqp]
  have hkey_eq : ∀ a, (heap' a).keyOrNone = (s.heap a).keyOrNone := by
    intro a
    by_cases hap : a = prev
    · subst hap; dsimp only [heap']; rw [Function.update_self, HeapSlot.setNext_keyOrNone]
    · simp [heap', Function.update_of_ne hap]
  have hsp'_sub : ∀ a ∈ spine', a ∈ spine := by
    intro a ha
    rw [hsp_full]
    simp only [spine', List.mem_append, List.mem_singleton] at ha ⊢
    rcases ha with (h1 | rfl) | h2
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inr h2
  have hvalid' : ValidSpine heap' (some headAddr) spine' :=
    ValidSpine.excise_after (hsp_full ▸ inv.valid_spine) hlive_p hsuf_sp
      hprev_notin_pref hprev_notin_suf
  have hsorted' : SortedSpine heap' spine' := by
    have hs1 : SortedSpine s.heap (pref ++ [prev] ++ seg ++ suf) := hsp_full ▸ inv.sorted_spine
    have hs2 : SortedSpine s.heap spine' :=
      SortedSpine.excise (pref := pref ++ [prev]) (seg := seg) (suf := suf) hs1
    exact hs2.congr_keys fun a _ => hkey_eq a
  have hprev_not_ins : ∀ q k, ¬ OwnsInsert (s.threads q) prev k := fun q k hq =>
    inv.insert_not_spine q prev k hq hprev_sp
  have hprev_not_rc : ∀ q, prev ∉ retChains q := fun q hm => inv.ret_not_spine q prev hm hprev_sp
  have hhl_pres : ∀ a, (s.heap a).IsLiveOrRetired → NotInsertOwned s.threads a →
      (heap' a).IsLiveOrRetired ∧ (heap' a).keyOrNone = (s.heap a).keyOrNone ∧
      ((s.heap a).nextOrNull.marked = true → (heap' a).nextOrNull = (s.heap a).nextOrNull) := by
    intro a hlr _
    by_cases hap : a = prev
    · subst a
      refine ⟨⟨{ nd_p' with next := MarkedPtr.unmarked curr },
        Or.inl (by
          dsimp only [heap']; rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_p])⟩,
        hkey_eq prev, fun hm => by rw [hunm_prev] at hm; cases hm⟩
    · dsimp only [heap']
      rw [Function.update_of_ne hap]
      exact ⟨hlr, rfl, fun _ => rfl⟩
  refine ⟨spine', retChains',
    { head_live := by
        by_cases hhp : headAddr = prev
        · subst hhp
          obtain ⟨_, hhd⟩ := inv.head_live
          refine ⟨curr, ?_⟩
          dsimp only; rw [Function.update_self, HeapSlot.setNext_status_of_live hhd]
        · obtain ⟨nxt, hhd⟩ := inv.head_live
          exact ⟨nxt, by simp [Function.update_of_ne hhp, hhd]⟩
      valid_spine := hvalid'
      sorted_spine := hsorted'
      spine_keys_some := fun a ha hne_hd => by
        rw [hkey_eq a]; exact inv.spine_keys_some a (hsp'_sub a ha) hne_hd
      retired_marked := fun a nd hret => by
        by_cases hap : a = prev
        · subst a
          dsimp only at hret
          rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_p] at hret
          cases hret
        · simp only [Function.update_of_ne hap] at hret
          exact inv.retired_marked a nd hret
      live_partition := fun a nd hlive => by
        by_cases hap : a = prev
        · subst a; exact Or.inl (by simp [spine'])
        · simp only [Function.update_of_ne hap] at hlive
          rcases inv.live_partition a nd hlive with h1 | ⟨q, k, h2⟩ | ⟨q, h3⟩
          · rw [hsp_full] at h1
            simp only [List.mem_append, List.mem_singleton] at h1
            rcases h1 with ((h1a | rfl) | h1b) | h1c
            · exact Or.inl (by simp [spine', h1a])
            · exact Or.inl (by simp [spine'])
            · exact Or.inr (Or.inr ⟨p, by simp [retChains', Function.update_self, h1b]⟩)
            · exact Or.inl (by simp [spine', h1c])
          · exact Or.inr (Or.inl ⟨q, k, (hown_all q a k).mpr h2⟩)
          · have hqp : q ≠ p := fun h => by subst q; rw [hret_p] at h3; cases h3
            exact Or.inr (Or.inr ⟨q, by simp [retChains', Function.update_of_ne hqp, h3]⟩)
      insert_live := fun q a k hq => by
        have hq' := (hown_all q a k).mp hq
        have hap : a ≠ prev := fun h => hprev_not_ins q k (h ▸ hq')
        simpa [Function.update_of_ne hap] using inv.insert_live q a k hq'
      insert_not_spine := fun q a k hq ha =>
        inv.insert_not_spine q a k ((hown_all q a k).mp hq) (hsp'_sub a ha)
      insert_not_ret := fun q r a k hq => by
        have hq' := (hown_all q a k).mp hq
        by_cases hrp : r = p
        · subst r
          simp only [retChains', Function.update_self]
          intro hmem
          exact inv.insert_not_spine q a k hq' (by rw [hsp_full]; simp [hmem])
        · simp only [retChains', Function.update_of_ne hrp]
          exact inv.insert_not_ret q r a k hq'
      insert_uniq := fun q₁ q₂ a k₁ k₂ h₁ h₂ =>
        inv.insert_uniq q₁ q₂ a k₁ k₂ ((hown_all q₁ a k₁).mp h₁) ((hown_all q₂ a k₂).mp h₂)
      ret_not_spine := fun q a ha => by
        by_cases hqp : q = p
        · subst q; simp only [retChains', Function.update_self] at ha
          exact hseg_disj_new a ha
        · simp only [retChains', Function.update_of_ne hqp] at ha
          exact fun hmem => inv.ret_not_spine q a ha (hsp'_sub a hmem)
      ret_disj := fun q₁ q₂ a hne_q ha => by
        by_cases hq₁ : q₁ = p
        · subst q₁
          simp only [retChains', Function.update_self] at ha
          simp only [retChains', Function.update_of_ne hne_q.symm]
          intro hm2
          exact inv.ret_not_spine q₂ a hm2 (by rw [hsp_full]; simp [ha])
        · simp only [retChains', Function.update_of_ne hq₁] at ha
          by_cases hq₂ : q₂ = p
          · subst q₂
            simp only [retChains', Function.update_self]
            intro hm2
            exact inv.ret_not_spine q₁ a ha (by rw [hsp_full]; simp [hm2])
          · simp only [retChains', Function.update_of_ne hq₂]
            exact inv.ret_disj q₁ q₂ a hne_q ha
      thread_inv := fun q => by
        by_cases hqp : q = p
        · subst q
          rw [threadInv_of_findRetireLoop (Function.update_self p _ s.threads)]
          simp only [retChains', Function.update_self]
          refine ⟨⟨hp2.1, (hhl_pres prev hp2.2.1 hp2.2.2).1,
            (notInsertOwned_update_same hown_iff prev).mpr hp2.2.2⟩,
            by
              have h := hkey_eq prev
              dsimp only [heap'] at h
              rw [Function.update_self] at h
              rw [h]
              exact hlt_prev, ?_, ?_, hnodup_seg⟩
          · intro c hc
            obtain ⟨hp1_c, hnlt_c, hnm⟩ := hcurr c hc
            exact ⟨⟨hp1_c.1, (hhl_pres c hp1_c.2.1 hp1_c.2.2).1,
              (notInsertOwned_update_same hown_iff c).mpr hp1_c.2.2⟩,
              by rw [hkey_eq c]; exact hnlt_c, hnm⟩
          · exact hrc_seg.congr_heap fun a ha => by
              have hap : a ≠ prev := fun h => hprev_notin_seg (h ▸ ha)
              simp [Function.update_of_ne hap]
        · exact threadInv_frame_other (inv.thread_inv q)
            (Function.update_of_ne hqp _ _) rfl (Function.update_of_ne hqp _ _)
            (fun a ha => (notInsertOwned_update_same hown_iff a).mpr ha)
            hhl_pres
            (fun k a hq => by
              have hap : a ≠ prev := fun h => hprev_not_ins q k (h ▸ hq)
              simp [Function.update_of_ne hap])
            (fun a ha => by
              have hap : a ≠ prev := fun h => hprev_not_rc q (h ▸ ha)
              simp [Function.update_of_ne hap])
            (fun pn' tgt' _ _ hmp hmem =>
              MarkedPath.preserve_excise (hsp_full ▸ inv.valid_spine) hnodup_full
                hlive_p hnm_p hmem (hmp (hsp'_sub pn' hmem)) fun x hx => by
                  have hxp : x ≠ prev := fun h => hx (by simp [h])
                  simp [Function.update_of_ne hxp]) }⟩

/-- `ScotInv` is preserved across a successful `Insert` `CAS`. -/
theorem scotInv_step_insertCAS_ok {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    (inv : ScotInvData s spine retChains) {p : P} {k : K} {newNode prev : ℕ} {curr : Option ℕ}
    (htp : s.threads p = .insertCAS k newNode prev curr)
    (hcas : (s.heap prev).nextOrNull = MarkedPtr.unmarked curr) :
    ScotInv { s with
      heap := Function.update s.heap prev
        ((s.heap prev).setNext (MarkedPtr.unmarked (some newNode)))
      hp := clearHp s.hp p
      threads := Function.update s.threads p (.returning true) } := by
  obtain ⟨hp2, hlt_prev, hcurr, hlive_n, hret_p⟩ :=
    (threadInv_of_insertCAS htp).mp (inv.thread_inv p)
  have hown_self : OwnsInsert (s.threads p) newNode k := by rw [htp]; exact ⟨rfl, rfl⟩
  have hnew_not_sp : newNode ∉ spine := inv.insert_not_spine p newNode k hown_self
  have hnew_not_rc : ∀ q, newNode ∉ retChains q :=
    fun q => inv.insert_not_ret p q newNode k hown_self
  have hunm_prev : (s.heap prev).nextOrNull.marked = false := by rw [hcas]; rfl
  obtain ⟨hprev_sp, nd_p, hlive_p, hnm_p⟩ := inv.unmarked_mem_spine hp2.2.1 hp2.2.2 hunm_prev
  have hnext_p : nd_p.next = MarkedPtr.unmarked curr := by
    rw [HeapSlot.nextOrNull_of_live hlive_p] at hcas; exact hcas
  obtain ⟨pref, suf, nd_p', hsp_eq, hlive_p', hsuf_sp⟩ := inv.valid_spine.split_at hprev_sp
  have heq_ndp : nd_p' = nd_p := SlotStatus.live.inj (hlive_p'.symm.trans hlive_p)
  subst heq_ndp
  have hnodup_sp : spine.Nodup := inv.sorted_spine.nodup
  have hprev_notin_pref : prev ∉ pref := by
    rw [hsp_eq] at hnodup_sp
    have h1 := List.nodup_append.mp (List.nodup_append.mp hnodup_sp).1
    exact fun h => h1.2.2 prev h prev List.mem_cons_self rfl
  have hprev_notin_suf : prev ∉ suf := by
    rw [hsp_eq] at hnodup_sp
    have h1 := List.nodup_append.mp hnodup_sp
    exact fun h => h1.2.2 prev (by simp) prev h rfl
  let heap' := Function.update s.heap prev
    ((s.heap prev).setNext (MarkedPtr.unmarked (some newNode)))
  let spine' := pref ++ [prev, newNode] ++ suf
  have hkey_eq : ∀ a, (heap' a).keyOrNone = (s.heap a).keyOrNone := by
    intro a
    by_cases hap : a = prev
    · subst hap; dsimp only [heap']; rw [Function.update_self, HeapSlot.setNext_keyOrNone]
    · simp [heap', Function.update_of_ne hap]
  have hvalid' : ValidSpine heap' (some headAddr) spine' :=
    ValidSpine.insert_after (hsp_eq ▸ inv.valid_spine) hlive_p hlive_n (by simp [hnext_p])
      hprev_notin_pref hprev_notin_suf (hsp_eq ▸ hnew_not_sp)
  have hsorted' : SortedSpine heap' spine' := by
    have hs1 : SortedSpine s.heap spine' :=
      SortedSpine.insert_after (hsp_eq ▸ inv.sorted_spine)
        (by rw [HeapSlot.keyOrNone_of_live hlive_n]; exact hlt_prev)
        (fun c rest hsuf_eq => by
          rw [hnext_p, hsuf_eq] at hsuf_sp
          cases curr with
          | none => exact False.elim hsuf_sp
          | some c0 =>
            obtain ⟨hc0, _⟩ := hsuf_sp
            subst hc0
            rw [HeapSlot.keyOrNone_of_live hlive_n]; exact (hcurr c0 rfl).2)
    exact hs1.congr_keys fun a _ => hkey_eq a
  have hprev_not_ins : ∀ q key, ¬ OwnsInsert (s.threads q) prev key := fun q key hq =>
    inv.insert_not_spine q prev key hq hprev_sp
  have hprev_not_rc : ∀ q, prev ∉ retChains q := fun q hm => inv.ret_not_spine q prev hm hprev_sp
  have hnew_ne_prev : newNode ≠ prev := fun h => hnew_not_sp (h ▸ hprev_sp)
  have hhl_pres : ∀ a, (s.heap a).IsLiveOrRetired → NotInsertOwned s.threads a →
      (heap' a).IsLiveOrRetired ∧ (heap' a).keyOrNone = (s.heap a).keyOrNone ∧
      ((s.heap a).nextOrNull.marked = true → (heap' a).nextOrNull = (s.heap a).nextOrNull) := by
    intro a hlr _
    by_cases hap : a = prev
    · subst a
      refine ⟨⟨{ nd_p' with next := MarkedPtr.unmarked (some newNode) },
        Or.inl (by
          dsimp only [heap']; rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_p])⟩,
        hkey_eq prev, fun hm => by rw [hunm_prev] at hm; cases hm⟩
    · dsimp only [heap']
      rw [Function.update_of_ne hap]
      exact ⟨hlr, rfl, fun _ => rfl⟩
  refine ⟨spine', retChains,
    { head_live := by
        by_cases hhp : headAddr = prev
        · subst hhp
          obtain ⟨_, hhd⟩ := inv.head_live
          exact ⟨some newNode, by
            dsimp only; rw [Function.update_self, HeapSlot.setNext_status_of_live hhd]⟩
        · obtain ⟨nxt, hhd⟩ := inv.head_live
          exact ⟨nxt, by simp [Function.update_of_ne hhp, hhd]⟩
      valid_spine := hvalid'
      sorted_spine := hsorted'
      spine_keys_some := fun a ha hne_hd => by
        rw [hkey_eq a]
        rcases (by simpa [spine'] using ha : a ∈ pref ∨ a = prev ∨ a = newNode ∨ a ∈ suf) with
          h1 | rfl | rfl | h2
        · exact inv.spine_keys_some a (by rw [hsp_eq]; simp [h1]) hne_hd
        · exact inv.spine_keys_some a hprev_sp hne_hd
        · exact ⟨k, HeapSlot.keyOrNone_of_live hlive_n⟩
        · exact inv.spine_keys_some a (by rw [hsp_eq]; simp [h2]) hne_hd
      retired_marked := fun a nd hret => by
        by_cases hap : a = prev
        · subst a
          dsimp only at hret
          rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_p] at hret; cases hret
        · simp only [Function.update_of_ne hap] at hret
          exact inv.retired_marked a nd hret
      live_partition := fun a nd hlive => by
        by_cases hap : a = prev
        · subst a; exact Or.inl (by simp [spine'])
        · simp only [Function.update_of_ne hap] at hlive
          rcases inv.live_partition a nd hlive with h1 | ⟨q, key, h2⟩ | h3
          · rw [hsp_eq] at h1
            simp only [List.mem_append, List.mem_singleton] at h1
            rcases h1 with (h1a | rfl) | h1b
            · exact Or.inl (by simp [spine', h1a])
            · exact Or.inl (by simp [spine'])
            · exact Or.inl (by simp [spine', h1b])
          · by_cases hqp : q = p
            · subst q
              rw [htp] at h2
              obtain ⟨rfl, rfl⟩ := h2
              exact Or.inl (by simp [spine'])
            · exact Or.inr (Or.inl ⟨q, key, by simp [Function.update_of_ne hqp, h2]⟩)
          · exact Or.inr (Or.inr h3)
      insert_live := fun q a key hq => by
        obtain ⟨_, hq'⟩ := ownsInsert_update_mp (ph := .returning true) (fun _ _ h => h) hq
        have hap : a ≠ prev := fun h => hprev_not_ins q key (h ▸ hq')
        simpa [Function.update_of_ne hap] using inv.insert_live q a key hq'
      insert_not_spine := fun q a key hq ha => by
        obtain ⟨hqp, hq'⟩ := ownsInsert_update_mp (ph := .returning true) (fun _ _ h => h) hq
        rcases (by simpa [spine'] using ha : a ∈ pref ∨ a = prev ∨ a = newNode ∨ a ∈ suf) with
          h1 | rfl | rfl | h2
        · exact inv.insert_not_spine q a key hq' (by rw [hsp_eq]; simp [h1])
        · exact hprev_not_ins q key hq'
        · exact hqp (inv.insert_uniq q p a key k hq' hown_self)
        · exact inv.insert_not_spine q a key hq' (by rw [hsp_eq]; simp [h2])
      insert_not_ret := fun q r a key hq => by
        obtain ⟨_, hq'⟩ := ownsInsert_update_mp (ph := .returning true) (fun _ _ h => h) hq
        exact inv.insert_not_ret q r a key hq'
      insert_uniq := fun q₁ q₂ a k₁ k₂ h₁ h₂ => by
        obtain ⟨_, h₁'⟩ := ownsInsert_update_mp (ph := .returning true) (fun _ _ h => h) h₁
        obtain ⟨_, h₂'⟩ := ownsInsert_update_mp (ph := .returning true) (fun _ _ h => h) h₂
        exact inv.insert_uniq q₁ q₂ a k₁ k₂ h₁' h₂'
      ret_not_spine := fun q a ha hmem => by
        rcases (by simpa [spine'] using hmem : a ∈ pref ∨ a = prev ∨ a = newNode ∨ a ∈ suf) with
          h1 | rfl | rfl | h2
        · exact inv.ret_not_spine q a ha (by rw [hsp_eq]; simp [h1])
        · exact hprev_not_rc q ha
        · exact hnew_not_rc q ha
        · exact inv.ret_not_spine q a ha (by rw [hsp_eq]; simp [h2])
      ret_disj := inv.ret_disj
      thread_inv := fun q => by
        by_cases hqp : q = p
        · subst q
          rw [threadInv_of_returning (Function.update_self p _ s.threads)]
          exact ⟨fun i => clearHp_self s.hp p i, hret_p⟩
        · exact threadInv_frame_other (inv.thread_inv q)
            (Function.update_of_ne hqp _ _) (clearHp_other s.hp hqp) rfl
            (fun a ha => notInsertOwned_update_drop (ph := .returning true) (fun _ _ h => h) ha)
            hhl_pres
            (fun key a hq => by
              have hap : a ≠ prev := fun h => hprev_not_ins q key (h ▸ hq)
              simp [Function.update_of_ne hap])
            (fun a ha => by
              have hap : a ≠ prev := fun h => hprev_not_rc q (h ▸ ha)
              simp [Function.update_of_ne hap])
            (fun pn tgt _ hni_pn hmp hmem => by
              have hpn_ne_new : pn ≠ newNode := fun h => hni_pn p k (h ▸ hown_self)
              have hpn_old : pn ∈ spine := by
                rw [hsp_eq]
                rcases (by simpa [spine'] using hmem :
                    pn ∈ pref ∨ pn = prev ∨ pn = newNode ∨ pn ∈ suf) with h1 | rfl | rfl | h2
                · simp [h1]
                · simp
                · exact False.elim (hpn_ne_new rfl)
                · simp [h2]
              exact (hmp hpn_old).congr_of_spine inv.valid_spine hpn_old fun x _ nd hnd hmk => by
                have hxp : x ≠ prev := by
                  rintro rfl
                  have heq := SlotStatus.live.inj (hlive_p.symm.trans hnd)
                  rw [heq, hmk] at hnm_p; cases hnm_p
                simp [Function.update_of_ne hxp, hnd]) }⟩

/-- `ScotInv` is preserved across a successful `Delete` logical-deletion marking `CAS`. -/
theorem scotInv_step_deleteMark_ok {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    (inv : ScotInvData s spine retChains) {p : P} {k : K} {prev curr : ℕ} {nextPtr : MarkedPtr}
    (htp : s.threads p = .deleteMark k prev curr nextPtr)
    (hcas : (s.heap curr).nextOrNull = MarkedPtr.unmarked nextPtr.addr) :
    ScotInv { s with
      heap := Function.update s.heap curr ((s.heap curr).setNext (MarkedPtr.mkMarked nextPtr.addr))
      threads := Function.update s.threads p (.deleteUnlink prev curr nextPtr.addr) } := by
  obtain ⟨hp2, hp1_c, hck, _, hret_p⟩ :=
    (threadInv_of_deleteMark htp).mp (inv.thread_inv p)
  have hunm_c : (s.heap curr).nextOrNull.marked = false := by rw [hcas]; rfl
  obtain ⟨hcurr_sp, nd_c, hlive_c, hnm_c⟩ := inv.unmarked_mem_spine hp1_c.2.1 hp1_c.2.2 hunm_c
  have hnext_c : nd_c.next = MarkedPtr.unmarked nextPtr.addr := by
    rw [HeapSlot.nextOrNull_of_live hlive_c] at hcas; exact hcas
  have hcurr_ne_hd : curr ≠ headAddr := fun h => by
    subst h
    obtain ⟨nxt, hhd⟩ := inv.head_live
    rw [HeapSlot.keyOrNone_of_live hhd] at hck; cases hck
  have hcurr_not_ins : ∀ q key, ¬ OwnsInsert (s.threads q) curr key := fun q key hq =>
    inv.insert_not_spine q curr key hq hcurr_sp
  have hcurr_not_rc : ∀ q, curr ∉ retChains q := fun q hm => inv.ret_not_spine q curr hm hcurr_sp
  let heap' := Function.update s.heap curr ((s.heap curr).setNext (MarkedPtr.mkMarked nextPtr.addr))
  have hown_iff : ∀ a key, OwnsInsert (.deleteUnlink prev curr nextPtr.addr) a key ↔
      OwnsInsert (s.threads p) a key := fun a key => by rw [htp]; simp
  have hown_all : ∀ q a key,
      OwnsInsert (Function.update s.threads p (.deleteUnlink prev curr nextPtr.addr) q) a key ↔
        OwnsInsert (s.threads q) a key := by
    intro q a key
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self]; exact hown_iff a key
    · simp only [Function.update_of_ne hqp]
  have hkey_eq : ∀ a, (heap' a).keyOrNone = (s.heap a).keyOrNone := by
    intro a
    by_cases hac : a = curr
    · subst hac; dsimp only [heap']; rw [Function.update_self, HeapSlot.setNext_keyOrNone]
    · simp [heap', Function.update_of_ne hac]
  have hvalid' : ValidSpine heap' (some headAddr) spine := by
    have hgo : ∀ ptr l, ValidSpine s.heap ptr l → ValidSpine heap' ptr l := by
      intro ptr l hl
      induction l generalizing ptr with
      | nil => cases ptr <;> exact hl
      | cons hd rest ih =>
        cases ptr with
        | none => exact False.elim hl
        | some x =>
          obtain ⟨rfl, nd, hnd, hrest⟩ := hl
          by_cases hxc : x = curr
          · subst hxc
            have heq := SlotStatus.live.inj (hnd.symm.trans hlive_c)
            subst heq
            refine ⟨rfl, { nd with next := MarkedPtr.mkMarked nextPtr.addr },
              by
                dsimp only [heap']
                rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_c],
              ?_⟩
            simpa [hnext_c] using ih _ hrest
          · exact ⟨rfl, nd, by simp [heap', Function.update_of_ne hxc, hnd], ih _ hrest⟩
    exact hgo _ _ inv.valid_spine
  have hhl_pres : ∀ a, (s.heap a).IsLiveOrRetired → NotInsertOwned s.threads a →
      (heap' a).IsLiveOrRetired ∧ (heap' a).keyOrNone = (s.heap a).keyOrNone ∧
      ((s.heap a).nextOrNull.marked = true → (heap' a).nextOrNull = (s.heap a).nextOrNull) := by
    intro a hlr _
    by_cases hac : a = curr
    · subst a
      refine ⟨⟨{ nd_c with next := MarkedPtr.mkMarked nextPtr.addr },
        Or.inl (by
          dsimp only [heap']; rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_c])⟩,
        hkey_eq curr, fun hm => by rw [hunm_c] at hm; cases hm⟩
    · dsimp only [heap']
      rw [Function.update_of_ne hac]
      exact ⟨hlr, rfl, fun _ => rfl⟩
  refine ⟨spine, retChains,
    { head_live := by
        obtain ⟨nxt, hhd⟩ := inv.head_live
        exact ⟨nxt, by simp [Function.update_of_ne hcurr_ne_hd.symm, hhd]⟩
      valid_spine := hvalid'
      sorted_spine := inv.sorted_spine.congr_keys fun a _ => hkey_eq a
      spine_keys_some := fun a ha hne_hd => by
        rw [hkey_eq a]; exact inv.spine_keys_some a ha hne_hd
      retired_marked := fun a nd hret => by
        by_cases hac : a = curr
        · subst a
          dsimp only at hret
          rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_c] at hret; cases hret
        · simp only [Function.update_of_ne hac] at hret
          exact inv.retired_marked a nd hret
      live_partition := fun a nd hlive => by
        by_cases hac : a = curr
        · subst a; exact Or.inl hcurr_sp
        · simp only [Function.update_of_ne hac] at hlive
          rcases inv.live_partition a nd hlive with h1 | ⟨q, key, h2⟩ | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨q, key, (hown_all q a key).mpr h2⟩)
          · exact Or.inr (Or.inr h3)
      insert_live := fun q a key hq => by
        have hq' := (hown_all q a key).mp hq
        have hac : a ≠ curr := fun h => hcurr_not_ins q key (h ▸ hq')
        simpa [Function.update_of_ne hac] using inv.insert_live q a key hq'
      insert_not_spine := fun q a key hq => inv.insert_not_spine q a key ((hown_all q a key).mp hq)
      insert_not_ret := fun q r a key hq => inv.insert_not_ret q r a key ((hown_all q a key).mp hq)
      insert_uniq := fun q₁ q₂ a k₁ k₂ h₁ h₂ =>
        inv.insert_uniq q₁ q₂ a k₁ k₂ ((hown_all q₁ a k₁).mp h₁) ((hown_all q₂ a k₂).mp h₂)
      ret_not_spine := inv.ret_not_spine
      ret_disj := inv.ret_disj
      thread_inv := fun q => by
        by_cases hqp : q = p
        · subst q
          rw [threadInv_of_deleteUnlink (Function.update_self p _ s.threads)]
          refine ⟨⟨hp2.1, (hhl_pres prev hp2.2.1 hp2.2.2).1,
            (notInsertOwned_update_same hown_iff prev).mpr hp2.2.2⟩,
            ⟨hp1_c.1, (hhl_pres curr hp1_c.2.1 hp1_c.2.2).1,
            (notInsertOwned_update_same hown_iff curr).mpr hp1_c.2.2⟩,
            by
              dsimp only
              rw [Function.update_self,
                HeapSlot.nextOrNull_of_live (HeapSlot.setNext_status_of_live hlive_c _)],
            hret_p⟩
        · exact threadInv_frame_other (inv.thread_inv q)
            (Function.update_of_ne hqp _ _) rfl rfl
            (fun a ha => (notInsertOwned_update_same hown_iff a).mpr ha)
            hhl_pres
            (fun key a hq => by
              have hac : a ≠ curr := fun h => hcurr_not_ins q key (h ▸ hq)
              simp [Function.update_of_ne hac])
            (fun a ha => by
              have hac : a ≠ curr := fun h => hcurr_not_rc q (h ▸ ha)
              simp [Function.update_of_ne hac])
            (fun pn tgt _ _ hmp hmem =>
              (hmp hmem).congr_of_spine inv.valid_spine hmem fun x _ nd hnd hmk => by
                have hxc : x ≠ curr := by
                  rintro rfl
                  have heq := SlotStatus.live.inj (hlive_c.symm.trans hnd)
                  rw [heq, hmk] at hnm_c; cases hnm_c
                simp [Function.update_of_ne hxc, hnd]) }⟩

/-- `ScotInv` is preserved across a successful `Delete` single-node physical unlink `CAS`. -/
theorem scotInv_step_deleteUnlink_ok {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    (inv : ScotInvData s spine retChains) {p : P} {prev curr : ℕ} {nextAddr : Option ℕ}
    (htp : s.threads p = .deleteUnlink prev curr nextAddr)
    (hcas : (s.heap prev).nextOrNull = MarkedPtr.unmarked (some curr)) :
    ScotInv { s with
      heap := Function.update
        (Function.update s.heap prev ((s.heap prev).setNext (MarkedPtr.unmarked nextAddr)))
        curr ((Function.update s.heap prev ((s.heap prev).setNext (MarkedPtr.unmarked nextAddr))
          curr).retire)
      hp := clearHp s.hp p
      threads := Function.update s.threads p (.returning true) } := by
  obtain ⟨hp2, hp1_c, hcurr_mk, hret_p⟩ :=
    (threadInv_of_deleteUnlink htp).mp (inv.thread_inv p)
  have hunm_prev : (s.heap prev).nextOrNull.marked = false := by rw [hcas]; rfl
  obtain ⟨hprev_sp, nd_p, hlive_p, hnm_p⟩ := inv.unmarked_mem_spine hp2.2.1 hp2.2.2 hunm_prev
  have hnext_p : nd_p.next = MarkedPtr.unmarked (some curr) := by
    rw [HeapSlot.nextOrNull_of_live hlive_p] at hcas; exact hcas
  obtain ⟨pref, tail, nd_p', hsp_eq, hlive_p', htail_sp⟩ := inv.valid_spine.split_at hprev_sp
  have heq_ndp : nd_p' = nd_p := SlotStatus.live.inj (hlive_p'.symm.trans hlive_p)
  subst heq_ndp
  rw [hnext_p] at htail_sp
  cases tail with
  | nil => exact False.elim htail_sp
  | cons c0 suf =>
    obtain ⟨rfl, nd_c, hlive_c, hsuf_sp⟩ := htail_sp
    have hnext_c : nd_c.next = MarkedPtr.mkMarked nextAddr := by
      rw [HeapSlot.nextOrNull_of_live hlive_c] at hcurr_mk; exact hcurr_mk
    rw [hnext_c] at hsuf_sp
    have hsp_full : spine = pref ++ [prev] ++ [curr] ++ suf := by
      rw [hsp_eq]; simp [List.append_assoc]
    have hnodup_full : (pref ++ [prev] ++ [curr] ++ suf).Nodup := hsp_full ▸ inv.sorted_spine.nodup
    have hprev_ne_curr : prev ≠ curr := by
      rintro rfl
      have heq := SlotStatus.live.inj (hlive_p.symm.trans hlive_c)
      rw [heq, hnext_c] at hnm_p; cases hnm_p
    have hcurr_ne_hd : curr ≠ headAddr := fun h => by
      subst h
      obtain ⟨_, hhd⟩ := inv.head_live
      have heq := SlotStatus.live.inj (hhd.symm.trans hlive_c)
      rw [← heq] at hnext_c; cases hnext_c
    have hprev_notin_pref : prev ∉ pref := by
      have h1 := List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnodup_full).1).1
      exact fun h => h1.2.2 prev h prev List.mem_cons_self rfl
    have hprev_notin_suf : prev ∉ suf := by
      have h1 := List.nodup_append.mp hnodup_full
      exact fun h => h1.2.2 prev (by simp) prev h rfl
    have hcurr_notin_pref : curr ∉ pref := by
      have h1 := List.nodup_append.mp (List.nodup_append.mp hnodup_full).1
      exact fun h => h1.2.2 curr (by simp [h]) curr List.mem_cons_self rfl
    have hcurr_notin_suf : curr ∉ suf := by
      have h1 := List.nodup_append.mp hnodup_full
      exact fun h => h1.2.2 curr (by simp) curr h rfl
    let heap1 := Function.update s.heap prev ((s.heap prev).setNext (MarkedPtr.unmarked nextAddr))
    let heap2 := Function.update heap1 curr (heap1 curr).retire
    let spine' := pref ++ [prev] ++ suf
    have hret_c : (heap2 curr).status = .retired nd_c := by
      dsimp only [heap2, heap1]
      rw [Function.update_self, Function.update_of_ne hprev_ne_curr.symm,
        HeapSlot.retire_status_of_live hlive_c]
    have hkey_eq : ∀ a, (heap2 a).keyOrNone = (s.heap a).keyOrNone := by
      intro a
      by_cases hac : a = curr
      · subst hac
        rw [HeapSlot.keyOrNone_of_retired hret_c, HeapSlot.keyOrNone_of_live hlive_c]
      · by_cases hap : a = prev
        · subst hap
          dsimp only [heap2, heap1]
          rw [Function.update_of_ne hac, Function.update_self, HeapSlot.setNext_keyOrNone]
        · simp [heap2, heap1, Function.update_of_ne hac, Function.update_of_ne hap]
    have hsp'_sub : ∀ a ∈ spine', a ∈ spine := by
      intro a ha; rw [hsp_full]
      simp only [spine', List.mem_append, List.mem_singleton] at ha ⊢
      rcases ha with (h1 | rfl) | h2
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inr h2
    have hcurr_notin_sp' : curr ∉ spine' := by
      simp [spine', hcurr_notin_pref, hprev_ne_curr.symm, hcurr_notin_suf]
    have hvalid' : ValidSpine heap2 (some headAddr) spine' := by
      have hv1 : ValidSpine heap1 (some headAddr) spine' :=
        ValidSpine.excise_after (hsp_full ▸ inv.valid_spine) hlive_p hsuf_sp
          hprev_notin_pref hprev_notin_suf
      exact hv1.congr_heap fun a ha => by
        have hne : a ≠ curr := fun h => hcurr_notin_sp' (h ▸ ha)
        simp [heap2, Function.update_of_ne hne]
    have hsorted' : SortedSpine heap2 spine' :=
      (SortedSpine.excise (pref := pref ++ [prev]) (seg := [curr]) (suf := suf)
        (hsp_full ▸ inv.sorted_spine)).congr_keys fun a _ => hkey_eq a
    have hown_iff : ∀ a key, OwnsInsert (.returning true : ScotPhase K) a key ↔
        OwnsInsert (s.threads p) a key := fun a key => by rw [htp]; simp
    have hown_all : ∀ q a key,
        OwnsInsert (Function.update s.threads p (.returning true) q) a key ↔
          OwnsInsert (s.threads q) a key := by
      intro q a key
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self]; exact hown_iff a key
      · simp only [Function.update_of_ne hqp]
    have hcurr_sp : curr ∈ spine := by rw [hsp_full]; simp
    have hhl_pres : ∀ a, (s.heap a).IsLiveOrRetired → NotInsertOwned s.threads a →
        (heap2 a).IsLiveOrRetired ∧ (heap2 a).keyOrNone = (s.heap a).keyOrNone ∧
        ((s.heap a).nextOrNull.marked = true → (heap2 a).nextOrNull = (s.heap a).nextOrNull) := by
      intro a hlr _
      by_cases hac : a = curr
      · subst a
        refine ⟨⟨nd_c, Or.inr hret_c⟩, hkey_eq curr, fun _ => ?_⟩
        rw [HeapSlot.nextOrNull_of_retired hret_c, HeapSlot.nextOrNull_of_live hlive_c]
      · by_cases hap : a = prev
        · subst a
          refine ⟨⟨{ nd_p' with next := MarkedPtr.unmarked nextAddr }, Or.inl (by
            dsimp only [heap2, heap1]
            rw [Function.update_of_ne hac, Function.update_self,
              HeapSlot.setNext_status_of_live hlive_p])⟩, hkey_eq prev,
            fun hm => by rw [hunm_prev] at hm; cases hm⟩
        · dsimp only [heap2, heap1]
          rw [Function.update_of_ne hac, Function.update_of_ne hap]
          exact ⟨hlr, rfl, fun _ => rfl⟩
    refine ⟨spine', retChains,
      { head_live := by
          by_cases hhp : headAddr = prev
          · subst hhp
            obtain ⟨_, hhd⟩ := inv.head_live
            refine ⟨nextAddr, ?_⟩
            dsimp only
            rw [Function.update_of_ne hcurr_ne_hd.symm, Function.update_self,
              HeapSlot.setNext_status_of_live hhd]
          · obtain ⟨nxt, hhd⟩ := inv.head_live
            exact ⟨nxt, by simp [Function.update_of_ne hcurr_ne_hd.symm,
              Function.update_of_ne hhp, hhd]⟩
        valid_spine := hvalid'
        sorted_spine := hsorted'
        spine_keys_some := fun a ha hne_hd => by
          rw [hkey_eq a]; exact inv.spine_keys_some a (hsp'_sub a ha) hne_hd
        retired_marked := fun a nd hret => by
          by_cases hac : a = curr
          · subst a
            rw [hret_c] at hret
            have heq := SlotStatus.retired.inj hret
            rw [← heq, hnext_c]; rfl
          · by_cases hap : a = prev
            · subst a
              dsimp only at hret
              rw [Function.update_of_ne hac, Function.update_self,
                HeapSlot.setNext_status_of_live hlive_p] at hret; cases hret
            · simp only [Function.update_of_ne hac, Function.update_of_ne hap] at hret
              exact inv.retired_marked a nd hret
        live_partition := fun a nd hlive => by
          by_cases hac : a = curr
          · subst a; rw [hret_c] at hlive; cases hlive
          · by_cases hap : a = prev
            · subst a; exact Or.inl (by simp [spine'])
            · simp only [Function.update_of_ne hac, Function.update_of_ne hap] at hlive
              rcases inv.live_partition a nd hlive with h1 | ⟨q, key, h2⟩ | h3
              · rw [hsp_full] at h1
                simp only [List.mem_append, List.mem_singleton] at h1
                rcases h1 with ((h1a | rfl) | rfl) | h1b
                · exact Or.inl (by simp [spine', h1a])
                · exact Or.inl (by simp [spine'])
                · exact False.elim (hac rfl)
                · exact Or.inl (by simp [spine', h1b])
              · exact Or.inr (Or.inl ⟨q, key, (hown_all q a key).mpr h2⟩)
              · exact Or.inr (Or.inr h3)
        insert_live := fun q a key hq => by
          have hq' := (hown_all q a key).mp hq
          have hac : a ≠ curr := fun h => inv.insert_not_spine q curr key (h ▸ hq') hcurr_sp
          have hap : a ≠ prev := fun h => inv.insert_not_spine q prev key (h ▸ hq') hprev_sp
          simpa [Function.update_of_ne hac, Function.update_of_ne hap] using
            inv.insert_live q a key hq'
        insert_not_spine := fun q a key hq ha =>
          inv.insert_not_spine q a key ((hown_all q a key).mp hq) (hsp'_sub a ha)
        insert_not_ret := fun q r a key hq =>
          inv.insert_not_ret q r a key ((hown_all q a key).mp hq)
        insert_uniq := fun q₁ q₂ a k₁ k₂ h₁ h₂ =>
          inv.insert_uniq q₁ q₂ a k₁ k₂ ((hown_all q₁ a k₁).mp h₁) ((hown_all q₂ a k₂).mp h₂)
        ret_not_spine := fun q a ha hmem => inv.ret_not_spine q a ha (hsp'_sub a hmem)
        ret_disj := inv.ret_disj
        thread_inv := fun q => by
          by_cases hqp : q = p
          · subst hqp
            rw [threadInv_of_returning (Function.update_self q _ s.threads)]
            exact ⟨fun i => clearHp_self s.hp q i, hret_p⟩
          · exact threadInv_frame_other (inv.thread_inv q)
              (Function.update_of_ne hqp _ _) (clearHp_other s.hp hqp) rfl
              (fun a ha => (notInsertOwned_update_same hown_iff a).mpr ha)
              hhl_pres
              (fun key a hq => by
                have hac : a ≠ curr := fun h => inv.insert_not_spine q curr key (h ▸ hq) hcurr_sp
                have hap : a ≠ prev := fun h => inv.insert_not_spine q prev key (h ▸ hq) hprev_sp
                simp [Function.update_of_ne hac, Function.update_of_ne hap])
              (fun a ha => by
                have hac : a ≠ curr := fun h => inv.ret_not_spine q curr (h ▸ ha) hcurr_sp
                have hap : a ≠ prev := fun h => inv.ret_not_spine q prev (h ▸ ha) hprev_sp
                simp [Function.update_of_ne hac, Function.update_of_ne hap])
              (fun pn tgt _ _ hmp hmem =>
                MarkedPath.preserve_excise (hsp_full ▸ inv.valid_spine) hnodup_full
                  hlive_p hnm_p hmem (hmp (hsp'_sub pn hmem)) fun x hx => by
                    have hxp : x ≠ prev := fun h => hx (by simp [h])
                    have hxc : x ≠ curr := fun h => hx (by simp [h])
                    simp [Function.update_of_ne hxc, Function.update_of_ne hxp]) }⟩


end Papers.arxiv_2504_06254
