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
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Lock-Freedom and Obstruction-Freedom of SCOT Harris' Linked List

Establishes lock-freedom and obstruction-freedom for `scotHarrisProgressSystem P K`
(`arXiv:2504.06254`, §5.3, `main.tex:455`):

* **Lock-freedom** (`scotHarrisProgressSystem_isLockFree`): over finitely many processes
  `[Finite P]`, in any infinite execution with no completions after `M`, active threads eventually
  stop invoking (`eventually_isExec_of_no_completion`), each thread executes at most one successful
  `insertCAS` or `deleteMark` without completing, every subsequent physical unlinking
  (`findAfterLoop` or `deleteUnlink`) strictly shrinks the unique spine `ValidSpine`, and once the
  spine and all spine node statuses stabilize, every active thread's local progress rank strictly
  decreases on its own steps and stays invariant on other threads' steps.
* **Obstruction-freedom** (`scotHarrisProgressSystem_isObstructionFree`): immediate corollary via
  `ProgressSystem.IsLockFree.isObstructionFree`.

See `ScotHarrisNonWaitFree.lean` for the matching non-wait-freedom theorem
`scotHarrisProgressSystem_not_isWaitFree` (§5.3, `main.tex:453-458`).

## Main results

* `Papers.arxiv_2504_06254.scotHarrisProgressSystem_isLockFree`: lock-freedom over `[Finite P]`.
* `Papers.arxiv_2504_06254.scotHarrisProgressSystem_isObstructionFree`: obstruction-freedom.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib
open Cslib.Distributed.ConcurrentObjects

universe u

section LockFreedomProof

private def spinePos (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: tl => if a = b then 0 else 1 + spinePos a tl

private theorem spinePos_lt_length {a : ℕ} {l : List ℕ} (ha : a ∈ l) :
    spinePos a l < l.length := by
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    simp only [spinePos, List.length_cons]
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      have ha' : a ∈ tl := (List.mem_cons.mp ha).resolve_left hab
      have := ih ha'; omega

private theorem spinePos_next {K : Type u} {heap : ℕ → HeapSlot K} {ptr : Option ℕ}
    {l : List ℕ} {a b : ℕ} {nd : ListNode K}
    (hnd : l.Nodup) (hvs : ValidSpine heap ptr l) (ha : a ∈ l)
    (hlive : (heap a).status = .live nd) (hnext : nd.next.addr = some b) :
    spinePos b l = spinePos a l + 1 := by
  induction l generalizing ptr with
  | nil => cases ha
  | cons x tl ih =>
    cases ptr with
    | none => exact False.elim hvs
    | some y =>
      obtain ⟨rfl, ndx, hlx, htl⟩ := hvs
      obtain ⟨hy_not, hnd_tl⟩ := List.nodup_cons.mp hnd
      by_cases hay : a = y
      · subst hay
        have heq := SlotStatus.live.inj (hlx.symm.trans hlive)
        subst heq
        rw [hnext] at htl
        cases tl with
        | nil => exact False.elim htl
        | cons c rest =>
          obtain ⟨hbc, _⟩ := htl
          subst hbc
          have hby : b ≠ a := fun h => hy_not (h ▸ List.mem_cons_self)
          simp [spinePos, hby]
      · have ha_tl : a ∈ tl := (List.mem_cons.mp ha).resolve_left hay
        have hb_tl : b ∈ tl := htl.next_mem ha_tl hlive hnext
        have hby : b ≠ y := fun h => hy_not (h ▸ hb_tl)
        simp only [spinePos, hay, hby, ↓reduceIte]
        have := ih hnd_tl htl ha_tl
        omega

private theorem RetireChain.unique {K : Type u} {heap : ℕ → HeapSlot K} {walk : ℕ}
    {tgt : Option ℕ} {l₁ l₂ : List ℕ}
    (h₁ : RetireChain heap walk tgt l₁) (h₂ : RetireChain heap walk tgt l₂) : l₁ = l₂ := by
  induction l₁ generalizing walk l₂ with
  | nil => exact False.elim h₁
  | cons a r₁ ih =>
    cases r₁ with
    | nil =>
      obtain ⟨rfl, nd₁, hl₁, hn₁⟩ := h₁
      cases l₂ with
      | nil => exact False.elim h₂
      | cons b r₂ =>
        cases r₂ with
        | nil => obtain ⟨rfl, _⟩ := h₂; rfl
        | cons b' r₂' =>
          obtain ⟨rfl, hne, ⟨nd₂, hl₂, hn₂⟩, _⟩ := h₂
          have heq := SlotStatus.live.inj (hl₁.symm.trans hl₂)
          subst heq
          have ha_eq : tgt = some b' := by
            have := congrArg MarkedPtr.addr (hn₁.symm.trans hn₂)
            simpa using this
          exact False.elim (hne ha_eq.symm)
    | cons a' r₁' =>
      obtain ⟨hwa, hne₁, ⟨nd₁, hl₁, hn₁⟩, hrest₁⟩ := h₁
      subst hwa
      cases l₂ with
      | nil => exact False.elim h₂
      | cons b r₂ =>
        cases r₂ with
        | nil =>
          obtain ⟨hwb, nd₂, hl₂, hn₂⟩ := h₂
          subst hwb
          have heq := SlotStatus.live.inj (hl₁.symm.trans hl₂)
          subst heq
          have ha_eq : some a' = tgt := by
            have := congrArg MarkedPtr.addr (hn₁.symm.trans hn₂)
            simpa using this
          exact False.elim (hne₁ ha_eq)
        | cons b' r₂' =>
          obtain ⟨hwb, _, ⟨nd₂, hl₂, hn₂⟩, hrest₂⟩ := h₂
          subst hwb
          have heq := SlotStatus.live.inj (hl₁.symm.trans hl₂)
          subst heq
          have ha_eq : a' = b' := Option.some.inj (by
            have := congrArg MarkedPtr.addr (hn₁.symm.trans hn₂)
            simpa using this)
          subst ha_eq
          exact congrArg (walk :: ·) (ih hrest₁ hrest₂)

private theorem nextOrNull_eq_of_status_eq {K : Type u} {s₁ s₂ : HeapSlot K}
    (h : s₁.status = s₂.status) : s₁.nextOrNull = s₂.nextOrNull := by
  cases s₁; cases s₂; cases h; rfl

private noncomputable def chooseSpine {P K : Type u}
    (s : ScotState P K) : List ℕ := by
  classical
  exact if h : ∃ sp, ValidSpine s.heap (some headAddr) sp then Classical.choose h else []

private theorem chooseSpine_eq {P K : Type u}
    {s : ScotState P K} {sp : List ℕ} (hvs : ValidSpine s.heap (some headAddr) sp) :
    chooseSpine s = sp := by
  classical
  have hex : ∃ sp', ValidSpine s.heap (some headAddr) sp' := ⟨sp, hvs⟩
  simp only [chooseSpine, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique hvs

private noncomputable def retChainLen {K : Type u} (heap : ℕ → HeapSlot K)
    (walk : ℕ) (curr : Option ℕ) : ℕ := by
  classical
  exact if h : ∃ l, RetireChain heap walk curr l then (Classical.choose h).length else 0

private theorem retChainLen_eq {K : Type u} {heap : ℕ → HeapSlot K} {walk : ℕ} {curr : Option ℕ}
    {l : List ℕ} (hrc : RetireChain heap walk curr l) :
    retChainLen heap walk curr = l.length := by
  classical
  have hex : ∃ l', RetireChain heap walk curr l' := ⟨l, hrc⟩
  simp only [retChainLen, hex, ↓reduceDIte]
  exact congrArg List.length ((Classical.choose_spec hex).unique hrc)

/-- Whether a thread is past its single possible `insertCAS` or `deleteMark` commit point. -/
private def IsCommittedPhase {K : Type u} : ScotPhase K → Prop
  | .deleteUnlink _ _ _ => True
  | .returning _ => True
  | _ => False

private theorem isCommittedPhase_persists_of_false {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotProgState P K} {p q : P} (hact : s.base.threads p ≠ .idle)
    (hfalse : (scotProgStep s p).2 = false) (hc : IsCommittedPhase (s.base.threads q)) :
    IsCommittedPhase ((scotProgStep s p).1.base.threads q) := by
  by_cases hqp : q = p
  · subst q
    cases htp : s.base.threads p with
    | idle | insertAlloc _ | findStart _ | findAtHead _ | findAtHeadVal _ _
    | findProtectRead _ _ _ _ | findProtectVal _ _ _ _ _ | findScotCheck _ _ _ _ _
    | findAfterLoop _ _ _ _ _ | findRetireLoop _ _ _ _ _ | insertCAS _ _ _ _
    | deleteMark _ _ _ _ =>
      rw [htp] at hc; exact False.elim hc
    | returning res =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]),
        scotStep_of_returning htp] at hfalse
      cases hfalse
    | deleteUnlink prev curr nextAddr =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_deleteUnlink htp]
      dsimp only
      split_ifs <;> simp [Function.update_self, IsCommittedPhase]
  · cases htp : s.base.threads p with
    | idle => exact absurd htp hact
    | insertAlloc _ =>
      rw [scotProgStep_of_insertAlloc htp]
      simpa [Function.update_of_ne hqp] using hc
    | findStart _ | findAtHead _ | findAtHeadVal _ _ | findProtectRead _ _ _ _
    | findProtectVal _ _ _ _ _ | findScotCheck _ _ _ _ _ | findAfterLoop _ _ _ _ _
    | findRetireLoop _ _ _ _ _ | insertCAS _ _ _ _ | deleteMark _ _ _ _
    | deleteUnlink _ _ _ | returning _ =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
      simpa [scotStep_threads_other s.base hqp] using hc

/-- Whether step `p` from `s` is a successful `insertCAS` or `deleteMark`. -/
private def IsInsertOrMarkStep {P K : Type u}
    (s : ScotProgState P K) (p : P) : Prop :=
  match s.base.threads p with
  | .insertCAS _ _ prev curr => (s.base.heap prev).nextOrNull = MarkedPtr.unmarked curr
  | .deleteMark _ _ curr nextPtr =>
    (s.base.heap curr).nextOrNull = MarkedPtr.unmarked nextPtr.addr
  | _ => False

private theorem not_committed_of_insertOrMark {P K : Type u}
    {s : ScotProgState P K} {p : P} (h : IsInsertOrMarkStep s p) :
    ¬ IsCommittedPhase (s.base.threads p) := by
  dsimp only [IsInsertOrMarkStep] at h
  cases htp : s.base.threads p with
  | insertCAS _ _ _ _ | deleteMark _ _ _ _ => simp [IsCommittedPhase]
  | _ => rw [htp] at h; exact False.elim h

private theorem committed_after_insertOrMark {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotProgState P K} {p : P} (h : IsInsertOrMarkStep s p) :
    IsCommittedPhase ((scotProgStep s p).1.base.threads p) := by
  dsimp only [IsInsertOrMarkStep] at h
  cases htp : s.base.threads p with
  | insertCAS k newNode prev curr =>
    rw [htp] at h
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_insertCAS htp]
    simp [h, Function.update_self, IsCommittedPhase]
  | deleteMark k prev curr nextPtr =>
    rw [htp] at h
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_deleteMark htp]
    simp [h, Function.update_self, IsCommittedPhase]
  | _ => rw [htp] at h; exact False.elim h

/-- Shared spine-shrinking lemma when a `findAfterLoop` unlink CAS succeeds. -/
private theorem findAfterLoop_unlink_shrinks {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {sp : List ℕ} {rc : P → List ℕ}
    {op : OpKind K} {prev pn : ℕ} {curr : Option ℕ} {nextPtr : MarkedPtr}
    (inv : ScotInvData s sp rc)
    (htp : s.threads p = .findAfterLoop op prev (some pn) curr nextPtr)
    (hunl : (!op.isSearch && decide (some pn ≠ curr)) = true)
    (hcas : (s.heap prev).nextOrNull = MarkedPtr.unmarked (some pn)) :
    (chooseSpine (scotStep s p).1).length < sp.length := by
  have htp_inv := (threadInv_of_findAfterLoop htp).mp (inv.thread_inv p)
  obtain ⟨hprot2, _, _, _, hsome_mp, _⟩ := htp_inv
  have hne_pnc : some pn ≠ curr := of_decide_eq_true ((Bool.and_eq_true _ _).mp hunl).2
  have hunm_p : (s.heap prev).nextOrNull.marked = false := by rw [hcas]; rfl
  obtain ⟨hprev_sp, nd_p, hlive_p, _⟩ := inv.unmarked_mem_spine hprot2.2.1 hprot2.2.2 hunm_p
  have hnext_p : nd_p.next = MarkedPtr.unmarked (some pn) := by
    rwa [HeapSlot.nextOrNull_of_live hlive_p] at hcas
  obtain ⟨pref, tail, nd_p', hsp_eq, hlive_p', htail_sp⟩ := inv.valid_spine.split_at hprev_sp
  have heq_nd := SlotStatus.live.inj (hlive_p'.symm.trans hlive_p)
  subst heq_nd
  rw [hnext_p] at htail_sp
  have hnodup_tail : tail.Nodup :=
    (List.nodup_append.mp (hsp_eq ▸ inv.sorted_spine.nodup)).2.1
  have hpn_sp : pn ∈ sp := inv.valid_spine.next_mem hprev_sp hlive_p (by rw [hnext_p]; rfl)
  obtain ⟨seg, suf, htail_eq, hsuf_sp, _, hrc_seg⟩ :=
    ((hsome_mp pn rfl).2 hpn_sp).split_validSpine htail_sp hnodup_tail
  have hseg_ne : seg ≠ [] := fun hnil => by
    have hrc := hrc_seg hne_pnc; rw [hnil] at hrc; exact hrc
  have hsp_full : sp = pref ++ [prev] ++ seg ++ suf := by
    rw [hsp_eq, htail_eq]; simp [List.append_assoc]
  have hnodup_full : (pref ++ [prev] ++ seg ++ suf).Nodup :=
    hsp_full ▸ inv.sorted_spine.nodup
  have hprev_notin_pref : prev ∉ pref := fun h =>
    (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp hnodup_full).1).1).2.2 prev h prev List.mem_cons_self rfl
  have hprev_notin_suf : prev ∉ suf := fun h =>
    (List.nodup_append.mp hnodup_full).2.2 prev (by simp) prev h rfl
  have hvs' : ValidSpine
      (Function.update s.heap prev ((s.heap prev).setNext (MarkedPtr.unmarked curr)))
      (some headAddr) (pref ++ [prev] ++ suf) :=
    ValidSpine.excise_after (hsp_full ▸ inv.valid_spine) hlive_p hsuf_sp
      hprev_notin_pref hprev_notin_suf
  have hst_sp : ValidSpine (scotStep s p).1.heap (some headAddr) (pref ++ [prev] ++ suf) := by
    rw [scotStep_of_findAfterLoop htp]; simp only [hunl, hcas, ↓reduceIte]; exact hvs'
  rw [chooseSpine_eq hst_sp, hsp_full]
  have hpos : 0 < seg.length := List.length_pos_iff.mpr hseg_ne
  simp only [List.length_append, List.length_singleton]
  omega

/-- On a non-`insertCAS`/non-`deleteMark` step, the spine either stays identical with identical node
statuses or strictly shrinks in length (via a physical unlink CAS). -/
private theorem spine_monotone_of_not_insertOrMark {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotProgState P K} {p : P} {sp : List ℕ} {rc : P → List ℕ}
    (inv : ScotInvData s.base sp rc) (hfresh : ScotProgFreshInv s)
    (hact : s.base.threads p ≠ .idle) (hfalse : (scotProgStep s p).2 = false)
    (hnoim : ¬ IsInsertOrMarkStep s p) :
    (chooseSpine (scotProgStep s p).1.base = sp ∧
      ∀ a ∈ sp, ((scotProgStep s p).1.base.heap a).status = (s.base.heap a).status) ∨
    (chooseSpine (scotProgStep s p).1.base).length < sp.length := by
  have htp_inv := inv.thread_inv p
  have hsame : ∀ {s' : ScotState P K},
      (∀ a ∈ sp, (s'.heap a).status = (s.base.heap a).status) →
      chooseSpine s' = sp ∧ ∀ a ∈ sp, (s'.heap a).status = (s.base.heap a).status :=
    fun h => ⟨chooseSpine_eq (inv.valid_spine.congr_heap h), h⟩
  have hfin_same : ∀ op prev curr nextPtr
      (hown : ∀ k newNode, op = .insert k newNode → OwnsInsert (s.base.threads p) newNode k),
      ∀ a ∈ sp, ((finishDoFind s.base p op prev curr nextPtr).heap a).status =
        (s.base.heap a).status := by
    intro op prev curr nextPtr hown a ha
    cases op with
    | search _ => rw [finishDoFind_search]
    | delete _ =>
      cases curr with
      | none => rw [finishDoFind_delete_none]
      | some _ => rw [finishDoFind_delete_some]; split_ifs <;> rfl
    | insert k newNode =>
      have hne : a ≠ newNode := fun h => inv.insert_not_spine p newNode k (hown k newNode rfl)
        (h ▸ ha)
      rw [finishDoFind_insert]; split_ifs <;> simp [Function.update_of_ne hne]
  cases htp : s.base.threads p with
  | idle => exact absurd htp hact
  | insertAlloc k =>
    rw [scotProgStep_of_insertAlloc htp]
    refine Or.inl (hsame fun a ha => ?_)
    obtain ⟨nd, hlive⟩ := inv.valid_spine.live_of_mem ha
    have hne : a ≠ s.nextFresh := by
      intro h; rw [h] at hlive
      rw [hfresh.2 s.nextFresh (Nat.le_refl _)] at hlive; cases hlive
    simp [Function.update_of_ne hne]
  | returning res =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_returning htp] at hfalse
    cases hfalse
  | findStart _ =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findStart htp]
    exact Or.inl (hsame fun _ _ => rfl)
  | findAtHead _ =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findAtHead htp]
    exact Or.inl (hsame fun _ _ => rfl)
  | findProtectRead _ _ _ _ =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findProtectRead htp]
    exact Or.inl (hsame fun _ _ => rfl)
  | findAtHeadVal _ ptr =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findAtHeadVal htp]
    refine Or.inl (hsame fun _ _ => ?_)
    split_ifs
    · rfl
    · cases ptr.addr <;> rfl
  | findProtectVal _ _ _ _ ptr =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findProtectVal htp]
    refine Or.inl (hsame fun _ _ => ?_)
    split_ifs
    · rfl
    · rfl
    · cases ptr.addr <;> rfl
    · rfl
  | findScotCheck _ _ _ _ ptr =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findScotCheck htp]
    refine Or.inl (hsame fun _ _ => ?_)
    split_ifs
    · rfl
    · cases ptr.addr <;> rfl
  | insertCAS k newNode prev curr =>
    have hcas_ne : (s.base.heap prev).nextOrNull ≠ MarkedPtr.unmarked curr := by
      simpa [IsInsertOrMarkStep, htp] using hnoim
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_insertCAS htp]
    exact Or.inl (hsame fun _ _ => by simp [hcas_ne])
  | deleteMark k prev curr nextPtr =>
    have hcas_ne : (s.base.heap curr).nextOrNull ≠ MarkedPtr.unmarked nextPtr.addr := by
      simpa [IsInsertOrMarkStep, htp] using hnoim
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_deleteMark htp]
    exact Or.inl (hsame fun _ _ => by simp [hcas_ne])
  | findRetireLoop op prev curr nextPtr walk =>
    rw [threadInv_of_findRetireLoop htp] at htp_inv
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
    have hwalk_rc : walk ∈ rc p := by
      cases hrc : rc p with
      | nil => rw [hrc] at htp_inv; exact False.elim htp_inv.2.2.2.1
      | cons w rest =>
        rw [hrc] at htp_inv
        have hw : walk = w := by cases rest <;> exact htp_inv.2.2.2.1.1
        subst hw; exact List.mem_cons_self
    have hwalk_not_sp : walk ∉ sp := inv.ret_not_spine p walk hwalk_rc
    refine Or.inl (hsame fun a ha => ?_)
    have haw : a ≠ walk := fun h => hwalk_not_sp (h ▸ ha)
    have hfin_ret : ((finishDoFind
        { s.base with heap := Function.update s.base.heap walk (s.base.heap walk).retire }
        p op prev curr nextPtr).heap a).status = (s.base.heap a).status := by
      cases op with
      | search _ => rw [finishDoFind_search]; simp [Function.update_of_ne haw]
      | delete _ =>
        cases curr with
        | none => rw [finishDoFind_delete_none]; simp [Function.update_of_ne haw]
        | some _ =>
          rw [finishDoFind_delete_some]; split_ifs <;> simp [Function.update_of_ne haw]
      | insert k newNode =>
        have han : a ≠ newNode := fun h =>
          inv.insert_not_spine p newNode k (by
            rw [htp, ownsInsert_findRetireLoop, ownsInsert_findStart_insert]; exact ⟨rfl, rfl⟩)
            (h ▸ ha)
        rw [finishDoFind_insert]
        split_ifs <;> simp [Function.update_of_ne han, Function.update_of_ne haw]
    rw [scotStep_of_findRetireLoop htp]; dsimp only
    split_ifs
    · exact hfin_ret
    · cases (s.base.heap walk).nextOrNull.addr with
      | some _ => simp [Function.update_of_ne haw]
      | none => exact hfin_ret
  | findAfterLoop op prev prevNext curr nextPtr =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
    by_cases hunl : (!op.isSearch && decide (prevNext ≠ curr)) = true
    · cases prevNext with
      | none =>
        exact Or.inl (hsame fun _ _ => by
          rw [scotStep_of_findAfterLoop htp]; simp only [hunl, ↓reduceIte])
      | some pn =>
        by_cases hcas : (s.base.heap prev).nextOrNull = MarkedPtr.unmarked (some pn)
        · exact Or.inr (findAfterLoop_unlink_shrinks inv htp hunl hcas)
        · exact Or.inl (hsame fun _ _ => by
            rw [scotStep_of_findAfterLoop htp]; simp only [hunl, hcas, ↓reduceIte])
    · exact Or.inl (hsame fun a ha => by
        rw [scotStep_of_findAfterLoop htp]; simp only [hunl, Bool.false_eq_true, ↓reduceIte]
        exact hfin_same op prev curr nextPtr
          (fun k n hop => by
            rw [htp, hop, ownsInsert_findAfterLoop, ownsInsert_findStart_insert]
            exact ⟨rfl, rfl⟩) a ha)
  | deleteUnlink prev curr nextAddr =>
    rw [threadInv_of_deleteUnlink htp] at htp_inv
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
    obtain ⟨hprot2, _, hcurr_mk, _⟩ := htp_inv
    by_cases hcas : (s.base.heap prev).nextOrNull = MarkedPtr.unmarked (some curr)
    · have hunm_p : (s.base.heap prev).nextOrNull.marked = false := by rw [hcas]; rfl
      obtain ⟨hprev_sp, nd_p, hlive_p, _⟩ :=
        inv.unmarked_mem_spine hprot2.2.1 hprot2.2.2 hunm_p
      have hnext_p : nd_p.next = MarkedPtr.unmarked (some curr) := by
        rwa [HeapSlot.nextOrNull_of_live hlive_p] at hcas
      obtain ⟨pref, tail, nd_p', hsp_eq, hlive_p', htail_sp⟩ :=
        inv.valid_spine.split_at hprev_sp
      have heq_nd := SlotStatus.live.inj (hlive_p'.symm.trans hlive_p)
      subst heq_nd
      rw [hnext_p] at htail_sp
      cases tail with
      | nil => exact False.elim htail_sp
      | cons c' suf =>
        obtain ⟨rfl, nd_c, hlive_c, hsuf_sp⟩ := htail_sp
        have hnc_mk : nd_c.next = MarkedPtr.mkMarked nextAddr := by
          rwa [HeapSlot.nextOrNull_of_live hlive_c] at hcurr_mk
        have hsp_full : sp = pref ++ [prev] ++ [curr] ++ suf := by
          rw [hsp_eq]; simp [List.append_assoc]
        have hnodup_full : (pref ++ [prev] ++ [curr] ++ suf).Nodup :=
          hsp_full ▸ inv.sorted_spine.nodup
        have hprev_notin_pref : prev ∉ pref := fun h =>
          (List.nodup_append.mp (List.nodup_append.mp
            (List.nodup_append.mp hnodup_full).1).1).2.2 prev h prev List.mem_cons_self rfl
        have hprev_notin_suf : prev ∉ suf := fun h =>
          (List.nodup_append.mp hnodup_full).2.2 prev (by simp) prev h rfl
        have hcurr_notin_pref : curr ∉ pref := fun h =>
          (List.nodup_append.mp (List.nodup_append.mp hnodup_full).1).2.2
            curr (by simp [h]) curr List.mem_cons_self rfl
        have hcurr_ne_prev : curr ≠ prev := fun h =>
          (List.nodup_append.mp (List.nodup_append.mp hnodup_full).1).2.2
            prev (by simp) curr List.mem_cons_self h.symm
        have hcurr_notin_suf : curr ∉ suf := fun h =>
          (List.nodup_append.mp hnodup_full).2.2 curr (by simp) curr h rfl
        let heap1 :=
          Function.update s.base.heap prev
            ((s.base.heap prev).setNext (MarkedPtr.unmarked nextAddr))
        let heap2 := Function.update heap1 curr (heap1 curr).retire
        have hvs1 : ValidSpine heap1 (some headAddr) (pref ++ [prev] ++ suf) :=
          ValidSpine.excise_after (hsp_full ▸ inv.valid_spine) hlive_p
            (by rw [hnc_mk] at hsuf_sp; exact hsuf_sp) hprev_notin_pref hprev_notin_suf
        have hvs2 : ValidSpine heap2 (some headAddr) (pref ++ [prev] ++ suf) :=
          hvs1.congr_heap fun a ha => by
            have hne : a ≠ curr := by
              rintro rfl
              simp only [List.mem_append, List.mem_singleton] at ha
              rcases ha with (h1 | h2) | h3
              · exact hcurr_notin_pref h1
              · exact hcurr_ne_prev h2
              · exact hcurr_notin_suf h3
            simp [heap2, Function.update_of_ne hne]
        have hst_sp : ValidSpine (scotStep s.base p).1.heap (some headAddr)
            (pref ++ [prev] ++ suf) := by
          rw [scotStep_of_deleteUnlink htp]; simp only [hcas, ↓reduceIte]; exact hvs2
        right
        rw [chooseSpine_eq hst_sp, hsp_full]
        simp only [List.length_append, List.length_singleton]
        omega
    · exact Or.inl (hsame fun _ _ => by rw [scotStep_of_deleteUnlink htp]; simp [hcas])

/-- A phase `ph` is aligned ("good") with a frozen spine `S` and frozen heap `H` if every pointer
it holds belongs to `S` with the exact frozen `nextOrNull`, so it will never restart. -/
private def IsGoodPhase {K : Type u} (H : ℕ → HeapSlot K) (S : List ℕ) : ScotPhase K → Prop
  | .findStart _ => True
  | .findAtHead _ => True
  | .findAtHeadVal _ ptr => (H headAddr).nextOrNull = ptr
  | .findProtectRead _ prev prevNext curr =>
    prev ∈ S ∧ (H prev).nextOrNull = MarkedPtr.unmarked (some prevNext) ∧ curr ∈ S
  | .findProtectVal _ prev prevNext curr ptr =>
    prev ∈ S ∧ (H prev).nextOrNull = MarkedPtr.unmarked (some prevNext) ∧ curr ∈ S ∧
    (H curr).nextOrNull = ptr
  | .findScotCheck _ prev prevNext curr ptr =>
    prev ∈ S ∧ (H prev).nextOrNull = MarkedPtr.unmarked (some prevNext) ∧ curr ∈ S ∧
    (H curr).nextOrNull = ptr ∧ ptr.marked = true
  | .findAfterLoop _ prev prevNext curr nextPtr =>
    prev ∈ S ∧ (H prev).nextOrNull = MarkedPtr.unmarked prevNext ∧
    (∀ c, curr = some c → c ∈ S ∧ (H c).nextOrNull = nextPtr ∧ nextPtr.marked = false)
  | .insertCAS _ _ prev curr =>
    prev ∈ S ∧ (H prev).nextOrNull = MarkedPtr.unmarked curr
  | .deleteMark _ _ curr nextPtr =>
    curr ∈ S ∧ (H curr).nextOrNull = MarkedPtr.unmarked nextPtr.addr
  | .returning _ => True
  | _ => False

/-- Per-thread local progress rank once the spine `S` and spine statuses `H` are frozen. -/
private noncomputable def frozenRank {P K : Type u} (H : ℕ → HeapSlot K) (S : List ℕ)
    (s : ScotProgState P K) (p : P) : ℕ := by
  classical
  exact
    let L := S.length + 2
    let baseMax := 4 * L + 6
    match s.base.threads p with
    | .idle => 0
    | .returning _ => 1
    | .insertCAS k newNode prev curr =>
      if IsGoodPhase H S (.insertCAS k newNode prev curr) then 2 else baseMax + 1
    | .deleteMark k prev curr nextPtr =>
      if IsGoodPhase H S (.deleteMark k prev curr nextPtr) then 2 else baseMax + 1
    | .deleteUnlink _ _ _ => baseMax + 1
    | .insertAlloc _ => baseMax + 1
    | .findStart _ => 4 * L + 5
    | .findAtHead _ => 4 * L + 4
    | .findAtHeadVal op ptr =>
      if IsGoodPhase H S (.findAtHeadVal op ptr) then 4 * L + 3 else baseMax + 1
    | .findProtectRead op prev prevNext curr =>
      if IsGoodPhase H S (.findProtectRead op prev prevNext curr) then
        4 * (L - spinePos curr S) + 2
      else baseMax + 5
    | .findProtectVal op prev prevNext curr ptr =>
      if IsGoodPhase H S (.findProtectVal op prev prevNext curr ptr) then
        4 * (L - spinePos curr S) + 1
      else if (s.base.heap curr).nextOrNull = ptr then baseMax + 4 else baseMax + 6
    | .findScotCheck op prev prevNext curr ptr =>
      if IsGoodPhase H S (.findScotCheck op prev prevNext curr ptr) then
        4 * (L - spinePos curr S)
      else baseMax + 3
    | .findAfterLoop op prev prevNext curr nextPtr =>
      if IsGoodPhase H S (.findAfterLoop op prev prevNext curr nextPtr) then 3 else baseMax + 2
    | .findRetireLoop _ _ curr _ walk =>
      baseMax + 10 + retChainLen s.base.heap walk curr

private theorem frozenRank_finishDoFind_le {P K : Type u} [DecidableEq P] [LinearOrder K]
    {H : ℕ → HeapSlot K} {S : List ℕ} {s : ScotProgState P K} {p : P}
    {op : OpKind K} {prev : ℕ} {curr : Option ℕ} {nextPtr : MarkedPtr} :
    frozenRank H S { s with base := finishDoFind s.base p op prev curr nextPtr } p ≤
      4 * (S.length + 2) + 7 := by
  classical
  unfold frozenRank
  cases op with
  | search _ => rw [finishDoFind_search]; simp only [Function.update_self]; omega
  | insert _ _ =>
    rw [finishDoFind_insert]; split_ifs
    · simp only [Function.update_self]; omega
    · simp only [Function.update_self]; split_ifs <;> omega
  | delete _ =>
    cases curr with
    | none => rw [finishDoFind_delete_none]; simp only [Function.update_self]; omega
    | some _ =>
      rw [finishDoFind_delete_some]; split_ifs
      · simp only [Function.update_self]; split_ifs <;> omega
      · simp only [Function.update_self]; omega

private theorem frozenRank_step_other {P K : Type u} [DecidableEq P] [LinearOrder K]
    {H : ℕ → HeapSlot K} {S : List ℕ} {s : ScotProgState P K} {p q : P}
    {rc : P → List ℕ}
    (inv : ScotInvData s.base S rc) (hfresh : ScotProgFreshInv s)
    (hact : s.base.threads p ≠ .idle) (hfalse : (scotProgStep s p).2 = false)
    (hnoim : ¬ IsInsertOrMarkStep s p)
    (hno_shrink : (chooseSpine (scotProgStep s p).1.base).length = S.length)
    (hqp : q ≠ p) :
    frozenRank H S (scotProgStep s p).1 q = frozenRank H S s q := by
  have hth_eq : (scotProgStep s p).1.base.threads q = s.base.threads q := by
    cases htp : s.base.threads p with
    | idle => exact absurd htp hact
    | insertAlloc _ => rw [scotProgStep_of_insertAlloc htp]; simp [Function.update_of_ne hqp]
    | findStart _ | findAtHead _ | findAtHeadVal _ _ | findProtectRead _ _ _ _
    | findProtectVal _ _ _ _ _ | findScotCheck _ _ _ _ _ | findAfterLoop _ _ _ _ _
    | findRetireLoop _ _ _ _ _ | insertCAS _ _ _ _ | deleteMark _ _ _ _
    | deleteUnlink _ _ _ | returning _ =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
      exact scotStep_threads_other s.base hqp
  have htp_inv := inv.thread_inv p
  have hnext_pres : ∀ c, (s.base.heap c).IsLiveOrRetired → NotInsertOwned s.base.threads c →
      ((scotProgStep s p).1.base.heap c).nextOrNull = (s.base.heap c).nextOrNull := by
    intro c hlr hnio
    have hfin_nx : ∀ op prev curr nextPtr
        (hown : ∀ k newNode, op = .insert k newNode → OwnsInsert (s.base.threads p) newNode k),
        ((finishDoFind s.base p op prev curr nextPtr).heap c).nextOrNull =
          (s.base.heap c).nextOrNull := by
      intro op prev curr nextPtr hown
      cases op with
      | search _ => rw [finishDoFind_search]
      | delete _ =>
        cases curr with
        | none => rw [finishDoFind_delete_none]
        | some _ => rw [finishDoFind_delete_some]; split_ifs <;> rfl
      | insert k newNode =>
        have hne : c ≠ newNode := fun h => hnio p k (h ▸ hown k newNode rfl)
        rw [finishDoFind_insert]; split_ifs <;> simp [Function.update_of_ne hne]
    cases htp : s.base.threads p with
    | idle => exact absurd htp hact
    | insertAlloc _ =>
      rw [scotProgStep_of_insertAlloc htp]
      have hne : c ≠ s.nextFresh := by
        intro h; rw [h] at hlr
        rcases hlr with ⟨nd, hl | hr⟩ <;> rw [hfresh.2 s.nextFresh (Nat.le_refl _)] at * <;>
          first | cases hl | cases hr
      simp [Function.update_of_ne hne]
    | findStart _ =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findStart htp]
    | findAtHead _ =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findAtHead htp]
    | findProtectRead _ _ _ _ =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findProtectRead htp]
    | returning _ =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_returning htp]
    | findAtHeadVal _ ptr =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findAtHeadVal htp]
      split_ifs
      · rfl
      · cases ptr.addr <;> rfl
    | findProtectVal _ _ _ _ ptr =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findProtectVal htp]
      split_ifs
      · rfl
      · rfl
      · cases ptr.addr <;> rfl
      · rfl
    | findScotCheck _ _ _ _ ptr =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findScotCheck htp]
      split_ifs
      · rfl
      · cases ptr.addr <;> rfl
    | insertCAS _ _ prev curr =>
      have hne : (s.base.heap prev).nextOrNull ≠ MarkedPtr.unmarked curr := by
        simpa [IsInsertOrMarkStep, htp] using hnoim
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_insertCAS htp]
      simp [hne]
    | deleteMark _ _ curr nextPtr =>
      have hne : (s.base.heap curr).nextOrNull ≠ MarkedPtr.unmarked nextPtr.addr := by
        simpa [IsInsertOrMarkStep, htp] using hnoim
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_deleteMark htp]
      simp [hne]
    | findAfterLoop op prev prevNext curr nextPtr =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])] at hno_shrink ⊢
      by_cases hunl : (!op.isSearch && decide (prevNext ≠ curr)) = true
      · cases prevNext with
        | none => rw [scotStep_of_findAfterLoop htp]; simp only [hunl, ↓reduceIte]
        | some pn =>
          by_cases hcas : (s.base.heap prev).nextOrNull = MarkedPtr.unmarked (some pn)
          · have hlt := findAfterLoop_unlink_shrinks inv htp hunl hcas
            dsimp only at hno_shrink; omega
          · rw [scotStep_of_findAfterLoop htp]; simp only [hunl, hcas, ↓reduceIte]
      · rw [scotStep_of_findAfterLoop htp]; simp only [hunl, Bool.false_eq_true, ↓reduceIte]
        exact hfin_nx op prev curr nextPtr (fun k n hop => by
          rw [htp, hop, ownsInsert_findAfterLoop, ownsInsert_findStart_insert]; exact ⟨rfl, rfl⟩)
    | findRetireLoop op prev curr nextPtr walk =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
      have hret_nx : ∀ w, ((Function.update s.base.heap w (s.base.heap w).retire) c).nextOrNull =
          (s.base.heap c).nextOrNull := fun w => by
        by_cases hcw : c = w
        · subst hcw; simp [Function.update_self]
        · simp [Function.update_of_ne hcw]
      have hfin_ret_nx : ((finishDoFind
          { s.base with heap := Function.update s.base.heap walk (s.base.heap walk).retire }
          p op prev curr nextPtr).heap c).nextOrNull = (s.base.heap c).nextOrNull := by
        cases op with
        | search _ => rw [finishDoFind_search]; exact hret_nx walk
        | delete _ =>
          cases curr with
          | none => rw [finishDoFind_delete_none]; exact hret_nx walk
          | some _ => rw [finishDoFind_delete_some]; split_ifs <;> exact hret_nx walk
        | insert k newNode =>
          have hne : c ≠ newNode := fun h => hnio p k (h ▸ by
            rw [htp, ownsInsert_findRetireLoop, ownsInsert_findStart_insert]; exact ⟨rfl, rfl⟩)
          rw [finishDoFind_insert]; split_ifs <;> simp [Function.update_of_ne hne, hret_nx walk]
      rw [scotStep_of_findRetireLoop htp]; dsimp only
      split_ifs
      · exact hfin_ret_nx
      · cases (s.base.heap walk).nextOrNull.addr with
        | some _ => exact hret_nx walk
        | none => exact hfin_ret_nx
    | deleteUnlink prev curr nextAddr =>
      rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])] at hno_shrink ⊢
      by_cases hcas : (s.base.heap prev).nextOrNull = MarkedPtr.unmarked (some curr)
      · exfalso
        rcases spine_monotone_of_not_insertOrMark inv hfresh hact hfalse hnoim with ⟨_, hst⟩ | hlt
        · rw [threadInv_of_deleteUnlink htp] at htp_inv
          have hunm_p : (s.base.heap prev).nextOrNull.marked = false := by rw [hcas]; rfl
          obtain ⟨hprev_sp, nd_p, hlive_p, _⟩ :=
            inv.unmarked_mem_spine htp_inv.1.2.1 htp_inv.1.2.2 hunm_p
          have hnext_p : nd_p.next = MarkedPtr.unmarked (some curr) := by
            rwa [HeapSlot.nextOrNull_of_live hlive_p] at hcas
          have hcurr_sp : curr ∈ S :=
            inv.valid_spine.next_mem hprev_sp hlive_p (by rw [hnext_p]; rfl)
          obtain ⟨nd_c, hlive_c⟩ := inv.valid_spine.live_of_mem hcurr_sp
          have hst_c := hst curr hcurr_sp
          rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]),
            scotStep_of_deleteUnlink htp] at hst_c
          simp only [hcas, ↓reduceIte] at hst_c
          rw [Function.update_self] at hst_c
          by_cases hcp : curr = prev
          · subst hcp
            have h1 : (Function.update s.base.heap curr
                ((s.base.heap curr).setNext (MarkedPtr.unmarked nextAddr)) curr).status =
                .live { nd_p with next := MarkedPtr.unmarked nextAddr } := by
              rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_p]
            rw [HeapSlot.retire_status_of_live h1, hlive_c] at hst_c; cases hst_c
          · have h1 : (Function.update s.base.heap prev
                ((s.base.heap prev).setNext (MarkedPtr.unmarked nextAddr)) curr).status =
                .live nd_c := by
              rw [Function.update_of_ne hcp, hlive_c]
            rw [HeapSlot.retire_status_of_live h1, hlive_c] at hst_c; cases hst_c
        · rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])] at hlt
          dsimp only at hlt hno_shrink; omega
      · rw [scotStep_of_deleteUnlink htp]; simp [hcas]
  dsimp only [frozenRank]
  rw [hth_eq]
  cases hq : s.base.threads q with
  | idle | insertAlloc _ | findStart _ | findAtHead _ | findAtHeadVal _ _
  | findProtectRead _ _ _ _ | findScotCheck _ _ _ _ _ | findAfterLoop _ _ _ _ _
  | insertCAS _ _ _ _ | deleteMark _ _ _ _ | deleteUnlink _ _ _ | returning _ => rfl
  | findProtectVal op_q prev_q prevNext_q curr_q ptr_q =>
    have htq := (threadInv_of_findProtectVal hq).mp (inv.thread_inv q)
    dsimp only
    rw [hnext_pres curr_q htq.2.2.1.2.1 htq.2.2.1.2.2]
  | findRetireLoop op_q prev_q curr_q nextPtr_q walk_q =>
    have htq := (threadInv_of_findRetireLoop hq).mp (inv.thread_inv q)
    have hrc_q : RetireChain s.base.heap walk_q curr_q (rc q) := htq.2.2.2.1
    have hagree : ∀ a ∈ rc q,
        ((scotProgStep s p).1.base.heap a).status = (s.base.heap a).status := by
      intro a ha
      have ha_not_sp : a ∉ S := inv.ret_not_spine q a ha
      obtain ⟨nd_a, hlive_a, _⟩ := hrc_q.mem_live_marked ha
      have hfin_ag : ∀ op prev curr nextPtr
          (hown : ∀ k newNode, op = .insert k newNode → OwnsInsert (s.base.threads p) newNode k),
          ((finishDoFind s.base p op prev curr nextPtr).heap a).status =
            (s.base.heap a).status := by
        intro op prev curr nextPtr hown
        cases op with
        | search _ => rw [finishDoFind_search]
        | delete _ =>
          cases curr with
          | none => rw [finishDoFind_delete_none]
          | some _ => rw [finishDoFind_delete_some]; split_ifs <;> rfl
        | insert k newNode =>
          have han : a ≠ newNode := fun h =>
            inv.insert_not_ret p q newNode k (hown k newNode rfl) (h ▸ ha)
          rw [finishDoFind_insert]; split_ifs <;> simp [Function.update_of_ne han]
      cases htp : s.base.threads p with
      | idle => exact absurd htp hact
      | insertAlloc _ =>
        rw [scotProgStep_of_insertAlloc htp]
        have han : a ≠ s.nextFresh := by
          intro h; rw [h] at hlive_a
          rw [hfresh.2 s.nextFresh (Nat.le_refl _)] at hlive_a; cases hlive_a
        simp [Function.update_of_ne han]
      | findStart _ =>
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findStart htp]
      | findAtHead _ =>
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findAtHead htp]
      | findProtectRead _ _ _ _ =>
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findProtectRead htp]
      | returning _ =>
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_returning htp]
      | findAtHeadVal _ ptr =>
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findAtHeadVal htp]
        split_ifs
        · rfl
        · cases ptr.addr <;> rfl
      | findProtectVal _ _ _ _ ptr =>
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findProtectVal htp]
        split_ifs
        · rfl
        · rfl
        · cases ptr.addr <;> rfl
        · rfl
      | findScotCheck _ _ _ _ ptr =>
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findScotCheck htp]
        split_ifs
        · rfl
        · cases ptr.addr <;> rfl
      | insertCAS _ _ prev curr =>
        have hne : (s.base.heap prev).nextOrNull ≠ MarkedPtr.unmarked curr := by
          simpa [IsInsertOrMarkStep, htp] using hnoim
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_insertCAS htp]
        simp [hne]
      | deleteMark _ _ curr nextPtr =>
        have hne : (s.base.heap curr).nextOrNull ≠ MarkedPtr.unmarked nextPtr.addr := by
          simpa [IsInsertOrMarkStep, htp] using hnoim
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_deleteMark htp]
        simp [hne]
      | findAfterLoop op prev prevNext curr nextPtr =>
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])] at hno_shrink ⊢
        by_cases hunl : (!op.isSearch && decide (prevNext ≠ curr)) = true
        · cases prevNext with
          | none => rw [scotStep_of_findAfterLoop htp]; simp only [hunl, ↓reduceIte]
          | some pn =>
            by_cases hcas : (s.base.heap prev).nextOrNull = MarkedPtr.unmarked (some pn)
            · have hlt := findAfterLoop_unlink_shrinks inv htp hunl hcas
              dsimp only at hno_shrink; omega
            · rw [scotStep_of_findAfterLoop htp]; simp only [hunl, hcas, ↓reduceIte]
        · rw [scotStep_of_findAfterLoop htp]; simp only [hunl, Bool.false_eq_true, ↓reduceIte]
          exact hfin_ag op prev curr nextPtr (fun k n hop => by
            rw [htp, hop, ownsInsert_findAfterLoop, ownsInsert_findStart_insert]; exact ⟨rfl, rfl⟩)
      | findRetireLoop op prev curr nextPtr walk =>
        rw [threadInv_of_findRetireLoop htp] at htp_inv
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
        have hwalk_rc : walk ∈ rc p := by
          cases hrc : rc p with
          | nil => rw [hrc] at htp_inv; exact False.elim htp_inv.2.2.2.1
          | cons w rest =>
            rw [hrc] at htp_inv
            have hw : walk = w := by cases rest <;> exact htp_inv.2.2.2.1.1
            subst hw; exact List.mem_cons_self
        have haw : a ≠ walk := fun h => inv.ret_disj p q walk (Ne.symm hqp) hwalk_rc (h ▸ ha)
        have hfin_ret : ((finishDoFind
            { s.base with heap := Function.update s.base.heap walk (s.base.heap walk).retire }
            p op prev curr nextPtr).heap a).status = (s.base.heap a).status := by
          cases op with
          | search _ => rw [finishDoFind_search]; simp [Function.update_of_ne haw]
          | delete _ =>
            cases curr with
            | none => rw [finishDoFind_delete_none]; simp [Function.update_of_ne haw]
            | some _ =>
              rw [finishDoFind_delete_some]; split_ifs <;> simp [Function.update_of_ne haw]
          | insert k newNode =>
            have han : a ≠ newNode := fun h =>
              inv.insert_not_ret p q newNode k (by
                rw [htp, ownsInsert_findRetireLoop, ownsInsert_findStart_insert]; exact ⟨rfl, rfl⟩)
                (h ▸ ha)
            rw [finishDoFind_insert]
            split_ifs <;> simp [Function.update_of_ne han, Function.update_of_ne haw]
        rw [scotStep_of_findRetireLoop htp]; dsimp only
        split_ifs
        · exact hfin_ret
        · cases (s.base.heap walk).nextOrNull.addr with
          | some _ => simp [Function.update_of_ne haw]
          | none => exact hfin_ret
      | deleteUnlink prev curr nextAddr =>
        rw [threadInv_of_deleteUnlink htp] at htp_inv
        rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
        by_cases hcas : (s.base.heap prev).nextOrNull = MarkedPtr.unmarked (some curr)
        · have hunm_p : (s.base.heap prev).nextOrNull.marked = false := by rw [hcas]; rfl
          obtain ⟨hprev_sp, nd_p, hlive_p, _⟩ :=
            inv.unmarked_mem_spine htp_inv.1.2.1 htp_inv.1.2.2 hunm_p
          have hnext_p : nd_p.next = MarkedPtr.unmarked (some curr) := by
            rwa [HeapSlot.nextOrNull_of_live hlive_p] at hcas
          have hcurr_sp : curr ∈ S :=
            inv.valid_spine.next_mem hprev_sp hlive_p (by rw [hnext_p]; rfl)
          have hap : a ≠ prev := fun h => ha_not_sp (h ▸ hprev_sp)
          have hac : a ≠ curr := fun h => ha_not_sp (h ▸ hcurr_sp)
          rw [scotStep_of_deleteUnlink htp]
          simp [hcas, Function.update_of_ne hac, Function.update_of_ne hap]
        · rw [scotStep_of_deleteUnlink htp]; simp [hcas]
    have hrc_q' : RetireChain (scotProgStep s p).1.base.heap walk_q curr_q (rc q) :=
      hrc_q.congr_heap hagree
    dsimp only
    rw [retChainLen_eq hrc_q', retChainLen_eq hrc_q]

private theorem frozenRank_step_self_lt {P K : Type u} [DecidableEq P] [LinearOrder K]
    {H : ℕ → HeapSlot K} {S : List ℕ} {s : ScotProgState P K} {p : P} {rc : P → List ℕ}
    (inv : ScotInvData s.base S rc)
    (hagree_H : ∀ a ∈ S, (s.base.heap a).status = (H a).status)
    (hact : s.base.threads p ≠ .idle) (hfalse : (scotProgStep s p).2 = false)
    (hnoim : ¬ IsInsertOrMarkStep s p)
    (hno_shrink : (chooseSpine (scotProgStep s p).1.base).length = S.length) :
    frozenRank H S (scotProgStep s p).1 p < frozenRank H S s p := by
  classical
  have hnext_H : ∀ a ∈ S, (s.base.heap a).nextOrNull = (H a).nextOrNull := fun a ha =>
    nextOrNull_eq_of_status_eq (hagree_H a ha)
  have hhd_S : headAddr ∈ S := by
    cases S with
    | nil => exact False.elim inv.valid_spine
    | cons x _ => obtain ⟨rfl, _⟩ := inv.valid_spine; exact List.mem_cons_self
  have htp_inv := inv.thread_inv p
  have hnd_S : S.Nodup := inv.sorted_spine.nodup
  cases htp : s.base.threads p with
  | idle => exact absurd htp hact
  | returning res =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_returning htp] at hfalse
    cases hfalse
  | insertAlloc k =>
    rw [scotProgStep_of_insertAlloc htp]
    dsimp only [frozenRank]; rw [htp]; dsimp only; rw [Function.update_self]; dsimp only; omega
  | findStart op =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findStart htp]
    dsimp only [frozenRank]; rw [htp]; dsimp only; rw [Function.update_self]; dsimp only; omega
  | findAtHead op =>
    have hgood : IsGoodPhase H S (.findAtHeadVal op (s.base.heap headAddr).nextOrNull) := by
      simp [IsGoodPhase, hnext_H headAddr hhd_S]
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findAtHead htp]
    dsimp only [frozenRank]; rw [htp]; dsimp only; rw [Function.update_self]
    simp only [hgood, ↓reduceIte]; omega
  | findAtHeadVal op ptr =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findAtHeadVal htp]
    dsimp only [frozenRank]; rw [htp]; dsimp only
    by_cases hgood : IsGoodPhase H S (.findAtHeadVal op ptr)
    · have heq_ptr : (s.base.heap headAddr).nextOrNull = ptr :=
        (hnext_H headAddr hhd_S).trans hgood
      have hne_false : ¬ (s.base.heap headAddr).nextOrNull ≠ ptr := not_not.mpr heq_ptr
      simp only [hgood, ↓reduceIte, hne_false]
      obtain ⟨nxt, hhd⟩ := inv.head_live
      have hptr_eq : ptr = MarkedPtr.unmarked nxt := by
        rw [← heq_ptr, HeapSlot.nextOrNull_of_live hhd]
      cases hnxt : nxt with
      | none =>
        have hpa : ptr.addr = none := by rw [hptr_eq, hnxt]; rfl
        rw [hpa]; dsimp only; rw [Function.update_self]; dsimp only
        have hgood' : IsGoodPhase H S (.findAfterLoop op headAddr none none ptr) := by
          refine ⟨hhd_S, ?_, fun _ h => by cases h⟩
          rw [← hnext_H headAddr hhd_S, heq_ptr, hptr_eq, hnxt]
        simp only [hgood', ↓reduceIte]; omega
      | some a =>
        have hpa : ptr.addr = some a := by rw [hptr_eq, hnxt]; rfl
        rw [hpa]; dsimp only; rw [Function.update_self]; dsimp only
        have ha_S : a ∈ S := inv.valid_spine.next_mem hhd_S hhd (by rw [hnxt]; rfl)
        have hpos_ge : 1 ≤ spinePos a S := by
          have := spinePos_next hnd_S inv.valid_spine hhd_S hhd (by rw [hnxt]; rfl)
          omega
        have hgood' : IsGoodPhase H S (.findProtectRead op headAddr a a) := by
          refine ⟨hhd_S, ?_, ha_S⟩
          rw [← hnext_H headAddr hhd_S, heq_ptr, hptr_eq, hnxt]
        simp only [hgood', ↓reduceIte]; omega
    · have hne : (s.base.heap headAddr).nextOrNull ≠ ptr := fun h =>
        hgood ((hnext_H headAddr hhd_S).symm.trans h)
      simp only [hgood, ne_eq, hne, not_false_eq_true, ↓reduceIte]
      rw [Function.update_self]; dsimp only; omega
  | findProtectRead op prev prevNext curr =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findProtectRead htp]
    dsimp only [frozenRank]; rw [htp]; dsimp only; rw [Function.update_self]; dsimp only
    by_cases hgood : IsGoodPhase H S (.findProtectRead op prev prevNext curr)
    · have hgood' : IsGoodPhase H S
          (.findProtectVal op prev prevNext curr (s.base.heap curr).nextOrNull) :=
        ⟨hgood.1, hgood.2.1, hgood.2.2, (hnext_H curr hgood.2.2).symm⟩
      simp only [hgood, hgood', ↓reduceIte]; omega
    · simp only [hgood, ↓reduceIte]
      split_ifs <;> omega
  | findProtectVal op prev prevNext curr ptr =>
    rw [threadInv_of_findProtectVal htp] at htp_inv
    obtain ⟨_, _, hprot1, _, _, _, _⟩ := htp_inv
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findProtectVal htp]
    dsimp only [frozenRank]; rw [htp]; dsimp only
    by_cases hgood : IsGoodPhase H S (.findProtectVal op prev prevNext curr ptr)
    · have ⟨hprev_S, hprev_nx, hcurr_S, hcurr_nx⟩ := hgood
      have heq_ptr : (s.base.heap curr).nextOrNull = ptr := (hnext_H curr hcurr_S).trans hcurr_nx
      have hne_false : ¬ (s.base.heap curr).nextOrNull ≠ ptr := not_not.mpr heq_ptr
      have hpos_lt : spinePos curr S < S.length := spinePos_lt_length hcurr_S
      simp only [hgood, hne_false, ↓reduceIte]
      cases hmk : ptr.marked with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [Function.update_self]; dsimp only
        have hgood' : IsGoodPhase H S (.findScotCheck op prev prevNext curr ptr) :=
          ⟨hprev_S, hprev_nx, hcurr_S, hcurr_nx, hmk⟩
        simp only [hgood', ↓reduceIte]; omega
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        by_cases hk : (!keyLtVal (s.base.heap curr).keyOrNone op.key) = true
        · simp only [hk, ↓reduceIte]; rw [Function.update_self]; dsimp only
          have hgood' : IsGoodPhase H S
              (.findAfterLoop op prev (some prevNext) (some curr) ptr) :=
            ⟨hprev_S, hprev_nx, fun c hc => by
              cases Option.some.inj hc; exact ⟨hcurr_S, hcurr_nx, hmk⟩⟩
          simp only [hgood', ↓reduceIte]; omega
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨nd_c, hlive_c⟩ := inv.valid_spine.live_of_mem hcurr_S
          have hptr_unm : ptr = MarkedPtr.unmarked ptr.addr := by
            cases ptr with | mk pa pm => cases hmk; rfl
          cases hpa : ptr.addr with
          | none =>
            dsimp only; rw [Function.update_self]; dsimp only
            have hgood' : IsGoodPhase H S (.findAfterLoop op curr none none ptr) := by
              refine ⟨hcurr_S, ?_, fun _ h => by cases h⟩
              rw [hcurr_nx, hptr_unm, hpa]
            simp only [hgood', ↓reduceIte]; omega
          | some a =>
            dsimp only; rw [Function.update_self]; dsimp only
            have hnc_addr : nd_c.next.addr = some a := by
              have hnd_eq : nd_c.next = ptr := by
                rwa [HeapSlot.nextOrNull_of_live hlive_c] at heq_ptr
              rw [hnd_eq, hpa]
            have ha_S : a ∈ S := inv.valid_spine.next_mem hcurr_S hlive_c hnc_addr
            have hpos_a := spinePos_next hnd_S inv.valid_spine hcurr_S hlive_c hnc_addr
            have hgood' : IsGoodPhase H S (.findProtectRead op curr a a) := by
              refine ⟨hcurr_S, ?_, ha_S⟩
              rw [hcurr_nx, hptr_unm, hpa]
            simp only [hgood', ↓reduceIte]; omega
    · simp only [hgood, ↓reduceIte]
      by_cases hchg : (s.base.heap curr).nextOrNull ≠ ptr
      · simp only [ne_eq, hchg, not_false_eq_true, ↓reduceIte]
        rw [Function.update_self]; dsimp only; split_ifs <;> omega
      · have heq_ptr : (s.base.heap curr).nextOrNull = ptr := not_not.mp hchg
        simp only [ne_eq, heq_ptr, not_true_eq_false, ↓reduceIte]
        cases hmk : ptr.marked with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [Function.update_self]; dsimp only; split_ifs <;> omega
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          by_cases hk : (!keyLtVal (s.base.heap curr).keyOrNone op.key) = true
          · simp only [hk, ↓reduceIte]; rw [Function.update_self]; dsimp only
            split_ifs <;> omega
          · simp only [hk, Bool.false_eq_true, ↓reduceIte]
            have hunm_c : (s.base.heap curr).nextOrNull.marked = false := by
              rw [heq_ptr]; exact hmk
            obtain ⟨hcurr_S, nd_c, hlive_c, _⟩ :=
              inv.unmarked_mem_spine hprot1.2.1 hprot1.2.2 hunm_c
            have hptr_unm : ptr = MarkedPtr.unmarked ptr.addr := by
              cases ptr with | mk pa pm => cases hmk; rfl
            have hcurr_nx : (H curr).nextOrNull = MarkedPtr.unmarked ptr.addr :=
              (hnext_H curr hcurr_S).symm.trans (heq_ptr.trans hptr_unm)
            cases hpa : ptr.addr with
            | none =>
              dsimp only; rw [Function.update_self]; dsimp only
              have hgood' : IsGoodPhase H S (.findAfterLoop op curr none none ptr) :=
                ⟨hcurr_S, by rw [hcurr_nx, hpa], fun _ h => by cases h⟩
              simp only [hgood', ↓reduceIte]; omega
            | some a =>
              dsimp only; rw [Function.update_self]; dsimp only
              have hnc_addr : nd_c.next.addr = some a := by
                have hnd_eq : nd_c.next = ptr := by
                  rwa [HeapSlot.nextOrNull_of_live hlive_c] at heq_ptr
                rw [hnd_eq, hpa]
              have ha_S : a ∈ S := inv.valid_spine.next_mem hcurr_S hlive_c hnc_addr
              have hgood' : IsGoodPhase H S (.findProtectRead op curr a a) :=
                ⟨hcurr_S, by rw [hcurr_nx, hpa], ha_S⟩
              simp only [hgood', ↓reduceIte]; omega
  | findScotCheck op prev prevNext curr ptr =>
    rw [threadInv_of_findScotCheck htp] at htp_inv
    obtain ⟨hprot2, _, _, _, hpmk, hcurr_eq, _, hmp, _⟩ := htp_inv
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp]), scotStep_of_findScotCheck htp]
    dsimp only [frozenRank]; rw [htp]; dsimp only
    by_cases hgood : IsGoodPhase H S (.findScotCheck op prev prevNext curr ptr)
    · have ⟨hprev_S, hprev_nx, hcurr_S, hcurr_nx, _⟩ := hgood
      have hsc_ok : (s.base.heap prev).nextOrNull = MarkedPtr.unmarked (some prevNext) :=
        (hnext_H prev hprev_S).trans hprev_nx
      have hne_false : ¬ (s.base.heap prev).nextOrNull ≠ MarkedPtr.unmarked (some prevNext) :=
        not_not.mpr hsc_ok
      have hpos_lt : spinePos curr S < S.length := spinePos_lt_length hcurr_S
      simp only [hgood, hne_false, ↓reduceIte]
      obtain ⟨nd_c, hlive_c⟩ := inv.valid_spine.live_of_mem hcurr_S
      cases hpa : ptr.addr with
      | none =>
        dsimp only; rw [Function.update_self]; dsimp only
        have hgood' : IsGoodPhase H S (.findAfterLoop op prev (some prevNext) none ptr) :=
          ⟨hprev_S, hprev_nx, fun _ h => by cases h⟩
        simp only [hgood', ↓reduceIte]; omega
      | some a =>
        dsimp only; rw [Function.update_self]; dsimp only
        have hnc_addr : nd_c.next.addr = some a := by
          have hnd_eq : nd_c.next = ptr := by
            rwa [HeapSlot.nextOrNull_of_live hlive_c] at hcurr_eq
          rw [hnd_eq, hpa]
        have ha_S : a ∈ S := inv.valid_spine.next_mem hcurr_S hlive_c hnc_addr
        have hpos_a := spinePos_next hnd_S inv.valid_spine hcurr_S hlive_c hnc_addr
        have hgood' : IsGoodPhase H S (.findProtectRead op prev prevNext a) :=
          ⟨hprev_S, hprev_nx, ha_S⟩
        simp only [hgood', ↓reduceIte]; omega
    · have hsc_fail : (s.base.heap prev).nextOrNull ≠ MarkedPtr.unmarked (some prevNext) := by
        intro hok
        have hunm_p : (s.base.heap prev).nextOrNull.marked = false := by rw [hok]; rfl
        obtain ⟨hprev_S, nd_p, hlive_p, _⟩ :=
          inv.unmarked_mem_spine hprot2.2.1 hprot2.2.2 hunm_p
        have hnext_p : nd_p.next = MarkedPtr.unmarked (some prevNext) := by
          rwa [HeapSlot.nextOrNull_of_live hlive_p] at hok
        have hpn_S : prevNext ∈ S :=
          inv.valid_spine.next_mem hprev_S hlive_p (by rw [hnext_p]; rfl)
        have hcurr_S : curr ∈ S := (hmp hpn_S).target_mem_spine inv.valid_spine hpn_S
        exact hgood ⟨hprev_S, (hnext_H prev hprev_S).symm.trans hok, hcurr_S,
          (hnext_H curr hcurr_S).symm.trans hcurr_eq, hpmk⟩
      simp only [hgood, ne_eq, hsc_fail, not_false_eq_true, ↓reduceIte]
      rw [Function.update_self]; dsimp only; omega
  | findAfterLoop op prev prevNext curr nextPtr =>
    rw [threadInv_of_findAfterLoop htp] at htp_inv
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])] at hno_shrink ⊢
    obtain ⟨_, _, _, hnone_eq, _, _⟩ := htp_inv
    have hno_unlink : ∀ pn, prevNext = some pn →
        (!op.isSearch && decide (some pn ≠ curr)) = true →
        (s.base.heap prev).nextOrNull ≠ MarkedPtr.unmarked (some pn) := by
      intro pn hpn hunl hcas
      subst hpn
      have hlt := findAfterLoop_unlink_shrinks inv htp hunl hcas
      dsimp only at hno_shrink; omega
    dsimp only [frozenRank]; rw [scotStep_of_findAfterLoop htp, htp]; dsimp only
    by_cases hgood : IsGoodPhase H S (.findAfterLoop op prev prevNext curr nextPtr)
    · have ⟨hprev_S, hprev_nx, hcurr_good⟩ := hgood
      have hcas_ok : (s.base.heap prev).nextOrNull = MarkedPtr.unmarked prevNext :=
        (hnext_H prev hprev_S).trans hprev_nx
      have hunl_f : (!op.isSearch && decide (prevNext ≠ curr)) = false := by
        cases prevNext with
        | none => simp [hnone_eq rfl]
        | some pn => exact Bool.eq_false_iff.mpr fun h => hno_unlink pn rfl h hcas_ok
      simp only [hgood, hunl_f, Bool.false_eq_true, ↓reduceIte]
      cases op with
      | search _ =>
        rw [finishDoFind_search]; dsimp only; rw [Function.update_self]; dsimp only; omega
      | insert k newNode =>
        have hpc : prevNext = curr := by simpa using hunl_f
        rw [finishDoFind_insert]; split_ifs
        · dsimp only; rw [Function.update_self]; dsimp only; omega
        · dsimp only; rw [Function.update_self]; dsimp only
          have hgood' : IsGoodPhase H S (.insertCAS k newNode prev curr) :=
            ⟨hprev_S, hpc ▸ hprev_nx⟩
          simp only [hgood', ↓reduceIte]; omega
      | delete k =>
        cases curr with
        | none =>
          rw [finishDoFind_delete_none]; dsimp only; rw [Function.update_self]; dsimp only; omega
        | some c =>
          rw [finishDoFind_delete_some]; split_ifs
          · dsimp only; rw [Function.update_self]; dsimp only
            obtain ⟨hc_S, hc_nx, hmk_f⟩ := hcurr_good c rfl
            have hgood' : IsGoodPhase H S (.deleteMark k prev c nextPtr) := by
              refine ⟨hc_S, ?_⟩
              rw [hc_nx]; cases nextPtr with | mk na nm => cases hmk_f; rfl
            simp only [hgood', ↓reduceIte]; omega
          · dsimp only; rw [Function.update_self]; dsimp only; omega
    · simp only [hgood, ↓reduceIte]
      by_cases hunl : (!op.isSearch && decide (prevNext ≠ curr)) = true
      · simp only [hunl, ↓reduceIte]
        cases prevNext with
        | none => dsimp only; rw [Function.update_self]; dsimp only; omega
        | some pn =>
          have hcas_ne := hno_unlink pn rfl hunl
          simp only [hcas_ne, ↓reduceIte]; rw [Function.update_self]; dsimp only; omega
      · simp only [hunl, Bool.false_eq_true, ↓reduceIte]
        have hle := frozenRank_finishDoFind_le (H := H) (S := S) (s := s) (p := p)
          (op := op) (prev := prev) (curr := curr) (nextPtr := nextPtr)
        dsimp only [frozenRank] at hle ⊢
        refine lt_of_le_of_lt hle ?_
        omega
  | findRetireLoop op prev curr nextPtr walk =>
    rw [threadInv_of_findRetireLoop htp] at htp_inv
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
    have hrc_p : RetireChain s.base.heap walk curr (rc p) := htp_inv.2.2.2.1
    cases hrc : rc p with
    | nil => rw [hrc] at hrc_p; exact False.elim hrc_p
    | cons w rest =>
      rw [hrc] at hrc_p
      cases rest with
      | nil =>
        obtain ⟨rfl, nd_w, hlive_w, hnext_w⟩ := hrc_p
        have hnxt : (s.base.heap walk).nextOrNull.addr = curr := by
          rw [HeapSlot.nextOrNull_of_live hlive_w, hnext_w]; rfl
        let sbRet : ScotState P K :=
          { s.base with heap := Function.update s.base.heap walk (s.base.heap walk).retire }
        let sRet : ScotProgState P K := { s with base := sbRet }
        have hle := frozenRank_finishDoFind_le (H := H) (S := S) (s := sRet) (p := p)
          (op := op) (prev := prev) (curr := curr) (nextPtr := nextPtr)
        have hlen_eq : retChainLen s.base.heap walk curr = 1 := by
          have := retChainLen_eq (l := [walk]) (by rw [← hrc]; exact htp_inv.2.2.2.1)
          simpa using this
        dsimp only [frozenRank] at hle ⊢
        rw [scotStep_of_findRetireLoop htp, htp]; dsimp only; simp only [hnxt, ↓reduceIte, hlen_eq]
        dsimp only [sRet, sbRet] at hle ⊢
        refine lt_of_le_of_lt hle ?_
        omega
      | cons w' tail' =>
        obtain ⟨rfl, hne_w', ⟨nd_w, hlive_w, hnext_w⟩, hrest⟩ := hrc_p
        have hnxt : (s.base.heap walk).nextOrNull.addr = some w' := by
          rw [HeapSlot.nextOrNull_of_live hlive_w, hnext_w]; rfl
        have hnd_rc : (walk :: w' :: tail').Nodup := by rw [← hrc]; exact htp_inv.2.2.2.2
        have hw_notin : walk ∉ w' :: tail' := (List.nodup_cons.mp hnd_rc).1
        have hrest' : RetireChain (Function.update s.base.heap walk (s.base.heap walk).retire)
            w' curr (w' :: tail') :=
          hrest.congr_heap fun a ha => by
            have haw : a ≠ walk := fun h => hw_notin (h ▸ ha)
            simp [Function.update_of_ne haw]
        have hlen1 : retChainLen s.base.heap walk curr = (walk :: w' :: tail').length :=
          retChainLen_eq (by rw [← hrc]; exact htp_inv.2.2.2.1)
        have hlen2 :
            retChainLen (Function.update s.base.heap walk (s.base.heap walk).retire) w' curr =
              (w' :: tail').length := retChainLen_eq hrest'
        dsimp only [frozenRank]; rw [scotStep_of_findRetireLoop htp, htp]; dsimp only
        simp only [hnxt, hne_w', ↓reduceIte]; rw [Function.update_self]; dsimp only
        rw [hlen1, hlen2]; simp only [List.length_cons]; omega
  | insertCAS k newNode prev curr =>
    have hcas_ne : (s.base.heap prev).nextOrNull ≠ MarkedPtr.unmarked curr := by
      simpa [IsInsertOrMarkStep, htp] using hnoim
    have hnot_good : ¬ IsGoodPhase H S (.insertCAS k newNode prev curr) := fun ⟨h1, h2⟩ =>
      hcas_ne ((hnext_H prev h1).trans h2)
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
    dsimp only [frozenRank]; rw [scotStep_of_insertCAS htp, htp]; dsimp only
    simp only [hnot_good, hcas_ne, ↓reduceIte]; rw [Function.update_self]; dsimp only; omega
  | deleteMark k prev curr nextPtr =>
    have hcas_ne : (s.base.heap curr).nextOrNull ≠ MarkedPtr.unmarked nextPtr.addr := by
      simpa [IsInsertOrMarkStep, htp] using hnoim
    have hnot_good : ¬ IsGoodPhase H S (.deleteMark k prev curr nextPtr) := fun ⟨h1, h2⟩ =>
      hcas_ne ((hnext_H curr h1).trans h2)
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
    dsimp only [frozenRank]; rw [scotStep_of_deleteMark htp, htp]; dsimp only
    simp only [hnot_good, hcas_ne, ↓reduceIte]; rw [Function.update_self]; dsimp only; omega
  | deleteUnlink prev curr nextAddr =>
    rw [scotProgStep_of_other (by simp [htp]) (by simp [htp])]
    dsimp only [frozenRank]; rw [scotStep_of_deleteUnlink htp, htp]; dsimp only
    split_ifs <;> (dsimp only; rw [Function.update_self]; dsimp only; omega)

private theorem nat_seq_stabilizes (f : ℕ → ℕ) (hanti : ∀ n, f (n + 1) ≤ f n) :
    ∃ N, ∀ n ≥ N, f n = f N := by
  have hle : ∀ n m, n ≤ m → f m ≤ f n := fun n m h => by
    induction m, h using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ k hk ih => exact (hanti k).trans ih
  have go : ∀ k N, f N ≤ k → ∃ M ≥ N, ∀ n ≥ M, f n = f M := by
    intro k
    induction k with
    | zero =>
      intro N hN
      refine ⟨N, Nat.le_refl N, fun n hn => ?_⟩
      have := hle N n hn; omega
    | succ k ih =>
      intro N hN
      by_cases hconst : ∀ n ≥ N, f n = f N
      · exact ⟨N, Nat.le_refl N, hconst⟩
      · push Not at hconst
        obtain ⟨m, hm, hne⟩ := hconst
        have hlt : f m < f N := Nat.lt_of_le_of_ne (hle N m hm) hne
        obtain ⟨M, hMm, hall⟩ := ih m (by omega)
        exact ⟨M, hm.trans hMm, hall⟩
  obtain ⟨N, _, hall⟩ := go (f 0) 0 (Nat.le_refl _)
  exact ⟨N, hall⟩

private theorem no_infinite_strict_descent (f : ℕ → ℕ) (hanti : ∀ n, f (n + 1) ≤ f n)
    (hinf : ∀ M, ∃ n ≥ M, f (n + 1) < f n) : False := by
  obtain ⟨N, hconst⟩ := nat_seq_stabilizes f hanti
  obtain ⟨n, hn, hlt⟩ := hinf N
  have h1 := hconst n hn
  have h2 := hconst (n + 1) (by omega)
  omega

private theorem exists_ge_of_infinite_fiber_nat {α : Type*} {f : ℕ → α} {a : α}
    (h : Infinite (f ⁻¹' {a})) (M : ℕ) : ∃ n ≥ M, f n = a := by
  by_contra hbdd
  refine Set.infinite_coe_iff.mp h ((Set.finite_lt_nat M).subset fun n hn => ?_)
  by_contra hge
  exact hbdd ⟨n, Nat.le_of_not_lt hge, hn⟩

end LockFreedomProof

/-! ### Lock-Freedom and Obstruction-Freedom Theorems -/

/-- **Lock-freedom of SCOT Harris' Linked List** (`arXiv:2504.06254`, §5.3, `main.tex:455`):
over finitely many processes `[Finite P]`, `scotHarrisProgressSystem P K` is lock-free. -/
theorem scotHarrisProgressSystem_isLockFree (P K : Type u)
    [DecidableEq P] [Finite P] [LinearOrder K] :
    (scotHarrisProgressSystem P K).IsLockFree := by
  intro exec _ M
  by_contra hnone
  have hno : ∀ n ≥ M, (exec.labels n).isCompleted = false :=
    fun n hn => Bool.of_not_eq_true fun hb => hnone ⟨n, hn, hb⟩
  obtain ⟨N₁, hN₁_M, honly_exec⟩ := exec.eventually_isExec_of_no_completion hno
  have hstep_at : ∀ n ≥ N₁, ∃ p, exec.labels n = .exec p false ∧
      (exec.states n).base.threads p ≠ .idle ∧
      (scotProgStep (exec.states n) p).1 = exec.states (n + 1) ∧
      (scotProgStep (exec.states n) p).2 = false := by
    intro n hn
    have he := honly_exec n hn
    have hc := hno n (by omega)
    have htr := exec.valid n
    cases hlbl : exec.labels n with
    | invoke _ => simp [hlbl] at he
    | exec p done =>
      rw [hlbl] at hc htr
      simp only [StepLabel.isCompleted_exec] at hc
      subst hc
      exact ⟨p, rfl, htr.1, congrArg Prod.fst htr.2, congrArg Prod.snd htr.2⟩
  have hcomm_persist : ∀ {n₁ n₂ p}, N₁ ≤ n₁ → n₁ ≤ n₂ →
      IsCommittedPhase ((exec.states n₁).base.threads p) →
      IsCommittedPhase ((exec.states n₂).base.threads p) := by
    intro n₁ n₂ p hN₁ hle hc
    induction n₂, hle using Nat.le_induction with
    | base => exact hc
    | succ m hm ih =>
      obtain ⟨q, _, hq_act, hq1, hq2⟩ := hstep_at m (by omega)
      rw [← hq1]
      exact isCommittedPhase_persists_of_false hq_act hq2 ih
  have hno_im_after : ∃ N₂ ≥ N₁, ∀ n ≥ N₂, ∀ p,
      exec.labels n = .exec p false → ¬ IsInsertOrMarkStep (exec.states n) p := by
    by_contra hinf_im
    push Not at hinf_im
    have hex_im : ∀ B, ∃ n ≥ max N₁ B, ∃ p,
        exec.labels n = .exec p false ∧ IsInsertOrMarkStep (exec.states n) p := by
      intro B
      obtain ⟨n, hn, p, hlbl, him⟩ := hinf_im (max N₁ B) (Nat.le_max_left _ _)
      exact ⟨n, hn, p, hlbl, him⟩
    let idx : ℕ → ℕ := Nat.rec (Classical.choose (hex_im 0))
      (fun _ prev => Classical.choose (hex_im (prev + 1)))
    have hidx_spec : ∀ k, N₁ ≤ idx k ∧
        ∃ p, exec.labels (idx k) = .exec p false ∧ IsInsertOrMarkStep (exec.states (idx k)) p := by
      intro k
      cases k with
      | zero =>
        obtain ⟨hn, hp⟩ := Classical.choose_spec (hex_im 0)
        exact ⟨le_trans (Nat.le_max_left _ _) hn, hp⟩
      | succ k' =>
        obtain ⟨hn, hp⟩ := Classical.choose_spec (hex_im (idx k' + 1))
        exact ⟨le_trans (Nat.le_max_left _ _) hn, hp⟩
    have hidx_lt : ∀ k₁ k₂, k₁ < k₂ → idx k₁ < idx k₂ := by
      have hsucc : ∀ k, idx k < idx (k + 1) := fun k => by
        have hn := (Classical.choose_spec (hex_im (idx k + 1))).1
        have : idx k + 1 ≤ idx (k + 1) := le_trans (Nat.le_max_right _ _) hn
        omega
      intro k₁ k₂ hlt
      induction k₂ with
      | zero => omega
      | succ m ih =>
        by_cases hkm : k₁ < m
        · exact Nat.lt_trans (ih hkm) (hsucc m)
        · have : k₁ = m := by omega
          subst this; exact hsucc k₁
    obtain ⟨k₁, k₂, hne, hpeq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k => (exec.labels (idx k)).proc)
    have contra_pair : ∀ a b, a < b →
        (exec.labels (idx a)).proc = (exec.labels (idx b)).proc → False := by
      intro a b hab hpe
      obtain ⟨hN_a, p₁, hl₁, him₁⟩ := hidx_spec a
      obtain ⟨_, p₂, hl₂, him₂⟩ := hidx_spec b
      have hp_eq : p₁ = p₂ := by simpa [hl₁, hl₂] using hpe
      subst hp_eq
      obtain ⟨q, hql, _, hq1, _⟩ := hstep_at (idx a) hN_a
      have hqp : q = p₁ := by rw [hl₁] at hql; exact (StepLabel.exec.inj hql).1.symm
      subst hqp
      have hc1 : IsCommittedPhase ((exec.states (idx a + 1)).base.threads q) := by
        rw [← hq1]; exact committed_after_insertOrMark him₁
      have hc2 : IsCommittedPhase ((exec.states (idx b)).base.threads q) :=
        hcomm_persist (by omega) (Nat.succ_le_of_lt (hidx_lt a b hab)) hc1
      exact not_committed_of_insertOrMark him₂ hc2
    rcases Nat.lt_or_gt_of_ne hne with h12 | h21
    · exact contra_pair k₁ k₂ h12 hpeq
    · exact contra_pair k₂ k₁ h21 hpeq.symm
  obtain ⟨N₂, hN₂_N₁, hno_im⟩ := hno_im_after
  have hsp_step : ∀ n ≥ N₂,
      (chooseSpine (exec.states (n + 1)).base = chooseSpine (exec.states n).base ∧
        ∀ a ∈ chooseSpine (exec.states n).base,
          ((exec.states (n + 1)).base.heap a).status = ((exec.states n).base.heap a).status) ∨
      (chooseSpine (exec.states (n + 1)).base).length <
        (chooseSpine (exec.states n).base).length := by
    intro n hn
    obtain ⟨p, hlbl, hact, h1, h2⟩ := hstep_at n (by omega)
    have hcan := scotHarrisProgressSystem_simulates_lts (exec.reachable n)
    have hfresh := scotHarrisProgressSystem_fresh_inv (exec.reachable n)
    obtain ⟨sp, rc, inv⟩ := scotHarris_inv_reachable hcan
    have hsp_eq : chooseSpine (exec.states n).base = sp := chooseSpine_eq inv.valid_spine
    rw [hsp_eq, ← h1]
    exact spine_monotone_of_not_insertOrMark inv hfresh hact h2 (hno_im n hn p hlbl)
  obtain ⟨k₃, hk₃⟩ := nat_seq_stabilizes (fun k => (chooseSpine (exec.states (N₂ + k)).base).length)
    (fun k => by
      rcases hsp_step (N₂ + k) (by omega) with ⟨heq, _⟩ | hlt
      · rw [show N₂ + (k + 1) = (N₂ + k) + 1 by omega, heq]
      · rw [show N₂ + (k + 1) = (N₂ + k) + 1 by omega]; exact Nat.le_of_lt hlt)
  let N₃ := N₂ + k₃
  let S := chooseSpine (exec.states N₃).base
  let H := (exec.states N₃).base.heap
  have hfrozen_step : ∀ n ≥ N₃,
      chooseSpine (exec.states (n + 1)).base = chooseSpine (exec.states n).base ∧
      ∀ a ∈ chooseSpine (exec.states n).base,
        ((exec.states (n + 1)).base.heap a).status = ((exec.states n).base.heap a).status := by
    intro n hn
    rcases hsp_step n (by omega) with h | hlt
    · exact h
    · exfalso
      have h1 := hk₃ (n - N₂) (by omega)
      have h2 := hk₃ (n + 1 - N₂) (by omega)
      have he1 : N₂ + (n - N₂) = n := by omega
      have he2 : N₂ + (n + 1 - N₂) = n + 1 := by omega
      rw [he1] at h1; rw [he2] at h2; omega
  have hfrozen : ∀ n ≥ N₃,
      chooseSpine (exec.states n).base = S ∧
      ∀ a ∈ S, ((exec.states n).base.heap a).status = (H a).status := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨rfl, fun _ _ => rfl⟩
    | succ m hm ih =>
      obtain ⟨hsp_m, hag_m⟩ := ih
      obtain ⟨hsp_s, hag_s⟩ := hfrozen_step m hm
      exact ⟨hsp_s.trans hsp_m, fun a ha => (hag_s a (hsp_m.symm ▸ ha)).trans (hag_m a ha)⟩
  obtain ⟨p, hinf_p⟩ :=
    Finite.exists_infinite_fiber (fun k => (exec.labels (N₃ + k)).proc)
  refine no_infinite_strict_descent (fun k => frozenRank H S (exec.states (N₃ + k)) p) ?_ ?_
  · intro k
    have hn : N₃ + k ≥ N₃ := by omega
    obtain ⟨q, hlbl, hact, h1, h2⟩ := hstep_at (N₃ + k) (by omega)
    have hcan := scotHarrisProgressSystem_simulates_lts (exec.reachable (N₃ + k))
    have hfresh := scotHarrisProgressSystem_fresh_inv (exec.reachable (N₃ + k))
    obtain ⟨sp, rc, inv⟩ := scotHarris_inv_reachable hcan
    obtain ⟨hsp_S, hag_S⟩ := hfrozen (N₃ + k) hn
    have hsp_eq : sp = S := (chooseSpine_eq inv.valid_spine).symm.trans hsp_S
    subst hsp_eq
    have hsp_next : chooseSpine (scotProgStep (exec.states (N₃ + k)) q).1.base = S := by
      rw [h1]; exact (hfrozen (N₃ + k + 1) (by omega)).1
    rw [show N₃ + (k + 1) = (N₃ + k) + 1 by omega, ← h1]
    by_cases hqp : p = q
    · subst hqp
      exact Nat.le_of_lt (frozenRank_step_self_lt inv hag_S hact h2
        (hno_im (N₃ + k) (by omega) p hlbl) (by rw [hsp_next]))
    · exact Nat.le_of_eq (frozenRank_step_other inv hfresh hact h2
        (hno_im (N₃ + k) (by omega) q hlbl) (by rw [hsp_next]) hqp)
  · intro K₀
    obtain ⟨k, hk, hkp⟩ := exists_ge_of_infinite_fiber_nat hinf_p K₀
    refine ⟨k, hk, ?_⟩
    have hn : N₃ + k ≥ N₃ := by omega
    obtain ⟨q, hlbl, hact, h1, h2⟩ := hstep_at (N₃ + k) (by omega)
    have hqp : q = p := by simpa [hlbl] using hkp
    subst hqp
    have hcan := scotHarrisProgressSystem_simulates_lts (exec.reachable (N₃ + k))
    obtain ⟨sp, rc, inv⟩ := scotHarris_inv_reachable hcan
    obtain ⟨hsp_S, hag_S⟩ := hfrozen (N₃ + k) hn
    have hsp_eq : sp = S := (chooseSpine_eq inv.valid_spine).symm.trans hsp_S
    subst hsp_eq
    have hsp_next : chooseSpine (scotProgStep (exec.states (N₃ + k)) q).1.base = S := by
      rw [h1]; exact (hfrozen (N₃ + k + 1) (by omega)).1
    rw [show N₃ + (k + 1) = (N₃ + k) + 1 by omega, ← h1]
    exact frozenRank_step_self_lt inv hag_S hact h2
      (hno_im (N₃ + k) (by omega) q hlbl) (by rw [hsp_next])

/-- **Obstruction-freedom of SCOT Harris' Linked List**: every active process completes within
finitely many solo steps (immediate corollary of `scotHarrisProgressSystem_isLockFree`). -/
theorem scotHarrisProgressSystem_isObstructionFree (P K : Type u)
    [DecidableEq P] [Finite P] [LinearOrder K] :
    (scotHarrisProgressSystem P K).IsObstructionFree :=
  (scotHarrisProgressSystem_isLockFree P K).isObstructionFree

end Papers.arxiv_2504_06254
