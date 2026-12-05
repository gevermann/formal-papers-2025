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

public import Papers.arxiv_2504_06254.ScotHarrisLinAux
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking
import Mathlib.Data.List.Nodup

/-!
# Linearizability and Sequential Consistency of SCOT Harris' Linked List

Proves that every reachable concurrent execution of SCOT Harris' linked list (`scotLTS`, Figure 2
`alg:harris` + Figure 4 `alg:scotlist` of `arXiv:2504.06254`, `main.tex:210-299, 324-410`) under
adversarial SMR reclamation and ABA address recycling is linearizable (and hence sequentially
consistent) with respect to the deterministic sequential ordered-set specification `setSeqSpec`.

## Main results

* `Papers.arxiv_2504_06254.scotHarris_isLinearizable`: every reachable state `s` of `scotLTS`
  has `IsLinearizable (fun _ => setSeqSpec P K) s.history`.
* `Papers.arxiv_2504_06254.scotHarris_isSequentiallyConsistent`: corollary via
  `IsLinearizable.isSequentiallyConsistent`.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib Cslib.Distributed.ConcurrentObjects

universe u

section LinearizabilityProof

/-! ### Preservation of `ScotLinInv` Across `finishDoFind` -/

private theorem scotLinInv_finishDoFind {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    {R : SetHist P K} {S_calls : List (SetCall P K)}
    {p : P} {op : OpKind K} {prev : ℕ} {curr : Option ℕ} {nextPtr : MarkedPtr}
    {cs_p : List (SetCall P K)} {j : ℕ}
    (inv : ScotInvData s spine retChains)
    (hinv_fin : ScotInv (finishDoFind s p op prev curr nextPtr))
    (hval : CallsValid (∅ : Finset K) S_calls)
    (hexec : execCalls (∅ : Finset K) S_calls = spineKeys s.heap spine)
    (hR_resp : History.IsRespList R)
    (hpm : ∀ q, ScotThreadLin s R S_calls q)
    (heqS : History.Equivalent (History.complete (s.history ++ R))
      (S_calls.flatMap OpCall.toEvents))
    (hprecS : ∀ e₀ e₁, History.IsCompletedOp (s.history ++ R) e₀ →
      History.IsCompletedOp (s.history ++ R) e₁ →
      History.prec s.history e₀ e₁ → History.prec (S_calls.flatMap OpCall.toEvents) e₀ e₁)
    (hHp : History.procSubhistory s.history p =
      cs_p.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp])
    (hRp_nil : History.procSubhistory R p = [])
    (hbi : CallsBeforeInv s.history S_calls p cs_p.length j)
    (hobs : match curr with
      | some c =>
        if (s.heap c).keyOrNone = some op.key then op.key ∈ execCalls ∅ (S_calls.take j)
        else op.key ∉ execCalls ∅ (S_calls.take j)
      | none => op.key ∉ execCalls ∅ (S_calls.take j))
    (hown_p : ∀ k newNode, op = .insert k newNode → OwnsInsert (s.threads p) newNode k) :
    ScotLinInv (finishDoFind s p op prev curr nextPtr) := by
  obtain ⟨sp', rc', inv'⟩ := hinv_fin
  have hwf' := wellFormed_of_scotThreadLin hpm
  have do_splice : ∀ (res : Bool)
      (hheap : ∀ a ∈ spine,
        ((finishDoFind s p op prev curr nextPtr).heap a).status = (s.heap a).status)
      (hkey_lr : ∀ a, (s.heap a).IsLiveOrRetired →
        ((finishDoFind s p op prev curr nextPtr).heap a).keyOrNone = (s.heap a).keyOrNone)
      (hph_eq : (finishDoFind s p op prev curr nextPtr).threads =
        Function.update s.threads p (.returning res))
      (hhist_eq : (finishDoFind s p op prev curr nextPtr).history = s.history)
      (hnoop : setStep (execCalls (∅ : Finset K) (S_calls.take j)) op.toSetOp =
        (execCalls (∅ : Finset K) (S_calls.take j), res)),
      ScotLinInv (finishDoFind s p op prev curr nextPtr) := by
    intro res hheap hkey_lr hph_eq hhist_eq hnoop
    have hsp_eq : sp' = spine :=
      inv'.valid_spine.unique (inv.valid_spine.congr_heap hheap)
    subst hsp_eq
    have hsk_eq : spineKeys (finishDoFind s p op prev curr nextPtr).heap sp' =
        spineKeys s.heap sp' := spineKeys_congr hheap
    let c_new : SetCall P K := ⟨p, (), op.toSetOp, res⟩
    obtain ⟨hval', hexec', hexec_take⟩ := splice_noop_eval hbi.1 c_new hval hnoop
    obtain ⟨hR₁_resp, _, heqS', hprecS', hbi_all⟩ :=
      splice_pending_in_extension res hR_resp hwf' heqS hprecS hHp hRp_nil hbi
    refine ⟨⟨sp', rc', R ++ [.resp p () res], S_calls.take j ++ [c_new] ++ S_calls.drop j,
      inv', hval', hexec'.trans (hexec.trans hsk_eq.symm), hR₁_resp, ?_,
      hhist_eq ▸ heqS', hhist_eq ▸ hprecS'⟩⟩
    intro q
    by_cases hqp : q = p
    · subst q
      rw [scotThreadLin_of_returning (by rw [hph_eq, Function.update_self]), hhist_eq]
      refine ⟨?_, cs_p, op.toSetOp, hHp⟩
      simp [History.procSubhistory_append, hRp_nil]
    · exact scotThreadLin_frame_splice (s₁ := s) c_new
        (by rw [hph_eq, Function.update_of_ne hqp]) hhist_eq
        (by simp [History.procSubhistory_append, Ne.symm hqp])
        hkey_lr (fun idx i => hbi_all q idx i) hexec_take inv (hpm q)
  cases op with
  | search k =>
    cases curr with
    | none =>
      refine do_splice false (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl ?_
      simpa using hobs
    | some c =>
      refine do_splice (decide ((s.heap c).keyOrNone = some k))
        (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl ?_
      by_cases hk : (s.heap c).keyOrNone = some k
      · simp only [OpKind.key_search, hk, ↓reduceIte] at hobs
        simp [hk, hobs]
      · simp only [OpKind.key_search, hk, ↓reduceIte] at hobs
        simp [hk, hobs]
  | insert k newNode =>
    have hown := hown_p k newNode rfl
    have hnew_not_sp : newNode ∉ spine := inv.insert_not_spine p newNode k hown
    rw [finishDoFind_insert] at inv' ⊢
    split_ifs at inv' ⊢ with hf
    · -- `found = true`: splice `Insert k → false` at `j`.
      have hheap_eq : ∀ a ∈ spine,
          (Function.update s.heap newNode (s.heap newNode).free a).status = (s.heap a).status := by
        intro a ha
        have hne : a ≠ newNode := fun h => hnew_not_sp (h ▸ ha)
        simp [Function.update_of_ne hne]
      have hsp_eq : sp' = spine :=
        inv'.valid_spine.unique (inv.valid_spine.congr_heap hheap_eq)
      subst hsp_eq
      have hsk_eq : spineKeys (Function.update s.heap newNode (s.heap newNode).free) sp' =
          spineKeys s.heap sp' := spineKeys_congr hheap_eq
      have hmem_k : k ∈ execCalls (∅ : Finset K) (S_calls.take j) := by
        cases curr with
        | none => cases hf
        | some c =>
          have hkeq : (s.heap c).keyOrNone = some k := of_decide_eq_true hf
          simpa [hkeq] using hobs
      let c_new : SetCall P K := ⟨p, (), .insert k, false⟩
      have hnoop : setStep (execCalls (∅ : Finset K) (S_calls.take j)) (.insert k) =
          (execCalls (∅ : Finset K) (S_calls.take j), false) := by
        simp [hmem_k]
      obtain ⟨hval', hexec', hexec_take⟩ := splice_noop_eval hbi.1 c_new hval hnoop
      obtain ⟨hR₁_resp, _, heqS', hprecS', hbi_all⟩ :=
        splice_pending_in_extension false hR_resp hwf' heqS hprecS hHp hRp_nil hbi
      refine ⟨⟨sp', rc', R ++ [.resp p () false], S_calls.take j ++ [c_new] ++ S_calls.drop j,
        inv', hval', hexec'.trans (hexec.trans hsk_eq.symm), hR₁_resp, ?_, heqS', hprecS'⟩⟩
      intro q
      by_cases hqp : q = p
      · subst q
        rw [scotThreadLin_of_returning (Function.update_self p _ s.threads)]
        exact ⟨by simp [History.procSubhistory_append, hRp_nil], cs_p, .insert k, hHp⟩
      · have htq := inv.thread_inv q
        have hlin_q := hpm q
        have hthq : Function.update s.threads p (.returning false) q = s.threads q :=
          Function.update_of_ne hqp _ _
        have hRq :
            History.procSubhistory (R ++ [.resp p () false]) q = History.procSubhistory R q := by
          simp [History.procSubhistory_append, Ne.symm hqp]
        have hkey_ne : ∀ a, NotInsertOwned s.threads a →
            (Function.update s.heap newNode (s.heap newNode).free a).keyOrNone =
              (s.heap a).keyOrNone := by
          intro a hno
          have hne : a ≠ newNode := fun h => hno p k (h ▸ hown)
          simp [Function.update_of_ne hne]
        cases hph : s.threads q with
        | idle =>
          rw [scotThreadLin_of_idle hph] at hlin_q
          rw [scotThreadLin_of_idle (hthq.trans hph)]; simpa only [hRq] using hlin_q
        | insertAlloc _ =>
          rw [scotThreadLin_of_insertAlloc hph] at hlin_q
          rw [scotThreadLin_of_insertAlloc (hthq.trans hph)]; simpa only [hRq] using hlin_q
        | findStart _ =>
          rw [scotThreadLin_of_findStart hph] at hlin_q
          rw [scotThreadLin_of_findStart (hthq.trans hph)]; simpa only [hRq] using hlin_q
        | findAtHead _ =>
          rw [scotThreadLin_of_findAtHead hph] at hlin_q
          rw [scotThreadLin_of_findAtHead (hthq.trans hph)]; simpa only [hRq] using hlin_q
        | findAtHeadVal _ _ =>
          rw [scotThreadLin_of_findAtHeadVal hph] at hlin_q
          rw [scotThreadLin_of_findAtHeadVal (hthq.trans hph)]; simpa only [hRq] using hlin_q
        | insertCAS _ _ _ _ =>
          rw [scotThreadLin_of_insertCAS hph] at hlin_q
          rw [scotThreadLin_of_insertCAS (hthq.trans hph)]; simpa only [hRq] using hlin_q
        | deleteMark _ _ _ _ =>
          rw [scotThreadLin_of_deleteMark hph] at hlin_q
          rw [scotThreadLin_of_deleteMark (hthq.trans hph)]; simpa only [hRq] using hlin_q
        | deleteUnlink _ _ _ =>
          rw [scotThreadLin_of_deleteUnlink hph] at hlin_q
          rw [scotThreadLin_of_deleteUnlink (hthq.trans hph)]; simpa only [hRq] using hlin_q
        | returning _ =>
          rw [scotThreadLin_of_returning hph] at hlin_q
          rw [scotThreadLin_of_returning (hthq.trans hph)]; simpa only [hRq] using hlin_q
        | findProtectRead op' _ _ c' =>
          rw [scotThreadLin_of_findProtectRead hph] at hlin_q
          rw [threadInv_of_findProtectRead hph] at htq
          rw [scotThreadLin_of_findProtectRead (hthq.trans hph)]
          obtain ⟨hR, cs, hH, i, hbii, hob⟩ := hlin_q
          refine ⟨hRq.trans hR, cs, hH, if j ≤ i then i + 1 else i,
            hbi_all q cs.length i hbii, ?_⟩
          rw [hexec_take i hbii.1, hkey_ne c' htq.2.2.1.2.2]; exact hob
        | findProtectVal op' _ _ c' _ =>
          rw [scotThreadLin_of_findProtectVal hph] at hlin_q
          rw [threadInv_of_findProtectVal hph] at htq
          rw [scotThreadLin_of_findProtectVal (hthq.trans hph)]
          obtain ⟨hR, cs, hH, i, hbii, hob⟩ := hlin_q
          refine ⟨hRq.trans hR, cs, hH, if j ≤ i then i + 1 else i,
            hbi_all q cs.length i hbii, ?_⟩
          rw [hexec_take i hbii.1, hkey_ne c' htq.2.2.1.2.2]; exact hob
        | findScotCheck op' _ _ c' _ =>
          rw [scotThreadLin_of_findScotCheck hph] at hlin_q
          rw [threadInv_of_findScotCheck hph] at htq
          rw [scotThreadLin_of_findScotCheck (hthq.trans hph)]
          obtain ⟨hR, cs, hH, i, hbii, hob⟩ := hlin_q
          refine ⟨hRq.trans hR, cs, hH, if j ≤ i then i + 1 else i,
            hbi_all q cs.length i hbii, ?_⟩
          rw [hexec_take i hbii.1, hkey_ne c' htq.2.2.1.2.2]; exact hob
        | findAfterLoop op' _ _ c' _ =>
          rw [scotThreadLin_of_findAfterLoop hph] at hlin_q
          rw [threadInv_of_findAfterLoop hph] at htq
          rw [scotThreadLin_of_findAfterLoop (hthq.trans hph)]
          obtain ⟨hR, cs, hH, i, hbii, hob⟩ := hlin_q
          refine ⟨hRq.trans hR, cs, hH, if j ≤ i then i + 1 else i,
            hbi_all q cs.length i hbii, ?_⟩
          rw [hexec_take i hbii.1]
          cases c' with
          | none => exact hob
          | some c'' => dsimp only at hob ⊢; rw [hkey_ne c'' (htq.2.2.1 c'' rfl).1.2.2]; exact hob
        | findRetireLoop op' _ c' _ _ =>
          rw [scotThreadLin_of_findRetireLoop hph] at hlin_q
          rw [threadInv_of_findRetireLoop hph] at htq
          rw [scotThreadLin_of_findRetireLoop (hthq.trans hph)]
          obtain ⟨hR, cs, hH, i, hbii, hob⟩ := hlin_q
          refine ⟨hRq.trans hR, cs, hH, if j ≤ i then i + 1 else i,
            hbi_all q cs.length i hbii, ?_⟩
          rw [hexec_take i hbii.1]
          cases c' with
          | none => exact hob
          | some c'' => dsimp only at hob ⊢; rw [hkey_ne c'' (htq.2.2.1 c'' rfl).1.2.2]; exact hob
    · -- `found = false`: move to `.insertCAS`, keeping `(R, S_calls)` unchanged.
      have hheap_eq : ∀ a ∈ spine,
          (Function.update s.heap newNode
            ((s.heap newNode).setNext (MarkedPtr.unmarked curr)) a).status =
            (s.heap a).status := by
        intro a ha
        have hne : a ≠ newNode := fun h => hnew_not_sp (h ▸ ha)
        simp [Function.update_of_ne hne]
      have hsp_eq : sp' = spine :=
        inv'.valid_spine.unique (inv.valid_spine.congr_heap hheap_eq)
      subst hsp_eq
      have hkey_all : ∀ a,
          (Function.update s.heap newNode
            ((s.heap newNode).setNext (MarkedPtr.unmarked curr)) a).keyOrNone =
            (s.heap a).keyOrNone := by
        intro a
        by_cases ha : a = newNode
        · subst a; simp [Function.update_self]
        · simp [Function.update_of_ne ha]
      refine ⟨⟨sp', rc', R, S_calls, inv', hval,
        hexec.trans (spineKeys_congr hheap_eq).symm, hR_resp, ?_, heqS, hprecS⟩⟩
      intro q
      by_cases hqp : q = p
      · subst q
        rw [scotThreadLin_of_insertCAS (Function.update_self p _ s.threads)]
        exact ⟨hRp_nil, cs_p, hHp⟩
      · exact scotThreadLin_frame_id (s₁ := s) (by simp [Function.update_of_ne hqp]) rfl rfl
          (fun _ _ _ h => h) (fun a _ => hkey_all a) inv (hpm q)
  | delete k =>
    cases curr with
    | none =>
      refine do_splice false (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl ?_
      simp [show k ∉ execCalls ∅ (S_calls.take j) from hobs]
    | some c =>
      rw [finishDoFind_delete_some] at inv' ⊢
      split_ifs at inv' ⊢ with hf
      · -- `found = true`: move to `.deleteMark`, keeping `(R, S_calls)` unchanged.
        have hsp_eq : sp' = spine := inv'.valid_spine.unique inv.valid_spine
        subst hsp_eq
        refine ⟨⟨sp', rc', R, S_calls, inv', hval, hexec, hR_resp, ?_, heqS, hprecS⟩⟩
        intro q
        by_cases hqp : q = p
        · subst q
          rw [scotThreadLin_of_deleteMark (Function.update_self p _ s.threads)]
          exact ⟨hRp_nil, cs_p, hHp⟩
        · exact scotThreadLin_frame_id (s₁ := s) (by simp [Function.update_of_ne hqp]) rfl rfl
            (fun _ _ _ h => h) (fun _ _ => rfl) inv (hpm q)
      · -- `found = false`: splice `Delete k → false` at `j`.
        have hkeq : (s.heap c).keyOrNone ≠ some k := fun h => hf (decide_eq_true h)
        have hnot_mem : k ∉ execCalls (∅ : Finset K) (S_calls.take j) := by
          simpa [hkeq] using hobs
        have hsp_eq : sp' = spine := inv'.valid_spine.unique inv.valid_spine
        subst hsp_eq
        let c_new : SetCall P K := ⟨p, (), .delete k, false⟩
        have hnoop : setStep (execCalls (∅ : Finset K) (S_calls.take j)) (.delete k) =
            (execCalls (∅ : Finset K) (S_calls.take j), false) := by
          simp [hnot_mem]
        obtain ⟨hval', hexec', hexec_take⟩ := splice_noop_eval hbi.1 c_new hval hnoop
        obtain ⟨hR₁_resp, _, heqS', hprecS', hbi_all⟩ :=
          splice_pending_in_extension false hR_resp hwf' heqS hprecS hHp hRp_nil hbi
        refine ⟨⟨sp', rc', R ++ [.resp p () false], S_calls.take j ++ [c_new] ++ S_calls.drop j,
          inv', hval', hexec'.trans hexec, hR₁_resp, ?_, heqS', hprecS'⟩⟩
        intro q
        by_cases hqp : q = p
        · subst q
          rw [scotThreadLin_of_returning (Function.update_self p _ s.threads)]
          exact ⟨by simp [History.procSubhistory_append, hRp_nil], cs_p, .delete k, hHp⟩
        · exact scotThreadLin_frame_splice (s₁ := s) c_new
            (by simp [Function.update_of_ne hqp]) rfl
            (by simp [History.procSubhistory_append, Ne.symm hqp])
            (fun _ _ => rfl) (fun idx i => hbi_all q idx i) hexec_take inv (hpm q)

/-! ### Preservation Across `init`, `invoke`, `alloc`, `reclaim`, and `step` -/

private theorem scotLinInv_init (P K : Type u) [DecidableEq P] [LinearOrder K] :
    ScotLinInv (scotInit P K) := by
  obtain ⟨spine, retChains, inv⟩ := scotInv_init P K
  have hsp : spine = [headAddr] :=
    inv.valid_spine.unique ⟨rfl, ⟨none, MarkedPtr.null⟩, by simp, trivial⟩
  subst hsp
  have hsk : spineKeys (scotInit P K).heap [headAddr] = ∅ :=
    spineKeys_head_only (nxt := none) (by simp [MarkedPtr.null_eq_unmarked])
  refine ⟨⟨[headAddr], retChains, [], [], inv, trivial, hsk.symm, nofun,
    fun p => (scotThreadLin_of_idle (scotInit_threads P K p)).mpr ⟨rfl, [], rfl⟩,
    fun _ => rfl, fun _ _ hc₀ _ _ => by
      simp [History.isCompletedOp_iff_lt_length] at hc₀⟩⟩

private theorem scotLinInv_invoke {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s s' : ScotState P K} {p : P} {op : SetOp K}
    (hlin : ScotLinInv s) (htr : (scotLTS P K).Tr s (.invoke p op) s') :
    ScotLinInv s' := by
  obtain ⟨spine, retChains, R, S_calls, inv, hval, hexec, hR_resp, hpm, heqS, hprecS⟩ :=
    hlin.exists_witness
  obtain ⟨sp', rc', inv'⟩ := scotInv_invoke ⟨spine, retChains, inv⟩ htr
  obtain ⟨hp_idle, rfl⟩ := htr
  have hsp_eq : sp' = spine := inv'.valid_spine.unique inv.valid_spine
  subst hsp_eq
  have hwf' := wellFormed_of_scotThreadLin hpm
  have hpm_p := (scotThreadLin_of_idle hp_idle).mp (hpm p)
  obtain ⟨hRp_nil, cs_p, hHp⟩ := hpm_p
  obtain ⟨_, heq_new, hprec_new⟩ :=
    History.append_pending_inv_extension (Op := fun _ : Unit => SetOp K)
      (Resp := fun _ : Unit => Bool) (x := ()) op hwf' heqS hprecS hHp hRp_nil
  refine ⟨⟨sp', rc', R, S_calls, inv', hval, hexec, hR_resp, ?_, heq_new, hprec_new⟩⟩
  intro q
  by_cases hqp : q = p
  · subst q
    cases op with
    | search k =>
      rw [scotThreadLin_of_findStart (Function.update_self p _ s.threads)]
      exact ⟨hRp_nil, cs_p, by simp [History.procSubhistory_append, hHp]⟩
    | insert k =>
      rw [scotThreadLin_of_insertAlloc (Function.update_self p _ s.threads)]
      exact ⟨hRp_nil, cs_p, by simp [History.procSubhistory_append, hHp]⟩
    | delete k =>
      rw [scotThreadLin_of_findStart (Function.update_self p _ s.threads)]
      exact ⟨hRp_nil, cs_p, by simp [History.procSubhistory_append, hHp]⟩
  · refine scotThreadLin_frame_id (by simp [Function.update_of_ne hqp])
      (by simp [History.procSubhistory_append, Ne.symm hqp]) rfl
      (fun idx j ⟨cs, op', hHq, hidx⟩ hbi => hidx ▸ callsBeforeInv_append_event_ne
        hHq (hidx ▸ hbi))
      (fun _ _ => rfl) inv (hpm q)

private theorem scotLinInv_alloc {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s s' : ScotState P K} {p : P} {addr : ℕ}
    (hlin : ScotLinInv s) (htr : (scotLTS P K).Tr s (.alloc p addr) s') :
    ScotLinInv s' := by
  obtain ⟨spine, retChains, R, S_calls, inv, hval, hexec, hR_resp, hpm, heqS, hprecS⟩ :=
    hlin.exists_witness
  obtain ⟨sp', rc', inv'⟩ := scotInv_alloc ⟨spine, retChains, inv⟩ htr
  obtain ⟨k, hp_al, hfree, rfl⟩ := htr
  have hne_lr : ∀ a, (s.heap a).IsLiveOrRetired → a ≠ addr := by
    rintro a ⟨nd, hl | hr⟩ rfl
    · rcases hfree with h | h <;> rw [h] at hl <;> cases hl
    · rcases hfree with h | h <;> rw [h] at hr <;> cases hr
  have hheap_sp : ∀ a ∈ spine,
      (Function.update s.heap addr ((s.heap addr).alloc ⟨some k, MarkedPtr.null⟩) a).status =
        (s.heap a).status := fun a ha => by
    obtain ⟨nd, hl⟩ := inv.valid_spine.live_of_mem ha
    simp [Function.update_of_ne (hne_lr a ⟨nd, Or.inl hl⟩)]
  have hsp_eq : sp' = spine :=
    inv'.valid_spine.unique (inv.valid_spine.congr_heap hheap_sp)
  subst hsp_eq
  refine ⟨⟨sp', rc', R, S_calls, inv', hval,
    hexec.trans (spineKeys_congr hheap_sp).symm, hR_resp, ?_, heqS, hprecS⟩⟩
  intro q
  by_cases hqp : q = p
  · subst q
    have hpm_p := (scotThreadLin_of_insertAlloc hp_al).mp (hpm p)
    rw [scotThreadLin_of_findStart (Function.update_self p _ s.threads)]
    simpa using hpm_p
  · exact scotThreadLin_frame_id (s₁ := s) (by simp [Function.update_of_ne hqp]) rfl rfl
      (fun _ _ _ h => h) (fun a ha => by simp [Function.update_of_ne (hne_lr a ha)]) inv (hpm q)

private theorem scotLinInv_reclaim {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s s' : ScotState P K} {addr : ℕ}
    (hlin : ScotLinInv s) (htr : (scotLTS P K).Tr s (.reclaim addr) s') :
    ScotLinInv s' := by
  obtain ⟨spine, retChains, R, S_calls, inv, hval, hexec, hR_resp, hpm, heqS, hprecS⟩ :=
    hlin.exists_witness
  obtain ⟨sp', rc', inv'⟩ := scotInv_reclaim ⟨spine, retChains, inv⟩ htr
  obtain ⟨⟨nd_r, hret_a⟩, hunp, rfl⟩ := htr
  have hne_sp : addr ∉ spine := fun hm => by
    obtain ⟨nd, hl⟩ := inv.valid_spine.live_of_mem hm
    rw [hret_a] at hl; cases hl
  have hheap_sp : ∀ a ∈ spine,
      (Function.update s.heap addr (s.heap addr).free a).status = (s.heap a).status := fun a ha =>
    by simp [Function.update_of_ne (fun h : a = addr => hne_sp (h ▸ ha))]
  have hsp_eq : sp' = spine :=
    inv'.valid_spine.unique (inv.valid_spine.congr_heap hheap_sp)
  subst hsp_eq
  refine ⟨⟨sp', rc', R, S_calls, inv', hval,
    hexec.trans (spineKeys_congr hheap_sp).symm, hR_resp, ?_, heqS, hprecS⟩⟩
  intro q
  have htq := inv.thread_inv q
  have hlin_q := hpm q
  have hne_prot : ∀ slot a, ProtectedNode s q slot a → a ≠ addr := by
    rintro slot a ⟨hp, _, _⟩ rfl; exact hunp ⟨q, slot, hp⟩
  let s' : ScotState P K := { s with heap := Function.update s.heap addr (s.heap addr).free }
  change ScotThreadLin s' R S_calls q
  cases hph : s.threads q with
  | idle =>
    rw [scotThreadLin_of_idle hph] at hlin_q
    rw [scotThreadLin_of_idle (s := s') hph]; exact hlin_q
  | insertAlloc _ =>
    rw [scotThreadLin_of_insertAlloc hph] at hlin_q
    rw [scotThreadLin_of_insertAlloc (s := s') hph]; exact hlin_q
  | findStart _ =>
    rw [scotThreadLin_of_findStart hph] at hlin_q
    rw [scotThreadLin_of_findStart (s := s') hph]; exact hlin_q
  | findAtHead _ =>
    rw [scotThreadLin_of_findAtHead hph] at hlin_q
    rw [scotThreadLin_of_findAtHead (s := s') hph]; exact hlin_q
  | findAtHeadVal _ _ =>
    rw [scotThreadLin_of_findAtHeadVal hph] at hlin_q
    rw [scotThreadLin_of_findAtHeadVal (s := s') hph]; exact hlin_q
  | insertCAS _ _ _ _ =>
    rw [scotThreadLin_of_insertCAS hph] at hlin_q
    rw [scotThreadLin_of_insertCAS (s := s') hph]; exact hlin_q
  | deleteMark _ _ _ _ =>
    rw [scotThreadLin_of_deleteMark hph] at hlin_q
    rw [scotThreadLin_of_deleteMark (s := s') hph]; exact hlin_q
  | deleteUnlink _ _ _ =>
    rw [scotThreadLin_of_deleteUnlink hph] at hlin_q
    rw [scotThreadLin_of_deleteUnlink (s := s') hph]; exact hlin_q
  | returning _ =>
    rw [scotThreadLin_of_returning hph] at hlin_q
    rw [scotThreadLin_of_returning (s := s') hph]; exact hlin_q
  | findProtectRead _ _ _ curr =>
    rw [scotThreadLin_of_findProtectRead hph] at hlin_q
    rw [threadInv_of_findProtectRead hph] at htq
    rw [scotThreadLin_of_findProtectRead (s := s') hph]
    have hne := hne_prot hp1 curr htq.2.2.1
    simpa [s', Function.update_of_ne hne] using hlin_q
  | findProtectVal _ _ _ curr _ =>
    rw [scotThreadLin_of_findProtectVal hph] at hlin_q
    rw [threadInv_of_findProtectVal hph] at htq
    rw [scotThreadLin_of_findProtectVal (s := s') hph]
    have hne := hne_prot hp1 curr htq.2.2.1
    simpa [s', Function.update_of_ne hne] using hlin_q
  | findScotCheck _ _ _ curr _ =>
    rw [scotThreadLin_of_findScotCheck hph] at hlin_q
    rw [threadInv_of_findScotCheck hph] at htq
    rw [scotThreadLin_of_findScotCheck (s := s') hph]
    have hne := hne_prot hp1 curr htq.2.2.1
    simpa [s', Function.update_of_ne hne] using hlin_q
  | findAfterLoop _ _ _ curr _ =>
    rw [scotThreadLin_of_findAfterLoop hph] at hlin_q
    rw [threadInv_of_findAfterLoop hph] at htq
    rw [scotThreadLin_of_findAfterLoop (s := s') hph]
    cases curr with
    | none => exact hlin_q
    | some c =>
      have hne := hne_prot hp1 c (htq.2.2.1 c rfl).1
      simpa [s', Function.update_of_ne hne] using hlin_q
  | findRetireLoop _ _ curr _ _ =>
    rw [scotThreadLin_of_findRetireLoop hph] at hlin_q
    rw [threadInv_of_findRetireLoop hph] at htq
    rw [scotThreadLin_of_findRetireLoop (s := s') hph]
    cases curr with
    | none => exact hlin_q
    | some c =>
      have hne := hne_prot hp1 c (htq.2.2.1 c rfl).1
      simpa [s', Function.update_of_ne hne] using hlin_q

private theorem scotLinInv_step {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P}
    (hlin : ScotLinInv s) (hact : s.threads p ≠ .idle)
    (hnoalloc : ∀ k, s.threads p ≠ .insertAlloc k) :
    ScotLinInv (scotStep s p).1 := by
  obtain ⟨spine, retChains, R, S_calls, inv, hval, hexec, hR_resp, hpm, heqS, hprecS⟩ :=
    hlin.exists_witness
  have hinv' : ScotInv (scotStep s p).1 := scotInv_step ⟨spine, retChains, inv⟩ hact hnoalloc
  have hwf' := wellFormed_of_scotThreadLin hpm
  have htp_inv := inv.thread_inv p
  have hpm_p := hpm p
  have same_rs : ∀ {s' : ScotState P K} (hinv_s' : ScotInv s')
      (hheap : s'.heap = s.heap) (hhist : s'.history = s.history)
      (hth_ne : ∀ q, q ≠ p → s'.threads q = s.threads q)
      (hlin_p : ScotThreadLin s' R S_calls p),
      ScotLinInv s' := by
    intro s' ⟨sp', rc', inv'⟩ hheap hhist hth_ne hlin_p
    have hsp_eq : sp' = spine := inv'.valid_spine.unique (hheap ▸ inv.valid_spine)
    subst hsp_eq
    refine ⟨⟨sp', rc', R, S_calls, inv', hval, by rw [hheap]; exact hexec, hR_resp, ?_,
      hhist ▸ heqS, hhist ▸ hprecS⟩⟩
    intro q
    by_cases hqp : q = p
    · subst q; exact hlin_p
    · exact scotThreadLin_frame_id (hth_ne q hqp) (by rw [hhist]) rfl
        (fun _ _ _ h => hhist ▸ h) (fun a _ => by rw [hheap]) inv (hpm q)
  cases htp : s.threads p with
  | idle => exact False.elim (hact htp)
  | insertAlloc k => exact False.elim (hnoalloc k htp)
  | findStart op =>
    rw [scotThreadLin_of_findStart htp] at hpm_p
    rw [scotStep_of_findStart htp] at hinv' ⊢
    exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
      ((scotThreadLin_of_findAtHead (Function.update_self p _ s.threads)).mpr hpm_p)
  | findAtHead op =>
    rw [scotThreadLin_of_findAtHead htp] at hpm_p
    rw [scotStep_of_findAtHead htp] at hinv' ⊢
    exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
      ((scotThreadLin_of_findAtHeadVal (Function.update_self p _ s.threads)).mpr hpm_p)
  | findAtHeadVal op ptr =>
    rw [scotThreadLin_of_findAtHeadVal htp] at hpm_p
    rw [scotStep_of_findAtHeadVal htp] at hinv' ⊢
    dsimp only at hinv' ⊢
    split_ifs at hinv' ⊢ with hchg
    · exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
        ((scotThreadLin_of_findAtHead (Function.update_self p _ s.threads)).mpr hpm_p)
    · push Not at hchg
      obtain ⟨nxt, hhd⟩ := inv.head_live
      have hptr_eq : ptr = MarkedPtr.unmarked nxt := by
        rw [← hchg, HeapSlot.nextOrNull_of_live hhd]
      obtain ⟨hRp_nil, cs_p, hHp⟩ := hpm_p
      cases hpa : ptr.addr with
      | none =>
        rw [hpa] at hinv'
        have hnxt_none : nxt = none := by rw [← hpa, hptr_eq]; rfl
        have hsp_eq : spine = [headAddr] :=
          inv.valid_spine.unique ⟨rfl, _, hhd, by rw [hnxt_none]; trivial⟩
        have hsk_empty : spineKeys s.heap spine = ∅ := hsp_eq ▸ spineKeys_head_only hhd
        refine same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _) ?_
        rw [scotThreadLin_of_findAfterLoop (Function.update_self p _ s.threads)]
        refine ⟨hRp_nil, cs_p, hHp, S_calls.length, callsBeforeInv_at_end hwf' heqS, ?_⟩
        rw [List.take_length, hexec, hsk_empty]; exact Finset.notMem_empty _
      | some a =>
        rw [hpa] at hinv'
        have hnxt_some : nxt = some a := by rw [← hpa, hptr_eq]; rfl
        refine same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _) ?_
        rw [scotThreadLin_of_findProtectRead (Function.update_self p _ s.threads)]
        refine ⟨hRp_nil, cs_p, hHp, S_calls.length, callsBeforeInv_at_end hwf' heqS, fun hlt => ?_⟩
        rw [List.take_length, hexec]
        cases hsp : spine with
        | nil => rw [hsp] at inv; exact False.elim inv.valid_spine
        | cons hd rest =>
          have hvs := inv.valid_spine; rw [hsp] at hvs
          obtain ⟨rfl, nd_h, hlive_h, hrest⟩ := hvs
          have heq_h := SlotStatus.live.inj (hlive_h.symm.trans hhd)
          subst heq_h
          rw [hnxt_some] at hrest
          cases rest with
          | nil => exact False.elim hrest
          | cons b tail =>
            obtain ⟨rfl, _⟩ := hrest
            have hsort : SortedSpine s.heap ([] ++ [headAddr] ++ [] ++ (a :: tail)) := by
              simpa [hsp] using inv.sorted_spine
            have hlt_tail := (sortedSpine_mem_keyLt_of_append
              (by simpa [hsp] using inv.sorted_spine :
                SortedSpine s.heap ([headAddr] ++ [a] ++ tail))).2
            change op.key ∉ spineKeys s.heap ([] ++ [headAddr] ++ [] ++ (a :: tail))
            refine not_mem_spineKeys_between hsort
              (by rw [HeapSlot.keyOrNone_of_live hhd]; exact keyLt_none_some _)
              (fun _ h => by cases h) (fun x hx => ?_)
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hlt
            · exact keyLt_trans hlt (hlt_tail x hx')
  | findProtectRead op prev prevNext curr =>
    rw [scotThreadLin_of_findProtectRead htp] at hpm_p
    rw [scotStep_of_findProtectRead htp] at hinv' ⊢
    exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
      ((scotThreadLin_of_findProtectVal (Function.update_self p _ s.threads)).mpr hpm_p)
  | findProtectVal op prev prevNext curr ptr =>
    rw [scotThreadLin_of_findProtectVal htp] at hpm_p
    rw [threadInv_of_findProtectVal htp] at htp_inv
    obtain ⟨_, _, hprot1, _, _, _, _⟩ := htp_inv
    obtain ⟨hRp_nil, cs_p, hHp, j, hbi, hobs⟩ := hpm_p
    rw [scotStep_of_findProtectVal htp] at hinv' ⊢
    dsimp only at hinv' ⊢
    split_ifs at hinv' ⊢ with hchg
    · exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
        ((scotThreadLin_of_findProtectRead (Function.update_self p _ s.threads)).mpr
          ⟨hRp_nil, cs_p, hHp, j, hbi, hobs⟩)
    · push Not at hchg
      have hmk : ptr.marked = false := by rename_i h _; simpa using h
      have hlt_f : keyLtVal (s.heap curr).keyOrNone op.key = false := by
        rename_i _ h; simpa using h
      have hnlt : ¬ keyLt (s.heap curr).keyOrNone (some op.key) := fun h => by
        have := (keyLtVal_eq_true_iff _ _).mpr h; rw [hlt_f] at this; cases this
      refine same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _) ?_
      rw [scotThreadLin_of_findAfterLoop (Function.update_self p _ s.threads)]
      by_cases hkeq : (s.heap curr).keyOrNone = some op.key
      · have hunm_c : (s.heap curr).nextOrNull.marked = false := by rw [hchg, hmk]
        obtain ⟨hcurr_sp, nd_c, hlive_c, hnm_c⟩ :=
          inv.unmarked_mem_spine hprot1.2.1 hprot1.2.2 hunm_c
        have hkey_c : nd_c.key = some op.key := by
          rwa [HeapSlot.keyOrNone_of_live hlive_c] at hkeq
        refine ⟨hRp_nil, cs_p, hHp, S_calls.length, callsBeforeInv_at_end hwf' heqS, ?_⟩
        simp only [hkeq, ↓reduceIte, List.take_length, hexec]
        exact (mem_spineKeys_iff _ _ _).mpr ⟨curr, hcurr_sp, nd_c, hlive_c, hnm_c, hkey_c⟩
      · refine ⟨hRp_nil, cs_p, hHp, j, hbi, ?_⟩
        simp only [hkeq, ↓reduceIte]
        exact hobs (keyLt_some_of_ne_not_lt hnlt hkeq)
    · push Not at hchg
      have hmk : ptr.marked = false := by rename_i h _; simpa using h
      have hlt_t : keyLtVal (s.heap curr).keyOrNone op.key = true := by
        rename_i _ h; simpa using h
      have hlt_c : keyLt (s.heap curr).keyOrNone (some op.key) :=
        (keyLtVal_eq_true_iff _ _).mp hlt_t
      have hunm_c : (s.heap curr).nextOrNull.marked = false := by rw [hchg, hmk]
      obtain ⟨hcurr_sp, nd_c, hlive_c, _⟩ := inv.unmarked_mem_spine hprot1.2.1 hprot1.2.2 hunm_c
      have hnext_c : nd_c.next = ptr := by
        rwa [HeapSlot.nextOrNull_of_live hlive_c] at hchg
      obtain ⟨pref, suf, nd_c', hsp_eq, hlive_c', hsuf_sp⟩ := inv.valid_spine.split_at hcurr_sp
      have heq_ndc := SlotStatus.live.inj (hlive_c'.symm.trans hlive_c)
      subst heq_ndc
      rw [hnext_c] at hsuf_sp
      cases hpa : ptr.addr with
      | none =>
        rw [hpa] at hsuf_sp hinv'
        cases suf with
        | cons _ _ => exact False.elim hsuf_sp
        | nil =>
          refine same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _) ?_
          rw [scotThreadLin_of_findAfterLoop (Function.update_self p _ s.threads)]
          refine ⟨hRp_nil, cs_p, hHp, S_calls.length, callsBeforeInv_at_end hwf' heqS, ?_⟩
          rw [List.take_length, hexec]
          have hsp_rew : pref ++ [curr] ++ [] ++ [] = spine := by simp [hsp_eq]
          rw [← hsp_rew]
          exact not_mem_spineKeys_between (hsp_rew ▸ inv.sorted_spine) hlt_c
            (fun _ h => by cases h) (fun _ h => by cases h)
      | some nxt =>
        rw [hpa] at hsuf_sp hinv'
        cases suf with
        | nil => exact False.elim hsuf_sp
        | cons b tail =>
          obtain ⟨rfl, _⟩ := hsuf_sp
          refine same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _) ?_
          rw [scotThreadLin_of_findProtectRead (Function.update_self p _ s.threads)]
          refine ⟨hRp_nil, cs_p, hHp, S_calls.length, callsBeforeInv_at_end hwf' heqS,
            fun hlt => ?_⟩
          rw [List.take_length, hexec]
          have hsp_rew : pref ++ [curr] ++ [] ++ (nxt :: tail) = spine := by simp [hsp_eq]
          have hsort_rew : SortedSpine s.heap (pref ++ [curr] ++ [] ++ (nxt :: tail)) :=
            hsp_rew ▸ inv.sorted_spine
          have hlt_tail := (sortedSpine_mem_keyLt_of_append
            (by simpa [hsp_eq] using inv.sorted_spine :
              SortedSpine s.heap ((pref ++ [curr]) ++ [nxt] ++ tail))).2
          rw [← hsp_rew]
          refine not_mem_spineKeys_between hsort_rew hlt_c (fun _ h => by cases h) fun x hx => ?_
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hlt
          · exact keyLt_trans hlt (hlt_tail x hx')
    · exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
        ((scotThreadLin_of_findScotCheck (Function.update_self p _ s.threads)).mpr
          ⟨hRp_nil, cs_p, hHp, j, hbi, hobs⟩)
  | findScotCheck op prev prevNext curr ptr =>
    rw [scotThreadLin_of_findScotCheck htp] at hpm_p
    rw [threadInv_of_findScotCheck htp] at htp_inv
    obtain ⟨hprot2, _, _, _, hmk, hcurr_nxt, hlt_prev, hmp, _⟩ := htp_inv
    obtain ⟨hRp_nil, cs_p, hHp, _, _, _⟩ := hpm_p
    rw [scotStep_of_findScotCheck htp] at hinv' ⊢
    dsimp only at hinv' ⊢
    split_ifs at hinv' ⊢ with hval_chk
    · exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
        ((scotThreadLin_of_findStart (Function.update_self p _ s.threads)).mpr ⟨hRp_nil, cs_p, hHp⟩)
    · push Not at hval_chk
      have hunm_p : (s.heap prev).nextOrNull.marked = false := by rw [hval_chk]; rfl
      obtain ⟨hprev_sp, nd_p, hlive_p, _⟩ := inv.unmarked_mem_spine hprot2.2.1 hprot2.2.2 hunm_p
      have hnext_p : nd_p.next = MarkedPtr.unmarked (some prevNext) := by
        rwa [HeapSlot.nextOrNull_of_live hlive_p] at hval_chk
      have hpn_sp : prevNext ∈ spine :=
        inv.valid_spine.next_mem hprev_sp hlive_p (by rw [hnext_p]; rfl)
      have hmp_curr : MarkedPath s.heap prevNext (some curr) := hmp hpn_sp
      have hcurr_sp : curr ∈ spine := hmp_curr.target_mem_spine inv.valid_spine hpn_sp
      obtain ⟨nd_c, hlive_c⟩ := inv.valid_spine.live_of_mem hcurr_sp
      have hnext_c : nd_c.next = MarkedPtr.mkMarked ptr.addr := by
        have h1 : nd_c.next = ptr := by
          rwa [HeapSlot.nextOrNull_of_live hlive_c] at hcurr_nxt
        cases ptr with | mk a m => cases hmk; exact h1
      have hmp_nxt : MarkedPath s.heap prevNext ptr.addr := hmp_curr.snoc hlive_c hnext_c
      obtain ⟨pref, tail, nd_p', hsp_eq, hlive_p', htail_sp⟩ := inv.valid_spine.split_at hprev_sp
      have heq_ndp := SlotStatus.live.inj (hlive_p'.symm.trans hlive_p)
      subst heq_ndp
      rw [hnext_p] at htail_sp
      have hnodup_tail : tail.Nodup :=
        (List.nodup_append.mp (hsp_eq ▸ inv.sorted_spine.nodup)).2.1
      obtain ⟨seg, suf, htail_eq, hsuf_sp, hseg_m, _⟩ :=
        hmp_nxt.split_validSpine htail_sp hnodup_tail
      have hsp_full : pref ++ [prev] ++ seg ++ suf = spine := by
        rw [hsp_eq, htail_eq]; simp [List.append_assoc]
      cases hpa : ptr.addr with
      | none =>
        rw [hpa] at hsuf_sp hinv'
        cases suf with
        | cons _ _ => exact False.elim hsuf_sp
        | nil =>
          refine same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _) ?_
          rw [scotThreadLin_of_findAfterLoop (Function.update_self p _ s.threads)]
          refine ⟨hRp_nil, cs_p, hHp, S_calls.length, callsBeforeInv_at_end hwf' heqS, ?_⟩
          rw [List.take_length, hexec, ← hsp_full]
          exact not_mem_spineKeys_between (hsp_full ▸ inv.sorted_spine) hlt_prev
            hseg_m (fun _ h => by cases h)
      | some nxt =>
        rw [hpa] at hsuf_sp hinv'
        cases suf with
        | nil => exact False.elim hsuf_sp
        | cons b rest =>
          obtain ⟨rfl, _⟩ := hsuf_sp
          refine same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _) ?_
          rw [scotThreadLin_of_findProtectRead (Function.update_self p _ s.threads)]
          refine ⟨hRp_nil, cs_p, hHp, S_calls.length, callsBeforeInv_at_end hwf' heqS,
            fun hlt => ?_⟩
          rw [List.take_length, hexec]
          have hlt_rest := (sortedSpine_mem_keyLt_of_append
            (by simpa [← hsp_full, List.append_assoc] using inv.sorted_spine :
              SortedSpine s.heap ((pref ++ [prev] ++ seg) ++ [nxt] ++ rest))).2
          rw [← hsp_full]
          refine not_mem_spineKeys_between (hsp_full ▸ inv.sorted_spine) hlt_prev hseg_m
            fun x hx => ?_
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hlt
          · exact keyLt_trans hlt (hlt_rest x hx')
  | findAfterLoop op prev prevNext curr nextPtr =>
    rw [scotThreadLin_of_findAfterLoop htp] at hpm_p
    rw [threadInv_of_findAfterLoop htp] at htp_inv
    obtain ⟨hprot2, _, _, _, hsome, _⟩ := htp_inv
    obtain ⟨hRp_nil, cs_p, hHp, j, hbi, hobs⟩ := hpm_p
    rw [scotStep_of_findAfterLoop htp] at hinv' ⊢
    split_ifs at hinv' ⊢ with hunl
    · cases prevNext with
      | none =>
        exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
          ((scotThreadLin_of_findStart (Function.update_self p _ s.threads)).mpr
            ⟨hRp_nil, cs_p, hHp⟩)
      | some pn =>
        dsimp only at hinv' ⊢
        split_ifs at hinv' ⊢ with hcas
        · obtain ⟨sp', rc', inv'⟩ := hinv'
          have hunm_p : (s.heap prev).nextOrNull.marked = false := by rw [hcas]; rfl
          obtain ⟨hprev_sp, nd_p, hlive_p, _⟩ := inv.unmarked_mem_spine hprot2.2.1 hprot2.2.2 hunm_p
          have hnext_p : nd_p.next = MarkedPtr.unmarked (some pn) := by
            rwa [HeapSlot.nextOrNull_of_live hlive_p] at hcas
          obtain ⟨pref, tail, nd_p', hsp_eq, hlive_p', htail_sp⟩ :=
            inv.valid_spine.split_at hprev_sp
          have heq_ndp := SlotStatus.live.inj (hlive_p'.symm.trans hlive_p)
          subst heq_ndp
          rw [hnext_p] at htail_sp
          have hnodup_tail : tail.Nodup :=
            (List.nodup_append.mp (hsp_eq ▸ inv.sorted_spine.nodup)).2.1
          have hpn_sp : pn ∈ spine :=
            inv.valid_spine.next_mem hprev_sp hlive_p (by rw [hnext_p]; rfl)
          obtain ⟨seg, suf, htail_eq, hsuf_sp, hseg_m, _⟩ :=
            ((hsome pn rfl).2 hpn_sp).split_validSpine htail_sp hnodup_tail
          have hsp_full : spine = pref ++ [prev] ++ seg ++ suf := by
            rw [hsp_eq, htail_eq]; simp [List.append_assoc]
          have hnodup_full : (pref ++ [prev] ++ seg ++ suf).Nodup :=
            hsp_full ▸ inv.sorted_spine.nodup
          have hprev_notin_pref : prev ∉ pref := fun h =>
            (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnodup_full).1).1).2.2
              prev h prev List.mem_cons_self rfl
          have hprev_notin_suf : prev ∉ suf := fun h =>
            (List.nodup_append.mp hnodup_full).2.2 prev (by simp) prev h rfl
          let heap' :=
            Function.update s.heap prev ((s.heap prev).setNext (MarkedPtr.unmarked curr))
          have hvs' : ValidSpine heap' (some headAddr) (pref ++ [prev] ++ suf) :=
            ValidSpine.excise_after (hsp_full ▸ inv.valid_spine) hlive_p hsuf_sp
              hprev_notin_pref hprev_notin_suf
          have hsp_eq' : sp' = pref ++ [prev] ++ suf := inv'.valid_spine.unique hvs'
          subst hsp_eq'
          have hsk_eq : spineKeys heap' (pref ++ [prev] ++ suf) = spineKeys s.heap spine := by
            rw [hsp_full, ← spineKeys_excise_marked
              (pref := pref ++ [prev]) (seg := seg) (suf := suf) hseg_m]
            ext x
            simp only [mem_spineKeys_iff, List.mem_append, List.mem_singleton]
            constructor
            · rintro ⟨a, (ha | hap) | ha, nd, hl, hnm, hk⟩
              · have hne : a ≠ prev := fun h => hprev_notin_pref (h ▸ ha)
                simp only [heap', Function.update_of_ne hne] at hl
                exact ⟨a, Or.inl (Or.inl ha), nd, hl, hnm, hk⟩
              · subst hap
                dsimp only [heap'] at hl
                rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_p] at hl
                have := SlotStatus.live.inj hl; subst this
                exact ⟨a, Or.inl (Or.inr rfl), nd_p', hlive_p, by rw [hnext_p]; rfl, hk⟩
              · have hne : a ≠ prev := fun h => hprev_notin_suf (h ▸ ha)
                simp only [heap', Function.update_of_ne hne] at hl
                exact ⟨a, Or.inr ha, nd, hl, hnm, hk⟩
            · rintro ⟨a, (ha | hap) | ha, nd, hl, hnm, hk⟩
              · have hne : a ≠ prev := fun h => hprev_notin_pref (h ▸ ha)
                exact ⟨a, Or.inl (Or.inl ha), nd,
                  by simp [heap', Function.update_of_ne hne, hl], hnm, hk⟩
              · subst hap
                have := SlotStatus.live.inj (hl.symm.trans hlive_p); subst this
                exact ⟨a, Or.inl (Or.inr rfl),
                  { nd with next := MarkedPtr.unmarked curr },
                  by
                    dsimp only [heap']
                    rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_p],
                  rfl, hk⟩
              · have hne : a ≠ prev := fun h => hprev_notin_suf (h ▸ ha)
                exact ⟨a, Or.inr ha, nd,
                  by simp [heap', Function.update_of_ne hne, hl], hnm, hk⟩
          have hkey_all : ∀ a, (heap' a).keyOrNone = (s.heap a).keyOrNone := fun a => by
            by_cases hap : a = prev
            · subst a; simp [heap', Function.update_self]
            · simp [heap', Function.update_of_ne hap]
          refine ⟨⟨pref ++ [prev] ++ suf, rc', R, S_calls, inv', hval,
            hexec.trans hsk_eq.symm, hR_resp, ?_, heqS, hprecS⟩⟩
          intro q
          by_cases hqp : q = p
          · subst q
            rw [scotThreadLin_of_findRetireLoop (Function.update_self p _ s.threads)]
            refine ⟨hRp_nil, cs_p, hHp, j, hbi, ?_⟩
            cases curr with
            | none => exact hobs
            | some c => dsimp only at hobs ⊢; rw [hkey_all c]; exact hobs
          · exact scotThreadLin_frame_id (s₁ := s) (by simp [Function.update_of_ne hqp]) rfl rfl
              (fun _ _ _ h => h) (fun a _ => hkey_all a) inv (hpm q)
        · exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
            ((scotThreadLin_of_findStart (Function.update_self p _ s.threads)).mpr
              ⟨hRp_nil, cs_p, hHp⟩)
    · exact scotLinInv_finishDoFind inv hinv' hval hexec hR_resp hpm heqS hprecS hHp hRp_nil
        hbi hobs (fun k newNode hop => by
          rw [htp, hop, ownsInsert_findAfterLoop, ownsInsert_findStart_insert]; exact ⟨rfl, rfl⟩)
  | findRetireLoop op prev curr nextPtr walk =>
    rw [scotThreadLin_of_findRetireLoop htp] at hpm_p
    rw [threadInv_of_findRetireLoop htp] at htp_inv
    obtain ⟨_, _, _, hchain, hnd_rc⟩ := htp_inv
    obtain ⟨hRp_nil, cs_p, hHp, j, hbi, hobs⟩ := hpm_p
    cases hrc : retChains p with
    | nil => rw [hrc] at hchain; exact False.elim hchain
    | cons w rest =>
      rw [hrc] at hchain hnd_rc
      cases rest with
      | nil =>
        obtain ⟨rfl, nd_w, hlive_w, hnext_w⟩ := hchain
        have hwalk_rc : walk ∈ retChains p := by rw [hrc]; exact List.mem_cons_self
        have hwalk_not_sp : walk ∉ spine := inv.ret_not_spine p walk hwalk_rc
        have hnxt_eq : (s.heap walk).nextOrNull.addr = curr := by
          rw [HeapSlot.nextOrNull_of_live hlive_w, hnext_w]; rfl
        let sRet : ScotState P K :=
          { s with heap := Function.update s.heap walk (s.heap walk).retire }
        have hheap_ret_sp : ∀ a ∈ spine, (sRet.heap a).status = (s.heap a).status := fun a ha => by
          have hne : a ≠ walk := fun h => hwalk_not_sp (h ▸ ha)
          simp [sRet, Function.update_of_ne hne]
        have hkey_ret : ∀ a, (sRet.heap a).keyOrNone = (s.heap a).keyOrNone := fun a => by
          by_cases haw : a = walk
          · subst a; simp [sRet, Function.update_self]
          · simp [sRet, Function.update_of_ne haw]
        have hsk_ret : spineKeys sRet.heap spine = spineKeys s.heap spine :=
          spineKeys_congr hheap_ret_sp
        have hwhd : walk ≠ headAddr := fun h => by
          have hhd_sp : headAddr ∈ spine := by
            cases spine with
            | nil => exact False.elim inv.valid_spine
            | cons a _ => obtain ⟨rfl, _⟩ := inv.valid_spine; exact List.mem_cons_self
          exact hwalk_not_sp (h ▸ hhd_sp)
        have hinv_sRet : ScotInvData
            { sRet with threads := Function.update sRet.threads p (.findStart op) }
            spine (Function.update retChains p []) :=
          { head_live := by
              obtain ⟨nxt, hhd⟩ := inv.head_live
              exact ⟨nxt, by simp [sRet, Function.update_of_ne hwhd.symm, hhd]⟩
            valid_spine := inv.valid_spine.congr_heap hheap_ret_sp
            sorted_spine := inv.sorted_spine.congr_keys fun a _ => hkey_ret a
            spine_keys_some := fun a ha hne => by
              rw [hkey_ret a]; exact inv.spine_keys_some a ha hne
            retired_marked := fun a nd hr => by
              by_cases haw : a = walk
              · subst a
                dsimp only [sRet] at hr
                rw [Function.update_self, HeapSlot.retire_status_of_live hlive_w] at hr
                have := SlotStatus.retired.inj hr; rw [← this, hnext_w]; rfl
              · simp only [sRet, Function.update_of_ne haw] at hr
                exact inv.retired_marked a nd hr
            live_partition := fun a nd hl => by
              by_cases haw : a = walk
              · subst a
                dsimp only [sRet] at hl
                rw [Function.update_self, HeapSlot.retire_status_of_live hlive_w] at hl
                cases hl
              · simp only [sRet, Function.update_of_ne haw] at hl
                rcases inv.live_partition a nd hl with h1 | ⟨q, k, h2⟩ | ⟨q, h3⟩
                · exact Or.inl h1
                · by_cases hqp : q = p
                  · subst q
                    exact Or.inr (Or.inl ⟨p, k, by
                      dsimp only
                      rw [Function.update_self]
                      rw [htp] at h2
                      exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.2
                        prev curr nextPtr walk).mpr h2⟩)
                  · exact Or.inr (Or.inl ⟨q, k, by simp [sRet, Function.update_of_ne hqp, h2]⟩)
                · by_cases hqp : q = p
                  · subst q; rw [hrc] at h3
                    exact False.elim (haw (List.mem_singleton.mp h3))
                  · exact Or.inr (Or.inr ⟨q, by simp [Function.update_of_ne hqp, h3]⟩)
            insert_live := fun q a k hq => by
              have hq' : OwnsInsert (s.threads q) a k := by
                by_cases hqp : q = p
                · subst q; dsimp only at hq; rw [Function.update_self] at hq
                  rw [htp]
                  exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.2 prev curr nextPtr walk).mp hq
                · simpa [sRet, Function.update_of_ne hqp] using hq
              have haw : a ≠ walk := fun h => inv.insert_not_ret q p a k hq' (h ▸ hwalk_rc)
              simpa [sRet, Function.update_of_ne haw] using inv.insert_live q a k hq'
            insert_not_spine := fun q a k hq => by
              have hq' : OwnsInsert (s.threads q) a k := by
                by_cases hqp : q = p
                · subst q; dsimp only at hq; rw [Function.update_self] at hq
                  rw [htp]
                  exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.2 prev curr nextPtr walk).mp hq
                · simpa [sRet, Function.update_of_ne hqp] using hq
              exact inv.insert_not_spine q a k hq'
            insert_not_ret := fun q r a k hq => by
              have hq' : OwnsInsert (s.threads q) a k := by
                by_cases hqp : q = p
                · subst q; dsimp only at hq; rw [Function.update_self] at hq
                  rw [htp]
                  exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.2 prev curr nextPtr walk).mp hq
                · simpa [sRet, Function.update_of_ne hqp] using hq
              by_cases hrp : r = p
              · subst r; simp [Function.update_self]
              · simp only [Function.update_of_ne hrp]; exact inv.insert_not_ret q r a k hq'
            insert_uniq := fun q₁ q₂ a k₁ k₂ h₁ h₂ => by
              have hconv : ∀ q k,
                  OwnsInsert (Function.update sRet.threads p (.findStart op) q) a k →
                    OwnsInsert (s.threads q) a k := fun q k hq => by
                by_cases hqp : q = p
                · subst q; rw [Function.update_self] at hq
                  rw [htp]
                  exact ((ownsInsert_opKind_eq op a k).2.2.2.2.2.2 prev curr nextPtr walk).mp hq
                · simpa [sRet, Function.update_of_ne hqp] using hq
              exact inv.insert_uniq q₁ q₂ a k₁ k₂ (hconv q₁ k₁ h₁) (hconv q₂ k₂ h₂)
            ret_not_spine := fun q a ha => by
              by_cases hqp : q = p
              · subst q; simp [Function.update_self] at ha
              · simp only [Function.update_of_ne hqp] at ha; exact inv.ret_not_spine q a ha
            ret_disj := fun q₁ q₂ a hne ha => by
              by_cases hq₁ : q₁ = p
              · subst q₁; simp [Function.update_self] at ha
              · simp only [Function.update_of_ne hq₁] at ha
                by_cases hq₂ : q₂ = p
                · subst q₂; simp [Function.update_self]
                · simp only [Function.update_of_ne hq₂]; exact inv.ret_disj q₁ q₂ a hne ha
            thread_inv := fun q => by
              by_cases hqp : q = p
              · subst q
                rw [threadInv_of_findStart (Function.update_self p _ sRet.threads)]
                exact Function.update_self p [] retChains
              · refine threadInv_frame_other (inv.thread_inv q)
                  (Function.update_of_ne hqp _ _) rfl (Function.update_of_ne hqp _ _)
                  (fun a ha => (notInsertOwned_update_same (fun x key => by
                    rw [htp]
                    exact (ownsInsert_opKind_eq op x key).2.2.2.2.2.2
                      prev curr nextPtr walk) a).mpr ha)
                  (fun a hlr _ => by
                    by_cases haw : a = walk
                    · subst a
                      refine ⟨⟨nd_w, Or.inr (by
                          dsimp only [sRet]
                          rw [Function.update_self, HeapSlot.retire_status_of_live hlive_w])⟩,
                        hkey_ret walk, fun _ => by simp [sRet, Function.update_self]⟩
                    · exact ⟨by simpa [sRet, Function.update_of_ne haw] using hlr,
                        hkey_ret a, fun _ => by simp [sRet, Function.update_of_ne haw]⟩)
                  (fun k a hq => by
                    have haw : a ≠ walk := fun h => inv.insert_not_ret q p a k hq (h ▸ hwalk_rc)
                    simp [sRet, Function.update_of_ne haw])
                  (fun a ha => by
                    have haw : a ≠ walk := fun h =>
                      inv.ret_disj p q walk (Ne.symm hqp) hwalk_rc (h ▸ ha)
                    simp [sRet, Function.update_of_ne haw])
                  (fun pn tgt _ _ hmp hmem =>
                    (hmp hmem).congr_of_spine inv.valid_spine hmem fun x hx nd hnd _ => by
                      have hxw : x ≠ walk := fun h => hwalk_not_sp (h ▸ hx)
                      simp [sRet, Function.update_of_ne hxw, hnd]) }
        have hpm_sRet' : ∀ q,
            ScotThreadLin { sRet with threads := Function.update sRet.threads p (.findStart op) }
              R S_calls q := fun q => by
          by_cases hqp : q = p
          · subst q
            rw [scotThreadLin_of_findStart (Function.update_self p _ sRet.threads)]
            exact ⟨hRp_nil, cs_p, hHp⟩
          · exact scotThreadLin_frame_id (s₁ := s) (Function.update_of_ne hqp _ _) rfl rfl
              (fun _ _ _ h => h) (fun a _ => hkey_ret a) inv (hpm q)
        have heq_fin :
            finishDoFind sRet p op prev curr nextPtr =
              finishDoFind { sRet with threads := Function.update sRet.threads p (.findStart op) }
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
              by_cases hf : (sRet.heap c).keyOrNone = some k <;>
                simp [hf, Function.update_idem]
        rw [scotStep_of_findRetireLoop htp] at hinv' ⊢
        dsimp only at hinv' ⊢
        rw [hnxt_eq] at hinv' ⊢
        simp only [↓reduceIte] at hinv' ⊢
        rw [heq_fin] at hinv' ⊢
        exact scotLinInv_finishDoFind hinv_sRet hinv' hval (hexec.trans hsk_ret.symm)
          hR_resp hpm_sRet' heqS hprecS hHp hRp_nil hbi
          (by
            cases curr with
            | none => exact hobs
            | some c => dsimp only at hobs ⊢; rw [hkey_ret c]; exact hobs)
          (fun k newNode hop => by
            dsimp only; rw [Function.update_self, hop, ownsInsert_findStart_insert]
            exact ⟨rfl, rfl⟩)
      | cons w' tail' =>
        obtain ⟨rfl, hne_w'c, ⟨nd_w, hlive_w, hnext_w⟩, _⟩ := hchain
        have hwalk_rc : walk ∈ retChains p := by rw [hrc]; exact List.mem_cons_self
        have hwalk_not_sp : walk ∉ spine := inv.ret_not_spine p walk hwalk_rc
        have hnxt_eq : (s.heap walk).nextOrNull.addr = some w' := by
          rw [HeapSlot.nextOrNull_of_live hlive_w, hnext_w]; rfl
        rw [scotStep_of_findRetireLoop htp] at hinv' ⊢
        dsimp only at hinv' ⊢
        rw [hnxt_eq] at hinv' ⊢
        simp only [hne_w'c, ↓reduceIte] at hinv' ⊢
        obtain ⟨sp', rc', inv'⟩ := hinv'
        have hheap_ret_sp : ∀ a ∈ spine,
            (Function.update s.heap walk (s.heap walk).retire a).status = (s.heap a).status :=
          fun a ha => by
            have hne : a ≠ walk := fun h => hwalk_not_sp (h ▸ ha)
            simp [Function.update_of_ne hne]
        have hkey_ret : ∀ a,
            (Function.update s.heap walk (s.heap walk).retire a).keyOrNone =
              (s.heap a).keyOrNone := fun a => by
          by_cases haw : a = walk
          · subst a; simp [Function.update_self]
          · simp [Function.update_of_ne haw]
        have hsp_eq : sp' = spine :=
          inv'.valid_spine.unique (inv.valid_spine.congr_heap hheap_ret_sp)
        subst hsp_eq
        refine ⟨⟨sp', rc', R, S_calls, inv', hval,
          hexec.trans (spineKeys_congr hheap_ret_sp).symm, hR_resp, ?_, heqS, hprecS⟩⟩
        intro q
        by_cases hqp : q = p
        · subst q
          rw [scotThreadLin_of_findRetireLoop (Function.update_self p _ s.threads)]
          refine ⟨hRp_nil, cs_p, hHp, j, hbi, ?_⟩
          cases curr with
          | none => exact hobs
          | some c => dsimp only at hobs ⊢; rw [hkey_ret c]; exact hobs
        · exact scotThreadLin_frame_id (s₁ := s) (by simp [Function.update_of_ne hqp]) rfl rfl
            (fun _ _ _ h => h) (fun a _ => hkey_ret a) inv (hpm q)
  | insertCAS k newNode prev curr =>
    rw [scotThreadLin_of_insertCAS htp] at hpm_p
    rw [threadInv_of_insertCAS htp] at htp_inv
    obtain ⟨hprot2, hlt_prev, hcurr, hlive_n, _⟩ := htp_inv
    obtain ⟨hRp_nil, cs_p, hHp⟩ := hpm_p
    rw [scotStep_of_insertCAS htp] at hinv' ⊢
    split_ifs at hinv' ⊢ with hcas
    · -- LINEARIZATION POINT 1: `insertCAS` succeeds.
      obtain ⟨sp', rc', inv'⟩ := hinv'
      have hunm_p : (s.heap prev).nextOrNull.marked = false := by rw [hcas]; rfl
      obtain ⟨hprev_sp, nd_p, hlive_p, _⟩ := inv.unmarked_mem_spine hprot2.2.1 hprot2.2.2 hunm_p
      have hnext_p : nd_p.next = MarkedPtr.unmarked curr := by
        rwa [HeapSlot.nextOrNull_of_live hlive_p] at hcas
      obtain ⟨pref, suf, nd_p', hsp_eq, hlive_p', hsuf_sp⟩ := inv.valid_spine.split_at hprev_sp
      have heq_ndp := SlotStatus.live.inj (hlive_p'.symm.trans hlive_p)
      subst heq_ndp
      have hnodup_sp := inv.sorted_spine.nodup
      have hprev_notin_pref : prev ∉ pref := fun h =>
        (List.nodup_append.mp (List.nodup_append.mp (hsp_eq ▸ hnodup_sp)).1).2.2
          prev h prev List.mem_cons_self rfl
      have hprev_notin_suf : prev ∉ suf := fun h =>
        (List.nodup_append.mp (hsp_eq ▸ hnodup_sp)).2.2 prev (by simp) prev h rfl
      have hown_self : OwnsInsert (s.threads p) newNode k := by
        rw [htp, ownsInsert_insertCAS]; exact ⟨rfl, rfl⟩
      have hnew_ne_prev : newNode ≠ prev := fun h =>
        inv.insert_not_spine p newNode k hown_self (h ▸ hprev_sp)
      let heap' := Function.update s.heap prev
        ((s.heap prev).setNext (MarkedPtr.unmarked (some newNode)))
      have hvs' : ValidSpine heap' (some headAddr) (pref ++ [prev, newNode] ++ suf) :=
        ValidSpine.insert_after (hsp_eq ▸ inv.valid_spine) hlive_p hlive_n
          (by simp [hnext_p]) hprev_notin_pref hprev_notin_suf
          (hsp_eq ▸ inv.insert_not_spine p newNode k hown_self)
      have hsp_eq' : sp' = pref ++ [prev, newNode] ++ suf := inv'.valid_spine.unique hvs'
      subst hsp_eq'
      have hagree : ∀ a ∈ pref ++ suf, (heap' a).status = (s.heap a).status := fun a ha => by
        have hne : a ≠ prev := fun h => by
          rcases List.mem_append.mp ha with h1 | h2
          · exact hprev_notin_pref (h ▸ h1)
          · exact hprev_notin_suf (h ▸ h2)
        simp [heap', Function.update_of_ne hne]
      obtain ⟨hnot_in, hsk_new⟩ := spineKeys_insert_node
        (nd_n := ⟨some k, MarkedPtr.unmarked curr⟩)
        inv'.sorted_spine hlive_p
        (by dsimp only; rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_p])
        (by rw [hnext_p]; rfl)
        (by simp [Function.update_of_ne hnew_ne_prev, hlive_n])
        rfl rfl hagree
      rw [← hsp_eq] at hnot_in hsk_new
      have hstep_set : setStep (execCalls (∅ : Finset K) S_calls) (.insert k) =
          (spineKeys heap' (pref ++ [prev, newNode] ++ suf), true) := by
        rw [hexec, hsk_new]; simp [hnot_in]
      obtain ⟨hval', hexec'⟩ := callsValid_snoc p (.insert k) true hval hstep_set
      have hseqS := History.isSequential_flatMap_toEvents S_calls
      obtain ⟨hR₁_resp, _, _, heqS', hprecS'⟩ :=
        History.linearize_pending_in_extension (Op := fun _ : Unit => SetOp K)
          (Resp := fun _ : Unit => Bool) (x := ()) true hR_resp hwf' hseqS heqS hprecS hHp hRp_nil
      let c_ins : SetCall P K := ⟨p, (), .insert k, true⟩
      have hS'_eq : (S_calls ++ [c_ins]).flatMap OpCall.toEvents =
          S_calls.flatMap OpCall.toEvents ++ [.inv p () (.insert k), .resp p () true] := by
        simp [c_ins, OpCall.toEvents]
      rw [← hS'_eq] at heqS' hprecS'
      have hkey_all : ∀ a, (heap' a).keyOrNone = (s.heap a).keyOrNone := fun a => by
        by_cases hap : a = prev
        · subst a; simp [heap', Function.update_self]
        · simp [heap', Function.update_of_ne hap]
      refine ⟨⟨pref ++ [prev, newNode] ++ suf, rc', R ++ [.resp p () true],
        S_calls ++ [c_ins], inv', hval', hexec', hR₁_resp, ?_, heqS', hprecS'⟩⟩
      intro q
      by_cases hqp : q = p
      · subst q
        rw [scotThreadLin_of_returning (Function.update_self p _ s.threads)]
        exact ⟨by simp [History.procSubhistory_append, hRp_nil], cs_p, .insert k, hHp⟩
      · exact scotThreadLin_frame_snoc (s₁ := s) c_ins
          (by simp [Function.update_of_ne hqp]) rfl
          (by simp [History.procSubhistory_append, Ne.symm hqp])
          (fun a _ => hkey_all a) inv (hpm q)
    · exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
        ((scotThreadLin_of_findStart (Function.update_self p _ s.threads)).mpr
          ⟨hRp_nil, cs_p, by simpa using hHp⟩)
  | deleteMark k prev curr nextPtr =>
    rw [scotThreadLin_of_deleteMark htp] at hpm_p
    rw [threadInv_of_deleteMark htp] at htp_inv
    obtain ⟨_, hprot1, hkey_c, _, _⟩ := htp_inv
    obtain ⟨hRp_nil, cs_p, hHp⟩ := hpm_p
    rw [scotStep_of_deleteMark htp] at hinv' ⊢
    split_ifs at hinv' ⊢ with hcas
    · -- LINEARIZATION POINT 2: `deleteMark` succeeds.
      obtain ⟨sp', rc', inv'⟩ := hinv'
      have hunm_c : (s.heap curr).nextOrNull.marked = false := by rw [hcas]; rfl
      obtain ⟨hcurr_sp, nd_c, hlive_c, hnm_c⟩ := inv.unmarked_mem_spine hprot1.2.1 hprot1.2.2 hunm_c
      have hnd_key : nd_c.key = some k := by
        rwa [HeapSlot.keyOrNone_of_live hlive_c] at hkey_c
      have hnext_c : nd_c.next = MarkedPtr.unmarked nextPtr.addr := by
        rwa [HeapSlot.nextOrNull_of_live hlive_c] at hcas
      let heap' := Function.update s.heap curr
        ((s.heap curr).setNext (MarkedPtr.mkMarked nextPtr.addr))
      have hvs' : ValidSpine heap' (some headAddr) spine := by
        have hstep_sp : ∀ {ptr sp}, ValidSpine s.heap ptr sp → ValidSpine heap' ptr sp := by
          intro ptr sp hvs
          induction sp generalizing ptr with
          | nil => cases ptr with | none => trivial | some _ => exact False.elim hvs
          | cons a rest ih =>
            cases ptr with
            | none => exact False.elim hvs
            | some x =>
              obtain ⟨rfl, nd, hl, hr⟩ := hvs
              by_cases hxc : x = curr
              · subst x
                have := SlotStatus.live.inj (hl.symm.trans hlive_c); subst this
                refine ⟨rfl, { nd with next := MarkedPtr.mkMarked nextPtr.addr },
                  by
                    dsimp only [heap']
                    rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_c],
                  ?_⟩
                rw [hnext_c] at hr; exact ih hr
              · exact ⟨rfl, nd, by simp [heap', Function.update_of_ne hxc, hl], ih hr⟩
        exact hstep_sp inv.valid_spine
      have hsp_eq' : sp' = spine := inv'.valid_spine.unique hvs'
      subst hsp_eq'
      obtain ⟨hmem_k, hsk_new⟩ := spineKeys_mark_node (nextAddr := nextPtr.addr)
        inv.sorted_spine hcurr_sp hlive_c hnd_key hnm_c
      have hstep_set : setStep (execCalls (∅ : Finset K) S_calls) (.delete k) =
          (spineKeys heap' sp', true) := by
        rw [hexec, hsk_new]; simp [hmem_k]
      obtain ⟨hval', hexec'⟩ := callsValid_snoc p (.delete k) true hval hstep_set
      have hseqS := History.isSequential_flatMap_toEvents S_calls
      obtain ⟨hR₁_resp, _, _, heqS', hprecS'⟩ :=
        History.linearize_pending_in_extension (Op := fun _ : Unit => SetOp K)
          (Resp := fun _ : Unit => Bool) (x := ()) true hR_resp hwf' hseqS heqS hprecS hHp hRp_nil
      let c_del : SetCall P K := ⟨p, (), .delete k, true⟩
      have hS'_eq : (S_calls ++ [c_del]).flatMap OpCall.toEvents =
          S_calls.flatMap OpCall.toEvents ++ [.inv p () (.delete k), .resp p () true] := by
        simp [c_del, OpCall.toEvents]
      rw [← hS'_eq] at heqS' hprecS'
      have hkey_all : ∀ a, (heap' a).keyOrNone = (s.heap a).keyOrNone := fun a => by
        by_cases hac : a = curr
        · subst a; simp [heap', Function.update_self]
        · simp [heap', Function.update_of_ne hac]
      refine ⟨⟨sp', rc', R ++ [.resp p () true], S_calls ++ [c_del],
        inv', hval', hexec', hR₁_resp, ?_, heqS', hprecS'⟩⟩
      intro q
      by_cases hqp : q = p
      · subst q
        rw [scotThreadLin_of_deleteUnlink (Function.update_self p _ s.threads)]
        exact ⟨by simp [History.procSubhistory_append, hRp_nil], cs_p, .delete k, hHp⟩
      · exact scotThreadLin_frame_snoc (s₁ := s) c_del
          (by simp [Function.update_of_ne hqp]) rfl
          (by simp [History.procSubhistory_append, Ne.symm hqp])
          (fun a _ => hkey_all a) inv (hpm q)
    · exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
        ((scotThreadLin_of_findStart (Function.update_self p _ s.threads)).mpr
          ⟨hRp_nil, cs_p, by simpa using hHp⟩)
  | deleteUnlink prev curr nextAddr =>
    rw [scotThreadLin_of_deleteUnlink htp] at hpm_p
    rw [threadInv_of_deleteUnlink htp] at htp_inv
    obtain ⟨hprot2, _, hcurr_mk, _⟩ := htp_inv
    rw [scotStep_of_deleteUnlink htp] at hinv' ⊢
    split_ifs at hinv' ⊢ with hcas
    · obtain ⟨sp', rc', inv'⟩ := hinv'
      have hunm_p : (s.heap prev).nextOrNull.marked = false := by rw [hcas]; rfl
      obtain ⟨hprev_sp, nd_p, hlive_p, _⟩ := inv.unmarked_mem_spine hprot2.2.1 hprot2.2.2 hunm_p
      have hnext_p : nd_p.next = MarkedPtr.unmarked (some curr) := by
        rwa [HeapSlot.nextOrNull_of_live hlive_p] at hcas
      obtain ⟨pref, tail, nd_p', hsp_eq, hlive_p', htail_sp⟩ := inv.valid_spine.split_at hprev_sp
      have heq_ndp := SlotStatus.live.inj (hlive_p'.symm.trans hlive_p)
      subst heq_ndp
      rw [hnext_p] at htail_sp
      cases tail with
      | nil => exact False.elim htail_sp
      | cons c' suf =>
        obtain ⟨rfl, nd_c, hlive_c, hsuf_sp⟩ := htail_sp
        have hnc_mk : nd_c.next = MarkedPtr.mkMarked nextAddr := by
          rwa [HeapSlot.nextOrNull_of_live hlive_c] at hcurr_mk
        have hsp_full : spine = pref ++ [prev] ++ [curr] ++ suf := by
          rw [hsp_eq]; simp [List.append_assoc]
        have hnodup_full : (pref ++ [prev] ++ [curr] ++ suf).Nodup :=
          hsp_full ▸ inv.sorted_spine.nodup
        have hprev_notin_pref : prev ∉ pref := fun h =>
          (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnodup_full).1).1).2.2
            prev h prev List.mem_cons_self rfl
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
          Function.update s.heap prev ((s.heap prev).setNext (MarkedPtr.unmarked nextAddr))
        let heap2 := Function.update heap1 curr (heap1 curr).retire
        have hvs1 : ValidSpine heap1 (some headAddr) (pref ++ [prev] ++ suf) :=
          ValidSpine.excise_after (hsp_full ▸ inv.valid_spine) hlive_p
            (by rw [hnc_mk] at hsuf_sp; exact hsuf_sp)
            hprev_notin_pref hprev_notin_suf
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
        have hsp_eq' : sp' = pref ++ [prev] ++ suf := inv'.valid_spine.unique hvs2
        subst hsp_eq'
        have hsk_eq : spineKeys heap2 (pref ++ [prev] ++ suf) = spineKeys s.heap spine := by
          rw [hsp_full, ← spineKeys_excise_marked
            (pref := pref ++ [prev]) (seg := [curr]) (suf := suf)
            (fun a ha => by
              cases List.mem_singleton.mp ha
              exact ⟨nd_c, hlive_c, by rw [hnc_mk]; rfl⟩)]
          ext x
          simp only [mem_spineKeys_iff, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨a, (ha | hap) | ha, nd, hl, hnm, hk⟩
            · have hap : a ≠ prev := fun h => hprev_notin_pref (h ▸ ha)
              have hac : a ≠ curr := fun h => hcurr_notin_pref (h ▸ ha)
              simp only [heap2, heap1, Function.update_of_ne hac, Function.update_of_ne hap] at hl
              exact ⟨a, Or.inl (Or.inl ha), nd, hl, hnm, hk⟩
            · subst hap
              dsimp only [heap2, heap1] at hl
              rw [Function.update_of_ne hcurr_ne_prev.symm, Function.update_self,
                HeapSlot.setNext_status_of_live hlive_p] at hl
              have := SlotStatus.live.inj hl; subst this
              exact ⟨a, Or.inl (Or.inr rfl), nd_p', hlive_p, by rw [hnext_p]; rfl, hk⟩
            · have hap : a ≠ prev := fun h => hprev_notin_suf (h ▸ ha)
              have hac : a ≠ curr := fun h => hcurr_notin_suf (h ▸ ha)
              simp only [heap2, heap1, Function.update_of_ne hac, Function.update_of_ne hap] at hl
              exact ⟨a, Or.inr ha, nd, hl, hnm, hk⟩
          · rintro ⟨a, (ha | hap) | ha, nd, hl, hnm, hk⟩
            · have hap : a ≠ prev := fun h => hprev_notin_pref (h ▸ ha)
              have hac : a ≠ curr := fun h => hcurr_notin_pref (h ▸ ha)
              exact ⟨a, Or.inl (Or.inl ha), nd,
                by simp [heap2, heap1, Function.update_of_ne hac, Function.update_of_ne hap, hl],
                hnm, hk⟩
            · subst hap
              have := SlotStatus.live.inj (hl.symm.trans hlive_p); subst this
              exact ⟨a, Or.inl (Or.inr rfl),
                { nd with next := MarkedPtr.unmarked nextAddr },
                by
                  dsimp only [heap2, heap1]
                  rw [Function.update_of_ne hcurr_ne_prev.symm, Function.update_self,
                    HeapSlot.setNext_status_of_live hlive_p],
                rfl, hk⟩
            · have hap : a ≠ prev := fun h => hprev_notin_suf (h ▸ ha)
              have hac : a ≠ curr := fun h => hcurr_notin_suf (h ▸ ha)
              exact ⟨a, Or.inr ha, nd,
                by simp [heap2, heap1, Function.update_of_ne hac, Function.update_of_ne hap, hl],
                hnm, hk⟩
        have hkey_all : ∀ a, (heap2 a).keyOrNone = (s.heap a).keyOrNone := fun a => by
          by_cases hac : a = curr
          · subst a; simp [heap2, heap1, Function.update_self, Function.update_of_ne hcurr_ne_prev]
          · by_cases hap : a = prev
            · subst a; simp [heap2, heap1, Function.update_of_ne hac, Function.update_self]
            · simp [heap2, heap1, Function.update_of_ne hac, Function.update_of_ne hap]
        refine ⟨⟨pref ++ [prev] ++ suf, rc', R, S_calls, inv', hval,
          hexec.trans hsk_eq.symm, hR_resp, ?_, heqS, hprecS⟩⟩
        intro q
        by_cases hqp : q = p
        · subst q
          rw [scotThreadLin_of_returning (Function.update_self p _ s.threads)]
          exact hpm_p
        · exact scotThreadLin_frame_id (s₁ := s) (by simp [Function.update_of_ne hqp]) rfl rfl
            (fun _ _ _ h => h) (fun a _ => hkey_all a) inv (hpm q)
    · exact same_rs hinv' rfl rfl (fun q hqp => Function.update_of_ne hqp _ _)
        ((scotThreadLin_of_returning (Function.update_self p _ s.threads)).mpr hpm_p)
  | returning res =>
    rw [scotThreadLin_of_returning htp] at hpm_p
    obtain ⟨hRp_eq, cs_p, op_p, hHp⟩ := hpm_p
    rw [scotStep_of_returning htp] at hinv' ⊢
    obtain ⟨sp', rc', inv'⟩ := hinv'
    have hsp_eq : sp' = spine := inv'.valid_spine.unique inv.valid_spine
    subst hsp_eq
    obtain ⟨hR'_resp, _, _, heq_fl, hprec_fl⟩ :=
      History.flush_resp_from_extension hR_resp hwf' heqS hprecS hRp_eq
    refine ⟨⟨sp', rc', R.filter fun e => decide (e.proc ≠ p), S_calls, inv', hval, hexec,
      hR'_resp, ?_, heq_fl, hprec_fl⟩⟩
    intro q
    by_cases hqp : q = p
    · subst q
      rw [scotThreadLin_of_idle (Function.update_self p _ s.threads)]
      refine ⟨by simp +contextual [History.procSubhistory, List.filter_filter],
        cs_p ++ [⟨p, (), op_p, res⟩], ?_⟩
      simp only [History.procSubhistory_append, hHp, History.procSubhistory_cons,
        Event.proc_resp, ↓reduceIte, History.procSubhistory_nil, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, OpCall.toEvents,
        List.append_assoc, List.cons_append, List.nil_append]
    · refine scotThreadLin_frame_id (by simp [Function.update_of_ne hqp])
        (by simp [History.procSubhistory_append, Ne.symm hqp])
        (by
          simp only [History.procSubhistory, List.filter_filter]
          exact List.filter_congr fun e _ => by by_cases h : e.proc = q <;> simp [h, hqp])
        (fun idx j ⟨cs, op', hHq, hidx⟩ hbi => hidx ▸ callsBeforeInv_append_event_ne
          hHq (hidx ▸ hbi))
        (fun _ _ => rfl) inv (hpm q)

private theorem scotLinInv_reachable {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} (hreach : (scotLTS P K).CanReach (scotInit P K) s) :
    ScotLinInv s := by
  obtain ⟨μs, hmtr⟩ := hreach
  refine LTS.mtrInv_of_trInv (fun s₁ lbl s₂ htr hinv => ?_) (scotInit P K) μs s hmtr
    (scotLinInv_init P K)
  cases lbl with
  | invoke p op => exact scotLinInv_invoke hinv htr
  | alloc p addr => exact scotLinInv_alloc hinv htr
  | step p =>
    obtain ⟨hact, hno, rfl⟩ := htr
    exact scotLinInv_step hinv hact hno
  | reclaim addr => exact scotLinInv_reclaim hinv htr

end LinearizabilityProof

/-! ### Main Linearizability and Sequential Consistency Theorems -/

/-- **Linearizability of SCOT Harris' Linked List** (`arXiv:2504.06254`, §4.1–4.2, Fig. 2
`alg:harris` + Fig. 4 `alg:scotlist`, `main.tex:210-299, 324-410`):
For every reachable configuration `s` of `scotLTS P K` (under full adversarial SMR reclamation and
ABA address recycling), the recorded concurrent history `s.history` is linearizable with respect to
the sequential ordered-set specification `setSeqSpec P K`. -/
theorem scotHarris_isLinearizable {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} (hreach : (scotLTS P K).CanReach (scotInit P K) s) :
    IsLinearizable (fun _ : Unit => setSeqSpec P K) s.history := by
  obtain ⟨_, _, R, S_calls, _, hval, _, hR_resp, hpm, heqS, hprecS⟩ :=
    (scotLinInv_reachable hreach).exists_witness
  refine ⟨s.history ++ R, ⟨R, hR_resp, rfl, wellFormed_of_scotThreadLin hpm⟩,
    S_calls.flatMap OpCall.toEvents, History.isSequential_flatMap_toEvents S_calls, ?_,
    heqS, hprecS⟩
  rintro ⟨⟩
  rw [History.objSubhistory_eq_self_of_forall_obj fun _ _ => rfl]
  simpa only [mem_setSeqSpec_allowed, SeqSpec.mem_ofMachine_allowed] using
    callsValid_mem_allowed hval

/-- **Sequential Consistency of SCOT Harris' Linked List**: every reachable concurrent history of
`scotLTS P K` is sequentially consistent with respect to `setSeqSpec P K` (immediate corollary of
`scotHarris_isLinearizable` via `IsLinearizable.isSequentiallyConsistent`). -/
theorem scotHarris_isSequentiallyConsistent {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} (hreach : (scotLTS P K).CanReach (scotInit P K) s) :
    IsSequentiallyConsistent (fun _ : Unit => setSeqSpec P K) s.history :=
  (scotHarris_isLinearizable hreach).isSequentiallyConsistent

end Papers.arxiv_2504_06254
