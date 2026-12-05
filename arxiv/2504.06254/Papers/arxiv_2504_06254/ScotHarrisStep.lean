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

public import Papers.arxiv_2504_06254.ScotHarrisInv
import Mathlib.Data.List.Nodup

/-!
# SCOT for Harris' Linked List: Base Transition Preservation

Proves preservation of `ScotInv` across initialization (`scotInit`), operation invocation
(`.invoke`), adversarial address-recycling allocation (`.alloc`), adversarial SMR reclamation
(`.reclaim`), same-heap control updates (`scotInv_same_heap`), and post-loop dispatch
(`scotInv_finishDoFind`) for SCOT Harris' linked list (`arXiv:2504.06254`, §4.1–4.2).

## Main results

* `Papers.arxiv_2504_06254.scotInv_init`, `Papers.arxiv_2504_06254.scotInv_invoke`,
  `Papers.arxiv_2504_06254.scotInv_alloc`, `Papers.arxiv_2504_06254.scotInv_reclaim`:
  preservation of `ScotInv` under initialization, invocation, ABA-recycling allocation, and
  asynchronous SMR reclamation.
* `Papers.arxiv_2504_06254.scotInv_same_heap`,
  `Papers.arxiv_2504_06254.scotInv_finishDoFind`: shared transition preservation engines reused
  across all branches of `scotStep`.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Reusable Preservation Helpers for `ScotInvData` -/

/-- Updating only `threads p` and `hp p` while preserving `OwnsInsert (threads p)` and
leaving `heap`, `spine`, and `retChains` fixed preserves `ScotInvData`. -/
theorem scotInv_same_heap {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    (inv : ScotInvData s spine retChains) {p : P}
    {ph : ScotPhase K} {hp' : HpTable P 4}
    {hist' : History P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)}
    (hhp_other : ∀ q, q ≠ p → hp' q = s.hp q)
    (hown_iff : ∀ a k, OwnsInsert ph a k ↔ OwnsInsert (s.threads p) a k)
    (hself : ThreadInv
      { s with
        hp := hp'
        threads := Function.update s.threads p ph
        history := hist' } spine retChains p) :
    ScotInvData
      { s with
        hp := hp'
        threads := Function.update s.threads p ph
        history := hist' } spine retChains := by
  have hown_all : ∀ q a k,
      OwnsInsert (Function.update s.threads p ph q) a k ↔ OwnsInsert (s.threads q) a k := by
    intro q a k
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self]; exact hown_iff a k
    · simp only [Function.update_of_ne hqp]
  refine
    { head_live := inv.head_live
      valid_spine := inv.valid_spine
      sorted_spine := inv.sorted_spine
      spine_keys_some := inv.spine_keys_some
      retired_marked := inv.retired_marked
      live_partition := fun a nd hlive => by
        rcases inv.live_partition a nd hlive with h1 | ⟨q, k, h2⟩ | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨q, k, (hown_all q a k).mpr h2⟩)
        · exact Or.inr (Or.inr h3)
      insert_live := fun q a k h => inv.insert_live q a k ((hown_all q a k).mp h)
      insert_not_spine := fun q a k h => inv.insert_not_spine q a k ((hown_all q a k).mp h)
      insert_not_ret := fun q r a k h => inv.insert_not_ret q r a k ((hown_all q a k).mp h)
      insert_uniq := fun q₁ q₂ a k₁ k₂ h₁ h₂ =>
        inv.insert_uniq q₁ q₂ a k₁ k₂ ((hown_all q₁ a k₁).mp h₁) ((hown_all q₂ a k₂).mp h₂)
      ret_not_spine := inv.ret_not_spine
      ret_disj := inv.ret_disj
      thread_inv := fun q => by
        by_cases hqp : q = p
        · subst hqp; exact hself
        · exact threadInv_frame_other (inv.thread_inv q)
            (Function.update_of_ne hqp _ _) (hhp_other q hqp) rfl
            (fun a ha => (notInsertOwned_update_same hown_iff a).mpr ha)
            (fun a hlr _ => ⟨hlr, rfl, fun _ => rfl⟩)
            (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ hmp => hmp) }

/-- All `Do_Find` phases for the same `op : OpKind K` own the exact same unlinked `Insert` node. -/
theorem ownsInsert_opKind_eq {K : Type u} (op : OpKind K) (a : ℕ) (k : K) :
    (OwnsInsert (.findStart op) a k ↔ OwnsInsert (.findAtHead op) a k) ∧
    (∀ ptr, OwnsInsert (.findStart op) a k ↔ OwnsInsert (.findAtHeadVal op ptr) a k) ∧
    (∀ prev prevNext curr,
      OwnsInsert (.findStart op) a k ↔ OwnsInsert (.findProtectRead op prev prevNext curr) a k) ∧
    (∀ prev prevNext curr ptr,
      OwnsInsert (.findStart op) a k ↔ OwnsInsert (.findProtectVal op prev prevNext curr ptr) a k) ∧
    (∀ prev prevNext curr ptr,
      OwnsInsert (.findStart op) a k ↔ OwnsInsert (.findScotCheck op prev prevNext curr ptr) a k) ∧
    (∀ prev prevNext curr nextPtr,
      OwnsInsert (.findStart op) a k ↔
        OwnsInsert (.findAfterLoop op prev prevNext curr nextPtr) a k) ∧
    (∀ prev curr nextPtr walk,
      OwnsInsert (.findStart op) a k ↔
        OwnsInsert (.findRetireLoop op prev curr nextPtr walk) a k) :=
  ⟨(ownsInsert_findAtHead op a k).symm,
   fun ptr => (ownsInsert_findAtHeadVal op ptr a k).symm,
   fun prev pn curr => (ownsInsert_findProtectRead op prev pn curr a k).symm,
   fun prev pn curr ptr => (ownsInsert_findProtectVal op prev pn curr ptr a k).symm,
   fun prev pn curr ptr => (ownsInsert_findScotCheck op prev pn curr ptr a k).symm,
   fun prev pn curr np => (ownsInsert_findAfterLoop op prev pn curr np a k).symm,
   fun prev curr np walk => (ownsInsert_findRetireLoop op prev curr np walk a k).symm⟩

/-- Updating `p`'s HP slot leaves any other thread `q ≠ p`'s HP table unchanged. -/
theorem setHp_other {P : Type u} [DecidableEq P] (hp : HpTable P 4) {p q : P}
    (hqp : q ≠ p) (idx : ScotHpIdx) (val : Option ℕ) :
    setHp hp p idx val q = hp q :=
  Function.update_of_ne hqp _ _

/-- Clearing `p`'s HPs leaves any other thread `q ≠ p`'s HP table unchanged. -/
theorem clearHp_other {P : Type u} [DecidableEq P] (hp : HpTable P 4) {p q : P}
    (hqp : q ≠ p) :
    clearHp hp p q = hp q :=
  Function.update_of_ne hqp _ _

/-- Duplicating `p`'s HP slot leaves any other thread `q ≠ p`'s HP table unchanged. -/
theorem dupHp_other {P : Type u} [DecidableEq P] (hp : HpTable P 4) {p q : P}
    (hqp : q ≠ p) (src dst : ScotHpIdx) :
    dupHp hp p src dst q = hp q :=
  Function.update_of_ne hqp _ _

/-- `finishDoFind` preserves `ScotInvData` whenever `retChains p = []` and the post-loop
`prev`/`curr` invariants hold. -/
theorem scotInv_finishDoFind {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    (inv : ScotInvData s spine retChains) {p : P} {op : OpKind K}
    {prev : ℕ} {curr : Option ℕ} {nextPtr : MarkedPtr}
    (hown_p : ∀ a k, OwnsInsert (s.threads p) a k ↔ OwnsInsert (.findStart op) a k)
    (hret_p : retChains p = [])
    (hp2 : ProtectedNode s p hp2 prev)
    (hlt_prev : keyLt (s.heap prev).keyOrNone (some op.key))
    (hcurr : ∀ c, curr = some c →
      ProtectedNode s p hp1 c ∧
      ¬ keyLt (s.heap c).keyOrNone (some op.key) ∧
      nextPtr.marked = false) :
    ScotInvData (finishDoFind s p op prev curr nextPtr) spine retChains := by
  let found : Bool := match curr with
    | some c => decide ((s.heap c).keyOrNone = some op.key)
    | none => false
  cases op with
  | search k =>
    have hown_no : ∀ a key, ¬ OwnsInsert (s.threads p) a key := fun a key h =>
      (hown_p a key).mp h
    rw [finishDoFind_search]
    refine scotInv_same_heap inv (fun q hqp => clearHp_other s.hp hqp)
      (fun a key => ⟨False.elim, fun h => False.elim (hown_no a key h)⟩) ?_
    rw [threadInv_of_returning (Function.update_self p _ s.threads)]
    exact ⟨fun i => clearHp_self s.hp p i, hret_p⟩
  | delete k =>
    have hown_no : ∀ a key, ¬ OwnsInsert (s.threads p) a key := fun a key h =>
      (hown_p a key).mp h
    cases curr with
    | none =>
      rw [finishDoFind_delete_none]
      refine scotInv_same_heap inv (fun q hqp => clearHp_other s.hp hqp)
        (fun a key => ⟨False.elim, fun h => False.elim (hown_no a key h)⟩) ?_
      rw [threadInv_of_returning (Function.update_self p _ s.threads)]
      exact ⟨fun i => clearHp_self s.hp p i, hret_p⟩
    | some c =>
      rw [finishDoFind_delete_some]
      obtain ⟨hp1_c, _, hnm⟩ := hcurr c rfl
      by_cases hf : (s.heap c).keyOrNone = some k
      · simp only [hf, decide_true, ↓reduceIte]
        have hown_iff : ∀ a key, OwnsInsert (.deleteMark k prev c nextPtr) a key ↔
            OwnsInsert (s.threads p) a key :=
          fun a key => ⟨False.elim, fun h => False.elim (hown_no a key h)⟩
        refine scotInv_same_heap inv (fun _ _ => rfl) hown_iff ?_
        rw [threadInv_of_deleteMark (Function.update_self p _ s.threads)]
        refine ⟨⟨hp2.1, hp2.2.1, (notInsertOwned_update_same hown_iff prev).mpr hp2.2.2⟩,
          ⟨hp1_c.1, hp1_c.2.1, (notInsertOwned_update_same hown_iff c).mpr hp1_c.2.2⟩,
          hf, hnm, hret_p⟩
      · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine scotInv_same_heap inv (fun q hqp => clearHp_other s.hp hqp)
          (fun a key => ⟨False.elim, fun h => False.elim (hown_no a key h)⟩) ?_
        rw [threadInv_of_returning (Function.update_self p _ s.threads)]
        exact ⟨fun i => clearHp_self s.hp p i, hret_p⟩
  | insert k newNode =>
    have hown_self : OwnsInsert (s.threads p) newNode k :=
      (hown_p newNode k).mpr ⟨rfl, rfl⟩
    obtain ⟨ptr_n, hlive_n⟩ := inv.insert_live p newNode k hown_self
    have hnot_sp_n : newNode ∉ spine := inv.insert_not_spine p newNode k hown_self
    have hnot_hd : newNode ≠ headAddr := by
      intro h
      subst h
      cases spine with
      | nil => exact False.elim inv.valid_spine
      | cons a rest =>
        obtain ⟨rfl, _⟩ := inv.valid_spine
        exact hnot_sp_n List.mem_cons_self
    have hnot_ret_n : ∀ q, newNode ∉ retChains q := fun q =>
      inv.insert_not_ret p q newNode k hown_self
    rw [finishDoFind_insert]
    split_ifs with hf
    · have hne_of_notIns : ∀ a, NotInsertOwned s.threads a → a ≠ newNode := fun a ha h =>
        ha p k (h ▸ hown_self)
      have hne_of_other_ins : ∀ q a key, q ≠ p → OwnsInsert (s.threads q) a key → a ≠ newNode :=
        fun q a key hqp hq h => hqp (inv.insert_uniq q p newNode key k (h ▸ hq) hown_self)
      have hni : ∀ a, NotInsertOwned s.threads a →
          NotInsertOwned (Function.update s.threads p (.returning false)) a :=
        fun a ha => notInsertOwned_update_drop (ph := .returning false) (fun _ _ h => h) ha
      refine
        { head_live := by
            obtain ⟨nxt, hhd⟩ := inv.head_live
            exact ⟨nxt, by simp [Function.update_of_ne hnot_hd.symm, hhd]⟩
          valid_spine := inv.valid_spine.congr_heap fun a ha => by
            have hne : a ≠ newNode := fun h => hnot_sp_n (h ▸ ha)
            simp [Function.update_of_ne hne]
          sorted_spine := inv.sorted_spine.congr_keys fun a ha => by
            have hne : a ≠ newNode := fun h => hnot_sp_n (h ▸ ha)
            simp [Function.update_of_ne hne]
          spine_keys_some := fun a ha hne_hd => by
            have hne : a ≠ newNode := fun h => hnot_sp_n (h ▸ ha)
            simpa [Function.update_of_ne hne] using inv.spine_keys_some a ha hne_hd
          retired_marked := fun a nd hret => by
            by_cases han : a = newNode
            · subst han
              simp at hret
            · simp only [Function.update_of_ne han] at hret
              exact inv.retired_marked a nd hret
          live_partition := fun a nd hlive => by
            by_cases han : a = newNode
            · subst han
              simp at hlive
            · simp only [Function.update_of_ne han] at hlive
              rcases inv.live_partition a nd hlive with h1 | ⟨q, key, h2⟩ | h3
              · exact Or.inl h1
              · have hqp : q ≠ p := by
                  rintro rfl
                  exact han ((hown_p a key).mp h2).1
                exact Or.inr (Or.inl ⟨q, key, by simp [Function.update_of_ne hqp, h2]⟩)
              · exact Or.inr (Or.inr h3)
          insert_live := fun q a key hq => by
            obtain ⟨hqp, hq'⟩ := ownsInsert_update_mp (ph := .returning false) (fun _ _ h => h) hq
            have han := hne_of_other_ins q a key hqp hq'
            simpa [Function.update_of_ne han] using inv.insert_live q a key hq'
          insert_not_spine := fun q a key hq => by
            obtain ⟨_, hq'⟩ := ownsInsert_update_mp (ph := .returning false) (fun _ _ h => h) hq
            exact inv.insert_not_spine q a key hq'
          insert_not_ret := fun q r a key hq => by
            obtain ⟨_, hq'⟩ := ownsInsert_update_mp (ph := .returning false) (fun _ _ h => h) hq
            exact inv.insert_not_ret q r a key hq'
          insert_uniq := fun q₁ q₂ a k₁ k₂ h₁ h₂ => by
            obtain ⟨_, h₁'⟩ := ownsInsert_update_mp (ph := .returning false) (fun _ _ h => h) h₁
            obtain ⟨_, h₂'⟩ := ownsInsert_update_mp (ph := .returning false) (fun _ _ h => h) h₂
            exact inv.insert_uniq q₁ q₂ a k₁ k₂ h₁' h₂'
          ret_not_spine := inv.ret_not_spine
          ret_disj := inv.ret_disj
          thread_inv := fun q => by
            by_cases hqp : q = p
            · subst hqp
              rw [threadInv_of_returning (Function.update_self q _ s.threads)]
              exact ⟨fun i => clearHp_self s.hp q i, hret_p⟩
            · exact threadInv_frame_other (inv.thread_inv q)
                (Function.update_of_ne hqp _ _) (clearHp_other s.hp hqp) rfl hni
                (fun a hlr hnot => by
                  have han := hne_of_notIns a hnot
                  dsimp only
                  rw [Function.update_of_ne han]
                  exact ⟨hlr, rfl, fun _ => rfl⟩)
                (fun key a hq => by
                  have han := hne_of_other_ins q a key hqp hq
                  simp [Function.update_of_ne han])
                (fun a ha => by
                  have han : a ≠ newNode := fun h => hnot_ret_n q (h ▸ ha)
                  simp [Function.update_of_ne han])
                (fun pn tgt _ _ hmp hmem =>
                  (hmp hmem).congr_of_spine inv.valid_spine hmem fun x hx nd hnd _ => by
                    have hxn : x ≠ newNode := fun h => hnot_sp_n (h ▸ hx)
                    simp [Function.update_of_ne hxn, hnd]) }
    · have hown_iff : ∀ a key, OwnsInsert (.insertCAS k newNode prev curr) a key ↔
          OwnsInsert (s.threads p) a key := fun a key =>
        ((ownsInsert_insertCAS k newNode prev curr a key).trans
          (ownsInsert_findStart_insert k newNode a key).symm).trans (hown_p a key).symm
      have hne_of_notIns : ∀ a, NotInsertOwned s.threads a → a ≠ newNode := fun a ha h =>
        ha p k (h ▸ hown_self)
      have hne_of_other_ins : ∀ q a key, q ≠ p → OwnsInsert (s.threads q) a key → a ≠ newNode :=
        fun q a key hqp hq h => hqp (inv.insert_uniq q p newNode key k (h ▸ hq) hown_self)
      have hown_all : ∀ q a key,
          OwnsInsert (Function.update s.threads p (.insertCAS k newNode prev curr) q) a key ↔
            OwnsInsert (s.threads q) a key := by
        intro q a key
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]; exact hown_iff a key
        · simp only [Function.update_of_ne hqp]
      have hlive_n' : (Function.update s.heap newNode
          ((s.heap newNode).setNext (MarkedPtr.unmarked curr)) newNode).status =
          .live ⟨some k, MarkedPtr.unmarked curr⟩ := by
        rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_n]
      refine
        { head_live := by
            obtain ⟨nxt, hhd⟩ := inv.head_live
            exact ⟨nxt, by simp [Function.update_of_ne hnot_hd.symm, hhd]⟩
          valid_spine := inv.valid_spine.congr_heap fun a ha => by
            have hne : a ≠ newNode := fun h => hnot_sp_n (h ▸ ha)
            simp [Function.update_of_ne hne]
          sorted_spine := inv.sorted_spine.congr_keys fun a ha => by
            have hne : a ≠ newNode := fun h => hnot_sp_n (h ▸ ha)
            simp [Function.update_of_ne hne]
          spine_keys_some := fun a ha hne_hd => by
            have hne : a ≠ newNode := fun h => hnot_sp_n (h ▸ ha)
            simpa [Function.update_of_ne hne] using inv.spine_keys_some a ha hne_hd
          retired_marked := fun a nd hret => by
            by_cases han : a = newNode
            · subst han; rw [hlive_n'] at hret; cases hret
            · simp only [Function.update_of_ne han] at hret
              exact inv.retired_marked a nd hret
          live_partition := fun a nd hlive => by
            by_cases han : a = newNode
            · subst han
              exact Or.inr (Or.inl ⟨p, k, by
                simp only [Function.update_self, ownsInsert_insertCAS, and_self]⟩)
            · simp only [Function.update_of_ne han] at hlive
              rcases inv.live_partition a nd hlive with h1 | ⟨q, key, h2⟩ | h3
              · exact Or.inl h1
              · exact Or.inr (Or.inl ⟨q, key, (hown_all q a key).mpr h2⟩)
              · exact Or.inr (Or.inr h3)
          insert_live := fun q a key hq => by
            have hq' := (hown_all q a key).mp hq
            by_cases hqp : q = p
            · subst hqp
              obtain ⟨rfl, rfl⟩ := (hown_p a key).mp hq'
              exact ⟨MarkedPtr.unmarked curr, hlive_n'⟩
            · have han := hne_of_other_ins q a key hqp hq'
              simpa [Function.update_of_ne han] using inv.insert_live q a key hq'
          insert_not_spine := fun q a key hq =>
            inv.insert_not_spine q a key ((hown_all q a key).mp hq)
          insert_not_ret := fun q r a key hq =>
            inv.insert_not_ret q r a key ((hown_all q a key).mp hq)
          insert_uniq := fun q₁ q₂ a k₁ k₂ h₁ h₂ =>
            inv.insert_uniq q₁ q₂ a k₁ k₂ ((hown_all q₁ a k₁).mp h₁) ((hown_all q₂ a k₂).mp h₂)
          ret_not_spine := inv.ret_not_spine
          ret_disj := inv.ret_disj
          thread_inv := fun q => by
            by_cases hqp : q = p
            · subst hqp
              rw [threadInv_of_insertCAS (Function.update_self q _ s.threads)]
              have hpne : prev ≠ newNode := hne_of_notIns prev hp2.2.2
              refine ⟨⟨hp2.1, by simp [Function.update_of_ne hpne, hp2.2.1],
                (notInsertOwned_update_same hown_iff prev).mpr hp2.2.2⟩,
                by simpa [Function.update_of_ne hpne] using hlt_prev, ?_,
                by simpa only [Function.update_self] using hlive_n', hret_p⟩
              intro c hc
              obtain ⟨hp1_c, hnlt_c, _⟩ := hcurr c hc
              have hcne : c ≠ newNode := hne_of_notIns c hp1_c.2.2
              have hne_ck : (s.heap c).keyOrNone ≠ some k := fun heq =>
                hf (by rw [hc]; simp [heq])
              have hlt_kc : keyLt (some k) (s.heap c).keyOrNone := by
                cases hck : (s.heap c).keyOrNone with
                | none =>
                  rw [hck] at hnlt_c
                  exact False.elim (hnlt_c trivial)
                | some ck =>
                  rw [hck] at hnlt_c hne_ck
                  exact keyLt_of_not_keyLt_of_ne hnlt_c hne_ck
              refine ⟨⟨hp1_c.1, by simp [Function.update_of_ne hcne, hp1_c.2.1],
                (notInsertOwned_update_same hown_iff c).mpr hp1_c.2.2⟩, ?_⟩
              simpa [Function.update_of_ne hcne] using hlt_kc
            · exact threadInv_frame_other (inv.thread_inv q)
                (Function.update_of_ne hqp _ _) rfl rfl
                (fun a ha => (notInsertOwned_update_same hown_iff a).mpr ha)
                (fun a hlr hnot => by
                  have han := hne_of_notIns a hnot
                  dsimp only
                  rw [Function.update_of_ne han]
                  exact ⟨hlr, rfl, fun _ => rfl⟩)
                (fun key a hq => by
                  have han := hne_of_other_ins q a key hqp hq
                  simp [Function.update_of_ne han])
                (fun a ha => by
                  have han : a ≠ newNode := fun h => hnot_ret_n q (h ▸ ha)
                  simp [Function.update_of_ne han])
                (fun pn tgt _ _ hmp hmem =>
                  (hmp hmem).congr_of_spine inv.valid_spine hmem fun x hx nd hnd _ => by
                    have hxn : x ≠ newNode := fun h => hnot_sp_n (h ▸ hx)
                    simp [Function.update_of_ne hxn, hnd]) }

/-! ### Preservation of `ScotInv` Under Every `scotLTS` Transition -/

/-- `ScotInv` holds in the initial configuration `scotInit`. -/
theorem scotInv_init (P K : Type u) [LinearOrder K] :
    ScotInv (scotInit P K) := by
  refine ⟨[headAddr], fun _ => [], ?_⟩
  refine
    { head_live := ⟨none, by rw [scotInit_heap_head, MarkedPtr.null_eq_unmarked]⟩
      valid_spine := ⟨rfl, ⟨none, MarkedPtr.null⟩, by rw [scotInit_heap_head], trivial⟩
      sorted_spine := trivial
      spine_keys_some := fun a ha hne => by
        rw [List.mem_singleton.mp ha] at hne; exact False.elim (hne rfl)
      retired_marked := fun a nd hret => by
        by_cases ha : a = headAddr
        · subst ha; rw [scotInit_heap_head] at hret; cases hret
        · rw [scotInit_heap_ne P K ha] at hret; cases hret
      live_partition := fun a nd hlive => by
        by_cases ha : a = headAddr
        · exact Or.inl (by simp [ha])
        · rw [scotInit_heap_ne P K ha] at hlive; cases hlive
      insert_live := fun _ _ _ h => False.elim h
      insert_not_spine := fun _ _ _ h => False.elim h
      insert_not_ret := fun _ _ _ _ h => False.elim h
      insert_uniq := fun _ _ _ _ _ h => False.elim h
      ret_not_spine := fun _ _ h => by cases h
      ret_disj := fun _ _ _ _ h => by cases h
      thread_inv := fun _ => ⟨fun _ => rfl, rfl⟩ }

/-- `ScotInv` is preserved under `.invoke` transitions. -/
theorem scotInv_invoke {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s s' : ScotState P K} {p : P} {op : SetOp K}
    (hinv : ScotInv s) (htr : (scotLTS P K).Tr s (.invoke p op) s') :
    ScotInv s' := by
  obtain ⟨spine, retChains, inv⟩ := hinv
  obtain ⟨hp_idle, rfl⟩ := htr
  have htp_idle := (threadInv_of_idle hp_idle).mp (inv.thread_inv p)
  have hret_p : retChains p = [] := htp_idle.2
  have hhp_p : ∀ i, s.hp p i = none := htp_idle.1
  have hno_old : ∀ a k, ¬ OwnsInsert (s.threads p) a k := by rw [hp_idle]; intro _ _ h; exact h
  cases op with
  | search k =>
    refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl)
      (fun a key => ⟨False.elim, fun h => False.elim (hno_old a key h)⟩) ?_⟩
    rw [threadInv_of_findStart (Function.update_self p _ s.threads)]; exact hret_p
  | insert k =>
    refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl)
      (fun a key => ⟨False.elim, fun h => False.elim (hno_old a key h)⟩) ?_⟩
    rw [threadInv_of_insertAlloc (Function.update_self p _ s.threads)]; exact ⟨hhp_p, hret_p⟩
  | delete k =>
    refine ⟨spine, retChains, scotInv_same_heap inv (fun _ _ => rfl)
      (fun a key => ⟨False.elim, fun h => False.elim (hno_old a key h)⟩) ?_⟩
    rw [threadInv_of_findStart (Function.update_self p _ s.threads)]; exact hret_p

/-- `ScotInv` is preserved under `.alloc` transitions (including adversarial recycling of `freed`
addresses). -/
theorem scotInv_alloc {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s s' : ScotState P K} {p : P} {addr : ℕ}
    (hinv : ScotInv s) (htr : (scotLTS P K).Tr s (.alloc p addr) s') :
    ScotInv s' := by
  obtain ⟨spine, retChains, inv⟩ := hinv
  obtain ⟨k, htp, hunf, rfl⟩ := htr
  have hnot_lr : ¬ (s.heap addr).IsLiveOrRetired := by
    rintro ⟨nd, h1 | h2⟩ <;> rcases hunf with h | h <;>
      first | (rw [h] at h1; cases h1) | (rw [h] at h2; cases h2)
  have hnot_sp : addr ∉ spine := fun hmem =>
    let ⟨nd, hnd⟩ := inv.valid_spine.live_of_mem hmem
    hnot_lr ⟨nd, Or.inl hnd⟩
  have hnot_hd : addr ≠ headAddr := fun h => by
    subst h
    obtain ⟨nxt, hhd⟩ := inv.head_live
    exact hnot_lr ⟨_, Or.inl hhd⟩
  have hnot_ins : ∀ q key, ¬ OwnsInsert (s.threads q) addr key := fun q key hq =>
    let ⟨_, hnd⟩ := inv.insert_live q addr key hq
    hnot_lr ⟨_, Or.inl hnd⟩
  have hnot_ret : ∀ q, addr ∉ retChains q := fun q hmem => by
    by_cases hfr : ∃ op prev curr nextPtr walk,
        s.threads q = .findRetireLoop op prev curr nextPtr walk
    · obtain ⟨op, prev, curr, nextPtr, walk, hq⟩ := hfr
      have htq := (threadInv_of_findRetireLoop hq).mp (inv.thread_inv q)
      obtain ⟨nd, hnd, _⟩ := RetireChain.mem_live_marked htq.2.2.2.1 hmem
      exact hnot_lr ⟨nd, Or.inl hnd⟩
    · push Not at hfr; rw [inv.retChains_eq_nil_of_ne hfr] at hmem; cases hmem
  have hret_p : retChains p = [] := ((threadInv_of_insertAlloc htp).mp (inv.thread_inv p)).2
  have hno_old : ∀ a key, ¬ OwnsInsert (s.threads p) a key := by
    rw [htp]; intro _ _ h; exact h
  have hni_of_lr : ∀ a, (s.heap a).IsLiveOrRetired → NotInsertOwned s.threads a →
      NotInsertOwned (Function.update s.threads p (.findStart (.insert k addr))) a := by
    intro a hlr hni q key hq
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self, ownsInsert_findStart_insert] at hq
      exact hnot_lr (hq.1 ▸ hlr)
    · simp only [Function.update_of_ne hqp] at hq
      exact hni q key hq
  refine ⟨spine, retChains,
    { head_live := by
        obtain ⟨nxt, hhd⟩ := inv.head_live
        exact ⟨nxt, by simp [Function.update_of_ne hnot_hd.symm, hhd]⟩
      valid_spine := inv.valid_spine.congr_heap fun a ha => by
        have hne : a ≠ addr := fun h => hnot_sp (h ▸ ha)
        simp [Function.update_of_ne hne]
      sorted_spine := inv.sorted_spine.congr_keys fun a ha => by
        have hne : a ≠ addr := fun h => hnot_sp (h ▸ ha)
        simp [Function.update_of_ne hne]
      spine_keys_some := fun a ha hne_hd => by
        have hne : a ≠ addr := fun h => hnot_sp (h ▸ ha)
        simpa [Function.update_of_ne hne] using inv.spine_keys_some a ha hne_hd
      retired_marked := fun a nd hret => by
        by_cases ha : a = addr
        · subst ha; simp at hret
        · simp only [Function.update_of_ne ha] at hret
          exact inv.retired_marked a nd hret
      live_partition := fun a nd hlive => by
        by_cases ha : a = addr
        · subst ha
          exact Or.inr (Or.inl ⟨p, k, by
            simp only [Function.update_self, ownsInsert_findStart_insert, and_self]⟩)
        · simp only [Function.update_of_ne ha] at hlive
          rcases inv.live_partition a nd hlive with h1 | ⟨q, key, h2⟩ | h3
          · exact Or.inl h1
          · have hqp : q ≠ p := fun h => hno_old a key (h ▸ h2)
            exact Or.inr (Or.inl ⟨q, key, by simp [Function.update_of_ne hqp, h2]⟩)
          · exact Or.inr (Or.inr h3)
      insert_live := fun q a key hq => by
        by_cases hqp : q = p
        · subst hqp
          simp only [Function.update_self, ownsInsert_findStart_insert] at hq
          obtain ⟨rfl, rfl⟩ := hq
          exact ⟨MarkedPtr.null, by simp⟩
        · simp only [Function.update_of_ne hqp] at hq
          have ha : a ≠ addr := fun h => hnot_ins q key (h ▸ hq)
          simpa [Function.update_of_ne ha] using inv.insert_live q a key hq
      insert_not_spine := fun q a key hq => by
        by_cases hqp : q = p
        · subst hqp
          simp only [Function.update_self, ownsInsert_findStart_insert] at hq
          exact hq.1 ▸ hnot_sp
        · simp only [Function.update_of_ne hqp] at hq
          exact inv.insert_not_spine q a key hq
      insert_not_ret := fun q r a key hq => by
        by_cases hqp : q = p
        · subst hqp
          simp only [Function.update_self, ownsInsert_findStart_insert] at hq
          exact hq.1 ▸ hnot_ret r
        · simp only [Function.update_of_ne hqp] at hq
          exact inv.insert_not_ret q r a key hq
      insert_uniq := fun q₁ q₂ a k₁ k₂ h₁ h₂ => by
        by_cases hq₁ : q₁ = p <;> by_cases hq₂ : q₂ = p
        · exact hq₁.trans hq₂.symm
        · subst hq₁
          simp only [Function.update_self, ownsInsert_findStart_insert] at h₁
          simp only [Function.update_of_ne hq₂] at h₂
          exact False.elim (hnot_ins q₂ k₂ (h₁.1 ▸ h₂))
        · subst hq₂
          simp only [Function.update_self, ownsInsert_findStart_insert] at h₂
          simp only [Function.update_of_ne hq₁] at h₁
          exact False.elim (hnot_ins q₁ k₁ (h₂.1 ▸ h₁))
        · simp only [Function.update_of_ne hq₁] at h₁
          simp only [Function.update_of_ne hq₂] at h₂
          exact inv.insert_uniq q₁ q₂ a k₁ k₂ h₁ h₂
      ret_not_spine := inv.ret_not_spine
      ret_disj := inv.ret_disj
      thread_inv := fun q => by
        by_cases hqp : q = p
        · subst hqp
          rw [threadInv_of_findStart (Function.update_self q _ s.threads)]; exact hret_p
        · have hne_of_lr : ∀ a, (s.heap a).IsLiveOrRetired → a ≠ addr := fun a hlr h =>
            hnot_lr (h ▸ hlr)
          have hprot : ∀ slot a, ProtectedNode s q slot a →
              ProtectedNode
                { s with
                  heap := Function.update s.heap addr
                    ((s.heap addr).alloc ⟨some k, MarkedPtr.null⟩)
                  threads := Function.update s.threads p (.findStart (.insert k addr)) }
                q slot a := by
            intro slot a ⟨h1, h2, h3⟩
            have hne := hne_of_lr a h2
            exact ⟨h1, by simp [Function.update_of_ne hne, h2], hni_of_lr a h2 h3⟩
          have htq := inv.thread_inv q
          have hkey : ∀ a, (s.heap a).IsLiveOrRetired →
              (Function.update s.heap addr
                ((s.heap addr).alloc ⟨some k, MarkedPtr.null⟩) a).keyOrNone =
                (s.heap a).keyOrNone :=
            fun a hlr => by simp [Function.update_of_ne (hne_of_lr a hlr)]
          have hmk : ∀ a, (s.heap a).IsLiveOrRetired →
              (Function.update s.heap addr
                ((s.heap addr).alloc ⟨some k, MarkedPtr.null⟩) a).nextOrNull =
                (s.heap a).nextOrNull :=
            fun a hlr => by simp [Function.update_of_ne (hne_of_lr a hlr)]
          have hmp_p : ∀ pn tgt, (pn ∈ spine → MarkedPath s.heap pn tgt) →
              (pn ∈ spine → MarkedPath (Function.update s.heap addr
                ((s.heap addr).alloc ⟨some k, MarkedPtr.null⟩)) pn tgt) := fun pn tgt hmp hmem =>
            (hmp hmem).congr_of_spine inv.valid_spine hmem fun x hx nd hnd _ => by
              have hne : x ≠ addr := fun h => hnot_sp (h ▸ hx)
              simp [Function.update_of_ne hne, hnd]
          have hthq : Function.update s.threads p (.findStart (.insert k addr)) q = s.threads q :=
            Function.update_of_ne hqp _ _
          cases hph : s.threads q with
          | idle =>
            rw [threadInv_of_idle (hthq.trans hph)]; exact (threadInv_of_idle hph).mp htq
          | insertAlloc _ =>
            rw [threadInv_of_insertAlloc (hthq.trans hph)]
            exact (threadInv_of_insertAlloc hph).mp htq
          | returning _ =>
            rw [threadInv_of_returning (hthq.trans hph)]
            exact (threadInv_of_returning hph).mp htq
          | findStart _ =>
            rw [threadInv_of_findStart (hthq.trans hph)]
            exact (threadInv_of_findStart hph).mp htq
          | findAtHead _ =>
            rw [threadInv_of_findAtHead (hthq.trans hph)]
            exact (threadInv_of_findAtHead hph).mp htq
          | findAtHeadVal _ _ =>
            rw [threadInv_of_findAtHeadVal (hthq.trans hph)]
            exact (threadInv_of_findAtHeadVal hph).mp htq
          | findProtectRead op prev prevNext curr =>
            obtain ⟨hp2, hp3, hp1, hlt, hmp, hr⟩ := (threadInv_of_findProtectRead hph).mp htq
            rw [threadInv_of_findProtectRead (hthq.trans hph)]
            exact ⟨hprot _ _ hp2, hprot _ _ hp3, hprot _ _ hp1,
              by rw [hkey _ hp2.2.1]; exact hlt, hmp_p _ _ hmp, hr⟩
          | findProtectVal op prev prevNext curr ptr =>
            obtain ⟨hp2, hp3, hp1, hp0, hlt, hmp, hr⟩ := (threadInv_of_findProtectVal hph).mp htq
            rw [threadInv_of_findProtectVal (hthq.trans hph)]
            exact ⟨hprot _ _ hp2, hprot _ _ hp3, hprot _ _ hp1, hp0,
              by rw [hkey _ hp2.2.1]; exact hlt, hmp_p _ _ hmp, hr⟩
          | findScotCheck op prev prevNext curr ptr =>
            obtain ⟨hp2, hp3, hp1, hp0, hm, hnxt, hlt, hmp, hr⟩ :=
              (threadInv_of_findScotCheck hph).mp htq
            rw [threadInv_of_findScotCheck (hthq.trans hph)]
            exact ⟨hprot _ _ hp2, hprot _ _ hp3, hprot _ _ hp1, hp0, hm,
              by rw [hmk _ hp1.2.1]; exact hnxt,
              by rw [hkey _ hp2.2.1]; exact hlt, hmp_p _ _ hmp, hr⟩
          | findAfterLoop op prev prevNext curr nextPtr =>
            obtain ⟨hp2, hlt, hcurr, hnone, hsome, hr⟩ := (threadInv_of_findAfterLoop hph).mp htq
            rw [threadInv_of_findAfterLoop (hthq.trans hph)]
            refine ⟨hprot _ _ hp2, by rw [hkey _ hp2.2.1]; exact hlt, ?_, hnone, ?_, hr⟩
            · intro c hc; obtain ⟨hp1, hnlt, hnm⟩ := hcurr c hc
              exact ⟨hprot _ _ hp1, by rw [hkey _ hp1.2.1]; exact hnlt, hnm⟩
            · intro pn hpn; obtain ⟨hp3, hmp⟩ := hsome pn hpn
              exact ⟨hprot _ _ hp3, hmp_p _ _ hmp⟩
          | findRetireLoop op prev curr nextPtr walk =>
            obtain ⟨hp2, hlt, hcurr, hchain, hnd⟩ := (threadInv_of_findRetireLoop hph).mp htq
            rw [threadInv_of_findRetireLoop (hthq.trans hph)]
            refine ⟨hprot _ _ hp2, by rw [hkey _ hp2.2.1]; exact hlt, ?_, ?_, hnd⟩
            · intro c hc; obtain ⟨hp1, hnlt, hnm⟩ := hcurr c hc
              exact ⟨hprot _ _ hp1, by rw [hkey _ hp1.2.1]; exact hnlt, hnm⟩
            · exact hchain.congr_heap fun a ha => by
                have hne : a ≠ addr := fun h => hnot_ret q (h ▸ ha)
                simp [Function.update_of_ne hne]
          | insertCAS k' newNode prev curr =>
            obtain ⟨hp2, hlt, hcurr, hnew, hr⟩ := (threadInv_of_insertCAS hph).mp htq
            rw [threadInv_of_insertCAS (hthq.trans hph)]
            have hne_n : newNode ≠ addr := fun h =>
              hnot_ins q k' (by rw [hph, ← h]; exact ⟨rfl, rfl⟩)
            refine ⟨hprot _ _ hp2, by rw [hkey _ hp2.2.1]; exact hlt, ?_,
              by simp [Function.update_of_ne hne_n, hnew], hr⟩
            intro c hc; obtain ⟨hp1, hltc⟩ := hcurr c hc
            exact ⟨hprot _ _ hp1, by rw [hkey _ hp1.2.1]; exact hltc⟩
          | deleteMark k' prev curr nextPtr =>
            obtain ⟨hp2, hp1, hck, hnm, hr⟩ := (threadInv_of_deleteMark hph).mp htq
            rw [threadInv_of_deleteMark (hthq.trans hph)]
            exact ⟨hprot _ _ hp2, hprot _ _ hp1, by rw [hkey _ hp1.2.1]; exact hck, hnm, hr⟩
          | deleteUnlink prev curr nextAddr =>
            obtain ⟨hp2, hp1, hnxt, hr⟩ := (threadInv_of_deleteUnlink hph).mp htq
            rw [threadInv_of_deleteUnlink (hthq.trans hph)]
            exact ⟨hprot _ _ hp2, hprot _ _ hp1, by rw [hmk _ hp1.2.1]; exact hnxt, hr⟩ }⟩

/-- `ScotInv` is preserved under adversarial `.reclaim` transitions (`retired → freed` when
unprotected by all hazard pointers). -/
theorem scotInv_reclaim {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s s' : ScotState P K} {addr : ℕ}
    (hinv : ScotInv s) (htr : (scotLTS P K).Tr s (.reclaim addr) s') :
    ScotInv s' := by
  obtain ⟨spine, retChains, inv⟩ := hinv
  obtain ⟨⟨nd_r, hret_r⟩, hnot_prot, rfl⟩ := htr
  have hnot_live : ∀ nd, (s.heap addr).status ≠ .live nd := fun _ h => by
    rw [hret_r] at h; cases h
  have hnot_sp : addr ∉ spine := fun hmem =>
    let ⟨nd, hnd⟩ := inv.valid_spine.live_of_mem hmem
    hnot_live nd hnd
  have hnot_hd : addr ≠ headAddr := fun h => by
    subst h
    obtain ⟨nxt, hhd⟩ := inv.head_live
    exact hnot_live _ hhd
  have hnot_ins : ∀ q key, ¬ OwnsInsert (s.threads q) addr key := fun q key hq =>
    let ⟨_, hnd⟩ := inv.insert_live q addr key hq
    hnot_live _ hnd
  have hnot_ret : ∀ q, addr ∉ retChains q := fun q hmem => by
    by_cases hfr : ∃ op prev curr nextPtr walk,
        s.threads q = .findRetireLoop op prev curr nextPtr walk
    · obtain ⟨op, prev, curr, nextPtr, walk, hq⟩ := hfr
      have htq := (threadInv_of_findRetireLoop hq).mp (inv.thread_inv q)
      obtain ⟨nd, hnd, _⟩ := RetireChain.mem_live_marked htq.2.2.2.1 hmem
      exact hnot_live nd hnd
    · push Not at hfr; rw [inv.retChains_eq_nil_of_ne hfr] at hmem; cases hmem
  have hne_prot : ∀ q slot a, s.hp q slot = some a → a ≠ addr := fun q slot a hq h =>
    hnot_prot ⟨q, slot, h ▸ hq⟩
  refine ⟨spine, retChains,
    { head_live := by
        obtain ⟨nxt, hhd⟩ := inv.head_live
        exact ⟨nxt, by simp [Function.update_of_ne hnot_hd.symm, hhd]⟩
      valid_spine := inv.valid_spine.congr_heap fun a ha => by
        have hne : a ≠ addr := fun h => hnot_sp (h ▸ ha)
        simp [Function.update_of_ne hne]
      sorted_spine := inv.sorted_spine.congr_keys fun a ha => by
        have hne : a ≠ addr := fun h => hnot_sp (h ▸ ha)
        simp [Function.update_of_ne hne]
      spine_keys_some := fun a ha hne_hd => by
        have hne : a ≠ addr := fun h => hnot_sp (h ▸ ha)
        simpa [Function.update_of_ne hne] using inv.spine_keys_some a ha hne_hd
      retired_marked := fun a nd hret => by
        by_cases ha : a = addr
        · subst ha; simp at hret
        · simp only [Function.update_of_ne ha] at hret
          exact inv.retired_marked a nd hret
      live_partition := fun a nd hlive => by
        by_cases ha : a = addr
        · subst ha; simp at hlive
        · simp only [Function.update_of_ne ha] at hlive
          exact inv.live_partition a nd hlive
      insert_live := fun q a key hq => by
        have ha : a ≠ addr := fun h => hnot_ins q key (h ▸ hq)
        simpa [Function.update_of_ne ha] using inv.insert_live q a key hq
      insert_not_spine := inv.insert_not_spine
      insert_not_ret := inv.insert_not_ret
      insert_uniq := inv.insert_uniq
      ret_not_spine := inv.ret_not_spine
      ret_disj := inv.ret_disj
      thread_inv := fun q => by
        have hprot : ∀ slot a, ProtectedNode s q slot a →
            ProtectedNode { s with heap := Function.update s.heap addr (s.heap addr).free }
              q slot a := by
          intro slot a ⟨h1, h2, h3⟩
          have hne := hne_prot q slot a h1
          exact ⟨h1, by simp [Function.update_of_ne hne, h2], h3⟩
        have hkey : ∀ slot a, ProtectedNode s q slot a →
            (Function.update s.heap addr (s.heap addr).free a).keyOrNone =
              (s.heap a).keyOrNone :=
          fun slot a ⟨h1, _, _⟩ => by simp [Function.update_of_ne (hne_prot q slot a h1)]
        have hmk : ∀ slot a, ProtectedNode s q slot a →
            (Function.update s.heap addr (s.heap addr).free a).nextOrNull =
              (s.heap a).nextOrNull :=
          fun slot a ⟨h1, _, _⟩ => by simp [Function.update_of_ne (hne_prot q slot a h1)]
        have hmp_p : ∀ pn tgt, (pn ∈ spine → MarkedPath s.heap pn tgt) →
            (pn ∈ spine → MarkedPath (Function.update s.heap addr (s.heap addr).free) pn tgt) :=
          fun pn tgt hmp hmem =>
            (hmp hmem).congr_of_spine inv.valid_spine hmem fun x hx nd hnd _ => by
              have hne : x ≠ addr := fun h => hnot_sp (h ▸ hx)
              simp [Function.update_of_ne hne, hnd]
        have htq := inv.thread_inv q
        let sr : ScotState P K := { s with heap := Function.update s.heap addr (s.heap addr).free }
        change ThreadInv sr spine retChains q
        cases hph : s.threads q with
        | idle =>
          rw [threadInv_of_idle (s := sr) hph]; exact (threadInv_of_idle hph).mp htq
        | insertAlloc _ =>
          rw [threadInv_of_insertAlloc (s := sr) hph]; exact (threadInv_of_insertAlloc hph).mp htq
        | returning _ =>
          rw [threadInv_of_returning (s := sr) hph]; exact (threadInv_of_returning hph).mp htq
        | findStart _ =>
          rw [threadInv_of_findStart (s := sr) hph]; exact (threadInv_of_findStart hph).mp htq
        | findAtHead _ =>
          rw [threadInv_of_findAtHead (s := sr) hph]; exact (threadInv_of_findAtHead hph).mp htq
        | findAtHeadVal _ _ =>
          rw [threadInv_of_findAtHeadVal (s := sr) hph]
          exact (threadInv_of_findAtHeadVal hph).mp htq
        | findProtectRead op prev prevNext curr =>
          obtain ⟨hp2, hp3, hp1, hlt, hmp, hr⟩ := (threadInv_of_findProtectRead hph).mp htq
          rw [threadInv_of_findProtectRead (s := sr) hph]
          exact ⟨hprot _ _ hp2, hprot _ _ hp3, hprot _ _ hp1,
            by rw [hkey _ _ hp2]; exact hlt, hmp_p _ _ hmp, hr⟩
        | findProtectVal op prev prevNext curr ptr =>
          obtain ⟨hp2, hp3, hp1, hp0, hlt, hmp, hr⟩ := (threadInv_of_findProtectVal hph).mp htq
          rw [threadInv_of_findProtectVal (s := sr) hph]
          exact ⟨hprot _ _ hp2, hprot _ _ hp3, hprot _ _ hp1, hp0,
            by rw [hkey _ _ hp2]; exact hlt, hmp_p _ _ hmp, hr⟩
        | findScotCheck op prev prevNext curr ptr =>
          obtain ⟨hp2, hp3, hp1, hp0, hm, hnxt, hlt, hmp, hr⟩ :=
            (threadInv_of_findScotCheck hph).mp htq
          rw [threadInv_of_findScotCheck (s := sr) hph]
          exact ⟨hprot _ _ hp2, hprot _ _ hp3, hprot _ _ hp1, hp0, hm,
            by rw [hmk _ _ hp1]; exact hnxt,
            by rw [hkey _ _ hp2]; exact hlt, hmp_p _ _ hmp, hr⟩
        | findAfterLoop op prev prevNext curr nextPtr =>
          obtain ⟨hp2, hlt, hcurr, hnone, hsome, hr⟩ := (threadInv_of_findAfterLoop hph).mp htq
          rw [threadInv_of_findAfterLoop (s := sr) hph]
          refine ⟨hprot _ _ hp2, by rw [hkey _ _ hp2]; exact hlt, ?_, hnone, ?_, hr⟩
          · intro c hc; obtain ⟨hp1, hnlt, hnm⟩ := hcurr c hc
            exact ⟨hprot _ _ hp1, by rw [hkey _ _ hp1]; exact hnlt, hnm⟩
          · intro pn hpn; obtain ⟨hp3, hmp⟩ := hsome pn hpn
            exact ⟨hprot _ _ hp3, hmp_p _ _ hmp⟩
        | findRetireLoop op prev curr nextPtr walk =>
          obtain ⟨hp2, hlt, hcurr, hchain, hnd⟩ := (threadInv_of_findRetireLoop hph).mp htq
          rw [threadInv_of_findRetireLoop (s := sr) hph]
          refine ⟨hprot _ _ hp2, by rw [hkey _ _ hp2]; exact hlt, ?_, ?_, hnd⟩
          · intro c hc; obtain ⟨hp1, hnlt, hnm⟩ := hcurr c hc
            exact ⟨hprot _ _ hp1, by rw [hkey _ _ hp1]; exact hnlt, hnm⟩
          · exact hchain.congr_heap fun a ha => by
              have hne : a ≠ addr := fun h => hnot_ret q (h ▸ ha)
              simp [sr, Function.update_of_ne hne]
        | insertCAS k' newNode prev curr =>
          obtain ⟨hp2, hlt, hcurr, hnew, hr⟩ := (threadInv_of_insertCAS hph).mp htq
          rw [threadInv_of_insertCAS (s := sr) hph]
          have hne_n : newNode ≠ addr := fun h =>
            hnot_ins q k' (by rw [hph, ← h]; exact ⟨rfl, rfl⟩)
          refine ⟨hprot _ _ hp2, by rw [hkey _ _ hp2]; exact hlt, ?_,
            by simp [sr, Function.update_of_ne hne_n, hnew], hr⟩
          intro c hc; obtain ⟨hp1, hltc⟩ := hcurr c hc
          exact ⟨hprot _ _ hp1, by rw [hkey _ _ hp1]; exact hltc⟩
        | deleteMark k' prev curr nextPtr =>
          obtain ⟨hp2, hp1, hck, hnm, hr⟩ := (threadInv_of_deleteMark hph).mp htq
          rw [threadInv_of_deleteMark (s := sr) hph]
          exact ⟨hprot _ _ hp2, hprot _ _ hp1, by rw [hkey _ _ hp1]; exact hck, hnm, hr⟩
        | deleteUnlink prev curr nextAddr =>
          obtain ⟨hp2, hp1, hnxt, hr⟩ := (threadInv_of_deleteUnlink hph).mp htq
          rw [threadInv_of_deleteUnlink (s := sr) hph]
          exact ⟨hprot _ _ hp2, hprot _ _ hp1, by rw [hmk _ _ hp1]; exact hnxt, hr⟩ }⟩

end Papers.arxiv_2504_06254
