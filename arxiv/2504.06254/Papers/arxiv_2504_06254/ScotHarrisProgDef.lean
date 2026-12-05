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

public import Papers.arxiv_2504_06254.ScotHarrisLinearizability
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress

/-!
# Deterministic `ProgressSystem` Packaging of SCOT Harris' Linked List

Packages SCOT Harris' linked list (`arXiv:2504.06254`, §4.1–4.2, §5.3, `main.tex:324-410, 453-458`)
as a deterministic `Cslib.Distributed.ConcurrentObjects.ProgressSystem` simulating `scotLTS`, so
every reachable configuration inherits `scotHarris_memory_safe` and `scotHarris_isLinearizable`.

## Main definitions

* `Papers.arxiv_2504_06254.ScotProgState`: `ScotState` paired with a monotone fresh-address
  allocator watermark `nextFresh`.
* `Papers.arxiv_2504_06254.scotProgStep`: deterministic per-thread step combining fresh-address
  allocation for `insertAlloc` with `scotStep`.
* `Papers.arxiv_2504_06254.scotHarrisProgressSystem`: `ProgressSystem P` instance for SCOT
  Harris' linked list.
* `Papers.arxiv_2504_06254.ScotProgFreshInv`: fresh-address watermark invariant (`1 ≤ nextFresh`
  and every address `≥ nextFresh` is `.unallocated`).

## Main results

* `Papers.arxiv_2504_06254.scotHarrisProgressSystem_simulates_lts`: reachability simulation into
  `scotLTS P K`.
* `Papers.arxiv_2504_06254.scotHarrisProgressSystem_fresh_inv`: fresh-watermark invariant on
  all reachable states.
* `Papers.arxiv_2504_06254.scotHarrisProgressSystem_memory_safe`,
  `Papers.arxiv_2504_06254.scotHarrisProgressSystem_isLinearizable`: inherited SMR safety and
  linearizability.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib
open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Deterministic `ProgressSystem` Packaging of SCOT Harris' Linked List -/

/-- Configuration of `scotHarrisProgressSystem`: a `ScotState` together with a monotone fresh
allocation watermark `nextFresh` (`nextFresh ≥ 1`, with all slots `≥ nextFresh` unallocated). -/
@[ext]
structure ScotProgState (P K : Type u) where
  /-- Underlying SCOT Harris linked-list state. -/
  base : ScotState P K
  /-- Next fresh heap address to allocate for `.insertAlloc`. -/
  nextFresh : ℕ

/-- Initial progress-system configuration: empty SCOT Harris list with `nextFresh = 1`. -/
@[expose]
def scotProgInit (P K : Type u) : ScotProgState P K :=
  { base := scotInit P K, nextFresh := 1 }

/-- Deterministic per-thread implementation step: handles `.insertAlloc` by allocating `s.nextFresh`
and delegates all other active phases directly to `scotStep`. -/
@[expose]
def scotProgStep {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotProgState P K) (p : P) : ScotProgState P K × Bool :=
  match s.base.threads p with
  | .idle => (s, false)
  | .insertAlloc k =>
    let addr := s.nextFresh
    let b' : ScotState P K :=
      { s.base with
        heap := Function.update s.base.heap addr
          ((s.base.heap addr).alloc ⟨some k, MarkedPtr.null⟩)
        threads := Function.update s.base.threads p (.findStart (.insert k addr)) }
    ({ base := b', nextFresh := addr + 1 }, false)
  | _ =>
    let res := scotStep s.base p
    ({ base := res.1, nextFresh := s.nextFresh }, res.2)

private theorem finishDoFind_threads_spec {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotState P K) (p : P) (op : OpKind K) (prev : ℕ) (curr : Option ℕ)
    (nextPtr : MarkedPtr) :
    (finishDoFind s p op prev curr nextPtr).threads p ≠ .idle ∧
    ∀ q, q ≠ p → (finishDoFind s p op prev curr nextPtr).threads q = s.threads q := by
  cases op with
  | search k =>
    rw [finishDoFind_search]
    exact ⟨by simp [Function.update_self], fun q hqp => by simp [Function.update_of_ne hqp]⟩
  | insert k newNode =>
    rw [finishDoFind_insert]
    split_ifs <;>
      exact ⟨by simp [Function.update_self], fun q hqp => by simp [Function.update_of_ne hqp]⟩
  | delete k =>
    cases curr with
    | none =>
      rw [finishDoFind_delete_none]
      exact ⟨by simp [Function.update_self], fun q hqp => by simp [Function.update_of_ne hqp]⟩
    | some c =>
      rw [finishDoFind_delete_some]
      split_ifs <;>
        exact ⟨by simp [Function.update_self], fun q hqp => by simp [Function.update_of_ne hqp]⟩

private theorem scotStep_spec {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotState P K) (p : P) :
    ((scotStep s p).2 = true ↔ ∃ res, s.threads p = .returning res) ∧
    (s.threads p ≠ .idle → (∀ k, s.threads p ≠ .insertAlloc k) →
      (scotStep s p).2 = false → (scotStep s p).1.threads p ≠ .idle) ∧
    (∀ q, q ≠ p → (scotStep s p).1.threads q = s.threads q) := by
  cases htp : s.threads p with
  | idle =>
    rw [scotStep_of_idle htp]
    exact ⟨by simp, fun h _ _ => absurd rfl h, fun _ _ => rfl⟩
  | insertAlloc k =>
    rw [scotStep_of_insertAlloc htp]
    exact ⟨by simp, fun _ h _ => absurd rfl (h k), fun _ _ => rfl⟩
  | findStart op =>
    rw [scotStep_of_findStart htp]
    exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
      fun q hqp => by simp [Function.update_of_ne hqp]⟩
  | findAtHead op =>
    rw [scotStep_of_findAtHead htp]
    exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
      fun q hqp => by simp [Function.update_of_ne hqp]⟩
  | findAtHeadVal op ptr =>
    rw [scotStep_of_findAtHeadVal htp]
    split_ifs
    · exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
        fun q hqp => by simp [Function.update_of_ne hqp]⟩
    · cases ptr.addr <;>
        exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
          fun q hqp => by simp [Function.update_of_ne hqp]⟩
  | findProtectRead op prev prevNext curr =>
    rw [scotStep_of_findProtectRead htp]
    exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
      fun q hqp => by simp [Function.update_of_ne hqp]⟩
  | findProtectVal op prev prevNext curr ptr =>
    rw [scotStep_of_findProtectVal htp]
    split_ifs
    · exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
        fun q hqp => by simp [Function.update_of_ne hqp]⟩
    · exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
        fun q hqp => by simp [Function.update_of_ne hqp]⟩
    · cases ptr.addr <;>
        exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
          fun q hqp => by simp [Function.update_of_ne hqp]⟩
    · exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
        fun q hqp => by simp [Function.update_of_ne hqp]⟩
  | findScotCheck op prev prevNext curr ptr =>
    rw [scotStep_of_findScotCheck htp]
    split_ifs
    · exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
        fun q hqp => by simp [Function.update_of_ne hqp]⟩
    · cases ptr.addr <;>
        exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
          fun q hqp => by simp [Function.update_of_ne hqp]⟩
  | findAfterLoop op prev prevNext curr nextPtr =>
    rw [scotStep_of_findAfterLoop htp]
    split_ifs
    · cases prevNext with
      | none =>
        exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
          fun q hqp => by simp [Function.update_of_ne hqp]⟩
      | some pn =>
        dsimp only; split_ifs <;>
          exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
            fun q hqp => by simp [Function.update_of_ne hqp]⟩
    · have hf := finishDoFind_threads_spec s p op prev curr nextPtr
      exact ⟨by simp, fun _ _ _ => hf.1, hf.2⟩
  | findRetireLoop op prev curr nextPtr walk =>
    rw [scotStep_of_findRetireLoop htp]
    dsimp only
    let sRet : ScotState P K := { s with heap := Function.update s.heap walk (s.heap walk).retire }
    have hf := finishDoFind_threads_spec sRet p op prev curr nextPtr
    split_ifs
    · exact ⟨by simp, fun _ _ _ => hf.1, hf.2⟩
    · cases (s.heap walk).nextOrNull.addr with
      | some w' =>
        exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
          fun q hqp => by simp [Function.update_of_ne hqp]⟩
      | none => exact ⟨by simp, fun _ _ _ => hf.1, hf.2⟩
  | insertCAS k newNode prev curr =>
    rw [scotStep_of_insertCAS htp]
    split_ifs <;>
      exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
        fun q hqp => by simp [Function.update_of_ne hqp]⟩
  | deleteMark k prev curr nextPtr =>
    rw [scotStep_of_deleteMark htp]
    split_ifs <;>
      exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
        fun q hqp => by simp [Function.update_of_ne hqp]⟩
  | deleteUnlink prev curr nextAddr =>
    rw [scotStep_of_deleteUnlink htp]
    split_ifs <;>
      exact ⟨by simp, fun _ _ _ => by simp [Function.update_self],
        fun q hqp => by simp [Function.update_of_ne hqp]⟩
  | returning res =>
    rw [scotStep_of_returning htp]
    exact ⟨⟨fun _ => ⟨res, rfl⟩, fun _ => rfl⟩, fun _ _ h => (by cases h),
      fun q hqp => by simp [Function.update_of_ne hqp]⟩

private theorem scotStep_done_iff {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotState P K) (p : P) :
    (scotStep s p).2 = true ↔ ∃ res, s.threads p = .returning res :=
  (scotStep_spec s p).1

private theorem scotStep_threads_ne_idle_of_false {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} (hact : s.threads p ≠ .idle)
    (hno : ∀ k, s.threads p ≠ .insertAlloc k) (hfalse : (scotStep s p).2 = false) :
    (scotStep s p).1.threads p ≠ .idle :=
  (scotStep_spec s p).2.1 hact hno hfalse

/-- A step of thread `p` leaves every other thread `q ≠ p`'s control phase unchanged. -/
theorem scotStep_threads_other {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotState P K) {p q : P} (hqp : q ≠ p) :
    (scotStep s p).1.threads q = s.threads q :=
  (scotStep_spec s p).2.2 q hqp

/-- `ProgressSystem` instance for SCOT Harris' linked list (`arXiv:2504.06254`, §4.1–4.2, §5.3). -/
@[expose]
def scotHarrisProgressSystem (P K : Type u) [DecidableEq P] [LinearOrder K] :
    ProgressSystem P where
  State := ScotProgState P K
  init := scotProgInit P K
  Active s p := s.base.threads p ≠ .idle
  Invoke s p s' :=
    ∃ op : SetOp K, (scotLTS P K).Tr s.base (.invoke p op) s'.base ∧ s'.nextFresh = s.nextFresh
  step := scotProgStep
  invoke_only_idle := by
    rintro s p s' ⟨_, ⟨hp, _⟩, _⟩ hact
    exact hact hp
  active_after_invoke := by
    rintro s p s' ⟨op, ⟨_, hst⟩, _⟩
    rw [hst]
    cases op <;> simp [Function.update_self]
  invoke_frame_active := by
    rintro s p q s' ⟨op, ⟨_, hst⟩, _⟩ hqp
    rw [hst]
    cases op <;> simp [Function.update_of_ne hqp]
  active_after_step_false := by
    intro s p hact hfalse
    dsimp only [scotProgStep] at hfalse ⊢
    cases htp : s.base.threads p with
    | idle => exact absurd htp hact
    | insertAlloc k => simp [Function.update_self]
    | findStart _ | findAtHead _ | findAtHeadVal _ _ | findProtectRead _ _ _ _
    | findProtectVal _ _ _ _ _ | findScotCheck _ _ _ _ _ | findAfterLoop _ _ _ _ _
    | findRetireLoop _ _ _ _ _ | insertCAS _ _ _ _ | deleteMark _ _ _ _
    | deleteUnlink _ _ _ | returning _ =>
      rw [htp] at hfalse
      exact scotStep_threads_ne_idle_of_false hact (fun _ h => by rw [htp] at h; cases h) hfalse
  idle_after_step_true := by
    intro s p hact htrue
    dsimp only [scotProgStep] at htrue ⊢
    cases htp : s.base.threads p with
    | idle => exact absurd htp hact
    | insertAlloc k => rw [htp] at htrue; cases htrue
    | findStart _ | findAtHead _ | findAtHeadVal _ _ | findProtectRead _ _ _ _
    | findProtectVal _ _ _ _ _ | findScotCheck _ _ _ _ _ | findAfterLoop _ _ _ _ _
    | findRetireLoop _ _ _ _ _ | insertCAS _ _ _ _ | deleteMark _ _ _ _
    | deleteUnlink _ _ _ =>
      rw [htp] at htrue
      obtain ⟨res, hres⟩ := (scotStep_done_iff s.base p).mp htrue
      rw [htp] at hres; cases hres
    | returning res =>
      rw [scotStep_of_returning htp]; simp [Function.update_self]
  step_frame_active := by
    intro s p q hact hqp
    dsimp only [scotProgStep]
    cases htp : s.base.threads p with
    | idle => exact absurd htp hact
    | insertAlloc k => simp [Function.update_of_ne hqp]
    | findStart _ | findAtHead _ | findAtHeadVal _ _ | findProtectRead _ _ _ _
    | findProtectVal _ _ _ _ _ | findScotCheck _ _ _ _ _ | findAfterLoop _ _ _ _ _
    | findRetireLoop _ _ _ _ _ | insertCAS _ _ _ _ | deleteMark _ _ _ _
    | deleteUnlink _ _ _ | returning _ =>
      simp [scotStep_threads_other s.base hqp]

/-! ### Simulation into `scotLTS` and Inherited Safety / Linearizability -/

/-- Fresh-watermark invariant: `nextFresh ≥ 1` and every address `≥ nextFresh` is `.unallocated`. -/
@[expose]
def ScotProgFreshInv {P K : Type u} (s : ScotProgState P K) : Prop :=
  1 ≤ s.nextFresh ∧ ∀ a ≥ s.nextFresh, (s.base.heap a).status = .unallocated

private theorem scotStep_preserves_unallocated {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {p : P} {a : ℕ} (hinv : ScotInv s)
    (hun : (s.heap a).status = .unallocated) :
    ((scotStep s p).1.heap a).status = .unallocated := by
  obtain ⟨spine, retChains, inv⟩ := hinv
  have htp_inv := inv.thread_inv p
  have hnot_un_of_lr : ∀ b, (s.heap b).IsLiveOrRetired → a ≠ b := by
    rintro b ⟨nd, hl | hr⟩ rfl
    · rw [hun] at hl; cases hl
    · rw [hun] at hr; cases hr
  have hfin_un : ∀ op prev curr nextPtr (hown : ∀ k newNode, op = .insert k newNode →
      OwnsInsert (s.threads p) newNode k),
      ((finishDoFind s p op prev curr nextPtr).heap a).status = .unallocated := by
    intro op prev curr nextPtr hown
    cases op with
    | search _ => rw [finishDoFind_search]; exact hun
    | delete _ =>
      cases curr with
      | none => rw [finishDoFind_delete_none]; exact hun
      | some _ => rw [finishDoFind_delete_some]; split_ifs <;> exact hun
    | insert k newNode =>
      obtain ⟨nxt, hlive⟩ := inv.insert_live p newNode k (hown k newNode rfl)
      have hne : a ≠ newNode := hnot_un_of_lr newNode ⟨_, Or.inl hlive⟩
      rw [finishDoFind_insert]; split_ifs <;> simp [Function.update_of_ne hne, hun]
  cases htp : s.threads p with
  | idle => rw [scotStep_of_idle htp]; exact hun
  | insertAlloc _ => rw [scotStep_of_insertAlloc htp]; exact hun
  | findStart _ => rw [scotStep_of_findStart htp]; exact hun
  | findAtHead _ => rw [scotStep_of_findAtHead htp]; exact hun
  | findProtectRead _ _ _ _ => rw [scotStep_of_findProtectRead htp]; exact hun
  | returning _ => rw [scotStep_of_returning htp]; exact hun
  | findAtHeadVal _ ptr =>
    rw [scotStep_of_findAtHeadVal htp]; split_ifs
    · exact hun
    · cases ptr.addr <;> exact hun
  | findProtectVal _ _ _ _ ptr =>
    rw [scotStep_of_findProtectVal htp]; split_ifs
    · exact hun
    · exact hun
    · cases ptr.addr <;> exact hun
    · exact hun
  | findScotCheck _ _ _ _ ptr =>
    rw [scotStep_of_findScotCheck htp]; split_ifs
    · exact hun
    · cases ptr.addr <;> exact hun
  | findAfterLoop op prev prevNext curr nextPtr =>
    rw [threadInv_of_findAfterLoop htp] at htp_inv
    rw [scotStep_of_findAfterLoop htp]; split_ifs
    · cases prevNext with
      | none => exact hun
      | some pn =>
        dsimp only; split_ifs
        · have hne : a ≠ prev := hnot_un_of_lr prev htp_inv.1.2.1
          simp [Function.update_of_ne hne, hun]
        · exact hun
    · exact hfin_un op prev curr nextPtr (fun k n hop => by
        rw [htp, hop, ownsInsert_findAfterLoop, ownsInsert_findStart_insert]; exact ⟨rfl, rfl⟩)
  | findRetireLoop op prev curr nextPtr walk =>
    rw [threadInv_of_findRetireLoop htp] at htp_inv
    have hwalk_lr : (s.heap walk).IsLiveOrRetired := by
      cases hrc : retChains p with
      | nil => rw [hrc] at htp_inv; exact False.elim htp_inv.2.2.2.1
      | cons w rest =>
        rw [hrc] at htp_inv
        have hw : walk = w := by cases rest <;> exact htp_inv.2.2.2.1.1
        subst hw
        obtain ⟨nd, hl, _⟩ := htp_inv.2.2.2.1.mem_live_marked List.mem_cons_self
        exact ⟨nd, Or.inl hl⟩
    have hne_w : a ≠ walk := hnot_un_of_lr walk hwalk_lr
    have hfin_ret : ((finishDoFind
        { s with heap := Function.update s.heap walk (s.heap walk).retire }
        p op prev curr nextPtr).heap a).status = .unallocated := by
      cases op with
      | search _ => rw [finishDoFind_search]; simp [Function.update_of_ne hne_w, hun]
      | delete _ =>
        cases curr with
        | none => rw [finishDoFind_delete_none]; simp [Function.update_of_ne hne_w, hun]
        | some _ =>
          rw [finishDoFind_delete_some]
          split_ifs <;> simp [Function.update_of_ne hne_w, hun]
      | insert k newNode =>
        obtain ⟨nxt, hlive⟩ := inv.insert_live p newNode k (by
          rw [htp, ownsInsert_findRetireLoop, ownsInsert_findStart_insert]; exact ⟨rfl, rfl⟩)
        have hne_n : a ≠ newNode := hnot_un_of_lr newNode ⟨_, Or.inl hlive⟩
        rw [finishDoFind_insert]
        split_ifs <;> simp [Function.update_of_ne hne_n, Function.update_of_ne hne_w, hun]
    rw [scotStep_of_findRetireLoop htp]
    dsimp only; split_ifs
    · exact hfin_ret
    · cases (s.heap walk).nextOrNull.addr with
      | some _ => simp [Function.update_of_ne hne_w, hun]
      | none => exact hfin_ret
  | insertCAS _ _ prev _ =>
    rw [threadInv_of_insertCAS htp] at htp_inv
    rw [scotStep_of_insertCAS htp]; split_ifs
    · have hne : a ≠ prev := hnot_un_of_lr prev htp_inv.1.2.1
      simp [Function.update_of_ne hne, hun]
    · exact hun
  | deleteMark _ _ curr _ =>
    rw [threadInv_of_deleteMark htp] at htp_inv
    rw [scotStep_of_deleteMark htp]; split_ifs
    · have hne : a ≠ curr := hnot_un_of_lr curr htp_inv.2.1.2.1
      simp [Function.update_of_ne hne, hun]
    · exact hun
  | deleteUnlink prev curr _ =>
    rw [threadInv_of_deleteUnlink htp] at htp_inv
    rw [scotStep_of_deleteUnlink htp]; split_ifs
    · have hne_p : a ≠ prev := hnot_un_of_lr prev htp_inv.1.2.1
      have hne_c : a ≠ curr := hnot_un_of_lr curr htp_inv.2.1.2.1
      simp [Function.update_of_ne hne_c, Function.update_of_ne hne_p, hun]
    · exact hun

private theorem scotHarrisProgressSystem_simulates_and_fresh {P K : Type u}
    [DecidableEq P] [LinearOrder K] {s : ScotProgState P K}
    (hreach : (scotHarrisProgressSystem P K).Reachable s) :
    (scotLTS P K).CanReach (scotInit P K) s.base ∧ ScotProgFreshInv s := by
  refine ProgressSystem.Reachable.induction
    (motive := fun (u : ScotProgState P K) =>
      (scotLTS P K).CanReach (scotInit P K) u.base ∧ ScotProgFreshInv u) ?_ ?_ hreach
  · refine ⟨LTS.CanReach.refl _ _, Nat.le_refl 1, fun a ha => ?_⟩
    dsimp only [scotHarrisProgressSystem, scotProgInit] at ha ⊢
    have hne : a ≠ headAddr := by rw [headAddr_eq_zero]; omega
    rw [scotInit_heap_ne P K hne]
  · rintro u lbl v _ htr ⟨hcan, hfresh1, hfresh2⟩
    cases lbl with
    | invoke p =>
      obtain ⟨op, htr_inv, hnf⟩ := htr
      have hbase := htr_inv.2
      refine ⟨?_, by rw [hnf]; exact hfresh1, fun a ha => ?_⟩
      · obtain ⟨μs, hmtr⟩ := hcan
        exact ⟨μs ++ [.invoke p op],
          (LTS.MTr.append_iff _).mpr ⟨u.base, hmtr, LTS.MTr.single _ htr_inv⟩⟩
      · rw [hbase]; exact hfresh2 a (by omega)
    | exec p done =>
      obtain ⟨hact, hstep⟩ := htr
      have h1 : (scotProgStep u p).1 = v := congrArg Prod.fst hstep
      subst h1
      dsimp only [scotProgStep]
      cases htp : u.base.threads p with
      | idle => exact absurd htp hact
      | insertAlloc k =>
        dsimp only
        have htr_al : (scotLTS P K).Tr u.base (.alloc p u.nextFresh)
            { u.base with
              heap := Function.update u.base.heap u.nextFresh
                ((u.base.heap u.nextFresh).alloc ⟨some k, MarkedPtr.null⟩)
              threads := Function.update u.base.threads p (.findStart (.insert k u.nextFresh)) } :=
          ⟨k, htp, Or.inl (hfresh2 u.nextFresh (Nat.le_refl _)), rfl⟩
        refine ⟨?_, ?_, fun a ha => ?_⟩
        · obtain ⟨μs, hmtr⟩ := hcan
          exact ⟨μs ++ [.alloc p u.nextFresh],
            (LTS.MTr.append_iff _).mpr ⟨u.base, hmtr, LTS.MTr.single _ htr_al⟩⟩
        · dsimp only; omega
        · dsimp only at ha ⊢
          have hne : a ≠ u.nextFresh := by omega
          simp [Function.update_of_ne hne, hfresh2 a (by omega)]
      | findStart _ | findAtHead _ | findAtHeadVal _ _ | findProtectRead _ _ _ _
      | findProtectVal _ _ _ _ _ | findScotCheck _ _ _ _ _ | findAfterLoop _ _ _ _ _
      | findRetireLoop _ _ _ _ _ | insertCAS _ _ _ _ | deleteMark _ _ _ _
      | deleteUnlink _ _ _ | returning _ =>
        have htr_st : (scotLTS P K).Tr u.base (.step p) (scotStep u.base p).1 :=
          ⟨hact, (fun k hk => by rw [htp] at hk; cases hk), rfl⟩
        have hinv_u : ScotInv u.base := scotHarris_inv_reachable hcan
        refine ⟨?_, hfresh1, fun a ha => scotStep_preserves_unallocated hinv_u (hfresh2 a ha)⟩
        obtain ⟨μs, hmtr⟩ := hcan
        exact ⟨μs ++ [.step p],
          (LTS.MTr.append_iff _).mpr ⟨u.base, hmtr, LTS.MTr.single _ htr_st⟩⟩

/-- **Simulation theorem**: every reachable state of `scotHarrisProgressSystem P K` simulates a
reachable state of `scotLTS P K`. -/
theorem scotHarrisProgressSystem_simulates_lts {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotProgState P K} (hreach : (scotHarrisProgressSystem P K).Reachable s) :
    (scotLTS P K).CanReach (scotInit P K) s.base :=
  (scotHarrisProgressSystem_simulates_and_fresh hreach).1

/-- Every reachable state of `scotHarrisProgressSystem P K` maintains `ScotProgFreshInv`. -/
theorem scotHarrisProgressSystem_fresh_inv {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotProgState P K} (hreach : (scotHarrisProgressSystem P K).Reachable s) :
    ScotProgFreshInv s :=
  (scotHarrisProgressSystem_simulates_and_fresh hreach).2

/-- Every reachable state of `scotHarrisProgressSystem P K` satisfies SMR memory safety. -/
theorem scotHarrisProgressSystem_memory_safe {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotProgState P K} (hreach : (scotHarrisProgressSystem P K).Reachable s)
    (p : P) {a : ℕ} (hderef : a ∈ DerefAddrs s.base p) :
    (s.base.heap a).IsLiveOrRetired :=
  scotHarris_memory_safe (scotHarrisProgressSystem_simulates_lts hreach) p hderef

/-- Every reachable state of `scotHarrisProgressSystem P K` has a linearizable concurrent history
with respect to `setSeqSpec P K`. -/
theorem scotHarrisProgressSystem_isLinearizable {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotProgState P K} (hreach : (scotHarrisProgressSystem P K).Reachable s) :
    IsLinearizable (fun _ : Unit => setSeqSpec P K) s.base.history :=
  scotHarris_isLinearizable (scotHarrisProgressSystem_simulates_lts hreach)

/-! ### Semantic API for `scotProgStep` and `scotHarrisProgressSystem` -/

section ScotProgAPI

@[simp] theorem scotProgInit_base (P K : Type u) : (scotProgInit P K).base = scotInit P K := rfl
@[simp] theorem scotProgInit_nextFresh (P K : Type u) : (scotProgInit P K).nextFresh = 1 := rfl

@[simp] theorem scotHarrisProgressSystem_init (P K : Type u) [DecidableEq P] [LinearOrder K] :
    (scotHarrisProgressSystem P K).init = scotProgInit P K := rfl

@[simp] theorem scotHarrisProgressSystem_step (P K : Type u) [DecidableEq P] [LinearOrder K] :
    (scotHarrisProgressSystem P K).step = scotProgStep := rfl

theorem scotHarrisProgressSystem_active_iff {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotProgState P K) (p : P) :
    (scotHarrisProgressSystem P K).Active s p ↔ s.base.threads p ≠ .idle := Iff.rfl

theorem scotHarrisProgressSystem_invoke_iff {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotProgState P K) (p : P) (s' : ScotProgState P K) :
    (scotHarrisProgressSystem P K).Invoke s p s' ↔
      ∃ op : SetOp K, (scotLTS P K).Tr s.base (.invoke p op) s'.base ∧
        s'.nextFresh = s.nextFresh := Iff.rfl

theorem scotProgStep_of_idle {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotProgState P K} {p : P} (h : s.base.threads p = .idle) :
    scotProgStep s p = (s, false) := by
  simp [scotProgStep, h]

theorem scotProgStep_of_insertAlloc {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotProgState P K} {p : P} {k : K} (h : s.base.threads p = .insertAlloc k) :
    scotProgStep s p =
      ({ base :=
          { s.base with
            heap := Function.update s.base.heap s.nextFresh
              ((s.base.heap s.nextFresh).alloc ⟨some k, MarkedPtr.null⟩)
            threads := Function.update s.base.threads p (.findStart (.insert k s.nextFresh)) }
         nextFresh := s.nextFresh + 1 }, false) := by
  simp [scotProgStep, h]

theorem scotProgStep_of_other {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotProgState P K} {p : P} (h1 : s.base.threads p ≠ .idle)
    (h2 : ∀ k, s.base.threads p ≠ .insertAlloc k) :
    scotProgStep s p =
      ({ base := (scotStep s.base p).1, nextFresh := s.nextFresh }, (scotStep s.base p).2) := by
  unfold scotProgStep
  cases h : s.base.threads p with
  | idle => exact absurd h h1
  | insertAlloc k => exact absurd h (h2 k)
  | _ => rfl

end ScotProgAPI

end Papers.arxiv_2504_06254
