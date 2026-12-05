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
public import Papers.arxiv_2504_06254.ScotHashMap
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# SCOT Extension: Multi-Level Lock-Free Skip List

Formalizes the SCOT multi-level lock-free skip list from `arXiv:2504.06254` (§4.4,
`main.tex:422-423`; §5.2, `main.tex:446`): an `L`-level tower of SCOT-protected sorted sublists
(`Fin L`) with top-down level descent (`descend`, `ℓ' < ℓ`) sharing only **4 hazard pointers per
thread** globally across all `L` levels.

## Main definitions

* `Papers.arxiv_2504_06254.SkipListState`, `Papers.arxiv_2504_06254.skipListInit`,
  `Papers.arxiv_2504_06254.projLevel`, `Papers.arxiv_2504_06254.SkipListLabel`,
  `Papers.arxiv_2504_06254.scotSkipListLTS`, `Papers.arxiv_2504_06254.SkipListDerefAddrs`:
  concurrent `L`-level SCOT skip list operational semantics with top-down level descent.

## Main results

* `Papers.arxiv_2504_06254.scotSkipList_level_canReach`: every reachable skip-list state projects
  on every level `ℓ : Fin L` to a reachable `scotLTS` state.
* `Papers.arxiv_2504_06254.scotSkipList_memory_safe`: every dereference in every reachable state
  of `scotSkipListLTS` targets a `.live` or `.retired` slot.
* `Papers.arxiv_2504_06254.scotSkipList_bounded_limbo`: across all `L` levels simultaneously, at
  most `4 * Fintype.card P` retired nodes are pinned by hazard pointers (independent of `L`).
* `Papers.arxiv_2504_06254.scotSkipList_level_linearizable`: every level `ℓ : Fin L` maintains a
  concurrent history linearizable with respect to `setSeqSpec P K`.
* `Papers.arxiv_2504_06254.scotSkipList_nonvacuity`: concrete 2-level reachable witness
  exercising top-down level descent (`1 → 0`) and concurrent traversal.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib Cslib.Distributed.ConcurrentObjects

universe u

/-! ### SCOT Multi-Level Skip List State, LTS, Safety, and Per-Level Linearizability -/

/-- Global configuration of an `L`-level SCOT lock-free skip list (`main.tex:423, 446`) with thread
type `P` and key type `K`. Every level `ℓ : Fin L` is a SCOT-protected sorted linked sublist, and
every thread shares only **4** hazard pointers (`HpTable P 4`) across all `L` levels. -/
@[ext]
structure SkipListState (L : ℕ) (P K : Type u) where
  /-- Per-level sorted linked-list heaps (`0` is the bottom level). -/
  levels : Fin L → (ℕ → HeapSlot K)
  /-- Global 4-HP table shared across all `L` levels (4 HPs per thread total). -/
  hp : HpTable P 4
  /-- Level currently traversed/modified by each thread (`none` when idle). -/
  activeLevel : P → Option (Fin L)
  /-- Per-thread SCOT Harris control phase on its active level. -/
  threads : P → ScotPhase K
  /-- Per-level concurrent invocation/response histories. -/
  levelHistory : Fin L → History P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)

/-- Initial empty `L`-level SCOT skip list configuration. -/
@[expose]
def skipListInit (L : ℕ) (P K : Type u) : SkipListState L P K where
  levels := fun _ => (scotInit P K).heap
  hp := fun _ _ => none
  activeLevel := fun _ => none
  threads := fun _ => .idle
  levelHistory := fun _ => []

/-- Project an `L`-level SCOT skip list configuration onto level `ℓ : Fin L`. -/
@[expose]
def projLevel {L : ℕ} {P K : Type u} (s : SkipListState L P K) (ℓ : Fin L) : ScotState P K where
  heap := s.levels ℓ
  hp := fun p i => if s.activeLevel p = some ℓ then s.hp p i else none
  threads := fun p => if s.activeLevel p = some ℓ then s.threads p else .idle
  history := s.levelHistory ℓ

/-- Transition labels of the `L`-level SCOT skip list LTS, including top-down level descent
(`descend`, `ℓ' < ℓ`) from an upper index sublist to a lower sublist. -/
inductive SkipListLabel (L : ℕ) (P K : Type u) where
  /-- Idle thread `p` begins a SCOT operation `op` on level `ℓ`. -/
  | invokeLevel (p : P) (ℓ : Fin L) (op : SetOp K)
  /-- Thread `p` allocates node `addr` on its active level `ℓ`. -/
  | allocLevel (p : P) (ℓ : Fin L) (addr : ℕ)
  /-- Active thread `p` executes one deterministic SCOT step on its active level. -/
  | stepLevel (p : P)
  /-- Top-down skip-list descent: thread `p` finishes its operation at upper level `ℓ`
  (`.returning res`), releases its 4 HPs, and immediately descends to lower level `ℓ'` (`ℓ' < ℓ`)
  to execute `op`. -/
  | descend (p : P) (ℓ ℓ' : Fin L) (op : SetOp K)
  /-- Adversarial SMR reclaims unprotected retired node `addr` on level `ℓ`. -/
  | reclaimLevel (ℓ : Fin L) (addr : ℕ)
  deriving @[expose] DecidableEq

/-- Full fine-grained concurrent `Cslib.LTS` for the `L`-level SCOT lock-free skip list
(`main.tex:423, 446`) with top-down level descent, adversarial SMR reclamation, and ABA
recycling. -/
@[expose]
def scotSkipListLTS (L : ℕ) (P K : Type u) [DecidableEq P] [LinearOrder K] :
    LTS (SkipListState L P K) (SkipListLabel L P K) where
  Tr s lbl s' :=
    match lbl with
    | .invokeLevel p ℓ op =>
      s.activeLevel p = none ∧ s.threads p = .idle ∧
        let nextPh : ScotPhase K := match op with
          | .search k => .findStart (.search k)
          | .insert k => .insertAlloc k
          | .delete k => .findStart (.delete k)
        s' = { s with
          hp := clearHp s.hp p
          activeLevel := Function.update s.activeLevel p (some ℓ)
          threads := Function.update s.threads p nextPh
          levelHistory := Function.update s.levelHistory ℓ (s.levelHistory ℓ ++ [.inv p () op]) }
    | .allocLevel p ℓ addr =>
      ∃ k, s.activeLevel p = some ℓ ∧ s.threads p = .insertAlloc k ∧
        ((s.levels ℓ addr).status = .unallocated ∨ (s.levels ℓ addr).status = .freed) ∧
        s' = { s with
          levels := Function.update s.levels ℓ
            (Function.update (s.levels ℓ) addr ((s.levels ℓ addr).alloc ⟨some k, MarkedPtr.null⟩))
          threads := Function.update s.threads p (.findStart (.insert k addr)) }
    | .stepLevel p =>
      ∃ ℓ, s.activeLevel p = some ℓ ∧ s.threads p ≠ .idle ∧ (∀ k, s.threads p ≠ .insertAlloc k) ∧
        let res := scotStep (projLevel s ℓ) p
        s' = {
          levels := Function.update s.levels ℓ res.1.heap
          hp := Function.update s.hp p (res.1.hp p)
          activeLevel := if res.2 then Function.update s.activeLevel p none else s.activeLevel
          threads := Function.update s.threads p (res.1.threads p)
          levelHistory := Function.update s.levelHistory ℓ res.1.history }
    | .descend p ℓ ℓ' op =>
      ℓ' < ℓ ∧ s.activeLevel p = some ℓ ∧ ∃ res : Bool, s.threads p = .returning res ∧
        let nextPh : ScotPhase K := match op with
          | .search k => .findStart (.search k)
          | .insert k => .insertAlloc k
          | .delete k => .findStart (.delete k)
        let lh1 := Function.update s.levelHistory ℓ (s.levelHistory ℓ ++ [.resp p () res])
        s' = { s with
          hp := clearHp s.hp p
          activeLevel := Function.update s.activeLevel p (some ℓ')
          threads := Function.update s.threads p nextPh
          levelHistory := Function.update lh1 ℓ' (lh1 ℓ' ++ [.inv p () op]) }
    | .reclaimLevel ℓ addr =>
      (∃ nd, (s.levels ℓ addr).status = .retired nd) ∧
        (∀ p i, s.activeLevel p = some ℓ → s.hp p i ≠ some addr) ∧
        s' = { s with
          levels := Function.update s.levels ℓ
            (Function.update (s.levels ℓ) addr (s.levels ℓ addr).free) }

/-- Exact set of `(level, addr)` locations dereferenced by thread `p` in skip-list state `s`. -/
@[expose]
def SkipListDerefAddrs {L : ℕ} {P K : Type u}
    (s : SkipListState L P K) (p : P) : Set (Fin L × ℕ) :=
  match s.activeLevel p with
  | none => ∅
  | some ℓ => { la | la.1 = ℓ ∧ la.2 ∈ DerefAddrs (projLevel s ℓ) p }

private theorem projLevel_step {L : ℕ} {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s s' : SkipListState L P K} {lbl : SkipListLabel L P K}
    (htr : (scotSkipListLTS L P K).Tr s lbl s') (ℓ : Fin L) :
    projLevel s' ℓ = projLevel s ℓ ∨
      ∃ l : ScotLabel P K, (scotLTS P K).Tr (projLevel s ℓ) l (projLevel s' ℓ) := by
  cases lbl with
  | invokeLevel p ℓ₀ op =>
    rcases htr with ⟨hal, _, rfl⟩
    by_cases hll : ℓ = ℓ₀
    · subst hll
      right
      refine ⟨.invoke p op, by simp [projLevel, hal], ?_⟩
      refine ScotState.ext rfl ?_ ?_ (by simp [projLevel])
      · funext q i
        by_cases hqp : q = p
        · subst hqp; simp [projLevel, hal]
        · simp [projLevel, hqp]
      · funext q
        by_cases hqp : q = p
        · subst hqp; simp only [projLevel, Function.update_self, ↓reduceIte]; rfl
        · simp [projLevel, Function.update_of_ne hqp]
    · left
      refine ScotState.ext rfl ?_ ?_ (by simp [projLevel, Function.update_of_ne hll])
      · funext q i
        by_cases hqp : q = p
        · subst hqp; simp [projLevel, hal, Ne.symm hll]
        · simp [projLevel, hqp]
      · funext q
        by_cases hqp : q = p
        · subst hqp; simp [projLevel, hal, Ne.symm hll]
        · simp [projLevel, Function.update_of_ne hqp]
  | allocLevel p ℓ₀ addr =>
    rcases htr with ⟨k, hal, hth, hfree, rfl⟩
    by_cases hll : ℓ = ℓ₀
    · subst hll
      right
      refine ⟨.alloc p addr, k, by simp [projLevel, hal, hth], hfree, ?_⟩
      refine ScotState.ext (by simp [projLevel]) rfl ?_ rfl
      funext q
      by_cases hqp : q = p
      · subst hqp; simp [projLevel, hal]
      · simp [projLevel, Function.update_of_ne hqp]
    · left
      refine ScotState.ext (by simp [projLevel, Function.update_of_ne hll]) rfl ?_ rfl
      funext q
      by_cases hqp : q = p
      · subst hqp; simp [projLevel, hal, Ne.symm hll]
      · simp [projLevel, Function.update_of_ne hqp]
  | stepLevel p =>
    rcases htr with ⟨ℓ₀, hal, hne_idle, hne_alloc, rfl⟩
    obtain ⟨hfr_other, hfr_ret, hfr_nret⟩ := scotStep_frame (projLevel s ℓ₀) p
    have hth_proj : (projLevel s ℓ₀).threads p = s.threads p := by simp [projLevel, hal]
    by_cases hret : ∃ r, s.threads p = .returning r
    · obtain ⟨r, hthp⟩ := hret
      obtain ⟨hdone, hhp_p, hth_p, _⟩ := hfr_ret r (hth_proj.trans hthp)
      by_cases hll : ℓ = ℓ₀
      · subst hll
        right
        refine ⟨.step p, by rw [hth_proj]; exact hne_idle, by rw [hth_proj]; exact hne_alloc, ?_⟩
        simp only [hdone, ↓reduceIte]
        refine ScotState.ext (by simp only [projLevel, Function.update_self]) ?_ ?_
          (by simp only [projLevel, Function.update_self])
        · funext q i
          by_cases hqp : q = p
          · subst hqp
            have h0 : (scotStep (projLevel s ℓ) q).1.hp q i = none := congrFun hhp_p i
            rw [h0]
            simp only [projLevel, Function.update_self, reduceCtorEq, ↓reduceIte]
          · have h0 : (scotStep (projLevel s ℓ) p).1.hp q i = (projLevel s ℓ).hp q i :=
              congrFun (hfr_other q hqp).1 i
            rw [h0]
            simp only [projLevel, Function.update_of_ne hqp]
        · funext q
          by_cases hqp : q = p
          · subst hqp
            rw [hth_p]
            simp only [projLevel, Function.update_self, reduceCtorEq, ↓reduceIte]
          · rw [(hfr_other q hqp).2]
            simp only [projLevel, Function.update_of_ne hqp]
      · left
        simp only [hdone, ↓reduceIte]
        refine ScotState.ext (by simp only [projLevel, Function.update_of_ne hll]) ?_ ?_
          (by simp only [projLevel, Function.update_of_ne hll])
        · funext q i
          by_cases hqp : q = p
          · subst hqp
            simp only [projLevel, Function.update_self, reduceCtorEq, ↓reduceIte, hal,
              Option.some.injEq, Ne.symm hll]
          · simp only [projLevel, Function.update_of_ne hqp]
        · funext q
          by_cases hqp : q = p
          · subst hqp
            simp only [projLevel, Function.update_self, reduceCtorEq, ↓reduceIte, hal,
              Option.some.injEq, Ne.symm hll]
          · simp only [projLevel, Function.update_of_ne hqp]
    · have hnr : ∀ r, s.threads p ≠ .returning r := fun r h => hret ⟨r, h⟩
      obtain ⟨hdone, _⟩ := hfr_nret (fun r h => hnr r (hth_proj.symm.trans h))
      by_cases hll : ℓ = ℓ₀
      · subst hll
        right
        refine ⟨.step p, by rw [hth_proj]; exact hne_idle, by rw [hth_proj]; exact hne_alloc, ?_⟩
        simp only [hdone, Bool.false_eq_true, ↓reduceIte]
        refine ScotState.ext (by simp only [projLevel, Function.update_self]) ?_ ?_
          (by simp only [projLevel, Function.update_self])
        · funext q i
          by_cases hqp : q = p
          · subst hqp
            simp only [projLevel, hal, ↓reduceIte, Function.update_self]
          · have h0 : (scotStep (projLevel s ℓ) p).1.hp q i = (projLevel s ℓ).hp q i :=
              congrFun (hfr_other q hqp).1 i
            rw [h0]
            simp only [projLevel, Function.update_of_ne hqp]
        · funext q
          by_cases hqp : q = p
          · subst hqp
            simp only [projLevel, hal, ↓reduceIte, Function.update_self]
          · rw [(hfr_other q hqp).2]
            simp only [projLevel, Function.update_of_ne hqp]
      · left
        simp only [hdone, Bool.false_eq_true, ↓reduceIte]
        refine ScotState.ext (by simp only [projLevel, Function.update_of_ne hll]) ?_ ?_
          (by simp only [projLevel, Function.update_of_ne hll])
        · funext q i
          by_cases hqp : q = p
          · subst hqp
            simp only [projLevel, hal, Option.some.injEq, Ne.symm hll, ↓reduceIte]
          · simp only [projLevel, Function.update_of_ne hqp]
        · funext q
          by_cases hqp : q = p
          · subst hqp
            simp only [projLevel, hal, Option.some.injEq, Ne.symm hll, ↓reduceIte]
          · simp only [projLevel, Function.update_of_ne hqp]
  | descend p ℓ₁ ℓ₂ op =>
    rcases htr with ⟨hlt, hal, res, hthp, rfl⟩
    have hne12 : ℓ₂ ≠ ℓ₁ := ne_of_lt hlt
    by_cases hl1 : ℓ = ℓ₁
    · subst hl1
      right
      have hth_proj : (projLevel s ℓ).threads p = .returning res := by simp [projLevel, hal, hthp]
      refine ⟨.step p, by rw [hth_proj]; simp, fun k => by rw [hth_proj]; simp, ?_⟩
      have hstep_eq : (scotStep (projLevel s ℓ) p).1 =
          { projLevel s ℓ with
              hp := clearHp (projLevel s ℓ).hp p
              threads := Function.update (projLevel s ℓ).threads p .idle
              history := (projLevel s ℓ).history ++ [.resp p () res] } := by
        rw [scotStep_of_returning hth_proj]
      rw [hstep_eq]
      refine ScotState.ext rfl ?_ ?_ ?_
      · funext q i
        by_cases hqp : q = p
        · subst hqp; simp [projLevel, hne12]
        · simp [projLevel, hqp]
      · funext q
        by_cases hqp : q = p
        · subst hqp; simp [projLevel, hne12]
        · simp [projLevel, Function.update_of_ne hqp]
      · simp [projLevel, Function.update_of_ne hne12.symm]
    · by_cases hl2 : ℓ = ℓ₂
      · subst hl2
        right
        refine ⟨.invoke p op, by simp [projLevel, hal, Ne.symm hl1], ?_⟩
        refine ScotState.ext rfl ?_ ?_ (by simp [projLevel, Function.update_of_ne hne12])
        · funext q i
          by_cases hqp : q = p
          · subst hqp; simp [projLevel, hal, Ne.symm hl1]
          · simp [projLevel, hqp]
        · funext q
          by_cases hqp : q = p
          · subst hqp; simp only [projLevel, Function.update_self, ↓reduceIte]; rfl
          · simp [projLevel, Function.update_of_ne hqp]
      · left
        refine ScotState.ext rfl ?_ ?_
          (by simp [projLevel, Function.update_of_ne hl2, Function.update_of_ne hl1])
        · funext q i
          by_cases hqp : q = p
          · subst hqp; simp [projLevel, hal, Ne.symm hl1, Ne.symm hl2]
          · simp [projLevel, hqp]
        · funext q
          by_cases hqp : q = p
          · subst hqp; simp [projLevel, hal, Ne.symm hl1, Ne.symm hl2]
          · simp [projLevel, Function.update_of_ne hqp]
  | reclaimLevel ℓ₀ addr =>
    rcases htr with ⟨hret, hunprot, rfl⟩
    by_cases hll : ℓ = ℓ₀
    · subst hll
      right
      refine ⟨.reclaim addr, hret, ?_, ?_⟩
      · rintro ⟨q, i, hq⟩
        dsimp only [projLevel] at hq
        split_ifs at hq with hql
        exact hunprot q i hql hq
      · exact ScotState.ext (by simp [projLevel]) rfl rfl rfl
    · left
      exact ScotState.ext (by simp [projLevel, Function.update_of_ne hll]) rfl rfl rfl

/-- **Level-projection simulation**: every reachable state of `scotSkipListLTS` projects on every
level `ℓ : Fin L` to a reachable state of `scotLTS P K`. -/
theorem scotSkipList_level_canReach {L : ℕ} {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : SkipListState L P K}
    (hreach : (scotSkipListLTS L P K).CanReach (skipListInit L P K) s) (ℓ : Fin L) :
    (scotLTS P K).CanReach (scotInit P K) (projLevel s ℓ) := by
  obtain ⟨μs, hmtr⟩ := hreach
  have hinit : projLevel (skipListInit L P K) ℓ = scotInit P K := by
    refine ScotState.ext rfl (by funext _ _; simp [projLevel, skipListInit])
      (by funext _; simp [projLevel, skipListInit]) rfl
  have hbase : (scotLTS P K).CanReach (scotInit P K) (projLevel (skipListInit L P K) ℓ) := by
    rw [hinit]; exact ⟨[], LTS.MTr.refl⟩
  have go : ∀ {s₁ s₂ : SkipListState L P K} {tr},
      (scotSkipListLTS L P K).MTr s₁ tr s₂ →
      (scotLTS P K).CanReach (scotInit P K) (projLevel s₁ ℓ) →
      (scotLTS P K).CanReach (scotInit P K) (projLevel s₂ ℓ) := by
    intro s₁ s₂ tr hm
    induction hm with
    | refl => exact id
    | stepL htr _ ih =>
      intro hinv
      apply ih
      rcases projLevel_step htr ℓ with heq | ⟨l, hstep⟩
      · rw [heq]; exact hinv
      · obtain ⟨t, ht⟩ := hinv
        exact ⟨t ++ [l], LTS.MTr.stepR _ ht hstep⟩
  exact go hmtr hbase

/-- **SCOT memory safety for the `L`-level skip list** (`main.tex:423, 446`):
In every reachable state of `scotSkipListLTS`, every `(level, addr)` dereferenced by any thread
targets a `.live` or `.retired` slot (`HeapSlot.IsLiveOrRetired`), never `.freed` or `.unallocated`,
across arbitrary concurrent multi-level operations, top-down descents, reclamation, and ABA
recycling. -/
theorem scotSkipList_memory_safe {L : ℕ} {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : SkipListState L P K}
    (hreach : (scotSkipListLTS L P K).CanReach (skipListInit L P K) s)
    (p : P) {la : Fin L × ℕ} (hderef : la ∈ SkipListDerefAddrs s p) :
    (s.levels la.1 la.2).IsLiveOrRetired := by
  unfold SkipListDerefAddrs at hderef
  cases hal : s.activeLevel p with
  | none => rw [hal] at hderef; exact False.elim hderef
  | some ℓ =>
    rw [hal] at hderef
    rcases hderef with ⟨hl, ha⟩
    rw [hl]
    exact scotHarris_memory_safe (scotSkipList_level_canReach hreach ℓ) p ha

/-- **SCOT bounded unreclaimed memory for the `L`-level skip list** (`main.tex:423, 446`):
Across all `L` levels simultaneously (independent of skip-list height `L`), at most
`4 * Fintype.card P` level-node pairs `(ℓ, a)` are pinned by hazard pointers; every retired node
outside that finite set is immediately eligible for `.reclaimLevel ℓ a`. -/
theorem scotSkipList_bounded_limbo {L : ℕ} {P K : Type u} [DecidableEq P] [Fintype P]
    [LinearOrder K] (s : SkipListState L P K) :
    ∃ blocked : Finset (Fin L × ℕ), blocked.card ≤ 4 * Fintype.card P ∧
      ∀ ℓ a, (∃ nd, (s.levels ℓ a).status = .retired nd) → (ℓ, a) ∉ blocked →
        ∃ s', (scotSkipListLTS L P K).Tr s (.reclaimLevel ℓ a) s' := by
  refine ⟨indexedProtectedFinset s.activeLevel s.hp,
    card_indexedProtectedFinset_le s.activeLevel s.hp, fun ℓ a hret hnot => ?_⟩
  refine ⟨_, hret, ?_, rfl⟩
  intro p i hal hhp
  exact hnot ((mem_indexedProtectedFinset s.activeLevel s.hp ℓ a).2 ⟨p, i, hal, hhp⟩)

/-- **Per-level linearizability of the `L`-level SCOT skip list** (`main.tex:423, 446`):
In every reachable state of `scotSkipListLTS`, every level `ℓ : Fin L` (in particular, the bottom
level `0` when `0 < L`) maintains a concurrent history linearizable with respect to
`setSeqSpec P K`. -/
theorem scotSkipList_level_linearizable {L : ℕ} {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : SkipListState L P K}
    (hreach : (scotSkipListLTS L P K).CanReach (skipListInit L P K) s) (ℓ : Fin L) :
    IsLinearizable (fun _ : Unit => setSeqSpec P K) (s.levelHistory ℓ) :=
  scotHarris_isLinearizable (scotSkipList_level_canReach hreach ℓ)

/-! ### Non-Vacuity Witness (Multi-Level Skip List) -/

private theorem slStepReach {S L : Type u} {lts : LTS S L} {s₀ s₁ : S}
    (hreach : lts.CanReach s₀ s₁) (lbl : L) (s₂ : S) (hstep : lts.Tr s₁ lbl s₂) :
    lts.CanReach s₀ s₂ :=
  let ⟨tr, hmtr⟩ := hreach
  ⟨tr ++ [lbl], LTS.MTr.stepR _ hmtr hstep⟩

private def slMkHeap (h0 h1 : HeapSlot ℕ) : ℕ → HeapSlot ℕ
  | 0 => h0
  | 1 => h1
  | _ => { status := .unallocated, ver := 0 }

private def slMkFin2 {α : Type u} (v0 v1 : α) : Fin 2 → α
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1

private def slMkHp4 (a0 a1 a2 a3 : Option ℕ) : Fin 4 → Option ℕ
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

private theorem slEqFin2Heap {f g : Fin 2 → ℕ → HeapSlot ℕ}
    (h00 : f 0 0 = g 0 0) (h01 : f 0 1 = g 0 1) (h02 : ∀ n, f 0 (n + 2) = g 0 (n + 2))
    (h10 : f 1 0 = g 1 0) (h11 : f 1 1 = g 1 1) (h12 : ∀ n, f 1 (n + 2) = g 1 (n + 2)) :
    f = g := by
  funext b a
  fin_cases b
  · cases a with
    | zero => exact h00
    | succ n => cases n with | zero => exact h01 | succ m => exact h02 m
  · cases a with
    | zero => exact h10
    | succ n => cases n with | zero => exact h11 | succ m => exact h12 m

private theorem slEqFin2Hp4 {f g : Fin 2 → Fin 4 → Option ℕ}
    (h : ∀ (p : Fin 2) (i : Fin 4), f p i = g p i) : f = g := by
  funext p i; exact h p i

/-- **Non-vacuity witness for `scotSkipListLTS`** (`L = 2`, `P = Fin 2`, `K = ℕ`):
there exists a reachable 2-level skip-list configuration reached via a genuine top-down level
descent (`descend 0 1 0`) from upper level `1` to bottom level `0`, where level `0` holds a live
inserted node `5` at address `1` actively dereferenced by thread `1` while thread `0` has returned
from both levels, confirming joint non-vacuity of `scotSkipList_memory_safe` and
`scotSkipList_level_linearizable`. -/
theorem scotSkipList_nonvacuity :
    ∃ s : SkipListState 2 (Fin 2) ℕ,
      (scotSkipListLTS 2 (Fin 2) ℕ).CanReach (skipListInit 2 (Fin 2) ℕ) s ∧
      (s.levelHistory 1).length = 2 ∧
      (∃ nd, (s.levels 0 1).status = .live nd ∧ nd.key = some 5) ∧
      ((0 : Fin 2), 1) ∈ SkipListDerefAddrs s 1 ∧
      (∀ ℓ : Fin 2, IsLinearizable (fun _ : Unit => setSeqSpec (Fin 2) ℕ) (s.levelHistory ℓ)) := by
  let hd0 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.null⟩, ver := 0 }
  let hd1 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 1)⟩, ver := 0 }
  let un0 : HeapSlot ℕ := { status := .unallocated, ver := 0 }
  let n5_a : HeapSlot ℕ := { status := .live ⟨some 5, MarkedPtr.null⟩, ver := 1 }
  let hpE := slMkHp4 none none none none
  let empL := slMkHeap hd0 un0
  let mkS (l0 l1 : ℕ → HeapSlot ℕ) (hp0_ hp1_ : Fin 4 → Option ℕ)
      (al0 al1 : Option (Fin 2)) (t0 t1 : ScotPhase ℕ)
      (h0 h1 : History (Fin 2) (fun _ : Unit => SetOp ℕ) (fun _ : Unit => Bool)) :
      SkipListState 2 (Fin 2) ℕ :=
    ⟨slMkFin2 l0 l1, slMkFin2 hp0_ hp1_, slMkFin2 al0 al1, slMkFin2 t0 t1, slMkFin2 h0 h1⟩
  have slStep {s₁ : SkipListState 2 (Fin 2) ℕ} (s₂ : SkipListState 2 (Fin 2) ℕ) (ℓ p : Fin 2)
      (hr : (scotSkipListLTS 2 (Fin 2) ℕ).CanReach (skipListInit 2 (Fin 2) ℕ) s₁)
      (hal : s₁.activeLevel p = some ℓ) (hni : s₁.threads p ≠ .idle)
      (hna : ∀ k, s₁.threads p ≠ .insertAlloc k)
      (h1 : s₂.levels = Function.update s₁.levels ℓ (scotStep (projLevel s₁ ℓ) p).1.heap)
      (h2 : s₂.hp = Function.update s₁.hp p ((scotStep (projLevel s₁ ℓ) p).1.hp p))
      (h3 : s₂.activeLevel = if (scotStep (projLevel s₁ ℓ) p).2 then
          Function.update s₁.activeLevel p none else s₁.activeLevel)
      (h4 : s₂.threads = Function.update s₁.threads p ((scotStep (projLevel s₁ ℓ) p).1.threads p))
      (h5 : s₂.levelHistory =
          Function.update s₁.levelHistory ℓ (scotStep (projLevel s₁ ℓ) p).1.history) :
      (scotSkipListLTS 2 (Fin 2) ℕ).CanReach (skipListInit 2 (Fin 2) ℕ) s₂ :=
    slStepReach hr (.stepLevel p) s₂ ⟨ℓ, hal, hni, hna, SkipListState.ext h1 h2 h3 h4 h5⟩
  have hInit : mkS empL empL hpE hpE none none .idle .idle [] [] = skipListInit 2 (Fin 2) ℕ :=
    SkipListState.ext
      (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
      (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
      (funext fun p => by fin_cases p <;> rfl)
      (funext fun p => by fin_cases p <;> rfl)
      (funext fun ℓ => by fin_cases ℓ <;> rfl)
  have r0 : (scotSkipListLTS 2 (Fin 2) ℕ).CanReach (skipListInit 2 (Fin 2) ℕ)
      (mkS empL empL hpE hpE none none .idle .idle [] []) :=
    hInit ▸ ⟨[], LTS.MTr.refl⟩
  -- Phase 1: thread 0 searches level `1` (misses), then descends `1 → 0` for `Insert 5`.
  let H1a : History (Fin 2) (fun _ : Unit => SetOp ℕ) (fun _ : Unit => Bool) :=
    [.inv 0 () (.search 5)]
  let s1 := mkS empL empL hpE hpE (some 1) none (.findStart (.search 5)) .idle [] H1a
  have r1 := slStepReach r0 (.invokeLevel 0 1 (.search 5)) s1 ⟨rfl, rfl, SkipListState.ext rfl
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
    (funext fun p => by fin_cases p <;> rfl) (funext fun p => by fin_cases p <;> rfl)
    (funext fun ℓ => by fin_cases ℓ <;> rfl)⟩
  let s2 := mkS empL empL (slMkHp4 none (some 0) none none) hpE (some 1) none
    (.findAtHead (.search 5)) .idle [] H1a
  have r2 := slStep s2 1 0 r1 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  let s3 := mkS empL empL (slMkHp4 none (some 0) none none) hpE (some 1) none
    (.findAtHeadVal (.search 5) MarkedPtr.null) .idle [] H1a
  have r3 := slStep s3 1 0 r2 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  let s4 := mkS empL empL (slMkHp4 none none (some 0) none) hpE (some 1) none
    (.findAfterLoop (.search 5) 0 none none MarkedPtr.null) .idle [] H1a
  have r4 := slStep s4 1 0 r3 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  let s5 := mkS empL empL hpE hpE (some 1) none (.returning false) .idle [] H1a
  have r5 := slStep s5 1 0 r4 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  let H1b := H1a ++ [.resp 0 () false]
  let H0a : History (Fin 2) (fun _ : Unit => SetOp ℕ) (fun _ : Unit => Bool) :=
    [.inv 0 () (.insert 5)]
  let s6 := mkS empL empL hpE hpE (some 0) none (.insertAlloc 5) .idle H0a H1b
  have r6 := slStepReach r5 (.descend 0 1 0 (.insert 5)) s6 ⟨by decide, rfl, false, rfl,
    SkipListState.ext rfl (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
      (funext fun p => by fin_cases p <;> rfl) (funext fun p => by fin_cases p <;> rfl)
      (funext fun ℓ => by fin_cases ℓ <;> rfl)⟩
  -- Phase 2: thread 0 inserts `5` at bottom level `0`.
  let s7 := mkS (slMkHeap hd0 n5_a) empL hpE hpE (some 0) none (.findStart (.insert 5 1)) .idle
    H0a H1b
  have r7 := slStepReach r6 (.allocLevel 0 0 1) s7 ⟨5, rfl, rfl, Or.inl rfl, SkipListState.ext
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl)) rfl rfl
    (funext fun p => by fin_cases p <;> rfl) rfl⟩
  let s8 := mkS (slMkHeap hd0 n5_a) empL (slMkHp4 none (some 0) none none) hpE (some 0) none
    (.findAtHead (.insert 5 1)) .idle H0a H1b
  have r8 := slStep s8 0 0 r7 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  let s9 := mkS (slMkHeap hd0 n5_a) empL (slMkHp4 none (some 0) none none) hpE (some 0) none
    (.findAtHeadVal (.insert 5 1) MarkedPtr.null) .idle H0a H1b
  have r9 := slStep s9 0 0 r8 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  let s10 := mkS (slMkHeap hd0 n5_a) empL (slMkHp4 none none (some 0) none) hpE (some 0) none
    (.findAfterLoop (.insert 5 1) 0 none none MarkedPtr.null) .idle H0a H1b
  have r10 := slStep s10 0 0 r9 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  let s11 := mkS (slMkHeap hd0 n5_a) empL (slMkHp4 none none (some 0) none) hpE (some 0) none
    (.insertCAS 5 1 0 none) .idle H0a H1b
  have r11 := slStep s11 0 0 r10 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  let s12 := mkS (slMkHeap hd1 n5_a) empL hpE hpE (some 0) none (.returning true) .idle H0a H1b
  have r12 := slStep s12 0 0 r11 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  let H0b := H0a ++ [.resp 0 () true]
  let s13 := mkS (slMkHeap hd1 n5_a) empL hpE hpE none none .idle .idle H0b H1b
  have r13 := slStep s13 0 0 r12 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
    (funext fun p => by fin_cases p <;> rfl) (funext fun p => by fin_cases p <;> rfl)
    (funext fun ℓ => by fin_cases ℓ <;> rfl)
  -- Phase 3: thread 1 searches bottom level `0` and actively dereferences `(0, 1)`.
  let H0c := H0b ++ [.inv 1 () (.search 5)]
  let s14 := mkS (slMkHeap hd1 n5_a) empL hpE hpE none (some 0) .idle (.findStart (.search 5))
    H0c H1b
  have r14 := slStepReach r13 (.invokeLevel 1 0 (.search 5)) s14 ⟨rfl, rfl, SkipListState.ext rfl
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
    (funext fun p => by fin_cases p <;> rfl) (funext fun p => by fin_cases p <;> rfl)
    (funext fun ℓ => by fin_cases ℓ <;> rfl)⟩
  let s15 := mkS (slMkHeap hd1 n5_a) empL hpE (slMkHp4 none (some 0) none none) none (some 0)
    .idle (.findAtHead (.search 5)) H0c H1b
  have r15 := slStep s15 0 1 r14 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  let s16 := mkS (slMkHeap hd1 n5_a) empL hpE (slMkHp4 (some 1) (some 0) none none) none (some 0)
    .idle (.findAtHeadVal (.search 5) (MarkedPtr.unmarked (some 1))) H0c H1b
  have r16 := slStep s16 0 1 r15 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  let s17 := mkS (slMkHeap hd1 n5_a) empL hpE (slMkHp4 (some 1) (some 1) (some 0) (some 1)) none
    (some 0) .idle (.findProtectRead (.search 5) 0 1 1) H0c H1b
  have r17 := slStep s17 0 1 r16 rfl (fun h => by cases h) (fun _ h => by cases h)
    (slEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (slEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) (funext fun ℓ => by fin_cases ℓ <;> rfl)
  have hth17 : (projLevel s17 0).threads 1 = .findProtectRead (.search 5) 0 1 1 := rfl
  exact ⟨s17, r17, rfl, ⟨⟨some 5, MarkedPtr.null⟩, rfl, rfl⟩,
    ⟨rfl, by rw [DerefAddrs_of_findProtectRead hth17]; simp⟩,
    fun ℓ => scotSkipList_level_linearizable r17 ℓ⟩

end Papers.arxiv_2504_06254
