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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

/-!
# Hazard Pointer Robustness and Ascending Duplication Ordering

Formalizes the hazard pointer (HP) reservation model, bounded unreclaimed memory (robustness
property (A)), and the ascending index-order requirement for `hp.duplicate` from
`arXiv:2504.06254` (§1, `main.tex:126, 135`; §2.2, `main.tex:153-156`; §4.2,
`main.tex:334-337, 361-362, 368, 395-398`).

## Main definitions

* `Papers.arxiv_2504_06254.HpTable`, `Papers.arxiv_2504_06254.IsProtected`,
  `Papers.arxiv_2504_06254.protectedFinset`: per-thread `K`-slot hazard pointer tables and the
  set of currently protected node addresses.
* `Papers.arxiv_2504_06254.ScotHpIdx`, `hp0`, `hp1`, `hp2`, `hp3`: the four hazard pointer
  indices used by SCOT for Harris' linked list (`main.tex:395-398`).
* `Papers.arxiv_2504_06254.DupScanState`, `Papers.arxiv_2504_06254.DupScanLabel`,
  `Papers.arxiv_2504_06254.dupScanLTS`: fine-grained concurrent `Cslib.LTS` modeling a mutator
  duplicating and overwriting a hazard pointer slot concurrently with an ascending reclaimer scan.

## Main results

* `Papers.arxiv_2504_06254.card_protectedFinset_le`,
  `Papers.arxiv_2504_06254.card_pinned_retired_le`: with `K` hazard pointers per thread across
  finitely many threads `P`, at most `K * Fintype.card P` retired nodes can be pinned from
  reclamation at any time (robustness property (A)).
* `Papers.arxiv_2504_06254.ascending_duplicate_scan_safe`: duplicating from a strictly lower HP
  index (`src.val < dst.val`) guarantees that an ascending reclaimer scan never misses the
  protected pointer `x`.
* `Papers.arxiv_2504_06254.descending_duplicate_scan_race`: duplicating from a strictly higher
  HP index (`dst.val < src.val`) admits a concrete reachable execution where `x` is continuously
  protected in every state yet missed by the ascending scan.
* `Papers.arxiv_2504_06254.scot_duplicate_indices_strictly_ascending`: all three `hp.duplicate`
  calls in SCOT's `Do_Find` (`main.tex:361-362, 368`) satisfy `src.val < dst.val`.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib

universe u

/-! ### Hazard Pointer Tables and Bounded Unreclaimed Memory (Robustness) -/

/-- A hazard pointer reservation table for process set `P` with `K` hazard pointer slots per
thread (`main.tex:153-156`). -/
abbrev HpTable (P : Type u) (K : ℕ) := P → Fin K → Option ℕ

/-- Node address `addr` is protected (reserved) in hazard pointer table `hp` if some thread `p`
holds `some addr` in some slot `i : Fin K`. -/
@[expose]
def IsProtected {P : Type u} {K : ℕ} (hp : HpTable P K) (addr : ℕ) : Prop :=
  ∃ (p : P) (i : Fin K), hp p i = some addr

/-- The finite set of all node addresses currently reserved across all threads in `hp`. -/
def protectedFinset {P : Type u} {K : ℕ} [Fintype P] (hp : HpTable P K) : Finset ℕ :=
  (Finset.univ : Finset (P × Fin K)).biUnion fun pi => (hp pi.1 pi.2).toFinset

/-- Characterization of membership in `protectedFinset`. -/
theorem mem_protectedFinset_iff {P : Type u} {K : ℕ} [Fintype P]
    (hp : HpTable P K) (addr : ℕ) :
    addr ∈ protectedFinset hp ↔ IsProtected hp addr := by
  simp only [protectedFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
    Option.mem_def, Prod.exists, IsProtected]

/-- **Robustness (Property A) bound** (`main.tex:126, 135, 156`): with `K` hazard pointers per
thread over finitely many threads `P`, at most `K * Fintype.card P` distinct addresses are
protected at any time. -/
theorem card_protectedFinset_le {P : Type u} {K : ℕ} [Fintype P] (hp : HpTable P K) :
    (protectedFinset hp).card ≤ K * Fintype.card P := by
  calc
    (protectedFinset hp).card
        ≤ ∑ pi : P × Fin K, (hp pi.1 pi.2).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _pi : P × Fin K, 1 := by
        refine Finset.sum_le_sum fun pi _ => ?_
        cases hp pi.1 pi.2 <;> simp
    _ = (Finset.univ : Finset (P × Fin K)).card := by simp
    _ = K * Fintype.card P := by
        simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- For any finite retired limbo set `retired`, at most `K * Fintype.card P` retired nodes are
pinned by hazard pointers and therefore blocked from reclamation (`main.tex:135, 156`). -/
theorem card_pinned_retired_le {P : Type u} {K : ℕ} [Fintype P]
    (hp : HpTable P K) (retired : Finset ℕ) :
    (retired.filter fun a => a ∈ protectedFinset hp).card ≤ K * Fintype.card P :=
  (Finset.card_le_card fun _ ha => (Finset.mem_filter.mp ha).2).trans (card_protectedFinset_le hp)

/-! ### SCOT Hazard Pointer Indices for Harris' List (`main.tex:395-398`) -/

/-- The four hazard pointer slot indices used by SCOT for Harris' list (`main.tex:395-398`). -/
abbrev ScotHpIdx := Fin 4

/-- `Hp0 = 0`: protects `next` (`main.tex:395`). -/
@[expose]
def hp0 : ScotHpIdx := ⟨0, by omega⟩

/-- `Hp1 = 1`: protects `curr` (`main.tex:396`). -/
@[expose]
def hp1 : ScotHpIdx := ⟨1, by omega⟩

/-- `Hp2 = 2`: protects the last safe node `prev` (`main.tex:397`). -/
@[expose]
def hp2 : ScotHpIdx := ⟨2, by omega⟩

/-- `Hp3 = 3`: protects the first unsafe node `prev_next` to prevent ABA (`main.tex:398`). -/
@[expose]
def hp3 : ScotHpIdx := ⟨3, by omega⟩

/-- All three `hp.duplicate` calls in Figure 4 (`alg:scotlist`, `main.tex:361-362, 368`) copy
from a strictly lower hazard pointer index to a strictly higher index. -/
theorem scot_duplicate_indices_strictly_ascending :
    hp1.val < hp2.val ∧ hp0.val < hp3.val ∧ hp0.val < hp1.val := by
  decide

/-! ### Ascending HP Duplication vs Concurrent Ascending Scan (`main.tex:337`) -/

/-- Mutator execution stage when transferring a hazard pointer via `hp.duplicate(src, dst)`
followed by overwriting `src` (`main.tex:337`). -/
inductive DupStage where
  /-- Initial state: `slots src = some x` before duplication. -/
  | initial
  /-- After `hp.duplicate(src, dst)`: both `src` and `dst` hold `some x`. -/
  | duplicated
  /-- After overwriting `src` with a new value `y`: only `dst` still holds `some x`. -/
  | overwritten
  deriving @[expose] DecidableEq

/-- Joint state of a mutator thread performing `hp.duplicate(src, dst)` + `overwrite(src, y)`
concurrently with a reclaimer scanning slots `0, 1, ..., K - 1` in ascending order
(`main.tex:337`). -/
@[ext]
structure DupScanState (K : ℕ) where
  /-- Current values of the thread's `K` hazard pointer slots. -/
  slots : Fin K → Option ℕ
  /-- Current stage of the mutator's duplicate-then-overwrite sequence. -/
  stage : DupStage
  /-- Next hazard pointer index to be read by the ascending reclaimer scan (`0 ≤ scanIdx ≤ K`). -/
  scanIdx : ℕ
  /-- Set of node addresses observed so far by the reclaimer scan. -/
  seen : Finset ℕ

/-- Transition labels for the concurrent `hp.duplicate` / ascending-scan LTS. -/
inductive DupScanLabel where
  /-- Mutator executes `hp.duplicate(src, dst)`. -/
  | dup
  /-- Mutator overwrites slot `src` with `y`. -/
  | overwrite
  /-- Reclaimer scans slot `scanIdx` and advances `scanIdx` by `1`. -/
  | scan
  deriving @[expose] DecidableEq

/-- Initial configuration of the concurrent `hp.duplicate` / ascending-scan LTS. -/
@[expose]
def dupScanInit {K : ℕ} (initSlots : Fin K → Option ℕ) : DupScanState K where
  slots := initSlots
  stage := .initial
  scanIdx := 0
  seen := ∅

/-- Fine-grained concurrent LTS modeling `hp.duplicate(src, dst)` followed by overwriting `src`
interleaved arbitrarily with an ascending reclaimer scan of indices `0, ..., K - 1`
(`main.tex:337`). -/
@[expose]
def dupScanLTS (K : ℕ) (src dst : Fin K) (y : Option ℕ) : LTS (DupScanState K) DupScanLabel where
  Tr s lbl s' :=
    match lbl with
    | .dup =>
      s.stage = .initial ∧
        s' = { s with
          slots := Function.update s.slots dst (s.slots src)
          stage := .duplicated }
    | .overwrite =>
      s.stage = .duplicated ∧
        s' = { s with
          slots := Function.update s.slots src y
          stage := .overwritten }
    | .scan =>
      ∃ h : s.scanIdx < K,
        s' = { s with
          scanIdx := s.scanIdx + 1
          seen := match s.slots ⟨s.scanIdx, h⟩ with
            | some a => insert a s.seen
            | none => s.seen }

private def DupScanInv {K : ℕ} (src dst : Fin K) (x : ℕ) (s : DupScanState K) : Prop :=
  s.scanIdx ≤ K ∧
  (s.stage = .initial → s.slots src = some x) ∧
  (s.stage = .duplicated → s.slots src = some x ∧ s.slots dst = some x) ∧
  (s.stage = .overwritten → s.slots dst = some x) ∧
  (x ∈ s.seen ∨
    (s.stage = .initial ∧ s.scanIdx ≤ src.val) ∨
    (s.stage = .duplicated ∧ s.scanIdx ≤ dst.val) ∨
    (s.stage = .overwritten ∧ s.scanIdx ≤ dst.val))

private theorem dupScanInv_preserved {K : ℕ} {src dst : Fin K} {x : ℕ} {y : Option ℕ}
    (hlt : src.val < dst.val) {s s' : DupScanState K} {lbl : DupScanLabel}
    (hinv : DupScanInv src dst x s) (htr : (dupScanLTS K src dst y).Tr s lbl s') :
    DupScanInv src dst x s' := by
  obtain ⟨hleK, hini, hdup, hov, hcov⟩ := hinv
  have hne : src ≠ dst := fun h => by subst h; omega
  cases lbl with
  | dup =>
    obtain ⟨hst, rfl⟩ := htr
    have hsrc : s.slots src = some x := hini hst
    refine ⟨hleK, by simp, ?_, by simp, ?_⟩
    · intro _
      exact ⟨by simp [Function.update_of_ne hne, hsrc], by simp [Function.update_self, hsrc]⟩
    · rcases hcov with hseen | ⟨_, hle⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · exact Or.inl hseen
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega⟩))
      · rw [hst] at hbad; cases hbad
      · rw [hst] at hbad; cases hbad
  | overwrite =>
    obtain ⟨hst, rfl⟩ := htr
    obtain ⟨_, hdst⟩ := hdup hst
    refine ⟨hleK, by simp, by simp, ?_, ?_⟩
    · intro _
      simp [Function.update_of_ne hne.symm, hdst]
    · rcases hcov with hseen | ⟨hbad, _⟩ | ⟨_, hle⟩ | ⟨hbad, _⟩
      · exact Or.inl hseen
      · rw [hst] at hbad; cases hbad
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hle⟩))
      · rw [hst] at hbad; cases hbad
  | scan =>
    obtain ⟨hidx, rfl⟩ := htr
    refine ⟨by dsimp only; omega, hini, hdup, hov, ?_⟩
    rcases hcov with hseen | ⟨hst, hle⟩ | ⟨hst, hle⟩ | ⟨hst, hle⟩
    · left
      cases s.slots ⟨s.scanIdx, hidx⟩ with
      | none => exact hseen
      | some a => exact Finset.mem_insert_of_mem hseen
    · by_cases heq : s.scanIdx = src.val
      · left
        have hfin : (⟨s.scanIdx, hidx⟩ : Fin K) = src := Fin.ext heq
        rw [hfin, hini hst]
        exact Finset.mem_insert_self x s.seen
      · exact Or.inr (Or.inl ⟨hst, by dsimp only; omega⟩)
    · by_cases heq : s.scanIdx = dst.val
      · left
        have hfin : (⟨s.scanIdx, hidx⟩ : Fin K) = dst := Fin.ext heq
        rw [hfin, (hdup hst).2]
        exact Finset.mem_insert_self x s.seen
      · exact Or.inr (Or.inr (Or.inl ⟨hst, by dsimp only; omega⟩))
    · by_cases heq : s.scanIdx = dst.val
      · left
        have hfin : (⟨s.scanIdx, hidx⟩ : Fin K) = dst := Fin.ext heq
        rw [hfin, hov hst]
        exact Finset.mem_insert_self x s.seen
      · exact Or.inr (Or.inr (Or.inr ⟨hst, by dsimp only; omega⟩))

/-- **Ascending `hp.duplicate` scan safety** (`main.tex:337`): if `src.val < dst.val`, then in
every reachable state where the ascending reclaimer scan has finished (`s.scanIdx = K`), the
reclaimer necessarily observed `x` (`x ∈ s.seen`). -/
theorem ascending_duplicate_scan_safe {K : ℕ} {src dst : Fin K} {x : ℕ} {y : Option ℕ}
    {initSlots : Fin K → Option ℕ}
    (hlt : src.val < dst.val) (hinit : initSlots src = some x)
    {s : DupScanState K} (hreach : (dupScanLTS K src dst y).CanReach (dupScanInit initSlots) s)
    (hdone : s.scanIdx = K) :
    x ∈ s.seen := by
  obtain ⟨μs, hmtr⟩ := hreach
  have hinv0 : DupScanInv src dst x (dupScanInit initSlots) :=
    ⟨Nat.zero_le K, fun _ => hinit, by simp [dupScanInit], by simp [dupScanInit],
      Or.inr (Or.inl ⟨rfl, Nat.zero_le _⟩)⟩
  have hinvS : DupScanInv src dst x s :=
    LTS.mtrInv_of_trInv (fun _ _ _ htr hinv => dupScanInv_preserved hlt hinv htr)
      (dupScanInit initSlots) μs s hmtr hinv0
  obtain ⟨_, _, _, _, hcov⟩ := hinvS
  rcases hcov with hseen | ⟨_, hle⟩ | ⟨_, hle⟩ | ⟨_, hle⟩
  · exact hseen
  · exfalso; have := src.isLt; omega
  · exfalso; have := dst.isLt; omega
  · exfalso; have := dst.isLt; omega

private theorem scan_steps_reach {K : ℕ} {src dst : Fin K} {y : Option ℕ}
    (slots : Fin K → Option ℕ) (stage : DupStage) (x : ℕ)
    {a b : ℕ} (hab : a ≤ b) (hbK : b ≤ K)
    (havoid : ∀ i : Fin K, a ≤ i.val → i.val < b → slots i ≠ some x)
    (seen₀ : Finset ℕ) (hnot : x ∉ seen₀) :
    ∃ seen₁ : Finset ℕ, x ∉ seen₁ ∧
      (dupScanLTS K src dst y).CanReach ⟨slots, stage, a, seen₀⟩ ⟨slots, stage, b, seen₁⟩ := by
  induction b, hab using Nat.le_induction with
  | base =>
    exact ⟨seen₀, hnot, LTS.CanReach.refl _ _⟩
  | succ m ham ih =>
    obtain ⟨seen_m, hnot_m, hreach_m⟩ :=
      ih (by omega) (fun i hi₁ hi₂ => havoid i hi₁ (Nat.lt_succ_of_lt hi₂))
    have hmK : m < K := by omega
    let seen' := match slots ⟨m, hmK⟩ with
      | some v => insert v seen_m
      | none => seen_m
    have htr : (dupScanLTS K src dst y).Tr
        ⟨slots, stage, m, seen_m⟩ .scan ⟨slots, stage, m + 1, seen'⟩ :=
      ⟨hmK, rfl⟩
    have hnot' : x ∉ seen' := by
      dsimp only [seen']
      cases hval : slots ⟨m, hmK⟩ with
      | none => exact hnot_m
      | some v =>
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem_m
        · exact havoid ⟨m, hmK⟩ ham (Nat.lt_succ_self m) hval
        · exact hnot_m hmem_m
    obtain ⟨μs, hmtr⟩ := hreach_m
    refine ⟨seen', hnot', μs ++ [.scan],
      (LTS.MTr.append_iff _).mpr ⟨_, hmtr, LTS.MTr.single _ htr⟩⟩

/-- **Descending `hp.duplicate` race counterexample** (`main.tex:337`): if `dst.val < src.val`
and `src` is overwritten with `y ≠ some x`, then there exists a reachable execution completing
the ascending scan (`s.scanIdx = K`) in which `x` is still held in `slots dst = some x` (and was
held in `src` or `dst` at every step) yet **`x ∉ s.seen`**. -/
theorem descending_duplicate_scan_race {K : ℕ} {src dst : Fin K} {x : ℕ} {y : Option ℕ}
    {initSlots : Fin K → Option ℕ}
    (hlt : dst.val < src.val)
    (hinit : initSlots src = some x)
    (hother : ∀ i : Fin K, i ≠ src → initSlots i ≠ some x)
    (hy : y ≠ some x) :
    ∃ s : DupScanState K,
      (dupScanLTS K src dst y).CanReach (dupScanInit initSlots) s ∧
      s.scanIdx = K ∧ s.slots dst = some x ∧ x ∉ s.seen := by
  have hne : src ≠ dst := fun h => by subst h; omega
  -- Phase 1: reclaimer scans indices `0 .. dst.val` before `dup`.
  obtain ⟨seen₁, hnot₁, hreach₁⟩ :=
    scan_steps_reach (K := K) (src := src) (dst := dst) (y := y)
      initSlots .initial x (Nat.zero_le (dst.val + 1)) (Nat.succ_le_of_lt dst.isLt)
      (fun i _ hi_lt => hother i fun heq => by subst heq; omega)
      ∅ (Finset.notMem_empty x)
  -- Phase 2: mutator executes `dup` then `overwrite`.
  let slots₁ := Function.update initSlots dst (initSlots src)
  let slots₂ := Function.update slots₁ src y
  have htr_dup : (dupScanLTS K src dst y).Tr
      ⟨initSlots, .initial, dst.val + 1, seen₁⟩ .dup
      ⟨slots₁, .duplicated, dst.val + 1, seen₁⟩ := ⟨rfl, rfl⟩
  have htr_ov : (dupScanLTS K src dst y).Tr
      ⟨slots₁, .duplicated, dst.val + 1, seen₁⟩ .overwrite
      ⟨slots₂, .overwritten, dst.val + 1, seen₁⟩ := ⟨rfl, rfl⟩
  -- Phase 3: reclaimer scans remaining indices `dst.val + 1 .. K - 1` after `overwrite`.
  obtain ⟨seen₂, hnot₂, hreach₂⟩ :=
    scan_steps_reach (K := K) (src := src) (dst := dst) (y := y)
      slots₂ .overwritten x (Nat.succ_le_of_lt dst.isLt) (Nat.le_refl K)
      (fun i hi_ge _ => by
        dsimp only [slots₂, slots₁]
        by_cases his : i = src
        · subst his; simp only [Function.update_self]; exact hy
        · rw [Function.update_of_ne his]
          have hid : i ≠ dst := fun h => by subst h; omega
          rw [Function.update_of_ne hid]
          exact hother i his)
      seen₁ hnot₁
  obtain ⟨μ₁, hm₁⟩ := hreach₁
  obtain ⟨μ₂, hm₂⟩ := hreach₂
  refine ⟨⟨slots₂, .overwritten, K, seen₂⟩, ?_, rfl, ?_, hnot₂⟩
  · refine ⟨μ₁ ++ [.dup, .overwrite] ++ μ₂, ?_⟩
    rw [LTS.MTr.append_iff]
    refine ⟨⟨slots₂, .overwritten, dst.val + 1, seen₁⟩, ?_, hm₂⟩
    rw [LTS.MTr.append_iff]
    exact ⟨⟨initSlots, .initial, dst.val + 1, seen₁⟩, hm₁,
      LTS.MTr.stepL htr_dup (LTS.MTr.single _ htr_ov)⟩
  · simp only [slots₂, slots₁, Function.update_of_ne hne.symm, Function.update_self, hinit]

end Papers.arxiv_2504_06254
