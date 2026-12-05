module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawxing Kwok, "A Faster Algorithm for
   Maximum Weight Matching on Unrestricted Bipartite Graphs", arXiv:2502.20889,
   https://arxiv.org/abs/2502.20889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20889.KwokDrain
public import Papers.arxiv_2502_20889.KwokTrack
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

/-!
# Kwok's Algorithm: `Introduce` and Full BFS Phase Proofs (`arXiv:2502.20889`)

Formalizes the `Introduce` subroutine, full `BFS` loop, and precision-grid phase invariance of
Shawxing Kwok, *A Faster Algorithm for Maximum Weight Matching on Unrestricted Bipartite Graphs*
(`arXiv:2502.20889`, `main.tex:672–720, 915–955, 1071`).

## Main definitions

* `heapMin`, `kwokExtractZeroMin`, `kwokIntroduce`, `kwokBfsLoop`, `runKwokBfsPhase`:
  executable Section 4.5 priority-queue extraction, dual-increment introduction, and full BFS phase.

## Main results

* `kwokIntroduce_spec`: correctness and exact operation bounds for `Introduce`
  (**Theorem 4.3.2** + **Theorem 4.4.1**).
* `runKwokBfsPhase_spec`: full correctness, matching growth, potential monotonicity,
  `res.deltas.sum ≤ hL root`, and exact per-BFS operation counts (`Section 4.6`).
* `runKwokBfsPhase_onPrecisionGrid`: preservation of the precision grid `ℤ · p` across a full
  Kwok BFS phase (`Section 5.1`, `main.tex:1071`).
-/

public section

namespace Papers.arxiv_2502_20889

open Finset
open Cslib.Algorithms.Lean.MaxFlow

section KwokPhaseAlgorithm

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]

/-- Deterministic minimum-`slack'` element of the priority queue `F` (`F.min`, `main.tex:707, 928,
945–947`), returning `none` iff `F` is empty. -/
@[expose] def heapMin (heap : Finset (Fin r)) (slack' : Fin r → WithTop α) : Option (Fin r) :=
  (List.finRange r).foldl
    (fun acc v =>
      if v ∈ heap then
        match acc with
        | none => some v
        | some best => if slack' v < slack' best then some v else some best
      else acc)
    none

/-- Extract all minimum elements from `F` whose effective slack `slack' v - sumDelta` is `0`
(`main.tex:945–952`). -/
@[expose] def kwokExtractZeroMin : ℕ → KwokBfsState m r α → KwokBfsState m r α
  | 0, s => s
  | fuel + 1, s =>
    if s.done then s
    else
      match heapMin s.heap s.slack' with
      | none => s
      | some v =>
        if s.slack' v = (s.sumDelta : WithTop α) then
          let s0 :=
            { s with
              heap := s.heap.erase v
              cost := { s.cost with heapExtractMins := s.cost.heapExtractMins + 1 } }
          let s1 := kwokAdvance s0 v
          if s1.done then s1 else kwokExtractZeroMin fuel s1
        else
          s

/-- `Introduce` subroutine of Kwok's algorithm (`main.tex:915–955`):
computes `δ = min(r*.slack', F.min.slack') - sumDelta`, appends `δ` to `Δ`, increments `sumDelta`,
and either augments immediately via `r*` or extracts all zero-slack matched vertices from `F`. -/
@[expose] def kwokIntroduce (s : KwokBfsState m r α) : KwokBfsState m r α :=
  let minVal : WithTop α :=
    match heapMin s.heap s.slack' with
    | none => s.slack' s.rStar
    | some v => min (s.slack' s.rStar) (s.slack' v)
  match minVal with
  | ⊤ => s
  | (val : α) =>
    let δ := val - s.sumDelta
    let s1 : KwokBfsState m r α :=
      { s with
        deltas := s.deltas ++ [δ]
        sumDelta := s.sumDelta + δ
        cost := { s.cost with stages := s.cost.stages + 1 } }
    if s1.slack' s1.rStar = (s1.sumDelta : WithTop α) then
      kwokAdvance s1 s1.rStar
    else
      kwokExtractZeroMin m s1

/-- Outer `While true` loop of Kwok's `BFS` (`main.tex:828–904`). -/
@[expose] def kwokBfsLoop (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α) :
    ℕ → KwokBfsState m r α → KwokBfsState m r α
  | 0, s => s
  | fuel + 1, s =>
    if s.done then s
    else
      let s1 := kwokDrainQueue adj w m s
      if s1.done then s1
      else kwokBfsLoop adj w fuel (kwokIntroduce s1)

/-- Initialize and run one Kwok `BFS` phase from an unmatched left vertex `root`
(`main.tex:781–798, 809–905`). -/
@[expose] def runKwokBfsPhase (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α)
    (hL : Fin m → α) (hR : Fin r → α)
    (pairL : Fin m → Option (Fin r)) (pairR : Fin r → Option (Fin m))
    (cost : KwokCost) (root : Fin m) (rPrime : Fin r) : KwokBfsState m r α :=
  let init : KwokBfsState m r α :=
    { hL := hL
      hR := hR
      pairL := pairL
      pairR := pairR
      stageL := fun l => if l = root then some 0 else none
      stageR := fun _ => none
      queue := [root]
      parentR := fun _ => none
      slack' := fun _ => ⊤
      heap := ∅
      rPrime := rPrime
      rStar := rPrime
      deltas := []
      sumDelta := 0
      done := false
      cost := cost }
  kwokBfsLoop adj w m init

end KwokPhaseAlgorithm

/-! ### `Introduce` and Full Kwok BFS Phase Proofs (`main.tex:672–720, 915–955`) -/

section KwokIntroduceProofs

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
private theorem heapMin_spec (heap : Finset (Fin r)) (slack' : Fin r → WithTop α) :
    (heapMin heap slack' = none ↔ heap = ∅) ∧
    (∀ v, heapMin heap slack' = some v → v ∈ heap ∧ ∀ x ∈ heap, slack' v ≤ slack' x) := by
  have hfold : ∀ (vs : List (Fin r)) (acc : Option (Fin r)),
      (∀ b, acc = some b → b ∈ heap) →
      let res := vs.foldl
        (fun a v =>
          if v ∈ heap then
            match a with
            | none => some v
            | some best => if slack' v < slack' best then some v else some best
          else a) acc
      (res = none ↔ acc = none ∧ ∀ v ∈ vs, v ∉ heap) ∧
      (∀ b, res = some b →
        b ∈ heap ∧
        (∀ a0, acc = some a0 → slack' b ≤ slack' a0) ∧
        (∀ x ∈ vs, x ∈ heap → slack' b ≤ slack' x)) := by
    intro vs
    induction vs with
    | nil =>
      intro acc hacc
      refine ⟨by simp, fun b hb => ⟨hacc b hb, fun a0 ha0 => by
        rw [Option.some.inj (hb.symm.trans ha0)], fun _ hx => by simp at hx⟩⟩
    | cons v vs ih =>
      intro acc hacc
      dsimp only [List.foldl_cons]
      by_cases hv : v ∈ heap
      · simp only [hv, ↓reduceIte]
        cases acc with
        | none =>
          obtain ⟨hnone, hsome⟩ := ih (some v) (fun b hb => Option.some.inj hb ▸ hv)
          refine ⟨⟨(fun h => by rw [hnone] at h; cases h.1),
            (fun ⟨_, hall⟩ => absurd hv (hall v List.mem_cons_self))⟩, fun b hb => ?_⟩
          obtain ⟨hb_mem, hb_v, hb_vs⟩ := hsome b hb
          refine ⟨hb_mem, (fun _ h => by cases h), fun x hx hxh => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hb_v x rfl
          · exact hb_vs x hx' hxh
        | some best =>
          dsimp only
          have hbest_mem : best ∈ heap := hacc best rfl
          split_ifs with hlt
          · obtain ⟨hnone, hsome⟩ := ih (some v) (fun b hb => Option.some.inj hb ▸ hv)
            refine ⟨⟨(fun h => by rw [hnone] at h; cases h.1),
              (fun ⟨h, _⟩ => by cases h)⟩, fun b hb => ?_⟩
            obtain ⟨hb_mem, hb_v, hb_vs⟩ := hsome b hb
            refine ⟨hb_mem, fun a0 ha0 => ?_, fun x hx hxh => ?_⟩
            · rw [← Option.some.inj ha0]; exact (hb_v v rfl).trans (le_of_lt hlt)
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact hb_v x rfl
              · exact hb_vs x hx' hxh
          · obtain ⟨hnone, hsome⟩ := ih (some best) (fun b hb => Option.some.inj hb ▸ hbest_mem)
            refine ⟨⟨(fun h => by rw [hnone] at h; cases h.1),
              (fun ⟨h, _⟩ => by cases h)⟩, fun b hb => ?_⟩
            obtain ⟨hb_mem, hb_best, hb_vs⟩ := hsome b hb
            refine ⟨hb_mem, fun a0 ha0 => ?_, fun x hx hxh => ?_⟩
            · rw [← Option.some.inj ha0]; exact hb_best best rfl
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact (hb_best best rfl).trans (le_of_not_gt hlt)
              · exact hb_vs x hx' hxh
      · simp only [hv, ↓reduceIte]
        obtain ⟨hnone, hsome⟩ := ih acc hacc
        refine ⟨⟨fun h => ⟨(hnone.mp h).1, fun x hx => ?_⟩,
            fun ⟨ha, hall⟩ => hnone.mpr ⟨ha, fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩⟩,
          fun b hb => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hv
          · exact (hnone.mp h).2 x hx'
        · obtain ⟨hb_mem, hb_acc, hb_vs⟩ := hsome b hb
          refine ⟨hb_mem, hb_acc, fun x hx hxh => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hxh hv
          · exact hb_vs x hx' hxh
  obtain ⟨hnone, hsome⟩ := hfold (List.finRange r) none (fun _ h => by cases h)
  refine ⟨⟨fun h => Finset.eq_empty_iff_forall_notMem.mpr fun v =>
      (hnone.mp h).2 v (List.mem_finRange v),
    fun hemp => hnone.mpr ⟨rfl, fun v _ => by simp [hemp]⟩⟩,
    fun v hv => ⟨(hsome v hv).1, fun x hx => (hsome v hv).2.2 x (List.mem_finRange x) hx⟩⟩

private theorem kwokExtractZeroMin_spec {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    (fuel : ℕ) :
    ∀ (s : KwokBfsState m r α),
      KwokBfsTreeInv G0 w root origL origR s →
      s.done = false →
      (s.sumDelta : WithTop α) < s.slack' s.rStar →
      (∀ v, s.stageR v = none → (s.sumDelta : WithTop α) ≤ s.slack' v) →
      (∀ v (d' : α), s.stageR v = none → s.slack' v = (d' : WithTop α) →
        ∃ u, s.parentR v = some u ∧ (s.stageL u).isSome = true ∧
          effHL s u + effHR s v - paddedWeight G0 w (u, v) + s.sumDelta = d') →
      (∀ u, (s.stageL u).isSome = true → u ∉ s.queue →
        ∀ v, s.stageR v = none → (v = s.rPrime ∨ v ∈ adj u) →
          s.slack' v ≤
            (↑(effHL s u + effHR s v - paddedWeight G0 w (u, v) + s.sumDelta) : WithTop α)) →
      m - (kwokVisitedRight s).card ≤ fuel →
      let s' := kwokExtractZeroMin fuel s
      KwokBfsInv G0 adj w root origL origR s' ∧
      s'.done = false ∧
      kwokScannedLeft s' = kwokScannedLeft s ∧
      kwokTouchedMatched s' = kwokTouchedMatched s ∧
      kwokTouchedRight s' = kwokTouchedRight s ∧
      (kwokVisitedRight s).card ≤ (kwokVisitedRight s').card ∧
      ((∃ v ∈ s.heap, s.slack' v = (s.sumDelta : WithTop α)) →
        (kwokVisitedRight s).card < (kwokVisitedRight s').card) ∧
      s'.deltas = s.deltas ∧
      s'.cost.edgeScans = s.cost.edgeScans ∧
      s'.cost.rPrimeChecks = s.cost.rPrimeChecks ∧
      s'.cost.heapInserts = s.cost.heapInserts ∧
      s'.cost.heapDecKeys = s.cost.heapDecKeys ∧
      s'.cost.heapExtractMins + (m - (kwokVisitedRight s').card) ≤
        s.cost.heapExtractMins + (m - (kwokVisitedRight s).card) ∧
      s'.cost.heapDeletes = s.cost.heapDeletes ∧
      s'.cost.augSteps = s.cost.augSteps ∧
      s'.cost.deferredUpdates = s.cost.deferredUpdates ∧
      s'.cost.touchedReset = s.cost.touchedReset ∧
      s'.cost.stages = s.cost.stages ∧
      s'.cost.maxHeapSize = s.cost.maxHeapSize := by
  induction fuel with
  | zero =>
    intro s ht hnd _ _ _ _ hfuel
    have := card_kwokVisitedRight_lt ht hnd
    omega
  | succ k ih =>
    intro s ht hnd hrS_gt hsl0 hsla hsls hfuel
    cases hmin : heapMin s.heap s.slack' with
    | none =>
      have hstep : kwokExtractZeroMin (k + 1) s = s := by
        conv_lhs => unfold kwokExtractZeroMin
        simp only [hnd, Bool.false_eq_true, ↓reduceIte, hmin]
      rw [hstep]
      have hemp : s.heap = ∅ := (heapMin_spec s.heap s.slack').1.mp hmin
      have hslp : s.done = false → ∀ v, s.stageR v = none →
          (s.sumDelta : WithTop α) < s.slack' v := by
        intro _ v hv
        cases hpr : s.pairR v with
        | none => exact hrS_gt.trans_le (ht.rStar_min hnd v hpr)
        | some _ =>
          by_cases htop : s.slack' v = ⊤
          · rw [htop]; exact WithTop.coe_lt_top _
          · have hv_mem : v ∈ s.heap := (ht.heap_mem hnd v).mpr ⟨hv, by simp [hpr], htop⟩
            rw [hemp] at hv_mem; simp at hv_mem
      refine ⟨⟨ht, hslp, fun _ => hsla, fun _ => hsls⟩, hnd, rfl, rfl, rfl, le_rfl,
        fun ⟨_, hm, _⟩ => by rw [hemp] at hm; simp at hm,
        rfl, rfl, rfl, rfl, rfl, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some v =>
      obtain ⟨hv_mem, hv_min⟩ := (heapMin_spec s.heap s.slack').2 v hmin
      obtain ⟨hv_none, hv_matched, _⟩ := (ht.heap_mem hnd v).mp hv_mem
      by_cases hv_zero : s.slack' v = (s.sumDelta : WithTop α)
      · obtain ⟨u, hpar_v, hu_vis, hu_eq⟩ := hsla v s.sumDelta hv_none hv_zero
        have htight_uv : paddedWeight G0 w (u, v) = effHL s u + effHR s v := by
          have : effHL s u + effHR s v - paddedWeight G0 w (u, v) = 0 :=
            add_right_cancel (b := s.sumDelta) (by simpa [zero_add] using hu_eq)
          exact (sub_eq_zero.mp this).symm
        set s0 : KwokBfsState m r α :=
          { s with
            heap := s.heap.erase v
            cost := { s.cost with heapExtractMins := s.cost.heapExtractMins + 1 } }
        have hv_pair_some : ∃ l', s.pairR v = some l' := Option.isSome_iff_exists.mp hv_matched
        obtain ⟨l', hl'⟩ := hv_pair_some
        have hs1_done : (kwokAdvance s0 v).done = false :=
          (kwokAdvance_done_of_pairR_some (s := s0) hl').trans hnd
        have hstep : kwokExtractZeroMin (k + 1) s = kwokExtractZeroMin k (kwokAdvance s0 v) := by
          conv_lhs => unfold kwokExtractZeroMin
          cases h : s.done with
          | true => rw [hnd] at h; cases h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hmin, hv_zero]
            have h_eq : { s with
                heap := s.heap.erase v
                cost := { s.cost with heapExtractMins := s.cost.heapExtractMins + 1 }
                done := false } = s0 := by simp only [s0, h]
            change (if (kwokAdvance { s with
                heap := s.heap.erase v
                cost := { s.cost with heapExtractMins := s.cost.heapExtractMins + 1 }
                done := false } v).done = true then _ else _) = _
            rw [h_eq]
            simp only [hs1_done, Bool.false_eq_true, ↓reduceIte]
        rw [hstep]
        have hdrop : ∀ x, x ∈ s.heap.erase v ↔
            Function.update s.stageR v (some s.deltas.length) x = none ∧
              (s.pairR x).isSome = true ∧ s.slack' x ≠ ⊤ := by
          intro x
          rw [Finset.mem_erase, ht.heap_mem hnd x]
          by_cases hxv : x = v
          · subst hxv; simp
          · simp [hxv]
        obtain ⟨ht1_s, hact1_s, _⟩ :=
          kwokAdvance_spec_tree ht hnd hu_vis hv_none htight_uv
            (par' := s.parentR) hpar_v (fun _ _ => rfl) (ht.heap_mem hnd) hdrop
        have h_adv_rel : kwokAdvance s0 v =
            { kwokAdvance s v with
              cost :=
                { s.cost with heapExtractMins := s.cost.heapExtractMins + 1 } } :=
          kwokAdvance_erase_extract_eq hl'
        set s1 := kwokAdvance s0 v
        have hs1_inv_tree : KwokBfsTreeInv G0 w root origL origR s1 := by
          rw [h_adv_rel]
          exact ⟨ht1_s.mp, ht1_s.feas, ht1_s.tight, ht1_s.hR_unmatched, ht1_s.hR_nonneg,
            ht1_s.hL_nonneg, ht1_s.done_grow, ht1_s.active_eq, ht1_s.root_free, ht1_s.root_vis,
            ht1_s.rPrime_free, ht1_s.rStar_free, ht1_s.visR_matched, ht1_s.visL_matched_or_root,
            ht1_s.visL_tree, ht1_s.queue_nodup, ht1_s.queue_stage, ht1_s.stageL_le,
            ht1_s.stageR_le, ht1_s.sumDelta_eq, ht1_s.deltas_pos, ht1_s.heap_mem, ht1_s.rStar_min⟩
        have hs1_s_done : (kwokAdvance s v).done = false := by
          rw [h_adv_rel] at hs1_done; exact hs1_done
        obtain ⟨hvr1_lt, hscan1, htm1_sub, _, _, heffL1, heffR1, hslack1, hrP1, hrS1, hdel1_eq,
          hsd1, hvL1, hvR1, hpar1, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hact1_s hs1_s_done
        have hs1_vr_eq : kwokVisitedRight s1 = kwokVisitedRight (kwokAdvance s v) := by
          rw [h_adv_rel]; rfl
        have hs1_scan_eq : kwokScannedLeft s1 = kwokScannedLeft s := by
          rw [h_adv_rel]; exact hscan1
        have hs1_tm_eq : kwokTouchedMatched s1 = kwokTouchedMatched s := by
          apply Finset.Subset.antisymm
          · intro x hx
            rw [h_adv_rel] at hx
            rw [mem_kwokTouchedMatched] at hx ⊢
            dsimp only at hx
            rw [kwokAdvance_pairR_of_pairR_some hl', kwokAdvance_stageR, kwokAdvance_heap] at hx
            refine ⟨hx.1, ?_⟩
            by_cases hxv : x = v
            · subst hxv; exact Or.inr hv_mem
            · simp only [Function.update_of_ne hxv, Finset.mem_erase] at hx
              rcases hx.2 with h1 | h2
              · exact Or.inl h1
              · exact Or.inr h2.2
          · rw [h_adv_rel]; exact htm1_sub
        have hs1_tr_eq : kwokTouchedRight s1 = kwokTouchedRight s := by
          ext x
          rw [h_adv_rel, mem_kwokTouchedRight, mem_kwokTouchedRight]
          dsimp only
          rw [kwokAdvance_stageR, kwokAdvance_slack']
          by_cases hxv : x = v
          · subst hxv
            have hv_ne_top : s.slack' x ≠ ⊤ := (ht.heap_mem hnd x).mp hv_mem |>.2.2
            simp [hv_ne_top]
          · simp [Function.update_of_ne hxv]
        have hs1_effL : effHL s1 = effHL s := by rw [h_adv_rel]; exact heffL1
        have hs1_effR : effHR s1 = effHR s := by rw [h_adv_rel]; exact heffR1
        have hs1_slack' : s1.slack' = s.slack' := by rw [h_adv_rel]; exact hslack1
        have hs1_rP : s1.rPrime = s.rPrime := by rw [h_adv_rel]; exact hrP1
        have hs1_rS : s1.rStar = s.rStar := by rw [h_adv_rel]; exact hrS1
        have hs1_deltas : s1.deltas = s.deltas := by rw [h_adv_rel]; exact hdel1_eq
        have hs1_sd : s1.sumDelta = s.sumDelta := by rw [h_adv_rel]; exact hsd1
        have hs1_cost :
            s1.cost = { s.cost with heapExtractMins := s.cost.heapExtractMins + 1 } := by
          rw [h_adv_rel]
        have hv_vis1 : (s1.stageR v).isSome = true := by
          rw [h_adv_rel]; exact kwokAdvance_stageR_self s v
        have hx_old : ∀ x, s1.stageR x = none → x ≠ v ∧ s.stageR x = none := by
          intro x hx
          have hxv : x ≠ v := by intro heq; subst heq; rw [hx] at hv_vis1; cases hv_vis1
          have hxs : s.stageR x = none := by
            cases h : s.stageR x with
            | none => rfl
            | some _ =>
              have : (s1.stageR x).isSome = true := by rw [h_adv_rel]; exact hvR1 x (by simp [h])
              rw [hx] at this; cases this
          exact ⟨hxv, hxs⟩
        have hvr_lt_s1 : (kwokVisitedRight s).card < (kwokVisitedRight s1).card := by
          rw [hs1_vr_eq]; exact hvr1_lt
        have hvr_lt_m : (kwokVisitedRight s).card < m := card_kwokVisitedRight_lt ht hnd
        have hvr1_lt_m : (kwokVisitedRight s1).card < m :=
          card_kwokVisitedRight_lt hs1_inv_tree hs1_done
        obtain ⟨hinv', hnd', hscan', htm', htr', hvr_le', _, hdel', he', hrp', hins', hdec',
          hex', hdel_c', haug', hdef', hrst', hstg', hmh'⟩ := ih s1 hs1_inv_tree hs1_done
          (by rw [hs1_sd, hs1_slack', hs1_rS]; exact hrS_gt)
          (fun x hx => by rw [hs1_sd, hs1_slack']; exact hsl0 x (hx_old x hx).2)
          (fun x dx hx hsx => by
            have ⟨hxv, hxs⟩ := hx_old x hx
            rw [hs1_slack'] at hsx
            obtain ⟨y, hyp, hyv, hyd⟩ := hsla x dx hxs hsx
            exact ⟨y, by rw [h_adv_rel]; exact (hpar1 x hxv).trans hyp,
              by rw [h_adv_rel]; exact hvL1 y hyv,
              by rw [hs1_effL, hs1_effR, hs1_sd]; exact hyd⟩)
          (fun x hx hxnot y hy hy_adj => by
            have hx_mem : x ∈ kwokScannedLeft s := by
              rw [← hs1_scan_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxnot⟩
            have ⟨hxs_vis, hxs_notQ⟩ := (Finset.mem_filter.mp hx_mem).2
            rw [hs1_slack', hs1_effL, hs1_effR, hs1_sd]
            exact hsls x hxs_vis hxs_notQ y (hx_old y hy).2 (by rwa [hs1_rP] at hy_adj))
          (by omega)
        simp only [hs1_cost] at he' hrp' hins' hdec' hex' hdel_c' haug' hdef' hrst' hstg' hmh'
        refine ⟨hinv', hnd', hscan'.trans hs1_scan_eq, htm'.trans hs1_tm_eq, htr'.trans hs1_tr_eq,
          le_of_lt (hvr_lt_s1.trans_le hvr_le'), fun _ => hvr_lt_s1.trans_le hvr_le',
          hdel'.trans hs1_deltas, he', hrp', hins', hdec', by omega,
          hdel_c', haug', hdef', hrst', hstg', hmh'⟩
      · have hstep : kwokExtractZeroMin (k + 1) s = s := by
          conv_lhs => unfold kwokExtractZeroMin
          simp only [hnd, Bool.false_eq_true, ↓reduceIte, hmin, hv_zero]
        rw [hstep]
        have hv_gt : (s.sumDelta : WithTop α) < s.slack' v :=
          lt_of_le_of_ne (hsl0 v hv_none) (Ne.symm hv_zero)
        have hslp : s.done = false → ∀ x, s.stageR x = none →
            (s.sumDelta : WithTop α) < s.slack' x := by
          intro _ x hx
          cases hpr : s.pairR x with
          | none => exact hrS_gt.trans_le (ht.rStar_min hnd x hpr)
          | some _ =>
            by_cases htop : s.slack' x = ⊤
            · rw [htop]; exact WithTop.coe_lt_top _
            · have hx_mem : x ∈ s.heap := (ht.heap_mem hnd x).mpr ⟨hx, by simp [hpr], htop⟩
              exact hv_gt.trans_le (hv_min x hx_mem)
        refine ⟨⟨ht, hslp, fun _ => hsla, fun _ => hsls⟩, hnd, rfl, rfl, rfl, le_rfl,
          fun ⟨x, hxm, hx0⟩ => absurd (hx0 ▸ (hv_gt.trans_le (hv_min x hxm))) (lt_irrefl _),
          rfl, rfl, rfl, rfl, rfl, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Specification of `kwokIntroduce` (**Theorem 4.3.2** + **Theorem 4.4.1**,
`main.tex:672–720, 915–955`). -/
theorem kwokIntroduce_spec {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    {s : KwokBfsState m r α} (hs : KwokBfsInv G0 adj w root origL origR s)
    (hnd : s.done = false) (hq : s.queue = []) :
    let s' := kwokIntroduce s
    KwokBfsInv G0 adj w root origL origR s' ∧
    (s'.done = false →
      kwokScannedLeft s' = kwokScannedLeft s ∧
      kwokTouchedMatched s' = kwokTouchedMatched s ∧
      kwokTouchedRight s' = kwokTouchedRight s ∧
      (kwokVisitedRight s).card < (kwokVisitedRight s').card) ∧
    s'.deltas.length = s.deltas.length + 1 ∧
    s'.cost.edgeScans = s.cost.edgeScans ∧
    s'.cost.rPrimeChecks = s.cost.rPrimeChecks ∧
    s'.cost.heapInserts = s.cost.heapInserts ∧
    s'.cost.heapDecKeys = s.cost.heapDecKeys ∧
    s'.cost.heapExtractMins + (if s'.done then 0 else m - (kwokVisitedRight s').card) ≤
      s.cost.heapExtractMins + (m - (kwokVisitedRight s).card) ∧
    s'.cost.heapDeletes = s.cost.heapDeletes ∧
    s'.cost.augSteps ≤ s.cost.augSteps + (if s'.done then m else 0) ∧
    s'.cost.deferredUpdates ≤ s.cost.deferredUpdates +
      (if s'.done then s.deltas.length + 1 + 2 * m else 0) ∧
    (s'.done = true →
      s'.cost.touchedReset ≤ s.cost.touchedReset + m + (kwokTouchedRight s).card + 1) ∧
    (s'.done = false → s'.cost.touchedReset = s.cost.touchedReset) ∧
    s'.cost.stages = s.cost.stages + 1 ∧
    s'.cost.maxHeapSize = s.cost.maxHeapSize := by
  have hrP_free : s.pairR s.rPrime = none := hs.rPrime_free hnd
  have hrP_none : s.stageR s.rPrime = none :=
    stageR_eq_none_of_pairR_none hs.toKwokBfsTreeInv hnd hrP_free
  have hrS_free : s.pairR s.rStar = none := hs.rStar_free hnd
  have hrS_none : s.stageR s.rStar = none :=
    stageR_eq_none_of_pairR_none hs.toKwokBfsTreeInv hnd hrS_free
  have hroot_vis : (s.stageL root).isSome = true := by simp [hs.root_vis hnd]
  have hroot_notQ : root ∉ s.queue := by rw [hq]; simp
  have hrP_le_root : s.slack' s.rPrime ≤
      (↑(effHL s root + effHR s s.rPrime - paddedWeight G0 w (root, s.rPrime) + s.sumDelta) :
        WithTop α) :=
    hs.slack'_le_scanned hnd root hroot_vis hroot_notQ s.rPrime hrP_none (Or.inl rfl)
  have hrS_le_rP : s.slack' s.rStar ≤ s.slack' s.rPrime := hs.rStar_min hnd s.rPrime hrP_free
  let minVal : WithTop α :=
    match heapMin s.heap s.slack' with
    | none => s.slack' s.rStar
    | some v => min (s.slack' s.rStar) (s.slack' v)
  have hmin_le_rS : minVal ≤ s.slack' s.rStar := by
    dsimp only [minVal]; cases heapMin s.heap s.slack' <;> simp
  have hmin_ne_top : minVal ≠ ⊤ := by
    intro htop
    have hle := hmin_le_rS.trans (hrS_le_rP.trans hrP_le_root)
    rw [htop] at hle
    exact absurd hle (by simp)
  obtain ⟨val, hval_eq⟩ : ∃ val : α, minVal = (val : WithTop α) :=
    WithTop.ne_top_iff_exists.mp hmin_ne_top |> fun ⟨val, h⟩ => ⟨val, h.symm⟩
  have hmin_gt_sum : (s.sumDelta : WithTop α) < minVal := by
    dsimp only [minVal]
    cases hhm : heapMin s.heap s.slack' with
    | none => exact hs.slack'_pos hnd s.rStar hrS_none
    | some v =>
      have hv_mem := (heapMin_spec s.heap s.slack').2 v hhm |>.1
      have hv_none := (hs.heap_mem hnd v).mp hv_mem |>.1
      exact lt_min (hs.slack'_pos hnd s.rStar hrS_none) (hs.slack'_pos hnd v hv_none)
  have hval_gt_sum : s.sumDelta < val := WithTop.coe_lt_coe.mp (hval_eq ▸ hmin_gt_sum)
  let δ : α := val - s.sumDelta
  have hδ_pos : 0 < δ := sub_pos.mpr hval_gt_sum
  have hsum_add_δ : s.sumDelta + δ = val := add_sub_cancel s.sumDelta val
  have hval_le_all : ∀ v, s.stageR v = none → (val : WithTop α) ≤ s.slack' v := by
    intro v hv
    rw [← hval_eq]
    cases hpr : s.pairR v with
    | none => exact hmin_le_rS.trans (hs.rStar_min hnd v hpr)
    | some _ =>
      by_cases htop : s.slack' v = ⊤
      · rw [htop]; exact le_top
      · have hv_mem : v ∈ s.heap := (hs.heap_mem hnd v).mpr ⟨hv, by simp [hpr], htop⟩
        dsimp only [minVal]
        cases hhm : heapMin s.heap s.slack' with
        | none =>
          have hemp := (heapMin_spec s.heap s.slack').1.mp hhm
          rw [hemp] at hv_mem; simp at hv_mem
        | some vMin =>
          have hv_le := (heapMin_spec s.heap s.slack').2 vMin hhm |>.2 v hv_mem
          exact (min_le_right _ _).trans hv_le
  let TL : Finset (Fin m) := kwokVisitedLeft s
  let TR : Finset (Fin r) := kwokVisitedRight s
  have hδ_le_cut : ∀ l ∈ TL, ∀ v ∉ TR, completeBipartite (Fin m) (Fin r) (l, v) = true →
      δ ≤ effHL s l + effHR s v - paddedWeight G0 w (l, v) := by
    intro l hl v hv _
    have hl_vis : (s.stageL l).isSome = true := (Finset.mem_filter.mp hl).2
    have hl_notQ : l ∉ s.queue := by rw [hq]; simp
    have hv_none : s.stageR v = none := by
      cases h : s.stageR v with
      | none => rfl
      | some _ => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩) hv
    by_cases hv_adj : v ∈ adj l
    · have h1 : (val : WithTop α) ≤ s.slack' v := hval_le_all v hv_none
      have h2 := hs.slack'_le_scanned hnd l hl_vis hl_notQ v hv_none (Or.inr hv_adj)
      have hle : val ≤ effHL s l + effHR s v - paddedWeight G0 w (l, v) + s.sumDelta :=
        WithTop.coe_le_coe.mp (h1.trans h2)
      exact sub_le_iff_le_add.mpr (by simpa [add_comm] using hle)
    · have hG0_f : G0 (l, v) = false :=
        Bool.eq_false_iff.mpr fun ht => hv_adj ((hadj_iff l v).mpr ht)
      have hwPad_0 : paddedWeight G0 w (l, v) = 0 :=
        paddedWeight_eq_zero_of_not_posEdges
          (Bool.eq_false_iff.mpr fun ht => by
            have := (posEdges_eq_true_iff.mp ht).1; rw [hG0_f] at this; cases this)
      have hdom : effHL s l + effHR s s.rPrime - paddedWeight G0 w (l, s.rPrime) ≤
          effHL s l + effHR s v - paddedWeight G0 w (l, v) :=
        virtual_edge_slack_dominance
          (by simpa [hnd] using hs.hR_unmatched s.rPrime hrP_free)
          (by simpa [hnd] using hs.hR_nonneg v)
          (paddedWeight_nonneg G0 w (l, s.rPrime))
          hwPad_0
      have h1 : (val : WithTop α) ≤ s.slack' s.rPrime := hval_le_all s.rPrime hrP_none
      have h2 := hs.slack'_le_scanned hnd l hl_vis hl_notQ s.rPrime hrP_none (Or.inl rfl)
      have hle : val ≤
          effHL s l + effHR s s.rPrime - paddedWeight G0 w (l, s.rPrime) + s.sumDelta :=
        WithTop.coe_le_coe.mp (h1.trans h2)
      exact (sub_le_iff_le_add.mpr (by simpa [add_comm] using hle)).trans hdom
  let s1 : KwokBfsState m r α :=
    { s with
      deltas := s.deltas ++ [δ]
      sumDelta := s.sumDelta + δ
      cost := { s.cost with stages := s.cost.stages + 1 } }
  have heffL1 : effHL s1 = dualUpdateL (effHL s) TL δ := by
    funext l
    cases hst : s.stageL l with
    | none =>
      have hl_not : l ∉ TL := by simp [TL, mem_kwokVisitedLeft, hst]
      rw [dualUpdateL_of_notMem _ _ hl_not, effHL_of_stage_none (s := s1) hst,
        effHL_of_stage_none hst]
    | some j =>
      have hj : j ≤ s.deltas.length := hs.stageL_le hnd l j hst
      have hl_in : l ∈ TL := by simp [TL, mem_kwokVisitedLeft, hst]
      rw [dualUpdateL_of_mem _ _ hl_in, effHL_of_stage_some (s := s1) hst,
        effHL_of_stage_some hst]
      dsimp only [s1]
      rw [suffixSum_append_of_le s.deltas δ hj]
      abel
  have heffR1 : effHR s1 = dualUpdateR (effHR s) TR δ := by
    funext v
    cases hst : s.stageR v with
    | none =>
      have hv_not : v ∉ TR := by simp [TR, mem_kwokVisitedRight, hst]
      rw [dualUpdateR_of_notMem _ _ hv_not, effHR_of_stage_none (s := s1) hst,
        effHR_of_stage_none hst]
    | some j =>
      have hj : j ≤ s.deltas.length := hs.stageR_le hnd v j hst
      have hv_in : v ∈ TR := by simp [TR, mem_kwokVisitedRight, hst]
      rw [dualUpdateR_of_mem _ _ hv_in, effHR_of_stage_some (s := s1) hst,
        effHR_of_stage_some hst]
      dsimp only [s1]
      rw [suffixSum_append_of_le s.deltas δ hj]
      abel
  have hfeas_eff : IsFeasibleLabeling (completeBipartite (Fin m) (Fin r)) (paddedWeight G0 w)
      (effHL s) (effHR s) := by simpa [hnd] using hs.feas
  have hfeas1 : IsFeasibleLabeling (completeBipartite (Fin m) (Fin r)) (paddedWeight G0 w)
      (effHL s1) (effHR s1) := by
    rw [heffL1, heffR1]; exact dualUpdate_feasible hfeas_eff hδ_pos.le hδ_le_cut
  have hcompat_M : ∀ e ∈ pairToMatching s.pairL, e.1 ∈ TL ↔ e.2 ∈ TR := by
    intro ⟨l, v⟩ he
    have hlv : s.pairL l = some v := mem_pairToMatching.mp he
    have hvl : s.pairR v = some l := (hs.mp l v).mp hlv
    simp only [TL, TR, mem_kwokVisitedLeft, mem_kwokVisitedRight]
    constructor
    · intro hl
      rcases hs.visL_matched_or_root hnd l hl with rfl | ⟨v', hv'p, hv'vis⟩
      · rw [hs.root_free hnd] at hlv; cases hlv
      · rwa [Option.some.inj (hlv.symm.trans hv'p)]
    · intro hv
      obtain ⟨l', hl'p, hl'vis⟩ := hs.visR_matched hnd v hv
      rwa [Option.some.inj (hvl.symm.trans hl'p)]
  have htight1 : ∀ l v, s.pairL l = some v →
      paddedWeight G0 w (l, v) = effHL s1 l + effHR s1 v := by
    intro l v hlv
    rw [heffL1, heffR1]
    exact dualUpdate_tight_matched
      (fun e he => by simpa [hnd] using hs.tight e.1 e.2 (mem_pairToMatching.mp he))
      hcompat_M (l, v) (mem_pairToMatching.mpr hlv)
  have hRu1 : ∀ v, s.pairR v = none → effHR s1 v = 0 := by
    intro v hv
    have hv_none := stageR_eq_none_of_pairR_none hs.toKwokBfsTreeInv hnd hv
    have hv_not : v ∉ TR := by simp [TR, mem_kwokVisitedRight, hv_none]
    rw [heffR1, dualUpdateR_of_notMem _ _ hv_not]
    simpa [hnd] using hs.hR_unmatched v hv
  have hRn1 : ∀ v, 0 ≤ effHR s1 v := by
    intro v
    by_cases hv : v ∈ TR
    · rw [heffR1, dualUpdateR_of_mem _ _ hv]
      exact add_nonneg (by simpa [hnd] using hs.hR_nonneg v) hδ_pos.le
    · rw [heffR1, dualUpdateR_of_notMem _ _ hv]
      simpa [hnd] using hs.hR_nonneg v
  have hLn1 : ∀ l, 0 ≤ effHL s1 l := by
    intro l
    have hle := hfeas1 l s.rPrime rfl
    rw [hRu1 s.rPrime hrP_free, add_zero] at hle
    exact (paddedWeight_nonneg G0 w (l, s.rPrime)).trans hle
  have hshift_eq : ∀ u v, (s.stageL u).isSome = true → s.stageR v = none →
      effHL s1 u + effHR s1 v - paddedWeight G0 w (u, v) + s1.sumDelta =
        effHL s u + effHR s v - paddedWeight G0 w (u, v) + s.sumDelta := by
    intro u v hu hv
    have hu_in : u ∈ TL := mem_kwokVisitedLeft.mpr hu
    have hv_not : v ∉ TR := by simp [TR, mem_kwokVisitedRight, hv]
    rw [heffL1, heffR1, dualUpdate_sum_mem_not_mem _ _ _ _ _ hu_in hv_not]
    dsimp only [s1]; abel
  have ht1 : KwokBfsTreeInv G0 w root origL origR s1 := by
    refine ⟨hs.mp, by simpa [s1, hnd] using hfeas1,
      (fun l v hlv => by simpa [s1, hnd] using htight1 l v hlv),
      (fun v hv => by simpa [s1, hnd] using hRu1 v hv),
      (fun v => by simpa [s1, hnd] using hRn1 v),
      (fun l => by simpa [s1, hnd] using hLn1 l),
      (fun ht => by rw [hnd] at ht; cases ht),
      hs.active_eq, hs.root_free, hs.root_vis, hs.rPrime_free, hs.rStar_free,
      hs.visR_matched, hs.visL_matched_or_root, ?_, hs.queue_nodup,
      (fun _ l hl => by rw [hq] at hl; simp at hl),
      (fun _ l j hj => by
        dsimp only [s1]
        have := hs.stageL_le hnd l j hj
        simp only [List.length_append, List.length_singleton]; omega),
      (fun _ v j hj => by
        dsimp only [s1]
        have := hs.stageR_le hnd v j hj
        simp only [List.length_append, List.length_singleton]; omega),
      (fun _ => by
        dsimp only [s1]; rw [List.sum_append, List.sum_singleton, hs.sumDelta_eq hnd]),
      (fun d hd => by
        simp only [s1, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd' | rfl
        · exact hs.deltas_pos d hd'
        · exact hδ_pos),
      hs.heap_mem, hs.rStar_min⟩
    intro _ l hl
    obtain ⟨es, hp, hte⟩ := hs.visL_tree hnd l hl
    refine ⟨es, hp, fun e he => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hte e he
    have he1 : e.1 ∈ TL := mem_kwokVisitedLeft.mpr h2
    have he2 : e.2 ∈ TR := mem_kwokVisitedRight.mpr h3
    refine ⟨?_, h2, h3⟩
    rw [heffL1, heffR1, dualUpdate_sum_mem_mem _ _ _ _ _ he1 he2]
    exact h1
  have hs1_sla : ∀ v (d' : α), s1.stageR v = none → s1.slack' v = (d' : WithTop α) →
      ∃ u, s1.parentR v = some u ∧ (s1.stageL u).isSome = true ∧
        effHL s1 u + effHR s1 v - paddedWeight G0 w (u, v) + s1.sumDelta = d' := by
    intro v d' hv hsx
    obtain ⟨u, hup, huv, hud⟩ := hs.slack'_attained hnd v d' hv hsx
    exact ⟨u, hup, huv, (hshift_eq u v huv hv).trans hud⟩
  have hs1_sls : ∀ u, (s1.stageL u).isSome = true → u ∉ s1.queue →
      ∀ v, s1.stageR v = none → (v = s1.rPrime ∨ v ∈ adj u) →
        s1.slack' v ≤
          (↑(effHL s1 u + effHR s1 v - paddedWeight G0 w (u, v) + s1.sumDelta) : WithTop α) := by
    intro u hu hunot v hv hy_adj
    rw [hshift_eq u v hu hv]
    exact hs.slack'_le_scanned hnd u hu hunot v hv hy_adj
  have hstep_intro : kwokIntroduce s =
      if s1.slack' s1.rStar = (s1.sumDelta : WithTop α) then kwokAdvance s1 s1.rStar
      else kwokExtractZeroMin m s1 := by
    unfold kwokIntroduce
    change (match minVal with
      | ⊤ => s
      | (val : α) =>
        let δ := val - s.sumDelta
        let s1' : KwokBfsState m r α :=
          { s with
            deltas := s.deltas ++ [δ]
            sumDelta := s.sumDelta + δ
            cost := { s.cost with stages := s.cost.stages + 1 } }
        if s1'.slack' s1'.rStar = (s1'.sumDelta : WithTop α) then kwokAdvance s1' s1'.rStar
        else kwokExtractZeroMin m s1') = _
    rw [hval_eq]
  rw [hstep_intro]
  by_cases hrS_zero : s1.slack' s1.rStar = (s1.sumDelta : WithTop α)
  · simp only [hrS_zero, ↓reduceIte]
    obtain ⟨u, hpar_rS, hu_vis, hu_eq⟩ := hs1_sla s1.rStar s1.sumDelta hrS_none hrS_zero
    have htight_rS : paddedWeight G0 w (u, s1.rStar) = effHL s1 u + effHR s1 s1.rStar := by
      have : effHL s1 u + effHR s1 s1.rStar - paddedWeight G0 w (u, s1.rStar) = 0 :=
        add_right_cancel (b := s1.sumDelta) (by simpa [zero_add] using hu_eq)
      exact (sub_eq_zero.mp this).symm
    have hdrop1 : ∀ x, x ∈ s1.heap.erase s1.rStar ↔
        Function.update s1.stageR s1.rStar (some s1.deltas.length) x = none ∧
          (s1.pairR x).isSome = true ∧ s1.slack' x ≠ ⊤ := by
      intro x
      rw [Finset.mem_erase, ht1.heap_mem hnd x]
      by_cases hx : x = s1.rStar
      · subst hx; simp
      · simp [hx]
    obtain ⟨ht2, _, hdone2_spec⟩ :=
      kwokAdvance_spec_tree ht1 hnd hu_vis hrS_none htight_rS
        (par' := s1.parentR) hpar_rS (fun _ _ => rfl) (ht1.heap_mem hnd) hdrop1
    have hdone2 : (kwokAdvance s1 s1.rStar).done = true :=
      kwokAdvance_done_of_pairR_none hrS_free
    have hrS_not_heap : s.rStar ∉ s.heap := fun hm => by
      have := (hs.heap_mem hnd s.rStar).mp hm |>.2.1
      rw [hrS_free] at this; cases this
    have hdel2_eq : (kwokAdvance s1 s1.rStar).cost.heapDeletes = s.cost.heapDeletes :=
      kwokAdvance_heapDeletes_of_notMem hrS_not_heap
    have hdeltas2 : (kwokAdvance s1 s1.rStar).deltas = s1.deltas :=
      kwokAdvance_deltas s1 s1.rStar
    obtain ⟨he2, hrp2, hins2, hdec2, hex2, _, haug2, hdef2, htr2, hst2, hmh2⟩ :=
      hdone2_spec hdone2
    refine ⟨⟨ht2, (fun hf => by rw [hdone2] at hf; cases hf),
        (fun hf => by rw [hdone2] at hf; cases hf),
        (fun hf => by rw [hdone2] at hf; cases hf)⟩,
      (fun hf => by rw [hdone2] at hf; cases hf),
      by rw [hdeltas2]; simp [s1], he2, hrp2, hins2, hdec2,
      by simp only [hdone2, ↓reduceIte]
         have hex2' :
             (kwokAdvance s1 s1.rStar).cost.heapExtractMins = s.cost.heapExtractMins := hex2
         omega,
      hdel2_eq,
      by simp only [hdone2, ↓reduceIte]; exact haug2,
      by simp only [hdone2, ↓reduceIte]
         have hdef2_s : (kwokAdvance s1 s1.rStar).cost.deferredUpdates ≤
             s.cost.deferredUpdates + s1.deltas.length + 2 * m := hdef2
         have hlen : s1.deltas.length = s.deltas.length + 1 := by simp [s1]
         omega,
      (fun _ => htr2), (fun hf => by rw [hdone2] at hf; cases hf), hst2, hmh2⟩
  · simp only [hrS_zero, ↓reduceIte]
    have hsl0 : ∀ v, s1.stageR v = none → (s1.sumDelta : WithTop α) ≤ s1.slack' v := by
      intro v hv
      dsimp only [s1]; rw [hsum_add_δ]; exact hval_le_all v hv
    have hrS_gt : (s1.sumDelta : WithTop α) < s1.slack' s1.rStar :=
      lt_of_le_of_ne (hsl0 s1.rStar hrS_none) (Ne.symm hrS_zero)
    have hex_zero : ∃ v ∈ s1.heap, s1.slack' v = (s1.sumDelta : WithTop α) := by
      cases hhm : heapMin s.heap s.slack' with
      | none =>
        exfalso
        have hval_rS : (val : WithTop α) = s.slack' s.rStar := by
          rw [← hval_eq]; simp [minVal, hhm]
        exact hrS_zero (by dsimp only [s1]; rw [hsum_add_δ, hval_rS])
      | some vMin =>
        have hv_mem := (heapMin_spec s.heap s.slack').2 vMin hhm |>.1
        have hmin_eq : min (s.slack' s.rStar) (s.slack' vMin) = (val : WithTop α) := by
          rw [← hval_eq]; simp [minVal, hhm]
        have hrS_ne : s.slack' s.rStar ≠ (val : WithTop α) := fun h =>
          hrS_zero (by dsimp only [s1]; rw [hsum_add_δ, h])
        have hv_eq : s.slack' vMin = (val : WithTop α) := by
          rcases min_cases (s.slack' s.rStar) (s.slack' vMin) with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd (h.symm.trans hmin_eq) hrS_ne
          · exact h.symm.trans hmin_eq
        exact ⟨vMin, hv_mem, by dsimp only [s1]; rw [hsum_add_δ, hv_eq]⟩
    obtain ⟨hinv', hnd', hscan', htm', htr', _, hvr_lt', hdel', he', hrp', hins', hdec', hex',
      hdel_c', haug', hdef', hrst', hstg', hmh'⟩ :=
      kwokExtractZeroMin_spec m s1 ht1 hnd hrS_gt hsl0 hs1_sla hs1_sls (by omega)
    refine ⟨hinv', fun _ => ⟨hscan', htm', htr', hvr_lt' hex_zero⟩,
      by rw [hdel']; simp [s1], he', hrp', hins', hdec',
      by simp only [hnd', Bool.false_eq_true, ↓reduceIte]; exact hex',
      hdel_c',
      by simp only [hnd', Bool.false_eq_true, ↓reduceIte, add_zero]; exact le_of_eq haug',
      by simp only [hnd', Bool.false_eq_true, ↓reduceIte, add_zero]; exact le_of_eq hdef',
      (fun ht => by rw [hnd'] at ht; cases ht), (fun _ => hrst'), hstg', hmh'⟩

/-- `kwokExtractZeroMin` preserves `KwokHLTrack`. -/
theorem kwokExtractZeroMin_hlTrack {origHL : Fin m → α} {origR : Fin r → Option (Fin m)}
    {root : Fin m} (hroot_free : ∀ v, origR v ≠ some root) (fuel : ℕ) :
    ∀ s : KwokBfsState m r α, KwokHLTrack origHL origR root s →
      KwokHLTrack origHL origR root (kwokExtractZeroMin fuel s) := by
  induction fuel with
  | zero => intro _ htr; exact htr
  | succ k ih =>
    intro s htr
    unfold kwokExtractZeroMin
    split_ifs with hdone
    · exact htr
    · cases heapMin s.heap s.slack' with
      | none => exact htr
      | some v =>
        dsimp only
        have htr_e : KwokHLTrack origHL origR root
            { s with
              heap := s.heap.erase v
              cost := { s.cost with heapExtractMins := s.cost.heapExtractMins + 1 } } :=
          ⟨htr.active, htr.done⟩
        split_ifs
        · exact kwokAdvance_hlTrack hroot_free htr_e (Bool.eq_false_iff.mpr hdone) v
        · exact ih _ (kwokAdvance_hlTrack hroot_free htr_e (Bool.eq_false_iff.mpr hdone) v)
        · exact htr

private theorem kwokIntroduce_hlTrack {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} {origHL : Fin m → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hroot_free : ∀ v, origR v ≠ some root)
    {s : KwokBfsState m r α} (hs : KwokBfsInv G0 adj w root origL origR s)
    (htr : KwokHLTrack origHL origR root s) (hnd : s.done = false) (hq : s.queue = []) :
    KwokHLTrack origHL origR root (kwokIntroduce s) := by
  obtain ⟨hhL, hpR, hrt, hdel⟩ := htr.active hnd
  have hinv' := (kwokIntroduce_spec hadj_iff hs hnd hq).1
  unfold kwokIntroduce at hinv' ⊢
  let mv : WithTop α :=
    match heapMin s.heap s.slack' with
    | none => s.slack' s.rStar
    | some v => min (s.slack' s.rStar) (s.slack' v)
  change KwokHLTrack origHL origR root (match mv with
    | ⊤ => s
    | (val : α) =>
      let δ := val - s.sumDelta
      let s1 : KwokBfsState m r α :=
        { s with
          deltas := s.deltas ++ [δ]
          sumDelta := s.sumDelta + δ
          cost := { s.cost with stages := s.cost.stages + 1 } }
      if s1.slack' s1.rStar = (s1.sumDelta : WithTop α) then kwokAdvance s1 s1.rStar
      else kwokExtractZeroMin m s1)
  have hinv'' : KwokBfsInv G0 adj w root origL origR (match mv with
    | ⊤ => s
    | (val : α) =>
      let δ := val - s.sumDelta
      let s1 : KwokBfsState m r α :=
        { s with
          deltas := s.deltas ++ [δ]
          sumDelta := s.sumDelta + δ
          cost := { s.cost with stages := s.cost.stages + 1 } }
      if s1.slack' s1.rStar = (s1.sumDelta : WithTop α) then kwokAdvance s1 s1.rStar
      else kwokExtractZeroMin m s1) := hinv'
  cases hmv : mv with
  | top => exact htr
  | coe val =>
    rw [hmv] at hinv''
    dsimp only at hinv'' ⊢
    set s1 : KwokBfsState m r α :=
      { s with
        deltas := s.deltas ++ [val - s.sumDelta]
        sumDelta := s.sumDelta + (val - s.sumDelta)
        cost := { s.cost with stages := s.cost.stages + 1 } }
    have hδ_nn : 0 ≤ val - s.sumDelta := by
      have hpos : ∀ d ∈ (if s1.slack' s1.rStar = (s1.sumDelta : WithTop α) then
          kwokAdvance s1 s1.rStar else kwokExtractZeroMin m s1).deltas, 0 < d := hinv''.deltas_pos
      have hdel_eq : (if s1.slack' s1.rStar = (s1.sumDelta : WithTop α) then
          kwokAdvance s1 s1.rStar else kwokExtractZeroMin m s1).deltas = s1.deltas := by
        split_ifs
        · exact kwokAdvance_deltas s1 s1.rStar
        · clear hinv' hinv'' hpos
          have hex : ∀ k (t : KwokBfsState m r α), (kwokExtractZeroMin k t).deltas = t.deltas := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ n ih =>
              intro t; unfold kwokExtractZeroMin
              split_ifs
              · rfl
              · cases heapMin t.heap t.slack' with
                | none => rfl
                | some v =>
                  dsimp only
                  split_ifs
                  · exact kwokAdvance_deltas _ _
                  · exact (ih _).trans (kwokAdvance_deltas _ _)
                  · rfl
          exact hex m s1
      rw [hdel_eq] at hpos
      exact (hpos (val - s.sumDelta) (by simp [s1])).le
    have htr1 : KwokHLTrack origHL origR root s1 := by
      refine ⟨fun _ => ⟨hhL, hpR, hrt, fun d hd => ?_⟩, (fun ht => by rw [hnd] at ht; cases ht)⟩
      simp only [s1, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd' | rfl
      · exact hdel d hd'
      · exact hδ_nn
    split_ifs
    · exact kwokAdvance_hlTrack hroot_free htr1 hnd s1.rStar
    · exact kwokExtractZeroMin_hlTrack hroot_free m s1 htr1

private theorem kwokBfsLoop_done2_arith {m e0 e1 e2 eRem r0 r1 r2 sc0 i0 i1 i2 tm0 tm1 d0 d1 d2
    x0 x1 x2 del0 del1 del2 vr0 vr1 a0 a1 a2 f0 f1 f2 t0 t1 t2 tr0 tr1 st0 st1 st2 dl0 dl1 dl2
    : ℕ}
    (hvr0_lt : vr0 < m) (hvr1_le : vr0 ≤ vr1) (hvr1_lt : vr1 < m) (hdl0 : dl0 ≤ vr0)
    (hdl1 : dl1 = dl0) (hdl2 : dl2 = dl1 + 1)
    (he1 : e1 ≤ e0 + eRem) (he2 : e2 = e1)
    (hr1 : r1 ≤ r0 + (m - sc0)) (hr2 : r2 = r1)
    (hi1 : i1 + (m - tm1) ≤ i0 + (m - tm0)) (hi2 : i2 = i1)
    (hd1 : d1 + e0 ≤ d0 + e1) (hd2 : d2 = d1)
    (hx1 : x1 = x0) (hdel1 : del1 + (m - vr1) ≤ del0 + (m - vr0))
    (hx2 : x2 ≤ x1 + (m - vr1)) (hdel2 : del2 = del1)
    (ha1 : a1 ≤ a0) (ha2 : a2 ≤ a1 + m)
    (hf1 : f1 ≤ f0) (hf2 : f2 ≤ f1 + (dl1 + 1 + 2 * m))
    (htr1_le : tr1 + e0 + r0 ≤ tr0 + e1 + r1) (ht1 : t1 = t0)
    (ht2 : t2 ≤ t1 + m + tr1 + 1)
    (hst1 : st1 = st0) (hst2 : st2 = st1 + 1) :
    dl2 ≤ m ∧ st2 + dl0 = st0 + dl2 ∧ e2 ≤ e0 + eRem ∧ r2 ≤ r0 + (m - sc0) ∧
    i2 ≤ i0 + (m - tm0) ∧ d2 + e0 ≤ d0 + e2 ∧ x2 + del2 ≤ x0 + del0 + (m - vr0 + 1) ∧
    a2 ≤ a0 + m ∧ f2 ≤ f0 + 3 * m ∧
    t2 ≤ t0 + (m + tr0 + eRem + (m - sc0) + 1) ∧ st2 ≤ st0 + (m - vr0) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

private theorem kwokBfsLoop_cont_arith {m e0 e1 e2 e3 eRem0 eRem1 r0 r1 r2 r3 sc0 sc1 i0 i1 i2 i3
    tm0 tm1 d0 d1 d2 d3 x0 x1 x2 x3 del0 del1 del2 del3 vr0 vr1 vr2 a0 a1 a2 a3 f0 f1 f2 f3
    t0 t1 t2 t3 tr0 tr1 st0 st1 st2 st3 dl0 dl1 dl2 dl3 : ℕ}
    (hvr0_lt : vr0 < m) (hvr1_le : vr0 ≤ vr1) (hvr2_lt : vr1 < vr2)
    (hdl1 : dl1 = dl0) (hdl2 : dl2 = dl1 + 1)
    (hst1 : st1 = st0) (hst2 : st2 = st1 + 1) (hst3_eq : st3 + dl2 = st2 + dl3)
    (he1_tel : e1 + eRem1 ≤ e0 + eRem0) (he2 : e2 = e1) (he3 : e3 ≤ e2 + eRem1)
    (hr1_tel : r1 + (m - sc1) ≤ r0 + (m - sc0)) (hr2 : r2 = r1) (hr3 : r3 ≤ r2 + (m - sc1))
    (hi1 : i1 + (m - tm1) ≤ i0 + (m - tm0)) (hi2 : i2 = i1) (hi3 : i3 ≤ i2 + (m - tm1))
    (hd1 : d1 + e0 ≤ d0 + e1) (hd2 : d2 = d1) (hd3 : d3 + e2 ≤ d2 + e3)
    (hx1 : x1 = x0) (hdel1 : del1 + (m - vr1) ≤ del0 + (m - vr0))
    (hx2 : x2 + (m - vr2) ≤ x1 + (m - vr1)) (hdel2 : del2 = del1)
    (hxdel3 : x3 + del3 ≤ x2 + del2 + (m - vr2 + 1))
    (ha1 : a1 ≤ a0) (ha2 : a2 ≤ a1) (ha3 : a3 ≤ a2 + m)
    (hf1 : f1 ≤ f0) (hf2 : f2 ≤ f1) (hf3 : f3 ≤ f2 + 3 * m)
    (htr1_le : tr1 + e0 + r0 ≤ tr0 + e1 + r1) (ht1 : t1 = t0) (ht2 : t2 = t1)
    (ht3 : t3 ≤ t2 + (m + tr1 + eRem1 + (m - sc1) + 1))
    (hst3 : st3 ≤ st2 + (m - vr2)) :
    st3 + dl0 = st0 + dl3 ∧ e3 ≤ e0 + eRem0 ∧ r3 ≤ r0 + (m - sc0) ∧
    i3 ≤ i0 + (m - tm0) ∧ d3 + e0 ≤ d0 + e3 ∧ x3 + del3 ≤ x0 + del0 + (m - vr0 + 1) ∧
    a3 ≤ a0 + m ∧ f3 ≤ f0 + 3 * m ∧
    t3 ≤ t0 + (m + tr0 + eRem0 + (m - sc0) + 1) ∧ st3 ≤ st0 + (m - vr0) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

private theorem kwokBfsLoop_spec {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} {origHL : Fin m → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hadj_nodup : ∀ l, (adj l).Nodup)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    (hroot_free : ∀ v, origR v ≠ some root)
    (fuel : ℕ) :
    ∀ (s : KwokBfsState m r α),
      KwokBfsInv G0 adj w root origL origR s →
      KwokHLTrack origHL origR root s →
      m - (kwokVisitedRight s).card ≤ fuel →
      s.deltas.length ≤ m →
      (s.done = false → s.deltas.length ≤ (kwokVisitedRight s).card) →
      let s' := kwokBfsLoop adj w fuel s
      KwokBfsInv G0 adj w root origL origR s' ∧
      KwokHLTrack origHL origR root s' ∧
      s'.done = true ∧
      s'.deltas.length ≤ m ∧
      s'.cost.stages + s.deltas.length = s.cost.stages + s'.deltas.length ∧
      s'.cost.edgeScans ≤
        s.cost.edgeScans + ∑ l ∈ Finset.univ \ kwokScannedLeft s, (adj l).length ∧
      s'.cost.rPrimeChecks ≤ s.cost.rPrimeChecks + (m - (kwokScannedLeft s).card) ∧
      s'.cost.heapInserts ≤
        s.cost.heapInserts + (if s.done then 0 else m - (kwokTouchedMatched s).card) ∧
      s'.cost.heapDecKeys + s.cost.edgeScans ≤ s.cost.heapDecKeys + s'.cost.edgeScans ∧
      s'.cost.heapExtractMins + s'.cost.heapDeletes ≤
        s.cost.heapExtractMins + s.cost.heapDeletes +
          (if s.done then 0 else (m - (kwokVisitedRight s).card) + 1) ∧
      s'.cost.augSteps ≤ s.cost.augSteps + (if s.done then 0 else m) ∧
      s'.cost.deferredUpdates ≤ s.cost.deferredUpdates + (if s.done then 0 else 3 * m) ∧
      s'.cost.touchedReset ≤ s.cost.touchedReset +
        (if s.done then 0 else m + (kwokTouchedRight s).card +
          (∑ l ∈ Finset.univ \ kwokScannedLeft s, (adj l).length) +
          (m - (kwokScannedLeft s).card) + 1) ∧
      s'.cost.stages ≤ s.cost.stages + (if s.done then 0 else m - (kwokVisitedRight s).card) ∧
      s'.cost.maxHeapSize ≤ max s.cost.maxHeapSize m := by
  induction fuel with
  | zero =>
    intro s hs htr hfuel hdlm hdl
    unfold kwokBfsLoop
    by_cases hdone : s.done = true
    · exact ⟨hs, htr, hdone, hdlm, rfl, by omega, by omega, by simp [hdone], le_rfl,
        by simp [hdone], by simp [hdone], by simp [hdone], by simp [hdone], by simp [hdone],
        le_max_left _ _⟩
    · have hnd := Bool.eq_false_iff.mpr hdone
      have := card_kwokVisitedRight_lt hs.toKwokBfsTreeInv hnd
      omega
  | succ k ih =>
    intro s hs htr hfuel hdlm hdl
    by_cases hdone : s.done = true
    · have hstep : kwokBfsLoop adj w (k + 1) s = s := by
        conv_lhs => unfold kwokBfsLoop; simp only [hdone, ↓reduceIte]
      rw [hstep]
      exact ⟨hs, htr, hdone, hdlm, rfl, by omega, by omega, by simp [hdone], le_rfl,
        by simp [hdone], by simp [hdone], by simp [hdone], by simp [hdone], by simp [hdone],
        le_max_left _ _⟩
    · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
      have hdl_vr : s.deltas.length ≤ (kwokVisitedRight s).card := hdl hnd
      have hvr_lt_m : (kwokVisitedRight s).card < m :=
        card_kwokVisitedRight_lt hs.toKwokBfsTreeInv hnd
      obtain ⟨hinv1, hact1, he1, hrp1, hins1, hdec1, hex1, hdel1, haug1, hdef1, htr1_le,
        htr1_done, htr1_nd, _, hst1, hmh1⟩ :=
        kwokDrainQueue_spec hadj_iff hadj_nodup hw_pos m s hs (by omega)
      have htr1_hl : KwokHLTrack origHL origR root (kwokDrainQueue adj w m s) :=
        kwokDrainQueue_hlTrack hroot_free adj w m s htr
      have hdel1_eq_all : (kwokDrainQueue adj w m s).deltas = s.deltas :=
        kwokDrainQueue_deltas adj w m s
      have hstep0 : kwokBfsLoop adj w (k + 1) s =
          if (kwokDrainQueue adj w m s).done = true then kwokDrainQueue adj w m s
          else kwokBfsLoop adj w k (kwokIntroduce (kwokDrainQueue adj w m s)) := by
        conv_lhs => unfold kwokBfsLoop
        simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      rw [hstep0]
      revert hinv1 hact1 he1 hrp1 hins1 hdec1 hex1 hdel1 haug1 hdef1 htr1_le htr1_done htr1_nd
        hst1 hmh1 htr1_hl hdel1_eq_all
      generalize kwokDrainQueue adj w m s = s1
      intro hinv1 hact1 he1 hrp1 hins1 hdec1 hex1 hdel1 haug1 hdef1 htr1_le htr1_done htr1_nd
        hst1 hmh1 htr1_hl hdel1_eq_all
      by_cases hdone1 : s1.done = true
      · simp only [hdone1, ↓reduceIte]
        have hdl1 : s1.deltas.length ≤ m := by rw [hdel1_eq_all]; omega
        refine ⟨hinv1, htr1_hl, trivial, hdl1, by rw [hst1, hdel1_eq_all], he1, hrp1,
          by simp only [hdone1, hnd, ↓reduceIte, Bool.false_eq_true, add_zero] at hins1 ⊢
             exact hins1,
          hdec1,
          by simp only [hdone1, hnd, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
            Bool.and_self, add_zero] at hdel1 ⊢; omega,
          by simp only [hdone1, hnd, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
            Bool.and_self] at haug1 ⊢; exact haug1,
          by simp only [hdone1, hnd, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
            Bool.and_self] at hdef1 ⊢; omega,
          by have := htr1_done hdone1 hnd; simp only [hnd, Bool.false_eq_true, ↓reduceIte]; omega,
          by simp only [hnd, Bool.false_eq_true, ↓reduceIte]; omega, hmh1⟩
      · have hnd1 : s1.done = false := Bool.eq_false_iff.mpr hdone1
        simp only [hnd1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hq1, hsc1_sub, _, hvr1_le, _, _, _, hdel1_eq, _, he1_tel, hrp1_tel⟩ := hact1 hnd1
        have hdl1_len : s1.deltas.length = s.deltas.length := congrArg List.length hdel1_eq
        obtain ⟨hinv2, hact2, hdl2, he2, hrp2, hins2, hdec2, hex2, hdel2, haug2, hdef2, htr2_done,
          htr2_nd, hst2, hmh2⟩ := kwokIntroduce_spec hadj_iff hinv1 hnd1 hq1
        have htr2_hl : KwokHLTrack origHL origR root (kwokIntroduce s1) :=
          kwokIntroduce_hlTrack hadj_iff hroot_free hinv1 htr1_hl hnd1 hq1
        revert hinv2 hact2 hdl2 he2 hrp2 hins2 hdec2 hex2 hdel2 haug2 hdef2 htr2_done htr2_nd
          hst2 hmh2 htr2_hl
        generalize kwokIntroduce s1 = s2
        intro hinv2 hact2 hdl2 he2 hrp2 hins2 hdec2 hex2 hdel2 haug2 hdef2 htr2_done htr2_nd
          hst2 hmh2 htr2_hl
        have htr1_le' := htr1_le hnd1
        have htr1_nd' := htr1_nd hnd1
        have hvr1_lt_m : (kwokVisitedRight s1).card < m :=
          card_kwokVisitedRight_lt hinv1.toKwokBfsTreeInv hnd1
        by_cases hdone2 : s2.done = true
        · have hloop_id : kwokBfsLoop adj w k s2 = s2 := by cases k <;> simp [kwokBfsLoop, hdone2]
          rw [hloop_id]
          simp only [hnd1, hnd, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            Bool.false_and, add_zero] at hins1 hdel1 haug1 hdef1
          simp only [hdone2, ↓reduceIte, add_zero] at hex2 haug2 hdef2
          have htr2_done' := htr2_done hdone2
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
            kwokBfsLoop_done2_arith hvr_lt_m hvr1_le hvr1_lt_m hdl_vr hdl1_len hdl2
              he1 he2 hrp1 hrp2 hins1 hins2 hdec1 hdec2 hex1 hdel1 hex2 hdel2
              haug1 haug2 hdef1 hdef2 htr1_le' htr1_nd' htr2_done' hst1 hst2
          simp only [hnd, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hinv2, htr2_hl, hdone2, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
            hmh2 ▸ hmh1⟩
        · have hnd2 : s2.done = false := Bool.eq_false_iff.mpr hdone2
          obtain ⟨hscan2, htm2, htr2_eq, hvr2_lt⟩ := hact2 hnd2
          have hvr_lt : (kwokVisitedRight s).card < (kwokVisitedRight s2).card :=
            lt_of_le_of_lt hvr1_le hvr2_lt
          obtain ⟨hinv', htr_hl', hdone', hdl', hstg_eq', he', hrp', hins', hdec', hexdel', haug',
            hdef', htr', hst', hmh'⟩ :=
            ih s2 hinv2 htr2_hl (by omega) (by omega) (fun _ => by omega)
          revert hinv' htr_hl' hdone' hdl' hstg_eq' he' hrp' hins' hdec' hexdel' haug' hdef' htr'
            hst' hmh'
          generalize kwokBfsLoop adj w k s2 = s'
          intro hinv' htr_hl' hdone' hdl' hstg_eq' he' hrp' hins' hdec' hexdel' haug' hdef' htr'
            hst' hmh'
          simp only [hnd1, hnd, hnd2, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            Bool.false_and, add_zero] at hins1 hdel1 haug1 hdef1 hex2 haug2 hdef2
          simp only [hnd2, Bool.false_eq_true, ↓reduceIte] at hins' hexdel' haug' hdef' htr' hst'
          have htr2_nd' := htr2_nd hnd2
          rw [hscan2] at he' hrp' htr'
          rw [htm2] at hins'
          rw [htr2_eq] at htr'
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
            kwokBfsLoop_cont_arith hvr_lt_m hvr1_le hvr2_lt
              hdl1_len hdl2 hst1 hst2 hstg_eq' he1_tel he2 he' hrp1_tel hrp2 hrp'
              hins1 hins2 hins' hdec1 hdec2 hdec' hex1 hdel1 hex2 hdel2 hexdel'
              haug1 haug2 haug' hdef1 hdef2 hdef' htr1_le' htr1_nd' htr2_nd' htr' hst'
          simp only [hnd, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hinv', htr_hl', hdone', hdl', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
            (hmh2 ▸ hmh').trans (max_le hmh1 (le_max_right _ _))⟩

/-- Full specification of one Kwok BFS phase (`runKwokBfsPhase`), proving **Theorem 4.3.2** and
**Theorem 4.4.1** together with exact per-BFS operation counts (`Section 4.6`,
`main.tex:1035–1044`), potential monotonicity `∀ l, res.hL l ≤ hL l`, and total dual-step bound
`res.deltas.sum ≤ hL root` (`Section 5.1`, `main.tex:1071`). -/
theorem runKwokBfsPhase_spec {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} {hL : Fin m → α} {hR : Fin r → α}
    {pairL : Fin m → Option (Fin r)} {pairR : Fin r → Option (Fin m)}
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hadj_nodup : ∀ l, (adj l).Nodup)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    (hinv : KwokOuterInv G0 w hL hR pairL pairR)
    (cost : KwokCost) {root : Fin m} {rPrime : Fin r}
    (hroot : pairL root = none) (hrP : pairR rPrime = none) :
    let res := runKwokBfsPhase adj w hL hR pairL pairR cost root rPrime
    let E_adj := ∑ l : Fin m, (adj l).length
    KwokOuterInv G0 w res.hL res.hR res.pairL res.pairR ∧
    matchedLeft (pairToMatching res.pairL) = insert root (matchedLeft (pairToMatching pairL)) ∧
    matchedRight (pairToMatching pairL) ⊆ matchedRight (pairToMatching res.pairL) ∧
    (pairToMatching res.pairL).card = (pairToMatching pairL).card + 1 ∧
    (∀ l, res.hL l ≤ hL l) ∧
    res.deltas.sum ≤ hL root ∧
    res.deltas.length ≤ m ∧
    (∀ d ∈ res.deltas, 0 < d) ∧
    res.cost.stages = cost.stages + res.deltas.length ∧
    res.cost.edgeScans ≤ cost.edgeScans + E_adj ∧
    res.cost.rPrimeChecks ≤ cost.rPrimeChecks + m ∧
    res.cost.heapInserts ≤ cost.heapInserts + m ∧
    res.cost.heapDecKeys ≤ cost.heapDecKeys + E_adj ∧
    res.cost.heapExtractMins + res.cost.heapDeletes ≤
      cost.heapExtractMins + cost.heapDeletes + m + 1 ∧
    res.cost.augSteps ≤ cost.augSteps + m ∧
    res.cost.deferredUpdates ≤ cost.deferredUpdates + 3 * m ∧
    res.cost.touchedReset ≤ cost.touchedReset + 2 * m + E_adj + 1 ∧
    res.cost.stages ≤ cost.stages + m ∧
    res.cost.maxHeapSize ≤ max cost.maxHeapSize m := by
  dsimp only [runKwokBfsPhase]
  set init : KwokBfsState m r α :=
    { hL := hL, hR := hR, pairL := pairL, pairR := pairR
      stageL := fun l => if l = root then some 0 else none
      stageR := fun _ => none
      queue := [root], parentR := fun _ => none, slack' := fun _ => ⊤
      heap := ∅, rPrime := rPrime, rStar := rPrime
      deltas := [], sumDelta := 0, done := false, cost := cost }
  have heffL0 : effHL init = hL := by
    funext l
    by_cases hl : l = root
    · rw [effHL_of_stage_some (j := 0) (by simp [init, hl])]
      simp [init, suffixSum_nil]
    · rw [effHL_of_stage_none (by simp [init, hl])]
  have heffR0 : effHR init = hR := by
    funext v
    exact effHR_of_stage_none (s := init) rfl
  have hroot_free : ∀ v, pairR v ≠ some root := fun v hv => by
    have := (hinv.mp root v).mpr hv; rw [hroot] at this; cases this
  have hinit : KwokBfsInv G0 adj w root pairL pairR init := by
    refine ⟨⟨hinv.mp,
      by simp only [init, Bool.false_eq_true, ↓reduceIte, heffL0, heffR0]; exact hinv.feas,
      (fun l v hlv => by
        simp only [init, Bool.false_eq_true, ↓reduceIte, heffL0, heffR0]; exact hinv.tight l v hlv),
      (fun v hv => by
        simp only [init, Bool.false_eq_true, ↓reduceIte, heffR0]; exact hinv.hR_unmatched v hv),
      (fun v => by
        simp only [init, Bool.false_eq_true, ↓reduceIte, heffR0]; exact hinv.hR_nonneg v),
      (fun l => by
        simp only [init, Bool.false_eq_true, ↓reduceIte, heffL0]; exact hinv.hL_nonneg l),
      (fun ht => by cases ht), (fun _ => ⟨rfl, rfl⟩), (fun _ => hroot),
      (fun _ => by simp [init]), (fun _ => hrP), (fun _ => hrP),
      (fun _ _ hv => by simp [init] at hv),
      (fun _ l hl => Or.inl (by simpa [init] using hl)),
      (fun _ l hl => ⟨[], (by simpa [init] using hl : l = root) ▸ TreePath.root,
        fun _ he => by simp at he⟩),
      (fun _ => List.nodup_singleton _),
      (fun _ l hl => by simp [init, List.mem_singleton.mp hl]),
      (fun _ l j hj => by
        simp only [init] at hj ⊢
        split_ifs at hj
        cases hj; exact le_rfl),
      (fun _ _ _ hj => by simp [init] at hj),
      (fun _ => rfl), (fun _ hd => by simp [init] at hd),
      (fun _ v => by simp [init]), (fun _ _ _ => le_rfl)⟩,
      (fun _ _ _ => WithTop.coe_lt_top 0), (fun _ _ _ _ h => nomatch h),
      (fun _ u hu hunot _ _ _ => absurd (by simpa [init] using hu) (by simpa [init] using hunot))⟩
  have htr0_hl : KwokHLTrack hL pairR root init :=
    ⟨fun _ => ⟨rfl, rfl, by simp [init], fun _ hd => by simp [init] at hd⟩, fun ht => by cases ht⟩
  have hscan0 : kwokScannedLeft init = ∅ := by ext l; simp [mem_kwokScannedLeft, init]
  have hvr0 : kwokVisitedRight init = ∅ := by ext v; simp [mem_kwokVisitedRight, init]
  have htr0 : kwokTouchedRight init = ∅ := by ext v; simp [mem_kwokTouchedRight, init]
  have htm0 : kwokTouchedMatched init = ∅ := by ext v; simp [mem_kwokTouchedMatched, init]
  obtain ⟨hinv', htr_hl', hdone', hdl', hstg_eq', he', hrp', hins', hdec', hexdel', haug', hdef',
    htr', hst', hmh'⟩ := kwokBfsLoop_spec hadj_iff hadj_nodup hw_pos hroot_free m init hinit
      htr0_hl (by simp [hvr0]) (by simp [init]) (fun _ => by simp [init])
  obtain ⟨hML, hMR, hcard⟩ := hinv'.done_grow hdone'
  obtain ⟨hhL_le, hhL_root⟩ := htr_hl'.done hdone'
  have hsum_le : (kwokBfsLoop adj w m init).deltas.sum ≤ hL root := by
    have hnn : 0 ≤ (kwokBfsLoop adj w m init).hL root := by
      simpa [hdone'] using hinv'.hL_nonneg root
    rw [hhL_root] at hnn
    exact sub_nonneg.mp hnn
  refine ⟨⟨hinv'.mp, by simpa [hdone'] using hinv'.feas,
      fun l v hlv => by simpa [hdone'] using hinv'.tight l v hlv,
      fun v hv => by simpa [hdone'] using hinv'.hR_unmatched v hv,
      fun v => by simpa [hdone'] using hinv'.hR_nonneg v,
      fun l => by simpa [hdone'] using hinv'.hL_nonneg l⟩,
    hML, hMR, hcard, hhL_le, hsum_le, hdl', hinv'.deltas_pos,
    by simpa [init] using hstg_eq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [init, hscan0] using he'
  · simpa [init, hscan0] using hrp'
  · simpa [init, htm0] using hins'
  · have he'' : (kwokBfsLoop adj w m init).cost.edgeScans ≤
        cost.edgeScans + ∑ l : Fin m, (adj l).length := by
      simpa [init, hscan0] using he'
    have hdec'' : (kwokBfsLoop adj w m init).cost.heapDecKeys + cost.edgeScans ≤
        cost.heapDecKeys + (kwokBfsLoop adj w m init).cost.edgeScans := hdec'
    omega
  · have h1 : (kwokBfsLoop adj w m init).cost.heapExtractMins +
        (kwokBfsLoop adj w m init).cost.heapDeletes ≤
        cost.heapExtractMins + cost.heapDeletes + (m + 1) := by
      simpa [init, hvr0] using hexdel'
    omega
  · simpa [init] using haug'
  · simpa [init] using hdef'
  · have htr'' : (kwokBfsLoop adj w m init).cost.touchedReset ≤
        cost.touchedReset + (m + 0 + (∑ l : Fin m, (adj l).length) + m + 1) := by
      simpa [init, htr0, hscan0] using htr'
    omega
  · simpa [init, hvr0] using hst'
  · simpa [init] using hmh'

end KwokIntroduceProofs

/-! ### Precision-Grid Preservation Across a Full Kwok BFS Phase (`Section 5.1`) -/

section KwokPhaseGridProofs

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]

private theorem kwokExtractZeroMin_grid {p : α} (fuel : ℕ) :
    ∀ s : KwokBfsState m r α, GridTrack p s → GridTrack p (kwokExtractZeroMin fuel s) := by
  induction fuel with
  | zero => intro _ hg; exact hg
  | succ k ih =>
    intro s hg
    unfold kwokExtractZeroMin
    split_ifs with hdone
    · exact hg
    · cases heapMin s.heap s.slack' with
      | none => exact hg
      | some v =>
        dsimp only
        have hg_e : GridTrack p
            { s with
              heap := s.heap.erase v
              cost := { s.cost with heapExtractMins := s.cost.heapExtractMins + 1 } } :=
          ⟨hg.hL, hg.hR, hg.deltas, hg.sumDelta, hg.slack'⟩
        split_ifs
        · exact kwokAdvance_grid hg_e v
        · exact ih _ (kwokAdvance_grid hg_e v)
        · exact hg

private theorem kwokIntroduce_grid {p : α} {s : KwokBfsState m r α} (hg : GridTrack p s) :
    GridTrack p (kwokIntroduce s) := by
  unfold kwokIntroduce
  let mv : WithTop α :=
    match heapMin s.heap s.slack' with
    | none => s.slack' s.rStar
    | some v => min (s.slack' s.rStar) (s.slack' v)
  change GridTrack p (match mv with
    | ⊤ => s
    | (val : α) =>
      let δ := val - s.sumDelta
      let s1 : KwokBfsState m r α :=
        { s with
          deltas := s.deltas ++ [δ]
          sumDelta := s.sumDelta + δ
          cost := { s.cost with stages := s.cost.stages + 1 } }
      if s1.slack' s1.rStar = (s1.sumDelta : WithTop α) then kwokAdvance s1 s1.rStar
      else kwokExtractZeroMin m s1)
  cases hmv : mv with
  | top => exact hg
  | coe val =>
    have hval : OnPrecisionGrid p val := by
      dsimp only [mv] at hmv
      cases hhm : heapMin s.heap s.slack' with
      | none =>
        rw [hhm] at hmv; exact hg.slack' s.rStar val hmv
      | some v =>
        rw [hhm] at hmv
        rcases min_cases (s.slack' s.rStar) (s.slack' v) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hg.slack' s.rStar val (h.symm.trans hmv)
        · exact hg.slack' v val (h.symm.trans hmv)
    have hδ : OnPrecisionGrid p (val - s.sumDelta) := onPrecisionGrid_sub hval hg.sumDelta
    have hg1 : GridTrack p
        { s with
          deltas := s.deltas ++ [val - s.sumDelta]
          sumDelta := s.sumDelta + (val - s.sumDelta)
          cost := { s.cost with stages := s.cost.stages + 1 } } := by
      refine ⟨hg.hL, hg.hR, fun d hd => ?_, onPrecisionGrid_add hg.sumDelta hδ, hg.slack'⟩
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd' | rfl
      · exact hg.deltas d hd'
      · exact hδ
    dsimp only
    split_ifs
    · exact kwokAdvance_grid hg1 s.rStar
    · exact kwokExtractZeroMin_grid m _ hg1

private theorem kwokBfsLoop_grid {p : α} (adj : Fin m → List (Fin r))
    {w : Fin m × Fin r → α} (hw : ∀ l v, OnPrecisionGrid p (w (l, v))) (fuel : ℕ) :
    ∀ s : KwokBfsState m r α, GridTrack p s → GridTrack p (kwokBfsLoop adj w fuel s) := by
  induction fuel with
  | zero => intro _ hg; exact hg
  | succ k ih =>
    intro s hg
    unfold kwokBfsLoop
    split_ifs with hdone
    · exact hg
    · dsimp only
      have h1 := kwokDrainQueue_grid adj hw m s hg
      split_ifs
      · exact h1
      · exact ih _ (kwokIntroduce_grid h1)

/-- **Precision-grid preservation of `runKwokBfsPhase`** (`Section 5.1`, `main.tex:1071`):
if all edge weights and initial potentials lie on the grid `ℤ · p`, then all updated potentials
and every dual increment `δ ∈ res.deltas` also lie on `ℤ · p`. -/
theorem runKwokBfsPhase_onPrecisionGrid {p : α} (adj : Fin m → List (Fin r))
    {w : Fin m × Fin r → α} {hL : Fin m → α} {hR : Fin r → α}
    (hw : ∀ l v, OnPrecisionGrid p (w (l, v)))
    (hhL : ∀ l, OnPrecisionGrid p (hL l)) (hhR : ∀ v, OnPrecisionGrid p (hR v))
    (pairL : Fin m → Option (Fin r)) (pairR : Fin r → Option (Fin m))
    (cost : KwokCost) (root : Fin m) (rPrime : Fin r) :
    let res := runKwokBfsPhase adj w hL hR pairL pairR cost root rPrime
    (∀ l, OnPrecisionGrid p (res.hL l)) ∧
    (∀ v, OnPrecisionGrid p (res.hR v)) ∧
    (∀ d ∈ res.deltas, OnPrecisionGrid p d) := by
  dsimp only [runKwokBfsPhase]
  let init : KwokBfsState m r α :=
    { hL := hL, hR := hR, pairL := pairL, pairR := pairR
      stageL := fun l => if l = root then some 0 else none
      stageR := fun _ => none
      queue := [root], parentR := fun _ => none, slack' := fun _ => ⊤
      heap := ∅, rPrime := rPrime, rStar := rPrime
      deltas := [], sumDelta := 0, done := false, cost := cost }
  have hg := kwokBfsLoop_grid adj hw m init
    ⟨hhL, hhR, (fun _ h => by simp [init] at h), onPrecisionGrid_zero p, (fun _ _ h => nomatch h)⟩
  exact ⟨hg.hL, hg.hR, hg.deltas⟩

end KwokPhaseGridProofs

end Papers.arxiv_2502_20889
