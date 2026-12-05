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

public import Papers.arxiv_2502_20889.MateArrays
public import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Section 3.2 BFS Engine for the Non-Line-Covering Hungarian Algorithm (`arXiv:2502.20889`)

Executable BFS queue-draining core (`BFS` and `Advance`, `main.tex:450–556`) and invariants for
Shawxing Kwok, *A Faster Algorithm for Maximum Weight Matching on Unrestricted Bipartite Graphs*
(`arXiv:2502.20889`). Dual-adjustment phase termination lives in
`Papers.arxiv_2502_20889.HungarianPhase`, and all outer Section 3 theorems live in
`Papers.arxiv_2502_20889.Hungarian`.

## Main definitions

* `HungarianCost`, `BfsState`: instrumented BFS state (`main.tex:450–556`).
* `bfsAdvance`, `bfsScanRow`, `bfsDrainQueue`, `initLabelL`: executable queue-draining and
  initial-labeling procedures for Section 3.2.
* `OuterInv`, `BfsTreeInv`, `BfsInv`, `scannedLeft`, `visitedRight`: outer and inner BFS
  invariants.

## Main results

* `bfsAdvance_spec_general`, `bfsScanRow_spec`, `bfsDrainQueue_spec`: invariant preservation,
  queue draining, and tight `O(m · r)` telescoping edge-scan bounds.
* `bfsScanRow_stops_at_zero_unmatched`, `le_initLabelL`, `initLabelL_eq_zero`: fast zero-row
  termination and initial vertex-labeling bounds.
-/

public section

namespace Papers.arxiv_2502_20889

open Finset
open Cslib.Algorithms.Lean.MaxFlow

section Algorithm

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Exact operation counters for Section 3.4 complexity analysis (`main.tex:595–611`). -/
structure HungarianCost where
  /-- Number of inner-loop edge inspections (`ForEach r ∈ R`). -/
  edgeScans : ℕ := 0
  /-- Number of vertex-labeling (`h`) adjustments performed. -/
  dualAdjusts : ℕ := 0
  /-- Total vertex updates across all `h` adjustments (`|T.L| + |T.R| + |R - T.R|`). -/
  dualWork : ℕ := 0
  /-- Total edges flipped along augmenting paths. -/
  augSteps : ℕ := 0

/-- State of one BFS phase (`main.tex:450–556`). -/
structure BfsState (m r : ℕ) (α : Type*) where
  /-- Left vertex potentials `l.h`. -/
  hL : Fin m → α
  /-- Right vertex potentials `r.h`. -/
  hR : Fin r → α
  /-- Left mate array `l.pair`. -/
  pairL : Fin m → Option (Fin r)
  /-- Right mate array `r.pair`. -/
  pairR : Fin r → Option (Fin m)
  /-- Visited left vertices `T.L`. -/
  visL : Fin m → Bool
  /-- Visited right vertices `T.R`. -/
  visR : Fin r → Bool
  /-- BFS queue `Q`. -/
  queue : List (Fin m)
  /-- Parent pointers `r.π`. -/
  parentR : Fin r → Option (Fin m)
  /-- Slack table `r.slack` (`⊤` represents `∞`). -/
  slack : Fin r → WithTop α
  /-- True once an augmenting path `p↑` has been found and applied. -/
  done : Bool
  /-- Instrumented step counters. -/
  cost : HungarianCost

/-- `Advance(Q, v)` (`main.tex:522–556`): marks `v` visited; if `v` is matched, enqueues its mate;
otherwise applies the augmenting path `p↑` via `augmentChain` and sets `done := true`. -/
@[expose] def bfsAdvance (s : BfsState m r α) (v : Fin r) : BfsState m r α :=
  let visR' := Function.update s.visR v true
  match s.pairR v with
  | some l' =>
    { s with
      visR := visR'
      visL := Function.update s.visL l' true
      queue := s.queue ++ [l'] }
  | none =>
    let res := augmentChain s.parentR m (some v) s.pairL s.pairR
    { s with
      visR := visR'
      pairL := res.1
      pairR := res.2.1
      done := true
      cost := { s.cost with augSteps := s.cost.augSteps + res.2.2 } }

/-- Inner loop of `BFS` (`main.tex:458–483`): scan remaining right vertices from `u`. -/
@[expose] def bfsScanRow (w : Fin m × Fin r → α) (u : Fin m) :
    List (Fin r) → BfsState m r α → BfsState m r α
  | [], s => s
  | v :: vs, s =>
    if s.done then s
    else
      let s := { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 } }
      if s.visR v then
        bfsScanRow w u vs s
      else
        let d := s.hL u + s.hR v - w (u, v)
        if d = 0 then
          let s1 := bfsAdvance { s with parentR := Function.update s.parentR v (some u) } v
          if s1.done then s1 else bfsScanRow w u vs s1
        else if (d : WithTop α) < s.slack v then
          bfsScanRow w u vs
            { s with
              slack := Function.update s.slack v (d : WithTop α)
              parentR := Function.update s.parentR v (some u) }
        else
          bfsScanRow w u vs s

/-- `Repeat Q is empty` loop of `BFS` (`main.tex:455–484`): scans the head `u` of `Q` and then
removes `u` from the head of `Q` (identical to dequeuing `u` before scanning since `bfsAdvance`
only enqueues at the tail). -/
@[expose] def bfsDrainQueue (w : Fin m × Fin r → α) : ℕ → BfsState m r α → BfsState m r α
  | 0, s => s
  | fuel + 1, s =>
    if s.done then s
    else
      match s.queue with
      | [] => s
      | u :: _ =>
        let s1 := bfsScanRow w u (List.finRange r) s
        if s1.done then s1
        else bfsDrainQueue w fuel { s1 with queue := s1.queue.tail }

/-- Initial left vertex labeling `l.h = max { w(l, v) : v ∈ R }` (`main.tex:255, 391`), defaulting
to `0` when `r = 0`. -/
@[expose] def initLabelL (w : Fin m × Fin r → α) (l : Fin m) : α :=
  if hr : 0 < r then
    let v0 : Fin r := ⟨0, hr⟩
    (List.finRange r).foldl (fun acc v => max acc (w (l, v))) (w (l, v0))
  else 0

end Algorithm

/-! ### Invariants and Queue-Draining Specifications -/

section BfsCoreProofs

variable {m r : ℕ} {α : Type*}

/-- Left vertices already completely scanned during the current BFS phase. -/
@[expose] def scannedLeft (s : BfsState m r α) : Finset (Fin m) :=
  Finset.univ.filter fun l => s.visL l = true ∧ l ∉ s.queue

/-- Right vertices currently in the alternating tree `T.R`. -/
@[expose] def visitedRight (s : BfsState m r α) : Finset (Fin r) :=
  Finset.univ.filter fun v => s.visR v = true

/-- Membership characterization for `scannedLeft`. -/
theorem mem_scannedLeft {s : BfsState m r α} {l : Fin m} :
    l ∈ scannedLeft s ↔ s.visL l = true ∧ l ∉ s.queue := by
  simp [scannedLeft]

/-- Membership characterization for `visitedRight`. -/
theorem mem_visitedRight {s : BfsState m r α} {v : Fin r} :
    v ∈ visitedRight s ↔ s.visR v = true := by
  simp [visitedRight]

/-- At most `m` left vertices can be scanned in a BFS phase. -/
theorem card_scannedLeft_le (s : BfsState m r α) : (scannedLeft s).card ≤ m := by
  have h := Finset.card_le_univ (scannedLeft s)
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- Outer loop invariant of Procedure 3.1 (encapsulating feasibility, tightness, Corollaries
3.1.4 and 3.1.5, and preservation of initial potentials on unmatched left vertices). -/
structure OuterInv [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (w : Fin m × Fin r → α) (hL : Fin m → α) (hR : Fin r → α)
    (pairL : Fin m → Option (Fin r)) (pairR : Fin r → Option (Fin m)) : Prop where
  /-- `pairL` and `pairR` are inverse partial bijections. -/
  mp : MatchingPair pairL pairR
  /-- `(hL, hR)` is a feasible vertex labeling of the complete graph. -/
  feas : IsFeasibleLabeling (completeBipartite (Fin m) (Fin r)) w hL hR
  /-- Every matched edge is in the equality subgraph `E_h`. -/
  tight : ∀ l v, pairL l = some v → w (l, v) = hL l + hR v
  /-- Corollary 3.1.4: every unmatched right vertex has potential `0`. -/
  hR_unmatched : ∀ v, pairR v = none → hR v = 0
  /-- Corollary 3.1.5: every right vertex has non-negative potential. -/
  hR_nonneg : ∀ v, 0 ≤ hR v
  /-- Unmatched left vertices still retain their initial potential `initLabelL w l`. -/
  hL_unmatched : ∀ l, pairL l = none → hL l = initLabelL w l

/-- Tree-and-duality core of `BfsInv` independent of slack positivity (used while advancing
newly tightened zero-slack vertices in `bfsAdvanceZeroSlack`). -/
structure BfsTreeInv [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (w : Fin m × Fin r → α) (root : Fin m)
    (origL : Fin m → Option (Fin r)) (origR : Fin r → Option (Fin m))
    (s : BfsState m r α) : Prop where
  /-- Mate consistency. -/
  mp : MatchingPair s.pairL s.pairR
  /-- Labeling feasibility. -/
  feas : IsFeasibleLabeling (completeBipartite (Fin m) (Fin r)) w s.hL s.hR
  /-- Tightness of all matched edges. -/
  tight : ∀ l v, s.pairL l = some v → w (l, v) = s.hL l + s.hR v
  /-- Corollary 3.1.4: unmatched right vertices have `r.h = 0`. -/
  hR_unmatched : ∀ v, s.pairR v = none → s.hR v = 0
  /-- Corollary 3.1.5: all right vertices have `r.h ≥ 0`. -/
  hR_nonneg : ∀ v, 0 ≤ s.hR v
  /-- Unmatched left vertices other than active `root` keep `initLabelL`. -/
  hL_unmatched : ∀ l, s.pairL l = none → (s.done = false → l ≠ root) → s.hL l = initLabelL w l
  /-- Augmentation postcondition when `done = true`. -/
  done_grow : s.done = true →
    matchedLeft (pairToMatching s.pairL) = insert root (matchedLeft (pairToMatching origL)) ∧
    matchedRight (pairToMatching origL) ⊆ matchedRight (pairToMatching s.pairL) ∧
    (pairToMatching s.pairL).card = (pairToMatching origL).card + 1
  /-- While searching, the matching is unchanged. -/
  active_eq : s.done = false → s.pairL = origL ∧ s.pairR = origR
  /-- While searching, `root` is unmatched. -/
  root_free : s.done = false → s.pairL root = none
  /-- While searching, `root ∈ T.L`. -/
  root_vis : s.done = false → s.visL root = true
  /-- Every vertex in `T.R` is matched to a vertex in `T.L`. -/
  visR_matched : s.done = false → ∀ v, s.visR v = true →
    ∃ l, s.pairR v = some l ∧ s.visL l = true
  /-- Every vertex in `T.L` is either `root` or matched to a vertex in `T.R`. -/
  visL_matched_or_root : s.done = false → ∀ l, s.visL l = true →
    l = root ∨ ∃ v, s.pairL l = some v ∧ s.visR v = true
  /-- Every vertex in `T.L` is reachable from `root` by a tight alternating tree path. -/
  visL_tree : s.done = false → ∀ l, s.visL l = true →
    ∃ es, TreePath root s.pairL s.parentR l es ∧
      (∀ e ∈ es, w e = s.hL e.1 + s.hR e.2 ∧ s.visL e.1 = true ∧ s.visR e.2 = true)
  /-- Queue elements are distinct. -/
  queue_nodup : s.done = false → s.queue.Nodup
  /-- Every queued vertex lies in `T.L`. -/
  queue_visL : s.done = false → ∀ l ∈ s.queue, s.visL l = true

/-- Inner invariant of a BFS phase rooted at `root`. -/
structure BfsInv [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (w : Fin m × Fin r → α) (root : Fin m)
    (origL : Fin m → Option (Fin r)) (origR : Fin r → Option (Fin m))
    (s : BfsState m r α) : Prop where
  /-- Mate consistency. -/
  mp : MatchingPair s.pairL s.pairR
  /-- Labeling feasibility. -/
  feas : IsFeasibleLabeling (completeBipartite (Fin m) (Fin r)) w s.hL s.hR
  /-- Tightness of all matched edges. -/
  tight : ∀ l v, s.pairL l = some v → w (l, v) = s.hL l + s.hR v
  /-- Corollary 3.1.4: unmatched right vertices have `r.h = 0`. -/
  hR_unmatched : ∀ v, s.pairR v = none → s.hR v = 0
  /-- Corollary 3.1.5: all right vertices have `r.h ≥ 0`. -/
  hR_nonneg : ∀ v, 0 ≤ s.hR v
  /-- Unmatched left vertices other than active `root` keep `initLabelL`. -/
  hL_unmatched : ∀ l, s.pairL l = none → (s.done = false → l ≠ root) → s.hL l = initLabelL w l
  /-- Augmentation postcondition when `done = true`. -/
  done_grow : s.done = true →
    matchedLeft (pairToMatching s.pairL) = insert root (matchedLeft (pairToMatching origL)) ∧
    matchedRight (pairToMatching origL) ⊆ matchedRight (pairToMatching s.pairL) ∧
    (pairToMatching s.pairL).card = (pairToMatching origL).card + 1
  /-- While searching, the matching is unchanged. -/
  active_eq : s.done = false → s.pairL = origL ∧ s.pairR = origR
  /-- While searching, `root` is unmatched. -/
  root_free : s.done = false → s.pairL root = none
  /-- While searching, `root ∈ T.L`. -/
  root_vis : s.done = false → s.visL root = true
  /-- Every vertex in `T.R` is matched to a vertex in `T.L`. -/
  visR_matched : s.done = false → ∀ v, s.visR v = true →
    ∃ l, s.pairR v = some l ∧ s.visL l = true
  /-- Every vertex in `T.L` is either `root` or matched to a vertex in `T.R`. -/
  visL_matched_or_root : s.done = false → ∀ l, s.visL l = true →
    l = root ∨ ∃ v, s.pairL l = some v ∧ s.visR v = true
  /-- Every vertex in `T.L` is reachable from `root` by a tight alternating tree path. -/
  visL_tree : s.done = false → ∀ l, s.visL l = true →
    ∃ es, TreePath root s.pairL s.parentR l es ∧
      (∀ e ∈ es, w e = s.hL e.1 + s.hR e.2 ∧ s.visL e.1 = true ∧ s.visR e.2 = true)
  /-- Queue elements are distinct. -/
  queue_nodup : s.done = false → s.queue.Nodup
  /-- Every queued vertex lies in `T.L`. -/
  queue_visL : s.done = false → ∀ l ∈ s.queue, s.visL l = true
  /-- Every unvisited right vertex has strictly positive slack. -/
  slack_pos : s.done = false → ∀ v, s.visR v = false → ((0 : α) : WithTop α) < s.slack v
  /-- Every finite slack is attained by `parentR v ∈ T.L`. -/
  slack_attained : s.done = false → ∀ v (d : α), s.visR v = false → s.slack v = (d : WithTop α) →
    ∃ u, s.parentR v = some u ∧ s.visL u = true ∧ s.hL u + s.hR v - w (u, v) = d
  /-- For every scanned `u ∈ T.L`, `slack v ≤ hL u + hR v - w (u, v)`. -/
  slack_le_scanned : s.done = false → ∀ u, s.visL u = true → u ∉ s.queue →
    ∀ v, s.visR v = false → s.slack v ≤ (↑(s.hL u + s.hR v - w (u, v)) : WithTop α)

variable [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- While searching, fewer than `m` right vertices belong to `T.R`. -/
theorem card_visitedRight_lt {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : BfsState m r α} (hs : BfsInv w root origL origR s) (hnd : s.done = false) :
    (visitedRight s).card < m := by
  have hsub : visitedRight s ⊆ matchedRight (pairToMatching s.pairL) := by
    intro v hv
    have hv' : s.visR v = true := (Finset.mem_filter.mp hv).2
    obtain ⟨l, hl, _⟩ := hs.visR_matched hnd v hv'
    rw [mem_matchedRight_pairToMatching hs.mp, hl]
    rfl
  exact (Finset.card_le_card hsub).trans_lt (card_matchedRight_lt_left hs.mp (hs.root_free hnd))

/-- Slack-independent specification for `bfsAdvance` allowing `parentR` to have just been updated
at `v`. -/
theorem bfsAdvance_spec_tree {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : BfsState m r α} (hs : BfsTreeInv w root origL origR s) (hndone : s.done = false)
    {u : Fin m} {v : Fin r} {par' : Fin r → Option (Fin m)}
    (hu : s.visL u = true) (hv : s.visR v = false) (htight : w (u, v) = s.hL u + s.hR v)
    (hpar_v : par' v = some u) (hpar_ne : ∀ x, x ≠ v → par' x = s.parentR x) :
    let s' := bfsAdvance { s with parentR := par' } v
    BfsTreeInv w root origL origR s' ∧
    (s'.done = false →
      (visitedRight s).card < (visitedRight s').card ∧
      scannedLeft s' = scannedLeft s ∧
      s'.hL = s.hL ∧ s'.hR = s.hR ∧ s'.slack = s.slack ∧
      (∀ x, s.visR x = true → s'.visR x = true) ∧
      (∀ x, x ≠ v → s'.parentR x = s.parentR x) ∧
      (∀ u₀, s.queue.head? = some u₀ → s'.queue.head? = some u₀) ∧
      s'.cost = s.cost) ∧
    (s'.done = true →
      s'.cost.edgeScans = s.cost.edgeScans ∧
      s'.cost.dualAdjusts = s.cost.dualAdjusts ∧
      s'.cost.dualWork = s.cost.dualWork ∧
      s'.cost.augSteps ≤ s.cost.augSteps + m) := by
  have hpar_eq : par' = Function.update s.parentR v (some u) := by
    funext x
    by_cases hxv : x = v
    · subst hxv; simp [hpar_v]
    · simp [Function.update_of_ne hxv, hpar_ne x hxv]
  have htree_upd : ∀ l, s.visL l = true →
      ∃ es, TreePath root s.pairL par' l es ∧
        (∀ e ∈ es, w e = s.hL e.1 + s.hR e.2 ∧ s.visL e.1 = true ∧ s.visR e.2 = true) := by
    intro l hl
    obtain ⟨es, hp, ht⟩ := hs.visL_tree hndone l hl
    have hv_not : v ∉ es.map Prod.snd := fun hm => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have := (ht e he).2.2
      rw [hv] at this
      cases this
    refine ⟨es, ?_, ht⟩
    rw [hpar_eq]
    exact hp.update_parentR hv_not
  obtain ⟨es_u, hpath_u, htight_u⟩ := htree_upd u hu
  have hroot_free := hs.root_free hndone
  have ⟨heqL, heqR⟩ := hs.active_eq hndone
  unfold bfsAdvance
  dsimp only
  cases hpair_v : s.pairR v with
  | none =>
    dsimp only
    obtain ⟨hmp', hML', hMR', hcard', hedges', hsteps'⟩ :=
      lemma_3_1_1_augment hs.mp hpath_u hroot_free hpar_v hpair_v le_rfl
    refine ⟨?_, (fun hf => by cases hf), (fun _ => ⟨rfl, rfl, rfl, by omega⟩)⟩
    refine ⟨hmp', hs.feas, ?_, ?_, hs.hR_nonneg, ?_, ?_,
      (fun hf => by cases hf), (fun hf => by cases hf), (fun hf => by cases hf),
      (fun hf => by cases hf), (fun hf => by cases hf), (fun hf => by cases hf),
      (fun hf => by cases hf), (fun hf => by cases hf)⟩
    · intro l w' hlw'
      rcases hedges' l w' hlw' with h1 | h2 | h3
      · exact hs.tight l w' h1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact htight
      · exact (htight_u (l, w') h3).1
    · intro v' hv'
      dsimp only at hv'
      have hnot : v' ∉ matchedRight (pairToMatching
          (augmentChain par' m (some v) s.pairL s.pairR).1) := by
        rw [mem_matchedRight_pairToMatching hmp', hv']; simp
      have hnot_old : v' ∉ matchedRight (pairToMatching s.pairL) := fun hm =>
        hnot (hMR' ▸ Finset.mem_insert_of_mem hm)
      rw [mem_matchedRight_pairToMatching hs.mp] at hnot_old
      have hnone : s.pairR v' = none := by
        cases h : s.pairR v' with
        | none => rfl
        | some _ => simp [h] at hnot_old
      exact hs.hR_unmatched v' hnone
    · intro l hl _
      dsimp only at hl
      have hnot : l ∉ matchedLeft (pairToMatching
          (augmentChain par' m (some v) s.pairL s.pairR).1) := by
        rw [mem_matchedLeft_pairToMatching, hl]; simp
      have hne_root : l ≠ root := fun heq => hnot (hML' ▸ heq ▸ Finset.mem_insert_self _ _)
      have hnot_old : l ∉ matchedLeft (pairToMatching s.pairL) := fun hm =>
        hnot (hML' ▸ Finset.mem_insert_of_mem hm)
      rw [mem_matchedLeft_pairToMatching] at hnot_old
      have hnone : s.pairL l = none := by
        cases h : s.pairL l with
        | none => rfl
        | some _ => simp [h] at hnot_old
      exact hs.hL_unmatched l hnone (fun _ => hne_root)
    · intro _
      rw [← heqL]
      exact ⟨hML', hMR' ▸ Finset.subset_insert v _, hcard'⟩
  | some l' =>
    dsimp only
    have hl'_pairL : s.pairL l' = some v := (hs.mp l' v).mpr hpair_v
    have hl'_ne_root : l' ≠ root := by
      intro heq; subst heq; rw [hroot_free] at hl'_pairL; cases hl'_pairL
    have hl'_not_visL : s.visL l' = false := by
      by_contra hvis
      have htrue : s.visL l' = true := Bool.eq_true_of_not_eq_false hvis
      rcases hs.visL_matched_or_root hndone l' htrue with rfl | ⟨v', hv'p, hv'vis⟩
      · exact hl'_ne_root rfl
      · have hv'eq : v = v' := Option.some.inj (hl'_pairL.symm.trans hv'p)
        subst hv'eq
        rw [hv] at hv'vis
        cases hv'vis
    have hl'_not_queue : l' ∉ s.queue := fun hmem => by
      have := hs.queue_visL hndone l' hmem
      rw [hl'_not_visL] at this
      cases this
    have hl'_ne_u : l' ≠ u := fun heq => by
      subst heq; rw [hu] at hl'_not_visL; cases hl'_not_visL
    have hl'_not_es : l' ∉ u :: es_u.map Prod.fst := by
      rw [List.mem_cons]
      rintro (rfl | hmem)
      · exact hl'_ne_u rfl
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        have := (htight_u e he).2.1
        rw [hl'_not_visL] at this
        cases this
    have hv_not_es : v ∉ es_u.map Prod.snd := fun hmem => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      have := (htight_u e he).2.2
      rw [hv] at this
      cases this
    let s' : BfsState m r α :=
      { s with
        parentR := par'
        visR := Function.update s.visR v true
        visL := Function.update s.visL l' true
        queue := s.queue ++ [l'] }
    have hvisR_sub : visitedRight s ⊂ visitedRight s' := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
      · simp only [visitedRight, s', Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_cases hxv : x = v
        · subst hxv; simp
        · simpa [Function.update_of_ne hxv] using hx
      · have hv_in : v ∈ visitedRight s' := by simp [visitedRight, s']
        rw [← heq] at hv_in
        simp only [visitedRight, Finset.mem_filter, Finset.mem_univ, true_and, hv] at hv_in
        cases hv_in
    have hscanned_eq : scannedLeft s' = scannedLeft s := by
      ext x
      simp only [scannedLeft, s', Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
        List.mem_singleton]
      by_cases hxl : x = l'
      · subst hxl; simp [hl'_not_visL]
      · simp [hxl]
    refine ⟨?_, fun _ => ⟨Finset.card_lt_card hvisR_sub, hscanned_eq, rfl, rfl, rfl,
        fun x hx => by
          by_cases hxv : x = v
          · subst hxv; simp
          · simpa [Function.update_of_ne hxv] using hx,
        hpar_ne,
        fun u₀ hu₀ => by
          cases hq : s.queue with
          | nil => rw [hq] at hu₀; cases hu₀
          | cons a as =>
            simp only [hq, List.cons_append, List.head?_cons] at hu₀ ⊢
            exact hu₀,
        rfl⟩,
      fun ht => absurd (hndone.symm.trans ht) Bool.false_ne_true⟩
    refine ⟨hs.mp, hs.feas, hs.tight, hs.hR_unmatched, hs.hR_nonneg, hs.hL_unmatched,
      fun ht => absurd (hndone.symm.trans ht) Bool.false_ne_true,
      fun _ => ⟨heqL, heqR⟩, fun _ => hroot_free, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      simp only [Function.update_of_ne hl'_ne_root.symm]
      exact hs.root_vis hndone
    · intro _ w hw
      by_cases hwv : w = v
      · subst hwv
        exact ⟨l', hpair_v, by simp⟩
      · simp only [Function.update_of_ne hwv] at hw
        obtain ⟨l0, hl0p, hl0v⟩ := hs.visR_matched hndone w hw
        refine ⟨l0, hl0p, ?_⟩
        by_cases h0 : l0 = l'
        · subst h0; simp
        · simpa [Function.update_of_ne h0] using hl0v
    · intro _ l0 hl0
      by_cases h0 : l0 = l'
      · rcases h0 with rfl
        exact Or.inr ⟨v, hl'_pairL, by simp⟩
      · simp only [Function.update_of_ne h0] at hl0
        rcases hs.visL_matched_or_root hndone l0 hl0 with rfl | ⟨w, hwp, hwv⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨w, hwp, ?_⟩
          by_cases hweq : w = v
          · subst hweq; simp
          · simpa [Function.update_of_ne hweq] using hwv
    · intro _ l0 hl0
      by_cases h0 : l0 = l'
      · rw [h0]
        refine ⟨(u, v) :: es_u,
          TreePath.step hpath_u hpar_v hl'_pairL hl'_ne_root hl'_not_es hv_not_es, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · refine ⟨htight, ?_, by simp⟩
          by_cases hul : u = l'
          · rw [hul]; simp
          · simpa [Function.update_of_ne hul] using hu
        · obtain ⟨h1, h2, h3⟩ := htight_u e he'
          refine ⟨h1, ?_, ?_⟩
          · by_cases he1 : e.1 = l'
            · rw [he1]; simp
            · simpa [Function.update_of_ne he1] using h2
          · by_cases he2 : e.2 = v
            · rw [he2]; simp
            · simpa [Function.update_of_ne he2] using h3
      · simp only [Function.update_of_ne h0] at hl0
        obtain ⟨es0, hpath0, htight0⟩ := htree_upd l0 hl0
        refine ⟨es0, hpath0, fun e he => ?_⟩
        obtain ⟨h1, h2, h3⟩ := htight0 e he
        refine ⟨h1, ?_, ?_⟩
        · by_cases he1 : e.1 = l'
          · rw [he1]; simp
          · simpa [Function.update_of_ne he1] using h2
        · by_cases he2 : e.2 = v
          · rw [he2]; simp
          · simpa [Function.update_of_ne he2] using h3
    · intro _
      dsimp only
      rw [List.nodup_append]
      exact ⟨hs.queue_nodup hndone, List.nodup_singleton _, fun x hx y hy => by
        rw [List.mem_singleton.mp hy]
        intro hEq; subst hEq; exact hl'_not_queue hx⟩
    · intro _ x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · by_cases hxl : x = l'
        · rw [hxl]; simp
        · simp only [Function.update_of_ne hxl]; exact hs.queue_visL hndone x hx'
      · simp

/-- General specification for `bfsAdvance` allowing `parentR` to have just been updated at `v`
(used by `bfsScanRow`). -/
theorem bfsAdvance_spec_general {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : BfsState m r α} (hs : BfsInv w root origL origR s) (hndone : s.done = false)
    {u : Fin m} {v : Fin r} {par' : Fin r → Option (Fin m)}
    (hu : s.visL u = true) (hv : s.visR v = false) (htight : w (u, v) = s.hL u + s.hR v)
    (hpar_v : par' v = some u) (hpar_ne : ∀ x, x ≠ v → par' x = s.parentR x) :
    let s' := bfsAdvance { s with parentR := par' } v
    BfsInv w root origL origR s' ∧
    (s'.done = false →
      (visitedRight s).card < (visitedRight s').card ∧
      scannedLeft s' = scannedLeft s ∧
      s'.hL = s.hL ∧ s'.hR = s.hR ∧ s'.slack = s.slack ∧
      (∀ x, s.visR x = true → s'.visR x = true) ∧
      (∀ x, x ≠ v → s'.parentR x = s.parentR x) ∧
      (∀ u₀, s.queue.head? = some u₀ → s'.queue.head? = some u₀) ∧
      s'.cost = s.cost) ∧
    (s'.done = true →
      s'.cost.edgeScans = s.cost.edgeScans ∧
      s'.cost.dualAdjusts = s.cost.dualAdjusts ∧
      s'.cost.dualWork = s.cost.dualWork ∧
      s'.cost.augSteps ≤ s.cost.augSteps + m) := by
  have htree : BfsTreeInv w root origL origR s :=
    ⟨hs.mp, hs.feas, hs.tight, hs.hR_unmatched, hs.hR_nonneg, hs.hL_unmatched, hs.done_grow,
     hs.active_eq, hs.root_free, hs.root_vis, hs.visR_matched, hs.visL_matched_or_root,
     hs.visL_tree, hs.queue_nodup, hs.queue_visL⟩
  obtain ⟨ht', hact', hdone'⟩ :=
    bfsAdvance_spec_tree htree hndone hu hv htight hpar_v hpar_ne
  refine ⟨⟨ht'.mp, ht'.feas, ht'.tight, ht'.hR_unmatched, ht'.hR_nonneg, ht'.hL_unmatched,
    ht'.done_grow, ht'.active_eq, ht'.root_free, ht'.root_vis, ht'.visR_matched,
    ht'.visL_matched_or_root, ht'.visL_tree, ht'.queue_nodup, ht'.queue_visL, ?_, ?_, ?_⟩,
    hact', hdone'⟩
  · intro hnd' x hx
    obtain ⟨_, _, _, _, hslack', hvis_mono', _, _, _⟩ := hact' hnd'
    have hx_old : s.visR x = false := by
      cases h : s.visR x with
      | false => rfl
      | true => rw [hvis_mono' x h] at hx; cases hx
    rw [hslack']
    exact hs.slack_pos hndone x hx_old
  · intro hnd' x d hx hsx
    obtain ⟨_, _, hhL', hhR', hslack', hvis_mono', hpar', _, _⟩ := hact' hnd'
    have hxv : x ≠ v := by
      intro heq; subst heq
      unfold bfsAdvance at hx hnd'
      cases hpr : s.pairR x with
      | none => simp [hpr] at hnd'
      | some _ => simp [hpr] at hx
    have hx_old : s.visR x = false := by
      cases h : s.visR x with
      | false => rfl
      | true => rw [hvis_mono' x h] at hx; cases hx
    rw [hslack'] at hsx
    obtain ⟨u0, hu0p, hu0v, hu0d⟩ := hs.slack_attained hndone x d hx_old hsx
    refine ⟨u0, (hpar' x hxv).trans hu0p, ?_, by rw [hhL', hhR']; exact hu0d⟩
    unfold bfsAdvance at hnd' ⊢
    cases hpr : s.pairR v with
    | none => simp [hpr] at hnd'
    | some l' =>
      by_cases h0 : u0 = l'
      · subst h0; simp
      · simp [Function.update_of_ne h0, hu0v]
  · intro hnd' x hx hxnot y hy
    obtain ⟨_, hscan', hhL', hhR', hslack', hvis_mono', _, _, _⟩ := hact' hnd'
    have hx_mem : x ∈ scannedLeft s := by
      rw [← hscan']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxnot⟩
    have ⟨hx_vis, hx_notQ⟩ := (Finset.mem_filter.mp hx_mem).2
    have hy_old : s.visR y = false := by
      cases h : s.visR y with
      | false => rfl
      | true => rw [hvis_mono' y h] at hy; cases hy
    rw [hslack', hhL', hhR']
    exact hs.slack_le_scanned hndone x hx_vis hx_notQ y hy_old

omit [IsOrderedAddMonoid α] in
private theorem bfsScanRow_cons_done {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : BfsState m r α} (hd : s.done = true) :
    bfsScanRow w u (v :: vs) s = s := by
  simp [bfsScanRow, hd]

omit [IsOrderedAddMonoid α] in
private theorem bfsScanRow_cons_visR {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : BfsState m r α} (hd : s.done = false) (hv : s.visR v = true) :
    bfsScanRow w u (v :: vs) s =
      bfsScanRow w u vs { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 } } := by
  simp [bfsScanRow, hd, hv]

omit [IsOrderedAddMonoid α] in
private theorem bfsScanRow_cons_zero_done {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : BfsState m r α} (hd : s.done = false) (hv : s.visR v = false)
    (hd0 : s.hL u + s.hR v - w (u, v) = 0)
    (hdone1 : (bfsAdvance
      { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
               parentR := Function.update s.parentR v (some u) } v).done = true) :
    bfsScanRow w u (v :: vs) s = bfsAdvance
      { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
               parentR := Function.update s.parentR v (some u) } v := by
  conv_lhs => unfold bfsScanRow
  simp only [hd, Bool.false_eq_true, ↓reduceIte, hv, hd0]
  simp only [hd] at hdone1
  simp only [hdone1, ↓reduceIte]

omit [IsOrderedAddMonoid α] in
private theorem bfsScanRow_cons_zero_cont {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : BfsState m r α} (hd : s.done = false) (hv : s.visR v = false)
    (hd0 : s.hL u + s.hR v - w (u, v) = 0)
    (hdone1 : (bfsAdvance
      { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
               parentR := Function.update s.parentR v (some u) } v).done = false) :
    bfsScanRow w u (v :: vs) s = bfsScanRow w u vs (bfsAdvance
      { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
               parentR := Function.update s.parentR v (some u) } v) := by
  conv_lhs => unfold bfsScanRow
  simp only [hd, Bool.false_eq_true, ↓reduceIte, hv, hd0]
  simp only [hd] at hdone1
  split_ifs with h1
  · rw [hdone1] at h1; cases h1
  · rfl

omit [IsOrderedAddMonoid α] in
private theorem bfsScanRow_cons_lt {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : BfsState m r α} (hd : s.done = false) (hv : s.visR v = false)
    (hd0 : s.hL u + s.hR v - w (u, v) ≠ 0)
    (hlt : (↑(s.hL u + s.hR v - w (u, v)) : WithTop α) < s.slack v) :
    bfsScanRow w u (v :: vs) s = bfsScanRow w u vs
      { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
               slack := Function.update s.slack v (↑(s.hL u + s.hR v - w (u, v)) : WithTop α)
               parentR := Function.update s.parentR v (some u) } := by
  simp [bfsScanRow, hd, hv, hd0, hlt]

omit [IsOrderedAddMonoid α] in
private theorem bfsScanRow_cons_ge {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : BfsState m r α} (hd : s.done = false) (hv : s.visR v = false)
    (hd0 : s.hL u + s.hR v - w (u, v) ≠ 0)
    (hlt : ¬ (↑(s.hL u + s.hR v - w (u, v)) : WithTop α) < s.slack v) :
    bfsScanRow w u (v :: vs) s =
      bfsScanRow w u vs { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 } } := by
  simp [bfsScanRow, hd, hv, hd0, hlt]

/-- Specification of `bfsScanRow` over a list `vs` of right vertices. -/
theorem bfsScanRow_spec {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {u : Fin m} (vs : List (Fin r)) :
    ∀ (s : BfsState m r α),
      BfsInv w root origL origR s →
      (s.done = false → s.queue.head? = some u) →
      ∀ (seen : Finset (Fin r)),
      (s.done = false → ∀ x ∈ seen, s.visR x = false →
        s.slack x ≤ (↑(s.hL u + s.hR x - w (u, x)) : WithTop α)) →
      let s' := bfsScanRow w u vs s
      BfsInv w root origL origR s' ∧
      (s'.done = false →
        scannedLeft s' = scannedLeft s ∧
        s'.hL = s.hL ∧ s'.hR = s.hR ∧
        s'.queue.head? = some u ∧
        (∀ x, s.visR x = true → s'.visR x = true) ∧
        (∀ x, (x ∈ seen ∨ x ∈ vs) → s'.visR x = false →
          s'.slack x ≤ (↑(s'.hL u + s'.hR x - w (u, x)) : WithTop α))) ∧
      s'.cost.edgeScans ≤ s.cost.edgeScans + vs.length ∧
      s'.cost.dualAdjusts = s.cost.dualAdjusts ∧
      s'.cost.dualWork = s.cost.dualWork ∧
      s'.cost.augSteps ≤ s.cost.augSteps + (if s'.done && !s.done then m else 0) := by
  induction vs with
  | nil =>
    intro s hs hu seen hseen
    refine ⟨hs, fun hnd => ⟨rfl, rfl, rfl, hu hnd, fun _ hv => hv, fun x hx hxr => ?_⟩,
      le_rfl, rfl, rfl, Nat.le_add_right _ _⟩
    rcases hx with hx | hx
    · exact hseen hnd x hx hxr
    · simp at hx
  | cons v vs ih =>
    intro s hs hu seen hseen
    by_cases hdone : s.done = true
    · rw [bfsScanRow_cons_done hdone]
      refine ⟨hs, (fun hf => by rw [hdone] at hf; cases hf),
        by omega, rfl, rfl, Nat.le_add_right _ _⟩
    · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
      have hu_head := hu hnd
      have hu_memQ : u ∈ s.queue := List.mem_of_head? hu_head
      have hu_vis : s.visL u = true := hs.queue_visL hnd u hu_memQ
      set s0 : BfsState m r α :=
        { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 } }
      have hs0_done : s0.done = false := hnd
      have hs0 : BfsInv w root origL origR s0 :=
        ⟨hs.mp, hs.feas, hs.tight, hs.hR_unmatched, hs.hR_nonneg, hs.hL_unmatched, hs.done_grow,
         hs.active_eq, hs.root_free, hs.root_vis, hs.visR_matched, hs.visL_matched_or_root,
         hs.visL_tree, hs.queue_nodup, hs.queue_visL, hs.slack_pos, hs.slack_attained,
         hs.slack_le_scanned⟩
      by_cases hvisR : s.visR v = true
      · rw [bfsScanRow_cons_visR hnd hvisR]
        have hseen' : s0.done = false → ∀ x ∈ insert v seen, s0.visR x = false →
            s0.slack x ≤ (↑(s0.hL u + s0.hR x - w (u, x)) : WithTop α) := by
          intro hnd0 x hx hxr
          rcases Finset.mem_insert.mp hx with hxv | hx'
          · rw [hxv] at hxr; change s.visR v = false at hxr; rw [hvisR] at hxr; cases hxr
          · exact hseen hnd0 x hx' hxr
        obtain ⟨hs', hact', he', hda', hdw', haug'⟩ :=
          ih s0 hs0 (fun _ => hu_head) (insert v seen) hseen'
        refine ⟨hs', fun hnd' => ?_, ?_, hda', hdw', ?_⟩
        · obtain ⟨hscan, hhL, hhR, hhead, hvis_mono, hcov⟩ := hact' hnd'
          refine ⟨hscan, hhL, hhR, hhead, hvis_mono, fun x hx hxr => ?_⟩
          apply hcov x _ hxr
          rcases hx with hx | hx
          · exact Or.inl (Finset.mem_insert_of_mem hx)
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inl (Finset.mem_insert_self _ _)
            · exact Or.inr hx'
        · simp only [List.length_cons, s0] at he' ⊢; omega
        · simpa only [s0, hs0_done, hnd] using haug'
      · have hv_false : s.visR v = false := Bool.eq_false_iff.mpr hvisR
        set d : α := s.hL u + s.hR v - w (u, v)
        have hd_nonneg : 0 ≤ d := sub_nonneg.mpr (hs.feas u v rfl)
        by_cases hd0 : d = 0
        · have htight_uv : w (u, v) = s0.hL u + s0.hR v := (sub_eq_zero.mp hd0).symm
          obtain ⟨hs1, hact1, hdone1⟩ := bfsAdvance_spec_general hs0 hs0_done hu_vis hv_false
            htight_uv (par' := Function.update s0.parentR v (some u)) (by simp)
            (fun x hxv => Function.update_of_ne hxv _ _)
          set s1 := bfsAdvance { s0 with parentR := Function.update s0.parentR v (some u) } v
          have hs1_def : bfsAdvance
              { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
                       parentR := Function.update s.parentR v (some u) } v = s1 := rfl
          by_cases hdone1_b : s1.done = true
          · rw [bfsScanRow_cons_zero_done hnd hv_false hd0 (hs1_def ▸ hdone1_b), hs1_def]
            obtain ⟨he1, hda1, hdw1, haug1⟩ := hdone1 hdone1_b
            refine ⟨hs1, (fun hf => by rw [hdone1_b] at hf; cases hf), ?_, hda1, hdw1, ?_⟩
            · have he1' : s1.cost.edgeScans = s.cost.edgeScans + 1 := he1
              simp only [List.length_cons]
              omega
            · have haug1' : s1.cost.augSteps ≤ s.cost.augSteps + m := haug1
              have hcond : (s1.done && !s.done) = true := by simp [hdone1_b, hnd]
              simpa only [hcond, ↓reduceIte] using haug1'
          · have hnd1 : s1.done = false := Bool.eq_false_iff.mpr hdone1_b
            rw [bfsScanRow_cons_zero_cont hnd hv_false hd0 (hs1_def ▸ hnd1), hs1_def]
            obtain ⟨_, hscan1, hhL1, hhR1, hslack1, hvis_mono1, _, hhead1, hcost1⟩ := hact1 hnd1
            have hu1 : s1.done = false → s1.queue.head? = some u := fun _ => hhead1 u hu_head
            have hseen1 : s1.done = false → ∀ x ∈ insert v seen, s1.visR x = false →
                s1.slack x ≤ (↑(s1.hL u + s1.hR x - w (u, x)) : WithTop α) := by
              intro _ x hx hxr
              rcases Finset.mem_insert.mp hx with hxv | hx'
              · rw [hxv] at hxr
                have hv_vis1 : s1.visR v = true := by
                  simp only [s1, bfsAdvance]
                  cases s0.pairR v <;> simp
                rw [hv_vis1] at hxr; cases hxr
              · have hx0 : s0.visR x = false := by
                  cases hx'b : s0.visR x with
                  | false => rfl
                  | true =>
                    have := hvis_mono1 x hx'b
                    rw [this] at hxr; cases hxr
                rw [hslack1, hhL1, hhR1]
                exact hseen hnd x hx' hx0
            obtain ⟨hs', hact', he', hda', hdw', haug'⟩ :=
              ih s1 hs1 hu1 (insert v seen) hseen1
            refine ⟨hs', fun hnd' => ?_, ?_, ?_, ?_, ?_⟩
            · obtain ⟨hscan', hhL', hhR', hhead', hvis_mono', hcov'⟩ := hact' hnd'
              refine ⟨hscan'.trans hscan1, hhL'.trans hhL1, hhR'.trans hhR1, hhead',
                fun x hx => hvis_mono' x (hvis_mono1 x hx), fun x hx hxr => ?_⟩
              apply hcov' x _ hxr
              rcases hx with hx | hx
              · exact Or.inl (Finset.mem_insert_of_mem hx)
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact Or.inl (Finset.mem_insert_self _ _)
                · exact Or.inr hx'
            · have he1' : s1.cost.edgeScans = s.cost.edgeScans + 1 :=
                congrArg HungarianCost.edgeScans hcost1
              simp only [List.length_cons]
              omega
            · rw [hda', hcost1]
            · rw [hdw', hcost1]
            · have ha1' : s1.cost.augSteps = s0.cost.augSteps :=
                congrArg HungarianCost.augSteps hcost1
              rw [hnd1, ha1'] at haug'
              rw [hnd]
              exact haug'
        · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
          by_cases hlt : (d : WithTop α) < s.slack v
          · rw [bfsScanRow_cons_lt hnd hv_false hd0 hlt]
            set s1 : BfsState m r α :=
              { s0 with
                slack := Function.update s0.slack v (d : WithTop α)
                parentR := Function.update s0.parentR v (some u) }
            have hs1 : BfsInv w root origL origR s1 := by
              refine ⟨hs0.mp, hs0.feas, hs0.tight, hs0.hR_unmatched, hs0.hR_nonneg,
                hs0.hL_unmatched, hs0.done_grow, hs0.active_eq, hs0.root_free, hs0.root_vis,
                hs0.visR_matched, hs0.visL_matched_or_root, ?_, hs0.queue_nodup, hs0.queue_visL,
                ?_, ?_, ?_⟩
              · intro hnd0 l hl
                obtain ⟨es, hp, ht⟩ := hs0.visL_tree hnd0 l hl
                have hv_not : v ∉ es.map Prod.snd := fun hm => by
                  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
                  have := (ht e he).2.2
                  change s.visR e.2 = true at this
                  rw [hv_false] at this; cases this
                exact ⟨es, hp.update_parentR hv_not, ht⟩
              · intro hnd0 x hx
                by_cases hxv : x = v
                · subst hxv
                  simp only [s1, Function.update_self]
                  exact WithTop.coe_lt_coe.mpr hd_pos
                · simp only [s1, Function.update_of_ne hxv]
                  exact hs0.slack_pos hnd0 x hx
              · intro hnd0 x dx hx hsx
                by_cases hxv : x = v
                · subst hxv
                  simp only [s1, Function.update_self] at hsx ⊢
                  exact ⟨u, rfl, hu_vis, WithTop.coe_eq_coe.mp hsx⟩
                · simp only [s1, Function.update_of_ne hxv] at hsx ⊢
                  exact hs0.slack_attained hnd0 x dx hx hsx
              · intro hnd0 x hx hxnot y hy
                by_cases hyv : y = v
                · rw [hyv]
                  simp only [s1, Function.update_self]
                  exact le_trans hlt.le (hs0.slack_le_scanned hnd0 x hx hxnot v (hyv ▸ hy))
                · simp only [s1, Function.update_of_ne hyv]
                  exact hs0.slack_le_scanned hnd0 x hx hxnot y hy
            have hseen1 : s1.done = false → ∀ x ∈ insert v seen, s1.visR x = false →
                s1.slack x ≤ (↑(s1.hL u + s1.hR x - w (u, x)) : WithTop α) := by
              intro hnd1 x hx hxr
              rcases Finset.mem_insert.mp hx with hxv | hx'
              · rw [hxv]; simp [s1, s0, d]
              · by_cases hxv : x = v
                · rw [hxv]; simp [s1, s0, d]
                · simp only [s1, Function.update_of_ne hxv]
                  exact hseen hnd1 x hx' hxr
            obtain ⟨hs', hact', he', hda', hdw', haug'⟩ :=
              ih s1 hs1 (fun _ => hu_head) (insert v seen) hseen1
            refine ⟨hs', fun hnd' => ?_, ?_, hda', hdw', ?_⟩
            · obtain ⟨hscan', hhL', hhR', hhead', hvis_mono', hcov'⟩ := hact' hnd'
              refine ⟨hscan', hhL', hhR', hhead', hvis_mono', fun x hx hxr => ?_⟩
              apply hcov' x _ hxr
              rcases hx with hx | hx
              · exact Or.inl (Finset.mem_insert_of_mem hx)
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact Or.inl (Finset.mem_insert_self _ _)
                · exact Or.inr hx'
            · simp only [List.length_cons, s1, s0] at he' ⊢; omega
            · simpa only [s1, s0, hs0_done, hnd] using haug'
          · rw [bfsScanRow_cons_ge hnd hv_false hd0 hlt]
            have hle : s0.slack v ≤ (d : WithTop α) := not_lt.mp hlt
            have hseen1 : s0.done = false → ∀ x ∈ insert v seen, s0.visR x = false →
                s0.slack x ≤ (↑(s0.hL u + s0.hR x - w (u, x)) : WithTop α) := by
              intro hnd0 x hx hxr
              rcases Finset.mem_insert.mp hx with hxv | hx'
              · rw [hxv]; exact hle
              · exact hseen hnd0 x hx' hxr
            obtain ⟨hs', hact', he', hda', hdw', haug'⟩ :=
              ih s0 hs0 (fun _ => hu_head) (insert v seen) hseen1
            refine ⟨hs', fun hnd' => ?_, ?_, hda', hdw', ?_⟩
            · obtain ⟨hscan', hhL', hhR', hhead', hvis_mono', hcov'⟩ := hact' hnd'
              refine ⟨hscan', hhL', hhR', hhead', hvis_mono', fun x hx hxr => ?_⟩
              apply hcov' x _ hxr
              rcases hx with hx | hx
              · exact Or.inl (Finset.mem_insert_of_mem hx)
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact Or.inl (Finset.mem_insert_self _ _)
                · exact Or.inr hx'
            · simp only [List.length_cons, s0] at he' ⊢; omega
            · simpa only [s0, hs0_done, hnd] using haug'

/-- Specification of `bfsDrainQueue`: drains `Q` (or terminates with `done = true`) while
preserving the telescoping edge-scan bound `edgeScans + (m - |scannedLeft|) * r`. -/
theorem bfsDrainQueue_spec {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)} (fuel : ℕ) :
    ∀ (s : BfsState m r α),
      BfsInv w root origL origR s →
      m - (scannedLeft s).card ≤ fuel →
      let s' := bfsDrainQueue w fuel s
      BfsInv w root origL origR s' ∧
      (s'.done = false →
        s'.queue = [] ∧
        s'.hL = s.hL ∧ s'.hR = s.hR ∧
        (visitedRight s).card ≤ (visitedRight s').card ∧
        s'.cost.edgeScans + (m - (scannedLeft s').card) * r ≤
          s.cost.edgeScans + (m - (scannedLeft s).card) * r) ∧
      s'.cost.edgeScans ≤ s.cost.edgeScans + (m - (scannedLeft s).card) * r ∧
      s'.cost.dualAdjusts = s.cost.dualAdjusts ∧
      s'.cost.dualWork = s.cost.dualWork ∧
      s'.cost.augSteps ≤ s.cost.augSteps + (if s'.done && !s.done then m else 0) := by
  induction fuel with
  | zero =>
    intro s hs hfuel
    dsimp only [bfsDrainQueue]
    have hcard_le : (scannedLeft s).card ≤ m := card_scannedLeft_le s
    have hcard_eq : (scannedLeft s).card = m := by omega
    have hscan_univ : scannedLeft s = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard_eq, Fintype.card_fin])
    refine ⟨hs, fun _ => ?_, by omega, rfl, rfl, by omega⟩
    have hq_nil : s.queue = [] := by
      cases hq : s.queue with
      | nil => rfl
      | cons u _ =>
        have hu : u ∈ scannedLeft s := hscan_univ ▸ Finset.mem_univ u
        exact absurd (hq ▸ List.mem_cons_self) (Finset.mem_filter.mp hu).2.2
    exact ⟨hq_nil, rfl, rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    intro s hs hfuel
    by_cases hdone : s.done = true
    · have hstep : bfsDrainQueue w (k + 1) s = s := by simp [bfsDrainQueue, hdone]
      rw [hstep]
      refine ⟨hs, (fun hf => by rw [hdone] at hf; cases hf),
        by omega, rfl, rfl, by omega⟩
    · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
      cases hq : s.queue with
      | nil =>
        have hstep : bfsDrainQueue w (k + 1) s = s := by simp [bfsDrainQueue, hnd, hq]
        rw [hstep]
        refine ⟨hs, fun _ => ⟨hq, rfl, rfl, le_rfl, le_rfl⟩, by omega, rfl, rfl, by omega⟩
      | cons u qs =>
        obtain ⟨hs1, hact1, he1, hda1, hdw1, haug1⟩ :=
          bfsScanRow_spec (u := u) (List.finRange r) s hs (fun _ => by simp [hq]) ∅ (by simp)
        set s1 := bfsScanRow w u (List.finRange r) s
        have hu_not_scan : u ∉ scannedLeft s := by simp [scannedLeft, hq]
        have hcard_lt_m : (scannedLeft s).card < m := by
          have hss : scannedLeft s ⊂ Finset.univ :=
            Finset.ssubset_univ_iff.mpr fun heq => hu_not_scan (heq ▸ Finset.mem_univ u)
          simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
        by_cases hdone1 : s1.done = true
        · have hstep : bfsDrainQueue w (k + 1) s = s1 := by
            simp [bfsDrainQueue, hnd, hq, s1, hdone1]
          rw [hstep]
          refine ⟨hs1, (fun hf => by rw [hdone1] at hf; cases hf), ?_,
            hda1, hdw1, (by simpa only [hdone1, hnd] using haug1)⟩
          rw [List.length_finRange] at he1
          have h1 : 1 * r ≤ (m - (scannedLeft s).card) * r :=
            Nat.mul_le_mul_right r (by omega)
          omega
        · have hnd1 : s1.done = false := Bool.eq_false_iff.mpr hdone1
          set s2 : BfsState m r α := { s1 with queue := s1.queue.tail }
          have hstep : bfsDrainQueue w (k + 1) s = bfsDrainQueue w k s2 := by
            simp only [bfsDrainQueue, hnd, Bool.false_eq_true, ↓reduceIte, hq]
            change (if s1.done = true then s1 else bfsDrainQueue w k s2) = bfsDrainQueue w k s2
            simp [hnd1]
          rw [hstep]
          obtain ⟨hscan1, hhL1, hhR1, hhead1, hvis_mono1, hcov1⟩ := hact1 hnd1
          obtain ⟨qs1, hq1⟩ : ∃ qs1, s1.queue = u :: qs1 := by
            cases hq' : s1.queue with
            | nil => rw [hq'] at hhead1; cases hhead1
            | cons a as =>
              rw [hq'] at hhead1
              exact ⟨as, by simp [Option.some.inj hhead1]⟩
          have hu_not_qs1 : u ∉ qs1 := (List.nodup_cons.mp (hq1 ▸ hs1.queue_nodup hnd1)).1
          have hqs1_nodup : qs1.Nodup := (List.nodup_cons.mp (hq1 ▸ hs1.queue_nodup hnd1)).2
          have hu_vis1 : s1.visL u = true := hs1.queue_visL hnd1 u (hq1 ▸ List.mem_cons_self)
          have hs2_queue : s2.queue = qs1 := by simp [s2, hq1]
          have hs2 : BfsInv w root origL origR s2 := by
            refine ⟨hs1.mp, hs1.feas, hs1.tight, hs1.hR_unmatched, hs1.hR_nonneg,
              hs1.hL_unmatched, hs1.done_grow, hs1.active_eq, hs1.root_free, hs1.root_vis,
              hs1.visR_matched, hs1.visL_matched_or_root, hs1.visL_tree,
              fun _ => hs2_queue ▸ hqs1_nodup,
              fun hnd2 x hx =>
                hs1.queue_visL hnd2 x (hq1 ▸ List.mem_cons_of_mem _ (hs2_queue ▸ hx)),
              hs1.slack_pos, hs1.slack_attained, ?_⟩
            intro hnd2 x hx hxnot v hv
            by_cases hxu : x = u
            · subst hxu
              exact hcov1 v (Or.inr (List.mem_finRange v)) hv
            · apply hs1.slack_le_scanned hnd2 x hx _ v hv
              rw [hq1, List.mem_cons]
              push Not
              exact ⟨hxu, hs2_queue ▸ hxnot⟩
          have hscan2 : scannedLeft s2 = insert u (scannedLeft s) := by
            rw [← hscan1]
            ext x
            simp only [scannedLeft, s2, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, hq1, List.mem_cons]
            by_cases hxu : x = u
            · subst hxu; simp [hu_vis1, hu_not_qs1]
            · simp [hxu]
          have hcard2 : (scannedLeft s2).card = (scannedLeft s).card + 1 := by
            rw [hscan2, Finset.card_insert_of_notMem hu_not_scan]
          have hfuel2 : m - (scannedLeft s2).card ≤ k := by omega
          obtain ⟨hs', hact', he', hda', hdw', haug'⟩ := ih s2 hs2 hfuel2
          have hvisR_le1 : (visitedRight s).card ≤ (visitedRight s2).card :=
            Finset.card_le_card fun x hx => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hvis_mono1 x (Finset.mem_filter.mp hx).2⟩
          rw [List.length_finRange] at he1
          have hm_sub : (m - (scannedLeft s).card) * r = r + (m - (scannedLeft s2).card) * r := by
            rw [hcard2]
            have : m - (scannedLeft s).card = 1 + (m - ((scannedLeft s).card + 1)) := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          refine ⟨hs', fun hnd' => ?_, ?_, ?_, ?_, ?_⟩
          · obtain ⟨hq', hhL', hhR', hvis', he_tel'⟩ := hact' hnd'
            refine ⟨hq', hhL'.trans hhL1, hhR'.trans hhR1, hvisR_le1.trans hvis', ?_⟩
            have : s2.cost.edgeScans ≤ s.cost.edgeScans + r := he1
            omega
          · have : s2.cost.edgeScans ≤ s.cost.edgeScans + r := he1
            omega
          · exact hda'.trans hda1
          · exact hdw'.trans hdw1
          · have hs2_done : s2.done = false := hnd1
            have hs2_aug : s2.cost.augSteps = s1.cost.augSteps := rfl
            have haug1' : s1.cost.augSteps ≤ s.cost.augSteps := by
              simpa only [hnd1, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                add_zero] using haug1
            rw [hs2_done, hs2_aug] at haug'
            rw [hnd]
            exact haug'.trans (Nat.add_le_add_right haug1' _)

omit [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] in
/-- `bfsAdvance s v` marks `v` visited on the right side. -/
theorem bfsAdvance_visR_self (s : BfsState m r α) (v : Fin r) :
    (bfsAdvance s v).visR v = true := by
  simp only [bfsAdvance]
  cases s.pairR v <;> simp

omit [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] in
/-- `bfsAdvance s v` preserves every previously visited left vertex. -/
theorem bfsAdvance_visL_mono {s : BfsState m r α} {v : Fin r} {x : Fin m}
    (hx : s.visL x = true) : (bfsAdvance s v).visL x = true := by
  simp only [bfsAdvance]
  cases s.pairR v with
  | none => exact hx
  | some l' =>
    by_cases hxl : x = l'
    · subst hxl; simp
    · simp [Function.update_of_ne hxl, hx]

omit [IsOrderedAddMonoid α] in
/-- If scanning the head of the queue completes the BFS phase, `bfsDrainQueue` stops immediately
after that single row scan. -/
theorem bfsDrainQueue_succ_cons_done {w : Fin m × Fin r → α} {k : ℕ} {s : BfsState m r α}
    {u : Fin m} {qs : List (Fin m)} (hnd : s.done = false) (hq : s.queue = u :: qs)
    (hscan : (bfsScanRow w u (List.finRange r) s).done = true) :
    bfsDrainQueue w (k + 1) s = bfsScanRow w u (List.finRange r) s := by
  simp only [bfsDrainQueue, hnd, Bool.false_eq_true, ↓reduceIte, hq, hscan]

omit [IsOrderedAddMonoid α] in
/-- Scanning a zero-weight row with `hL root = 0` terminates as soon as an unvisited unmatched
right vertex of potential `0` is encountered. -/
theorem bfsScanRow_stops_at_zero_unmatched {w : Fin m × Fin r → α} {root : Fin m}
    (hzero_w : ∀ v, w (root, v) = 0) (vs : List (Fin r)) :
    ∀ (s : BfsState m r α),
      s.hL root = 0 →
      (∃ v₀ ∈ vs, s.visR v₀ = false ∧ s.pairR v₀ = none ∧ s.hR v₀ = 0) →
      (bfsScanRow w root vs s).done = true := by
  induction vs with
  | nil => intro _ _ ⟨_, hmem, _⟩; simp at hmem
  | cons v vs ih =>
    intro s hhL ⟨v₀, hv₀_mem, hv₀_vis, hv₀_free, hv₀_hR⟩
    unfold bfsScanRow
    by_cases hdone : s.done = true
    · simp [hdone]
    · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hv₀_mem with rfl | hv₀_tail
      · simp only [hv₀_vis, Bool.false_eq_true, ↓reduceIte, hhL, hv₀_hR, hzero_w,
          add_zero, sub_zero, bfsAdvance, hv₀_free]
      · by_cases hvis : s.visR v = true
        · simp only [hvis, ↓reduceIte]
          exact ih _ hhL ⟨v₀, hv₀_tail, hv₀_vis, hv₀_free, hv₀_hR⟩
        · have hv_f : s.visR v = false := Bool.eq_false_iff.mpr hvis
          simp only [hv_f, Bool.false_eq_true, ↓reduceIte]
          split_ifs with hd0 hdone1 hlt
          · exact hdone1
          · apply ih _ (by simp only [bfsAdvance]; cases s.pairR v <;> exact hhL)
              ⟨v₀, hv₀_tail, ?_, ?_, ?_⟩
            · have hv_ne : v₀ ≠ v := by
                intro heq; subst heq
                simp only [bfsAdvance, hv₀_free] at hdone1
                exact hdone1 trivial
              simp only [bfsAdvance]
              cases s.pairR v <;> simp [Function.update_of_ne hv_ne, hv₀_vis]
            · simp only [bfsAdvance] at hdone1 ⊢
              cases hp : s.pairR v with
              | none => simp [hp] at hdone1
              | some _ => exact hv₀_free
            · simp only [bfsAdvance]
              cases s.pairR v <;> exact hv₀_hR
          · exact ih _ hhL ⟨v₀, hv₀_tail, hv₀_vis, hv₀_free, hv₀_hR⟩
          · exact ih _ hhL ⟨v₀, hv₀_tail, hv₀_vis, hv₀_free, hv₀_hR⟩

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
private theorem foldl_max_ge (f : Fin r → α) (vs : List (Fin r)) (acc : α) :
    acc ≤ vs.foldl (fun a v => max a (f v)) acc ∧
    ∀ v ∈ vs, f v ≤ vs.foldl (fun a v => max a (f v)) acc := by
  induction vs generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
  | cons v vs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max acc (f v))
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx'

omit [IsOrderedAddMonoid α] in
private theorem foldl_max_eq_zero (f : Fin r → α) (vs : List (Fin r)) (acc : α)
    (hacc : acc = 0) (hf : ∀ v ∈ vs, f v = 0) :
    vs.foldl (fun a v => max a (f v)) acc = 0 := by
  induction vs generalizing acc with
  | nil => exact hacc
  | cons v vs ih =>
    simp only [List.foldl_cons]
    apply ih
    · rw [hacc, hf v List.mem_cons_self, max_self]
    · exact fun x hx => hf x (List.mem_cons_of_mem _ hx)

omit [IsOrderedAddMonoid α] in
/-- Initial left labeling dominates every incident edge weight (`main.tex:255, 391`). -/
theorem le_initLabelL (w : Fin m × Fin r → α) (l : Fin m) (v : Fin r) :
    w (l, v) ≤ initLabelL w l := by
  have hr : 0 < r := Fin.pos v
  unfold initLabelL
  simp only [hr, ↓reduceDIte]
  exact (foldl_max_ge (fun x => w (l, x)) (List.finRange r) (w (l, ⟨0, hr⟩))).2 v
    (List.mem_finRange v)

omit [IsOrderedAddMonoid α] in
/-- For a zero-weight row, `initLabelL w l = 0`. -/
theorem initLabelL_eq_zero {w : Fin m × Fin r → α} {l : Fin m}
    (hzero : ∀ v, w (l, v) = 0) : initLabelL w l = 0 := by
  unfold initLabelL
  split_ifs with hr
  · exact foldl_max_eq_zero (fun x => w (l, x)) (List.finRange r) _ (hzero _) (fun v _ => hzero v)
  · rfl

end BfsCoreProofs

end Papers.arxiv_2502_20889
