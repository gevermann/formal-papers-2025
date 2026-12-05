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
public import Papers.arxiv_2502_20889.PruningAndDominance
public import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

/-!
# Core Sparse BFS and Deferred-Potential Engine for Kwok's Algorithm (`arXiv:2502.20889`)

Formalizes the Section 4.3–4.5 inner search machinery (`BFS`, `Introduce`, `Advance`) of Shawxing
Kwok, *A Faster Algorithm for Maximum Weight Matching on Unrestricted Bipartite Graphs*
(`arXiv:2502.20889`, `main.tex:641–1030`):

* Designated unmatched right vertex `r'` (`main.tex:815, 834–854`) replacing all virtual edges
  (Theorem 4.3.2 & Supplementary Footnote `main.tex:908–913`),
* Deferred suffix-sum vertex-labeling updates (`stageL`, `stageR`, `deltas`, `sumDelta`,
  `suffixSumsList`, `effHL`, `effHR`, `applyDeferredH`, Theorem 4.4.1),
* Best unmatched candidate `r*` and priority queue `F` of matched vertices in `R \ T.R`,
* Exact operation counters for the Section 4.6 amortized time complexity analysis.

All definitions work over an arbitrary linearly ordered additive commutative group `α` (including
`ℝ`, supporting unrestricted real-valued edge weights).

## Main definitions

* `KwokCost`, `KwokBfsState`: instrumented state of one Kwok BFS phase.
* `suffixSum`, `suffixSumsList`, `effHL`, `effHR`, `applyDeferredH`: deferred suffix-sum potential
  machinery (`main.tex:689–720, 1004–1026`).
* `kwokAdvance`, `kwokScanAdj`, `kwokStepRPrime`, `kwokDrainQueue`: core executable Section 4.5
  `Advance`, adjacency-list scan, `r'` shortcut, and queue-draining routines.
* `KwokOuterInv`, `KwokBfsTreeInv`, `KwokBfsInv`: outer and inner invariants over effective
  potentials `(effHL, effHR)`.

## Main results

* `suffixSumsList_getD`, `suffixSum_append_of_le`, `applyDeferredH_eq_eff`: exact algebraic
  equivalence between deferred suffix-sum updates and immediate dual updates (Theorem 4.4.1 core).
* `kwokAdvance_spec_tree`, `kwokAdvance_spec_general`: correctness and cost bounds of `Advance`.
-/

public section

namespace Papers.arxiv_2502_20889

open Finset
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Algorithm State, Deferred Suffix Sums, and Routines (`main.tex:809–1030`) -/

section KwokAlgorithm

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Exact operation counters for Section 4.6 and Section 5.1 complexity analysis
(`main.tex:1032–1045, 1071`). -/
structure KwokCost where
  /-- Number of inner-loop adjacency edge inspections (`ForEach r ∈ G.Adj[l]`). -/
  edgeScans : ℕ := 0
  /-- Number of `r'` shortcut checks (at most one per dequeued left vertex). -/
  rPrimeChecks : ℕ := 0
  /-- Number of priority-queue `Insert` operations into `F`. -/
  heapInserts : ℕ := 0
  /-- Number of priority-queue `DecreaseKey` operations on `F`. -/
  heapDecKeys : ℕ := 0
  /-- Number of priority-queue `ExtractMin` operations on `F` in `Introduce`. -/
  heapExtractMins : ℕ := 0
  /-- Number of priority-queue `Delete` operations on `F` in `Advance`. -/
  heapDeletes : ℕ := 0
  /-- Number of edges flipped along augmenting paths in `Advance`. -/
  augSteps : ℕ := 0
  /-- Total suffix-sum and deferred `h` updates over `T.L`, `T.R`, and `Δ`. -/
  deferredUpdates : ℕ := 0
  /-- Total resets of touched vertices (`T.L` and touched right vertices). -/
  touchedReset : ℕ := 0
  /-- Number of `Introduce` calls (dual-adjustment stages `|Δ|`). -/
  stages : ℕ := 0
  /-- Peak size of the priority queue `F` across all operations. -/
  maxHeapSize : ℕ := 0

/-- State of one Kwok BFS phase (`main.tex:809–1030`). -/
structure KwokBfsState (m r : ℕ) (α : Type*) where
  /-- Stored (unadjusted) left vertex potentials `l.h`. -/
  hL : Fin m → α
  /-- Stored (unadjusted) right vertex potentials `r.h`. -/
  hR : Fin r → α
  /-- Left mate array `l.pair`. -/
  pairL : Fin m → Option (Fin r)
  /-- Right mate array `r.pair`. -/
  pairR : Fin r → Option (Fin m)
  /-- Stage stamp `l.i` (`none` if `l ∉ T.L`, `some j` if `l` entered `T.L` at stage `j`). -/
  stageL : Fin m → Option ℕ
  /-- Stage stamp `r.i` (`none` if `r ∉ T.R`, `some j` if `r` entered `T.R` at stage `j`). -/
  stageR : Fin r → Option ℕ
  /-- BFS queue `Q`. -/
  queue : List (Fin m)
  /-- Parent pointers `r.π`. -/
  parentR : Fin r → Option (Fin m)
  /-- Shifted slack `r.slack' = r.slack + sumDelta` (`main.tex:696`). -/
  slack' : Fin r → WithTop α
  /-- Priority queue `F` of matched vertices in `R \ T.R` with finite `slack'` (`main.tex:698`). -/
  heap : Finset (Fin r)
  /-- Designated unmatched right vertex `r'` (`main.tex:815`). -/
  rPrime : Fin r
  /-- Best unmatched right vertex `r*` in `R \ T.R` with minimum `slack'` (`main.tex:697`). -/
  rStar : Fin r
  /-- Chronological list `Δ` of stage increments `δ` (`main.tex:694`). -/
  deltas : List α
  /-- Cumulative sum `∑ δ` of `deltas` (`main.tex:695`). -/
  sumDelta : α
  /-- Whether `Advance` has found and applied an augmenting path `p↑` and updated `h`. -/
  done : Bool
  /-- Accumulated exact operation counters. -/
  cost : KwokCost := {}

/-- Suffix sum `∑_{k ≥ j} Δ[k]` of `deltas` starting at stage index `j` (`main.tex:719, 1005`). -/
@[expose] def suffixSum (deltas : List α) (j : ℕ) : α :=
  (deltas.drop j).sum

/-- Suffix-sum list `S` computed from `Δ` (`main.tex:1005–1010`). -/
@[expose] def suffixSumsList : List α → List α
  | [] => []
  | d :: ds =>
    let rest := suffixSumsList ds
    (d + rest.headD 0) :: rest

/-- Effective left vertex potential `l.h - ∑_{k ≥ l.i} Δ[k]` (`Theorem 4.4.1`, `main.tex:719`). -/
@[expose] def effHL (s : KwokBfsState m r α) (l : Fin m) : α :=
  match s.stageL l with
  | none => s.hL l
  | some j => s.hL l - suffixSum s.deltas j

/-- Effective right vertex potential `r.h + ∑_{k ≥ r.i} Δ[k]` (`Theorem 4.4.1`, `main.tex:719`). -/
@[expose] def effHR (s : KwokBfsState m r α) (v : Fin r) : α :=
  match s.stageR v with
  | none => s.hR v
  | some j => s.hR v + suffixSum s.deltas j

/-- Apply deferred suffix-sum `h` updates to all vertices in `T.L` and `T.R`
(`main.tex:1004–1026`). -/
@[expose] def applyDeferredH (s : KwokBfsState m r α) : (Fin m → α) × (Fin r → α) :=
  let S := suffixSumsList s.deltas
  let hL' := fun l =>
    match s.stageL l with
    | none => s.hL l
    | some j => s.hL l - (S[j]?.getD 0)
  let hR' := fun v =>
    match s.stageR v with
    | none => s.hR v
    | some j => s.hR v + (S[j]?.getD 0)
  (hL', hR')

/-- Left vertices currently in the alternating tree `T.L`. -/
@[expose] def kwokVisitedLeft (s : KwokBfsState m r α) : Finset (Fin m) :=
  Finset.univ.filter fun l => (s.stageL l).isSome = true

/-- Left vertices already completely scanned during the current Kwok BFS phase. -/
@[expose] def kwokScannedLeft (s : KwokBfsState m r α) : Finset (Fin m) :=
  Finset.univ.filter fun l => (s.stageL l).isSome = true ∧ l ∉ s.queue

/-- Right vertices currently in the alternating tree `T.R`. -/
@[expose] def kwokVisitedRight (s : KwokBfsState m r α) : Finset (Fin r) :=
  Finset.univ.filter fun v => (s.stageR v).isSome = true

/-- Right vertices touched during the current Kwok BFS phase (entered `T.R` or finite `slack'`). -/
@[expose] def kwokTouchedRight (s : KwokBfsState m r α) : Finset (Fin r) :=
  Finset.univ.filter fun v => (s.stageR v).isSome = true ∨ s.slack' v ≠ ⊤

/-- Matched right vertices that have entered `F` or `T.R` during the current Kwok BFS phase. -/
@[expose] def kwokTouchedMatched (s : KwokBfsState m r α) : Finset (Fin r) :=
  Finset.univ.filter fun v =>
    (s.pairR v).isSome = true ∧ ((s.stageR v).isSome = true ∨ v ∈ s.heap)

omit [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] in
/-- Membership characterization for `kwokVisitedLeft`. -/
theorem mem_kwokVisitedLeft {s : KwokBfsState m r α} {l : Fin m} :
    l ∈ kwokVisitedLeft s ↔ (s.stageL l).isSome = true := by
  simp [kwokVisitedLeft]

omit [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] in
/-- Membership characterization for `kwokScannedLeft`. -/
theorem mem_kwokScannedLeft {s : KwokBfsState m r α} {l : Fin m} :
    l ∈ kwokScannedLeft s ↔ (s.stageL l).isSome = true ∧ l ∉ s.queue := by
  simp [kwokScannedLeft]

omit [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] in
/-- Membership characterization for `kwokVisitedRight`. -/
theorem mem_kwokVisitedRight {s : KwokBfsState m r α} {v : Fin r} :
    v ∈ kwokVisitedRight s ↔ (s.stageR v).isSome = true := by
  simp [kwokVisitedRight]

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
/-- Membership characterization for `kwokTouchedRight`. -/
theorem mem_kwokTouchedRight {s : KwokBfsState m r α} {v : Fin r} :
    v ∈ kwokTouchedRight s ↔ (s.stageR v).isSome = true ∨ s.slack' v ≠ ⊤ := by
  simp [kwokTouchedRight]

omit [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] in
/-- Membership characterization for `kwokTouchedMatched`. -/
theorem mem_kwokTouchedMatched {s : KwokBfsState m r α} {v : Fin r} :
    v ∈ kwokTouchedMatched s ↔
      (s.pairR v).isSome = true ∧ ((s.stageR v).isSome = true ∨ v ∈ s.heap) := by
  simp [kwokTouchedMatched]

/-- `Advance` subroutine of Kwok's algorithm (`main.tex:958–1030`):
introduces `v` into `T.R` at the current stage `s.deltas.length`, removes `v` from `F` if present,
and either enqueues `v.pair` or augments along `parentR` and applies deferred suffix-sum updates
to `hL` and `hR`. -/
@[expose] def kwokAdvance (s : KwokBfsState m r α) (v : Fin r) : KwokBfsState m r α :=
  let stage := s.deltas.length
  let delCost := if v ∈ s.heap then 1 else 0
  let heap' := s.heap.erase v
  let stageR' := Function.update s.stageR v (some stage)
  match s.pairR v with
  | some l' =>
    { s with
      stageR := stageR'
      stageL := Function.update s.stageL l' (some stage)
      queue := s.queue ++ [l']
      heap := heap'
      cost := { s.cost with heapDeletes := s.cost.heapDeletes + delCost } }
  | none =>
    let res := augmentChain s.parentR m (some v) s.pairL s.pairR
    let (hL', hR') := applyDeferredH s
    let defCost := s.deltas.length + (kwokVisitedLeft s).card + (kwokVisitedRight s).card
    let resetCost := (kwokVisitedLeft s).card + (kwokTouchedRight s).card + 1
    { s with
      hL := hL'
      hR := hR'
      pairL := res.1
      pairR := res.2.1
      stageR := stageR'
      heap := heap'
      done := true
      cost :=
        { s.cost with
          heapDeletes := s.cost.heapDeletes + delCost
          augSteps := s.cost.augSteps + res.2.2
          deferredUpdates := s.cost.deferredUpdates + defCost
          touchedReset := s.cost.touchedReset + resetCost } }

/-- Sparse adjacency-list scan `ForEach r ∈ G.Adj[u]` (`main.tex:857–897`, with typographical slip
`r'.i ≠ nil` at `main.tex:859` corrected to `r.i ≠ nil`). -/
@[expose] def kwokScanAdj (w : Fin m × Fin r → α) (u : Fin m) :
    List (Fin r) → KwokBfsState m r α → KwokBfsState m r α
  | [], s => s
  | v :: vs, s =>
    if s.done then s
    else
      let s0 := { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 } }
      if (s0.stageR v).isSome then
        kwokScanAdj w u vs s0
      else
        let d := s0.hL u + s0.hR v - w (u, v)
        if d = 0 then
          let s1 := kwokAdvance { s0 with parentR := Function.update s0.parentR v (some u) } v
          if s1.done then s1 else kwokScanAdj w u vs s1
        else
          let d' : WithTop α := ↑(d + s0.sumDelta)
          if d' < s0.slack' v then
            let s1 :=
              { s0 with
                slack' := Function.update s0.slack' v d'
                parentR := Function.update s0.parentR v (some u) }
            match s1.pairR v with
            | none =>
              let rStar' := if d' < s1.slack' s1.rStar then v else s1.rStar
              kwokScanAdj w u vs { s1 with rStar := rStar' }
            | some _ =>
              if v ∈ s1.heap then
                kwokScanAdj w u vs
                  { s1 with cost := { s1.cost with heapDecKeys := s1.cost.heapDecKeys + 1 } }
              else
                let heap' := insert v s1.heap
                kwokScanAdj w u vs
                  { s1 with
                    heap := heap'
                    cost :=
                      { s1.cost with
                        heapInserts := s1.cost.heapInserts + 1
                        maxHeapSize := max s1.cost.maxHeapSize heap'.card } }
          else
            kwokScanAdj w u vs s0

/-- `r'` virtual-edge shortcut step performed upon dequeuing `u` (`main.tex:834–854` and
Supplementary Footnote `main.tex:908–913`). -/
@[expose] def kwokStepRPrime (u : Fin m) (s : KwokBfsState m r α) : KwokBfsState m r α :=
  if s.done then s
  else
    let s0 := { s with cost := { s.cost with rPrimeChecks := s.cost.rPrimeChecks + 1 } }
    if s0.hL u = 0 then
      kwokAdvance { s0 with parentR := Function.update s0.parentR s0.rPrime (some u) } s0.rPrime
    else
      let dVirt : WithTop α := ((s0.hL u + s0.sumDelta : α) : WithTop α)
      if dVirt < s0.slack' s0.rPrime then
        let s1 :=
          { s0 with
            slack' := Function.update s0.slack' s0.rPrime dVirt
            parentR := Function.update s0.parentR s0.rPrime (some u) }
        let rStar' := if dVirt < s1.slack' s1.rStar then s1.rPrime else s1.rStar
        { s1 with rStar := rStar' }
      else
        s0

/-- Drain the BFS queue `Q` (`Repeat Q is empty`, `main.tex:830–898`).
Keeps `u` at the head of `queue` during `kwokStepRPrime` and `kwokScanAdj`, then pops `u`
immediately afterward (identical to dequeuing before scanning, since `kwokAdvance` only appends
at the tail of `queue`). -/
@[expose] def kwokDrainQueue (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α) :
    ℕ → KwokBfsState m r α → KwokBfsState m r α
  | 0, s => s
  | fuel + 1, s =>
    if s.done then s
    else
      match s.queue with
      | [] => s
      | u :: _ =>
        let s1 := kwokStepRPrime u s
        if s1.done then s1
        else
          let s2 := kwokScanAdj w u (adj u) s1
          if s2.done then s2
          else kwokDrainQueue adj w fuel { s2 with queue := s2.queue.tail }

omit [IsOrderedAddMonoid α] in
/-- `kwokAdvance` never modifies the dual-increment list `deltas`. -/
theorem kwokAdvance_deltas (s : KwokBfsState m r α) (v : Fin r) :
    (kwokAdvance s v).deltas = s.deltas := by
  unfold kwokAdvance; cases s.pairR v <;> rfl

omit [IsOrderedAddMonoid α] in
/-- `kwokAdvance` never modifies `sumDelta`. -/
theorem kwokAdvance_sumDelta (s : KwokBfsState m r α) (v : Fin r) :
    (kwokAdvance s v).sumDelta = s.sumDelta := by
  unfold kwokAdvance; cases s.pairR v <;> rfl

omit [IsOrderedAddMonoid α] in
/-- `kwokAdvance` never modifies `slack'`. -/
theorem kwokAdvance_slack' (s : KwokBfsState m r α) (v : Fin r) :
    (kwokAdvance s v).slack' = s.slack' := by
  unfold kwokAdvance; cases s.pairR v <;> rfl

omit [IsOrderedAddMonoid α] in
/-- `kwokAdvance` updates `stageR` at `v` to `some s.deltas.length`. -/
theorem kwokAdvance_stageR (s : KwokBfsState m r α) (v : Fin r) :
    (kwokAdvance s v).stageR = Function.update s.stageR v (some s.deltas.length) := by
  unfold kwokAdvance; cases s.pairR v <;> rfl

omit [IsOrderedAddMonoid α] in
/-- `kwokAdvance s v` marks `v` as visited in `stageR`. -/
theorem kwokAdvance_stageR_self (s : KwokBfsState m r α) (v : Fin r) :
    ((kwokAdvance s v).stageR v).isSome = true := by
  rw [kwokAdvance_stageR, Function.update_self]; rfl

omit [IsOrderedAddMonoid α] in
/-- `kwokAdvance s v` removes `v` from the priority queue `heap`. -/
theorem kwokAdvance_heap (s : KwokBfsState m r α) (v : Fin r) :
    (kwokAdvance s v).heap = s.heap.erase v := by
  unfold kwokAdvance; cases s.pairR v <;> rfl

omit [IsOrderedAddMonoid α] in
/-- When `v` is unmatched, `kwokAdvance s v` completes the BFS phase (`done = true`). -/
theorem kwokAdvance_done_of_pairR_none {s : KwokBfsState m r α} {v : Fin r}
    (hv : s.pairR v = none) : (kwokAdvance s v).done = true := by
  unfold kwokAdvance; simp [hv]

omit [IsOrderedAddMonoid α] in
/-- When `v` is matched, `kwokAdvance s v` preserves `done`. -/
theorem kwokAdvance_done_of_pairR_some {s : KwokBfsState m r α} {v : Fin r} {l' : Fin m}
    (hv : s.pairR v = some l') : (kwokAdvance s v).done = s.done := by
  unfold kwokAdvance; simp [hv]

omit [IsOrderedAddMonoid α] in
/-- When `v` is matched, `kwokAdvance s v` preserves `hL`. -/
theorem kwokAdvance_hL_of_pairR_some {s : KwokBfsState m r α} {v : Fin r} {l' : Fin m}
    (hv : s.pairR v = some l') : (kwokAdvance s v).hL = s.hL := by
  unfold kwokAdvance; simp [hv]

omit [IsOrderedAddMonoid α] in
/-- When `v` is matched, `kwokAdvance s v` preserves `hR`. -/
theorem kwokAdvance_hR_of_pairR_some {s : KwokBfsState m r α} {v : Fin r} {l' : Fin m}
    (hv : s.pairR v = some l') : (kwokAdvance s v).hR = s.hR := by
  unfold kwokAdvance; simp [hv]

omit [IsOrderedAddMonoid α] in
/-- When `v` is matched, `kwokAdvance s v` preserves `pairR`. -/
theorem kwokAdvance_pairR_of_pairR_some {s : KwokBfsState m r α} {v : Fin r} {l' : Fin m}
    (hv : s.pairR v = some l') : (kwokAdvance s v).pairR = s.pairR := by
  unfold kwokAdvance; simp [hv]

omit [IsOrderedAddMonoid α] in
/-- When `v` is matched to `l'`, `kwokAdvance s v` updates `stageL l'` to `some s.deltas.length`. -/
theorem kwokAdvance_stageL_of_pairR_some {s : KwokBfsState m r α} {v : Fin r} {l' : Fin m}
    (hv : s.pairR v = some l') :
    (kwokAdvance s v).stageL = Function.update s.stageL l' (some s.deltas.length) := by
  unfold kwokAdvance; simp [hv]

omit [IsOrderedAddMonoid α] in
/-- When `v` is unmatched, `kwokAdvance s v` writes `(applyDeferredH s).1` to `hL`. -/
theorem kwokAdvance_hL_of_pairR_none {s : KwokBfsState m r α} {v : Fin r}
    (hv : s.pairR v = none) : (kwokAdvance s v).hL = (applyDeferredH s).1 := by
  unfold kwokAdvance; simp [hv]

omit [IsOrderedAddMonoid α] in
/-- When `v` is unmatched, `kwokAdvance s v` writes `(applyDeferredH s).2` to `hR`. -/
theorem kwokAdvance_hR_of_pairR_none {s : KwokBfsState m r α} {v : Fin r}
    (hv : s.pairR v = none) : (kwokAdvance s v).hR = (applyDeferredH s).2 := by
  unfold kwokAdvance; simp [hv]

omit [IsOrderedAddMonoid α] in
/-- When `v ∉ s.heap`, `kwokAdvance s v` does not increment `heapDeletes`. -/
theorem kwokAdvance_heapDeletes_of_notMem {s : KwokBfsState m r α} {v : Fin r}
    (hv : v ∉ s.heap) : (kwokAdvance s v).cost.heapDeletes = s.cost.heapDeletes := by
  unfold kwokAdvance; cases s.pairR v <;> simp [hv]

omit [IsOrderedAddMonoid α] in
/-- Erasing a matched vertex `v` from `heap` and recording an extract-min before calling
`kwokAdvance` matches calling `kwokAdvance s v` with `heapExtractMins` incremented by `1`. -/
theorem kwokAdvance_erase_extract_eq {s : KwokBfsState m r α} {v : Fin r} {l' : Fin m}
    (hv : s.pairR v = some l') :
    kwokAdvance
      { s with
        heap := s.heap.erase v
        cost := { s.cost with heapExtractMins := s.cost.heapExtractMins + 1 } } v =
      { kwokAdvance s v with
        cost := { s.cost with heapExtractMins := s.cost.heapExtractMins + 1 } } := by
  unfold kwokAdvance
  simp only [hv, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
    add_zero, Finset.erase_idem]

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokScanAdj` on an empty adjacency tail. -/
theorem kwokScanAdj_nil (w : Fin m × Fin r → α) (u : Fin m) (s : KwokBfsState m r α) :
    kwokScanAdj w u [] s = s := rfl

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokScanAdj` when already `done = true`. -/
theorem kwokScanAdj_cons_done {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : KwokBfsState m r α} (hd : s.done = true) :
    kwokScanAdj w u (v :: vs) s = s := by
  simp [kwokScanAdj, hd]

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokScanAdj` skipping an already-visited right vertex. -/
theorem kwokScanAdj_cons_visR {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : KwokBfsState m r α} (hd : s.done = false)
    (hv : (s.stageR v).isSome = true) :
    kwokScanAdj w u (v :: vs) s =
      kwokScanAdj w u vs { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 } } := by
  conv_lhs => unfold kwokScanAdj
  cases h : s.done with
  | true => rw [hd] at h; cases h
  | false => simp [hv]

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokScanAdj` on a tight edge that terminates immediately. -/
theorem kwokScanAdj_cons_zero_done {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : KwokBfsState m r α} (hd : s.done = false)
    (hv : (s.stageR v).isSome = false) (hd0 : s.hL u + s.hR v - w (u, v) = 0)
    (hdone1 : (kwokAdvance
      { s with
        cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
        parentR := Function.update s.parentR v (some u) } v).done = true) :
    kwokScanAdj w u (v :: vs) s = kwokAdvance
      { s with
        cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
        parentR := Function.update s.parentR v (some u) } v := by
  conv_lhs => unfold kwokScanAdj
  cases h : s.done with
  | true => rw [hd] at h; cases h
  | false =>
    simp only [h] at hdone1
    simp only [Bool.false_eq_true, ↓reduceIte, hv, hd0, hdone1]

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokScanAdj` on a tight matched edge continuing the row scan. -/
theorem kwokScanAdj_cons_zero_cont {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : KwokBfsState m r α} (hd : s.done = false)
    (hv : (s.stageR v).isSome = false) (hd0 : s.hL u + s.hR v - w (u, v) = 0)
    (hdone1 : (kwokAdvance
      { s with
        cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
        parentR := Function.update s.parentR v (some u) } v).done = false) :
    kwokScanAdj w u (v :: vs) s = kwokScanAdj w u vs (kwokAdvance
      { s with
        cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
        parentR := Function.update s.parentR v (some u) } v) := by
  conv_lhs => unfold kwokScanAdj
  cases h : s.done with
  | true => rw [hd] at h; cases h
  | false =>
    simp only [h] at hdone1
    simp only [Bool.false_eq_true, ↓reduceIte, hv, hd0, hdone1]

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokScanAdj` when slack does not strictly decrease. -/
theorem kwokScanAdj_cons_ge {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : KwokBfsState m r α} (hd : s.done = false)
    (hv : (s.stageR v).isSome = false) (hd0 : s.hL u + s.hR v - w (u, v) ≠ 0)
    (hlt : ¬ (((s.hL u + s.hR v - w (u, v) + s.sumDelta : α) : WithTop α) < s.slack' v)) :
    kwokScanAdj w u (v :: vs) s =
      kwokScanAdj w u vs { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 } } := by
  conv_lhs => unfold kwokScanAdj
  cases h : s.done with
  | true => rw [hd] at h; cases h
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hv, hd0, hlt]

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokScanAdj` when slack strictly decreases at an unvisited neighbor `v`. -/
theorem kwokScanAdj_cons_lt {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : KwokBfsState m r α} (hd : s.done = false)
    (hv : (s.stageR v).isSome = false) (hd0 : s.hL u + s.hR v - w (u, v) ≠ 0)
    (hlt : ((s.hL u + s.hR v - w (u, v) + s.sumDelta : α) : WithTop α) < s.slack' v) :
    let d' : WithTop α := ((s.hL u + s.hR v - w (u, v) + s.sumDelta : α) : WithTop α)
    let s1_base : KwokBfsState m r α :=
      { s with
        cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
        slack' := Function.update s.slack' v d'
        parentR := Function.update s.parentR v (some u) }
    let s1 : KwokBfsState m r α :=
      match s1_base.pairR v with
      | none =>
        { s1_base with rStar := if d' < s1_base.slack' s1_base.rStar then v else s1_base.rStar }
      | some _ =>
        if v ∈ s1_base.heap then
          { s1_base with cost := { s1_base.cost with heapDecKeys := s1_base.cost.heapDecKeys + 1 } }
        else
          let heap' := insert v s1_base.heap
          { s1_base with
            heap := heap'
            cost :=
              { s1_base.cost with
                heapInserts := s1_base.cost.heapInserts + 1
                maxHeapSize := max s1_base.cost.maxHeapSize heap'.card } }
    kwokScanAdj w u (v :: vs) s = kwokScanAdj w u vs s1 := by
  dsimp only
  conv_lhs => unfold kwokScanAdj
  cases h : s.done with
  | true => rw [hd] at h; cases h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hv, hd0, hlt]
    cases s.pairR v with
    | none => rfl
    | some _ => split_ifs <;> rfl

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokStepRPrime` when already `done = true`. -/
theorem kwokStepRPrime_done {u : Fin m} {s : KwokBfsState m r α} (hd : s.done = true) :
    kwokStepRPrime u s = s := by
  simp [kwokStepRPrime, hd]

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokStepRPrime` when `s.hL u = 0`. -/
theorem kwokStepRPrime_zero {u : Fin m} {s : KwokBfsState m r α}
    (hd : s.done = false) (hhL : s.hL u = 0) :
    kwokStepRPrime u s = kwokAdvance
      { s with
        cost := { s.cost with rPrimeChecks := s.cost.rPrimeChecks + 1 }
        parentR := Function.update s.parentR s.rPrime (some u) } s.rPrime := by
  conv_lhs => unfold kwokStepRPrime
  cases h : s.done with
  | true => rw [hd] at h; cases h
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hhL]

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokStepRPrime` when `s.hL u ≠ 0`. -/
theorem kwokStepRPrime_pos {u : Fin m} {s : KwokBfsState m r α}
    (hd : s.done = false) (hhL : s.hL u ≠ 0) :
    let s0 := { s with cost := { s.cost with rPrimeChecks := s.cost.rPrimeChecks + 1 } }
    let dVirt : WithTop α := ((s0.hL u + s0.sumDelta : α) : WithTop α)
    kwokStepRPrime u s =
      if dVirt < s0.slack' s0.rPrime then
        let s1a :=
          { s0 with
            slack' := Function.update s0.slack' s0.rPrime dVirt
            parentR := Function.update s0.parentR s0.rPrime (some u) }
        { s1a with rStar := if dVirt < s1a.slack' s1a.rStar then s1a.rPrime else s1a.rStar }
      else s0 := by
  dsimp only
  conv_lhs => unfold kwokStepRPrime
  cases h : s.done with
  | true => rw [hd] at h; cases h
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hhL]

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokDrainQueue` with zero fuel. -/
theorem kwokDrainQueue_zero (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α)
    (s : KwokBfsState m r α) : kwokDrainQueue adj w 0 s = s := rfl

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokDrainQueue` when already `done = true`. -/
theorem kwokDrainQueue_succ_done {adj : Fin m → List (Fin r)} {w : Fin m × Fin r → α}
    {k : ℕ} {s : KwokBfsState m r α} (hd : s.done = true) :
    kwokDrainQueue adj w (k + 1) s = s := by
  simp [kwokDrainQueue, hd]

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokDrainQueue` when the queue is empty. -/
theorem kwokDrainQueue_succ_nil {adj : Fin m → List (Fin r)} {w : Fin m × Fin r → α}
    {k : ℕ} {s : KwokBfsState m r α} (hd : s.done = false) (hq : s.queue = []) :
    kwokDrainQueue adj w (k + 1) s = s := by
  simp [kwokDrainQueue, hd, hq]

omit [IsOrderedAddMonoid α] in
/-- Equation lemma for `kwokDrainQueue` processing a non-empty queue head `u :: qs`. -/
theorem kwokDrainQueue_succ_cons {adj : Fin m → List (Fin r)} {w : Fin m × Fin r → α}
    {k : ℕ} {s : KwokBfsState m r α} {u : Fin m} {qs : List (Fin m)}
    (hd : s.done = false) (hq : s.queue = u :: qs) :
    let s1 := kwokStepRPrime u s
    let s2 := kwokScanAdj w u (adj u) s1
    kwokDrainQueue adj w (k + 1) s =
      if s1.done then s1
      else if s2.done then s2
      else kwokDrainQueue adj w k { s2 with queue := s2.queue.tail } := by
  dsimp only
  conv_lhs => unfold kwokDrainQueue
  simp only [hd, Bool.false_eq_true, ↓reduceIte, hq]

end KwokAlgorithm

/-! ### Deferred Suffix-Sum Algebraic Identities (Theorem 4.4.1 Core) -/

section SuffixSumProofs

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- `suffixSumsList` has the same length as `deltas`. -/
theorem suffixSumsList_length (deltas : List α) :
    (suffixSumsList deltas).length = deltas.length := by
  induction deltas with
  | nil => rfl
  | cons d ds ih => simp [suffixSumsList, ih]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
private theorem suffixSumsList_headD (deltas : List α) :
    (suffixSumsList deltas).headD 0 = deltas.sum := by
  induction deltas with
  | nil => rfl
  | cons d ds ih => simp only [suffixSumsList, List.headD_cons, List.sum_cons, ih]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- For every index `j`, the `j`-th entry of `suffixSumsList deltas` (defaulting to `0`) equals
`suffixSum deltas j` (`main.tex:1005–1010`). -/
theorem suffixSumsList_getD (deltas : List α) (j : ℕ) :
    ((suffixSumsList deltas)[j]?.getD 0) = suffixSum deltas j := by
  induction deltas generalizing j with
  | nil => simp [suffixSumsList, suffixSum]
  | cons d ds ih =>
    cases j with
    | zero =>
      simp only [suffixSumsList, suffixSum, List.drop_zero, List.sum_cons,
        List.getElem?_cons_zero, Option.getD_some, suffixSumsList_headD]
    | succ k =>
      simp only [suffixSumsList, suffixSum, List.drop_succ_cons, List.getElem?_cons_succ]
      exact ih k

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- At the current stage `j = deltas.length`, the suffix sum is `0` (Footnote 1,
`main.tex:807`). -/
theorem suffixSum_length (deltas : List α) : suffixSum deltas deltas.length = 0 := by
  simp [suffixSum]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- Appending `δ` to `deltas` increases `suffixSum deltas j` by `δ` for all `j ≤ deltas.length`
(`Theorem 4.4.1`, `main.tex:719`). -/
theorem suffixSum_append_of_le (deltas : List α) (δ : α) {j : ℕ} (hj : j ≤ deltas.length) :
    suffixSum (deltas ++ [δ]) j = suffixSum deltas j + δ := by
  simp only [suffixSum, List.drop_append_of_le_length hj, List.sum_append, List.sum_singleton]

omit [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] in
private theorem list_sum_nonneg [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {xs : List α} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.sum_cons]
    exact add_nonneg (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- If every stage increment in `deltas` is non-negative, every suffix sum is non-negative. -/
theorem suffixSum_nonneg {deltas : List α} (h : ∀ d ∈ deltas, 0 ≤ d) (j : ℕ) :
    0 ≤ suffixSum deltas j :=
  list_sum_nonneg fun x hx => h x (List.mem_of_mem_drop hx)

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- **Theorem 4.4.1 (exactness of deferred suffix-sum updates)** (`main.tex:687, 1004–1026`):
`applyDeferredH s` produces the exact effective potentials `(effHL s, effHR s)`. -/
theorem applyDeferredH_eq_eff (s : KwokBfsState m r α) :
    applyDeferredH s = (effHL s, effHR s) := by
  unfold applyDeferredH
  ext l
  · simp only [effHL]
    cases s.stageL l with
    | none => rfl
    | some j => simp only [suffixSumsList_getD]
  · simp only [effHR]
    cases s.stageR l with
    | none => rfl
    | some j => simp only [suffixSumsList_getD]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- At stage `0`, `suffixSum deltas 0` equals the full sum `deltas.sum`. -/
theorem suffixSum_zero (deltas : List α) : suffixSum deltas 0 = deltas.sum := by
  simp [suffixSum]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- Any suffix sum of the empty increment list is `0`. -/
theorem suffixSum_nil (j : ℕ) : suffixSum ([] : List α) j = 0 := by
  simp [suffixSum]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- **Footnote 1 (`main.tex:807`)**: any left vertex introduced at the current stage
`s.deltas.length` has effective potential equal to its stored potential `s.hL u`. -/
theorem effHL_of_stage_eq_length {s : KwokBfsState m r α} {u : Fin m}
    (hu : s.stageL u = some s.deltas.length) :
    effHL s u = s.hL u := by
  simp [effHL, hu, suffixSum_length]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- Any unvisited left vertex (`s.stageL l = none`) has effective potential equal to `s.hL l`. -/
theorem effHL_of_stage_none {s : KwokBfsState m r α} {l : Fin m}
    (hl : s.stageL l = none) :
    effHL s l = s.hL l := by
  simp [effHL, hl]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- A left vertex visited at stage `j` has effective potential `s.hL l - suffixSum s.deltas j`. -/
theorem effHL_of_stage_some {s : KwokBfsState m r α} {l : Fin m} {j : ℕ}
    (hl : s.stageL l = some j) :
    effHL s l = s.hL l - suffixSum s.deltas j := by
  simp [effHL, hl]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- **Footnote 1 (`main.tex:807`)**: any right vertex outside `T.R` (`s.stageR v = none`) has
effective potential equal to its stored potential `s.hR v`. -/
theorem effHR_of_stage_none {s : KwokBfsState m r α} {v : Fin r}
    (hv : s.stageR v = none) :
    effHR s v = s.hR v := by
  simp [effHR, hv]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- A right vertex visited at stage `j` has effective potential `s.hR v + suffixSum s.deltas j`. -/
theorem effHR_of_stage_some {s : KwokBfsState m r α} {v : Fin r} {j : ℕ}
    (hv : s.stageR v = some j) :
    effHR s v = s.hR v + suffixSum s.deltas j := by
  simp [effHR, hv]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- Congruence lemma for `effHL` when `hL`, `stageL`, and `deltas` agree. -/
theorem effHL_congr {s₁ s₂ : KwokBfsState m r α}
    (hhL : s₁.hL = s₂.hL) (hstageL : s₁.stageL = s₂.stageL) (hdeltas : s₁.deltas = s₂.deltas) :
    effHL s₁ = effHL s₂ := by
  funext l; simp [effHL, hhL, hstageL, hdeltas]

omit [LinearOrder α] [IsOrderedAddMonoid α] in
/-- Congruence lemma for `effHR` when `hR`, `stageR`, and `deltas` agree. -/
theorem effHR_congr {s₁ s₂ : KwokBfsState m r α}
    (hhR : s₁.hR = s₂.hR) (hstageR : s₁.stageR = s₂.stageR) (hdeltas : s₁.deltas = s₂.deltas) :
    effHR s₁ = effHR s₂ := by
  funext v; simp [effHR, hhR, hstageR, hdeltas]

end SuffixSumProofs

/-! ### Invariants and Core BFS Specifications -/

section KwokBfsCoreProofs

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Outer invariant of Kwok's algorithm over the zero-padded weights `paddedWeight G0 w`. -/
structure KwokOuterInv (G0 : Fin m × Fin r → Bool) (w : Fin m × Fin r → α)
    (hL : Fin m → α) (hR : Fin r → α)
    (pairL : Fin m → Option (Fin r)) (pairR : Fin r → Option (Fin m)) : Prop where
  /-- Mate consistency. -/
  mp : MatchingPair pairL pairR
  /-- Labeling feasibility on the zero-padded complete bipartite graph. -/
  feas : IsFeasibleLabeling (completeBipartite (Fin m) (Fin r)) (paddedWeight G0 w) hL hR
  /-- Every matched edge is tight for `paddedWeight G0 w`. -/
  tight : ∀ l v, pairL l = some v → paddedWeight G0 w (l, v) = hL l + hR v
  /-- Corollary 3.1.4: unmatched right vertices have `r.h = 0`. -/
  hR_unmatched : ∀ v, pairR v = none → hR v = 0
  /-- Corollary 3.1.5: all right vertices have `r.h ≥ 0`. -/
  hR_nonneg : ∀ v, 0 ≤ hR v
  /-- All left vertices have `l.h ≥ 0` (since `paddedWeight ≥ 0`). -/
  hL_nonneg : ∀ l, 0 ≤ hL l

/-- Slack-independent tree, duality, and deferred-stage core invariant of a Kwok BFS phase. -/
structure KwokBfsTreeInv (G0 : Fin m × Fin r → Bool) (w : Fin m × Fin r → α) (root : Fin m)
    (origL : Fin m → Option (Fin r)) (origR : Fin r → Option (Fin m))
    (s : KwokBfsState m r α) : Prop where
  /-- Mate consistency. -/
  mp : MatchingPair s.pairL s.pairR
  /-- Labeling feasibility of `(effHL, effHR)` when searching, or `(hL, hR)` when done. -/
  feas : IsFeasibleLabeling (completeBipartite (Fin m) (Fin r)) (paddedWeight G0 w)
    (if s.done then s.hL else effHL s) (if s.done then s.hR else effHR s)
  /-- Tightness of matched edges under effective potentials (or updated potentials when done). -/
  tight : ∀ l v, s.pairL l = some v →
    paddedWeight G0 w (l, v) =
      (if s.done then s.hL l else effHL s l) + (if s.done then s.hR v else effHR s v)
  /-- Corollary 3.1.4 under effective potentials (or updated potentials when done). -/
  hR_unmatched : ∀ v, s.pairR v = none → (if s.done then s.hR v else effHR s v) = 0
  /-- Corollary 3.1.5 under effective potentials (or updated potentials when done). -/
  hR_nonneg : ∀ v, 0 ≤ (if s.done then s.hR v else effHR s v)
  /-- Non-negativity of left potentials. -/
  hL_nonneg : ∀ l, 0 ≤ (if s.done then s.hL l else effHL s l)
  /-- Augmentation postcondition when `done = true`. -/
  done_grow : s.done = true →
    matchedLeft (pairToMatching s.pairL) = insert root (matchedLeft (pairToMatching origL)) ∧
    matchedRight (pairToMatching origL) ⊆ matchedRight (pairToMatching s.pairL) ∧
    (pairToMatching s.pairL).card = (pairToMatching origL).card + 1
  /-- While searching, the matching is unchanged. -/
  active_eq : s.done = false → s.pairL = origL ∧ s.pairR = origR
  /-- While searching, `root` is unmatched. -/
  root_free : s.done = false → s.pairL root = none
  /-- While searching, `root` entered `T.L` at stage `0`. -/
  root_vis : s.done = false → s.stageL root = some 0
  /-- While searching, `r'` is unmatched. -/
  rPrime_free : s.done = false → s.pairR s.rPrime = none
  /-- While searching, `r*` is unmatched. -/
  rStar_free : s.done = false → s.pairR s.rStar = none
  /-- Every vertex in `T.R` is matched to a vertex in `T.L`. -/
  visR_matched : s.done = false → ∀ v, (s.stageR v).isSome = true →
    ∃ l, s.pairR v = some l ∧ (s.stageL l).isSome = true
  /-- Every vertex in `T.L` is either `root` or matched to a vertex in `T.R`. -/
  visL_matched_or_root : s.done = false → ∀ l, (s.stageL l).isSome = true →
    l = root ∨ ∃ v, s.pairL l = some v ∧ (s.stageR v).isSome = true
  /-- Every vertex in `T.L` is reachable from `root` by a tight alternating tree path. -/
  visL_tree : s.done = false → ∀ l, (s.stageL l).isSome = true →
    ∃ es, TreePath root s.pairL s.parentR l es ∧
      (∀ e ∈ es, paddedWeight G0 w e = effHL s e.1 + effHR s e.2 ∧
        (s.stageL e.1).isSome = true ∧ (s.stageR e.2).isSome = true)
  /-- Queue elements are distinct. -/
  queue_nodup : s.done = false → s.queue.Nodup
  /-- Footnote 1: every queued vertex was introduced at the current stage `s.deltas.length`. -/
  queue_stage : s.done = false → ∀ l ∈ s.queue, s.stageL l = some s.deltas.length
  /-- All stage stamps in `T.L` are `≤ s.deltas.length`. -/
  stageL_le : s.done = false → ∀ l j, s.stageL l = some j → j ≤ s.deltas.length
  /-- All stage stamps in `T.R` are `≤ s.deltas.length`. -/
  stageR_le : s.done = false → ∀ v j, s.stageR v = some j → j ≤ s.deltas.length
  /-- `sumDelta` equals `deltas.sum`. -/
  sumDelta_eq : s.done = false → s.sumDelta = s.deltas.sum
  /-- All recorded dual increments `δ ∈ Δ` are strictly positive. -/
  deltas_pos : ∀ d ∈ s.deltas, 0 < d
  /-- Exact characterization of the priority queue `F`. -/
  heap_mem : s.done = false → ∀ v,
    v ∈ s.heap ↔ s.stageR v = none ∧ (s.pairR v).isSome = true ∧ s.slack' v ≠ ⊤
  /-- `r*` minimizes `slack'` among all unmatched right vertices. -/
  rStar_min : s.done = false → ∀ v, s.pairR v = none → s.slack' s.rStar ≤ s.slack' v

/-- Full inner invariant of a Kwok BFS phase. -/
structure KwokBfsInv (G0 : Fin m × Fin r → Bool) (adj : Fin m → List (Fin r))
    (w : Fin m × Fin r → α) (root : Fin m)
    (origL : Fin m → Option (Fin r)) (origR : Fin r → Option (Fin m))
    (s : KwokBfsState m r α) : Prop extends KwokBfsTreeInv G0 w root origL origR s where
  /-- Every unvisited right vertex has strictly positive effective slack (`sumDelta < slack' v`). -/
  slack'_pos : s.done = false → ∀ v, s.stageR v = none → (s.sumDelta : WithTop α) < s.slack' v
  /-- Every finite `slack'` is attained by `parentR v ∈ T.L`. -/
  slack'_attained : s.done = false → ∀ v (d' : α), s.stageR v = none →
    s.slack' v = (d' : WithTop α) →
    ∃ u, s.parentR v = some u ∧ (s.stageL u).isSome = true ∧
      effHL s u + effHR s v - paddedWeight G0 w (u, v) + s.sumDelta = d'
  /-- For every scanned `u ∈ T.L` and unvisited `v` that is either `r'` or in `adj u`,
  `slack' v ≤ effHL u + effHR v - wPad (u, v) + sumDelta`. -/
  slack'_le_scanned : s.done = false → ∀ u, (s.stageL u).isSome = true → u ∉ s.queue →
    ∀ v, s.stageR v = none → (v = s.rPrime ∨ v ∈ adj u) →
      s.slack' v ≤ (↑(effHL s u + effHR s v - paddedWeight G0 w (u, v) + s.sumDelta) : WithTop α)

omit [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] in
/-- At most `m` left vertices can be scanned in a Kwok BFS phase. -/
theorem card_kwokScannedLeft_le (s : KwokBfsState m r α) : (kwokScannedLeft s).card ≤ m := by
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (kwokScannedLeft s)

omit [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] in
/-- At most `m` left vertices lie in `T.L`. -/
theorem card_kwokVisitedLeft_le (s : KwokBfsState m r α) : (kwokVisitedLeft s).card ≤ m := by
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (kwokVisitedLeft s)

omit [IsOrderedAddMonoid α] in
/-- While searching, fewer than `m` right vertices lie in `T.R`. -/
theorem card_kwokVisitedRight_lt {G0 : Fin m × Fin r → Bool} {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : KwokBfsState m r α} (hs : KwokBfsTreeInv G0 w root origL origR s) (hnd : s.done = false) :
    (kwokVisitedRight s).card < m := by
  have hsub : kwokVisitedRight s ⊆ matchedRight (pairToMatching s.pairL) := by
    intro v hv
    have hv' : (s.stageR v).isSome = true := (Finset.mem_filter.mp hv).2
    obtain ⟨l, hl, _⟩ := hs.visR_matched hnd v hv'
    rw [mem_matchedRight_pairToMatching hs.mp, hl]
    rfl
  exact (Finset.card_le_card hsub).trans_lt (card_matchedRight_lt_left hs.mp (hs.root_free hnd))

omit [IsOrderedAddMonoid α] in
/-- While searching, fewer than `m` matched right vertices have entered `F` or `T.R`. -/
theorem card_kwokTouchedMatched_lt {G0 : Fin m × Fin r → Bool} {w : Fin m × Fin r → α}
    {root : Fin m} {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : KwokBfsState m r α} (hs : KwokBfsTreeInv G0 w root origL origR s) (hnd : s.done = false) :
    (kwokTouchedMatched s).card < m := by
  have hsub : kwokTouchedMatched s ⊆ matchedRight (pairToMatching s.pairL) := by
    intro v hv
    rw [mem_matchedRight_pairToMatching hs.mp]
    exact (Finset.mem_filter.mp hv).2.1
  exact (Finset.card_le_card hsub).trans_lt (card_matchedRight_lt_left hs.mp (hs.root_free hnd))

omit [IsOrderedAddMonoid α] in
/-- While searching, `|F| < m`. -/
theorem card_heap_lt {G0 : Fin m × Fin r → Bool} {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : KwokBfsState m r α} (hs : KwokBfsTreeInv G0 w root origL origR s) (hnd : s.done = false) :
    s.heap.card < m := by
  have hsub : s.heap ⊆ kwokTouchedMatched s := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs.heap_mem hnd v).mp hv |>.2.1, Or.inr hv⟩
  exact (Finset.card_le_card hsub).trans_lt (card_kwokTouchedMatched_lt hs hnd)

omit [IsOrderedAddMonoid α] in
/-- Unmatched right vertices are never in `T.R` while searching. -/
theorem stageR_eq_none_of_pairR_none {G0 : Fin m × Fin r → Bool} {w : Fin m × Fin r → α}
    {root : Fin m} {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : KwokBfsState m r α} (hs : KwokBfsTreeInv G0 w root origL origR s) (hnd : s.done = false)
    {v : Fin r} (hv : s.pairR v = none) : s.stageR v = none := by
  cases hst : s.stageR v with
  | none => rfl
  | some j =>
    obtain ⟨l, hl, _⟩ := hs.visR_matched hnd v (by simp [hst])
    rw [hv] at hl; cases hl

omit [IsOrderedAddMonoid α] in
/-- Slack-independent specification for `kwokAdvance` allowing `parentR` to have just been updated
at `v` (`main.tex:958–1030`). -/
theorem kwokAdvance_spec_tree {G0 : Fin m × Fin r → Bool} {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : KwokBfsState m r α} (hs : KwokBfsTreeInv G0 w root origL origR s) (hnd : s.done = false)
    {u : Fin m} {v : Fin r} {par' : Fin r → Option (Fin m)}
    (hu : (s.stageL u).isSome = true) (hv : s.stageR v = none)
    (htight : paddedWeight G0 w (u, v) = effHL s u + effHR s v)
    (hpar_v : par' v = some u) (hpar_ne : ∀ x, x ≠ v → par' x = s.parentR x)
    (hheap_sub : ∀ x, x ∈ s.heap ↔ s.stageR x = none ∧ (s.pairR x).isSome = true ∧ s.slack' x ≠ ⊤)
    (hdrop_v : ∀ x, x ∈ s.heap.erase v ↔
      Function.update s.stageR v (some s.deltas.length) x = none ∧
        (s.pairR x).isSome = true ∧ s.slack' x ≠ ⊤) :
    let s' := kwokAdvance { s with parentR := par' } v
    KwokBfsTreeInv G0 w root origL origR s' ∧
    (s'.done = false →
      (kwokVisitedRight s).card < (kwokVisitedRight s').card ∧
      kwokScannedLeft s' = kwokScannedLeft s ∧
      kwokTouchedMatched s ⊆ kwokTouchedMatched s' ∧
      (kwokTouchedMatched s').card ≤ (kwokTouchedMatched s).card + 1 ∧
      (kwokTouchedRight s').card ≤ (kwokTouchedRight s).card + 1 ∧
      effHL s' = effHL s ∧ effHR s' = effHR s ∧
      s'.slack' = s.slack' ∧ s'.rPrime = s.rPrime ∧ s'.rStar = s.rStar ∧
      s'.deltas = s.deltas ∧ s'.sumDelta = s.sumDelta ∧
      (∀ x, (s.stageL x).isSome = true → (s'.stageL x).isSome = true) ∧
      (∀ x, (s.stageR x).isSome = true → (s'.stageR x).isSome = true) ∧
      (∀ x, x ≠ v → s'.parentR x = s.parentR x) ∧
      (∀ u₀, s.queue.head? = some u₀ → s'.queue.head? = some u₀) ∧
      s'.cost.edgeScans = s.cost.edgeScans ∧
      s'.cost.rPrimeChecks = s.cost.rPrimeChecks ∧
      s'.cost.heapInserts = s.cost.heapInserts ∧
      s'.cost.heapDecKeys = s.cost.heapDecKeys ∧
      s'.cost.heapExtractMins = s.cost.heapExtractMins ∧
      s'.cost.heapDeletes ≤ s.cost.heapDeletes + 1 ∧
      s'.cost.augSteps = s.cost.augSteps ∧
      s'.cost.deferredUpdates = s.cost.deferredUpdates ∧
      s'.cost.touchedReset = s.cost.touchedReset ∧
      s'.cost.stages = s.cost.stages ∧
      s'.cost.maxHeapSize = s.cost.maxHeapSize) ∧
    (s'.done = true →
      s'.cost.edgeScans = s.cost.edgeScans ∧
      s'.cost.rPrimeChecks = s.cost.rPrimeChecks ∧
      s'.cost.heapInserts = s.cost.heapInserts ∧
      s'.cost.heapDecKeys = s.cost.heapDecKeys ∧
      s'.cost.heapExtractMins = s.cost.heapExtractMins ∧
      s'.cost.heapDeletes ≤ s.cost.heapDeletes + 1 ∧
      s'.cost.augSteps ≤ s.cost.augSteps + m ∧
      s'.cost.deferredUpdates ≤ s.cost.deferredUpdates + s.deltas.length + 2 * m ∧
      s'.cost.touchedReset ≤ s.cost.touchedReset + m + (kwokTouchedRight s).card + 1 ∧
      s'.cost.stages = s.cost.stages ∧
      s'.cost.maxHeapSize = s.cost.maxHeapSize) := by
  have _ := hheap_sub
  have hpar_eq : par' = Function.update s.parentR v (some u) := by
    funext x
    by_cases hxv : x = v
    · subst hxv; simp [hpar_v]
    · simp [Function.update_of_ne hxv, hpar_ne x hxv]
  have htree_upd : ∀ l, (s.stageL l).isSome = true →
      ∃ es, TreePath root s.pairL par' l es ∧
        (∀ e ∈ es, paddedWeight G0 w e = effHL s e.1 + effHR s e.2 ∧
          (s.stageL e.1).isSome = true ∧ (s.stageR e.2).isSome = true) := by
    intro l hl
    obtain ⟨es, hp, ht⟩ := hs.visL_tree hnd l hl
    have hv_not : v ∉ es.map Prod.snd := fun hm => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have := (ht e he).2.2
      rw [hv] at this; cases this
    refine ⟨es, ?_, ht⟩
    rw [hpar_eq]
    exact hp.update_parentR hv_not
  obtain ⟨es_u, hpath_u, htight_u⟩ := htree_upd u hu
  have hroot_free := hs.root_free hnd
  have ⟨heqL, heqR⟩ := hs.active_eq hnd
  have hfeas_eff : IsFeasibleLabeling (completeBipartite (Fin m) (Fin r))
      (paddedWeight G0 w) (effHL s) (effHR s) := by simpa [hnd] using hs.feas
  have htight_eff : ∀ l x, s.pairL l = some x → paddedWeight G0 w (l, x) = effHL s l + effHR s x :=
    fun l x hlx => by simpa [hnd] using hs.tight l x hlx
  have hRu_eff : ∀ x, s.pairR x = none → effHR s x = 0 :=
    fun x hx => by simpa [hnd] using hs.hR_unmatched x hx
  have hRn_eff : ∀ x, 0 ≤ effHR s x := fun x => by simpa [hnd] using hs.hR_nonneg x
  have hLn_eff : ∀ l, 0 ≤ effHL s l := fun l => by simpa [hnd] using hs.hL_nonneg l
  unfold kwokAdvance
  dsimp only
  cases hpair_v : s.pairR v with
  | none =>
    dsimp only
    obtain ⟨hmp', hML', hMR', hcard', hedges', hsteps'⟩ :=
      lemma_3_1_1_augment hs.mp hpath_u hroot_free hpar_v hpair_v le_rfl
    have hdef_eq : applyDeferredH { s with parentR := par' } = (effHL s, effHR s) := by
      rw [applyDeferredH_eq_eff]; rfl
    have hvl_le : (kwokVisitedLeft s).card ≤ m := card_kwokVisitedLeft_le s
    have hvr_lt : (kwokVisitedRight s).card < m := card_kwokVisitedRight_lt hs hnd
    have hdel_le : (if v ∈ s.heap then 1 else 0) ≤ 1 := by split_ifs <;> omega
    refine ⟨?_, (fun hf => by cases hf), (fun _ => ⟨rfl, rfl, rfl, rfl, rfl,
      by omega, by omega, by change s.cost.deferredUpdates + (s.deltas.length +
        (kwokVisitedLeft s).card + (kwokVisitedRight s).card) ≤ _; omega,
      by change s.cost.touchedReset + ((kwokVisitedLeft s).card +
        (kwokTouchedRight s).card + 1) ≤ _; omega, rfl, rfl⟩)⟩
    have hhL_eq : (applyDeferredH { s with parentR := par' }).1 = effHL s :=
      congrArg Prod.fst hdef_eq
    have hhR_eq : (applyDeferredH { s with parentR := par' }).2 = effHR s :=
      congrArg Prod.snd hdef_eq
    refine ⟨hmp', ?_, ?_, ?_, ?_, ?_, ?_,
      (fun hf => by cases hf), (fun hf => by cases hf), (fun hf => by cases hf),
      (fun hf => by cases hf), (fun hf => by cases hf), (fun hf => by cases hf),
      (fun hf => by cases hf), (fun hf => by cases hf), (fun hf => by cases hf),
      (fun hf => by cases hf), (fun hf => by cases hf), (fun hf => by cases hf),
      (fun hf => by cases hf), hs.deltas_pos, (fun hf => by cases hf), (fun hf => by cases hf)⟩
    · simp only [↓reduceIte, hhL_eq, hhR_eq]; exact hfeas_eff
    · intro l w' hlw'
      simp only [↓reduceIte, hhL_eq, hhR_eq]
      rcases hedges' l w' hlw' with h1 | h2 | h3
      · exact htight_eff l w' h1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact htight
      · exact (htight_u (l, w') h3).1
    · intro v' hv'
      dsimp only at hv'
      simp only [↓reduceIte, hhR_eq]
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
      exact hRu_eff v' hnone
    · intro x; simp only [↓reduceIte, hhR_eq]; exact hRn_eff x
    · intro l; simp only [↓reduceIte, hhL_eq]; exact hLn_eff l
    · intro _
      rw [← heqL]
      exact ⟨hML', hMR' ▸ Finset.subset_insert v _, hcard'⟩
  | some l' =>
    dsimp only
    have hl'_pairL : s.pairL l' = some v := (hs.mp l' v).mpr hpair_v
    have hl'_ne_root : l' ≠ root := by
      intro heq; subst heq; rw [hroot_free] at hl'_pairL; cases hl'_pairL
    have hl'_stage_none : s.stageL l' = none := by
      cases hst : s.stageL l' with
      | none => rfl
      | some j =>
        rcases hs.visL_matched_or_root hnd l' (by simp [hst]) with rfl | ⟨v', hv'p, hv'vis⟩
        · exact absurd rfl hl'_ne_root
        · have hv'eq : v = v' := Option.some.inj (hl'_pairL.symm.trans hv'p)
          subst hv'eq; rw [hv] at hv'vis; cases hv'vis
    have hl'_not_queue : l' ∉ s.queue := fun hmem => by
      have := hs.queue_stage hnd l' hmem
      rw [hl'_stage_none] at this; cases this
    have hl'_ne_u : l' ≠ u := fun heq => by
      subst heq; rw [hl'_stage_none] at hu; cases hu
    have hl'_not_es : l' ∉ u :: es_u.map Prod.fst := by
      rw [List.mem_cons]
      rintro (rfl | hmem)
      · exact hl'_ne_u rfl
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        have := (htight_u e he).2.1
        rw [hl'_stage_none] at this; cases this
    have hv_not_es : v ∉ es_u.map Prod.snd := fun hmem => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      have := (htight_u e he).2.2
      rw [hv] at this; cases this
    let s' : KwokBfsState m r α :=
      { s with
        parentR := par'
        stageR := Function.update s.stageR v (some s.deltas.length)
        stageL := Function.update s.stageL l' (some s.deltas.length)
        queue := s.queue ++ [l']
        heap := s.heap.erase v
        cost := { s.cost with heapDeletes := s.cost.heapDeletes + if v ∈ s.heap then 1 else 0 } }
    have heffL_eq : effHL s' = effHL s := by
      funext x
      simp only [effHL, s']
      by_cases hxl : x = l'
      · subst hxl; simp [hl'_stage_none, suffixSum_length]
      · simp [Function.update_of_ne hxl]
    have heffR_eq : effHR s' = effHR s := by
      funext x
      simp only [effHR, s']
      by_cases hxv : x = v
      · subst hxv; simp [hv, suffixSum_length]
      · simp [Function.update_of_ne hxv]
    have hvisR_sub : kwokVisitedRight s ⊂ kwokVisitedRight s' := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
      · simp only [kwokVisitedRight, s', Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_cases hxv : x = v
        · subst hxv; simp
        · simpa [Function.update_of_ne hxv] using hx
      · have hv_in : v ∈ kwokVisitedRight s' := by simp [kwokVisitedRight, s']
        rw [← heq] at hv_in
        simp only [kwokVisitedRight, Finset.mem_filter, Finset.mem_univ, true_and, hv] at hv_in
        cases hv_in
    have hscanned_eq : kwokScannedLeft s' = kwokScannedLeft s := by
      ext x
      simp only [kwokScannedLeft, s', Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_append, List.mem_singleton]
      by_cases hxl : x = l'
      · subst hxl; simp [hl'_stage_none]
      · simp [hxl]
    have htm_sub : kwokTouchedMatched s ⊆ kwokTouchedMatched s' := by
      intro x hx
      simp only [kwokTouchedMatched, s', Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase] at hx ⊢
      refine ⟨hx.1, ?_⟩
      by_cases hxv : x = v
      · subst hxv; exact Or.inl (by simp)
      · simp only [Function.update_of_ne hxv]
        rcases hx.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨hxv, h2⟩
    have htm_ins : kwokTouchedMatched s' ⊆ insert v (kwokTouchedMatched s) := by
      intro x hx
      simp only [kwokTouchedMatched, s', Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase] at hx ⊢
      by_cases hxv : x = v
      · exact Or.inl hxv
      · refine Or.inr ⟨hx.1, ?_⟩
        simp only [Function.update_of_ne hxv] at hx
        rcases hx.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2.2
    have htr_ins : kwokTouchedRight s' ⊆ insert v (kwokTouchedRight s) := by
      intro x hx
      simp only [kwokTouchedRight, s', Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert] at hx ⊢
      by_cases hxv : x = v
      · exact Or.inl hxv
      · refine Or.inr ?_
        simpa [Function.update_of_ne hxv] using hx
    have hdel_le : (if v ∈ s.heap then 1 else 0) ≤ 1 := by split_ifs <;> omega
    refine ⟨?_, (fun _ => ⟨Finset.card_lt_card hvisR_sub, hscanned_eq, htm_sub,
      (Finset.card_le_card htm_ins).trans (Finset.card_insert_le _ _),
      (Finset.card_le_card htr_ins).trans (Finset.card_insert_le _ _),
      heffL_eq, heffR_eq, rfl, rfl, rfl, rfl, rfl,
      (fun x hx => by
        by_cases hxl : x = l'
        · subst hxl; simp
        · simpa [Function.update_of_ne hxl] using hx),
      (fun x hx => by
        by_cases hxv : x = v
        · subst hxv; simp
        · simpa [Function.update_of_ne hxv] using hx),
      hpar_ne,
      (fun u₀ hu₀ => by
        cases hq : s.queue with
        | nil => rw [hq] at hu₀; cases hu₀
        | cons a as =>
          simp only [hq, List.cons_append, List.head?_cons] at hu₀ ⊢
          exact hu₀),
      rfl, rfl, rfl, rfl, rfl, by omega, rfl, rfl, rfl, rfl, rfl⟩),
      (fun ht => by rw [hnd] at ht; cases ht)⟩
    refine ⟨hs.mp, ?_, ?_, ?_, ?_, ?_,
      (fun ht => by rw [hnd] at ht; cases ht),
      (fun _ => ⟨heqL, heqR⟩), (fun _ => hroot_free), ?_,
      (fun _ => hs.rPrime_free hnd), (fun _ => hs.rStar_free hnd),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun _ => hs.sumDelta_eq hnd), hs.deltas_pos,
      (fun _ x => hdrop_v x), (fun _ => hs.rStar_min hnd)⟩
    · have hnd' : s'.done = false := hnd
      change IsFeasibleLabeling (completeBipartite (Fin m) (Fin r)) (paddedWeight G0 w)
        (if s'.done then s'.hL else effHL s') (if s'.done then s'.hR else effHR s')
      simp only [hnd', Bool.false_eq_true, ↓reduceIte, heffL_eq, heffR_eq]
      exact hfeas_eff
    · intro l x hlx
      have hnd' : s'.done = false := hnd
      change paddedWeight G0 w (l, x) =
        (if s'.done then s'.hL l else effHL s' l) + (if s'.done then s'.hR x else effHR s' x)
      simp only [hnd', Bool.false_eq_true, ↓reduceIte, heffL_eq, heffR_eq]
      exact htight_eff l x hlx
    · intro x hx
      have hnd' : s'.done = false := hnd
      change (if s'.done then s'.hR x else effHR s' x) = 0
      simp only [hnd', Bool.false_eq_true, ↓reduceIte, heffR_eq]
      exact hRu_eff x hx
    · intro x
      have hnd' : s'.done = false := hnd
      change 0 ≤ (if s'.done then s'.hR x else effHR s' x)
      simp only [hnd', Bool.false_eq_true, ↓reduceIte, heffR_eq]
      exact hRn_eff x
    · intro l
      have hnd' : s'.done = false := hnd
      change 0 ≤ (if s'.done then s'.hL l else effHL s' l)
      simp only [hnd', Bool.false_eq_true, ↓reduceIte, heffL_eq]
      exact hLn_eff l
    · intro _
      simp only [Function.update_of_ne hl'_ne_root.symm]
      exact hs.root_vis hnd
    · intro _ x hx
      by_cases hxv : x = v
      · subst hxv; exact ⟨l', hpair_v, by simp⟩
      · simp only [Function.update_of_ne hxv] at hx
        obtain ⟨l0, hl0p, hl0v⟩ := hs.visR_matched hnd x hx
        refine ⟨l0, hl0p, ?_⟩
        by_cases h0 : l0 = l'
        · subst h0; simp
        · simpa [Function.update_of_ne h0] using hl0v
    · intro _ l0 hl0
      by_cases h0 : l0 = l'
      · subst h0; exact Or.inr ⟨v, hl'_pairL, by simp⟩
      · simp only [Function.update_of_ne h0] at hl0
        rcases hs.visL_matched_or_root hnd l0 hl0 with rfl | ⟨x, hxp, hxv⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨x, hxp, ?_⟩
          by_cases hxeq : x = v
          · subst hxeq; simp
          · simpa [Function.update_of_ne hxeq] using hxv
    · intro _ l0 hl0
      by_cases h0 : l0 = l'
      · rw [h0]
        refine ⟨(u, v) :: es_u,
          TreePath.step hpath_u hpar_v hl'_pairL hl'_ne_root hl'_not_es hv_not_es, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · refine ⟨by rw [heffL_eq, heffR_eq]; exact htight, ?_, by simp⟩
          by_cases hul : u = l'
          · rw [hul]; simp
          · simpa [Function.update_of_ne hul] using hu
        · obtain ⟨h1, h2, h3⟩ := htight_u e he'
          refine ⟨by rw [heffL_eq, heffR_eq]; exact h1, ?_, ?_⟩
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
        refine ⟨by rw [heffL_eq, heffR_eq]; exact h1, ?_, ?_⟩
        · by_cases he1 : e.1 = l'
          · rw [he1]; simp
          · simpa [Function.update_of_ne he1] using h2
        · by_cases he2 : e.2 = v
          · rw [he2]; simp
          · simpa [Function.update_of_ne he2] using h3
    · intro _
      dsimp only
      rw [List.nodup_append]
      exact ⟨hs.queue_nodup hnd, List.nodup_singleton _, fun x hx y hy => by
        rw [List.mem_singleton.mp hy]
        intro hEq; subst hEq; exact hl'_not_queue hx⟩
    · intro _ x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · by_cases hxl : x = l'
        · rw [hxl]; simp
        · simp only [Function.update_of_ne hxl]; exact hs.queue_stage hnd x hx'
      · simp
    · intro _ l0 j hj
      dsimp only at hj ⊢
      by_cases h0 : l0 = l'
      · subst h0; simp only [Function.update_self, Option.some.injEq] at hj; omega
      · simp only [Function.update_of_ne h0] at hj; exact hs.stageL_le hnd l0 j hj
    · intro _ x j hj
      dsimp only at hj ⊢
      by_cases hxv : x = v
      · subst hxv; simp only [Function.update_self, Option.some.injEq] at hj; omega
      · simp only [Function.update_of_ne hxv] at hj; exact hs.stageR_le hnd x j hj

omit [IsOrderedAddMonoid α] in
/-- General specification for `kwokAdvance` preserving the full `KwokBfsInv` (used when `v` has
not been pre-erased from `s.heap`). -/
theorem kwokAdvance_spec_general {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : KwokBfsState m r α} (hs : KwokBfsInv G0 adj w root origL origR s) (hnd : s.done = false)
    {u : Fin m} {v : Fin r} {par' : Fin r → Option (Fin m)}
    (hu : (s.stageL u).isSome = true) (hv : s.stageR v = none)
    (htight : paddedWeight G0 w (u, v) = effHL s u + effHR s v)
    (hpar_v : par' v = some u) (hpar_ne : ∀ x, x ≠ v → par' x = s.parentR x) :
    let s' := kwokAdvance { s with parentR := par' } v
    KwokBfsInv G0 adj w root origL origR s' ∧
    (s'.done = false →
      (kwokVisitedRight s).card < (kwokVisitedRight s').card ∧
      kwokScannedLeft s' = kwokScannedLeft s ∧
      kwokTouchedMatched s ⊆ kwokTouchedMatched s' ∧
      (kwokTouchedMatched s').card ≤ (kwokTouchedMatched s).card + 1 ∧
      (kwokTouchedRight s').card ≤ (kwokTouchedRight s).card + 1 ∧
      effHL s' = effHL s ∧ effHR s' = effHR s ∧
      s'.slack' = s.slack' ∧ s'.rPrime = s.rPrime ∧ s'.rStar = s.rStar ∧
      s'.deltas = s.deltas ∧ s'.sumDelta = s.sumDelta ∧
      (∀ x, (s.stageL x).isSome = true → (s'.stageL x).isSome = true) ∧
      (∀ x, (s.stageR x).isSome = true → (s'.stageR x).isSome = true) ∧
      (∀ x, x ≠ v → s'.parentR x = s.parentR x) ∧
      (∀ u₀, s.queue.head? = some u₀ → s'.queue.head? = some u₀) ∧
      s'.cost.edgeScans = s.cost.edgeScans ∧
      s'.cost.rPrimeChecks = s.cost.rPrimeChecks ∧
      s'.cost.heapInserts = s.cost.heapInserts ∧
      s'.cost.heapDecKeys = s.cost.heapDecKeys ∧
      s'.cost.heapExtractMins = s.cost.heapExtractMins ∧
      s'.cost.heapDeletes ≤ s.cost.heapDeletes + 1 ∧
      s'.cost.augSteps = s.cost.augSteps ∧
      s'.cost.deferredUpdates = s.cost.deferredUpdates ∧
      s'.cost.touchedReset = s.cost.touchedReset ∧
      s'.cost.stages = s.cost.stages ∧
      s'.cost.maxHeapSize = s.cost.maxHeapSize) ∧
    (s'.done = true →
      s'.cost.edgeScans = s.cost.edgeScans ∧
      s'.cost.rPrimeChecks = s.cost.rPrimeChecks ∧
      s'.cost.heapInserts = s.cost.heapInserts ∧
      s'.cost.heapDecKeys = s.cost.heapDecKeys ∧
      s'.cost.heapExtractMins = s.cost.heapExtractMins ∧
      s'.cost.heapDeletes ≤ s.cost.heapDeletes + 1 ∧
      s'.cost.augSteps ≤ s.cost.augSteps + m ∧
      s'.cost.deferredUpdates ≤ s.cost.deferredUpdates + s.deltas.length + 2 * m ∧
      s'.cost.touchedReset ≤ s.cost.touchedReset + m + (kwokTouchedRight s).card + 1 ∧
      s'.cost.stages = s.cost.stages ∧
      s'.cost.maxHeapSize = s.cost.maxHeapSize) := by
  have hdrop : ∀ x, x ∈ s.heap.erase v ↔
      Function.update s.stageR v (some s.deltas.length) x = none ∧
        (s.pairR x).isSome = true ∧ s.slack' x ≠ ⊤ := by
    intro x
    rw [Finset.mem_erase, hs.heap_mem hnd x]
    by_cases hxv : x = v
    · subst hxv; simp
    · simp [hxv]
  obtain ⟨ht', hact', hdone'⟩ :=
    kwokAdvance_spec_tree hs.toKwokBfsTreeInv hnd hu hv htight hpar_v hpar_ne
      (hs.heap_mem hnd) hdrop
  refine ⟨⟨ht', ?_, ?_, ?_⟩, hact', hdone'⟩
  · intro hnd' x hx
    obtain ⟨_, _, _, _, _, _, _, hslack', _, _, _, hsd', _, hvisR', _, _, _⟩ := hact' hnd'
    have hx_old : s.stageR x = none := by
      cases h : s.stageR x with
      | none => rfl
      | some _ => have := hvisR' x (by simp [h]); rw [hx] at this; cases this
    rw [hslack', hsd']
    exact hs.slack'_pos hnd x hx_old
  · intro hnd' x d' hx hsx
    obtain ⟨_, _, _, _, _, heffL', heffR', hslack', _, _, _, hsd', hvisL', hvisR',
      hpar', _, _⟩ := hact' hnd'
    have hxv : x ≠ v := by
      intro heq; subst heq
      unfold kwokAdvance at hx hnd'
      cases hpr : s.pairR x with
      | none => simp [hpr] at hnd'
      | some _ => simp [hpr] at hx
    have hx_old : s.stageR x = none := by
      cases h : s.stageR x with
      | none => rfl
      | some _ => have := hvisR' x (by simp [h]); rw [hx] at this; cases this
    rw [hslack'] at hsx
    obtain ⟨u0, hu0p, hu0v, hu0d⟩ := hs.slack'_attained hnd x d' hx_old hsx
    exact ⟨u0, (hpar' x hxv).trans hu0p, hvisL' u0 hu0v,
      by rw [heffL', heffR', hsd']; exact hu0d⟩
  · intro hnd' x hx hxnot y hy hy_adj
    obtain ⟨_, hscan', _, _, _, heffL', heffR', hslack', hrP', _, _, hsd', _, hvisR', _⟩ :=
      hact' hnd'
    have hx_mem : x ∈ kwokScannedLeft s := by
      rw [← hscan']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxnot⟩
    have ⟨hx_vis, hx_notQ⟩ := (Finset.mem_filter.mp hx_mem).2
    have hy_old : s.stageR y = none := by
      cases h : s.stageR y with
      | none => rfl
      | some _ => have := hvisR' y (by simp [h]); rw [hy] at this; cases this
    rw [hslack', heffL', heffR', hsd']
    exact hs.slack'_le_scanned hnd x hx_vis hx_notQ y hy_old (by rwa [hrP'] at hy_adj)

end KwokBfsCoreProofs

end Papers.arxiv_2502_20889
