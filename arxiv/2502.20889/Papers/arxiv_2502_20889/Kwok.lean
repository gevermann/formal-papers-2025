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

public import Papers.arxiv_2502_20889.KwokPhase
public import Papers.arxiv_2502_20889.Hungarian
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Kwok's Algorithm: Correctness, Unrestricted MWM, and Complexity (`arXiv:2502.20889`)

Formalizes Sections 4.3–4.6 and Section 5.1 of Shawxing Kwok, *A Faster Algorithm for Maximum
Weight Matching on Unrestricted Bipartite Graphs* (`arXiv:2502.20889`,
`main.tex:672–802, 1032–1072`):

* `KwokState`, `kwokGreedyRow`, `kwokInitGreedy`, `kwokLoop`, `kwokCore`, `kwok`,
  `kwokUnrestricted`: executable Section 4.5 `Kwok` algorithm on unrestricted bipartite graphs
  over any linearly ordered additive commutative group `α` (including `ℝ`).
* `kwokCore_spec`: full correctness and exact global operation counts of `kwokCore`.
* `theorem_4_3_2`: **Theorem 4.3.2** (`main.tex:672`) — replacing all virtual edges by the single
  designated unmatched right vertex `r'` yields a maximum weight matching on general incomplete
  bipartite graphs.
* `theorem_4_4_1`: **Theorem 4.4.1** (`main.tex:687`) — deferred suffix-sum `h` updates in
  `Advance` preserve all primal-dual invariants and augment the matching identically.
* `kwok_correct`, `kwok_unrestricted_correct`: full MWM optimality of `kwok` (`|L| ≤ |R|`) and
  `kwokUnrestricted` (arbitrary `|L|, |R|`, arbitrary real weights, incomplete graphs).
* `kwokAmortizedTime`, `section_4_6_time_complexity`: **Section 4.6** (`main.tex:1032–1045`) —
  exact worst-case amortized runtime `O(min(X³ + E, X·E + X² log X))` for `X = min(|L|, |R|)`.
* `section_5_1_precision_bound_group`, `section_5_1_precision_bound_real`,
  `section_5_1_kwokCore_precision_bound`: **Section 5.1** (`main.tex:1071`) — bounded-precision
  stage bound `stages ≤ min(|L|, ⌊N / p⌋)` and `O(|L||E| + |L||R| min(|L|, ⌊N / p⌋))` bound on
  executable `kwokCore` over `ℝ`.
-/

public section

namespace Papers.arxiv_2502_20889

open Finset
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Outer Kwok Algorithm and Unrestricted MWM (`main.tex:724–802`) -/

section KwokOuter

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Find the first unmatched right vertex in `Fin r` (`main.tex:815`). -/
@[expose] def findFirstUnmatched (pairR : Fin r → Option (Fin m)) : Option (Fin r) :=
  (List.finRange r).find? fun v => (pairR v).isNone

/-- Initial left vertex labeling computed from adjacency list `adj l` (`main.tex:737`), equal to
`max ({0} ∪ { w(l, v) : v ∈ adj l })`. -/
@[expose] def initLabelLAdj (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α) (l : Fin m) : α :=
  (adj l).foldl (fun acc v => max acc (w (l, v))) 0

/-- Outer state of Kwok's algorithm (`main.tex:725–802`). -/
structure KwokState (m r : ℕ) (α : Type*) where
  /-- Left vertex potentials `l.h`. -/
  hL : Fin m → α
  /-- Right vertex potentials `r.h`. -/
  hR : Fin r → α
  /-- Left mate array `l.pair`. -/
  pairL : Fin m → Option (Fin r)
  /-- Right mate array `r.pair`. -/
  pairR : Fin r → Option (Fin m)
  /-- Accumulated exact operation counters. -/
  cost : KwokCost := {}

/-- Initial greedy scan for `l` over `adj l` (`main.tex:756–769`). -/
@[expose] def kwokGreedyRow (w : Fin m × Fin r → α) (l : Fin m) :
    List (Fin r) → KwokState m r α → KwokState m r α
  | [], st => st
  | v :: vs, st =>
    if st.pairL l = none ∧ st.pairR v = none ∧ w (l, v) = st.hL l + st.hR v then
      { st with
        pairL := Function.update st.pairL l (some v)
        pairR := Function.update st.pairR v (some l) }
    else
      kwokGreedyRow w l vs st

/-- Optional initial greedy matching pass over `G.Adj[l]` (`main.tex:756–769`). -/
@[expose] def kwokInitGreedy (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α)
    (ls : List (Fin m)) (st : KwokState m r α) : KwokState m r α :=
  ls.foldl (fun acc l => kwokGreedyRow w l (adj l) acc) st

/-- Main augmenting loop of Kwok's algorithm over `ls` (`main.tex:773–799`). -/
@[expose] def kwokLoop (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α) :
    List (Fin m) → KwokState m r α → KwokState m r α
  | [], st => st
  | l :: ls, st =>
    match st.pairL l with
    | some _ => kwokLoop adj w ls st
    | none =>
      match findFirstUnmatched st.pairR with
      | none => st
      | some rPrime =>
        let res := runKwokBfsPhase adj w st.hL st.hR st.pairL st.pairR st.cost l rPrime
        kwokLoop adj w ls
          { hL := res.hL, hR := res.hR, pairL := res.pairL, pairR := res.pairR, cost := res.cost }

/-- Sparse core of Kwok's algorithm parameterized by adjacency list `adj` and `useGreedy`
(`main.tex:733–800`). -/
@[expose] def kwokCore (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α)
    (useGreedy : Bool := true) : KwokState m r α :=
  let st0 : KwokState m r α :=
    { hL := initLabelLAdj adj w, hR := fun _ => 0, pairL := fun _ => none, pairR := fun _ => none,
      cost := {} }
  let st1 := if useGreedy then kwokInitGreedy adj w (List.finRange m) st0 else st0
  kwokLoop adj w (List.finRange m) st1

/-- Executable Section 4.5 **Kwok** algorithm for `|L| ≤ |R|` (`main.tex:725–802`):
removes non-positive edges (`posEdges`), prunes each left vertex to its top `|L|` heaviest edges
(`topKAdjList`, Corollary 4.2.2), runs `kwokCore`, and filters the resulting matching to positive
edges of `G`. -/
@[expose] noncomputable def kwok (G : Fin m × Fin r → Bool) (w : Fin m × Fin r → α) :
    Finset (Fin m × Fin r) :=
  let Gpos := posEdges G w
  let adj := topKAdjList Gpos w m
  let st := kwokCore adj w true
  (pairToMatching st.pairL).filter fun e => pruneTopK Gpos w m e = true

/-- Swapped bipartite graph `(R, L)` for handling `|R| < |L|`. -/
@[expose] def swapGraph (G : Fin m × Fin r → Bool) : Fin r × Fin m → Bool :=
  fun e => G (e.2, e.1)

/-- Swapped weight function on `R × L`. -/
@[expose] def swapWeight (w : Fin m × Fin r → α) : Fin r × Fin m → α :=
  fun e => w (e.2, e.1)

/-- Swapped matching from `Fin r × Fin m` back to `Fin m × Fin r`. -/
@[expose] def swapMatching (M : Finset (Fin r × Fin m)) : Finset (Fin m × Fin r) :=
  M.image Prod.swap

/-- Full **Kwok** algorithm for completely unrestricted bipartite graphs (arbitrary `|L|, |R|`,
arbitrary weights `w : Fin m × Fin r → α`, including `ℝ`, possibly incomplete, possibly with zero
or negative weights): ensures `|L| ≤ |R|` by swapping sides when `r < m`. -/
@[expose] noncomputable def kwokUnrestricted (G : Fin m × Fin r → Bool) (w : Fin m × Fin r → α) :
    Finset (Fin m × Fin r) :=
  if m ≤ r then kwok G w else swapMatching (kwok (swapGraph G) (swapWeight w))

/-- Amortized operation cost of `KwokCost` under a Fibonacci heap (`main.tex:1032–1044`):
`O(1)` per edge scan, `r'` check, `Insert`, `DecreaseKey`, augmenting step, deferred `h` update,
and touched-vertex reset; `O(log(|L| + 2))` per `ExtractMin` and `Delete` (since `|F| < |L|`). -/
@[expose] def kwokAmortizedTime (m : ℕ) (c : KwokCost) : ℕ :=
  c.edgeScans + c.rPrimeChecks + c.heapInserts + c.heapDecKeys +
  (c.heapExtractMins + c.heapDeletes) * Nat.log 2 (m + 2) +
  c.augSteps + c.deferredUpdates + c.touchedReset

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
private theorem foldl_max_zero_ge (f : Fin r → α) (vs : List (Fin r)) (acc : α) :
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

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
private theorem foldl_max_le (f : Fin r → α) (vs : List (Fin r)) (acc N : α)
    (hacc : acc ≤ N) (hf : ∀ v ∈ vs, f v ≤ N) :
    vs.foldl (fun a v => max a (f v)) acc ≤ N := by
  induction vs generalizing acc with
  | nil => exact hacc
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact ih (max acc (f v)) (max_le hacc (hf v List.mem_cons_self))
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))

omit [IsOrderedAddMonoid α] in
private theorem foldl_max_grid {p : α} (f : Fin r → α) (vs : List (Fin r)) (acc : α)
    (hacc : OnPrecisionGrid p acc) (hf : ∀ v ∈ vs, OnPrecisionGrid p (f v)) :
    OnPrecisionGrid p (vs.foldl (fun a v => max a (f v)) acc) := by
  induction vs generalizing acc with
  | nil => exact hacc
  | cons v vs ih =>
    simp only [List.foldl_cons]
    have hmax : OnPrecisionGrid p (max acc (f v)) := by
      rcases max_cases acc (f v) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact hacc
      · rw [h]; exact hf v List.mem_cons_self
    exact ih (max acc (f v)) hmax (fun x hx => hf x (List.mem_cons_of_mem _ hx))

omit [IsOrderedAddMonoid α] in
private theorem initLabelLAdj_nonneg' (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α)
    (l : Fin m) : 0 ≤ initLabelLAdj adj w l :=
  (foldl_max_zero_ge (fun v => w (l, v)) (adj l) 0).1

omit [IsOrderedAddMonoid α] in
private theorem initLabelLAdj_le (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α)
    {N : α} (hN : 0 ≤ N) (hw : ∀ l v, w (l, v) ≤ N) (l : Fin m) :
    initLabelLAdj adj w l ≤ N :=
  foldl_max_le (fun v => w (l, v)) (adj l) 0 N hN (fun v _ => hw l v)

omit [IsOrderedAddMonoid α] in
private theorem initLabelLAdj_grid {p : α} (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α)
    (hw : ∀ l v, OnPrecisionGrid p (w (l, v))) (l : Fin m) :
    OnPrecisionGrid p (initLabelLAdj adj w l) :=
  foldl_max_grid (fun v => w (l, v)) (adj l) 0 (onPrecisionGrid_zero p) (fun v _ => hw l v)

omit [IsOrderedAddMonoid α] in
private theorem le_initLabelLAdj {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (l : Fin m) (v : Fin r) : paddedWeight G0 w (l, v) ≤ initLabelLAdj adj w l := by
  by_cases hpos : posEdges G0 w (l, v) = true
  · rw [paddedWeight_eq_of_posEdges hpos]
    have hG0 : G0 (l, v) = true := (posEdges_eq_true_iff.mp hpos).1
    exact (foldl_max_zero_ge (fun x => w (l, x)) (adj l) 0).2 v ((hadj_iff l v).mpr hG0)
  · rw [paddedWeight_eq_zero_of_not_posEdges (Bool.eq_false_iff.mpr hpos)]
    exact initLabelLAdj_nonneg' adj w l

private theorem findFirstUnmatched_spec {pairR : Fin r → Option (Fin m)} :
    (∀ v, findFirstUnmatched pairR = some v → pairR v = none) ∧
    (findFirstUnmatched pairR = none → ∀ v, pairR v ≠ none) := by
  unfold findFirstUnmatched
  constructor
  · intro v hv
    have h := List.find?_some hv
    exact Option.isNone_iff_eq_none.mp h
  · intro hnone v hv
    have h := List.find?_eq_none.mp hnone v (List.mem_finRange v)
    exact h (Option.isNone_iff_eq_none.mpr hv)

omit [IsOrderedAddMonoid α] in
private theorem kwokGreedyRow_spec {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α}
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    (l : Fin m) (vs : List (Fin r)) (hsub : ∀ v ∈ vs, v ∈ adj l) :
    ∀ (st : KwokState m r α),
      KwokOuterInv G0 w st.hL st.hR st.pairL st.pairR →
      let st' := kwokGreedyRow w l vs st
      KwokOuterInv G0 w st'.hL st'.hR st'.pairL st'.pairR ∧
      st'.hL = st.hL ∧ st'.hR = st.hR ∧ st'.cost = st.cost := by
  induction vs with
  | nil => intro st hinv; exact ⟨hinv, rfl, rfl, rfl⟩
  | cons v vs ih =>
    intro st hinv
    unfold kwokGreedyRow
    split_ifs with hc
    · obtain ⟨hl_none, hv_none, htight_lv⟩ := hc
      have hG0 : G0 (l, v) = true := (hadj_iff l v).mp (hsub v List.mem_cons_self)
      have hwPad : paddedWeight G0 w (l, v) = w (l, v) :=
        paddedWeight_eq_of_posEdges (posEdges_eq_true_iff.mpr ⟨hG0, hw_pos l v hG0⟩)
      have hmp' : MatchingPair (Function.update st.pairL l (some v))
          (Function.update st.pairR v (some l)) := by
        intro x y
        by_cases hxl : x = l
        · subst hxl
          by_cases hyv : y = v
          · subst hyv; simp
          · simp only [Function.update_self, Option.some.injEq, Function.update_of_ne hyv]
            exact ⟨fun h => absurd h.symm hyv,
              fun h => by have := (hinv.mp x y).mpr h; rw [hl_none] at this; cases this⟩
        · by_cases hyv : y = v
          · subst hyv
            simp only [Function.update_of_ne hxl, Function.update_self, Option.some.injEq]
            exact ⟨(fun h => by have := (hinv.mp x y).mp h; rw [hv_none] at this; cases this),
              (fun h => absurd h.symm hxl)⟩
          · simp only [Function.update_of_ne hxl, Function.update_of_ne hyv]; exact hinv.mp x y
      refine ⟨⟨hmp', hinv.feas, ?_, ?_, hinv.hR_nonneg, hinv.hL_nonneg⟩, rfl, rfl, rfl⟩
      · intro x y hxy
        by_cases hxl : x = l
        · subst hxl; simp only [Function.update_self, Option.some.injEq] at hxy
          subst hxy; exact hwPad.trans htight_lv
        · simp only [Function.update_of_ne hxl] at hxy; exact hinv.tight x y hxy
      · intro y hy
        by_cases hyv : y = v
        · subst hyv; simp at hy
        · simp only [Function.update_of_ne hyv] at hy; exact hinv.hR_unmatched y hy
    · exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) st hinv

omit [IsOrderedAddMonoid α] in
private theorem kwokInitGreedy_spec {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α}
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v)) (ls : List (Fin m)) :
    ∀ (st : KwokState m r α),
      KwokOuterInv G0 w st.hL st.hR st.pairL st.pairR →
      let st' := kwokInitGreedy adj w ls st
      KwokOuterInv G0 w st'.hL st'.hR st'.pairL st'.pairR ∧
      st'.hL = st.hL ∧ st'.hR = st.hR ∧ st'.cost = st.cost := by
  induction ls with
  | nil => intro st hinv; exact ⟨hinv, rfl, rfl, rfl⟩
  | cons l ls ih =>
    intro st hinv
    simp only [kwokInitGreedy, List.foldl_cons]
    obtain ⟨hinv1, hhL1, hhR1, hc1⟩ :=
      kwokGreedyRow_spec hadj_iff hw_pos l (adj l) (fun _ h => h) st hinv
    obtain ⟨hinv2, hhL2, hhR2, hc2⟩ := ih _ hinv1
    exact ⟨hinv2, hhL2.trans hhL1, hhR2.trans hhR1, hc2.trans hc1⟩

private theorem kwokLoop_spec {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α}
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hadj_nodup : ∀ l, (adj l).Nodup)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    (hmr : m ≤ r) (ls : List (Fin m)) :
    ∀ (st : KwokState m r α),
      KwokOuterInv G0 w st.hL st.hR st.pairL st.pairR →
      let st' := kwokLoop adj w ls st
      let E_adj := ∑ l : Fin m, (adj l).length
      KwokOuterInv G0 w st'.hL st'.hR st'.pairL st'.pairR ∧
      matchedLeft (pairToMatching st.pairL) ⊆ matchedLeft (pairToMatching st'.pairL) ∧
      matchedRight (pairToMatching st.pairL) ⊆ matchedRight (pairToMatching st'.pairL) ∧
      (∀ l ∈ ls, st'.pairL l ≠ none) ∧
      st'.cost.edgeScans ≤ st.cost.edgeScans + ls.length * E_adj ∧
      st'.cost.rPrimeChecks ≤ st.cost.rPrimeChecks + ls.length * m ∧
      st'.cost.heapInserts ≤ st.cost.heapInserts + ls.length * m ∧
      st'.cost.heapDecKeys ≤ st.cost.heapDecKeys + ls.length * E_adj ∧
      st'.cost.heapExtractMins + st'.cost.heapDeletes ≤
        st.cost.heapExtractMins + st.cost.heapDeletes + ls.length * (m + 1) ∧
      st'.cost.augSteps ≤ st.cost.augSteps + ls.length * m ∧
      st'.cost.deferredUpdates ≤ st.cost.deferredUpdates + ls.length * (3 * m) ∧
      st'.cost.touchedReset ≤ st.cost.touchedReset + ls.length * (2 * m + E_adj + 1) ∧
      st'.cost.stages ≤ st.cost.stages + ls.length * m ∧
      st'.cost.maxHeapSize ≤ max st.cost.maxHeapSize m := by
  induction ls with
  | nil =>
    intro st hinv
    exact ⟨hinv, Subset.rfl, Subset.rfl, fun _ h => by simp at h,
      by simp [kwokLoop], by simp [kwokLoop], by simp [kwokLoop], by simp [kwokLoop],
      by simp [kwokLoop], by simp [kwokLoop], by simp [kwokLoop], by simp [kwokLoop],
      by simp [kwokLoop], le_max_left _ _⟩
  | cons l ls ih =>
    intro st hinv
    unfold kwokLoop
    cases hpl : st.pairL l with
    | some v =>
      obtain ⟨hinv', hML', hMR', hall', he', hrp', hins', hdec', hexdel', haug', hdef', htr',
        hst', hmh'⟩ := ih st hinv
      refine ⟨hinv', hML', hMR', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmh'⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · have hl_mem : x ∈ matchedLeft (pairToMatching st.pairL) := by
            rw [mem_matchedLeft_pairToMatching, hpl]; rfl
          have hl_mem' := hML' hl_mem
          rw [mem_matchedLeft_pairToMatching] at hl_mem'
          exact Option.isSome_iff_ne_none.mp hl_mem'
        · exact hall' x hx'
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    | none =>
      cases hfind : findFirstUnmatched st.pairR with
      | none =>
        exfalso
        obtain ⟨v₀, hv₀⟩ := exists_unmatched_right hinv.mp hmr hpl
        exact findFirstUnmatched_spec.2 hfind v₀ hv₀
      | some rPrime =>
        dsimp only
        have hrP : st.pairR rPrime = none := findFirstUnmatched_spec.1 rPrime hfind
        obtain ⟨hinv1, hML1, hMR1, _, _, _, _, _, _, he1, hrp1, hins1, hdec1, hexdel1, haug1,
          hdef1, htr1, hst1, hmh1⟩ :=
          runKwokBfsPhase_spec hadj_iff hadj_nodup hw_pos hinv st.cost hpl hrP
        set res := runKwokBfsPhase adj w st.hL st.hR st.pairL st.pairR st.cost l rPrime
        set st1 : KwokState m r α :=
          { hL := res.hL, hR := res.hR, pairL := res.pairL, pairR := res.pairR, cost := res.cost }
        obtain ⟨hinv', hML', hMR', hall', he', hrp', hins', hdec', hexdel', haug', hdef', htr',
          hst', hmh'⟩ := ih st1 hinv1
        have hML_sub1 : matchedLeft (pairToMatching st.pairL) ⊆
            matchedLeft (pairToMatching st1.pairL) := by
          change matchedLeft (pairToMatching st.pairL) ⊆ matchedLeft (pairToMatching res.pairL)
          rw [hML1]; exact Finset.subset_insert _ _
        refine ⟨hinv', hML_sub1.trans hML', hMR1.trans hMR', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, hmh'.trans (max_le hmh1 (le_max_right _ _))⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · have hl_mem1 : x ∈ matchedLeft (pairToMatching st1.pairL) := by
              change x ∈ matchedLeft (pairToMatching res.pairL)
              rw [hML1]; exact Finset.mem_insert_self _ _
            have hl_mem' := hML' hl_mem1
            rw [mem_matchedLeft_pairToMatching] at hl_mem'
            exact Option.isSome_iff_ne_none.mp hl_mem'
          · exact hall' x hx'
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          have : st1.cost.edgeScans ≤ st.cost.edgeScans + ∑ l : Fin m, (adj l).length := he1
          omega
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          have : st1.cost.rPrimeChecks ≤ st.cost.rPrimeChecks + m := hrp1
          omega
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          have : st1.cost.heapInserts ≤ st.cost.heapInserts + m := hins1
          omega
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          have : st1.cost.heapDecKeys ≤ st.cost.heapDecKeys + ∑ l : Fin m, (adj l).length := hdec1
          omega
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          have : st1.cost.heapExtractMins + st1.cost.heapDeletes ≤
              st.cost.heapExtractMins + st.cost.heapDeletes + m + 1 := hexdel1
          omega
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          have : st1.cost.augSteps ≤ st.cost.augSteps + m := haug1
          omega
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          have : st1.cost.deferredUpdates ≤ st.cost.deferredUpdates + 3 * m := hdef1
          omega
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          have : st1.cost.touchedReset ≤
              st.cost.touchedReset + 2 * m + (∑ l : Fin m, (adj l).length) + 1 := htr1
          omega
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          have : st1.cost.stages ≤ st.cost.stages + m := hst1
          omega

/-- Full specification of `kwokCore` on any incomplete positive-edge bipartite graph `(G0, adj, w)`
with `m ≤ r`. -/
theorem kwokCore_spec {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} (useGreedy : Bool)
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hadj_nodup : ∀ l, (adj l).Nodup)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    (hmr : m ≤ r) :
    let st := kwokCore adj w useGreedy
    let E_adj := ∑ l : Fin m, (adj l).length
    KwokOuterInv G0 w st.hL st.hR st.pairL st.pairR ∧
    IsLeftPerfectMatching (completeBipartite (Fin m) (Fin r)) (pairToMatching st.pairL) ∧
    st.cost.edgeScans ≤ m * E_adj ∧
    st.cost.rPrimeChecks ≤ m * m ∧
    st.cost.heapInserts ≤ m * m ∧
    st.cost.heapDecKeys ≤ m * E_adj ∧
    st.cost.heapExtractMins + st.cost.heapDeletes ≤ m * (m + 1) ∧
    st.cost.augSteps ≤ m * m ∧
    st.cost.deferredUpdates ≤ m * (3 * m) ∧
    st.cost.touchedReset ≤ m * (2 * m + E_adj + 1) ∧
    st.cost.stages ≤ m * m ∧
    st.cost.maxHeapSize ≤ m := by
  unfold kwokCore
  dsimp only
  set st0 : KwokState m r α :=
    { hL := initLabelLAdj adj w, hR := fun _ => 0, pairL := fun _ => none, pairR := fun _ => none,
      cost := {} }
  have hinv0 : KwokOuterInv G0 w st0.hL st0.hR st0.pairL st0.pairR :=
    ⟨(fun _ _ => by simp), (fun l v _ => by rw [add_zero]; exact le_initLabelLAdj hadj_iff l v),
     (fun _ _ h => by cases h), (fun _ _ => rfl), (fun _ => le_rfl),
     (fun l => initLabelLAdj_nonneg' adj w l)⟩
  set st1 := if useGreedy then kwokInitGreedy adj w (List.finRange m) st0 else st0
  have hst1 : KwokOuterInv G0 w st1.hL st1.hR st1.pairL st1.pairR ∧ st1.cost = {} := by
    cases useGreedy with
    | false => exact ⟨hinv0, rfl⟩
    | true =>
      obtain ⟨h1, _, _, h4⟩ := kwokInitGreedy_spec hadj_iff hw_pos (List.finRange m) st0 hinv0
      exact ⟨h1, h4⟩
  obtain ⟨hinv', _, _, hall', he', hrp', hins', hdec', hexdel', haug', hdef', htr', hst', hmh'⟩ :=
    kwokLoop_spec hadj_iff hadj_nodup hw_pos hmr (List.finRange m) st1 hst1.1
  have hlp : IsLeftPerfectMatching (completeBipartite (Fin m) (Fin r))
      (pairToMatching (kwokLoop adj w (List.finRange m) st1).pairL) := by
    refine ⟨isMatching_pairToMatching hinv'.mp, ?_⟩
    ext l
    simp only [Finset.mem_univ, iff_true, mem_matchedLeft_pairToMatching]
    exact Option.isSome_iff_ne_none.mpr (hall' l (List.mem_finRange l))
  rw [List.length_finRange] at he' hrp' hins' hdec' hexdel' haug' hdef' htr' hst'
  rw [hst1.2] at he' hrp' hins' hdec' hexdel' haug' hdef' htr' hst' hmh'
  exact ⟨hinv', hlp, by simpa using he', by simpa using hrp', by simpa using hins',
    by simpa using hdec', by simpa using hexdel', by simpa using haug', by simpa using hdef',
    by simpa using htr', by simpa using hst', by simpa using hmh'⟩

/-- **Theorem 4.3.2** (`main.tex:672`):
on any general incomplete bipartite graph `(G0, w)` with `|L| ≤ |R|` and positive edge weights
represented by adjacency lists `adj`, replacing all virtual edges by the single designated
unmatched right vertex `r'` yields a maximum weight matching of `(G0, w)`. -/
theorem theorem_4_3_2 {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} (useGreedy : Bool)
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hadj_nodup : ∀ l, (adj l).Nodup)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    (hmr : m ≤ r) :
    IsMaxWeightMatching G0 w
      ((pairToMatching (kwokCore adj w useGreedy).pairL).filter fun e => G0 e = true) := by
  obtain ⟨hinv, hlp, _⟩ := kwokCore_spec useGreedy hadj_iff hadj_nodup hw_pos hmr
  have hopt_pad : IsMaxWeightMatching (completeBipartite (Fin m) (Fin r)) (paddedWeight G0 w)
      (pairToMatching (kwokCore adj w useGreedy).pairL) := by
    apply isMaxWeightMatching_of_tight_nonneg hlp hinv.feas
      (fun e he => hinv.tight e.1 e.2 (mem_pairToMatching.mp he))
      hinv.hL_nonneg hinv.hR_nonneg
    intro v hv
    apply hinv.hR_unmatched v
    by_contra hne
    exact hv ((mem_matchedRight_pairToMatching hinv.mp).mpr (Option.isSome_iff_ne_none.mpr hne))
  have hfilt := isMaxWeightMatching_filter_posEdges_of_padded hopt_pad
  have hpos_eq : (fun e => posEdges G0 w e = true) = (fun e => G0 e = true) := by
    funext ⟨l, v⟩
    exact propext ⟨fun h => (posEdges_eq_true_iff.mp h).1,
      fun h => posEdges_eq_true_iff.mpr ⟨h, hw_pos l v h⟩⟩
  simpa only [hpos_eq] using hfilt

/-- **Theorem 4.4.1** (`main.tex:687`):
in every BFS phase, consecutive vertex-labeling adjustments can be deferred and applied at once in
`Advance` via suffix sums (`applyDeferredH_eq_eff`), preserving `KwokOuterInv` and augmenting the
matching identically to immediate adjustments. -/
theorem theorem_4_4_1 {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} {hL : Fin m → α} {hR : Fin r → α}
    {pairL : Fin m → Option (Fin r)} {pairR : Fin r → Option (Fin m)}
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hadj_nodup : ∀ l, (adj l).Nodup)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    (hinv : KwokOuterInv G0 w hL hR pairL pairR)
    (cost : KwokCost) {root : Fin m} {rPrime : Fin r}
    (hroot : pairL root = none) (hrP : pairR rPrime = none) :
    let res := runKwokBfsPhase adj w hL hR pairL pairR cost root rPrime
    KwokOuterInv G0 w res.hL res.hR res.pairL res.pairR ∧
    matchedLeft (pairToMatching res.pairL) = insert root (matchedLeft (pairToMatching pairL)) ∧
    matchedRight (pairToMatching pairL) ⊆ matchedRight (pairToMatching res.pairL) ∧
    (pairToMatching res.pairL).card = (pairToMatching pairL).card + 1 ∧
    res.deltas.length ≤ m := by
  obtain ⟨h1, h2, h3, h4, _, _, h5, _⟩ :=
    runKwokBfsPhase_spec hadj_iff hadj_nodup hw_pos hinv cost hroot hrP
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Correctness of Kwok's algorithm (`|L| ≤ |R|`)** (`main.tex:725–802`):
for any bipartite graph `(G, w)` with `m ≤ r` and arbitrary weights `w : Fin m × Fin r → α`
(including `ℝ`), `kwok G w` returns a maximum weight matching of `(G, w)`. -/
theorem kwok_correct (G : Fin m × Fin r → Bool) (w : Fin m × Fin r → α) (hmr : m ≤ r) :
    IsMaxWeightMatching G w (kwok G w) := by
  let Gpos := posEdges G w
  let Gpruned := pruneTopK Gpos w m
  let adj := topKAdjList Gpos w m
  have hadj_iff : ∀ l v, v ∈ adj l ↔ Gpruned (l, v) = true := fun l v =>
    (pruneTopK_eq_true_iff Gpos w m l v).symm
  have hadj_nodup : ∀ l, (adj l).Nodup := fun l => nodup_topKAdjList Gpos w m l
  have hw_pos : ∀ l v, Gpruned (l, v) = true → 0 < w (l, v) := fun l v h =>
    (posEdges_eq_true_iff.mp ((isTopKPruned_pruneTopK Gpos w m).sub (l, v) h)).2
  have hpruned : IsMaxWeightMatching Gpruned w (kwok G w) :=
    theorem_4_3_2 true hadj_iff hadj_nodup hw_pos hmr
  have hpos : IsMaxWeightMatching Gpos w (kwok G w) :=
    isMaxWeightMatching_of_pruned
      (by simpa [Fintype.card_fin] using isTopKPruned_pruneTopK Gpos w m) hpruned
  exact isMaxWeightMatching_of_posEdges hpos

private theorem isMatching_swapMatching {G : Fin m × Fin r → Bool} {M : Finset (Fin r × Fin m)}
    (hM : IsMatching (swapGraph G) M) : IsMatching G (swapMatching M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨v, u⟩, hvu, rfl⟩ := Finset.mem_image.mp he
    exact hM.1 (v, u) hvu
  · intro u v1 v2 h1 h2
    obtain ⟨⟨a1, b1⟩, h1', heq1⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨a2, b2⟩, h2', heq2⟩ := Finset.mem_image.mp h2
    dsimp only [Prod.swap] at heq1 heq2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
    obtain ⟨hb, rfl⟩ := Prod.mk.inj heq2
    exact hM.2.2 a1 a2 b1 h1' (hb ▸ h2')
  · intro u1 u2 v h1 h2
    obtain ⟨⟨a1, b1⟩, h1', heq1⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨a2, b2⟩, h2', heq2⟩ := Finset.mem_image.mp h2
    dsimp only [Prod.swap] at heq1 heq2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
    obtain ⟨rfl, ha⟩ := Prod.mk.inj heq2
    exact hM.2.1 a1 b1 b2 h1' (ha ▸ h2')

omit [LinearOrder α] [IsOrderedAddMonoid α] in
private theorem matchingWeight_swapMatching (w : Fin m × Fin r → α) (M : Finset (Fin r × Fin m)) :
    matchingWeight w (swapMatching M) = matchingWeight (swapWeight w) M :=
  matchingWeight_image_swap w M

omit [IsOrderedAddMonoid α] in
private theorem isMaxWeightMatching_swapMatching {G : Fin m × Fin r → Bool}
    {w : Fin m × Fin r → α} {M : Finset (Fin r × Fin m)}
    (hM : IsMaxWeightMatching (swapGraph G) (swapWeight w) M) :
    IsMaxWeightMatching G w (swapMatching M) := by
  refine ⟨isMatching_swapMatching hM.1, fun M' hM' => ?_⟩
  have hM'swap : IsMatching (swapGraph G) (M'.image Prod.swap) := by
    have h := isMatching_swapMatching (G := swapGraph G) (M := M')
    exact h hM'
  have hwt : matchingWeight (swapWeight w) (M'.image Prod.swap) = matchingWeight w M' :=
    matchingWeight_image_swap (swapWeight w) M'
  rw [matchingWeight_swapMatching, ← hwt]
  exact hM.2 (M'.image Prod.swap) hM'swap

/-- **Full correctness of Kwok's algorithm on unrestricted bipartite graphs**
(`main.tex:1–25, 725`): for ALL `m, r : ℕ`, ANY bipartite graph `G : Fin m × Fin r → Bool`, and
ANY weights `w : Fin m × Fin r → α` (including arbitrary real-valued weights `ℝ`),
`kwokUnrestricted G w` returns a maximum weight matching of `(G, w)`. -/
theorem kwok_unrestricted_correct (G : Fin m × Fin r → Bool) (w : Fin m × Fin r → α) :
    IsMaxWeightMatching G w (kwokUnrestricted G w) := by
  unfold kwokUnrestricted
  split_ifs with hmr
  · exact kwok_correct G w hmr
  · exact isMaxWeightMatching_swapMatching (kwok_correct (swapGraph G) (swapWeight w) (by omega))

/-! ### Section 4.6: Worst-Case Amortized Time Complexity (`main.tex:1032–1045`) -/

private theorem nat_log2_add_two_ge_one (x : ℕ) (hx : 1 ≤ x) : 1 ≤ Nat.log 2 (x + 2) :=
  Nat.le_log_of_pow_le (by omega) (by omega)

private theorem nat_log2_add_two_le_two_mul (x : ℕ) (hx : 1 ≤ x) :
    Nat.log 2 (x + 2) ≤ 2 * x := by
  have hlt : x + 2 < 2 ^ (2 * x + 1) := by
    have hpow : ∀ n : ℕ, n + 1 < 2 ^ (n + 1) := by
      intro n
      induction n with
      | zero => omega
      | succ k ih =>
        rw [pow_succ]
        omega
    have h2 : x + 2 ≤ 2 * x + 1 := by omega
    exact lt_of_le_of_lt h2 (hpow (2 * x))
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)

omit [IsOrderedAddMonoid α] in
private theorem sum_topKAdjList_length_le (G : Fin m × Fin r → Bool) (w : Fin m × Fin r → α) :
    ∑ l : Fin m, (topKAdjList (posEdges G w) w m l).length ≤
      min (m ^ 2) (edgeFinset G).card := by
  have h1 : ∑ l : Fin m, (topKAdjList (posEdges G w) w m l).length ≤ m ^ 2 := by
    calc ∑ l : Fin m, (topKAdjList (posEdges G w) w m l).length
        ≤ ∑ _l : Fin m, m := Finset.sum_le_sum fun l _ => length_topKAdjList_le _ _ _ _
      _ = m * m := by simp
      _ = m ^ 2 := (pow_two m).symm
  have h2 : ∑ l : Fin m, (topKAdjList (posEdges G w) w m l).length ≤ (edgeFinset G).card := by
    have heq : ∑ l : Fin m, (topKAdjList (posEdges G w) w m l).length =
        (edgeFinset (pruneTopK (posEdges G w) w m)).card := by
      have hcard_l : ∀ l : Fin m, (topKAdjList (posEdges G w) w m l).length =
          ((edgeFinset (pruneTopK (posEdges G w) w m)).filter fun e => e.1 = l).card := by
        intro l
        rw [← List.toFinset_card_of_nodup (nodup_topKAdjList (posEdges G w) w m l)]
        refine Finset.card_bij (fun v _ => (l, v))
          (fun v hv => by
            simp only [Finset.mem_filter, mem_edgeFinset, and_true]
            exact (pruneTopK_eq_true_iff _ _ _ l v).mpr (List.mem_toFinset.mp hv))
          (fun _ _ _ _ h => (Prod.mk.inj h).2)
          (fun ⟨a, b⟩ h => by
            simp only [Finset.mem_filter, mem_edgeFinset] at h
            obtain ⟨hpr, rfl⟩ := h
            exact ⟨b, List.mem_toFinset.mpr ((pruneTopK_eq_true_iff _ _ _ a b).mp hpr), rfl⟩)
      simp_rw [hcard_l]
      rw [← Finset.card_biUnion (fun a _ b _ hab =>
        Finset.disjoint_left.mpr fun e ha hb =>
          hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))]
      congr 1
      ext ⟨l, v⟩
      simp
    rw [heq]
    exact Finset.card_le_card fun e he => mem_edgeFinset.mpr
      (posEdges_eq_true_iff.mp (pruneTopK_subset _ _ _ e (mem_edgeFinset.mp he))).1
  exact le_min h1 h2

/-- **Section 4.6 worst-case amortized time complexity** (`main.tex:1032–1045`):
for any bipartite graph `(G, w)` with `|L| = m ≤ r = |R|` and `E = |E(G)|`, the total amortized
time of preprocessing (`O(E)`) plus `kwokCore` on the pruned adjacency list is at most
`26 * min (m³ + E) (m * E + m² * ⌊log₂(m + 2)⌋)` — proving exact
`O(min(|L|³ + |E|, |L||E| + |L|² log |L|))` worst-case time complexity. -/
theorem section_4_6_time_complexity (G : Fin m × Fin r → Bool) (w : Fin m × Fin r → α)
    (hmr : m ≤ r) :
    let Gpos := posEdges G w
    let adj := topKAdjList Gpos w m
    let st := kwokCore adj w true
    let E := (edgeFinset G).card
    E + kwokAmortizedTime m st.cost ≤
      26 * min (m ^ 3 + E) (m * E + m ^ 2 * Nat.log 2 (m + 2)) := by
  dsimp only
  set Gpos := posEdges G w
  set adj := topKAdjList Gpos w m
  set st := kwokCore adj w true
  set E := (edgeFinset G).card
  set E_adj := ∑ l : Fin m, (adj l).length
  have hadj_iff : ∀ l v, v ∈ adj l ↔ pruneTopK Gpos w m (l, v) = true := fun l v =>
    (pruneTopK_eq_true_iff Gpos w m l v).symm
  have hadj_nodup : ∀ l, (adj l).Nodup := fun l => nodup_topKAdjList Gpos w m l
  have hw_pos : ∀ l v, pruneTopK Gpos w m (l, v) = true → 0 < w (l, v) := fun l v h =>
    (posEdges_eq_true_iff.mp (pruneTopK_subset Gpos w m (l, v) h)).2
  obtain ⟨_, _, he, hrp, hins, hdec, hexdel, haug, hdef, htr, _, _⟩ :=
    kwokCore_spec true hadj_iff hadj_nodup hw_pos hmr
  change st.cost.edgeScans ≤ m * E_adj at he
  change st.cost.rPrimeChecks ≤ m * m at hrp
  change st.cost.heapInserts ≤ m * m at hins
  change st.cost.heapDecKeys ≤ m * E_adj at hdec
  change st.cost.heapExtractMins + st.cost.heapDeletes ≤ m * (m + 1) at hexdel
  change st.cost.augSteps ≤ m * m at haug
  change st.cost.deferredUpdates ≤ m * (3 * m) at hdef
  change st.cost.touchedReset ≤ m * (2 * m + E_adj + 1) at htr
  have hE_adj : E_adj ≤ min (m ^ 2) E := sum_topKAdjList_length_le G w
  have hE_m2 : E_adj ≤ m ^ 2 := hE_adj.trans (min_le_left _ _)
  have hE_E : E_adj ≤ E := hE_adj.trans (min_le_right _ _)
  by_cases hm0 : m = 0
  · subst hm0
    have hE0 : E = 0 := by
      have : edgeFinset G = ∅ := by ext ⟨l, _⟩; exact Fin.elim0 l
      simp [E, this]
    unfold kwokAmortizedTime
    simp only [hE0, zero_mul, Nat.le_zero] at he hrp hins hdec hexdel haug hdef htr ⊢
    rw [hexdel, zero_mul]
    omega
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hlog_ge : 1 ≤ Nat.log 2 (m + 2) := nat_log2_add_two_ge_one m hm1
    have hlog_le : Nat.log 2 (m + 2) ≤ 2 * m := nat_log2_add_two_le_two_mul m hm1
    have hexdel_mul : (st.cost.heapExtractMins + st.cost.heapDeletes) * Nat.log 2 (m + 2) ≤
        m * (m + 1) * Nat.log 2 (m + 2) := Nat.mul_le_mul_right _ hexdel
    have hm_le_m2 : m ≤ m ^ 2 := by
      calc m = m * 1 := (Nat.mul_one m).symm
        _ ≤ m * m := Nat.mul_le_mul_left m hm1
        _ = m ^ 2 := (pow_two m).symm
    have htotal : E + kwokAmortizedTime m st.cost ≤
        E + 3 * (m * E_adj) + 9 * m ^ 2 + 2 * m ^ 2 * Nat.log 2 (m + 2) := by
      unfold kwokAmortizedTime
      have h1 : m * (m + 1) * Nat.log 2 (m + 2) ≤ 2 * m ^ 2 * Nat.log 2 (m + 2) := by
        have h1' : m * (m + 1) ≤ 2 * m ^ 2 := by
          calc m * (m + 1) = m ^ 2 + m := by ring
            _ ≤ m ^ 2 + m ^ 2 := Nat.add_le_add_left hm_le_m2 _
            _ = 2 * m ^ 2 := by ring
        exact Nat.mul_le_mul_right _ h1'
      have h2 : m * (2 * m + E_adj + 1) ≤ 3 * m ^ 2 + m * E_adj := by
        calc m * (2 * m + E_adj + 1) = 2 * m ^ 2 + m * E_adj + m := by ring
          _ ≤ 2 * m ^ 2 + m * E_adj + m ^ 2 := by omega
          _ = 3 * m ^ 2 + m * E_adj := by ring
      have h3 : m * m = m ^ 2 := (pow_two m).symm
      have h4 : m * (3 * m) = 3 * m ^ 2 := by ring
      omega
    rcases min_cases (m ^ 3 + E) (m * E + m ^ 2 * Nat.log 2 (m + 2)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]
      have hA : 3 * (m * E_adj) ≤ 3 * m ^ 3 := by
        calc 3 * (m * E_adj) ≤ 3 * (m * m ^ 2) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left m hE_m2)
          _ = 3 * m ^ 3 := by ring
      have hB : 9 * m ^ 2 ≤ 9 * m ^ 3 := by
        calc 9 * m ^ 2 = 9 * m ^ 2 * 1 := by ring
          _ ≤ 9 * m ^ 2 * m := Nat.mul_le_mul_left _ hm1
          _ = 9 * m ^ 3 := by ring
      have hC : 2 * m ^ 2 * Nat.log 2 (m + 2) ≤ 4 * m ^ 3 := by
        calc 2 * m ^ 2 * Nat.log 2 (m + 2) ≤ 2 * m ^ 2 * (2 * m) :=
              Nat.mul_le_mul_left _ hlog_le
          _ = 4 * m ^ 3 := by ring
      omega
    · rw [hmin]
      have hA : 3 * (m * E_adj) ≤ 3 * (m * E) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left m hE_E)
      have hB : E ≤ m * E := Nat.le_mul_of_pos_left E hm1
      have hC : 9 * m ^ 2 ≤ 9 * m ^ 2 * Nat.log 2 (m + 2) := by
        calc 9 * m ^ 2 = 9 * m ^ 2 * 1 := by ring
          _ ≤ 9 * m ^ 2 * Nat.log 2 (m + 2) := Nat.mul_le_mul_left _ hlog_ge
      have hmul_comm : 9 * m ^ 2 * Nat.log 2 (m + 2) + 2 * m ^ 2 * Nat.log 2 (m + 2) =
          11 * (m ^ 2 * Nat.log 2 (m + 2)) := by ring
      omega

/-! ### Section 5.1: Bounded-Precision Stage and Complexity Bound (`main.tex:1071`) -/

private theorem nsmul_nonneg_of_nonneg {p : α} (hp : 0 ≤ p) (n : ℕ) : 0 ≤ n • p := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul]; exact add_nonneg ih hp

private theorem le_of_pos_onPrecisionGrid {p x : α} (hp : 0 < p) (hx : 0 < x)
    (hg : OnPrecisionGrid p x) : p ≤ x := by
  obtain ⟨k, rfl⟩ := hg
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp at hx
    | succ d =>
      change p ≤ ((d + 1 : ℕ) : ℤ) • p
      rw [natCast_zsmul, succ_nsmul]
      exact le_add_of_nonneg_left (nsmul_nonneg_of_nonneg hp.le d)
  | negSucc n =>
    exfalso
    have hnn : 0 ≤ (n + 1) • p := nsmul_nonneg_of_nonneg hp.le (n + 1)
    have hneg : Int.negSucc n • p ≤ 0 := by
      rw [negSucc_zsmul]
      exact neg_nonpos.mpr hnn
    exact not_lt_of_ge hneg hx

/-- **Section 5.1 bounded-precision stage bound** (`main.tex:1071`):
for any list of dual increments `Δ` whose entries are positive multiples of a precision step
`p > 0` (`∀ d ∈ Δ, 0 < d ∧ OnPrecisionGrid p d`) and whose sum is bounded by the maximum weight
`N` (`Δ.sum ≤ N`), the number of stages satisfies `|Δ| • p ≤ N`. -/
theorem section_5_1_precision_bound_group {p N : α} (hp : 0 < p) {deltas : List α}
    (hpos : ∀ d ∈ deltas, 0 < d) (hgrid : ∀ d ∈ deltas, OnPrecisionGrid p d)
    (hsum : deltas.sum ≤ N) :
    deltas.length • p ≤ N := by
  have hstep : ∀ xs : List α, (∀ d ∈ xs, p ≤ d) → xs.length • p ≤ xs.sum := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons d ds ih =>
      intro h
      simp only [List.length_cons, succ_nsmul, List.sum_cons, add_comm]
      exact add_le_add (h d List.mem_cons_self)
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  exact (hstep deltas fun d hd => le_of_pos_onPrecisionGrid hp (hpos d hd) (hgrid d hd)).trans hsum

/-- **Section 5.1 real-valued precision & runtime bound** (`main.tex:1071`):
over `ℝ` with precision `p > 0` and maximum weight `N ≥ 0`, if every stage increment `δ ∈ Δ` is a
positive multiple of `p` with `Δ.sum ≤ N` and `|Δ| ≤ m`, then `|Δ| ≤ min m ⌊N / p⌋₊`, and across
`m` BFS phases the Section 4.3-only cost `m * (E + r * |Δ|)` is bounded by
`m * E + m * r * min m ⌊N / p⌋₊`. -/
theorem section_5_1_precision_bound_real {p N : ℝ} (hp : 0 < p) {deltas : List ℝ}
    (hpos : ∀ d ∈ deltas, 0 < d) (hgrid : ∀ d ∈ deltas, OnPrecisionGrid p d)
    (hsum : deltas.sum ≤ N) (hlen : deltas.length ≤ m) (E : ℕ) :
    deltas.length ≤ min m (Nat.floor (N / p)) ∧
    m * (E + r * deltas.length) ≤ m * E + m * r * min m (Nat.floor (N / p)) := by
  have h1 : (deltas.length : ℝ) * p ≤ N := by
    simpa [nsmul_eq_mul] using section_5_1_precision_bound_group hp hpos hgrid hsum
  have h2 : (deltas.length : ℝ) ≤ N / p := (le_div_iff₀ hp).mpr h1
  have hfl : deltas.length ≤ Nat.floor (N / p) := Nat.le_floor h2
  have hmin : deltas.length ≤ min m (Nat.floor (N / p)) := le_min hlen hfl
  refine ⟨hmin, ?_⟩
  calc m * (E + r * deltas.length)
      = m * E + m * r * deltas.length := by ring
    _ ≤ m * E + m * r * min m (Nat.floor (N / p)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hmin) _

private theorem kwokLoop_precision_stages {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → ℝ} {p N : ℝ} (hp : 0 < p)
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hadj_nodup : ∀ l, (adj l).Nodup)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    (hw_grid : ∀ l v, OnPrecisionGrid p (w (l, v)))
    (hmr : m ≤ r) (ls : List (Fin m)) :
    ∀ (st : KwokState m r ℝ),
      KwokOuterInv G0 w st.hL st.hR st.pairL st.pairR →
      (∀ l, OnPrecisionGrid p (st.hL l)) →
      (∀ v, OnPrecisionGrid p (st.hR v)) →
      (∀ l, st.hL l ≤ N) →
      (kwokLoop adj w ls st).cost.stages ≤
        st.cost.stages + ls.length * min m (Nat.floor (N / p)) := by
  induction ls with
  | nil => intro st _ _ _ _; simp [kwokLoop]
  | cons l ls ih =>
    intro st hinv hgL hgR hleN
    unfold kwokLoop
    cases hpl : st.pairL l with
    | some _ =>
      have := ih st hinv hgL hgR hleN
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    | none =>
      cases hfind : findFirstUnmatched st.pairR with
      | none =>
        exfalso
        obtain ⟨v₀, hv₀⟩ := exists_unmatched_right hinv.mp hmr hpl
        exact findFirstUnmatched_spec.2 hfind v₀ hv₀
      | some rPrime =>
        dsimp only
        have hrP : st.pairR rPrime = none := findFirstUnmatched_spec.1 rPrime hfind
        obtain ⟨hinv1, _, _, _, hhL_le, hsum_le, hdl_le, hd_pos, hstg_eq, _⟩ :=
          runKwokBfsPhase_spec hadj_iff hadj_nodup hw_pos hinv st.cost hpl hrP
        obtain ⟨hgL1, hgR1, hgD1⟩ :=
          runKwokBfsPhase_onPrecisionGrid adj hw_grid hgL hgR st.pairL st.pairR st.cost l rPrime
        set res := runKwokBfsPhase adj w st.hL st.hR st.pairL st.pairR st.cost l rPrime
        have hlen_min : res.deltas.length ≤ min m (Nat.floor (N / p)) :=
          (section_5_1_precision_bound_real (m := m) (r := r) hp hd_pos hgD1
            (hsum_le.trans (hleN l)) hdl_le 0).1
        have hih := ih
          { hL := res.hL, hR := res.hR, pairL := res.pairL, pairR := res.pairR, cost := res.cost }
          hinv1 hgL1 hgR1 (fun x => (hhL_le x).trans (hleN x))
        dsimp only at hih
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-- **Section 5.1 executable bounded-precision bound on `kwokCore`** (`main.tex:1071`):
over `ℝ`, when all weights lie on the precision grid `ℤ · p` (`p > 0`) and are bounded above by
`N ≥ 0`, every BFS phase of `kwokCore` performs at most `min(|L|, ⌊N / p⌋₊)` dual-adjustment
stages, giving total stages `st.cost.stages ≤ |L| · min(|L|, ⌊N / p⌋₊)` and Section 4.3-only
runtime `|L|·E + |R|·st.cost.stages ≤ |L|·E + |L|·|R|·min(|L|, ⌊N / p⌋₊)`. -/
theorem section_5_1_kwokCore_precision_bound {G0 : Fin m × Fin r → Bool}
    {adj : Fin m → List (Fin r)} {w : Fin m × Fin r → ℝ} {p N : ℝ}
    (useGreedy : Bool) (hp : 0 < p) (hN : 0 ≤ N)
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hadj_nodup : ∀ l, (adj l).Nodup)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    (hw_grid : ∀ l v, OnPrecisionGrid p (w (l, v)))
    (hw_le : ∀ l v, w (l, v) ≤ N)
    (hmr : m ≤ r) (E : ℕ) :
    let st := kwokCore adj w useGreedy
    st.cost.stages ≤ m * min m (Nat.floor (N / p)) ∧
    m * E + r * st.cost.stages ≤ m * E + m * r * min m (Nat.floor (N / p)) := by
  unfold kwokCore
  dsimp only
  set st0 : KwokState m r ℝ :=
    { hL := initLabelLAdj adj w, hR := fun _ => 0, pairL := fun _ => none, pairR := fun _ => none,
      cost := {} }
  have hinv0 : KwokOuterInv G0 w st0.hL st0.hR st0.pairL st0.pairR :=
    ⟨(fun _ _ => by simp), (fun l v _ => by rw [add_zero]; exact le_initLabelLAdj hadj_iff l v),
     (fun _ _ h => by cases h), (fun _ _ => rfl), (fun _ => le_rfl),
     (fun l => initLabelLAdj_nonneg' adj w l)⟩
  have hgL0 : ∀ l, OnPrecisionGrid p (st0.hL l) := initLabelLAdj_grid adj w hw_grid
  have hgR0 : ∀ v, OnPrecisionGrid p (st0.hR v) := fun _ => onPrecisionGrid_zero p
  have hle0 : ∀ l, st0.hL l ≤ N := initLabelLAdj_le adj w hN hw_le
  set st1 := if useGreedy then kwokInitGreedy adj w (List.finRange m) st0 else st0
  have hst1 : KwokOuterInv G0 w st1.hL st1.hR st1.pairL st1.pairR ∧
      st1.hL = st0.hL ∧ st1.hR = st0.hR ∧ st1.cost = {} := by
    cases useGreedy with
    | false => exact ⟨hinv0, rfl, rfl, rfl⟩
    | true => exact kwokInitGreedy_spec hadj_iff hw_pos (List.finRange m) st0 hinv0
  have hstg := kwokLoop_precision_stages hp hadj_iff hadj_nodup hw_pos hw_grid hmr
    (List.finRange m) st1 hst1.1 (hst1.2.1 ▸ hgL0) (hst1.2.2.1 ▸ hgR0) (hst1.2.1 ▸ hle0)
  rw [List.length_finRange, hst1.2.2.2] at hstg
  have hstg' : (kwokLoop adj w (List.finRange m) st1).cost.stages ≤
      m * min m (Nat.floor (N / p)) := by simpa using hstg
  refine ⟨hstg', ?_⟩
  calc m * E + r * (kwokLoop adj w (List.finRange m) st1).cost.stages
      ≤ m * E + r * (m * min m (Nat.floor (N / p))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left r hstg') _
    _ = m * E + m * r * min m (Nat.floor (N / p)) := by ring

end KwokOuter

end Papers.arxiv_2502_20889
