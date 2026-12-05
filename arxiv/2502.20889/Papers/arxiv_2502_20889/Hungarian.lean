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

public import Papers.arxiv_2502_20889.HungarianPhase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Non-Line-Covering Hungarian Algorithm for `arXiv:2502.20889`

Formalizes Section 3 of Shawxing Kwok, *A Faster Algorithm for Maximum Weight Matching on
Unrestricted Bipartite Graphs* (`arXiv:2502.20889`, `main.tex`):
Procedure 3.1, the executable Section 3.2 algorithms (`Hungarian`, `BFS`, `Advance`), Lemma 3.1.1,
Theorem 3.1.2, Corollaries 3.1.3–3.1.5, Theorem 3.3.1 (allowing `|L| ≤ |R|` without virtual left
vertices), and Section 3.4 (time complexity `O(|L|²|R|)` without virtual vertices vs.
`O(|L||R|²)` with `|R| - |L|` zero-weight virtual left vertices).

All definitions work over an arbitrary linearly ordered additive commutative group `α` (including
`ℝ`, supporting unrestricted real-valued edge weights).

## Main definitions

* `HungarianState`: outer state of Procedure 3.1 / `Hungarian` (`main.tex:374–431`).
* `greedyMatchRow`, `initGreedy`: optional initial greedy matching on `E_h` (`main.tex:397–405`).
* `hungarianLoop`, `hungarianWithGreedy`, `hungarian`, `hungarianNoGreedy`, `hungarianMWM`:
  executable Section 3.2 non-line-covering Hungarian algorithm and MWM wrapper.
* `padVirtualRows`: padding `|R| - |L|` zero-weight virtual left rows (`main.tex:595–611`).

## Main results

* `runBfsPhase_spec`, `lemma_3_1_1_phase`, `lemma_3_1_1_hungarian`: **Lemma 3.1.1**
  (`main.tex:347`): matched vertices never become unmatched and matching size grows monotonically.
* `theorem_3_1_2`: **Theorem 3.1.2** (`main.tex:357`): for `|L| = |R|`, `hungarian` produces an
  MWPM of the complete weighted bipartite graph.
* `corollary_3_1_3_mwpm`, `corollary_3_1_3_leftPerfect`: **Corollary 3.1.3** (`main.tex:361`):
  omitting the initial greedy matching still yields an MWPM (and an optimal left-perfect matching
  when `|L| ≤ |R|`).
* `corollary_3_1_4`: **Corollary 3.1.4** (`main.tex:365`): every unmatched right vertex maintains
  potential `r.h = 0` throughout Procedure 3.1.
* `corollary_3_1_5`: **Corollary 3.1.5** (`main.tex:370`): every right vertex maintains `r.h ≥ 0`
  throughout Procedure 3.1.
* `theorem_3_3_1_leftPerfect`, `theorem_3_3_1_mwm`: **Theorem 3.3.1** (`main.tex:567`): when
  `|L| ≤ |R|`, virtual left vertices are unnecessary for both maximum weight left-perfect matching
  and unrestricted MWM.
* `section_3_4_complexity_no_virtual`, `section_3_4_complexity_with_virtual`: **Section 3.4**
  (`main.tex:595–611`): exact operation bounds `O(|L|²|R|)` without virtual rows vs. `O(|L||R|²)`
  with `|R| - |L|` zero-weight virtual rows.
-/

public section

namespace Papers.arxiv_2502_20889

open Finset
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Outer Hungarian Algorithm (`main.tex:374–431`) -/

section OuterAlgorithm

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Outer state of the non-line-covering Hungarian algorithm (`main.tex:374–431`). -/
structure HungarianState (m r : ℕ) (α : Type*) where
  /-- Left vertex potentials `l.h`. -/
  hL : Fin m → α
  /-- Right vertex potentials `r.h`. -/
  hR : Fin r → α
  /-- Left mate array `l.pair`. -/
  pairL : Fin m → Option (Fin r)
  /-- Right mate array `r.pair`. -/
  pairR : Fin r → Option (Fin m)
  /-- Accumulated exact operation counters. -/
  cost : HungarianCost := {}

/-- Greedy matching scan for a single left vertex `l` over candidate right vertices `vs`
(`main.tex:397–403`): matches `l` to the first unmatched `v ∈ vs` with `w (l, v) = st.hL l`. -/
@[expose] def greedyMatchRow (w : Fin m × Fin r → α) (l : Fin m) :
    List (Fin r) → HungarianState m r α → HungarianState m r α
  | [], st => st
  | v :: vs, st =>
    if st.pairL l = none ∧ st.pairR v = none ∧ w (l, v) = st.hL l + st.hR v then
      { st with
        pairL := Function.update st.pairL l (some v)
        pairR := Function.update st.pairR v (some l) }
    else
      greedyMatchRow w l vs st

/-- Optional initial greedy matching pass over `ls` (`main.tex:397–405`). -/
@[expose] def initGreedy (w : Fin m × Fin r → α) (ls : List (Fin m))
    (st : HungarianState m r α) : HungarianState m r α :=
  ls.foldl (fun acc l => greedyMatchRow w l (List.finRange r) acc) st

/-- Main augmenting loop of `Hungarian` over left vertices `ls` (`main.tex:410–415`):
for each unmatched `l ∈ ls`, runs `runBfsPhase` from `l`. -/
@[expose] def hungarianLoop (w : Fin m × Fin r → α) :
    List (Fin m) → HungarianState m r α → HungarianState m r α
  | [], st => st
  | l :: ls, st =>
    match st.pairL l with
    | some _ => hungarianLoop w ls st
    | none =>
      let res := runBfsPhase w st.hL st.hR st.pairL st.pairR st.cost l
      hungarianLoop w ls
        { hL := res.hL
          hR := res.hR
          pairL := res.pairL
          pairR := res.pairR
          cost := res.cost }

/-- Section 3.2 `Hungarian` algorithm parameterized by `useGreedy` (`main.tex:374–431`). -/
@[expose] def hungarianWithGreedy (useGreedy : Bool) (w : Fin m × Fin r → α) :
    HungarianState m r α :=
  let st0 : HungarianState m r α :=
    { hL := initLabelL w
      hR := fun _ => 0
      pairL := fun _ => none
      pairR := fun _ => none
      cost := {} }
  let st1 := if useGreedy then initGreedy w (List.finRange m) st0 else st0
  hungarianLoop w (List.finRange m) st1

/-- Section 3.2 `Hungarian` algorithm with initial greedy matching (`main.tex:374–431`). -/
@[expose] def hungarian (w : Fin m × Fin r → α) : HungarianState m r α :=
  hungarianWithGreedy true w

/-- Procedure 3.1 / Corollary 3.1.3 `Hungarian` without initial greedy matching (`main.tex:361`). -/
@[expose] def hungarianNoGreedy (w : Fin m × Fin r → α) : HungarianState m r α :=
  hungarianWithGreedy false w

/-- Unrestricted MWM via `hungarian` on zero-padded weights, filtering to positive edges
(`main.tex:113, 565–594`). -/
@[expose] noncomputable def hungarianMWM (G : Fin m × Fin r → Bool) (w : Fin m × Fin r → α) :
    Finset (Fin m × Fin r) :=
  (pairToMatching (hungarian (paddedWeight G w)).pairL).filter fun e => posEdges G w e = true

/-- Pad `r - m` zero-weight virtual left rows (`main.tex:595–611`) to turn an `m × r` (`m ≤ r`)
weight matrix into a square `r × r` weight matrix. -/
@[expose] def padVirtualRows (w : Fin m × Fin r → α) : Fin r × Fin r → α :=
  fun e => if h : e.1.val < m then w (⟨e.1.val, h⟩, e.2) else 0

end OuterAlgorithm

/-! ### Correctness and Section 3 Theorems -/

section OuterProofs

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

private theorem initState_outerInv (w : Fin m × Fin r → α) :
    OuterInv w (initLabelL w) (fun _ => 0) (fun _ => none) (fun _ => none) := by
  refine ⟨(fun _ _ => by simp), (fun l v _ => ?_), (fun _ _ h => by cases h),
    (fun _ _ => rfl), (fun _ => le_rfl), (fun _ _ => rfl)⟩
  rw [add_zero]
  exact le_initLabelL w l v

private theorem greedyMatchRow_spec {w : Fin m × Fin r → α} (l : Fin m) (vs : List (Fin r)) :
    ∀ (st : HungarianState m r α),
      OuterInv w st.hL st.hR st.pairL st.pairR →
      let st' := greedyMatchRow w l vs st
      OuterInv w st'.hL st'.hR st'.pairL st'.pairR ∧
      st'.hL = st.hL ∧ st'.hR = st.hR ∧ st'.cost = st.cost ∧
      matchedLeft (pairToMatching st.pairL) ⊆ matchedLeft (pairToMatching st'.pairL) ∧
      matchedRight (pairToMatching st.pairL) ⊆ matchedRight (pairToMatching st'.pairL) := by
  induction vs with
  | nil =>
    intro st hinv
    exact ⟨hinv, rfl, rfl, rfl, Subset.rfl, Subset.rfl⟩
  | cons v vs ih =>
    intro st hinv
    unfold greedyMatchRow
    split_ifs with hc
    · obtain ⟨hl_none, hv_none, htight_lv⟩ := hc
      have hmp' : MatchingPair (Function.update st.pairL l (some v))
          (Function.update st.pairR v (some l)) := by
        intro x y
        by_cases hxl : x = l
        · subst hxl
          by_cases hyv : y = v
          · subst hyv; simp
          · simp only [Function.update_self, Option.some.injEq, Function.update_of_ne hyv]
            constructor
            · intro h; exact absurd h.symm hyv
            · intro h
              have := (hinv.mp x y).mpr h
              rw [hl_none] at this; cases this
        · by_cases hyv : y = v
          · subst hyv
            simp only [Function.update_of_ne hxl, Function.update_self, Option.some.injEq]
            constructor
            · intro h
              have := (hinv.mp x y).mp h
              rw [hv_none] at this; cases this
            · intro h; exact absurd h.symm hxl
          · simp only [Function.update_of_ne hxl, Function.update_of_ne hyv]
            exact hinv.mp x y
      have hinv' : OuterInv w st.hL st.hR (Function.update st.pairL l (some v))
          (Function.update st.pairR v (some l)) := by
        refine ⟨hmp', hinv.feas, ?_, ?_, hinv.hR_nonneg, ?_⟩
        · intro x y hxy
          by_cases hxl : x = l
          · subst hxl
            simp only [Function.update_self, Option.some.injEq] at hxy
            subst hxy; exact htight_lv
          · simp only [Function.update_of_ne hxl] at hxy
            exact hinv.tight x y hxy
        · intro y hy
          by_cases hyv : y = v
          · subst hyv; simp at hy
          · simp only [Function.update_of_ne hyv] at hy
            exact hinv.hR_unmatched y hy
        · intro x hx
          by_cases hxl : x = l
          · subst hxl; simp at hx
          · simp only [Function.update_of_ne hxl] at hx
            exact hinv.hL_unmatched x hx
      refine ⟨hinv', rfl, rfl, rfl, ?_, ?_⟩
      · intro x hx
        rw [mem_matchedLeft_pairToMatching] at hx ⊢
        by_cases hxl : x = l
        · subst hxl; simp
        · simpa [Function.update_of_ne hxl] using hx
      · intro y hy
        rw [mem_matchedRight_pairToMatching hinv.mp] at hy
        rw [mem_matchedRight_pairToMatching hmp']
        by_cases hyv : y = v
        · subst hyv; simp
        · simpa [Function.update_of_ne hyv] using hy
    · exact ih st hinv

private theorem initGreedy_spec {w : Fin m × Fin r → α} (ls : List (Fin m)) :
    ∀ (st : HungarianState m r α),
      OuterInv w st.hL st.hR st.pairL st.pairR →
      let st' := initGreedy w ls st
      OuterInv w st'.hL st'.hR st'.pairL st'.pairR ∧
      st'.hL = st.hL ∧ st'.hR = st.hR ∧ st'.cost = st.cost := by
  induction ls with
  | nil => intro st hinv; exact ⟨hinv, rfl, rfl, rfl⟩
  | cons l ls ih =>
    intro st hinv
    simp only [initGreedy, List.foldl_cons]
    obtain ⟨hinv1, hhL1, hhR1, hc1, _, _⟩ := greedyMatchRow_spec l (List.finRange r) st hinv
    obtain ⟨hinv2, hhL2, hhR2, hc2⟩ := ih _ hinv1
    exact ⟨hinv2, hhL2.trans hhL1, hhR2.trans hhR1, hc2.trans hc1⟩

private theorem hungarianLoop_spec {w : Fin m × Fin r → α} (hmr : m ≤ r) (ls : List (Fin m)) :
    ∀ (st : HungarianState m r α),
      OuterInv w st.hL st.hR st.pairL st.pairR →
      let st' := hungarianLoop w ls st
      OuterInv w st'.hL st'.hR st'.pairL st'.pairR ∧
      matchedLeft (pairToMatching st.pairL) ⊆ matchedLeft (pairToMatching st'.pairL) ∧
      matchedRight (pairToMatching st.pairL) ⊆ matchedRight (pairToMatching st'.pairL) ∧
      (∀ l ∈ ls, st'.pairL l ≠ none) ∧
      st'.cost.edgeScans ≤ st.cost.edgeScans + ls.length * (m * r) ∧
      st'.cost.dualAdjusts ≤ st.cost.dualAdjusts + ls.length * m ∧
      st'.cost.dualWork ≤ st.cost.dualWork + ls.length * (m * (m + r)) ∧
      st'.cost.augSteps ≤ st.cost.augSteps + ls.length * m := by
  induction ls with
  | nil =>
    intro st hinv
    exact ⟨hinv, Subset.rfl, Subset.rfl, fun _ h => by simp at h,
      by simp [hungarianLoop], by simp [hungarianLoop],
      by simp [hungarianLoop], by simp [hungarianLoop]⟩
  | cons l ls ih =>
    intro st hinv
    unfold hungarianLoop
    cases hpl : st.pairL l with
    | some v =>
      obtain ⟨hinv', hML', hMR', hall', he', hda', hdw', haug'⟩ := ih st hinv
      refine ⟨hinv', hML', hMR', ?_, ?_, ?_, ?_, ?_⟩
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
    | none =>
      dsimp only
      obtain ⟨hinv1, hML1, hMR1, _, he1, hda1, hdw1, haug1⟩ :=
        runBfsPhase_spec hinv hmr st.cost hpl
      set res := runBfsPhase w st.hL st.hR st.pairL st.pairR st.cost l
      set st1 : HungarianState m r α :=
        { hL := res.hL, hR := res.hR, pairL := res.pairL, pairR := res.pairR, cost := res.cost }
      obtain ⟨hinv', hML', hMR', hall', he', hda', hdw', haug'⟩ := ih st1 hinv1
      have hML_sub1 : matchedLeft (pairToMatching st.pairL) ⊆
          matchedLeft (pairToMatching st1.pairL) := by
        change matchedLeft (pairToMatching st.pairL) ⊆ matchedLeft (pairToMatching res.pairL)
        rw [hML1]
        exact Finset.subset_insert _ _
      refine ⟨hinv', hML_sub1.trans hML', hMR1.trans hMR', ?_, ?_, ?_, ?_, ?_⟩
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
        have : st1.cost.edgeScans ≤ st.cost.edgeScans + m * r := he1
        omega
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        have : st1.cost.dualAdjusts ≤ st.cost.dualAdjusts + m := hda1
        omega
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        have : st1.cost.dualWork ≤ st.cost.dualWork + m * (m + r) := hdw1
        omega
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        have : st1.cost.augSteps ≤ st.cost.augSteps + m := haug1
        omega

/-- Full specification of `hungarianWithGreedy` when `m ≤ r`. -/
theorem hungarianWithGreedy_spec (useGreedy : Bool) {w : Fin m × Fin r → α} (hmr : m ≤ r) :
    let st := hungarianWithGreedy useGreedy w
    OuterInv w st.hL st.hR st.pairL st.pairR ∧
    IsLeftPerfectMatching (completeBipartite (Fin m) (Fin r)) (pairToMatching st.pairL) ∧
    st.cost.edgeScans ≤ m * (m * r) ∧
    st.cost.dualAdjusts ≤ m * m ∧
    st.cost.dualWork ≤ m * (m * (m + r)) ∧
    st.cost.augSteps ≤ m * m := by
  unfold hungarianWithGreedy
  dsimp only
  set st0 : HungarianState m r α :=
    { hL := initLabelL w, hR := fun _ => 0, pairL := fun _ => none, pairR := fun _ => none,
      cost := {} }
  have hinv0 : OuterInv w st0.hL st0.hR st0.pairL st0.pairR := initState_outerInv w
  have hst1 : OuterInv w (if useGreedy then initGreedy w (List.finRange m) st0 else st0).hL
      (if useGreedy then initGreedy w (List.finRange m) st0 else st0).hR
      (if useGreedy then initGreedy w (List.finRange m) st0 else st0).pairL
      (if useGreedy then initGreedy w (List.finRange m) st0 else st0).pairR ∧
      (if useGreedy then initGreedy w (List.finRange m) st0 else st0).cost = {} := by
    cases useGreedy with
    | false => exact ⟨hinv0, rfl⟩
    | true =>
      obtain ⟨hinv1, _, _, hc1⟩ := initGreedy_spec (List.finRange m) st0 hinv0
      exact ⟨hinv1, hc1⟩
  obtain ⟨hinv', _, _, hall', he', hda', hdw', haug'⟩ :=
    hungarianLoop_spec hmr (List.finRange m) _ hst1.1
  have hlp : IsLeftPerfectMatching (completeBipartite (Fin m) (Fin r))
      (pairToMatching (hungarianLoop w (List.finRange m)
        (if useGreedy then initGreedy w (List.finRange m) st0 else st0)).pairL) := by
    refine ⟨isMatching_pairToMatching hinv'.mp, ?_⟩
    ext l
    simp only [Finset.mem_univ, iff_true, mem_matchedLeft_pairToMatching]
    exact Option.isSome_iff_ne_none.mpr (hall' l (List.mem_finRange l))
  rw [List.length_finRange, hst1.2] at he' hda' hdw' haug'
  exact ⟨hinv', hlp, by simpa using he', by simpa using hda',
    by simpa using hdw', by simpa using haug'⟩

/-- **Lemma 3.1.1 (single phase)** (`main.tex:347`):
every BFS phase preserves all previously matched left and right vertices, adds `root` to the
matched left set, and increases the matching cardinality by `1`. -/
theorem lemma_3_1_1_phase {w : Fin m × Fin r → α} {hL : Fin m → α} {hR : Fin r → α}
    {pairL : Fin m → Option (Fin r)} {pairR : Fin r → Option (Fin m)}
    (hinv : OuterInv w hL hR pairL pairR) (hmr : m ≤ r)
    (cost : HungarianCost) {root : Fin m} (hroot : pairL root = none) :
    let res := runBfsPhase w hL hR pairL pairR cost root
    matchedLeft (pairToMatching pairL) ⊆ matchedLeft (pairToMatching res.pairL) ∧
    matchedRight (pairToMatching pairL) ⊆ matchedRight (pairToMatching res.pairL) ∧
    (pairToMatching res.pairL).card = (pairToMatching pairL).card + 1 := by
  obtain ⟨_, hML, hMR, hcard, _⟩ := runBfsPhase_spec hinv hmr cost hroot
  exact ⟨hML ▸ Finset.subset_insert _ _, hMR, hcard⟩

/-- **Lemma 3.1.1 (multi-phase monotonicity)** (`main.tex:347`):
throughout the main loop of Procedure 3.1, no vertex ever transitions from matched to unmatched,
and the matching cardinality is monotonically nondecreasing. -/
theorem lemma_3_1_1_hungarian {w : Fin m × Fin r → α} (hmr : m ≤ r) (ls : List (Fin m))
    {st : HungarianState m r α} (hinv : OuterInv w st.hL st.hR st.pairL st.pairR) :
    let st' := hungarianLoop w ls st
    matchedLeft (pairToMatching st.pairL) ⊆ matchedLeft (pairToMatching st'.pairL) ∧
    matchedRight (pairToMatching st.pairL) ⊆ matchedRight (pairToMatching st'.pairL) ∧
    (pairToMatching st.pairL).card ≤ (pairToMatching st'.pairL).card := by
  obtain ⟨hinv', hML, hMR, _⟩ := hungarianLoop_spec hmr ls st hinv
  refine ⟨hML, hMR, ?_⟩
  rw [← card_matchedLeft (isMatching_pairToMatching hinv.mp),
    ← card_matchedLeft (isMatching_pairToMatching hinv'.mp)]
  exact Finset.card_le_card hML

/-- **Corollary 3.1.4** (`main.tex:365`):
at termination of Procedure 3.1 (and at every outer iteration via `OuterInv.hR_unmatched`), every
unmatched right vertex has potential `r.h = 0`. -/
theorem corollary_3_1_4 (useGreedy : Bool) {w : Fin m × Fin r → α} (hmr : m ≤ r) (v : Fin r)
    (hv : (hungarianWithGreedy useGreedy w).pairR v = none) :
    (hungarianWithGreedy useGreedy w).hR v = 0 :=
  (hungarianWithGreedy_spec useGreedy hmr).1.hR_unmatched v hv

/-- **Corollary 3.1.5** (`main.tex:370`):
at termination of Procedure 3.1 (and at every outer iteration via `OuterInv.hR_nonneg`), every
right vertex satisfies `r.h ≥ 0`. -/
theorem corollary_3_1_5 (useGreedy : Bool) {w : Fin m × Fin r → α} (hmr : m ≤ r) (v : Fin r) :
    0 ≤ (hungarianWithGreedy useGreedy w).hR v :=
  (hungarianWithGreedy_spec useGreedy hmr).1.hR_nonneg v

/-- **Theorem 3.3.1 (left-perfect optimality without virtual vertices)** (`main.tex:567`):
when `|L| ≤ |R|`, Procedure 3.1 (with or without initial greedy matching) requires no virtual left
vertices and produces a maximum weight left-perfect matching of the complete weighted bipartite
graph on arbitrary weights `w : Fin m × Fin r → α`. -/
theorem theorem_3_3_1_leftPerfect (useGreedy : Bool) {w : Fin m × Fin r → α} (hmr : m ≤ r) :
    IsMaxWeightLeftPerfectMatching (completeBipartite (Fin m) (Fin r)) w
      (pairToMatching (hungarianWithGreedy useGreedy w).pairL) := by
  obtain ⟨hinv, hlp, _⟩ := hungarianWithGreedy_spec useGreedy (w := w) hmr
  refine isMaxWeightLeftPerfectMatching_of_tight hlp hinv.feas ?_ hinv.hR_nonneg ?_
  · intro e he
    exact hinv.tight e.1 e.2 (mem_pairToMatching.mp he)
  · intro v hv
    apply hinv.hR_unmatched v
    by_contra hne
    have hsome : ((hungarianWithGreedy useGreedy w).pairR v).isSome = true :=
      Option.isSome_iff_ne_none.mpr hne
    exact hv ((mem_matchedRight_pairToMatching hinv.mp).mpr hsome)

/-- **Theorem 3.1.2** (`main.tex:357`):
when `|L| = |R|`, `hungarian` produces a maximum weight perfect matching (MWPM) of the complete
weighted bipartite graph on arbitrary weights `w : Fin n × Fin n → α`. -/
theorem theorem_3_1_2 {n : ℕ} (w : Fin n × Fin n → α) :
    IsMaxWeightPerfectMatching (completeBipartite (Fin n) (Fin n)) w
      (pairToMatching (hungarian w).pairL) := by
  have hlp := theorem_3_3_1_leftPerfect true (w := w) (le_rfl : n ≤ n)
  have hpm : IsPerfectMatching (completeBipartite (Fin n) (Fin n))
      (pairToMatching (hungarian w).pairL) :=
    isPerfectMatching_of_isLeftPerfectMatching_card_eq hlp.1 rfl
  exact ⟨hpm, fun M' hM' => hlp.2 M' ⟨hM'.1, hM'.2.1⟩⟩

/-- **Corollary 3.1.3 (MWPM without greedy initialization)** (`main.tex:361`):
omitting the initial greedy matching still yields an MWPM when `|L| = |R|`. -/
theorem corollary_3_1_3_mwpm {n : ℕ} (w : Fin n × Fin n → α) :
    IsMaxWeightPerfectMatching (completeBipartite (Fin n) (Fin n)) w
      (pairToMatching (hungarianNoGreedy w).pairL) := by
  have hlp := theorem_3_3_1_leftPerfect false (w := w) (le_rfl : n ≤ n)
  have hpm : IsPerfectMatching (completeBipartite (Fin n) (Fin n))
      (pairToMatching (hungarianNoGreedy w).pairL) :=
    isPerfectMatching_of_isLeftPerfectMatching_card_eq hlp.1 rfl
  exact ⟨hpm, fun M' hM' => hlp.2 M' ⟨hM'.1, hM'.2.1⟩⟩

/-- **Corollary 3.1.3 (left-perfect optimality without greedy initialization)** (`main.tex:361`):
omitting the initial greedy matching still yields an optimal left-perfect matching when
`|L| ≤ |R|`. -/
theorem corollary_3_1_3_leftPerfect {w : Fin m × Fin r → α} (hmr : m ≤ r) :
    IsMaxWeightLeftPerfectMatching (completeBipartite (Fin m) (Fin r)) w
      (pairToMatching (hungarianNoGreedy w).pairL) :=
  theorem_3_3_1_leftPerfect false hmr

/-- Any matching on a complete bipartite graph with `m ≤ r` and non-negative weights can be
extended to a left-perfect matching of at least as large weight. -/
theorem exists_leftPerfect_ge_weight_of_nonneg {w : Fin m × Fin r → α}
    (hmr : m ≤ r) (hw : ∀ e, 0 ≤ w e) (M : Finset (Fin m × Fin r))
    (hM : IsMatching (completeBipartite (Fin m) (Fin r)) M) :
    ∃ M' : Finset (Fin m × Fin r),
      IsLeftPerfectMatching (completeBipartite (Fin m) (Fin r)) M' ∧
      matchingWeight w M ≤ matchingWeight w M' := by
  suffices ∀ (k : ℕ) (M : Finset (Fin m × Fin r)),
      IsMatching (completeBipartite (Fin m) (Fin r)) M →
      m - (matchedLeft M).card ≤ k →
      ∃ M', IsLeftPerfectMatching (completeBipartite (Fin m) (Fin r)) M' ∧
        matchingWeight w M ≤ matchingWeight w M' by
    exact this m M hM (by omega)
  intro k
  induction k with
  | zero =>
    intro M hM hk
    have hcard_le : (matchedLeft M).card ≤ m := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (matchedLeft M)
    have hcard_eq : (matchedLeft M).card = m := by omega
    have huniv : matchedLeft M = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard_eq)
    exact ⟨M, ⟨hM, huniv⟩, le_rfl⟩
  | succ k ih =>
    intro M hM hk
    by_cases huniv : matchedLeft M = Finset.univ
    · exact ⟨M, ⟨hM, huniv⟩, le_rfl⟩
    · have hexL : ∃ l : Fin m, l ∉ matchedLeft M := by
        by_contra hall
        push Not at hall
        exact huniv (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨l, hl⟩ := hexL
      have hcardL_lt : (matchedLeft M).card < m := by
        have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr huniv)
        simpa only [Finset.card_univ, Fintype.card_fin] using hlt
      have hcardR_lt : (matchedRight M).card < r := by
        rw [card_matchedRight hM, ← card_matchedLeft hM]
        omega
      have hexR : ∃ v : Fin r, v ∉ matchedRight M := by
        by_contra hall
        push Not at hall
        have : matchedRight M = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ, Fintype.card_fin] at hcardR_lt
        omega
      obtain ⟨v, hv⟩ := hexR
      have hnotmem : (l, v) ∉ M := fun hmem => hl (mem_matchedLeft.mpr ⟨v, hmem⟩)
      let M1 := insert (l, v) M
      have hM1 : IsMatching (completeBipartite (Fin m) (Fin r)) M1 := by
        refine ⟨fun _ _ => rfl, ?_, ?_⟩
        · intro u v1 v2 h1 h2
          rcases Finset.mem_insert.mp h1 with h1' | h1' <;>
            rcases Finset.mem_insert.mp h2 with h2' | h2'
          · exact (Prod.mk.inj (h1'.trans h2'.symm)).2
          · obtain ⟨rfl, _⟩ := Prod.mk.inj h1'
            exact absurd (mem_matchedLeft.mpr ⟨v2, h2'⟩) hl
          · obtain ⟨rfl, _⟩ := Prod.mk.inj h2'
            exact absurd (mem_matchedLeft.mpr ⟨v1, h1'⟩) hl
          · exact hM.2.1 u v1 v2 h1' h2'
        · intro u1 u2 v' h1 h2
          rcases Finset.mem_insert.mp h1 with h1' | h1' <;>
            rcases Finset.mem_insert.mp h2 with h2' | h2'
          · exact (Prod.mk.inj (h1'.trans h2'.symm)).1
          · obtain ⟨_, rfl⟩ := Prod.mk.inj h1'
            exact absurd (mem_matchedRight.mpr ⟨u2, h2'⟩) hv
          · obtain ⟨_, rfl⟩ := Prod.mk.inj h2'
            exact absurd (mem_matchedRight.mpr ⟨u1, h1'⟩) hv
          · exact hM.2.2 u1 u2 v' h1' h2'
      have hML1 : matchedLeft M1 = insert l (matchedLeft M) := by
        ext x
        simp only [M1, mem_matchedLeft, Finset.mem_insert, Prod.mk.injEq]
        constructor
        · rintro ⟨y, ⟨rfl, rfl⟩ | hxy⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨y, hxy⟩
        · rintro (rfl | ⟨y, hxy⟩)
          · exact ⟨v, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨y, Or.inr hxy⟩
      have hcard1 : (matchedLeft M1).card = (matchedLeft M).card + 1 := by
        rw [hML1, Finset.card_insert_of_notMem hl]
      have hwt1 : matchingWeight w M ≤ matchingWeight w M1 := by
        rw [matchingWeight_insert w hnotmem]
        exact le_add_of_nonneg_left (hw (l, v))
      obtain ⟨M', hM'lp, hM'le⟩ := ih M1 hM1 (by omega)
      exact ⟨M', hM'lp, hwt1.trans hM'le⟩

/-- On a complete bipartite graph with `m ≤ r` and non-negative weights, any maximum weight
left-perfect matching is a maximum weight matching among all matchings. -/
theorem isMaxWeightMatching_of_isMaxWeightLeftPerfectMatching_nonneg {w : Fin m × Fin r → α}
    (hmr : m ≤ r) (hw : ∀ e, 0 ≤ w e) {M : Finset (Fin m × Fin r)}
    (hM : IsMaxWeightLeftPerfectMatching (completeBipartite (Fin m) (Fin r)) w M) :
    IsMaxWeightMatching (completeBipartite (Fin m) (Fin r)) w M := by
  refine ⟨hM.1.1, fun M' hM' => ?_⟩
  obtain ⟨M'', hM''lp, hle⟩ := exists_leftPerfect_ge_weight_of_nonneg hmr hw M' hM'
  exact hle.trans (hM.2 M'' hM''lp)

/-- **Theorem 3.3.1 (unrestricted MWM without virtual vertices)** (`main.tex:567`):
for any bipartite graph `(G, w)` with `|L| ≤ |R|` and arbitrary weights `w : Fin m × Fin r → α`,
running `hungarian` on `paddedWeight G w` without adding virtual left vertices and filtering to
positive edges yields a maximum weight matching of `(G, w)`. -/
theorem theorem_3_3_1_mwm (G : Fin m × Fin r → Bool) (w : Fin m × Fin r → α) (hmr : m ≤ r) :
    IsMaxWeightMatching G w (hungarianMWM G w) := by
  apply isMaxWeightMatching_filter_posEdges_of_padded
  exact isMaxWeightMatching_of_isMaxWeightLeftPerfectMatching_nonneg hmr
    (paddedWeight_nonneg G w) (theorem_3_3_1_leftPerfect true (w := paddedWeight G w) hmr)

/-! ### Section 3.4: Time Complexity With and Without Virtual Left Vertices (`main.tex:595–611`) -/

/-- **Section 3.4 without virtual vertices** (`main.tex:595–603`):
for `|L| = m ≤ r = |R|`, `hungarianWithGreedy` performs at most `m²r` edge scans, `m²` dual
adjustments, `m²(m + r)` vertex dual updates, and `m²` augmenting-path edge flips — total time
`O(|L|²|R|)`. -/
theorem section_3_4_complexity_no_virtual (useGreedy : Bool) (w : Fin m × Fin r → α)
    (hmr : m ≤ r) :
    let c := (hungarianWithGreedy useGreedy w).cost
    c.edgeScans ≤ m ^ 2 * r ∧
    c.dualAdjusts ≤ m ^ 2 ∧
    c.dualWork ≤ m ^ 2 * (m + r) ∧
    c.augSteps ≤ m ^ 2 := by
  obtain ⟨_, _, he, hda, hdw, haug⟩ := hungarianWithGreedy_spec useGreedy (w := w) hmr
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [pow_two, mul_assoc] using he
  · simpa [pow_two] using hda
  · simpa [pow_two, mul_assoc] using hdw
  · simpa [pow_two] using haug

private theorem hungarianLoop_virtual_cost {w : Fin r × Fin r → α} (m : ℕ)
    (hzero : ∀ l : Fin r, m ≤ l.val → ∀ v, w (l, v) = 0) (ls : List (Fin r)) :
    ∀ (st : HungarianState r r α),
      OuterInv w st.hL st.hR st.pairL st.pairR →
      let st' := hungarianLoop w ls st
      let nReal := (ls.filter fun l => decide (l.val < m)).length
      let nVirt := (ls.filter fun l => decide (m ≤ l.val)).length
      st'.cost.edgeScans ≤ st.cost.edgeScans + nReal * (r * r) + nVirt * r ∧
      st'.cost.dualAdjusts ≤ st.cost.dualAdjusts + nReal * r ∧
      st'.cost.dualWork ≤ st.cost.dualWork + nReal * (r * (r + r)) ∧
      st'.cost.augSteps ≤ st.cost.augSteps + ls.length * r := by
  induction ls with
  | nil =>
    intro st _
    simp [hungarianLoop]
  | cons l ls ih =>
    intro st hinv
    unfold hungarianLoop
    cases hpl : st.pairL l with
    | some v =>
      obtain ⟨he', hda', hdw', haug'⟩ := ih st hinv
      by_cases hlm : l.val < m
      · have hnot : ¬ (m ≤ l.val) := by omega
        have hfl : ((l :: ls).filter fun x => decide (x.val < m)).length =
            (ls.filter fun x => decide (x.val < m)).length + 1 := by
          simp [decide_eq_true hlm]
        have hfg : ((l :: ls).filter fun x => decide (m ≤ x.val)).length =
            (ls.filter fun x => decide (m ≤ x.val)).length := by
          simp [decide_eq_false hnot]
        dsimp only
        rw [hfl, hfg, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul,
          Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
        refine ⟨by omega, by omega, by omega, by omega⟩
      · have hge : m ≤ l.val := by omega
        have hfl : ((l :: ls).filter fun x => decide (x.val < m)).length =
            (ls.filter fun x => decide (x.val < m)).length := by
          simp [decide_eq_false hlm]
        have hfg : ((l :: ls).filter fun x => decide (m ≤ x.val)).length =
            (ls.filter fun x => decide (m ≤ x.val)).length + 1 := by
          simp [decide_eq_true hge]
        dsimp only
        rw [hfl, hfg, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
        refine ⟨by omega, by omega, by omega, by omega⟩
    | none =>
      dsimp only
      obtain ⟨hinv1, _, _, _, he1, hda1, hdw1, haug1⟩ :=
        runBfsPhase_spec hinv (le_rfl : r ≤ r) st.cost hpl
      set res := runBfsPhase w st.hL st.hR st.pairL st.pairR st.cost l
      set st1 : HungarianState r r α :=
        { hL := res.hL, hR := res.hR, pairL := res.pairL, pairR := res.pairR, cost := res.cost }
      obtain ⟨he', hda', hdw', haug'⟩ := ih st1 hinv1
      by_cases hlm : l.val < m
      · have hnot : ¬ (m ≤ l.val) := by omega
        have hfl : ((l :: ls).filter fun x => decide (x.val < m)).length =
            (ls.filter fun x => decide (x.val < m)).length + 1 := by
          simp [decide_eq_true hlm]
        have hfg : ((l :: ls).filter fun x => decide (m ≤ x.val)).length =
            (ls.filter fun x => decide (m ≤ x.val)).length := by
          simp [decide_eq_false hnot]
        rw [hfl, hfg, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul,
          Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
        have : st1.cost.edgeScans ≤ st.cost.edgeScans + r * r := he1
        have : st1.cost.dualAdjusts ≤ st.cost.dualAdjusts + r := hda1
        have : st1.cost.dualWork ≤ st.cost.dualWork + r * (r + r) := hdw1
        have : st1.cost.augSteps ≤ st.cost.augSteps + r := haug1
        refine ⟨by omega, by omega, by omega, by omega⟩
      · have hge : m ≤ l.val := by omega
        have hhL_l : st.hL l = 0 :=
          (hinv.hL_unmatched l hpl).trans (initLabelL_eq_zero (hzero l hge))
        obtain ⟨hev, hdav, hdwv, haugv⟩ :=
          runBfsPhase_zeroRow_cost hinv (le_rfl : r ≤ r) st.cost hpl (hzero l hge) hhL_l
        have hfl : ((l :: ls).filter fun x => decide (x.val < m)).length =
            (ls.filter fun x => decide (x.val < m)).length := by
          simp [decide_eq_false hlm]
        have hfg : ((l :: ls).filter fun x => decide (m ≤ x.val)).length =
            (ls.filter fun x => decide (m ≤ x.val)).length + 1 := by
          simp [decide_eq_true hge]
        rw [hfl, hfg, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
        have : st1.cost.edgeScans ≤ st.cost.edgeScans + r := hev
        have : st1.cost.dualAdjusts = st.cost.dualAdjusts := hdav
        have : st1.cost.dualWork = st.cost.dualWork := hdwv
        have : st1.cost.augSteps ≤ st.cost.augSteps + r := haugv
        refine ⟨by omega, by omega, by omega, by omega⟩

private theorem length_filter_finRange_lt (hmr : m ≤ r) :
    ((List.finRange r).filter fun l => decide (l.val < m)).length = m := by
  have hnodup : ((List.finRange r).filter fun l => decide (l.val < m)).Nodup :=
    (List.nodup_finRange r).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hset : ((List.finRange r).filter fun l => decide (l.val < m)).toFinset =
      Finset.univ.filter fun l : Fin r => l.val < m := by
    ext l; simp
  rw [hset]
  have hbij : (Finset.univ.filter fun l : Fin r => l.val < m).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt hmr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
  simpa [Fintype.card_fin] using hbij

private theorem length_filter_finRange_ge (hmr : m ≤ r) :
    ((List.finRange r).filter fun l => decide (m ≤ l.val)).length = r - m := by
  have hsum : ((List.finRange r).filter fun l => decide (l.val < m)).length +
      ((List.finRange r).filter fun l => decide (m ≤ l.val)).length =
      (List.finRange r).length := by
    have hpart : ∀ (xs : List (Fin r)),
        (xs.filter fun l => decide (l.val < m)).length +
        (xs.filter fun l => decide (m ≤ l.val)).length = xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        by_cases hx : x.val < m
        · have hnot : ¬ (m ≤ x.val) := by omega
          simp [decide_eq_true hx, decide_eq_false hnot]; omega
        · have hge : m ≤ x.val := by omega
          simp [decide_eq_false hx, decide_eq_true hge]; omega
    exact hpart (List.finRange r)
  rw [length_filter_finRange_lt hmr, List.length_finRange] at hsum
  omega

/-- **Section 3.4 with `|R| - |L|` zero-weight virtual left vertices** (`main.tex:605–611`):
padding `r - m` zero-weight virtual rows and running `hungarianWithGreedy` on the square `r × r`
graph incurs at most `m * r² + (r - m) * r` edge scans, `m * r` dual adjustments, `2 * m * r²`
vertex dual updates, and `r²` augmenting-path edge flips — total time `O(|L||R|²)` (for `m ≥ 1`),
as each virtual row terminates immediately with `0` dual adjustments
(`runBfsPhase_zeroRow_cost`). -/
theorem section_3_4_complexity_with_virtual (useGreedy : Bool) (w : Fin m × Fin r → α)
    (hmr : m ≤ r) :
    let c := (hungarianWithGreedy useGreedy (padVirtualRows w)).cost
    c.edgeScans ≤ m * r ^ 2 + (r - m) * r ∧
    c.dualAdjusts ≤ m * r ∧
    c.dualWork ≤ 2 * m * r ^ 2 ∧
    c.augSteps ≤ r ^ 2 := by
  unfold hungarianWithGreedy
  dsimp only
  set w' := padVirtualRows w
  set st0 : HungarianState r r α :=
    { hL := initLabelL w', hR := fun _ => 0, pairL := fun _ => none, pairR := fun _ => none,
      cost := {} }
  have hinv0 : OuterInv w' st0.hL st0.hR st0.pairL st0.pairR := initState_outerInv w'
  have hst1 :
      OuterInv w' (if useGreedy then initGreedy w' (List.finRange r) st0 else st0).hL
        (if useGreedy then initGreedy w' (List.finRange r) st0 else st0).hR
        (if useGreedy then initGreedy w' (List.finRange r) st0 else st0).pairL
        (if useGreedy then initGreedy w' (List.finRange r) st0 else st0).pairR ∧
      (if useGreedy then initGreedy w' (List.finRange r) st0 else st0).cost = {} := by
    cases useGreedy with
    | false => exact ⟨hinv0, rfl⟩
    | true =>
      obtain ⟨hinv1, _, _, hc1⟩ := initGreedy_spec (List.finRange r) st0 hinv0
      exact ⟨hinv1, hc1⟩
  have hzero : ∀ l : Fin r, m ≤ l.val → ∀ v, w' (l, v) = 0 := by
    intro l hge v
    have hnot : ¬ (l.val < m) := by omega
    simp [w', padVirtualRows, hnot]
  obtain ⟨he, hda, hdw, haug⟩ :=
    hungarianLoop_virtual_cost m hzero (List.finRange r) _ hst1.1
  rw [length_filter_finRange_lt hmr] at he hda hdw
  rw [length_filter_finRange_ge hmr] at he
  rw [List.length_finRange] at haug
  rw [hst1.2] at he hda hdw haug
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [pow_two] using he
  · simpa using hda
  · calc (hungarianLoop w' (List.finRange r) _).cost.dualWork
        ≤ 0 + m * (r * (r + r)) := hdw
      _ = 2 * m * r ^ 2 := by ring
  · simpa [pow_two] using haug

end OuterProofs

end Papers.arxiv_2502_20889
