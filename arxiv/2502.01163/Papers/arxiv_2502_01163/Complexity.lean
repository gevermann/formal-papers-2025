module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Emmerich, "Minimum Riesz s-Energy
   Subset Selection in Ordered Point Sets via Dynamic Programming", arXiv:2502.01163,
   https://arxiv.org/abs/2502.01163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2502_01163.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_01163.Theory

/-!
# Memoized Dynamic Programming and `O(n^2 k)` Time Complexity

This module formalizes Section 2.4 (`main.tex:133-136`) and the abstract complexity claim
(`main.tex:44`) of Michael Emmerich, *"Minimum Riesz s-Energy Subset Selection in Ordered Point
Sets via Dynamic Programming"* (`arXiv:2502.01163`):

* The DP table has `O(n k)` valid states (`dpTableStateCount_le`, `dpTableStateCount_costIsBigO`).
* Maintaining the memoized incremental-cost table `Δ(p, i)` via the `O(1)`-per-entry recurrence
  `Δ_{r}(p, i) = Δ_{r-1}(prev(p, r), i) + 1 / d(P_p, P_i)^s` yields an algorithm (`dpMemoRunM`)
  instrumented in `Cslib.Algorithms.Lean.TimeM ℕ` that computes the exact same subset and energy as
  `dpSelect` (`dpMemoRunM_ret_eq_dpSelect`) in time at most `4 * n ^ 2 * k`
  (`dpMemoRunM_time_le`), hence `O(n^2 k)` in `Cslib.CostIsBigO` (`dpMemoRunM_costIsBigO`).

## Cost model

Using `Cslib.Algorithms.Lean.TimeM ℕ`, we charge:
* `1` unit for each base-table cell initialization `DP(i, 1)` (`n` units) and pairwise cost
  `Δ₁(p, j)` (`n^2` units);
* `1` unit for each inner-loop predecessor evaluation `(r, i, p)` using an `O(1)` lookup into the
  memoized `Δ` table;
* `1` unit for each memoized `Δ_r(p, j)` table update (`O(1)` arithmetic from `Δ_{r-1}(prev, j)`);
* `1` unit for each endpoint scan `i ∈ {k - 1, ..., n - 1}` in the final selection loop.

## Main definitions

* `MemoEntry`, `MemoLayerState`: memoized DP row and incremental-cost table state.
* `dpMemoRunM`: instrumented `TimeM ℕ` memoized DP algorithm matching Algorithms 1 and 2.
* `dpTableStateCount`: exact number of valid DP states `(i, r)` with `1 ≤ r ≤ k` and `r - 1 ≤ i`.

## Main results

* `dpMemoRunM_ret_eq_dpSelect`: the memoized algorithm produces the exact same output as `dpSelect`.
* `dpMemoRunM_time_le`: for all `n, k : ℕ`, `(dpMemoRunM P s k).time ≤ 4 * n ^ 2 * k`.
* `dpMemoRunM_costIsBigO`: worst-case running time is `O(n^2 k)` via `Cslib.CostIsBigO`.
* `dpTableStateCount_le`, `dpTableStateCount_costIsBigO`: DP table size is at most `n * k`,
  hence `O(n k)`.
-/

public section

namespace Papers.arxiv_2502_01163

open Cslib.Algorithms.Lean

/-! ### Monadic timing combinators over `Cslib.Algorithms.Lean.TimeM` -/

section TimingCombinators

/-- Monadic left fold in `TimeM ℕ`, charging `c` units of time per list element. -/
def foldlTickM {α β : Type*} (step : β → α → β) (c : ℕ) :
    β → List α → TimeM ℕ β
  | acc, [] => pure acc
  | acc, a :: as => do
      TimeM.tick c
      foldlTickM step c (step acc a) as

/-- The return value of `foldlTickM` is the pure `List.foldl`. -/
@[simp]
theorem ret_foldlTickM {α β : Type*} (step : β → α → β) (c : ℕ) (acc : β) (l : List α) :
    (foldlTickM step c acc l).ret = l.foldl step acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a as ih =>
      simp only [foldlTickM, TimeM.ret_bind, List.foldl_cons]
      exact ih (step acc a)

/-- The time cost of `foldlTickM` is `c * l.length`. -/
@[simp]
theorem time_foldlTickM {α β : Type*} (step : β → α → β) (c : ℕ) (acc : β) (l : List α) :
    (foldlTickM step c acc l).time = c * l.length := by
  induction l generalizing acc with
  | nil => simp [foldlTickM]
  | cons a as ih =>
      simp only [foldlTickM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      rw [ih (step acc a)]
      ring

/-- Sequentially evaluates a list of `TimeM ℕ` computations, accumulating their return values
and summing their time costs. -/
def sequenceListM {α : Type*} : List (TimeM ℕ α) → TimeM ℕ (List α)
  | [] => pure []
  | m :: ms => do
      let x ← m
      let xs ← sequenceListM ms
      pure (x :: xs)

/-- The return value of `sequenceListM` is `l.map TimeM.ret`. -/
@[simp]
theorem ret_sequenceListM {α : Type*} (l : List (TimeM ℕ α)) :
    (sequenceListM l).ret = l.map TimeM.ret := by
  induction l with
  | nil => rfl
  | cons m ms ih =>
      simp only [sequenceListM, TimeM.ret_bind, TimeM.ret_pure, List.map_cons, ih]

/-- The time cost of `sequenceListM` is the sum of the individual time costs. -/
@[simp]
theorem time_sequenceListM {α : Type*} (l : List (TimeM ℕ α)) :
    (sequenceListM l).time = (l.map TimeM.time).sum := by
  induction l with
  | nil => simp [sequenceListM]
  | cons m ms ih =>
      simp only [sequenceListM, TimeM.time_bind, TimeM.time_pure, add_zero, List.map_cons,
        List.sum_cons, ih]

/-- Builds a table `Fin n → α` by sequentially evaluating `f i` for every `i ∈ List.finRange n`
inside `TimeM ℕ`. -/
def tabulateFinM {n : ℕ} {α : Type*} (f : Fin n → TimeM ℕ α) : TimeM ℕ (Fin n → α) := do
  let xs ← sequenceListM ((List.finRange n).map f)
  pure (fun i ↦ (xs[i.1]?).getD (f i).ret)

/-- `tabulateFinM` returns the exact function `fun i ↦ (f i).ret`. -/
@[simp]
theorem ret_tabulateFinM {n : ℕ} {α : Type*} (f : Fin n → TimeM ℕ α) :
    (tabulateFinM f).ret = fun i ↦ (f i).ret := by
  funext i
  simp only [tabulateFinM, TimeM.ret_bind, TimeM.ret_pure, ret_sequenceListM, List.map_map]
  rw [List.getElem?_eq_getElem (by simp)]
  simp

/-- The time cost of `tabulateFinM` is the sum of `(f i).time` over `List.finRange n`. -/
@[simp]
theorem time_tabulateFinM {n : ℕ} {α : Type*} (f : Fin n → TimeM ℕ α) :
    (tabulateFinM f).time = ((List.finRange n).map (fun i ↦ (f i).time)).sum := by
  simp [tabulateFinM, List.map_map, Function.comp_def]

/-- Uniform upper bound on the time cost of `tabulateFinM`. -/
theorem time_tabulateFinM_le {n B : ℕ} {α : Type*} (f : Fin n → TimeM ℕ α)
    (hf : ∀ i : Fin n, (f i).time ≤ B) :
    (tabulateFinM f).time ≤ n * B := by
  rw [time_tabulateFinM]
  calc
    ((List.finRange n).map (fun i ↦ (f i).time)).sum
        ≤ ((List.finRange n).map (fun _ ↦ B)).sum := by
          have hgen : ∀ (l : List (Fin n)),
              (l.map (fun i ↦ (f i).time)).sum ≤ (l.map (fun _ ↦ B)).sum := by
            intro l
            induction l with
            | nil => simp
            | cons a as ih =>
                simp only [List.map_cons, List.sum_cons]
                exact Nat.add_le_add (hf a) ih
          exact hgen (List.finRange n)
    _ = n * B := by
          simp [List.sum_replicate, smul_eq_mul]

end TimingCombinators

/-! ### Memoized DP algorithm in `TimeM ℕ` -/

section MemoizedDP

/-- A memoized DP table entry recording both the `DPEntry n` and the chosen predecessor index
`p` (`none` at the base layer `r = 1`), enabling `O(1)` updates to the `Δ` table. -/
@[ext]
structure MemoEntry (n : ℕ) where
  /-- The DP energy and subset entry `(DP(i, r), S(i, r))`. -/
  entry : DPEntry n
  /-- The predecessor index `p` from which `S(i, r) = S(p, r - 1) ∪ {i}` was formed. -/
  pred : Option (Fin n)

/-- State maintained across layers of the memoized DP algorithm: the current row `DP(·, r)` and
the precomputed incremental cost table `delta p j = Δ(S(p, r), j)`. -/
structure MemoLayerState (n : ℕ) where
  /-- The current DP row `DP(·, r)` together with predecessor pointers. -/
  row : Fin n → Option (MemoEntry n)
  /-- The memoized incremental cost table `Δ(S(p, r), j)`. -/
  delta : Fin n → Fin n → ℝ

/-- Strict-improvement update on `Option (MemoEntry n)`, identical to `updateBest` on `.entry`. -/
noncomputable def updateBestMemo {n : ℕ} (best : Option (MemoEntry n)) (cand : MemoEntry n) :
    Option (MemoEntry n) :=
  match best with
  | none => some cand
  | some cur => if cand.entry.energy < cur.entry.energy then some cand else some cur

/-- Projecting `updateBestMemo` to `.entry` coincides with `updateBest`. -/
theorem map_entry_updateBestMemo {n : ℕ} (best : Option (MemoEntry n)) (cand : MemoEntry n) :
    (updateBestMemo best cand).map MemoEntry.entry =
      updateBest (best.map MemoEntry.entry) cand.entry := by
  cases best with
  | none => simp [updateBestMemo]
  | some cur =>
      simp only [updateBestMemo, Option.map_some]
      by_cases hlt : cand.entry.energy < cur.entry.energy
      · simp [hlt, updateBest_some_of_lt hlt]
      · simp [hlt, updateBest_some_of_le (not_lt.mp hlt)]

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Base layer (`r = 1`) initialization of `DP(i, 1) = 0`, `S(i, 1) = {i}`, and
`Δ₁(p, j) = 1 / dist (P p) (P j) ^ s`, costing `n + n^2` ticks. -/
noncomputable def dpMemoInitM (P : Fin n → X) (s : ℝ) : TimeM ℕ (MemoLayerState n) := do
  let row ← tabulateFinM fun i : Fin n ↦ do
    TimeM.tick 1
    pure (some (⟨⟨0, {i}⟩, none⟩ : MemoEntry n))
  let delta ← tabulateFinM fun p : Fin n ↦
    tabulateFinM fun j : Fin n ↦ do
      TimeM.tick 1
      pure (1 / (dist (P p) (P j) ^ s))
  pure ⟨row, delta⟩

/-- One memoized DP transition step for state `(i, rPrev + 2)`, scanning `dpPredIndices n rPrev i`
and charging `1` tick per predecessor `p` (looking up `prev.delta p i` in `O(1)`). -/
noncomputable def dpMemoCellM (rPrev : ℕ) (prev : MemoLayerState n) (i : Fin n) :
    TimeM ℕ (Option (MemoEntry n)) :=
  foldlTickM
    (fun best p ↦
      match prev.row p with
      | none => best
      | some me =>
          updateBestMemo best
            ⟨⟨me.entry.energy + prev.delta p i, insert i me.entry.subset⟩, some p⟩)
    1 none (dpPredIndices n rPrev i)

/-- One full memoized DP layer transition from `rPrev + 1` to `rPrev + 2`:
first fills `newRow` using `prev.delta` (`≤ n^2` ticks), then updates `newDelta` in `O(1)` per
`(p, j)` pair via `prev.delta pPrev j + 1 / d(P_p, P_j)^s` (`n^2` ticks). -/
noncomputable def dpMemoLayerStepM (P : Fin n → X) (s : ℝ) (rPrev : ℕ)
    (prev : MemoLayerState n) : TimeM ℕ (MemoLayerState n) := do
  let newRow ← tabulateFinM fun i : Fin n ↦ dpMemoCellM rPrev prev i
  let newDelta ← tabulateFinM fun p : Fin n ↦
    tabulateFinM fun j : Fin n ↦ do
      TimeM.tick 1
      match newRow p with
      | some ⟨_, some pPrev⟩ => pure (prev.delta pPrev j + 1 / (dist (P p) (P j) ^ s))
      | _ => pure 0
  pure ⟨newRow, newDelta⟩

/-- Computes layer `m + 1` (`r = m + 1`) of the memoized DP algorithm in `TimeM ℕ`. -/
noncomputable def dpMemoStateM (P : Fin n → X) (s : ℝ) : ℕ → TimeM ℕ (MemoLayerState n)
  | 0 => dpMemoInitM P s
  | m + 1 => do
      let prev ← dpMemoStateM P s m
      dpMemoLayerStepM P s m prev

/-- Full memoized DP algorithm returning `min_{i = k - 1, ..., n - 1} DP(i, k)` and its subset,
instrumented in `TimeM ℕ` (`main.tex` Section 2.4). -/
noncomputable def dpMemoRunM (P : Fin n → X) (s : ℝ) : ℕ → TimeM ℕ (Option (DPEntry n))
  | 0 => pure none
  | k + 1 => do
      let st ← dpMemoStateM P s k
      foldlTickM
        (fun best i ↦ updateBestOpt best ((st.row i).map MemoEntry.entry))
        1 none (dpEndIndices n k)

/-! ### Correctness equivalence: `(dpMemoRunM P s k).ret = dpSelect P s k` -/

private lemma dpMemoCellM_ret_eq_dpStep (P : Fin n → X) (s : ℝ) (rPrev : ℕ)
    (prev : MemoLayerState n) (i : Fin n)
    (hdelta : ∀ p ∈ dpPredIndices n rPrev i, ∀ me : MemoEntry n,
      prev.row p = some me → prev.delta p i = rieszDelta P s me.entry.subset i) :
    ((dpMemoCellM rPrev prev i).ret).map MemoEntry.entry =
      dpStep P s rPrev (fun p ↦ (prev.row p).map MemoEntry.entry) i := by
  simp only [dpMemoCellM, ret_foldlTickM]
  have haux : ∀ (l : List (Fin n)) (init : Option (MemoEntry n)),
      (∀ p ∈ l, ∀ me : MemoEntry n,
        prev.row p = some me → prev.delta p i = rieszDelta P s me.entry.subset i) →
      (l.foldl
        (fun best p ↦
          match prev.row p with
          | none => best
          | some me =>
              updateBestMemo best
                ⟨⟨me.entry.energy + prev.delta p i, insert i me.entry.subset⟩, some p⟩)
        init).map MemoEntry.entry =
      l.foldl
        (fun best p ↦
          match (prev.row p).map MemoEntry.entry with
          | none => best
          | some e => updateBest best ⟨e.energy + rieszDelta P s e.subset i, insert i e.subset⟩)
        (init.map MemoEntry.entry) := by
    intro l
    induction l with
    | nil => intro init _; rfl
    | cons p ps ih =>
        intro init h
        simp only [List.foldl_cons]
        cases hrow : prev.row p with
        | none =>
            simp only [Option.map_none]
            exact ih init (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
        | some me =>
            simp only [Option.map_some]
            rw [ih _ (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)), map_entry_updateBestMemo]
            have hd := h p (List.mem_cons_self ..) me hrow
            rw [hd]
  rw [dpStep_eq_foldl]
  exact haux (dpPredIndices n rPrev i) none hdelta

private lemma dpMemoCellM_pred_spec (rPrev : ℕ) (prev : MemoLayerState n) (i : Fin n) :
    ∀ me : MemoEntry n, (dpMemoCellM rPrev prev i).ret = some me →
      ∃ p ∈ dpPredIndices n rPrev i, ∃ mep : MemoEntry n,
        prev.row p = some mep ∧
        me.pred = some p ∧
        me.entry.subset = insert i mep.entry.subset := by
  simp only [dpMemoCellM, ret_foldlTickM]
  suffices ∀ (l : List (Fin n)) (init : Option (MemoEntry n)),
      (∀ me : MemoEntry n, init = some me →
        ∃ p ∈ dpPredIndices n rPrev i, ∃ mep : MemoEntry n,
          prev.row p = some mep ∧ me.pred = some p ∧
          me.entry.subset = insert i mep.entry.subset) →
      (∀ p ∈ l, p ∈ dpPredIndices n rPrev i) →
      ∀ me : MemoEntry n,
        l.foldl
          (fun best p ↦
            match prev.row p with
            | none => best
            | some mep =>
                updateBestMemo best
                  ⟨⟨mep.entry.energy + prev.delta p i, insert i mep.entry.subset⟩, some p⟩)
          init = some me →
        ∃ p ∈ dpPredIndices n rPrev i, ∃ mep : MemoEntry n,
          prev.row p = some mep ∧ me.pred = some p ∧
          me.entry.subset = insert i mep.entry.subset from
    this (dpPredIndices n rPrev i) none (fun _ h ↦ nomatch h) (fun _ h ↦ h)
  intro l
  induction l with
  | nil =>
      intro init hinit _ me hme
      exact hinit me hme
  | cons p ps ih =>
      intro init hinit hl me hme
      simp only [List.foldl_cons] at hme
      refine ih _ ?_ (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) me hme
      intro cur hcur
      cases hrow : prev.row p with
      | none =>
          rw [hrow] at hcur
          exact hinit cur hcur
      | some mep =>
          rw [hrow] at hcur
          cases init with
          | none =>
              simp only [updateBestMemo, Option.some.injEq] at hcur
              subst hcur
              exact ⟨p, hl p (List.mem_cons_self ..), mep, hrow, rfl, rfl⟩
          | some old =>
              simp only [updateBestMemo] at hcur
              by_cases hlt :
                  (⟨⟨mep.entry.energy + prev.delta p i, insert i mep.entry.subset⟩,
                    some p⟩ : MemoEntry n).entry.energy < old.entry.energy
              · simp only [hlt, ↓reduceIte, Option.some.injEq] at hcur
                subst hcur
                exact ⟨p, hl p (List.mem_cons_self ..), mep, hrow, rfl, rfl⟩
              · simp only [hlt, ↓reduceIte, Option.some.injEq] at hcur
                subst hcur
                exact hinit old rfl

/-- Joint invariant for `dpMemoStateM`: at every layer `m`, the projected row equals
`dpTable P s (m + 1)` and the memoized `delta` table equals `rieszDelta` on all valid `(p, j)`
with `p < j`. -/
theorem dpMemoStateM_invariant (P : Fin n → X) (s : ℝ) :
    ∀ m : ℕ,
      (∀ i : Fin n, ((dpMemoStateM P s m).ret.row i).map MemoEntry.entry = dpTable P s (m + 1) i) ∧
      (∀ (p j : Fin n) (me : MemoEntry n),
        p < j → (dpMemoStateM P s m).ret.row p = some me →
          (dpMemoStateM P s m).ret.delta p j = rieszDelta P s me.entry.subset j)
  | 0 => by
      constructor
      · intro i
        simp [dpMemoStateM, dpMemoInitM]
      · intro p j me _ hrow
        simp only [dpMemoStateM, dpMemoInitM, TimeM.ret_bind, TimeM.ret_pure, ret_tabulateFinM,
          Option.some.injEq] at hrow ⊢
        subst hrow
        simp [rieszDelta_singleton]
  | m + 1 => by
      obtain ⟨ih_row, ih_delta⟩ := dpMemoStateM_invariant P s m
      set prev := (dpMemoStateM P s m).ret
      have hrow_eq : ∀ i : Fin n,
          ((dpMemoStateM P s (m + 1)).ret.row i).map MemoEntry.entry = dpTable P s (m + 2) i := by
        intro i
        have hstep_ret :
            (dpMemoStateM P s (m + 1)).ret.row i = (dpMemoCellM m prev i).ret := by
          simp [dpMemoStateM, dpMemoLayerStepM, prev]
        rw [hstep_ret, dpMemoCellM_ret_eq_dpStep P s m prev i]
        · rw [dpTable_succ_succ]
          congr 1
          funext q
          exact ih_row q
        · intro p hp me hprow
          rw [mem_dpPredIndices_iff] at hp
          exact ih_delta p i me hp.2 hprow
      refine ⟨hrow_eq, fun p j me hpj hrow ↦ ?_⟩
      have hcell : (dpMemoCellM m prev p).ret = some me := by
        simpa [dpMemoStateM, dpMemoLayerStepM, prev] using hrow
      obtain ⟨pPrev, hpPrev_mem, mep, hmep_row, hpred_eq, hsub_eq⟩ :=
        dpMemoCellM_pred_spec m prev p me hcell
      rw [mem_dpPredIndices_iff] at hpPrev_mem
      have hdp_mep : dpTable P s (m + 1) pPrev = some mep.entry := by
        rw [← ih_row pPrev, hmep_row]
        rfl
      obtain ⟨eSpec, heSpec_eq, _, _, heSpec_le, _⟩ :=
        dpTable_spec P s m pPrev hpPrev_mem.1
      have he_eq : mep.entry = eSpec := Option.some.inj (hdp_mep.symm.trans heSpec_eq)
      have hp_notMem : p ∉ mep.entry.subset := by
        intro hp_in
        rw [he_eq] at hp_in
        exact not_le.mpr hpPrev_mem.2 (heSpec_le p hp_in)
      rcases me with ⟨me_e, me_p⟩
      simp only at hpred_eq hsub_eq
      subst hpred_eq
      have hdelta_ret :
          (dpMemoStateM P s (m + 1)).ret.delta p j =
            prev.delta pPrev j + 1 / (dist (P p) (P j) ^ s) := by
        simp [dpMemoStateM, dpMemoLayerStepM, prev, hcell]
      rw [hdelta_ret, hsub_eq, rieszDelta_insert P s hp_notMem,
        ih_delta pPrev j mep (lt_trans hpPrev_mem.2 hpj) hmep_row, add_comm]

/-- Equivalence theorem: the memoized `TimeM ℕ` DP algorithm computes the exact same result as
`dpSelect` (`main.tex` Algorithms 1 & 2 and Section 2.4). -/
theorem dpMemoRunM_ret_eq_dpSelect (P : Fin n → X) (s : ℝ) (k : ℕ) :
    (dpMemoRunM P s k).ret = dpSelect P s k := by
  cases k with
  | zero => simp [dpMemoRunM]
  | succ m =>
      simp only [dpMemoRunM, TimeM.ret_bind, ret_foldlTickM, dpSelect_succ]
      congr 1
      funext best i
      rw [(dpMemoStateM_invariant P s m).1 i]

/-! ### Exact and asymptotic `O(n^2 k)` time complexity & `O(n k)` table size -/

/-- Base layer initialization takes `n + n^2` time steps. -/
theorem time_dpMemoInitM (P : Fin n → X) (s : ℝ) :
    (dpMemoInitM P s).time = n + n ^ 2 := by
  have h1 : (tabulateFinM fun i : Fin n ↦ (do TimeM.tick 1; pure (some (⟨⟨0, {i}⟩, none⟩ :
      MemoEntry n)))).time = n := by
    simp [List.sum_replicate, smul_eq_mul]
  have h2 : (tabulateFinM fun p : Fin n ↦
      tabulateFinM fun j : Fin n ↦ (do TimeM.tick 1; pure (1 / (dist (P p) (P j) ^ s)))).time =
      n ^ 2 := by
    simp [List.sum_replicate, smul_eq_mul, sq]
  simp only [dpMemoInitM, TimeM.time_bind, TimeM.time_pure, add_zero]
  rw [h1, h2]

/-- Each memoized DP layer transition takes at most `2 * n^2` time steps. -/
theorem time_dpMemoLayerStepM_le (P : Fin n → X) (s : ℝ) (rPrev : ℕ)
    (prev : MemoLayerState n) :
    (dpMemoLayerStepM P s rPrev prev).time ≤ 2 * n ^ 2 := by
  simp only [dpMemoLayerStepM, TimeM.time_bind, TimeM.time_pure, add_zero]
  have hrow : (tabulateFinM fun i : Fin n ↦ dpMemoCellM rPrev prev i).time ≤ n * n := by
    refine time_tabulateFinM_le _ fun i ↦ ?_
    simpa [dpMemoCellM] using length_dpPredIndices_le n rPrev i
  have hdelta : (tabulateFinM fun p : Fin n ↦
      tabulateFinM fun j : Fin n ↦ (do
        TimeM.tick 1
        match (tabulateFinM fun i : Fin n ↦ dpMemoCellM rPrev prev i).ret p with
        | some ⟨_, some pPrev⟩ => pure (prev.delta pPrev j + 1 / (dist (P p) (P j) ^ s))
        | _ => pure 0)).time ≤ n * n := by
    refine time_tabulateFinM_le _ fun p ↦ ?_
    simpa [mul_one] using time_tabulateFinM_le (B := 1) (fun j : Fin n ↦ (do
      TimeM.tick 1
      match (tabulateFinM fun i : Fin n ↦ dpMemoCellM rPrev prev i).ret p with
      | some ⟨_, some pPrev⟩ => pure (prev.delta pPrev j + 1 / (dist (P p) (P j) ^ s))
      | _ => pure 0)) fun j ↦ by
      cases (tabulateFinM fun i : Fin n ↦ dpMemoCellM rPrev prev i).ret p with
      | none => simp
      | some me =>
          cases me with
          | mk _ pred =>
              cases pred with
              | none => simp
              | some _ => simp
  calc
    (tabulateFinM fun i : Fin n ↦ dpMemoCellM rPrev prev i).time +
        (tabulateFinM fun p : Fin n ↦
          tabulateFinM fun j : Fin n ↦ (do
            TimeM.tick 1
            match (tabulateFinM fun i : Fin n ↦ dpMemoCellM rPrev prev i).ret p with
            | some ⟨_, some pPrev⟩ => pure (prev.delta pPrev j + 1 / (dist (P p) (P j) ^ s))
            | _ => pure 0)).time
        ≤ n * n + n * n := Nat.add_le_add hrow hdelta
    _ = 2 * n ^ 2 := by ring

/-- Exact non-asymptotic time bound for `dpMemoStateM P s m`: at most `n + n^2 + 2 * n^2 * m`. -/
theorem time_dpMemoStateM_le (P : Fin n → X) (s : ℝ) (m : ℕ) :
    (dpMemoStateM P s m).time ≤ n + n ^ 2 + 2 * n ^ 2 * m := by
  induction m with
  | zero =>
      simp [dpMemoStateM, time_dpMemoInitM]
  | succ m ih =>
      simp only [dpMemoStateM, TimeM.time_bind]
      have hstep := time_dpMemoLayerStepM_le P s m (dpMemoStateM P s m).ret
      calc
        (dpMemoStateM P s m).time + (dpMemoLayerStepM P s m (dpMemoStateM P s m).ret).time
            ≤ (n + n ^ 2 + 2 * n ^ 2 * m) + 2 * n ^ 2 := Nat.add_le_add ih hstep
        _ = n + n ^ 2 + 2 * n ^ 2 * (m + 1) := by ring

/-- Concrete `O(n^2 k)` time complexity bound (`main.tex` Abstract & Section 2.4):
for all `n, k : ℕ`, the memoized DP algorithm executes in at most `4 * n^2 * k` elementary
operations. -/
theorem dpMemoRunM_time_le (P : Fin n → X) (s : ℝ) (k : ℕ) :
    (dpMemoRunM P s k).time ≤ 4 * n ^ 2 * k := by
  cases k with
  | zero => simp [dpMemoRunM]
  | succ m =>
      simp only [dpMemoRunM, TimeM.time_bind, time_foldlTickM, one_mul]
      have hst := time_dpMemoStateM_le P s m
      have hend := length_dpEndIndices_le n m
      have hlin : n ≤ n ^ 2 := by
        rw [sq]
        exact Nat.le_mul_self n
      have hsum : (dpMemoStateM P s m).time + (dpEndIndices n m).length ≤
          2 * n + n ^ 2 + 2 * n ^ 2 * m := by
        linarith
      calc
        (dpMemoStateM P s m).time + (dpEndIndices n m).length
            ≤ 2 * n + n ^ 2 + 2 * n ^ 2 * m := hsum
        _ ≤ 2 * n ^ 2 + n ^ 2 + 2 * n ^ 2 * m := by linarith
        _ ≤ 4 * n ^ 2 * (m + 1) := by nlinarith

end MemoizedDP

section AsymptoticBounds

/-- An input instance for the Riesz `s`-energy DP algorithm packaged for multivariate asymptotic
cost specification in `Cslib.CostIsBigO`. -/
structure DPInstance (X : Type*) [PseudoMetricSpace X] where
  /-- Number of input points `n`. -/
  n : ℕ
  /-- Target subset size `k`. -/
  k : ℕ
  /-- Ordered input point sequence `P : Fin n → X`. -/
  points : Fin n → X
  /-- Riesz exponent `s`. -/
  s : ℝ

/-- Asymptotic `O(n^2 k)` running-time bound (`main.tex` Abstract & Section 2.4) expressed via
`Cslib.CostIsBigO` over `Filter.atTop` on `ℕ × ℕ`. -/
theorem dpMemoRunM_costIsBigO (X : Type*) [PseudoMetricSpace X] :
    Cslib.CostIsBigO (Filter.atTop : Filter (ℕ × ℕ))
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ))
      (fun inst : DPInstance X ↦ (inst.n, inst.k))
      (fun inst : DPInstance X ↦ (dpMemoRunM inst.points inst.s inst.k).time) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun p : ℕ × ℕ ↦ 4 * p.1 ^ 2 * p.2) ?_ ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hab.1 2)) hab.2
  · refine Asymptotics.IsBigO.of_bound 4 ?_
    filter_upwards with p
    have hnonneg : (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnonneg]
    push_cast
    linarith
  · intro inst
    exact dpMemoRunM_time_le inst.points inst.s inst.k

/-- Exact number of reachable DP states `(i, r)` with `1 ≤ r ≤ k` and `r - 1 ≤ i < n`
(`main.tex` Section 2.4). -/
def dpTableStateCount (n k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range k, (dpEndIndices n r).length

/-- The DP table contains at most `n * k` valid states (`main.tex` Section 2.4). -/
theorem dpTableStateCount_le (n k : ℕ) :
    dpTableStateCount n k ≤ n * k := by
  unfold dpTableStateCount
  calc
    ∑ r ∈ Finset.range k, (dpEndIndices n r).length
        ≤ ∑ _r ∈ Finset.range k, n :=
          Finset.sum_le_sum fun r _ ↦ length_dpEndIndices_le n r
    _ = n * k := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- Asymptotic `O(n k)` DP table size bound (`main.tex` Section 2.4) expressed via
`Cslib.CostIsBigO`. -/
theorem dpTableStateCount_costIsBigO :
    Cslib.CostIsBigO (Filter.atTop : Filter (ℕ × ℕ))
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ))
      (fun p : ℕ × ℕ ↦ p)
      (fun p : ℕ × ℕ ↦ dpTableStateCount p.1 p.2) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun p : ℕ × ℕ ↦ p.1 * p.2) ?_ ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul hab.1 hab.2
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with p
    have hnonneg : (0 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnonneg]
    push_cast
    linarith
  · intro p
    exact dpTableStateCount_le p.1 p.2

end AsymptoticBounds

end Papers.arxiv_2502_01163

end
