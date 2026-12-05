module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2505_02373.PiecewiseLinear

/-!
# Amortized $O(1)$ Functional Deque in `TimeM ℕ`

This module provides a two-list functional deque `Deque α` with verified amortized $O(1)$
time bounds in `Cslib.Algorithms.Lean.TimeM` via the potential function
`pot d = 3 * |fLen - bLen| + 12 * (fLen + bLen)`. It is used by the linear-time fixed-altitude
guard algorithm (**Lemma 9**) and by the linear-time bijective altitude terrain cover half-plane
envelope algorithm (**Lemma 19**).

## Main definitions

- `Papers.arxiv_2505_02373.Deque`: two-list deque storing cached lengths.
- `Papers.arxiv_2505_02373.Deque.pushBackM`, `popFrontM`, `popBackM`, `peekFrontM`,
  `peekFront2M`, `peekBack2M`: deque operations in `TimeM ℕ`.

## Main results

- Exact list-model correctness (`toList` equations) and amortized potential bounds for all deque
  operations: `pushBackM` adds `≤ 16` to `time + pot`, peeks add `≤ 8`, and `popFrontM` /
  `popBackM` release `≥ 8` potential whenever the deque is non-empty.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### Linear-time `splitAt` and `append` helpers in `TimeM ℕ` -/

/-- Split a list at index `k` in `TimeM ℕ`, charging at most `k + 1` ticks. -/
def listSplitAtM {α : Type*} : ℕ → List α → TimeM ℕ (List α × List α)
  | 0, xs => pure ([], xs)
  | _, [] => pure ([], [])
  | k + 1, x :: xs => do
    ✓
    let (l, r) ← listSplitAtM k xs
    pure (x :: l, r)

/-- Exact specification of `listSplitAtM`: `l ++ r = xs` and `l.length = min k xs.length`. -/
theorem listSplitAtM_spec {α : Type*} (k : ℕ) (xs : List α) :
    ⟪listSplitAtM k xs⟫.1 ++ ⟪listSplitAtM k xs⟫.2 = xs ∧
    ⟪listSplitAtM k xs⟫.1.length = min k xs.length ∧
    ⟪listSplitAtM k xs⟫.2.length = xs.length - k := by
  induction k generalizing xs with
  | zero => simp [listSplitAtM]
  | succ k ih =>
    cases xs with
    | nil => simp [listSplitAtM]
    | cons x xs =>
      simp only [listSplitAtM, ret_bind, ret_pure]
      have ⟨happ, hlen1, hlen2⟩ := ih xs
      refine ⟨by simpa using happ, ?_, ?_⟩
      · simp only [List.length_cons, hlen1]
        omega
      · simp only [List.length_cons, hlen2]
        omega

/-- Running time of `listSplitAtM` is at most `k`. -/
theorem listSplitAtM_time {α : Type*} (k : ℕ) (xs : List α) :
    (listSplitAtM k xs).time ≤ k := by
  induction k generalizing xs with
  | zero => simp [listSplitAtM]
  | succ k ih =>
    cases xs with
    | nil => simp [listSplitAtM]
    | cons x xs =>
      simp only [listSplitAtM, time_bind, time_tick, time_pure]
      have h := ih xs
      omega

/-- Append two lists in `TimeM ℕ`, charging `xs.length` ticks. -/
def listAppendM {α : Type*} : List α → List α → TimeM ℕ (List α)
  | [], ys => pure ys
  | x :: xs, ys => do
    ✓
    let rest ← listAppendM xs ys
    pure (x :: rest)

/-- `listAppendM` returns `xs ++ ys`. -/
theorem listAppendM_ret {α : Type*} (xs ys : List α) :
    ⟪listAppendM xs ys⟫ = xs ++ ys := by
  induction xs with
  | nil => simp [listAppendM]
  | cons x xs ih => simp [listAppendM, ih]

/-- `listAppendM` takes `xs.length` ticks. -/
theorem listAppendM_time {α : Type*} (xs ys : List α) :
    (listAppendM xs ys).time = xs.length := by
  induction xs with
  | nil => simp [listAppendM]
  | cons x xs ih =>
    simp only [listAppendM, time_bind, time_tick, time_pure, ih, List.length_cons]
    omega

/-! ### Two-list functional deque with amortized potential -/

/-- Two-list functional deque storing `front` (left-to-right), `back` (right-to-left),
and their cached lengths. -/
@[ext]
structure Deque (α : Type*) where
  /-- Prefix elements from left to right. -/
  front : List α
  /-- Suffix elements in reverse (from right to left). -/
  back : List α
  /-- Cached length of `front`. -/
  fLen : ℕ
  /-- Cached length of `back`. -/
  bLen : ℕ

namespace Deque

/-- Logical left-to-right list of elements in the deque. -/
def toList {α : Type*} (d : Deque α) : List α :=
  d.front ++ d.back.reverse

/-- Length-cache validity invariant for `Deque`. -/
def Valid {α : Type*} (d : Deque α) : Prop :=
  d.fLen = d.front.length ∧ d.bLen = d.back.length

/-- Empty deque. -/
def empty {α : Type*} : Deque α :=
  ⟨[], [], 0, 0⟩

/-- Empty deque is valid. -/
theorem empty_valid {α : Type*} : (Deque.empty : Deque α).Valid := ⟨rfl, rfl⟩

/-- Logical list of `empty` is `[]`. -/
theorem empty_toList {α : Type*} : (Deque.empty : Deque α).toList = [] := by rfl

/-- Amortized potential function: `3 * |fLen - bLen| + 12 * (fLen + bLen)`. -/
def pot {α : Type*} (d : Deque α) : ℕ :=
  3 * ((d.fLen - d.bLen) + (d.bLen - d.fLen)) + 12 * (d.fLen + d.bLen)

/-- Potential of `empty` is `0`. -/
theorem empty_pot {α : Type*} : (Deque.empty : Deque α).pot = 0 := by rfl

/-- Total length of a valid deque equals `d.fLen + d.bLen`. -/
theorem toList_length {α : Type*} {d : Deque α} (hv : d.Valid) :
    d.toList.length = d.fLen + d.bLen := by
  unfold toList
  rw [List.length_append, List.length_reverse, hv.1, hv.2]

/-- Rebalance the front when `fLen ≤ 1` and `6 ≤ bLen` by moving half of `back` to `front`. -/
def rebalanceFrontM {α : Type*} (d : Deque α) : TimeM ℕ (Deque α) :=
  if d.fLen ≤ 1 ∧ 6 ≤ d.bLen then do
    let k := d.bLen / 2
    let (b₁, b₂) ← listSplitAtM k d.back
    let b₂rev ← listReverseM b₂
    let f' ← listAppendM d.front b₂rev
    pure ⟨f', b₁, d.fLen + (d.bLen - k), k⟩
  else
    pure d

/-- `rebalanceFrontM` preserves validity and `toList`, and guarantees `2 ≤ fLen` or `bLen ≤ 5`. -/
theorem rebalanceFrontM_spec {α : Type*} {d : Deque α} (hv : d.Valid) :
    ⟪d.rebalanceFrontM⟫.Valid ∧
    ⟪d.rebalanceFrontM⟫.toList = d.toList ∧
    (2 ≤ ⟪d.rebalanceFrontM⟫.fLen ∨ ⟪d.rebalanceFrontM⟫.bLen ≤ 5) := by
  unfold rebalanceFrontM
  split_ifs with h
  · simp only [ret_bind, ret_pure, listReverseM_ret, listAppendM_ret]
    set k := d.bLen / 2
    have ⟨happ, hlen1, hlen2⟩ := listSplitAtM_spec k d.back
    refine ⟨⟨?_, ?_⟩, ?_, Or.inl (by omega)⟩
    · simp only [List.length_append, List.length_reverse, hlen2, hv.1, hv.2]
    · simp only [hlen1, ← hv.2]
      omega
    · unfold toList
      simp only [List.append_assoc, ← List.reverse_append, happ]
  · simp only [ret_pure]
    exact ⟨hv, trivial, by omega⟩

/-- `rebalanceFrontM` pays for its own ticks out of potential: `time + new pot ≤ old pot`. -/
theorem rebalanceFrontM_pot {α : Type*} {d : Deque α} (hv : d.Valid) :
    d.rebalanceFrontM.time + ⟪d.rebalanceFrontM⟫.pot ≤ d.pot := by
  unfold rebalanceFrontM
  split_ifs with h
  · simp only [time_bind, time_pure, ret_bind, ret_pure, listReverseM_time, listReverseM_ret,
      listAppendM_time, pot]
    set k := d.bLen / 2
    have hk : k = d.bLen / 2 := rfl
    have hst := listSplitAtM_time k d.back
    have ⟨_, _, hlen2⟩ := listSplitAtM_spec k d.back
    have hf := hv.1
    have hb := hv.2
    omega
  · simp only [time_pure, ret_pure, zero_add, le_rfl]

/-- Rebalance the back when `bLen ≤ 1` and `6 ≤ fLen` by moving half of `front` to `back`. -/
def rebalanceBackM {α : Type*} (d : Deque α) : TimeM ℕ (Deque α) :=
  if d.bLen ≤ 1 ∧ 6 ≤ d.fLen then do
    let k := d.fLen / 2
    let (f₁, f₂) ← listSplitAtM k d.front
    let f₂rev ← listReverseM f₂
    let b' ← listAppendM d.back f₂rev
    pure ⟨f₁, b', k, d.bLen + (d.fLen - k)⟩
  else
    pure d

/-- `rebalanceBackM` preserves validity and `toList`, and guarantees `2 ≤ bLen` or `fLen ≤ 5`. -/
theorem rebalanceBackM_spec {α : Type*} {d : Deque α} (hv : d.Valid) :
    ⟪d.rebalanceBackM⟫.Valid ∧
    ⟪d.rebalanceBackM⟫.toList = d.toList ∧
    (2 ≤ ⟪d.rebalanceBackM⟫.bLen ∨ ⟪d.rebalanceBackM⟫.fLen ≤ 5) := by
  unfold rebalanceBackM
  split_ifs with h
  · simp only [ret_bind, ret_pure, listReverseM_ret, listAppendM_ret]
    set k := d.fLen / 2
    have ⟨happ, hlen1, hlen2⟩ := listSplitAtM_spec k d.front
    refine ⟨⟨?_, ?_⟩, ?_, Or.inl (by omega)⟩
    · simp only [hlen1, ← hv.1]
      omega
    · simp only [List.length_append, List.length_reverse, hlen2, hv.1, hv.2]
    · unfold toList
      simp only [List.reverse_append, List.reverse_reverse, ← List.append_assoc, happ]
  · simp only [ret_pure]
    exact ⟨hv, trivial, by omega⟩

/-- `rebalanceBackM` pays for its own ticks out of potential: `time + new pot ≤ old pot`. -/
theorem rebalanceBackM_pot {α : Type*} {d : Deque α} (hv : d.Valid) :
    d.rebalanceBackM.time + ⟪d.rebalanceBackM⟫.pot ≤ d.pot := by
  unfold rebalanceBackM
  split_ifs with h
  · simp only [time_bind, time_pure, ret_bind, ret_pure, listReverseM_time, listReverseM_ret,
      listAppendM_time, pot]
    set k := d.fLen / 2
    have hk : k = d.fLen / 2 := rfl
    have hst := listSplitAtM_time k d.front
    have ⟨_, _, hlen2⟩ := listSplitAtM_spec k d.front
    have hf := hv.1
    have hb := hv.2
    omega
  · simp only [time_pure, ret_pure, zero_add, le_rfl]

/-- Push an element to the right (back) end of the deque in $O(1)$ amortized time. -/
def pushBackM {α : Type*} (x : α) (d : Deque α) : TimeM ℕ (Deque α) := do
  ✓
  pure ⟨d.front, x :: d.back, d.fLen, d.bLen + 1⟩

/-- `pushBackM` preserves validity and appends `[x]` to `toList`. -/
theorem pushBackM_spec {α : Type*} (x : α) {d : Deque α} (hv : d.Valid) :
    ⟪d.pushBackM x⟫.Valid ∧ ⟪d.pushBackM x⟫.toList = d.toList ++ [x] := by
  unfold pushBackM toList
  simp only [ret_bind, ret_pure, List.reverse_cons, List.append_assoc]
  exact ⟨⟨hv.1, by simp [hv.2]⟩, trivial⟩

/-- Amortized potential bound for `pushBackM`: `time + new pot ≤ old pot + 16`. -/
theorem pushBackM_pot {α : Type*} (x : α) (d : Deque α) :
    (d.pushBackM x).time + ⟪d.pushBackM x⟫.pot ≤ d.pot + 16 := by
  unfold pushBackM pot
  simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure]
  omega

/-- Peek the leftmost element of the deque, returning `(d.toList.head?, d')`. -/
def peekFrontM {α : Type*} (d : Deque α) : TimeM ℕ (Option α × Deque α) := do
  let d' ← d.rebalanceFrontM
  match d'.front with
  | x :: _ =>
    ✓
    pure (some x, d')
  | [] =>
    let rev ← listReverseM d'.back
    match rev with
    | [] => pure (none, d')
    | x :: _ =>
      ✓
      pure (some x, d')

/-- Exact specification of `peekFrontM`. -/
theorem peekFrontM_spec {α : Type*} {d : Deque α} (hv : d.Valid) :
    ⟪d.peekFrontM⟫.2.Valid ∧
    ⟪d.peekFrontM⟫.2.toList = d.toList ∧
    ⟪d.peekFrontM⟫.1 = d.toList.head? := by
  unfold peekFrontM
  have ⟨hv', hlist, _⟩ := d.rebalanceFrontM_spec hv
  simp only [ret_bind]
  set d' := ⟪d.rebalanceFrontM⟫
  cases hf : d'.front with
  | cons x rest =>
    simp only [ret_bind, ret_pure]
    refine ⟨hv', hlist, ?_⟩
    rw [← hlist, toList, hf]
    rfl
  | nil =>
    simp only [ret_bind, listReverseM_ret]
    cases hr : d'.back.reverse with
    | nil =>
      simp only [ret_pure]
      refine ⟨hv', hlist, ?_⟩
      rw [← hlist, toList, hf, hr]
      rfl
    | cons x rest =>
      simp only [ret_bind, ret_pure]
      refine ⟨hv', hlist, ?_⟩
      rw [← hlist, toList, hf, hr]
      rfl

/-- Amortized potential bound for `peekFrontM`: `time + new pot ≤ old pot + 6`. -/
theorem peekFrontM_pot {α : Type*} {d : Deque α} (hv : d.Valid) :
    d.peekFrontM.time + ⟪d.peekFrontM⟫.2.pot ≤ d.pot + 6 := by
  unfold peekFrontM
  have ⟨hv', _, hbal⟩ := d.rebalanceFrontM_spec hv
  have hpot := d.rebalanceFrontM_pot hv
  simp only [time_bind, ret_bind]
  set d' := ⟪d.rebalanceFrontM⟫
  cases hf : d'.front with
  | cons x rest =>
    simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure]
    omega
  | nil =>
    have hf0 : d'.fLen = 0 := by rw [hv'.1, hf]; rfl
    have hb5 : d'.bLen ≤ 5 := by omega
    simp only [time_bind, ret_bind, listReverseM_time, listReverseM_ret]
    cases hr : d'.back.reverse with
    | nil =>
      simp only [time_pure, ret_pure]
      rw [← hv'.2]
      omega
    | cons x rest =>
      simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure]
      rw [← hv'.2]
      omega

/-- Peek the first two elements `(c₀, c₁)` from the left end of the deque. -/
def peekFront2M {α : Type*} (d : Deque α) : TimeM ℕ (Option (α × α) × Deque α) := do
  let d' ← d.rebalanceFrontM
  match d'.front with
  | a :: b :: _ =>
    ✓
    pure (some (a, b), d')
  | _ =>
    let rev ← listReverseM d'.back
    let all ← listAppendM d'.front rev
    match all with
    | a :: b :: _ =>
      ✓
      pure (some (a, b), d')
    | _ => pure (none, d')

/-- Exact specification of `peekFront2M`. -/
theorem peekFront2M_spec {α : Type*} {d : Deque α} (hv : d.Valid) :
    ⟪d.peekFront2M⟫.2.Valid ∧
    ⟪d.peekFront2M⟫.2.toList = d.toList ∧
    ⟪d.peekFront2M⟫.1 = (match d.toList with | a :: b :: _ => some (a, b) | _ => none) := by
  unfold peekFront2M
  have ⟨hv', hlist, _⟩ := d.rebalanceFrontM_spec hv
  simp only [ret_bind]
  set d' := ⟪d.rebalanceFrontM⟫
  cases hf : d'.front with
  | nil =>
    simp only [ret_bind, listReverseM_ret, listAppendM_ret]
    have hall : d'.front ++ d'.back.reverse = d.toList := by rw [← hlist, toList]
    rw [hf] at hall
    simp only [List.nil_append] at hall
    cases hrev : d'.back.reverse with
    | nil =>
      rw [hrev] at hall
      simp [← hall, hv', hlist]
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hrev] at hall
        simp [← hall, hv', hlist]
      | cons b rest' =>
        rw [hrev] at hall
        simp [← hall, hv', hlist]
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [ret_bind, listReverseM_ret, listAppendM_ret]
      have hall : [a] ++ d'.back.reverse = d.toList := by rw [← hlist, toList, hf]
      cases hrev : d'.back.reverse with
      | nil =>
        rw [hrev] at hall
        simp [← hall, hv', hlist]
      | cons b rest' =>
        rw [hrev] at hall
        simp [← hall, hv', hlist]
    | cons b rest' =>
      simp only [ret_bind, ret_pure]
      refine ⟨hv', hlist, ?_⟩
      rw [← hlist, toList, hf]
      rfl

/-- Amortized potential bound for `peekFront2M`: `time + new pot ≤ old pot + 7`. -/
theorem peekFront2M_pot {α : Type*} {d : Deque α} (hv : d.Valid) :
    d.peekFront2M.time + ⟪d.peekFront2M⟫.2.pot ≤ d.pot + 7 := by
  unfold peekFront2M
  have ⟨hv', _, hbal⟩ := d.rebalanceFrontM_spec hv
  have hpot := d.rebalanceFrontM_pot hv
  simp only [time_bind, ret_bind]
  set d' := ⟪d.rebalanceFrontM⟫
  cases hf : d'.front with
  | nil =>
    have hf0 : d'.fLen = 0 := by rw [hv'.1, hf]; rfl
    have hb5 : d'.bLen ≤ 5 := by omega
    simp only [time_bind, ret_bind, listReverseM_time, listReverseM_ret, listAppendM_time,
      listAppendM_ret, List.length_nil, List.nil_append]
    cases hrev : d'.back.reverse with
    | nil =>
      simp only [time_pure, ret_pure]
      rw [← hv'.2]
      omega
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [time_pure, ret_pure]
        rw [← hv'.2]
        omega
      | cons b rest' =>
        simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure]
        rw [← hv'.2]
        omega
  | cons a rest =>
    cases rest with
    | nil =>
      have hf1 : d'.fLen = 1 := by rw [hv'.1, hf]; rfl
      have hb5 : d'.bLen ≤ 5 := by omega
      simp only [time_bind, ret_bind, listReverseM_time, listReverseM_ret, listAppendM_time,
        listAppendM_ret, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
      cases hrev : d'.back.reverse with
      | nil =>
        simp only [time_pure, ret_pure]
        rw [← hv'.2]
        omega
      | cons b rest' =>
        simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure]
        rw [← hv'.2]
        omega
    | cons b rest' =>
      simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure]
      omega

/-- Pop the leftmost element of the deque (`d.toList.tail`), releasing `≥ 8` potential when
`d.toList ≠ []`. -/
def popFrontM {α : Type*} (d : Deque α) : TimeM ℕ (Deque α) := do
  let d' ← d.rebalanceFrontM
  match d'.front with
  | _ :: rest =>
    ✓
    pure ⟨rest, d'.back, d'.fLen - 1, d'.bLen⟩
  | [] =>
    let rev ← listReverseM d'.back
    match rev with
    | [] => pure Deque.empty
    | _ :: rest =>
      ✓
      pure ⟨rest, [], d'.bLen - 1, 0⟩

/-- Exact specification of `popFrontM`. -/
theorem popFrontM_spec {α : Type*} {d : Deque α} (hv : d.Valid) :
    ⟪d.popFrontM⟫.Valid ∧ ⟪d.popFrontM⟫.toList = d.toList.tail := by
  unfold popFrontM
  have ⟨hv', hlist, _⟩ := d.rebalanceFrontM_spec hv
  simp only [ret_bind]
  set d' := ⟪d.rebalanceFrontM⟫
  cases hf : d'.front with
  | cons x rest =>
    simp only [ret_bind, ret_pure]
    refine ⟨⟨by rw [hv'.1, hf]; simp, hv'.2⟩, ?_⟩
    rw [← hlist]
    simp [toList, hf]
  | nil =>
    simp only [ret_bind, listReverseM_ret]
    cases hr : d'.back.reverse with
    | nil =>
      simp only [ret_pure]
      refine ⟨empty_valid, ?_⟩
      rw [← hlist]
      simp [toList, hf, hr, empty]
    | cons x rest =>
      simp only [ret_bind, ret_pure]
      have hlen : d'.bLen = rest.length + 1 := by
        have := congrArg List.length hr
        simp only [List.length_reverse, List.length_cons] at this
        have := hv'.2
        omega
      refine ⟨⟨by simp [hlen], rfl⟩, ?_⟩
      rw [← hlist]
      simp [toList, hf, hr]

/-- Amortized potential release of `popFrontM`: releases at least 8 units of potential when
`d.toList ≠ []` (and costs 0 when empty). -/
theorem popFrontM_pot {α : Type*} {d : Deque α} (hv : d.Valid) (hne : d.toList ≠ []) :
    d.popFrontM.time + ⟪d.popFrontM⟫.pot + 8 ≤ d.pot := by
  unfold popFrontM
  have ⟨hv', hlist, hbal⟩ := d.rebalanceFrontM_spec hv
  have hpot := d.rebalanceFrontM_pot hv
  simp only [time_bind, ret_bind]
  set d' := ⟪d.rebalanceFrontM⟫
  cases hf : d'.front with
  | cons x rest =>
    simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure, pot] at hpot ⊢
    have hfpos : 1 ≤ d'.fLen := by rw [hv'.1, hf]; simp
    omega
  | nil =>
    have hf0 : d'.fLen = 0 := by rw [hv'.1, hf]; rfl
    have hb5 : d'.bLen ≤ 5 := by omega
    simp only [time_bind, ret_bind, listReverseM_time, listReverseM_ret]
    cases hr : d'.back.reverse with
    | nil =>
      exfalso
      apply hne
      rw [← hlist, toList, hf, hr]
      rfl
    | cons x rest =>
      have hbpos : 1 ≤ d'.bLen := by
        have := congrArg List.length hr
        simp only [List.length_reverse, List.length_cons] at this
        have := hv'.2
        omega
      simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure, pot] at hpot ⊢
      rw [← hv'.2]
      omega

/-- Peek the last two elements `(c_{k-1}, c_k)` from the right end of the deque (in left-to-right
order). -/
def peekBack2M {α : Type*} (d : Deque α) : TimeM ℕ (Option (α × α) × Deque α) := do
  let d' ← d.rebalanceBackM
  match d'.back with
  | b :: a :: _ =>
    ✓
    pure (some (a, b), d')
  | _ =>
    let rev ← listReverseM d'.front
    let all ← listAppendM d'.back rev
    match all with
    | b :: a :: _ =>
      ✓
      pure (some (a, b), d')
    | _ => pure (none, d')

/-- Exact specification of `peekBack2M`. -/
theorem peekBack2M_spec {α : Type*} {d : Deque α} (hv : d.Valid) :
    ⟪d.peekBack2M⟫.2.Valid ∧
    ⟪d.peekBack2M⟫.2.toList = d.toList ∧
    ⟪d.peekBack2M⟫.1 =
      (match d.toList.reverse with | b :: a :: _ => some (a, b) | _ => none) := by
  unfold peekBack2M
  have ⟨hv', hlist, _⟩ := d.rebalanceBackM_spec hv
  simp only [ret_bind]
  set d' := ⟪d.rebalanceBackM⟫
  have hrev_toList : d.toList.reverse = d'.back ++ d'.front.reverse := by
    rw [← hlist, toList, List.reverse_append, List.reverse_reverse]
  cases hb : d'.back with
  | nil =>
    simp only [ret_bind, listReverseM_ret, listAppendM_ret]
    rw [hb, List.nil_append] at hrev_toList
    cases hrev : d'.front.reverse with
    | nil =>
      rw [hrev] at hrev_toList
      simp [hrev_toList, hv', hlist]
    | cons b rest =>
      cases rest with
      | nil =>
        rw [hrev] at hrev_toList
        simp [hrev_toList, hv', hlist]
      | cons a rest' =>
        rw [hrev] at hrev_toList
        simp [hrev_toList, hv', hlist]
  | cons b rest =>
    cases rest with
    | nil =>
      simp only [ret_bind, listReverseM_ret, listAppendM_ret]
      rw [hb] at hrev_toList
      cases hrev : d'.front.reverse with
      | nil =>
        rw [hrev] at hrev_toList
        simp [hrev_toList, hv', hlist]
      | cons a rest' =>
        rw [hrev] at hrev_toList
        simp [hrev_toList, hv', hlist]
    | cons a rest' =>
      simp only [ret_bind, ret_pure]
      refine ⟨hv', hlist, ?_⟩
      rw [hrev_toList, hb]
      rfl

/-- Amortized potential bound for `peekBack2M`: `time + new pot ≤ old pot + 7`. -/
theorem peekBack2M_pot {α : Type*} {d : Deque α} (hv : d.Valid) :
    d.peekBack2M.time + ⟪d.peekBack2M⟫.2.pot ≤ d.pot + 7 := by
  unfold peekBack2M
  have ⟨hv', _, hbal⟩ := d.rebalanceBackM_spec hv
  have hpot := d.rebalanceBackM_pot hv
  simp only [time_bind, ret_bind]
  set d' := ⟪d.rebalanceBackM⟫
  cases hb : d'.back with
  | nil =>
    have hb0 : d'.bLen = 0 := by rw [hv'.2, hb]; rfl
    have hf5 : d'.fLen ≤ 5 := by omega
    simp only [time_bind, ret_bind, listReverseM_time, listReverseM_ret, listAppendM_time,
      listAppendM_ret, List.length_nil, List.nil_append]
    cases hrev : d'.front.reverse with
    | nil =>
      simp only [time_pure, ret_pure]
      rw [← hv'.1]
      omega
    | cons b rest =>
      cases rest with
      | nil =>
        simp only [time_pure, ret_pure]
        rw [← hv'.1]
        omega
      | cons a rest' =>
        simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure]
        rw [← hv'.1]
        omega
  | cons b rest =>
    cases rest with
    | nil =>
      have hb1 : d'.bLen = 1 := by rw [hv'.2, hb]; rfl
      have hf5 : d'.fLen ≤ 5 := by omega
      simp only [time_bind, ret_bind, listReverseM_time, listReverseM_ret, listAppendM_time,
        listAppendM_ret, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
      cases hrev : d'.front.reverse with
      | nil =>
        simp only [time_pure, ret_pure]
        rw [← hv'.1]
        omega
      | cons a rest' =>
        simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure]
        rw [← hv'.1]
        omega
    | cons a rest' =>
      simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure]
      omega

/-- Pop the rightmost element of the deque (`d.toList.dropLast`), releasing `≥ 8` potential when
`d.toList ≠ []`. -/
def popBackM {α : Type*} (d : Deque α) : TimeM ℕ (Deque α) := do
  let d' ← d.rebalanceBackM
  match d'.back with
  | _ :: rest =>
    ✓
    pure ⟨d'.front, rest, d'.fLen, d'.bLen - 1⟩
  | [] =>
    let rev ← listReverseM d'.front
    match rev with
    | [] => pure Deque.empty
    | _ :: rest =>
      ✓
      pure ⟨[], rest, 0, d'.fLen - 1⟩

/-- Exact specification of `popBackM`. -/
theorem popBackM_spec {α : Type*} {d : Deque α} (hv : d.Valid) :
    ⟪d.popBackM⟫.Valid ∧ ⟪d.popBackM⟫.toList = d.toList.dropLast := by
  unfold popBackM
  have ⟨hv', hlist, _⟩ := d.rebalanceBackM_spec hv
  simp only [ret_bind]
  set d' := ⟪d.rebalanceBackM⟫
  cases hb : d'.back with
  | cons x rest =>
    simp only [ret_bind, ret_pure]
    refine ⟨⟨hv'.1, by rw [hv'.2, hb]; simp⟩, ?_⟩
    rw [← hlist]
    simp [toList, hb, List.reverse_cons, List.dropLast_append_of_ne_nil]
  | nil =>
    simp only [ret_bind, listReverseM_ret]
    cases hr : d'.front.reverse with
    | nil =>
      simp only [ret_pure]
      refine ⟨empty_valid, ?_⟩
      have hf0 : d'.front = [] := List.reverse_eq_nil_iff.mp hr
      rw [← hlist]
      simp [toList, hf0, hb, empty]
    | cons x rest =>
      simp only [ret_bind, ret_pure]
      have hlen : d'.fLen = rest.length + 1 := by
        have := congrArg List.length hr
        simp only [List.length_reverse, List.length_cons] at this
        have := hv'.1
        omega
      refine ⟨⟨rfl, by simp [hlen]⟩, ?_⟩
      have hfr : d'.front = rest.reverse ++ [x] := by
        have := congrArg List.reverse hr
        simpa using this
      rw [← hlist]
      simp [toList, hfr, hb]

/-- Amortized potential release of `popBackM`: releases at least 8 units of potential when
`d.toList ≠ []`. -/
theorem popBackM_pot {α : Type*} {d : Deque α} (hv : d.Valid) (hne : d.toList ≠ []) :
    d.popBackM.time + ⟪d.popBackM⟫.pot + 8 ≤ d.pot := by
  unfold popBackM
  have ⟨hv', hlist, hbal⟩ := d.rebalanceBackM_spec hv
  have hpot := d.rebalanceBackM_pot hv
  simp only [time_bind, ret_bind]
  set d' := ⟪d.rebalanceBackM⟫
  cases hb : d'.back with
  | cons x rest =>
    simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure, pot] at hpot ⊢
    have hbpos : 1 ≤ d'.bLen := by rw [hv'.2, hb]; simp
    omega
  | nil =>
    have hb0 : d'.bLen = 0 := by rw [hv'.2, hb]; rfl
    have hf5 : d'.fLen ≤ 5 := by omega
    simp only [time_bind, ret_bind, listReverseM_time, listReverseM_ret]
    cases hr : d'.front.reverse with
    | nil =>
      exfalso
      apply hne
      have hf0 : d'.front = [] := List.reverse_eq_nil_iff.mp hr
      rw [← hlist, toList, hf0, hb]
      rfl
    | cons x rest =>
      have hfpos : 1 ≤ d'.fLen := by
        have := congrArg List.length hr
        simp only [List.length_reverse, List.length_cons] at this
        have := hv'.1
        omega
      simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure, pot] at hpot ⊢
      rw [← hv'.1]
      omega

/-- Peek the rightmost element of the deque (`d.toList.getLast?`). -/
def peekBackM {α : Type*} (d : Deque α) : TimeM ℕ (Option α × Deque α) := do
  let d' ← d.rebalanceBackM
  match d'.back with
  | x :: _ =>
    ✓
    pure (some x, d')
  | [] =>
    let rev ← listReverseM d'.front
    match rev with
    | [] => pure (none, d')
    | x :: _ =>
      ✓
      pure (some x, d')

/-- Exact specification of `peekBackM`. -/
theorem peekBackM_spec {α : Type*} {d : Deque α} (hv : d.Valid) :
    ⟪d.peekBackM⟫.2.Valid ∧
    ⟪d.peekBackM⟫.2.toList = d.toList ∧
    ⟪d.peekBackM⟫.1 = d.toList.getLast? := by
  unfold peekBackM
  have ⟨hv', hlist, _⟩ := d.rebalanceBackM_spec hv
  simp only [ret_bind]
  set d' := ⟪d.rebalanceBackM⟫
  have hrev_toList : d.toList.reverse = d'.back ++ d'.front.reverse := by
    rw [← hlist, toList, List.reverse_append, List.reverse_reverse]
  cases hb : d'.back with
  | cons x rest =>
    simp only [ret_bind, ret_pure]
    refine ⟨hv', hlist, ?_⟩
    rw [← List.head?_reverse, hrev_toList, hb]
    rfl
  | nil =>
    simp only [ret_bind, listReverseM_ret]
    rw [hb, List.nil_append] at hrev_toList
    cases hr : d'.front.reverse with
    | nil =>
      simp only [ret_pure]
      refine ⟨hv', hlist, ?_⟩
      rw [← List.head?_reverse, hrev_toList, hr]
      rfl
    | cons x rest =>
      simp only [ret_bind, ret_pure]
      refine ⟨hv', hlist, ?_⟩
      rw [← List.head?_reverse, hrev_toList, hr]
      rfl

/-- Amortized potential bound for `peekBackM`: `time + new pot ≤ old pot + 6`. -/
theorem peekBackM_pot {α : Type*} {d : Deque α} (hv : d.Valid) :
    d.peekBackM.time + ⟪d.peekBackM⟫.2.pot ≤ d.pot + 6 := by
  unfold peekBackM
  have ⟨hv', _, hbal⟩ := d.rebalanceBackM_spec hv
  have hpot := d.rebalanceBackM_pot hv
  simp only [time_bind, ret_bind]
  set d' := ⟪d.rebalanceBackM⟫
  cases hb : d'.back with
  | cons x rest =>
    simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure]
    omega
  | nil =>
    have hb0 : d'.bLen = 0 := by rw [hv'.2, hb]; rfl
    have hf5 : d'.fLen ≤ 5 := by omega
    simp only [time_bind, ret_bind, listReverseM_time, listReverseM_ret]
    cases hr : d'.front.reverse with
    | nil =>
      simp only [time_pure, ret_pure]
      rw [← hv'.1]
      omega
    | cons x rest =>
      simp only [time_bind, time_tick, time_pure, ret_bind, ret_pure]
      rw [← hv'.1]
      omega

end Deque

end Papers.arxiv_2505_02373
