module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Mundhra, "An Explicit and Efficient
   $O(n^2)$-Time Algorithm for Sorting Sumsets", arXiv:2504.16393,
   https://arxiv.org/abs/2504.16393. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2504_16393.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 2: Structured $n$-Way Merge and $k$-Fold Sumset Sorting (`arXiv:2504.16393`)

Formalizes the binary tournament-tree $n$-way merge (`alg:kfold-merge`, `main.tex:915-938`),
Lemma `lem:structured-merge` (`main.tex:811-846`), and Theorem `thm:k-fold-sumset-sorting`
(`main.tex:228-235, 852-913`, under the paper's explicit fixed-$n$ Note `main.tex:944-946`), in
both `Cslib.FreeM (Cslib.Query.LEQuery α)` (exact comparison count) and
`Cslib.Algorithms.Lean.TimeM ℕ` (explicit operation-count time complexity).

## Main definitions

* `Papers.arxiv_2504_16393.TournamentTree`: binary tournament tree with `none` representing the
  $+\infty$ sentinel (`main.tex:838, 932`).
* `Papers.arxiv_2504_16393.tournamentMerge`, `tournamentMergeQuery`, `tournamentMergeTime`:
  $n$-way tournament-tree merge (`alg:kfold-merge`).
* `Papers.arxiv_2504_16393.translatedLists`: the $n$ translated copies
  $Z^{(i)}[j] = Z_{k-1}[j] + x_k^{(i)}$ (`main.tex:819`).
* `Papers.arxiv_2504_16393.kFoldSumsetSort`, `kFoldSumsetSortQuery`, `kFoldSumsetSortTime`:
  inductive $k$-fold sumset sorting by iterated tournament-tree merge.

## Main results

* `tournamentMerge_correct`, `tournamentMergeQuery_spec`, `tournamentMergeTime_spec`: exact
  correctness, $(n - 1) + M \lceil \log_2 n \rceil$ comparison bound, and
  $(2n + 1) + M(2 \lceil \log_2 n \rceil + 2)$ time bound for merging $n$ sorted lists of total
  length $M$.
* `structured_merge_uniform` and `structured_merge_fixed_n` (`lem:structured-merge`,
  `main.tex:811-846`).
* `kFoldSumsetSort_correct`, `kFoldSumsetSort_uniform_bounds`, and `kFoldSumsetSort_fixed_n_bound`
  (`thm:k-fold-sumset-sorting`, `main.tex:228-235, 852-913, 944-946`).
-/

public section

namespace Papers.arxiv_2504_16393

open Cslib Cslib.Query Cslib.Algorithms.Lean

/-! ### Binary Tournament Tree with $+\infty$ Sentinel -/

/-- Order on `Option α` where `none` represents $+\infty$ (`main.tex:838, 932`). -/
@[expose] def optLE {α : Type*} [LE α] : Option α → Option α → Prop
  | some a, some b => a ≤ b
  | some _, none => True
  | none, none => True
  | none, some _ => False

private theorem perm_flatMap_congr {α β : Type*} {l : List β} {f g : β → List α}
    (h : ∀ x ∈ l, (f x).Perm (g x)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a as ih =>
      simp only [List.flatMap_cons]
      exact (h a List.mem_cons_self).append (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

/-- Binary tournament tree storing remaining sorted lists at its leaves and caching the minimum
head (`none` = $+\infty$) and winning branch at each internal node (`main.tex:826`). -/
inductive TournamentTree (α : Type*) where
  /-- Leaf storing one remaining sorted list. -/
  | leaf (ls : List α) : TournamentTree α
  /-- Internal node storing cached minimum head, whether the left child won, and two subtrees. -/
  | node (win : Option α) (winLeft : Bool) (left right : TournamentTree α) : TournamentTree α

namespace TournamentTree

/-- Current minimum head at the root (`none` = $+\infty$). -/
@[expose] def top {α : Type*} : TournamentTree α → Option α
  | .leaf ls => ls.head?
  | .node w _ _ _ => w

/-- Height (maximum root-to-leaf internal-node depth) of the tournament tree. -/
@[expose] def height {α : Type*} : TournamentTree α → ℕ
  | .leaf _ => 0
  | .node _ _ l r => max l.height r.height + 1

/-- Flat list of all remaining elements across all leaves of the tournament tree. -/
@[expose] def allElems {α : Type*} : TournamentTree α → List α
  | .leaf ls => ls
  | .node _ _ l r => l.allElems ++ r.allElems

/-- Structural invariant: every leaf list is sorted and every internal node accurately records the
minimum of its two children's heads. -/
@[expose] def Valid {α : Type*} [Preorder α] : TournamentTree α → Prop
  | .leaf ls => ls.Pairwise (· ≤ ·)
  | .node w wl l r =>
      l.Valid ∧ r.Valid ∧
      if wl then w = l.top ∧ optLE l.top r.top else w = r.top ∧ optLE r.top l.top

/-- Combine two tournament subtrees by comparing their cached heads. -/
@[expose] def combine {α : Type*} [LinearOrder α] (l r : TournamentTree α) : TournamentTree α :=
  match l.top, r.top with
  | some a, some b =>
      if a ≤ b then .node (some a) true l r else .node (some b) false l r
  | some a, none => .node (some a) true l r
  | none, some b => .node (some b) false l r
  | none, none => .node none true l r

/-- Combine two subtrees in `Cslib.FreeM (LEQuery α)` (at most 1 key comparison). -/
@[expose] def combineQuery {α : Type} (l r : TournamentTree α) :
    FreeM (LEQuery α) (TournamentTree α) :=
  match l.top, r.top with
  | some a, some b =>
      LEQuery.ask a b >>= fun le ↦
        if le then pure (.node (some a) true l r) else pure (.node (some b) false l r)
  | some a, none => pure (.node (some a) true l r)
  | none, some b => pure (.node (some b) false l r)
  | none, none => pure (.node none true l r)

/-- Combine two subtrees in `TimeM ℕ` (charging 1 unit of time). -/
@[expose] def combineTime {α : Type*} [LinearOrder α] (l r : TournamentTree α) :
    TimeM ℕ (TournamentTree α) :=
  ⟨combine l r, 1⟩

@[simp] theorem combine_height {α : Type*} [LinearOrder α] (l r : TournamentTree α) :
    (combine l r).height = max l.height r.height + 1 := by
  unfold combine
  cases l.top <;> cases r.top <;> simp [height]
  split_ifs <;> rfl

@[simp] theorem combine_allElems {α : Type*} [LinearOrder α] (l r : TournamentTree α) :
    (combine l r).allElems = l.allElems ++ r.allElems := by
  unfold combine
  cases l.top <;> cases r.top <;> simp [allElems]
  split_ifs <;> rfl

theorem combine_valid {α : Type*} [LinearOrder α] {l r : TournamentTree α}
    (hl : l.Valid) (hr : r.Valid) : (combine l r).Valid := by
  unfold combine
  cases hlt : l.top <;> cases hrt : r.top
  · simp [Valid, hl, hr, hlt, hrt, optLE]
  · simp [Valid, hl, hr, hlt, hrt, optLE]
  · simp [Valid, hl, hr, hlt, hrt, optLE]
  · rename_i a b
    by_cases hab : a ≤ b
    · simp [Valid, hl, hr, hlt, hrt, hab, optLE]
    · have hba : b ≤ a := le_of_not_ge hab
      simp [Valid, hl, hr, hlt, hrt, hab, hba, optLE]

theorem combineQuery_spec {α : Type} [LinearOrder α] (l r : TournamentTree α) :
    (combineQuery l r).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) = combine l r ∧
      (combineQuery l r).countQueries (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) ≤ 1 := by
  unfold combineQuery combine
  cases l.top <;> cases r.top
  · simp [FreeM.eval_pure, FreeM.countQueries_pure]
  · simp [FreeM.eval_pure, FreeM.countQueries_pure]
  · simp [FreeM.eval_pure, FreeM.countQueries_pure]
  · rename_i a b
    by_cases hab : a ≤ b
    · simp [FreeM.eval_bind, LEQuery.oracleOf_le, hab,
        FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.countQueries_pure]
    · simp [FreeM.eval_bind, LEQuery.oracleOf_le, hab,
        FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.countQueries_pure]

/-- Build a balanced binary tournament tree over a list of sorted lists (`main.tex:828-829`). -/
@[expose] def build {α : Type*} [LinearOrder α] (lists : List (List α)) : TournamentTree α :=
  if h : lists.length ≤ 1 then
    match lists with
    | [] => .leaf []
    | ls :: _ => .leaf ls
  else
    let mid := lists.length / 2
    combine (build (lists.take mid)) (build (lists.drop mid))
termination_by lists.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- `Cslib.FreeM (LEQuery α)` realization of tournament-tree initialization. -/
@[expose] def buildQuery {α : Type} (lists : List (List α)) :
    FreeM (LEQuery α) (TournamentTree α) :=
  if h : lists.length ≤ 1 then
    match lists with
    | [] => pure (.leaf [])
    | ls :: _ => pure (.leaf ls)
  else
    let mid := lists.length / 2
    do
      let l ← buildQuery (lists.take mid)
      let r ← buildQuery (lists.drop mid)
      combineQuery l r
termination_by lists.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- `TimeM ℕ` realization of tournament-tree initialization. -/
@[expose] def buildTime {α : Type*} [LinearOrder α] (lists : List (List α)) :
    TimeM ℕ (TournamentTree α) :=
  if h : lists.length ≤ 1 then
    match lists with
    | [] => ⟨.leaf [], 1⟩
    | ls :: _ => ⟨.leaf ls, 1⟩
  else
    let mid := lists.length / 2
    do
      let l ← buildTime (lists.take mid)
      let r ← buildTime (lists.drop mid)
      combineTime l r
termination_by lists.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

theorem build_valid {α : Type*} [LinearOrder α] (lists : List (List α))
    (hsorted : ∀ ls ∈ lists, ls.Pairwise (· ≤ ·)) :
    (build lists).Valid := by
  unfold build
  split_ifs with h
  · cases lists with
    | nil => simp [Valid]
    | cons ls rest =>
        exact hsorted ls List.mem_cons_self
  · refine combine_valid (build_valid (lists.take (lists.length / 2)) ?_)
      (build_valid (lists.drop (lists.length / 2)) ?_)
    · intro ls hls
      exact hsorted ls (List.mem_of_mem_take hls)
    · intro ls hls
      exact hsorted ls (List.mem_of_mem_drop hls)
termination_by lists.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

theorem build_allElems {α : Type*} [LinearOrder α] (lists : List (List α)) :
    (build lists).allElems = lists.flatten := by
  unfold build
  split_ifs with h
  · cases lists with
    | nil => rfl
    | cons ls rest =>
        have hrest : rest = [] := by
          simp only [List.length_cons] at h
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hrest
        simp [allElems]
  · rw [combine_allElems, build_allElems (lists.take (lists.length / 2)),
      build_allElems (lists.drop (lists.length / 2)), ← List.flatten_append,
      List.take_append_drop]
termination_by lists.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

theorem build_height_le {α : Type*} [LinearOrder α] (lists : List (List α)) :
    (build lists).height ≤ Nat.clog 2 lists.length := by
  unfold build
  split_ifs with h
  · cases lists <;> simp [height]
  · rw [combine_height]
    have hgt : 1 < lists.length := by omega
    have h1 : (build (lists.take (lists.length / 2))).height ≤
        Nat.clog 2 (lists.take (lists.length / 2)).length :=
      build_height_le (lists.take (lists.length / 2))
    have h2 : (build (lists.drop (lists.length / 2))).height ≤
        Nat.clog 2 (lists.drop (lists.length / 2)).length :=
      build_height_le (lists.drop (lists.length / 2))
    have hlen1 : (lists.take (lists.length / 2)).length ≤ (lists.length + 1) / 2 := by
      simp only [List.length_take]; omega
    have hlen2 : (lists.drop (lists.length / 2)).length = (lists.length + 1) / 2 := by
      simp only [List.length_drop]; omega
    have hc1 : Nat.clog 2 (lists.take (lists.length / 2)).length ≤
        Nat.clog 2 ((lists.length + 1) / 2) := Nat.clog_mono_right 2 hlen1
    have hc2 : Nat.clog 2 (lists.drop (lists.length / 2)).length =
        Nat.clog 2 ((lists.length + 1) / 2) := by rw [hlen2]
    have hclog : Nat.clog 2 lists.length = Nat.clog 2 ((lists.length + 1) / 2) + 1 :=
      Nat.clog_of_one_lt (by omega) hgt
    omega
termination_by lists.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

theorem buildQuery_spec {α : Type} [LinearOrder α] (lists : List (List α)) :
    (buildQuery lists).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) = build lists ∧
      (buildQuery lists).countQueries (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) ≤
        lists.length - 1 := by
  unfold buildQuery build
  split_ifs with h
  · cases lists <;> simp [FreeM.eval_pure, FreeM.countQueries_pure]
  · obtain ⟨hl_e, hl_c⟩ := buildQuery_spec (lists.take (lists.length / 2))
    obtain ⟨hr_e, hr_c⟩ := buildQuery_spec (lists.drop (lists.length / 2))
    obtain ⟨hc_e, hc_c⟩ := combineQuery_spec (build (lists.take (lists.length / 2)))
      (build (lists.drop (lists.length / 2)))
    simp only [FreeM.eval_bind, FreeM.countQueries_bind, hl_e, hr_e]
    have hlen1 : (lists.take (lists.length / 2)).length = lists.length / 2 := by
      simp only [List.length_take]; omega
    have hlen2 : (lists.drop (lists.length / 2)).length = lists.length - lists.length / 2 := by
      simp only [List.length_drop]
    exact ⟨hc_e, by omega⟩
termination_by lists.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

private theorem buildTime_time_nonempty {α : Type*} [LinearOrder α] (lists : List (List α))
    (hne : 1 ≤ lists.length) :
    (buildTime lists).time ≤ 2 * lists.length - 1 := by
  unfold buildTime
  split_ifs with h
  · cases lists with
    | nil => simp at hne
    | cons _ _ => simp; omega
  · have ht1 := buildTime_time_nonempty (lists.take (lists.length / 2)) (by simp; omega)
    have ht2 := buildTime_time_nonempty (lists.drop (lists.length / 2)) (by simp; omega)
    simp only [TimeM.time_bind, combineTime, List.length_take, List.length_drop] at ht1 ht2 ⊢
    omega
termination_by lists.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

theorem buildTime_spec {α : Type*} [LinearOrder α] (lists : List (List α)) :
    (buildTime lists).ret = build lists ∧
      (buildTime lists).time ≤ 2 * lists.length + 1 := by
  unfold buildTime build
  split_ifs with h
  · cases lists <;> simp
  · obtain ⟨hl_r, _⟩ := buildTime_spec (lists.take (lists.length / 2))
    obtain ⟨hr_r, _⟩ := buildTime_spec (lists.drop (lists.length / 2))
    have ht1 := buildTime_time_nonempty (lists.take (lists.length / 2)) (by simp; omega)
    have ht2 := buildTime_time_nonempty (lists.drop (lists.length / 2)) (by simp; omega)
    simp only [TimeM.ret_bind, TimeM.time_bind, hl_r, hr_r, combineTime]
    simp only [List.length_take, List.length_drop] at ht1 ht2
    exact ⟨trivial, by omega⟩
termination_by lists.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- Extract the minimum element and advance the winning leaf along one root-to-leaf path
(`main.tex:833-838, 927-933`). -/
@[expose] def popMin {α : Type*} [LinearOrder α] :
    TournamentTree α → Option α × TournamentTree α
  | .leaf [] => (none, .leaf [])
  | .leaf (a :: as) => (some a, .leaf as)
  | .node _ true l r =>
      let res := popMin l
      (res.1, combine res.2 r)
  | .node _ false l r =>
      let res := popMin r
      (res.1, combine l res.2)

/-- `Cslib.FreeM (LEQuery α)` realization of `popMin` (at most `height` comparisons). -/
@[expose] def popMinQuery {α : Type} :
    TournamentTree α → FreeM (LEQuery α) (Option α × TournamentTree α)
  | .leaf [] => pure (none, .leaf [])
  | .leaf (a :: as) => pure (some a, .leaf as)
  | .node _ true l r => do
      let res ← popMinQuery l
      let t' ← combineQuery res.2 r
      pure (res.1, t')
  | .node _ false l r => do
      let res ← popMinQuery r
      let t' ← combineQuery l res.2
      pure (res.1, t')

/-- `TimeM ℕ` realization of `popMin` (charging 1 tick per tree step plus 1 tick per `combine`). -/
@[expose] def popMinTime {α : Type*} [LinearOrder α] :
    TournamentTree α → TimeM ℕ (Option α × TournamentTree α)
  | .leaf [] => ⟨(none, .leaf []), 1⟩
  | .leaf (a :: as) => ⟨(some a, .leaf as), 1⟩
  | .node _ true l r => do
      TimeM.tick 1
      let res ← popMinTime l
      let t' ← combineTime res.2 r
      pure (res.1, t')
  | .node _ false l r => do
      TimeM.tick 1
      let res ← popMinTime r
      let t' ← combineTime l res.2
      pure (res.1, t')

theorem popMin_height {α : Type*} [LinearOrder α] (t : TournamentTree α) :
    (popMin t).2.height = t.height := by
  induction t with
  | leaf ls =>
      cases ls <;> rfl
  | node w wl l r ihl ihr =>
      cases wl
      · simp [popMin, combine_height, height, ihr]
      · simp [popMin, combine_height, height, ihl]

private theorem valid_top_none_imp_allElems_nil {α : Type*} [Preorder α]
    {t : TournamentTree α} (hv : t.Valid) (htop : t.top = none) :
    t.allElems = [] := by
  induction t with
  | leaf ls =>
      cases ls with
      | nil => rfl
      | cons _ _ => simp [top] at htop
  | node w wl l r ihl ihr =>
      obtain ⟨hlv, hrv, hnode⟩ := hv
      simp only [top] at htop
      subst htop
      cases wl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hnode
        have hrn : r.top = none := hnode.1.symm
        have hln : l.top = none := by
          cases hlt : l.top with
          | none => rfl
          | some _ => simp [hrn, hlt, optLE] at hnode
        simp [allElems, ihl hlv hln, ihr hrv hrn]
      · simp only [↓reduceIte] at hnode
        have hln : l.top = none := hnode.1.symm
        have hrn : r.top = none := by
          cases hrt : r.top with
          | none => rfl
          | some _ => simp [hln, hrt, optLE] at hnode
        simp [allElems, ihl hlv hln, ihr hrv hrn]

theorem valid_top_le_mem {α : Type*} [Preorder α] {t : TournamentTree α} (hv : t.Valid)
    {a : α} (htop : t.top = some a) :
    ∀ x ∈ t.allElems, a ≤ x := by
  induction t generalizing a with
  | leaf ls =>
      cases ls with
      | nil => simp [top] at htop
      | cons b bs =>
          simp only [top, List.head?_cons, Option.some.injEq] at htop
          subst htop
          intro x hx
          simp only [allElems, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact le_rfl
          · exact (List.pairwise_cons.mp hv).1 x hx
  | node w wl l r ihl ihr =>
      obtain ⟨hlv, hrv, hnode⟩ := hv
      simp only [top] at htop
      subst htop
      intro x hx
      simp only [allElems, List.mem_append] at hx
      cases wl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hnode
        obtain ⟨hr_eq, hle_rl⟩ := hnode
        rcases hx with hx | hx
        · cases hlt : l.top with
          | none =>
              rw [valid_top_none_imp_allElems_nil hlv hlt] at hx
              simp at hx
          | some b =>
              rw [← hr_eq, hlt] at hle_rl
              exact le_trans hle_rl (ihl hlv hlt x hx)
        · exact ihr hrv hr_eq.symm x hx
      · simp only [↓reduceIte] at hnode
        obtain ⟨hl_eq, hle_lr⟩ := hnode
        rcases hx with hx | hx
        · exact ihl hlv hl_eq.symm x hx
        · cases hrt : r.top with
          | none =>
              rw [valid_top_none_imp_allElems_nil hrv hrt] at hx
              simp at hx
          | some b =>
              rw [← hl_eq, hrt] at hle_lr
              exact le_trans hle_lr (ihr hrv hrt x hx)

theorem popMin_spec {α : Type*} [LinearOrder α] {t : TournamentTree α} (hv : t.Valid) :
    (popMin t).1 = t.top ∧
    (popMin t).2.Valid ∧
    (∀ a, t.top = some a →
      t.allElems.Perm (a :: (popMin t).2.allElems) ∧
      ∀ x ∈ (popMin t).2.allElems, a ≤ x) := by
  induction t with
  | leaf ls =>
      cases ls with
      | nil =>
          refine ⟨rfl, hv, fun _ h ↦ by simp [top] at h⟩
      | cons a as =>
          have ⟨ha_le, has_sort⟩ := List.pairwise_cons.mp hv
          refine ⟨rfl, has_sort, fun b hb ↦ ?_⟩
          simp only [top, List.head?_cons, Option.some.injEq] at hb
          subst hb
          exact ⟨List.Perm.refl _, ha_le⟩
  | node w wl l r ihl ihr =>
      obtain ⟨hlv, hrv, hnode⟩ := hv
      obtain ⟨hl1, hl2, hl3⟩ := ihl hlv
      obtain ⟨hr1, hr2, hr3⟩ := ihr hrv
      cases wl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hnode
        obtain ⟨hw, hle⟩ := hnode
        refine ⟨by simp [popMin, top, hw, hr1], combine_valid hlv hr2, fun a ha ↦ ?_⟩
        simp only [top] at ha
        have hra : r.top = some a := by rw [← hw, ha]
        obtain ⟨hperm_r, ha_le_r⟩ := hr3 a hra
        refine ⟨?_, ?_⟩
        · simp only [popMin, combine_allElems, allElems]
          exact (List.Perm.append_left l.allElems hperm_r).trans List.perm_middle
        · intro x hx
          simp only [popMin, combine_allElems, List.mem_append] at hx
          rcases hx with hx | hx
          · exact valid_top_le_mem (t := .node w false l r)
              ⟨hlv, hrv, by simp [hw, hle]⟩ ha x (List.mem_append_left _ hx)
          · exact ha_le_r x hx
      · simp only [↓reduceIte] at hnode
        obtain ⟨hw, hle⟩ := hnode
        refine ⟨by simp [popMin, top, hw, hl1], combine_valid hl2 hrv, fun a ha ↦ ?_⟩
        simp only [top] at ha
        have hla : l.top = some a := by rw [← hw, ha]
        obtain ⟨hperm_l, ha_le_l⟩ := hl3 a hla
        refine ⟨?_, ?_⟩
        · simp only [popMin, combine_allElems, allElems]
          exact List.Perm.append_right r.allElems hperm_l
        · intro x hx
          simp only [popMin, combine_allElems, List.mem_append] at hx
          rcases hx with hx | hx
          · exact ha_le_l x hx
          · exact valid_top_le_mem (t := .node w true l r)
              ⟨hlv, hrv, by simp [hw, hle]⟩ ha x (List.mem_append_right _ hx)

theorem popMinQuery_spec {α : Type} [LinearOrder α] (t : TournamentTree α) :
    (popMinQuery t).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) = popMin t ∧
      (popMinQuery t).countQueries (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) ≤ t.height := by
  induction t with
  | leaf ls =>
      cases ls <;> simp [popMinQuery, popMin, height, FreeM.eval_pure, FreeM.countQueries_pure]
  | node w wl l r ihl ihr =>
      cases wl
      · obtain ⟨hc_e, hc_c⟩ := combineQuery_spec l (popMin r).2
        simp only [popMinQuery, popMin, height, FreeM.eval_bind, FreeM.eval_pure,
          FreeM.countQueries_bind, FreeM.countQueries_pure, ihr.1, hc_e]
        exact ⟨trivial, by omega⟩
      · obtain ⟨hc_e, hc_c⟩ := combineQuery_spec (popMin l).2 r
        simp only [popMinQuery, popMin, height, FreeM.eval_bind, FreeM.eval_pure,
          FreeM.countQueries_bind, FreeM.countQueries_pure, ihl.1, hc_e]
        exact ⟨trivial, by omega⟩

theorem popMinTime_spec {α : Type*} [LinearOrder α] (t : TournamentTree α) :
    (popMinTime t).ret = popMin t ∧
      (popMinTime t).time ≤ 2 * t.height + 1 := by
  induction t with
  | leaf ls =>
      cases ls <;> simp [popMinTime, popMin, height]
  | node w wl l r ihl ihr =>
      cases wl
      · simp only [popMinTime, popMin, height, TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, combineTime, ihr.1]
        exact ⟨trivial, by omega⟩
      · simp only [popMinTime, popMin, height, TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, combineTime, ihl.1]
        exact ⟨trivial, by omega⟩

/-- Extract `m` elements sequentially by repeated `popMin` (`main.tex:831-839, 926-935`). -/
@[expose] def extractN {α : Type*} [LinearOrder α] : ℕ → TournamentTree α → List α
  | 0, _ => []
  | m + 1, t =>
      let res := popMin t
      match res.1 with
      | some a => a :: extractN m res.2
      | none => extractN m res.2

/-- `Cslib.FreeM (LEQuery α)` realization of `extractN`. -/
@[expose] def extractNQuery {α : Type} : ℕ → TournamentTree α → FreeM (LEQuery α) (List α)
  | 0, _ => pure []
  | m + 1, t => do
      let res ← popMinQuery t
      let rest ← extractNQuery m res.2
      match res.1 with
      | some a => pure (a :: rest)
      | none => pure rest

/-- `TimeM ℕ` realization of `extractN`. -/
@[expose] def extractNTime {α : Type*} [LinearOrder α] : ℕ → TournamentTree α → TimeM ℕ (List α)
  | 0, _ => pure []
  | m + 1, t => do
      let res ← popMinTime t
      let rest ← extractNTime m res.2
      TimeM.tick 1
      match res.1 with
      | some a => pure (a :: rest)
      | none => pure rest

theorem extractN_spec {α : Type*} [LinearOrder α] (m : ℕ) (t : TournamentTree α)
    (hv : t.Valid) (hlen : t.allElems.length = m) :
    (extractN m t).Pairwise (· ≤ ·) ∧ (extractN m t).Perm t.allElems := by
  induction m generalizing t with
  | zero =>
      have hnil : t.allElems = [] := List.eq_nil_of_length_eq_zero hlen
      simp [extractN, hnil]
  | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := popMin_spec hv
      cases htop : t.top with
      | none =>
          have hnil := valid_top_none_imp_allElems_nil hv htop
          rw [hnil] at hlen
          simp at hlen
      | some a =>
          obtain ⟨hperm, hale⟩ := h3 a htop
          have hlen' : (popMin t).2.allElems.length = m := by
            have := hperm.length_eq
            simp only [List.length_cons] at this
            omega
          obtain ⟨hsort_rest, hperm_rest⟩ := ih (popMin t).2 h2 hlen'
          have hex : extractN (m + 1) t = a :: extractN m (popMin t).2 := by
            simp only [extractN, h1, htop]
          rw [hex]
          refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ hale x (hperm_rest.subset hx), hsort_rest⟩,
            (List.Perm.cons a hperm_rest).trans hperm.symm⟩

theorem extractNQuery_spec {α : Type} [LinearOrder α] (m : ℕ) (t : TournamentTree α) :
    (extractNQuery m t).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) = extractN m t ∧
      (extractNQuery m t).countQueries (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) ≤
        m * t.height := by
  induction m generalizing t with
  | zero =>
      simp [extractNQuery, extractN, FreeM.eval_pure, FreeM.countQueries_pure]
  | succ m ih =>
      obtain ⟨hp_e, hp_c⟩ := popMinQuery_spec t
      obtain ⟨hr_e, hr_c⟩ := ih (popMin t).2
      have hh : (popMin t).2.height = t.height := popMin_height t
      simp only [extractNQuery, extractN, FreeM.eval_bind, FreeM.countQueries_bind, hp_e, hr_e]
      cases (popMin t).1 with
      | none =>
          simp only [FreeM.eval_pure, FreeM.countQueries_pure]
          refine ⟨trivial, ?_⟩
          rw [hh] at hr_c
          nlinarith
      | some a =>
          simp only [FreeM.eval_pure, FreeM.countQueries_pure]
          refine ⟨trivial, ?_⟩
          rw [hh] at hr_c
          nlinarith

theorem extractNTime_spec {α : Type*} [LinearOrder α] (m : ℕ) (t : TournamentTree α) :
    (extractNTime m t).ret = extractN m t ∧
      (extractNTime m t).time ≤ m * (2 * t.height + 2) := by
  induction m generalizing t with
  | zero =>
      simp [extractNTime, extractN]
  | succ m ih =>
      obtain ⟨hp_r, hp_t⟩ := popMinTime_spec t
      obtain ⟨hr_r, hr_t⟩ := ih (popMin t).2
      have hh : (popMin t).2.height = t.height := popMin_height t
      simp only [extractNTime, extractN, TimeM.ret_bind, TimeM.time_bind,
        TimeM.time_tick, hp_r, hr_r]
      cases (popMin t).1 with
      | none =>
          simp only [TimeM.ret_pure, TimeM.time_pure]
          refine ⟨trivial, ?_⟩
          rw [hh] at hr_t
          nlinarith
      | some a =>
          simp only [TimeM.ret_pure, TimeM.time_pure]
          refine ⟨trivial, ?_⟩
          rw [hh] at hr_t
          nlinarith

end TournamentTree

/-! ### Algorithm 2 (`alg:kfold-merge`) and Lemma `lem:structured-merge` -/

/-- Pure $n$-way tournament-tree merge of `lists` (`alg:kfold-merge`, `main.tex:915-938`). -/
@[expose] def tournamentMerge {α : Type*} [LinearOrder α] (lists : List (List α)) : List α :=
  TournamentTree.extractN lists.flatten.length (TournamentTree.build lists)

/-- `Cslib.FreeM (LEQuery α)` realization of Algorithm 2 (`alg:kfold-merge`). -/
@[expose] def tournamentMergeQuery {α : Type} (lists : List (List α)) :
    FreeM (LEQuery α) (List α) := do
  let t ← TournamentTree.buildQuery lists
  TournamentTree.extractNQuery lists.flatten.length t

/-- `TimeM ℕ` realization of Algorithm 2 (`alg:kfold-merge`). -/
@[expose] def tournamentMergeTime {α : Type*} [LinearOrder α] (lists : List (List α)) :
    TimeM ℕ (List α) := do
  let t ← TournamentTree.buildTime lists
  TournamentTree.extractNTime lists.flatten.length t

/-- Correctness of tournament-tree $n$-way merge: if every input list is sorted, the merged output
is sorted and is a permutation of `lists.flatten`. -/
theorem tournamentMerge_correct {α : Type*} [LinearOrder α] (lists : List (List α))
    (hsorted : ∀ ls ∈ lists, ls.Pairwise (· ≤ ·)) :
    (tournamentMerge lists).Pairwise (· ≤ ·) ∧ (tournamentMerge lists).Perm lists.flatten := by
  have hv := TournamentTree.build_valid lists hsorted
  have hel := TournamentTree.build_allElems lists
  have hlen : (TournamentTree.build lists).allElems.length = lists.flatten.length := by rw [hel]
  obtain ⟨hsort, hperm⟩ := TournamentTree.extractN_spec lists.flatten.length _ hv hlen
  rw [hel] at hperm
  exact ⟨hsort, hperm⟩

/-- Exact comparison complexity of `tournamentMergeQuery`:
at most $(n - 1) + M \lceil \log_2 n \rceil$ comparisons, where $n = \mathrm{lists.length}$ and
$M = \mathrm{lists.flatten.length}$. -/
theorem tournamentMergeQuery_spec {α : Type} [LinearOrder α] (lists : List (List α)) :
    (tournamentMergeQuery lists).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) =
        tournamentMerge lists ∧
      (tournamentMergeQuery lists).countQueries (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) ≤
        (lists.length - 1) + lists.flatten.length * Nat.clog 2 lists.length := by
  obtain ⟨hb_e, hb_c⟩ := TournamentTree.buildQuery_spec lists
  obtain ⟨he_e, he_c⟩ :=
    TournamentTree.extractNQuery_spec lists.flatten.length (TournamentTree.build lists)
  have hh := TournamentTree.build_height_le lists
  simp only [tournamentMergeQuery, tournamentMerge, FreeM.eval_bind, FreeM.countQueries_bind, hb_e]
  refine ⟨he_e, ?_⟩
  have hmul : lists.flatten.length * (TournamentTree.build lists).height ≤
      lists.flatten.length * Nat.clog 2 lists.length := Nat.mul_le_mul_left _ hh
  omega

/-- Exact time complexity of `tournamentMergeTime`:
at most $(2n + 1) + M(2 \lceil \log_2 n \rceil + 2)$ ticks. -/
theorem tournamentMergeTime_spec {α : Type*} [LinearOrder α] (lists : List (List α)) :
    (tournamentMergeTime lists).ret = tournamentMerge lists ∧
      (tournamentMergeTime lists).time ≤
        (2 * lists.length + 1) + lists.flatten.length * (2 * Nat.clog 2 lists.length + 2) := by
  obtain ⟨hb_r, hb_t⟩ := TournamentTree.buildTime_spec lists
  obtain ⟨he_r, he_t⟩ :=
    TournamentTree.extractNTime_spec lists.flatten.length (TournamentTree.build lists)
  have hh := TournamentTree.build_height_le lists
  simp only [tournamentMergeTime, tournamentMerge, TimeM.ret_bind, TimeM.time_bind, hb_r]
  refine ⟨he_r, ?_⟩
  have hmul : lists.flatten.length * (2 * (TournamentTree.build lists).height + 2) ≤
      lists.flatten.length * (2 * Nat.clog 2 lists.length + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- The $n$ translated copies $Z^{(i)}[j] = Z_{k-1}[j] + x_k^{(i)}$ (`main.tex:819`). -/
@[expose] def translatedLists {α : Type*} [Add α] {n : ℕ}
    (zPrev : List α) (xLast : Fin n → α) : List (List α) :=
  (List.finRange n).map fun i ↦ zPrev.map fun z ↦ z + xLast i

@[simp] theorem translatedLists_length {α : Type*} [Add α] {n : ℕ}
    (zPrev : List α) (xLast : Fin n → α) :
    (translatedLists zPrev xLast).length = n := by
  simp [translatedLists]

theorem translatedLists_flatten_length {α : Type*} [Add α] {n : ℕ}
    (zPrev : List α) (xLast : Fin n → α) :
    (translatedLists zPrev xLast).flatten.length = n * zPrev.length := by
  simp [translatedLists, Function.comp_def]

theorem translatedLists_sorted {α : Type*} [Add α] [Preorder α] [AddRightMono α] {n : ℕ}
    {zPrev : List α} (hz : zPrev.Pairwise (· ≤ ·)) (xLast : Fin n → α) :
    ∀ ls ∈ translatedLists zPrev xLast, ls.Pairwise (· ≤ ·) := by
  intro ls hls
  simp only [translatedLists, List.mem_map] at hls
  obtain ⟨i, _, rfl⟩ := hls
  rw [List.pairwise_map]
  exact hz.imp fun h ↦ add_le_add_left h (xLast i)

/-- **Uniform bound for Lemma `lem:structured-merge`** (`main.tex:811-846`,
Remark `main.tex:940-942`): merging $n$ translated copies of a sorted list $Z_{k-1}$ of length
$n^{k-1}$ via Algorithm 2 produces a sorted list of length $n^k$ using at most
$(n - 1) + n^k \lceil \log_2 n \rceil$ comparisons and at most
$(2n + 1) + n^k (2 \lceil \log_2 n \rceil + 2)$ time. -/
theorem structured_merge_uniform {α : Type} [Add α] [LinearOrder α] [AddRightMono α]
    {n k : ℕ} (hk : 1 ≤ k) {zPrev : List α}
    (hz : zPrev.Pairwise (· ≤ ·)) (hlen : zPrev.length = n ^ (k - 1))
    (xLast : Fin n → α) :
    let lists := translatedLists zPrev xLast
    (tournamentMerge lists).Pairwise (· ≤ ·) ∧
    (tournamentMerge lists).Perm lists.flatten ∧
    (tournamentMerge lists).length = n ^ k ∧
    (tournamentMergeQuery lists).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) =
      tournamentMerge lists ∧
    (tournamentMergeQuery lists).countQueries (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) ≤
      (n - 1) + n ^ k * Nat.clog 2 n ∧
    (tournamentMergeTime lists).ret = tournamentMerge lists ∧
    (tournamentMergeTime lists).time ≤ (2 * n + 1) + n ^ k * (2 * Nat.clog 2 n + 2) := by
  intro lists
  have hpow : n * n ^ (k - 1) = n ^ k := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ']
  have hflat : lists.flatten.length = n ^ k := by
    rw [translatedLists_flatten_length, hlen, hpow]
  obtain ⟨hsort, hperm⟩ := tournamentMerge_correct lists (translatedLists_sorted hz xLast)
  obtain ⟨hq_e, hq_c⟩ := tournamentMergeQuery_spec lists
  obtain ⟨ht_r, ht_t⟩ := tournamentMergeTime_spec lists
  rw [translatedLists_length, hflat] at hq_c ht_t
  exact ⟨hsort, hperm, by rw [hperm.length_eq, hflat], hq_e, hq_c, ht_r, ht_t⟩

/-- **Lemma (Structured $n$-way Merge for Translated Lists)** (`lem:structured-merge`,
`main.tex:811-846`): for every fixed $n \ge 2$, there exists a constant $C$ (depending only on $n$)
such that for every $k \ge 1$, every sorted list $Z_{k-1}$ of length $n^{k-1}$, and every shift
vector $X_k$ of length $n$, Algorithm 2 merges the $n$ translated lists into a single sorted list
of length $n^k$ in at most $C \cdot n^k$ comparisons and at most $C \cdot n^k$ time. -/
theorem structured_merge_fixed_n {α : Type} [Add α] [LinearOrder α] [AddRightMono α]
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℕ, ∀ (k : ℕ), 1 ≤ k → ∀ (zPrev : List α),
      zPrev.Pairwise (· ≤ ·) → zPrev.length = n ^ (k - 1) → ∀ (xLast : Fin n → α),
        let lists := translatedLists zPrev xLast
        (tournamentMerge lists).Pairwise (· ≤ ·) ∧
        (tournamentMerge lists).Perm lists.flatten ∧
        (tournamentMerge lists).length = n ^ k ∧
        (tournamentMergeQuery lists).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) =
          tournamentMerge lists ∧
        (tournamentMergeQuery lists).countQueries
          (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) ≤ C * n ^ k ∧
        (tournamentMergeTime lists).ret = tournamentMerge lists ∧
        (tournamentMergeTime lists).time ≤ C * n ^ k := by
  refine ⟨2 * Nat.clog 2 n + 5, fun k hk zPrev hz hlen xLast ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, hq, h5, ht⟩ := structured_merge_uniform hk hz hlen xLast
  have hn_le_pow : n ≤ n ^ k := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
  refine ⟨h1, h2, h3, h4, ?_, h5, ?_⟩
  · have hq1 : (n - 1) + n ^ k * Nat.clog 2 n ≤ n ^ k * (Nat.clog 2 n + 1) := by
      have : n - 1 ≤ n ^ k := by omega
      nlinarith
    nlinarith
  · have h1le : 1 ≤ n ^ k := by omega
    nlinarith

/-! ### Iterated $k$-Fold Sumset Sorting (`thm:k-fold-sumset-sorting`) -/

/-- Exact list of all $n^k$ $k$-fold sums generated recursively from `X : Fin k → Fin n → α`. -/
@[expose] def allKFoldSums {α : Type*} [Add α] [Zero α] {n : ℕ} :
    (k : ℕ) → (Fin k → Fin n → α) → List α
  | 0, _ => [0]
  | 1, X => (List.finRange n).map (X 0)
  | k + 2, X =>
      let prev := allKFoldSums (k + 1) (fun m ↦ X m.castSucc)
      (translatedLists prev (X (Fin.last (k + 1)))).flatten

/-- `allKFoldSums k X` is a permutation of `kFoldSumVal X` evaluated over all `Fin k → Fin n`. -/
theorem allKFoldSums_perm_fin {α : Type*} [AddCommMonoid α] {n : ℕ} :
    ∀ (k : ℕ) (X : Fin k → Fin n → α),
      (allKFoldSums k X).Perm ((Finset.univ : Finset (Fin k → Fin n)).toList.map (kFoldSumVal X))
  | 0, X => by
      have hperm_dom : ([Fin.elim0] : List (Fin 0 → Fin n)).Perm
          (Finset.univ : Finset (Fin 0 → Fin n)).toList := by
        rw [List.perm_ext_iff_of_nodup (List.nodup_singleton _) (Finset.nodup_toList _)]
        intro f
        simp only [List.mem_singleton, Finset.mem_toList, Finset.mem_univ, iff_true]
        exact funext fun i ↦ Fin.elim0 i
      have hmap := hperm_dom.map (kFoldSumVal X)
      simp only [List.map_cons, List.map_nil, kFoldSumVal_zero] at hmap
      simpa only [allKFoldSums] using hmap
  | 1, X => by
      let e : Fin n ≃ (Fin 1 → Fin n) :=
        { toFun := fun j _ ↦ j
          invFun := fun f ↦ f 0
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
      have hperm_dom : ((List.finRange n).map e).Perm
          (Finset.univ : Finset (Fin 1 → Fin n)).toList := by
        rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map e.injective)
          (Finset.nodup_toList _)]
        intro f
        simp only [List.mem_map, List.mem_finRange, true_and, Finset.mem_toList, Finset.mem_univ,
          iff_true]
        exact ⟨f 0, funext fun i ↦ by fin_cases i; rfl⟩
      have hmap := hperm_dom.map (kFoldSumVal X)
      rw [List.map_map] at hmap
      refine (List.Perm.of_eq ?_).trans hmap
      simp [allKFoldSums, Function.comp_def, e]
  | k + 2, X => by
      have ih := allKFoldSums_perm_fin (k + 1) (fun m ↦ X m.castSucc)
      let X' : Fin (k + 1) → Fin n → α := fun m ↦ X m.castSucc
      let lastX : Fin n → α := X (Fin.last (k + 1))
      have hflat_perm : (translatedLists (allKFoldSums (k + 1) X') lastX).flatten.Perm
          ((List.finRange n).flatMap fun i ↦
            ((Finset.univ : Finset (Fin (k + 1) → Fin n)).toList.map (kFoldSumVal X')).map
              fun z ↦ z + lastX i) := by
        simp only [translatedLists, ← List.flatMap_def]
        exact perm_flatMap_congr fun i _ ↦ ih.map (fun z ↦ z + lastX i)
      let e : Fin n × (Fin (k + 1) → Fin n) ≃ (Fin (k + 2) → Fin n) :=
        { toFun := fun ⟨i, f⟩ ↦ Fin.snoc f i
          invFun := fun g ↦ (g (Fin.last (k + 1)), fun m ↦ g m.castSucc)
          left_inv := fun ⟨i, f⟩ ↦ by
            ext
            · simp
            · simp
          right_inv := fun g ↦ by
            ext m
            refine Fin.lastCases ?_ ?_ m
            · simp
            · intro j; simp }
      let prodList : List (Fin n × (Fin (k + 1) → Fin n)) :=
        (List.finRange n).flatMap fun i ↦
          (Finset.univ : Finset (Fin (k + 1) → Fin n)).toList.map fun f ↦ (i, f)
      have hprod_eq : ((List.finRange n).flatMap fun i ↦
            ((Finset.univ : Finset (Fin (k + 1) → Fin n)).toList.map (kFoldSumVal X')).map
              fun z ↦ z + lastX i) =
          (prodList.map e).map (kFoldSumVal X) := by
        simp only [prodList, List.map_flatMap, List.map_map]
        congr 1
        funext i
        congr 1
        funext f
        simp only [Function.comp_apply, e, X', lastX]
        exact (kFoldSumVal_snoc X f i).symm
      have hnodup_prod : prodList.Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun i _ ↦ (Finset.nodup_toList _).map (fun f₁ f₂ h ↦ by simpa using h), ?_⟩
        refine (List.nodup_finRange n).imp_of_mem ?_
        intro i₁ _ i₂ _ hne p hp₁ hp₂
        simp only [List.mem_map] at hp₁ hp₂
        obtain ⟨f₁, _, rfl⟩ := hp₁
        obtain ⟨f₂, _, heq⟩ := hp₂
        exact hne (congrArg Prod.fst heq).symm
      have hperm_dom : (prodList.map e).Perm
          (Finset.univ : Finset (Fin (k + 2) → Fin n)).toList := by
        rw [List.perm_ext_iff_of_nodup (hnodup_prod.map e.injective) (Finset.nodup_toList _)]
        intro g
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, iff_true]
        refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
        simp only [prodList, List.mem_flatMap, List.mem_map]
        exact ⟨g (Fin.last (k + 1)), List.mem_finRange _, fun m ↦ g m.castSucc, by simp, rfl⟩
      refine hflat_perm.trans ?_
      rw [hprod_eq]
      exact hperm_dom.map (kFoldSumVal X)

/-- Pure inductive $k$-fold sumset sorting by iterating Algorithm 2 (`alg:kfold-merge`) from
$k = 1$ (`main.tex:852-913`). -/
@[expose] def kFoldSumsetSort {α : Type*} [Add α] [Zero α] [LinearOrder α] {n : ℕ} :
    (k : ℕ) → (Fin k → Fin n → α) → List α
  | 0, _ => [0]
  | 1, X => (List.finRange n).map (X 0)
  | k + 2, X =>
      let zPrev := kFoldSumsetSort (k + 1) (fun m ↦ X m.castSucc)
      tournamentMerge (translatedLists zPrev (X (Fin.last (k + 1))))

/-- `Cslib.FreeM (LEQuery α)` realization of iterated $k$-fold sumset sorting. -/
@[expose] def kFoldSumsetSortQuery {α : Type} [Add α] [Zero α] {n : ℕ} :
    (k : ℕ) → (Fin k → Fin n → α) → FreeM (LEQuery α) (List α)
  | 0, _ => pure [0]
  | 1, X => pure ((List.finRange n).map (X 0))
  | k + 2, X => do
      let zPrev ← kFoldSumsetSortQuery (k + 1) (fun m ↦ X m.castSucc)
      tournamentMergeQuery (translatedLists zPrev (X (Fin.last (k + 1))))

/-- `TimeM ℕ` realization of iterated $k$-fold sumset sorting. -/
@[expose] def kFoldSumsetSortTime {α : Type*} [Add α] [Zero α] [LinearOrder α] {n : ℕ} :
    (k : ℕ) → (Fin k → Fin n → α) → TimeM ℕ (List α)
  | 0, _ => ⟨[0], 1⟩
  | 1, X => ⟨(List.finRange n).map (X 0), n⟩
  | k + 2, X => do
      let zPrev ← kFoldSumsetSortTime (k + 1) (fun m ↦ X m.castSucc)
      tournamentMergeTime (translatedLists zPrev (X (Fin.last (k + 1))))

/-- Correctness of iterated $k$-fold sumset sorting for all $k \ge 1$ and $n \ge 0$. -/
theorem kFoldSumsetSort_correct {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [AddRightMono α] {n : ℕ} :
    ∀ (k : ℕ) (X : Fin k → Fin n → α),
      (∀ m : Fin k, Monotone (X m)) →
      (kFoldSumsetSort k X).Pairwise (· ≤ ·) ∧
      (kFoldSumsetSort k X).Perm (allKFoldSums k X) ∧
      (kFoldSumsetSort k X).Perm
        ((Finset.univ : Finset (Fin k → Fin n)).toList.map (kFoldSumVal X)) ∧
      (kFoldSumsetSort k X).length = n ^ k
  | 0, X, _ => by
      refine ⟨by simp [kFoldSumsetSort], by simp [kFoldSumsetSort, allKFoldSums],
        allKFoldSums_perm_fin 0 X, by simp [kFoldSumsetSort]⟩
  | 1, X, hX => by
      have hsort : ((List.finRange n).map (X 0)).Pairwise (· ≤ ·) := by
        rw [List.pairwise_map]
        exact (List.pairwise_lt_finRange n).imp fun h ↦ hX 0 (le_of_lt h)
      refine ⟨hsort, List.Perm.refl _, allKFoldSums_perm_fin 1 X, by simp [kFoldSumsetSort]⟩
  | k + 2, X, hX => by
      have hprev_mono : ∀ m : Fin (k + 1), Monotone (fun j ↦ X m.castSucc j) :=
        fun m ↦ hX m.castSucc
      obtain ⟨hsort_p, hperm_p, _, hlen_p⟩ := kFoldSumsetSort_correct (k + 1) _ hprev_mono
      set zPrev := kFoldSumsetSort (k + 1) (fun m ↦ X m.castSucc)
      set lastX := X (Fin.last (k + 1))
      obtain ⟨hsort_m, hperm_m⟩ :=
        tournamentMerge_correct (translatedLists zPrev lastX) (translatedLists_sorted hsort_p lastX)
      have hperm_all : (translatedLists zPrev lastX).flatten.Perm (allKFoldSums (k + 2) X) := by
        simp only [allKFoldSums, translatedLists, ← List.flatMap_def]
        exact perm_flatMap_congr fun i _ ↦ hperm_p.map (fun z ↦ z + lastX i)
      have hperm_full : (kFoldSumsetSort (k + 2) X).Perm (allKFoldSums (k + 2) X) :=
        hperm_m.trans hperm_all
      have hlen_full : (kFoldSumsetSort (k + 2) X).length = n ^ (k + 2) := by
        change (tournamentMerge (translatedLists zPrev lastX)).length = n ^ (k + 2)
        rw [hperm_m.length_eq, translatedLists_flatten_length, hlen_p]
        exact (pow_succ' n (k + 1)).symm
      exact ⟨hsort_m, hperm_full, hperm_full.trans (allKFoldSums_perm_fin (k + 2) X), hlen_full⟩

/-- Uniform comparison and time complexity of `kFoldSumsetSort` for all $n \ge 2$ and $k \ge 1$:
at most $2 n^k (\lceil \log_2 n \rceil + 1)$ comparisons and at most
$4 n^k (\lceil \log_2 n \rceil + 2)$ time. -/
theorem kFoldSumsetSort_uniform_bounds {α : Type} [AddCommMonoid α] [LinearOrder α]
    [AddRightMono α] {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (X : Fin k → Fin n → α),
      (∀ m : Fin k, Monotone (X m)) →
      (kFoldSumsetSortQuery k X).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) =
        kFoldSumsetSort k X ∧
      (kFoldSumsetSortQuery k X).countQueries (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) ≤
        2 * n ^ k * (Nat.clog 2 n + 1) ∧
      (kFoldSumsetSortTime k X).ret = kFoldSumsetSort k X ∧
      (kFoldSumsetSortTime k X).time ≤ 4 * n ^ k * (Nat.clog 2 n + 2)
  | 0, hk, _, _ => by omega
  | 1, _, X, _ => by
      simp only [kFoldSumsetSortQuery, kFoldSumsetSortTime, kFoldSumsetSort,
        FreeM.eval_pure, FreeM.countQueries_pure, pow_one]
      exact ⟨trivial, Nat.zero_le _, trivial, by nlinarith⟩
  | k + 2, _, X, hX => by
      have hprev_mono : ∀ m : Fin (k + 1), Monotone (X m.castSucc) :=
        fun m ↦ hX m.castSucc
      obtain ⟨hsort_p, _, _, hlen_p⟩ := kFoldSumsetSort_correct (k + 1) _ hprev_mono
      obtain ⟨hq_p_e, hq_p_c, ht_p_r, ht_p_t⟩ :=
        kFoldSumsetSort_uniform_bounds hn (k + 1) (by omega) (fun m ↦ X m.castSucc) hprev_mono
      set zPrev := kFoldSumsetSort (k + 1) (fun m ↦ X m.castSucc)
      set lastX := X (Fin.last (k + 1))
      obtain ⟨_, _, _, hq_m_e, hq_m_c, ht_m_r, ht_m_t⟩ :=
        structured_merge_uniform (n := n) (k := k + 2) (by omega) hsort_p hlen_p lastX
      simp only [kFoldSumsetSortQuery, kFoldSumsetSortTime, kFoldSumsetSort,
        FreeM.eval_bind, FreeM.countQueries_bind, TimeM.ret_bind, TimeM.time_bind,
        hq_p_e, ht_p_r]
      have hpow_step : 2 * n ^ (k + 1) ≤ n ^ (k + 2) := by
        calc 2 * n ^ (k + 1) ≤ n * n ^ (k + 1) := Nat.mul_le_mul_right _ hn
          _ = n ^ (k + 2) := (pow_succ' n (k + 1)).symm
      have hn_le_pow : n ≤ n ^ (k + 2) := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨hq_m_e, ?_, ht_m_r, ?_⟩
      · have hprev_half : 2 * n ^ (k + 1) * (Nat.clog 2 n + 1) ≤
            n ^ (k + 2) * (Nat.clog 2 n + 1) :=
          Nat.mul_le_mul_right _ hpow_step
        have hstep_le : (n - 1) + n ^ (k + 2) * Nat.clog 2 n ≤
            n ^ (k + 2) * (Nat.clog 2 n + 1) := by
          have : n - 1 ≤ n ^ (k + 2) := by omega
          nlinarith
        calc (kFoldSumsetSortQuery (k + 1) fun m ↦ X m.castSucc).countQueries
              (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) +
            (tournamentMergeQuery (translatedLists zPrev lastX)).countQueries
              (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b))
          _ ≤ 2 * n ^ (k + 1) * (Nat.clog 2 n + 1) + ((n - 1) + n ^ (k + 2) * Nat.clog 2 n) :=
              Nat.add_le_add hq_p_c hq_m_c
          _ ≤ n ^ (k + 2) * (Nat.clog 2 n + 1) + n ^ (k + 2) * (Nat.clog 2 n + 1) :=
              Nat.add_le_add hprev_half hstep_le
          _ = 2 * n ^ (k + 2) * (Nat.clog 2 n + 1) := by ring
      · have hprev_half : 4 * n ^ (k + 1) * (Nat.clog 2 n + 2) ≤
            2 * n ^ (k + 2) * (Nat.clog 2 n + 2) := by
          have := Nat.mul_le_mul_right (Nat.clog 2 n + 2) hpow_step
          linarith
        have hstep_le : (2 * n + 1) + n ^ (k + 2) * (2 * Nat.clog 2 n + 2) ≤
            2 * n ^ (k + 2) * (Nat.clog 2 n + 2) := by
          have hn2 : 2 * n + 1 ≤ 2 * n ^ (k + 2) := by
            have hsq : n * n ≤ n ^ (k + 2) := by
              rw [← sq]
              exact Nat.pow_le_pow_right (by omega) (by omega)
            nlinarith
          nlinarith
        calc (kFoldSumsetSortTime (k + 1) fun m ↦ X m.castSucc).time +
            (tournamentMergeTime (translatedLists zPrev lastX)).time
          _ ≤ 4 * n ^ (k + 1) * (Nat.clog 2 n + 2) +
              ((2 * n + 1) + n ^ (k + 2) * (2 * Nat.clog 2 n + 2)) :=
              Nat.add_le_add ht_p_t ht_m_t
          _ ≤ 2 * n ^ (k + 2) * (Nat.clog 2 n + 2) + 2 * n ^ (k + 2) * (Nat.clog 2 n + 2) :=
              Nat.add_le_add hprev_half hstep_le
          _ = 4 * n ^ (k + 2) * (Nat.clog 2 n + 2) := by ring

/-- **Theorem (Sorting $k$-Fold Sumsets in $O(n^k)$ Time and Comparisons under Fixed $n$)**
(`thm:k-fold-sumset-sorting`, `main.tex:228-235, 852-913`, under the paper's explicit fixed-$n$
assumption in Note `main.tex:944-946`):
for every fixed $n \ge 2$, there exists a constant $C$ (depending only on $n$) such that for every
$k \ge 1$ and every $k$ sorted real sequences $X_1, \dots, X_k$ of length $n$,
`kFoldSumsetSort` computes the sorted $k$-fold sumset using at most $C \cdot n^k$ comparisons and
at most $C \cdot n^k$ time. -/
theorem kFoldSumsetSort_fixed_n_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℕ, ∀ (k : ℕ), 1 ≤ k → ∀ (X : Fin k → Fin n → ℝ),
      (∀ m : Fin k, Monotone (X m)) →
      (kFoldSumsetSort k X).Pairwise (· ≤ ·) ∧
      (kFoldSumsetSort k X).Perm
        ((Finset.univ : Finset (Fin k → Fin n)).toList.map (kFoldSumVal X)) ∧
      (kFoldSumsetSort k X).length = n ^ k ∧
      (kFoldSumsetSortQuery k X).eval (LEQuery.oracleOf fun a b : ℝ ↦ decide (a ≤ b)) =
        kFoldSumsetSort k X ∧
      (kFoldSumsetSortQuery k X).countQueries (LEQuery.oracleOf fun a b : ℝ ↦ decide (a ≤ b)) ≤
        C * n ^ k ∧
      (kFoldSumsetSortTime k X).ret = kFoldSumsetSort k X ∧
      (kFoldSumsetSortTime k X).time ≤ C * n ^ k := by
  refine ⟨4 * (Nat.clog 2 n + 2), fun k hk X hX ↦ ?_⟩
  obtain ⟨hsort, _, hperm, hlen⟩ := kFoldSumsetSort_correct k X hX
  obtain ⟨hq_e, hq_c, ht_r, ht_t⟩ := kFoldSumsetSort_uniform_bounds hn k hk X hX
  refine ⟨hsort, hperm, hlen, hq_e, ?_, ht_r, ?_⟩
  · nlinarith
  · nlinarith

end Papers.arxiv_2504_16393
