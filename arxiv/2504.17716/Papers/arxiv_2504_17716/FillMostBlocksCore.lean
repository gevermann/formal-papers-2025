module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bertram, "Online Metric TSP",
   arXiv:2504.17716, https://arxiv.org/abs/2504.17716. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2504_17716.BlockPartition
public import Papers.arxiv_2504_17716.Defs
public import Papers.arxiv_2504_17716.MSTProxy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# State Machine and Inductive Invariant for `Fill-Most-Blocks`

Defines the online distance-oracle state machine `FMBState`, `fmbStep`, `fmbRun`,
`fillMostBlocksArray`, and `fmbPlaceCell`, and proves its complete inductive invariant `FMBInv`
for Christian Bertram, *Online Metric TSP* (`arXiv:2504.17716`, Section 3, `main.tex:253-351`).

## Main definitions

- `FMBState`, `fmbInit`, `fmbStep`, `fmbRun`, `fillMostBlocksArray`, `fmbPlaceCell`.
- `sliceImage`, `centerFinset`, `FMBInv`.

## Main results

- `fmbStep_inv_and_mono`: one online step preserves `FMBInv` and never overwrites occupied cells.
- `fmbRun_inv`: `fmbRun` satisfies `FMBInv` at every step `t ≤ min m (halfCeil n)`.
-/

public section

namespace Papers.arxiv_2504_17716

/-! ### Online state machine for `Fill-Most-Blocks` (`main.tex:259-287`) -/

/-- State of the `Fill-Most-Blocks` subroutine after processing `step` points (`main.tex:259-287`).
All fields are pure distance-oracle quantities depending only on pairwise distances among arrival
indices `< step`. -/
structure FMBState (n : ℕ) where
  /-- Number of input points processed so far. -/
  step : ℕ
  /-- Current net radius $r \ge 0$. -/
  radius : ℝ
  /-- Arrival indices of current centers $C$. -/
  centers : List ℕ
  /-- Block assignment: `assign b = some c` means block `b` is assigned to center index `c`. -/
  assign : Fin (fmbN2 n) → Option ℕ
  /-- Number of points currently placed in each block `b`. -/
  fill : Fin (fmbN2 n) → ℕ
  /-- Partially filled array storing the arrival index placed in each cell (or `none`). -/
  arr : Fin n → Option ℕ
  /-- Step index at which the last net reset occurred (`0` before the first reset). -/
  lastResetStep : ℕ
  /-- Number of net resets performed so far. -/
  resetCount : ℕ
  /-- Chronological list of `(resetStep, mstAtReset)` for every reset performed so far. -/
  resetHistory : List (ℕ × ℝ)
  /-- Reset epoch active when each cell was filled. -/
  cellEpoch : Fin n → ℕ
  /-- Center index active when each cell was filled. -/
  cellCenter : Fin n → ℕ
  /-- Net radius active when each cell was filled. -/
  cellRadius : Fin n → ℝ
  /-- Array cell chosen on the most recent step (`0` initially). -/
  lastPlaced : ℕ

/-- Initial state of `Fill-Most-Blocks` (`main.tex:264`: `r = 0`, `C = ∅`, all blocks unassigned,
array empty). -/
def fmbInit (n : ℕ) : FMBState n where
  step := 0
  radius := 0
  centers := []
  assign := fun _ ↦ none
  fill := fun _ ↦ 0
  arr := fun _ ↦ none
  lastResetStep := 0
  resetCount := 0
  resetHistory := []
  cellEpoch := fun _ ↦ 0
  cellCenter := fun _ ↦ 0
  cellRadius := fun _ ↦ 0
  lastPlaced := 0

/-- Helper: look up entry `(i, j)` in a prefix distance matrix `D : Fin (t + 1) → Fin (t + 1) → ℝ`,
returning `0` out of range. -/
private def distLookup {t : ℕ} (D : Fin (t + 1) → Fin (t + 1) → ℝ) (i j : ℕ) : ℝ :=
  if hi : i < t + 1 then
    if hj : j < t + 1 then D ⟨i, hi⟩ ⟨j, hj⟩ else 0
  else 0

/-- Step 4(a) (`Increase-Net`): insert arrival index `t` into `s.centers` if no center lies within
distance `s.radius`. -/
private noncomputable def fmbCenters1 {n t : ℕ} (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : List ℕ := by
  classical
  exact if ∃ c ∈ s.centers, distLookup D t c ≤ s.radius then s.centers else t :: s.centers

/-- Step 4(b) reset trigger: true iff `|C| > N₁`. -/
private noncomputable def fmbDoReset {n t : ℕ} (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : Bool :=
  decide (fmbN1 n < (fmbCenters1 s D).length)

/-- Step 4(b)(ii) updated net radius. -/
private noncomputable def fmbRadius1 {n t : ℕ} (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : ℝ :=
  if fmbDoReset s D then 4 * mstWeightPseudo D / (fmbN1 n : ℝ) else s.radius

/-- Step 4(b)(iii) updated center list. -/
private noncomputable def fmbCenters2 {n t : ℕ} (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : List ℕ :=
  if fmbDoReset s D then [t] else fmbCenters1 s D

/-- Step 4(b)(i) updated block assignment after optional reset. -/
private noncomputable def fmbAssign1 {n t : ℕ} (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : Fin (fmbN2 n) → Option ℕ :=
  if fmbDoReset s D then fun _ ↦ none else s.assign

/-- Step 4(c): choose a center `c ∈ C` with `d(x_t, c) ≤ r`. -/
private noncomputable def fmbPickCenter {n t : ℕ} (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : ℕ := by
  classical
  exact match (fmbCenters2 s D).find? (fun c' ↦ decide (distLookup D t c' ≤ fmbRadius1 s D)) with
  | some c' => c'
  | none => t

/-- Step 4(d): unassign any full block assigned to `c`. -/
private noncomputable def fmbAssign2 {n t : ℕ} (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : Fin (fmbN2 n) → Option ℕ :=
  let c := fmbPickCenter s D
  fun b ↦ if fmbAssign1 s D b = some c ∧ blockLen n b ≤ s.fill b then none else fmbAssign1 s D b

/-- Available unassigned non-full blocks at step 4(e). -/
private noncomputable def fmbAvail {n t : ℕ} (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : Finset (Fin (fmbN2 n)) := by
  classical
  exact Finset.univ.filter (fun b ↦ fmbAssign2 s D b = none ∧ s.fill b < blockLen n b)

/-- Step 4(e): if no block is assigned to `c`, assign the minimum unassigned non-full block. -/
private noncomputable def fmbAssign3 {n t : ℕ} (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : Fin (fmbN2 n) → Option ℕ := by
  classical
  let c := fmbPickCenter s D
  let a2 := fmbAssign2 s D
  exact if ∃ b : Fin (fmbN2 n), a2 b = some c then a2
    else if hav : (fmbAvail s D).Nonempty then
      Function.update a2 ((fmbAvail s D).min' hav) (some c)
    else a2

/-- Step 4(f): block assigned to `c` under `fmbAssign3`. -/
private noncomputable def fmbChosenBlock {n t : ℕ} (hn : 0 < n) (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : Fin (fmbN2 n) := by
  classical
  let S : Finset (Fin (fmbN2 n)) :=
    Finset.univ.filter (fun b ↦ fmbAssign3 s D b = some (fmbPickCenter s D))
  exact if hcb : S.Nonempty then S.min' hcb else ⟨0, fmbN2_pos hn⟩

/-- Step 4(g): left-most empty cell in `fmbChosenBlock`. -/
private noncomputable def fmbCellFin {n t : ℕ} (hn : 0 < n) (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : Fin n :=
  let b := fmbChosenBlock hn s D
  let cellNat := blockStart n b + s.fill b
  if hc : cellNat < n then ⟨cellNat, hc⟩ else ⟨0, hn⟩

/-- One online step of `Fill-Most-Blocks` (`main.tex:265-285`) upon receiving point `t` with
prefix distance matrix `D : Fin (t + 1) → Fin (t + 1) → ℝ`. -/
noncomputable def fmbStep (n : ℕ) (hn : 0 < n) (t : ℕ) (s : FMBState n)
    (D : Fin (t + 1) → Fin (t + 1) → ℝ) : FMBState n :=
  let doReset := fmbDoReset s D
  let r1 := fmbRadius1 s D
  let rc1 := if doReset then s.resetCount + 1 else s.resetCount
  let b := fmbChosenBlock hn s D
  let cellFin := fmbCellFin hn s D
  { step := t + 1
    radius := r1
    centers := fmbCenters2 s D
    assign := fmbAssign3 s D
    fill := Function.update s.fill b (s.fill b + 1)
    arr := Function.update s.arr cellFin (some t)
    lastResetStep := if doReset then t else s.lastResetStep
    resetCount := rc1
    resetHistory := if doReset then s.resetHistory ++ [(t, mstWeightPseudo D)] else s.resetHistory
    cellEpoch := Function.update s.cellEpoch cellFin rc1
    cellCenter := Function.update s.cellCenter cellFin (fmbPickCenter s D)
    cellRadius := Function.update s.cellRadius cellFin r1
    lastPlaced := cellFin.1 }

/-- Run `Fill-Most-Blocks` sequentially on the first `m` points given their distance matrix `D`. -/
noncomputable def fmbRun (n : ℕ) (hn : 0 < n) :
    (m : ℕ) → (Fin m → Fin m → ℝ) → FMBState n
  | 0, _ => fmbInit n
  | m + 1, D =>
    let Dprev : Fin m → Fin m → ℝ := fun i j ↦ D i.castSucc j.castSucc
    fmbStep n hn m (fmbRun n hn m Dprev) D

/-- Step count invariant of `fmbRun`. -/
theorem fmbRun_step (n : ℕ) (hn : 0 < n) (m : ℕ) (D : Fin m → Fin m → ℝ) :
    (fmbRun n hn m D).step = m := by
  cases m with
  | zero => rfl
  | succ k => rfl

/-- Partially filled size-$n$ array of points in `M` produced by `Fill-Most-Blocks` on an online
stream `x : Fin (halfCeil n) → M` (`main.tex:253-257`). -/
noncomputable def fillMostBlocksArray {M : Type*} [MetricSpace M] (n : ℕ)
    (x : Fin (halfCeil n) → M) : Fin n → Option M :=
  if hn : 0 < n then
    let s := fmbRun n hn (halfCeil n) (distMatrix x)
    fun j ↦
      match s.arr j with
      | none => none
      | some idx => if h : idx < halfCeil n then some (x ⟨idx, h⟩) else none
  else fun _ ↦ none

/-- Cell index chosen by `Fill-Most-Blocks` at arrival step `k < halfCeil n` given the prefix
distance matrix `D : Fin (k.1 + 1) → Fin (k.1 + 1) → ℝ`. -/
noncomputable def fmbPlaceCell (n : ℕ) (hn : 0 < n) (k : Fin (halfCeil n))
    (D : Fin (k.1 + 1) → Fin (k.1 + 1) → ℝ) : Fin n :=
  let idx := (fmbRun n hn (k.1 + 1) D).lastPlaced
  if h : idx < n then ⟨idx, h⟩ else ⟨0, hn⟩

/-! ### Master Inductive Invariant for `Fill-Most-Blocks` -/

/-- Image of the slice `[a, b)` of stream `x : Fin m → M` as a `Finset M`. -/
noncomputable def sliceImage {M : Type*} [DecidableEq M] {m : ℕ} (x : Fin m → M)
    (a b : ℕ) : Finset M :=
  (Finset.univ.filter (fun i : Fin m ↦ a ≤ i.1 ∧ i.1 < b)).image x

/-- Image of the center-index list `centers` under stream `x : Fin m → M`. -/
noncomputable def centerFinset {M : Type*} [DecidableEq M] {m : ℕ} (x : Fin m → M)
    (centers : List ℕ) : Finset M :=
  (Finset.univ.filter (fun i : Fin m ↦ i.1 ∈ centers)).image x

/-- Complete inductive invariant of `FMBState n` after `t ≤ m` steps on stream `x : Fin m → M`. -/
structure FMBInv {M : Type*} [MetricSpace M] [DecidableEq M] {n m : ℕ}
    (_hn : 0 < n) (x : Fin m → M) (t : ℕ) (ht : t ≤ m) (s : FMBState n) : Prop where
  /-- Processed step count equals `t`. -/
  step_eq : s.step = t
  /-- Current net radius is nonnegative. -/
  radius_nonneg : 0 ≤ s.radius
  /-- Number of centers never exceeds $N_1 = \lfloor \sqrt{n} \rfloor$. -/
  centers_le : s.centers.length ≤ fmbN1 n
  /-- Every center index arrived strictly before step `t`. -/
  centers_lt : ∀ c ∈ s.centers, c < t
  /-- Center index list has no duplicates. -/
  centers_nodup : s.centers.Nodup
  /-- Distinct center indices correspond to distinct points in `M`. -/
  centers_inj : ∀ c₁ ∈ s.centers, ∀ c₂ ∈ s.centers, c₁ ≠ c₂ →
    ∀ (h₁ : c₁ < m) (h₂ : c₂ < m), x ⟨c₁, h₁⟩ ≠ x ⟨c₂, h₂⟩
  /-- Last reset step is at most `t`. -/
  lastReset_le : s.lastResetStep ≤ t
  /-- Current center points form an `r`-net of points arrived since the last reset. -/
  isNet : IsNet s.radius (sliceImage x s.lastResetStep t) (centerFinset x s.centers)
  /-- Each block fill count does not exceed its length. -/
  fill_le : ∀ b : Fin (fmbN2 n), s.fill b ≤ blockLen n b
  /-- Every stored arrival index in `arr` is strictly less than `t`. -/
  arr_lt : ∀ j : Fin n, ∀ idx, s.arr j = some idx → idx < t
  /-- Within each block, cells are filled contiguously from left to right. -/
  arr_block_some : ∀ (b : Fin (fmbN2 n)) (off : ℕ) (hoff : off < blockLen n b),
    (s.arr ⟨blockStart n b + off, blockStart_add_lt b hoff⟩).isSome ↔ off < s.fill b
  /-- Distinct cells hold distinct arrival indices. -/
  arr_inj : ∀ j₁ j₂ : Fin n, ∀ idx, s.arr j₁ = some idx → s.arr j₂ = some idx → j₁ = j₂
  /-- Every arrival index `< t` has been placed in some cell. -/
  arr_surj : ∀ idx < t, ∃ j : Fin n, s.arr j = some idx
  /-- Total points across all blocks equals `t`. -/
  sum_fill : ∑ b : Fin (fmbN2 n), s.fill b = t
  /-- Assigned blocks map to current centers and contain at least one point. -/
  assign_mem : ∀ b c, s.assign b = some c → c ∈ s.centers ∧ 1 ≤ s.fill b
  /-- At most one block is assigned to each center. -/
  assign_inj : ∀ b₁ b₂ c, s.assign b₁ = some c → s.assign b₂ = some c → b₁ = b₂
  /-- Recorded reset epoch of every occupied cell is at most `resetCount`. -/
  cellEpoch_le : ∀ j : Fin n, (s.arr j).isSome → s.cellEpoch j ≤ s.resetCount
  /-- Every occupied point lies within its recorded `cellRadius` of its `cellCenter`. -/
  cell_ball : ∀ (j : Fin n) (idx : ℕ) (hj : s.arr j = some idx),
    ∃ hc : s.cellCenter j < m,
      dist (x ⟨idx, Nat.lt_of_lt_of_le (arr_lt j idx hj) ht⟩) (x ⟨s.cellCenter j, hc⟩) ≤
        s.cellRadius j
  /-- Any cell filled in the current epoch records `s.radius`, and while its block stays non-full,
  the block stays assigned to that cell's center. -/
  cell_cur_epoch : ∀ (b : Fin (fmbN2 n)) (off : ℕ) (hoff : off < blockLen n b),
    off < s.fill b →
    s.cellEpoch ⟨blockStart n b + off, blockStart_add_lt b hoff⟩ = s.resetCount →
    s.cellRadius ⟨blockStart n b + off, blockStart_add_lt b hoff⟩ = s.radius ∧
      (s.fill b < blockLen n b →
        s.assign b = some (s.cellCenter ⟨blockStart n b + off, blockStart_add_lt b hoff⟩))
  /-- Reset epochs are nondecreasing from left to right inside each block. -/
  adj_mono : ∀ (b : Fin (fmbN2 n)) (off : ℕ) (hoff : off + 1 < s.fill b),
    s.cellEpoch ⟨blockStart n b + off, blockStart_add_lt b (by have := fill_le b; omega)⟩ ≤
      s.cellEpoch ⟨blockStart n b + (off + 1), blockStart_add_lt b (by have := fill_le b; omega)⟩
  /-- Neighboring cells in the same block filled during the same epoch lie at distance at most
  `8 * OPT(x) / N₁`. -/
  adj_same_epoch : ∀ (b : Fin (fmbN2 n)) (off : ℕ) (hoff : off + 1 < s.fill b),
    let j₁ : Fin n := ⟨blockStart n b + off, blockStart_add_lt b (by have := fill_le b; omega)⟩
    let j₂ : Fin n := ⟨blockStart n b + (off + 1),
      blockStart_add_lt b (by have := fill_le b; omega)⟩
    s.cellEpoch j₁ = s.cellEpoch j₂ →
    ∀ (i₁ i₂ : ℕ) (h1 : s.arr j₁ = some i₁) (h2 : s.arr j₂ = some i₂),
      dist (x ⟨i₁, Nat.lt_of_lt_of_le (arr_lt j₁ i₁ h1) ht⟩)
           (x ⟨i₂, Nat.lt_of_lt_of_le (arr_lt j₂ i₂ h2) ht⟩) ≤
        8 * optSeq x / (fmbN1 n : ℝ)
  /-- `resetHistory` length matches `resetCount`. -/
  resetHistory_len : s.resetHistory.length = s.resetCount
  /-- Current radius equals `4 * MST / N₁` of the most recent reset (or `0` before any reset). -/
  radius_eq :
    s.radius =
      if h : 0 < s.resetCount then
        4 * (s.resetHistory[s.resetCount - 1]'(by rw [resetHistory_len]; omega)).2 / (fmbN1 n : ℝ)
      else 0
  /-- Each recorded reset stores its step `< t` and exact prefix MST weight. -/
  resetHistory_spec : ∀ (k : ℕ) (hk : k < s.resetHistory.length),
    let p := s.resetHistory[k]
    p.1 < t ∧ p.2 = mstWeight (sliceImage x 0 (p.1 + 1))
  /-- Successive reset MST weights double at each reset. -/
  resetHistory_doubling : ∀ (k : ℕ) (hk : k + 1 < s.resetHistory.length),
    2 * (s.resetHistory[k]).2 ≤ (s.resetHistory[k + 1]).2
  /-- Any cell filled during epoch `≤ k` arrived at or before the `(k + 1)`-th reset. -/
  epoch_arrival_le : ∀ (j : Fin n) (idx : ℕ), s.arr j = some idx →
    ∀ (k : ℕ) (hk : k < s.resetHistory.length),
      s.cellEpoch j ≤ k → idx ≤ (s.resetHistory[k]).1
  /-- When `t > 0`, `lastPlaced` is a valid index holding arrival `t - 1`. -/
  lastPlaced_lt : t = 0 ∨ ∃ h : s.lastPlaced < n, s.arr ⟨s.lastPlaced, h⟩ = some (t - 1)

/-- Base case: `fmbInit n` satisfies `FMBInv` at step `t = 0`. -/
private theorem fmbInit_inv {M : Type*} [MetricSpace M] [DecidableEq M] {n m : ℕ}
    (hn : 0 < n) (x : Fin m → M) :
    FMBInv hn x 0 (Nat.zero_le m) (fmbInit n) where
  step_eq := rfl
  radius_nonneg := le_rfl
  centers_le := Nat.zero_le _
  centers_lt _ h := by cases h
  centers_nodup := List.nodup_nil
  centers_inj _ h := by cases h
  lastReset_le := le_rfl
  isNet := by
    change IsNet 0 (sliceImage x 0 0) (centerFinset x [])
    have h1 : sliceImage x 0 0 = ∅ := by ext y; simp [sliceImage]
    have h2 : centerFinset x [] = ∅ := by ext y; simp [centerFinset]
    rw [h1, h2]
    exact isNet_empty le_rfl
  fill_le _ := Nat.zero_le _
  arr_lt _ _ h := by simp [fmbInit] at h
  arr_block_some _ _ _ := by simp [fmbInit]
  arr_inj _ _ _ h := by simp [fmbInit] at h
  arr_surj _ h := by omega
  sum_fill := by simp [fmbInit]
  assign_mem _ _ h := by simp [fmbInit] at h
  assign_inj _ _ _ h := by simp [fmbInit] at h
  cellEpoch_le _ h := by simp [fmbInit] at h
  cell_ball _ _ h := by simp [fmbInit] at h
  cell_cur_epoch _ _ _ h := by simp [fmbInit] at h
  adj_mono _ _ h := by simp [fmbInit] at h
  adj_same_epoch _ _ h := by simp [fmbInit] at h
  resetHistory_len := rfl
  radius_eq := by simp [fmbInit]
  resetHistory_spec _ hk := by simp [fmbInit] at hk
  resetHistory_doubling _ hk := by simp [fmbInit] at hk
  epoch_arrival_le _ _ h := by simp [fmbInit] at h
  lastPlaced_lt := Or.inl rfl

/-- Cardinality of `centerFinset x centers` equals `centers.length` under injectivity. -/
private theorem card_centerFinset_eq_length {M : Type*} [DecidableEq M] {m : ℕ}
    (x : Fin m → M) {centers : List ℕ}
    (hlt : ∀ c ∈ centers, c < m)
    (hnodup : centers.Nodup)
    (hinj : ∀ c₁ ∈ centers, ∀ c₂ ∈ centers, c₁ ≠ c₂ →
      ∀ (h₁ : c₁ < m) (h₂ : c₂ < m), x ⟨c₁, h₁⟩ ≠ x ⟨c₂, h₂⟩) :
    (centerFinset x centers).card = centers.length := by
  classical
  have h1 :
      centerFinset x centers =
        (centers.attach.map (fun c ↦ x ⟨c.1, hlt c.1 c.2⟩)).toFinset := by
    ext y
    simp only [centerFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_map, List.mem_attach, Subtype.exists]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.1, hi, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hlt c hc⟩, hc, rfl⟩
  rw [h1, List.toFinset_card_of_nodup]
  · simp
  · rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnodup)]
    intro a _ b _ hab
    by_contra hne
    have hval : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    exact hinj a.1 a.2 b.1 b.2 hval (hlt a.1 a.2) (hlt b.1 b.2) hab

/-- Helper: `distLookup` on `distMatrix` agrees with `dist`. -/
private theorem distLookup_distMatrix {M : Type*} [PseudoMetricSpace M] {t : ℕ}
    (x : Fin (t + 1) → M) {i j : ℕ} (hi : i < t + 1) (hj : j < t + 1) :
    distLookup (distMatrix x) i j = dist (x ⟨i, hi⟩) (x ⟨j, hj⟩) := by
  unfold distLookup
  simp only [hi, hj, ↓reduceDIte, distMatrix_apply]

/-- Inductive step: `fmbStep` preserves `FMBInv` and never overwrites already-occupied cells. -/
theorem fmbStep_inv_and_mono {M : Type*} [MetricSpace M] [DecidableEq M] {n m t : ℕ}
    (hn : 0 < n) (x : Fin m → M) (ht_half : t < halfCeil n) (ht_m : t + 1 ≤ m)
    (s : FMBState n) (hinv : FMBInv hn x t (Nat.le_of_succ_le ht_m) s) :
    let xPref : Fin (t + 1) → M := fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 ht_m⟩
    let D : Fin (t + 1) → Fin (t + 1) → ℝ := distMatrix xPref
    FMBInv hn x (t + 1) ht_m (fmbStep n hn t s D) ∧
      ∀ (j : Fin n) (idx : ℕ), s.arr j = some idx → (fmbStep n hn t s D).arr j = some idx := by
  classical
  intro xPref D
  have hD_lookup : ∀ {i j : ℕ} (hi : i < t + 1) (hj : j < t + 1),
      distLookup D i j = dist (x ⟨i, Nat.lt_of_lt_of_le hi ht_m⟩)
        (x ⟨j, Nat.lt_of_lt_of_le hj ht_m⟩) := fun hi hj ↦
    distLookup_distMatrix xPref hi hj
  have hD_mst : mstWeightPseudo D = mstWeight (sliceImage x 0 (t + 1)) := by
    rw [show D = distMatrix xPref from rfl, mstWeightPseudo_distMatrix]
    congr 1
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, sliceImage, Finset.mem_filter,
      Nat.zero_le]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 ht_m⟩, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.1, hi⟩, rfl⟩
  let x_t : M := x ⟨t, ht_m⟩
  let hit : Prop := ∃ c ∈ s.centers, distLookup D t c ≤ s.radius
  -- Step 4(a) properties for `fmbCenters1 s D`
  have hcenters₁_if :
      fmbCenters1 s D = if hit then s.centers else t :: s.centers := by
    unfold fmbCenters1; by_cases h : hit <;> simp [hit, h]
  have hcenters₁_lt : ∀ c ∈ fmbCenters1 s D, c < t + 1 := by
    rw [hcenters₁_if]
    intro c hc
    by_cases hhit : hit
    · simp only [hhit, ↓reduceIte] at hc; exact Nat.lt_succ_of_lt (hinv.centers_lt c hc)
    · simp only [hhit, ↓reduceIte, List.mem_cons] at hc
      rcases hc with hct | hc'
      · rw [hct]; exact Nat.lt_succ_self t
      · exact Nat.lt_succ_of_lt (hinv.centers_lt c hc')
  have hcenters₁_nodup : (fmbCenters1 s D).Nodup := by
    rw [hcenters₁_if]
    by_cases hhit : hit
    · simp only [hhit, ↓reduceIte]; exact hinv.centers_nodup
    · simp only [hhit, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem ↦ Nat.lt_irrefl t (hinv.centers_lt t hmem), hinv.centers_nodup⟩
  have hcenters₁_inj : ∀ c₁ ∈ fmbCenters1 s D, ∀ c₂ ∈ fmbCenters1 s D, c₁ ≠ c₂ →
      ∀ (h₁ : c₁ < m) (h₂ : c₂ < m), x ⟨c₁, h₁⟩ ≠ x ⟨c₂, h₂⟩ := by
    rw [hcenters₁_if]
    by_cases hhit : hit
    · simp only [hhit, ↓reduceIte]; exact hinv.centers_inj
    · simp only [hhit, ↓reduceIte]
      have hfar : ∀ (c : ℕ) (hc : c ∈ s.centers), s.radius < dist x_t (x ⟨c, Nat.lt_of_lt_of_le
          (Nat.lt_succ_of_lt (hinv.centers_lt c hc)) ht_m⟩) := by
        intro c hc
        have hlt := lt_of_not_ge (fun hle ↦ hhit ⟨c, hc, hle⟩)
        rwa [hD_lookup (Nat.lt_succ_self t) (Nat.lt_succ_of_lt (hinv.centers_lt c hc))] at hlt
      intro c₁ hc₁ c₂ hc₂ hne h₁ h₂ heq
      rcases List.mem_cons.mp hc₁ with hc1t | hc₁' <;>
        rcases List.mem_cons.mp hc₂ with hc2t | hc₂'
      · exact hne (hc1t.trans hc2t.symm)
      · have h1' : (⟨c₁, h₁⟩ : Fin m) = ⟨t, ht_m⟩ := Fin.ext hc1t
        have h2' : (⟨c₂, h₂⟩ : Fin m) = ⟨c₂, Nat.lt_of_lt_of_le
            (Nat.lt_succ_of_lt (hinv.centers_lt c₂ hc₂')) ht_m⟩ := rfl
        have := hfar c₂ hc₂'
        rw [show x_t = x ⟨c₁, h₁⟩ from by rw [h1'], ← h2', heq, dist_self] at this
        linarith [hinv.radius_nonneg]
      · have h2' : (⟨c₂, h₂⟩ : Fin m) = ⟨t, ht_m⟩ := Fin.ext hc2t
        have h1' : (⟨c₁, h₁⟩ : Fin m) = ⟨c₁, Nat.lt_of_lt_of_le
            (Nat.lt_succ_of_lt (hinv.centers_lt c₁ hc₁')) ht_m⟩ := rfl
        have := hfar c₁ hc₁'
        rw [show x_t = x ⟨c₂, h₂⟩ from by rw [h2'], ← h1', ← heq, dist_self] at this
        linarith [hinv.radius_nonneg]
      · exact hinv.centers_inj c₁ hc₁' c₂ hc₂' hne h₁ h₂ heq
  have hslice_step : sliceImage x s.lastResetStep (t + 1) =
      insert x_t (sliceImage x s.lastResetStep t) := by
    ext y
    simp only [sliceImage, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨i, ⟨hle, hlt⟩, rfl⟩
      by_cases hit' : i.1 = t
      · left; congr 1; exact Fin.ext hit'
      · right; exact ⟨i, ⟨hle, by omega⟩, rfl⟩
    · rintro (rfl | ⟨i, ⟨hle, hlt⟩, rfl⟩)
      · exact ⟨⟨t, ht_m⟩, ⟨hinv.lastReset_le, Nat.lt_succ_self t⟩, rfl⟩
      · exact ⟨i, ⟨hle, Nat.lt_succ_of_lt hlt⟩, rfl⟩
  have hcenterFinset₁ : centerFinset x (fmbCenters1 s D) =
      increaseNet (centerFinset x s.centers) s.radius x_t := by
    have hhit_iff : hit ↔ ∃ y ∈ centerFinset x s.centers, dist x_t y ≤ s.radius := by
      constructor
      · rintro ⟨c, hc, hle⟩
        have hct : c < t := hinv.centers_lt c hc
        rw [hD_lookup (Nat.lt_succ_self t) (Nat.lt_succ_of_lt hct)] at hle
        exact ⟨x ⟨c, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hct) ht_m⟩,
          Finset.mem_image.mpr ⟨⟨c, _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩, hle⟩
      · rintro ⟨y, hy, hle⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        have hic : i.1 ∈ s.centers := (Finset.mem_filter.mp hi).2
        have hit' : i.1 < t := hinv.centers_lt i.1 hic
        refine ⟨i.1, hic, ?_⟩
        rw [hD_lookup (Nat.lt_succ_self t) (Nat.lt_succ_of_lt hit')]
        exact hle
    rw [hcenters₁_if]
    by_cases hhit : hit
    · simp only [hhit, ↓reduceIte, increaseNet_of_exists (hhit_iff.mp hhit)]
    · simp only [hhit, ↓reduceIte, increaseNet_of_not_exists (mt hhit_iff.mpr hhit)]
      ext y
      simp only [centerFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_cons, Finset.mem_insert]
      constructor
      · rintro ⟨i, hi | hi, rfl⟩
        · left; congr 1; exact Fin.ext hi
        · right; exact ⟨i, hi, rfl⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨⟨t, ht_m⟩, Or.inl rfl, rfl⟩
        · exact ⟨i, Or.inr hi, rfl⟩
  have hnet₁ :
      IsNet s.radius (sliceImage x s.lastResetStep (t + 1)) (centerFinset x (fmbCenters1 s D)) := by
    rw [hslice_step, hcenterFinset₁]
    exact (increaseNet_isNet hinv.isNet x_t).2
  -- Step 4(b) properties
  have hN1_pos : (0 : ℝ) < (fmbN1 n : ℝ) := by exact_mod_cast fmbN1_pos hn
  have hmstNow_nonneg : 0 ≤ mstWeightPseudo D := by rw [hD_mst]; exact mstWeight_nonneg _
  have hradius₁_nonneg : 0 ≤ fmbRadius1 s D := by
    unfold fmbRadius1
    cases h : fmbDoReset s D
    · simp [hinv.radius_nonneg]
    · simp only [↓reduceIte]; positivity
  have hcenters₂_le : (fmbCenters2 s D).length ≤ fmbN1 n := by
    unfold fmbCenters2
    cases h : fmbDoReset s D
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬(fmbN1 n < (fmbCenters1 s D).length) := by
        unfold fmbDoReset at h; simpa using h
      omega
    · simp only [↓reduceIte, List.length_singleton]; exact fmbN1_pos hn
  have hcenters₂_lt : ∀ c ∈ fmbCenters2 s D, c < t + 1 := by
    unfold fmbCenters2
    cases h : fmbDoReset s D
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hcenters₁_lt
    · simp only [↓reduceIte, List.mem_singleton]
      intro c' hc'; rw [hc']; exact Nat.lt_succ_self t
  have hcenters₂_nodup : (fmbCenters2 s D).Nodup := by
    unfold fmbCenters2
    cases h : fmbDoReset s D
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hcenters₁_nodup
    · simp only [↓reduceIte, List.nodup_singleton]
  have hcenters₂_inj : ∀ c₁ ∈ fmbCenters2 s D, ∀ c₂ ∈ fmbCenters2 s D, c₁ ≠ c₂ →
      ∀ (h₁ : c₁ < m) (h₂ : c₂ < m), x ⟨c₁, h₁⟩ ≠ x ⟨c₂, h₂⟩ := by
    unfold fmbCenters2
    cases h : fmbDoReset s D
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hcenters₁_inj
    · simp only [↓reduceIte, List.mem_singleton]
      intro c₁ h1 c₂ h2 hne; exact absurd (h1.trans h2.symm) hne
  have hnet₂ :
      IsNet (fmbRadius1 s D)
        (sliceImage x (if fmbDoReset s D then t else s.lastResetStep) (t + 1))
        (centerFinset x (fmbCenters2 s D)) := by
    cases hdr : fmbDoReset s D
    · simp only [fmbRadius1, fmbCenters2, hdr, Bool.false_eq_true, ↓reduceIte]
      exact hnet₁
    · simp only [fmbCenters2, hdr, ↓reduceIte]
      have hs : sliceImage x t (t + 1) = {x_t} := by
        ext y
        simp only [sliceImage, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
          congr 1
          apply Fin.ext
          change i.1 = t
          omega
        · rintro rfl; exact ⟨⟨t, ht_m⟩, ⟨le_rfl, Nat.lt_succ_self t⟩, rfl⟩
      have hc : centerFinset x [t] = {x_t} := by
        ext y
        simp only [centerFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_singleton, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, rfl⟩; congr 1; exact Fin.ext hi
        · rintro rfl; exact ⟨⟨t, ht_m⟩, rfl, rfl⟩
      rw [hs, hc]
      exact isNet_singleton hradius₁_nonneg x_t
  -- Step 4(c): `fmbPickCenter` lies in `fmbCenters2` with distance `≤ fmbRadius1`
  set c := fmbPickCenter s D
  have hex_center : ∃ c' ∈ fmbCenters2 s D, distLookup D t c' ≤ fmbRadius1 s D := by
    have hxt_mem : x_t ∈ sliceImage x (if fmbDoReset s D then t else s.lastResetStep) (t + 1) := by
      refine Finset.mem_image.mpr ⟨⟨t, ht_m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        Nat.lt_succ_self t⟩, rfl⟩
      cases fmbDoReset s D
      · simp [hinv.lastReset_le]
      · simp
    obtain ⟨y, hyC, hdy⟩ := hnet₂.2.2.1 x_t hxt_mem
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hyC
    have hiC : i.1 ∈ fmbCenters2 s D := (Finset.mem_filter.mp hi).2
    refine ⟨i.1, hiC, ?_⟩
    rw [hD_lookup (Nat.lt_succ_self t) (hcenters₂_lt i.1 hiC), dist_comm]
    exact hdy
  have hc_spec : c ∈ fmbCenters2 s D ∧ distLookup D t c ≤ fmbRadius1 s D := by
    change fmbPickCenter s D ∈ fmbCenters2 s D ∧ distLookup D t (fmbPickCenter s D) ≤ fmbRadius1 s D
    unfold fmbPickCenter
    generalize hf : (fmbCenters2 s D).find? (fun c' ↦ _) = res
    cases res with
    | none =>
      exfalso
      have hall := List.find?_eq_none.mp hf
      obtain ⟨c', hc', hd⟩ := hex_center
      have := hall c' hc'
      simp [hd] at this
    | some c' =>
      have hc'mem : c' ∈ fmbCenters2 s D := List.mem_of_find?_eq_some hf
      have hc'pred := List.find?_some hf
      exact ⟨hc'mem, by simpa using hc'pred⟩
  have hc_lt : c < t + 1 := hcenters₂_lt c hc_spec.1
  have hc_dist : dist x_t (x ⟨c, Nat.lt_of_lt_of_le hc_lt ht_m⟩) ≤ fmbRadius1 s D := by
    have := hc_spec.2
    rwa [hD_lookup (Nat.lt_succ_self t) hc_lt] at this
  -- Step 4(d) properties for `fmbAssign1` and `fmbAssign2`
  have hassign₁_mem : ∀ b c', fmbAssign1 s D b = some c' → c' ∈ fmbCenters2 s D ∧ 1 ≤ s.fill b := by
    intro b c' hb
    cases hdr : fmbDoReset s D
    · simp only [fmbAssign1, fmbCenters2, hdr, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      obtain ⟨hcmem, hfill⟩ := hinv.assign_mem b c' hb
      refine ⟨?_, hfill⟩
      rw [hcenters₁_if]
      by_cases hhit : hit
      · simp [hhit, hcmem]
      · simp [hhit, hcmem]
    · simp [fmbAssign1, hdr] at hb
  have hassign₁_inj : ∀ b₁ b₂ c',
      fmbAssign1 s D b₁ = some c' → fmbAssign1 s D b₂ = some c' → b₁ = b₂ := by
    intro b₁ b₂ c' h1 h2
    cases hdr : fmbDoReset s D
    · simp only [fmbAssign1, hdr, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact hinv.assign_inj b₁ b₂ c' h1 h2
    · simp [fmbAssign1, hdr] at h1
  have hassign₂_mem : ∀ b c', fmbAssign2 s D b = some c' → c' ∈ fmbCenters2 s D ∧ 1 ≤ s.fill b := by
    intro b c' hb
    simp only [fmbAssign2] at hb
    by_cases hfull : fmbAssign1 s D b = some (fmbPickCenter s D) ∧ blockLen n b ≤ s.fill b
    · simp only [hfull] at hb; cases hb
    · simp only [hfull] at hb; exact hassign₁_mem b c' hb
  have hassign₂_inj : ∀ b₁ b₂ c',
      fmbAssign2 s D b₁ = some c' → fmbAssign2 s D b₂ = some c' → b₁ = b₂ := by
    intro b₁ b₂ c' h1 h2
    simp only [fmbAssign2] at h1 h2
    by_cases hf1 : fmbAssign1 s D b₁ = some (fmbPickCenter s D) ∧ blockLen n b₁ ≤ s.fill b₁
    · simp only [hf1] at h1; cases h1
    · simp only [hf1] at h1
      by_cases hf2 : fmbAssign1 s D b₂ = some (fmbPickCenter s D) ∧ blockLen n b₂ ≤ s.fill b₂
      · simp only [hf2] at h2; cases h2
      · simp only [hf2] at h2
        exact hassign₁_inj b₁ b₂ c' h1 h2
  -- Step 4(e) properties for `fmbAssign3` (Claim 2)
  have hassign₃_exists :
      ∃ b : Fin (fmbN2 n), fmbAssign3 s D b = some c ∧ s.fill b < blockLen n b := by
    by_cases hex2 : ∃ b : Fin (fmbN2 n), fmbAssign2 s D b = some c
    · obtain ⟨b, hb⟩ := hex2
      have hnotfull : s.fill b < blockLen n b := by
        by_contra hge
        have hge' : blockLen n b ≤ s.fill b := Nat.le_of_not_lt hge
        simp only [fmbAssign2] at hb
        by_cases h1 : fmbAssign1 s D b = some c
        · simp [c, h1, hge'] at hb
        · simp [c, h1] at hb
      refine ⟨b, ?_, hnotfull⟩
      have hex2' : ∃ b', fmbAssign2 s D b' = some (fmbPickCenter s D) := ⟨b, hb⟩
      simp only [fmbAssign3, hex2', ↓reduceIte]
      exact hb
    · have hcard_asg :
          (Finset.univ.filter fun b : Fin (fmbN2 n) ↦
            (fmbAssign2 s D b).isSome ∧ s.fill b < blockLen n b).card ≤ fmbN1 n - 1 := by
        let S_asg := Finset.univ.filter fun b : Fin (fmbN2 n) ↦
          (fmbAssign2 s D b).isSome ∧ s.fill b < blockLen n b
        let f : Fin (fmbN2 n) → ℕ := fun b ↦ (fmbAssign2 s D b).getD 0
        have hf_inj : Set.InjOn f ↑S_asg := by
          intro b₁ hb₁ b₂ hb₂ heq
          have h1 := (Finset.mem_filter.mp hb₁).2.1
          have h2 := (Finset.mem_filter.mp hb₂).2.1
          cases ha₁ : fmbAssign2 s D b₁ with
          | none => simp [ha₁] at h1
          | some c₁ =>
            cases ha₂ : fmbAssign2 s D b₂ with
            | none => simp [ha₂] at h2
            | some c₂ =>
              have hc12 : c₁ = c₂ := by simpa [f, ha₁, ha₂] using heq
              subst hc12
              exact hassign₂_inj b₁ b₂ c₁ ha₁ ha₂
        have hf_sub : S_asg.image f ⊆ (fmbCenters2 s D).toFinset.erase c := by
          intro c' hc'
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc'
          have h1 := (Finset.mem_filter.mp hb).2.1
          cases ha : fmbAssign2 s D b with
          | none => simp [ha] at h1
          | some c₀ =>
            have hne : c₀ ≠ c := fun heq ↦ hex2 ⟨b, heq ▸ ha⟩
            have hmem : c₀ ∈ fmbCenters2 s D := (hassign₂_mem b c₀ ha).1
            simp only [f, ha, Option.getD_some, Finset.mem_erase, List.mem_toFinset]
            exact ⟨hne, hmem⟩
        have hc_in : c ∈ (fmbCenters2 s D).toFinset := List.mem_toFinset.mpr hc_spec.1
        calc
          S_asg.card = (S_asg.image f).card := (Finset.card_image_of_injOn hf_inj).symm
          _ ≤ ((fmbCenters2 s D).toFinset.erase c).card := Finset.card_le_card hf_sub
          _ = (fmbCenters2 s D).toFinset.card - 1 := Finset.card_erase_of_mem hc_in
          _ = (fmbCenters2 s D).length - 1 := by rw [List.toFinset_card_of_nodup hcenters₂_nodup]
          _ ≤ fmbN1 n - 1 := Nat.sub_le_sub_right hcenters₂_le 1
      have hav_ex := exists_unassigned_nonfull_block hn (fmbAssign2 s D) s.fill
        (hinv.sum_fill.symm ▸ ht_half) (fun b c' h ↦ (hassign₂_mem b c' h).2) hcard_asg
      have hav : (fmbAvail s D).Nonempty := by
        obtain ⟨b₀, hb₀1, hb₀2⟩ := hav_ex
        exact ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀1, hb₀2⟩⟩
      let b₀ := (fmbAvail s D).min' hav
      have hb₀_spec : fmbAssign2 s D b₀ = none ∧ s.fill b₀ < blockLen n b₀ :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hav)).2
      refine ⟨b₀, ?_, hb₀_spec.2⟩
      have hex2' : ¬∃ b', fmbAssign2 s D b' = some (fmbPickCenter s D) := hex2
      simp only [fmbAssign3, hex2', ↓reduceIte, hav, ↓reduceDIte]
      exact Function.update_self b₀ (some c) (fmbAssign2 s D)
  have hassign₃_inj : ∀ b₁ b₂ c',
      fmbAssign3 s D b₁ = some c' → fmbAssign3 s D b₂ = some c' → b₁ = b₂ := by
    intro b₁ b₂ c' h1 h2
    simp only [fmbAssign3] at h1 h2
    split_ifs at h1 h2 with hex2 hav
    · exact hassign₂_inj b₁ b₂ c' h1 h2
    · let b₀ := (fmbAvail s D).min' hav
      by_cases hb1 : b₁ = b₀ <;> by_cases hb2 : b₂ = b₀
      · exact hb1.trans hb2.symm
      · subst hb1
        rw [Function.update_self] at h1
        rw [Function.update_of_ne hb2] at h2
        exact absurd ⟨b₂, (Option.some.inj h1).symm ▸ h2⟩ hex2
      · subst hb2
        rw [Function.update_self] at h2
        rw [Function.update_of_ne hb1] at h1
        exact absurd ⟨b₁, (Option.some.inj h2).symm ▸ h1⟩ hex2
      · rw [Function.update_of_ne hb1] at h1
        rw [Function.update_of_ne hb2] at h2
        exact hassign₂_inj b₁ b₂ c' h1 h2
    · exact hassign₂_inj b₁ b₂ c' h1 h2
  -- Step 4(f)-(g): chosen block `b` and cell `cellFin`
  set b := fmbChosenBlock hn s D
  set cellFin := fmbCellFin hn s D
  have hb_asg : fmbAssign3 s D b = some c := by
    unfold b fmbChosenBlock
    have hcb : (Finset.univ.filter fun b' ↦ fmbAssign3 s D b' = some c).Nonempty := by
      obtain ⟨b₀, hb₀, _⟩ := hassign₃_exists
      exact ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀⟩⟩
    rw [dite_eq_left_of_eq_true (eq_true hcb)]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hcb)).2
  have hb_nonfull : s.fill b < blockLen n b := by
    obtain ⟨b₀, hb₀, hlt₀⟩ := hassign₃_exists
    have : b = b₀ := hassign₃_inj b b₀ c hb_asg hb₀
    exact this ▸ hlt₀
  have hcell_lt : blockStart n b + s.fill b < n := blockStart_add_lt b hb_nonfull
  have hcell_eq : cellFin = ⟨blockStart n b + s.fill b, hcell_lt⟩ := by
    unfold cellFin fmbCellFin
    exact dite_eq_left_of_eq_true (eq_true hcell_lt)
  have hcell_none : s.arr cellFin = none := by
    rw [hcell_eq]
    have := (hinv.arr_block_some b (s.fill b) hb_nonfull).not.mpr (lt_irrefl _)
    cases h : s.arr ⟨blockStart n b + s.fill b, hcell_lt⟩ with
    | none => rfl
    | some _ => simp [h] at this
  -- Reset doubling bound when `fmbDoReset s D = true`
  have hreset_double :
      fmbDoReset s D = true → ∀ (k : ℕ) (hk : k < s.resetHistory.length),
        k + 1 = s.resetHistory.length → 2 * (s.resetHistory[k]).2 ≤ mstWeightPseudo D := by
    intro hdr k hk hlast
    have hRpos : 0 < s.resetCount := by have := hinv.resetHistory_len; omega
    have hr_old : s.radius = 4 * (s.resetHistory[k]).2 / (fmbN1 n : ℝ) := by
      rw [hinv.radius_eq, dite_eq_left_of_eq_true (eq_true hRpos)]
      have hidx : s.resetCount - 1 = k := by have := hinv.resetHistory_len; omega
      simp [hidx]
    have hgt : fmbN1 n < (fmbCenters1 s D).length := by
      unfold fmbDoReset at hdr; exact of_decide_eq_true hdr
    have hcard_eq : (centerFinset x (fmbCenters1 s D)).card = (fmbCenters1 s D).length :=
      card_centerFinset_eq_length x
        (fun c' hc' ↦ Nat.lt_of_lt_of_le (hcenters₁_lt c' hc') ht_m)
        hcenters₁_nodup hcenters₁_inj
    have hsub_full : centerFinset x (fmbCenters1 s D) ⊆ sliceImage x 0 (t + 1) := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have hiC : i.1 ∈ fmbCenters1 s D := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, Nat.zero_le _, hcenters₁_lt i.1 hiC⟩, rfl⟩
    have hnetsz :=
      separated_subset_le_two_mul_mstWeight hinv.radius_nonneg hsub_full hnet₁.2.2.2
    rw [hcard_eq, hr_old, ← hD_mst] at hnetsz
    have hgeN1 : (fmbN1 n : ℝ) ≤ ((fmbCenters1 s D).length : ℝ) - 1 := by
      have hnat : fmbN1 n + 1 ≤ (fmbCenters1 s D).length := hgt
      have hreal : (fmbN1 n : ℝ) + 1 ≤ ((fmbCenters1 s D).length : ℝ) := by exact_mod_cast hnat
      linarith
    have hM_nonneg : 0 ≤ (s.resetHistory[k]).2 := by
      rw [(hinv.resetHistory_spec k hk).2]; exact mstWeight_nonneg _
    have hmul_le :
        (fmbN1 n : ℝ) * (4 * (s.resetHistory[k]).2 / (fmbN1 n : ℝ)) ≤
          (((fmbCenters1 s D).length : ℝ) - 1) * (4 * (s.resetHistory[k]).2 / (fmbN1 n : ℝ)) :=
      mul_le_mul_of_nonneg_right hgeN1 (by positivity)
    have hcancel : (fmbN1 n : ℝ) * (4 * (s.resetHistory[k]).2 / (fmbN1 n : ℝ)) =
        4 * (s.resetHistory[k]).2 := by
      field_simp [ne_of_gt hN1_pos]
    linarith
  -- Upper bound `s.radius ≤ 4 * optSeq x / N₁`
  have hradius_le_opt : s.radius ≤ 4 * optSeq x / (fmbN1 n : ℝ) := by
    rw [hinv.radius_eq]
    split_ifs with hR
    · have hk : s.resetCount - 1 < s.resetHistory.length := by
        rw [hinv.resetHistory_len]; omega
      have hmst_eq := (hinv.resetHistory_spec (s.resetCount - 1) hk).2
      have hsub : sliceImage x 0 ((s.resetHistory[s.resetCount - 1]'hk).1 + 1) ⊆
          Finset.univ.image x := by
        intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image_of_mem x (Finset.mem_univ i)
      have hmst_le : (s.resetHistory[s.resetCount - 1]'hk).2 ≤ optSeq x := by
        rw [hmst_eq, optSeq_eq_optSet_image]
        exact le_trans (mstWeight_le_optSet _) (optSet_mono hsub)
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hN1_pos)
    · have := optSeq_nonneg x
      positivity
  -- Helper: if `fmbAssign2 s D b' = some c₀`, then `fmbAssign3 s D b' = some c₀`
  have hassign₂_to_₃ : ∀ b' c₀, fmbAssign2 s D b' = some c₀ → fmbAssign3 s D b' = some c₀ := by
    intro b' c₀ hb'
    unfold fmbAssign3
    split_ifs with hex2 hav
    · exact hb'
    · have hb'ne : b' ≠ (fmbAvail s D).min' hav := by
        intro heq
        have hnone := (Finset.mem_filter.mp (Finset.min'_mem _ hav)).2.1
        rw [heq, hnone] at hb'
        cases hb'
      rw [Function.update_of_ne hb'ne]; exact hb'
    · exact hb'
  -- Assemble `FMBInv` and irrevocable non-overwriting
  refine ⟨
    { step_eq := rfl
      radius_nonneg := hradius₁_nonneg
      centers_le := hcenters₂_le
      centers_lt := hcenters₂_lt
      centers_nodup := hcenters₂_nodup
      centers_inj := hcenters₂_inj
      lastReset_le := by
        change (if fmbDoReset s D then t else s.lastResetStep) ≤ t + 1
        cases fmbDoReset s D
        · simp [Nat.le_succ_of_le hinv.lastReset_le]
        · simp
      isNet := hnet₂
      fill_le := by
        intro b'
        change Function.update s.fill b (s.fill b + 1) b' ≤ blockLen n b'
        by_cases hb' : b' = b
        · subst hb'; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hb']; exact hinv.fill_le b'
      arr_lt := by
        intro j idx hj
        change Function.update s.arr cellFin (some t) j = some idx at hj
        by_cases hjb : j = cellFin
        · subst hjb; rw [Function.update_self] at hj
          have := Option.some.inj hj; omega
        · rw [Function.update_of_ne hjb] at hj
          exact Nat.lt_succ_of_lt (hinv.arr_lt j idx hj)
      arr_block_some := by
        intro b' off hoff
        change (Function.update s.arr cellFin (some t)
          ⟨blockStart n b' + off, blockStart_add_lt b' hoff⟩).isSome ↔
          off < Function.update s.fill b (s.fill b + 1) b'
        let j : Fin n := ⟨blockStart n b' + off, blockStart_add_lt b' hoff⟩
        by_cases hjeq : j = cellFin
        · have hcoord := block_coord_inj hoff hb_nonfull (by
            have := congrArg Fin.val (hjeq.trans hcell_eq); exact this)
          rcases hcoord with ⟨rfl, rfl⟩
          rw [show (⟨blockStart n b + s.fill b, blockStart_add_lt b hoff⟩ : Fin n) = j from rfl,
              hjeq, Function.update_self, Function.update_self]
          simp
        · have hne_pair : ¬(b' = b ∧ off = s.fill b) := by
            rintro ⟨rfl, rfl⟩
            exact hjeq (Fin.ext (by rw [hcell_eq]))
          have hfill_iff : off < Function.update s.fill b (s.fill b + 1) b' ↔ off < s.fill b' := by
            by_cases hb' : b' = b
            · subst hb'; rw [Function.update_self]
              have : off ≠ s.fill b := fun h ↦ hne_pair ⟨rfl, h⟩
              omega
            · rw [Function.update_of_ne hb']
          rw [show (⟨blockStart n b' + off, blockStart_add_lt b' hoff⟩ : Fin n) = j from rfl,
              Function.update_of_ne hjeq, hfill_iff]
          exact hinv.arr_block_some b' off hoff
      arr_inj := by
        intro j₁ j₂ idx h1 h2
        change Function.update s.arr cellFin (some t) j₁ = some idx at h1
        change Function.update s.arr cellFin (some t) j₂ = some idx at h2
        by_cases hj1 : j₁ = cellFin <;> by_cases hj2 : j₂ = cellFin
        · exact hj1.trans hj2.symm
        · subst hj1; rw [Function.update_self] at h1; rw [Function.update_of_ne hj2] at h2
          exact absurd (Option.some.inj h1 ▸ hinv.arr_lt j₂ idx h2) (lt_irrefl t)
        · subst hj2; rw [Function.update_self] at h2; rw [Function.update_of_ne hj1] at h1
          exact absurd (Option.some.inj h2 ▸ hinv.arr_lt j₁ idx h1) (lt_irrefl t)
        · rw [Function.update_of_ne hj1] at h1; rw [Function.update_of_ne hj2] at h2
          exact hinv.arr_inj j₁ j₂ idx h1 h2
      arr_surj := by
        intro idx hidx
        by_cases hit' : idx = t
        · subst hit'
          refine ⟨cellFin, ?_⟩
          change Function.update s.arr cellFin (some idx) cellFin = some idx
          exact Function.update_self cellFin (some idx) s.arr
        · obtain ⟨j, hj⟩ := hinv.arr_surj idx (by omega)
          have hjne : j ≠ cellFin := fun heq ↦ by rw [heq, hcell_none] at hj; cases hj
          refine ⟨j, ?_⟩
          change Function.update s.arr cellFin (some t) j = some idx
          rw [Function.update_of_ne hjne]
          exact hj
      sum_fill := by
        change ∑ b' : Fin (fmbN2 n), Function.update s.fill b (s.fill b + 1) b' = t + 1
        have hupd : ∀ b' : Fin (fmbN2 n),
            Function.update s.fill b (s.fill b + 1) b' = s.fill b' + if b' = b then 1 else 0 := by
          intro b'
          by_cases hbb : b' = b
          · subst hbb; simp [Function.update_self]
          · simp [hbb]
        simp_rw [hupd]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b (fun _ ↦ 1), hinv.sum_fill]
        simp only [Finset.mem_univ, ↓reduceIte]
      assign_mem := by
        intro b' c' hb'
        change fmbAssign3 s D b' = some c' at hb'
        change c' ∈ fmbCenters2 s D ∧ 1 ≤ Function.update s.fill b (s.fill b + 1) b'
        by_cases hbb : b' = b
        · subst hbb
          have hc' : c' = c := Option.some.inj (hb'.symm.trans hb_asg)
          subst hc'
          rw [Function.update_self]
          exact ⟨hc_spec.1, by omega⟩
        · rw [Function.update_of_ne hbb]
          have hb'2 : fmbAssign2 s D b' = some c' := by
            simp only [fmbAssign3] at hb'
            split_ifs at hb' with hex2 hav
            · exact hb'
            · have hb'ne : b' ≠ (fmbAvail s D).min' hav := by
                intro heq
                have hmin : fmbAssign3 s D ((fmbAvail s D).min' hav) = some c := by
                  simp only [fmbAssign3, hex2, ↓reduceIte, hav, ↓reduceDIte, Function.update_self]
                  rfl
                exact hbb (hassign₃_inj b' b c (heq ▸ hmin) hb_asg)
              rwa [Function.update_of_ne hb'ne] at hb'
            · exact hb'
          exact hassign₂_mem b' c' hb'2
      assign_inj := hassign₃_inj
      cellEpoch_le := by
        intro j hj
        change Function.update s.cellEpoch cellFin
          (if fmbDoReset s D then s.resetCount + 1 else s.resetCount) j ≤
          if fmbDoReset s D then s.resetCount + 1 else s.resetCount
        change (Function.update s.arr cellFin (some t) j).isSome = true at hj
        by_cases hjeq : j = cellFin
        · subst hjeq; rw [Function.update_self]
        · rw [Function.update_of_ne hjeq] at hj ⊢
          have hle := hinv.cellEpoch_le j hj
          cases fmbDoReset s D <;> simp <;> omega
      cell_ball := by
        intro j idx hj
        change Function.update s.arr cellFin (some t) j = some idx at hj
        by_cases hjeq : j = cellFin
        · subst hjeq
          rw [Function.update_self] at hj
          have hidx : idx = t := (Option.some.inj hj).symm
          subst hidx
          change ∃ hc : Function.update s.cellCenter cellFin c cellFin < m,
            dist (x ⟨idx, _⟩) (x ⟨Function.update s.cellCenter cellFin c cellFin, hc⟩) ≤
              Function.update s.cellRadius cellFin (fmbRadius1 s D) cellFin
          simp only [Function.update_self]
          exact ⟨Nat.lt_of_lt_of_le hc_lt ht_m, hc_dist⟩
        · rw [Function.update_of_ne hjeq] at hj
          change ∃ hc : Function.update s.cellCenter cellFin c j < m,
            dist (x ⟨idx, _⟩) (x ⟨Function.update s.cellCenter cellFin c j, hc⟩) ≤
              Function.update s.cellRadius cellFin (fmbRadius1 s D) j
          simp only [Function.update_of_ne hjeq]
          exact hinv.cell_ball j idx hj
      cell_cur_epoch := by
        intro b' off hoff hoff_lt hepoch
        let j : Fin n := ⟨blockStart n b' + off, blockStart_add_lt b' hoff⟩
        change Function.update s.cellEpoch cellFin
          (if fmbDoReset s D then s.resetCount + 1 else s.resetCount) j =
          (if fmbDoReset s D then s.resetCount + 1 else s.resetCount) at hepoch
        change Function.update s.cellRadius cellFin (fmbRadius1 s D) j = fmbRadius1 s D ∧
          (Function.update s.fill b (s.fill b + 1) b' < blockLen n b' →
            fmbAssign3 s D b' = some (Function.update s.cellCenter cellFin c j))
        by_cases hjeq : j = cellFin
        · have hcoord := block_coord_inj hoff hb_nonfull (by
            have := congrArg Fin.val (hjeq.trans hcell_eq); exact this)
          rcases hcoord with ⟨rfl, rfl⟩
          simp only [hjeq, Function.update_self]
          exact ⟨trivial, fun _ ↦ hb_asg⟩
        · have hne_pair : ¬(b' = b ∧ off = s.fill b) := by
            rintro ⟨rfl, rfl⟩; exact hjeq (Fin.ext (by rw [hcell_eq]))
          rw [Function.update_of_ne hjeq] at hepoch
          simp only [Function.update_of_ne hjeq]
          have hoff_old : off < s.fill b' := by
            change off < Function.update s.fill b (s.fill b + 1) b' at hoff_lt
            by_cases hbb : b' = b
            · subst hbb; rw [Function.update_self] at hoff_lt
              have : off ≠ s.fill b := fun h ↦ hne_pair ⟨rfl, h⟩
              omega
            · rwa [Function.update_of_ne hbb] at hoff_lt
          have hno_reset : fmbDoReset s D = false := by
            cases hdr : fmbDoReset s D
            · rfl
            · rw [hdr] at hepoch
              simp only [↓reduceIte] at hepoch
              have hjsome : (s.arr j).isSome := (hinv.arr_block_some b' off hoff).mpr hoff_old
              have hle := hinv.cellEpoch_le j hjsome
              omega
          rw [hno_reset] at hepoch
          simp only [Bool.false_eq_true, ↓reduceIte] at hepoch
          obtain ⟨hrad, hasg⟩ := hinv.cell_cur_epoch b' off hoff hoff_old hepoch
          refine ⟨by unfold fmbRadius1; rw [hno_reset]; simpa using hrad, fun hlt_new ↦ ?_⟩
          have hlt_old : s.fill b' < blockLen n b' := by
            by_cases hbb : b' = b
            · subst hbb; rw [Function.update_self] at hlt_new; omega
            · rwa [Function.update_of_ne hbb] at hlt_new
          have hasg_old := hasg hlt_old
          have hasg₁_eq : fmbAssign1 s D b' = some (s.cellCenter j) := by
            unfold fmbAssign1; rw [hno_reset]; simpa using hasg_old
          have hasg₂_eq : fmbAssign2 s D b' = some (s.cellCenter j) := by
            simp only [fmbAssign2]
            have hnf : ¬(blockLen n b' ≤ s.fill b') := not_le_of_gt hlt_old
            simp [hnf, hasg₁_eq]
          exact hassign₂_to_₃ b' (s.cellCenter j) hasg₂_eq
      adj_mono := by
        intro b' off hoff
        change off + 1 < Function.update s.fill b (s.fill b + 1) b' at hoff
        have hfill_le' : Function.update s.fill b (s.fill b + 1) b' ≤ blockLen n b' := by
          by_cases hbb : b' = b
          · subst hbb; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hbb]; exact hinv.fill_le b'
        have hoff_len : off < blockLen n b' := by omega
        have hoff1_len : off + 1 < blockLen n b' := by omega
        let j₁ : Fin n := ⟨blockStart n b' + off, blockStart_add_lt b' hoff_len⟩
        let j₂ : Fin n := ⟨blockStart n b' + (off + 1), blockStart_add_lt b' hoff1_len⟩
        change Function.update s.cellEpoch cellFin
          (if fmbDoReset s D then s.resetCount + 1 else s.resetCount) j₁ ≤
          Function.update s.cellEpoch cellFin
          (if fmbDoReset s D then s.resetCount + 1 else s.resetCount) j₂
        by_cases hj2 : j₂ = cellFin
        · have hcoord := block_coord_inj hoff1_len hb_nonfull (by
            have := congrArg Fin.val (hj2.trans hcell_eq); exact this)
          rcases hcoord with ⟨rfl, hoff_eq⟩
          have hj1_ne : j₁ ≠ cellFin := by
            intro h1
            have := congrArg Fin.val (h1.trans hcell_eq)
            dsimp [j₁] at this; omega
          rw [hj2, Function.update_self, Function.update_of_ne hj1_ne]
          have hjsome : (s.arr j₁).isSome :=
            (hinv.arr_block_some b off hoff_len).mpr (by omega)
          have hle := hinv.cellEpoch_le j₁ hjsome
          cases fmbDoReset s D <;> simp <;> omega
        · have hoff_old : off + 1 < s.fill b' := by
            by_cases hbb : b' = b
            · subst hbb; rw [Function.update_self] at hoff
              have : off + 1 ≠ s.fill b := fun heq ↦
                hj2 (Fin.ext (by rw [hcell_eq]; dsimp [j₂]; omega))
              omega
            · rwa [Function.update_of_ne hbb] at hoff
          have hj1_ne : j₁ ≠ cellFin := by
            intro h1
            have hcoord := block_coord_inj hoff_len hb_nonfull (by
              have := congrArg Fin.val (h1.trans hcell_eq); exact this)
            rcases hcoord with ⟨rfl, heq⟩
            omega
          rw [Function.update_of_ne hj1_ne, Function.update_of_ne hj2]
          exact hinv.adj_mono b' off hoff_old
      adj_same_epoch := by
        intro b' off hoff j₁ j₂ hepoch i₁ i₂ hi₁ hi₂
        change off + 1 < Function.update s.fill b (s.fill b + 1) b' at hoff
        have hfill_le' : Function.update s.fill b (s.fill b + 1) b' ≤ blockLen n b' := by
          by_cases hbb : b' = b
          · subst hbb; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hbb]; exact hinv.fill_le b'
        have hoff_len : off < blockLen n b' := by omega
        have hoff1_len : off + 1 < blockLen n b' := by omega
        change Function.update s.cellEpoch cellFin
          (if fmbDoReset s D then s.resetCount + 1 else s.resetCount) j₁ =
          Function.update s.cellEpoch cellFin
          (if fmbDoReset s D then s.resetCount + 1 else s.resetCount) j₂ at hepoch
        change Function.update s.arr cellFin (some t) j₁ = some i₁ at hi₁
        change Function.update s.arr cellFin (some t) j₂ = some i₂ at hi₂
        by_cases hj2 : j₂ = cellFin
        · have hcoord := block_coord_inj hoff1_len hb_nonfull (by
            have := congrArg Fin.val (hj2.trans hcell_eq); exact this)
          rcases hcoord with ⟨rfl, hoff_eq⟩
          have hj1_ne : j₁ ≠ cellFin := by
            intro h1
            have := congrArg Fin.val (h1.trans hcell_eq)
            dsimp [j₁] at this; omega
          rw [hj2, Function.update_self, Function.update_of_ne hj1_ne] at hepoch
          rw [hj2, Function.update_self] at hi₂
          have hi2_eq : i₂ = t := (Option.some.inj hi₂).symm
          rw [Function.update_of_ne hj1_ne] at hi₁
          have hno_reset : fmbDoReset s D = false := by
            cases hdr : fmbDoReset s D
            · rfl
            · rw [hdr] at hepoch
              simp only [↓reduceIte] at hepoch
              have hjsome : (s.arr j₁).isSome := by simp [hi₁]
              have hle := hinv.cellEpoch_le j₁ hjsome
              omega
          rw [hno_reset] at hepoch
          simp only [Bool.false_eq_true, ↓reduceIte] at hepoch
          obtain ⟨hrad₁, hasg₁_fn⟩ := hinv.cell_cur_epoch b off hoff_len (by omega) hepoch
          have hasg_b' : s.assign b = some (s.cellCenter j₁) := hasg₁_fn hb_nonfull
          have hasg₁_b' : fmbAssign1 s D b = some (s.cellCenter j₁) := by
            unfold fmbAssign1; rw [hno_reset]; simpa using hasg_b'
          have hasg₂_b' : fmbAssign2 s D b = some (s.cellCenter j₁) := by
            simp only [fmbAssign2]
            have hnf : ¬(blockLen n b ≤ s.fill b) := not_le_of_gt hb_nonfull
            simp [hnf, hasg₁_b']
          have hasg₃_b' : fmbAssign3 s D b = some (s.cellCenter j₁) :=
            hassign₂_to_₃ b (s.cellCenter j₁) hasg₂_b'
          have hc_eq : s.cellCenter j₁ = c := Option.some.inj (hasg₃_b'.symm.trans hb_asg)
          obtain ⟨hc1, hball1⟩ := hinv.cell_ball j₁ i₁ hi₁
          rw [hrad₁] at hball1
          have hrad1_eq : fmbRadius1 s D = s.radius := by
            unfold fmbRadius1; rw [hno_reset]; simp
          have hball2 : dist (x ⟨i₂, Nat.lt_of_lt_of_le (by omega) ht_m⟩)
              (x ⟨s.cellCenter j₁, hc1⟩) ≤ s.radius := by
            have hi2_fin : (⟨i₂, Nat.lt_of_lt_of_le (by omega) ht_m⟩ : Fin m) = ⟨t, ht_m⟩ :=
              Fin.ext hi2_eq
            have hc_fin : (⟨s.cellCenter j₁, hc1⟩ : Fin m) = ⟨c, Nat.lt_of_lt_of_le hc_lt ht_m⟩ :=
              Fin.ext hc_eq
            rw [hi2_fin, hc_fin, ← hrad1_eq]
            exact hc_dist
          have hi1_m : i₁ < m := Nat.lt_of_lt_of_le (hinv.arr_lt j₁ i₁ hi₁) (Nat.le_of_succ_le ht_m)
          have hi2_m : i₂ < m := Nat.lt_of_lt_of_le (by omega) ht_m
          have htri := dist_triangle (x ⟨i₁, hi1_m⟩) (x ⟨s.cellCenter j₁, hc1⟩) (x ⟨i₂, hi2_m⟩)
          rw [dist_comm (x ⟨s.cellCenter j₁, hc1⟩) (x ⟨i₂, hi2_m⟩)] at htri
          have h2r : 2 * (4 * optSeq x / (fmbN1 n : ℝ)) = 8 * optSeq x / (fmbN1 n : ℝ) := by ring
          linarith [hradius_le_opt]
        · have hoff_old : off + 1 < s.fill b' := by
            by_cases hbb : b' = b
            · subst hbb; rw [Function.update_self] at hoff
              have : off + 1 ≠ s.fill b := fun heq ↦
                hj2 (Fin.ext (by rw [hcell_eq]; dsimp [j₂]; omega))
              omega
            · rwa [Function.update_of_ne hbb] at hoff
          have hj1_ne : j₁ ≠ cellFin := by
            intro h1
            have hcoord := block_coord_inj hoff_len hb_nonfull (by
              have := congrArg Fin.val (h1.trans hcell_eq); exact this)
            rcases hcoord with ⟨rfl, heq⟩
            omega
          rw [Function.update_of_ne hj1_ne, Function.update_of_ne hj2] at hepoch
          rw [Function.update_of_ne hj1_ne] at hi₁
          rw [Function.update_of_ne hj2] at hi₂
          exact hinv.adj_same_epoch b' off hoff_old hepoch i₁ i₂ hi₁ hi₂
      resetHistory_len := by
        change (if fmbDoReset s D then s.resetHistory ++ [(t, mstWeightPseudo D)]
          else s.resetHistory).length =
          if fmbDoReset s D then s.resetCount + 1 else s.resetCount
        cases fmbDoReset s D <;> simp [hinv.resetHistory_len]
      radius_eq := by
        by_cases hdr : fmbDoReset s D = true
        · simp only [fmbStep, fmbRadius1, hdr, ↓reduceIte, Nat.succ_pos, ↓reduceDIte,
            Nat.add_sub_cancel]
          have hlen : s.resetHistory.length = s.resetCount := hinv.resetHistory_len
          have hget : (s.resetHistory ++ [(t, mstWeightPseudo D)])[s.resetCount]'(by simp [hlen]) =
              (t, mstWeightPseudo D) := by
            rw [List.getElem_append_right (by omega)]
            simp [hlen]
          rw [hget]
        · simp only [fmbStep, fmbRadius1, hdr]
          exact hinv.radius_eq
      resetHistory_spec := by
        intro k hk
        by_cases hdr : fmbDoReset s D = true
        · simp only [fmbStep, hdr, ↓reduceIte] at hk ⊢
          by_cases hlt : k < s.resetHistory.length
          · rw [List.getElem_append_left hlt]
            obtain ⟨h1, h2⟩ := hinv.resetHistory_spec k hlt
            exact ⟨Nat.lt_succ_of_lt h1, h2⟩
          · have hkeq : k = s.resetHistory.length := by simp at hk; omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
            simp only [hkeq, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨Nat.lt_succ_self t, hD_mst⟩
        · simp only [fmbStep, hdr] at hk ⊢
          obtain ⟨h1, h2⟩ := hinv.resetHistory_spec k hk
          exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      resetHistory_doubling := by
        intro k hk
        by_cases hdr : fmbDoReset s D = true
        · simp only [fmbStep, hdr, ↓reduceIte] at hk ⊢
          by_cases hlt : k + 1 < s.resetHistory.length
          · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
            exact hinv.resetHistory_doubling k hlt
          · have hkeq : k + 1 = s.resetHistory.length := by simp at hk; omega
            have hkl : k < s.resetHistory.length := by omega
            rw [List.getElem_append_left hkl, List.getElem_append_right (by omega)]
            simp only [hkeq, Nat.sub_self, List.getElem_cons_zero]
            exact hreset_double hdr k hkl hkeq
        · simp only [fmbStep, hdr] at hk ⊢
          exact hinv.resetHistory_doubling k hk
      epoch_arrival_le := by
        intro j idx hj k hk hepoch
        change Function.update s.arr cellFin (some t) j = some idx at hj
        change Function.update s.cellEpoch cellFin
          (if fmbDoReset s D then s.resetCount + 1 else s.resetCount) j ≤ k at hepoch
        by_cases hjeq : j = cellFin
        · subst hjeq
          rw [Function.update_self] at hepoch
          by_cases hdr : fmbDoReset s D = true
          · simp only [fmbStep, hdr, ↓reduceIte, List.length_append, List.length_singleton] at hk
            simp only [hdr, ↓reduceIte] at hepoch
            have := hinv.resetHistory_len; omega
          · simp only [fmbStep, hdr, Bool.false_eq_true, ↓reduceIte] at hk hepoch
            have := hinv.resetHistory_len; omega
        · rw [Function.update_of_ne hjeq] at hj hepoch
          by_cases hdr : fmbDoReset s D = true
          · simp only [fmbStep, hdr, ↓reduceIte] at hk ⊢
            by_cases hlt : k < s.resetHistory.length
            · rw [List.getElem_append_left hlt]
              exact hinv.epoch_arrival_le j idx hj k hlt hepoch
            · have hkeq : k = s.resetHistory.length := by simp at hk; omega
              rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
              simp only [hkeq, Nat.sub_self, List.getElem_cons_zero]
              exact Nat.le_of_lt (hinv.arr_lt j idx hj)
          · simp only [fmbStep, hdr] at hk ⊢
            exact hinv.epoch_arrival_le j idx hj k hk hepoch
      lastPlaced_lt := by
        right
        refine ⟨cellFin.2, ?_⟩
        change Function.update s.arr cellFin (some t) ⟨cellFin.1, cellFin.2⟩ = some (t + 1 - 1)
        rw [Nat.add_sub_cancel, Function.update_self] },
    fun j idx hj ↦ by
      change Function.update s.arr cellFin (some t) j = some idx
      have hne : j ≠ cellFin := fun heq ↦ by rw [heq, hcell_none] at hj; cases hj
      rw [Function.update_of_ne hne]
      exact hj ⟩

/-- `fmbRun` satisfies `FMBInv` at every step `t ≤ min m (halfCeil n)`. -/
theorem fmbRun_inv {M : Type*} [MetricSpace M] [DecidableEq M] {n m : ℕ}
    (hn : 0 < n) (x : Fin m → M) :
    ∀ (t : ℕ), t ≤ halfCeil n → ∀ (ht_m : t ≤ m),
      FMBInv hn x t ht_m (fmbRun n hn t (distMatrix fun i : Fin t ↦
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 ht_m⟩)) := by
  intro t
  induction t with
  | zero =>
    intro _ _
    exact fmbInit_inv hn x
  | succ k ih =>
    intro hk_half hk_m
    have ih' := ih (Nat.le_of_succ_le hk_half) (Nat.le_of_succ_le hk_m)
    exact (fmbStep_inv_and_mono hn x (Nat.lt_of_succ_le hk_half) hk_m _ ih').1

/-- Membership characterization for `sliceImage`. -/
theorem mem_sliceImage {M : Type*} [DecidableEq M] {m : ℕ} {x : Fin m → M} {a b : ℕ} {y : M} :
    y ∈ sliceImage x a b ↔ ∃ i : Fin m, a ≤ i.1 ∧ i.1 < b ∧ x i = y := by
  unfold sliceImage
  simp [Finset.mem_image, Finset.mem_filter, and_assoc]

/-- Every slice image is a subset of the full image `Finset.univ.image x`. -/
theorem sliceImage_subset_image_univ {M : Type*} [DecidableEq M] {m : ℕ} (x : Fin m → M)
    (a b : ℕ) :
    sliceImage x a b ⊆ Finset.univ.image x := by
  intro y hy
  obtain ⟨i, _, _, rfl⟩ := mem_sliceImage.mp hy
  exact Finset.mem_image_of_mem x (Finset.mem_univ i)

/-- At step `k + 1`, `lastResetStep` is at most `k`. -/
theorem fmbRun_lastResetStep_le {M : Type*} [MetricSpace M] {n : ℕ}
    (hn : 0 < n) (x : Fin (halfCeil n) → M) (k : Fin (halfCeil n)) :
    (fmbRun n hn (k.1 + 1) (prefixDistMatrix (distMatrix x) k)).lastResetStep ≤ k.1 := by
  classical
  have hprev := fmbRun_inv hn x k.1 (Nat.le_of_lt k.2) (Nat.le_of_lt k.2)
  have hpref : (fun i j : Fin k.1 ↦
      prefixDistMatrix (distMatrix x) k i.castSucc j.castSucc) =
      distMatrix (fun i : Fin k.1 ↦ x ⟨i.1, Nat.lt_trans i.2 k.2⟩) := by
    funext i j; rfl
  unfold fmbRun fmbStep
  dsimp only
  rw [hpref]
  split_ifs
  · exact le_rfl
  · exact hprev.lastReset_le

/-- Monotonicity of occupied cells across `fmbRun`: once placed at step `t₁`, a cell keeps
`some idx` at all subsequent steps `t₂ ≥ t₁`. -/
theorem fmbRun_arr_mono {M : Type*} [MetricSpace M] {n m : ℕ}
    (hn : 0 < n) (x : Fin m → M) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (_ht₂_half : t₂ ≤ halfCeil n)
    (ht₂_m : t₂ ≤ m) (j : Fin n) (idx : ℕ)
    (hj : (fmbRun n hn t₁ (distMatrix fun i : Fin t₁ ↦
      x ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_trans hle ht₂_m)⟩)).arr j = some idx) :
    (fmbRun n hn t₂ (distMatrix fun i : Fin t₂ ↦
      x ⟨i.1, Nat.lt_of_lt_of_le i.2 ht₂_m⟩)).arr j = some idx := by
  classical
  induction hle with
  | refl => exact hj
  | @step k hk ih =>
    have hprev := ih (Nat.le_of_succ_le _ht₂_half) (Nat.le_of_succ_le ht₂_m) hj
    have hinv_k := fmbRun_inv hn x k (Nat.le_of_succ_le _ht₂_half) (Nat.le_of_succ_le ht₂_m)
    exact (fmbStep_inv_and_mono hn x (Nat.lt_of_succ_le _ht₂_half) ht₂_m _ hinv_k).2 j idx hprev

/-- When `lastPlaced < n`, `fmbPlaceCell` equals `⟨lastPlaced, h⟩`. -/
theorem fmbPlaceCell_eq_of_lt {n : ℕ} (hn : 0 < n) (k : Fin (halfCeil n))
    (D : Fin (k.1 + 1) → Fin (k.1 + 1) → ℝ)
    (hlt : (fmbRun n hn (k.1 + 1) D).lastPlaced < n) :
    fmbPlaceCell n hn k D = ⟨(fmbRun n hn (k.1 + 1) D).lastPlaced, hlt⟩ := by
  unfold fmbPlaceCell
  simp only [hlt, ↓reduceDIte]

/-- Entry formula for `fillMostBlocksArray` when `0 < n`. -/
theorem fillMostBlocksArray_of_pos {M : Type*} [MetricSpace M] {n : ℕ} (hn : 0 < n)
    (x : Fin (halfCeil n) → M) (j : Fin n) :
    fillMostBlocksArray n x j =
      match (fmbRun n hn (halfCeil n) (distMatrix x)).arr j with
      | none => none
      | some idx => if h : idx < halfCeil n then some (x ⟨idx, h⟩) else none := by
  unfold fillMostBlocksArray
  simp only [hn, ↓reduceDIte]
  rfl

end Papers.arxiv_2504_17716
