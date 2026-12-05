module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.GapNormalForm
public import Papers.arxiv_2502_12939.KTuringSimOps
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gap-to-Block Input Expansion (Phase 1b of Lemma `lemma:turing`)

This module implements Phase 1b of the `K`-TM-to-`BSS_K` simulation (`main.tex:1580-1742`): given
any block width `B ≥ 20`, `expandGapFlow B hB` converts `gapNormalForm xs` into the block-encoded
initial tape `initSimTape B xs` (which satisfies `SimTape M (M.initConfig xs)` when
`B = simBlockWidth M`) in `O(B * |xs|² + B)` steps and band `[-B * (|xs| + 1), 2 * |xs| + 6]`,
over any nontrivial semiring `K` in either unordered or ordered mode.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section ExpandFlow

open BSSFlow

/-- Control states for `expandGapFlow`. -/
inductive ExpandCtrl : Type
  | outer0 | outer1 | outer2 | outerClear2 | outer3 | outer4 | outer5 | outerClear1
  | mark0
  | walkLeft0 | walkLeft1 | walkLeft2 | walkLeft3 | walkLeft4 | walkLeftGo1 | walkLeftGo2
  | shift0 | shift1 | shift2 | shift3 | shift4
  | shiftBody0 | shiftBody1 | shiftBody2 | shiftBody3 | shiftBody4 | shiftBody5
  | shiftDone1 | shiftDone2
  | write0 | write1 | write2 | write3 | write4 | write5 | write6
  | finalWalk0 | finalWalk1 | finalWalk2 | finalWalk3 | finalWalk4 | finalWalkGo1 | finalWalkGo2
  deriving DecidableEq

/-- Map `ExpandCtrl` constructors into `Fin 43`. -/
def expandCtrlToFin : ExpandCtrl → Fin 43
  | .outer0 => 0 | .outer1 => 1 | .outer2 => 2 | .outerClear2 => 3
  | .outer3 => 4 | .outer4 => 5 | .outer5 => 6 | .outerClear1 => 7
  | .mark0 => 8
  | .walkLeft0 => 9 | .walkLeft1 => 10 | .walkLeft2 => 11 | .walkLeft3 => 12
  | .walkLeft4 => 13 | .walkLeftGo1 => 14 | .walkLeftGo2 => 15
  | .shift0 => 16 | .shift1 => 17 | .shift2 => 18 | .shift3 => 19 | .shift4 => 20
  | .shiftBody0 => 21 | .shiftBody1 => 22 | .shiftBody2 => 23 | .shiftBody3 => 24
  | .shiftBody4 => 25 | .shiftBody5 => 26
  | .shiftDone1 => 27 | .shiftDone2 => 28
  | .write0 => 29 | .write1 => 30 | .write2 => 31 | .write3 => 32
  | .write4 => 33 | .write5 => 34 | .write6 => 35
  | .finalWalk0 => 36 | .finalWalk1 => 37 | .finalWalk2 => 38 | .finalWalk3 => 39
  | .finalWalk4 => 40 | .finalWalkGo1 => 41 | .finalWalkGo2 => 42

/-- Inverse mapping from `Fin 43` back to `ExpandCtrl`. -/
def finToExpandCtrl (i : Fin 43) : ExpandCtrl :=
  match i.val with
  | 0 => .outer0 | 1 => .outer1 | 2 => .outer2 | 3 => .outerClear2
  | 4 => .outer3 | 5 => .outer4 | 6 => .outer5 | 7 => .outerClear1
  | 8 => .mark0
  | 9 => .walkLeft0 | 10 => .walkLeft1 | 11 => .walkLeft2 | 12 => .walkLeft3
  | 13 => .walkLeft4 | 14 => .walkLeftGo1 | 15 => .walkLeftGo2
  | 16 => .shift0 | 17 => .shift1 | 18 => .shift2 | 19 => .shift3 | 20 => .shift4
  | 21 => .shiftBody0 | 22 => .shiftBody1 | 23 => .shiftBody2 | 24 => .shiftBody3
  | 25 => .shiftBody4 | 26 => .shiftBody5
  | 27 => .shiftDone1 | 28 => .shiftDone2
  | 29 => .write0 | 30 => .write1 | 31 => .write2 | 32 => .write3
  | 33 => .write4 | 34 => .write5 | 35 => .write6
  | 36 => .finalWalk0 | 37 => .finalWalk1 | 38 => .finalWalk2 | 39 => .finalWalk3
  | 40 => .finalWalk4 | 41 => .finalWalkGo1 | _ => .finalWalkGo2

instance instFintypeExpandCtrl : Fintype ExpandCtrl :=
  Fintype.ofEquiv (Fin 43)
    ⟨finToExpandCtrl, expandCtrlToFin,
     fun i => by fin_cases i <;> rfl,
     fun s => by cases s <;> rfl⟩

/-- Combined state space of `expandGapFlow B`. -/
abbrev ExpandState (B : ℕ) : Type := ExpandCtrl ⊕ (Fin B ⊕ (Fin B ⊕ Fin B))

/-- Constructive `BSSFlow` expanding `gapNormalForm xs` into `B`-wide simulation blocks. -/
def expandGapFlow {K : Type u} [Semiring K] (bo : BranchOrder K) (B : ℕ) (hB : 20 ≤ B) :
    BSSFlow K bo (ExpandState B) where
  entry := some (.inl .outer0)
  inst s :=
    match s with
    | .inl .outer0 => .compute (.add (-1) 1 (-1)) (some (.inl .outer1))
    | .inl .outer1 => .compute (.const 1 0) (some (.inl .outer2))
    | .inl .outer2 => .branch (some (.inl .outer3)) (some (.inl .outerClear2))
    | .inl .outerClear2 => .compute (.const 2 0) (some (.inl .mark0))
    | .inl .outer3 => .compute (.add 1 2 1) (some (.inl .outer4))
    | .inl .outer4 => .compute (.const 2 0) (some (.inl .outer5))
    | .inl .outer5 => .branch (some (.inl .finalWalk0)) (some (.inl .outerClear1))
    | .inl .outerClear1 => .compute (.const 1 0) (some (.inl .mark0))
    | .inl .mark0 => .compute (.const 0 1) (some (.inl .walkLeft0))
    | .inl .walkLeft0 => .compute (.add 1 (3 - (B : ℤ)) 1) (some (.inl .walkLeft1))
    | .inl .walkLeft1 => .branch (some (.inl .walkLeft2)) (some (.inl .walkLeftGo1))
    | .inl .walkLeft2 => .compute (.const 1 0) (some (.inl .walkLeft3))
    | .inl .walkLeft3 => .compute (.add 2 (3 - (B : ℤ)) 2) (some (.inl .walkLeft4))
    | .inl .walkLeft4 => .branch (some (.inl .shift0)) (some (.inl .walkLeftGo2))
    | .inl .walkLeftGo1 => .compute (.const 1 0) (some (.inr (.inl ⟨0, by omega⟩)))
    | .inl .walkLeftGo2 => .compute (.const 2 0) (some (.inr (.inl ⟨0, by omega⟩)))
    | .inl .shift0 => .compute (.add 1 0 1) (some (.inl .shift1))
    | .inl .shift1 => .branch (some (.inl .shift2)) (some (.inl .shiftDone1))
    | .inl .shift2 => .compute (.const 1 0) (some (.inl .shift3))
    | .inl .shift3 => .compute (.add 2 0 2) (some (.inl .shift4))
    | .inl .shift4 => .branch (some (.inl .shiftBody0)) (some (.inl .shiftDone2))
    | .inl .shiftBody0 => .compute (.const (5 - (B : ℤ)) 1) (some (.inl .shiftBody1))
    | .inl .shiftBody1 => .compute (.const (6 - (B : ℤ)) 1) (some (.inl .shiftBody2))
    | .inl .shiftBody2 => .compute (.add (7 - (B : ℤ)) 5 (7 - (B : ℤ))) (some (.inl .shiftBody3))
    | .inl .shiftBody3 => .compute (.const 3 0) (some (.inl .shiftBody4))
    | .inl .shiftBody4 => .compute (.const 4 0) (some (.inl .shiftBody5))
    | .inl .shiftBody5 => .compute (.const 5 0) (some (.inr (.inr (.inl ⟨0, by omega⟩))))
    | .inl .shiftDone1 => .compute (.const 1 0) (some (.inl .write0))
    | .inl .shiftDone2 => .compute (.const 2 0) (some (.inl .write0))
    | .inl .write0 => .compute (.const 0 0) (some (.inl .write1))
    | .inl .write1 => .compute (.const (5 - (B : ℤ)) 1) (some (.inl .write2))
    | .inl .write2 => .compute (.const (6 - (B : ℤ)) 1) (some (.inl .write3))
    | .inl .write3 => .compute (.add (7 - (B : ℤ)) (-1) (7 - (B : ℤ))) (some (.inl .write4))
    | .inl .write4 => .compute (.const (-1) 0) (some (.inl .write5))
    | .inl .write5 => .shift .left (some (.inl .write6))
    | .inl .write6 => .shift .left (some (.inl .outer0))
    | .inl .finalWalk0 => .compute (.add 1 (3 - (B : ℤ)) 1) (some (.inl .finalWalk1))
    | .inl .finalWalk1 => .branch (some (.inl .finalWalk2)) (some (.inl .finalWalkGo1))
    | .inl .finalWalk2 => .compute (.const 1 0) (some (.inl .finalWalk3))
    | .inl .finalWalk3 => .compute (.add 2 (3 - (B : ℤ)) 2) (some (.inl .finalWalk4))
    | .inl .finalWalk4 => .branch none (some (.inl .finalWalkGo2))
    | .inl .finalWalkGo1 => .compute (.const 1 0) (some (.inr (.inr (.inr ⟨0, by omega⟩))))
    | .inl .finalWalkGo2 => .compute (.const 2 0) (some (.inr (.inr (.inr ⟨0, by omega⟩))))
    | .inr (.inl i) =>
      .shift .right (if h : i.val + 1 < B then some (.inr (.inl ⟨i.val + 1, h⟩))
        else some (.inl .walkLeft0))
    | .inr (.inr (.inl i)) =>
      .shift .left (if h : i.val + 1 < B then some (.inr (.inr (.inl ⟨i.val + 1, h⟩)))
        else some (.inl .shift0))
    | .inr (.inr (.inr i)) =>
      .shift .right (if h : i.val + 1 < B then some (.inr (.inr (.inr ⟨i.val + 1, h⟩)))
        else some (.inl .finalWalk0))

/-- Initial block-encoded tape of `xs` for block width `B`: block `k + 1` (`0 ≤ k < |xs|`) has
`offset 3 = 1`, `offset 4 = 1`, `offset 5 = xs[k]`, and all other cells are `0`. -/
noncomputable def initSimTape {K : Type u} [Semiring K] (B : ℕ) (xs : List K) : Tape K :=
  tapeOfBounded 0 ((B : ℤ) * (xs.length : ℤ) + 5)
    (fun i =>
      if h1 : 1 ≤ i ∧ i ≤ (B : ℤ) * (xs.length : ℤ) then
        let blk : ℕ := ((i - 1) / (B : ℤ)).toNat
        let off : ℤ := (i - 1) % (B : ℤ) + 1
        if off = 3 ∨ off = 4 then 1
        else if off = 5 then if hlt : blk < xs.length then xs[blk]'hlt else 0
        else 0
      else 0)
    (fun i hi => by
      have h1 : ¬ (1 ≤ i ∧ i ≤ (B : ℤ) * (xs.length : ℤ)) := by omega
      simp only [h1, ↓reduceDIte])

/-- Pointwise evaluation of `initSimTape B xs`. -/
theorem initSimTape_apply {K : Type u} [Semiring K] (B : ℕ) (xs : List K) (i : ℤ) :
    initSimTape B xs i =
      if 1 ≤ i ∧ i ≤ (B : ℤ) * (xs.length : ℤ) then
        let blk : ℕ := ((i - 1) / (B : ℤ)).toNat
        let off : ℤ := (i - 1) % (B : ℤ) + 1
        if off = 3 ∨ off = 4 then 1
        else if off = 5 then if hlt : blk < xs.length then xs[blk]'hlt else 0
        else 0
      else 0 := by
  unfold initSimTape; rw [tapeOfBounded_apply]
  by_cases h : 1 ≤ i ∧ i ≤ (B : ℤ) * (xs.length : ℤ)
  · simp only [eq_true h, ↓reduceDIte, ↓reduceIte]
  · simp only [eq_false h, ↓reduceDIte, ↓reduceIte]

/-- `initSimTape (simBlockWidth M) xs` encodes `M.initConfig xs`. -/
theorem simTape_initSimTape {K : Type u} [Semiring K] {bo : BranchOrder K}
    (M : KTuringMachine K bo) (xs : List K) :
    SimTape M (M.initConfig xs) (initSimTape (simBlockWidth M) xs) := by
  have hB : simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) := rfl
  have hBpos : (0 : ℤ) < (simBlockWidth M : ℤ) := by omega
  intro j o ho1 ho2
  unfold initSimTape
  rw [tapeOfBounded_apply]
  have hdiv : ((simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) - 1) / (simBlockWidth M : ℤ) = j - 1 := by
    have heq : (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) - 1 =
        (o - 1 : ℕ) + (simBlockWidth M : ℤ) * (j - 1) := by omega
    rw [heq, Int.add_mul_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  have hmod : ((simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) - 1) % (simBlockWidth M : ℤ) =
      (o : ℤ) - 1 := by
    have heq : (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) - 1 =
        ((o - 1 : ℕ) : ℤ) + (simBlockWidth M : ℤ) * (j - 1) := by omega
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  by_cases hj : 1 ≤ j ∧ j ≤ (xs.length : ℤ)
  · have hrange : 1 ≤ (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) ∧
        (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) ≤ (simBlockWidth M : ℤ) * (xs.length : ℤ) := by
      constructor <;> nlinarith
    simp only [hrange, and_self, ↓reduceDIte, hdiv, hmod, sub_add_cancel]
    have hlt : (j - 1).toNat < xs.length := by omega
    have hcell : (M.initConfig xs).tape j = .inr (xs[(j - 1).toNat]'hlt) := by
      change M.inputTape xs j = _
      have hjEq : j = (((j - 1).toNat : ℕ) : ℤ) + 1 := by omega
      conv_lhs => rw [hjEq]
      exact M.inputTape_apply_pos xs hlt
    rw [blockCellVal_of_regs_zero_inr M (M.initConfig xs) j hcell (fun _ => rfl) o]
    simp only [hlt, ↓reduceDIte]
    split_ifs <;> first | omega | rfl
  · have hnot : ¬ (1 ≤ (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) ∧
        (simBlockWidth M : ℤ) * (j - 1) + (o : ℤ) ≤ (simBlockWidth M : ℤ) * (xs.length : ℤ)) := by
      rintro ⟨h1, h2⟩
      have : 1 ≤ j := by nlinarith
      have : j ≤ (xs.length : ℤ) := by nlinarith
      exact hj ⟨by omega, by omega⟩
    simp only [hnot, ↓reduceDIte]
    have hcell : (M.initConfig xs).tape j = .inl M.blank := by
      change M.inputTape xs j = _
      rcases le_or_gt j 0 with hle | hgt
      · exact M.inputTape_apply_le_zero xs hle
      · exact M.inputTape_apply_gt xs (by omega)
    exact (blockCellVal_of_regs_zero_blank M (M.initConfig xs) j hcell (fun _ => rfl) o).symm

/-- Outer-loop invariant tape after `k` elements (`0 ≤ k ≤ |xs|`) have been expanded into blocks
at `[-B * k + 1 .. 0]`, with remaining `gapNormalForm (xs.drop k)` at `[1 .. 2 * (|xs| - k)]`. -/
private noncomputable def expandTape {K : Type u} [Semiring K] (B : ℕ) (xs : List K) (k : ℕ) :
    Tape K :=
  tapeOfBounded (-(B : ℤ) * (k : ℤ) - 2) (2 * (xs.length : ℤ) + 2)
    (fun i =>
      if h1 : -(B : ℤ) * (k : ℤ) + 1 ≤ i ∧ i ≤ 0 then
        let off : ℤ := (i - 1) % (B : ℤ) + 1
        let blk : ℕ := ((i - 1 + (B : ℤ) * (k : ℤ)) / (B : ℤ)).toNat
        if off = 3 ∨ off = 4 then 1
        else if off = 5 then if hlt : blk < xs.length then xs[blk]'hlt else 0
        else 0
      else if h2 : 1 ≤ i ∧ i ≤ 2 * ((xs.length : ℤ) - (k : ℤ)) then
        if i % 2 = 1 then
          let idx : ℕ := k + ((i - 1) / 2).toNat
          if hlt : idx < xs.length then xs[idx]'hlt else 0
        else 1
      else 0)
    (fun i hi => by
      have hBk : -(B : ℤ) * (k : ℤ) ≤ 0 := by nlinarith
      have hn1 : ¬ (-(B : ℤ) * (k : ℤ) + 1 ≤ i ∧ i ≤ 0) := by rcases hi with h | h <;> omega
      have hn2 : ¬ (1 ≤ i ∧ i ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by
        rcases hi with h | h <;> omega
      simp only [hn1, hn2, ↓reduceDIte])

/-- Inner shift-loop invariant tape during iteration `k` (`0 ≤ k < |xs|`), after moving `j` blocks
(`0 ≤ j ≤ k`) left by `B - 2`, relative to head at `2 * k` (`pos = 2 * k`). -/
private noncomputable def expandShiftTape {K : Type u} [Semiring K] (B : ℕ) (xs : List K)
    (k j : ℕ) : Tape K :=
  tapeOfBounded (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) - 2) (2 * (xs.length : ℤ) + 2)
    (fun i =>
      if hA : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ i ∧
          i ≤ -(B : ℤ) * ((k + 1 - j : ℕ) : ℤ) + 2 then
        let off : ℤ := (i - 3) % (B : ℤ) + 1
        let blk : ℕ := ((i - 3 + (B : ℤ) * ((k + 1 : ℕ) : ℤ)) / (B : ℤ)).toNat
        if off = 3 ∨ off = 4 then 1
        else if off = 5 then if hlt : blk < xs.length then xs[blk]'hlt else 0
        else 0
      else if hB' : -(B : ℤ) * ((k - j : ℕ) : ℤ) + 1 ≤ i ∧ i ≤ 0 then
        if i = -1 then if hlt : k < xs.length then xs[k]'hlt else 0
        else if i = 0 then 1
        else
          let off : ℤ := (i - 1) % (B : ℤ) + 1
          let blk : ℕ := ((i - 1 + (B : ℤ) * (k : ℤ)) / (B : ℤ)).toNat
          if off = 3 ∨ off = 4 then 1
          else if off = 5 then if hlt : blk < xs.length then xs[blk]'hlt else 0
          else 0
      else if i = -1 then if hlt : k < xs.length then xs[k]'hlt else 0
      else if i = 0 then 1
      else if hC : 3 ≤ i ∧ i ≤ 2 * ((xs.length : ℤ) - (k : ℤ)) then
        if i % 2 = 1 then
          let idx : ℕ := k + ((i - 1) / 2).toNat
          if hlt : idx < xs.length then xs[idx]'hlt else 0
        else 1
      else 0)
    (fun i hi => by
      have hBk1 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) ≤ 0 := by nlinarith
      have hBsub1 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) ≤ -(B : ℤ) * ((k + 1 - j : ℕ) : ℤ) := by
        have : ((k + 1 - j : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
        nlinarith
      have hBsub1z : -(B : ℤ) * ((k + 1 - j : ℕ) : ℤ) ≤ 0 := by nlinarith
      have hBsub2 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) ≤ -(B : ℤ) * ((k - j : ℕ) : ℤ) := by
        have : ((k - j : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
        nlinarith
      have hnA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ i ∧
          i ≤ -(B : ℤ) * ((k + 1 - j : ℕ) : ℤ) + 2) := by rcases hi with h | h <;> omega
      have hnB : ¬ (-(B : ℤ) * ((k - j : ℕ) : ℤ) + 1 ≤ i ∧ i ≤ 0) := by
        rcases hi with h | h <;> omega
      have hnm1 : i ≠ -1 := by rcases hi with h | h <;> omega
      have hn0 : i ≠ 0 := by rcases hi with h | h <;> omega
      have hnC : ¬ (3 ≤ i ∧ i ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by
        rcases hi with h | h <;> omega
      simp only [hnA, hnB, hnm1, hn0, hnC, ↓reduceDIte, ↓reduceIte])

private theorem eval_expandShiftRightB {K : Type u} [Semiring K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) {lo hi : ℤ} {xFin : Tape K} {posFin : ℤ} {t : ℕ}
    (tag : Bool) :
    ∀ (r : ℕ) (hr : r < B) (x : Tape K) (pos : ℤ),
      lo ≤ pos - ((B - r - 1 : ℕ) : ℤ) → pos ≤ hi →
      (expandGapFlow bo B hB).Eval lo hi
        (some (.inl (if tag then .walkLeft0 else .finalWalk0)))
        (shiftBy (-((B - r : ℕ) : ℤ)) x) (pos - ((B - r : ℕ) : ℤ)) xFin posFin t →
      (expandGapFlow bo B hB).Eval lo hi
        (some (if tag then .inr (.inl ⟨r, hr⟩) else .inr (.inr (.inr ⟨r, hr⟩))))
        x pos xFin posFin (t + (B - r)) := by
  intro r hr
  induction hd : B - r generalizing r with
  | zero => omega
  | succ m ih =>
    intro x pos hlo hhi hcont
    rw [show t + (m + 1) = (t + m) + 1 by omega]
    cases tag with
    | true =>
      simp only [↓reduceIte] at hcont ⊢
      refine .step (fun c hc => by
        simp only [stateCoords_match, expandGapFlow, Finset.mem_singleton] at hc
        subst hc; omega) ?_
      simp only [stepState_match, expandGapFlow, BSSShiftDir.apply_right, BSSShiftDir.delta_right]
      by_cases hn : r + 1 < B
      · simp only [hn, ↓reduceDIte]
        have hsub : B - (r + 1) = m := by omega
        have hsh : shiftBy (-((m : ℕ) : ℤ)) (shiftRight x) = shiftBy (-((m + 1 : ℕ) : ℤ)) x := by
          rw [shiftRight_eq_shiftBy, shiftBy_shiftBy]; congr 1; omega
        have hpos : pos + -1 - ((m : ℕ) : ℤ) = pos - ((m + 1 : ℕ) : ℤ) := by omega
        exact ih (r + 1) hn hsub (shiftRight x) (pos + -1) (by omega) (by omega)
          (by rw [hsh, hpos]; exact hcont)
      · have hm0 : m = 0 := by omega
        subst hm0
        simp only [hn, ↓reduceDIte, add_zero]
        have hsh : shiftRight x = shiftBy (-((0 + 1 : ℕ) : ℤ)) x := by
          simpa using shiftRight_eq_shiftBy x
        have hp : pos + -1 = pos - ((0 + 1 : ℕ) : ℤ) := by omega
        rw [hsh, hp]; exact hcont
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcont ⊢
      refine .step (fun c hc => by
        simp only [stateCoords_match, expandGapFlow, Finset.mem_singleton] at hc
        subst hc; omega) ?_
      simp only [stepState_match, expandGapFlow, BSSShiftDir.apply_right, BSSShiftDir.delta_right]
      by_cases hn : r + 1 < B
      · simp only [hn, ↓reduceDIte]
        have hsub : B - (r + 1) = m := by omega
        have hsh : shiftBy (-((m : ℕ) : ℤ)) (shiftRight x) = shiftBy (-((m + 1 : ℕ) : ℤ)) x := by
          rw [shiftRight_eq_shiftBy, shiftBy_shiftBy]; congr 1; omega
        have hpos : pos + -1 - ((m : ℕ) : ℤ) = pos - ((m + 1 : ℕ) : ℤ) := by omega
        exact ih (r + 1) hn hsub (shiftRight x) (pos + -1) (by omega) (by omega)
          (by rw [hsh, hpos]; exact hcont)
      · have hm0 : m = 0 := by omega
        subst hm0
        simp only [hn, ↓reduceDIte, add_zero]
        have hsh : shiftRight x = shiftBy (-((0 + 1 : ℕ) : ℤ)) x := by
          simpa using shiftRight_eq_shiftBy x
        have hp : pos + -1 = pos - ((0 + 1 : ℕ) : ℤ) := by omega
        rw [hsh, hp]; exact hcont

private theorem eval_expandShiftLeftB {K : Type u} [Semiring K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) {lo hi : ℤ} {xFin : Tape K} {posFin : ℤ} {t : ℕ} :
    ∀ (r : ℕ) (hr : r < B) (x : Tape K) (pos : ℤ),
      lo ≤ pos → pos + ((B - r - 1 : ℕ) : ℤ) ≤ hi →
      (expandGapFlow bo B hB).Eval lo hi (some (.inl .shift0))
        (shiftBy ((B - r : ℕ) : ℤ) x) (pos + ((B - r : ℕ) : ℤ)) xFin posFin t →
      (expandGapFlow bo B hB).Eval lo hi (some (.inr (.inr (.inl ⟨r, hr⟩))))
        x pos xFin posFin (t + (B - r)) := by
  intro r hr
  induction hd : B - r generalizing r with
  | zero => omega
  | succ m ih =>
    intro x pos hlo hhi hcont
    rw [show t + (m + 1) = (t + m) + 1 by omega]
    refine .step (fun c hc => by
      simp only [stateCoords_match, expandGapFlow, Finset.mem_singleton] at hc
      subst hc; omega) ?_
    simp only [stepState_match, expandGapFlow, BSSShiftDir.apply_left, BSSShiftDir.delta_left]
    by_cases hn : r + 1 < B
    · simp only [hn, ↓reduceDIte]
      have hsub : B - (r + 1) = m := by omega
      have hsh : shiftBy ((m : ℕ) : ℤ) (shiftLeft x) = shiftBy ((m + 1 : ℕ) : ℤ) x := by
        rw [shiftLeft_eq_shiftBy, shiftBy_shiftBy]; congr 1
      have hpos : pos + 1 + ((m : ℕ) : ℤ) = pos + ((m + 1 : ℕ) : ℤ) := by omega
      exact ih (r + 1) hn hsub (shiftLeft x) (pos + 1) (by omega) (by omega)
        (by rw [hsh, hpos]; exact hcont)
    · have hm0 : m = 0 := by omega
      subst hm0
      simp only [hn, ↓reduceDIte, add_zero]
      have hsh : shiftLeft x = shiftBy ((1 : ℕ) : ℤ) x := shiftLeft_eq_shiftBy x
      rw [hsh]; exact hcont

private theorem eval_expandZeroTest {K : Type u} [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) {lo hi pos c : ℤ} {x xFin : Tape K} {posFin : ℤ} {t : ℕ}
    {s0 s1 s2 s3 s4 sGo1 sGo2 : ExpandCtrl} {tZero tNZ : Option (ExpandState B)}
    (hs0 : (expandGapFlow bo B hB).inst (.inl s0) = .compute (.add 1 c 1) (some (.inl s1)))
    (hs1 : (expandGapFlow bo B hB).inst (.inl s1) = .branch (some (.inl s2)) (some (.inl sGo1)))
    (hs2 : (expandGapFlow bo B hB).inst (.inl s2) = .compute (.const 1 0) (some (.inl s3)))
    (hs3 : (expandGapFlow bo B hB).inst (.inl s3) = .compute (.add 2 c 2) (some (.inl s4)))
    (hs4 : (expandGapFlow bo B hB).inst (.inl s4) = .branch tZero (some (.inl sGo2)))
    (hgo1 : (expandGapFlow bo B hB).inst (.inl sGo1) = .compute (.const 1 0) tNZ)
    (hgo2 : (expandGapFlow bo B hB).inst (.inl sGo2) = .compute (.const 2 0) tNZ)
    (hx1 : x 1 = 0) (hx2 : x 2 = 0)
    (isOne : Bool) (hval : if isOne then x c = 1 else x c = 0)
    (hcont : (expandGapFlow bo B hB).Eval lo hi (if isOne then tNZ else tZero) x pos xFin posFin t)
    (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi) (hcB : lo ≤ pos + c ∧ pos + c ≤ hi) :
    ∃ t' ≤ t + 6, (expandGapFlow bo B hB).Eval lo hi (some (.inl s0)) x pos xFin posFin t' := by
  have hbc00 : bo.branchCond (0 : K) 0 := ((bo.eq_iff_branchCond_and 0 0).mp rfl).1
  have hclr1 (v : K) : tapeSet (tapeSet x 1 v) 1 0 = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with hi'
    · subst hi'; exact hx1.symm
    · rfl
  have hclr2 (v : K) : tapeSet (tapeSet x 2 v) 2 0 = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with hi'
    · subst hi'; exact hx2.symm
    · rfl
  have hsc0 : ∀ j ∈ (expandGapFlow bo B hB).stateCoords (.inl s0), lo ≤ pos + j ∧ pos + j ≤ hi :=
    fun j hj => by simp only [stateCoords_match, hs0, BSSCompOp.coords_add, Finset.mem_insert,
      Finset.mem_singleton] at hj; rcases hj with rfl | rfl | rfl <;> omega
  have hsc1 : ∀ j ∈ (expandGapFlow bo B hB).stateCoords (.inl s1), lo ≤ pos + j ∧ pos + j ≤ hi :=
    fun j hj => by simp only [stateCoords_match, hs1, Finset.mem_insert,
      Finset.mem_singleton] at hj; rcases hj with rfl | rfl <;> omega
  have hsc2 : ∀ j ∈ (expandGapFlow bo B hB).stateCoords (.inl s2), lo ≤ pos + j ∧ pos + j ≤ hi :=
    fun j hj => by simp only [stateCoords_match, hs2, BSSCompOp.coords_const,
      Finset.mem_singleton] at hj; subst hj; omega
  have hsc3 : ∀ j ∈ (expandGapFlow bo B hB).stateCoords (.inl s3), lo ≤ pos + j ∧ pos + j ≤ hi :=
    fun j hj => by simp only [stateCoords_match, hs3, BSSCompOp.coords_add, Finset.mem_insert,
      Finset.mem_singleton] at hj; rcases hj with rfl | rfl | rfl <;> omega
  have hsc4 : ∀ j ∈ (expandGapFlow bo B hB).stateCoords (.inl s4), lo ≤ pos + j ∧ pos + j ≤ hi :=
    fun j hj => by simp only [stateCoords_match, hs4, Finset.mem_insert,
      Finset.mem_singleton] at hj; rcases hj with rfl | rfl <;> omega
  have hscG1 : ∀ j ∈ (expandGapFlow bo B hB).stateCoords (.inl sGo1), lo ≤ pos + j ∧ pos + j ≤ hi :=
    fun j hj => by simp only [stateCoords_match, hgo1, BSSCompOp.coords_const,
      Finset.mem_singleton] at hj; subst hj; omega
  have hscG2 : ∀ j ∈ (expandGapFlow bo B hB).stateCoords (.inl sGo2), lo ≤ pos + j ∧ pos + j ≤ hi :=
    fun j hj => by simp only [stateCoords_match, hgo2, BSSCompOp.coords_const,
      Finset.mem_singleton] at hj; subst hj; omega
  cases isOne with
  | false =>
    have hset1 : tapeSet x 1 (x c + x 1) = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'; · subst hi'; rw [hval, hx1, add_zero]
      · rfl
    have hset2 : tapeSet x 2 (x c + x 2) = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'; · subst hi'; rw [hval, hx2, add_zero]
      · rfl
    have hclr1' : tapeSet x 1 0 = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'; · subst hi'; exact hx1.symm
      · rfl
    refine ⟨t + 5, by omega, .step hsc0 ?_⟩
    simp only [stepState_match, hs0, BSSCompOp.apply_add, hset1]; refine .step hsc1 ?_
    simp only [stepState_match, hs1, hx1, hx2, hbc00, ↓reduceIte]; refine .step hsc2 ?_
    simp only [stepState_match, hs2, BSSCompOp.apply_const, hclr1']; refine .step hsc3 ?_
    simp only [stepState_match, hs3, BSSCompOp.apply_add, hset2]; refine .step hsc4 ?_
    simp only [stepState_match, hs4, hx1, hx2, hbc00, ↓reduceIte]; exact hcont
  | true =>
    have h1 : x c = 1 := hval
    by_cases hbc : bo.branchCond (1 : K) 0
    · have hnot01 : ¬ bo.branchCond (0 : K) 1 := fun h01 =>
        one_ne_zero ((bo.eq_iff_branchCond_and 1 0).mpr ⟨hbc, h01⟩)
      refine ⟨t + 6, by omega, .step hsc0 ?_⟩
      simp only [stepState_match, hs0, BSSCompOp.apply_add]; refine .step hsc1 ?_
      have hc1 : bo.branchCond (tapeSet x 1 (x c + x 1) 1) (tapeSet x 1 (x c + x 1) 2) := by
        simp [tapeSet_apply, h1, hx1, hx2, hbc]
      simp only [stepState_match, hs1, hc1, ↓reduceIte]; refine .step hsc2 ?_
      simp only [stepState_match, hs2, BSSCompOp.apply_const, hclr1]; refine .step hsc3 ?_
      simp only [stepState_match, hs3, BSSCompOp.apply_add]; refine .step hsc4 ?_
      have hc2 : ¬ bo.branchCond (tapeSet x 2 (x c + x 2) 1) (tapeSet x 2 (x c + x 2) 2) := by
        simp [tapeSet_apply, h1, hx1, hx2, hnot01]
      simp only [stepState_match, hs4, hc2, ↓reduceIte]; refine .step hscG2 ?_
      simp only [stepState_match, hgo2, BSSCompOp.apply_const, hclr2]; exact hcont
    · refine ⟨t + 3, by omega, .step hsc0 ?_⟩
      simp only [stepState_match, hs0, BSSCompOp.apply_add]; refine .step hsc1 ?_
      have hc1 : ¬ bo.branchCond (tapeSet x 1 (x c + x 1) 1) (tapeSet x 1 (x c + x 1) 2) := by
        simp [tapeSet_apply, h1, hx1, hx2, hbc]
      simp only [stepState_match, hs1, hc1, ↓reduceIte]; refine .step hscG1 ?_
      simp only [stepState_match, hgo1, BSSCompOp.apply_const, hclr1]; exact hcont

private theorem expandTape_zero {K : Type u} [Semiring K] (B : ℕ) (xs : List K) :
    expandTape B xs 0 = gapNormalForm xs := by
  ext i
  unfold expandTape
  rw [tapeOfBounded_apply]
  simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero]
  have h1 : ¬ (1 ≤ i ∧ i ≤ 0) := by omega
  simp only [h1, ↓reduceDIte]
  by_cases h2 : 1 ≤ i ∧ i ≤ 2 * (xs.length : ℤ)
  · simp only [h2]
    by_cases hmod : i % 2 = 1
    · have hlt : ((i - 1) / 2).toNat < xs.length := by omega
      have hi : i = 2 * (((i - 1) / 2).toNat : ℤ) + 1 := by omega
      simp only [hmod, hlt, ↓reduceIte, ↓reduceDIte]
      conv_rhs => rw [hi]
      exact (gapNormalForm_apply_odd xs hlt).symm
    · have hlt : ((i - 2) / 2).toNat < xs.length := by omega
      have hi : i = 2 * (((i - 2) / 2).toNat : ℤ) + 2 := by omega
      simp only [hmod, ↓reduceIte]
      conv_rhs => rw [hi]
      exact (gapNormalForm_apply_even xs hlt).symm
  · simp only [h2, ↓reduceDIte]
    rcases le_or_gt i 0 with hle | hgt
    · exact (gapNormalForm_apply_le_zero xs hle).symm
    · exact (gapNormalForm_apply_gt xs (by omega)).symm

private theorem shiftBy_expandTape_end {K : Type u} [Semiring K] {B : ℕ} (_hB : 20 ≤ B)
    (xs : List K) :
    shiftBy (-(B : ℤ) * (xs.length : ℤ)) (expandTape B xs xs.length) = initSimTape B xs := by
  ext i
  rw [shiftBy_apply]
  unfold expandTape initSimTape
  rw [tapeOfBounded_apply, tapeOfBounded_apply]
  have hnot2 : ¬ (1 ≤ i + -(B : ℤ) * (xs.length : ℤ) ∧
      i + -(B : ℤ) * (xs.length : ℤ) ≤ 2 * ((xs.length : ℤ) - (xs.length : ℤ))) := by omega
  by_cases h1 : 1 ≤ i ∧ i ≤ (B : ℤ) * (xs.length : ℤ)
  · have h1' : -(B : ℤ) * (xs.length : ℤ) + 1 ≤ i + -(B : ℤ) * (xs.length : ℤ) ∧
        i + -(B : ℤ) * (xs.length : ℤ) ≤ 0 := by constructor <;> linarith
    rw [dite_eq_left h1', dite_eq_left h1]
    have hmod : (i + -(B : ℤ) * (xs.length : ℤ) - 1) % (B : ℤ) = (i - 1) % (B : ℤ) := by
      have : i + -(B : ℤ) * (xs.length : ℤ) - 1 = (i - 1) + (B : ℤ) * -(xs.length : ℤ) := by ring
      rw [this, Int.add_mul_emod_self_left]
    have hdiv : i + -(B : ℤ) * (xs.length : ℤ) - 1 + (B : ℤ) * (xs.length : ℤ) = i - 1 := by ring
    rw [hmod, hdiv]
  · have h1' : ¬ (-(B : ℤ) * (xs.length : ℤ) + 1 ≤ i + -(B : ℤ) * (xs.length : ℤ) ∧
        i + -(B : ℤ) * (xs.length : ℤ) ≤ 0) := by
      rintro ⟨ha, hb⟩; exact h1 ⟨by linarith, by linarith⟩
    simp only [h1, h1', hnot2, ↓reduceDIte]

/-- Helper 1 (final walk-left): walks left `j` blocks from `expandTape B xs n` to `initSimTape`. -/
private theorem eval_expandFinalWalk {K : Type u} [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) (xs : List K) :
    ∀ (j : ℕ), j ≤ xs.length →
      ∃ t ≤ (j + 1) * (B + 6),
        (expandGapFlow bo B hB).Eval (-(B : ℤ) * ((xs.length : ℤ) + 1)) (2 * (xs.length : ℤ) + 6)
          (some (.inl .finalWalk0))
          (shiftBy (-(B : ℤ) * ((xs.length - j : ℕ) : ℤ)) (expandTape B xs xs.length))
          (2 * (xs.length : ℤ) - (B : ℤ) * ((xs.length - j : ℕ) : ℤ))
          (initSimTape B xs) (2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ)) t := by
  have hBZ : (20 : ℤ) ≤ (B : ℤ) := by omega
  intro j
  induction j with
  | zero =>
    intro _
    have hsh : shiftBy (-(B : ℤ) * ((xs.length - 0 : ℕ) : ℤ)) (expandTape B xs xs.length) =
        initSimTape B xs := by
      simpa [Nat.sub_zero] using shiftBy_expandTape_end hB xs
    have hpos : 2 * (xs.length : ℤ) - (B : ℤ) * ((xs.length - 0 : ℕ) : ℤ) =
        2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ) := by simp
    have hx1 : initSimTape B xs 1 = 0 := by
      unfold initSimTape; rw [tapeOfBounded_apply]
      have hm : ((1 : ℤ) - 1) % (B : ℤ) = 0 := by simp
      simp only [hm]; split_ifs <;> first | omega | rfl
    have hx2 : initSimTape B xs 2 = 0 := by
      unfold initSimTape; rw [tapeOfBounded_apply]
      have hm : ((2 : ℤ) - 1) % (B : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      simp only [hm]; split_ifs <;> first | omega | rfl
    have hxC : initSimTape B xs (3 - (B : ℤ)) = 0 := by
      unfold initSimTape; rw [tapeOfBounded_apply]
      have hnot : ¬ (1 ≤ 3 - (B : ℤ) ∧ 3 - (B : ℤ) ≤ (B : ℤ) * (xs.length : ℤ)) := by omega
      simp only [hnot, ↓reduceDIte]
    rw [hsh, hpos]
    obtain ⟨t', ht', hrun⟩ := eval_expandZeroTest bo B hB
      (lo := -(B : ℤ) * ((xs.length : ℤ) + 1)) (hi := 2 * (xs.length : ℤ) + 6)
      (s0 := .finalWalk0) (c := 3 - (B : ℤ))
      rfl rfl rfl rfl rfl rfl rfl hx1 hx2 false hxC
      (.exit (initSimTape B xs) (2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ)))
      (by constructor <;> nlinarith) (by constructor <;> nlinarith)
    exact ⟨t', by omega, hrun⟩
  | succ j ih =>
    intro hj
    obtain ⟨tRec, htRec, hRec⟩ := ih (by omega)
    set x := shiftBy (-(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ)) (expandTape B xs xs.length)
    set p := 2 * (xs.length : ℤ) - (B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ)
    have hnot2 (c : ℤ) : ¬ (1 ≤ c + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) ∧
        c + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) ≤
          2 * ((xs.length : ℤ) - (xs.length : ℤ))) := by omega
    have hx12 (c : ℤ) (hc : c = 1 ∨ c = 2) : x c = 0 := by
      simp only [x, shiftBy_apply, expandTape, tapeOfBounded_apply, hnot2 c, ↓reduceDIte]
      by_cases hj0 : xs.length - (j + 1) = 0
      · have h1 : ¬ (-(B : ℤ) * (xs.length : ℤ) + 1 ≤
            c + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) ∧
            c + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) ≤ 0) := by rw [hj0]; simp; omega
        simp only [h1, ↓reduceDIte]
      · have hle1 : (1 : ℤ) ≤ ((xs.length - (j + 1) : ℕ) : ℤ) := by omega
        have hlen : ((xs.length - (j + 1) : ℕ) : ℤ) ≤ (xs.length : ℤ) := by omega
        have h1 : -(B : ℤ) * (xs.length : ℤ) + 1 ≤
            c + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) ∧
            c + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) ≤ 0 := by
          rcases hc with rfl | rfl <;> constructor <;> nlinarith
        have hm : (c + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) - 1) % (B : ℤ) = c - 1 := by
          have : c + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) - 1 =
              (c - 1) + (B : ℤ) * -((xs.length - (j + 1) : ℕ) : ℤ) := by ring
          rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [dite_eq_left h1, hm]; split_ifs <;> first | omega | rfl
    have hx1 : x 1 = 0 := hx12 1 (Or.inl rfl)
    have hx2 : x 2 = 0 := hx12 2 (Or.inr rfl)
    have hxC : x (3 - (B : ℤ)) = 1 := by
      simp only [x, shiftBy_apply, expandTape, tapeOfBounded_apply]
      have hlen : ((xs.length - (j + 1) : ℕ) : ℤ) + 1 ≤ (xs.length : ℤ) := by omega
      have h1 : -(B : ℤ) * (xs.length : ℤ) + 1 ≤
          (3 - (B : ℤ)) + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) ∧
          (3 - (B : ℤ)) + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) ≤ 0 := by
        constructor <;> nlinarith
      have hm : ((3 - (B : ℤ)) + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) - 1) % (B : ℤ) =
          2 := by
        have : (3 - (B : ℤ)) + -(B : ℤ) * ((xs.length - (j + 1) : ℕ) : ℤ) - 1 =
            2 + (B : ℤ) * (-1 - ((xs.length - (j + 1) : ℕ) : ℤ)) := by ring
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [dite_eq_left h1, hm]; split_ifs <;> first | omega | rfl
    have hshStep : shiftBy (-((B - 0 : ℕ) : ℤ)) x =
        shiftBy (-(B : ℤ) * ((xs.length - j : ℕ) : ℤ)) (expandTape B xs xs.length) := by
      simp only [x, Nat.sub_zero, shiftBy_shiftBy]
      congr 1
      have : ((xs.length - j : ℕ) : ℤ) = ((xs.length - (j + 1) : ℕ) : ℤ) + 1 := by omega
      rw [this]; ring
    have hposStep : p - ((B - 0 : ℕ) : ℤ) =
        2 * (xs.length : ℤ) - (B : ℤ) * ((xs.length - j : ℕ) : ℤ) := by
      have : ((xs.length - j : ℕ) : ℤ) = ((xs.length - (j + 1) : ℕ) : ℤ) + 1 := by omega
      simp only [p, Nat.sub_zero]; rw [this]; ring
    have hlenLe : ((xs.length - (j + 1) : ℕ) : ℤ) ≤ (xs.length : ℤ) := by omega
    have hBm1 : ((B - 0 - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
    have hshRun := eval_expandShiftRightB bo B hB (lo := -(B : ℤ) * ((xs.length : ℤ) + 1))
      (hi := 2 * (xs.length : ℤ) + 6) false 0 (by omega) x p
      (by dsimp only [p]; rw [hBm1]; nlinarith) (by dsimp only [p]; nlinarith)
      (by rw [hshStep, hposStep]; simpa using hRec)
    obtain ⟨t', ht', hrun⟩ := eval_expandZeroTest bo B hB (s0 := .finalWalk0) (c := 3 - (B : ℤ))
      rfl rfl rfl rfl rfl rfl rfl hx1 hx2 true hxC hshRun
      (by dsimp only [p]; constructor <;> nlinarith)
      (by dsimp only [p]; constructor <;> nlinarith)
    refine ⟨t', ?_, hrun⟩
    have : (j + 1 + 1) * (B + 6) = (j + 1) * (B + 6) + (B + 6) := by ring
    omega

/-- Helper 2 (`write0..write6`): writes new block `k` from `expandShiftTape B xs k k` and advances
to `outer0` at `2 * (k + 1)`. -/
private theorem eval_expandWrite {K : Type u} [Semiring K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) (xs : List K) {k : ℕ} (hk : k < xs.length) {tNext : ℕ}
    (hNext : (expandGapFlow bo B hB).Eval (-(B : ℤ) * ((xs.length : ℤ) + 1))
      (2 * (xs.length : ℤ) + 6) (some (.inl .outer0))
      (expandTape B xs (k + 1)) (2 * ((k + 1 : ℕ) : ℤ))
      (initSimTape B xs) (2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ)) tNext) :
    (expandGapFlow bo B hB).Eval (-(B : ℤ) * ((xs.length : ℤ) + 1)) (2 * (xs.length : ℤ) + 6)
      (some (.inl .write0)) (expandShiftTape B xs k k) (2 * (k : ℤ))
      (initSimTape B xs) (2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ)) (tNext + 7) := by
  have hBZ : (20 : ℤ) ≤ (B : ℤ) := by omega
  have hBk : (0 : ℤ) ≤ (B : ℤ) * (k : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h7z : expandShiftTape B xs k k (7 - (B : ℤ)) = 0 := by
    unfold expandShiftTape; rw [tapeOfBounded_apply]
    have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ 7 - (B : ℤ) ∧
        7 - (B : ℤ) ≤ -(B : ℤ) * ((k + 1 - k : ℕ) : ℤ) + 2) := by
      have : k + 1 - k = 1 := by omega
      rw [this]; simp only [Nat.cast_one, mul_one]; omega
    have hB' : ¬ (-(B : ℤ) * ((k - k : ℕ) : ℤ) + 1 ≤ 7 - (B : ℤ) ∧ 7 - (B : ℤ) ≤ 0) := by
      simp; omega
    have hC : ¬ (3 ≤ 7 - (B : ℤ) ∧ 7 - (B : ℤ) ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by omega
    have hm1 : 7 - (B : ℤ) ≠ -1 := by omega
    have h0 : 7 - (B : ℤ) ≠ 0 := by omega
    simp only [hA, hB', hC, hm1, h0, ↓reduceDIte, ↓reduceIte]
  have hm1 : expandShiftTape B xs k k (-1) = xs[k]'hk := by
    unfold expandShiftTape; rw [tapeOfBounded_apply]
    have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ -1 ∧
        -1 ≤ -(B : ℤ) * ((k + 1 - k : ℕ) : ℤ) + 2) := by
      have : k + 1 - k = 1 := by omega
      rw [this]; simp only [Nat.cast_one, mul_one]; omega
    have hB' : ¬ (-(B : ℤ) * ((k - k : ℕ) : ℤ) + 1 ≤ -1 ∧ (-1 : ℤ) ≤ 0) := by simp
    simp only [hA, hB', hk, ↓reduceDIte, ↓reduceIte]
  have hfinTape :
      shiftLeft (shiftLeft (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet
        (expandShiftTape B xs k k) 0 0) (5 - (B : ℤ)) 1) (6 - (B : ℤ)) 1)
        (7 - (B : ℤ)) (xs[k]'hk)) (-1) 0)) = expandTape B xs (k + 1) := by
    ext i
    rw [shiftLeft_apply, shiftLeft_apply]
    simp only [tapeSet_apply]
    by_cases hi1 : i + 1 + 1 = -1
    · simp only [hi1, ↓reduceIte]
      unfold expandTape; rw [tapeOfBounded_apply]
      have h1 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 ≤ i ∧ i ≤ 0 := by
        push_cast; constructor <;> nlinarith
      have hm : (i - 1) % (B : ℤ) = (B : ℤ) - 4 := by
        have : i - 1 = ((B : ℤ) - 4) + (B : ℤ) * (-1) := by omega
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      simp only [h1, hm]; split_ifs <;> first | omega | rfl
    · simp only [hi1, ↓reduceIte]
      by_cases hi7 : i + 1 + 1 = 7 - (B : ℤ)
      · simp only [hi7, ↓reduceIte]
        unfold expandTape; rw [tapeOfBounded_apply]
        have h1 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 ≤ i ∧ i ≤ 0 := by
          push_cast; constructor <;> nlinarith
        have hm : (i - 1) % (B : ℤ) = 4 := by
          have : i - 1 = 4 + (B : ℤ) * (-1) := by omega
          rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        have hd : (i - 1 + (B : ℤ) * ((k + 1 : ℕ) : ℤ)) / (B : ℤ) = (k : ℤ) := by
          have hEq : i - 1 + (B : ℤ) * ((k + 1 : ℕ) : ℤ) = 4 + (B : ℤ) * (k : ℤ) := by
            push_cast; linarith
          rw [hEq, Int.add_mul_ediv_left _ _ (by omega),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
        rw [dite_eq_left h1]; dsimp only; rw [hm, hd, Int.toNat_natCast]
        norm_num [hk]
      · simp only [hi7, ↓reduceIte]
        by_cases hi6 : i + 1 + 1 = 6 - (B : ℤ)
        · simp only [hi6, ↓reduceIte]
          unfold expandTape; rw [tapeOfBounded_apply]
          have h1 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 ≤ i ∧ i ≤ 0 := by
            push_cast; constructor <;> nlinarith
          have hm : (i - 1) % (B : ℤ) = 3 := by
            have : i - 1 = 3 + (B : ℤ) * (-1) := by omega
            rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [dite_eq_left h1]; dsimp only; rw [hm]
          simp only [show (3 : ℤ) + 1 = 4 by decide, or_true, ↓reduceIte]
        · simp only [hi6, ↓reduceIte]
          by_cases hi5 : i + 1 + 1 = 5 - (B : ℤ)
          · simp only [hi5, ↓reduceIte]
            unfold expandTape; rw [tapeOfBounded_apply]
            have h1 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 ≤ i ∧ i ≤ 0 := by
              push_cast; constructor <;> nlinarith
            have hm : (i - 1) % (B : ℤ) = 2 := by
              have : i - 1 = 2 + (B : ℤ) * (-1) := by omega
              rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
            rw [dite_eq_left h1]; dsimp only; rw [hm]
            simp only [show (2 : ℤ) + 1 = 3 by decide, true_or, ↓reduceIte]
          · simp only [hi5, ↓reduceIte]
            by_cases hi0 : i + 1 + 1 = 0
            · simp only [hi0, ↓reduceIte]
              unfold expandTape; rw [tapeOfBounded_apply]
              have h1 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 ≤ i ∧ i ≤ 0 := by
                push_cast; constructor <;> nlinarith
              have hm : (i - 1) % (B : ℤ) = (B : ℤ) - 3 := by
                have : i - 1 = ((B : ℤ) - 3) + (B : ℤ) * (-1) := by omega
                rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
              rw [dite_eq_left h1]; dsimp only; rw [hm]
              split_ifs <;> first | omega | rfl
            · simp only [hi0, ↓reduceIte]
              unfold expandShiftTape expandTape
              rw [tapeOfBounded_apply, tapeOfBounded_apply]
              have hBkk : ¬ (-(B : ℤ) * ((k - k : ℕ) : ℤ) + 1 ≤ i + 1 + 1 ∧ i + 1 + 1 ≤ 0) :=
                by simp; omega
              have hksub : k + 1 - k = 1 := by omega
              simp only [hBkk, hksub, Nat.cast_one, mul_one, hi1, hi0, ↓reduceDIte, ↓reduceIte]
              by_cases hA : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ i + 1 + 1 ∧
                  i + 1 + 1 ≤ -(B : ℤ) + 2
              · have h1 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 ≤ i ∧ i ≤ 0 := by omega
                have heq1 : i + 1 + 1 - 3 = i - 1 := by omega
                rw [dite_eq_left hA, dite_eq_left h1, heq1]
              · rw [dite_eq_right hA]
                by_cases h1 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 ≤ i ∧ i ≤ 0
                · have hC : ¬ (3 ≤ i + 1 + 1 ∧ i + 1 + 1 ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) :=
                    by omega
                  rw [dite_eq_left h1, dite_eq_right hC]
                  have hremB : -(B : ℤ) + 1 ≤ i ∧ i ≤ 0 := by omega
                  have hm : (i - 1) % (B : ℤ) = i - 1 + (B : ℤ) := by
                    have hEq : i - 1 = (i - 1 + (B : ℤ)) + (B : ℤ) * (-1) := by ring
                    conv_lhs => rw [hEq, Int.add_mul_emod_self_left,
                      Int.emod_eq_of_lt (by omega) (by omega)]
                  rw [hm]
                  split_ifs <;> first | omega | rfl
                · rw [dite_eq_right h1]
                  by_cases hC : 3 ≤ i + 1 + 1 ∧ i + 1 + 1 ≤ 2 * ((xs.length : ℤ) - (k : ℤ))
                  · have h2 : 1 ≤ i ∧ i ≤ 2 * ((xs.length : ℤ) - ((k + 1 : ℕ) : ℤ)) := by omega
                    have hmod : (i + 1 + 1) % 2 = i % 2 := by omega
                    have hidx : k + ((i + 1 + 1 - 1) / 2).toNat =
                        (k + 1) + ((i - 1) / 2).toNat := by omega
                    rw [dite_eq_left hC, dite_eq_left h2, hmod, hidx]
                  · have h2 : ¬ (1 ≤ i ∧ i ≤ 2 * ((xs.length : ℤ) - ((k + 1 : ℕ) : ℤ))) := by omega
                    rw [dite_eq_right hC, dite_eq_right h2]
  have hbd (c : ℤ) (hc : 5 - (B : ℤ) ≤ c ∧ c ≤ 0) :
      -(B : ℤ) * ((xs.length : ℤ) + 1) ≤ 2 * (k : ℤ) + c ∧
      2 * (k : ℤ) + c ≤ 2 * (xs.length : ℤ) + 6 := by constructor <;> nlinarith
  have hst (c : ℤ) (hc : 5 - (B : ℤ) ≤ c ∧ c ≤ 0) : ∀ x ∈ ({c} : Finset ℤ),
      -(B : ℤ) * ((xs.length : ℤ) + 1) ≤ 2 * (k : ℤ) + x ∧
      2 * (k : ℤ) + x ≤ 2 * (xs.length : ℤ) + 6 := fun _ hx => by
    rw [Finset.mem_singleton] at hx; subst hx; exact hbd _ hc
  refine .step (by simpa [stateCoords_match, expandGapFlow] using hst 0 (by omega)) ?_
  simp only [stepState_match, expandGapFlow, BSSCompOp.apply_const]
  refine .step (by simpa [stateCoords_match] using hst (5 - (B : ℤ)) (by omega)) ?_
  simp only [stepState_match, BSSCompOp.apply_const]
  refine .step (by simpa [stateCoords_match] using hst (6 - (B : ℤ)) (by omega)) ?_
  simp only [stepState_match, BSSCompOp.apply_const]
  refine .step (fun c hc => by
    simp only [stateCoords_match, BSSCompOp.coords_add, Finset.mem_insert,
      Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> exact hbd _ (by omega)) ?_
  simp only [stepState_match, BSSCompOp.apply_add]
  have hv7 : (tapeSet (tapeSet (tapeSet (expandShiftTape B xs k k) 0 0) (5 - (B : ℤ)) 1)
      (6 - (B : ℤ)) 1) (-1) + (tapeSet (tapeSet (tapeSet (expandShiftTape B xs k k) 0 0)
      (5 - (B : ℤ)) 1) (6 - (B : ℤ)) 1) (7 - (B : ℤ)) = xs[k]'hk := by
    simp only [tapeSet_apply, show (-1 : ℤ) ≠ 6 - (B : ℤ) by omega,
      show (-1 : ℤ) ≠ 5 - (B : ℤ) by omega, show (-1 : ℤ) ≠ 0 by decide,
      show 7 - (B : ℤ) ≠ 6 - (B : ℤ) by omega, show 7 - (B : ℤ) ≠ 5 - (B : ℤ) by omega,
      show 7 - (B : ℤ) ≠ 0 by omega, ↓reduceIte, hm1, h7z, add_zero]
  rw [hv7]
  refine .step (by simpa [stateCoords_match] using hst (-1) (by omega)) ?_
  simp only [stepState_match, BSSCompOp.apply_const]
  refine .step (by simpa [stateCoords_match] using hst 0 (by omega)) ?_
  simp only [stepState_match, BSSShiftDir.apply_left, BSSShiftDir.delta_left]
  refine .step (fun c hc => by
    simp only [stateCoords_match, Finset.mem_singleton] at hc
    subst hc; constructor <;> nlinarith) ?_
  simp only [stepState_match, BSSShiftDir.apply_left, BSSShiftDir.delta_left]
  have hposEq : 2 * (k : ℤ) + 1 + 1 = 2 * ((k + 1 : ℕ) : ℤ) := by omega
  rw [hfinTape, hposEq]
  exact hNext

/-- Tape transition identity for one step of the `shift0` loop. -/
private theorem expandShiftTape_step {K : Type u} [Semiring K]
    (B : ℕ) (hB : 20 ≤ B) (xs : List K) {k d : ℕ} (hk : k < xs.length) (hd : d + 1 ≤ k) :
    let j := k - (d + 1)
    let x := shiftBy (-(B : ℤ) * ((d + 1 : ℕ) : ℤ)) (expandShiftTape B xs k j)
    shiftBy ((B - 0 : ℕ) : ℤ)
      (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet x (5 - (B : ℤ)) 1)
        (6 - (B : ℤ)) 1) (7 - (B : ℤ)) (xs[j]'(by omega))) 3 0) 4 0) 5 0) =
    shiftBy (-(B : ℤ) * (d : ℤ)) (expandShiftTape B xs k (j + 1)) := by
  intro j x
  have hBZ : (20 : ℤ) ≤ (B : ℤ) := by omega
  have hkd : k - j = d + 1 := by omega
  have hk1d : k + 1 - j = d + 2 := by omega
  have hkd1 : k - (j + 1) = d := by omega
  have hk1d1 : k + 1 - (j + 1) = d + 1 := by omega
  have hdZ : ((d + 1 : ℕ) : ℤ) ≤ (k : ℤ) := by omega
  ext i
  rw [shiftBy_apply, shiftBy_apply]
  simp only [Nat.sub_zero, tapeSet_apply]
  set c : ℤ := i + (B : ℤ)
  set u : ℤ := i + -(B : ℤ) * (d : ℤ)
  have hcEq : c + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) = u := by dsimp only [c, u]; push_cast; ring
  by_cases hc345 : c = 5 ∨ c = 4 ∨ c = 3
  · have hlhs : (if c = 5 then (0 : K) else if c = 4 then 0 else if c = 3 then 0 else
        if c = 7 - (B : ℤ) then xs[j]'(by omega) else if c = 6 - (B : ℤ) then 1 else
        if c = 5 - (B : ℤ) then 1 else x c) = 0 := by
      rcases hc345 with h | h | h <;> simp [h]
    rw [hlhs]; unfold expandShiftTape; rw [tapeOfBounded_apply, hkd1, hk1d1]
    have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ u ∧ u ≤ -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 2) := by
      rintro ⟨_, h2⟩; dsimp only [c, u] at hc345 h2; push_cast at h2
      rcases hc345 with h | h | h <;> nlinarith only [hBZ, h, h2]
    have hB' : ¬ (-(B : ℤ) * (d : ℤ) + 1 ≤ u ∧ u ≤ 0) := by
      rintro ⟨h1, _⟩; dsimp only [c, u] at hc345 h1
      rcases hc345 with h | h | h <;> nlinarith only [hBZ, h, h1]
    have hC : ¬ (3 ≤ u ∧ u ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by
      rintro ⟨h1, _⟩; dsimp only [c, u] at hc345 h1
      rcases hc345 with h | h | h <;> nlinarith only [hBZ, h, h1]
    have hum1 : u ≠ -1 := by
      dsimp only [c, u] at hc345 ⊢; rcases hc345 with h | h | h <;> nlinarith only [hBZ, h]
    have hu0 : u ≠ 0 := by
      dsimp only [c, u] at hc345 ⊢; rcases hc345 with h | h | h <;> nlinarith only [hBZ, h]
    rw [dite_eq_right hA, dite_eq_right hB', dite_eq_right hC]
    simp only [hum1, hu0, ↓reduceIte]
  · have hc5 : c ≠ 5 := fun h => hc345 (Or.inl h)
    have hc4 : c ≠ 4 := fun h => hc345 (Or.inr (Or.inl h))
    have hc3 : c ≠ 3 := fun h => hc345 (Or.inr (Or.inr h))
    simp only [hc5, hc4, hc3, ↓reduceIte]
    by_cases hc7 : c = 7 - (B : ℤ)
    · simp only [hc7, ↓reduceIte]; unfold expandShiftTape; rw [tapeOfBounded_apply, hk1d1]
      have hiEq : i = 7 - 2 * (B : ℤ) := by dsimp only [c] at hc7; omega
      have hA : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ u ∧ u ≤ -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 2 := by
        dsimp only [u]; rw [hiEq]; push_cast at hdZ ⊢; constructor <;> nlinarith only [hBZ, hdZ]
      have hm : (u - 3) % (B : ℤ) = 4 := by
        rw [show u - 3 = 4 + (B : ℤ) * (-2 - (d : ℤ)) by dsimp only [u]; rw [hiEq]; ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hd' : (u - 3 + (B : ℤ) * ((k + 1 : ℕ) : ℤ)) / (B : ℤ) = (j : ℤ) := by
        have hEq : u - 3 + (B : ℤ) * ((k + 1 : ℕ) : ℤ) = 4 + (B : ℤ) * (j : ℤ) := by
          dsimp only [u]; rw [hiEq, show (j : ℤ) = (k : ℤ) - (d : ℤ) - 1 by omega]; push_cast; ring
        rw [hEq, Int.add_mul_ediv_left _ _ (by omega),
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      rw [dite_eq_left hA]; dsimp only; rw [hm, hd', Int.toNat_natCast]
      norm_num [show j < xs.length by omega]
    · simp only [hc7, ↓reduceIte]
      by_cases hc6 : c = 6 - (B : ℤ)
      · simp only [hc6, ↓reduceIte]; unfold expandShiftTape; rw [tapeOfBounded_apply, hk1d1]
        have hiEq : i = 6 - 2 * (B : ℤ) := by dsimp only [c] at hc6; omega
        have hA : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ u ∧ u ≤ -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 2 := by
          dsimp only [u]; rw [hiEq]; push_cast at hdZ ⊢; constructor <;> nlinarith only [hBZ, hdZ]
        have hm : (u - 3) % (B : ℤ) = 3 := by
          rw [show u - 3 = 3 + (B : ℤ) * (-2 - (d : ℤ)) by dsimp only [u]; rw [hiEq]; ring,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [dite_eq_left hA]; dsimp only; rw [hm]; norm_num
      · simp only [hc6, ↓reduceIte]
        by_cases hc5' : c = 5 - (B : ℤ)
        · simp only [hc5', ↓reduceIte]; unfold expandShiftTape; rw [tapeOfBounded_apply, hk1d1]
          have hiEq : i = 5 - 2 * (B : ℤ) := by dsimp only [c] at hc5'; omega
          have hA : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ u ∧
              u ≤ -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 2 := by
            dsimp only [u]; rw [hiEq]; push_cast at hdZ ⊢; constructor <;> nlinarith only [hBZ, hdZ]
          have hm : (u - 3) % (B : ℤ) = 2 := by
            rw [show u - 3 = 2 + (B : ℤ) * (-2 - (d : ℤ)) by dsimp only [u]; rw [hiEq]; ring,
              Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [dite_eq_left hA]; dsimp only; rw [hm]; norm_num
        · simp only [hc5', ↓reduceIte, x, shiftBy_apply,
            hcEq, expandShiftTape, tapeOfBounded_apply, hkd, hk1d, hkd1, hk1d1]
          by_cases hA1 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ u ∧
              u ≤ -(B : ℤ) * ((d + 2 : ℕ) : ℤ) + 2
          · have hA2 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ u ∧
                u ≤ -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 2 :=
              ⟨hA1.1, by push_cast at hA1 ⊢; nlinarith only [hBZ, hA1.2]⟩
            rw [dite_eq_left hA1, dite_eq_left hA2]
          · rw [dite_eq_right hA1]
            by_cases hA2 : -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ u ∧
                u ≤ -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 2
            · rw [dite_eq_left hA2]
              have huGt : -(B : ℤ) * ((d + 2 : ℕ) : ℤ) + 2 < u :=
                lt_of_not_ge fun h => hA1 ⟨hA2.1, h⟩
              have hcRange : -(B : ℤ) + 3 ≤ c ∧ c ≤ 2 := by
                have h2 := hA2.2; dsimp only [c, u] at huGt h2 ⊢; push_cast at huGt h2
                constructor <;> nlinarith only [hBZ, huGt, h2]
              have hmR : (u - 3) % (B : ℤ) = c - 3 + (B : ℤ) := by
                rw [show u - 3 = (c - 3 + (B : ℤ)) + (B : ℤ) * (-((d + 2 : ℕ) : ℤ)) by
                    dsimp only [c, u]; push_cast; ring,
                  Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
              rw [hmR]
              have hR34 : ¬ (c - 3 + (B : ℤ) + 1 = 3 ∨ c - 3 + (B : ℤ) + 1 = 4) := by omega
              have hR5 : c - 3 + (B : ℤ) + 1 ≠ 5 := by omega
              simp only [hR34, hR5, ↓reduceIte]
              by_cases hB1 : -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 1 ≤ u ∧ u ≤ 0
              · rw [dite_eq_left hB1]
                have hc12 : c = 1 ∨ c = 2 := by
                  have h1 := hB1.1; have h2 := hA2.2; dsimp only [c, u] at h1 h2 ⊢
                  push_cast at h1 h2; omega
                have hum1 : u ≠ -1 := by
                  dsimp only [c, u] at hc12 ⊢
                  rcases hc12 with h | h <;> nlinarith only [hBZ, h]
                have hu0 : u ≠ 0 := by
                  dsimp only [c, u] at hc12 ⊢
                  rcases hc12 with h | h <;> nlinarith only [hBZ, h]
                have hm : (u - 1) % (B : ℤ) = c - 1 := by
                  rw [show u - 1 = (c - 1) + (B : ℤ) * (-((d + 1 : ℕ) : ℤ)) by
                      dsimp only [c, u]; push_cast; ring,
                    Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
                simp only [hum1, hu0, ↓reduceIte, hm]; split_ifs <;> first | omega | rfl
              · have h2 := hA2.2
                have hC : ¬ (3 ≤ u ∧ u ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by
                  rintro ⟨h1, _⟩; push_cast at h2; nlinarith only [hBZ, h1, h2]
                rw [dite_eq_right hB1, dite_eq_right hC]
                simp only [show u ≠ -1 by push_cast at h2; nlinarith only [hBZ, h2],
                  show u ≠ 0 by push_cast at h2; nlinarith only [hBZ, h2], ↓reduceIte]
            · rw [dite_eq_right hA2]
              by_cases hB2 : -(B : ℤ) * (d : ℤ) + 1 ≤ u ∧ u ≤ 0
              · have hB1 : -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 1 ≤ u ∧ u ≤ 0 :=
                  ⟨by push_cast; nlinarith only [hBZ, hB2.1], hB2.2⟩
                rw [dite_eq_left hB1, dite_eq_left hB2]
              · rw [dite_eq_right hB2]
                by_cases hB1 : -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 1 ≤ u ∧ u ≤ 0
                · rw [dite_eq_left hB1]
                  have huLt : u < -(B : ℤ) * (d : ℤ) + 1 :=
                    lt_of_not_ge fun h => hB2 ⟨h, hB1.2⟩
                  have huIn : -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 1 ≤ u ∧
                      u ≤ -(B : ℤ) * (d : ℤ) := ⟨hB1.1, by omega⟩
                  by_cases hm1 : u = -1
                  · simp [hm1]
                  · by_cases h0 : u = 0
                    · simp [h0]
                    · have hC : ¬ (3 ≤ u ∧ u ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by
                        rintro ⟨h1, _⟩; nlinarith only [hBZ, h1, huIn.2]
                      rw [dite_eq_right hC]; simp only [hm1, h0, ↓reduceIte]
                      have hcIn : 1 ≤ c ∧ c ≤ (B : ℤ) := by
                        dsimp only [c, u] at huIn ⊢; push_cast at huIn
                        constructor <;> nlinarith only [hBZ, huIn.1, huIn.2]
                      have hm : (u - 1) % (B : ℤ) = c - 1 := by
                        rw [show u - 1 = (c - 1) + (B : ℤ) * -((d + 1 : ℕ) : ℤ) by
                            dsimp only [c, u]; push_cast; ring,
                          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
                      rw [hm]; split_ifs <;> first | omega | rfl
                · rw [dite_eq_right hB1]

/-- Helper 3 (`shift0` loop): shifts `d` blocks left by `B - 2` each, finishing at `write0`. -/
private theorem eval_expandShiftLoop {K : Type u} [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) (xs : List K) {k : ℕ} (hk : k < xs.length) {tNext : ℕ}
    (hwrite : (expandGapFlow bo B hB).Eval (-(B : ℤ) * ((xs.length : ℤ) + 1))
      (2 * (xs.length : ℤ) + 6) (some (.inl .write0)) (expandShiftTape B xs k k) (2 * (k : ℤ))
      (initSimTape B xs) (2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ)) (tNext + 7)) :
    ∀ (d : ℕ), d ≤ k →
      ∃ tS ≤ d * (B + 12) + 13 + tNext,
        (expandGapFlow bo B hB).Eval (-(B : ℤ) * ((xs.length : ℤ) + 1)) (2 * (xs.length : ℤ) + 6)
          (some (.inl .shift0))
          (shiftBy (-(B : ℤ) * (d : ℤ)) (expandShiftTape B xs k (k - d)))
          (2 * (k : ℤ) - (B : ℤ) * (d : ℤ))
          (initSimTape B xs) (2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ)) tS := by
  have hBZ : (20 : ℤ) ≤ (B : ℤ) := by omega
  have hkZ : (k : ℤ) < (xs.length : ℤ) := by omega
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.cast_zero, mul_zero, shiftBy_zero, Nat.sub_zero, sub_zero]
    have hksub : k + 1 - k = 1 := by omega
    have hkk : k - k = 0 := by omega
    have hx12 (c : ℤ) (hc : c = 1 ∨ c = 2) : expandShiftTape B xs k k c = 0 := by
      unfold expandShiftTape; rw [tapeOfBounded_apply, hksub, hkk]
      have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ c ∧ c ≤ -(B : ℤ) * ((1 : ℕ) : ℤ) + 2) := by
        simp only [Nat.cast_one, mul_one]; omega
      have hB' : ¬ (-(B : ℤ) * ((0 : ℕ) : ℤ) + 1 ≤ c ∧ c ≤ 0) := by simp; omega
      have hC : ¬ (3 ≤ c ∧ c ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by omega
      rw [dite_eq_right hA, dite_eq_right hB', dite_eq_right hC]
      simp only [show c ≠ -1 by omega, show c ≠ 0 by omega, ↓reduceIte]
    have hx0 : expandShiftTape B xs k k 0 = 1 := by
      unfold expandShiftTape; rw [tapeOfBounded_apply, hksub, hkk]
      have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ 0 ∧
          (0 : ℤ) ≤ -(B : ℤ) * ((1 : ℕ) : ℤ) + 2) := by simp only [Nat.cast_one, mul_one]; omega
      have hB' : ¬ (-(B : ℤ) * ((0 : ℕ) : ℤ) + 1 ≤ 0 ∧ (0 : ℤ) ≤ 0) := by simp
      rw [dite_eq_right hA, dite_eq_right hB']; simp
    obtain ⟨t', ht', hrun⟩ := eval_expandZeroTest bo B hB (s0 := .shift0) (c := 0)
      rfl rfl rfl rfl rfl rfl rfl (hx12 1 (Or.inl rfl)) (hx12 2 (Or.inr rfl)) true hx0 hwrite
      (by constructor <;> nlinarith) (by constructor <;> nlinarith)
    exact ⟨t', by omega, hrun⟩
  | succ d ihd =>
    intro hd
    set j := k - (d + 1)
    have hj1 : j + 1 = k - d := by omega
    obtain ⟨tRec, htRec, hRec⟩ := ihd (by omega)
    rw [← hj1] at hRec
    set x := shiftBy (-(B : ℤ) * ((d + 1 : ℕ) : ℤ)) (expandShiftTape B xs k j)
    set p := 2 * (k : ℤ) - (B : ℤ) * ((d + 1 : ℕ) : ℤ)
    have hkd : k - j = d + 1 := by omega
    have hk1d : k + 1 - j = d + 2 := by omega
    have hdZ : ((d + 1 : ℕ) : ℤ) ≤ (k : ℤ) := by omega
    have hx12 (c : ℤ) (hc : c = 1 ∨ c = 2) : x c = 0 := by
      simp only [x, shiftBy_apply, expandShiftTape, tapeOfBounded_apply, hkd, hk1d]
      have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ c + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ∧
          c + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≤ -(B : ℤ) * ((d + 2 : ℕ) : ℤ) + 2) := by
        rintro ⟨_, h2⟩; push_cast at h2; rcases hc with rfl | rfl <;> nlinarith
      have hB' : -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 1 ≤ c + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ∧
          c + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≤ 0 := by
        push_cast; rcases hc with rfl | rfl <;> constructor <;> nlinarith
      have hm : (c + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) - 1) % (B : ℤ) = c - 1 := by
        rw [show c + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) - 1 =
            (c - 1) + (B : ℤ) * -((d + 1 : ℕ) : ℤ) by ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [dite_eq_right hA, dite_eq_left hB', hm]
      have hne1 : c + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≠ -1 := by
        push_cast; rcases hc with rfl | rfl <;> nlinarith only [hBZ]
      have hne0 : c + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≠ 0 := by
        push_cast; rcases hc with rfl | rfl <;> nlinarith only [hBZ]
      simp only [hne1, hne0, ↓reduceIte]; split_ifs <;> first | omega | rfl
    have h012 : x 0 = 0 ∧ x 5 = xs[j]'(by omega) ∧ x (7 - (B : ℤ)) = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [x, shiftBy_apply, expandShiftTape, tapeOfBounded_apply, hkd, hk1d]
        have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ 0 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ∧
            0 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≤ -(B : ℤ) * ((d + 2 : ℕ) : ℤ) + 2) := by
          rintro ⟨_, h2⟩; push_cast at h2; nlinarith only [hBZ, h2]
        have hB' : ¬ (-(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 1 ≤ 0 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ∧
            0 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≤ 0) := by rintro ⟨h1, _⟩; omega
        have hC : ¬ (3 ≤ 0 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ∧
            0 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by
          rintro ⟨h1, _⟩; push_cast at h1; nlinarith only [hBZ, h1]
        rw [dite_eq_right hA, dite_eq_right hB', dite_eq_right hC]
        simp only [show 0 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≠ -1 by push_cast; nlinarith only [hBZ],
          show 0 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≠ 0 by push_cast; nlinarith only [hBZ], ↓reduceIte]
      · simp only [x, shiftBy_apply, expandShiftTape, tapeOfBounded_apply, hkd, hk1d]
        have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ 5 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ∧
            5 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≤ -(B : ℤ) * ((d + 2 : ℕ) : ℤ) + 2) := by
          rintro ⟨_, h2⟩; push_cast at h2; nlinarith only [hBZ, h2]
        have hB' : -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 1 ≤ 5 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ∧
            5 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≤ 0 := by
          push_cast; constructor <;> nlinarith only [hBZ]
        have hm : (5 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) - 1) % (B : ℤ) = 4 := by
          rw [show 5 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) - 1 = 4 + (B : ℤ) * -((d + 1 : ℕ) : ℤ) by ring,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        have hd' : (5 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) - 1 + (B : ℤ) * (k : ℤ)) / (B : ℤ) =
            (j : ℤ) := by
          have hEq : 5 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) - 1 + (B : ℤ) * (k : ℤ) =
              4 + (B : ℤ) * (j : ℤ) := by
            rw [show (j : ℤ) = (k : ℤ) - ((d + 1 : ℕ) : ℤ) by omega]; ring
          rw [hEq, Int.add_mul_ediv_left _ _ (by omega),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
        rw [dite_eq_right hA, dite_eq_left hB', hm, hd', Int.toNat_natCast]
        have hne1 : 5 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≠ -1 := by push_cast; nlinarith only [hBZ]
        have hne0 : 5 + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≠ 0 := by push_cast; nlinarith only [hBZ]
        simp only [hne1, hne0, ↓reduceIte]; norm_num [show j < xs.length by omega]
      · simp only [x, shiftBy_apply, expandShiftTape, tapeOfBounded_apply, hkd, hk1d]
        have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤
              (7 - (B : ℤ)) + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ∧
            (7 - (B : ℤ)) + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≤ -(B : ℤ) * ((d + 2 : ℕ) : ℤ) + 2) := by
          rintro ⟨_, h2⟩; push_cast at h2; nlinarith only [hBZ, h2]
        have hB' : ¬ (-(B : ℤ) * ((d + 1 : ℕ) : ℤ) + 1 ≤
              (7 - (B : ℤ)) + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ∧
            (7 - (B : ℤ)) + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≤ 0) := by rintro ⟨h1, _⟩; omega
        have hC : ¬ (3 ≤ (7 - (B : ℤ)) + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ∧
            (7 - (B : ℤ)) + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by
          rintro ⟨h1, _⟩; push_cast at h1; nlinarith only [hBZ, h1]
        rw [dite_eq_right hA, dite_eq_right hB', dite_eq_right hC]
        simp only [
          show (7 - (B : ℤ)) + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≠ -1 by push_cast; nlinarith only [hBZ],
          show (7 - (B : ℤ)) + -(B : ℤ) * ((d + 1 : ℕ) : ℤ) ≠ 0 by push_cast; nlinarith only [hBZ],
          ↓reduceIte]
    obtain ⟨hx0, hx5, hx7⟩ := h012
    have hstepTape := expandShiftTape_step B hB xs hk hd
    dsimp only at hstepTape
    have hposNext : p + ((B - 0 : ℕ) : ℤ) = 2 * (k : ℤ) - (B : ℤ) * (d : ℤ) := by
      simp only [p, Nat.sub_zero]; push_cast; ring
    have hBm1 : ((B - 0 - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
    have hshRun := eval_expandShiftLeftB bo B hB (lo := -(B : ℤ) * ((xs.length : ℤ) + 1))
      (hi := 2 * (xs.length : ℤ) + 6) 0 (by omega)
      (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet x (5 - (B : ℤ)) 1)
        (6 - (B : ℤ)) 1) (7 - (B : ℤ)) (xs[j]'(by omega))) 3 0) 4 0) 5 0)
      p (by dsimp only [p]; push_cast at hdZ ⊢; nlinarith only [hBZ, hkZ, hdZ])
      (by
        have hBd : -(B : ℤ) * ((d + 1 : ℕ) : ℤ) + ((B : ℤ) - 1) ≤ 0 := by
          push_cast; nlinarith only [hBZ]
        dsimp only [p]; rw [hBm1]; linarith only [hBd, hkZ])
      (by rw [hstepTape, hposNext]; exact hRec)
    have hbody : (expandGapFlow bo B hB).Eval (-(B : ℤ) * ((xs.length : ℤ) + 1))
        (2 * (xs.length : ℤ) + 6) (some (.inl .shiftBody0)) x p
        (initSimTape B xs) (2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ)) ((tRec + B) + 6) := by
      have hbd (c : ℤ) (hc : 5 - (B : ℤ) ≤ c ∧ c ≤ 5) :
          -(B : ℤ) * ((xs.length : ℤ) + 1) ≤ p + c ∧ p + c ≤ 2 * (xs.length : ℤ) + 6 := by
        dsimp only [p]; push_cast at hdZ ⊢; constructor <;> nlinarith only [hBZ, hkZ, hdZ, hc]
      have hst (c : ℤ) (hc : 5 - (B : ℤ) ≤ c ∧ c ≤ 5) : ∀ y ∈ ({c} : Finset ℤ),
          -(B : ℤ) * ((xs.length : ℤ) + 1) ≤ p + y ∧ p + y ≤ 2 * (xs.length : ℤ) + 6 :=
        fun _ hy => by rw [Finset.mem_singleton] at hy; subst hy; exact hbd _ hc
      have hst5 := hst (5 - (B : ℤ)) (by omega)
      refine .step (by simpa [stateCoords_match, expandGapFlow] using hst5) ?_
      simp only [stepState_match, expandGapFlow, BSSCompOp.apply_const]
      refine .step (by simpa [stateCoords_match] using hst (6 - (B : ℤ)) (by omega)) ?_
      simp only [stepState_match, BSSCompOp.apply_const]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> exact hbd _ (by omega)) ?_
      simp only [stepState_match, BSSCompOp.apply_add]
      have hv7 : (tapeSet (tapeSet x (5 - (B : ℤ)) 1) (6 - (B : ℤ)) 1) 5 +
          (tapeSet (tapeSet x (5 - (B : ℤ)) 1) (6 - (B : ℤ)) 1) (7 - (B : ℤ)) =
          xs[j]'(by omega) := by
        simp only [tapeSet_apply, show (5 : ℤ) ≠ 6 - (B : ℤ) by omega,
          show (5 : ℤ) ≠ 5 - (B : ℤ) by omega, show 7 - (B : ℤ) ≠ 6 - (B : ℤ) by omega,
          show 7 - (B : ℤ) ≠ 5 - (B : ℤ) by omega, ↓reduceIte, hx5, hx7, add_zero]
      rw [hv7]
      refine .step (by simpa [stateCoords_match] using hst 3 (by omega)) ?_
      simp only [stepState_match, BSSCompOp.apply_const]
      refine .step (by simpa [stateCoords_match] using hst 4 (by omega)) ?_
      simp only [stepState_match, BSSCompOp.apply_const]
      refine .step (by simpa [stateCoords_match] using hst 5 (by omega)) ?_
      simp only [stepState_match, BSSCompOp.apply_const]
      change (expandGapFlow bo B hB).Eval _ _ _ _ _ _ _ _
      simpa only [Nat.sub_zero] using hshRun
    obtain ⟨t', ht', hrun⟩ := eval_expandZeroTest bo B hB (s0 := .shift0) (c := 0)
      rfl rfl rfl rfl rfl rfl rfl (hx12 1 (Or.inl rfl)) (hx12 2 (Or.inr rfl)) false hx0 hbody
      (by dsimp only [p]; push_cast; constructor <;> nlinarith)
      (by dsimp only [p]; push_cast; constructor <;> nlinarith)
    refine ⟨t', ?_, hrun⟩
    have : (d + 1) * (B + 12) = d * (B + 12) + (B + 12) := by ring
    omega

/-- Helper 4 (`walkLeft0` loop): walks left `r` blocks to `shift0`. -/
private theorem eval_expandWalkLeft {K : Type u} [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) (xs : List K) {k : ℕ} (hk : k < xs.length) {tS : ℕ}
    (hS : (expandGapFlow bo B hB).Eval (-(B : ℤ) * ((xs.length : ℤ) + 1)) (2 * (xs.length : ℤ) + 6)
      (some (.inl .shift0))
      (shiftBy (-(B : ℤ) * (k : ℤ)) (expandShiftTape B xs k 0))
      (2 * (k : ℤ) - (B : ℤ) * (k : ℤ))
      (initSimTape B xs) (2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ)) tS) :
    ∀ (r : ℕ), r ≤ k →
      ∃ tW ≤ r * (B + 6) + 6 + tS,
        (expandGapFlow bo B hB).Eval (-(B : ℤ) * ((xs.length : ℤ) + 1)) (2 * (xs.length : ℤ) + 6)
          (some (.inl .walkLeft0))
          (shiftBy (-(B : ℤ) * ((k - r : ℕ) : ℤ)) (expandShiftTape B xs k 0))
          (2 * (k : ℤ) - (B : ℤ) * ((k - r : ℕ) : ℤ))
          (initSimTape B xs) (2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ)) tW := by
  have hBZ : (20 : ℤ) ≤ (B : ℤ) := by omega
  have hkZ : (k : ℤ) < (xs.length : ℤ) := by omega
  have hwalkScr (m : ℕ) (hm : m ≤ k) (c : ℤ) (hc : c = 1 ∨ c = 2) :
      shiftBy (-(B : ℤ) * (m : ℤ)) (expandShiftTape B xs k 0) c = 0 := by
    simp only [shiftBy_apply, expandShiftTape, tapeOfBounded_apply, Nat.sub_zero]
    have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ c + -(B : ℤ) * (m : ℤ) ∧
        c + -(B : ℤ) * (m : ℤ) ≤ -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 2) := by omega
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hA0 : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ c ∧
          c ≤ -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 2) := by omega
      have hB' : ¬ (-(B : ℤ) * (k : ℤ) + 1 ≤ c ∧ c ≤ 0) := by omega
      have hC : ¬ (3 ≤ c ∧ c ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by omega
      simp only [hA0, hB', hC, show c ≠ -1 by omega, show c ≠ 0 by omega, ↓reduceDIte, ↓reduceIte]
    · have hmZ : (1 : ℤ) ≤ (m : ℤ) := by omega
      have hmkZ : (m : ℤ) ≤ (k : ℤ) := by omega
      have hB' : -(B : ℤ) * (k : ℤ) + 1 ≤ c + -(B : ℤ) * (m : ℤ) ∧
          c + -(B : ℤ) * (m : ℤ) ≤ 0 := by rcases hc with rfl | rfl <;> constructor <;> nlinarith
      have hmod : (c + -(B : ℤ) * (m : ℤ) - 1) % (B : ℤ) = c - 1 := by
        rw [show c + -(B : ℤ) * (m : ℤ) - 1 = (c - 1) + (B : ℤ) * -(m : ℤ) by ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [dite_eq_right hA, dite_eq_left hB', hmod]
      split_ifs <;> first | omega | (rcases hc with rfl | rfl <;> nlinarith) | rfl
  intro r
  induction r with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    set x := shiftBy (-(B : ℤ) * (k : ℤ)) (expandShiftTape B xs k 0)
    set p := 2 * (k : ℤ) - (B : ℤ) * (k : ℤ)
    have hxC : x (3 - (B : ℤ)) = 0 := by
      simp only [x, shiftBy_apply, expandShiftTape, tapeOfBounded_apply, Nat.sub_zero]
      have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ (3 - (B : ℤ)) + -(B : ℤ) * (k : ℤ) ∧
          (3 - (B : ℤ)) + -(B : ℤ) * (k : ℤ) ≤ -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 2) := by
        rintro ⟨_, h2⟩; push_cast at h2; nlinarith
      have hB' : ¬ (-(B : ℤ) * (k : ℤ) + 1 ≤ (3 - (B : ℤ)) + -(B : ℤ) * (k : ℤ) ∧
          (3 - (B : ℤ)) + -(B : ℤ) * (k : ℤ) ≤ 0) := by omega
      have hC : ¬ (3 ≤ (3 - (B : ℤ)) + -(B : ℤ) * (k : ℤ) ∧
          (3 - (B : ℤ)) + -(B : ℤ) * (k : ℤ) ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by
        rintro ⟨h1, _⟩; nlinarith
      simp only [hA, hB', hC, show (3 - (B : ℤ)) + -(B : ℤ) * (k : ℤ) ≠ -1 by nlinarith,
        show (3 - (B : ℤ)) + -(B : ℤ) * (k : ℤ) ≠ 0 by nlinarith, ↓reduceDIte, ↓reduceIte]
    obtain ⟨t', ht', hrun⟩ := eval_expandZeroTest bo B hB (s0 := .walkLeft0) (c := 3 - (B : ℤ))
      rfl rfl rfl rfl rfl rfl rfl (hwalkScr k (le_refl k) 1 (Or.inl rfl))
      (hwalkScr k (le_refl k) 2 (Or.inr rfl)) false hxC hS
      (by dsimp only [p]; constructor <;> nlinarith)
      (by dsimp only [p]; constructor <;> nlinarith)
    exact ⟨t', by omega, hrun⟩
  | succ r ihr =>
    intro hr
    obtain ⟨tRec, htRec, hRec⟩ := ihr (by omega)
    set x := shiftBy (-(B : ℤ) * ((k - (r + 1) : ℕ) : ℤ)) (expandShiftTape B xs k 0)
    set p := 2 * (k : ℤ) - (B : ℤ) * ((k - (r + 1) : ℕ) : ℤ)
    have hkrZ : ((k - (r + 1) : ℕ) : ℤ) + 1 ≤ (k : ℤ) := by omega
    have hxC : x (3 - (B : ℤ)) = 1 := by
      simp only [x, shiftBy_apply, expandShiftTape, tapeOfBounded_apply, Nat.sub_zero]
      have hA : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤
            (3 - (B : ℤ)) + -(B : ℤ) * ((k - (r + 1) : ℕ) : ℤ) ∧
          (3 - (B : ℤ)) + -(B : ℤ) * ((k - (r + 1) : ℕ) : ℤ) ≤
            -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 2) := by omega
      have hB' : -(B : ℤ) * (k : ℤ) + 1 ≤
            (3 - (B : ℤ)) + -(B : ℤ) * ((k - (r + 1) : ℕ) : ℤ) ∧
          (3 - (B : ℤ)) + -(B : ℤ) * ((k - (r + 1) : ℕ) : ℤ) ≤ 0 := by constructor <;> nlinarith
      have hm : ((3 - (B : ℤ)) + -(B : ℤ) * ((k - (r + 1) : ℕ) : ℤ) - 1) % (B : ℤ) = 2 := by
        rw [show (3 - (B : ℤ)) + -(B : ℤ) * ((k - (r + 1) : ℕ) : ℤ) - 1 =
            2 + (B : ℤ) * (-1 - ((k - (r + 1) : ℕ) : ℤ)) by ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [dite_eq_right hA, dite_eq_left hB']
      simp only [show (3 - (B : ℤ)) + -(B : ℤ) * ((k - (r + 1) : ℕ) : ℤ) ≠ -1 by nlinarith,
        show (3 - (B : ℤ)) + -(B : ℤ) * ((k - (r + 1) : ℕ) : ℤ) ≠ 0 by nlinarith, hm, ↓reduceIte]
      split_ifs <;> first | omega | rfl
    have hshStep : shiftBy (-((B - 0 : ℕ) : ℤ)) x =
        shiftBy (-(B : ℤ) * ((k - r : ℕ) : ℤ)) (expandShiftTape B xs k 0) := by
      simp only [x, Nat.sub_zero, shiftBy_shiftBy]
      congr 1; rw [show ((k - r : ℕ) : ℤ) = ((k - (r + 1) : ℕ) : ℤ) + 1 by omega]; ring
    have hposStep : p - ((B - 0 : ℕ) : ℤ) = 2 * (k : ℤ) - (B : ℤ) * ((k - r : ℕ) : ℤ) := by
      simp only [p, Nat.sub_zero]
      rw [show ((k - r : ℕ) : ℤ) = ((k - (r + 1) : ℕ) : ℤ) + 1 by omega]; ring
    have hBm1 : ((B - 0 - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
    have hshRun := eval_expandShiftRightB bo B hB (lo := -(B : ℤ) * ((xs.length : ℤ) + 1))
      (hi := 2 * (xs.length : ℤ) + 6) true 0 (by omega) x p
      (by dsimp only [p]; rw [hBm1]; nlinarith) (by dsimp only [p]; nlinarith)
      (by rw [hshStep, hposStep]; simpa using hRec)
    obtain ⟨t', ht', hrun⟩ := eval_expandZeroTest bo B hB (s0 := .walkLeft0) (c := 3 - (B : ℤ))
      rfl rfl rfl rfl rfl rfl rfl (hwalkScr (k - (r + 1)) (by omega) 1 (Or.inl rfl))
      (hwalkScr (k - (r + 1)) (by omega) 2 (Or.inr rfl)) true hxC hshRun
      (by dsimp only [p]; constructor <;> nlinarith)
      (by dsimp only [p]; constructor <;> nlinarith)
    refine ⟨t', ?_, hrun⟩
    have : (r + 1) * (B + 6) = r * (B + 6) + (B + 6) := by ring
    omega

/-- Phase 1b verification: `expandGapFlow bo B hB` converts `gapNormalForm xs` (at `pos = 0`) into
`initSimTape B xs` (at `pos = (2 - B) * |xs|`) in `O(B * (|xs| + 1)²)` steps within band
`[-B * (|xs| + 1), 2 * |xs| + 6]`. -/
theorem runsTo_expandGapFlow {K : Type u} [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) (xs : List K) :
    ∃ t ≤ (2 * B + 30) * (xs.length + 1) * (xs.length + 1),
      (expandGapFlow bo B hB).RunsTo (gapNormalForm xs) (initSimTape B xs)
        0 (2 * (xs.length : ℤ) - (B : ℤ) * (xs.length : ℤ))
        (-(B : ℤ) * ((xs.length : ℤ) + 1)) (2 * (xs.length : ℤ) + 6) t := by
  have hBZ : (20 : ℤ) ≤ (B : ℤ) := by omega
  set n := xs.length
  set lo : ℤ := -(B : ℤ) * ((n : ℤ) + 1)
  set hi : ℤ := 2 * (n : ℤ) + 6
  set posFin : ℤ := 2 * (n : ℤ) - (B : ℤ) * (n : ℤ)
  -- Outer loop by backward induction on `rem = n - k`
  have houter : ∀ (rem : ℕ), rem ≤ n →
      ∃ t ≤ rem * ((n + 1) * (2 * B + 18) + 20) + (n + 1) * (B + 6) + 6,
        (expandGapFlow bo B hB).Eval lo hi (some (.inl .outer0))
          (expandTape B xs (n - rem)) (2 * ((n - rem : ℕ) : ℤ)) (initSimTape B xs) posFin t := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      obtain ⟨tW, htW, hW⟩ := eval_expandFinalWalk bo B hB xs n (le_refl n)
      have hnn : xs.length - n = 0 := by omega
      simp only [hnn, Nat.cast_zero, mul_zero, shiftBy_zero, sub_zero] at hW
      have hx1 : expandTape B xs n 1 = 0 := by
        unfold expandTape; rw [tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
      have hx2 : expandTape B xs n 2 = 0 := by
        unfold expandTape; rw [tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
      have hxm1 : expandTape B xs n (-1) = 0 := by
        unfold expandTape; rw [tapeOfBounded_apply]
        have hm : ((-1 : ℤ) - 1) % (B : ℤ) = (B : ℤ) - 2 := by
          have : (-1 : ℤ) - 1 = ((B : ℤ) - 2) + (B : ℤ) * (-1) := by ring
          rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        simp only [hm]; split_ifs <;> first | omega | rfl
      have hbc00 : bo.branchCond (0 : K) 0 := ((bo.eq_iff_branchCond_and 0 0).mp rfl).1
      have hnoop1 : tapeSet (expandTape B xs n) (-1) (expandTape B xs n 1 +
          expandTape B xs n (-1)) = expandTape B xs n := by
        ext i; simp only [tapeSet_apply]; split_ifs with hi'
        · subst hi'; rw [hx1, hxm1, add_zero]
        · rfl
      have hnoop2 : tapeSet (expandTape B xs n) 1 0 = expandTape B xs n := by
        ext i; simp only [tapeSet_apply]; split_ifs with hi'
        · exact (hi' ▸ hx1).symm
        · rfl
      have hnoop3 : tapeSet (expandTape B xs n) 1 (expandTape B xs n 2 + expandTape B xs n 1) =
          expandTape B xs n := by
        ext i; simp only [tapeSet_apply]; split_ifs with hi'
        · subst hi'; rw [hx2, hx1, add_zero]
        · rfl
      have hnoop4 : tapeSet (expandTape B xs n) 2 0 = expandTape B xs n := by
        ext i; simp only [tapeSet_apply]; split_ifs with hi'
        · exact (hi' ▸ hx2).symm
        · rfl
      have hbd (c : ℤ) (hc : -1 ≤ c ∧ c ≤ 2) : lo ≤ 2 * (n : ℤ) + c ∧ 2 * (n : ℤ) + c ≤ hi := by
        dsimp only [lo, hi]; constructor <;> nlinarith
      refine ⟨tW + 6, by omega, ?_⟩
      refine .step (fun c hc => by
        simp only [stateCoords_match, expandGapFlow, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> exact hbd _ (by omega)) ?_
      simp only [stepState_match, expandGapFlow, BSSCompOp.apply_add, hnoop1]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; exact hbd _ (by omega)) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hnoop2]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact hbd _ (by omega)) ?_
      simp only [stepState_match, hx1, hx2, hbc00, ↓reduceIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> exact hbd _ (by omega)) ?_
      simp only [stepState_match, BSSCompOp.apply_add, hnoop3]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; exact hbd _ (by omega)) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hnoop4]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact hbd _ (by omega)) ?_
      simp only [stepState_match, hx1, hx2, hbc00, ↓reduceIte]
      exact hW
    | succ rem ih =>
      intro hrem
      set k := n - (rem + 1)
      have hk : k < n := by omega
      have hk1 : k + 1 = n - rem := by omega
      obtain ⟨tNext, htNext, hNext⟩ := ih (by omega)
      rw [← hk1] at hNext
      have hwrite := eval_expandWrite bo B hB xs hk hNext
      obtain ⟨tS, htS, hS⟩ := eval_expandShiftLoop bo B hB xs hk hwrite k (le_refl k)
      rw [Nat.sub_self] at hS
      obtain ⟨tW, htW, hW⟩ := eval_expandWalkLeft bo B hB xs hk hS k (le_refl k)
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, shiftBy_zero, sub_zero] at hW
      have hx1 : expandTape B xs k 1 = xs[k]'hk := by
        unfold expandTape; rw [tapeOfBounded_apply]
        have h2 : 1 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 2 * ((xs.length : ℤ) - (k : ℤ)) := by omega
        simp [h2, show k < xs.length from hk]
      have hx2 : expandTape B xs k 2 = 1 := by
        unfold expandTape; rw [tapeOfBounded_apply]
        have h2 : 1 ≤ (2 : ℤ) ∧ (2 : ℤ) ≤ 2 * ((xs.length : ℤ) - (k : ℤ)) := by omega
        simp [h2]
      have hxm1 : expandTape B xs k (-1) = 0 := by
        unfold expandTape; rw [tapeOfBounded_apply]
        have hm : ((-1 : ℤ) - 1) % (B : ℤ) = (B : ℤ) - 2 := by
          rw [show (-1 : ℤ) - 1 = ((B : ℤ) - 2) + (B : ℤ) * (-1) by ring,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        simp only [hm]; split_ifs <;> first | omega | rfl
      set yMark := tapeSet (tapeSet (tapeSet (expandTape B xs k) (-1) (xs[k]'hk)) 1 0) 2 0
      have hmarkEq : tapeSet yMark 0 1 = expandShiftTape B xs k 0 := by
        ext i
        simp only [yMark, tapeSet_apply]
        have hA (u : ℤ) : ¬ (-(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 3 ≤ u ∧
            u ≤ -(B : ℤ) * ((k + 1 : ℕ) : ℤ) + 2) := by omega
        by_cases h0 : i = 0
        · subst h0; simp only [↓reduceIte]; unfold expandShiftTape; rw [tapeOfBounded_apply]
          simp only [Nat.sub_zero, hA 0, ↓reduceDIte]
          by_cases hk0 : k = 0
          · rw [hk0]; simp
          · have hB1 : -(B : ℤ) * (k : ℤ) + 1 ≤ 0 ∧ (0 : ℤ) ≤ 0 := by
              have : (1 : ℤ) ≤ (k : ℤ) := by omega
              constructor <;> nlinarith
            rw [dite_eq_left hB1]; simp
        · by_cases h12 : i = 1 ∨ i = 2
          · have hlhs : (if i = 0 then (1 : K) else if i = 2 then 0 else if i = 1 then 0 else
                if i = -1 then xs[k]'hk else expandTape B xs k i) = 0 := by
              rcases h12 with rfl | rfl <;> simp
            rw [hlhs]; unfold expandShiftTape; rw [tapeOfBounded_apply]
            have hB' : ¬ (-(B : ℤ) * (k : ℤ) + 1 ≤ i ∧ i ≤ 0) := by omega
            have hC : ¬ (3 ≤ i ∧ i ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by omega
            simp only [Nat.sub_zero, hA i, ↓reduceDIte]
            rw [dite_eq_right hB', dite_eq_right hC]
            simp only [show i ≠ -1 by omega, h0, ↓reduceIte]
          · have h2 : i ≠ 2 := fun h => h12 (Or.inr h)
            have h1 : i ≠ 1 := fun h => h12 (Or.inl h)
            by_cases hm1 : i = -1
            · subst hm1; simp only [h0, h2, h1, ↓reduceIte]; unfold expandShiftTape
              rw [tapeOfBounded_apply]; simp only [Nat.sub_zero, hA (-1), ↓reduceDIte]
              by_cases hB1 : -(B : ℤ) * (k : ℤ) + 1 ≤ -1 ∧ (-1 : ℤ) ≤ 0
              · rw [dite_eq_left hB1]; simp [show k < xs.length from hk]
              · rw [dite_eq_right hB1]; simp [show k < xs.length from hk]
            · simp only [h0, h2, h1, hm1, ↓reduceIte]
              unfold expandTape expandShiftTape; rw [tapeOfBounded_apply, tapeOfBounded_apply]
              simp only [Nat.sub_zero, hA i, hm1, h0, ↓reduceDIte, ↓reduceIte]
              by_cases hB' : -(B : ℤ) * (k : ℤ) + 1 ≤ i ∧ i ≤ 0
              · rw [dite_eq_left hB', dite_eq_left hB']
              · rw [dite_eq_right hB', dite_eq_right hB']
                have hiff : (1 ≤ i ∧ i ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) ↔
                    (3 ≤ i ∧ i ≤ 2 * ((xs.length : ℤ) - (k : ℤ))) := by omega
                by_cases hC : 3 ≤ i ∧ i ≤ 2 * ((xs.length : ℤ) - (k : ℤ))
                · rw [dite_eq_left (hiff.mpr hC), dite_eq_left hC]
                · rw [dite_eq_right (mt hiff.mp hC), dite_eq_right hC]
      have hmark : (expandGapFlow bo B hB).Eval lo hi (some (.inl .mark0)) yMark (2 * (k : ℤ))
          (initSimTape B xs) posFin (tW + 1) := by
        refine .step (fun c hc => by
          simp only [stateCoords_match, expandGapFlow, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; dsimp only [lo,
              hi]; constructor <;> nlinarith) ?_
        simp only [stepState_match, expandGapFlow, BSSCompOp.apply_const, hmarkEq]
        exact hW
      have hbd (c : ℤ) (hc : -1 ≤ c ∧ c ≤ 2) : lo ≤ 2 * (k : ℤ) + c ∧ 2 * (k : ℤ) + c ≤ hi := by
        dsimp only [lo, hi]; constructor <;> nlinarith
      have houterStep : ∃ tO ≤ tW + 8,
          (expandGapFlow bo B hB).Eval lo hi (some (.inl .outer0)) (expandTape B xs k)
            (2 * (k : ℤ)) (initSimTape B xs) posFin tO := by
        classical
        set y1 := tapeSet (tapeSet (expandTape B xs k) (-1) (xs[k]'hk)) 1 0
        have hy1_1 : y1 1 = 0 := by simp [y1]
        have hy1_2 : y1 2 = 1 := by simp [y1, tapeSet_apply, hx2]
        have hxadd : expandTape B xs k 1 + expandTape B xs k (-1) = xs[k]'hk := by
          rw [hx1, hxm1, add_zero]
        have hstep3 (sNext : ExpandCtrl) (tR : ℕ) (htR : tR ≤ tW + 5)
            (hbr : (if bo.branchCond (0 : K) 1 then ExpandCtrl.outer3 else .outerClear2) = sNext)
            (hR : (expandGapFlow bo B hB).Eval lo hi (some (.inl sNext))
              y1 (2 * (k : ℤ)) (initSimTape B xs) posFin tR) :
            ∃ tO ≤ tW + 8, (expandGapFlow bo B hB).Eval lo hi (some (.inl .outer0))
              (expandTape B xs k) (2 * (k : ℤ)) (initSimTape B xs) posFin tO := by
          have hst (c : ℤ) (hc : -1 ≤ c ∧ c ≤ 2) : ∀ z ∈ ({c} : Finset ℤ),
              lo ≤ 2 * (k : ℤ) + z ∧ 2 * (k : ℤ) + z ≤ hi := fun _ hz => by
            rw [Finset.mem_singleton] at hz; subst hz; exact hbd _ hc
          refine ⟨tR + 3, by omega, .step (fun c hc => by
            simp only [stateCoords_match, expandGapFlow, BSSCompOp.coords_add, Finset.mem_insert,
              Finset.mem_singleton] at hc
            rcases hc with rfl | rfl | rfl <;> exact hbd _ (by omega)) ?_⟩
          simp only [stepState_match, expandGapFlow, BSSCompOp.apply_add, hxadd]
          refine .step (by simpa [stateCoords_match] using hst 1 (by omega)) ?_
          simp only [stepState_match, BSSCompOp.apply_const]
          refine .step (fun c hc => by
            simp only [stateCoords_match, Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl <;> exact hbd _ (by omega)) ?_
          have hy1 : tapeSet (tapeSet (expandTape B xs k) (-1) (xs[k]'hk)) 1 0 = y1 := rfl
          change (expandGapFlow bo B hB).Eval lo hi _ _ _ _ _ _
          simp only [stepState_match, hy1, hy1_1, hy1_2]
          by_cases hbc' : bo.branchCond (0 : K) 1
          · simp only [hbc', ↓reduceIte] at hbr ⊢; subst hbr; exact hR
          · simp only [hbc', ↓reduceIte] at hbr ⊢; subst hbr; exact hR
        by_cases hbc : bo.branchCond (0 : K) 1
        · have hnot10 : ¬ bo.branchCond (1 : K) 0 := fun h10 =>
            one_ne_zero ((bo.eq_iff_branchCond_and 1 0).mpr ⟨h10, hbc⟩)
          have htoMark : tapeSet (tapeSet (tapeSet y1 1 (y1 2 + y1 1)) 2 0) 1 0 = yMark := by
            ext i; simp only [yMark, y1, tapeSet_apply]; split_ifs <;> rfl
          apply hstep3 .outer3 (tW + 5) (by omega) (by simp [hbc])
          refine .step (fun c hc => by
            simp only [stateCoords_match, expandGapFlow, BSSCompOp.coords_add, Finset.mem_insert,
              Finset.mem_singleton] at hc
            rcases hc with rfl | rfl | rfl <;> exact hbd _ (by omega)) ?_
          simp only [stepState_match, expandGapFlow, BSSCompOp.apply_add]
          refine .step (fun c hc => by
            simp only [stateCoords_match, BSSCompOp.coords_const, Finset.mem_singleton] at hc
            subst hc; exact hbd _ (by omega)) ?_
          simp only [stepState_match, BSSCompOp.apply_const]
          refine .step (fun c hc => by
            simp only [stateCoords_match, Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl <;> exact hbd _ (by omega)) ?_
          have hc2 : ¬ bo.branchCond (tapeSet (tapeSet y1 1 (y1 2 + y1 1)) 2 0 1)
              (tapeSet (tapeSet y1 1 (y1 2 + y1 1)) 2 0 2) := by
            simp [tapeSet_apply, hy1_1, hy1_2, hnot10]
          simp only [stepState_match, hc2, ↓reduceIte]
          refine .step (fun c hc => by
            simp only [stateCoords_match, BSSCompOp.coords_const, Finset.mem_singleton] at hc
            subst hc; exact hbd _ (by omega)) ?_
          simp only [stepState_match, BSSCompOp.apply_const, htoMark]; exact hmark
        · apply hstep3 .outerClear2 (tW + 2) (by omega) (by simp [hbc])
          refine .step (fun c hc => by
            simp only [stateCoords_match, expandGapFlow, BSSCompOp.coords_const,
              Finset.mem_singleton] at hc; subst hc; exact hbd _ (by omega)) ?_
          simp only [stepState_match, expandGapFlow, BSSCompOp.apply_const]; exact hmark
      obtain ⟨tO, htO, hO⟩ := houterStep
      refine ⟨tO, ?_, hO⟩
      have hkl : k ≤ n := by omega
      have hmul1 : (rem + 1) * ((n + 1) * (2 * B + 18) + 20) =
          rem * ((n + 1) * (2 * B + 18) + 20) + ((n + 1) * (2 * B + 18) + 20) := by ring
      nlinarith
  obtain ⟨t, ht, hrun⟩ := houter n (le_refl n)
  rw [Nat.sub_self, expandTape_zero] at hrun
  refine ⟨t, ?_, ?_⟩
  · nlinarith
  · simpa [BSSFlow.runsTo_iff, expandGapFlow] using hrun

end ExpandFlow

end Papers.arxiv_2502_12939

end
