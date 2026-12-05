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

public import Papers.arxiv_2502_12939.KTuringSimExpand
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-to-Gap Output Compaction (Phase 3a of Lemma `lemma:turing`)

This module implements Phase 3a of the `K`-TM-to-`BSS_K` simulation (`main.tex:1580-1742`): given
any block width `B ≥ 20`, `compactBodyFlow bo B hB` converts `initSimTape B ys` (at `pos = 0`) into
`gapNormalForm ys` (at `pos = compactEndPos B ys.length`) in `O(B * (|ys| + 1)²)` steps, accessing
only coordinates strictly inside `[0, B * (|ys| + 1)]`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section CompactFlow

open BSSFlow

/-- Final head position of `compactBodyFlow bo B hB` on `initSimTape B ys` (`m = |ys|`). -/
@[expose] def compactEndPos (B m : ℕ) : ℤ :=
  if m = 0 then 8 else (B : ℤ) * (m : ℤ) - 2 * (m : ℤ)

@[simp] theorem compactEndPos_zero (B : ℕ) : compactEndPos B 0 = 8 := rfl
theorem compactEndPos_of_ne_zero (B : ℕ) {m : ℕ} (hm : m ≠ 0) :
    compactEndPos B m = (B : ℤ) * (m : ℤ) - 2 * (m : ℤ) := by simp [compactEndPos, hm]
theorem compactEndPos_eq (B m : ℕ) :
    compactEndPos B m = if m = 0 then 8 else (B : ℤ) * (m : ℤ) - 2 * (m : ℤ) := rfl

/-- Control states for `compactBodyFlow`. -/
inductive CompactCtrl : Type
  | init0 | init1 | init2 | init3 | init4 | initGo1 | initGo2
  | first0 | first1 | first2 | first3 | first4
  | main0 | main1 | main2 | main3 | main4 | mainGo1 | mainGo2
  | copy0 | copy1 | copy2 | copy3 | copy4
  | shift0 | shift1 | shift2 | shift3 | shift4 | shiftGo1 | shiftGo2
  | shiftB0 | shiftB1 | shiftB2 | shiftB3 | shiftB4 | shiftB5
  | walkR0 | walkR1 | walkR2 | walkRClear2 | walkR3 | walkR4 | walkR5 | walkRClear1
  | walkRAdv0 | walkRAdv1 | walkRAdv2
  | endPre0 | endPre1
  | fin0 | fin1 | fin2 | fin3 | fin4 | finGo1 | finGo2
  | finB0 | finB1 | finB2 | finB3 | finB4 | finB5
  | finEnd0 | finEnd1
  deriving DecidableEq

/-- Exact `Fin 65` encoding of `CompactCtrl`. -/
def compactCtrlToFin65 : CompactCtrl → Fin 65
  | .init0 => 0 | .init1 => 1 | .init2 => 2 | .init3 => 3
  | .init4 => 4 | .initGo1 => 5 | .initGo2 => 6
  | .first0 => 7 | .first1 => 8 | .first2 => 9 | .first3 => 10 | .first4 => 11
  | .main0 => 12 | .main1 => 13 | .main2 => 14 | .main3 => 15
  | .main4 => 16 | .mainGo1 => 17 | .mainGo2 => 18
  | .copy0 => 19 | .copy1 => 20 | .copy2 => 21 | .copy3 => 22 | .copy4 => 23
  | .shift0 => 24 | .shift1 => 25 | .shift2 => 26 | .shift3 => 27
  | .shift4 => 28 | .shiftGo1 => 29 | .shiftGo2 => 30
  | .shiftB0 => 31 | .shiftB1 => 32 | .shiftB2 => 33 | .shiftB3 => 34
  | .shiftB4 => 35 | .shiftB5 => 36
  | .walkR0 => 37 | .walkR1 => 38 | .walkR2 => 39 | .walkRClear2 => 40
  | .walkR3 => 41 | .walkR4 => 42 | .walkR5 => 43 | .walkRClear1 => 44
  | .walkRAdv0 => 45 | .walkRAdv1 => 46 | .walkRAdv2 => 47
  | .endPre0 => 48 | .endPre1 => 49
  | .fin0 => 50 | .fin1 => 51 | .fin2 => 52 | .fin3 => 53
  | .fin4 => 54 | .finGo1 => 55 | .finGo2 => 56
  | .finB0 => 57 | .finB1 => 58 | .finB2 => 59 | .finB3 => 60
  | .finB4 => 61 | .finB5 => 62
  | .finEnd0 => 63 | .finEnd1 => 64

/-- Inverse of `compactCtrlToFin65`. -/
def fin65ToCompactCtrl (i : Fin 65) : CompactCtrl :=
  match i.val with
  | 0 => .init0 | 1 => .init1 | 2 => .init2 | 3 => .init3
  | 4 => .init4 | 5 => .initGo1 | 6 => .initGo2
  | 7 => .first0 | 8 => .first1 | 9 => .first2 | 10 => .first3 | 11 => .first4
  | 12 => .main0 | 13 => .main1 | 14 => .main2 | 15 => .main3
  | 16 => .main4 | 17 => .mainGo1 | 18 => .mainGo2
  | 19 => .copy0 | 20 => .copy1 | 21 => .copy2 | 22 => .copy3 | 23 => .copy4
  | 24 => .shift0 | 25 => .shift1 | 26 => .shift2 | 27 => .shift3
  | 28 => .shift4 | 29 => .shiftGo1 | 30 => .shiftGo2
  | 31 => .shiftB0 | 32 => .shiftB1 | 33 => .shiftB2 | 34 => .shiftB3
  | 35 => .shiftB4 | 36 => .shiftB5
  | 37 => .walkR0 | 38 => .walkR1 | 39 => .walkR2 | 40 => .walkRClear2
  | 41 => .walkR3 | 42 => .walkR4 | 43 => .walkR5 | 44 => .walkRClear1
  | 45 => .walkRAdv0 | 46 => .walkRAdv1 | 47 => .walkRAdv2
  | 48 => .endPre0 | 49 => .endPre1
  | 50 => .fin0 | 51 => .fin1 | 52 => .fin2 | 53 => .fin3
  | 54 => .fin4 | 55 => .finGo1 | 56 => .finGo2
  | 57 => .finB0 | 58 => .finB1 | 59 => .finB2 | 60 => .finB3
  | 61 => .finB4 | 62 => .finB5
  | 63 => .finEnd0 | _ => .finEnd1

instance instFintypeCompactCtrl : Fintype CompactCtrl :=
  Fintype.ofEquiv (Fin 65)
    ⟨fin65ToCompactCtrl, compactCtrlToFin65,
     fun i => by fin_cases i <;> rfl,
     fun s => by cases s <;> rfl⟩

/-- Combined state space of `compactBodyFlow B`: control states plus `Fin 8` (empty-output shift),
`Fin B` (first-block left shift), and `Fin B` (inner-loop left shift). -/
abbrev CompactState (B : ℕ) : Type := CompactCtrl ⊕ (Fin 8 ⊕ (Fin B ⊕ Fin B))

/-- Constructive `BSSFlow` compacting `initSimTape B ys` into `gapNormalForm ys` inside
`[0, B * (|ys| + 1)]`. -/
def compactBodyFlow {K : Type u} [Semiring K] (bo : BranchOrder K) (B : ℕ) (hB : 20 ≤ B) :
    BSSFlow K bo (CompactState B) where
  entry := some (.inl .init0)
  inst s :=
    match s with
    | .inl .init0 => .compute (.add 1 3 1) (some (.inl .init1))
    | .inl .init1 => .branch (some (.inl .init2)) (some (.inl .initGo1))
    | .inl .init2 => .compute (.const 1 0) (some (.inl .init3))
    | .inl .init3 => .compute (.add 2 3 2) (some (.inl .init4))
    | .inl .init4 => .branch (some (.inr (.inl ⟨0, by decide⟩))) (some (.inl .initGo2))
    | .inl .initGo1 => .compute (.const 1 0) (some (.inl .first0))
    | .inl .initGo2 => .compute (.const 2 0) (some (.inl .first0))
    | .inl .first0 => .compute (.add ((B : ℤ) - 3) 5 ((B : ℤ) - 3)) (some (.inl .first1))
    | .inl .first1 => .compute (.const ((B : ℤ) - 2) 1) (some (.inl .first2))
    | .inl .first2 => .compute (.const 3 0) (some (.inl .first3))
    | .inl .first3 => .compute (.const 4 0) (some (.inl .first4))
    | .inl .first4 => .compute (.const 5 0) (some (.inr (.inr (.inl ⟨0, by omega⟩))))
    | .inl .main0 => .compute (.add 1 3 1) (some (.inl .main1))
    | .inl .main1 => .branch (some (.inl .main2)) (some (.inl .mainGo1))
    | .inl .main2 => .compute (.const 1 0) (some (.inl .main3))
    | .inl .main3 => .compute (.add 2 3 2) (some (.inl .main4))
    | .inl .main4 => .branch (some (.inl .endPre0)) (some (.inl .mainGo2))
    | .inl .mainGo1 => .compute (.const 1 0) (some (.inl .copy0))
    | .inl .mainGo2 => .compute (.const 2 0) (some (.inl .copy0))
    | .inl .copy0 => .compute (.add (-1) 5 (-1)) (some (.inl .copy1))
    | .inl .copy1 => .compute (.const 0 1) (some (.inl .copy2))
    | .inl .copy2 => .compute (.const 3 0) (some (.inl .copy3))
    | .inl .copy3 => .compute (.const 4 0) (some (.inl .copy4))
    | .inl .copy4 => .compute (.const 5 0) (some (.inl .shift0))
    | .inl .shift0 => .compute (.add 1 0 1) (some (.inl .shift1))
    | .inl .shift1 => .branch (some (.inl .shift2)) (some (.inl .shiftGo1))
    | .inl .shift2 => .compute (.const 1 0) (some (.inl .shift3))
    | .inl .shift3 => .compute (.add 2 0 2) (some (.inl .shift4))
    | .inl .shift4 => .branch (some (.inr (.inr (.inr ⟨0, by omega⟩)))) (some (.inl .shiftGo2))
    | .inl .shiftGo1 => .compute (.const 1 0) (some (.inl .shiftB0))
    | .inl .shiftGo2 => .compute (.const 2 0) (some (.inl .shiftB0))
    | .inl .shiftB0 => .compute (.add ((B : ℤ) - 1) (-1) ((B : ℤ) - 1)) (some (.inl .shiftB1))
    | .inl .shiftB1 => .compute (.const (B : ℤ) 1) (some (.inl .shiftB2))
    | .inl .shiftB2 => .compute (.const (-1) 0) (some (.inl .shiftB3))
    | .inl .shiftB3 => .compute (.const 0 0) (some (.inl .shiftB4))
    | .inl .shiftB4 => .shift .right (some (.inl .shiftB5))
    | .inl .shiftB5 => .shift .right (some (.inl .shift0))
    | .inl .walkR0 => .compute (.add (-1) 1 (-1)) (some (.inl .walkR1))
    | .inl .walkR1 => .compute (.const 1 0) (some (.inl .walkR2))
    | .inl .walkR2 => .branch (some (.inl .walkR3)) (some (.inl .walkRClear2))
    | .inl .walkRClear2 => .compute (.const 2 0) (some (.inl .walkRAdv0))
    | .inl .walkR3 => .compute (.add 1 2 1) (some (.inl .walkR4))
    | .inl .walkR4 => .compute (.const 2 0) (some (.inl .walkR5))
    | .inl .walkR5 => .branch (some (.inl .main0)) (some (.inl .walkRClear1))
    | .inl .walkRClear1 => .compute (.const 1 0) (some (.inl .walkRAdv0))
    | .inl .walkRAdv0 => .compute (.const 0 1) (some (.inl .walkRAdv1))
    | .inl .walkRAdv1 => .shift .left (some (.inl .walkRAdv2))
    | .inl .walkRAdv2 => .shift .left (some (.inl .walkR0))
    | .inl .endPre0 => .shift .right (some (.inl .endPre1))
    | .inl .endPre1 => .shift .right (some (.inl .fin0))
    | .inl .fin0 => .compute (.add 1 0 1) (some (.inl .fin1))
    | .inl .fin1 => .branch (some (.inl .fin2)) (some (.inl .finGo1))
    | .inl .fin2 => .compute (.const 1 0) (some (.inl .fin3))
    | .inl .fin3 => .compute (.add 2 0 2) (some (.inl .fin4))
    | .inl .fin4 => .branch (some (.inl .finEnd0)) (some (.inl .finGo2))
    | .inl .finGo1 => .compute (.const 1 0) (some (.inl .finB0))
    | .inl .finGo2 => .compute (.const 2 0) (some (.inl .finB0))
    | .inl .finB0 => .compute (.add 1 (-1) 1) (some (.inl .finB1))
    | .inl .finB1 => .compute (.const 2 1) (some (.inl .finB2))
    | .inl .finB2 => .compute (.const (-1) 0) (some (.inl .finB3))
    | .inl .finB3 => .compute (.const 0 0) (some (.inl .finB4))
    | .inl .finB4 => .shift .right (some (.inl .finB5))
    | .inl .finB5 => .shift .right (some (.inl .fin0))
    | .inl .finEnd0 => .shift .left (some (.inl .finEnd1))
    | .inl .finEnd1 => .shift .left none
    | .inr (.inl i) =>
      .shift .left (if h : i.val + 1 < 8 then some (.inr (.inl ⟨i.val + 1, h⟩)) else none)
    | .inr (.inr (.inl i)) =>
      .shift .left (if h : i.val + 1 < B then some (.inr (.inr (.inl ⟨i.val + 1, h⟩)))
        else some (.inl .main0))
    | .inr (.inr (.inr i)) =>
      .shift .left (if h : i.val + 1 < B then some (.inr (.inr (.inr ⟨i.val + 1, h⟩)))
        else some (.inl .walkR0))

/-! ### Invariant Tapes -/

/-- Outer-loop invariant tape after `k` elements (`1 ≤ k ≤ |ys|`), relative to `pos = B * k`:
the `k` compacted pairs sit at `[-2*k - 1 .. -2]`, `(-1, 0) = (0, 0)`, and
`[1 .. B*(|ys| - k)]` holds `initSimTape B (ys.drop k)`. -/
private noncomputable def compactTape {K : Type u} [Semiring K] (B : ℕ) (ys : List K) (k : ℕ) :
    Tape K :=
  tapeOfBounded (-2 * (k : ℤ) - 2) ((B : ℤ) * (ys.length : ℤ) + 5)
    (fun i =>
      if -2 * (k : ℤ) - 1 ≤ i ∧ i ≤ -2 then
        if i % 2 = 1 then
          let idx : ℕ := ((i + 2 * (k : ℤ) + 1) / 2).toNat
          if hlt : idx < ys.length then ys[idx]'hlt else 0
        else 1
      else initSimTape B (ys.drop k) i)
    (fun i hi => by
      have hB0 : 0 ≤ (B : ℤ) * (ys.length : ℤ) := by positivity
      have hn : ¬ (-2 * (k : ℤ) - 1 ≤ i ∧ i ≤ -2) := by rcases hi with h | h <;> omega
      simp only [eq_false hn, ↓reduceIte]
      rw [initSimTape_apply]
      have hdrop : (ys.drop k).length ≤ ys.length := by simp
      have hnot : ¬ (1 ≤ i ∧ i ≤ (B : ℤ) * ((ys.drop k).length : ℤ)) := by
        rintro ⟨h1, h2⟩
        have : (B : ℤ) * ((ys.drop k).length : ℤ) ≤ (B : ℤ) * (ys.length : ℤ) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        rcases hi with h | h <;> omega
      simp only [eq_false hnot, ↓reduceIte])

/-- Shift-loop invariant tape during iteration `k` (`1 ≤ k < |ys|`), after moving `j` pairs
(`0 ≤ j ≤ k + 1`) right by `B`, relative to `pos = B * k`. -/
private noncomputable def compactShiftTape {K : Type u} [Semiring K] (B : ℕ) (ys : List K)
    (k j : ℕ) : Tape K :=
  tapeOfBounded (min (-2 * ((k + 1 : ℕ) : ℤ) - 2) ((B : ℤ) - 2 * (j : ℤ)))
    ((B : ℤ) * (ys.length : ℤ) + (B : ℤ) + 5)
    (fun i =>
      if -2 * (k : ℤ) - 1 ≤ i ∧ i ≤ -2 * (j : ℤ) then
        if i % 2 = 1 then
          let idx : ℕ := ((i + 2 * (k : ℤ) + 1) / 2).toNat
          if hlt : idx < ys.length then ys[idx]'hlt else 0
        else 1
      else if (B : ℤ) - 2 * (j : ℤ) + 1 ≤ i ∧ i ≤ (B : ℤ) then
        if (i - (B : ℤ)) % 2 = 1 then
          let idx : ℕ := ((i - (B : ℤ) + 2 * (k : ℤ) + 1) / 2).toNat
          if hlt : idx < ys.length then ys[idx]'hlt else 0
        else 1
      else if (B : ℤ) + 1 ≤ i then
        initSimTape B (ys.drop (k + 1)) (i - (B : ℤ))
      else 0)
    (fun i hi => by
      have hB0 : 0 ≤ (B : ℤ) * (ys.length : ℤ) := by positivity
      have hn1 : ¬ (-2 * (k : ℤ) - 1 ≤ i ∧ i ≤ -2 * (j : ℤ)) := by rcases hi with h | h <;> omega
      have hn2 : ¬ ((B : ℤ) - 2 * (j : ℤ) + 1 ≤ i ∧ i ≤ (B : ℤ)) := by
        rcases hi with h | h <;> omega
      simp only [eq_false hn1, eq_false hn2, ↓reduceIte]
      split_ifs with h3
      · rw [initSimTape_apply]
        have hdrop : (ys.drop (k + 1)).length ≤ ys.length := by simp
        have hnot : ¬ (1 ≤ i - (B : ℤ) ∧
            i - (B : ℤ) ≤ (B : ℤ) * ((ys.drop (k + 1)).length : ℤ)) := by
          rintro ⟨h1, h2⟩
          have : (B : ℤ) * ((ys.drop (k + 1)).length : ℤ) ≤ (B : ℤ) * (ys.length : ℤ) :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          rcases hi with h | h <;> omega
        simp only [eq_false hnot, ↓reduceIte]
      · rfl)

/-- Walk-right invariant tape during iteration `k` (`1 ≤ k < |ys|`), after walking across `r` pairs
(`0 ≤ r ≤ k + 1`), relative to `pos = B * (k + 1)`. -/
private noncomputable def compactWalkTape {K : Type u} [Semiring K] (B : ℕ) (ys : List K)
    (k r : ℕ) : Tape K :=
  tapeOfBounded (-2 * ((k + 1 : ℕ) : ℤ) - 2) ((B : ℤ) * (ys.length : ℤ) + 5)
    (fun i =>
      if -2 * ((k + 1 : ℕ) : ℤ) - 1 ≤ i ∧ i ≤ -2 * ((k + 1 - r : ℕ) : ℤ) - 2 then
        if i % 2 = 1 then
          let idx : ℕ := ((i + 2 * ((k + 1 : ℕ) : ℤ) + 1) / 2).toNat
          if hlt : idx < ys.length then ys[idx]'hlt else 0
        else 1
      else if -2 * ((k + 1 - r : ℕ) : ℤ) + 1 ≤ i ∧ i ≤ 0 then
        if i % 2 = 1 then
          let idx : ℕ := ((i + 2 * ((k + 1 : ℕ) : ℤ) - 1) / 2).toNat
          if hlt : idx < ys.length then ys[idx]'hlt else 0
        else 1
      else initSimTape B (ys.drop (k + 1)) i)
    (fun i hi => by
      have hB0 : 0 ≤ (B : ℤ) * (ys.length : ℤ) := by positivity
      have hn1 : ¬ (-2 * ((k + 1 : ℕ) : ℤ) - 1 ≤ i ∧ i ≤ -2 * ((k + 1 - r : ℕ) : ℤ) - 2) := by
        rcases hi with h | h <;> omega
      have hn2 : ¬ (-2 * ((k + 1 - r : ℕ) : ℤ) + 1 ≤ i ∧ i ≤ 0) := by
        rcases hi with h | h <;> omega
      simp only [eq_false hn1, eq_false hn2, ↓reduceIte]
      rw [initSimTape_apply]
      have hdrop : (ys.drop (k + 1)).length ≤ ys.length := by simp
      have hnot : ¬ (1 ≤ i ∧ i ≤ (B : ℤ) * ((ys.drop (k + 1)).length : ℤ)) := by
        rintro ⟨h1, h2⟩
        have : (B : ℤ) * ((ys.drop (k + 1)).length : ℤ) ≤ (B : ℤ) * (ys.length : ℤ) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        rcases hi with h | h <;> omega
      simp only [eq_false hnot, ↓reduceIte])

/-- Final walk-left invariant tape after walking past `j` pairs (`0 ≤ j ≤ |ys|`), relative to
`pos = B * |ys| - 2`. -/
private noncomputable def finalWalkTape {K : Type u} [Semiring K] (ys : List K) (j : ℕ) :
    Tape K :=
  tapeOfBounded (min (-2 * (ys.length : ℤ) - 2) (-2 * (j : ℤ) + 2)) 4
    (fun i =>
      if -2 * (ys.length : ℤ) + 1 ≤ i ∧ i ≤ -2 * (j : ℤ) then
        if i % 2 = 1 then
          let idx : ℕ := ((i + 2 * (ys.length : ℤ) - 1) / 2).toNat
          if hlt : idx < ys.length then ys[idx]'hlt else 0
        else 1
      else if -2 * (j : ℤ) + 3 ≤ i ∧ i ≤ 2 then
        if i % 2 = 1 then
          let idx : ℕ := ((i + 2 * (ys.length : ℤ) - 3) / 2).toNat
          if hlt : idx < ys.length then ys[idx]'hlt else 0
        else 1
      else 0)
    (fun i hi => by
      have hn1 : ¬ (-2 * (ys.length : ℤ) + 1 ≤ i ∧ i ≤ -2 * (j : ℤ)) := by
        rcases hi with h | h <;> omega
      have hn2 : ¬ (-2 * (j : ℤ) + 3 ≤ i ∧ i ≤ 2) := by rcases hi with h | h <;> omega
      simp only [eq_false hn1, eq_false hn2, ↓reduceIte])

/-! ### Reusable Step Gadgets -/

private theorem eval_compactShiftLeft8 {K : Type u} [Semiring K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) {lo hi : ℤ} {xFin : Tape K} {posFin : ℤ} {t : ℕ} :
    ∀ (r : ℕ) (hr : r < 8) (x : Tape K) (pos : ℤ),
      lo ≤ pos → pos + ((8 - r - 1 : ℕ) : ℤ) ≤ hi →
      (compactBodyFlow bo B hB).Eval lo hi none
        (shiftBy ((8 - r : ℕ) : ℤ) x) (pos + ((8 - r : ℕ) : ℤ)) xFin posFin t →
      (compactBodyFlow bo B hB).Eval lo hi (some (.inr (.inl ⟨r, hr⟩)))
        x pos xFin posFin (t + (8 - r)) := by
  intro r hr
  induction hd : 8 - r generalizing r with
  | zero => omega
  | succ m ih =>
    intro x pos hlo hhi hcont
    rw [show t + (m + 1) = (t + m) + 1 by omega]
    refine .step (fun c hc => by
      simp only [stateCoords_match, compactBodyFlow, Finset.mem_singleton] at hc
      subst hc; omega) ?_
    simp only [stepState_match, compactBodyFlow, BSSShiftDir.apply_left, BSSShiftDir.delta_left]
    by_cases hn : r + 1 < 8
    · simp only [hn, ↓reduceDIte]
      have hsub : 8 - (r + 1) = m := by omega
      have hsh : shiftBy ((m : ℕ) : ℤ) (shiftLeft x) = shiftBy ((m + 1 : ℕ) : ℤ) x := by
        rw [shiftLeft_eq_shiftBy, shiftBy_shiftBy]; congr 1
      have hpos : pos + 1 + ((m : ℕ) : ℤ) = pos + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      exact ih (r + 1) hn hsub (shiftLeft x) (pos + 1) (by omega) (by omega)
        (by rw [hsh, hpos]; exact hcont)
    · have hm0 : m = 0 := by omega
      subst hm0
      simp only [hn, ↓reduceDIte, add_zero]
      rw [shiftLeft_eq_shiftBy]; exact hcont

private theorem eval_compactShiftLeftB {K : Type u} [Semiring K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) {lo hi : ℤ} {xFin : Tape K} {posFin : ℤ} {t : ℕ}
    (tag : Bool) :
    ∀ (r : ℕ) (hr : r < B) (x : Tape K) (pos : ℤ),
      lo ≤ pos → pos + ((B - r - 1 : ℕ) : ℤ) ≤ hi →
      (compactBodyFlow bo B hB).Eval lo hi
        (some (.inl (if tag then .main0 else .walkR0)))
        (shiftBy ((B - r : ℕ) : ℤ) x) (pos + ((B - r : ℕ) : ℤ)) xFin posFin t →
      (compactBodyFlow bo B hB).Eval lo hi
        (some (if tag then .inr (.inr (.inl ⟨r, hr⟩)) else .inr (.inr (.inr ⟨r, hr⟩))))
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
        simp only [stateCoords_match, compactBodyFlow, Finset.mem_singleton] at hc
        subst hc; omega) ?_
      simp only [stepState_match, compactBodyFlow, BSSShiftDir.apply_left, BSSShiftDir.delta_left]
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
        rw [shiftLeft_eq_shiftBy]; exact hcont
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcont ⊢
      refine .step (fun c hc => by
        simp only [stateCoords_match, compactBodyFlow, Finset.mem_singleton] at hc
        subst hc; omega) ?_
      simp only [stepState_match, compactBodyFlow, BSSShiftDir.apply_left, BSSShiftDir.delta_left]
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
        rw [shiftLeft_eq_shiftBy]; exact hcont

private theorem eval_compactZeroTest {K : Type u} [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) {lo hi pos c : ℤ} {x xFin : Tape K} {posFin : ℤ} {t : ℕ}
    {s0 s1 s2 s3 s4 sGo1 sGo2 : CompactCtrl} {tZero tNZ : Option (CompactState B)}
    (hs0 : (compactBodyFlow bo B hB).inst (.inl s0) = .compute (.add 1 c 1) (some (.inl s1)))
    (hs1 : (compactBodyFlow bo B hB).inst (.inl s1) = .branch (some (.inl s2)) (some (.inl sGo1)))
    (hs2 : (compactBodyFlow bo B hB).inst (.inl s2) = .compute (.const 1 0) (some (.inl s3)))
    (hs3 : (compactBodyFlow bo B hB).inst (.inl s3) = .compute (.add 2 c 2) (some (.inl s4)))
    (hs4 : (compactBodyFlow bo B hB).inst (.inl s4) = .branch tZero (some (.inl sGo2)))
    (hgo1 : (compactBodyFlow bo B hB).inst (.inl sGo1) = .compute (.const 1 0) tNZ)
    (hgo2 : (compactBodyFlow bo B hB).inst (.inl sGo2) = .compute (.const 2 0) tNZ)
    (hx1 : x 1 = 0) (hx2 : x 2 = 0)
    (isOne : Bool) (hval : if isOne then x c = 1 else x c = 0)
    (hcont : (compactBodyFlow bo B hB).Eval lo hi (if isOne then tNZ else tZero) x pos xFin
      posFin t)
    (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi) (hcB : lo ≤ pos + c ∧ pos + c ≤ hi) :
    ∃ t' ≤ t + 6, (compactBodyFlow bo B hB).Eval lo hi (some (.inl s0)) x pos xFin posFin t' := by
  have hbc00 : bo.branchCond (0 : K) 0 := ((bo.eq_iff_branchCond_and 0 0).mp rfl).1
  have hclr1 (v : K) : tapeSet (tapeSet x 1 v) 1 0 = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with hi'
    · subst hi'; exact hx1.symm
    · rfl
  have hclr2 (v : K) : tapeSet (tapeSet x 2 v) 2 0 = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with hi'
    · subst hi'; exact hx2.symm
    · rfl
  cases isOne with
  | false =>
    have hset1 : tapeSet x 1 (x c + x 1) = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'
      · subst hi'; rw [hval, hx1, add_zero]
      · rfl
    have hset2 : tapeSet x 2 (x c + x 2) = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'
      · subst hi'; rw [hval, hx2, add_zero]
      · rfl
    have hclr1' : tapeSet x 1 0 = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'
      · subst hi'; exact hx1.symm
      · rfl
    refine ⟨t + 5, by omega, ?_⟩
    refine .step (fun j hj => by
      simp only [stateCoords_match, hs0, BSSCompOp.coords_add, Finset.mem_insert,
        Finset.mem_singleton] at hj; rcases hj with rfl | rfl | rfl <;> omega) ?_
    simp only [stepState_match, hs0, BSSCompOp.apply_add, hset1]
    refine .step (fun j hj => by
      simp only [stateCoords_match, hs1, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> omega) ?_
    simp only [stepState_match, hs1, hx1, hx2, hbc00, ↓reduceIte]
    refine .step (fun j hj => by
      simp only [stateCoords_match, hs2, BSSCompOp.coords_const, Finset.mem_singleton] at hj
      subst hj; omega) ?_
    simp only [stepState_match, hs2, BSSCompOp.apply_const, hclr1']
    refine .step (fun j hj => by
      simp only [stateCoords_match, hs3, BSSCompOp.coords_add, Finset.mem_insert,
        Finset.mem_singleton] at hj; rcases hj with rfl | rfl | rfl <;> omega) ?_
    simp only [stepState_match, hs3, BSSCompOp.apply_add, hset2]
    refine .step (fun j hj => by
      simp only [stateCoords_match, hs4, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> omega) ?_
    simp only [stepState_match, hs4, hx1, hx2, hbc00, ↓reduceIte]
    exact hcont
  | true =>
    have h1 : x c = 1 := hval
    by_cases hbc : bo.branchCond (1 : K) 0
    · have hnot01 : ¬ bo.branchCond (0 : K) 1 := fun h01 =>
        one_ne_zero ((bo.eq_iff_branchCond_and 1 0).mpr ⟨hbc, h01⟩)
      refine ⟨t + 6, by omega, ?_⟩
      refine .step (fun j hj => by
        simp only [stateCoords_match, hs0, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hj; rcases hj with rfl | rfl | rfl <;> omega) ?_
      simp only [stepState_match, hs0, BSSCompOp.apply_add]
      refine .step (fun j hj => by
        simp only [stateCoords_match, hs1, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> omega) ?_
      have hc1 : bo.branchCond (tapeSet x 1 (x c + x 1) 1) (tapeSet x 1 (x c + x 1) 2) := by
        simp [tapeSet_apply, h1, hx1, hx2, hbc]
      simp only [stepState_match, hs1, hc1, ↓reduceIte]
      refine .step (fun j hj => by
        simp only [stateCoords_match, hs2, BSSCompOp.coords_const, Finset.mem_singleton] at hj
        subst hj; omega) ?_
      simp only [stepState_match, hs2, BSSCompOp.apply_const, hclr1]
      refine .step (fun j hj => by
        simp only [stateCoords_match, hs3, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hj; rcases hj with rfl | rfl | rfl <;> omega) ?_
      simp only [stepState_match, hs3, BSSCompOp.apply_add]
      refine .step (fun j hj => by
        simp only [stateCoords_match, hs4, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> omega) ?_
      have hc2 : ¬ bo.branchCond (tapeSet x 2 (x c + x 2) 1) (tapeSet x 2 (x c + x 2) 2) := by
        simp [tapeSet_apply, h1, hx1, hx2, hnot01]
      simp only [stepState_match, hs4, hc2, ↓reduceIte]
      refine .step (fun j hj => by
        simp only [stateCoords_match, hgo2, BSSCompOp.coords_const, Finset.mem_singleton] at hj
        subst hj; omega) ?_
      simp only [stepState_match, hgo2, BSSCompOp.apply_const, hclr2]
      exact hcont
    · refine ⟨t + 3, by omega, ?_⟩
      refine .step (fun j hj => by
        simp only [stateCoords_match, hs0, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hj; rcases hj with rfl | rfl | rfl <;> omega) ?_
      simp only [stepState_match, hs0, BSSCompOp.apply_add]
      refine .step (fun j hj => by
        simp only [stateCoords_match, hs1, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> omega) ?_
      have hc1 : ¬ bo.branchCond (tapeSet x 1 (x c + x 1) 1) (tapeSet x 1 (x c + x 1) 2) := by
        simp [tapeSet_apply, h1, hx1, hx2, hbc]
      simp only [stepState_match, hs1, hc1, ↓reduceIte]
      refine .step (fun j hj => by
        simp only [stateCoords_match, hgo1, BSSCompOp.coords_const, Finset.mem_singleton] at hj
        subst hj; omega) ?_
      simp only [stepState_match, hgo1, BSSCompOp.apply_const, hclr1]
      exact hcont

/-! ### Helper Lemmas on `initSimTape` -/

private theorem initSimTape_apply_le_zero {K : Type u} [Semiring K] (B : ℕ) (ys : List K)
    {i : ℤ} (hi : i ≤ 0) : initSimTape B ys i = 0 := by
  rw [initSimTape_apply]
  have hnot : ¬ (1 ≤ i ∧ i ≤ (B : ℤ) * (ys.length : ℤ)) := by omega
  simp only [eq_false hnot, ↓reduceIte]

private theorem initSimTape_apply_small {K : Type u} [Semiring K] {B : ℕ} (_hB : 20 ≤ B)
    (ys : List K) {c : ℤ} (hc1 : 1 ≤ c) (hc2 : c ≤ (B : ℤ)) :
    initSimTape B ys c =
      if hne : ys.length = 0 then (0 : K)
      else if c = 3 ∨ c = 4 then 1
      else if c = 5 then ys[0]'(by omega)
      else 0 := by
  rw [initSimTape_apply]
  by_cases h0 : ys.length = 0
  · have hnot : ¬ (1 ≤ c ∧ c ≤ (B : ℤ) * (ys.length : ℤ)) := by rw [h0]; simp; omega
    simp only [eq_false hnot, ↓reduceIte]; simp only [h0, ↓reduceDIte]
  · have h1 : 1 ≤ c ∧ c ≤ (B : ℤ) * (ys.length : ℤ) := by
      have : (1 : ℤ) ≤ (ys.length : ℤ) := by omega
      constructor <;> nlinarith only [hc1, hc2, this]
    have hmod : (c - 1) % (B : ℤ) = c - 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hdiv : (c - 1) / (B : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simp only [h0, eq_true h1, hmod, hdiv, Int.toNat_zero, sub_add_cancel, ↓reduceDIte, ↓reduceIte,
      show 0 < ys.length by omega]

private theorem initSimTape_shift_drop {K : Type u} [Semiring K] {B : ℕ} (hB : 20 ≤ B)
    (ys : List K) (k : ℕ) {i : ℤ} (hi : 1 ≤ i) :
    initSimTape B (ys.drop k) (i + (B : ℤ)) = initSimTape B (ys.drop (k + 1)) i := by
  rw [initSimTape_apply, initSimTape_apply]
  by_cases h1 : 1 ≤ i ∧ i ≤ (B : ℤ) * ((ys.drop (k + 1)).length : ℤ)
  · have hlen : (ys.drop k).length = (ys.drop (k + 1)).length + 1 := by
      simp only [List.length_drop] at h1 ⊢
      have : 0 < ys.length - (k + 1) := by
        by_contra h0; push Not at h0
        have : ys.length - (k + 1) = 0 := by omega
        rw [this] at h1; simp at h1; omega
      omega
    have h1' : 1 ≤ i + (B : ℤ) ∧ i + (B : ℤ) ≤ (B : ℤ) * ((ys.drop k).length : ℤ) := by
      rw [hlen]; push_cast; constructor <;> nlinarith
    have hmod : (i + (B : ℤ) - 1) % (B : ℤ) = (i - 1) % (B : ℤ) := by
      have : i + (B : ℤ) - 1 = (i - 1) + (B : ℤ) * 1 := by ring
      rw [this, Int.add_mul_emod_self_left]
    have hdiv : (i + (B : ℤ) - 1) / (B : ℤ) = (i - 1) / (B : ℤ) + 1 := by
      have : i + (B : ℤ) - 1 = (i - 1) + (B : ℤ) * 1 := by ring
      rw [this, Int.add_mul_ediv_left _ _ (by omega)]
    have hnn : 0 ≤ (i - 1) / (B : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have htoNat : ((i + (B : ℤ) - 1) / (B : ℤ)).toNat = ((i - 1) / (B : ℤ)).toNat + 1 := by
      rw [hdiv]; omega
    simp only [eq_true h1, eq_true h1', hmod, htoNat, ↓reduceIte]
    have hlt2 : ((i - 1) / (B : ℤ)).toNat < (ys.drop (k + 1)).length := by
      have : (i - 1) / (B : ℤ) < ((ys.drop (k + 1)).length : ℤ) :=
        Int.ediv_lt_of_lt_mul (by omega) (by linarith)
      omega
    have hlt1 : ((i - 1) / (B : ℤ)).toNat + 1 < (ys.drop k).length := by omega
    simp only [hlt1, hlt2, ↓reduceDIte, List.getElem_drop]
    split_ifs <;> first | rfl | (congr 1; omega)
  · have hnot : ¬ (1 ≤ i + (B : ℤ) ∧ i + (B : ℤ) ≤ (B : ℤ) * ((ys.drop k).length : ℤ)) := by
      rintro ⟨_, hle⟩
      have hlen : (ys.drop k).length ≤ (ys.drop (k + 1)).length + 1 := by
        simp only [List.length_drop]; omega
      have : (B : ℤ) * ((ys.drop k).length : ℤ) ≤
          (B : ℤ) * (((ys.drop (k + 1)).length : ℤ) + 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      exact h1 ⟨hi, by linarith⟩
    simp only [eq_false h1, eq_false hnot, ↓reduceIte]

/-- Helper 1 (final walk-left): walks left across `d` pairs from `finalWalkTape ys` to
`gapNormalForm ys`. -/
private theorem eval_compactFinWalk {K : Type u} [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) (ys : List K) (hmPos : 1 ≤ ys.length) :
    ∀ (d : ℕ), d ≤ ys.length →
      ∃ tF ≤ d * 12 + 8,
        (compactBodyFlow bo B hB).Eval 0 ((B : ℤ) * ((ys.length : ℤ) + 1)) (some (.inl .fin0))
          (shiftBy (-2 * ((ys.length - d : ℕ) : ℤ)) (finalWalkTape ys (ys.length - d)))
          ((B : ℤ) * (ys.length : ℤ) - 2 - 2 * ((ys.length - d : ℕ) : ℤ))
          (gapNormalForm ys) (compactEndPos B ys.length) tF := by
  have hBZ : (20 : ℤ) ≤ (B : ℤ) := by omega
  set m := ys.length
  set hi : ℤ := (B : ℤ) * ((m : ℤ) + 1)
  set posFin : ℤ := compactEndPos B m
  have hm0 : m ≠ 0 := by omega
  have hposFinEq : posFin = (B : ℤ) * (m : ℤ) - 2 * (m : ℤ) := by
    simp [posFin, compactEndPos, hm0]
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    set x := shiftBy (-2 * (m : ℤ)) (finalWalkTape ys m)
    set p := (B : ℤ) * (m : ℤ) - 2 - 2 * (m : ℤ)
    have hx012 : x 1 = 0 ∧ x 2 = 0 ∧ x 0 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [x, shiftBy_apply, finalWalkTape, tapeOfBounded_apply]
         split_ifs <;> first | omega | rfl)
    obtain ⟨hx1, hx2, hx0⟩ := hx012
    have hfinTape : shiftLeft (shiftLeft x) = gapNormalForm ys := by
      ext i
      rw [shiftLeft_apply, shiftLeft_apply]
      simp only [x, shiftBy_apply, finalWalkTape, tapeOfBounded_apply]
      have hn1 : ¬ (-2 * (ys.length : ℤ) + 1 ≤ i + 1 + 1 + -2 * (m : ℤ) ∧
          i + 1 + 1 + -2 * (m : ℤ) ≤ -2 * (m : ℤ)) := by omega
      simp only [eq_false hn1, ↓reduceIte]
      by_cases h2 : 1 ≤ i ∧ i ≤ 2 * (m : ℤ)
      · have h2' : -2 * (m : ℤ) + 3 ≤ i + 1 + 1 + -2 * (m : ℤ) ∧
            i + 1 + 1 + -2 * (m : ℤ) ≤ 2 := by omega
        simp only [eq_true h2', ↓reduceIte]
        have hmod : (i + 1 + 1 + -2 * (m : ℤ)) % 2 = i % 2 := by omega
        rw [hmod]
        by_cases ho : i % 2 = 1
        · have hlt : ((i - 1) / 2).toNat < ys.length := by omega
          have hidx : ((i + 1 + 1 + -2 * (m : ℤ) + 2 * (ys.length : ℤ) - 3) / 2).toNat =
              ((i - 1) / 2).toNat := by omega
          have hiEq : i = 2 * (((i - 1) / 2).toNat : ℤ) + 1 := by omega
          simp only [ho, hidx, hlt, ↓reduceIte, ↓reduceDIte]
          conv_rhs => rw [hiEq]
          exact (gapNormalForm_apply_odd ys hlt).symm
        · have hlt : ((i - 2) / 2).toNat < ys.length := by omega
          have hiEq : i = 2 * (((i - 2) / 2).toNat : ℤ) + 2 := by omega
          simp only [ho, ↓reduceIte]
          conv_rhs => rw [hiEq]
          exact (gapNormalForm_apply_even ys hlt).symm
      · have h2' : ¬ (-2 * (m : ℤ) + 3 ≤ i + 1 + 1 + -2 * (m : ℤ) ∧
            i + 1 + 1 + -2 * (m : ℤ) ≤ 2) := by omega
        simp only [eq_false h2', ↓reduceIte]
        rcases le_or_gt i 0 with hle | hgt
        · exact (gapNormalForm_apply_le_zero ys hle).symm
        · exact (gapNormalForm_apply_gt ys (by omega)).symm
    have hend : (compactBodyFlow bo B hB).Eval 0 hi (some (.inl .finEnd0)) x p
        (gapNormalForm ys) posFin 2 := by
      have hmZ : (1 : ℤ) ≤ (m : ℤ) := by omega
      refine .step (fun c hc => by
        simp only [stateCoords_match, compactBodyFlow, Finset.mem_singleton] at hc; subst hc
        simp only [p, hi]; constructor <;> nlinarith only [hBZ, hmZ]) ?_
      simp only [stepState_match, compactBodyFlow, BSSShiftDir.apply_left, BSSShiftDir.delta_left]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_singleton] at hc; subst hc
        simp only [p, hi]; constructor <;> nlinarith only [hBZ, hmZ]) ?_
      simp only [stepState_match, BSSShiftDir.apply_left, BSSShiftDir.delta_left]
      have hposEq : p + 1 + 1 = posFin := by rw [hposFinEq]; simp only [p]; omega
      rw [hfinTape, hposEq]; exact .exit _ _
    have hmZ : (1 : ℤ) ≤ (m : ℤ) := by omega
    obtain ⟨t', ht', hrun⟩ := eval_compactZeroTest bo B hB (s0 := .fin0) (c := 0)
      rfl rfl rfl rfl rfl rfl rfl hx1 hx2 false hx0 hend
      (by simp only [p, hi]; constructor <;> nlinarith only [hBZ, hmZ])
      (by simp only [p, hi]; constructor <;> nlinarith only [hBZ, hmZ])
    exact ⟨t', by omega, hrun⟩
  | succ d ihd =>
    intro hd
    set j := m - (d + 1)
    have hj1 : j + 1 = m - d := by omega
    have hmZ : (1 : ℤ) ≤ (m : ℤ) := by omega
    have hjm : (j : ℤ) < (m : ℤ) := by omega
    obtain ⟨tRec, htRec, hRec⟩ := ihd (by omega)
    rw [← hj1] at hRec
    set x := shiftBy (-2 * (j : ℤ)) (finalWalkTape ys j)
    set p := (B : ℤ) * (m : ℤ) - 2 - 2 * (j : ℤ)
    have hx1 : x 1 = 0 := by
      simp only [x, shiftBy_apply, finalWalkTape, tapeOfBounded_apply]
      split_ifs <;> first | omega | rfl
    have hx2 : x 2 = 0 := by
      simp only [x, shiftBy_apply, finalWalkTape, tapeOfBounded_apply]
      split_ifs <;> first | omega | rfl
    have hx0 : x 0 = 1 := by
      simp only [x, shiftBy_apply, finalWalkTape, tapeOfBounded_apply]
      have h1 : -2 * (ys.length : ℤ) + 1 ≤ 0 + -2 * (j : ℤ) ∧
          0 + -2 * (j : ℤ) ≤ -2 * (j : ℤ) := by omega
      have hm : (0 + -2 * (j : ℤ)) % 2 = 0 := by omega
      simp only [eq_true h1, hm, ↓reduceIte]; norm_num
    have hxm1 : x (-1) = ys[m - 1 - j]'(by omega) := by
      simp only [x, shiftBy_apply, finalWalkTape, tapeOfBounded_apply]
      have h1 : -2 * (ys.length : ℤ) + 1 ≤ -1 + -2 * (j : ℤ) ∧
          -1 + -2 * (j : ℤ) ≤ -2 * (j : ℤ) := by omega
      have hm : (-1 + -2 * (j : ℤ)) % 2 = 1 := by omega
      have hidx : ((-1 + -2 * (j : ℤ) + 2 * (ys.length : ℤ) - 1) / 2).toNat = m - 1 - j := by
        omega
      simp only [eq_true h1, hm, hidx, show m - 1 - j < ys.length by omega, ↓reduceIte, ↓reduceDIte]
    have hstepTape :
        shiftRight (shiftRight (tapeSet (tapeSet (tapeSet (tapeSet x 1 (ys[m - 1 - j]'(by omega)))
          2 1) (-1) 0) 0 0)) = shiftBy (-2 * ((j + 1 : ℕ) : ℤ)) (finalWalkTape ys (j + 1)) := by
      ext i
      rw [shiftRight_apply, shiftRight_apply, shiftBy_apply]
      simp only [tapeSet_apply]
      set c : ℤ := i - 1 - 1
      have hu : c + -2 * (j : ℤ) = i + -2 * ((j + 1 : ℕ) : ℤ) := by dsimp only [c]; omega
      by_cases hc0 : c = 0 ∨ c = -1
      · have hlhs : (if c = 0 then (0 : K) else if c = -1 then 0 else if c = 2 then 1 else
            if c = 1 then ys[m - 1 - j]'(by omega) else x c) = 0 := by
          rcases hc0 with h | h <;> simp [h]
        rw [hlhs]; unfold finalWalkTape; rw [tapeOfBounded_apply]
        split_ifs <;> first | (rcases hc0 with h | h <;> omega) | rfl
      · have hc0' : c ≠ 0 := fun h => hc0 (Or.inl h)
        have hcm1' : c ≠ -1 := fun h => hc0 (Or.inr h)
        simp only [hc0', hcm1', ↓reduceIte]
        by_cases hc2 : c = 2
        · simp only [hc2, ↓reduceIte]
          unfold finalWalkTape; rw [tapeOfBounded_apply]
          have h1 : ¬ (-2 * (ys.length : ℤ) + 1 ≤ i + -2 * ((j + 1 : ℕ) : ℤ) ∧
              i + -2 * ((j + 1 : ℕ) : ℤ) ≤ -2 * ((j + 1 : ℕ) : ℤ)) := by omega
          have h2 : -2 * ((j + 1 : ℕ) : ℤ) + 3 ≤ i + -2 * ((j + 1 : ℕ) : ℤ) ∧
              i + -2 * ((j + 1 : ℕ) : ℤ) ≤ 2 := by omega
          have hmod : (i + -2 * ((j + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
          simp only [eq_false h1, eq_true h2, hmod, ↓reduceIte]; norm_num
        · simp only [hc2, ↓reduceIte]
          by_cases hc1 : c = 1
          · simp only [hc1, ↓reduceIte]
            unfold finalWalkTape; rw [tapeOfBounded_apply]
            have h1 : ¬ (-2 * (ys.length : ℤ) + 1 ≤ i + -2 * ((j + 1 : ℕ) : ℤ) ∧
                i + -2 * ((j + 1 : ℕ) : ℤ) ≤ -2 * ((j + 1 : ℕ) : ℤ)) := by omega
            have h2 : -2 * ((j + 1 : ℕ) : ℤ) + 3 ≤ i + -2 * ((j + 1 : ℕ) : ℤ) ∧
                i + -2 * ((j + 1 : ℕ) : ℤ) ≤ 2 := by omega
            have hmod : (i + -2 * ((j + 1 : ℕ) : ℤ)) % 2 = 1 := by omega
            have hidx : ((i + -2 * ((j + 1 : ℕ) : ℤ) + 2 * (ys.length : ℤ) - 3) / 2).toNat =
                m - 1 - j := by omega
            simp only [eq_false h1, eq_true h2, hmod, hidx, show m - 1 - j < ys.length by omega,
              ↓reduceIte, ↓reduceDIte]
          · simp only [hc1, ↓reduceIte, x, shiftBy_apply, hu, finalWalkTape, tapeOfBounded_apply]
            split_ifs <;> first | omega | rfl
    have hbd (c : ℤ) (hc : -1 ≤ c ∧ c ≤ 2) : 0 ≤ p + c ∧ p + c ≤ hi := by
      simp only [p, hi]; constructor <;> nlinarith only [hBZ, hmZ, hjm, hc]
    have hst (c : ℤ) (hc : -1 ≤ c ∧ c ≤ 2) : ∀ z ∈ ({c} : Finset ℤ), 0 ≤ p + z ∧ p + z ≤ hi :=
      fun _ hz => by rw [Finset.mem_singleton] at hz; subst hz; exact hbd _ hc
    have hbody : (compactBodyFlow bo B hB).Eval 0 hi (some (.inl .finB0)) x p
        (gapNormalForm ys) posFin (tRec + 6) := by
      refine .step (fun c hc => by
        simp only [stateCoords_match, compactBodyFlow, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> exact hbd _ (by omega)) ?_
      simp only [stepState_match, compactBodyFlow, BSSCompOp.apply_add, hxm1, hx1, add_zero]
      refine .step (by simpa [stateCoords_match] using hst 2 (by omega)) ?_
      simp only [stepState_match, BSSCompOp.apply_const]
      refine .step (by simpa [stateCoords_match] using hst (-1) (by omega)) ?_
      simp only [stepState_match, BSSCompOp.apply_const]
      refine .step (by simpa [stateCoords_match] using hst 0 (by omega)) ?_
      simp only [stepState_match, BSSCompOp.apply_const]
      refine .step (by simpa [stateCoords_match] using hst 0 (by omega)) ?_
      simp only [stepState_match, BSSShiftDir.apply_right, BSSShiftDir.delta_right]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_singleton] at hc; subst hc
        have := hbd (-1) (by omega); omega) ?_
      simp only [stepState_match, BSSShiftDir.apply_right, BSSShiftDir.delta_right]
      have hposEq : p + -1 + -1 = (B : ℤ) * (m : ℤ) - 2 - 2 * ((j + 1 : ℕ) : ℤ) := by
        simp only [p]; omega
      change (compactBodyFlow bo B hB).Eval 0 hi _ _ _ _ _ _
      rw [hstepTape, hposEq]; exact hRec
    obtain ⟨t', ht', hrun⟩ := eval_compactZeroTest bo B hB (s0 := .fin0) (c := 0)
      rfl rfl rfl rfl rfl rfl rfl hx1 hx2 true hx0 hbody
      ⟨(hbd 1 (by omega)).1, (hbd 2 (by omega)).2⟩ (hbd 0 (by omega))
    exact ⟨t', by omega, hrun⟩

/-! ### Inner Loop Verification Lemmas -/

private theorem compactStep_const {K : Type u} [Semiring K] (bo : BranchOrder K) (B : ℕ)
    (hB : 20 ≤ B) {lo hi p posFin : ℤ} {s : CompactState B} {c : ℤ} {v : K}
    {next : Option (CompactState B)} {x xFin : Tape K} {t : ℕ}
    (hinst : (compactBodyFlow bo B hB).inst s = .compute (.const c v) next)
    (hbd : lo ≤ p + c ∧ p + c ≤ hi)
    (hrec : (compactBodyFlow bo B hB).Eval lo hi next (tapeSet x c v) p xFin posFin t) :
    (compactBodyFlow bo B hB).Eval lo hi (some s) x p xFin posFin (t + 1) := by
  refine .step (fun c' hc' => by
    simp only [stateCoords_match, hinst, BSSCompOp.coords_const, Finset.mem_singleton] at hc'
    subst hc'; exact hbd) ?_
  simpa only [stepState_match, hinst, BSSCompOp.apply_const] using hrec

private theorem compactStep_add {K : Type u} [Semiring K] (bo : BranchOrder K) (B : ℕ)
    (hB : 20 ≤ B) {lo hi p posFin : ℤ} {s : CompactState B} {d a b : ℤ}
    {next : Option (CompactState B)} {x xFin : Tape K} {t : ℕ}
    (hinst : (compactBodyFlow bo B hB).inst s = .compute (.add d a b) next)
    (hbdD : lo ≤ p + d ∧ p + d ≤ hi) (hbdA : lo ≤ p + a ∧ p + a ≤ hi)
    (hbdB : lo ≤ p + b ∧ p + b ≤ hi)
    (hrec : (compactBodyFlow bo B hB).Eval lo hi next (tapeSet x d (x a + x b)) p xFin posFin t) :
    (compactBodyFlow bo B hB).Eval lo hi (some s) x p xFin posFin (t + 1) := by
  refine .step (fun c' hc' => by
    simp only [stateCoords_match, hinst, BSSCompOp.coords_add, Finset.mem_insert,
      Finset.mem_singleton] at hc'
    rcases hc' with rfl | rfl | rfl
    · exact hbdD
    · exact hbdA
    · exact hbdB) ?_
  simpa only [stepState_match, hinst, BSSCompOp.apply_add] using hrec

private theorem compactStep_branch {K : Type u} [Semiring K] (bo : BranchOrder K) (B : ℕ)
    (hB : 20 ≤ B) {lo hi p posFin : ℤ} {s : CompactState B}
    {sT sF next : Option (CompactState B)} {x xFin : Tape K} {t : ℕ}
    (hinst : (compactBodyFlow bo B hB).inst s = .branch sT sF)
    (hbd1 : lo ≤ p + 1 ∧ p + 1 ≤ hi) (hbd2 : lo ≤ p + 2 ∧ p + 2 ≤ hi)
    (hnext : (bo.branchCond (x 1) (x 2) ∧ next = sT) ∨ (¬ bo.branchCond (x 1) (x 2) ∧ next = sF))
    (hrec : (compactBodyFlow bo B hB).Eval lo hi next x p xFin posFin t) :
    (compactBodyFlow bo B hB).Eval lo hi (some s) x p xFin posFin (t + 1) := by
  refine .step (fun c' hc' => by
    simp only [stateCoords_match, hinst, Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc' with rfl | rfl
    · exact hbd1
    · exact hbd2) ?_
  simp only [stepState_match, hinst]
  rcases hnext with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
  · simp only [eq_true hb, ↓reduceIte]; exact hrec
  · simp only [eq_false hb, ↓reduceIte]; exact hrec

private theorem compactStep_shift {K : Type u} [Semiring K] (bo : BranchOrder K) (B : ℕ)
    (hB : 20 ≤ B) {lo hi p posFin : ℤ} {s : CompactState B} {dir : BSSShiftDir}
    {next : Option (CompactState B)} {x xFin : Tape K} {t : ℕ}
    (hinst : (compactBodyFlow bo B hB).inst s = .shift dir next)
    (hbd0 : lo ≤ p ∧ p ≤ hi)
    (hrec : (compactBodyFlow bo B hB).Eval lo hi next (dir.apply x) (p + dir.delta) xFin posFin t) :
    (compactBodyFlow bo B hB).Eval lo hi (some s) x p xFin posFin (t + 1) := by
  refine .step (fun c' hc' => by
    simp only [stateCoords_match, hinst, Finset.mem_singleton] at hc'
    subst hc'; simpa using hbd0) ?_
  simpa only [stepState_match, hinst] using hrec

private theorem eval_compactWalkR {K : Type u} [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) (ys : List K) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < ys.length)
    {tNext : ℕ} (hNext : (compactBodyFlow bo B hB).Eval 0 ((B : ℤ) * ((ys.length : ℤ) + 1))
      (some (.inl .main0)) (compactTape B ys (k + 1)) ((B : ℤ) * ((k + 1 : ℕ) : ℤ))
      (gapNormalForm ys) (compactEndPos B ys.length) tNext) :
    ∀ (d : ℕ), d ≤ k + 1 →
      ∃ tW ≤ d * 11 + 6 + tNext,
        (compactBodyFlow bo B hB).Eval 0 ((B : ℤ) * ((ys.length : ℤ) + 1))
          (some (.inl .walkR0)) (shiftBy (-2 * (d : ℤ)) (compactWalkTape B ys k (k + 1 - d)))
          ((B : ℤ) * ((k + 1 : ℕ) : ℤ) - 2 * (d : ℤ))
          (gapNormalForm ys) (compactEndPos B ys.length) tW := by
  have hBZ : (20 : ℤ) ≤ (B : ℤ) := by omega
  set hi : ℤ := (B : ℤ) * ((ys.length : ℤ) + 1)
  set posFin : ℤ := compactEndPos B ys.length
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.cast_zero, mul_zero, shiftBy_zero, Nat.sub_zero, sub_zero]
    have hwtEq : compactWalkTape B ys k (k + 1) = compactTape B ys (k + 1) := by
      ext i; unfold compactWalkTape compactTape
      rw [tapeOfBounded_apply, tapeOfBounded_apply]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_sub]
      have hn2 : ¬ ((0 : ℤ) + 1 ≤ i ∧ i ≤ 0) := by omega
      simp only [eq_false hn2, ↓reduceIte]
    set x := compactTape B ys (k + 1)
    set p := (B : ℤ) * ((k + 1 : ℕ) : ℤ)
    have hbd (c : ℤ) (hc1 : -1 ≤ c) (hc2 : c ≤ 2) : 0 ≤ p + c ∧ p + c ≤ hi := by
      have hk1Z : (1 : ℤ) ≤ (k + 1 : ℕ) := by omega
      have hkmZ : ((k + 1 : ℕ) : ℤ) ≤ (ys.length : ℤ) := by omega
      simp only [p, hi]; constructor <;> nlinarith only [hBZ, hk1Z, hkmZ, hc1, hc2]
    have hxi (c : ℤ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) : x c = 0 := by
      unfold x compactTape; rw [tapeOfBounded_apply]
      have h1 : ¬ (-2 * ((k + 1 : ℕ) : ℤ) - 1 ≤ c ∧ c ≤ -2) := by omega
      simp only [eq_false h1, ↓reduceIte]
      rw [initSimTape_apply_small hB (ys.drop (k + 1)) (by omega) (by omega)]
      split_ifs <;> first | omega | rfl
    have hx1 : x 1 = 0 := hxi 1 (by omega) (by omega)
    have hx2 : x 2 = 0 := hxi 2 (by omega) (by omega)
    have hxm1 : x (-1) = 0 := by
      unfold x compactTape; rw [tapeOfBounded_apply]
      have h1 : ¬ (-2 * ((k + 1 : ℕ) : ℤ) - 1 ≤ -1 ∧ (-1 : ℤ) ≤ -2) := by omega
      simp only [eq_false h1, ↓reduceIte]
      exact initSimTape_apply_le_zero B (ys.drop (k + 1)) (by omega)
    have hbc00 : bo.branchCond (0 : K) 0 := ((bo.eq_iff_branchCond_and 0 0).mp rfl).1
    have hnoop (c : ℤ) (hc : x c = 0) : tapeSet x c 0 = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'
      · exact (hi' ▸ hc).symm
      · rfl
    have hnoopAdd (c d : ℤ) (hc : x c = 0) (hd : x d = 0) : tapeSet x c (x d + x c) = x := by
      rw [hc, hd, add_zero]; exact hnoop c hc
    rw [hwtEq]
    refine ⟨tNext + 6, by omega, ?_⟩
    refine compactStep_add bo B hB rfl (hbd (-1) (by omega) (by omega))
      (hbd 1 (by omega) (by omega)) (hbd (-1) (by omega) (by omega)) ?_
    rw [hnoopAdd (-1) 1 hxm1 hx1]
    refine compactStep_const bo B hB rfl (hbd 1 (by omega) (by omega)) ?_
    rw [hnoop 1 hx1]
    refine compactStep_branch bo B hB rfl (hbd 1 (by omega) (by omega))
      (hbd 2 (by omega) (by omega)) (Or.inl ⟨by rw [hx1, hx2]; exact hbc00, rfl⟩) ?_
    refine compactStep_add bo B hB rfl (hbd 1 (by omega) (by omega))
      (hbd 2 (by omega) (by omega)) (hbd 1 (by omega) (by omega)) ?_
    rw [hnoopAdd 1 2 hx1 hx2]
    refine compactStep_const bo B hB rfl (hbd 2 (by omega) (by omega)) ?_
    rw [hnoop 2 hx2]
    exact compactStep_branch bo B hB rfl (hbd 1 (by omega) (by omega))
      (hbd 2 (by omega) (by omega)) (Or.inl ⟨by rw [hx1, hx2]; exact hbc00, rfl⟩) hNext
  | succ d ihd =>
    intro hd
    set r := k + 1 - (d + 1)
    have hr1 : r + 1 = k + 1 - d := by omega
    obtain ⟨tRec, htRec, hRec⟩ := ihd (by omega)
    rw [← hr1] at hRec
    set x := shiftBy (-2 * ((d + 1 : ℕ) : ℤ)) (compactWalkTape B ys k r)
    set p := (B : ℤ) * ((k + 1 : ℕ) : ℤ) - 2 * ((d + 1 : ℕ) : ℤ)
    have hbd (c : ℤ) (hc1 : -1 ≤ c) (hc2 : c ≤ 2) : 0 ≤ p + c ∧ p + c ≤ hi := by
      have hk1Z : (1 : ℤ) ≤ (k + 1 : ℕ) := by omega
      have hdZ : ((d + 1 : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
      have hkmZ : ((k + 1 : ℕ) : ℤ) ≤ (ys.length : ℤ) := by omega
      simp only [p, hi]; constructor <;> nlinarith only [hBZ, hk1Z, hdZ, hkmZ, hc1, hc2]
    have hkd : k + 1 - r = d + 1 := by omega
    have hx1 : x 1 = ys[r]'(by omega) := by
      simp only [x, shiftBy_apply, compactWalkTape, tapeOfBounded_apply, hkd]
      have hn1 : ¬ (-2 * ((k + 1 : ℕ) : ℤ) - 1 ≤ 1 + -2 * ((d + 1 : ℕ) : ℤ) ∧
          1 + -2 * ((d + 1 : ℕ) : ℤ) ≤ -2 * ((d + 1 : ℕ) : ℤ) - 2) := by omega
      have h2 : -2 * ((d + 1 : ℕ) : ℤ) + 1 ≤ 1 + -2 * ((d + 1 : ℕ) : ℤ) ∧
          1 + -2 * ((d + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have hm : (1 + -2 * ((d + 1 : ℕ) : ℤ)) % 2 = 1 := by omega
      have hidx : ((1 + -2 * ((d + 1 : ℕ) : ℤ) + 2 * ((k + 1 : ℕ) : ℤ) - 1) / 2).toNat = r := by
        omega
      simp only [eq_false hn1, eq_true h2, hm, hidx, show r < ys.length by omega, ↓reduceIte,
        ↓reduceDIte]
    have hx2 : x 2 = 1 := by
      simp only [x, shiftBy_apply, compactWalkTape, tapeOfBounded_apply, hkd]
      have hn1 : ¬ (-2 * ((k + 1 : ℕ) : ℤ) - 1 ≤ 2 + -2 * ((d + 1 : ℕ) : ℤ) ∧
          2 + -2 * ((d + 1 : ℕ) : ℤ) ≤ -2 * ((d + 1 : ℕ) : ℤ) - 2) := by omega
      have h2 : -2 * ((d + 1 : ℕ) : ℤ) + 1 ≤ 2 + -2 * ((d + 1 : ℕ) : ℤ) ∧
          2 + -2 * ((d + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have hm : (2 + -2 * ((d + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
      simp only [eq_false hn1, eq_true h2, hm, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
    have hxm1 : x (-1) = 0 := by
      simp only [x, shiftBy_apply, compactWalkTape, tapeOfBounded_apply, hkd]
      have hn1 : ¬ (-2 * ((k + 1 : ℕ) : ℤ) - 1 ≤ -1 + -2 * ((d + 1 : ℕ) : ℤ) ∧
          -1 + -2 * ((d + 1 : ℕ) : ℤ) ≤ -2 * ((d + 1 : ℕ) : ℤ) - 2) := by omega
      have hn2 : ¬ (-2 * ((d + 1 : ℕ) : ℤ) + 1 ≤ -1 + -2 * ((d + 1 : ℕ) : ℤ) ∧
          -1 + -2 * ((d + 1 : ℕ) : ℤ) ≤ 0) := by omega
      simp only [eq_false hn1, eq_false hn2, ↓reduceIte]
      exact initSimTape_apply_le_zero B (ys.drop (k + 1)) (by omega)
    set yAdv := tapeSet (tapeSet (tapeSet x (-1) (ys[r]'(by omega))) 1 0) 2 0
    have hadvTape :
        shiftLeft (shiftLeft (tapeSet yAdv 0 1)) =
          shiftBy (-2 * (d : ℤ)) (compactWalkTape B ys k (r + 1)) := by
      ext i
      rw [shiftLeft_apply, shiftLeft_apply, shiftBy_apply]
      simp only [yAdv, tapeSet_apply]
      set c : ℤ := i + 1 + 1
      have hu : c + -2 * ((d + 1 : ℕ) : ℤ) = i + -2 * (d : ℤ) := by dsimp only [c]; omega
      have hkd1 : k + 1 - (r + 1) = d := by omega
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte]
        unfold compactWalkTape; rw [tapeOfBounded_apply]
        have h1 : -2 * ((k + 1 : ℕ) : ℤ) - 1 ≤ i + -2 * (d : ℤ) ∧
            i + -2 * (d : ℤ) ≤ -2 * ((k + 1 - (r + 1) : ℕ) : ℤ) - 2 := by rw [hkd1]; omega
        have hmod : (i + -2 * (d : ℤ)) % 2 = 0 := by omega
        simp only [eq_true h1, hmod, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
      · by_cases hc12 : c = 2 ∨ c = 1
        · have hlhs : (if c = 0 then (1 : K) else if c = 2 then 0 else if c = 1 then 0 else
              if c = -1 then ys[r]'(by omega) else x c) = 0 := by
            rcases hc12 with h | h <;> simp [h]
          rw [hlhs]
          unfold compactWalkTape; rw [tapeOfBounded_apply]
          have hn1 : ¬ (-2 * ((k + 1 : ℕ) : ℤ) - 1 ≤ i + -2 * (d : ℤ) ∧
              i + -2 * (d : ℤ) ≤ -2 * ((k + 1 - (r + 1) : ℕ) : ℤ) - 2) := by
            rw [hkd1]; rcases hc12 with h | h <;> omega
          have hn2 : ¬ (-2 * ((k + 1 - (r + 1) : ℕ) : ℤ) + 1 ≤ i + -2 * (d : ℤ) ∧
              i + -2 * (d : ℤ) ≤ 0) := by
            rw [hkd1]; rcases hc12 with h | h <;> omega
          simp only [eq_false hn1, eq_false hn2, ↓reduceIte]
          exact (initSimTape_apply_le_zero B (ys.drop (k + 1))
            (by rcases hc12 with h | h <;> omega)).symm
        · have hc2 : c ≠ 2 := fun h => hc12 (Or.inl h)
          have hc1 : c ≠ 1 := fun h => hc12 (Or.inr h)
          by_cases hcm1 : c = -1
          · simp only [hc0, hc2, hc1, ↓reduceIte]; simp only [hcm1, ↓reduceIte]
            unfold compactWalkTape; rw [tapeOfBounded_apply]
            have h1 : -2 * ((k + 1 : ℕ) : ℤ) - 1 ≤ i + -2 * (d : ℤ) ∧
                i + -2 * (d : ℤ) ≤ -2 * ((k + 1 - (r + 1) : ℕ) : ℤ) - 2 := by rw [hkd1]; omega
            have hmod : (i + -2 * (d : ℤ)) % 2 = 1 := by omega
            have hidx : ((i + -2 * (d : ℤ) + 2 * ((k + 1 : ℕ) : ℤ) + 1) / 2).toNat = r := by omega
            simp only [eq_true h1, hmod, hidx, show r < ys.length by omega, ↓reduceIte, ↓reduceDIte]
          · simp only [hc0, hc2, hc1, hcm1, ↓reduceIte, x, shiftBy_apply, hu,
              compactWalkTape, tapeOfBounded_apply, hkd, hkd1]
            split_ifs <;> first | omega | rfl
    have hadv : (compactBodyFlow bo B hB).Eval 0 hi (some (.inl .walkRAdv0)) yAdv p
        (gapNormalForm ys) posFin (tRec + 3) := by
      refine compactStep_const bo B hB rfl (hbd 0 (by omega) (by omega)) ?_
      refine compactStep_shift bo B hB rfl (by simpa using hbd 0 (by omega) (by omega)) ?_
      simp only [BSSShiftDir.apply_left, BSSShiftDir.delta_left]
      refine compactStep_shift bo B hB rfl (hbd 1 (by omega) (by omega)) ?_
      simp only [BSSShiftDir.apply_left, BSSShiftDir.delta_left]
      have hposEq : p + 1 + 1 = (B : ℤ) * ((k + 1 : ℕ) : ℤ) - 2 * (d : ℤ) := by
        simp only [p]; omega
      rw [hadvTape, hposEq]; exact hRec
    set y1 := tapeSet (tapeSet x (-1) (ys[r]'(by omega))) 1 0
    have hy1_1 : y1 1 = 0 := by simp [y1]
    have hy1_2 : y1 2 = 1 := by simp [y1, tapeSet_apply, hx2]
    have hxadd : x 1 + x (-1) = ys[r]'(by omega) := by rw [hx1, hxm1, add_zero]
    have hwalkTail : ∃ tTail ≤ (tRec + 3) + 5,
        (compactBodyFlow bo B hB).Eval 0 hi (some (.inl .walkR2)) y1 p
          (gapNormalForm ys) posFin tTail := by
      by_cases hbc : bo.branchCond (0 : K) 1
      · have hnot10 : ¬ bo.branchCond (1 : K) 0 := fun h10 =>
          one_ne_zero ((bo.eq_iff_branchCond_and 1 0).mpr ⟨h10, hbc⟩)
        have htoAdv : tapeSet (tapeSet (tapeSet y1 1 (y1 2 + y1 1)) 2 0) 1 0 = yAdv := by
          ext i; simp only [yAdv, y1, tapeSet_apply]; split_ifs <;> rfl
        refine ⟨(tRec + 3) + 5, by omega, ?_⟩
        refine compactStep_branch bo B hB rfl (hbd 1 (by omega) (by omega))
          (hbd 2 (by omega) (by omega)) (Or.inl ⟨by rw [hy1_1, hy1_2]; exact hbc, rfl⟩) ?_
        refine compactStep_add bo B hB rfl (hbd 1 (by omega) (by omega))
          (hbd 2 (by omega) (by omega)) (hbd 1 (by omega) (by omega)) ?_
        refine compactStep_const bo B hB rfl (hbd 2 (by omega) (by omega)) ?_
        have hc2 : ¬ bo.branchCond (tapeSet (tapeSet y1 1 (y1 2 + y1 1)) 2 0 1)
            (tapeSet (tapeSet y1 1 (y1 2 + y1 1)) 2 0 2) := by
          simp [tapeSet_apply, hy1_1, hy1_2, hnot10]
        refine compactStep_branch bo B hB rfl (hbd 1 (by omega) (by omega))
          (hbd 2 (by omega) (by omega)) (Or.inr ⟨hc2, rfl⟩) ?_
        refine compactStep_const bo B hB rfl (hbd 1 (by omega) (by omega)) ?_
        rw [htoAdv]; exact hadv
      · refine ⟨(tRec + 3) + 2, by omega, ?_⟩
        refine compactStep_branch bo B hB rfl (hbd 1 (by omega) (by omega))
          (hbd 2 (by omega) (by omega)) (Or.inr ⟨by rw [hy1_1, hy1_2]; exact hbc, rfl⟩) ?_
        exact compactStep_const bo B hB rfl (hbd 2 (by omega) (by omega)) hadv
    obtain ⟨tTail, htTail, hTail⟩ := hwalkTail
    refine ⟨tTail + 2, by omega, ?_⟩
    refine compactStep_add bo B hB rfl (hbd (-1) (by omega) (by omega))
      (hbd 1 (by omega) (by omega)) (hbd (-1) (by omega) (by omega)) ?_
    rw [hxadd]
    exact compactStep_const bo B hB rfl (hbd 1 (by omega) (by omega)) hTail

private theorem eval_compactShiftLoop {K : Type u} [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) (ys : List K) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < ys.length)
    {tW : ℕ} (hW : (compactBodyFlow bo B hB).Eval 0 ((B : ℤ) * ((ys.length : ℤ) + 1))
      (some (.inl .walkR0)) (shiftBy (-2 * ((k + 1 : ℕ) : ℤ)) (compactWalkTape B ys k 0))
      ((B : ℤ) * ((k + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ))
      (gapNormalForm ys) (compactEndPos B ys.length) tW) :
    ∀ (d : ℕ), d ≤ k + 1 →
      ∃ tS ≤ d * 12 + B + 6 + tW,
        (compactBodyFlow bo B hB).Eval 0 ((B : ℤ) * ((ys.length : ℤ) + 1))
          (some (.inl .shift0))
          (shiftBy (-2 * ((k + 1 - d : ℕ) : ℤ)) (compactShiftTape B ys k (k + 1 - d)))
          ((B : ℤ) * (k : ℤ) - 2 * ((k + 1 - d : ℕ) : ℤ))
          (gapNormalForm ys) (compactEndPos B ys.length) tS := by
  have hBZ : (20 : ℤ) ≤ (B : ℤ) := by omega
  set hi : ℤ := (B : ℤ) * ((ys.length : ℤ) + 1)
  set posFin : ℤ := compactEndPos B ys.length
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    set x := shiftBy (-2 * ((k + 1 : ℕ) : ℤ)) (compactShiftTape B ys k (k + 1))
    set p := (B : ℤ) * (k : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)
    have hbd (c : ℤ) (hc1 : 0 ≤ c) (hc2 : c ≤ (B : ℤ)) : 0 ≤ p + c ∧ p + c ≤ hi := by
      have hk1Z : (1 : ℤ) ≤ (k : ℤ) := by omega
      have hkmZ : (k : ℤ) + 1 ≤ (ys.length : ℤ) := by omega
      simp only [p, hi]; push_cast; constructor <;> nlinarith only [hBZ, hk1Z, hkmZ, hc1, hc2]
    have hx012 : x 1 = 0 ∧ x 2 = 0 ∧ x 0 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [x, shiftBy_apply, compactShiftTape, tapeOfBounded_apply]
         split_ifs <;> first | omega | rfl)
    obtain ⟨hx1, hx2, hx0⟩ := hx012
    have hshB : shiftBy ((B - 0 : ℕ) : ℤ) x =
        shiftBy (-2 * ((k + 1 : ℕ) : ℤ)) (compactWalkTape B ys k 0) := by
      ext i
      rw [shiftBy_apply, shiftBy_apply]
      simp only [Nat.sub_zero, shiftBy_apply, compactShiftTape, compactWalkTape,
        tapeOfBounded_apply]
      set u : ℤ := i + -2 * ((k + 1 : ℕ) : ℤ)
      have huB : i + (B : ℤ) + -2 * ((k + 1 : ℕ) : ℤ) = u + (B : ℤ) := by
        dsimp only [u]; omega
      rw [huB]
      have hnA : ¬ (-2 * (k : ℤ) - 1 ≤ u + (B : ℤ) ∧
          u + (B : ℤ) ≤ -2 * ((k + 1 : ℕ) : ℤ)) := by omega
      have hnW : ¬ (-2 * ((k + 1 : ℕ) : ℤ) - 1 ≤ u ∧
          u ≤ -2 * ((k + 1 : ℕ) : ℤ) - 2) := by omega
      simp only [eq_false hnA, eq_false hnW, ↓reduceIte]
      by_cases h2 : -2 * ((k + 1 : ℕ) : ℤ) + 1 ≤ u ∧ u ≤ 0
      · have h2' : (B : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) + 1 ≤ u + (B : ℤ) ∧
            u + (B : ℤ) ≤ (B : ℤ) := by omega
        have hsub : u + (B : ℤ) - (B : ℤ) = u := by omega
        have hidx : ((u + 2 * (k : ℤ) + 1) / 2).toNat =
            ((u + 2 * ((k + 1 : ℕ) : ℤ) - 1) / 2).toNat := by omega
        simp only [eq_true h2, eq_true h2', hsub, hidx, ↓reduceIte]
      · have h2' : ¬ ((B : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) + 1 ≤ u + (B : ℤ) ∧
            u + (B : ℤ) ≤ (B : ℤ)) := by omega
        simp only [eq_false h2, eq_false h2', ↓reduceIte]
        by_cases h3 : (B : ℤ) + 1 ≤ u + (B : ℤ)
        · have hsub : u + (B : ℤ) - (B : ℤ) = u := by omega
          simp only [h3, hsub, ↓reduceIte]
        · simp only [h3, ↓reduceIte]
          exact (initSimTape_apply_le_zero B (ys.drop (k + 1)) (by omega)).symm
    have hposB : p + ((B - 0 : ℕ) : ℤ) =
        (B : ℤ) * ((k + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by
      simp only [p, Nat.sub_zero]; push_cast; ring
    have hshRun := eval_compactShiftLeftB bo B hB (lo := 0) (hi := hi) false 0 (by omega) x p
      (by simpa using (hbd 0 (by omega) (by omega)).1)
      (by have := (hbd (B : ℤ) (by omega) (by omega)).2; omega)
      (by rw [hshB, hposB]; simpa using hW)
    obtain ⟨t', ht', hrun⟩ := eval_compactZeroTest bo B hB (s0 := .shift0) (c := 0)
      rfl rfl rfl rfl rfl rfl rfl hx1 hx2 false hx0 hshRun
      ⟨(hbd 1 (by omega) (by omega)).1, (hbd 2 (by omega) (by omega)).2⟩
      (hbd 0 (by omega) (by omega))
    exact ⟨t', by omega, hrun⟩
  | succ d ihd =>
    intro hd
    set j := k + 1 - (d + 1)
    have hj1 : j + 1 = k + 1 - d := by omega
    obtain ⟨tRec, htRec, hRec⟩ := ihd (by omega)
    rw [← hj1] at hRec
    set x := shiftBy (-2 * (j : ℤ)) (compactShiftTape B ys k j)
    set p := (B : ℤ) * (k : ℤ) - 2 * (j : ℤ)
    have hbd (c : ℤ) (hc1 : -1 ≤ c) (hc2 : c ≤ (B : ℤ)) : 0 ≤ p + c ∧ p + c ≤ hi := by
      have hk1Z : (1 : ℤ) ≤ (k : ℤ) := by omega
      have hj0 : (0 : ℤ) ≤ (j : ℤ) := by omega
      have hjZ : (j : ℤ) ≤ (k : ℤ) := by omega
      have hkmZ : (k : ℤ) + 1 ≤ (ys.length : ℤ) := by omega
      simp only [p, hi]; constructor <;> nlinarith only [hBZ, hk1Z, hj0, hjZ, hkmZ, hc1, hc2]
    have hx12B : x 1 = 0 ∧ x 2 = 0 ∧ x ((B : ℤ) - 1) = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [x, shiftBy_apply, compactShiftTape, tapeOfBounded_apply]
         split_ifs <;> first | omega | rfl)
    obtain ⟨hx1, hx2, hxBm1⟩ := hx12B
    have hx0 : x 0 = 1 := by
      simp only [x, shiftBy_apply, compactShiftTape, tapeOfBounded_apply]
      have h1 : -2 * (k : ℤ) - 1 ≤ 0 + -2 * (j : ℤ) ∧ 0 + -2 * (j : ℤ) ≤ -2 * (j : ℤ) := by omega
      have hm : (0 + -2 * (j : ℤ)) % 2 = 0 := by omega
      simp only [eq_true h1, hm, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
    have hxm1 : x (-1) = ys[k - j]'(by omega) := by
      simp only [x, shiftBy_apply, compactShiftTape, tapeOfBounded_apply]
      have h1 : -2 * (k : ℤ) - 1 ≤ -1 + -2 * (j : ℤ) ∧ -1 + -2 * (j : ℤ) ≤ -2 * (j : ℤ) := by
        omega
      have hm : (-1 + -2 * (j : ℤ)) % 2 = 1 := by omega
      have hidx : ((-1 + -2 * (j : ℤ) + 2 * (k : ℤ) + 1) / 2).toNat = k - j := by omega
      simp only [eq_true h1, hm, hidx, show k - j < ys.length by omega, ↓reduceIte, ↓reduceDIte]
    have hstepTape :
        shiftRight (shiftRight (tapeSet (tapeSet (tapeSet (tapeSet x ((B : ℤ) - 1)
          (ys[k - j]'(by omega))) (B : ℤ) 1) (-1) 0) 0 0)) =
        shiftBy (-2 * ((j + 1 : ℕ) : ℤ)) (compactShiftTape B ys k (j + 1)) := by
      ext i
      rw [shiftRight_apply, shiftRight_apply, shiftBy_apply]
      simp only [tapeSet_apply]
      set c : ℤ := i - 1 - 1
      have hu : c + -2 * (j : ℤ) = i + -2 * ((j + 1 : ℕ) : ℤ) := by dsimp only [c]; omega
      by_cases hc0m : c = 0 ∨ c = -1
      · rcases hc0m with h0 | hm1
        · simp only [h0, ↓reduceIte]
          unfold compactShiftTape; rw [tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
        · simp only [hm1, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]
          unfold compactShiftTape; rw [tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
      · have hc0' : c ≠ 0 := fun h => hc0m (Or.inl h)
        have hcm1' : c ≠ -1 := fun h => hc0m (Or.inr h)
        by_cases hcB : c = (B : ℤ)
        · simp only [hc0', hcm1', ↓reduceIte]; simp only [hcB, ↓reduceIte]
          unfold compactShiftTape; rw [tapeOfBounded_apply]
          have hn1 : ¬ (-2 * (k : ℤ) - 1 ≤ i + -2 * ((j + 1 : ℕ) : ℤ) ∧
              i + -2 * ((j + 1 : ℕ) : ℤ) ≤ -2 * ((j + 1 : ℕ) : ℤ)) := by omega
          have h2 : (B : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) + 1 ≤ i + -2 * ((j + 1 : ℕ) : ℤ) ∧
              i + -2 * ((j + 1 : ℕ) : ℤ) ≤ (B : ℤ) := by omega
          have hmod : (i + -2 * ((j + 1 : ℕ) : ℤ) - (B : ℤ)) % 2 = 0 := by omega
          simp only [eq_false hn1, eq_true h2, hmod, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
        · by_cases hcBm1 : c = (B : ℤ) - 1
          · simp only [hc0', hcm1', hcB, ↓reduceIte]; simp only [hcBm1, ↓reduceIte]
            unfold compactShiftTape; rw [tapeOfBounded_apply]
            have hn1 : ¬ (-2 * (k : ℤ) - 1 ≤ i + -2 * ((j + 1 : ℕ) : ℤ) ∧
                i + -2 * ((j + 1 : ℕ) : ℤ) ≤ -2 * ((j + 1 : ℕ) : ℤ)) := by omega
            have h2 : (B : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) + 1 ≤ i + -2 * ((j + 1 : ℕ) : ℤ) ∧
                i + -2 * ((j + 1 : ℕ) : ℤ) ≤ (B : ℤ) := by omega
            have hmod : (i + -2 * ((j + 1 : ℕ) : ℤ) - (B : ℤ)) % 2 = 1 := by omega
            have hidx : ((i + -2 * ((j + 1 : ℕ) : ℤ) - (B : ℤ) + 2 * (k : ℤ) + 1) / 2).toNat
                = k - j := by omega
            simp only [eq_false hn1, eq_true h2, hmod, hidx, show k - j < ys.length by omega,
              ↓reduceIte, ↓reduceDIte]
          · simp only [hc0', hcm1', hcB, hcBm1, ↓reduceIte, x, shiftBy_apply, hu,
              compactShiftTape, tapeOfBounded_apply]
            split_ifs <;> first | omega | rfl
    have hbody : (compactBodyFlow bo B hB).Eval 0 hi (some (.inl .shiftB0)) x p
        (gapNormalForm ys) posFin (tRec + 6) := by
      refine compactStep_add bo B hB rfl (hbd ((B : ℤ) - 1) (by omega) (by omega))
        (hbd (-1) (by omega) (by omega)) (hbd ((B : ℤ) - 1) (by omega) (by omega)) ?_
      rw [hxm1, hxBm1, add_zero]
      refine compactStep_const bo B hB rfl (hbd (B : ℤ) (by omega) (by omega)) ?_
      refine compactStep_const bo B hB rfl (hbd (-1) (by omega) (by omega)) ?_
      refine compactStep_const bo B hB rfl (hbd 0 (by omega) (by omega)) ?_
      refine compactStep_shift bo B hB rfl (by simpa using hbd 0 (by omega) (by omega)) ?_
      simp only [BSSShiftDir.apply_right, BSSShiftDir.delta_right]
      refine compactStep_shift bo B hB rfl (hbd (-1) (by omega) (by omega)) ?_
      simp only [BSSShiftDir.apply_right, BSSShiftDir.delta_right]
      have hposEq : p + -1 + -1 = (B : ℤ) * (k : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) := by
        simp only [p]; omega
      rw [hstepTape, hposEq]; exact hRec
    obtain ⟨t', ht', hrun⟩ := eval_compactZeroTest bo B hB (s0 := .shift0) (c := 0)
      rfl rfl rfl rfl rfl rfl rfl hx1 hx2 true hx0 hbody
      ⟨(hbd 1 (by omega) (by omega)).1, (hbd 2 (by omega) (by omega)).2⟩
      (hbd 0 (by omega) (by omega))
    exact ⟨t', by omega, hrun⟩

/-! ### Main Phase 3a Verification Theorem -/

/-- Phase 3a verification: `compactBodyFlow bo B hB` converts `initSimTape B ys` (at `pos = 0`)
into `gapNormalForm ys` (at `pos = compactEndPos B ys.length`) in `O(B * (|ys| + 1)²)` steps
within band `[0, B * (|ys| + 1)]`. -/
theorem runsTo_compactBodyFlow {K : Type u} [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (B : ℕ) (hB : 20 ≤ B) (ys : List K) :
    ∃ t ≤ (B + 30) * (ys.length + 1) * (ys.length + 1),
      (compactBodyFlow bo B hB).RunsTo (initSimTape B ys) (gapNormalForm ys)
        0 (compactEndPos B ys.length) 0 ((B : ℤ) * ((ys.length : ℤ) + 1)) t := by
  have hBZ : (20 : ℤ) ≤ (B : ℤ) := by omega
  set m := ys.length
  set hi : ℤ := (B : ℤ) * ((m : ℤ) + 1)
  set posFin : ℤ := compactEndPos B m
  have hx01 : initSimTape B ys 1 = 0 := by
    rw [initSimTape_apply_small hB ys (by omega) (by omega)]; split_ifs <;> first | omega | rfl
  have hx02 : initSimTape B ys 2 = 0 := by
    rw [initSimTape_apply_small hB ys (by omega) (by omega)]; split_ifs <;> first | omega | rfl
  -- Case 1: `m = 0` (`ys = []`)
  by_cases hm0 : m = 0
  · have hys : ys = [] := List.eq_nil_of_length_eq_zero hm0
    subst hys
    have hx03 : initSimTape B ([] : List K) 3 = 0 := by
      rw [initSimTape_apply_small hB [] (by omega) (by omega)]; simp
    have hgap0 : shiftBy ((8 - 0 : ℕ) : ℤ) (initSimTape B ([] : List K)) = gapNormalForm [] := by
      ext i; rw [shiftBy_apply, initSimTape_apply]
      have hnot : ¬ (1 ≤ i + ((8 - 0 : ℕ) : ℤ) ∧ i + ((8 - 0 : ℕ) : ℤ) ≤ (B : ℤ) * 0) := by omega
      simp only [List.length_nil, Nat.cast_zero, eq_false hnot, ↓reduceIte]
      rcases le_or_gt i 0 with hle | hgt
      · exact (gapNormalForm_apply_le_zero [] hle).symm
      · exact (gapNormalForm_apply_gt [] (by simp; omega)).symm
    have hpos0 : (0 : ℤ) + ((8 - 0 : ℕ) : ℤ) = posFin := by simp [posFin, compactEndPos, hm0]
    have hsh := eval_compactShiftLeft8 bo B hB (lo := 0) (hi := hi) (xFin := gapNormalForm [])
      (posFin := posFin) (t := 0) 0 (by decide) (initSimTape B []) 0
      (by omega) (by simp only [hi, m, List.length_nil, Nat.cast_zero]; norm_num; omega)
      (by rw [hgap0, hpos0]; exact .exit _ _)
    obtain ⟨t', ht', hrun⟩ := eval_compactZeroTest bo B hB (s0 := .init0) (c := 3)
      rfl rfl rfl rfl rfl rfl rfl hx01 hx02 false hx03 hsh
      (by simp only [hi, m, List.length_nil, Nat.cast_zero]; constructor <;> nlinarith only [hBZ])
      (by simp only [hi, m, List.length_nil, Nat.cast_zero]; constructor <;> nlinarith only [hBZ])
    refine ⟨t', ?_, ?_⟩
    · have hlen0 : (B + 30) * (m + 1) * (m + 1) = B + 30 := by rw [hm0]; simp
      omega
    · simpa [BSSFlow.runsTo_iff, compactBodyFlow] using hrun
  -- Case 2: `m ≥ 1`
  have hmPos : 1 ≤ m := by omega
  have hmain : ∀ (rem : ℕ), rem ≤ m - 1 →
      ∃ tM ≤ rem * (B + 25 * m + 42) + 12 * m + 16,
        (compactBodyFlow bo B hB).Eval 0 hi (some (.inl .main0))
          (compactTape B ys (m - rem)) ((B : ℤ) * ((m - rem : ℕ) : ℤ))
          (gapNormalForm ys) posFin tM := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      obtain ⟨tF, htF, hF⟩ := eval_compactFinWalk bo B hB ys hmPos m (le_refl m)
      have hmm : ys.length - m = 0 := by omega
      simp only [hmm, Nat.cast_zero, mul_zero, shiftBy_zero, sub_zero] at hF
      have hxmi (c : ℤ) (hc1 : 1 ≤ c) (hc2 : c ≤ 3) : compactTape B ys m c = 0 := by
        unfold compactTape; rw [tapeOfBounded_apply]
        have h1 : ¬ (-2 * (m : ℤ) - 1 ≤ c ∧ c ≤ -2) := by omega
        simp only [eq_false h1, ↓reduceIte]
        rw [initSimTape_apply_small hB (ys.drop m) (by omega) (by omega)]; simp [m]
      have hxm1 : compactTape B ys m 1 = 0 := hxmi 1 (by omega) (by omega)
      have hxm2 : compactTape B ys m 2 = 0 := hxmi 2 (by omega) (by omega)
      have hxm3 : compactTape B ys m 3 = 0 := hxmi 3 (by omega) (by omega)
      have hpreTape : shiftRight (shiftRight (compactTape B ys m)) = finalWalkTape ys 0 := by
        ext i
        rw [shiftRight_apply, shiftRight_apply]
        unfold compactTape finalWalkTape
        rw [tapeOfBounded_apply, tapeOfBounded_apply]
        have hn2 : ¬ (-2 * ((0 : ℕ) : ℤ) + 3 ≤ i ∧ i ≤ 2) := by omega
        simp only [eq_false hn2, ↓reduceIte]
        by_cases h1 : -2 * (ys.length : ℤ) + 1 ≤ i ∧ i ≤ -2 * ((0 : ℕ) : ℤ)
        · have h1' : -2 * (m : ℤ) - 1 ≤ i - 1 - 1 ∧ i - 1 - 1 ≤ -2 := by omega
          have hmod : (i - 1 - 1) % 2 = i % 2 := by omega
          have hidx : ((i - 1 - 1 + 2 * (m : ℤ) + 1) / 2).toNat =
              ((i + 2 * (ys.length : ℤ) - 1) / 2).toNat := by omega
          simp only [eq_true h1, eq_true h1', hmod, hidx, ↓reduceIte]
        · have h1' : ¬ (-2 * (m : ℤ) - 1 ≤ i - 1 - 1 ∧ i - 1 - 1 ≤ -2) := by omega
          simp only [eq_false h1, eq_false h1', ↓reduceIte]
          rw [initSimTape_apply]
          have hnot : ¬ (1 ≤ i - 1 - 1 ∧ i - 1 - 1 ≤ (B : ℤ) * ((ys.drop m).length : ℤ)) := by
            simp [m]; omega
          simp only [eq_false hnot, ↓reduceIte]
      have hmZ : (1 : ℤ) ≤ (m : ℤ) := by omega
      have hpre : (compactBodyFlow bo B hB).Eval 0 hi (some (.inl .endPre0))
          (compactTape B ys m) ((B : ℤ) * (m : ℤ)) (gapNormalForm ys) posFin (tF + 2) := by
        refine compactStep_shift bo B hB rfl
          (by simp only [hi]; constructor <;> nlinarith only [hBZ, hmZ]) ?_
        simp only [BSSShiftDir.apply_right, BSSShiftDir.delta_right]
        refine compactStep_shift bo B hB rfl
          (by simp only [hi]; constructor <;> nlinarith only [hBZ, hmZ]) ?_
        simp only [BSSShiftDir.apply_right, BSSShiftDir.delta_right]
        have hposEq : (B : ℤ) * (m : ℤ) + -1 + -1 = (B : ℤ) * (m : ℤ) - 2 := by omega
        rw [hpreTape, hposEq]; exact hF
      obtain ⟨t', ht', hrun⟩ := eval_compactZeroTest bo B hB (s0 := .main0) (c := 3)
        rfl rfl rfl rfl rfl rfl rfl hxm1 hxm2 false hxm3 hpre
        (by simp only [hi]; constructor <;> nlinarith only [hBZ, hmZ])
        (by simp only [hi]; constructor <;> nlinarith only [hBZ, hmZ])
      exact ⟨t', by omega, hrun⟩
    | succ rem ihrem =>
      intro hrem
      set k := m - (rem + 1)
      have hk1 : 1 ≤ k := by omega
      have hkm : k < m := by omega
      have hkNext : k + 1 = m - rem := by omega
      obtain ⟨tNext, htNext, hNext⟩ := ihrem (by omega)
      rw [← hkNext] at hNext
      obtain ⟨tW, htW, hW⟩ := eval_compactWalkR bo B hB ys k hk1 hkm hNext (k + 1) (le_refl _)
      simp only [Nat.sub_self] at hW
      obtain ⟨tS, htS, hS⟩ := eval_compactShiftLoop bo B hB ys k hk1 hkm hW (k + 1) (le_refl _)
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, shiftBy_zero, sub_zero] at hS
      set x := compactTape B ys k
      set p := (B : ℤ) * (k : ℤ)
      have hbd (c : ℤ) (hc1 : -1 ≤ c) (hc2 : c ≤ 5) : 0 ≤ p + c ∧ p + c ≤ hi := by
        have hk1Z : (1 : ℤ) ≤ (k : ℤ) := by omega
        have hkmZ : (k : ℤ) ≤ (m : ℤ) := by omega
        simp only [p, hi]; constructor <;> nlinarith only [hBZ, hk1Z, hkmZ, hc1, hc2]
      have hdropNe : (ys.drop k).length ≠ 0 := by simp [List.length_drop]; omega
      have hxi (c : ℤ) (hc1 : 1 ≤ c) (hc2 : c ≤ 5) : x c =
          if c = 3 ∨ c = 4 then (1 : K) else if c = 5 then ys[k]'hkm else 0 := by
        unfold x compactTape; rw [tapeOfBounded_apply]
        have hn : ¬ (-2 * (k : ℤ) - 1 ≤ c ∧ c ≤ -2) := by omega
        simp only [eq_false hn, ↓reduceIte]
        rw [initSimTape_apply_small hB (ys.drop k) (by omega) (by omega)]
        simp [show ys.length - k ≠ 0 by omega]
      have hx1 : x 1 = 0 := by rw [hxi 1 (by omega) (by omega)]; simp
      have hx2 : x 2 = 0 := by rw [hxi 2 (by omega) (by omega)]; simp
      have hx3 : x 3 = 1 := by rw [hxi 3 (by omega) (by omega)]; simp
      have hx5 : x 5 = ys[k]'hkm := by rw [hxi 5 (by omega) (by omega)]; simp
      have hxm1 : x (-1) = 0 := by
        unfold x compactTape; rw [tapeOfBounded_apply]
        have hn : ¬ (-2 * (k : ℤ) - 1 ≤ -1 ∧ (-1 : ℤ) ≤ -2) := by omega
        simp only [eq_false hn, ↓reduceIte]
        exact initSimTape_apply_le_zero B (ys.drop k) (by omega)
      have hcopyTape :
          tapeSet (tapeSet (tapeSet (tapeSet (tapeSet x (-1) (ys[k]'hkm)) 0 1) 3 0) 4 0) 5 0 =
            compactShiftTape B ys k 0 := by
        ext i
        simp only [tapeSet_apply]
        by_cases hi345 : i = 5 ∨ i = 4 ∨ i = 3
        · have hlhs : (if i = 5 then (0 : K) else if i = 4 then 0 else if i = 3 then 0 else
              if i = 0 then 1 else if i = -1 then ys[k]'hkm else x i) = 0 := by
            rcases hi345 with h | h | h <;> simp [h]
          rw [hlhs]
          unfold compactShiftTape; rw [tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
        · have hi5 : i ≠ 5 := fun h => hi345 (Or.inl h)
          have hi4 : i ≠ 4 := fun h => hi345 (Or.inr (Or.inl h))
          have hi3 : i ≠ 3 := fun h => hi345 (Or.inr (Or.inr h))
          by_cases hi0 : i = 0
          · subst hi0; simp only [hi5, hi4, hi3, ↓reduceIte]
            unfold compactShiftTape; rw [tapeOfBounded_apply]
            have h1 : -2 * (k : ℤ) - 1 ≤ 0 ∧ (0 : ℤ) ≤ -2 * ((0 : ℕ) : ℤ) := by omega
            simp only [eq_true h1, show (0 : ℤ) % 2 ≠ 1 by decide, ↓reduceIte]
          · by_cases him1 : i = -1
            · subst him1; simp only [hi5, hi4, hi3, hi0, ↓reduceIte]
              unfold compactShiftTape; rw [tapeOfBounded_apply]
              have h1 : -2 * (k : ℤ) - 1 ≤ -1 ∧ (-1 : ℤ) ≤ -2 * ((0 : ℕ) : ℤ) := by omega
              have hidx : ((-1 + 2 * (k : ℤ) + 1) / 2).toNat = k := by omega
              simp only [eq_true h1, hidx, show (-1 : ℤ) % 2 = 1 by decide,
                show k < ys.length from hkm, ↓reduceIte, ↓reduceDIte]
            · simp only [hi5, hi4, hi3, hi0, him1, ↓reduceIte, x, compactTape, compactShiftTape,
                tapeOfBounded_apply, Nat.cast_zero, mul_zero]
              have hn2 : ¬ ((B : ℤ) - 0 + 1 ≤ i ∧ i ≤ (B : ℤ)) := by omega
              simp only [eq_false hn2, ↓reduceIte]
              by_cases h1 : -2 * (k : ℤ) - 1 ≤ i ∧ i ≤ -2
              · have h1' : -2 * (k : ℤ) - 1 ≤ i ∧ i ≤ 0 := by omega
                simp only [eq_true h1, eq_true h1', ↓reduceIte]
              · have h1' : ¬ (-2 * (k : ℤ) - 1 ≤ i ∧ i ≤ 0) := by omega
                simp only [eq_false h1, eq_false h1', ↓reduceIte]
                by_cases hB1 : (B : ℤ) + 1 ≤ i
                · simp only [hB1, ↓reduceIte]
                  have heq : i = (i - (B : ℤ)) + (B : ℤ) := by omega
                  conv_lhs => rw [heq]
                  exact initSimTape_shift_drop hB ys k (by omega)
                · simp only [hB1, ↓reduceIte]
                  by_cases hpos : 1 ≤ i
                  · rw [initSimTape_apply_small hB (ys.drop k) hpos (by omega)]
                    split_ifs <;> first | omega | rfl
                  · exact initSimTape_apply_le_zero B (ys.drop k) (by omega)
      have hcopy : (compactBodyFlow bo B hB).Eval 0 hi (some (.inl .copy0)) x p
          (gapNormalForm ys) posFin (tS + 5) := by
        refine compactStep_add bo B hB rfl (hbd (-1) (by omega) (by omega))
          (hbd 5 (by omega) (by omega)) (hbd (-1) (by omega) (by omega)) ?_
        rw [hx5, hxm1, add_zero]
        refine compactStep_const bo B hB rfl (hbd 0 (by omega) (by omega)) ?_
        refine compactStep_const bo B hB rfl (hbd 3 (by omega) (by omega)) ?_
        refine compactStep_const bo B hB rfl (hbd 4 (by omega) (by omega)) ?_
        refine compactStep_const bo B hB rfl (hbd 5 (by omega) (by omega)) ?_
        rw [hcopyTape]; exact hS
      obtain ⟨t', ht', hrun⟩ := eval_compactZeroTest bo B hB (s0 := .main0) (c := 3)
        rfl rfl rfl rfl rfl rfl rfl hx1 hx2 true hx3 hcopy
        ⟨(hbd 1 (by omega) (by omega)).1, (hbd 2 (by omega) (by omega)).2⟩
        (hbd 3 (by omega) (by omega))
      refine ⟨t', ?_, hrun⟩
      have hmul : (rem + 1) * (B + 25 * m + 42) =
          rem * (B + 25 * m + 42) + (B + 25 * m + 42) := by ring
      omega
  -- Step 3: Entry `init0` -> `first0..first4` -> `shiftLeft B` -> `main0` (for `k = 1`)
  obtain ⟨tM, htM, hM⟩ := hmain (m - 1) (le_refl (m - 1))
  have hmSub : m - (m - 1) = 1 := by omega
  rw [hmSub] at hM
  simp only [Nat.cast_one, mul_one] at hM
  have hysNe : ys ≠ [] := by intro h; subst h; exact hm0 rfl
  have hx03 : initSimTape B ys 3 = 1 := by
    rw [initSimTape_apply_small hB ys (by omega) (by omega)]; simp [hysNe]
  have hx05 : initSimTape B ys 5 = ys[0]'(by omega) := by
    rw [initSimTape_apply_small hB ys (by omega) (by omega)]; simp [hysNe]
  have hx0Bm3 : initSimTape B ys ((B : ℤ) - 3) = 0 := by
    rw [initSimTape_apply_small hB ys (by omega) (by omega)]
    split_ifs <;> first | omega | rfl
  have hfirstTape :
      shiftBy ((B - 0 : ℕ) : ℤ)
        (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet (initSimTape B ys) ((B : ℤ) - 3)
          (ys[0]'(by omega))) ((B : ℤ) - 2) 1) 3 0) 4 0) 5 0) =
      compactTape B ys 1 := by
    ext i
    rw [shiftBy_apply]
    simp only [Nat.sub_zero, tapeSet_apply]
    by_cases hi345 : i + (B : ℤ) = 5 ∨ i + (B : ℤ) = 4 ∨ i + (B : ℤ) = 3
    · have hlhs : (if i + (B : ℤ) = 5 then (0 : K) else if i + (B : ℤ) = 4 then 0 else
          if i + (B : ℤ) = 3 then 0 else if i + (B : ℤ) = (B : ℤ) - 2 then 1 else
          if i + (B : ℤ) = (B : ℤ) - 3 then ys[0]'(by omega) else
            initSimTape B ys (i + (B : ℤ))) = 0 := by
        rcases hi345 with h | h | h <;> simp [h]
      rw [hlhs]
      unfold compactTape; rw [tapeOfBounded_apply]
      have hn : ¬ (-2 * ((1 : ℕ) : ℤ) - 1 ≤ i ∧ i ≤ -2) := by omega
      simp only [eq_false hn, ↓reduceIte]
      exact (initSimTape_apply_le_zero B (ys.drop 1) (by omega)).symm
    · have hi5 : i + (B : ℤ) ≠ 5 := fun h => hi345 (Or.inl h)
      have hi4 : i + (B : ℤ) ≠ 4 := fun h => hi345 (Or.inr (Or.inl h))
      have hi3 : i + (B : ℤ) ≠ 3 := fun h => hi345 (Or.inr (Or.inr h))
      by_cases him2 : i = -2
      · subst him2
        have hEq : (-2 : ℤ) + (B : ℤ) = (B : ℤ) - 2 := by omega
        simp only [hi5, hi4, hi3, ↓reduceIte]; simp only [hEq, ↓reduceIte]
        unfold compactTape; rw [tapeOfBounded_apply]; simp
      · by_cases him3 : i = -3
        · subst him3
          have hEq : (-3 : ℤ) + (B : ℤ) = (B : ℤ) - 3 := by omega
          have hne2 : (-3 : ℤ) + (B : ℤ) ≠ (B : ℤ) - 2 := by omega
          simp only [hi5, hi4, hi3, hne2, ↓reduceIte]; simp only [hEq, ↓reduceIte]
          unfold compactTape; rw [tapeOfBounded_apply]
          have h1 : -2 * ((1 : ℕ) : ℤ) - 1 ≤ -3 ∧ (-3 : ℤ) ≤ -2 := by omega
          simp only [eq_true h1, show (-3 : ℤ) % 2 = 1 by decide,
            show ((-3 + 2 * ((1 : ℕ) : ℤ) + 1) / 2).toNat = 0 by decide,
            show 0 < ys.length by omega, ↓reduceIte, ↓reduceDIte]
        · have hne2 : i + (B : ℤ) ≠ (B : ℤ) - 2 := by omega
          have hne3 : i + (B : ℤ) ≠ (B : ℤ) - 3 := by omega
          simp only [hi5, hi4, hi3, hne2, hne3, ↓reduceIte]
          unfold compactTape; rw [tapeOfBounded_apply]
          have hn : ¬ (-2 * ((1 : ℕ) : ℤ) - 1 ≤ i ∧ i ≤ -2) := by omega
          simp only [eq_false hn, ↓reduceIte]
          by_cases hpos : 1 ≤ i
          · simpa using initSimTape_shift_drop hB ys 0 hpos
          · rw [initSimTape_apply_le_zero B (ys.drop 1) (by omega)]
            by_cases hposB : 1 ≤ i + (B : ℤ)
            · rw [initSimTape_apply_small hB ys hposB (by omega)]
              split_ifs <;> first | omega | rfl
            · exact initSimTape_apply_le_zero B ys (by omega)
  have hmZ : (1 : ℤ) ≤ (m : ℤ) := by omega
  have hbd0 (c : ℤ) (hc1 : 0 ≤ c) (hc2 : c ≤ (B : ℤ)) : 0 ≤ (0 : ℤ) + c ∧ (0 : ℤ) + c ≤ hi := by
    simp only [hi]; constructor <;> nlinarith only [hBZ, hmZ, hc1, hc2]
  have hshB := eval_compactShiftLeftB bo B hB (lo := 0) (hi := hi) true 0 (by omega)
    (tapeSet (tapeSet (tapeSet (tapeSet (tapeSet (initSimTape B ys) ((B : ℤ) - 3)
      (ys[0]'(by omega))) ((B : ℤ) - 2) 1) 3 0) 4 0) 5 0) 0
    (by omega) (by have := (hbd0 (B : ℤ) (by omega) (by omega)).2; omega)
    (by rw [hfirstTape, show (0 : ℤ) + ((B - 0 : ℕ) : ℤ) = (B : ℤ) by omega]; simpa using hM)
  have hfirst : (compactBodyFlow bo B hB).Eval 0 hi (some (.inl .first0)) (initSimTape B ys) 0
      (gapNormalForm ys) posFin ((tM + (B - 0)) + 5) := by
    refine compactStep_add bo B hB rfl (hbd0 ((B : ℤ) - 3) (by omega) (by omega))
      (hbd0 5 (by omega) (by omega)) (hbd0 ((B : ℤ) - 3) (by omega) (by omega)) ?_
    rw [hx05, hx0Bm3, add_zero]
    refine compactStep_const bo B hB rfl (hbd0 ((B : ℤ) - 2) (by omega) (by omega)) ?_
    refine compactStep_const bo B hB rfl (hbd0 3 (by omega) (by omega)) ?_
    refine compactStep_const bo B hB rfl (hbd0 4 (by omega) (by omega)) ?_
    exact compactStep_const bo B hB rfl (hbd0 5 (by omega) (by omega)) hshB
  obtain ⟨t', ht', hrun⟩ := eval_compactZeroTest bo B hB (s0 := .init0) (c := 3)
    rfl rfl rfl rfl rfl rfl rfl hx01 hx02 true hx03 hfirst
    ⟨(hbd0 1 (by omega) (by omega)).1, (hbd0 2 (by omega) (by omega)).2⟩
    (hbd0 3 (by omega) (by omega))
  refine ⟨t', ?_, ?_⟩
  · have h1 : (m - 1) * (B + 25 * m + 42) ≤ m * (B + 25 * m + 42) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : B * (m + 1) ≤ B * ((m + 1) * (m + 1)) :=
      Nat.mul_le_mul_left B (by nlinarith only [hmPos])
    have h3 : (B + 30) * (m + 1) * (m + 1) = B * ((m + 1) * (m + 1)) + 30 * ((m + 1) * (m + 1)) :=
      by ring
    have hlin : (m - 1) * (B + 25 * m + 42) + 12 * m + 16 + B + 11 ≤
        (B + 30) * (m + 1) * (m + 1) := by nlinarith only [h1, h2, h3]
    omega
  · simpa [BSSFlow.runsTo_iff, compactBodyFlow] using hrun

end CompactFlow

end Papers.arxiv_2502_12939
