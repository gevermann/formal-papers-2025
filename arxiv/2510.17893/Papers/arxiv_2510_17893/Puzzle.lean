module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Liu, Vadim Ponomarenko, "A Closed Form
   for the Pulsar Sequence", arXiv:2510.17893 (v1), https://arxiv.org/abs/2510.17893. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pulsar Puzzles, Spiral Pieces, and Circled Entry Bounds

Formalization of the foundational Pulsar puzzle grid, the interlocked spiral of circled (Dual) and
uncircled (Pulsar) pieces, row/column uncircled counts, and boundary bounds for Pulsar puzzles
from Liu and Ponomarenko (`arXiv:2510.17893v1`, Section "Introduction").

## Main declarations

- `Papers.arxiv_2510_17893.rotCW` / `rotCCW`: `90°` clockwise spiral embedding of an
  `(m + 1) × (m + 1)` grid into the lower-right `(m + 1) × (m + 1)` subgrid of `(m + 2) × (m + 2)`.
- `Papers.arxiv_2510_17893.isCircled`: boolean indicator for the circled spiral cells of an
  `N × N` Pulsar puzzle.
- `Papers.arxiv_2510_17893.IsPulsarPuzzle`: the Pulsar puzzle condition on a `LatinSquare (Fin N)`
  requiring every digit in a circled cell to equal the total count of circled cells with that digit.
- `Papers.arxiv_2510_17893.HasTieredEntries`: row/column tiering property separating uncircled and
  circled entries by `rowUncircledCount` and `colUncircledCount`.
- `Papers.arxiv_2510_17893.dualCell` / `pulsarCell`: `0`-indexed grid coordinates of the `b`-th
  cell in the `a`-th Dual piece and the `a`-th Pulsar piece of an `(n + 1) × (n + 1)` grid.

## Source correspondence

Section "Introduction" (`main.tex`, lines 120–600):
- Pulsar puzzle definition (line 122): `isCircled`, `circledCount`, `IsPulsarPuzzle`.
- Spiral pieces and `90°` clockwise rotation (lines 251–335, 668): `rotCW`, `rotCCW`, `dualCell`,
  `pulsarCell`.
- Boundary values and entry bounds (lines 245, 596): `IsPulsarPuzzle.circledCount_eq`,
  `IsPulsarPuzzle.corner_values`, `IsPulsarPuzzle.inner_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_17893

/-! ### `90°` Clockwise Spiral Rotation and Circled Cells -/

/-- Embeds an `(m + 1) × (m + 1)` grid into `{1, ..., m + 1} × {1, ..., m + 1}` inside an
`(m + 2) × (m + 2)` grid via a `90°` clockwise rotation `(r', c') ↦ (c' + 1, m + 1 - r')`. -/
@[expose] def rotCW (m : ℕ) (p : Fin (m + 1) × Fin (m + 1)) : Fin (m + 2) × Fin (m + 2) :=
  (⟨p.2.val + 1, by omega⟩, ⟨m + 1 - p.1.val, by omega⟩)

/-- Inverse of `rotCW m` on cells `(r, c)` with `1 ≤ r.val` and `1 ≤ c.val`. -/
@[expose] def rotCCW (m : ℕ) (r c : Fin (m + 2)) (hr : 1 ≤ r.val) (hc : 1 ≤ c.val) :
    Fin (m + 1) × Fin (m + 1) :=
  (⟨m + 1 - c.val, by omega⟩, ⟨r.val - 1, by omega⟩)

@[simp]
lemma rotCW_fst_val (m : ℕ) (p : Fin (m + 1) × Fin (m + 1)) :
    (rotCW m p).1.val = p.2.val + 1 := rfl

@[simp]
lemma rotCW_snd_val (m : ℕ) (p : Fin (m + 1) × Fin (m + 1)) :
    (rotCW m p).2.val = m + 1 - p.1.val := rfl

lemma rotCW_injective (m : ℕ) : Function.Injective (rotCW m) := by
  intro p₁ p₂ h
  rcases p₁ with ⟨r₁, c₁⟩
  rcases p₂ with ⟨r₂, c₂⟩
  have h1 : c₁.val + 1 = c₂.val + 1 := congrArg (fun q ↦ q.1.val) h
  have h2 : m + 1 - r₁.val = m + 1 - r₂.val := congrArg (fun q ↦ q.2.val) h
  have hr₁ := r₁.isLt
  have hr₂ := r₂.isLt
  have hr_eq : r₁.val = r₂.val := by omega
  have hc_eq : c₁.val = c₂.val := by omega
  exact Prod.ext (Fin.ext hr_eq) (Fin.ext hc_eq)

@[simp]
lemma rotCCW_rotCW (m : ℕ) (p : Fin (m + 1) × Fin (m + 1)) :
    rotCCW m (rotCW m p).1 (rotCW m p).2 (by simp [rotCW]) (by simp [rotCW]; omega) = p := by
  rcases p with ⟨r', c'⟩
  have hr' := r'.isLt
  ext
  · simp [rotCCW, rotCW]; omega
  · simp [rotCCW, rotCW]

@[simp]
lemma rotCW_rotCCW (m : ℕ) (r c : Fin (m + 2)) (hr : 1 ≤ r.val) (hc : 1 ≤ c.val) :
    rotCW m (rotCCW m r c hr hc) = (r, c) := by
  have hcLt := c.isLt
  ext <;> simp [rotCW, rotCCW] <;> omega

/-- Indicator of whether cell `(r, c)` in an `N × N` grid belongs to the circled spiral. -/
@[expose] def isCircled : (N : ℕ) → Fin N → Fin N → Bool
  | 0, r, _ => Fin.elim0 r
  | 1, _, _ => true
  | m + 2, r, c =>
    if hr : r.val = 0 then true
    else if hc : c.val = 0 then false
    else
      let p := rotCCW m r c (by omega) (by omega)
      isCircled (m + 1) p.1 p.2

@[simp]
lemma isCircled_one (r c : Fin 1) : isCircled 1 r c = true := rfl

lemma isCircled_zero_row (m : ℕ) (c : Fin (m + 2)) :
    isCircled (m + 2) ⟨0, Nat.zero_lt_succ _⟩ c = true := rfl

lemma isCircled_zero_row_of_pos (N : ℕ) (hN : 1 ≤ N) (c : Fin N) :
    isCircled N ⟨0, by omega⟩ c = true := by
  cases N with
  | zero => omega
  | succ n => cases n <;> rfl

lemma isCircled_zero_col (m : ℕ) (r : Fin (m + 2)) (hr : 1 ≤ r.val) :
    isCircled (m + 2) r ⟨0, Nat.zero_lt_succ _⟩ = false := by
  have hr0 : r.val ≠ 0 := by omega
  simp [isCircled, hr0]

@[simp]
lemma isCircled_rotCW (m : ℕ) (p : Fin (m + 1) × Fin (m + 1)) :
    isCircled (m + 2) (rotCW m p).1 (rotCW m p).2 = isCircled (m + 1) p.1 p.2 := by
  have hr0 : (rotCW m p).1.val ≠ 0 := by simp [rotCW]
  have hc0 : (rotCW m p).2.val ≠ 0 := by simp [rotCW]; omega
  simp only [isCircled, hr0, hc0, ↓reduceDIte, rotCCW_rotCW]

lemma isCircled_last_col (N : ℕ) (hN : 1 ≤ N) (r : Fin N) :
    isCircled N r ⟨N - 1, by omega⟩ = true := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      by_cases hr : r.val = 0
      · have hr' : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr
        subst hr'
        exact isCircled_zero_row m _
      · have hrot : (r, (⟨m + 1, by omega⟩ : Fin (m + 2))) =
            rotCW m (⟨0, Nat.zero_lt_succ _⟩, ⟨r.val - 1, by omega⟩) := by
          ext
          · simp [rotCW]; omega
          · simp [rotCW]
        have h1 : (rotCW m (⟨0, Nat.zero_lt_succ _⟩, ⟨r.val - 1, by omega⟩)).1 = r :=
          (congrArg Prod.fst hrot).symm
        have h2 : (rotCW m (⟨0, Nat.zero_lt_succ _⟩, ⟨r.val - 1, by omega⟩)).2 =
            (⟨m + 1, by omega⟩ : Fin (m + 2)) :=
          (congrArg Prod.snd hrot).symm
        have hcirc := isCircled_rotCW m (⟨0, Nat.zero_lt_succ _⟩, ⟨r.val - 1, by omega⟩)
        rw [h1, h2] at hcirc
        exact hcirc.trans (isCircled_zero_row_of_pos (m + 1) (by omega) _)

lemma isCircled_last_row (m : ℕ) (c : Fin (m + 2)) (hc : 1 ≤ c.val) :
    isCircled (m + 2) ⟨m + 1, by omega⟩ c = true := by
  have hrot : ((⟨m + 1, by omega⟩ : Fin (m + 2)), c) =
      rotCW m (⟨m + 1 - c.val, by omega⟩, ⟨m, by omega⟩) := by
    ext
    · simp [rotCW]
    · simp [rotCW]; omega
  have h1 : (rotCW m (⟨m + 1 - c.val, by omega⟩, ⟨m, by omega⟩)).1 =
      (⟨m + 1, by omega⟩ : Fin (m + 2)) := (congrArg Prod.fst hrot).symm
  have h2 : (rotCW m (⟨m + 1 - c.val, by omega⟩, ⟨m, by omega⟩)).2 = c :=
    (congrArg Prod.snd hrot).symm
  have hcirc := isCircled_rotCW m (⟨m + 1 - c.val, by omega⟩, ⟨m, by omega⟩)
  rw [h1, h2] at hcirc
  exact hcirc.trans (isCircled_last_col (m + 1) (by omega) _)

/-- Total number of circled cells in an `N × N` Pulsar grid is `N * (N + 1) / 2`. -/
theorem card_isCircled (N : ℕ) :
    (Finset.univ.filter (fun p : Fin N × Fin N ↦ isCircled N p.1 p.2 = true)).card =
      N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      let S := Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) ↦
        isCircled (m + 2) p.1 p.2 = true)
      let S₀ := Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) ↦
        isCircled (m + 2) p.1 p.2 = true ∧ p.1.val = 0)
      let S₁ := Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) ↦
        isCircled (m + 2) p.1 p.2 = true ∧ p.1.val ≠ 0)
      have hdisj : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp0 hp1
        exact hp1.2 hp0.2
      have hunion : S₀ ∪ S₁ = S := by
        ext p
        simp only [S, S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : p.1.val = 0 <;> simp [h]
      have hpart : S.card = S₀.card + S₁.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hS₀ : S₀ =
          Finset.univ.image
            (fun c : Fin (m + 2) ↦ ((⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)), c)) := by
        ext ⟨r, c⟩
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨_, hr0⟩
          exact ⟨c, Fin.ext hr0.symm, rfl⟩
        · rintro ⟨c', rfl, rfl⟩
          exact ⟨rfl, rfl⟩
      have hS₀_card : S₀.card = m + 2 := by
        rw [hS₀, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_fin]
      let P_prev := Finset.univ.filter (fun q : Fin (m + 1) × Fin (m + 1) ↦
        isCircled (m + 1) q.1 q.2 = true)
      have hS₁ : S₁ = P_prev.image (rotCW m) := by
        ext ⟨r, c⟩
        simp only [S₁, P_prev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hcirc, hr0⟩
          have hc0 : c.val ≠ 0 := by
            intro hc0
            have hc' : c = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc0
            subst hc'
            rw [isCircled_zero_col m r (by omega)] at hcirc
            exact Bool.false_ne_true hcirc
          let q := rotCCW m r c (by omega) (by omega)
          have hrot : rotCW m q = (r, c) := rotCW_rotCCW m r c (by omega) (by omega)
          have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
          have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
          refine ⟨q, ?_, hrot⟩
          rw [← isCircled_rotCW m q, h1, h2]
          exact hcirc
        · rintro ⟨q, hq, hrot⟩
          have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
          have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
          rw [← h1, ← h2, isCircled_rotCW]
          exact ⟨hq, by simp [rotCW]⟩
      have hS₁_card : S₁.card = (m + 1) * (m + 2) / 2 := by
        rw [hS₁, Finset.card_image_of_injective _ (rotCW_injective m)]
        exact ih
      change S.card = (m + 2) * (m + 3) / 2
      rw [hpart, hS₀_card, hS₁_card]
      have hmul : (m + 2) * (m + 3) = (m + 1) * (m + 2) + (m + 2) * 2 := by ring
      rw [hmul, Nat.add_mul_div_right _ _ (by omega)]
      omega

/-! ### Row and Column Uncircled Counts -/

/-- Number of uncircled cells in row `r` of an `N × N` Pulsar grid. -/
@[expose] def rowUncircledCount (N : ℕ) (r : Fin N) : ℕ :=
  (Finset.univ.filter (fun c : Fin N ↦ isCircled N r c = false)).card

/-- Number of uncircled cells in column `c` of an `N × N` Pulsar grid. -/
@[expose] def colUncircledCount (N : ℕ) (c : Fin N) : ℕ :=
  (Finset.univ.filter (fun r : Fin N ↦ isCircled N r c = false)).card

lemma rowUncircledCount_zero (m : ℕ) :
    rowUncircledCount (m + 2) ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
  simp only [rowUncircledCount, Finset.card_eq_zero]
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCircled_zero_row, Bool.true_eq_false,
    Finset.notMem_empty]

lemma rowUncircledCount_succ (m : ℕ) (r' : Fin (m + 1)) :
    rowUncircledCount (m + 2) ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ =
      1 + colUncircledCount (m + 1) r' := by
  let S := Finset.univ.filter (fun c : Fin (m + 2) ↦
    isCircled (m + 2) ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ c = false)
  let S_prev := Finset.univ.filter (fun i : Fin (m + 1) ↦
    isCircled (m + 1) i r' = false)
  have hS : S = insert (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2))
      (S_prev.image (fun i : Fin (m + 1) ↦ (⟨m + 1 - i.val, by omega⟩ : Fin (m + 2)))) := by
    ext c
    simp only [S, S_prev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro hcirc
      by_cases hc0 : c.val = 0
      · left; exact Fin.ext hc0
      · right
        let i : Fin (m + 1) := ⟨m + 1 - c.val, by omega⟩
        have hrot : ((⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ : Fin (m + 2)), c) =
            rotCW m (i, r') := by
          ext <;> simp [rotCW, i]; omega
        have h1 : (⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ : Fin (m + 2)) = (rotCW m (i, r')).1 :=
          congrArg Prod.fst hrot
        have h2 : c = (rotCW m (i, r')).2 := congrArg Prod.snd hrot
        rw [h1, h2, isCircled_rotCW] at hcirc
        exact ⟨i, hcirc, Fin.ext (by simp [i]; omega)⟩
    · rintro (rfl | ⟨i, hcirc, rfl⟩)
      · exact isCircled_zero_col m _ (by simp)
      · have hiLt := i.isLt
        have hrot : ((⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ : Fin (m + 2)),
            ⟨m + 1 - i.val, by omega⟩) = rotCW m (i, r') := by
          ext
          · simp [rotCW]
          · simp [rotCW]
        have h1 : (⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ : Fin (m + 2)) = (rotCW m (i, r')).1 :=
          congrArg Prod.fst hrot
        have h2 : (⟨m + 1 - i.val, by omega⟩ : Fin (m + 2)) = (rotCW m (i, r')).2 :=
          congrArg Prod.snd hrot
        rw [h1, h2, isCircled_rotCW]
        exact hcirc
  have hnot_mem : (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)) ∉
      S_prev.image (fun i : Fin (m + 1) ↦ (⟨m + 1 - i.val, by omega⟩ : Fin (m + 2))) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i _ h
    have hi := i.isLt
    have : m + 1 - i.val = 0 := congrArg Fin.val h
    omega
  change S.card = 1 + S_prev.card
  rw [hS, Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective]
  · omega
  · intro i₁ i₂ h
    have hi1 := i₁.isLt
    have hi2 := i₂.isLt
    have : m + 1 - i₁.val = m + 1 - i₂.val := congrArg Fin.val h
    ext; omega

lemma colUncircledCount_zero (m : ℕ) :
    colUncircledCount (m + 2) ⟨0, Nat.zero_lt_succ _⟩ = m + 1 := by
  let S := Finset.univ.filter (fun r : Fin (m + 2) ↦
    isCircled (m + 2) r ⟨0, Nat.zero_lt_succ _⟩ = false)
  have hS : S =
      Finset.univ.image
        (fun r' : Fin (m + 1) ↦ (⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ : Fin (m + 2))) := by
    ext r
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hcirc
      have hr0 : r.val ≠ 0 := by
        intro hr0
        have hr' : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr0
        subst hr'
        rw [isCircled_zero_row] at hcirc
        exact Bool.false_ne_true hcirc.symm
      have hrLt := r.isLt
      exact ⟨⟨r.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    · rintro ⟨r', rfl⟩
      exact isCircled_zero_col m _ (by simp)
  change S.card = m + 1
  rw [hS, Finset.card_image_of_injective, Finset.card_fin]
  intro r₁ r₂ h
  have : r₁.val + 1 = r₂.val + 1 := congrArg Fin.val h
  ext; omega

lemma colUncircledCount_succ (m : ℕ) (c' : Fin (m + 1)) :
    colUncircledCount (m + 2) ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ =
      rowUncircledCount (m + 1) ⟨m - c'.val, by omega⟩ := by
  let S := Finset.univ.filter (fun r : Fin (m + 2) ↦
    isCircled (m + 2) r ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ = false)
  let S_prev := Finset.univ.filter (fun j : Fin (m + 1) ↦
    isCircled (m + 1) ⟨m - c'.val, by omega⟩ j = false)
  have hS : S = S_prev.image
      (fun j : Fin (m + 1) ↦ (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m + 2))) := by
    ext r
    simp only [S, S_prev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hcirc
      have hr0 : r.val ≠ 0 := by
        intro hr0
        have hr' : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr0
        subst hr'
        rw [isCircled_zero_row] at hcirc
        exact Bool.false_ne_true hcirc.symm
      have hrLt := r.isLt
      let j : Fin (m + 1) := ⟨r.val - 1, by omega⟩
      have hrot : (r, (⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ : Fin (m + 2))) =
          rotCW m (⟨m - c'.val, by omega⟩, j) := by
        ext <;> simp [rotCW, j] <;> omega
      have h1 : r = (rotCW m (⟨m - c'.val, by omega⟩, j)).1 := congrArg Prod.fst hrot
      have h2 : (⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ : Fin (m + 2)) =
          (rotCW m (⟨m - c'.val, by omega⟩, j)).2 := congrArg Prod.snd hrot
      rw [h1, h2, isCircled_rotCW] at hcirc
      exact ⟨j, hcirc, Fin.ext (by simp [j]; omega)⟩
    · rintro ⟨j, hcirc, rfl⟩
      have hjLt := j.isLt
      have hrot : ((⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m + 2)),
          ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩) =
          rotCW m (⟨m - c'.val, by omega⟩, j) := by
        ext
        · simp [rotCW]
        · simp [rotCW]; omega
      have h1 : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m + 2)) =
          (rotCW m (⟨m - c'.val, by omega⟩, j)).1 := congrArg Prod.fst hrot
      have h2 : (⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ : Fin (m + 2)) =
          (rotCW m (⟨m - c'.val, by omega⟩, j)).2 := congrArg Prod.snd hrot
      rw [h1, h2, isCircled_rotCW]
      exact hcirc
  change S.card = S_prev.card
  rw [hS, Finset.card_image_of_injective]
  intro j₁ j₂ h
  have : j₁.val + 1 = j₂.val + 1 := congrArg Fin.val h
  ext; omega

lemma rowUncircledCount_lt (N : ℕ) (hN : 1 ≤ N) (r : Fin N) :
    rowUncircledCount N r < N := by
  have hsub : Finset.univ.filter (fun c : Fin N ↦ isCircled N r c = false) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    have hmem : (⟨N - 1, by omega⟩ : Fin N) ∈
        Finset.univ.filter (fun c : Fin N ↦ isCircled N r c = false) := by
      rw [heq]; exact Finset.mem_univ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [isCircled_last_col N hN r] at hmem
    exact Bool.false_ne_true hmem.symm
  have := Finset.card_lt_card hsub
  simpa [rowUncircledCount] using this

lemma colUncircledCount_lt (N : ℕ) (hN : 1 ≤ N) (c : Fin N) :
    colUncircledCount N c < N := by
  have hsub : Finset.univ.filter (fun r : Fin N ↦ isCircled N r c = false) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    have hmem : (⟨0, by omega⟩ : Fin N) ∈
        Finset.univ.filter (fun r : Fin N ↦ isCircled N r c = false) := by
      rw [heq]; exact Finset.mem_univ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [isCircled_zero_row_of_pos N hN c] at hmem
    exact Bool.false_ne_true hmem.symm
  have := Finset.card_lt_card hsub
  simpa [colUncircledCount] using this

lemma uncircledCount_bijective (N : ℕ) (hN : 1 ≤ N) :
    Function.Bijective (fun r : Fin N ↦ (⟨rowUncircledCount N r,
      rowUncircledCount_lt N hN r⟩ : Fin N)) ∧
    Function.Bijective (fun c : Fin N ↦ (⟨colUncircledCount N c,
      colUncircledCount_lt N hN c⟩ : Fin N)) := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hsub1 : ∀ a b : Fin 1, a = b := fun a b ↦
        Fin.ext (by have := a.isLt; have := b.isLt; omega)
      refine ⟨⟨fun a b _ ↦ hsub1 a b, fun a ↦ ⟨a, hsub1 _ a⟩⟩,
        ⟨fun a b _ ↦ hsub1 a b, fun a ↦ ⟨a, hsub1 _ a⟩⟩⟩
    | succ m =>
      obtain ⟨ih_row, ih_col⟩ := ih (by omega)
      have hinj_row : Function.Injective (fun r : Fin (m + 2) ↦
          (⟨rowUncircledCount (m + 2) r,
            rowUncircledCount_lt (m + 2) (by omega) r⟩ : Fin (m + 2))) := by
        intro r₁ r₂ h
        have hv : rowUncircledCount (m + 2) r₁ = rowUncircledCount (m + 2) r₂ :=
          congrArg Fin.val h
        by_cases h1 : r₁.val = 0 <;> by_cases h2 : r₂.val = 0
        · exact Fin.ext (h1.trans h2.symm)
        · let r₂' : Fin (m + 1) := ⟨r₂.val - 1, by omega⟩
          have hr1 : r₁ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h1
          have hr2 : r₂ = ⟨r₂'.val + 1, by omega⟩ := Fin.ext (by simp [r₂']; omega)
          rw [hr1, hr2, rowUncircledCount_zero, rowUncircledCount_succ] at hv
          omega
        · let r₁' : Fin (m + 1) := ⟨r₁.val - 1, by omega⟩
          have hr1 : r₁ = ⟨r₁'.val + 1, by omega⟩ := Fin.ext (by simp [r₁']; omega)
          have hr2 : r₂ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h2
          rw [hr1, hr2, rowUncircledCount_zero, rowUncircledCount_succ] at hv
          omega
        · let r₁' : Fin (m + 1) := ⟨r₁.val - 1, by omega⟩
          let r₂' : Fin (m + 1) := ⟨r₂.val - 1, by omega⟩
          have hr1 : r₁ = ⟨r₁'.val + 1, by omega⟩ := Fin.ext (by simp [r₁']; omega)
          have hr2 : r₂ = ⟨r₂'.val + 1, by omega⟩ := Fin.ext (by simp [r₂']; omega)
          rw [hr1, hr2, rowUncircledCount_succ, rowUncircledCount_succ] at hv
          have heq' : r₁' = r₂' := ih_col.1 (Fin.ext (by dsimp only; omega))
          have : r₁'.val = r₂'.val := congrArg Fin.val heq'
          ext; simp [r₁', r₂'] at this; omega
      have hinj_col : Function.Injective (fun c : Fin (m + 2) ↦
          (⟨colUncircledCount (m + 2) c,
            colUncircledCount_lt (m + 2) (by omega) c⟩ : Fin (m + 2))) := by
        intro c₁ c₂ h
        have hv : colUncircledCount (m + 2) c₁ = colUncircledCount (m + 2) c₂ :=
          congrArg Fin.val h
        by_cases h1 : c₁.val = 0 <;> by_cases h2 : c₂.val = 0
        · exact Fin.ext (h1.trans h2.symm)
        · let c₂' : Fin (m + 1) := ⟨c₂.val - 1, by omega⟩
          have hc1 : c₁ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h1
          have hc2 : c₂ = ⟨c₂'.val + 1, by omega⟩ := Fin.ext (by simp [c₂']; omega)
          rw [hc1, hc2, colUncircledCount_zero, colUncircledCount_succ] at hv
          have hlt := rowUncircledCount_lt (m + 1) (by omega) ⟨m - c₂'.val, by omega⟩
          omega
        · let c₁' : Fin (m + 1) := ⟨c₁.val - 1, by omega⟩
          have hc1 : c₁ = ⟨c₁'.val + 1, by omega⟩ := Fin.ext (by simp [c₁']; omega)
          have hc2 : c₂ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h2
          rw [hc1, hc2, colUncircledCount_zero, colUncircledCount_succ] at hv
          have hlt := rowUncircledCount_lt (m + 1) (by omega) ⟨m - c₁'.val, by omega⟩
          omega
        · let c₁' : Fin (m + 1) := ⟨c₁.val - 1, by omega⟩
          let c₂' : Fin (m + 1) := ⟨c₂.val - 1, by omega⟩
          have hc1 : c₁ = ⟨c₁'.val + 1, by omega⟩ := Fin.ext (by simp [c₁']; omega)
          have hc2 : c₂ = ⟨c₂'.val + 1, by omega⟩ := Fin.ext (by simp [c₂']; omega)
          rw [hc1, hc2, colUncircledCount_succ, colUncircledCount_succ] at hv
          have hc1Lt := c₁'.isLt
          have hc2Lt := c₂'.isLt
          have heq' := ih_row.1 (Fin.ext hv)
          have : m - c₁'.val = m - c₂'.val := congrArg Fin.val heq'
          ext; simp [c₁', c₂'] at this; omega
      exact ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_row, rfl⟩,
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_col, rfl⟩⟩

/-! ### Pulsar Puzzle Predicate and Digit Counts -/

/-- Number of circled cells in `L` containing the symbol `v : Fin N`. -/
@[expose] def circledCount {N : ℕ} (L : LatinSquare (Fin N)) (v : Fin N) : ℕ :=
  (Finset.univ.filter (fun p : Fin N × Fin N ↦ isCircled N p.1 p.2 = true ∧ L p.1 p.2 = v)).card

/-- A `LatinSquare (Fin N)` (encoding entries `1, ..., N` as `x.val + 1`) is a Pulsar puzzle when
every circled cell `(r, c)` contains a digit equal to the total number of circled cells bearing that
digit. -/
@[expose] def IsPulsarPuzzle {N : ℕ} (L : LatinSquare (Fin N)) : Prop :=
  ∀ r c : Fin N, isCircled N r c = true → circledCount L (L r c) = (L r c).val + 1

/-- In every row and column of `L`, uncircled entries are strictly smaller than the row/column
uncircled count and circled entries are at least the row/column uncircled count. -/
@[expose] def HasTieredEntries {N : ℕ} (L : LatinSquare (Fin N)) : Prop :=
  ∀ r c : Fin N,
    (isCircled N r c = false →
      (L r c).val < rowUncircledCount N r ∧ (L r c).val < colUncircledCount N c) ∧
    (isCircled N r c = true →
      rowUncircledCount N r ≤ (L r c).val ∧ colUncircledCount N c ≤ (L r c).val)

lemma sum_circledCount {N : ℕ} (L : LatinSquare (Fin N)) :
    ∑ v : Fin N, circledCount L v = N * (N + 1) / 2 := by
  let S := Finset.univ.filter (fun p : Fin N × Fin N ↦ isCircled N p.1 p.2 = true)
  have hbi : Finset.univ.biUnion (fun v : Fin N ↦
      Finset.univ.filter
        (fun p : Fin N × Fin N ↦ isCircled N p.1 p.2 = true ∧ L p.1 p.2 = v)) = S := by
    ext p
    simp [S]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) (fun v : Fin N ↦
      Finset.univ.filter (fun p : Fin N × Fin N ↦ isCircled N p.1 p.2 = true ∧ L p.1 p.2 = v)) := by
    intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact huv (hp1.2.symm.trans hp2.2)
  have hfiber : ∑ v : Fin N, circledCount L v = S.card := by
    rw [← hbi, Finset.card_biUnion hdisj]
    rfl
  rw [hfiber, card_isCircled]

lemma sum_fin_val_succ (N : ℕ) :
    ∑ v : Fin N, (v.val + 1) = N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have hmul : (n + 1) * (n + 2) = n * (n + 1) + (n + 1) * 2 := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (by omega)]

/-- In any Pulsar puzzle of size `N`, every digit `v.val + 1` appears in exact `v.val + 1` circled
cells. -/
theorem IsPulsarPuzzle.circledCount_eq {N : ℕ} {L : LatinSquare (Fin N)}
    (hL : IsPulsarPuzzle L) (v : Fin N) :
    circledCount L v = v.val + 1 := by
  have hle : ∀ u ∈ (Finset.univ : Finset (Fin N)), circledCount L u ≤ u.val + 1 := by
    intro u _
    by_cases h0 : circledCount L u = 0
    · omega
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [← hp.2, hL p.1 p.2 hp.1]
  have hsum : ∑ u ∈ (Finset.univ : Finset (Fin N)), circledCount L u =
      ∑ u ∈ (Finset.univ : Finset (Fin N)), (u.val + 1) := by
    rw [sum_circledCount, sum_fin_val_succ]
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum v (Finset.mem_univ v)

/-! ### Spiral Piece Coordinates (`dualCell` and `pulsarCell`) -/

/-- `0`-indexed grid coordinates of the `b`-th cell in the `a`-th Dual piece of an
`(n + 1) × (n + 1)` puzzle (`1 ≤ b ≤ a ≤ n + 1`). -/
@[expose] def dualCell : (n a b : ℕ) → Fin (n + 1) × Fin (n + 1)
  | 0, _, _ => (⟨0, Nat.zero_lt_succ 0⟩, ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, a, b =>
    if a = m + 2 then
      (⟨0, Nat.zero_lt_succ _⟩, ⟨(m + 2 - b) % (m + 2), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩)
    else rotCW m (dualCell m a b)

/-- `0`-indexed grid coordinates of the `b`-th cell in the `a`-th Pulsar piece of an
`(n + 1) × (n + 1)` puzzle (`1 ≤ b ≤ a ≤ n`). -/
@[expose] def pulsarCell : (n a b : ℕ) → Fin (n + 1) × Fin (n + 1)
  | 0, _, _ => (⟨0, Nat.zero_lt_succ 0⟩, ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, a, b =>
    if a = m + 1 then
      (⟨b % (m + 2), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩, ⟨0, Nat.zero_lt_succ _⟩)
    else rotCW m (pulsarCell m a b)

@[simp]
lemma dualCell_succ_self (m b : ℕ) :
    dualCell (m + 1) (m + 2) b =
      (⟨0, Nat.zero_lt_succ _⟩, ⟨(m + 2 - b) % (m + 2), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩) := by
  simp [dualCell]

@[simp]
lemma dualCell_succ_of_ne {m a b : ℕ} (ha : a ≠ m + 2) :
    dualCell (m + 1) a b = rotCW m (dualCell m a b) := by
  simp [dualCell, ha]

@[simp]
lemma pulsarCell_succ_self (m b : ℕ) :
    pulsarCell (m + 1) (m + 1) b =
      (⟨b % (m + 2), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩, ⟨0, Nat.zero_lt_succ _⟩) := by
  simp [pulsarCell]

@[simp]
lemma pulsarCell_succ_of_ne {m a b : ℕ} (ha : a ≠ m + 1) :
    pulsarCell (m + 1) a b = rotCW m (pulsarCell m a b) := by
  simp [pulsarCell, ha]

lemma isCircled_dualCell {n a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) (haN : a ≤ n + 1) :
    isCircled (n + 1) (dualCell n a b).1 (dualCell n a b).2 = true := by
  induction n generalizing a b with
  | zero => rfl
  | succ m ih =>
    by_cases ha : a = m + 2
    · simp only [dualCell, ha, ↓reduceIte]
      exact isCircled_zero_row m _
    · simp only [dualCell, ha, ↓reduceIte, isCircled_rotCW]
      exact ih hb hba (by omega)

lemma isCircled_pulsarCell {n a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) (haN : a ≤ n) :
    isCircled (n + 1) (pulsarCell n a b).1 (pulsarCell n a b).2 = false := by
  induction n generalizing a b with
  | zero => omega
  | succ m ih =>
    by_cases ha : a = m + 1
    · simp only [pulsarCell, ha, ↓reduceIte]
      have hlt : b < m + 2 := by omega
      have hmod : (⟨b % (m + 2), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin (m + 2)) =
          ⟨b, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hmod]
      exact isCircled_zero_col m _ hb
    · simp only [pulsarCell, ha, ↓reduceIte, isCircled_rotCW]
      exact ih hb hba (by omega)

/-! ### Inductive Lifting, Existence, and Uniqueness of Pulsar Puzzles -/

/-- Boundary values in any Pulsar puzzle of size `m + 2`: `(0, m + 1)` is `0` (`1`),
`(m + 1, 0)` is `0` (`1`), and `(0, 0)` is `m + 1` (`N`). -/
theorem IsPulsarPuzzle.corner_values {m : ℕ} {L : LatinSquare (Fin (m + 2))}
    (hL : IsPulsarPuzzle L) :
    L ⟨0, by omega⟩ ⟨m + 1, by omega⟩ = ⟨0, by omega⟩ ∧
      L ⟨m + 1, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨m + 1, by omega⟩ := by
  have hc0 : circledCount L ⟨0, by omega⟩ = 1 := hL.circledCount_eq ⟨0, by omega⟩
  obtain ⟨c₀, hc₀⟩ := L.row_surjective ⟨0, by omega⟩ ⟨0, by omega⟩
  have hno_other_zero : ∀ r c : Fin (m + 2), isCircled (m + 2) r c = true →
      L r c = ⟨0, by omega⟩ → r = ⟨0, by omega⟩ := by
    intro r c hcirc hval
    by_contra hr0
    have hne : ((⟨0, by omega⟩ : Fin (m + 2)), c₀) ≠ (r, c) := by
      intro h
      exact hr0 (congrArg Prod.fst h).symm
    let S := Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) ↦
      isCircled (m + 2) p.1 p.2 = true ∧ L p.1 p.2 = ⟨0, by omega⟩)
    have hmem1 : ((⟨0, by omega⟩ : Fin (m + 2)), c₀) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨rfl, hc₀⟩
    have hmem2 : (r, c) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hcirc, hval⟩
    have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨_, hmem1, _, hmem2, hne⟩
    dsimp only [circledCount] at hc0
    change S.card = 1 at hc0
    omega
  obtain ⟨r₁, hr₁⟩ := L.col_surjective ⟨m + 1, by omega⟩ ⟨0, by omega⟩
  have hr₁_eq : r₁ = ⟨0, by omega⟩ :=
    hno_other_zero r₁ ⟨m + 1, by omega⟩ (isCircled_last_col (m + 2) (by omega) r₁) hr₁
  have htop_right : L ⟨0, by omega⟩ ⟨m + 1, by omega⟩ = ⟨0, by omega⟩ := hr₁_eq ▸ hr₁
  obtain ⟨c₁, hc₁⟩ := L.row_surjective ⟨m + 1, by omega⟩ ⟨0, by omega⟩
  have hc₁_eq : c₁ = ⟨0, by omega⟩ := by
    by_contra hc10
    have hc1_pos : 1 ≤ c₁.val := by
      have : c₁.val ≠ 0 := fun h ↦ hc10 (Fin.ext h)
      omega
    have hr_eq := hno_other_zero ⟨m + 1, by omega⟩ c₁ (isCircled_last_row m c₁ hc1_pos) hc₁
    have hval_eq : m + 1 = 0 := congrArg Fin.val hr_eq
    exact Nat.succ_ne_zero m hval_eq
  have hbot_left : L ⟨m + 1, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := hc₁_eq ▸ hc₁
  have hcN : circledCount L ⟨m + 1, by omega⟩ = m + 2 := hL.circledCount_eq ⟨m + 1, by omega⟩
  let S_N := Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) ↦
    isCircled (m + 2) p.1 p.2 = true ∧ L p.1 p.2 = ⟨m + 1, by omega⟩)
  have himg_sub : S_N.image Prod.fst ⊆ Finset.univ := Finset.subset_univ _
  have himg_inj : Set.InjOn Prod.fst (S_N : Set (Fin (m + 2) × Fin (m + 2))) := by
    intro p₁ hp₁ p₂ hp₂ hfst
    simp only [Finset.mem_coe, S_N, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact Prod.ext hfst (L.row_injective p₁.1 (hp₁.2.trans (hfst ▸ hp₂.2).symm))
  have himg_card : (S_N.image Prod.fst).card = (Finset.univ : Finset (Fin (m + 2))).card := by
    rw [Finset.card_image_of_injOn himg_inj, Finset.card_fin]
    exact hcN
  have himg_eq : S_N.image Prod.fst = Finset.univ :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hnot_col0 : ∀ r : Fin (m + 2), 1 ≤ r.val → L r ⟨0, by omega⟩ ≠ ⟨m + 1, by omega⟩ := by
    intro r hr hval
    have hr_in : r ∈ S_N.image Prod.fst := by rw [himg_eq]; exact Finset.mem_univ r
    obtain ⟨⟨r', c'⟩, hp', hfst⟩ := Finset.mem_image.mp hr_in
    simp only [S_N, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    subst hfst
    have hc' : c' = ⟨0, by omega⟩ := L.row_injective r' (hp'.2.trans hval.symm)
    rw [hc', isCircled_zero_col m r' hr] at hp'
    exact Bool.false_ne_true hp'.1
  obtain ⟨r₂, hr₂⟩ := L.col_surjective ⟨0, by omega⟩ ⟨m + 1, by omega⟩
  have hr₂_eq : r₂ = ⟨0, by omega⟩ := by
    by_contra hr20
    have : r₂.val ≠ 0 := fun h ↦ hr20 (Fin.ext h)
    exact hnot_col0 r₂ (by omega) hr₂
  exact ⟨htop_right, hbot_left, hr₂_eq ▸ hr₂⟩

/-- In any Pulsar puzzle `L` of size `m + 2`, every circled entry in rows `1..m+1` is `≥ 1` and
every uncircled entry in rows `1..m+1` is `< m + 1`. -/
theorem IsPulsarPuzzle.inner_bounds {m : ℕ} {L : LatinSquare (Fin (m + 2))}
    (hL : IsPulsarPuzzle L) (p : Fin (m + 1) × Fin (m + 1)) :
    (isCircled (m + 1) p.1 p.2 = true → 1 ≤ (L (rotCW m p).1 (rotCW m p).2).val) ∧
      (isCircled (m + 1) p.1 p.2 = false → (L (rotCW m p).1 (rotCW m p).2).val < m + 1) := by
  obtain ⟨htop_right, _, _⟩ := hL.corner_values
  constructor
  · intro hcirc
    by_contra h0
    have hval0 : L (rotCW m p).1 (rotCW m p).2 = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hcirc2 : isCircled (m + 2) (rotCW m p).1 (rotCW m p).2 = true := by
      rw [isCircled_rotCW]; exact hcirc
    have hc0 : circledCount L ⟨0, by omega⟩ = 1 := hL.circledCount_eq ⟨0, by omega⟩
    let S := Finset.univ.filter (fun q : Fin (m + 2) × Fin (m + 2) ↦
      isCircled (m + 2) q.1 q.2 = true ∧ L q.1 q.2 = ⟨0, by omega⟩)
    have hne : ((⟨0, by omega⟩ : Fin (m + 2)), ⟨m + 1, by omega⟩) ≠ rotCW m p := by
      intro h
      have : (0 : ℕ) = (rotCW m p).1.val := congrArg (fun q ↦ q.1.val) h
      simp [rotCW] at this
    have hmem1 : ((⟨0, by omega⟩ : Fin (m + 2)), ⟨m + 1, by omega⟩) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨rfl, htop_right⟩
    have hmem2 : rotCW m p ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hcirc2, hval0⟩
    have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨_, hmem1, _, hmem2, hne⟩
    dsimp only [circledCount] at hc0
    change S.card = 1 at hc0
    omega
  · intro huncirc
    by_contra hmax
    have hlt := (L (rotCW m p).1 (rotCW m p).2).isLt
    have hvalN : L (rotCW m p).1 (rotCW m p).2 = ⟨m + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hcN : circledCount L ⟨m + 1, by omega⟩ = m + 2 := hL.circledCount_eq ⟨m + 1, by omega⟩
    let S_N := Finset.univ.filter (fun q : Fin (m + 2) × Fin (m + 2) ↦
      isCircled (m + 2) q.1 q.2 = true ∧ L q.1 q.2 = ⟨m + 1, by omega⟩)
    dsimp only [circledCount] at hcN
    change S_N.card = m + 2 at hcN
    have himg_eq : S_N.image Prod.fst = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_fin]; omega
      · intro q₁ hq₁ q₂ hq₂ hfst
        simp only [Finset.mem_coe, S_N, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        exact Prod.ext hfst (L.row_injective q₁.1 (hq₁.2.trans (hfst ▸ hq₂.2).symm))
    have hr_in : (rotCW m p).1 ∈ S_N.image Prod.fst := by
      rw [himg_eq]; exact Finset.mem_univ _
    obtain ⟨q', hq', hfst⟩ := Finset.mem_image.mp hr_in
    simp only [S_N, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    have hq'_eq : q' = rotCW m p :=
      Prod.ext hfst (L.row_injective q'.1 (hq'.2.trans (hfst ▸ hvalN).symm))
    rw [hq'_eq, isCircled_rotCW, huncirc] at hq'
    exact Bool.false_ne_true hq'.1

end Papers.arxiv_2510_17893
