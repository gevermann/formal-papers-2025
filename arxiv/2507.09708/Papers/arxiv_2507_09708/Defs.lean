module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apekshya Bhattarai, Dinisha Uprety, Pooja
   Pathak, Safal Narshing Shrestha, Salina Narkarmi, Sanjog Sigdel, "A Study Of Sudoku Solving
   Algorithms: Backtracking and Heuristic", arXiv:2507.09708, https://arxiv.org/abs/2507.09708.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.SudokuEnumeration

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Core Sudoku Grid, Peer Graph, and Move-Validity Definitions (`arXiv:2507.09708`)

This module formalizes (under standard Lean axioms) the $9 \times 9$ Sudoku grid representation,
peer-neighborhood relation (`GetAffectedCells`, Fig. 8, `main.tex:302-328`), move-validity
predicates (`IsValidMove`, Fig. 1, `main.tex:100-120` and Fig. 9, `main.tex:331-348`),
row-major empty-cell search (`FindEmpty`, Fig. 2, `main.tex:125-138`), partial and complete
Sudoku validity, and the exact equivalence with the canonical upstream Sudoku matrix predicate
`Matrix.IsSudokuMatrixFinSq` (`n = 3`) from
`PaperLib.Combinatorics.StructuralDecomposition.SudokuEnumeration`.

## Main definitions

* `Papers.arxiv_2507_09708.Cell`, `Papers.arxiv_2507_09708.Digit`,
  `Papers.arxiv_2507_09708.PartialGrid`, `Papers.arxiv_2507_09708.CompleteGrid`
* `Papers.arxiv_2507_09708.getAffectedCells` (Fig. 8, `main.tex:302-328`)
* `Papers.arxiv_2507_09708.isValidMove` (Fig. 1, `main.tex:100-120`) and
  `Papers.arxiv_2507_09708.isValidMoveUnified` (Fig. 9, `main.tex:331-348`)
* `Papers.arxiv_2507_09708.findEmpty` (Fig. 2, `main.tex:125-138`)
* `Papers.arxiv_2507_09708.IsValidPartial`, `Papers.arxiv_2507_09708.Extends`,
  `Papers.arxiv_2507_09708.IsSolutionOf`

## Main results

* `Papers.arxiv_2507_09708.card_getAffectedCells`: every cell has exactly 20 peers.
* `Papers.arxiv_2507_09708.isValidMoveUnified_eq_isValidMove`: Fig. 1 and Fig. 9 coincide.
* `Papers.arxiv_2507_09708.isValidPartial_ofComplete_iff`: a complete $9 \times 9$ grid is a
  valid partial Sudoku iff it satisfies `Matrix.IsSudokuMatrixFinSq` (`n = 3`).
* `Papers.arxiv_2507_09708.isValidPartial_setCell_some_iff`: placing a digit at an empty cell
  preserves partial validity iff `isValidMove` returns `true`.
* `Papers.arxiv_2507_09708.findEmpty_eq_some_iff`: `findEmpty` returns the lexicographically
  first empty cell in row-major order.
-/

public section

namespace Papers.arxiv_2507_09708

/-- Coordinates `(row, col)` of a cell in a $9 \times 9$ Sudoku grid (`main.tex:49`). -/
abbrev Cell : Type := Fin (3 ^ 2) × Fin (3 ^ 2)

/-- Zero-indexed Sudoku digits `0..8`, corresponding to the symbols `1..9` (`main.tex:50`). -/
abbrev Digit : Type := Fin (3 ^ 2)

/-- Partially filled $9 \times 9$ Sudoku grid (`none` encodes an empty cell `0`, and `some d`
encodes the symbol `d.val + 1 ∈ {1, ..., 9}`; `main.tex:49, 130, 197`). -/
abbrev PartialGrid : Type := Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Option Digit)

/-- Completely filled $9 \times 9$ Sudoku grid over the canonical `PaperLib` matrix carrier
`Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2))`. -/
abbrev CompleteGrid : Type := Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) Digit

/-- Embed a completely filled $9 \times 9$ grid into `PartialGrid` by marking every entry as
present. -/
def ofComplete (M : CompleteGrid) : PartialGrid :=
  fun r c ↦ some (M r c)

@[simp]
lemma ofComplete_apply (M : CompleteGrid) (r c : Fin (3 ^ 2)) :
    ofComplete M r c = some (M r c) := by
  unfold ofComplete
  rfl

/-- Convert a `PartialGrid` to its $0\text{--}9$ integer matrix representation (`0` for empty,
`1..9` for filled symbols; `main.tex:130, 197`). -/
def toNatGrid (G : PartialGrid) : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) ℕ :=
  fun r c ↦ match G r c with
    | none => 0
    | some d => d.val + 1

lemma toNatGrid_eq_zero_iff (G : PartialGrid) (r c : Fin (3 ^ 2)) :
    toNatGrid G r c = 0 ↔ G r c = none := by
  cases h : G r c <;> simp [toNatGrid, h]

lemma toNatGrid_apply_some (G : PartialGrid) (r c : Fin (3 ^ 2)) (d : Digit)
    (h : G r c = some d) : toNatGrid G r c = d.val + 1 := by
  simp [toNatGrid, h]

/-- Update a single cell `p` of a partial grid `G` to value `v` (modeling `grid[row][col] ← num`
and backtracking `grid[row][col] ← 0` in Figs. 3, 5, 7). -/
def setCell (G : PartialGrid) (p : Cell) (v : Option Digit) : PartialGrid :=
  fun r c ↦ if (r, c) = p then v else G r c

@[simp]
lemma setCell_apply_self (G : PartialGrid) (p : Cell) (v : Option Digit) :
    setCell G p v p.1 p.2 = v := by
  simp [setCell]

@[simp]
lemma setCell_apply_self_mk (G : PartialGrid) (r c : Fin (3 ^ 2)) (v : Option Digit) :
    setCell G (r, c) v r c = v := by
  simp [setCell]

lemma setCell_apply_of_ne (G : PartialGrid) {p q : Cell} (h : q ≠ p) (v : Option Digit) :
    setCell G p v q.1 q.2 = G q.1 q.2 := by
  simp [setCell, h]

lemma setCell_apply (G : PartialGrid) (p : Cell) (v : Option Digit) (r c : Fin (3 ^ 2)) :
    setCell G p v r c = if (r, c) = p then v else G r c := by
  unfold setCell
  rfl

@[simp]
lemma setCell_setCell_self (G : PartialGrid) (p : Cell) (v w : Option Digit) :
    setCell (setCell G p v) p w = setCell G p w := by
  ext r c
  by_cases h : (r, c) = p <;> simp [setCell, h]

lemma setCell_of_eq (G : PartialGrid) (p : Cell) (v : Option Digit) (h : G p.1 p.2 = v) :
    setCell G p v = G := by
  ext r c
  by_cases hrc : (r, c) = p
  · cases hrc
    simp [setCell, h]
  · simp [setCell, hrc]

/-- Starting row or column index $3 \cdot \lfloor i / 3 \rfloor$ of the $3 \times 3$ box
containing index `i` (`main.tex:109, 316-317`). -/
def boxStart (i : Fin (3 ^ 2)) : ℕ :=
  3 * (i.val / 3)

lemma boxStart_le (i : Fin (3 ^ 2)) : boxStart i ≤ 6 := by
  have hi : i.val < 9 := i.isLt
  unfold boxStart
  omega

/-- Cell coordinate `(start_row + i, start_col + j)` inside the $3 \times 3$ box of `(r, c)`. -/
def boxCell (r c : Fin (3 ^ 2)) (i j : Fin 3) : Cell :=
  (⟨boxStart r + i.val, by have := boxStart_le r; omega⟩,
   ⟨boxStart c + j.val, by have := boxStart_le c; omega⟩)

lemma boxCell_fst_div (r c : Fin (3 ^ 2)) (i j : Fin 3) :
    (boxCell r c i j).1.val / 3 = r.val / 3 := by
  simp only [boxCell, boxStart]
  have hi : i.val < 3 := i.isLt
  omega

lemma boxCell_snd_div (r c : Fin (3 ^ 2)) (i j : Fin 3) :
    (boxCell r c i j).2.val / 3 = c.val / 3 := by
  simp only [boxCell, boxStart]
  have hj : j.val < 3 := j.isLt
  omega

lemma boxCell_eq_sudokuBlockEquiv (r c : Fin (3 ^ 2)) (i j : Fin 3) :
    boxCell r c i j =
      (Matrix.sudokuBlockEquiv 3 (⟨r.val / 3, by have := r.isLt; omega⟩, i),
       Matrix.sudokuBlockEquiv 3 (⟨c.val / 3, by have := c.isLt; omega⟩, j)) := by
  ext
  · simp only [boxCell, boxStart, Matrix.sudokuBlockEquiv_apply_val]
    omega
  · simp only [boxCell, boxStart, Matrix.sudokuBlockEquiv_apply_val]
    omega

/-- Two cells belong to the same major $3 \times 3$ box iff their row and column block quotients
by `3` agree. -/
def SameBox (p q : Cell) : Prop :=
  p.1.val / 3 = q.1.val / 3 ∧ p.2.val / 3 = q.2.val / 3

instance instDecidableSameBox (p q : Cell) : Decidable (SameBox p q) :=
  inferInstanceAs (Decidable (p.1.val / 3 = q.1.val / 3 ∧ p.2.val / 3 = q.2.val / 3))

lemma sameBox_iff (p q : Cell) :
    SameBox p q ↔ p.1.val / 3 = q.1.val / 3 ∧ p.2.val / 3 = q.2.val / 3 :=
  Iff.rfl

lemma sameBox_iff_exists_boxCell (p q : Cell) :
    SameBox p q ↔ ∃ i j : Fin 3, q = boxCell p.1 p.2 i j := by
  constructor
  · rintro ⟨hr, hc⟩
    refine ⟨⟨q.1.val % 3, by omega⟩, ⟨q.2.val % 3, by omega⟩, ?_⟩
    ext
    · simp only [boxCell, boxStart]
      omega
    · simp only [boxCell, boxStart]
      omega
  · rintro ⟨i, j, rfl⟩
    exact ⟨(boxCell_fst_div p.1 p.2 i j).symm, (boxCell_snd_div p.1 p.2 i j).symm⟩

/-- Two cells are Sudoku peers iff they are distinct and share a row, column, or $3 \times 3$ box
(`main.tex:50-51, 304-326`). -/
def IsPeer (p q : Cell) : Prop :=
  q ≠ p ∧ (q.1 = p.1 ∨ q.2 = p.2 ∨ SameBox p q)

instance instDecidableIsPeer (p q : Cell) : Decidable (IsPeer p q) :=
  inferInstanceAs (Decidable (q ≠ p ∧ (q.1 = p.1 ∨ q.2 = p.2 ∨ SameBox p q)))

lemma isPeer_iff (p q : Cell) :
    IsPeer p q ↔ q ≠ p ∧ (q.1 = p.1 ∨ q.2 = p.2 ∨ SameBox p q) :=
  Iff.rfl

lemma isPeer_symm {p q : Cell} (h : IsPeer p q) : IsPeer q p := by
  rcases h with ⟨hne, hr | hc | ⟨hbr, hbc⟩⟩
  · exact ⟨hne.symm, Or.inl hr.symm⟩
  · exact ⟨hne.symm, Or.inr (Or.inl hc.symm)⟩
  · exact ⟨hne.symm, Or.inr (Or.inr ⟨hbr.symm, hbc.symm⟩)⟩

lemma not_isPeer_self (p : Cell) : ¬ IsPeer p p :=
  fun h ↦ h.1 rfl

/-- `GetAffectedCells(row, col)` (Fig. 8, `main.tex:302-328`): the finite set of all cells distinct
from `p` sharing a row, column, or $3 \times 3$ box with `p`. -/
def getAffectedCells (p : Cell) : Finset Cell :=
  let rowPeers : Finset Cell :=
    (Finset.univ.filter (fun c : Fin (3 ^ 2) ↦ c ≠ p.2)).image (fun c ↦ (p.1, c))
  let colPeers : Finset Cell :=
    (Finset.univ.filter (fun r : Fin (3 ^ 2) ↦ r ≠ p.1)).image (fun r ↦ (r, p.2))
  let boxPeers : Finset Cell :=
    ((Finset.univ : Finset (Fin 3 × Fin 3)).image (fun ij ↦ boxCell p.1 p.2 ij.1 ij.2)).erase p
  rowPeers ∪ colPeers ∪ boxPeers

/-- Membership in `getAffectedCells p` coincides with `IsPeer p`. -/
theorem mem_getAffectedCells_iff (p q : Cell) :
    q ∈ getAffectedCells p ↔ IsPeer p q := by
  simp only [getAffectedCells, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_erase, Prod.exists, isPeer_iff,
    sameBox_iff_exists_boxCell]
  constructor
  · rintro ((⟨c, hne, rfl⟩ | ⟨r, hne, rfl⟩) | ⟨hne, i, j, rfl⟩)
    · exact ⟨fun h ↦ hne (congrArg Prod.snd h), Or.inl rfl⟩
    · exact ⟨fun h ↦ hne (congrArg Prod.fst h), Or.inr (Or.inl rfl)⟩
    · exact ⟨hne, Or.inr (Or.inr ⟨i, j, rfl⟩)⟩
  · rintro ⟨hne, hr | hc | ⟨i, j, rfl⟩⟩
    · left; left
      refine ⟨q.2, ?_, Prod.ext hr.symm rfl⟩
      intro hq2
      exact hne (Prod.ext hr hq2)
    · left; right
      refine ⟨q.1, ?_, Prod.ext rfl hc.symm⟩
      intro hq1
      exact hne (Prod.ext hq1 hc)
    · right
      exact ⟨hne, i, j, rfl⟩

/-- No cell belongs to its own affected-cell set. -/
theorem not_mem_getAffectedCells_self (p : Cell) : p ∉ getAffectedCells p := by
  rw [mem_getAffectedCells_iff]
  exact not_isPeer_self p

/-- The peer relation defined by `getAffectedCells` is symmetric. -/
theorem mem_getAffectedCells_comm (p q : Cell) :
    q ∈ getAffectedCells p ↔ p ∈ getAffectedCells q := by
  rw [mem_getAffectedCells_iff, mem_getAffectedCells_iff]
  exact ⟨isPeer_symm, isPeer_symm⟩

/-- Every cell of a $9 \times 9$ Sudoku grid has exactly 20 peers in `getAffectedCells`. -/
theorem card_getAffectedCells (p : Cell) : (getAffectedCells p).card = 20 := by
  have hmem : getAffectedCells p = Finset.univ.filter (fun q : Cell ↦ IsPeer p q) := by
    ext q
    simp [mem_getAffectedCells_iff]
  rw [hmem]
  rcases p with ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> decide

/-- `IsValidMove(grid, row, col, num)` (Fig. 1, `main.tex:100-120`): checks that digit `d` does
not occur in row `r`, column `c`, or the $3 \times 3$ box of `(r, c)`. -/
def isValidMove (G : PartialGrid) (r c : Fin (3 ^ 2)) (d : Digit) : Bool :=
  let rowOk := (List.finRange (3 ^ 2)).all (fun j ↦ G r j != some d)
  let colOk := (List.finRange (3 ^ 2)).all (fun i ↦ G i c != some d)
  let boxOk := (List.finRange 3).all (fun i ↦
    (List.finRange 3).all (fun j ↦
      let q := boxCell r c i j
      G q.1 q.2 != some d))
  rowOk && colOk && boxOk

/-- `IsValidMove(board, row, col, num)` (Fig. 9, `main.tex:331-348`): combined row/column loop
followed by $3 \times 3$ box loop. -/
def isValidMoveUnified (G : PartialGrid) (r c : Fin (3 ^ 2)) (d : Digit) : Bool :=
  let lineOk := (List.finRange (3 ^ 2)).all (fun x ↦
    (G r x != some d) && (G x c != some d))
  let boxOk := (List.finRange 3).all (fun i ↦
    (List.finRange 3).all (fun j ↦
      let q := boxCell r c i j
      G q.1 q.2 != some d))
  lineOk && boxOk

/-- The two move-validity formulations in Fig. 1 (`main.tex:100-120`) and Fig. 9
(`main.tex:331-348`) compute the exact same Boolean function on all inputs. -/
theorem isValidMoveUnified_eq_isValidMove (G : PartialGrid) (r c : Fin (3 ^ 2)) (d : Digit) :
    isValidMoveUnified G r c d = isValidMove G r c d := by
  simp only [isValidMoveUnified, isValidMove]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, forall_and]

/-- Characterization of `isValidMove` in terms of the target cell and `getAffectedCells`. -/
theorem isValidMove_eq_true_iff (G : PartialGrid) (r c : Fin (3 ^ 2)) (d : Digit) :
    isValidMove G r c d = true ↔
      G r c ≠ some d ∧ ∀ q ∈ getAffectedCells (r, c), G q.1 q.2 ≠ some d := by
  simp only [isValidMove, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    bne_iff_ne]
  constructor
  · rintro ⟨⟨hrow, hcol⟩, hbox⟩
    refine ⟨hrow c, ?_⟩
    intro q hq
    rw [mem_getAffectedCells_iff, isPeer_iff] at hq
    rcases hq with ⟨_, hr | hc | hsb⟩
    · rw [hr]
      exact hrow q.2
    · rw [hc]
      exact hcol q.1
    · rw [sameBox_iff_exists_boxCell] at hsb
      rcases hsb with ⟨i, j, rfl⟩
      exact hbox i j
  · rintro ⟨hself, hpeers⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      by_cases hj : j = c
      · simpa [hj] using hself
      · exact hpeers (r, j) (by rw [mem_getAffectedCells_iff]; exact ⟨by simp [hj], Or.inl rfl⟩)
    · intro i
      by_cases hi : i = r
      · simpa [hi] using hself
      · exact hpeers (i, c)
          (by rw [mem_getAffectedCells_iff]; exact ⟨by simp [hi], Or.inr (Or.inl rfl)⟩)
    · intro i j
      by_cases hq : boxCell r c i j = (r, c)
      · rw [hq]
        exact hself
      · exact hpeers (boxCell r c i j) (by
          rw [mem_getAffectedCells_iff, isPeer_iff, sameBox_iff_exists_boxCell]
          exact ⟨hq, Or.inr (Or.inr ⟨i, j, rfl⟩)⟩)

/-- For an empty cell `(r, c)`, `isValidMove G r c d = true` holds iff no peer of `(r, c)`
currently holds digit `d`. -/
theorem isValidMove_eq_true_of_empty_iff (G : PartialGrid) (r c : Fin (3 ^ 2)) (d : Digit)
    (hempty : G r c = none) :
    isValidMove G r c d = true ↔ ∀ q ∈ getAffectedCells (r, c), G q.1 q.2 ≠ some d := by
  rw [isValidMove_eq_true_iff]
  simp [hempty]

/-- Finite set of empty cells (`G r c = none`) in a partial $9 \times 9$ grid. -/
def emptyCells (G : PartialGrid) : Finset Cell :=
  Finset.univ.filter (fun p : Cell ↦ G p.1 p.2 = none)

/-- Finite set of filled cells (`(G r c).isSome`) in a partial $9 \times 9$ grid. -/
def filledCells (G : PartialGrid) : Finset Cell :=
  Finset.univ.filter (fun p : Cell ↦ (G p.1 p.2).isSome)

/-- Number of pre-filled clues in a partial $9 \times 9$ grid (`main.tex:90, 179`). -/
def clueCount (G : PartialGrid) : ℕ :=
  (filledCells G).card

lemma clueCount_eq_card_filledCells (G : PartialGrid) :
    clueCount G = (filledCells G).card := by
  unfold clueCount
  rfl

lemma mem_emptyCells_iff (G : PartialGrid) (p : Cell) :
    p ∈ emptyCells G ↔ G p.1 p.2 = none := by
  simp [emptyCells]

lemma mem_filledCells_iff (G : PartialGrid) (p : Cell) :
    p ∈ filledCells G ↔ (G p.1 p.2).isSome := by
  simp [filledCells]

/-- The empty cells and filled cells partition the 81 cells of a $9 \times 9$ grid. -/
theorem card_emptyCells_add_clueCount (G : PartialGrid) :
    (emptyCells G).card + clueCount G = 81 := by
  have hdisj : Disjoint (emptyCells G) (filledCells G) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_emptyCells_iff] at hp1
    rw [mem_filledCells_iff] at hp2
    simp [hp1] at hp2
  have hunion : emptyCells G ∪ filledCells G = Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_emptyCells_iff, mem_filledCells_iff, Finset.mem_univ,
      iff_true]
    cases h : G p.1 p.2
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [clueCount, ← Finset.card_union_of_disjoint hdisj, hunion]
  decide

lemma card_emptyCells_le (G : PartialGrid) : (emptyCells G).card ≤ 81 := by
  have := card_emptyCells_add_clueCount G
  omega

lemma clueCount_le (G : PartialGrid) : clueCount G ≤ 81 := by
  have := card_emptyCells_add_clueCount G
  omega

/-- Filling an empty cell `p` with a digit `d` erases `p` from `emptyCells`. -/
lemma emptyCells_setCell_some (G : PartialGrid) (p : Cell) (d : Digit) :
    emptyCells (setCell G p (some d)) = (emptyCells G).erase p := by
  ext q
  by_cases hqp : q = p
  · subst hqp
    simp [mem_emptyCells_iff]
  · simp [mem_emptyCells_iff, setCell_apply_of_ne G hqp, hqp]

/-- Filling an empty cell strictly decreases the empty-cell count by `1`. -/
theorem card_emptyCells_setCell_some (G : PartialGrid) (p : Cell) (d : Digit)
    (hp : G p.1 p.2 = none) :
    (emptyCells (setCell G p (some d))).card + 1 = (emptyCells G).card := by
  rw [emptyCells_setCell_some, Finset.card_erase_add_one]
  rwa [mem_emptyCells_iff]

/-- A partial grid is complete iff it has no empty cells. -/
def IsComplete (G : PartialGrid) : Prop :=
  emptyCells G = ∅

lemma isComplete_eq_empty_iff (G : PartialGrid) :
    IsComplete G ↔ emptyCells G = ∅ :=
  Iff.rfl

lemma isComplete_iff (G : PartialGrid) :
    IsComplete G ↔ ∀ r c, (G r c).isSome := by
  unfold IsComplete
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h r c
    have hne : G r c ≠ none := fun hnone ↦ h (r, c) (by simpa [mem_emptyCells_iff] using hnone)
    cases hval : G r c with
    | none => exact absurd hval hne
    | some _ => rfl
  · intro h p hp
    rw [mem_emptyCells_iff] at hp
    have := h p.1 p.2
    simp [hp] at this

/-- Extract the underlying `CompleteGrid` from a complete partial grid. -/
def toComplete (G : PartialGrid) (hG : IsComplete G) : CompleteGrid :=
  fun r c ↦ Option.get (G r c) ((isComplete_iff G).mp hG r c)

lemma ofComplete_toComplete (G : PartialGrid) (hG : IsComplete G) :
    ofComplete (toComplete G hG) = G := by
  ext r c
  simp [ofComplete, toComplete]

lemma emptyCells_ofComplete (M : CompleteGrid) : emptyCells (ofComplete M) = ∅ := by
  ext p
  simp [mem_emptyCells_iff]

lemma isComplete_ofComplete (M : CompleteGrid) : IsComplete (ofComplete M) :=
  emptyCells_ofComplete M

lemma clueCount_ofComplete (M : CompleteGrid) : clueCount (ofComplete M) = 81 := by
  have h := card_emptyCells_add_clueCount (ofComplete M)
  rw [emptyCells_ofComplete] at h
  simpa using h

/-- A partial $9 \times 9$ Sudoku grid is valid iff no two peer cells carry the same digit
(`main.tex:50-51`). -/
def IsValidPartial (G : PartialGrid) : Prop :=
  ∀ p q, q ∈ getAffectedCells p → ∀ d, G p.1 p.2 = some d → G q.1 q.2 ≠ some d

lemma isValidPartial_iff (G : PartialGrid) :
    IsValidPartial G ↔
      ∀ p q, q ∈ getAffectedCells p → ∀ d, G p.1 p.2 = some d → G q.1 q.2 ≠ some d :=
  Iff.rfl

/-- A partial grid `H` extends `G` iff every filled clue of `G` is preserved in `H`. -/
def Extends (G H : PartialGrid) : Prop :=
  ∀ r c d, G r c = some d → H r c = some d

lemma extends_iff (G H : PartialGrid) :
    Extends G H ↔ ∀ r c d, G r c = some d → H r c = some d :=
  Iff.rfl

lemma extends_refl (G : PartialGrid) : Extends G G :=
  fun _ _ _ h ↦ h

lemma extends_trans {G H K : PartialGrid} (h₁ : Extends G H) (h₂ : Extends H K) :
    Extends G K :=
  fun r c d h ↦ h₂ r c d (h₁ r c d h)

lemma extends_setCell_of_empty {G : PartialGrid} {p : Cell} (hp : G p.1 p.2 = none) (d : Digit) :
    Extends G (setCell G p (some d)) := by
  intro r c x h
  by_cases hrc : (r, c) = p
  · cases hrc
    simp [hp] at h
  · simpa [setCell_apply_of_ne G hrc] using h

/-- A complete $9 \times 9$ matrix `M` solves a partial grid `G` iff `M` is a valid Sudoku matrix
in the canonical upstream sense (`Matrix.IsSudokuMatrixFinSq`, `n = 3`) and extends `G`. -/
def IsSolutionOf (G : PartialGrid) (M : CompleteGrid) : Prop :=
  Matrix.IsSudokuMatrixFinSq (n := 3) M ∧ Extends G (ofComplete M)

lemma isSolutionOf_iff (G : PartialGrid) (M : CompleteGrid) :
    IsSolutionOf G M ↔ Matrix.IsSudokuMatrixFinSq (n := 3) M ∧ Extends G (ofComplete M) :=
  Iff.rfl

lemma isSolutionOf_setCell_some {G : PartialGrid} {M : CompleteGrid}
    (hsol : IsSolutionOf G M) (p : Cell) :
    IsSolutionOf (setCell G p (some (M p.1 p.2))) M := by
  refine ⟨hsol.1, ?_⟩
  intro r c x hrc
  by_cases hEq : (r, c) = p
  · cases hEq
    rw [setCell_apply_self_mk] at hrc
    have hxm : x = M r c := (Option.some.inj hrc).symm
    subst hxm
    rfl
  · rw [setCell_apply_of_ne G hEq] at hrc
    exact hsol.2 r c x hrc

lemma isValidPartial_of_extends {G H : PartialGrid} (hGH : Extends G H)
    (hH : IsValidPartial H) : IsValidPartial G := by
  intro p q hq d hp hq_eq
  exact hH p q hq d (hGH p.1 p.2 d hp) (hGH q.1 q.2 d hq_eq)

/-- Exact equivalence between peer-wise validity of a complete $9 \times 9$ grid and the canonical
upstream predicate `Matrix.IsSudokuMatrixFinSq` (`n = 3`) from `PaperLib`. -/
theorem isValidPartial_ofComplete_iff (M : CompleteGrid) :
    IsValidPartial (ofComplete M) ↔ Matrix.IsSudokuMatrixFinSq (n := 3) M := by
  rw [Matrix.isSudokuMatrixFinSq_iff]
  constructor
  · intro hvalid
    refine ⟨?_, ?_, ?_⟩
    · intro r c₁ c₂ hEq
      by_contra hne
      have hpeer : (r, c₂) ∈ getAffectedCells (r, c₁) := by
        rw [mem_getAffectedCells_iff]
        exact ⟨by simp [Ne.symm hne], Or.inl rfl⟩
      exact hvalid (r, c₁) (r, c₂) hpeer (M r c₁) rfl (by simp [ofComplete, hEq])
    · intro c r₁ r₂ hEq
      by_contra hne
      have hpeer : (r₂, c) ∈ getAffectedCells (r₁, c) := by
        rw [mem_getAffectedCells_iff]
        exact ⟨by simp [Ne.symm hne], Or.inr (Or.inl rfl)⟩
      exact hvalid (r₁, c) (r₂, c) hpeer (M r₁ c) rfl (by simp [ofComplete, hEq])
    · intro k l p₁ p₂ hEq
      by_contra hne
      let c₁ : Cell := (Matrix.sudokuBlockEquiv 3 (k, p₁.1), Matrix.sudokuBlockEquiv 3 (l, p₁.2))
      let c₂ : Cell := (Matrix.sudokuBlockEquiv 3 (k, p₂.1), Matrix.sudokuBlockEquiv 3 (l, p₂.2))
      have hcne : c₂ ≠ c₁ := by
        intro hc
        apply hne
        have h1 := (Matrix.sudokuBlockEquiv 3).injective (congrArg Prod.fst hc)
        have h2 := (Matrix.sudokuBlockEquiv 3).injective (congrArg Prod.snd hc)
        exact Prod.ext (congrArg Prod.snd h1).symm (congrArg Prod.snd h2).symm
      have hpeer : c₂ ∈ getAffectedCells c₁ := by
        rw [mem_getAffectedCells_iff, isPeer_iff, sameBox_iff]
        refine ⟨hcne, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
        · simp only [c₁, c₂, Matrix.sudokuBlockEquiv_apply_val]
          have h1 := p₁.1.isLt
          have h2 := p₂.1.isLt
          omega
        · simp only [c₁, c₂, Matrix.sudokuBlockEquiv_apply_val]
          have h1 := p₁.2.isLt
          have h2 := p₂.2.isLt
          omega
      exact hvalid c₁ c₂ hpeer (M c₁.1 c₁.2) rfl (by simp [ofComplete, c₁, c₂, hEq])
  · rintro ⟨hrow, hcol, hbox⟩ p q hpeer d hp hq
    simp only [ofComplete_apply, Option.some.injEq] at hp hq
    rw [mem_getAffectedCells_iff, isPeer_iff] at hpeer
    rcases hpeer with ⟨hne, hr | hc | hsb⟩
    · have hcEq : p.2 = q.2 := hrow p.1 (by rw [hp, ← hr, hq])
      exact hne (Prod.ext hr hcEq.symm)
    · have hrEq : p.1 = q.1 := hcol p.2 (by dsimp only; rw [hp, ← hc, hq])
      exact hne (Prod.ext hrEq.symm hc)
    · rw [sameBox_iff_exists_boxCell] at hsb
      rcases hsb with ⟨i, j, rfl⟩
      have hp_eq : p = boxCell p.1 p.2 ⟨p.1.val % 3, by omega⟩ ⟨p.2.val % 3, by omega⟩ := by
        ext <;> simp only [boxCell, boxStart] <;> omega
      let k : Fin 3 := ⟨p.1.val / 3, by have := p.1.isLt; omega⟩
      let l : Fin 3 := ⟨p.2.val / 3, by have := p.2.isLt; omega⟩
      let ip : Fin 3 := ⟨p.1.val % 3, by omega⟩
      let jp : Fin 3 := ⟨p.2.val % 3, by omega⟩
      have hp_blk : p = (Matrix.sudokuBlockEquiv 3 (k, ip), Matrix.sudokuBlockEquiv 3 (l, jp)) := by
        rw [hp_eq, boxCell_eq_sudokuBlockEquiv]
      have hq_blk : boxCell p.1 p.2 i j =
          (Matrix.sudokuBlockEquiv 3 (k, i), Matrix.sudokuBlockEquiv 3 (l, j)) :=
        boxCell_eq_sudokuBlockEquiv p.1 p.2 i j
      have hpair : (ip, jp) = (i, j) := by
        apply hbox k l
        have h1 :
            M (Matrix.sudokuBlockEquiv 3 (k, ip)) (Matrix.sudokuBlockEquiv 3 (l, jp)) = d := by
          simpa [hp_blk] using hp
        have h2 :
            M (Matrix.sudokuBlockEquiv 3 (k, i)) (Matrix.sudokuBlockEquiv 3 (l, j)) = d := by
          simpa [hq_blk] using hq
        exact h1.trans h2.symm
      rcases Prod.mk.inj hpair with ⟨hiEq, hjEq⟩
      apply hne
      rw [hq_blk, hp_blk, hiEq, hjEq]

/-- Every solution of `G` witnesses that `G` itself is a valid partial Sudoku grid. -/
theorem isValidPartial_of_isSolutionOf {G : PartialGrid} {M : CompleteGrid}
    (hsol : IsSolutionOf G M) : IsValidPartial G :=
  isValidPartial_of_extends hsol.2 ((isValidPartial_ofComplete_iff M).mpr hsol.1)

/-- Placing digit `d` into an empty cell `p` of a valid partial grid preserves `IsValidPartial`
iff `isValidMove G p.1 p.2 d = true`. -/
theorem isValidPartial_setCell_some_iff {G : PartialGrid} (hG : IsValidPartial G) {p : Cell}
    (hp : G p.1 p.2 = none) (d : Digit) :
    IsValidPartial (setCell G p (some d)) ↔ isValidMove G p.1 p.2 d = true := by
  rw [isValidMove_eq_true_of_empty_iff G p.1 p.2 d hp]
  constructor
  · intro hvalid q hq hqd
    have hne : q ≠ p := by
      intro h
      rw [h] at hq
      exact not_mem_getAffectedCells_self p hq
    have h1 : setCell G p (some d) p.1 p.2 = some d := setCell_apply_self G p (some d)
    have h2 : setCell G p (some d) q.1 q.2 = some d := by
      rw [setCell_apply_of_ne G hne]
      exact hqd
    exact hvalid p q hq d h1 h2
  · intro hpeers q₁ q₂ hq x h1 h2
    by_cases h1p : q₁ = p
    · subst h1p
      have h2ne : q₂ ≠ q₁ := by
        intro h
        rw [h] at hq
        exact not_mem_getAffectedCells_self q₁ hq
      rw [setCell_apply_self] at h1
      have hxd : x = d := (Option.some.inj h1).symm
      subst hxd
      rw [setCell_apply_of_ne G h2ne] at h2
      exact hpeers q₂ hq h2
    · by_cases h2p : q₂ = p
      · subst h2p
        rw [setCell_apply_self] at h2
        have hxd : x = d := (Option.some.inj h2).symm
        subst hxd
        rw [setCell_apply_of_ne G h1p] at h1
        exact hpeers q₁ ((mem_getAffectedCells_comm q₁ q₂).mp hq) h1
      · rw [setCell_apply_of_ne G h1p] at h1
        rw [setCell_apply_of_ne G h2p] at h2
        exact hG q₁ q₂ hq x h1 h2

/-- If `M` solves `G` and `G p.1 p.2 = none`, then placing `M p.1 p.2` at `p` is a valid move. -/
theorem isValidMove_of_isSolutionOf {G : PartialGrid} {M : CompleteGrid}
    (hsol : IsSolutionOf G M) {p : Cell} (hp : G p.1 p.2 = none) :
    isValidMove G p.1 p.2 (M p.1 p.2) = true := by
  rw [isValidMove_eq_true_of_empty_iff G p.1 p.2 (M p.1 p.2) hp]
  intro q hq hqd
  have hMvalid : IsValidPartial (ofComplete M) := (isValidPartial_ofComplete_iff M).mpr hsol.1
  exact hMvalid p q hq (M p.1 p.2) rfl (hsol.2 q.1 q.2 (M p.1 p.2) hqd)

/-- Linear row-major index $9 r + c \in \{0, \dots, 80\}$ of a cell `(r, c)`. -/
def cellIndex (p : Cell) : ℕ :=
  9 * p.1.val + p.2.val

lemma cellIndex_lt (p : Cell) : cellIndex p < 81 := by
  unfold cellIndex
  have h1 : p.1.val < 9 := p.1.isLt
  have h2 : p.2.val < 9 := p.2.isLt
  omega

lemma cellIndex_zero : cellIndex ((0 : Fin (3 ^ 2)), (0 : Fin (3 ^ 2))) = 0 := by
  decide

lemma cellIndex_injective : Function.Injective cellIndex := by
  intro p q h
  unfold cellIndex at h
  have hp1 : p.1.val < 9 := p.1.isLt
  have hp2 : p.2.val < 9 := p.2.isLt
  have hq1 : q.1.val < 9 := q.1.isLt
  have hq2 : q.2.val < 9 := q.2.isLt
  ext <;> omega

/-- All 81 cells of the $9 \times 9$ grid listed in row-major order `(0,0), (0,1), ..., (8,8)`. -/
def rowMajorCells : List Cell :=
  (List.finRange (3 ^ 2)).flatMap (fun i ↦ (List.finRange (3 ^ 2)).map (fun j ↦ (i, j)))

lemma mem_rowMajorCells (p : Cell) : p ∈ rowMajorCells := by
  simp only [rowMajorCells, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  exact ⟨p.1, p.2, rfl⟩

lemma length_rowMajorCells : rowMajorCells.length = 81 := by
  decide

lemma nodup_rowMajorCells : rowMajorCells.Nodup := by
  decide

lemma pairwise_cellIndex_lt_rowMajorCells :
    rowMajorCells.Pairwise (fun p q ↦ cellIndex p < cellIndex q) := by
  decide

lemma rowMajorCells_getLast? :
    rowMajorCells.getLast? = some ((8 : Fin (3 ^ 2)), (8 : Fin (3 ^ 2))) := by
  decide

/-- `FindEmpty(grid)` (Fig. 2, `main.tex:125-138`): scans the $9 \times 9$ grid in row-major order
and returns the first empty cell `(i, j)` with `grid[i][j] = 0`, or `none` if all cells are
filled. -/
def findEmpty (G : PartialGrid) : Option Cell :=
  rowMajorCells.find? (fun p ↦ (G p.1 p.2).isNone)

/-- `findEmpty G` returns `none` iff the grid is completely filled (`main.tex:135, 145`). -/
theorem findEmpty_eq_none_iff (G : PartialGrid) :
    findEmpty G = none ↔ IsComplete G := by
  rw [findEmpty, List.find?_eq_none, isComplete_iff]
  constructor
  · intro h r c
    have hfalse := h (r, c) (mem_rowMajorCells (r, c))
    cases hval : G r c with
    | none => simp [hval] at hfalse
    | some _ => rfl
  · intro h p _
    have hs := h p.1 p.2
    cases hval : G p.1 p.2 with
    | none => simp [hval] at hs
    | some _ => simp

/-- Exact specification of `findEmpty`: it returns `some p` iff `p` is empty and every cell
preceding `p` in row-major order is already filled. -/
theorem findEmpty_eq_some_iff (G : PartialGrid) (p : Cell) :
    findEmpty G = some p ↔
      G p.1 p.2 = none ∧ ∀ q : Cell, cellIndex q < cellIndex p → (G q.1 q.2).isSome := by
  rw [findEmpty, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hpNone, xs, ys, hsplit, hxs⟩
    have hp_eq : G p.1 p.2 = none := by
      cases hval : G p.1 p.2 with
      | none => rfl
      | some _ => simp [hval] at hpNone
    refine ⟨hp_eq, ?_⟩
    intro q hlt
    have hq_mem : q ∈ xs ++ p :: ys := hsplit ▸ mem_rowMajorCells q
    have hpw : (xs ++ p :: ys).Pairwise (fun a b ↦ cellIndex a < cellIndex b) :=
      hsplit ▸ pairwise_cellIndex_lt_rowMajorCells
    rw [List.pairwise_append] at hpw
    rcases List.mem_append.mp hq_mem with hqxs | hqpys
    · have hfalse := hxs q hqxs
      cases hval : G q.1 q.2 with
      | none => simp [hval] at hfalse
      | some _ => rfl
    · rcases List.mem_cons.mp hqpys with rfl | hqys
      · exact absurd hlt (Nat.lt_irrefl _)
      · have hp_lt_q : cellIndex p < cellIndex q := (List.pairwise_cons.mp hpw.2.1).1 q hqys
        omega
  · rintro ⟨hpNone, hprev⟩
    have hp_mem : p ∈ rowMajorCells := mem_rowMajorCells p
    rcases List.append_of_mem hp_mem with ⟨xs, ys, hsplit⟩
    refine ⟨by simp [hpNone], xs, ys, hsplit, ?_⟩
    intro q hqxs
    have hpw : (xs ++ p :: ys).Pairwise (fun a b ↦ cellIndex a < cellIndex b) :=
      hsplit ▸ pairwise_cellIndex_lt_rowMajorCells
    have hlt : cellIndex q < cellIndex p :=
      (List.pairwise_append.mp hpw).2.2 q hqxs p (List.mem_cons_self ..)
    have hsome := hprev q hlt
    cases hval : G q.1 q.2 with
    | none => simp [hval] at hsome
    | some _ => simp

/-- Canonical complete $9 \times 9$ Sudoku matrix obtained by reindexing
`Matrix.cyclicSudokuMatrix 3` from `SudokuEnumeration`. -/
def canonicalSudoku : CompleteGrid :=
  Matrix.reindex (Matrix.sudokuBlockEquiv 3) (Matrix.sudokuBlockEquiv 3)
    (Matrix.cyclicSudokuMatrix 3)

/-- `canonicalSudoku` is a valid $9 \times 9$ Sudoku matrix in `PaperLib`'s canonical sense. -/
theorem isSudokuMatrixFinSq_canonicalSudoku :
    Matrix.IsSudokuMatrixFinSq (n := 3) canonicalSudoku := by
  unfold canonicalSudoku
  rw [Matrix.isSudokuMatrixFinSq_reindex_sudokuBlockEquiv_iff]
  exact Matrix.isSudokuMatrix_cyclicSudokuMatrix 3

lemma canonicalSudoku_00 : canonicalSudoku 0 0 = 0 := by
  decide

lemma canonicalSudoku_01 : canonicalSudoku 0 1 = 1 := by
  decide

lemma canonicalSudoku_30 : canonicalSudoku 3 0 = 1 := by
  decide

/-- The empty $9 \times 9$ grid (all entries `none`, encoding all `0`s; `main.tex:97, 166`). -/
def emptyGrid : PartialGrid :=
  fun _ _ ↦ none

@[simp]
lemma emptyGrid_apply (r c : Fin (3 ^ 2)) : emptyGrid r c = none := by
  unfold emptyGrid
  rfl

/-- The all-empty $9 \times 9$ grid is a valid partial Sudoku grid. -/
theorem isValidPartial_emptyGrid : IsValidPartial emptyGrid := by
  intro p q _ d hp
  simp [emptyGrid] at hp

/-- The all-empty $9 \times 9$ grid admits `canonicalSudoku` as a valid solution. -/
theorem isSolutionOf_emptyGrid_canonicalSudoku :
    IsSolutionOf emptyGrid canonicalSudoku :=
  ⟨isSudokuMatrixFinSq_canonicalSudoku, fun _ _ _ h ↦ by simp [emptyGrid] at h⟩

end Papers.arxiv_2507_09708
