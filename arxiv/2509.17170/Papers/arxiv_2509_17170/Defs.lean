module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Theo Koss, Nicholas Mayers, and Alex Moon, "Two combinatorial puzzles arising from the theory
of Kohnert polynomials", arXiv:2509.17170 (v1), https://arxiv.org/abs/2509.17170v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Kohnert Move Puzzles

Foundational types and definitions for the Kohnert move puzzles of Koss, Mayers, and Moon:
finite cell diagrams in `ℕ+ × ℕ+`, row/column slices and weights, empty positions, Kohnert
moves `K(D, r)`, single steps, Kohnert reachability (`D₂ ⪯ D₁`), minimal diagrams, and valid
Kohnert move sequences (`KSeq`).

## Source correspondence

- `Paper.tex` (Section `\label{sec:prelim}`, lines 179–224).
-/

public section

namespace Papers.arxiv_2509_17170

/-- A diagram is a finite set of unit cell coordinates `(r, c)` in the first quadrant `ℕ+ × ℕ+`,
where `r` is the row index (bottom to top) and `c` is the column index (left to right). -/
abbrev Diagram := Finset (ℕ+ × ℕ+)

/-- The finite set of columns occupied by cells in row `r` of diagram `D`. -/
@[expose] def rowCells (D : Diagram) (r : ℕ+) : Finset ℕ+ :=
  (D.filter (fun p ↦ p.1 = r)).image Prod.snd

theorem rowCells_def (D : Diagram) (r : ℕ+) :
    rowCells D r = (D.filter (fun p ↦ p.1 = r)).image Prod.snd := rfl

@[simp, grind =]
theorem mem_rowCells_iff {D : Diagram} {r c : ℕ+} : c ∈ rowCells D r ↔ (r, c) ∈ D := by
  simp only [rowCells, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hmem, hr⟩, hc⟩ ↦ hr ▸ hc ▸ hmem, fun h ↦ ⟨r, c, ⟨h, rfl⟩, rfl⟩⟩

/-- The finite set of rows occupied by cells in column `c` of diagram `D`. -/
@[expose] def colCells (D : Diagram) (c : ℕ+) : Finset ℕ+ :=
  (D.filter (fun p ↦ p.2 = c)).image Prod.fst

theorem colCells_def (D : Diagram) (c : ℕ+) :
    colCells D c = (D.filter (fun p ↦ p.2 = c)).image Prod.fst := rfl

@[simp, grind =]
theorem mem_colCells_iff {D : Diagram} {c r : ℕ+} : r ∈ colCells D c ↔ (r, c) ∈ D := by
  simp only [colCells, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hmem, hc⟩, hr⟩ ↦ hr ▸ hc ▸ hmem, fun h ↦ ⟨r, c, ⟨h, rfl⟩, rfl⟩⟩

/-- The number of cells in column `c` of diagram `D`. -/
@[expose] def colCount (D : Diagram) (c : ℕ+) : ℕ := (colCells D c).card
theorem colCount_def (D : Diagram) (c : ℕ+) : colCount D c = (colCells D c).card := rfl

/-- The number of cells in row `r` of diagram `D`. -/
@[expose] def rowCount (D : Diagram) (r : ℕ+) : ℕ := (rowCells D r).card
theorem rowCount_def (D : Diagram) (r : ℕ+) : rowCount D r = (rowCells D r).card := rfl

/-- The finite set of nonempty columns of diagram `D`. -/
@[expose] def nonemptyCols (D : Diagram) : Finset ℕ+ := D.image Prod.snd
theorem nonemptyCols_def (D : Diagram) : nonemptyCols D = D.image Prod.snd := rfl

@[simp, grind =]
theorem mem_nonemptyCols_iff {D : Diagram} {c : ℕ+} :
    c ∈ nonemptyCols D ↔ ∃ r : ℕ+, (r, c) ∈ D := by
  simp only [nonemptyCols, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨r, _, hmem, hc⟩ ↦ hc ▸ ⟨r, hmem⟩, fun ⟨r, h⟩ ↦ ⟨r, c, h, rfl⟩⟩

/-- The finite set of nonempty rows of diagram `D`. -/
@[expose] def nonemptyRows (D : Diagram) : Finset ℕ+ := D.image Prod.fst
theorem nonemptyRows_def (D : Diagram) : nonemptyRows D = D.image Prod.fst := rfl

@[simp, grind =]
theorem mem_nonemptyRows_iff {D : Diagram} {r : ℕ+} :
    r ∈ nonemptyRows D ↔ ∃ c : ℕ+, (r, c) ∈ D := by
  simp only [nonemptyRows, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨_, c, hmem, hr⟩ ↦ hr ▸ ⟨c, hmem⟩, fun ⟨c, h⟩ ↦ ⟨r, c, h, rfl⟩⟩

/-- The largest row index occupied by a cell in `D`, or `0` if `D` is empty. -/
@[expose] def maxRow (D : Diagram) : ℕ := (nonemptyRows D).sup (fun r ↦ (r : ℕ))
theorem maxRow_def (D : Diagram) : maxRow D = (nonemptyRows D).sup (fun r ↦ (r : ℕ)) := rfl

/-- The largest column index occupied by a cell in `D`, or `0` if `D` is empty. -/
@[expose] def maxCol (D : Diagram) : ℕ := (nonemptyCols D).sup (fun c ↦ (c : ℕ))
theorem maxCol_def (D : Diagram) : maxCol D = (nonemptyCols D).sup (fun c ↦ (c : ℕ)) := rfl

/-- The topmost occupied row index in column `c` of diagram `D`, or `0` if column `c` is empty. -/
@[expose] def topRowNat (D : Diagram) (c : ℕ+) : ℕ := (colCells D c).sup (fun r ↦ (r : ℕ))
theorem topRowNat_def (D : Diagram) (c : ℕ+) :
    topRowNat D c = (colCells D c).sup (fun r ↦ (r : ℕ)) := rfl

/-- The topmost occupied row in a nonempty column `c` of diagram `D`. -/
@[expose] def topRow (D : Diagram) (c : ℕ+) (hc : c ∈ nonemptyCols D) : ℕ+ :=
  (colCells D c).max' (let ⟨r, hr⟩ := mem_nonemptyCols_iff.mp hc; ⟨r, mem_colCells_iff.mpr hr⟩)
theorem topRow_def (D : Diagram) (c : ℕ+) (hc : c ∈ nonemptyCols D) :
    topRow D c hc =
      (colCells D c).max'
        (let ⟨r, hr⟩ := mem_nonemptyCols_iff.mp hc; ⟨r, mem_colCells_iff.mpr hr⟩) :=
  rfl

/-- The row weight of `D`: the list `(r_1, ..., r_m)` of row cell counts up to `maxRow D`. -/
@[expose] def rowWeight (D : Diagram) : List ℕ :=
  List.ofFn (fun i : Fin (maxRow D) ↦ rowCount D i.1.succPNat)
theorem rowWeight_def (D : Diagram) :
    rowWeight D = List.ofFn (fun i : Fin (maxRow D) ↦ rowCount D i.1.succPNat) := rfl
@[simp, grind =] theorem length_rowWeight (D : Diagram) : (rowWeight D).length = maxRow D :=
  List.length_ofFn

/-- The column weight of `D`: the list `(c_1, ..., c_n)` of column cell counts up to
`maxCol D`. -/
@[expose] def colWeight (D : Diagram) : List ℕ :=
  List.ofFn (fun i : Fin (maxCol D) ↦ colCount D i.1.succPNat)
theorem colWeight_def (D : Diagram) :
    colWeight D = List.ofFn (fun i : Fin (maxCol D) ↦ colCount D i.1.succPNat) := rfl
@[simp, grind =] theorem length_colWeight (D : Diagram) : (colWeight D).length = maxCol D :=
  List.length_ofFn

/-- The finite set of empty positions of `D`: positions `(r, c) ∉ D` lying strictly below at
least one cell `(\tilde{r}, c) ∈ D` in the same column. -/
@[expose] def emptyPositions (D : Diagram) : Finset (ℕ+ × ℕ+) :=
  ((Finset.range (maxRow D)).image Nat.succPNat ×ˢ nonemptyCols D).filter
    (fun p ↦ p ∉ D ∧ (p.1 : ℕ) < topRowNat D p.2)
theorem emptyPositions_def (D : Diagram) :
    emptyPositions D =
      ((Finset.range (maxRow D)).image Nat.succPNat ×ˢ nonemptyCols D).filter
        (fun p ↦ p ∉ D ∧ (p.1 : ℕ) < topRowNat D p.2) := rfl

/-- `(r, c)` is the rightmost cell in row `r` of diagram `D`. -/
@[expose] def IsRightmostInRow (D : Diagram) (r c : ℕ+) : Prop :=
  (r, c) ∈ D ∧ ∀ c' : ℕ+, (r, c') ∈ D → c' ≤ c
theorem isRightmostInRow_def (D : Diagram) (r c : ℕ+) :
    IsRightmostInRow D r c ↔ (r, c) ∈ D ∧ ∀ c' : ℕ+, (r, c') ∈ D → c' ≤ c := Iff.rfl

/-- `(r', c)` is the first (highest) empty position strictly below `(r, c)` in column `c` of
diagram `D`. -/
@[expose] def IsKohnertTarget (D : Diagram) (r r' c : ℕ+) : Prop :=
  r' < r ∧ (r', c) ∉ D ∧ ∀ s : ℕ+, r' < s → s < r → (s, c) ∈ D
theorem isKohnertTarget_def (D : Diagram) (r r' c : ℕ+) :
    IsKohnertTarget D r r' c ↔ r' < r ∧ (r', c) ∉ D ∧ ∀ s : ℕ+, r' < s → s < r → (s, c) ∈ D :=
  Iff.rfl

/-- The Kohnert move `K(D, r)` at row `r`: moves the rightmost cell `(r, c)` in row `r` to the
first unoccupied position `(r', c)` strictly below it in column `c`, or leaves `D` unchanged if
row `r` is empty or no such position exists. -/
@[expose] def kohnertMove (D : Diagram) (r : ℕ+) : Diagram :=
  if hr : (rowCells D r).Nonempty then
    let c := (rowCells D r).max' hr
    let below := (Finset.Ico 1 r).filter (fun s ↦ (s, c) ∉ D)
    if hb : below.Nonempty then insert (below.max' hb, c) (D.erase (r, c)) else D
  else D
theorem kohnertMove_def (D : Diagram) (r : ℕ+) :
    kohnertMove D r =
      if hr : (rowCells D r).Nonempty then
        let c := (rowCells D r).max' hr
        let below := (Finset.Ico 1 r).filter (fun s ↦ (s, c) ∉ D)
        if hb : below.Nonempty then insert (below.max' hb, c) (D.erase (r, c)) else D
      else D := rfl

/-- The sum of the row indices of all cells in diagram `D`. -/
@[expose] def rowSum (D : Diagram) : ℕ := ∑ p ∈ D, (p.1 : ℕ)
theorem rowSum_def (D : Diagram) : rowSum D = ∑ p ∈ D, (p.1 : ℕ) := rfl

/-- Applying a sequence of Kohnert moves to diagram `D` from left to right. -/
@[expose] def applyMoves (D : Diagram) (seq : List ℕ+) : Diagram := seq.foldl kohnertMove D
theorem applyMoves_def (D : Diagram) (seq : List ℕ+) :
    applyMoves D seq = seq.foldl kohnertMove D := rfl
@[simp, grind =] theorem applyMoves_nil (D : Diagram) : applyMoves D [] = D := rfl
@[simp, grind =] theorem applyMoves_cons (D : Diagram) (r : ℕ+) (rs : List ℕ+) :
    applyMoves D (r :: rs) = applyMoves (kohnertMove D r) rs := rfl
@[simp, grind =] theorem applyMoves_append (D : Diagram) (s₁ s₂ : List ℕ+) :
    applyMoves D (s₁ ++ s₂) = applyMoves (applyMoves D s₁) s₂ := List.foldl_append

/-- A single nontrivial Kohnert move transforming `D` into `D'`. -/
@[expose] def KohnertStep (D D' : Diagram) : Prop := ∃ r : ℕ+, kohnertMove D r = D' ∧ D' ≠ D
theorem kohnertStep_def (D D' : Diagram) :
    KohnertStep D D' ↔ ∃ r : ℕ+, kohnertMove D r = D' ∧ D' ≠ D := Iff.rfl

/-- The Kohnert partial order: `KohnertLe D₂ D₁` (`D₂ ⪯ D₁`) holds when `D₂` is obtainable from
`D₁` by a (possibly empty) sequence of nontrivial Kohnert moves. -/
@[expose] def KohnertLe (D₂ D₁ : Diagram) : Prop := Relation.ReflTransGen KohnertStep D₁ D₂
theorem kohnertLe_def (D₂ D₁ : Diagram) :
    KohnertLe D₂ D₁ ↔ Relation.ReflTransGen KohnertStep D₁ D₂ := Iff.rfl
theorem kohnertLe_refl (D : Diagram) : KohnertLe D D := Relation.ReflTransGen.refl
theorem KohnertStep.kohnertLe {D₁ D₂ : Diagram} (h : KohnertStep D₁ D₂) : KohnertLe D₂ D₁ :=
  Relation.ReflTransGen.single h
theorem KohnertLe.trans {D₃ D₂ D₁ : Diagram} (h₁ : KohnertLe D₃ D₂) (h₂ : KohnertLe D₂ D₁) :
    KohnertLe D₃ D₁ := Relation.ReflTransGen.trans h₂ h₁

/-- A diagram is minimal if every Kohnert move fixes it. -/
@[expose] def IsMinimalDiagram (D : Diagram) : Prop := ∀ r : ℕ+, kohnertMove D r = D
theorem isMinimalDiagram_def (D : Diagram) :
    IsMinimalDiagram D ↔ ∀ r : ℕ+, kohnertMove D r = D := Iff.rfl

/-- A list of rows `seq` is a valid Kohnert sequence from `D` to `D'` (`seq ∈ KSeq(D, D')`)
when every step is a nontrivial Kohnert move and the final diagram is `D'`. -/
@[expose] def IsValidKohnertSeq : Diagram → Diagram → List ℕ+ → Prop
  | D, D', [] => D = D'
  | D, D', r :: rs => kohnertMove D r ≠ D ∧ IsValidKohnertSeq (kohnertMove D r) D' rs

/-- Computable decidability of `IsValidKohnertSeq`. -/
instance instDecidableIsValidKohnertSeq :
    ∀ (D D' : Diagram) (seq : List ℕ+), Decidable (IsValidKohnertSeq D D' seq)
  | D, D', [] => inferInstanceAs (Decidable (D = D'))
  | D, D', r :: rs =>
    @instDecidableAnd _ _ _ (instDecidableIsValidKohnertSeq (kohnertMove D r) D' rs)

@[simp, grind =] theorem isValidKohnertSeq_nil {D D' : Diagram} :
    IsValidKohnertSeq D D' [] ↔ D = D' := Iff.rfl
@[simp, grind =] theorem isValidKohnertSeq_cons {D D' : Diagram} {r : ℕ+} {rs : List ℕ+} :
    IsValidKohnertSeq D D' (r :: rs) ↔
      kohnertMove D r ≠ D ∧ IsValidKohnertSeq (kohnertMove D r) D' rs := Iff.rfl

end Papers.arxiv_2509_17170
