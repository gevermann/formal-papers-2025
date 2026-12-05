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

public import Papers.arxiv_2507_09708.Defs
public import Papers.arxiv_2507_09708.Backtracking
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Heuristic Constraint-Propagation Solver (MRV + LCV) (`arXiv:2507.09708`)

This module formalizes (under standard Lean axioms) the heuristic-based Sudoku solver of
Section 3.4.2 of `arXiv:2507.09708`:

* `InitializePossibilities` (Fig. 10, `main.tex:352-374`),
* `FindMostConstrainedCell` (Fig. 11, `main.tex:377-394`, MRV selection),
* LCV value ordering (`main.tex:71, 231-232`),
* `Heuristics` (Fig. 7, `main.tex:253-297`) and `SolveSudokuWithHeuristics` (Fig. 6,
  `main.tex:240-250`), parameterized over arbitrary value-ordering policies (covering canonical
  order, LCV order, and randomized permutations via `useRandomization`),
* exact recursive-call counting (`heuristicsSteps`, `solveWithHeuristicsSteps`), immediate
  dead-end pruning, and the zero-backtrack naked-single cascade theorem.

## Main definitions

* `Papers.arxiv_2507_09708.Possibilities`, `Papers.arxiv_2507_09708.possDom`,
  `Papers.arxiv_2507_09708.possSet`, `Papers.arxiv_2507_09708.PossibilitiesInvariant`
* `Papers.arxiv_2507_09708.initializePossibilities` (Fig. 10, `main.tex:352-374`)
* `Papers.arxiv_2507_09708.propagateMove` (Fig. 7 lines 275–282, `main.tex:275-282`)
* `Papers.arxiv_2507_09708.findMostConstrainedCell` (Fig. 11, `main.tex:377-394`)
* `Papers.arxiv_2507_09708.lcvEliminationCount`, `Papers.arxiv_2507_09708.lcvSort`,
  `Papers.arxiv_2507_09708.lcvValueOrder` (`main.tex:71, 231-232`)
* `Papers.arxiv_2507_09708.heuristics` (Fig. 7, `main.tex:253-297`),
  `Papers.arxiv_2507_09708.solveSudokuWithHeuristics` (Fig. 6, `main.tex:240-250`),
  `Papers.arxiv_2507_09708.heuristicsSteps`, `Papers.arxiv_2507_09708.solveWithHeuristicsSteps`

## Main results

* `Papers.arxiv_2507_09708.initializePossibilities_invariant` and
  `Papers.arxiv_2507_09708.propagateMove_invariant`: exact forward-checking invariant.
* `Papers.arxiv_2507_09708.findMostConstrainedCell_spec`: MRV cardinality minimality.
* `Papers.arxiv_2507_09708.findMostConstrainedCell_literal_mismatch`: formalization-note
  witness for the loop-variable return typo `(row, col)` vs `best_cell` on `main.tex:391`.
* `Papers.arxiv_2507_09708.solveSudokuWithHeuristics_sound`,
  `Papers.arxiv_2507_09708.solveSudokuWithHeuristics_complete`,
  `Papers.arxiv_2507_09708.solve_isSome_iff_heuristics_isSome`: exact solver equivalence.
* `Papers.arxiv_2507_09708.heuristicsSteps_eq_one_of_deadEnd` and
  `Papers.arxiv_2507_09708.heuristicsSteps_eq_card_add_one_of_all_nakedSingles`: immediate
  dead-end pruning and zero-backtrack naked-single resolution.
-/

public section

namespace Papers.arxiv_2507_09708

/-- Dictionary mapping each empty cell to its finite set of candidate digits, and filled cells to
`none` (modeling `possibilities` in Figs. 6, 7, 10, 11). -/
abbrev Possibilities : Type := Cell → Option (Finset Digit)

/-- Set of cells currently present as keys in the `possibilities` dictionary. -/
def possDom (P : Possibilities) : Finset Cell :=
  Finset.univ.filter (fun p : Cell ↦ (P p).isSome)

lemma mem_possDom_iff (P : Possibilities) (p : Cell) :
    p ∈ possDom P ↔ (P p).isSome := by
  simp [possDom]

/-- Candidate digit set stored at cell `p` (defaulting to `∅` if `p` is absent). -/
def possSet (P : Possibilities) (p : Cell) : Finset Digit :=
  (P p).getD ∅

lemma possSet_eq_of_some {P : Possibilities} {p : Cell} {S : Finset Digit} (h : P p = some S) :
    possSet P p = S := by
  simp [possSet, h]

lemma possSet_eq_empty_of_none {P : Possibilities} {p : Cell} (h : P p = none) :
    possSet P p = ∅ := by
  simp [possSet, h]

/-- Exact forward-checking candidate-set invariant between a partial grid `board` and its
`possibilities` map `P`: the domain of `P` is the set of empty cells of `board`, and each empty
cell's entry equals its exact set of legal moves. -/
def PossibilitiesInvariant (board : PartialGrid) (P : Possibilities) : Prop :=
  (∀ p : Cell, (P p).isSome ↔ board p.1 p.2 = none) ∧
    (∀ p : Cell, ∀ S : Finset Digit, P p = some S →
      ∀ d : Digit, d ∈ S ↔ isValidMove board p.1 p.2 d = true)

lemma possibilitiesInvariant_iff (board : PartialGrid) (P : Possibilities) :
    PossibilitiesInvariant board P ↔
      (∀ p : Cell, (P p).isSome ↔ board p.1 p.2 = none) ∧
        (∀ p : Cell, ∀ S : Finset Digit, P p = some S →
          ∀ d : Digit, d ∈ S ↔ isValidMove board p.1 p.2 d = true) :=
  Iff.rfl

/-- Under `PossibilitiesInvariant`, the dictionary domain equals `emptyCells board`. -/
theorem possDom_eq_emptyCells_of_invariant {board : PartialGrid} {P : Possibilities}
    (hinv : PossibilitiesInvariant board P) :
    possDom P = emptyCells board := by
  ext p
  rw [mem_possDom_iff, mem_emptyCells_iff]
  exact hinv.1 p

/-- Under `PossibilitiesInvariant`, every candidate digit `d ∈ P p` automatically passes
`isValidMove` (justifying the check on Fig. 7 line 272). -/
theorem isValidMove_of_mem_possibilities {board : PartialGrid} {P : Possibilities}
    (hinv : PossibilitiesInvariant board P) {p : Cell} {S : Finset Digit}
    (hp : P p = some S) {d : Digit} (hd : d ∈ S) :
    isValidMove board p.1 p.2 d = true :=
  (hinv.2 p S hp d).mp hd

/-- `InitializePossibilities(board)` (Fig. 10, `main.tex:352-374`): assigns every empty cell
`{1..9}` minus all digits appearing in its affected peer cells, and `none` to filled cells. -/
def initializePossibilities (board : PartialGrid) : Possibilities :=
  fun p ↦
    match board p.1 p.2 with
    | some _ => none
    | none =>
      some (Finset.univ.filter (fun d : Digit ↦
        ∀ q ∈ getAffectedCells p, board q.1 q.2 ≠ some d))

/-- `InitializePossibilities` establishes `PossibilitiesInvariant` on every partial grid
(`main.tex:352-374`). -/
theorem initializePossibilities_invariant (board : PartialGrid) :
    PossibilitiesInvariant board (initializePossibilities board) := by
  constructor
  · intro p
    unfold initializePossibilities
    cases h : board p.1 p.2 <;> simp
  · intro p S hp d
    unfold initializePossibilities at hp
    cases h : board p.1 p.2 with
    | some v => simp [h] at hp
    | none =>
      rw [h] at hp
      have hS := Option.some.inj hp
      subst hS
      rw [Finset.mem_filter, isValidMove_eq_true_of_empty_iff board p.1 p.2 d h]
      simp

/-- Forward-checking update of `possibilities` after placing digit `d` at cell `p` (Fig. 7 lines
275–282, `main.tex:275-282`): removes key `p` and removes `d` from every affected peer's candidate
set. -/
def propagateMove (P : Possibilities) (p : Cell) (d : Digit) : Possibilities :=
  fun q ↦
    if q = p then
      none
    else if q ∈ getAffectedCells p then
      (P q).map (fun S ↦ S.erase d)
    else
      P q

lemma propagateMove_apply_self (P : Possibilities) (p : Cell) (d : Digit) :
    propagateMove P p d p = none := by
  simp [propagateMove]

lemma propagateMove_apply_peer (P : Possibilities) {p q : Cell} (hq : q ∈ getAffectedCells p)
    (d : Digit) :
    propagateMove P p d q = (P q).map (fun S ↦ S.erase d) := by
  have hne : q ≠ p := by
    intro h
    rw [h] at hq
    exact not_mem_getAffectedCells_self p hq
  simp [propagateMove, hne, hq]

lemma propagateMove_apply_nonpeer (P : Possibilities) {p q : Cell} (hne : q ≠ p)
    (hnot : q ∉ getAffectedCells p) (d : Digit) :
    propagateMove P p d q = P q := by
  simp [propagateMove, hne, hnot]

/-- Forward checking removes `p` from the active dictionary domain `possDom`. -/
theorem possDom_propagateMove (P : Possibilities) (p : Cell) (d : Digit) :
    possDom (propagateMove P p d) = (possDom P).erase p := by
  ext q
  simp only [mem_possDom_iff, Finset.mem_erase, propagateMove]
  by_cases hqp : q = p
  · subst hqp
    simp
  · by_cases hpeer : q ∈ getAffectedCells p
    · simp only [hqp, ↓reduceIte, hpeer, ne_eq, not_false_eq_true, true_and]
      cases P q <;> simp
    · simp [hqp, hpeer]

/-- Whenever `p` is present in `P`, `propagateMove P p d` strictly decreases `(possDom P).card`.
-/
theorem card_possDom_propagateMove_lt {P : Possibilities} {p : Cell} (hp : (P p).isSome)
    (d : Digit) :
    (possDom (propagateMove P p d)).card < (possDom P).card := by
  rw [possDom_propagateMove]
  exact Finset.card_erase_lt_of_mem ((mem_possDom_iff P p).mpr hp)

/-- Forward-checking invariant preservation (Fig. 7 lines 273–282): placing digit `d` at an active
empty cell `p` and applying `propagateMove` preserves `PossibilitiesInvariant`. -/
theorem propagateMove_invariant {board : PartialGrid} {P : Possibilities}
    (hinv : PossibilitiesInvariant board P) {p : Cell} (hp : (P p).isSome) (d : Digit) :
    PossibilitiesInvariant (setCell board p (some d)) (propagateMove P p d) := by
  constructor
  · intro q
    by_cases hqp : q = p
    · subst hqp
      simp [propagateMove_apply_self, setCell_apply_self]
    · by_cases hpeer : q ∈ getAffectedCells p
      · rw [propagateMove_apply_peer P hpeer d, setCell_apply_of_ne board hqp]
        cases hPq : P q with
        | none =>
          simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff]
          intro hnone
          have hs := (hinv.1 q).mpr hnone
          simp [hPq] at hs
        | some S =>
          simp only [Option.map_some, Option.isSome_some, true_iff]
          exact (hinv.1 q).mp (by simp [hPq])
      · rw [propagateMove_apply_nonpeer P hqp hpeer d, setCell_apply_of_ne board hqp]
        exact hinv.1 q
  · intro q T hq x
    by_cases hqp : q = p
    · subst hqp
      rw [propagateMove_apply_self] at hq
      simp at hq
    · have hqEmpty : board q.1 q.2 = none := by
        have hdom : (propagateMove P p d q).isSome := by simp [hq]
        have hqSome : (P q).isSome := by
          by_cases hpeer : q ∈ getAffectedCells p
          · rw [propagateMove_apply_peer P hpeer d] at hdom
            simpa using hdom
          · rwa [propagateMove_apply_nonpeer P hqp hpeer d] at hdom
        exact (hinv.1 q).mp hqSome
      have hqEmpty' : setCell board p (some d) q.1 q.2 = none := by
        rw [setCell_apply_of_ne board hqp]
        exact hqEmpty
      rw [isValidMove_eq_true_of_empty_iff _ q.1 q.2 x hqEmpty']
      by_cases hpeer : q ∈ getAffectedCells p
      · rw [propagateMove_apply_peer P hpeer d] at hq
        cases hPq : P q with
        | none => simp [hPq] at hq
        | some S =>
          rw [hPq] at hq
          simp only [Option.map_some, Option.some.injEq] at hq
          subst hq
          rw [Finset.mem_erase, hinv.2 q S hPq x,
            isValidMove_eq_true_of_empty_iff board q.1 q.2 x hqEmpty]
          constructor
          · rintro ⟨hxd, hvalid⟩ w hw
            by_cases hwp : w = p
            · subst hwp
              rw [setCell_apply_self]
              exact fun h ↦ hxd (Option.some.inj h).symm
            · rw [setCell_apply_of_ne board hwp]
              exact hvalid w hw
          · intro hvalid
            refine ⟨?_, ?_⟩
            · have hpq : p ∈ getAffectedCells q := (mem_getAffectedCells_comm q p).mpr hpeer
              have hne := hvalid p hpq
              rw [setCell_apply_self] at hne
              exact fun h ↦ hne (congrArg some h.symm)
            · intro w hw
              by_cases hwp : w = p
              · subst hwp
                have hpEmpty : board w.1 w.2 = none := (hinv.1 w).mp hp
                simp [hpEmpty]
              · have := hvalid w hw
                rwa [setCell_apply_of_ne board hwp] at this
      · rw [propagateMove_apply_nonpeer P hqp hpeer d] at hq
        rw [hinv.2 q T hq x, isValidMove_eq_true_of_empty_iff board q.1 q.2 x hqEmpty]
        have hpNotPeer : p ∉ getAffectedCells q := by
          intro hpq
          exact hpeer ((mem_getAffectedCells_comm q p).mp hpq)
        constructor
        · intro hvalid w hw
          have hwp : w ≠ p := by
            intro h
            rw [h] at hw
            exact hpNotPeer hw
          rw [setCell_apply_of_ne board hwp]
          exact hvalid w hw
        · intro hvalid w hw
          have hwp : w ≠ p := by
            intro h
            rw [h] at hw
            exact hpNotPeer hw
          have := hvalid w hw
          rwa [setCell_apply_of_ne board hwp] at this

/-- Recursive scan helper implementing the loop of `FindMostConstrainedCell` (Fig. 11,
`main.tex:383-390`), updating `(best_cell, best_values)` strictly whenever `|values| < min`. -/
def findMostConstrainedAux (P : Possibilities) :
    List Cell → ℕ → Option (Cell × Finset Digit) → Option (Cell × Finset Digit)
  | [], _, best => best
  | p :: rest, curMin, best =>
    match P p with
    | none => findMostConstrainedAux P rest curMin best
    | some S =>
      if S.card < curMin then
        findMostConstrainedAux P rest S.card (some (p, S))
      else
        findMostConstrainedAux P rest curMin best

/-- `FindMostConstrainedCell(possibilities)` (Fig. 11, `main.tex:377-394`): selects an empty cell
with the minimum number of remaining legal candidates (MRV heuristic), returning `none` iff no
empty cells remain. -/
def findMostConstrainedCell (P : Possibilities) : Option (Cell × Finset Digit) :=
  findMostConstrainedAux P rowMajorCells 10 none

private lemma findMostConstrainedAux_spec (P : Possibilities) (cells : List Cell) (curMin : ℕ)
    (best : Option (Cell × Finset Digit))
    (hbest : match best with
      | none => curMin = 10
      | some (b, B) => P b = some B ∧ B.card = curMin) :
    match findMostConstrainedAux P cells curMin best with
    | none => best = none ∧ ∀ q ∈ cells, P q = none
    | some (p, S) =>
      P p = some S ∧ S.card ≤ curMin ∧
        (∀ q ∈ cells, ∀ T, P q = some T → S.card ≤ T.card) := by
  induction cells generalizing curMin best with
  | nil =>
    unfold findMostConstrainedAux
    cases best with
    | none => exact ⟨rfl, fun _ h ↦ by cases h⟩
    | some bB =>
      rcases bB with ⟨b, B⟩
      exact ⟨hbest.1, le_of_eq hbest.2, fun _ h ↦ by cases h⟩
  | cons c rest ih =>
    unfold findMostConstrainedAux
    cases hPc : P c with
    | none =>
      have hres := ih curMin best hbest
      cases hfin : findMostConstrainedAux P rest curMin best with
      | none =>
        rw [hfin] at hres
        refine ⟨hres.1, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hrest
        · exact hPc
        · exact hres.2 q hrest
      | some pS =>
        rw [hfin] at hres
        rcases pS with ⟨p, S⟩
        refine ⟨hres.1, hres.2.1, ?_⟩
        intro q hq T hPq
        rcases List.mem_cons.mp hq with rfl | hrest
        · simp [hPc] at hPq
        · exact hres.2.2 q hrest T hPq
    | some C =>
      have hCle9 : C.card ≤ 9 := by
        have hle := Finset.card_le_univ C
        simpa using hle
      by_cases hlt : C.card < curMin
      · simp only [hlt, ↓reduceIte]
        have hres := ih C.card (some (c, C)) ⟨hPc, rfl⟩
        cases hfin : findMostConstrainedAux P rest C.card (some (c, C)) with
        | none =>
          rw [hfin] at hres
          simp at hres
        | some pS =>
          rw [hfin] at hres
          rcases pS with ⟨p, S⟩
          refine ⟨hres.1, le_of_lt (lt_of_le_of_lt hres.2.1 hlt), ?_⟩
          intro q hq T hPq
          rcases List.mem_cons.mp hq with rfl | hrest
          · rw [hPc] at hPq
            have hCT := Option.some.inj hPq
            subst hCT
            exact hres.2.1
          · exact hres.2.2 q hrest T hPq
      · simp only [hlt, ↓reduceIte]
        have hres := ih curMin best hbest
        cases hfin : findMostConstrainedAux P rest curMin best with
        | none =>
          rw [hfin] at hres
          rcases hres with ⟨hbn, _⟩
          subst hbn
          omega
        | some pS =>
          rw [hfin] at hres
          rcases pS with ⟨p, S⟩
          refine ⟨hres.1, hres.2.1, ?_⟩
          intro q hq T hPq
          rcases List.mem_cons.mp hq with rfl | hrest
          · rw [hPc] at hPq
            have hCT := Option.some.inj hPq
            subst hCT
            omega
          · exact hres.2.2 q hrest T hPq

/-- `findMostConstrainedCell P` returns `none` iff the dictionary `P` is empty (`main.tex:380`).
-/
theorem findMostConstrainedCell_eq_none_iff (P : Possibilities) :
    findMostConstrainedCell P = none ↔ possDom P = ∅ := by
  have hspec := findMostConstrainedAux_spec P rowMajorCells 10 none rfl
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hnone p hp
    rw [mem_possDom_iff] at hp
    unfold findMostConstrainedCell at hnone
    rw [hnone] at hspec
    have hPnone : P p = none := hspec.2 p (mem_rowMajorCells p)
    simp [hPnone] at hp
  · intro hempty
    unfold findMostConstrainedCell
    cases hfin : findMostConstrainedAux P rowMajorCells 10 none with
    | none => rfl
    | some pS =>
      rw [hfin] at hspec
      rcases pS with ⟨p, S⟩
      have hmem : p ∈ possDom P := by
        rw [mem_possDom_iff, hspec.1]
        rfl
      exact absurd hmem (hempty p)

/-- MRV Minimality of `FindMostConstrainedCell` (Fig. 11, `main.tex:377-394`): whenever `P` is
nonempty and `findMostConstrainedCell P = some (p, S)`, cell `p` has candidate set `S` and `S`
achieves the global minimum cardinality among all empty cells. -/
theorem findMostConstrainedCell_spec {P : Possibilities} {p : Cell} {S : Finset Digit}
    (h : findMostConstrainedCell P = some (p, S)) :
    P p = some S ∧ ∀ q : Cell, ∀ T : Finset Digit, P q = some T → S.card ≤ T.card := by
  have hspec := findMostConstrainedAux_spec P rowMajorCells 10 none rfl
  unfold findMostConstrainedCell at h
  rw [h] at hspec
  exact ⟨hspec.1, fun q T hPq ↦ hspec.2.2 q (mem_rowMajorCells q) T hPq⟩

/-- Whenever any active cell has an empty candidate set (`P q = some ∅`), MRV immediately selects
a cell with candidate set `∅`. -/
theorem findMostConstrainedCell_empty_of_deadEnd {P : Possibilities} {q : Cell}
    (hq : P q = some ∅) :
    ∃ p : Cell, findMostConstrainedCell P = some (p, ∅) := by
  cases hfin : findMostConstrainedCell P with
  | none =>
    have hempty := (findMostConstrainedCell_eq_none_iff P).mp hfin
    have hmem : q ∈ possDom P := by rw [mem_possDom_iff, hq]; rfl
    rw [hempty] at hmem
    cases hmem
  | some pS =>
    rcases pS with ⟨p, S⟩
    have hspec := findMostConstrainedCell_spec hfin
    have hcard : S.card ≤ (∅ : Finset Digit).card := hspec.2 q ∅ hq
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨p, by rw [hS]⟩

/-- Literal reading of Fig. 11 line 391 (`main.tex:391`), which updates `best_cell` in the loop
but returns the final loop variable `(row, col)` paired with `best_values`. Used solely to
witness the pseudocode typo noted in `README.md` (`## Formalization Notes`). -/
def findMostConstrainedCellLiteral (P : Possibilities) : Option (Cell × Finset Digit) :=
  match findMostConstrainedCell P with
  | none => none
  | some (_, S) =>
    match (rowMajorCells.filter (fun p ↦ (P p).isSome)).getLast? with
    | none => none
    | some lastCell => some (lastCell, S)

/-- Formalization-note witness (`main.tex:391`): on a concrete valid partial $9 \times 9$ Sudoku
grid where `(0, 0)` has only `1` remaining candidate (`0`) and `(8, 8)` has at least `2`
candidates (`0` and `1`), returning the final loop variable `(row, col)` instead of `best_cell`
pairs `(8, 8)` with a candidate set strictly different from `P (8, 8)`. -/
theorem findMostConstrainedCell_literal_mismatch :
    ∃ (G : PartialGrid) (p : Cell) (S T : Finset Digit),
      IsValidPartial G ∧
      findMostConstrainedCellLiteral (initializePossibilities G) = some (p, S) ∧
      initializePossibilities G p = some T ∧
      S ≠ T := by
  let G : PartialGrid := fun r c ↦ if r = 0 ∧ c ≠ 0 then some c else none
  have hValid : IsValidPartial G := by
    rw [isValidPartial_iff]
    intro p q hpeer d hp hq
    simp only [G] at hp hq
    split at hp
    · rename_i hp0
      split at hq
      · rename_i hq0
        have hd1 : p.2 = d := Option.some.inj hp
        have hd2 : q.2 = d := Option.some.inj hq
        have hEq : q = p := Prod.ext (hq0.1.trans hp0.1.symm) (hd2.trans hd1.symm)
        exact ((isPeer_iff p q).mp ((mem_getAffectedCells_iff p q).mp hpeer)).1 hEq
      · simp at hq
    · simp at hp
  let P := initializePossibilities G
  have hinv : PossibilitiesInvariant G P := initializePossibilities_invariant G
  have hp0_none : G 0 0 = none := by simp [G]
  have hp8_none : G 8 8 = none := by simp [G]
  have hp0_some : (P (0, 0)).isSome := (hinv.1 (0, 0)).mpr hp0_none
  have hp8_some : (P (8, 8)).isSome := (hinv.1 (8, 8)).mpr hp8_none
  cases hP0 : P (0, 0) with
  | none => simp [hP0] at hp0_some
  | some S0 =>
    cases hP8 : P (8, 8) with
    | none => simp [hP8] at hp8_some
    | some T =>
      have hS0_sub : S0 ⊆ {0} := by
        intro d hd
        rw [Finset.mem_singleton]
        by_contra hd0
        have hval := (hinv.2 (0, 0) S0 hP0 d).mp hd
        have hpeer : (0, d) ∈ getAffectedCells (0, 0) := by
          rw [mem_getAffectedCells_iff, isPeer_iff]
          exact ⟨by simp [hd0], Or.inl rfl⟩
        have hne := (isValidMove_eq_true_of_empty_iff G 0 0 d hp0_none).mp hval (0, d) hpeer
        simp [G, hd0] at hne
      have hS0_card : S0.card ≤ 1 := le_trans (Finset.card_le_card hS0_sub) (by simp)
      have h0T : (0 : Digit) ∈ T := by
        rw [hinv.2 (8, 8) T hP8 0, isValidMove_eq_true_of_empty_iff G 8 8 0 hp8_none]
        intro q _ hq
        simp only [G] at hq
        split at hq
        · rename_i hq0
          exact hq0.2 (Option.some.inj hq)
        · simp at hq
      have h1T : (1 : Digit) ∈ T := by
        rw [hinv.2 (8, 8) T hP8 1, isValidMove_eq_true_of_empty_iff G 8 8 1 hp8_none]
        intro q hq hGq
        simp only [G] at hGq
        split at hGq
        · rename_i hq0
          have hq2 : q.2 = 1 := Option.some.inj hGq
          have hqEq : q = (0, 1) := Prod.ext hq0.1 hq2
          subst hqEq
          rw [mem_getAffectedCells_iff, isPeer_iff, sameBox_iff] at hq
          rcases hq with ⟨_, hr | hc | ⟨hbr, _⟩⟩
          · simp at hr
          · simp at hc
          · simp at hbr
        · simp at hGq
      have hT_card : 2 ≤ T.card := by
        have hsub : ({(0 : Digit), 1} : Finset Digit) ⊆ T := by
          intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact h0T
          · exact h1T
        have h2 : ({(0 : Digit), 1} : Finset Digit).card = 2 := by decide
        exact h2 ▸ Finset.card_le_card hsub
      cases hfind : findMostConstrainedCell P with
      | none =>
        have hempty := (findMostConstrainedCell_eq_none_iff P).mp hfind
        have hmem : (0, 0) ∈ possDom P := by rw [mem_possDom_iff, hP0]; rfl
        rw [hempty] at hmem
        cases hmem
      | some pS =>
        rcases pS with ⟨pBest, S⟩
        have hspec := findMostConstrainedCell_spec hfind
        have hScard : S.card ≤ 1 := le_trans (hspec.2 (0, 0) S0 hP0) hS0_card
        have hlast : (rowMajorCells.filter (fun p ↦ (P p).isSome)).getLast? = some (8, 8) := by
          obtain ⟨init, hinit⟩ : ∃ init, rowMajorCells = init ++ [(8, 8)] :=
            List.getLast?_eq_some_iff.mp rowMajorCells_getLast?
          rw [hinit, List.filter_append]
          simp [hp8_some]
        refine ⟨G, (8, 8), S, T, hValid, ?_, hP8, ?_⟩
        · unfold findMostConstrainedCellLiteral
          rw [hfind, hlast]
        · intro hEq
          subst hEq
          omega

/-- LCV conflict score (`main.tex:71, 231-232`): number of currently empty peers of cell `p`
whose candidate set contains digit `d` (hence would lose `d` when placing `d` at `p`). -/
def lcvEliminationCount (P : Possibilities) (p : Cell) (d : Digit) : ℕ :=
  ((getAffectedCells p).filter (fun q ↦ d ∈ possSet P q)).card

/-- LCV value ordering (`main.tex:71, 231-232`): orders the candidate digits `S` at cell `p` by
non-decreasing `lcvEliminationCount P p d` (least constraining value first). -/
def lcvSort (P : Possibilities) (p : Cell) (S : Finset Digit) : List Digit :=
  (S.sort (· ≤ ·)).mergeSort
    (fun a b ↦ decide (lcvEliminationCount P p a ≤ lcvEliminationCount P p b))

/-- `lcvSort` contains the exact same elements as `S`. -/
theorem mem_lcvSort_iff (P : Possibilities) (p : Cell) (S : Finset Digit) (d : Digit) :
    d ∈ lcvSort P p S ↔ d ∈ S := by
  unfold lcvSort
  rw [List.mem_mergeSort, Finset.mem_sort]

/-- `lcvSort` produces a duplicate-free list. -/
theorem nodup_lcvSort (P : Possibilities) (p : Cell) (S : Finset Digit) :
    (lcvSort P p S).Nodup := by
  unfold lcvSort
  exact (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr (S.sort_nodup (· ≤ ·))

/-- `lcvSort` orders candidates by non-decreasing `lcvEliminationCount` (LCV property). -/
theorem lcvSort_pairwise (P : Possibilities) (p : Cell) (S : Finset Digit) :
    (lcvSort P p S).Pairwise
      (fun a b ↦ lcvEliminationCount P p a ≤ lcvEliminationCount P p b) := by
  unfold lcvSort
  have hpw := List.pairwise_mergeSort
    (le := fun a b : Digit ↦ decide (lcvEliminationCount P p a ≤ lcvEliminationCount P p b))
    (by
      intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (by
      intro a b
      rcases le_total (lcvEliminationCount P p a) (lcvEliminationCount P p b) with h | h
      · simp [h]
      · simp [h])
    (S.sort (· ≤ ·))
  exact hpw.imp (fun {a b} h ↦ of_decide_eq_true h)

/-- Value-ordering policy selecting the order in which candidate digits `S` at cell `p` are tried
inside `Heuristics` (Fig. 7 lines 265–271, covering deterministic order, LCV order, and
randomized permutations). -/
abbrev ValueOrder : Type := PartialGrid → Possibilities → Cell → Finset Digit → List Digit

/-- A value-ordering policy is complete iff every digit in `S` appears in `order board P p S`. -/
def IsCompleteValueOrder (order : ValueOrder) : Prop :=
  ∀ board P p S d, d ∈ S → d ∈ order board P p S

/-- A value-ordering policy is sound iff every digit it outputs belongs to `S`. -/
def IsSoundValueOrder (order : ValueOrder) : Prop :=
  ∀ board P p S d, d ∈ order board P p S → d ∈ S

/-- A value-ordering policy is duplicate-free iff every candidate list it emits has no duplicates.
-/
def IsNodupValueOrder (order : ValueOrder) : Prop :=
  ∀ board P p S, (order board P p S).Nodup

/-- Canonical ascending value-ordering policy (`S.sort (· ≤ ·)`). -/
def canonValueOrder : ValueOrder :=
  fun _ _ _ S ↦ S.sort (· ≤ ·)

/-- Least-Constraining-Value (LCV) value-ordering policy (`main.tex:71, 231-232`). -/
def lcvValueOrder : ValueOrder :=
  fun _ P p S ↦ lcvSort P p S

lemma isCompleteValueOrder_canon : IsCompleteValueOrder canonValueOrder := by
  intro _ _ _ S d hd
  exact (Finset.mem_sort (· ≤ ·)).mpr hd

lemma isSoundValueOrder_canon : IsSoundValueOrder canonValueOrder := by
  intro _ _ _ S d hd
  exact (Finset.mem_sort (· ≤ ·)).mp hd

lemma isNodupValueOrder_canon : IsNodupValueOrder canonValueOrder :=
  fun _ _ _ S ↦ S.sort_nodup (· ≤ ·)

lemma isCompleteValueOrder_lcv : IsCompleteValueOrder lcvValueOrder := by
  intro _ P p S d hd
  exact (mem_lcvSort_iff P p S d).mpr hd

lemma isSoundValueOrder_lcv : IsSoundValueOrder lcvValueOrder := by
  intro _ P p S d hd
  exact (mem_lcvSort_iff P p S d).mp hd

lemma isNodupValueOrder_lcv : IsNodupValueOrder lcvValueOrder :=
  fun _ P p S ↦ nodup_lcvSort P p S

/-- `Heuristics(board, possibilities)` (Fig. 7, `main.tex:253-297`): selects the most constrained
empty cell via MRV (`findMostConstrainedCell`), tries candidate digits in the order given by
`order`, updates the board and propagates constraints via `propagateMove`, and backtracks on
failure. Termination is proved unconditionally by `(possDom P).card`. -/
def heuristics (order : ValueOrder) (board : PartialGrid) (P : Possibilities) :
    Option CompleteGrid :=
  match hfind : findMostConstrainedCell P with
  | none =>
    match hEmpty : findEmpty board with
    | none => some (toComplete board ((findEmpty_eq_none_iff board).mp hEmpty))
    | some _ => none
  | some (p, S) =>
    have hpSome : (P p).isSome := by
      have hPp := (findMostConstrainedCell_spec hfind).1
      simp [hPp]
    tryDigits board p (order board P p S) (fun d ↦
      have _hlt : (possDom (propagateMove P p d)).card < (possDom P).card :=
        card_possDom_propagateMove_lt hpSome d
      heuristics order (setCell board p (some d)) (propagateMove P p d))
termination_by (possDom P).card

private lemma heuristics_eq_of_none (order : ValueOrder) (board : PartialGrid) (P : Possibilities)
    (hfind : findMostConstrainedCell P = none) :
    heuristics order board P =
      match hEmpty : findEmpty board with
      | none => some (toComplete board ((findEmpty_eq_none_iff board).mp hEmpty))
      | some _ => none := by
  rw [heuristics]
  split
  · rfl
  · rename_i p S hsome
    simp [hfind] at hsome

private lemma heuristics_eq_of_some (order : ValueOrder) (board : PartialGrid) (P : Possibilities)
    {p : Cell} {S : Finset Digit} (hfind : findMostConstrainedCell P = some (p, S)) :
    heuristics order board P =
      tryDigits board p (order board P p S)
        (fun d ↦ heuristics order (setCell board p (some d)) (propagateMove P p d)) := by
  rw [heuristics]
  split
  · rename_i hnone
    simp [hfind] at hnone
  · rename_i q T hsome
    rw [hfind] at hsome
    rcases Prod.mk.inj (Option.some.inj hsome) with ⟨rfl, rfl⟩
    rfl

/-- `SolveSudokuWithHeuristics(board)` (Fig. 6, `main.tex:240-250`): initializes candidate sets
via `initializePossibilities` and invokes `heuristics`. -/
def solveSudokuWithHeuristics (order : ValueOrder) (board : PartialGrid) :
    Option CompleteGrid :=
  heuristics order board (initializePossibilities board)

/-- Soundness of `Heuristics` (Fig. 7, `main.tex:253-297`): under `IsValidPartial board` and
`PossibilitiesInvariant board P`, any returned matrix `M` is a valid complete $9 \times 9$ Sudoku
matrix (`Matrix.IsSudokuMatrixFinSq`, `n = 3`) extending `board`. -/
theorem heuristics_sound (order : ValueOrder) {board : PartialGrid} {P : Possibilities}
    (hvalid : IsValidPartial board) (hinv : PossibilitiesInvariant board P)
    {M : CompleteGrid} (hsol : heuristics order board P = some M) :
    IsSolutionOf board M := by
  suffices ∀ k : ℕ, ∀ (board : PartialGrid) (P : Possibilities), (possDom P).card = k →
      IsValidPartial board → PossibilitiesInvariant board P →
      heuristics order board P = some M → IsSolutionOf board M from
    this (possDom P).card board P rfl hvalid hinv hsol
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro board P hk hB hI hres
    cases hfind : findMostConstrainedCell P with
    | none =>
      rw [heuristics_eq_of_none order board P hfind] at hres
      split at hres
      · rename_i hEmpty
        have hcomp : IsComplete board := (findEmpty_eq_none_iff board).mp hEmpty
        have hEq : toComplete board hcomp = M := Option.some.inj hres
        subst hEq
        have hof : ofComplete (toComplete board hcomp) = board :=
          ofComplete_toComplete board hcomp
        rw [isSolutionOf_iff]
        refine ⟨(isValidPartial_ofComplete_iff _).mp (hof.symm ▸ hB), ?_⟩
        rw [hof]
        exact extends_refl board
      · simp at hres
    | some pS =>
      rcases pS with ⟨p, S⟩
      rw [heuristics_eq_of_some order board P hfind] at hres
      have hPp : P p = some S := (findMostConstrainedCell_spec hfind).1
      have hpSome : (P p).isSome := by simp [hPp]
      have hpEmpty : board p.1 p.2 = none := (hI.1 p).mp hpSome
      obtain ⟨d, _, hval, hrec⟩ := tryDigits_sound hres
      have hvalid' : IsValidPartial (setCell board p (some d)) :=
        (isValidPartial_setCell_some_iff hB hpEmpty d).mpr hval
      have hinv' : PossibilitiesInvariant (setCell board p (some d)) (propagateMove P p d) :=
        propagateMove_invariant hI hpSome d
      have hcard : (possDom (propagateMove P p d)).card < k := by
        rw [← hk]
        exact card_possDom_propagateMove_lt hpSome d
      have hsol' : IsSolutionOf (setCell board p (some d)) M :=
        ih _ hcard (setCell board p (some d)) (propagateMove P p d) rfl hvalid' hinv' hrec
      rw [isSolutionOf_iff] at hsol' ⊢
      exact ⟨hsol'.1, extends_trans (extends_setCell_of_empty hpEmpty d) hsol'.2⟩

/-- Completeness of `Heuristics` (Fig. 7, `main.tex:253-297`): under `IsValidPartial board`,
`PossibilitiesInvariant board P`, and any complete value-ordering policy `order`, if `board`
admits a valid Sudoku completion then `heuristics order board P` succeeds and returns a valid
solution extending `board`. -/
theorem heuristics_complete (order : ValueOrder) (hord : IsCompleteValueOrder order)
    {board : PartialGrid} {P : Possibilities}
    (hvalid : IsValidPartial board) (hinv : PossibilitiesInvariant board P)
    (hex : ∃ M : CompleteGrid, IsSolutionOf board M) :
    ∃ M : CompleteGrid, heuristics order board P = some M ∧ IsSolutionOf board M := by
  have hisSome : (heuristics order board P).isSome := by
    suffices ∀ k : ℕ, ∀ (board : PartialGrid) (P : Possibilities), (possDom P).card = k →
        IsValidPartial board → PossibilitiesInvariant board P →
        (∃ M : CompleteGrid, IsSolutionOf board M) →
        (heuristics order board P).isSome from
      this (possDom P).card board P rfl hvalid hinv hex
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro board P hk hB hI ⟨N, hN⟩
      cases hfind : findMostConstrainedCell P with
      | none =>
        rw [heuristics_eq_of_none order board P hfind]
        have hemptyDom : possDom P = ∅ := (findMostConstrainedCell_eq_none_iff P).mp hfind
        have hcomp : IsComplete board := by
          rw [isComplete_eq_empty_iff, ← possDom_eq_emptyCells_of_invariant hI]
          exact hemptyDom
        have hfe : findEmpty board = none := (findEmpty_eq_none_iff board).mpr hcomp
        split
        · simp
        · rename_i q hsome
          simp [hfe] at hsome
      | some pS =>
        rcases pS with ⟨p, S⟩
        rw [heuristics_eq_of_some order board P hfind]
        have hPp : P p = some S := (findMostConstrainedCell_spec hfind).1
        have hpSome : (P p).isSome := by simp [hPp]
        have hpEmpty : board p.1 p.2 = none := (hI.1 p).mp hpSome
        let d : Digit := N p.1 p.2
        have hval : isValidMove board p.1 p.2 d = true := isValidMove_of_isSolutionOf hN hpEmpty
        have hdS : d ∈ S := (hI.2 p S hPp d).mpr hval
        have hvalid' : IsValidPartial (setCell board p (some d)) :=
          (isValidPartial_setCell_some_iff hB hpEmpty d).mpr hval
        have hinv' : PossibilitiesInvariant (setCell board p (some d)) (propagateMove P p d) :=
          propagateMove_invariant hI hpSome d
        have hN' : IsSolutionOf (setCell board p (some d)) N := isSolutionOf_setCell_some hN p
        have hcard : (possDom (propagateMove P p d)).card < k := by
          rw [← hk]
          exact card_possDom_propagateMove_lt hpSome d
        have hrec : (heuristics order (setCell board p (some d)) (propagateMove P p d)).isSome :=
          ih _ hcard (setCell board p (some d)) (propagateMove P p d) rfl hvalid' hinv' ⟨N, hN'⟩
        exact tryDigits_complete (hord board P p S d hdS) hval hrec
  cases hres : heuristics order board P with
  | none => simp [hres] at hisSome
  | some M => exact ⟨M, rfl, heuristics_sound order hvalid hinv hres⟩

/-- Soundness of `SolveSudokuWithHeuristics` (Fig. 6, `main.tex:240-250`). -/
theorem solveSudokuWithHeuristics_sound (order : ValueOrder) {board : PartialGrid}
    (hvalid : IsValidPartial board) {M : CompleteGrid}
    (hsol : solveSudokuWithHeuristics order board = some M) :
    IsSolutionOf board M :=
  heuristics_sound order hvalid (initializePossibilities_invariant board) hsol

/-- Completeness of `SolveSudokuWithHeuristics` (Fig. 6, `main.tex:240-250`). -/
theorem solveSudokuWithHeuristics_complete (order : ValueOrder)
    (hord : IsCompleteValueOrder order) {board : PartialGrid} (hvalid : IsValidPartial board)
    (hex : ∃ M : CompleteGrid, IsSolutionOf board M) :
    ∃ M : CompleteGrid, solveSudokuWithHeuristics order board = some M ∧ IsSolutionOf board M :=
  heuristics_complete order hord hvalid (initializePossibilities_invariant board) hex

/-- Exact solvability characterization for `SolveSudokuWithHeuristics` (Figs. 6–7). -/
theorem solveSudokuWithHeuristics_isSome_iff (order : ValueOrder)
    (hord : IsCompleteValueOrder order) {board : PartialGrid} (hvalid : IsValidPartial board) :
    (solveSudokuWithHeuristics order board).isSome ↔ ∃ M : CompleteGrid, IsSolutionOf board M := by
  constructor
  · intro hs
    cases hres : solveSudokuWithHeuristics order board with
    | none => simp [hres] at hs
    | some M => exact ⟨M, solveSudokuWithHeuristics_sound order hvalid hres⟩
  · intro hex
    obtain ⟨M, hM, _⟩ := solveSudokuWithHeuristics_complete order hord hvalid hex
    simp [hM]

/-- Exact equivalence between recursive backtracking `Solve` (Fig. 5) and heuristic constraint
propagation `SolveSudokuWithHeuristics` (Figs. 6–7, for any complete value ordering including
canonical and LCV order): on every valid partial $9 \times 9$ Sudoku grid, one succeeds iff the
other succeeds. -/
theorem solve_isSome_iff_heuristics_isSome (order : ValueOrder)
    (hord : IsCompleteValueOrder order) {board : PartialGrid} (hvalid : IsValidPartial board) :
    (solve board).isSome ↔ (solveSudokuWithHeuristics order board).isSome := by
  rw [solve_isSome_iff hvalid, solveSudokuWithHeuristics_isSome_iff order hord hvalid]

/-- Exact number of recursive `Heuristics` invocations executed by Fig. 7 (`main.tex:253-297`)
counting the root invocation as `1`. -/
def heuristicsSteps (order : ValueOrder) (board : PartialGrid) (P : Possibilities) : ℕ :=
  match hfind : findMostConstrainedCell P with
  | none => 1
  | some (p, S) =>
    have hpSome : (P p).isSome := by
      have hPp := (findMostConstrainedCell_spec hfind).1
      simp [hPp]
    1 + tryDigitsSteps board p (order board P p S)
      (fun d ↦ heuristics order (setCell board p (some d)) (propagateMove P p d))
      (fun d ↦
        have _hlt : (possDom (propagateMove P p d)).card < (possDom P).card :=
          card_possDom_propagateMove_lt hpSome d
        heuristicsSteps order (setCell board p (some d)) (propagateMove P p d))
termination_by (possDom P).card

/-- Equation lemma for `heuristicsSteps` when `findMostConstrainedCell P = none`. -/
lemma heuristicsSteps_eq_of_none (order : ValueOrder) (board : PartialGrid) (P : Possibilities)
    (hfind : findMostConstrainedCell P = none) :
    heuristicsSteps order board P = 1 := by
  rw [heuristicsSteps]
  split
  · rfl
  · rename_i p S hsome
    simp [hfind] at hsome

/-- Equation lemma for `heuristicsSteps` when `findMostConstrainedCell P = some (p, S)`. -/
lemma heuristicsSteps_eq_of_some (order : ValueOrder) (board : PartialGrid) (P : Possibilities)
    {p : Cell} {S : Finset Digit} (hfind : findMostConstrainedCell P = some (p, S)) :
    heuristicsSteps order board P =
      1 + tryDigitsSteps board p (order board P p S)
        (fun d ↦ heuristics order (setCell board p (some d)) (propagateMove P p d))
        (fun d ↦ heuristicsSteps order (setCell board p (some d)) (propagateMove P p d)) := by
  rw [heuristicsSteps]
  split
  · rename_i hnone
    simp [hfind] at hnone
  · rename_i q T hsome
    rw [hfind] at hsome
    rcases Prod.mk.inj (Option.some.inj hsome) with ⟨rfl, rfl⟩
    rfl

/-- Total number of `Heuristics` invocations made by `SolveSudokuWithHeuristics` (Fig. 6). -/
def solveWithHeuristicsSteps (order : ValueOrder) (board : PartialGrid) : ℕ :=
  heuristicsSteps order board (initializePossibilities board)

/-- Characterization of `solveWithHeuristicsSteps` via `initializePossibilities`. -/
lemma solveWithHeuristicsSteps_eq (order : ValueOrder) (board : PartialGrid) :
    solveWithHeuristicsSteps order board =
      heuristicsSteps order board (initializePossibilities board) := by
  unfold solveWithHeuristicsSteps
  rfl

/-- Every execution of `Heuristics` performs at least one invocation (the root call). -/
theorem one_le_heuristicsSteps (order : ValueOrder) (board : PartialGrid) (P : Possibilities) :
    1 ≤ heuristicsSteps order board P := by
  cases h : findMostConstrainedCell P with
  | none =>
    rw [heuristicsSteps_eq_of_none order board P h]
  | some pS =>
    rcases pS with ⟨p, S⟩
    rw [heuristicsSteps_eq_of_some order board P h]
    exact Nat.le_add_right 1 _

/-- Immediate dead-end pruning theorem (MRV + Forward Checking): whenever some empty cell has zero
remaining legal candidates (`P q = some ∅`), any sound value ordering causes `Heuristics` to
detect failure immediately in `1` call (zero recursive calls). -/
theorem heuristicsSteps_eq_one_of_deadEnd (order : ValueOrder) (hsound : IsSoundValueOrder order)
    (board : PartialGrid) {P : Possibilities} {q : Cell} (hq : P q = some ∅) :
    heuristicsSteps order board P = 1 := by
  obtain ⟨p, hfind⟩ := findMostConstrainedCell_empty_of_deadEnd hq
  have hnil : order board P p ∅ = [] := by
    cases h : order board P p ∅ with
    | nil => rfl
    | cons d rest =>
      have hd : d ∈ (∅ : Finset Digit) := hsound board P p ∅ d (by simp [h])
      cases hd
  rw [heuristicsSteps_eq_of_some order board P hfind, hnil, tryDigitsSteps_nil]

private lemma list_eq_singleton_of_nodup {α : Type*} {l : List α} {a : α}
    (hnodup : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x = a) : l = [a] := by
  cases l with
  | nil =>
    have := (hmem a).mpr rfl
    cases this
  | cons x rest =>
    have hxa : x = a := (hmem x).mp (List.mem_cons_self ..)
    subst hxa
    rw [List.nodup_cons] at hnodup
    cases rest with
    | nil => rfl
    | cons y ys =>
      have hya : y = x := (hmem y).mp (List.mem_cons_of_mem x (List.mem_cons_self ..))
      subst hya
      exact absurd (List.mem_cons_self ..) hnodup.1

/-- Any sound, complete, duplicate-free value ordering outputs `[d]` on a singleton candidate set
`{d}`. -/
lemma valueOrder_singleton (order : ValueOrder) (hsound : IsSoundValueOrder order)
    (hcomp : IsCompleteValueOrder order) (hnodup : IsNodupValueOrder order)
    (board : PartialGrid) (P : Possibilities) (p : Cell) (d : Digit) :
    order board P p {d} = [d] := by
  apply list_eq_singleton_of_nodup (hnodup board P p {d})
  intro x
  constructor
  · intro hx
    exact Finset.mem_singleton.mp (hsound board P p {d} x hx)
  · intro hx
    exact hcomp board P p {d} x (Finset.mem_singleton.mpr hx)

/-- Zero-backtrack naked-single cascade theorem: if a solvable valid state `(board, P)` has
`S.card = 1` for every active empty cell, then `Heuristics` solves it with zero backtracking in
exactly `(possDom P).card + 1` recursive calls. -/
theorem heuristicsSteps_eq_card_add_one_of_all_nakedSingles (order : ValueOrder)
    (hsound : IsSoundValueOrder order) (hcomp : IsCompleteValueOrder order)
    (hnodup : IsNodupValueOrder order) {board : PartialGrid} {P : Possibilities}
    (hvalid : IsValidPartial board) (hinv : PossibilitiesInvariant board P)
    (hex : ∃ M : CompleteGrid, IsSolutionOf board M)
    (hsingle : ∀ q S, P q = some S → S.card = 1) :
    heuristicsSteps order board P = (possDom P).card + 1 := by
  suffices ∀ k : ℕ, ∀ (board : PartialGrid) (P : Possibilities), (possDom P).card = k →
      IsValidPartial board → PossibilitiesInvariant board P →
      (∃ M : CompleteGrid, IsSolutionOf board M) →
      (∀ q S, P q = some S → S.card = 1) →
      heuristicsSteps order board P = k + 1 from
    this (possDom P).card board P rfl hvalid hinv hex hsingle
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro board P hk hB hI ⟨M, hM⟩ hSng
    cases hfind : findMostConstrainedCell P with
    | none =>
      rw [heuristicsSteps_eq_of_none order board P hfind]
      have hempty : possDom P = ∅ := (findMostConstrainedCell_eq_none_iff P).mp hfind
      rw [hempty, Finset.card_empty] at hk
      omega
    | some pS =>
      rcases pS with ⟨p, S⟩
      rw [heuristicsSteps_eq_of_some order board P hfind]
      have hPp : P p = some S := (findMostConstrainedCell_spec hfind).1
      have hpSome : (P p).isSome := by simp [hPp]
      have hpEmpty : board p.1 p.2 = none := (hI.1 p).mp hpSome
      have hScard : S.card = 1 := hSng p S hPp
      let d : Digit := M p.1 p.2
      have hval : isValidMove board p.1 p.2 d = true := isValidMove_of_isSolutionOf hM hpEmpty
      have hdS : d ∈ S := (hI.2 p S hPp d).mpr hval
      have hSeq : S = {d} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hScard
        rw [hx] at hdS ⊢
        simp only [Finset.mem_singleton] at hdS
        rw [hdS]
      have hordList : order board P p S = [d] := by
        rw [hSeq]
        exact valueOrder_singleton order hsound hcomp hnodup board P p d
      rw [hordList, tryDigitsSteps_cons]
      simp only [hval, ↓reduceIte]
      have hvalid' : IsValidPartial (setCell board p (some d)) :=
        (isValidPartial_setCell_some_iff hB hpEmpty d).mpr hval
      have hinv' : PossibilitiesInvariant (setCell board p (some d)) (propagateMove P p d) :=
        propagateMove_invariant hI hpSome d
      have hM' : IsSolutionOf (setCell board p (some d)) M := isSolutionOf_setCell_some hM p
      obtain ⟨M', hM'eq, _⟩ := heuristics_complete order hcomp hvalid' hinv' ⟨M, hM'⟩
      rw [hM'eq]
      dsimp only
      have hcard' : (possDom (propagateMove P p d)).card + 1 = k := by
        rw [possDom_propagateMove, Finset.card_erase_add_one ((mem_possDom_iff P p).mpr hpSome), hk]
      have hSng' : ∀ q T, propagateMove P p d q = some T → T.card = 1 := by
        intro q T hq
        have hqEmpty' : setCell board p (some d) q.1 q.2 = none :=
          (hinv'.1 q).mp (by simp [hq])
        have hMq_mem : M q.1 q.2 ∈ T :=
          (hinv'.2 q T hq (M q.1 q.2)).mpr (isValidMove_of_isSolutionOf hM' hqEmpty')
        have hT_ge1 : 1 ≤ T.card := Finset.one_le_card.mpr ⟨M q.1 q.2, hMq_mem⟩
        have hqp : q ≠ p := by
          intro h
          subst h
          rw [propagateMove_apply_self] at hq
          simp at hq
        have hT_le1 : T.card ≤ 1 := by
          by_cases hpeer : q ∈ getAffectedCells p
          · rw [propagateMove_apply_peer P hpeer d] at hq
            cases hPq : P q with
            | none => simp [hPq] at hq
            | some U =>
              rw [hPq] at hq
              have hTU : U.erase d = T := Option.some.inj hq
              rw [← hTU]
              exact le_trans (Finset.card_erase_le) (le_of_eq (hSng q U hPq))
          · rw [propagateMove_apply_nonpeer P hqp hpeer d] at hq
            exact le_of_eq (hSng q T hq)
        omega
      have hrec := ih (possDom (propagateMove P p d)).card (by omega)
        (setCell board p (some d)) (propagateMove P p d) rfl hvalid' hinv' ⟨M, hM'⟩ hSng'
      rw [hrec]
      omega

end Papers.arxiv_2507_09708
