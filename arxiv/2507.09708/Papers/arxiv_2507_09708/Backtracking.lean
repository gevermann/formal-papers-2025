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
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Recursive Backtracking Solver and Puzzle Generator (`arXiv:2507.09708`)

This module formalizes (under standard Lean axioms) the recursive backtracking Sudoku solvers
and puzzle generator of Section 3.3 and Section 3.4.1 of `arXiv:2507.09708`:

* `SolveSudoku` (Fig. 3, `main.tex:141-160`), parameterized over an arbitrary digit-ordering
  schedule modeling `"shuffled 1 to 9"`,
* `GenerateSudoku` (Fig. 4, `main.tex:163-186`) and the five difficulty clue counts of Section 3.2
  (`main.tex:90`),
* `Solve` (Fig. 5, `main.tex:200-222`), deterministic row-major backtracking over `1..9`,
* `solveSteps`, the exact recursive-call counter for deterministic backtracking.

## Main definitions

* `Papers.arxiv_2507_09708.DigitSchedule`, `Papers.arxiv_2507_09708.IsCompleteSchedule`
* `Papers.arxiv_2507_09708.solveSudoku` (Fig. 3, `main.tex:141-160`)
* `Papers.arxiv_2507_09708.solve` (Fig. 5, `main.tex:200-222`) and
  `Papers.arxiv_2507_09708.solveSteps`
* `Papers.arxiv_2507_09708.Difficulty`, `Papers.arxiv_2507_09708.targetClues` (`main.tex:90`)
* `Papers.arxiv_2507_09708.fillDiagonalBoxes`, `Papers.arxiv_2507_09708.clearCells`,
  `Papers.arxiv_2507_09708.generateSudoku` (Fig. 4, `main.tex:163-186`)

## Main results

* `Papers.arxiv_2507_09708.solveSudoku_sound`,
  `Papers.arxiv_2507_09708.solveSudoku_complete`,
  `Papers.arxiv_2507_09708.solveSudoku_isSome_iff`
* `Papers.arxiv_2507_09708.solve_sound`, `Papers.arxiv_2507_09708.solve_complete`,
  `Papers.arxiv_2507_09708.solve_isSome_iff`, `Papers.arxiv_2507_09708.solve_lex_min`
* `Papers.arxiv_2507_09708.isValidPartial_fillDiagonalBoxes`,
  `Papers.arxiv_2507_09708.generateSudoku_sound`,
  `Papers.arxiv_2507_09708.exists_generateSudoku_some`
-/

public section

namespace Papers.arxiv_2507_09708

/-- A digit-ordering schedule supplying the list of candidate digits to try at cell `p` of grid
`G` (modeling `shuffled 1 to 9` in Fig. 3 and `1 to 9` in Fig. 5). -/
abbrev DigitSchedule : Type := PartialGrid → Cell → List Digit

/-- A digit schedule is complete iff every digit `0..8` appears in the candidate list at every
grid and cell. -/
def IsCompleteSchedule (sched : DigitSchedule) : Prop :=
  ∀ G p d, d ∈ sched G p

/-- Canonical ascending digit ordering `0, 1, ..., 8` representing `1..9` (`main.tex:206`). -/
def canonDigits : List Digit :=
  List.finRange (3 ^ 2)

lemma mem_canonDigits (d : Digit) : d ∈ canonDigits :=
  List.mem_finRange d

lemma pairwise_lt_canonDigits : canonDigits.Pairwise (· < ·) := by
  decide

lemma isCompleteSchedule_canon : IsCompleteSchedule (fun _ _ ↦ canonDigits) :=
  fun _ _ d ↦ mem_canonDigits d

/-- Try candidate digits `ds` in order at cell `p` of `G`, returning the first valid branch whose
recursive call `rec d` succeeds. -/
def tryDigits (G : PartialGrid) (p : Cell) (ds : List Digit)
    (rec : Digit → Option CompleteGrid) : Option CompleteGrid :=
  match ds with
  | [] => none
  | d :: rest =>
    if isValidMove G p.1 p.2 d then
      match rec d with
      | some M => some M
      | none => tryDigits G p rest rec
    else
      tryDigits G p rest rec

/-- If `tryDigits` returns `some M`, some digit `d` in `ds` passed `isValidMove` and produced
`some M` under `rec`. -/
lemma tryDigits_sound {G : PartialGrid} {p : Cell} {ds : List Digit}
    {rec : Digit → Option CompleteGrid} {M : CompleteGrid}
    (h : tryDigits G p ds rec = some M) :
    ∃ d ∈ ds, isValidMove G p.1 p.2 d = true ∧ rec d = some M := by
  induction ds with
  | nil => simp [tryDigits] at h
  | cons d rest ih =>
    unfold tryDigits at h
    split at h
    · rename_i hval
      cases hrec : rec d with
      | none =>
        rw [hrec] at h
        obtain ⟨d', hd', hval', hrec'⟩ := ih h
        exact ⟨d', List.mem_cons_of_mem d hd', hval', hrec'⟩
      | some M' =>
        rw [hrec] at h
        have hEq : M' = M := Option.some.inj h
        subst hEq
        exact ⟨d, List.mem_cons_self .., hval, hrec⟩
    · obtain ⟨d', hd', hval', hrec'⟩ := ih h
      exact ⟨d', List.mem_cons_of_mem d hd', hval', hrec'⟩

/-- If some digit `d` in `ds` passes `isValidMove` and succeeds under `rec`, then `tryDigits`
succeeds. -/
lemma tryDigits_complete {G : PartialGrid} {p : Cell} {ds : List Digit}
    {rec : Digit → Option CompleteGrid} {d : Digit}
    (hd : d ∈ ds) (hval : isValidMove G p.1 p.2 d = true) (hrec : (rec d).isSome) :
    (tryDigits G p ds rec).isSome := by
  induction ds with
  | nil => cases hd
  | cons x rest ih =>
    unfold tryDigits
    by_cases hxv : isValidMove G p.1 p.2 x = true
    · simp only [hxv, ↓reduceIte]
      cases hrx : rec x with
      | some M => simp
      | none =>
        rcases List.mem_cons.mp hd with rfl | hrest
        · simp [hrx] at hrec
        · exact ih hrest
    · simp only [hxv, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hd with rfl | hrest
      · exact absurd hval hxv
      · exact ih hrest

private lemma tryDigits_first {G : PartialGrid} {p : Cell} {ds : List Digit}
    (hpw : ds.Pairwise (· < ·)) {rec : Digit → Option CompleteGrid} {M : CompleteGrid}
    (h : tryDigits G p ds rec = some M) :
    ∃ d ∈ ds, isValidMove G p.1 p.2 d = true ∧ rec d = some M ∧
      ∀ d' ∈ ds, d' < d → isValidMove G p.1 p.2 d' = true → rec d' = none := by
  induction ds with
  | nil => simp [tryDigits] at h
  | cons x rest ih =>
    rw [List.pairwise_cons] at hpw
    unfold tryDigits at h
    split at h
    · rename_i hxv
      cases hrx : rec x with
      | some M' =>
        rw [hrx] at h
        have hEq : M' = M := Option.some.inj h
        subst hEq
        refine ⟨x, List.mem_cons_self .., hxv, hrx, ?_⟩
        intro d' hd' hlt _
        rcases List.mem_cons.mp hd' with rfl | hrest
        · exact absurd hlt (lt_irrefl d')
        · have hxlt : x < d' := hpw.1 d' hrest
          exact absurd (lt_trans hlt hxlt) (lt_irrefl d')
      | none =>
        rw [hrx] at h
        obtain ⟨d, hd, hval, hrec, hmin⟩ := ih hpw.2 h
        refine ⟨d, List.mem_cons_of_mem x hd, hval, hrec, ?_⟩
        intro d' hd' hlt hval'
        rcases List.mem_cons.mp hd' with rfl | hrest
        · exact hrx
        · exact hmin d' hrest hlt hval'
    · rename_i hxv
      obtain ⟨d, hd, hval, hrec, hmin⟩ := ih hpw.2 h
      refine ⟨d, List.mem_cons_of_mem x hd, hval, hrec, ?_⟩
      intro d' hd' hlt hval'
      rcases List.mem_cons.mp hd' with rfl | hrest
      · exact absurd hval' hxv
      · exact hmin d' hrest hlt hval'

/-- `SolveSudoku(grid)` (Fig. 3, `main.tex:141-160`): recursive backtracking solver parameterized
by a digit-ordering schedule `sched`. Termination is proved structurally by the strictly
decreasing number of empty cells `(emptyCells G).card`. -/
def solveSudoku (sched : DigitSchedule) (G : PartialGrid) : Option CompleteGrid :=
  match hfind : findEmpty G with
  | none => some (toComplete G ((findEmpty_eq_none_iff G).mp hfind))
  | some p =>
    have hp : G p.1 p.2 = none := ((findEmpty_eq_some_iff G p).mp hfind).1
    tryDigits G p (sched G p) (fun d ↦
      have _hlt : (emptyCells (setCell G p (some d))).card < (emptyCells G).card := by
        have := card_emptyCells_setCell_some G p d hp
        omega
      solveSudoku sched (setCell G p (some d)))
termination_by (emptyCells G).card

private lemma solveSudoku_unfold (sched : DigitSchedule) (G : PartialGrid) :
    solveSudoku sched G =
      match hfind : findEmpty G with
      | none => some (toComplete G ((findEmpty_eq_none_iff G).mp hfind))
      | some p => tryDigits G p (sched G p) (fun d ↦ solveSudoku sched (setCell G p (some d))) := by
  rw [solveSudoku]

private lemma solveSudoku_eq_of_findEmpty_some (sched : DigitSchedule) (G : PartialGrid) {p : Cell}
    (hfind : findEmpty G = some p) :
    solveSudoku sched G =
      tryDigits G p (sched G p) (fun d ↦ solveSudoku sched (setCell G p (some d))) := by
  rw [solveSudoku_unfold]
  split
  · rename_i hnone
    simp [hfind] at hnone
  · rename_i q hsome
    rw [hfind] at hsome
    have hpq : p = q := Option.some.inj hsome
    subst hpq
    rfl

/-- Soundness of `SolveSudoku` (Fig. 3, `main.tex:141-160`): whenever `G` is a valid partial
$9 \times 9$ grid and `solveSudoku sched G` returns `some M`, `M` is a valid complete Sudoku
matrix (`Matrix.IsSudokuMatrixFinSq`, `n = 3`) extending `G`. -/
theorem solveSudoku_sound (sched : DigitSchedule) {G : PartialGrid} (hG : IsValidPartial G)
    {M : CompleteGrid} (hsol : solveSudoku sched G = some M) :
    IsSolutionOf G M := by
  suffices ∀ k : ℕ, ∀ G : PartialGrid, (emptyCells G).card = k →
      IsValidPartial G → solveSudoku sched G = some M → IsSolutionOf G M from
    this (emptyCells G).card G rfl hG hsol
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hk hvalid hres
    rw [solveSudoku_unfold] at hres
    split at hres
    · rename_i hnone
      have hcomp : IsComplete G := (findEmpty_eq_none_iff G).mp hnone
      have hEq : toComplete G hcomp = M := Option.some.inj hres
      subst hEq
      have hof : ofComplete (toComplete G hcomp) = G := ofComplete_toComplete G hcomp
      rw [isSolutionOf_iff]
      refine ⟨(isValidPartial_ofComplete_iff _).mp (hof.symm ▸ hvalid), ?_⟩
      rw [hof]
      exact extends_refl G
    · rename_i p hsome
      have hp : G p.1 p.2 = none := ((findEmpty_eq_some_iff G p).mp hsome).1
      obtain ⟨d, _, hval, hrec⟩ := tryDigits_sound hres
      have hvalid' : IsValidPartial (setCell G p (some d)) :=
        (isValidPartial_setCell_some_iff hvalid hp d).mpr hval
      have hcard : (emptyCells (setCell G p (some d))).card < k := by
        have := card_emptyCells_setCell_some G p d hp
        omega
      have hsol' : IsSolutionOf (setCell G p (some d)) M :=
        ih _ hcard (setCell G p (some d)) rfl hvalid' hrec
      rw [isSolutionOf_iff] at hsol' ⊢
      exact ⟨hsol'.1, extends_trans (extends_setCell_of_empty hp d) hsol'.2⟩

/-- Completeness of `SolveSudoku` (Fig. 3, `main.tex:141-160`): for any valid partial grid `G`
admitting a valid Sudoku completion and any complete digit schedule `sched`, `solveSudoku sched G`
succeeds and returns a valid solution extending `G`. -/
theorem solveSudoku_complete (sched : DigitSchedule) (hsched : IsCompleteSchedule sched)
    {G : PartialGrid} (hG : IsValidPartial G) (hex : ∃ M : CompleteGrid, IsSolutionOf G M) :
    ∃ M : CompleteGrid, solveSudoku sched G = some M ∧ IsSolutionOf G M := by
  have hisSome : (solveSudoku sched G).isSome := by
    suffices ∀ k : ℕ, ∀ G : PartialGrid, (emptyCells G).card = k →
        IsValidPartial G → (∃ M : CompleteGrid, IsSolutionOf G M) →
        (solveSudoku sched G).isSome from
      this (emptyCells G).card G rfl hG hex
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro G hk hvalid ⟨N, hN⟩
      rw [solveSudoku_unfold]
      split
      · simp
      · rename_i p hsome
        have hp : G p.1 p.2 = none := ((findEmpty_eq_some_iff G p).mp hsome).1
        let d : Digit := N p.1 p.2
        have hval : isValidMove G p.1 p.2 d = true := isValidMove_of_isSolutionOf hN hp
        have hvalid' : IsValidPartial (setCell G p (some d)) :=
          (isValidPartial_setCell_some_iff hvalid hp d).mpr hval
        have hN' : IsSolutionOf (setCell G p (some d)) N := isSolutionOf_setCell_some hN p
        have hcard : (emptyCells (setCell G p (some d))).card < k := by
          have := card_emptyCells_setCell_some G p d hp
          omega
        have hrec : (solveSudoku sched (setCell G p (some d))).isSome :=
          ih _ hcard (setCell G p (some d)) rfl hvalid' ⟨N, hN'⟩
        exact tryDigits_complete (hsched G p d) hval hrec
  cases hres : solveSudoku sched G with
  | none => simp [hres] at hisSome
  | some M => exact ⟨M, rfl, solveSudoku_sound sched hG hres⟩

/-- Exact solvability characterization for `SolveSudoku`: on a valid partial grid `G` with a
complete schedule `sched`, `solveSudoku sched G` succeeds iff `G` admits a valid Sudoku matrix
completion. -/
theorem solveSudoku_isSome_iff (sched : DigitSchedule) (hsched : IsCompleteSchedule sched)
    {G : PartialGrid} (hG : IsValidPartial G) :
    (solveSudoku sched G).isSome ↔ ∃ M : CompleteGrid, IsSolutionOf G M := by
  constructor
  · intro hs
    cases hres : solveSudoku sched G with
    | none => simp [hres] at hs
    | some M => exact ⟨M, solveSudoku_sound sched hG hres⟩
  · intro hex
    obtain ⟨M, hM, _⟩ := solveSudoku_complete sched hsched hG hex
    simp [hM]

/-- `Solve(G)` (Fig. 5, `main.tex:200-222`): deterministic recursive backtracking solver scanning
cells in row-major order and trying digits `1..9` (`canonDigits`) in ascending order. -/
def solve (G : PartialGrid) : Option CompleteGrid :=
  solveSudoku (fun _ _ ↦ canonDigits) G

/-- Soundness of deterministic recursive backtracking `Solve` (Fig. 5, `main.tex:200-222`). -/
theorem solve_sound {G : PartialGrid} (hG : IsValidPartial G) {M : CompleteGrid}
    (hsol : solve G = some M) : IsSolutionOf G M :=
  solveSudoku_sound _ hG hsol

/-- Completeness of deterministic recursive backtracking `Solve` (Fig. 5, `main.tex:200-222`). -/
theorem solve_complete {G : PartialGrid} (hG : IsValidPartial G)
    (hex : ∃ M : CompleteGrid, IsSolutionOf G M) :
    ∃ M : CompleteGrid, solve G = some M ∧ IsSolutionOf G M :=
  solveSudoku_complete _ isCompleteSchedule_canon hG hex

/-- Exact solvability equivalence for `Solve` (Fig. 5, `main.tex:200-222`). -/
theorem solve_isSome_iff {G : PartialGrid} (hG : IsValidPartial G) :
    (solve G).isSome ↔ ∃ M : CompleteGrid, IsSolutionOf G M :=
  solveSudoku_isSome_iff _ isCompleteSchedule_canon hG

/-- Row-major lexicographic order on complete $9 \times 9$ grids. -/
def LexLe (M N : CompleteGrid) : Prop :=
  M = N ∨
    ∃ p : Cell, M p.1 p.2 < N p.1 p.2 ∧
      ∀ q : Cell, cellIndex q < cellIndex p → M q.1 q.2 = N q.1 q.2

/-- Lexicographic minimality of `Solve` (Fig. 5, `main.tex:200-222`): among all valid Sudoku
completions of `G`, deterministic row-major backtracking returns the lexicographically smallest
one. -/
theorem solve_lex_min {G : PartialGrid} (hG : IsValidPartial G) {M N : CompleteGrid}
    (hsolve : solve G = some M) (hN : IsSolutionOf G N) : LexLe M N := by
  suffices ∀ k : ℕ, ∀ G : PartialGrid, (emptyCells G).card = k →
      IsValidPartial G → solve G = some M → IsSolutionOf G N → LexLe M N from
    this (emptyCells G).card G rfl hG hsolve hN
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hk hvalid hres hsolN
    have hsolM : IsSolutionOf G M := solve_sound hvalid hres
    unfold solve at hres
    rw [solveSudoku_unfold] at hres
    split at hres
    · rename_i hnone
      left
      have hcomp : IsComplete G := (findEmpty_eq_none_iff G).mp hnone
      have hEq : toComplete G hcomp = M := Option.some.inj hres
      subst hEq
      have hof : ofComplete (toComplete G hcomp) = G := ofComplete_toComplete G hcomp
      ext r c
      have hGr : G r c = some (toComplete G hcomp r c) := by
        simpa [ofComplete_apply] using congrFun (congrFun hof.symm r) c
      have hNr : ofComplete N r c = some (toComplete G hcomp r c) :=
        ((extends_iff _ _).mp ((isSolutionOf_iff _ _).mp hsolN).2) r c _ hGr
      rw [ofComplete_apply] at hNr
      exact congrArg Fin.val (Option.some.inj hNr).symm
    · rename_i p hsome
      obtain ⟨hp, hprev⟩ := (findEmpty_eq_some_iff G p).mp hsome
      obtain ⟨d, _, hval, hrec, hmin⟩ := tryDigits_first pairwise_lt_canonDigits hres
      have hrecSolve : solve (setCell G p (some d)) = some M := hrec
      have hvalid' : IsValidPartial (setCell G p (some d)) :=
        (isValidPartial_setCell_some_iff hvalid hp d).mpr hval
      have hM_d : M p.1 p.2 = d := by
        have hM' : IsSolutionOf (setCell G p (some d)) M := solve_sound hvalid' hrecSolve
        have hMp := ((extends_iff _ _).mp ((isSolutionOf_iff _ _).mp hM').2) p.1 p.2 d
          (setCell_apply_self G p (some d))
        rw [ofComplete_apply] at hMp
        exact Option.some.inj hMp
      have hN_val : isValidMove G p.1 p.2 (N p.1 p.2) = true :=
        isValidMove_of_isSolutionOf hsolN hp
      have hN_ext : IsSolutionOf (setCell G p (some (N p.1 p.2))) N :=
        isSolutionOf_setCell_some hsolN p
      have hN_valid' : IsValidPartial (setCell G p (some (N p.1 p.2))) :=
        (isValidPartial_setCell_some_iff hvalid hp (N p.1 p.2)).mpr hN_val
      have hN_solve_some : (solve (setCell G p (some (N p.1 p.2)))).isSome :=
        (solve_isSome_iff hN_valid').mpr ⟨N, hN_ext⟩
      have hd_le : d ≤ N p.1 p.2 := by
        by_contra hgt
        push Not at hgt
        have hnone' := hmin (N p.1 p.2) (mem_canonDigits _) hgt hN_val
        have hnoneSolve : solve (setCell G p (some (N p.1 p.2))) = none := hnone'
        simp [hnoneSolve] at hN_solve_some
      rcases lt_or_eq_of_le hd_le with hlt | heq
      · right
        refine ⟨p, by rwa [hM_d], ?_⟩
        intro q hqlt
        have hqSome := hprev q hqlt
        cases hGq : G q.1 q.2 with
        | none => simp [hGq] at hqSome
        | some v =>
          have hMq' := ((extends_iff _ _).mp ((isSolutionOf_iff _ _).mp hsolM).2) q.1 q.2 v hGq
          have hNq' := ((extends_iff _ _).mp ((isSolutionOf_iff _ _).mp hsolN).2) q.1 q.2 v hGq
          rw [ofComplete_apply] at hMq' hNq'
          exact (Option.some.inj hMq').trans (Option.some.inj hNq').symm
      · have hcard : (emptyCells (setCell G p (some d))).card < k := by
          have := card_emptyCells_setCell_some G p d hp
          omega
        exact ih _ hcard (setCell G p (some d)) rfl hvalid' hrecSolve (heq ▸ hN_ext)

/-- Recursive-call counter helper for `tryDigits` inside deterministic backtracking `Solve`. -/
def tryDigitsSteps (G : PartialGrid) (p : Cell) (ds : List Digit)
    (recSol : Digit → Option CompleteGrid) (recSteps : Digit → ℕ) : ℕ :=
  match ds with
  | [] => 0
  | d :: rest =>
    if isValidMove G p.1 p.2 d then
      match recSol d with
      | some _ => recSteps d
      | none => recSteps d + tryDigitsSteps G p rest recSol recSteps
    else
      tryDigitsSteps G p rest recSol recSteps

@[simp]
lemma tryDigitsSteps_nil (G : PartialGrid) (p : Cell)
    (recSol : Digit → Option CompleteGrid) (recSteps : Digit → ℕ) :
    tryDigitsSteps G p [] recSol recSteps = 0 := by
  unfold tryDigitsSteps
  rfl

lemma tryDigitsSteps_cons (G : PartialGrid) (p : Cell) (d : Digit) (rest : List Digit)
    (recSol : Digit → Option CompleteGrid) (recSteps : Digit → ℕ) :
    tryDigitsSteps G p (d :: rest) recSol recSteps =
      if isValidMove G p.1 p.2 d then
        match recSol d with
        | some _ => recSteps d
        | none => recSteps d + tryDigitsSteps G p rest recSol recSteps
      else
        tryDigitsSteps G p rest recSol recSteps := by
  simp only [tryDigitsSteps]
  rfl

/-- Exact number of recursive `Solve` invocations executed by Fig. 5 (`main.tex:200-222`) on input
grid `G` (counting the root call as `1`). -/
def solveSteps (G : PartialGrid) : ℕ :=
  match hfind : findEmpty G with
  | none => 1
  | some p =>
    have hp : G p.1 p.2 = none := ((findEmpty_eq_some_iff G p).mp hfind).1
    1 + tryDigitsSteps G p canonDigits
      (fun d ↦ solve (setCell G p (some d)))
      (fun d ↦
        have _hlt : (emptyCells (setCell G p (some d))).card < (emptyCells G).card := by
          have := card_emptyCells_setCell_some G p d hp
          omega
        solveSteps (setCell G p (some d)))
termination_by (emptyCells G).card

private lemma solveSteps_unfold (G : PartialGrid) :
    solveSteps G =
      match findEmpty G with
      | none => 1
      | some p =>
        1 + tryDigitsSteps G p canonDigits
          (fun d ↦ solve (setCell G p (some d)))
          (fun d ↦ solveSteps (setCell G p (some d))) := by
  rw [solveSteps]
  split <;> simp [*]

/-- Every execution of `Solve` performs at least one invocation (the root call). -/
theorem one_le_solveSteps (G : PartialGrid) : 1 ≤ solveSteps G := by
  rw [solveSteps_unfold]
  cases h : findEmpty G
  · simp
  · exact Nat.le_add_right 1 _

/-- On a completely filled grid, `Solve` terminates immediately in 1 invocation. -/
theorem solveSteps_of_complete {G : PartialGrid} (hG : IsComplete G) : solveSteps G = 1 := by
  rw [solveSteps_unfold, (findEmpty_eq_none_iff G).mpr hG]

private lemma tryDigitsSteps_ge_of_mem_fail {G : PartialGrid} {p : Cell} {ds : List Digit}
    {recSol : Digit → Option CompleteGrid} {recSteps : Digit → ℕ}
    (hfail : ∀ d ∈ ds, isValidMove G p.1 p.2 d = true → recSol d = none)
    {d : Digit} (hd : d ∈ ds) (hval : isValidMove G p.1 p.2 d = true) :
    recSteps d ≤ tryDigitsSteps G p ds recSol recSteps := by
  induction ds with
  | nil => cases hd
  | cons x rest ih =>
    unfold tryDigitsSteps
    by_cases hxv : isValidMove G p.1 p.2 x = true
    · simp only [hxv, ↓reduceIte]
      have hrx : recSol x = none := hfail x (List.mem_cons_self ..) hxv
      rw [hrx]
      dsimp only
      rcases List.mem_cons.mp hd with rfl | hrest
      · omega
      · have hle := ih (fun y hy ↦ hfail y (List.mem_cons_of_mem x hy)) hrest
        omega
    · simp only [hxv, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hd with rfl | hrest
      · exact absurd hval hxv
      · exact ih (fun y hy ↦ hfail y (List.mem_cons_of_mem x hy)) hrest

/-- If `G` is unsolvable and `findEmpty G = some p` has at least one locally valid move `d`,
then `Solve` must branch into `setCell G p (some d)` and hence executes strictly more than 1
recursive call (`2 ≤ solveSteps G`). -/
theorem two_le_solveSteps_of_unsolvable_valid_move {G : PartialGrid} (hG : IsValidPartial G)
    (hunsolv : ¬ ∃ M : CompleteGrid, IsSolutionOf G M) {p : Cell} (hfind : findEmpty G = some p)
    {d : Digit} (hval : isValidMove G p.1 p.2 d = true) :
    2 ≤ solveSteps G := by
  have hp : G p.1 p.2 = none := ((findEmpty_eq_some_iff G p).mp hfind).1
  rw [solveSteps_unfold, hfind]
  dsimp only
  have hfail : ∀ x ∈ canonDigits, isValidMove G p.1 p.2 x = true →
      solve (setCell G p (some x)) = none := by
    intro x _ hxv
    cases hres : solve (setCell G p (some x)) with
    | none => rfl
    | some M =>
      have hvalid' : IsValidPartial (setCell G p (some x)) :=
        (isValidPartial_setCell_some_iff hG hp x).mpr hxv
      have hM' := (isSolutionOf_iff _ _).mp (solve_sound hvalid' hres)
      exact absurd ⟨M, (isSolutionOf_iff _ _).mpr
        ⟨hM'.1, extends_trans (extends_setCell_of_empty hp x) hM'.2⟩⟩ hunsolv
  have hle := tryDigitsSteps_ge_of_mem_fail
    (recSteps := fun x ↦ solveSteps (setCell G p (some x))) hfail (mem_canonDigits d) hval
  have h1 : 1 ≤ solveSteps (setCell G p (some d)) := one_le_solveSteps _
  exact Nat.add_le_add_left (le_trans h1 hle) 1

private lemma tryDigitsSteps_ge_of_some {G : PartialGrid} {p : Cell} {ds : List Digit}
    {recSol : Digit → Option CompleteGrid} {recSteps : Digit → ℕ}
    {M : CompleteGrid} (h : tryDigits G p ds recSol = some M)
    {k : ℕ} (hk : ∀ d ∈ ds, isValidMove G p.1 p.2 d = true → (recSol d).isSome → k ≤ recSteps d) :
    k ≤ tryDigitsSteps G p ds recSol recSteps := by
  induction ds with
  | nil => simp [tryDigits] at h
  | cons x rest ih =>
    unfold tryDigits at h
    rw [tryDigitsSteps_cons]
    by_cases hxv : isValidMove G p.1 p.2 x = true
    · simp only [hxv, ↓reduceIte] at h ⊢
      cases hrx : recSol x with
      | some M' =>
        exact hk x (List.mem_cons_self ..) hxv (by simp [hrx])
      | none =>
        rw [hrx] at h
        dsimp only
        have hle := ih h (fun y hy ↦ hk y (List.mem_cons_of_mem x hy))
        exact le_trans hle (Nat.le_add_left _ _)
    · simp only [hxv, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h (fun y hy ↦ hk y (List.mem_cons_of_mem x hy))

/-- Any successful execution of `Solve` performs at least `(emptyCells G).card + 1` recursive
calls (one call per empty cell filled plus the terminal base call). -/
theorem card_emptyCells_add_one_le_solveSteps {G : PartialGrid} (hs : (solve G).isSome) :
    (emptyCells G).card + 1 ≤ solveSteps G := by
  suffices ∀ k : ℕ, ∀ G : PartialGrid, (emptyCells G).card = k → (solve G).isSome →
      k + 1 ≤ solveSteps G from
    this (emptyCells G).card G rfl hs
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hk hsome
    cases hres : solve G with
    | none => simp [hres] at hsome
    | some M =>
      rw [solveSteps_unfold]
      cases hfind : findEmpty G with
      | none =>
        have hcomp : IsComplete G := (findEmpty_eq_none_iff G).mp hfind
        have hempty : emptyCells G = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          have hsp := (isComplete_iff G).mp hcomp p.1 p.2
          rw [mem_emptyCells_iff] at hp
          simp [hp] at hsp
        have hzero : (emptyCells G).card = 0 := by rw [hempty, Finset.card_empty]
        dsimp only
        omega
      | some p =>
        dsimp only
        unfold solve at hres
        rw [solveSudoku_eq_of_findEmpty_some _ G hfind] at hres
        have hp : G p.1 p.2 = none := ((findEmpty_eq_some_iff G p).mp hfind).1
        have hle := tryDigitsSteps_ge_of_some
          (recSteps := fun d ↦ solveSteps (setCell G p (some d))) hres (k := k) (by
            intro d _ _ hrecSome
            have hcard : (emptyCells (setCell G p (some d))).card + 1 = k := by
              rw [card_emptyCells_setCell_some G p d hp, hk]
            have hlt : (emptyCells (setCell G p (some d))).card < k := by omega
            have hstep := ih _ hlt (setCell G p (some d)) rfl hrecSome
            omega)
        rw [Nat.add_comm]
        exact Nat.add_le_add_left hle 1

/-- If `G` is solvable, `findEmpty G = some p`, and the first candidate digit `0` is locally valid
at `p` yet leads to an unsolvable branch (`solve (setCell G p (some 0)) = none`), then `Solve`
backtracks from `0` and performs at least `(emptyCells G).card + 2` recursive calls. -/
theorem card_emptyCells_add_two_le_solveSteps_of_failed_zero {G : PartialGrid}
    (hG : IsValidPartial G) (hex : ∃ M : CompleteGrid, IsSolutionOf G M)
    {p : Cell} (hfind : findEmpty G = some p)
    (hval0 : isValidMove G p.1 p.2 0 = true)
    (hfail0 : solve (setCell G p (some 0)) = none) :
    (emptyCells G).card + 2 ≤ solveSteps G := by
  have hp : G p.1 p.2 = none := ((findEmpty_eq_some_iff G p).mp hfind).1
  obtain ⟨M, hM, _⟩ := solve_complete hG hex
  have hM' : tryDigits G p canonDigits (fun d ↦ solve (setCell G p (some d))) = some M := by
    unfold solve at hM
    rw [solveSudoku_eq_of_findEmpty_some _ G hfind] at hM
    exact hM
  have hcanon : canonDigits = (0 : Digit) :: (List.finRange (3 ^ 2)).tail := by
    decide
  rw [solveSteps_unfold, hfind]
  dsimp only
  rw [hcanon] at hM' ⊢
  rw [tryDigitsSteps_cons]
  simp only [hval0, ↓reduceIte, hfail0]
  unfold tryDigits at hM'
  simp only [hval0, ↓reduceIte, hfail0] at hM'
  have h0_ge1 : 1 ≤ solveSteps (setCell G p (some 0)) := one_le_solveSteps _
  have hrest_ge : (emptyCells G).card ≤
      tryDigitsSteps G p (List.finRange (3 ^ 2)).tail
        (fun d ↦ solve (setCell G p (some d)))
        (fun d ↦ solveSteps (setCell G p (some d))) := by
    apply tryDigitsSteps_ge_of_some hM'
    intro d _ _ hrecSome
    have hcard : (emptyCells (setCell G p (some d))).card + 1 = (emptyCells G).card :=
      card_emptyCells_setCell_some G p d hp
    have hstep := card_emptyCells_add_one_le_solveSteps hrecSome
    omega
  calc (emptyCells G).card + 2
      = 1 + (1 + (emptyCells G).card) := by omega
    _ ≤ 1 + (solveSteps (setCell G p (some 0)) +
          tryDigitsSteps G p (List.finRange (3 ^ 2)).tail
            (fun d ↦ solve (setCell G p (some d)))
            (fun d ↦ solveSteps (setCell G p (some d)))) :=
        Nat.add_le_add_left (Nat.add_le_add h0_ge1 hrest_ge) 1

/-- Five experimental puzzle difficulty levels (`main.tex:90`). -/
inductive Difficulty : Type
  | beginner
  | easy
  | medium
  | hard
  | extreme
  deriving DecidableEq, Repr

/-- Number of initial clues for each difficulty level (`main.tex:90`: Beginner 50, Easy 40,
Medium 35, Hard 27, Extreme 20). -/
def targetClues : Difficulty → ℕ
  | .beginner => 50
  | .easy => 40
  | .medium => 35
  | .hard => 27
  | .extreme => 20

lemma targetClues_le_81 (lvl : Difficulty) : targetClues lvl ≤ 81 := by
  cases lvl <;> decide

/-- Local position index `3 * (r % 3) + (c % 3) ∈ Fin 9` of cell `(r, c)` within its
$3 \times 3$ box. -/
def inBoxIndex (r c : Fin (3 ^ 2)) : Digit :=
  ⟨3 * (r.val % 3) + c.val % 3, by omega⟩

/-- Fill the three independent diagonal $3 \times 3$ boxes `(0,0)`, `(1,1)`, `(2,2)` with three
permutations `σ₀, σ₁, σ₂` of `1..9`, leaving all other cells empty (`main.tex:166-174`). -/
def fillDiagonalBoxes (σ₀ σ₁ σ₂ : Equiv.Perm Digit) : PartialGrid :=
  fun r c ↦
    if r.val / 3 = c.val / 3 then
      let idx := inBoxIndex r c
      match r.val / 3 with
      | 0 => some (σ₀ idx)
      | 1 => some (σ₁ idx)
      | _ => some (σ₂ idx)
    else
      none

/-- For every triple of permutations `σ₀, σ₁, σ₂`, filling the three diagonal $3 \times 3$ boxes
always yields a valid partial $9 \times 9$ Sudoku grid (`main.tex:167-174`). -/
theorem isValidPartial_fillDiagonalBoxes (σ₀ σ₁ σ₂ : Equiv.Perm Digit) :
    IsValidPartial (fillDiagonalBoxes σ₀ σ₁ σ₂) := by
  rw [isValidPartial_iff]
  intro p q hpeer d hp hq
  unfold fillDiagonalBoxes at hp hq
  split at hp
  · rename_i hpdiag
    split at hq
    · rename_i hqdiag
      rw [mem_getAffectedCells_iff, isPeer_iff, sameBox_iff] at hpeer
      rcases hpeer with ⟨hne, hr | hc | ⟨hbr, hbc⟩⟩
      · have hsame : p.1.val / 3 = q.1.val / 3 ∧ p.2.val / 3 = q.2.val / 3 := by
          have : q.1.val = p.1.val := congrArg Fin.val hr
          omega
        have hidx : inBoxIndex p.1 p.2 = inBoxIndex q.1 q.2 := by
          have hp_lt : p.1.val < 9 := p.1.isLt
          have : p.1.val / 3 = 0 ∨ p.1.val / 3 = 1 ∨ p.1.val / 3 = 2 := by omega
          rcases this with h0 | h1 | h2
          · rw [h0] at hp
            rw [← hsame.1, h0] at hq
            exact σ₀.injective ((Option.some.inj hp).trans (Option.some.inj hq).symm)
          · rw [h1] at hp
            rw [← hsame.1, h1] at hq
            exact σ₁.injective ((Option.some.inj hp).trans (Option.some.inj hq).symm)
          · rw [h2] at hp
            rw [← hsame.1, h2] at hq
            exact σ₂.injective ((Option.some.inj hp).trans (Option.some.inj hq).symm)
        have hval := congrArg Fin.val hidx
        simp only [inBoxIndex] at hval
        apply hne
        ext <;> omega
      · have hsame : p.1.val / 3 = q.1.val / 3 ∧ p.2.val / 3 = q.2.val / 3 := by
          have : q.2.val = p.2.val := congrArg Fin.val hc
          omega
        have hidx : inBoxIndex p.1 p.2 = inBoxIndex q.1 q.2 := by
          have hp_lt : p.1.val < 9 := p.1.isLt
          have : p.1.val / 3 = 0 ∨ p.1.val / 3 = 1 ∨ p.1.val / 3 = 2 := by omega
          rcases this with h0 | h1 | h2
          · rw [h0] at hp
            rw [← hsame.1, h0] at hq
            exact σ₀.injective ((Option.some.inj hp).trans (Option.some.inj hq).symm)
          · rw [h1] at hp
            rw [← hsame.1, h1] at hq
            exact σ₁.injective ((Option.some.inj hp).trans (Option.some.inj hq).symm)
          · rw [h2] at hp
            rw [← hsame.1, h2] at hq
            exact σ₂.injective ((Option.some.inj hp).trans (Option.some.inj hq).symm)
        have hval := congrArg Fin.val hidx
        simp only [inBoxIndex] at hval
        apply hne
        ext <;> omega
      · have hidx : inBoxIndex p.1 p.2 = inBoxIndex q.1 q.2 := by
          have hp_lt : p.1.val < 9 := p.1.isLt
          have : p.1.val / 3 = 0 ∨ p.1.val / 3 = 1 ∨ p.1.val / 3 = 2 := by omega
          rcases this with h0 | h1 | h2
          · rw [h0] at hp
            rw [← hbr, h0] at hq
            exact σ₀.injective ((Option.some.inj hp).trans (Option.some.inj hq).symm)
          · rw [h1] at hp
            rw [← hbr, h1] at hq
            exact σ₁.injective ((Option.some.inj hp).trans (Option.some.inj hq).symm)
          · rw [h2] at hp
            rw [← hbr, h2] at hq
            exact σ₂.injective ((Option.some.inj hp).trans (Option.some.inj hq).symm)
        have hval := congrArg Fin.val hidx
        simp only [inBoxIndex] at hval
        apply hne
        ext <;> omega
    · simp at hq
  · simp at hp

/-- Filling the three diagonal $3 \times 3$ boxes populates exactly 27 clues. -/
theorem clueCount_fillDiagonalBoxes (σ₀ σ₁ σ₂ : Equiv.Perm Digit) :
    clueCount (fillDiagonalBoxes σ₀ σ₁ σ₂) = 27 := by
  have hset : filledCells (fillDiagonalBoxes σ₀ σ₁ σ₂) =
      Finset.univ.filter (fun p : Cell ↦ p.1.val / 3 = p.2.val / 3) := by
    ext p
    simp only [mem_filledCells_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      fillDiagonalBoxes]
    by_cases h : p.1.val / 3 = p.2.val / 3
    · simp only [h, ↓reduceIte, iff_true]
      split <;> rfl
    · simp [h]
  rw [clueCount_eq_card_filledCells, hset]
  decide

/-- Clear the entries at all coordinates in `cells` (modeling lines 179–182 of Fig. 4). -/
def clearCells (G : PartialGrid) (cells : List Cell) : PartialGrid :=
  cells.foldl (fun acc p ↦ setCell acc p none) G

lemma clearCells_apply (G : PartialGrid) (cells : List Cell) (r c : Fin (3 ^ 2)) :
    clearCells G cells r c = if (r, c) ∈ cells then none else G r c := by
  induction cells generalizing G with
  | nil => simp [clearCells]
  | cons p rest ih =>
    simp only [clearCells, List.foldl_cons]
    rw [show rest.foldl (fun acc q ↦ setCell acc q none) (setCell G p none) =
      clearCells (setCell G p none) rest from rfl]
    rw [ih (setCell G p none)]
    by_cases hrest : (r, c) ∈ rest
    · simp [hrest]
    · by_cases hp : (r, c) = p
      · subst hp
        simp only [hrest, List.mem_cons, true_or, ↓reduceIte]
        exact setCell_apply_self_mk G r c none
      · simp [hrest, hp, setCell_apply_of_ne G hp]

lemma extends_clearCells (G : PartialGrid) (cells : List Cell) :
    Extends (clearCells G cells) G := by
  rw [extends_iff]
  intro r c d h
  rw [clearCells_apply] at h
  split at h
  · simp at h
  · exact h

lemma clueCount_clearCells_ofComplete (M : CompleteGrid) {cells : List Cell}
    (hnodup : cells.Nodup) :
    clueCount (clearCells (ofComplete M) cells) = 81 - cells.length := by
  have hempty : emptyCells (clearCells (ofComplete M) cells) = cells.toFinset := by
    ext p
    rw [mem_emptyCells_iff, clearCells_apply, List.mem_toFinset]
    by_cases hp : p ∈ cells <;> simp [hp]
  have hsum := card_emptyCells_add_clueCount (clearCells (ofComplete M) cells)
  rw [hempty, List.toFinset_card_of_nodup hnodup] at hsum
  omega

/-- `GenerateSudoku(clues)` (Fig. 4, `main.tex:163-186`): fills the three diagonal $3 \times 3$
boxes with permutations `σ₀, σ₁, σ₂`, completes the grid via `solveSudoku sched`, and removes the
first `81 - clues` cells in the shuffled coordinate permutation `cellOrder`. -/
def generateSudoku (σ₀ σ₁ σ₂ : Equiv.Perm Digit) (sched : DigitSchedule)
    (cellOrder : Equiv.Perm Cell) (clues : ℕ) : Option (PartialGrid × CompleteGrid) :=
  match solveSudoku sched (fillDiagonalBoxes σ₀ σ₁ σ₂) with
  | none => none
  | some sol =>
    let toRemove : List Cell := (rowMajorCells.map cellOrder).take (81 - clues)
    some (clearCells (ofComplete sol) toRemove, sol)

/-- Correctness of `GenerateSudoku` (Fig. 4, `main.tex:163-186`): whenever `generateSudoku`
produces `(puzzle, sol)`, `sol` is a valid complete $9 \times 9$ Sudoku matrix, `puzzle` is a
valid partial Sudoku admitting `sol` as a solution, and `puzzle` has exactly `min clues 81`
clues. -/
theorem generateSudoku_sound (σ₀ σ₁ σ₂ : Equiv.Perm Digit) (sched : DigitSchedule)
    (cellOrder : Equiv.Perm Cell) (clues : ℕ) {puzzle : PartialGrid} {sol : CompleteGrid}
    (hgen : generateSudoku σ₀ σ₁ σ₂ sched cellOrder clues = some (puzzle, sol)) :
    Matrix.IsSudokuMatrixFinSq (n := 3) sol ∧
      IsValidPartial puzzle ∧
      IsSolutionOf puzzle sol ∧
      clueCount puzzle = min clues 81 := by
  unfold generateSudoku at hgen
  cases hsolve : solveSudoku sched (fillDiagonalBoxes σ₀ σ₁ σ₂) with
  | none => simp [hsolve] at hgen
  | some M =>
    rw [hsolve] at hgen
    simp only [Option.some.injEq, Prod.mk.injEq] at hgen
    rcases hgen with ⟨hpuzzle, hMeq⟩
    subst hMeq
    have hdiagValid : IsValidPartial (fillDiagonalBoxes σ₀ σ₁ σ₂) :=
      isValidPartial_fillDiagonalBoxes σ₀ σ₁ σ₂
    have hsolM : IsSolutionOf (fillDiagonalBoxes σ₀ σ₁ σ₂) M :=
      solveSudoku_sound sched hdiagValid hsolve
    let toRemove : List Cell := (rowMajorCells.map cellOrder).take (81 - clues)
    have hnodup : toRemove.Nodup :=
      (nodup_rowMajorCells.map cellOrder.injective).take
    have hlen : toRemove.length = 81 - clues := by
      simp only [toRemove, List.length_take, List.length_map, length_rowMajorCells]
      omega
    have hExt : Extends puzzle (ofComplete M) := by
      rw [← hpuzzle]
      exact extends_clearCells (ofComplete M) toRemove
    have hMat : Matrix.IsSudokuMatrixFinSq (n := 3) M :=
      ((isSolutionOf_iff _ _).mp hsolM).1
    have hSolPuzzle : IsSolutionOf puzzle M := (isSolutionOf_iff _ _).mpr ⟨hMat, hExt⟩
    have hValidPuzzle : IsValidPartial puzzle := isValidPartial_of_isSolutionOf hSolPuzzle
    have hClues : clueCount puzzle = min clues 81 := by
      rw [← hpuzzle, clueCount_clearCells_ofComplete M hnodup, hlen]
      omega
    exact ⟨hMat, hValidPuzzle, hSolPuzzle, hClues⟩

/-- Every puzzle generated by `generateSudoku` is solvable by deterministic backtracking `solve`.
-/
theorem solve_generateSudoku_isSome (σ₀ σ₁ σ₂ : Equiv.Perm Digit) (sched : DigitSchedule)
    (cellOrder : Equiv.Perm Cell) (clues : ℕ) {puzzle : PartialGrid} {sol : CompleteGrid}
    (hgen : generateSudoku σ₀ σ₁ σ₂ sched cellOrder clues = some (puzzle, sol)) :
    (solve puzzle).isSome := by
  obtain ⟨_, hvalid, hsol, _⟩ := generateSudoku_sound σ₀ σ₁ σ₂ sched cellOrder clues hgen
  exact (solve_isSome_iff hvalid).mpr ⟨sol, hsol⟩

/-- Diagonal-box permutation extracted from block `(b, b)` of `canonicalSudoku`. -/
private noncomputable def diagBlockPermOfCanonical (b : Fin 3) : Equiv.Perm Digit :=
  Equiv.ofBijective
    (fun idx : Digit ↦
      let r : Fin (3 ^ 2) := ⟨3 * b.val + idx.val / 3, by omega⟩
      let c : Fin (3 ^ 2) := ⟨3 * b.val + idx.val % 3, by omega⟩
      canonicalSudoku r c)
    ((Finite.injective_iff_bijective (f := fun idx : Digit ↦
      let r : Fin (3 ^ 2) := ⟨3 * b.val + idx.val / 3, by omega⟩
      let c : Fin (3 ^ 2) := ⟨3 * b.val + idx.val % 3, by omega⟩
      canonicalSudoku r c)).mp (by
      intro idx₁ idx₂ hEq
      have hsub := isSudokuMatrixFinSq_canonicalSudoku.subblock_injective b b
      let p₁ : Fin 3 × Fin 3 := (⟨idx₁.val / 3, by omega⟩, ⟨idx₁.val % 3, by omega⟩)
      let p₂ : Fin 3 × Fin 3 := (⟨idx₂.val / 3, by omega⟩, ⟨idx₂.val % 3, by omega⟩)
      have h1 : Matrix.sudokuBlockEquiv 3 (b, p₁.1) = ⟨3 * b.val + idx₁.val / 3, by omega⟩ := by
        ext; simp only [Matrix.sudokuBlockEquiv_apply_val, p₁]; omega
      have h2 : Matrix.sudokuBlockEquiv 3 (b, p₁.2) = ⟨3 * b.val + idx₁.val % 3, by omega⟩ := by
        ext; simp only [Matrix.sudokuBlockEquiv_apply_val, p₁]; omega
      have h3 : Matrix.sudokuBlockEquiv 3 (b, p₂.1) = ⟨3 * b.val + idx₂.val / 3, by omega⟩ := by
        ext; simp only [Matrix.sudokuBlockEquiv_apply_val, p₂]; omega
      have h4 : Matrix.sudokuBlockEquiv 3 (b, p₂.2) = ⟨3 * b.val + idx₂.val % 3, by omega⟩ := by
        ext; simp only [Matrix.sudokuBlockEquiv_apply_val, p₂]; omega
      have hp : p₁ = p₂ := by
        apply hsub
        simpa only [h1, h2, h3, h4] using hEq
      have hp1 := congrArg (fun x : Fin 3 × Fin 3 ↦ x.1.val) hp
      have hp2 := congrArg (fun x : Fin 3 × Fin 3 ↦ x.2.val) hp
      simp only [p₁, p₂] at hp1 hp2
      ext
      omega))

/-- Unconditional non-vacuity witness for `generateSudoku`: for any complete digit schedule,
any cell-removal permutation, and any clue budget `clues` (in particular all five difficulty
levels in `targetClues`), there exist diagonal-box permutations for which `generateSudoku`
succeeds and outputs a valid solvable puzzle with `min clues 81` clues. -/
theorem exists_generateSudoku_some (sched : DigitSchedule) (hsched : IsCompleteSchedule sched)
    (cellOrder : Equiv.Perm Cell) (clues : ℕ) :
    ∃ (σ₀ σ₁ σ₂ : Equiv.Perm Digit) (puzzle : PartialGrid) (sol : CompleteGrid),
      generateSudoku σ₀ σ₁ σ₂ sched cellOrder clues = some (puzzle, sol) ∧
        IsSolutionOf puzzle sol ∧ clueCount puzzle = min clues 81 := by
  let σ₀ := diagBlockPermOfCanonical 0
  let σ₁ := diagBlockPermOfCanonical 1
  let σ₂ := diagBlockPermOfCanonical 2
  have hExt : Extends (fillDiagonalBoxes σ₀ σ₁ σ₂) (ofComplete canonicalSudoku) := by
    rw [extends_iff]
    intro r c d hrc
    unfold fillDiagonalBoxes at hrc
    split at hrc
    · rename_i hdiag
      have hr : r.val < 9 := r.isLt
      have hc : c.val < 9 := c.isLt
      have hb : r.val / 3 = 0 ∨ r.val / 3 = 1 ∨ r.val / 3 = 2 := by omega
      rcases hb with h0 | h1 | h2
      · rw [h0] at hrc
        have hd : σ₀ (inBoxIndex r c) = d := Option.some.inj hrc
        rw [← hd, ofComplete_apply]
        have hrEq :
            (⟨3 * (0 : Fin 3).val + (inBoxIndex r c).val / 3, by omega⟩ : Fin (3 ^ 2)) = r := by
          ext; simp only [inBoxIndex]; omega
        have hcEq :
            (⟨3 * (0 : Fin 3).val + (inBoxIndex r c).val % 3, by omega⟩ : Fin (3 ^ 2)) = c := by
          ext; simp only [inBoxIndex]; omega
        change some (canonicalSudoku r c) =
          some (canonicalSudoku ⟨3 * (0 : Fin 3).val + (inBoxIndex r c).val / 3, _⟩
            ⟨3 * (0 : Fin 3).val + (inBoxIndex r c).val % 3, _⟩)
        rw [hrEq, hcEq]
      · rw [h1] at hrc
        have hd : σ₁ (inBoxIndex r c) = d := Option.some.inj hrc
        rw [← hd, ofComplete_apply]
        have hrEq :
            (⟨3 * (1 : Fin 3).val + (inBoxIndex r c).val / 3, by omega⟩ : Fin (3 ^ 2)) = r := by
          ext; simp only [inBoxIndex]; omega
        have hcEq :
            (⟨3 * (1 : Fin 3).val + (inBoxIndex r c).val % 3, by omega⟩ : Fin (3 ^ 2)) = c := by
          ext; simp only [inBoxIndex]; omega
        change some (canonicalSudoku r c) =
          some (canonicalSudoku ⟨3 * (1 : Fin 3).val + (inBoxIndex r c).val / 3, _⟩
            ⟨3 * (1 : Fin 3).val + (inBoxIndex r c).val % 3, _⟩)
        rw [hrEq, hcEq]
      · rw [h2] at hrc
        have hd : σ₂ (inBoxIndex r c) = d := Option.some.inj hrc
        rw [← hd, ofComplete_apply]
        have hrEq :
            (⟨3 * (2 : Fin 3).val + (inBoxIndex r c).val / 3, by omega⟩ : Fin (3 ^ 2)) = r := by
          ext; simp only [inBoxIndex]; omega
        have hcEq :
            (⟨3 * (2 : Fin 3).val + (inBoxIndex r c).val % 3, by omega⟩ : Fin (3 ^ 2)) = c := by
          ext; simp only [inBoxIndex]; omega
        change some (canonicalSudoku r c) =
          some (canonicalSudoku ⟨3 * (2 : Fin 3).val + (inBoxIndex r c).val / 3, _⟩
            ⟨3 * (2 : Fin 3).val + (inBoxIndex r c).val % 3, _⟩)
        rw [hrEq, hcEq]
    · simp at hrc
  have hdiagValid := isValidPartial_fillDiagonalBoxes σ₀ σ₁ σ₂
  obtain ⟨sol, hsolEq, _⟩ := solveSudoku_complete sched hsched hdiagValid
    ⟨canonicalSudoku, (isSolutionOf_iff _ _).mpr ⟨isSudokuMatrixFinSq_canonicalSudoku, hExt⟩⟩
  let toRemove : List Cell := (rowMajorCells.map cellOrder).take (81 - clues)
  let puzzle : PartialGrid := clearCells (ofComplete sol) toRemove
  have hgen : generateSudoku σ₀ σ₁ σ₂ sched cellOrder clues = some (puzzle, sol) := by
    unfold generateSudoku
    rw [hsolEq]
  obtain ⟨_, _, hsolP, hclues⟩ := generateSudoku_sound σ₀ σ₁ σ₂ sched cellOrder clues hgen
  exact ⟨σ₀, σ₁, σ₂, puzzle, sol, hgen, hsolP, hclues⟩

end Papers.arxiv_2507_09708
