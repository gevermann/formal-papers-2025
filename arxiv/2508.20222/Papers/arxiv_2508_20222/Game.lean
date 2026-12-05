module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, Michael Lucas, Steven J.
   Miller, Iana Vranesko, Ren Watson, Cameron White, "The Ordered Zeckendorf Game",
   arXiv:2508.20222, https://arxiv.org/abs/2508.20222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Remoteness
public import PaperLib.Data.Nat.Zeckendorf

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Ordered Zeckendorf Game: Rules, Monovariant, Termination, and Quadratic Upper Bound

This module formalizes the foundational definitions, move rules, impartial game digraph,
strictly decreasing monovariant, termination theorem, and quadratic upper bound of
Bortnovskyi, Lucas, Miller, Vranesko, Watson, and White (*The Ordered Zeckendorf Game*,
`arXiv:2508.20222`, Sections 1 and 2).

The paper's Fibonacci indexing convention sets $F_1 = 1$, $F_2 = 2$, and
$F_{i+1} = F_i + F_{i-1}$ for $i \ge 2$, which agrees with `Nat.fib (i + 1)` for all $i \ge 1$.
Game states are ordered lists of positive Fibonacci indices `s : List ℕ` (`IsValidState s`),
starting from `initialState n = List.replicate n 1`. Five local adjacent move rules
(`MoveKind`: `merge`, `mergeOnes`, `split`, `splitTwos`, `switch`) form the impartial game
digraph `gameDigraph` on `List ℕ`.

## Main declarations

- `Papers.arxiv_2508_20222.paperFib`: paper-indexed Fibonacci sequence (`F_1 = 1, F_2 = 2, ...`).
- `Papers.arxiv_2508_20222.IsValidState`, `initialState`, `sumFib`, `orderedZeckendorf`,
  `zeckendorfCount`: game states, Fibonacci sum, and ordered Zeckendorf decomposition.
- `Papers.arxiv_2508_20222.MoveKind`, `StepAt`, `Move`, `gameDigraph`: the five move rules and
  impartial game digraph on `List ℕ`.
- `Papers.arxiv_2508_20222.monovariant`: weighted sum $f(S) = \sum_{j=1}^k (k+1-j) F_{i_j}$,
  strictly decreasing along every move (`monovariant_lt_of_move`).
- `Papers.arxiv_2508_20222.gameWF`, `gameOutFinite`, `maxGameLength`: well-foundedness,
  out-local finiteness, and maximal game length $M(n) = \mathrm{height}(\mathrm{initialState}\ n)$.
- `Papers.arxiv_2508_20222.Play`: inductive sequence of legal moves with exact length.
- `Papers.arxiv_2508_20222.termination_and_final_state`: every play terminates finitely in the
  ordered Zeckendorf decomposition of $n$.
- `Papers.arxiv_2508_20222.maxGameLength_le`: quadratic upper bound $M(n) \le n(n-1)/2$.

## Source correspondence

- `finilized.tex` (up to `\end{document}` at line 602):
  - Definition (Two-Player Ordered Zeckendorf Game, lines 148-158): `MoveKind`, `StepAt`, `Move`,
    `initialState`, `isSink_iff_orderedZeckendorf`.
  - Theorem (`\label{thm:termination}`, lines 164-167, proof lines 293-336):
    `gameWF`, `termination_and_final_state`.
  - Theorem (`\label{thm:upper-bound-termination}`, lines 182-187, proof lines 293-332):
    `monovariant`, `monovariant_lt_of_move`, `maxGameLength`, `maxGameLength_le`,
    `maxGameLength_le_real`.

## Formalization Notes

None for the definitions and theorems in this module (line 114 prints $F_i = F_i + F_{i-1}$
in introductory prose, while line 146 states the intended recurrence $F_{i+1} = F_i + F_{i-1}$).
-/

@[expose] public section

namespace Papers.arxiv_2508_20222

open Nat List

/-! ### Paper-indexed Fibonacci numbers and valid game states -/

/-- The paper-indexed Fibonacci number `F_i`, equal to `0` at `i = 0` and `Nat.fib (i + 1)` for
`i ≥ 1` (`F_1 = 1`, `F_2 = 2`, `F_3 = 3`, `F_4 = 5`, ...). -/
def paperFib (i : ℕ) : ℕ :=
  if i = 0 then 0 else Nat.fib (i + 1)

theorem paperFib_def (i : ℕ) :
    paperFib i = if i = 0 then 0 else Nat.fib (i + 1) :=
  rfl

@[simp, grind =]
theorem paperFib_zero : paperFib 0 = 0 := rfl

@[simp, grind =]
theorem paperFib_one : paperFib 1 = 1 := rfl

@[simp, grind =]
theorem paperFib_two : paperFib 2 = 2 := rfl

@[simp, grind =]
theorem paperFib_three : paperFib 3 = 3 := rfl

theorem paperFib_eq_fib {i : ℕ} (hi : 1 ≤ i) : paperFib i = Nat.fib (i + 1) := by
  simp [paperFib, Nat.ne_of_gt hi]

/-- Recurrence `F_{i+1} = F_i + F_{i-1}` for all `i ≥ 2`. -/
theorem paperFib_add_one {i : ℕ} (hi : 2 ≤ i) :
    paperFib (i + 1) = paperFib i + paperFib (i - 1) := by
  rw [paperFib_eq_fib (by omega), paperFib_eq_fib (by omega), paperFib_eq_fib (by omega)]
  have h : i + 1 + 1 = (i - 1 + 1) + 2 := by omega
  rw [h, Nat.fib_add_two, show i - 1 + 1 + 1 = i + 1 by omega, add_comm]

/-- Addition recurrence `F_{i+2} = F_i + F_{i+1}` for all `i ≥ 1`. -/
theorem paperFib_add_two {i : ℕ} (hi : 1 ≤ i) :
    paperFib (i + 2) = paperFib i + paperFib (i + 1) := by
  have h := paperFib_add_one (i := i + 1) (by omega)
  rw [Nat.add_sub_cancel] at h
  linarith

/-- `paperFib` is strictly increasing on all of `ℕ`. -/
theorem paperFib_strictMono : StrictMono paperFib := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  match i with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    rw [paperFib_eq_fib (by omega), paperFib_eq_fib (by omega)]
    exact Nat.fib_lt_fib_succ (by omega)

@[simp]
theorem paperFib_lt_iff {a b : ℕ} : paperFib a < paperFib b ↔ a < b :=
  paperFib_strictMono.lt_iff_lt

@[simp]
theorem paperFib_le_iff {a b : ℕ} : paperFib a ≤ paperFib b ↔ a ≤ b :=
  paperFib_strictMono.le_iff_le

@[simp]
theorem paperFib_pos_iff {i : ℕ} : 0 < paperFib i ↔ 0 < i := by
  simpa [paperFib_zero] using paperFib_lt_iff (a := 0) (b := i)

theorem one_le_paperFib {i : ℕ} (hi : 1 ≤ i) : 1 ≤ paperFib i :=
  paperFib_pos_iff.mpr hi

/-- A list of Fibonacci indices is a valid game state if every entry is at least `1`. -/
def IsValidState (s : List ℕ) : Prop :=
  ∀ i ∈ s, 1 ≤ i

theorem isValidState_def (s : List ℕ) : IsValidState s = (∀ i ∈ s, 1 ≤ i) := rfl

@[simp, grind =]
theorem isValidState_iff {s : List ℕ} : IsValidState s ↔ ∀ i ∈ s, 1 ≤ i := Iff.rfl

theorem isValidState_nil : IsValidState [] := by simp

theorem isValidState_cons {a : ℕ} {s : List ℕ} :
    IsValidState (a :: s) ↔ 1 ≤ a ∧ IsValidState s := by
  simp [isValidState_iff]

theorem isValidState_append {s₁ s₂ : List ℕ} :
    IsValidState (s₁ ++ s₂) ↔ IsValidState s₁ ∧ IsValidState s₂ := by
  simp [isValidState_iff, or_imp, forall_and]

/-- Initial state `(F_1, ..., F_1)` consisting of `n` copies of `F_1`. -/
def initialState (n : ℕ) : List ℕ :=
  List.replicate n 1

theorem initialState_def (n : ℕ) : initialState n = List.replicate n 1 := rfl

@[simp]
theorem length_initialState (n : ℕ) : (initialState n).length = n := by
  simp [initialState]

theorem isValidState_initialState (n : ℕ) : IsValidState (initialState n) := by
  intro i hi
  simp only [initialState, List.mem_replicate] at hi
  omega

/-- Total value `∑ F_{i_j}` represented by a game state `s`. -/
def sumFib (s : List ℕ) : ℕ :=
  (s.map paperFib).sum

theorem sumFib_def (s : List ℕ) : sumFib s = (s.map paperFib).sum := rfl

@[simp, grind =]
theorem sumFib_nil : sumFib [] = 0 := rfl

@[simp, grind =]
theorem sumFib_cons (a : ℕ) (s : List ℕ) : sumFib (a :: s) = paperFib a + sumFib s := by
  simp [sumFib]

@[simp, grind =]
theorem sumFib_append (s₁ s₂ : List ℕ) : sumFib (s₁ ++ s₂) = sumFib s₁ + sumFib s₂ := by
  simp [sumFib]

@[simp]
theorem sumFib_initialState (n : ℕ) : sumFib (initialState n) = n := by
  simp [sumFib, initialState]

/-- The ascending ordered Zeckendorf decomposition of `n` in paper indices. -/
def orderedZeckendorf (n : ℕ) : List ℕ :=
  n.zeckendorf.reverse.map (· - 1)

theorem orderedZeckendorf_def (n : ℕ) :
    orderedZeckendorf n = n.zeckendorf.reverse.map (· - 1) := rfl

/-- Number of summands `Z(n)` in the Zeckendorf decomposition of `n`. -/
def zeckendorfCount (n : ℕ) : ℕ :=
  n.zeckendorf.length

theorem zeckendorfCount_def (n : ℕ) : zeckendorfCount n = n.zeckendorf.length := rfl

@[simp]
theorem length_orderedZeckendorf (n : ℕ) :
    (orderedZeckendorf n).length = zeckendorfCount n := by
  simp [orderedZeckendorf, zeckendorfCount]

@[simp]
theorem orderedZeckendorf_zero : orderedZeckendorf 0 = [] := by
  simp [orderedZeckendorf]

@[simp]
theorem zeckendorfCount_zero : zeckendorfCount 0 = 0 := by
  simp [zeckendorfCount]

theorem isValidState_orderedZeckendorf (n : ℕ) : IsValidState (orderedZeckendorf n) := by
  intro i hi
  rw [orderedZeckendorf, List.mem_map] at hi
  rcases hi with ⟨k, hk, rfl⟩
  rw [List.mem_reverse] at hk
  have hk2 := (Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem hk
  omega

@[simp]
theorem sumFib_orderedZeckendorf (n : ℕ) : sumFib (orderedZeckendorf n) = n := by
  rw [sumFib, orderedZeckendorf, List.map_map]
  have hcongr : List.map (paperFib ∘ (· - 1)) n.zeckendorf.reverse =
      n.zeckendorf.reverse.map Nat.fib := by
    refine List.map_congr_left fun k hk ↦ ?_
    rw [List.mem_reverse] at hk
    have hk2 := (Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem hk
    simp only [Function.comp_apply, paperFib_eq_fib (by omega : 1 ≤ k - 1)]
    congr 1
    omega
  rw [hcongr, List.map_reverse, List.sum_reverse, Nat.sum_zeckendorf_fib]

private local instance instTransGapTwoLe : IsTrans ℕ fun a b ↦ a + 2 ≤ b :=
  ⟨fun _ _ _ h₁ h₂ ↦ by omega⟩

private local instance instTransGapTwoGe : IsTrans ℕ fun a b ↦ b + 2 ≤ a :=
  ⟨fun _ _ _ h₁ h₂ ↦ by omega⟩

private theorem isChain_gap_two_reverse_map_sub_one {l : List ℕ} (hl : l.IsZeckendorfRep) :
    (l.reverse.map (· - 1)).IsChain (fun a b ↦ a + 2 ≤ b) := by
  have hpw : l.Pairwise (fun a b ↦ b + 2 ≤ a) := hl.pairwise_add_two_le
  have hrev : l.reverse.Pairwise (fun a b ↦ a + 2 ≤ b) := by
    rw [List.pairwise_reverse]
    exact hpw
  have h2 : ∀ k ∈ l.reverse, 2 ≤ k := fun k hk ↦ hl.two_le_of_mem (List.mem_reverse.mp hk)
  have hmap : (l.reverse.map (· - 1)).Pairwise (fun a b ↦ a + 2 ≤ b) := by
    rw [List.pairwise_map]
    refine hrev.imp_of_mem fun ha hb hab ↦ ?_
    have ha2 := h2 _ ha
    have hb2 := h2 _ hb
    omega
  exact hmap.isChain

/-- `orderedZeckendorf n` is a strictly increasing non-consecutive sequence of indices. -/
theorem orderedZeckendorf_isChain (n : ℕ) :
    (orderedZeckendorf n).IsChain (fun a b ↦ a + 2 ≤ b) :=
  isChain_gap_two_reverse_map_sub_one (Nat.isZeckendorfRep_zeckendorf n)

/-- Uniqueness of the ordered Zeckendorf decomposition: any valid state whose adjacent terms differ
by at least `2` and whose Fibonacci sum is `n` equals `orderedZeckendorf n`. -/
theorem eq_orderedZeckendorf_of_isChain {s : List ℕ} {n : ℕ} (hs : IsValidState s)
    (hchain : s.IsChain (fun a b ↦ a + 2 ≤ b)) (hsum : sumFib s = n) :
    s = orderedZeckendorf n := by
  let l : List ℕ := (s.map (· + 1)).reverse
  have hrev_pw : s.Pairwise (fun a b ↦ a + 2 ≤ b) :=
    List.isChain_iff_pairwise.mp hchain
  have hl_pw : l.Pairwise (fun a b ↦ b + 2 ≤ a) := by
    dsimp only [l]
    rw [List.pairwise_reverse, List.pairwise_map]
    exact hrev_pw.imp fun h ↦ by omega
  have hl_two : ∀ k ∈ l, 2 ≤ k := by
    intro k hk
    dsimp only [l] at hk
    rw [List.mem_reverse, List.mem_map] at hk
    rcases hk with ⟨i, hi, rfl⟩
    have := hs i hi
    omega
  have hl_rep : l.IsZeckendorfRep := by
    rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
    refine ⟨hl_pw, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact hl_two a ha
  have hl_sum : (l.map Nat.fib).sum = n := by
    dsimp only [l]
    rw [List.map_reverse, List.sum_reverse, List.map_map, ← hsum, sumFib]
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    exact (paperFib_eq_fib (hs i hi)).symm
  have hzeck : n.zeckendorf = l := by
    rw [← hl_sum]
    exact Nat.zeckendorf_sum_fib hl_rep
  rw [orderedZeckendorf, hzeck]
  dsimp only [l]
  rw [List.reverse_reverse, List.map_map]
  nth_rw 1 [← List.map_id s]
  refine List.map_congr_left fun x _ ↦ ?_
  simp

/-! ### The five legal move rules and the impartial game digraph -/

/-- The five legal move rules of the Ordered Zeckendorf Game. -/
inductive MoveKind : Type
  | merge
  | mergeOnes
  | split
  | splitTwos
  | switch
  deriving DecidableEq, Repr

/-- Performing move rule `kind` at `0`-based index `p` transforms state `s` into state `t`. -/
def StepAt (kind : MoveKind) (p : ℕ) (s t : List ℕ) : Prop :=
  match kind with
  | .merge => ∃ pre post i, 1 ≤ i ∧ p = pre.length ∧
      s = pre ++ [i, i + 1] ++ post ∧ t = pre ++ [i + 2] ++ post
  | .mergeOnes => ∃ pre post, p = pre.length ∧
      s = pre ++ [1, 1] ++ post ∧ t = pre ++ [2] ++ post
  | .split => ∃ pre post i, 2 < i ∧ p = pre.length ∧
      s = pre ++ [i, i] ++ post ∧ t = pre ++ [i - 2, i + 1] ++ post
  | .splitTwos => ∃ pre post, p = pre.length ∧
      s = pre ++ [2, 2] ++ post ∧ t = pre ++ [1, 3] ++ post
  | .switch => ∃ pre post i j, 1 ≤ j ∧ j < i ∧ p = pre.length ∧
      s = pre ++ [i, j] ++ post ∧ t = pre ++ [j, i] ++ post

/-- Single legal move relation `s → t` in the Ordered Zeckendorf Game. -/
def Move (s t : List ℕ) : Prop :=
  ∃ kind p, StepAt kind p s t

theorem move_def (s t : List ℕ) : Move s t = ∃ kind p, StepAt kind p s t := rfl

/-- The Ordered Zeckendorf Game modeled as a `Digraph (List ℕ)`. -/
def gameDigraph : Digraph (List ℕ) where
  Adj := Move

theorem gameDigraph_adj (s t : List ℕ) : gameDigraph.Adj s t ↔ Move s t := Iff.rfl

/-- Every legal move preserves validity (`1 ≤ i` for all entries). -/
theorem isValidState_of_stepAt {kind : MoveKind} {p : ℕ} {s t : List ℕ}
    (hs : IsValidState s) (hstep : StepAt kind p s t) : IsValidState t := by
  cases kind with
  | merge =>
    rcases hstep with ⟨pre, post, i, hi, -, rfl, rfl⟩
    simp only [isValidState_append, isValidState_cons, isValidState_nil] at hs ⊢
    exact ⟨⟨hs.1.1, by omega, trivial⟩, hs.2⟩
  | mergeOnes =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    simp only [isValidState_append, isValidState_cons, isValidState_nil] at hs ⊢
    exact ⟨⟨hs.1.1, by omega, trivial⟩, hs.2⟩
  | split =>
    rcases hstep with ⟨pre, post, i, hi, -, rfl, rfl⟩
    simp only [isValidState_append, isValidState_cons, isValidState_nil] at hs ⊢
    exact ⟨⟨hs.1.1, by omega, by omega, trivial⟩, hs.2⟩
  | splitTwos =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    simp only [isValidState_append, isValidState_cons, isValidState_nil] at hs ⊢
    exact ⟨⟨hs.1.1, by omega, by omega, trivial⟩, hs.2⟩
  | switch =>
    rcases hstep with ⟨pre, post, i, j, hj, hji, -, rfl, rfl⟩
    simp only [isValidState_append, isValidState_cons, isValidState_nil] at hs ⊢
    exact ⟨⟨hs.1.1, hj, by omega, trivial⟩, hs.2⟩

theorem isValidState_of_move {s t : List ℕ} (hs : IsValidState s) (hmove : Move s t) :
    IsValidState t := by
  rcases hmove with ⟨kind, p, hstep⟩
  exact isValidState_of_stepAt hs hstep

/-- Every legal move preserves the total Fibonacci sum `sumFib`. -/
theorem sumFib_eq_of_stepAt {kind : MoveKind} {p : ℕ} {s t : List ℕ}
    (hstep : StepAt kind p s t) : sumFib t = sumFib s := by
  cases kind with
  | merge =>
    rcases hstep with ⟨pre, post, i, hi, -, rfl, rfl⟩
    have hfib := paperFib_add_two hi
    simp only [sumFib_append, sumFib_cons, sumFib_nil, add_zero]
    omega
  | mergeOnes =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    simp only [sumFib_append, sumFib_cons, sumFib_nil, paperFib_one, paperFib_two, add_zero]
  | split =>
    rcases hstep with ⟨pre, post, i, hi, -, rfl, rfl⟩
    have h1 := paperFib_add_one (i := i) (by omega)
    have h2 := paperFib_add_one (i := i - 1) (by omega)
    have him : i - 1 - 1 = i - 2 := by omega
    have his : i - 1 + 1 = i := by omega
    rw [him, his] at h2
    simp only [sumFib_append, sumFib_cons, sumFib_nil, add_zero]
    omega
  | splitTwos =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    simp only [sumFib_append, sumFib_cons, sumFib_nil, paperFib_one, paperFib_two,
      paperFib_three, add_zero]
  | switch =>
    rcases hstep with ⟨pre, post, i, j, -, -, -, rfl, rfl⟩
    simp only [sumFib_append, sumFib_cons, sumFib_nil, add_zero]
    omega

theorem sumFib_eq_of_move {s t : List ℕ} (hmove : Move s t) : sumFib t = sumFib s := by
  rcases hmove with ⟨kind, p, hstep⟩
  exact sumFib_eq_of_stepAt hstep

theorem sumFib_eq_of_reflTransGen {s t : List ℕ} (h : Relation.ReflTransGen Move s t) :
    sumFib t = sumFib s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (sumFib_eq_of_move hstep).trans ih

theorem isValidState_of_reflTransGen {s t : List ℕ} (hs : IsValidState s)
    (h : Relation.ReflTransGen Move s t) : IsValidState t := by
  induction h with
  | refl => exact hs
  | tail _ hstep ih => exact isValidState_of_move ih hstep

private lemma split_at_pair {s : List ℕ} {p : ℕ} (hp : p + 1 < s.length) :
    ∃ a b, s[p] = a ∧ s[p + 1] = b ∧ s = s.take p ++ [a, b] ++ s.drop (p + 2) := by
  refine ⟨s[p], s[p + 1], rfl, rfl, ?_⟩
  have h1 : s.take (p + 2) = s.take p ++ [s[p], s[p + 1]] := by
    rw [show p + 2 = (p + 1) + 1 by rfl,
      List.take_succ_eq_append_getElem (by omega : p + 1 < s.length),
      List.take_succ_eq_append_getElem (by omega : p < s.length), List.append_assoc]
    rfl
  rw [List.append_assoc, ← List.append_assoc (s.take p) [s[p], s[p + 1]], ← h1,
    List.take_append_drop]

private lemma isChain_of_not_move {s : List ℕ} (hs : IsValidState s)
    (hsink : gameDigraph.IsSink s) : s.IsChain (fun a b ↦ a + 2 ≤ b) := by
  rw [List.isChain_iff_getElem]
  intro p hp
  obtain ⟨a, b, ha_eq, hb_eq, hs_eq⟩ := split_at_pair hp
  have ha1 : 1 ≤ a := hs a (ha_eq ▸ List.getElem_mem _)
  have hb1 : 1 ≤ b := hs b (hb_eq ▸ List.getElem_mem _)
  have hpre : p = (s.take p).length := by simp; omega
  have hnot_sw : ¬ b < a := by
    intro hlt
    exact hsink _ ⟨.switch, p, s.take p, s.drop (p + 2), a, b, hb1, hlt, hpre, hs_eq, rfl⟩
  have hnot_eq : a ≠ b := by
    rintro rfl
    rcases Nat.lt_trichotomy a 2 with hlt2 | rfl | hgt2
    · have ha_one : a = 1 := by omega
      subst ha_one
      exact hsink _ ⟨.mergeOnes, p, s.take p, s.drop (p + 2), hpre, hs_eq, rfl⟩
    · exact hsink _ ⟨.splitTwos, p, s.take p, s.drop (p + 2), hpre, hs_eq, rfl⟩
    · exact hsink _ ⟨.split, p, s.take p, s.drop (p + 2), a, hgt2, hpre, hs_eq, rfl⟩
  have hnot_succ : b ≠ a + 1 := by
    rintro rfl
    exact hsink _ ⟨.merge, p, s.take p, s.drop (p + 2), a, ha1, hpre, hs_eq, rfl⟩
  omega

private lemma not_stepAt_of_isChain_pair {pre post : List ℕ} {a b : ℕ}
    (hchain : (pre ++ [a, b] ++ post).IsChain (fun x y ↦ x + 2 ≤ y)) : a + 2 ≤ b := by
  rw [List.isChain_iff_getElem] at hchain
  have h := hchain pre.length (by simp)
  simpa [List.append_assoc] using h

/-- A valid state `s` is terminal (a sink in `gameDigraph`) if and only if it equals the ordered
Zeckendorf decomposition of `sumFib s`. -/
theorem isSink_iff_orderedZeckendorf {s : List ℕ} (hs : IsValidState s) :
    gameDigraph.IsSink s ↔ s = orderedZeckendorf (sumFib s) := by
  constructor
  · intro hsink
    exact eq_orderedZeckendorf_of_isChain hs (isChain_of_not_move hs hsink) rfl
  · rintro heq t ⟨kind, p, hstep⟩
    have hchain : s.IsChain (fun a b ↦ a + 2 ≤ b) := by
      rw [heq]
      exact orderedZeckendorf_isChain (sumFib s)
    cases kind with
    | merge =>
      rcases hstep with ⟨pre, post, i, -, -, rfl, -⟩
      have h := not_stepAt_of_isChain_pair hchain
      omega
    | mergeOnes =>
      rcases hstep with ⟨pre, post, -, rfl, -⟩
      have h := not_stepAt_of_isChain_pair hchain
      omega
    | split =>
      rcases hstep with ⟨pre, post, i, -, -, rfl, -⟩
      have h := not_stepAt_of_isChain_pair hchain
      omega
    | splitTwos =>
      rcases hstep with ⟨pre, post, -, rfl, -⟩
      have h := not_stepAt_of_isChain_pair hchain
      omega
    | switch =>
      rcases hstep with ⟨pre, post, i, j, -, hji, -, rfl, -⟩
      have h := not_stepAt_of_isChain_pair hchain
      omega

/-! ### The strictly decreasing monovariant -/

/-- Weighted Fibonacci potential `f(S) = ∑_{j=1}^k (k + 1 - j) F_{i_j}`. -/
def monovariant : List ℕ → ℕ
  | [] => 0
  | a :: t => (t.length + 1) * paperFib a + monovariant t

@[simp, grind =]
theorem monovariant_nil : monovariant [] = 0 := rfl

@[simp, grind =]
theorem monovariant_cons (a : ℕ) (t : List ℕ) :
    monovariant (a :: t) = (t.length + 1) * paperFib a + monovariant t := rfl

@[simp]
theorem monovariant_append (u v : List ℕ) :
    monovariant (u ++ v) = monovariant u + v.length * sumFib u + monovariant v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, monovariant_cons, List.length_append, ih, sumFib_cons]
    ring

/-- Explicit finite-sum representation `∑ j : Fin s.length, (s.length - j.1) * paperFib s[j]`. -/
theorem monovariant_eq_sum (s : List ℕ) :
    monovariant s = ∑ j : Fin s.length, (s.length - j.1) * paperFib s[j] := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [monovariant_cons, ih]
    symm
    change ∑ j : Fin (t.length + 1), (t.length + 1 - j.1) * paperFib (a :: t)[j] =
      (t.length + 1) * paperFib a + ∑ j : Fin t.length, (t.length - j.1) * paperFib t[j]
    rw [Fin.sum_univ_succ]
    simp

private lemma two_mul_monovariant_initialState (n : ℕ) :
    2 * monovariant (initialState n) = n * (n + 1) := by
  induction n with
  | zero => simp [initialState]
  | succ n ih =>
    rw [initialState, List.replicate_succ, monovariant_cons, List.length_replicate,
      paperFib_one, mul_one]
    have h1 : 2 * monovariant (List.replicate n 1) = n * (n + 1) := ih
    linarith

/-- `monovariant` of the initial state `(F_1, ..., F_1)` equals `n * (n + 1) / 2`. -/
theorem monovariant_initialState (n : ℕ) :
    monovariant (initialState n) = n * (n + 1) / 2 := by
  have h := two_mul_monovariant_initialState n
  omega

/-- Every state satisfies `sumFib s ≤ monovariant s`. -/
theorem sumFib_le_monovariant (s : List ℕ) : sumFib s ≤ monovariant s := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [sumFib_cons, monovariant_cons]
    have h1 : paperFib a ≤ (t.length + 1) * paperFib a :=
      Nat.le_mul_of_pos_left (paperFib a) (Nat.succ_pos _)
    omega

theorem le_monovariant_of_sumFib_eq {s : List ℕ} {n : ℕ} (h : sumFib s = n) :
    n ≤ monovariant s :=
  h ▸ sumFib_le_monovariant s

/-- Exact monovariant drop for each of the five legal move rules. -/
theorem monovariant_stepAt_drop {kind : MoveKind} {p : ℕ} {s t : List ℕ}
    (hstep : StepAt kind p s t) :
    match kind with
    | .merge => ∃ pre post i, 1 ≤ i ∧ s = pre ++ [i, i + 1] ++ post ∧
        monovariant t + sumFib pre + paperFib i = monovariant s
    | .mergeOnes => ∃ pre post, s = pre ++ [1, 1] ++ post ∧
        monovariant t + sumFib pre + 1 = monovariant s
    | .split => ∃ pre post i, 2 < i ∧ s = pre ++ [i, i] ++ post ∧
        monovariant t + paperFib (i - 1) = monovariant s
    | .splitTwos => ∃ pre post, s = pre ++ [2, 2] ++ post ∧
        monovariant t + 1 = monovariant s
    | .switch => ∃ pre post i j, j < i ∧ s = pre ++ [i, j] ++ post ∧
        monovariant t + (paperFib i - paperFib j) = monovariant s := by
  cases kind with
  | merge =>
    rcases hstep with ⟨pre, post, i, hi, -, rfl, rfl⟩
    refine ⟨pre, post, i, hi, rfl, ?_⟩
    have hfib := paperFib_add_two hi
    simp only [monovariant_append, List.length_cons, List.length_nil,
      monovariant_cons, monovariant_nil, sumFib_append, sumFib_cons, sumFib_nil, add_zero,
      zero_add]
    nlinarith
  | mergeOnes =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    refine ⟨pre, post, rfl, ?_⟩
    simp only [monovariant_append, List.length_cons, List.length_nil,
      monovariant_cons, monovariant_nil, sumFib_append, sumFib_cons, sumFib_nil, paperFib_one,
      paperFib_two, add_zero, zero_add]
    ring
  | split =>
    rcases hstep with ⟨pre, post, i, hi, -, rfl, rfl⟩
    refine ⟨pre, post, i, hi, rfl, ?_⟩
    have h1 := paperFib_add_one (i := i) (by omega)
    have h2 := paperFib_add_one (i := i - 1) (by omega)
    rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] at h2
    simp only [monovariant_append, List.length_cons, List.length_nil,
      monovariant_cons, monovariant_nil, sumFib_append, sumFib_cons, sumFib_nil, add_zero,
      zero_add]
    nlinarith
  | splitTwos =>
    rcases hstep with ⟨pre, post, -, rfl, rfl⟩
    refine ⟨pre, post, rfl, ?_⟩
    simp only [monovariant_append, List.length_cons, List.length_nil,
      monovariant_cons, monovariant_nil, sumFib_append, sumFib_cons, sumFib_nil, paperFib_one,
      paperFib_two, paperFib_three, add_zero, zero_add]
    ring
  | switch =>
    rcases hstep with ⟨pre, post, i, j, -, hji, -, rfl, rfl⟩
    refine ⟨pre, post, i, j, hji, rfl, ?_⟩
    have hlt : paperFib j ≤ paperFib i := paperFib_le_iff.mpr hji.le
    have hsub : paperFib j + (paperFib i - paperFib j) = paperFib i := Nat.add_sub_of_le hlt
    simp only [monovariant_append, List.length_cons, List.length_nil,
      monovariant_cons, monovariant_nil, sumFib_append, sumFib_cons, sumFib_nil, add_zero,
      zero_add]
    nlinarith

/-- Every legal move strictly decreases `monovariant`. -/
theorem monovariant_lt_of_move {s t : List ℕ} (hmove : Move s t) :
    monovariant t < monovariant s := by
  rcases hmove with ⟨kind, p, hstep⟩
  have hdrop := monovariant_stepAt_drop hstep
  cases kind with
  | merge =>
    rcases hdrop with ⟨pre, post, i, hi, -, heq⟩
    have := one_le_paperFib hi
    omega
  | mergeOnes =>
    rcases hdrop with ⟨pre, post, -, heq⟩
    omega
  | split =>
    rcases hdrop with ⟨pre, post, i, hi, -, heq⟩
    have := one_le_paperFib (i := i - 1) (by omega)
    omega
  | splitTwos =>
    rcases hdrop with ⟨pre, post, -, heq⟩
    omega
  | switch =>
    rcases hdrop with ⟨pre, post, i, j, hji, -, heq⟩
    have := paperFib_strictMono hji
    omega

/-! ### Well-foundedness, out-local finiteness, maximal length, and termination -/

/-- Reverse adjacency in `gameDigraph` is well-founded (the game always terminates). -/
theorem gameWF : WellFounded (flip gameDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure fun h ↦ monovariant_lt_of_move h

private noncomputable def applyKindAt (kind : MoveKind) (p : ℕ) (s : List ℕ) : List ℕ :=
  let pre := s.take p
  let post := s.drop (p + 2)
  match kind with
  | .merge => pre ++ [s[p]! + 2] ++ post
  | .mergeOnes => pre ++ [2] ++ post
  | .split => pre ++ [s[p]! - 2, s[p]! + 1] ++ post
  | .splitTwos => pre ++ [1, 3] ++ post
  | .switch => pre ++ [s[p + 1]!, s[p]!] ++ post

private lemma eq_applyKindAt_of_stepAt {kind : MoveKind} {p : ℕ} {s t : List ℕ}
    (hstep : StepAt kind p s t) : p < s.length ∧ t = applyKindAt kind p s := by
  cases kind with
  | merge =>
    rcases hstep with ⟨pre, post, i, -, rfl, rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    simp [applyKindAt, List.take_left']
  | mergeOnes =>
    rcases hstep with ⟨pre, post, rfl, rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    simp [applyKindAt, List.take_left']
  | split =>
    rcases hstep with ⟨pre, post, i, -, rfl, rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    simp [applyKindAt, List.take_left']
  | splitTwos =>
    rcases hstep with ⟨pre, post, rfl, rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    simp [applyKindAt, List.take_left']
  | switch =>
    rcases hstep with ⟨pre, post, i, j, -, -, rfl, rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    simp [applyKindAt, List.take_left']

/-- Every state has finitely many legal successor states. -/
theorem gameOutFinite : gameDigraph.IsOutLocallyFinite := by
  classical
  intro s
  let kinds : Finset MoveKind :=
    {.merge, .mergeOnes, .split, .splitTwos, .switch}
  let finSet : Finset (List ℕ) :=
    (kinds ×ˢ Finset.range s.length).image fun ⟨k, p⟩ ↦ applyKindAt k p s
  refine finSet.finite_toSet.subset ?_
  intro t ht
  rcases ht with ⟨kind, p, hstep⟩
  obtain ⟨hp, hteq⟩ := eq_applyKindAt_of_stepAt hstep
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(kind, p), ?_, hteq.symm⟩)
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hp⟩
  cases kind <;> simp [kinds]

/-- Maximal game length `M(n)` starting from `initialState n`. -/
noncomputable def maxGameLength (n : ℕ) : ℕ :=
  gameDigraph.height gameWF gameOutFinite (initialState n)

theorem maxGameLength_def (n : ℕ) :
    maxGameLength n = gameDigraph.height gameWF gameOutFinite (initialState n) := rfl

/-- An explicit sequence of legal moves from `s` to `t`, indexed by its move count. -/
inductive Play : List ℕ → List ℕ → ℕ → Prop
  | refl (s : List ℕ) : Play s s 0
  | step {s u t : List ℕ} {len : ℕ} : Move s u → Play u t len → Play s t (len + 1)

theorem play_iff_reflTransGen {s t : List ℕ} :
    (∃ len, Play s t len) ↔ Relation.ReflTransGen Move s t := by
  constructor
  · rintro ⟨len, h⟩
    induction h with
    | refl => exact .refl
    | step hmove _ ih => exact .head hmove ih
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, Play.refl _⟩
    | head hmove _ ih =>
      obtain ⟨len, hplay⟩ := ih
      exact ⟨len + 1, Play.step hmove hplay⟩

/-- Monovariant upper bound on the length of any play `s →* t`. -/
theorem play_length_add_monovariant_le {s t : List ℕ} {len : ℕ} (h : Play s t len) :
    monovariant t + len ≤ monovariant s := by
  induction h with
  | refl => simp
  | step hmove _ ih =>
    have hlt := monovariant_lt_of_move hmove
    omega

/-- Any play from `initialState n` has length at most `n * (n - 1) / 2`. -/
theorem play_length_le_upper {n : ℕ} {t : List ℕ} {len : ℕ}
    (h : Play (initialState n) t len) : len ≤ n * (n - 1) / 2 := by
  have h1 := play_length_add_monovariant_le h
  have hreach : Relation.ReflTransGen Move (initialState n) t := play_iff_reflTransGen.mp ⟨len, h⟩
  have hsum : sumFib t = n := by
    simpa [sumFib_initialState] using sumFib_eq_of_reflTransGen hreach
  have ht := le_monovariant_of_sumFib_eq hsum
  have h0 := two_mul_monovariant_initialState n
  cases n with
  | zero =>
    have hm0 : monovariant (initialState 0) = 0 := by omega
    omega
  | succ m =>
    have h2 : 2 * (len + (m + 1)) ≤ 2 * monovariant (initialState (m + 1)) := by omega
    rw [h0] at h2
    have hmul : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    have h3 : 2 * len ≤ (m + 1) * m := by omega
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    omega

/-- Every play is bounded in length by `gameDigraph.height`. -/
theorem play_length_le_height {s t : List ℕ} {len : ℕ} (h : Play s t len) :
    len ≤ gameDigraph.height gameWF gameOutFinite s := by
  induction h with
  | refl => exact Nat.zero_le _
  | step hmove _ ih =>
    have hlt := Digraph.height_lt_of_adj (hwf := gameWF) (hfin := gameOutFinite) hmove
    omega

/-- From any state `s`, there exists a play to a terminal sink attaining `gameDigraph.height s`. -/
theorem exists_play_isSink_length_eq_height (s : List ℕ) :
    ∃ t, gameDigraph.IsSink t ∧ Play s t (gameDigraph.height gameWF gameOutFinite s) := by
  induction s using gameWF.induction with
  | h s ih =>
    by_cases hs : gameDigraph.IsSink s
    · refine ⟨s, hs, ?_⟩
      rw [Digraph.height_eq_zero_of_isSink hs]
      exact Play.refl s
    · obtain ⟨u, hsu, hu_eq⟩ :=
        Digraph.exists_adj_height_add_one (hwf := gameWF) (hfin := gameOutFinite) hs
      obtain ⟨t, ht_sink, ht_play⟩ := ih u hsu
      refine ⟨t, ht_sink, ?_⟩
      rw [← hu_eq]
      exact Play.step hsu ht_play

/-- **Theorem 1.3 (`thm:termination`)**: The Ordered Zeckendorf Game always terminates in finitely
many moves, and every reachable terminal state from `initialState n` equals `orderedZeckendorf n`,
the strictly increasing Zeckendorf decomposition of `n`. -/
theorem termination_and_final_state (n : ℕ) :
    WellFounded (flip gameDigraph.Adj) ∧
    (∀ s, Relation.ReflTransGen Move (initialState n) s → gameDigraph.IsSink s →
      s = orderedZeckendorf n) ∧
    (∀ s len, Play (initialState n) s len → len ≤ n * (n - 1) / 2) ∧
    (orderedZeckendorf n).IsChain (fun a b ↦ a + 2 ≤ b) ∧
    sumFib (orderedZeckendorf n) = n := by
  refine ⟨gameWF, ?_, fun s len h ↦ play_length_le_upper h, orderedZeckendorf_isChain n,
    sumFib_orderedZeckendorf n⟩
  intro s hreach hsink
  have hval := isValidState_of_reflTransGen (isValidState_initialState n) hreach
  have hsum := sumFib_eq_of_reflTransGen hreach
  rw [sumFib_initialState] at hsum
  rw [(isSink_iff_orderedZeckendorf hval).mp hsink, hsum]

/-- There exists a complete game from `initialState n` to `orderedZeckendorf n` of length
`maxGameLength n`, and every play from `initialState n` has length at most `maxGameLength n`. -/
theorem maxGameLength_characterization (n : ℕ) :
    Play (initialState n) (orderedZeckendorf n) (maxGameLength n) ∧
    ∀ s len, Play (initialState n) s len → len ≤ maxGameLength n := by
  obtain ⟨t, ht_sink, ht_play⟩ := exists_play_isSink_length_eq_height (initialState n)
  have hreach := (play_iff_reflTransGen).mp ⟨_, ht_play⟩
  have hterm := (termination_and_final_state n).2.1 t hreach ht_sink
  subst hterm
  exact ⟨ht_play, fun s len h ↦ play_length_le_height h⟩

/-- **Theorem 1.5 (`thm:upper-bound-termination`)**: The maximal game length `M(n)` satisfies
`M(n) ≤ n * (n - 1) / 2`. -/
theorem maxGameLength_le (n : ℕ) : maxGameLength n ≤ n * (n - 1) / 2 :=
  play_length_le_upper (maxGameLength_characterization n).1

/-- Real-valued version of `maxGameLength_le`: `(M(n) : ℝ) ≤ n * (n - 1) / 2`. -/
theorem maxGameLength_le_real (n : ℕ) :
    (maxGameLength n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h := maxGameLength_le n
  cases n with
  | zero =>
    simp at h
    simp [h]
  | succ m =>
    have hreal : (((m + 1) * m / 2 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 := by
      have heven : 2 ∣ (m + 1) * m := Nat.even_mul_pred_self (m + 1) |> Even.two_dvd
      have hc : (2 : ℝ) * (((m + 1) * m / 2 : ℕ) : ℝ) = ((m + 1) * m : ℕ) := by
        exact_mod_cast Nat.mul_div_cancel' heven
      push_cast at hc ⊢
      linarith
    have hle : (maxGameLength (m + 1) : ℝ) ≤ (((m + 1) * m / 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith

end Papers.arxiv_2508_20222
