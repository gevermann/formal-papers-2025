module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Enchong Li, Akito Tsujii,
   "Two Dimensional Silver Dollar Game", arXiv:2506.06307 (v1),
   https://arxiv.org/abs/2506.06307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06307.Basic

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Two-Dimensional Silver Dollar Game with a Push and Jumping Variant

This module formalizes Subsection 1.1 of Ryohei Miyadera, Enchong Li, and Akito Tsujii,
*Two Dimensional Silver Dollar Game* (`arXiv:2506.06307v1`).

## Main declarations

- `Papers.arxiv_2506_06307.pushSilverDollarDigraph`,
  `Papers.arxiv_2506_06307.pushSilverDollarDigraph_adj_iff`,
  `Papers.arxiv_2506_06307.pushSilverDollarDigraph_wellFounded_flip`
- `Papers.arxiv_2506_06307.pushSilverDollarDigraph_isSink_of_zeroCoinPos`,
  `Papers.arxiv_2506_06307.pushSilverDollarDigraph_not_isPPosition_of_oneCoinPos`
- `Papers.arxiv_2506_06307.jumpingOnOrOverSilverDollarDigraph`,
  `Papers.arxiv_2506_06307.jumpingOnOrOverSilverDollarDigraph_adj_iff`,
  `Papers.arxiv_2506_06307.jumpingOnOrOverSilverDollarDigraph_wellFounded_flip`,
  `Papers.arxiv_2506_06307.jumpingOnOrOverSilverDollar_isPPosition_iff`
- `Papers.arxiv_2506_06307.pushSilverDollar_isPPosition_one_one_one_two`,
  `Papers.arxiv_2506_06307.pushSilverDollar_not_isPPosition_one_one_two_two`,
  `Papers.arxiv_2506_06307.pushSilverDollar_theorem2_counterexample`
- `Papers.arxiv_2506_06307.pushSilverDollar_nonvacuity_ppos`,
  `Papers.arxiv_2506_06307.pushSilverDollar_nonvacuity_push_move`

## Source correspondence

- `1D2Dcoindrop.tex` (`arXiv:2506.06307v1`, Subsection 1.1):
  - `\label{twocoinwithpush}` & Figures `\ref{twodrop}`, `\ref{twodropv}`, `\ref{twodroph}`:
    `pushSilverDollarDigraph`, `pushSilverDollarDigraph_adj_iff`,
    `pushSilverDollarDigraph_isSink_of_zeroCoinPos`, and
    `pushSilverDollarDigraph_not_isPPosition_of_oneCoinPos`.
  - `\label{sumoftwocoin}`: `jumpingOnOrOverSilverDollarDigraph`,
    `jumpingOnOrOverSilverDollarDigraph_adj_iff`, and
    `jumpingOnOrOverSilverDollar_isPPosition_iff`.
  - Theorem 2 (`1D2Dcoindrop.tex:192-195`): disproved for `pushSilverDollarDigraph` by
    `pushSilverDollar_theorem2_counterexample`, while the bitwise-xor condition
    `(w - 1) ⊕ (x - 1) ⊕ (y - 1) ⊕ (z - 1) = 0` holds on `OnBoard w x ∧ OnBoard y z` for
    `jumpingOnOrOverSilverDollarDigraph` (`jumpingOnOrOverSilverDollar_isPPosition_iff`).

## Formalization Notes

- `1D2Dcoindrop.tex` (`arXiv:2506.06307v1`), Theorem 2 (lines 192–195): The theorem states that
  the $\mathcal{P}$-positions of the game of Definition `\ref{twocoinwithpush}` are
  `{(w, x, y, z) : (w - 1) ⊕ (x - 1) ⊕ (y - 1) ⊕ (z - 1) = 0}`. On the 1-indexed board
  `{1, 2, ...}^2` where dropping a coin to coordinate `0` removes it from play (yielding a
  1-coin $\mathcal{N}$-position), `(1, 1, 1, 2)` satisfies
  `(1 - 1) ⊕ (1 - 1) ⊕ (1 - 1) ⊕ (2 - 1) = 1 ≠ 0` yet every legal move leaves at most one coin
  on the board, so `(1, 1, 1, 2)` is a $\mathcal{P}$-position
  (`pushSilverDollar_isPPosition_one_one_one_two`), and consequently `(1, 1, 2, 2)` has bitwise xor
  `0` yet moves to `(1, 1, 1, 2)` and is an $\mathcal{N}$-position
  (`pushSilverDollar_not_isPPosition_one_one_two_two`). The bitwise-xor characterization holds
  instead on `OnBoard w x ∧ OnBoard y z` for the variant permitting jumping on or over another
  coin (`\label{sumoftwocoin}`, `jumpingOnOrOverSilverDollar_isPPosition_iff`).
-/

public section

namespace Papers.arxiv_2506_06307

/-! ### 1. Two-Dimensional Silver Dollar Game with a Push -/

/-- Move digraph of the two-dimensional Silver Dollar game with a push (`\label{twocoinwithpush}`,
Figures `\ref{twodrop}`, `\ref{twodropv}`, `\ref{twodroph}`): from `(w, x, y, z)`, a player selects
an on-board coin and moves it horizontally left or vertically upward, either without landing on or
passing the other coin, or pushing a blocking coin in the same row or column off the board to
coordinate `0` while landing at or beyond that coin's former square. -/
def pushSilverDollarDigraph : Digraph BoardPos4 where
  Adj p q :=
    let (w, x, y, z) := p
    let (w', x', y', z') := q
    -- Coin 1 horizontal move left without push, dropping off board (`w' = 0`)
    (OnBoard w x ∧ w' = 0 ∧ ¬ (OnBoard y z ∧ x = z ∧ y < w) ∧ x' = x ∧ y' = y ∧ z' = z) ∨
    -- Coin 1 horizontal move left without push, staying on board (`1 ≤ w' < w`)
    (OnBoard w x ∧ 1 ≤ w' ∧ w' < w ∧ ¬ (OnBoard y z ∧ x = z ∧ w' ≤ y ∧ y < w) ∧
      x' = x ∧ y' = y ∧ z' = z) ∨
    -- Coin 1 horizontal push off board (Figure `\ref{twodroph}`)
    (OnBoard w x ∧ OnBoard y z ∧ x = z ∧ y < w ∧ 1 ≤ w' ∧ w' ≤ y ∧
      x' = x ∧ y' = 0 ∧ z' = z) ∨
    -- Coin 1 vertical move upward without push, dropping off board (`x' = 0`)
    (OnBoard w x ∧ x' = 0 ∧ ¬ (OnBoard y z ∧ w = y ∧ z < x) ∧ w' = w ∧ y' = y ∧ z' = z) ∨
    -- Coin 1 vertical move upward without push, staying on board (`1 ≤ x' < x`)
    (OnBoard w x ∧ 1 ≤ x' ∧ x' < x ∧ ¬ (OnBoard y z ∧ w = y ∧ x' ≤ z ∧ z < x) ∧
      w' = w ∧ y' = y ∧ z' = z) ∨
    -- Coin 1 vertical push off board (Figure `\ref{twodropv}`)
    (OnBoard w x ∧ OnBoard y z ∧ w = y ∧ z < x ∧ 1 ≤ x' ∧ x' ≤ z ∧
      w' = w ∧ y' = y ∧ z' = 0) ∨
    -- Coin 2 horizontal move left without push, dropping off board (`y' = 0`)
    (OnBoard y z ∧ y' = 0 ∧ ¬ (OnBoard w x ∧ x = z ∧ w < y) ∧ w' = w ∧ x' = x ∧ z' = z) ∨
    -- Coin 2 horizontal move left without push, staying on board (`1 ≤ y' < y`)
    (OnBoard y z ∧ 1 ≤ y' ∧ y' < y ∧ ¬ (OnBoard w x ∧ x = z ∧ y' ≤ w ∧ w < y) ∧
      w' = w ∧ x' = x ∧ z' = z) ∨
    -- Coin 2 horizontal push off board
    (OnBoard y z ∧ OnBoard w x ∧ x = z ∧ w < y ∧ 1 ≤ y' ∧ y' ≤ w ∧
      w' = 0 ∧ x' = x ∧ z' = z) ∨
    -- Coin 2 vertical move upward without push, dropping off board (`z' = 0`)
    (OnBoard y z ∧ z' = 0 ∧ ¬ (OnBoard w x ∧ w = y ∧ x < z) ∧ w' = w ∧ x' = x ∧ y' = y) ∨
    -- Coin 2 vertical move upward without push, staying on board (`1 ≤ z' < z`)
    (OnBoard y z ∧ 1 ≤ z' ∧ z' < z ∧ ¬ (OnBoard w x ∧ w = y ∧ z' ≤ x ∧ x < z) ∧
      w' = w ∧ x' = x ∧ y' = y) ∨
    -- Coin 2 vertical push off board
    (OnBoard y z ∧ OnBoard w x ∧ w = y ∧ x < z ∧ 1 ≤ z' ∧ z' ≤ x ∧
      w' = w ∧ x' = 0 ∧ y' = y)

/-- Definitional unfolding of `pushSilverDollarDigraph`. -/
lemma pushSilverDollarDigraph_def :
    pushSilverDollarDigraph =
      ⟨fun p q ↦
        let (w, x, y, z) := p
        let (w', x', y', z') := q
        (OnBoard w x ∧ w' = 0 ∧ ¬ (OnBoard y z ∧ x = z ∧ y < w) ∧ x' = x ∧ y' = y ∧ z' = z) ∨
        (OnBoard w x ∧ 1 ≤ w' ∧ w' < w ∧ ¬ (OnBoard y z ∧ x = z ∧ w' ≤ y ∧ y < w) ∧
          x' = x ∧ y' = y ∧ z' = z) ∨
        (OnBoard w x ∧ OnBoard y z ∧ x = z ∧ y < w ∧ 1 ≤ w' ∧ w' ≤ y ∧
          x' = x ∧ y' = 0 ∧ z' = z) ∨
        (OnBoard w x ∧ x' = 0 ∧ ¬ (OnBoard y z ∧ w = y ∧ z < x) ∧ w' = w ∧ y' = y ∧ z' = z) ∨
        (OnBoard w x ∧ 1 ≤ x' ∧ x' < x ∧ ¬ (OnBoard y z ∧ w = y ∧ x' ≤ z ∧ z < x) ∧
          w' = w ∧ y' = y ∧ z' = z) ∨
        (OnBoard w x ∧ OnBoard y z ∧ w = y ∧ z < x ∧ 1 ≤ x' ∧ x' ≤ z ∧
          w' = w ∧ y' = y ∧ z' = 0) ∨
        (OnBoard y z ∧ y' = 0 ∧ ¬ (OnBoard w x ∧ x = z ∧ w < y) ∧ w' = w ∧ x' = x ∧ z' = z) ∨
        (OnBoard y z ∧ 1 ≤ y' ∧ y' < y ∧ ¬ (OnBoard w x ∧ x = z ∧ y' ≤ w ∧ w < y) ∧
          w' = w ∧ x' = x ∧ z' = z) ∨
        (OnBoard y z ∧ OnBoard w x ∧ x = z ∧ w < y ∧ 1 ≤ y' ∧ y' ≤ w ∧
          w' = 0 ∧ x' = x ∧ z' = z) ∨
        (OnBoard y z ∧ z' = 0 ∧ ¬ (OnBoard w x ∧ w = y ∧ x < z) ∧ w' = w ∧ x' = x ∧ y' = y) ∨
        (OnBoard y z ∧ 1 ≤ z' ∧ z' < z ∧ ¬ (OnBoard w x ∧ w = y ∧ z' ≤ x ∧ x < z) ∧
          w' = w ∧ x' = x ∧ y' = y) ∨
        (OnBoard y z ∧ OnBoard w x ∧ w = y ∧ x < z ∧ 1 ≤ z' ∧ z' ≤ x ∧
          w' = w ∧ x' = 0 ∧ y' = y)⟩ := by
  unfold pushSilverDollarDigraph
  rfl

/-- Characterization of edges in `pushSilverDollarDigraph`. -/
@[simp, grind =]
theorem pushSilverDollarDigraph_adj_iff {w x y z w' x' y' z' : ℕ} :
    pushSilverDollarDigraph.Adj (w, x, y, z) (w', x', y', z') ↔
      (OnBoard w x ∧ w' = 0 ∧ ¬ (OnBoard y z ∧ x = z ∧ y < w) ∧ x' = x ∧ y' = y ∧ z' = z) ∨
      (OnBoard w x ∧ 1 ≤ w' ∧ w' < w ∧ ¬ (OnBoard y z ∧ x = z ∧ w' ≤ y ∧ y < w) ∧
        x' = x ∧ y' = y ∧ z' = z) ∨
      (OnBoard w x ∧ OnBoard y z ∧ x = z ∧ y < w ∧ 1 ≤ w' ∧ w' ≤ y ∧
        x' = x ∧ y' = 0 ∧ z' = z) ∨
      (OnBoard w x ∧ x' = 0 ∧ ¬ (OnBoard y z ∧ w = y ∧ z < x) ∧ w' = w ∧ y' = y ∧ z' = z) ∨
      (OnBoard w x ∧ 1 ≤ x' ∧ x' < x ∧ ¬ (OnBoard y z ∧ w = y ∧ x' ≤ z ∧ z < x) ∧
        w' = w ∧ y' = y ∧ z' = z) ∨
      (OnBoard w x ∧ OnBoard y z ∧ w = y ∧ z < x ∧ 1 ≤ x' ∧ x' ≤ z ∧
        w' = w ∧ y' = y ∧ z' = 0) ∨
      (OnBoard y z ∧ y' = 0 ∧ ¬ (OnBoard w x ∧ x = z ∧ w < y) ∧ w' = w ∧ x' = x ∧ z' = z) ∨
      (OnBoard y z ∧ 1 ≤ y' ∧ y' < y ∧ ¬ (OnBoard w x ∧ x = z ∧ y' ≤ w ∧ w < y) ∧
        w' = w ∧ x' = x ∧ z' = z) ∨
      (OnBoard y z ∧ OnBoard w x ∧ x = z ∧ w < y ∧ 1 ≤ y' ∧ y' ≤ w ∧
        w' = 0 ∧ x' = x ∧ z' = z) ∨
      (OnBoard y z ∧ z' = 0 ∧ ¬ (OnBoard w x ∧ w = y ∧ x < z) ∧ w' = w ∧ x' = x ∧ y' = y) ∨
      (OnBoard y z ∧ 1 ≤ z' ∧ z' < z ∧ ¬ (OnBoard w x ∧ w = y ∧ z' ≤ x ∧ x < z) ∧
        w' = w ∧ x' = x ∧ y' = y) ∨
      (OnBoard y z ∧ OnBoard w x ∧ w = y ∧ x < z ∧ 1 ≤ z' ∧ z' ≤ x ∧
        w' = w ∧ x' = 0 ∧ y' = y) := by
  rw [pushSilverDollarDigraph_def]

/-- Every move in `pushSilverDollarDigraph` strictly decreases the coordinate sum. -/
theorem pushSilverDollarDigraph_sum_lt_of_adj {p q : BoardPos4}
    (h : pushSilverDollarDigraph.Adj p q) :
    q.1 + q.2.1 + q.2.2.1 + q.2.2.2 < p.1 + p.2.1 + p.2.2.1 + p.2.2.2 := by
  rcases p with ⟨w, x, y, z⟩
  rcases q with ⟨w', x', y', z'⟩
  simp only [pushSilverDollarDigraph_adj_iff, onBoard_iff] at h
  rcases h with
    ⟨⟨hw, _⟩, rfl, _, rfl, rfl, rfl⟩ |
    ⟨_, _, hw', _, rfl, rfl, rfl⟩ |
    ⟨_, ⟨hy, _⟩, _, hyw, _, hw'y, rfl, rfl, rfl⟩ |
    ⟨⟨_, hx⟩, rfl, _, rfl, rfl, rfl⟩ |
    ⟨_, _, hx', _, rfl, rfl, rfl⟩ |
    ⟨_, ⟨_, hz⟩, _, hzx, _, hx'z, rfl, rfl, rfl⟩ |
    ⟨⟨hy, _⟩, rfl, _, rfl, rfl, rfl⟩ |
    ⟨_, _, hy', _, rfl, rfl, rfl⟩ |
    ⟨_, ⟨hw, _⟩, _, hwy, _, hy'w, rfl, rfl, rfl⟩ |
    ⟨⟨_, hz⟩, rfl, _, rfl, rfl, rfl⟩ |
    ⟨_, _, hz', _, rfl, rfl, rfl⟩ |
    ⟨_, ⟨_, hx⟩, _, hxz, _, hz'x, rfl, rfl, rfl⟩ <;>
    dsimp only <;>
    omega

/-- The converse move relation of `pushSilverDollarDigraph` is well-founded. -/
theorem pushSilverDollarDigraph_wellFounded_flip :
    WellFounded (flip pushSilverDollarDigraph.Adj) :=
  Subrelation.wf (fun h ↦ pushSilverDollarDigraph_sum_lt_of_adj h)
    (InvImage.wf (fun p : BoardPos4 ↦ p.1 + p.2.1 + p.2.2.1 + p.2.2.2) Nat.lt_wfRel.wf)

/-- Any position with both coins off the board (`ZeroCoinPos`) is a sink of
`pushSilverDollarDigraph`. -/
theorem pushSilverDollarDigraph_isSink_of_zeroCoinPos {p : BoardPos4} (hp : ZeroCoinPos p) :
    pushSilverDollarDigraph.IsSink p := by
  rcases p with ⟨w, x, y, z⟩
  rw [Digraph.isSink_iff]
  rintro ⟨w', x', y', z'⟩ hadj
  simp only [zeroCoinPos_iff] at hp
  simp only [pushSilverDollarDigraph_adj_iff, onBoard_iff] at hadj
  tauto

/-- Any position with exactly one coin remaining on the board (`OneCoinPos`) is not a
$\mathcal{P}$-position in `pushSilverDollarDigraph`, because the remaining coin can be dropped off
the board to a `ZeroCoinPos` sink. -/
theorem pushSilverDollarDigraph_not_isPPosition_of_oneCoinPos
    (hwf : WellFounded (flip pushSilverDollarDigraph.Adj)) {p : BoardPos4} (hp : OneCoinPos p) :
    ¬ pushSilverDollarDigraph.IsPPosition hwf p := by
  rcases p with ⟨w, x, y, z⟩
  rw [Digraph.isPPosition_iff, not_forall]
  simp only [oneCoinPos_iff] at hp
  rcases hp with ⟨⟨hw, hx⟩, h2⟩ | ⟨h1, ⟨hy, hz⟩⟩
  · refine ⟨(0, x, y, z), ?_⟩
    rw [not_imp, not_not]
    refine ⟨?_, Digraph.isPPosition_of_isSink (pushSilverDollarDigraph_isSink_of_zeroCoinPos ?_)⟩
    · simp only [pushSilverDollarDigraph_adj_iff, onBoard_iff]
      exact Or.inl ⟨⟨hw, hx⟩, trivial, fun h ↦ h2 h.1, trivial, trivial, trivial⟩
    · simp only [zeroCoinPos_iff, Nat.lt_irrefl, false_and, not_false_eq_true, h2, and_self]
  · refine ⟨(w, x, 0, z), ?_⟩
    rw [not_imp, not_not]
    refine ⟨?_, Digraph.isPPosition_of_isSink (pushSilverDollarDigraph_isSink_of_zeroCoinPos ?_)⟩
    · simp only [pushSilverDollarDigraph_adj_iff, onBoard_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨⟨hy, hz⟩, trivial, fun h ↦ h1 h.1, trivial, trivial, trivial⟩))))))
    · simp only [zeroCoinPos_iff, h1, Nat.lt_irrefl, false_and, not_false_eq_true, and_self]

/-! ### 2. Silver Dollar Game Permitting Jumping On or Over Another Coin -/

/-- Move digraph of the two-dimensional Silver Dollar game permitting jumping on or over another
coin: each on-board coin can independently move left or upward as far as
desired, including dropping off the board to coordinate `0`, regardless of the other coin's
position. -/
def jumpingOnOrOverSilverDollarDigraph : Digraph BoardPos4 where
  Adj p q :=
    let (w, x, y, z) := p
    let (w', x', y', z') := q
    (OnBoard w x ∧ ((w' < w ∧ x' = x) ∨ (w' = w ∧ x' < x)) ∧ y' = y ∧ z' = z) ∨
    (OnBoard y z ∧ w' = w ∧ x' = x ∧ ((y' < y ∧ z' = z) ∨ (y' = y ∧ z' < z)))

/-- Definitional unfolding of `jumpingOnOrOverSilverDollarDigraph`. -/
lemma jumpingOnOrOverSilverDollarDigraph_def :
    jumpingOnOrOverSilverDollarDigraph =
      ⟨fun p q ↦
        let (w, x, y, z) := p
        let (w', x', y', z') := q
        (OnBoard w x ∧ ((w' < w ∧ x' = x) ∨ (w' = w ∧ x' < x)) ∧ y' = y ∧ z' = z) ∨
        (OnBoard y z ∧ w' = w ∧ x' = x ∧ ((y' < y ∧ z' = z) ∨ (y' = y ∧ z' < z)))⟩ := by
  unfold jumpingOnOrOverSilverDollarDigraph
  rfl

/-- Characterization of edges in `jumpingOnOrOverSilverDollarDigraph`. -/
@[simp, grind =]
theorem jumpingOnOrOverSilverDollarDigraph_adj_iff {w x y z w' x' y' z' : ℕ} :
    jumpingOnOrOverSilverDollarDigraph.Adj (w, x, y, z) (w', x', y', z') ↔
      (OnBoard w x ∧ ((w' < w ∧ x' = x) ∨ (w' = w ∧ x' < x)) ∧ y' = y ∧ z' = z) ∨
      (OnBoard y z ∧ w' = w ∧ x' = x ∧ ((y' < y ∧ z' = z) ∨ (y' = y ∧ z' < z))) := by
  rw [jumpingOnOrOverSilverDollarDigraph_def]

/-- The converse move relation of `jumpingOnOrOverSilverDollarDigraph` is well-founded. -/
theorem jumpingOnOrOverSilverDollarDigraph_wellFounded_flip :
    WellFounded (flip jumpingOnOrOverSilverDollarDigraph.Adj) := by
  refine Digraph.wellFounded_flip_of_measure
    (f := fun p : BoardPos4 ↦ p.1 + p.2.1 + p.2.2.1 + p.2.2.2) ?_
  rintro ⟨w, x, y, z⟩ ⟨w', x', y', z'⟩ hadj
  simp only [jumpingOnOrOverSilverDollarDigraph_adj_iff] at hadj
  rcases hadj with ⟨_, (⟨hw, rfl⟩ | ⟨rfl, hx⟩), rfl, rfl⟩ |
    ⟨_, rfl, rfl, (⟨hy, rfl⟩ | ⟨rfl, hz⟩)⟩ <;>
    dsimp only <;>
    omega

/-- Any position with both coins off the board is a sink of `jumpingOnOrOverSilverDollarDigraph`. -/
private lemma jumpingOnOrOverSilverDollarDigraph_isSink_of_zeroCoinPos {p : BoardPos4}
    (hp : ZeroCoinPos p) : jumpingOnOrOverSilverDollarDigraph.IsSink p := by
  rcases p with ⟨w, x, y, z⟩
  rw [Digraph.isSink_iff]
  rintro ⟨w', x', y', z'⟩ hadj
  simp only [zeroCoinPos_iff] at hp
  simp only [jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff] at hadj
  tauto

/-- Any position with only one coin on the board is not a $\mathcal{P}$-position in
`jumpingOnOrOverSilverDollarDigraph`. -/
private lemma jumpingOnOrOverSilverDollarDigraph_not_isPPosition_of_oneCoinPos
    (hwf : WellFounded (flip jumpingOnOrOverSilverDollarDigraph.Adj)) {p : BoardPos4}
    (hp : OneCoinPos p) :
    ¬ jumpingOnOrOverSilverDollarDigraph.IsPPosition hwf p := by
  rcases p with ⟨w, x, y, z⟩
  rw [Digraph.isPPosition_iff, not_forall]
  simp only [oneCoinPos_iff] at hp
  rcases hp with ⟨⟨hw, hx⟩, h2⟩ | ⟨h1, ⟨hy, hz⟩⟩
  · refine ⟨(0, x, y, z), ?_⟩
    rw [not_imp, not_not]
    refine ⟨?_, Digraph.isPPosition_of_isSink
      (jumpingOnOrOverSilverDollarDigraph_isSink_of_zeroCoinPos ?_)⟩
    · simp only [jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff]
      exact Or.inl ⟨⟨hw, hx⟩, Or.inl ⟨hw, trivial⟩, trivial, trivial⟩
    · simp only [zeroCoinPos_iff, Nat.lt_irrefl, false_and, not_false_eq_true, h2, and_self]
  · refine ⟨(w, x, 0, z), ?_⟩
    rw [not_imp, not_not]
    refine ⟨?_, Digraph.isPPosition_of_isSink
      (jumpingOnOrOverSilverDollarDigraph_isSink_of_zeroCoinPos ?_)⟩
    · simp only [jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff]
      exact Or.inr ⟨⟨hy, hz⟩, trivial, trivial, Or.inl ⟨hy, trivial⟩⟩
    · simp only [zeroCoinPos_iff, h1, Nat.lt_irrefl, false_and, not_false_eq_true, and_self]

/-- Characterization of $\mathcal{P}$-positions with both coins on the board in the Silver Dollar
game permitting jumping on or over another coin: a two-coin configuration
`(w, x, y, z)` (`OnBoard w x` and `OnBoard y z`) is a $\mathcal{P}$-position if and only if
`(w - 1) ⊕ (x - 1) ⊕ (y - 1) ⊕ (z - 1) = 0`. -/
theorem jumpingOnOrOverSilverDollar_isPPosition_iff
    (hwf : WellFounded (flip jumpingOnOrOverSilverDollarDigraph.Adj)) {w x y z : ℕ}
    (hwx : OnBoard w x) (hyz : OnBoard y z) :
    jumpingOnOrOverSilverDollarDigraph.IsPPosition hwf (w, x, y, z) ↔
      ((w - 1) ^^^ (x - 1) ^^^ (y - 1) ^^^ (z - 1) = 0) := by
  have hmain : ∀ p : BoardPos4, OnBoard p.1 p.2.1 → OnBoard p.2.2.1 p.2.2.2 →
      (jumpingOnOrOverSilverDollarDigraph.IsPPosition hwf p ↔
        ((p.1 - 1) ^^^ (p.2.1 - 1) ^^^ (p.2.2.1 - 1) ^^^ (p.2.2.2 - 1) = 0)) := by
    intro p
    induction p using hwf.induction with
    | h p ih =>
      rcases p with ⟨a, b, c, d⟩
      intro hab hcd
      dsimp only at hab hcd ⊢
      simp only [onBoard_iff] at hab hcd
      rcases hab with ⟨ha, hb⟩
      rcases hcd with ⟨hc, hd⟩
      constructor
      · intro hp
        by_contra hxor
        rw [Digraph.isPPosition_iff] at hp
        rcases exists_nim_step_xor_eq_zero hxor with
          ⟨a', ha', h0⟩ | ⟨b', hb', h0⟩ | ⟨c', hc', h0⟩ | ⟨d', hd', h0⟩
        · refine hp (a' + 1, b, c, d) ?_ ((ih (a' + 1, b, c, d) ?_ ?_ ?_).mpr ?_)
          · simp only [jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff]
            exact Or.inl ⟨⟨ha, hb⟩, Or.inl ⟨by omega, trivial⟩, trivial, trivial⟩
          · simp only [flip, jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff]
            exact Or.inl ⟨⟨ha, hb⟩, Or.inl ⟨by omega, trivial⟩, trivial, trivial⟩
          · simp only [onBoard_iff]; exact ⟨Nat.succ_pos a', hb⟩
          · simp only [onBoard_iff]; exact ⟨hc, hd⟩
          · simpa only [Nat.add_sub_cancel] using h0
        · refine hp (a, b' + 1, c, d) ?_ ((ih (a, b' + 1, c, d) ?_ ?_ ?_).mpr ?_)
          · simp only [jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff]
            exact Or.inl ⟨⟨ha, hb⟩, Or.inr ⟨trivial, by omega⟩, trivial, trivial⟩
          · simp only [flip, jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff]
            exact Or.inl ⟨⟨ha, hb⟩, Or.inr ⟨trivial, by omega⟩, trivial, trivial⟩
          · simp only [onBoard_iff]; exact ⟨ha, Nat.succ_pos b'⟩
          · simp only [onBoard_iff]; exact ⟨hc, hd⟩
          · simpa only [Nat.add_sub_cancel] using h0
        · refine hp (a, b, c' + 1, d) ?_ ((ih (a, b, c' + 1, d) ?_ ?_ ?_).mpr ?_)
          · simp only [jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff]
            exact Or.inr ⟨⟨hc, hd⟩, trivial, trivial, Or.inl ⟨by omega, trivial⟩⟩
          · simp only [flip, jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff]
            exact Or.inr ⟨⟨hc, hd⟩, trivial, trivial, Or.inl ⟨by omega, trivial⟩⟩
          · simp only [onBoard_iff]; exact ⟨ha, hb⟩
          · simp only [onBoard_iff]; exact ⟨Nat.succ_pos c', hd⟩
          · simpa only [Nat.add_sub_cancel] using h0
        · refine hp (a, b, c, d' + 1) ?_ ((ih (a, b, c, d' + 1) ?_ ?_ ?_).mpr ?_)
          · simp only [jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff]
            exact Or.inr ⟨⟨hc, hd⟩, trivial, trivial, Or.inr ⟨trivial, by omega⟩⟩
          · simp only [flip, jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff]
            exact Or.inr ⟨⟨hc, hd⟩, trivial, trivial, Or.inr ⟨trivial, by omega⟩⟩
          · simp only [onBoard_iff]; exact ⟨ha, hb⟩
          · simp only [onBoard_iff]; exact ⟨hc, Nat.succ_pos d'⟩
          · simpa only [Nat.add_sub_cancel] using h0
      · intro hxor
        rw [Digraph.isPPosition_iff]
        rintro ⟨a', b', c', d'⟩ hadj
        have hadj' := hadj
        simp only [jumpingOnOrOverSilverDollarDigraph_adj_iff, onBoard_iff] at hadj'
        rcases hadj' with
          ⟨_, (⟨ha', hb_eq⟩ | ⟨ha_eq, hb'⟩), hc_eq, hd_eq⟩ |
          ⟨_, ha_eq, hb_eq, (⟨hc', hd_eq⟩ | ⟨hc_eq, hd'⟩)⟩
        · by_cases ha0 : a' = 0
          · subst ha0
            refine jumpingOnOrOverSilverDollarDigraph_not_isPPosition_of_oneCoinPos hwf ?_
            simp only [oneCoinPos_iff, Nat.lt_irrefl, false_and, not_false_eq_true, hc_eq,
              hd_eq, hc, hd, and_self, or_true]
          · intro hp'
            have h0' := (ih (a', b', c', d') hadj
              (by simp only [onBoard_iff]; omega)
              (by simp only [onBoard_iff]; omega)).mp hp'
            rw [hb_eq, hc_eq, hd_eq] at h0'
            exact xor_four_ne_zero_of_lt_first hxor (by omega : a' - 1 < a - 1) h0'
        · by_cases hb0 : b' = 0
          · subst hb0
            refine jumpingOnOrOverSilverDollarDigraph_not_isPPosition_of_oneCoinPos hwf ?_
            simp only [oneCoinPos_iff, Nat.lt_irrefl, and_false, not_false_eq_true, hc_eq,
              hd_eq, hc, hd, and_self, or_true]
          · intro hp'
            have h0' := (ih (a', b', c', d') hadj
              (by simp only [onBoard_iff]; omega)
              (by simp only [onBoard_iff]; omega)).mp hp'
            rw [ha_eq, hc_eq, hd_eq] at h0'
            exact xor_four_ne_zero_of_lt_first (xor_four_eq_zero_transpose.mp hxor)
              (by omega : b' - 1 < b - 1) (xor_four_eq_zero_transpose.mp h0')
        · by_cases hc0 : c' = 0
          · subst hc0
            refine jumpingOnOrOverSilverDollarDigraph_not_isPPosition_of_oneCoinPos hwf ?_
            simp only [oneCoinPos_iff, ha_eq, hb_eq, ha, hb, and_self, Nat.lt_irrefl, false_and,
              not_false_eq_true, true_or]
          · intro hp'
            have h0' := (ih (a', b', c', d') hadj
              (by simp only [onBoard_iff]; omega)
              (by simp only [onBoard_iff]; omega)).mp hp'
            rw [ha_eq, hb_eq, hd_eq] at h0'
            exact xor_four_ne_zero_of_lt_first (xor_four_eq_zero_swap.mp hxor)
              (by omega : c' - 1 < c - 1) (xor_four_eq_zero_swap.mp h0')
        · by_cases hd0 : d' = 0
          · subst hd0
            refine jumpingOnOrOverSilverDollarDigraph_not_isPPosition_of_oneCoinPos hwf ?_
            simp only [oneCoinPos_iff, ha_eq, hb_eq, ha, hb, and_self, Nat.lt_irrefl, and_false,
              not_false_eq_true, true_or]
          · intro hp'
            have h0' := (ih (a', b', c', d') hadj
              (by simp only [onBoard_iff]; omega)
              (by simp only [onBoard_iff]; omega)).mp hp'
            rw [ha_eq, hb_eq, hc_eq] at h0'
            exact xor_four_ne_zero_of_lt_first
              (xor_four_eq_zero_transpose.mp (xor_four_eq_zero_swap.mp hxor))
              (by omega : d' - 1 < d - 1)
              (xor_four_eq_zero_transpose.mp (xor_four_eq_zero_swap.mp h0'))
  exact hmain (w, x, y, z) hwx hyz

/-! ### 3. Counterexamples to Theorem 2 (`1D2Dcoindrop.tex:192-195`) and Non-Vacuity Checks -/

/-- Counterexample (nonzero xor, yet a $\mathcal{P}$-position) to Theorem 2
(`1D2Dcoindrop.tex:192-195`): the valid two-coin configuration `(1, 1, 1, 2)` satisfies
`(1 - 1) ⊕ (1 - 1) ⊕ (1 - 1) ⊕ (2 - 1) = 1 ≠ 0`, yet every legal move in
`pushSilverDollarDigraph` leaves at most one coin on the board (a `OneCoinPos`), so
`(1, 1, 1, 2)` is a $\mathcal{P}$-position. -/
theorem pushSilverDollar_isPPosition_one_one_one_two
    (hwf : WellFounded (flip pushSilverDollarDigraph.Adj)) :
    ValidTwoCoinPos (1, 1, 1, 2) ∧
      pushSilverDollarDigraph.IsPPosition hwf (1, 1, 1, 2) ∧
      (1 - 1) ^^^ (1 - 1) ^^^ (1 - 1) ^^^ (2 - 1) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [validTwoCoinPos_iff, ne_eq, Prod.mk.injEq]
    omega
  · rw [Digraph.isPPosition_iff]
    rintro ⟨w', x', y', z'⟩ hadj
    simp only [pushSilverDollarDigraph_adj_iff, onBoard_iff] at hadj
    refine pushSilverDollarDigraph_not_isPPosition_of_oneCoinPos hwf ?_
    simp only [oneCoinPos_iff, not_and_or]
    rcases hadj with
      ⟨_, hw', _, hx', hy', hz'⟩ |
      ⟨_, hw'1, hw'2, _, _, _, _⟩ |
      ⟨_, _, _, h21, _, _, _, _, _⟩ |
      ⟨_, hx', _, hw', hy', hz'⟩ |
      ⟨_, hx'1, hx'2, _, _, _, _⟩ |
      ⟨_, _, _, h21, _, _, _, _, _⟩ |
      ⟨_, hy', _, hw', hx', hz'⟩ |
      ⟨_, hy'1, hy'2, _, _, _, _⟩ |
      ⟨_, _, _, h11, _, _, _, _, _⟩ |
      ⟨_, hz', _, hw', hx', hy'⟩ |
      ⟨_, hz'1, hz'2, hblk, _, _, _⟩ |
      ⟨_, _, _, _, _, _, hw', hx', hy'⟩
    · right; omega
    · omega
    · omega
    · right; omega
    · omega
    · omega
    · left; omega
    · omega
    · omega
    · left; omega
    · exfalso; exact hblk ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, trivial, by omega, Nat.one_lt_two⟩
    · right; omega
  · simp

/-- Counterexample (zero xor, yet an $\mathcal{N}$-position) to Theorem 2
(`1D2Dcoindrop.tex:192-195`): the valid two-coin configuration `(1, 1, 2, 2)` satisfies
`(1 - 1) ⊕ (1 - 1) ⊕ (2 - 1) ⊕ (2 - 1) = 0`, yet `(1, 1, 2, 2)` moves legally to the
$\mathcal{P}$-position `(1, 1, 1, 2)`, so `(1, 1, 2, 2)` is not a $\mathcal{P}$-position. -/
theorem pushSilverDollar_not_isPPosition_one_one_two_two
    (hwf : WellFounded (flip pushSilverDollarDigraph.Adj)) :
    ValidTwoCoinPos (1, 1, 2, 2) ∧
      ¬ pushSilverDollarDigraph.IsPPosition hwf (1, 1, 2, 2) ∧
      (1 - 1) ^^^ (1 - 1) ^^^ (2 - 1) ^^^ (2 - 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [validTwoCoinPos_iff, ne_eq, Prod.mk.injEq]
    omega
  · rw [Digraph.isPPosition_iff, not_forall]
    refine ⟨(1, 1, 1, 2), ?_⟩
    rw [not_imp, not_not]
    refine ⟨?_, (pushSilverDollar_isPPosition_one_one_one_two hwf).2.1⟩
    simp only [pushSilverDollarDigraph_adj_iff, onBoard_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨Nat.zero_lt_two, Nat.zero_lt_two⟩, le_rfl, Nat.one_lt_two, by omega,
        trivial, trivial, trivial⟩)))))))
  · simp

/-- Refutation of the literal statement of Theorem 2 (`1D2Dcoindrop.tex:192-195`) for
`pushSilverDollarDigraph`. -/
theorem pushSilverDollar_theorem2_counterexample
    (hwf : WellFounded (flip pushSilverDollarDigraph.Adj)) :
    ¬ (∀ p : BoardPos4, ValidTwoCoinPos p →
      (pushSilverDollarDigraph.IsPPosition hwf p ↔
        ((p.1 - 1) ^^^ (p.2.1 - 1) ^^^ (p.2.2.1 - 1) ^^^ (p.2.2.2 - 1) = 0))) := by
  intro hall
  obtain ⟨hval, hp, hxor⟩ := pushSilverDollar_isPPosition_one_one_one_two hwf
  exact hxor ((hall (1, 1, 1, 2) hval).mp hp)

/-- Non-vacuity witness of concrete $\mathcal{P}$-positions: `(1, 1, 1, 2)` is a
$\mathcal{P}$-position in `pushSilverDollarDigraph`, while `(1, 1, 2, 2)` and `(2, 3, 5, 8)` are
$\mathcal{P}$-positions in `jumpingOnOrOverSilverDollarDigraph`. -/
theorem pushSilverDollar_nonvacuity_ppos :
    pushSilverDollarDigraph.IsPPosition pushSilverDollarDigraph_wellFounded_flip (1, 1, 1, 2) ∧
      jumpingOnOrOverSilverDollarDigraph.IsPPosition
        jumpingOnOrOverSilverDollarDigraph_wellFounded_flip (1, 1, 2, 2) ∧
      jumpingOnOrOverSilverDollarDigraph.IsPPosition
        jumpingOnOrOverSilverDollarDigraph_wellFounded_flip (2, 3, 5, 8) := by
  refine ⟨(pushSilverDollar_isPPosition_one_one_one_two
    pushSilverDollarDigraph_wellFounded_flip).2.1, ?_, ?_⟩
  · rw [jumpingOnOrOverSilverDollar_isPPosition_iff
      jumpingOnOrOverSilverDollarDigraph_wellFounded_flip
      (by simp only [onBoard_iff]; omega) (by simp only [onBoard_iff]; omega)]
    simp
  · rw [jumpingOnOrOverSilverDollar_isPPosition_iff
      jumpingOnOrOverSilverDollarDigraph_wellFounded_flip
      (by simp only [onBoard_iff]; omega) (by simp only [onBoard_iff]; omega)]
    decide

/-- Non-vacuity witness of a vertical push move in `pushSilverDollarDigraph`: from `(3, 2, 3, 3)`,
coin 2 at `(3, 3)` moves upward to `(3, 1)` and pushes coin 1 at `(3, 2)` off the board to
`(3, 0)`, reaching `(3, 0, 3, 1)`. -/
theorem pushSilverDollar_nonvacuity_push_move :
    pushSilverDollarDigraph.Adj (3, 2, 3, 3) (3, 0, 3, 1) := by
  simp only [pushSilverDollarDigraph_adj_iff, onBoard_iff]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, by omega, le_rfl, by omega,
      trivial, trivial, trivial⟩))))))))))

end Papers.arxiv_2506_06307
