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
# Corner the Two Rooks

This module formalizes Subsection 1.3 (*Corner the Two Rooks*) of Ryohei Miyadera, Enchong Li,
and Akito Tsujii, *Two Dimensional Silver Dollar Game* (`arXiv:2506.06307v1`).

Two rooks occupy distinct squares `(x, y)` and `(z, w)` on the 0-indexed quadrant `ℕ × ℕ`,
represented by `BoardPos4` (`ℕ × ℕ × ℕ × ℕ`) with `ValidTwoRookPos (x, y, z, w) ↔ (x, y) ≠ (z, w)`.
On each turn, a player chooses one rook and moves it strictly left (`x' < x` or `z' < z`) or
strictly up (`y' < y` or `w' < w`); jumping over the other rook is allowed, whereas landing on the
same square as the other rook is forbidden.

## Main declarations

- `Papers.arxiv_2506_06307.cornerTwoRooksDigraph`,
  `Papers.arxiv_2506_06307.cornerTwoRooksDigraph_wellFounded_flip`
- `Papers.arxiv_2506_06307.terminalRooks`,
  `Papers.arxiv_2506_06307.cornerTwoRooksDigraph_isSink_iff`
- `Papers.arxiv_2506_06307.rookP0Set`,
  `Papers.arxiv_2506_06307.rookP1Set`,
  `Papers.arxiv_2506_06307.rookN0Set`,
  `Papers.arxiv_2506_06307.rookPSet`,
  `Papers.arxiv_2506_06307.rookNSet`
- `Papers.arxiv_2506_06307.mem_rookP1Set_xor_eq_one`,
  `Papers.arxiv_2506_06307.mem_rookN0Set_xor_eq_zero`,
  `Papers.arxiv_2506_06307.rookP1Set_disjoint_rookN0Set`
- `Papers.arxiv_2506_06307.cornerTwoRooks_isPPosition_iff`,
  `Papers.arxiv_2506_06307.cornerTwoRooks_isNPosition_iff`,
  `Papers.arxiv_2506_06307.cornerTwoRooks_nonvacuity_witness`

## Source correspondence

- `1D2Dcoindrop.tex` (`arXiv:2506.06307v1`), Subsection 1.3:
  - `\label{tworookjump}` (i)–(ii): `cornerTwoRooksDigraph`, `cornerTwoRooksDigraph_adj_iff`,
    `cornerTwoRooksDigraph_wellFounded_flip`.
  - `\label{tworookjump}` (iii) and Figures `\ref{p1examplep}`–`\ref{p1examplep2}` (`term1.eps`,
    `term2.eps`): `terminalRooks` (`\mathcal{E}`) and `cornerTwoRooksDigraph_isSink_iff`.
  - `\label{ppositionset}` and Figures `\ref{p1examplep3}`–`\ref{n0examplep2}`
    (`chessboard3.eps`, `chessboard3b.eps`, `chessboard4c.eps`, `chessboard5c.eps`):
    `rookP0Set`, `rookP1Set` (`\mathcal{P}_1`), `rookN0Set` (`\mathcal{N}_0`), `rookPSet`
    (`\mathcal{P}`), and `rookNSet` (`\mathcal{N}`).
  - `\label{ppositionofrook}`: `cornerTwoRooks_isPPosition_iff` and
    `cornerTwoRooks_isNPosition_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06307

/-! ### 1. Game Digraph and Terminal Positions -/

/-- The game digraph of *Corner the Two Rooks* on `BoardPos4` (`\label{tworookjump}` (i)–(ii)):
from a valid two-rook state `(x, y, z, w)` with `(x, y) ≠ (z, w)`, a legal move shifts either
rook strictly left or strictly up, allowing jumps over the other rook while forbidding landing on
the other rook's square. -/
def cornerTwoRooksDigraph : Digraph BoardPos4 where
  Adj p q :=
    (p.1, p.2.1) ≠ (p.2.2.1, p.2.2.2) ∧
      ((q.1 < p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
          (q.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)) ∨
       (q.1 = p.1 ∧ q.2.1 < p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
          (p.1, q.2.1) ≠ (p.2.2.1, p.2.2.2)) ∨
       (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 < p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
          (p.1, p.2.1) ≠ (q.2.2.1, p.2.2.2)) ∨
       (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2 < p.2.2.2 ∧
          (p.1, p.2.1) ≠ (p.2.2.1, q.2.2.2)))

/-- Definitional unfolding of `cornerTwoRooksDigraph.Adj`. -/
lemma cornerTwoRooksDigraph_def (p q : BoardPos4) :
    cornerTwoRooksDigraph.Adj p q =
      ((p.1, p.2.1) ≠ (p.2.2.1, p.2.2.2) ∧
        ((q.1 < p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
            (q.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)) ∨
         (q.1 = p.1 ∧ q.2.1 < p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
            (p.1, q.2.1) ≠ (p.2.2.1, p.2.2.2)) ∨
         (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 < p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
            (p.1, p.2.1) ≠ (q.2.2.1, p.2.2.2)) ∨
         (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2 < p.2.2.2 ∧
            (p.1, p.2.1) ≠ (p.2.2.1, q.2.2.2)))) := by
  unfold cornerTwoRooksDigraph
  rfl

/-- Characterization of legal moves in `cornerTwoRooksDigraph` on explicit 4-tuples. -/
@[simp, grind =]
theorem cornerTwoRooksDigraph_adj_iff {x y z w x' y' z' w' : ℕ} :
    cornerTwoRooksDigraph.Adj (x, y, z, w) (x', y', z', w') ↔
      (x, y) ≠ (z, w) ∧
        ((x' < x ∧ y' = y ∧ z' = z ∧ w' = w ∧ (x', y) ≠ (z, w)) ∨
         (x' = x ∧ y' < y ∧ z' = z ∧ w' = w ∧ (x, y') ≠ (z, w)) ∨
         (x' = x ∧ y' = y ∧ z' < z ∧ w' = w ∧ (x, y) ≠ (z', w)) ∨
         (x' = x ∧ y' = y ∧ z' = z ∧ w' < w ∧ (x, y) ≠ (z, w'))) := by
  rw [cornerTwoRooksDigraph_def]

/-- Every legal move in `cornerTwoRooksDigraph` lands in a valid two-rook position. -/
theorem validTwoRookPos_of_cornerTwoRooksDigraph_adj {p q : BoardPos4}
    (h : cornerTwoRooksDigraph.Adj p q) : ValidTwoRookPos q := by
  rcases p with ⟨x, y, z, w⟩
  rcases q with ⟨x', y', z', w'⟩
  rw [cornerTwoRooksDigraph_adj_iff] at h
  rw [validTwoRookPos_iff]
  rcases h with ⟨-, ⟨_, rfl, rfl, rfl, hne⟩ | ⟨rfl, _, rfl, rfl, hne⟩ |
    ⟨rfl, rfl, _, rfl, hne⟩ | ⟨rfl, rfl, rfl, _, hne⟩⟩ <;> exact hne

/-- The reverse move relation `flip cornerTwoRooksDigraph.Adj` is well-founded because every move
strictly decreases the coordinate sum `x + y + z + w`. -/
theorem cornerTwoRooksDigraph_wellFounded_flip :
    WellFounded (flip cornerTwoRooksDigraph.Adj) := by
  refine Digraph.wellFounded_flip_of_measure
    (f := fun p : BoardPos4 ↦ p.1 + p.2.1 + p.2.2.1 + p.2.2.2) ?_
  rintro ⟨x, y, z, w⟩ ⟨x', y', z', w'⟩ h
  rw [cornerTwoRooksDigraph_adj_iff] at h
  dsimp only
  rcases h with ⟨-, h1 | h2 | h3 | h4⟩ <;> omega

/-- The set `\mathcal{E}` of terminal valid two-rook configurations in *Corner the Two Rooks*
(`\label{tworookjump}` (iii), Figures `\ref{p1examplep}`–`\ref{p1examplep2}`). -/
def terminalRooks : Set BoardPos4 :=
  {(0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0)}

/-- Definitional unfolding of `terminalRooks`. -/
lemma terminalRooks_def :
    terminalRooks = {(0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0)} := by
  unfold terminalRooks
  rfl

/-- Membership characterization for `terminalRooks`. -/
@[simp, grind =]
theorem mem_terminalRooks_iff {p : BoardPos4} :
    p ∈ terminalRooks ↔
      p = (0, 0, 1, 0) ∨ p = (0, 0, 0, 1) ∨ p = (1, 0, 0, 0) ∨ p = (0, 1, 0, 0) := by
  rw [terminalRooks_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- A valid two-rook configuration is a terminal sink of `cornerTwoRooksDigraph` if and only if
it belongs to `terminalRooks` (`\label{tworookjump}` (iii)). -/
theorem cornerTwoRooksDigraph_isSink_iff {p : BoardPos4} (hp : ValidTwoRookPos p) :
    cornerTwoRooksDigraph.IsSink p ↔ p ∈ terminalRooks := by
  rcases p with ⟨x, y, z, w⟩
  rw [validTwoRookPos_iff] at hp
  rw [mem_terminalRooks_iff]
  constructor
  · intro hsink
    have hx0 : x ≠ 0 → z = 0 ∧ w = y := by
      intro hx
      by_contra hne
      apply hsink (0, y, z, w)
      rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inl ⟨Nat.pos_of_ne_zero hx, rfl, rfl, rfl, ?_⟩⟩
      intro heq
      exact hne ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
    have hx1 : x ≤ 1 := by
      by_contra hgt
      have hzw := hx0 (by omega)
      apply hsink (1, y, z, w)
      rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inl ⟨by omega, rfl, rfl, rfl, ?_⟩⟩
      intro heq
      have := (Prod.mk.inj heq).1
      omega
    have hy0 : y ≠ 0 → z = x ∧ w = 0 := by
      intro hy
      by_contra hne
      apply hsink (x, 0, z, w)
      rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inr (.inl ⟨rfl, Nat.pos_of_ne_zero hy, rfl, rfl, ?_⟩)⟩
      intro heq
      exact hne ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
    have hy1 : y ≤ 1 := by
      by_contra hgt
      have hzw := hy0 (by omega)
      apply hsink (x, 1, z, w)
      rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inr (.inl ⟨rfl, by omega, rfl, rfl, ?_⟩)⟩
      intro heq
      have := (Prod.mk.inj heq).2
      omega
    have hz0 : z ≠ 0 → x = 0 ∧ y = w := by
      intro hz
      by_contra hne
      apply hsink (x, y, 0, w)
      rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inr (.inr (.inl ⟨rfl, rfl, Nat.pos_of_ne_zero hz, rfl, ?_⟩))⟩
      intro heq
      exact hne ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    have hz1 : z ≤ 1 := by
      by_contra hgt
      have hxy := hz0 (by omega)
      apply hsink (x, y, 1, w)
      rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inr (.inr (.inl ⟨rfl, rfl, by omega, rfl, ?_⟩))⟩
      intro heq
      have := (Prod.mk.inj heq).1
      omega
    have hw0 : w ≠ 0 → x = z ∧ y = 0 := by
      intro hw
      by_contra hne
      apply hsink (x, y, z, 0)
      rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inr (.inr (.inr ⟨rfl, rfl, rfl, Nat.pos_of_ne_zero hw, ?_⟩))⟩
      intro heq
      exact hne ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    have hw1 : w ≤ 1 := by
      by_contra hgt
      have hxy := hw0 (by omega)
      apply hsink (x, y, z, 1)
      rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inr (.inr (.inr ⟨rfl, rfl, rfl, by omega, ?_⟩))⟩
      intro heq
      have := (Prod.mk.inj heq).2
      omega
    rw [ne_eq, Prod.mk.injEq] at hp
    simp only [Prod.mk.injEq]
    omega
  · rintro (h | h | h | h) ⟨x', y', z', w'⟩ hadj <;>
      cases h <;> rw [cornerTwoRooksDigraph_adj_iff] at hadj <;>
      simp only [ne_eq, Prod.mk.injEq, and_true, true_and] at hadj <;>
      rcases hadj with ⟨-, h1 | h2 | h3 | h4⟩ <;> omega

/-! ### 2. Characteristic Sets $\mathcal{P}_1, \mathcal{N}_0, \mathcal{P}, \mathcal{N}$ -/

/-- The zero-xor set `{(x, y, z, w) : x ^^^ y ^^^ z ^^^ w = 0}` on `BoardPos4`. -/
def rookP0Set : Set BoardPos4 :=
  {p | p.1 ^^^ p.2.1 ^^^ p.2.2.1 ^^^ p.2.2.2 = 0}

/-- Definitional unfolding of `rookP0Set`. -/
lemma rookP0Set_def :
    rookP0Set = {p : BoardPos4 | p.1 ^^^ p.2.1 ^^^ p.2.2.1 ^^^ p.2.2.2 = 0} := by
  unfold rookP0Set
  rfl

/-- Membership characterization for `rookP0Set`. -/
@[simp, grind =]
theorem mem_rookP0Set_iff {x y z w : ℕ} :
    (x, y, z, w) ∈ rookP0Set ↔ x ^^^ y ^^^ z ^^^ w = 0 := by
  rw [rookP0Set_def]
  rfl

/-- The exceptional P-position set `\mathcal{P}_1` in *Corner the Two Rooks*
(`\label{ppositionset}`, Figures `\ref{p1examplep3}`–`\ref{p1examplep4}`), consisting of two rooks
occupying horizontally or vertically adjacent squares `{2n, 2n + 1}` in the same row or column. -/
def rookP1Set : Set BoardPos4 :=
  {p | (∃ n m : ℕ, p = (2 * n, m, 2 * n + 1, m)) ∨
       (∃ n m : ℕ, p = (2 * n + 1, m, 2 * n, m)) ∨
       (∃ n m : ℕ, p = (n, 2 * m + 1, n, 2 * m)) ∨
       (∃ n m : ℕ, p = (n, 2 * m, n, 2 * m + 1))}

/-- Definitional unfolding of `rookP1Set`. -/
lemma rookP1Set_def :
    rookP1Set =
      {p : BoardPos4 |
        (∃ n m : ℕ, p = (2 * n, m, 2 * n + 1, m)) ∨
        (∃ n m : ℕ, p = (2 * n + 1, m, 2 * n, m)) ∨
        (∃ n m : ℕ, p = (n, 2 * m + 1, n, 2 * m)) ∨
        (∃ n m : ℕ, p = (n, 2 * m, n, 2 * m + 1))} := by
  unfold rookP1Set
  rfl

/-- Membership characterization for `rookP1Set` on explicit 4-tuples. -/
@[simp, grind =]
theorem mem_rookP1Set_iff {x y z w : ℕ} :
    (x, y, z, w) ∈ rookP1Set ↔
      (∃ n : ℕ, x = 2 * n ∧ z = 2 * n + 1 ∧ y = w) ∨
      (∃ n : ℕ, x = 2 * n + 1 ∧ z = 2 * n ∧ y = w) ∨
      (∃ m : ℕ, x = z ∧ y = 2 * m + 1 ∧ w = 2 * m) ∨
      (∃ m : ℕ, x = z ∧ y = 2 * m ∧ w = 2 * m + 1) := by
  rw [rookP1Set_def]
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨n, m, hx, hy, hz, hw⟩ | ⟨n, m, hx, hy, hz, hw⟩ |
      ⟨n, m, hx, hy, hz, hw⟩ | ⟨n, m, hx, hy, hz, hw⟩)
    · exact .inl ⟨n, hx, hz, hy.trans hw.symm⟩
    · exact .inr (.inl ⟨n, hx, hz, hy.trans hw.symm⟩)
    · exact .inr (.inr (.inl ⟨m, hx.trans hz.symm, hy, hw⟩))
    · exact .inr (.inr (.inr ⟨m, hx.trans hz.symm, hy, hw⟩))
  · rintro (⟨n, hx, hz, hyw⟩ | ⟨n, hx, hz, hyw⟩ | ⟨m, hxz, hy, hw⟩ | ⟨m, hxz, hy, hw⟩)
    · exact .inl ⟨n, y, hx, rfl, hz, hyw.symm⟩
    · exact .inr (.inl ⟨n, y, hx, rfl, hz, hyw.symm⟩)
    · exact .inr (.inr (.inl ⟨x, m, rfl, hy, hxz.symm, hw⟩))
    · exact .inr (.inr (.inr ⟨x, m, rfl, hy, hxz.symm, hw⟩))

/-- The exceptional N-position set `\mathcal{N}_0` in *Corner the Two Rooks*
(`\label{ppositionset}`, Figures `\ref{n0examplep1}`–`\ref{n0examplep2}`), consisting of two rooks
occupying diagonally opposite corners of a `2 × 2` parity block `{2n, 2n + 1} × {2m, 2m + 1}`. -/
def rookN0Set : Set BoardPos4 :=
  {p | (∃ n m : ℕ, p = (2 * n, 2 * m, 2 * n + 1, 2 * m + 1)) ∨
       (∃ n m : ℕ, p = (2 * n + 1, 2 * m + 1, 2 * n, 2 * m)) ∨
       (∃ n m : ℕ, p = (2 * n + 1, 2 * m, 2 * n, 2 * m + 1)) ∨
       (∃ n m : ℕ, p = (2 * n, 2 * m + 1, 2 * n + 1, 2 * m))}

/-- Definitional unfolding of `rookN0Set`. -/
lemma rookN0Set_def :
    rookN0Set =
      {p : BoardPos4 |
        (∃ n m : ℕ, p = (2 * n, 2 * m, 2 * n + 1, 2 * m + 1)) ∨
        (∃ n m : ℕ, p = (2 * n + 1, 2 * m + 1, 2 * n, 2 * m)) ∨
        (∃ n m : ℕ, p = (2 * n + 1, 2 * m, 2 * n, 2 * m + 1)) ∨
        (∃ n m : ℕ, p = (2 * n, 2 * m + 1, 2 * n + 1, 2 * m))} := by
  unfold rookN0Set
  rfl

/-- Membership characterization for `rookN0Set` on explicit 4-tuples. -/
@[simp, grind =]
theorem mem_rookN0Set_iff {x y z w : ℕ} :
    (x, y, z, w) ∈ rookN0Set ↔
      (∃ n m : ℕ, x = 2 * n ∧ y = 2 * m ∧ z = 2 * n + 1 ∧ w = 2 * m + 1) ∨
      (∃ n m : ℕ, x = 2 * n + 1 ∧ y = 2 * m + 1 ∧ z = 2 * n ∧ w = 2 * m) ∨
      (∃ n m : ℕ, x = 2 * n + 1 ∧ y = 2 * m ∧ z = 2 * n ∧ w = 2 * m + 1) ∨
      (∃ n m : ℕ, x = 2 * n ∧ y = 2 * m + 1 ∧ z = 2 * n + 1 ∧ w = 2 * m) := by
  rw [rookN0Set_def]
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]

/-- The candidate P-position set `\mathcal{P} = (\mathcal{P}_0 \cup \mathcal{P}_1) \setminus
\mathcal{N}_0`. -/
def rookPSet : Set BoardPos4 :=
  (rookP0Set ∪ rookP1Set) \ rookN0Set

/-- Definitional unfolding of `rookPSet`. -/
lemma rookPSet_def : rookPSet = (rookP0Set ∪ rookP1Set) \ rookN0Set := by
  unfold rookPSet
  rfl

/-- Membership characterization for `rookPSet`. -/
@[simp, grind =]
theorem mem_rookPSet_iff {p : BoardPos4} :
    p ∈ rookPSet ↔ (p ∈ rookP0Set ∨ p ∈ rookP1Set) ∧ p ∉ rookN0Set := by
  rw [rookPSet_def]
  rfl

/-- The candidate N-position set `\mathcal{N} = (\{x \oplus y \oplus z \oplus w \neq 0\} \cup
\mathcal{N}_0) \setminus \mathcal{P}_1`. -/
def rookNSet : Set BoardPos4 :=
  ({p | p.1 ^^^ p.2.1 ^^^ p.2.2.1 ^^^ p.2.2.2 ≠ 0} ∪ rookN0Set) \ rookP1Set

/-- Definitional unfolding of `rookNSet`. -/
lemma rookNSet_def :
    rookNSet = ({p : BoardPos4 | p.1 ^^^ p.2.1 ^^^ p.2.2.1 ^^^ p.2.2.2 ≠ 0} ∪ rookN0Set) \
      rookP1Set := by
  unfold rookNSet
  rfl

/-- Membership characterization for `rookNSet`. -/
@[simp, grind =]
theorem mem_rookNSet_iff {p : BoardPos4} :
    p ∈ rookNSet ↔
      (p.1 ^^^ p.2.1 ^^^ p.2.2.1 ^^^ p.2.2.2 ≠ 0 ∨ p ∈ rookN0Set) ∧ p ∉ rookP1Set := by
  rw [rookNSet_def]
  rfl

/-- Helper: rearranging a four-fold bitwise xor by pairing `(x, z)` and `(y, w)`. -/
private lemma xor_four_pair_xz_yw (x y z w : ℕ) :
    x ^^^ y ^^^ z ^^^ w = (x ^^^ z) ^^^ (y ^^^ w) := by
  calc
    x ^^^ y ^^^ z ^^^ w = (x ^^^ y) ^^^ (z ^^^ w) := Nat.xor_assoc (x ^^^ y) z w
    _ = x ^^^ (y ^^^ (z ^^^ w)) := Nat.xor_assoc x y (z ^^^ w)
    _ = x ^^^ (z ^^^ (y ^^^ w)) := by rw [Nat.xor_left_comm y z w]
    _ = (x ^^^ z) ^^^ (y ^^^ w) := (Nat.xor_assoc x z (y ^^^ w)).symm

/-- Helper: four-fold bitwise xor is injective in its first argument. -/
private lemma xor_four_first_inj {x x' y z w : ℕ}
    (h : x ^^^ y ^^^ z ^^^ w = x' ^^^ y ^^^ z ^^^ w) : x = x' := by
  have h1 : x ^^^ y ^^^ z = x' ^^^ y ^^^ z := by
    simpa only [Nat.xor_xor_cancel_right] using congrArg (· ^^^ w) h
  have h2 : x ^^^ y = x' ^^^ y := by
    simpa only [Nat.xor_xor_cancel_right] using congrArg (· ^^^ z) h1
  simpa only [Nat.xor_xor_cancel_right] using congrArg (· ^^^ y) h2

/-- Every element of `rookP1Set` has four-fold bitwise xor equal to `1`. -/
theorem mem_rookP1Set_xor_eq_one {p : BoardPos4} (hp : p ∈ rookP1Set) :
    p.1 ^^^ p.2.1 ^^^ p.2.2.1 ^^^ p.2.2.2 = 1 := by
  rcases p with ⟨x, y, z, w⟩
  rw [mem_rookP1Set_iff] at hp
  dsimp only
  rw [xor_four_pair_xz_yw]
  rcases hp with ⟨n, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨m, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ <;> simp

/-- Every element of `rookN0Set` has four-fold bitwise xor equal to `0`. -/
theorem mem_rookN0Set_xor_eq_zero {p : BoardPos4} (hp : p ∈ rookN0Set) :
    p.1 ^^^ p.2.1 ^^^ p.2.2.1 ^^^ p.2.2.2 = 0 := by
  rcases p with ⟨x, y, z, w⟩
  rw [mem_rookN0Set_iff] at hp
  dsimp only
  rw [xor_four_pair_xz_yw]
  rcases hp with ⟨n, m, rfl, rfl, rfl, rfl⟩ | ⟨n, m, rfl, rfl, rfl, rfl⟩ |
    ⟨n, m, rfl, rfl, rfl, rfl⟩ | ⟨n, m, rfl, rfl, rfl, rfl⟩ <;> simp

/-- `rookP1Set` and `rookN0Set` are disjoint. -/
theorem rookP1Set_disjoint_rookN0Set : Disjoint rookP1Set rookN0Set := by
  rw [Set.disjoint_left]
  intro p hp1 hn0
  have h1 := mem_rookP1Set_xor_eq_one hp1
  have h0 := mem_rookN0Set_xor_eq_zero hn0
  omega

/-- Every element of `rookP1Set` is a valid two-rook configuration. -/
theorem validTwoRookPos_of_mem_rookP1Set {p : BoardPos4} (hp : p ∈ rookP1Set) :
    ValidTwoRookPos p := by
  rcases p with ⟨x, y, z, w⟩
  rw [mem_rookP1Set_iff] at hp
  rw [validTwoRookPos_iff, ne_eq, Prod.mk.injEq]
  rcases hp with ⟨n, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨m, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ <;> omega

/-- Every element of `rookN0Set` is a valid two-rook configuration. -/
theorem validTwoRookPos_of_mem_rookN0Set {p : BoardPos4} (hp : p ∈ rookN0Set) :
    ValidTwoRookPos p := by
  rcases p with ⟨x, y, z, w⟩
  rw [mem_rookN0Set_iff] at hp
  rw [validTwoRookPos_iff, ne_eq, Prod.mk.injEq]
  rcases hp with ⟨n, m, rfl, rfl, rfl, rfl⟩ | ⟨n, m, rfl, rfl, rfl, rfl⟩ |
    ⟨n, m, rfl, rfl, rfl, rfl⟩ | ⟨n, m, rfl, rfl, rfl, rfl⟩ <;> omega

/-- `rookNSet` is the exact set complement of `rookPSet` on `BoardPos4`. -/
theorem mem_rookNSet_iff_not_mem_rookPSet {p : BoardPos4} :
    p ∈ rookNSet ↔ p ∉ rookPSet := by
  rw [mem_rookNSet_iff, mem_rookPSet_iff, mem_rookP0Set_iff]
  constructor
  · rintro ⟨hxor | hn0, hp1⟩ ⟨h0 | hp1', hn0'⟩
    · exact hxor h0
    · exact hp1 hp1'
    · exact hn0' hn0
    · exact hp1 hp1'
  · intro hnotP
    by_cases hp1 : p ∈ rookP1Set
    · exfalso
      exact hnotP ⟨.inr hp1, Set.disjoint_left.mp rookP1Set_disjoint_rookN0Set hp1⟩
    · refine ⟨?_, hp1⟩
      by_cases hn0 : p ∈ rookN0Set
      · exact .inr hn0
      · exact .inl fun h0 ↦ hnotP ⟨.inl h0, hn0⟩

/-! ### 3. Symmetry Invariance under `swapPieces` and `transposeAxes` -/

/-- `swapPieces` preserves `ValidTwoRookPos`. -/
theorem validTwoRookPos_swapPieces_iff {p : BoardPos4} :
    ValidTwoRookPos (swapPieces p) ↔ ValidTwoRookPos p := by
  rcases p with ⟨x, y, z, w⟩
  simp only [swapPieces_apply, validTwoRookPos_iff, ne_eq]
  exact ⟨fun h heq ↦ h heq.symm, fun h heq ↦ h heq.symm⟩

/-- `transposeAxes` preserves `ValidTwoRookPos`. -/
theorem validTwoRookPos_transposeAxes_iff {p : BoardPos4} :
    ValidTwoRookPos (transposeAxes p) ↔ ValidTwoRookPos p := by
  rcases p with ⟨x, y, z, w⟩
  simp only [transposeAxes_apply, validTwoRookPos_iff, ne_eq, Prod.mk.injEq]
  exact ⟨fun h ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩, fun h ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩⟩

/-- Forward preservation of `cornerTwoRooksDigraph.Adj` under `swapPieces`. -/
private lemma cornerTwoRooksDigraph_adj_swapPieces {p q : BoardPos4}
    (h : cornerTwoRooksDigraph.Adj p q) :
    cornerTwoRooksDigraph.Adj (swapPieces p) (swapPieces q) := by
  rcases p with ⟨x, y, z, w⟩
  rcases q with ⟨x', y', z', w'⟩
  simp only [swapPieces_apply, cornerTwoRooksDigraph_adj_iff] at h ⊢
  rcases h with ⟨hp, h1 | h2 | h3 | h4⟩
  · exact ⟨hp.symm, .inr (.inr (.inl ⟨h1.2.2.1, h1.2.2.2.1, h1.1, h1.2.1, h1.2.2.2.2.symm⟩))⟩
  · exact ⟨hp.symm, .inr (.inr (.inr ⟨h2.2.2.1, h2.2.2.2.1, h2.1, h2.2.1, h2.2.2.2.2.symm⟩))⟩
  · exact ⟨hp.symm, .inl ⟨h3.2.2.1, h3.2.2.2.1, h3.1, h3.2.1, h3.2.2.2.2.symm⟩⟩
  · exact ⟨hp.symm, .inr (.inl ⟨h4.2.2.1, h4.2.2.2.1, h4.1, h4.2.1, h4.2.2.2.2.symm⟩)⟩

/-- `swapPieces` is an automorphism of `cornerTwoRooksDigraph`. -/
theorem cornerTwoRooksDigraph_adj_swapPieces_iff {p q : BoardPos4} :
    cornerTwoRooksDigraph.Adj (swapPieces p) (swapPieces q) ↔
      cornerTwoRooksDigraph.Adj p q :=
  ⟨fun h ↦ by simpa only [swapPieces_swapPieces] using cornerTwoRooksDigraph_adj_swapPieces h,
    cornerTwoRooksDigraph_adj_swapPieces⟩

/-- Forward preservation of `cornerTwoRooksDigraph.Adj` under `transposeAxes`. -/
private lemma cornerTwoRooksDigraph_adj_transposeAxes {p q : BoardPos4}
    (h : cornerTwoRooksDigraph.Adj p q) :
    cornerTwoRooksDigraph.Adj (transposeAxes p) (transposeAxes q) := by
  rcases p with ⟨x, y, z, w⟩
  rcases q with ⟨x', y', z', w'⟩
  simp only [transposeAxes_apply, cornerTwoRooksDigraph_adj_iff, ne_eq, Prod.mk.injEq] at h ⊢
  rcases h with ⟨hp, h1 | h2 | h3 | h4⟩
  · exact ⟨fun ⟨h1, h2⟩ ↦ hp ⟨h2, h1⟩,
      .inr (.inl ⟨h1.2.1, h1.1, h1.2.2.2.1, h1.2.2.1, fun ⟨a, b⟩ ↦ h1.2.2.2.2 ⟨b, a⟩⟩)⟩
  · exact ⟨fun ⟨h1, h2⟩ ↦ hp ⟨h2, h1⟩,
      .inl ⟨h2.2.1, h2.1, h2.2.2.2.1, h2.2.2.1, fun ⟨a, b⟩ ↦ h2.2.2.2.2 ⟨b, a⟩⟩⟩
  · exact ⟨fun ⟨h1, h2⟩ ↦ hp ⟨h2, h1⟩,
      .inr (.inr (.inr ⟨h3.2.1, h3.1, h3.2.2.2.1, h3.2.2.1, fun ⟨a, b⟩ ↦ h3.2.2.2.2 ⟨b, a⟩⟩))⟩
  · exact ⟨fun ⟨h1, h2⟩ ↦ hp ⟨h2, h1⟩,
      .inr (.inr (.inl ⟨h4.2.1, h4.1, h4.2.2.2.1, h4.2.2.1, fun ⟨a, b⟩ ↦ h4.2.2.2.2 ⟨b, a⟩⟩))⟩

/-- `transposeAxes` is an automorphism of `cornerTwoRooksDigraph`. -/
theorem cornerTwoRooksDigraph_adj_transposeAxes_iff {p q : BoardPos4} :
    cornerTwoRooksDigraph.Adj (transposeAxes p) (transposeAxes q) ↔
      cornerTwoRooksDigraph.Adj p q :=
  ⟨fun h ↦ by
      simpa only [transposeAxes_transposeAxes] using cornerTwoRooksDigraph_adj_transposeAxes h,
    cornerTwoRooksDigraph_adj_transposeAxes⟩

/-- `swapPieces` preserves membership in `rookP0Set`. -/
theorem swapPieces_mem_rookP0Set_iff {p : BoardPos4} :
    swapPieces p ∈ rookP0Set ↔ p ∈ rookP0Set := by
  rcases p with ⟨x, y, z, w⟩
  simp only [swapPieces_apply, mem_rookP0Set_iff]
  exact xor_four_eq_zero_swap.symm

/-- `transposeAxes` preserves membership in `rookP0Set`. -/
theorem transposeAxes_mem_rookP0Set_iff {p : BoardPos4} :
    transposeAxes p ∈ rookP0Set ↔ p ∈ rookP0Set := by
  rcases p with ⟨x, y, z, w⟩
  simp only [transposeAxes_apply, mem_rookP0Set_iff]
  exact xor_four_eq_zero_transpose.symm

/-- `swapPieces` preserves membership in `rookP1Set`. -/
theorem swapPieces_mem_rookP1Set_iff {p : BoardPos4} :
    swapPieces p ∈ rookP1Set ↔ p ∈ rookP1Set := by
  rcases p with ⟨x, y, z, w⟩
  simp only [swapPieces_apply, mem_rookP1Set_iff]
  constructor
  · rintro (⟨n, hz, hx, hwy⟩ | ⟨n, hz, hx, hwy⟩ | ⟨m, hzx, hw, hy⟩ | ⟨m, hzx, hw, hy⟩)
    · exact .inr (.inl ⟨n, hx, hz, hwy.symm⟩)
    · exact .inl ⟨n, hx, hz, hwy.symm⟩
    · exact .inr (.inr (.inr ⟨m, hzx.symm, hy, hw⟩))
    · exact .inr (.inr (.inl ⟨m, hzx.symm, hy, hw⟩))
  · rintro (⟨n, hx, hz, hyw⟩ | ⟨n, hx, hz, hyw⟩ | ⟨m, hxz, hy, hw⟩ | ⟨m, hxz, hy, hw⟩)
    · exact .inr (.inl ⟨n, hz, hx, hyw.symm⟩)
    · exact .inl ⟨n, hz, hx, hyw.symm⟩
    · exact .inr (.inr (.inr ⟨m, hxz.symm, hw, hy⟩))
    · exact .inr (.inr (.inl ⟨m, hxz.symm, hw, hy⟩))

/-- `transposeAxes` preserves membership in `rookP1Set`. -/
theorem transposeAxes_mem_rookP1Set_iff {p : BoardPos4} :
    transposeAxes p ∈ rookP1Set ↔ p ∈ rookP1Set := by
  rcases p with ⟨x, y, z, w⟩
  simp only [transposeAxes_apply, mem_rookP1Set_iff]
  constructor
  · rintro (⟨n, hy, hw, hxz⟩ | ⟨n, hy, hw, hxz⟩ | ⟨m, hyw, hx, hz⟩ | ⟨m, hyw, hx, hz⟩)
    · exact .inr (.inr (.inr ⟨n, hxz, hy, hw⟩))
    · exact .inr (.inr (.inl ⟨n, hxz, hy, hw⟩))
    · exact .inr (.inl ⟨m, hx, hz, hyw⟩)
    · exact .inl ⟨m, hx, hz, hyw⟩
  · rintro (⟨n, hx, hz, hyw⟩ | ⟨n, hx, hz, hyw⟩ | ⟨m, hxz, hy, hw⟩ | ⟨m, hxz, hy, hw⟩)
    · exact .inr (.inr (.inr ⟨n, hyw, hx, hz⟩))
    · exact .inr (.inr (.inl ⟨n, hyw, hx, hz⟩))
    · exact .inr (.inl ⟨m, hy, hw, hxz⟩)
    · exact .inl ⟨m, hy, hw, hxz⟩

/-- `swapPieces` preserves membership in `rookN0Set`. -/
theorem swapPieces_mem_rookN0Set_iff {p : BoardPos4} :
    swapPieces p ∈ rookN0Set ↔ p ∈ rookN0Set := by
  rcases p with ⟨x, y, z, w⟩
  simp only [swapPieces_apply, mem_rookN0Set_iff]
  constructor
  · rintro (⟨n, m, hz, hw, hx, hy⟩ | ⟨n, m, hz, hw, hx, hy⟩ |
      ⟨n, m, hz, hw, hx, hy⟩ | ⟨n, m, hz, hw, hx, hy⟩)
    · exact .inr (.inl ⟨n, m, hx, hy, hz, hw⟩)
    · exact .inl ⟨n, m, hx, hy, hz, hw⟩
    · exact .inr (.inr (.inr ⟨n, m, hx, hy, hz, hw⟩))
    · exact .inr (.inr (.inl ⟨n, m, hx, hy, hz, hw⟩))
  · rintro (⟨n, m, hx, hy, hz, hw⟩ | ⟨n, m, hx, hy, hz, hw⟩ |
      ⟨n, m, hx, hy, hz, hw⟩ | ⟨n, m, hx, hy, hz, hw⟩)
    · exact .inr (.inl ⟨n, m, hz, hw, hx, hy⟩)
    · exact .inl ⟨n, m, hz, hw, hx, hy⟩
    · exact .inr (.inr (.inr ⟨n, m, hz, hw, hx, hy⟩))
    · exact .inr (.inr (.inl ⟨n, m, hz, hw, hx, hy⟩))

/-- `transposeAxes` preserves membership in `rookN0Set`. -/
theorem transposeAxes_mem_rookN0Set_iff {p : BoardPos4} :
    transposeAxes p ∈ rookN0Set ↔ p ∈ rookN0Set := by
  rcases p with ⟨x, y, z, w⟩
  simp only [transposeAxes_apply, mem_rookN0Set_iff]
  constructor
  · rintro (⟨n, m, hy, hx, hw, hz⟩ | ⟨n, m, hy, hx, hw, hz⟩ |
      ⟨n, m, hy, hx, hw, hz⟩ | ⟨n, m, hy, hx, hw, hz⟩)
    · exact .inl ⟨m, n, hx, hy, hz, hw⟩
    · exact .inr (.inl ⟨m, n, hx, hy, hz, hw⟩)
    · exact .inr (.inr (.inr ⟨m, n, hx, hy, hz, hw⟩))
    · exact .inr (.inr (.inl ⟨m, n, hx, hy, hz, hw⟩))
  · rintro (⟨n, m, hx, hy, hz, hw⟩ | ⟨n, m, hx, hy, hz, hw⟩ |
      ⟨n, m, hx, hy, hz, hw⟩ | ⟨n, m, hx, hy, hz, hw⟩)
    · exact .inl ⟨m, n, hy, hx, hw, hz⟩
    · exact .inr (.inl ⟨m, n, hy, hx, hw, hz⟩)
    · exact .inr (.inr (.inr ⟨m, n, hy, hx, hw, hz⟩))
    · exact .inr (.inr (.inl ⟨m, n, hy, hx, hw, hz⟩))

/-- `swapPieces` preserves membership in `rookPSet`. -/
theorem swapPieces_mem_rookPSet_iff {p : BoardPos4} :
    swapPieces p ∈ rookPSet ↔ p ∈ rookPSet := by
  simp only [mem_rookPSet_iff, swapPieces_mem_rookP0Set_iff, swapPieces_mem_rookP1Set_iff,
    swapPieces_mem_rookN0Set_iff]

/-- `transposeAxes` preserves membership in `rookPSet`. -/
theorem transposeAxes_mem_rookPSet_iff {p : BoardPos4} :
    transposeAxes p ∈ rookPSet ↔ p ∈ rookPSet := by
  simp only [mem_rookPSet_iff, transposeAxes_mem_rookP0Set_iff, transposeAxes_mem_rookP1Set_iff,
    transposeAxes_mem_rookN0Set_iff]

/-! ### 4. Berge Kernel Proof of Theorem 4 -/

/-- Any move in `cornerTwoRooksDigraph` reduces via a symmetry built from `swapPieces` and
`transposeAxes` to a leftward move of rook 1. -/
private lemma exists_symmetry_left_move {p q : BoardPos4}
    (hadj : cornerTwoRooksDigraph.Adj p q) :
    ∃ f : BoardPos4 → BoardPos4,
      (∀ r, ValidTwoRookPos (f r) ↔ ValidTwoRookPos r) ∧
      (∀ r, f r ∈ rookPSet ↔ r ∈ rookPSet) ∧
      (∃ x y z w x' : ℕ, f p = (x, y, z, w) ∧ f q = (x', y, z, w) ∧
        x' < x ∧ (x', y) ≠ (z, w)) := by
  rcases p with ⟨x, y, z, w⟩
  rcases q with ⟨x', y', z', w'⟩
  rw [cornerTwoRooksDigraph_adj_iff] at hadj
  rcases hadj with ⟨-, ⟨hx, hy, hz, hw, hne⟩ | ⟨hx, hy, hz, hw, hne⟩ |
    ⟨hx, hy, hz, hw, hne⟩ | ⟨hx, hy, hz, hw, hne⟩⟩
  · exact ⟨id, fun _ ↦ .rfl, fun _ ↦ .rfl,
      ⟨x, y, z, w, x', rfl, by simp [hy, hz, hw], hx, hne⟩⟩
  · refine ⟨transposeAxes, fun _ ↦ validTwoRookPos_transposeAxes_iff,
      fun _ ↦ transposeAxes_mem_rookPSet_iff,
      ⟨y, x, w, z, y', transposeAxes_apply x y z w, by simp [hx, hz, hw], hy, ?_⟩⟩
    intro heq
    exact hne (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
  · refine ⟨swapPieces, fun _ ↦ validTwoRookPos_swapPieces_iff,
      fun _ ↦ swapPieces_mem_rookPSet_iff,
      ⟨z, w, x, y, z', swapPieces_apply x y z w, by simp [hx, hy, hw], hz, hne.symm⟩⟩
  · refine ⟨fun r ↦ transposeAxes (swapPieces r),
      fun r ↦ validTwoRookPos_transposeAxes_iff.trans validTwoRookPos_swapPieces_iff,
      fun r ↦ transposeAxes_mem_rookPSet_iff.trans swapPieces_mem_rookPSet_iff,
      ⟨w, z, y, x, w', by simp, by simp [hx, hy, hz], hw, ?_⟩⟩
    intro heq
    exact hne (Prod.ext (Prod.mk.inj heq).2.symm (Prod.mk.inj heq).1.symm)

/-- Internal stability of `rookPSet` under a leftward move of rook 1. -/
private lemma rookPSet_not_mem_of_left_move {x y z w x' : ℕ}
    (hp : ValidTwoRookPos (x, y, z, w)) (hpP : (x, y, z, w) ∈ rookPSet)
    (hx' : x' < x) (hne' : (x', y) ≠ (z, w)) :
    (x', y, z, w) ∉ rookPSet := by
  intro hqP
  rw [validTwoRookPos_iff] at hp
  rw [mem_rookPSet_iff] at hpP hqP
  rcases hpP with ⟨hp0 | hp1, hpN0⟩
  · rcases hqP with ⟨hq0 | hq1, _⟩
    · exact xor_four_ne_zero_of_lt_first hp0 hx' hq0
    · rw [mem_rookP0Set_iff] at hp0
      rw [mem_rookP1Set_iff] at hq1
      rcases hq1 with ⟨n, hx'e, hze, hyw⟩ | ⟨n, hx'e, hze, hyw⟩ |
        ⟨m, hx'z, hye, hwe⟩ | ⟨m, hx'z, hye, hwe⟩
      · subst hx'e hze hyw
        have h0 : x ^^^ y ^^^ (2 * n + 1) ^^^ y = (2 * n + 1) ^^^ y ^^^ (2 * n + 1) ^^^ y := by
          rw [hp0, xor_four_pair_xz_yw (2 * n + 1) y (2 * n + 1) y]
          simp
        exact hp (by rw [xor_four_first_inj h0])
      · subst hx'e hze hyw
        have h0 : x ^^^ y ^^^ (2 * n) ^^^ y = (2 * n) ^^^ y ^^^ (2 * n) ^^^ y := by
          rw [hp0, xor_four_pair_xz_yw (2 * n) y (2 * n) y]
          simp
        exact hp (by rw [xor_four_first_inj h0])
      · subst hye hwe
        have hxz1 : (x ^^^ z) ^^^ 1 = 0 := by
          rw [← two_mul_add_one_xor_two_mul m, ← xor_four_pair_xz_yw]
          exact hp0
        have hxz : x ^^^ z = 1 := Nat.xor_eq_zero_iff.mp hxz1
        rcases xor_eq_one_iff_even_odd.mp hxz with ⟨n, ⟨hxe, hze⟩ | ⟨hxe, hze⟩⟩
        · exact hpN0 (mem_rookN0Set_iff.mpr (.inr (.inr (.inr ⟨n, m, hxe, rfl, hze, rfl⟩))))
        · exact hpN0 (mem_rookN0Set_iff.mpr (.inr (.inl ⟨n, m, hxe, rfl, hze, rfl⟩)))
      · subst hye hwe
        have hxz1 : (x ^^^ z) ^^^ 1 = 0 := by
          rw [← two_mul_xor_two_mul_add_one m, ← xor_four_pair_xz_yw]
          exact hp0
        have hxz : x ^^^ z = 1 := Nat.xor_eq_zero_iff.mp hxz1
        rcases xor_eq_one_iff_even_odd.mp hxz with ⟨n, ⟨hxe, hze⟩ | ⟨hxe, hze⟩⟩
        · exact hpN0 (mem_rookN0Set_iff.mpr (.inl ⟨n, m, hxe, rfl, hze, rfl⟩))
        · exact hpN0 (mem_rookN0Set_iff.mpr (.inr (.inr (.inl ⟨n, m, hxe, rfl, hze, rfl⟩))))
  · rcases hqP with ⟨hq0 | hq1, hqN0⟩
    · rw [mem_rookP0Set_iff] at hq0
      rw [mem_rookP1Set_iff] at hp1
      rcases hp1 with ⟨n, hxe, hze, hyw⟩ | ⟨n, hxe, hze, hyw⟩ |
        ⟨m, hxz, hye, hwe⟩ | ⟨m, hxz, hye, hwe⟩
      · subst hxe hze hyw
        have h0 : x' ^^^ y ^^^ (2 * n + 1) ^^^ y = (2 * n + 1) ^^^ y ^^^ (2 * n + 1) ^^^ y := by
          rw [hq0, xor_four_pair_xz_yw (2 * n + 1) y (2 * n + 1) y]
          simp
        have hx'e := xor_four_first_inj h0
        omega
      · subst hxe hze hyw
        have h0 : x' ^^^ y ^^^ (2 * n) ^^^ y = (2 * n) ^^^ y ^^^ (2 * n) ^^^ y := by
          rw [hq0, xor_four_pair_xz_yw (2 * n) y (2 * n) y]
          simp
        have hx'e := xor_four_first_inj h0
        exact hne' (by rw [hx'e])
      · subst hye hwe
        have hxz1 : (x' ^^^ z) ^^^ 1 = 0 := by
          rw [← two_mul_add_one_xor_two_mul m, ← xor_four_pair_xz_yw]
          exact hq0
        have hxz : x' ^^^ z = 1 := Nat.xor_eq_zero_iff.mp hxz1
        rcases xor_eq_one_iff_even_odd.mp hxz with ⟨n, ⟨hx'e, hze⟩ | ⟨hx'e, hze⟩⟩
        · exact hqN0 (mem_rookN0Set_iff.mpr (.inr (.inr (.inr ⟨n, m, hx'e, rfl, hze, rfl⟩))))
        · omega
      · subst hye hwe
        have hxz1 : (x' ^^^ z) ^^^ 1 = 0 := by
          rw [← two_mul_xor_two_mul_add_one m, ← xor_four_pair_xz_yw]
          exact hq0
        have hxz : x' ^^^ z = 1 := Nat.xor_eq_zero_iff.mp hxz1
        rcases xor_eq_one_iff_even_odd.mp hxz with ⟨n, ⟨hx'e, hze⟩ | ⟨hx'e, hze⟩⟩
        · exact hqN0 (mem_rookN0Set_iff.mpr (.inl ⟨n, m, hx'e, rfl, hze, rfl⟩))
        · omega
    · have hp_xor := mem_rookP1Set_xor_eq_one hp1
      have hq_xor := mem_rookP1Set_xor_eq_one hq1
      dsimp only at hp_xor hq_xor
      have hx_eq : x = x' := xor_four_first_inj (hp_xor.trans hq_xor.symm)
      omega

/-- Internal stability of `rookPSet` on valid two-rook positions. -/
private lemma rookPSet_internally_stable {p q : BoardPos4}
    (hp : ValidTwoRookPos p) (hpP : p ∈ rookPSet)
    (hadj : cornerTwoRooksDigraph.Adj p q) : q ∉ rookPSet := by
  obtain ⟨f, hfV, hfP, x, y, z, w, x', hfp, hfq, hx', hne'⟩ := exists_symmetry_left_move hadj
  have hfpV : ValidTwoRookPos (x, y, z, w) := hfp ▸ (hfV p).mpr hp
  have hfpP : (x, y, z, w) ∈ rookPSet := hfp ▸ (hfP p).mpr hpP
  intro hqP
  have hfqP : (x', y, z, w) ∈ rookPSet := hfq ▸ (hfP q).mpr hqP
  exact rookPSet_not_mem_of_left_move hfpV hfpP hx' hne' hfqP

/-- External domination into `rookPSet` from any element of `rookN0Set`. -/
private lemma exists_move_to_rookPSet_of_mem_rookN0Set {p : BoardPos4}
    (hp : ValidTwoRookPos p) (hn0 : p ∈ rookN0Set) :
    ∃ q : BoardPos4, cornerTwoRooksDigraph.Adj p q ∧ q ∈ rookPSet := by
  rcases p with ⟨x, y, z, w⟩
  rw [validTwoRookPos_iff] at hp
  rw [mem_rookN0Set_iff] at hn0
  rcases hn0 with ⟨n, m, rfl, rfl, rfl, rfl⟩ | ⟨n, m, rfl, rfl, rfl, rfl⟩ |
    ⟨n, m, rfl, rfl, rfl, rfl⟩ | ⟨n, m, rfl, rfl, rfl, rfl⟩
  · refine ⟨(2 * n, 2 * m, 2 * n + 1, 2 * m), ?_, ?_⟩
    · rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inr (.inr (.inr ⟨rfl, rfl, rfl, by omega, ?_⟩))⟩
      simp
    · have hp1 : (2 * n, 2 * m, 2 * n + 1, 2 * m) ∈ rookP1Set :=
        mem_rookP1Set_iff.mpr (.inl ⟨n, rfl, rfl, rfl⟩)
      exact ⟨.inr hp1, Set.disjoint_left.mp rookP1Set_disjoint_rookN0Set hp1⟩
  · refine ⟨(2 * n + 1, 2 * m, 2 * n, 2 * m), ?_, ?_⟩
    · rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inr (.inl ⟨rfl, by omega, rfl, rfl, ?_⟩)⟩
      simp
    · have hp1 : (2 * n + 1, 2 * m, 2 * n, 2 * m) ∈ rookP1Set :=
        mem_rookP1Set_iff.mpr (.inr (.inl ⟨n, rfl, rfl, rfl⟩))
      exact ⟨.inr hp1, Set.disjoint_left.mp rookP1Set_disjoint_rookN0Set hp1⟩
  · refine ⟨(2 * n + 1, 2 * m, 2 * n, 2 * m), ?_, ?_⟩
    · rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inr (.inr (.inr ⟨rfl, rfl, rfl, by omega, ?_⟩))⟩
      simp
    · have hp1 : (2 * n + 1, 2 * m, 2 * n, 2 * m) ∈ rookP1Set :=
        mem_rookP1Set_iff.mpr (.inr (.inl ⟨n, rfl, rfl, rfl⟩))
      exact ⟨.inr hp1, Set.disjoint_left.mp rookP1Set_disjoint_rookN0Set hp1⟩
  · refine ⟨(2 * n, 2 * m, 2 * n + 1, 2 * m), ?_, ?_⟩
    · rw [cornerTwoRooksDigraph_adj_iff]
      refine ⟨hp, .inr (.inl ⟨rfl, by omega, rfl, rfl, ?_⟩)⟩
      simp
    · have hp1 : (2 * n, 2 * m, 2 * n + 1, 2 * m) ∈ rookP1Set :=
        mem_rookP1Set_iff.mpr (.inl ⟨n, rfl, rfl, rfl⟩)
      exact ⟨.inr hp1, Set.disjoint_left.mp rookP1Set_disjoint_rookN0Set hp1⟩

/-- External domination into `rookPSet` when decreasing the first coordinate achieves bitwise
xor `0` while avoiding `rookP1Set`. -/
private lemma exists_move_to_rookPSet_of_xor_step_first {x y z w x' : ℕ}
    (hp : ValidTwoRookPos (x, y, z, w)) (hpP1 : (x, y, z, w) ∉ rookP1Set)
    (hx' : x' < x) (hxor : x' ^^^ y ^^^ z ^^^ w = 0) :
    ∃ q : BoardPos4, cornerTwoRooksDigraph.Adj (x, y, z, w) q ∧ q ∈ rookPSet := by
  rw [validTwoRookPos_iff] at hp
  by_cases hcoll : (x', y) = (z, w)
  · obtain ⟨hx'z, hyw⟩ := Prod.mk.inj hcoll
    subst hx'z hyw
    rcases Nat.even_or_odd x' with ⟨n, hx'e⟩ | ⟨n, hx'e⟩
    · have hx'2 : x' = 2 * n := by omega
      subst hx'2
      have hxne : x ≠ 2 * n + 1 := fun hxe ↦
        hpP1 (mem_rookP1Set_iff.mpr (.inr (.inl ⟨n, hxe, rfl, rfl⟩)))
      refine ⟨(2 * n + 1, y, 2 * n, y), ?_, ?_⟩
      · rw [cornerTwoRooksDigraph_adj_iff]
        refine ⟨hp, .inl ⟨by omega, rfl, rfl, rfl, ?_⟩⟩
        simp
      · have hp1 : (2 * n + 1, y, 2 * n, y) ∈ rookP1Set :=
          mem_rookP1Set_iff.mpr (.inr (.inl ⟨n, rfl, rfl, rfl⟩))
        exact ⟨.inr hp1, Set.disjoint_left.mp rookP1Set_disjoint_rookN0Set hp1⟩
    · subst hx'e
      refine ⟨(2 * n, y, 2 * n + 1, y), ?_, ?_⟩
      · rw [cornerTwoRooksDigraph_adj_iff]
        refine ⟨hp, .inl ⟨by omega, rfl, rfl, rfl, ?_⟩⟩
        simp
      · have hp1 : (2 * n, y, 2 * n + 1, y) ∈ rookP1Set :=
          mem_rookP1Set_iff.mpr (.inl ⟨n, rfl, rfl, rfl⟩)
        exact ⟨.inr hp1, Set.disjoint_left.mp rookP1Set_disjoint_rookN0Set hp1⟩
  · by_cases hqN0 : (x', y, z, w) ∈ rookN0Set
    · have hyw_and_zx : z < x ∧ y ≠ w := by
        rw [mem_rookN0Set_iff] at hqN0
        rcases hqN0 with ⟨n, m, hx'e, hye, hze, hwe⟩ | ⟨n, m, hx'e, hye, hze, hwe⟩ |
          ⟨n, m, hx'e, hye, hze, hwe⟩ | ⟨n, m, hx'e, hye, hze, hwe⟩
        · subst hx'e hye hze hwe
          refine ⟨?_, by omega⟩
          by_contra hle
          have hxe : x = 2 * n + 1 := by omega
          exact hpP1 (mem_rookP1Set_iff.mpr (.inr (.inr (.inr ⟨m, hxe, rfl, rfl⟩))))
        · subst hx'e hye hze hwe
          exact ⟨by omega, by omega⟩
        · subst hx'e hye hze hwe
          exact ⟨by omega, by omega⟩
        · subst hx'e hye hze hwe
          refine ⟨?_, by omega⟩
          by_contra hle
          have hxe : x = 2 * n + 1 := by omega
          exact hpP1 (mem_rookP1Set_iff.mpr (.inr (.inr (.inl ⟨m, hxe, rfl, rfl⟩))))
      refine ⟨(z, y, z, w), ?_, ?_⟩
      · rw [cornerTwoRooksDigraph_adj_iff]
        refine ⟨hp, .inl ⟨hyw_and_zx.1, rfl, rfl, rfl, ?_⟩⟩
        intro heq
        exact hyw_and_zx.2 (Prod.mk.inj heq).2
      · rw [mem_rookN0Set_iff] at hqN0
        have hp1 : (z, y, z, w) ∈ rookP1Set := by
          rw [mem_rookP1Set_iff]
          rcases hqN0 with ⟨n, m, _, hye, _, hwe⟩ | ⟨n, m, _, hye, _, hwe⟩ |
            ⟨n, m, _, hye, _, hwe⟩ | ⟨n, m, _, hye, _, hwe⟩
          · subst hye hwe; exact .inr (.inr (.inr ⟨m, rfl, rfl, rfl⟩))
          · subst hye hwe; exact .inr (.inr (.inl ⟨m, rfl, rfl, rfl⟩))
          · subst hye hwe; exact .inr (.inr (.inr ⟨m, rfl, rfl, rfl⟩))
          · subst hye hwe; exact .inr (.inr (.inl ⟨m, rfl, rfl, rfl⟩))
        exact ⟨.inr hp1, Set.disjoint_left.mp rookP1Set_disjoint_rookN0Set hp1⟩
    · refine ⟨(x', y, z, w), ?_, ⟨.inl hxor, hqN0⟩⟩
      rw [cornerTwoRooksDigraph_adj_iff]
      exact ⟨hp, .inl ⟨hx', rfl, rfl, rfl, hcoll⟩⟩

/-- External domination of `rookPSet` on valid two-rook positions. -/
private lemma rookPSet_externally_dominating {p : BoardPos4}
    (hp : ValidTwoRookPos p) (hpnotP : p ∉ rookPSet) :
    ∃ q : BoardPos4, cornerTwoRooksDigraph.Adj p q ∧ q ∈ rookPSet := by
  have hpN : p ∈ rookNSet := mem_rookNSet_iff_not_mem_rookPSet.mpr hpnotP
  rw [mem_rookNSet_iff] at hpN
  rcases hpN with ⟨hxor | hn0, hpP1⟩
  · rcases p with ⟨x, y, z, w⟩
    dsimp only at hxor
    rcases exists_nim_step_xor_eq_zero hxor with ⟨x', hx', h0⟩ | ⟨y', hy', h0⟩ |
      ⟨z', hz', h0⟩ | ⟨w', hw', h0⟩
    · exact exists_move_to_rookPSet_of_xor_step_first hp hpP1 hx' h0
    · have hpT : ValidTwoRookPos (y, x, w, z) := by
        simpa only [transposeAxes_apply] using validTwoRookPos_transposeAxes_iff.mpr hp
      have hpP1T : (y, x, w, z) ∉ rookP1Set := fun h ↦
        hpP1 (transposeAxes_mem_rookP1Set_iff.mp (by simpa only [transposeAxes_apply] using h))
      obtain ⟨q, hadj, hqP⟩ := exists_move_to_rookPSet_of_xor_step_first
        hpT hpP1T hy' (xor_four_eq_zero_transpose.mp h0)
      refine ⟨transposeAxes q, ?_, transposeAxes_mem_rookPSet_iff.mpr hqP⟩
      rw [← cornerTwoRooksDigraph_adj_transposeAxes_iff, transposeAxes_transposeAxes,
        transposeAxes_apply]
      exact hadj
    · have hpS : ValidTwoRookPos (z, w, x, y) := by
        simpa only [swapPieces_apply] using validTwoRookPos_swapPieces_iff.mpr hp
      have hpP1S : (z, w, x, y) ∉ rookP1Set := fun h ↦
        hpP1 (swapPieces_mem_rookP1Set_iff.mp (by simpa only [swapPieces_apply] using h))
      obtain ⟨q, hadj, hqP⟩ := exists_move_to_rookPSet_of_xor_step_first
        hpS hpP1S hz' (xor_four_eq_zero_swap.mp h0)
      refine ⟨swapPieces q, ?_, swapPieces_mem_rookPSet_iff.mpr hqP⟩
      rw [← cornerTwoRooksDigraph_adj_swapPieces_iff, swapPieces_swapPieces, swapPieces_apply]
      exact hadj
    · have hpTS : ValidTwoRookPos (w, z, y, x) := by
        have h1 := validTwoRookPos_transposeAxes_iff.mpr (validTwoRookPos_swapPieces_iff.mpr hp)
        simpa only [swapPieces_apply, transposeAxes_apply] using h1
      have hpP1TS : (w, z, y, x) ∉ rookP1Set := by
        intro h
        apply hpP1
        apply swapPieces_mem_rookP1Set_iff.mp
        apply transposeAxes_mem_rookP1Set_iff.mp
        simpa only [swapPieces_apply, transposeAxes_apply] using h
      have h0' : w' ^^^ z ^^^ y ^^^ x = 0 :=
        xor_four_eq_zero_transpose.mp (xor_four_eq_zero_swap.mp h0)
      obtain ⟨q, hadj, hqP⟩ := exists_move_to_rookPSet_of_xor_step_first hpTS hpP1TS hw' h0'
      refine ⟨swapPieces (transposeAxes q), ?_,
        swapPieces_mem_rookPSet_iff.mpr (transposeAxes_mem_rookPSet_iff.mpr hqP)⟩
      rw [← cornerTwoRooksDigraph_adj_swapPieces_iff, swapPieces_swapPieces,
        ← cornerTwoRooksDigraph_adj_transposeAxes_iff, transposeAxes_transposeAxes,
        swapPieces_apply, transposeAxes_apply]
      exact hadj
  · exact exists_move_to_rookPSet_of_mem_rookN0Set hp hn0

/-- **Theorem 4**: On valid two-rook positions `ValidTwoRookPos p`,
`p` is a $\mathcal{P}$-position of *Corner the Two Rooks* if and only if `p ∈ rookPSet`. -/
theorem cornerTwoRooks_isPPosition_iff (hwf : WellFounded (flip cornerTwoRooksDigraph.Adj))
    {p : BoardPos4} (hp : ValidTwoRookPos p) :
    cornerTwoRooksDigraph.IsPPosition hwf p ↔ p ∈ rookPSet :=
  Digraph.isPPosition_iff_of_invariant hwf
    (D := {q | ValidTwoRookPos q})
    (fun _ _ _ hadj ↦ validTwoRookPos_of_cornerTwoRooksDigraph_adj hadj)
    (fun _ _ hq hqP hadj ↦ rookPSet_internally_stable hq hqP hadj)
    (fun _ hq hqnotP ↦ rookPSet_externally_dominating hq hqnotP)
    hp

/-- Complement characterization for Theorem 4: on valid two-rook
positions `ValidTwoRookPos p`, `p` is an $\mathcal{N}$-position of *Corner the Two Rooks* if and
only if `p ∈ rookNSet`. -/
theorem cornerTwoRooks_isNPosition_iff (hwf : WellFounded (flip cornerTwoRooksDigraph.Adj))
    {p : BoardPos4} (hp : ValidTwoRookPos p) :
    cornerTwoRooksDigraph.IsNPosition hwf p ↔ p ∈ rookNSet := by
  rw [Digraph.isNPosition_iff_not_isPPosition, cornerTwoRooks_isPPosition_iff hwf hp,
    mem_rookNSet_iff_not_mem_rookPSet]

/-! ### 5. Non-Vacuity Witnesses -/

/-- Non-vacuity witness on `cornerTwoRooksDigraph`: `(0, 0, 1, 0)` is a valid terminal sink in
`terminalRooks`, `(2, 1, 3, 1)` is a non-terminal valid $\mathcal{P}$-position in `rookP1Set`,
and `(2, 2, 3, 3)` is a valid $\mathcal{N}$-position in `rookN0Set`. -/
theorem cornerTwoRooks_nonvacuity_witness :
    ValidTwoRookPos (0, 0, 1, 0) ∧
      (0, 0, 1, 0) ∈ terminalRooks ∧
      cornerTwoRooksDigraph.IsSink (0, 0, 1, 0) ∧
      ValidTwoRookPos (2, 1, 3, 1) ∧
      (2, 1, 3, 1) ∈ rookP1Set ∧
      (2, 1, 3, 1) ∈ rookPSet ∧
      cornerTwoRooksDigraph.IsPPosition cornerTwoRooksDigraph_wellFounded_flip (2, 1, 3, 1) ∧
      ValidTwoRookPos (2, 2, 3, 3) ∧
      (2, 2, 3, 3) ∈ rookN0Set ∧
      (2, 2, 3, 3) ∈ rookNSet ∧
      cornerTwoRooksDigraph.IsNPosition cornerTwoRooksDigraph_wellFounded_flip (2, 2, 3, 3) := by
  have hv1 : ValidTwoRookPos (0, 0, 1, 0) := by simp
  have ht1 : (0, 0, 1, 0) ∈ terminalRooks := by simp
  have hv2 : ValidTwoRookPos (2, 1, 3, 1) := by simp
  have hp1 : (2, 1, 3, 1) ∈ rookP1Set :=
    mem_rookP1Set_iff.mpr (.inl ⟨1, rfl, rfl, rfl⟩)
  have hpP : (2, 1, 3, 1) ∈ rookPSet :=
    ⟨.inr hp1, Set.disjoint_left.mp rookP1Set_disjoint_rookN0Set hp1⟩
  have hv3 : ValidTwoRookPos (2, 2, 3, 3) := by simp
  have hn0 : (2, 2, 3, 3) ∈ rookN0Set :=
    mem_rookN0Set_iff.mpr (.inl ⟨1, 1, rfl, rfl, rfl, rfl⟩)
  have hnN : (2, 2, 3, 3) ∈ rookNSet :=
    ⟨.inr hn0, Set.disjoint_right.mp rookP1Set_disjoint_rookN0Set hn0⟩
  exact ⟨hv1, ht1, (cornerTwoRooksDigraph_isSink_iff hv1).mpr ht1,
    hv2, hp1, hpP, (cornerTwoRooks_isPPosition_iff _ hv2).mpr hpP,
    hv3, hn0, hnN, (cornerTwoRooks_isNPosition_iff _ hv3).mpr hnN⟩

end Papers.arxiv_2506_06307
