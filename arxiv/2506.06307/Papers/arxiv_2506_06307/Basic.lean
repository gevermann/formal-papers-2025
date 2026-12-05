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

public import PaperLib.Combinatorics.ImpartialGame.Grundy

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Combinatorial Game Theory Foundations and Board Coordinates for 2D Silver Dollar Games

This module establishes the foundational combinatorial game theory specializations and shared
board-coordinate, symmetry, and bitwise-xor infrastructure for the formalization of
Ryohei Miyadera, Enchong Li, and Akito Tsujii, *Two Dimensional Silver Dollar Game*
(`arXiv:2506.06307v1`).

## Main declarations

- `Papers.arxiv_2506_06307.isPPosition_iff_char`,
  `Papers.arxiv_2506_06307.isNPosition_iff_char`,
  `Papers.arxiv_2506_06307.grundy_eq_mex`
- `Papers.arxiv_2506_06307.theorem_of_sum_g_part1`,
  `Papers.arxiv_2506_06307.theorem_of_sum_g_part2`,
  `Papers.arxiv_2506_06307.isPPosition_cartSum_xor_zero`
- `Papers.arxiv_2506_06307.BoardPos4`, `Papers.arxiv_2506_06307.OnBoard`,
  `Papers.arxiv_2506_06307.ValidTwoCoinPos`, `Papers.arxiv_2506_06307.OneCoinPos`,
  `Papers.arxiv_2506_06307.ZeroCoinPos`, `Papers.arxiv_2506_06307.ValidTwoRookPos`
- `Papers.arxiv_2506_06307.shiftToRook`, `Papers.arxiv_2506_06307.shiftFromRook`,
  `Papers.arxiv_2506_06307.swapPieces`, `Papers.arxiv_2506_06307.transposeAxes`
- `Papers.arxiv_2506_06307.xor_eq_one_iff_even_odd`,
  `Papers.arxiv_2506_06307.exists_nim_step_xor_eq_zero`

## Source correspondence

- `1D2Dcoindrop.tex` (`arXiv:2506.06307v1`):
  - Section 1 & Definition 1.1: impartial game P-positions,
    N-positions, disjunctive game sums (`Digraph.cartSum`), move sets (`Digraph.outNeighborSet`),
    minimum excluded values (`Nat.mex`), and recursive Grundy values (`Digraph.grundy`).
  - Theorem 1: `theorem_of_sum_g_part1` and `theorem_of_sum_g_part2` (Sprague–Grundy
    characterization of P-positions and Grundy additivity under bitwise xor).
-/

public section

namespace Papers.arxiv_2506_06307

/-! ### 1. Impartial Games and Sprague–Grundy Theory -/

section ImpartialFoundations

variable {V W : Type*}

/-- Recursive characterization of $\mathcal{P}$-positions in an impartial game digraph: a position
is a $\mathcal{P}$-position if and only if every legal move leads to a non-$\mathcal{P}$-position
(`\label{NPpositions}` (a)). -/
theorem isPPosition_iff_char (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (s : V) :
    G.IsPPosition hwf s ↔ ∀ t : V, G.Adj s t → ¬ G.IsPPosition hwf t :=
  Digraph.isPPosition_iff

/-- Recursive characterization of $\mathcal{N}$-positions in an impartial game digraph: a position
is an $\mathcal{N}$-position if and only if at least one legal move leads to a
$\mathcal{P}$-position (`\label{NPpositions}` (b)). -/
theorem isNPosition_iff_char (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (s : V) :
    G.IsNPosition hwf s ↔ ∃ t : V, G.Adj s t ∧ G.IsPPosition hwf t :=
  Digraph.isNPosition_iff

/-- Recursive Grundy-number equation via `Nat.mex` over `G.outNeighborSet s`
(`\label{NPpositions}` (d)–(f)). -/
theorem grundy_eq_mex (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) :
    G.grundy hwf hfin s =
      Nat.mex (G.grundy hwf hfin '' G.outNeighborSet s)
        ((hfin s).image (G.grundy hwf hfin)) :=
  Digraph.grundy_def G hwf hfin s

/-- First part of the Sprague–Grundy theorem (`\label{theoremofsumg}` (i)): a position in an
impartial game digraph has Grundy number `0` if and only if it is a $\mathcal{P}$-position. -/
theorem theorem_of_sum_g_part1 (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (g : V) :
    G.grundy hwf hfin g = 0 ↔ G.IsPPosition hwf g :=
  Digraph.grundy_eq_zero_iff_isPPosition

/-- Second part of the Sprague–Grundy theorem (`\label{theoremofsumg}` (ii)): the Grundy number
of a pair `(g, h)` in the disjunctive sum `G.cartSum H` equals the bitwise xor of the component
Grundy numbers. -/
theorem theorem_of_sum_g_part2 (G : Digraph V) (H : Digraph W)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite)
    (hwfGH : WellFounded (flip (G.cartSum H).Adj))
    (hfinGH : (G.cartSum H).IsOutLocallyFinite) (g : V) (h : W) :
    (G.cartSum H).grundy hwfGH hfinGH (g, h) =
      G.grundy hwfG hfinG g ^^^ H.grundy hwfH hfinH h :=
  Digraph.grundy_cartSum (hwfG := hwfG) (hfinG := hfinG) (hwfH := hwfH) (hfinH := hfinH) g h

/-- A pair `(g, h)` in the disjunctive sum `G.cartSum H` is a $\mathcal{P}$-position if and only
if the bitwise xor of its component Grundy numbers vanishes. -/
theorem isPPosition_cartSum_xor_zero (G : Digraph V) (H : Digraph W)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite)
    (hwfGH : WellFounded (flip (G.cartSum H).Adj)) (g : V) (h : W) :
    (G.cartSum H).IsPPosition hwfGH (g, h) ↔
      G.grundy hwfG hfinG g ^^^ H.grundy hwfH hfinH h = 0 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition (hfin := hfinG.cartSum hfinH),
    theorem_of_sum_g_part2 G H hwfG hfinG hwfH hfinH hwfGH (hfinG.cartSum hfinH) g h]

end ImpartialFoundations

/-! ### 2. Board Coordinates, State Predicates, and Coordinate Symmetries -/

/-- Four-tuple `(a, b, c, d) : ℕ × ℕ × ℕ × ℕ` encoding the positions `(a, b)` and `(c, d)` of
two coins on the 1-indexed board (with `0` marking a coordinate dropped off the board) or two
rooks on the 0-indexed quadrant `ℕ × ℕ`. -/
abbrev BoardPos4 : Type := ℕ × ℕ × ℕ × ℕ

/-- A single coin at coordinates `(a, b)` is on the 1-indexed chessboard `{1, 2, ...}^2`. -/
def OnBoard (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b

/-- Definitional unfolding of `OnBoard`. -/
lemma onBoard_def (a b : ℕ) : OnBoard a b = (0 < a ∧ 0 < b) := by
  unfold OnBoard
  rfl

/-- Characterization of `OnBoard`. -/
@[simp, grind =]
theorem onBoard_iff {a b : ℕ} : OnBoard a b ↔ 0 < a ∧ 0 < b := by
  rw [onBoard_def]

/-- Valid two-coin configuration on the 1-indexed chessboard: both coins lie on `{1, 2, ...}^2`
at distinct squares. -/
def ValidTwoCoinPos (p : BoardPos4) : Prop :=
  OnBoard p.1 p.2.1 ∧ OnBoard p.2.2.1 p.2.2.2 ∧ (p.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)

/-- Definitional unfolding of `ValidTwoCoinPos`. -/
lemma validTwoCoinPos_def (p : BoardPos4) :
    ValidTwoCoinPos p =
      (OnBoard p.1 p.2.1 ∧ OnBoard p.2.2.1 p.2.2.2 ∧ (p.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)) := by
  unfold ValidTwoCoinPos
  rfl

/-- Characterization of `ValidTwoCoinPos`. -/
@[simp, grind =]
theorem validTwoCoinPos_iff {w x y z : ℕ} :
    ValidTwoCoinPos (w, x, y, z) ↔
      (0 < w ∧ 0 < x) ∧ (0 < y ∧ 0 < z) ∧ (w, x) ≠ (y, z) := by
  rw [validTwoCoinPos_def, onBoard_def, onBoard_def]

/-- Configuration in which exactly one coin remains on the 1-indexed chessboard while the other
coin has been dropped off the board. -/
def OneCoinPos (p : BoardPos4) : Prop :=
  (OnBoard p.1 p.2.1 ∧ ¬ OnBoard p.2.2.1 p.2.2.2) ∨
    (¬ OnBoard p.1 p.2.1 ∧ OnBoard p.2.2.1 p.2.2.2)

/-- Definitional unfolding of `OneCoinPos`. -/
lemma oneCoinPos_def (p : BoardPos4) :
    OneCoinPos p =
      ((OnBoard p.1 p.2.1 ∧ ¬ OnBoard p.2.2.1 p.2.2.2) ∨
        (¬ OnBoard p.1 p.2.1 ∧ OnBoard p.2.2.1 p.2.2.2)) := by
  unfold OneCoinPos
  rfl

/-- Characterization of `OneCoinPos`. -/
@[simp, grind =]
theorem oneCoinPos_iff {w x y z : ℕ} :
    OneCoinPos (w, x, y, z) ↔
      ((0 < w ∧ 0 < x) ∧ ¬ (0 < y ∧ 0 < z)) ∨
        (¬ (0 < w ∧ 0 < x) ∧ (0 < y ∧ 0 < z)) := by
  rw [oneCoinPos_def, onBoard_def, onBoard_def]

/-- Configuration in which both coins have been dropped off the 1-indexed chessboard. -/
def ZeroCoinPos (p : BoardPos4) : Prop :=
  ¬ OnBoard p.1 p.2.1 ∧ ¬ OnBoard p.2.2.1 p.2.2.2

/-- Definitional unfolding of `ZeroCoinPos`. -/
lemma zeroCoinPos_def (p : BoardPos4) :
    ZeroCoinPos p = (¬ OnBoard p.1 p.2.1 ∧ ¬ OnBoard p.2.2.1 p.2.2.2) := by
  unfold ZeroCoinPos
  rfl

/-- Characterization of `ZeroCoinPos`. -/
@[simp, grind =]
theorem zeroCoinPos_iff {w x y z : ℕ} :
    ZeroCoinPos (w, x, y, z) ↔ ¬ (0 < w ∧ 0 < x) ∧ ¬ (0 < y ∧ 0 < z) := by
  rw [zeroCoinPos_def, onBoard_def, onBoard_def]

/-- Valid two-rook configuration on the 0-indexed quadrant `ℕ × ℕ`: the two rooks occupy
distinct squares. -/
def ValidTwoRookPos (p : BoardPos4) : Prop :=
  (p.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)

/-- Definitional unfolding of `ValidTwoRookPos`. -/
lemma validTwoRookPos_def (p : BoardPos4) :
    ValidTwoRookPos p = ((p.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)) := by
  unfold ValidTwoRookPos
  rfl

/-- Characterization of `ValidTwoRookPos`. -/
@[simp, grind =]
theorem validTwoRookPos_iff {x y z w : ℕ} :
    ValidTwoRookPos (x, y, z, w) ↔ (x, y) ≠ (z, w) := by
  rw [validTwoRookPos_def]

/-- Shift from 1-indexed board coordinates `(w, x, y, z)` to 0-indexed quadrant coordinates
`(w - 1, x - 1, y - 1, z - 1)`. -/
def shiftToRook (p : BoardPos4) : BoardPos4 :=
  (p.1 - 1, p.2.1 - 1, p.2.2.1 - 1, p.2.2.2 - 1)

/-- Definitional unfolding of `shiftToRook`. -/
lemma shiftToRook_def (p : BoardPos4) :
    shiftToRook p = (p.1 - 1, p.2.1 - 1, p.2.2.1 - 1, p.2.2.2 - 1) := by
  unfold shiftToRook
  rfl

/-- Evaluation of `shiftToRook` on a 4-tuple. -/
@[simp, grind =]
theorem shiftToRook_apply (w x y z : ℕ) :
    shiftToRook (w, x, y, z) = (w - 1, x - 1, y - 1, z - 1) := by
  rw [shiftToRook_def]

/-- Shift from 0-indexed quadrant coordinates `(x, y, z, w)` to 1-indexed board coordinates
`(x + 1, y + 1, z + 1, w + 1)`. -/
def shiftFromRook (p : BoardPos4) : BoardPos4 :=
  (p.1 + 1, p.2.1 + 1, p.2.2.1 + 1, p.2.2.2 + 1)

/-- Definitional unfolding of `shiftFromRook`. -/
lemma shiftFromRook_def (p : BoardPos4) :
    shiftFromRook p = (p.1 + 1, p.2.1 + 1, p.2.2.1 + 1, p.2.2.2 + 1) := by
  unfold shiftFromRook
  rfl

/-- Evaluation of `shiftFromRook` on a 4-tuple. -/
@[simp, grind =]
theorem shiftFromRook_apply (x y z w : ℕ) :
    shiftFromRook (x, y, z, w) = (x + 1, y + 1, z + 1, w + 1) := by
  rw [shiftFromRook_def]

/-- `shiftToRook` is left inverse to `shiftFromRook`. -/
@[simp, grind =]
theorem shiftToRook_shiftFromRook (p : BoardPos4) :
    shiftToRook (shiftFromRook p) = p := by
  rcases p with ⟨x, y, z, w⟩
  simp

/-- `shiftFromRook` is left inverse to `shiftToRook` on strictly positive coordinates. -/
theorem shiftFromRook_shiftToRook {p : BoardPos4}
    (h1 : 0 < p.1) (h2 : 0 < p.2.1) (h3 : 0 < p.2.2.1) (h4 : 0 < p.2.2.2) :
    shiftFromRook (shiftToRook p) = p := by
  rcases p with ⟨w, x, y, z⟩
  dsimp only at h1 h2 h3 h4
  simp only [shiftToRook_apply, shiftFromRook_apply, Prod.mk.injEq]
  omega

/-- Shifting a valid two-rook configuration by `+1` yields a valid two-coin configuration. -/
theorem validTwoCoinPos_shiftFromRook {p : BoardPos4} (hp : ValidTwoRookPos p) :
    ValidTwoCoinPos (shiftFromRook p) := by
  rcases p with ⟨x, y, z, w⟩
  simp only [validTwoRookPos_iff, ne_eq, Prod.mk.injEq, not_and] at hp
  simp only [shiftFromRook_apply, validTwoCoinPos_iff, Nat.succ_pos, and_self, ne_eq,
    Prod.mk.injEq, add_left_inj, not_and, true_and]
  exact hp

/-- Shifting a valid two-coin configuration by `-1` yields a valid two-rook configuration. -/
theorem validTwoRookPos_shiftToRook {p : BoardPos4} (hp : ValidTwoCoinPos p) :
    ValidTwoRookPos (shiftToRook p) := by
  rcases p with ⟨w, x, y, z⟩
  simp only [validTwoCoinPos_iff, ne_eq, Prod.mk.injEq, not_and] at hp
  rcases hp with ⟨⟨hw, hx⟩, ⟨hy, hz⟩, hne⟩
  simp only [shiftToRook_apply, validTwoRookPos_iff, ne_eq, Prod.mk.injEq, not_and]
  intro h1 h2
  exact hne (by omega) (by omega)

/-- Swap the two pieces `(a, b, c, d) ↦ (c, d, a, b)`. -/
def swapPieces (p : BoardPos4) : BoardPos4 :=
  (p.2.2.1, p.2.2.2, p.1, p.2.1)

/-- Definitional unfolding of `swapPieces`. -/
lemma swapPieces_def (p : BoardPos4) :
    swapPieces p = (p.2.2.1, p.2.2.2, p.1, p.2.1) := by
  unfold swapPieces
  rfl

/-- Evaluation of `swapPieces` on a 4-tuple. -/
@[simp, grind =]
theorem swapPieces_apply (a b c d : ℕ) :
    swapPieces (a, b, c, d) = (c, d, a, b) := by
  rw [swapPieces_def]

/-- `swapPieces` is an involution. -/
@[simp, grind =]
theorem swapPieces_swapPieces (p : BoardPos4) :
    swapPieces (swapPieces p) = p := by
  rcases p with ⟨a, b, c, d⟩
  simp

/-- Transpose horizontal and vertical board axes `(a, b, c, d) ↦ (b, a, d, c)`. -/
def transposeAxes (p : BoardPos4) : BoardPos4 :=
  (p.2.1, p.1, p.2.2.2, p.2.2.1)

/-- Definitional unfolding of `transposeAxes`. -/
lemma transposeAxes_def (p : BoardPos4) :
    transposeAxes p = (p.2.1, p.1, p.2.2.2, p.2.2.1) := by
  unfold transposeAxes
  rfl

/-- Evaluation of `transposeAxes` on a 4-tuple. -/
@[simp, grind =]
theorem transposeAxes_apply (a b c d : ℕ) :
    transposeAxes (a, b, c, d) = (b, a, d, c) := by
  rw [transposeAxes_def]

/-- `transposeAxes` is an involution. -/
@[simp, grind =]
theorem transposeAxes_transposeAxes (p : BoardPos4) :
    transposeAxes (transposeAxes p) = p := by
  rcases p with ⟨a, b, c, d⟩
  simp

/-! ### 3. Bitwise-XOR and Four-Pile Nim Lemmas -/

/-- Swapping `(a, b)` and `(c, d)` preserves vanishing of the four-fold bitwise xor. -/
theorem xor_four_eq_zero_swap {a b c d : ℕ} :
    a ^^^ b ^^^ c ^^^ d = 0 ↔ c ^^^ d ^^^ a ^^^ b = 0 := by
  have h : a ^^^ b ^^^ c ^^^ d = c ^^^ d ^^^ a ^^^ b := by
    calc
      a ^^^ b ^^^ c ^^^ d = (a ^^^ b) ^^^ (c ^^^ d) := Nat.xor_assoc (a ^^^ b) c d
      _ = (c ^^^ d) ^^^ (a ^^^ b) := Nat.xor_comm (a ^^^ b) (c ^^^ d)
      _ = c ^^^ d ^^^ a ^^^ b := (Nat.xor_assoc (c ^^^ d) a b).symm
  rw [h]

/-- Transposing `(a, b)` and `(c, d)` preserves vanishing of the four-fold bitwise xor. -/
theorem xor_four_eq_zero_transpose {a b c d : ℕ} :
    a ^^^ b ^^^ c ^^^ d = 0 ↔ b ^^^ a ^^^ d ^^^ c = 0 := by
  have h : a ^^^ b ^^^ c ^^^ d = b ^^^ a ^^^ d ^^^ c := by
    calc
      a ^^^ b ^^^ c ^^^ d = (a ^^^ b) ^^^ (c ^^^ d) := Nat.xor_assoc (a ^^^ b) c d
      _ = (b ^^^ a) ^^^ (d ^^^ c) := by rw [Nat.xor_comm a b, Nat.xor_comm c d]
      _ = b ^^^ a ^^^ d ^^^ c := (Nat.xor_assoc (b ^^^ a) d c).symm
  rw [h]

/-- Bitwise xor of consecutive integers `2 * n` and `2 * n + 1` is `1`. -/
@[simp, grind =]
theorem two_mul_xor_two_mul_add_one (n : ℕ) : (2 * n) ^^^ (2 * n + 1) = 1 := by
  have h : (2 * n) ^^^ 1 = 2 * n + 1 := Nat.xor_one_of_even ⟨n, two_mul n⟩
  calc
    (2 * n) ^^^ (2 * n + 1) = (2 * n) ^^^ ((2 * n) ^^^ 1) := by rw [h]
    _ = 1 := Nat.xor_xor_cancel_left (2 * n) 1

/-- Bitwise xor of consecutive integers `2 * n + 1` and `2 * n` is `1`. -/
@[simp, grind =]
theorem two_mul_add_one_xor_two_mul (n : ℕ) : (2 * n + 1) ^^^ (2 * n) = 1 := by
  rw [Nat.xor_comm, two_mul_xor_two_mul_add_one]

/-- Two natural numbers have bitwise xor `1` if and only if they form an adjacent even-odd pair
`{2 * n, 2 * n + 1}`. -/
theorem xor_eq_one_iff_even_odd {a b : ℕ} :
    a ^^^ b = 1 ↔ ∃ n : ℕ, (a = 2 * n ∧ b = 2 * n + 1) ∨ (a = 2 * n + 1 ∧ b = 2 * n) := by
  constructor
  · intro h
    have hb : b = a ^^^ 1 := by
      calc
        b = a ^^^ (a ^^^ b) := (Nat.xor_xor_cancel_left a b).symm
        _ = a ^^^ 1 := by rw [h]
    rcases Nat.even_or_odd a with ha | ha
    · obtain ⟨n, rfl⟩ := ha
      refine ⟨n, .inl ⟨by omega, ?_⟩⟩
      have h2 : n + n = 2 * n := by omega
      rw [hb, h2, Nat.xor_one_of_even ⟨n, two_mul n⟩]
    · obtain ⟨n, rfl⟩ := ha
      refine ⟨n, .inr ⟨rfl, ?_⟩⟩
      rw [hb, Nat.xor_one_of_odd ⟨n, rfl⟩]
      omega
  · rintro ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact two_mul_xor_two_mul_add_one n
    · exact two_mul_add_one_xor_two_mul n

/-- Decreasing the first coordinate of a zero-xor four-tuple yields a nonzero four-fold xor. -/
theorem xor_four_ne_zero_of_lt_first {a a' b c d : ℕ}
    (h0 : a ^^^ b ^^^ c ^^^ d = 0) (hlt : a' < a) :
    a' ^^^ b ^^^ c ^^^ d ≠ 0 := by
  intro h1
  have ha : a = b ^^^ c ^^^ d := by
    have hstep1 : (a ^^^ b) ^^^ (c ^^^ d) = 0 := by
      rwa [← Nat.xor_assoc (a ^^^ b) c d]
    have hstep2 : a ^^^ b = c ^^^ d := Nat.xor_eq_zero_iff.mp hstep1
    have hstep3 : a = (c ^^^ d) ^^^ b := by
      calc
        a = (a ^^^ b) ^^^ b := (Nat.xor_xor_cancel_right a b).symm
        _ = (c ^^^ d) ^^^ b := by rw [hstep2]
    calc
      a = b ^^^ (c ^^^ d) := by rw [hstep3, Nat.xor_comm]
      _ = b ^^^ c ^^^ d := (Nat.xor_assoc b c d).symm
  have ha' : a' = b ^^^ c ^^^ d := by
    have hstep1 : (a' ^^^ b) ^^^ (c ^^^ d) = 0 := by
      rwa [← Nat.xor_assoc (a' ^^^ b) c d]
    have hstep2 : a' ^^^ b = c ^^^ d := Nat.xor_eq_zero_iff.mp hstep1
    have hstep3 : a' = (c ^^^ d) ^^^ b := by
      calc
        a' = (a' ^^^ b) ^^^ b := (Nat.xor_xor_cancel_right a' b).symm
        _ = (c ^^^ d) ^^^ b := by rw [hstep2]
    calc
      a' = b ^^^ (c ^^^ d) := by rw [hstep3, Nat.xor_comm]
      _ = b ^^^ c ^^^ d := (Nat.xor_assoc b c d).symm
  omega

/-- Two-pile Nim move lemma: if `x ^^^ y ≠ 0`, then either `y < x` or `x < y`. -/
private theorem exists_two_pile_nim_step {x y : ℕ} (h : x ^^^ y ≠ 0) :
    (∃ x' < x, x' ^^^ y = 0) ∨ (∃ y' < y, x ^^^ y' = 0) := by
  rcases Nat.lt_xor_cases (Nat.pos_of_ne_zero h) with hx | hy
  · refine .inl ⟨y, ?_, Nat.xor_self y⟩
    simpa only [Nat.zero_xor] using hx
  · refine .inr ⟨x, ?_, Nat.xor_self x⟩
    simpa only [Nat.zero_xor] using hy

/-- Four-pile Nim move lemma: whenever `a ^^^ b ^^^ c ^^^ d ≠ 0`, at least one of the four
coordinates can be strictly decreased so that the resulting four-fold bitwise xor equals `0`. -/
theorem exists_nim_step_xor_eq_zero {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d ≠ 0) :
    (∃ a' < a, a' ^^^ b ^^^ c ^^^ d = 0) ∨
      (∃ b' < b, a ^^^ b' ^^^ c ^^^ d = 0) ∨
      (∃ c' < c, a ^^^ b ^^^ c' ^^^ d = 0) ∨
      (∃ d' < d, a ^^^ b ^^^ c ^^^ d' = 0) := by
  have h12 : (a ^^^ b) ^^^ (c ^^^ d) ≠ 0 := by
    rwa [← Nat.xor_assoc (a ^^^ b) c d]
  rcases exists_two_pile_nim_step h12 with ⟨ab', hab', hab'0⟩ | ⟨cd', hcd', hcd'0⟩
  · rcases Nat.lt_xor_cases hab' with ha | hb
    · refine .inl ⟨ab' ^^^ b, ha, ?_⟩
      calc
        (ab' ^^^ b) ^^^ b ^^^ c ^^^ d = ((ab' ^^^ b) ^^^ b) ^^^ (c ^^^ d) :=
          Nat.xor_assoc _ c d
        _ = ab' ^^^ (c ^^^ d) := by rw [Nat.xor_xor_cancel_right]
        _ = 0 := hab'0
    · refine .inr (.inl ⟨a ^^^ ab', ?_, ?_⟩)
      · rwa [Nat.xor_comm]
      · calc
          a ^^^ (a ^^^ ab') ^^^ c ^^^ d = (a ^^^ (a ^^^ ab')) ^^^ (c ^^^ d) :=
            Nat.xor_assoc _ c d
          _ = ab' ^^^ (c ^^^ d) := by rw [Nat.xor_xor_cancel_left]
          _ = 0 := hab'0
  · rcases Nat.lt_xor_cases hcd' with hc | hd
    · refine .inr (.inr (.inl ⟨cd' ^^^ d, hc, ?_⟩))
      calc
        a ^^^ b ^^^ (cd' ^^^ d) ^^^ d = (a ^^^ b) ^^^ ((cd' ^^^ d) ^^^ d) :=
          Nat.xor_assoc (a ^^^ b) (cd' ^^^ d) d
        _ = (a ^^^ b) ^^^ cd' := by rw [Nat.xor_xor_cancel_right]
        _ = 0 := hcd'0
    · refine .inr (.inr (.inr ⟨c ^^^ cd', ?_, ?_⟩))
      · rwa [Nat.xor_comm]
      · calc
          a ^^^ b ^^^ c ^^^ (c ^^^ cd') = (a ^^^ b) ^^^ (c ^^^ (c ^^^ cd')) :=
            Nat.xor_assoc (a ^^^ b) c (c ^^^ cd')
          _ = (a ^^^ b) ^^^ cd' := by rw [Nat.xor_xor_cancel_left]
          _ = 0 := hcd'0

end Papers.arxiv_2506_06307
