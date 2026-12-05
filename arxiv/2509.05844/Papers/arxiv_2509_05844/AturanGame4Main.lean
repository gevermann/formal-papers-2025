module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Marrow, "The $3\times 3$ Solution
   to the Game of Tak", arXiv:2509.05844 (v1), https://arxiv.org/abs/2509.05844. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05844.AturanGames123

/-!
# Section 4 Game 4 Solution and Main Theorem: Forced Win on the $3 \times 3$ Board

This module completes the formalization of Section 4 of Joseph E. Marrow,
*"The $3\times 3$ Solution to the Game of Tak"* (`arXiv:2509.05844v1`):

* **Game 4** (`game4_forcesWhiteWin3`, lines 331–350 & 700–741): Black at $b1$, White at $a2, b2$.
  White forces a win within $5$ Black–White rounds ($10$ plies).
* **Unified 7-Game Theorem** (`sevenCanonicalGames_forcesWhiteWin3`): Every canonical game
  $g \in \mathrm{sevenCanonicalGames}$ (Games 1–4 and Games A–C) has a forced win for White
  within $6$ Black–White rounds ($12$ plies).
* **Theorem 3** (`white_forced_win_from_any_initial_position`, Section 4, p. 3, lines 261–263):
  *"On a $3\times 3$ board, White has a forced win from any initial position."*
  For every pair of distinct starting squares `(qB, qW)` on the $3 \times 3$ board
  ($9 \times 8 = 72$ initial positions), White has a legal flat-stone placement on Turn 2 that
  reduces the board (up to $D_4$ dihedral board symmetry) to one of the 7 canonical games from
  which White has a forced win within $6$ Black–White rounds ($12$ plies).
-/

@[expose] public section

namespace Papers.arxiv_2509_05844

/-! ## Section 4 Game 4 Strategy and Forced Win -/

/-- Winning strategy tree for White in **Game 4** (`1. b2 b1, 2. a2`; Section 4, lines 700–741). -/
def game4Strategy : BlackNodeStrategy :=
  .mk [.place .c2 false] [
  (.place .c2 false, .place .b3 false, .mk [.place .c3 false, .place .a1 false] [
    (.slide .b1 .north .d1, .place .a3 false, .mk [.place .c3 false, .place .a1 false] []),
    (.slide .c2 .west .d1, .place .a3 false, .mk [.place .c3 false, .place .a1 false] [])
  ]),
  (.slide .b1 .north .d1, .slide .a2 .east .d1, .mk [] [
    (.place .a1 false, .place .b3 false, .mk [.place .b1 false, .slide .b2 .south .d2] [
      (.place .b1 true, .place .a3 false, .mk [.place .c3 false, .place .c2 false] [])
    ]),
    (.place .a3 false, .place .b1 false, .mk [.place .b3 false, .slide .b2 .north .d2] [
      (.place .b3 true, .place .a1 false, .mk [.place .c2 false, .place .c1 false] [])
    ]),
    (.place .c1 false, .place .a2 false, .mk [.place .c2 false, .slide .b2 .east .d2] [
      (.place .c2 true, .place .a1 false, .mk [.place .b3 false, .place .a3 false] [])
    ]),
    (.place .c3 false, .place .a2 false, .mk [.place .c2 false, .slide .b2 .east .d2] [
      (.place .c2 true, .place .a1 false, .mk [.place .b3 false, .place .a3 false] [])
    ]),
    (.place .a2 false, .slide .b2 .west .d2, .mk [.place .c2 false] [
      (.place .c2 false, .place .a1 false, .mk [.place .b3 false, .place .a3 false] []),
      (.place .c2 true, .place .a1 false, .mk [.place .b3 false, .place .a3 false] [])
    ]),
    (.place .b1 false, .slide .b2 .south .d2, .mk [.place .b3 false] [
      (.place .b3 false, .place .a1 false, .mk [.place .c1 false, .place .c2 false] []),
      (.place .b3 true, .place .a1 false, .mk [.place .c1 false, .place .c2 false] [])
    ]),
    (.place .b3 false, .slide .b2 .north .d2, .mk [.place .b1 false] [
      (.place .b1 false, .place .a3 false, .mk [.place .c3 false, .place .c2 false] []),
      (.place .b1 true, .place .a3 false, .mk [.place .c3 false, .place .c2 false] [])
    ]),
    (.place .c2 false, .slide .b2 .east .d2, .mk [.place .a2 false] [
      (.place .a2 false, .place .c1 false, .mk [.place .c3 false, .place .b3 false] []),
      (.place .a2 true, .place .c1 false, .mk [.place .c3 false, .place .b3 false] [])
    ]),
    (.place .a1 true, .place .c3 false, .mk [] [
      (.place .a3 false, .place .c2 false, .mk [.place .a2 false, .place .c1 false] []),
      (.place .c1 false, .place .b3 false, .mk [.place .a2 false, .place .a3 false] []),
      (.place .a2 false, .place .b3 false, .mk [.place .b1 false, .place .a3 false] []),
      (.place .b1 false, .place .b3 false, .mk [.place .a2 false, .place .a3 false] []),
      (.place .b3 false, .place .c2 false, .mk [.place .c1 false, .place .a2 false] []),
      (.place .c2 false, .place .b3 false, .mk [.place .a2 false, .place .a3 false,
        .place .b1 false] []),
      (.slide .a1 .north .d1, .place .b3 false, .mk [.place .a3 false, .place .b1 false] []),
      (.slide .a1 .east .d1, .place .b3 false, .mk [.place .a3 false, .place .a2 false] []),
      (.place .a3 true, .place .c2 false, .mk [.place .a2 false, .place .c1 false] []),
      (.place .c1 true, .place .b3 false, .mk [.place .a2 false, .place .a3 false] []),
      (.place .a2 true, .place .b3 false, .mk [.place .b1 false, .place .a3 false] []),
      (.place .b1 true, .place .b3 false, .mk [.place .a2 false, .place .a3 false] []),
      (.place .b3 true, .place .c2 false, .mk [.place .c1 false, .place .a2 false] []),
      (.place .c2 true, .place .b3 false, .mk [.place .a2 false, .place .a3 false,
        .place .b1 false] [])
    ]),
    (.place .a3 true, .place .c1 false, .mk [] [
      (.place .a1 false, .place .c2 false, .mk [.place .a2 false, .place .c3 false] []),
      (.place .c3 false, .place .b1 false, .mk [.place .a2 false, .place .a1 false] []),
      (.place .a2 false, .place .b1 false, .mk [.place .b3 false, .place .a1 false] []),
      (.place .b1 false, .place .c2 false, .mk [.place .c3 false, .place .a2 false] []),
      (.place .b3 false, .place .b1 false, .mk [.place .a2 false, .place .a1 false] []),
      (.place .c2 false, .place .b1 false, .mk [.place .a2 false, .place .a1 false,
        .place .b3 false] []),
      (.slide .a3 .south .d1, .place .b1 false, .mk [.place .b3 false, .place .a1 false] []),
      (.slide .a3 .east .d1, .place .b1 false, .mk [.place .a2 false, .place .a1 false] []),
      (.place .a1 true, .place .c2 false, .mk [.place .a2 false, .place .c3 false] []),
      (.place .c3 true, .place .b1 false, .mk [.place .a2 false, .place .a1 false] []),
      (.place .a2 true, .place .b1 false, .mk [.place .b3 false, .place .a1 false] []),
      (.place .b1 true, .place .c2 false, .mk [.place .c3 false, .place .a2 false] []),
      (.place .b3 true, .place .b1 false, .mk [.place .a2 false, .place .a1 false] []),
      (.place .c2 true, .place .b1 false, .mk [.place .a2 false, .place .a1 false,
        .place .b3 false] [])
    ]),
    (.place .c1 true, .place .a3 false, .mk [] [
      (.place .a1 false, .place .b3 false, .mk [.place .b1 false, .place .c3 false] []),
      (.place .c3 false, .place .a2 false, .mk [.place .b1 false, .place .a1 false] []),
      (.place .a2 false, .place .b3 false, .mk [.place .c3 false, .place .b1 false] []),
      (.place .b1 false, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .b3 false, .place .a2 false, .mk [.place .b1 false, .place .a1 false,
        .place .c2 false] []),
      (.place .c2 false, .place .a2 false, .mk [.place .b1 false, .place .a1 false] []),
      (.slide .c1 .north .d1, .place .a2 false, .mk [.place .b1 false, .place .a1 false] []),
      (.slide .c1 .west .d1, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .a1 true, .place .b3 false, .mk [.place .b1 false, .place .c3 false] []),
      (.place .c3 true, .place .a2 false, .mk [.place .b1 false, .place .a1 false] []),
      (.place .a2 true, .place .b3 false, .mk [.place .c3 false, .place .b1 false] []),
      (.place .b1 true, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .b3 true, .place .a2 false, .mk [.place .b1 false, .place .a1 false,
        .place .c2 false] []),
      (.place .c2 true, .place .a2 false, .mk [.place .b1 false, .place .a1 false] [])
    ]),
    (.place .c3 true, .place .a1 false, .mk [] [
      (.place .a3 false, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .c1 false, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.place .a2 false, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
      (.place .b1 false, .place .a2 false, .mk [.place .b3 false, .place .a3 false,
        .place .c2 false] []),
      (.place .b3 false, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c2 false, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.slide .c3 .south .d1, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.slide .c3 .west .d1, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .a3 true, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .c1 true, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.place .a2 true, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
      (.place .b1 true, .place .a2 false, .mk [.place .b3 false, .place .a3 false,
        .place .c2 false] []),
      (.place .b3 true, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c2 true, .place .a2 false, .mk [.place .b3 false, .place .a3 false] [])
    ]),
    (.place .a2 true, .place .c1 false, .mk [] [
      (.place .a1 false, .place .c2 false, .mk [.place .c3 false, .place .b3 false] []),
      (.place .a3 false, .place .b1 false, .mk [.place .b3 false, .place .a1 false] []),
      (.place .c3 false, .place .b1 false, .mk [.place .b3 false, .place .a1 false] []),
      (.place .b1 false, .slide .b2 .south .d2, .mk [.place .b3 false, .place .a1 false] []),
      (.place .b3 false, .place .b1 false, .mk [.slide .b2 .north .d2, .place .a1 false] []),
      (.place .c2 false, .place .b1 false, .mk [.place .b3 false, .place .a1 false] []),
      (.slide .a2 .north .d1, .place .b1 false, .mk [.place .a2 false, .place .a1 false] []),
      (.slide .a2 .south .d1, .place .b3 false, .mk [.place .b1 false, .place .c2 false] []),
      (.slide .a2 .east .d1, .place .a3 false, .mk [] [
        (.place .a1 false, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .c3 false, .place .a1 false, .mk [.place .b1 false, .place .a2 false] []),
        (.place .a2 false, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .b1 false, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .b3 false, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.place .c2 false, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.slide .b2 .north .d1, .place .a1 false, .mk [.place .a2 false,
          .place .b1 false] []),
        (.slide .b2 .north .d2, .place .a1 false, .mk [.place .a2 false,
          .place .b1 false] []),
        (.slide .b2 .north .d3, .place .a1 false, .mk [.place .a2 false,
          .place .b1 false] []),
        (.slide .b2 .south .d1, .place .c3 false, .mk [.place .b3 false,
          .place .c2 false] []),
        (.slide .b2 .south .d2, .place .c3 false, .mk [.place .b3 false,
          .place .c2 false] []),
        (.slide .b2 .south .d3, .place .c3 false, .mk [.place .b3 false,
          .place .c2 false] []),
        (.slide .b2 .east .d1, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.slide .b2 .east .d2, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.slide .b2 .east .d3, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.slide .b2 .west .d1, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.slide .b2 .west .d2, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.slide .b2 .west .d3, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .a1 true, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .c3 true, .place .a1 false, .mk [.place .b1 false, .place .a2 false] []),
        (.place .a2 true, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .b1 true, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .b3 true, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.place .c2 true, .place .a1 false, .mk [.place .a2 false, .place .b1 false] [])
      ]),
      (.place .a1 true, .place .c2 false, .mk [.place .c3 false, .place .b3 false] []),
      (.place .a3 true, .place .b1 false, .mk [.place .b3 false, .place .a1 false] []),
      (.place .c3 true, .place .b1 false, .mk [.place .b3 false, .place .a1 false] []),
      (.place .b1 true, .place .c3 false, .mk [.place .c2 false, .slide .b2 .east .d1] [
        (.slide .b1 .east .d1, .place .b3 false, .mk [.place .a3 false, .place .b1 false] []),
        (.place .c2 true, .place .b3 false, .mk [.place .a3 false, .place .a1 false,
          .place .a2 false, .place .c2 false] [])
      ]),
      (.place .b3 true, .place .a1 false, .mk [.place .b1 false, .slide .b2 .south .d1] [
        (.slide .a2 .south .d1, .place .c2 false, .mk [.place .c3 false,
          .place .a2 false] []),
        (.place .b1 true, .place .c2 false, .mk [.place .c3 false, .place .a3 false,
          .place .b1 false, .place .b3 false] [])
      ]),
      (.place .c2 true, .place .b1 false, .mk [.place .b3 false, .place .a1 false] [])
    ]),
    (.place .b1 true, .place .a3 false, .mk [] [
      (.place .a1 false, .place .b3 false, .mk [.place .c3 false, .place .c2 false] []),
      (.place .c1 false, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .c3 false, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .a2 false, .slide .b2 .west .d2, .mk [.place .c2 false, .place .a1 false] []),
      (.place .b3 false, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .c2 false, .place .a2 false, .mk [.slide .b2 .east .d2, .place .a1 false] []),
      (.slide .b1 .north .d1, .place .c1 false, .mk [] [
        (.place .a1 false, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .c3 false, .place .a1 false, .mk [.place .b1 false, .place .a2 false] []),
        (.place .a2 false, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .b1 false, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .b3 false, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.place .c2 false, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.slide .b2 .north .d1, .place .a1 false, .mk [.place .a2 false,
          .place .b1 false] []),
        (.slide .b2 .north .d2, .place .a1 false, .mk [.place .a2 false,
          .place .b1 false] []),
        (.slide .b2 .north .d3, .place .a1 false, .mk [.place .a2 false,
          .place .b1 false] []),
        (.slide .b2 .south .d1, .place .c3 false, .mk [.place .b3 false,
          .place .c2 false] []),
        (.slide .b2 .south .d2, .place .c3 false, .mk [.place .b3 false,
          .place .c2 false] []),
        (.slide .b2 .south .d3, .place .c3 false, .mk [.place .b3 false,
          .place .c2 false] []),
        (.slide .b2 .east .d1, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.slide .b2 .east .d2, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.slide .b2 .east .d3, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.slide .b2 .west .d1, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.slide .b2 .west .d2, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.slide .b2 .west .d3, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .a1 true, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .c3 true, .place .a1 false, .mk [.place .b1 false, .place .a2 false] []),
        (.place .a2 true, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .b1 true, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
        (.place .b3 true, .place .a1 false, .mk [.place .a2 false, .place .b1 false] []),
        (.place .c2 true, .place .a1 false, .mk [.place .a2 false, .place .b1 false] [])
      ]),
      (.slide .b1 .east .d1, .place .a2 false, .mk [.place .b1 false, .place .a1 false] []),
      (.slide .b1 .west .d1, .place .b3 false, .mk [.place .c3 false, .place .b1 false] []),
      (.place .a1 true, .place .b3 false, .mk [.place .c3 false, .place .c2 false] []),
      (.place .c1 true, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .c3 true, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .a2 true, .place .c3 false, .mk [.place .b3 false, .slide .b2 .north .d1] [
        (.slide .a2 .north .d1, .place .c2 false, .mk [.place .c1 false,
          .place .a2 false] []),
        (.place .b3 true, .place .c2 false, .mk [.place .c1 false, .place .a1 false,
          .place .b1 false, .place .b3 false] [])
      ]),
      (.place .b3 true, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .c2 true, .place .a1 false, .mk [.place .a2 false, .slide .b2 .west .d1] [
        (.slide .b1 .west .d1, .place .b3 false, .mk [.place .c3 false, .place .b1 false] []),
        (.place .a2 true, .place .b3 false, .mk [.place .c3 false, .place .c1 false,
          .place .a2 false, .place .c2 false] [])
      ])
    ]),
    (.place .b3 true, .place .a1 false, .mk [] [
      (.place .a3 false, .place .b1 false, .mk [.place .c2 false, .place .c1 false] []),
      (.place .c1 false, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c3 false, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .a2 false, .slide .b2 .west .d2, .mk [.place .c2 false, .place .a3 false] []),
      (.place .b1 false, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c2 false, .place .a2 false, .mk [.slide .b2 .east .d2, .place .a3 false] []),
      (.slide .b3 .south .d1, .place .c3 false, .mk [] [
        (.place .a3 false, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .c1 false, .place .a3 false, .mk [.place .b3 false, .place .a2 false] []),
        (.place .a2 false, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .b1 false, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.place .b3 false, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .c2 false, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.slide .b2 .north .d1, .place .c1 false, .mk [.place .b1 false,
          .place .c2 false] []),
        (.slide .b2 .north .d2, .place .c1 false, .mk [.place .b1 false,
          .place .c2 false] []),
        (.slide .b2 .north .d3, .place .c1 false, .mk [.place .b1 false,
          .place .c2 false] []),
        (.slide .b2 .south .d1, .place .a3 false, .mk [.place .a2 false,
          .place .b3 false] []),
        (.slide .b2 .south .d2, .place .a3 false, .mk [.place .a2 false,
          .place .b3 false] []),
        (.slide .b2 .south .d3, .place .a3 false, .mk [.place .a2 false,
          .place .b3 false] []),
        (.slide .b2 .east .d1, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.slide .b2 .east .d2, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.slide .b2 .east .d3, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.slide .b2 .west .d1, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.slide .b2 .west .d2, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.slide .b2 .west .d3, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .a3 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .c1 true, .place .a3 false, .mk [.place .b3 false, .place .a2 false] []),
        (.place .a2 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .b1 true, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.place .b3 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .c2 true, .place .a3 false, .mk [.place .a2 false, .place .b3 false] [])
      ]),
      (.slide .b3 .east .d1, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.slide .b3 .west .d1, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .a3 true, .place .b1 false, .mk [.place .c2 false, .place .c1 false] []),
      (.place .c1 true, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c3 true, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .a2 true, .place .c1 false, .mk [.place .b1 false, .slide .b2 .south .d1] [
        (.slide .a2 .south .d1, .place .c2 false, .mk [.place .c3 false,
          .place .a2 false] []),
        (.place .b1 true, .place .c2 false, .mk [.place .c3 false, .place .a3 false,
          .place .b1 false, .place .b3 false] [])
      ]),
      (.place .b1 true, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c2 true, .place .a3 false, .mk [.place .a2 false, .slide .b2 .west .d1] [
        (.slide .b3 .west .d1, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
        (.place .a2 true, .place .b1 false, .mk [.place .c3 false, .place .c1 false,
          .place .a2 false, .place .c2 false] [])
      ])
    ]),
    (.place .c2 true, .place .a1 false, .mk [] [
      (.place .a3 false, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .c1 false, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.place .c3 false, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.place .a2 false, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
      (.place .b1 false, .slide .b2 .south .d2, .mk [.place .c1 false, .place .b3 false] []),
      (.place .b3 false, .place .a2 false, .mk [.slide .b2 .north .d2, .place .a3 false] []),
      (.slide .c2 .north .d1, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.slide .c2 .south .d1, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.slide .c2 .west .d1, .place .c3 false, .mk [] [
        (.place .a3 false, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .c1 false, .place .a3 false, .mk [.place .b3 false, .place .a2 false] []),
        (.place .a2 false, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .b1 false, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.place .b3 false, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .c2 false, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.slide .b2 .north .d1, .place .c1 false, .mk [.place .b1 false,
          .place .c2 false] []),
        (.slide .b2 .north .d2, .place .c1 false, .mk [.place .b1 false,
          .place .c2 false] []),
        (.slide .b2 .north .d3, .place .c1 false, .mk [.place .b1 false,
          .place .c2 false] []),
        (.slide .b2 .south .d1, .place .a3 false, .mk [.place .a2 false,
          .place .b3 false] []),
        (.slide .b2 .south .d2, .place .a3 false, .mk [.place .a2 false,
          .place .b3 false] []),
        (.slide .b2 .south .d3, .place .a3 false, .mk [.place .a2 false,
          .place .b3 false] []),
        (.slide .b2 .east .d1, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.slide .b2 .east .d2, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.slide .b2 .east .d3, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.slide .b2 .west .d1, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.slide .b2 .west .d2, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.slide .b2 .west .d3, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .a3 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .c1 true, .place .a3 false, .mk [.place .b3 false, .place .a2 false] []),
        (.place .a2 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .b1 true, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
        (.place .b3 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
        (.place .c2 true, .place .a3 false, .mk [.place .a2 false, .place .b3 false] [])
      ]),
      (.place .a3 true, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .c1 true, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.place .c3 true, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.place .a2 true, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
      (.place .b1 true, .place .a3 false, .mk [.place .a2 false, .slide .b2 .west .d1] [
        (.slide .b1 .west .d1, .place .b3 false, .mk [.place .c3 false, .place .b1 false] []),
        (.place .a2 true, .place .b3 false, .mk [.place .c3 false, .place .c1 false,
          .place .a2 false, .place .c2 false] [])
      ]),
      (.place .b3 true, .place .a3 false, .mk [.place .a2 false, .slide .b2 .west .d1] [
        (.slide .b3 .west .d1, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
        (.place .a2 true, .place .b1 false, .mk [.place .c3 false, .place .c1 false,
          .place .a2 false, .place .c2 false] [])
      ])
    ])
  ]),
  (.place .c2 true, .place .c3 false, .mk [.place .b3 false, .place .c2 false] [
    (.place .b3 false, .place .a3 false, .mk [.place .c1 false, .place .a1 false,
      .place .b1 false, .place .b3 false] []),
    (.slide .b1 .north .d1, .place .a3 false, .mk [.place .b3 false, .place .a1 false] []),
    (.slide .c2 .west .d1, .place .a3 false, .mk [.place .b3 false, .place .a1 false] []),
    (.place .b3 true, .place .a3 false, .mk [.place .c1 false, .place .a1 false,
      .place .b1 false, .place .b3 false] [])
  ])
]

/-- **Game 4 Forced Win** (`arXiv:2509.05844v1`, Section 4, p. 7, lines 700–741):
From Game 4 (Black at $b1$, White at $a2, b2$), White forces a win within $5$ Black–White rounds
($10$ plies). -/
theorem game4_forcesWhiteWin3 : ForcesWhiteWin3 5 game4Board :=
  verifyBlackNode_sound 5 game4Strategy game4Board (by decide)

/-! ## Unified Forced-Win Theorem for All 7 Canonical Games -/

/-- Every one of the 7 canonical games (`game1Board`, `game2Board`, `game3Board`, `game4Board`,
`gameABoard`, `gameBBoard`, `gameCBoard`) admits a forced win for White within at most $6$
Black–White rounds ($12$ plies). -/
theorem sevenCanonicalGames_forcesWhiteWin3 (g : Board3) (hg : g ∈ sevenCanonicalGames) :
    ForcesWhiteWin3 6 g := by
  rw [mem_sevenCanonicalGames] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact game1_forcesWhiteWin3.mono (by decide)
  · exact game2_forcesWhiteWin3.mono (by decide)
  · exact game3_forcesWhiteWin3.mono (by decide)
  · exact game4_forcesWhiteWin3.mono (by decide)
  · exact gameA_forcesWhiteWin3
  · exact gameB_forcesWhiteWin3.mono (by decide)
  · exact gameC_forcesWhiteWin3

/-! ## $D_4$ Symmetry Equivariance and Theorem 3 -/

/-- A board position `b : Board3` is $D_4$-equivalent to a position with a forced White win within
`k` rounds if there exist a symmetry `s : BoardSym` and a board `g : Board3` such that
`s.applyBoard g = b` and `ForcesWhiteWin3 k g`. -/
def ForcesWhiteWinUpToSym3 (k : ℕ) (b : Board3) : Prop :=
  ∃ g : Board3, ∃ s : BoardSym, s.applyBoard g = b ∧ ForcesWhiteWin3 k g

/-- **Theorem 3** (Marrow `arXiv:2509.05844v1`, Section 4, p. 3, lines 261–263):
*"On a $3\times 3$ board, White has a forced win from any initial position."*

For every pair of distinct starting squares `(qB, qW)` on the $3 \times 3$ board (representing any
initial position after the two opening stones—one Black flat stone at `qB` and one White flat
stone at `qW`—have been placed), there exists a legal Turn-2 White flat-stone placement `qW2` such
that the resulting 3-stone board is $D_4$-symmetric to one of the 7 canonical games (`game1Board`
through `game4Board` or `gameABoard` through `gameCBoard`) and has a forced White win within at
most $6$ Black–White rounds ($12$ plies). -/
theorem white_forced_win_from_any_initial_position (qB qW : Sq3) (hne : qB ≠ qW) :
    let b₀ := mkInitialBoard3 qB [qW]
    ∃ qW2 : Sq3,
      isLegalMove3 b₀ .white (.place qW2 false) = true ∧
      ForcesWhiteWinUpToSym3 6 (applyMove3 b₀ .white (.place qW2 false)) := by
  intro b₀
  rcases initialPosition_reduces_to_sevenCanonicalGames qB qW hne with
    ⟨qW2, hleg, g, hg, s, hs⟩
  exact ⟨qW2, hleg, g, s, hs, sevenCanonicalGames_forcesWhiteWin3 g hg⟩

end Papers.arxiv_2509_05844
