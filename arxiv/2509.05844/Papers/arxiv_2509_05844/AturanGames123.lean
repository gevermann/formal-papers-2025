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

public import Papers.arxiv_2509_05844.AppendixSolutions

/-!
# Section 4 Aturan Opening Solutions: Games 1, 2, and 3

This module formalizes the winning strategy trees and forced-win theorems for the first three
discarded Aturan-start cases (Games 1, 2, and 3) from Section 4 of Joseph E. Marrow,
*"The $3\times 3$ Solution to the Game of Tak"* (`arXiv:2509.05844v1`, Section 4, pp. 4–7):

* **Game 1** (`game1_forcesWhiteWin3`, lines 270–287 & 358–445): Black at $b1$, White at $a1, a2$.
  White forces a win within $5$ Black–White rounds ($10$ plies).
* **Game 2** (`game2_forcesWhiteWin3`, lines 289–308 & 566–650): Black at $b2$, White at $a3, b3$.
  White forces a win within $5$ Black–White rounds ($10$ plies).
* **Game 3** (`game3_forcesWhiteWin3`, lines 312–329 & 654–694): Black at $b1$, White at $b3, c3$.
  White forces a win within $5$ Black–White rounds ($10$ plies).
-/

@[expose] public section

namespace Papers.arxiv_2509_05844

/-! ## Section 4 Game 1 Strategy and Forced Win -/

/-- Winning strategy tree for White in **Game 1** (`1. a1 b1, 2. a2`; Section 4, lines 358–445). -/
def game1Strategy : BlackNodeStrategy :=
  .mk [.place .a3 false] [
  (.place .a3 false, .place .b3 false, .mk [.slide .b3 .west .d1, .place .a3 false] [
    (.slide .a3 .south .d1, .place .a3 false, .mk [.place .c3 false, .place .b2 false] [
      (.place .c3 false, .slide .a1 .north .d1, .mk [.place .a1 false, .slide .a2 .south .d2,
        .slide .a2 .east .d12] []),
      (.slide .a2 .north .d2, .slide .b3 .west .d1, .mk [.place .a2 false,
        .slide .a3 .south .d2, .slide .a3 .south .d12, .slide .a3 .east .d12] []),
      (.place .c3 true, .slide .a1 .north .d1, .mk [.place .a1 false, .slide .a2 .south .d2,
        .slide .a2 .east .d12] [])
    ]),
    (.slide .b1 .west .d1, .place .b2 false, .mk [.place .c3 false, .place .b1 false,
      .place .c2 false] [])
  ]),
  (.slide .b1 .west .d1, .slide .a2 .south .d1, .mk [] [
    (.place .b2 false, .place .c3 false, .mk [] [
      (.place .a3 false, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .c1 false, .place .a3 false, .mk [.place .b3 false, .place .a2 false] []),
      (.place .a2 false, .slide .a1 .north .d12, .mk [.place .b3 false, .place .a1 false] []),
      (.place .b1 false, .slide .a1 .east .d12, .mk [.place .c2 false, .place .a1 false] []),
      (.place .b3 false, .slide .a1 .east .d12, .mk [.place .c2 false, .place .a1 false] []),
      (.place .c2 false, .slide .a1 .north .d12, .mk [.place .b3 false, .place .a1 false] []),
      (.slide .b2 .north .d1, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.slide .b2 .south .d1, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
      (.slide .b2 .east .d1, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
      (.slide .b2 .west .d1, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .a3 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .c1 true, .place .a3 false, .mk [.place .b3 false, .place .a2 false] []),
      (.place .a2 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .b1 true, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
      (.place .b3 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .c2 true, .place .a3 false, .mk [.place .a2 false, .place .b3 false] [])
    ]),
    (.place .a3 false, .place .b2 false, .mk [] [
      (.place .c1 false, .slide .a1 .north .d12, .mk [.place .b1 false, .place .a1 false] []),
      (.place .c3 false, .slide .a1 .north .d12, .mk [.place .b1 false, .place .a1 false] []),
      (.place .a2 false, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .b1 false, .slide .a1 .north .d12, .mk [.place .c2 false, .place .a1 false] []),
      (.place .b3 false, .slide .a1 .north .d12, .mk [.place .b1 false, .place .a1 false,
        .place .c2 false] []),
      (.place .c2 false, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.slide .a3 .south .d1, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
      (.slide .a3 .east .d1, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c1 true, .slide .a1 .north .d12, .mk [.place .b1 false, .place .a1 false] []),
      (.place .c3 true, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .a2 true, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .b1 true, .slide .a1 .north .d12, .mk [.place .c2 false, .place .a1 false] []),
      (.place .b3 true, .place .b1 false, .mk [.place .c2 false, .place .c1 false] []),
      (.place .c2 true, .place .b1 false, .mk [.place .b3 false, .place .c1 false] [])
    ]),
    (.place .c1 false, .place .b2 false, .mk [] [
      (.place .a3 false, .slide .a1 .north .d12, .mk [.place .b1 false, .place .a1 false] []),
      (.place .c3 false, .slide .a1 .east .d12, .mk [.place .a2 false, .place .a1 false] []),
      (.place .a2 false, .slide .a1 .north .d2, .mk [.place .b3 false, .place .a3 false] []),
      (.place .b1 false, .place .a2 false, .mk [.place .b3 false, .place .a3 false,
        .place .c2 false] []),
      (.place .b3 false, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c2 false, .slide .a1 .east .d12, .mk [.place .a2 false, .place .a1 false,
        .place .b3 false] []),
      (.slide .c1 .north .d1, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.slide .c1 .west .d1, .place .a2 false, .mk [.place .b3 false, .place .a3 false,
        .place .c2 false] []),
      (.place .a3 true, .slide .a1 .east .d12, .mk [.place .a2 false, .place .a1 false] []),
      (.place .c3 true, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.place .a2 true, .slide .a1 .east .d12, .mk [.place .b3 false, .place .a1 false] []),
      (.place .b1 true, .place .a2 false, .mk [.place .b3 false, .place .a3 false,
        .place .c2 false] []),
      (.place .b3 true, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c2 true, .place .a2 false, .mk [.place .b3 false, .place .a3 false] [])
    ]),
    (.place .c3 false, .place .b2 false, .mk [] [
      (.place .a3 false, .slide .a1 .north .d12, .mk [.place .b1 false, .place .a1 false] []),
      (.place .c1 false, .slide .a1 .east .d12, .mk [.place .a2 false, .place .a1 false] []),
      (.place .a2 false, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
      (.place .b1 false, .place .a2 false, .mk [.place .b3 false, .place .a3 false,
        .place .c2 false] []),
      (.place .b3 false, .slide .a1 .north .d12, .mk [.place .b1 false, .place .a1 false,
        .place .c2 false] []),
      (.place .c2 false, .slide .a1 .east .d12, .mk [.place .a2 false, .place .a1 false,
        .place .b3 false] []),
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
    (.place .a2 false, .slide .a1 .north .d2, .mk [.place .a3 false] [
      (.place .a3 false, .place .c1 false, .mk [.place .b1 false] [
        (.place .b1 false, .place .b2 false, .mk [.place .b3 false, .place .c2 false,
          .slide .b2 .south .d1, .place .b1 false] []),
        (.place .b1 true, .place .c2 false, .mk [.place .c3 false, .place .b2 false] [])
      ]),
      (.place .a3 true, .place .b2 false, .mk [.place .b3 false, .place .c2 false] [
        (.slide .a3 .south .d1, .place .b1 false, .mk [.place .c1 false, .place .b3 false] [])
      ])
    ]),
    (.place .b1 false, .slide .a1 .east .d2, .mk [.place .c1 false] [
      (.place .c1 false, .place .a3 false, .mk [.place .a2 false] [
        (.place .a2 false, .place .b2 false, .mk [.place .b3 false, .place .c2 false,
          .place .a2 false, .slide .b2 .west .d1] []),
        (.place .a2 true, .place .b3 false, .mk [.place .c3 false, .place .b2 false] [])
      ]),
      (.place .c1 true, .place .b2 false, .mk [.place .b3 false, .place .c2 false] [
        (.slide .c1 .west .d1, .place .a2 false, .mk [.place .b3 false, .place .a3 false,
          .place .c2 false] [])
      ])
    ]),
    (.place .b3 false, .place .c2 false, .mk [] [
      (.place .b2 false, .slide .a1 .east .d12, .mk [.place .c3 false, .place .a1 false] []),
      (.place .a3 false, .slide .a1 .north .d12, .mk [.place .a1 false, .place .b2 false] []),
      (.place .c1 false, .place .a2 false, .mk [.place .a3 false, .place .b2 false] []),
      (.place .c3 false, .slide .a1 .north .d12, .mk [.place .a1 false, .place .b2 false] []),
      (.place .a2 false, .place .c1 false, .mk [.place .c3 false, .place .b1 false] []),
      (.place .b1 false, .slide .a1 .east .d2, .mk [.place .c1 false, .place .b2 false] []),
      (.slide .b3 .south .d1, .place .c1 false, .mk [.place .c3 false, .place .b1 false] []),
      (.slide .b3 .east .d1, .place .a2 false, .mk [.place .a3 false, .place .b2 false] []),
      (.slide .b3 .west .d1, .place .b2 false, .mk [.place .a2 false, .place .b1 false] []),
      (.place .b2 true, .place .c1 false, .mk [.place .c3 false, .place .b1 false] []),
      (.place .a3 true, .place .c1 false, .mk [.place .c3 false, .place .b1 false] []),
      (.place .c1 true, .place .a2 false, .mk [.place .a3 false, .place .b2 false] []),
      (.place .c3 true, .place .a2 false, .mk [.place .a3 false, .place .b2 false] []),
      (.place .a2 true, .place .c1 false, .mk [.place .c3 false, .place .b1 false] []),
      (.place .b1 true, .place .a2 false, .mk [.place .a3 false, .place .b2 false] [])
    ]),
    (.place .c2 false, .place .b3 false, .mk [] [
      (.place .b2 false, .slide .a1 .north .d12, .mk [.place .c3 false, .place .a1 false] []),
      (.place .a3 false, .place .b1 false, .mk [.place .c1 false, .place .b2 false] []),
      (.place .c1 false, .slide .a1 .east .d12, .mk [.place .a1 false, .place .b2 false] []),
      (.place .c3 false, .slide .a1 .east .d12, .mk [.place .a1 false, .place .b2 false] []),
      (.place .a2 false, .slide .a1 .north .d2, .mk [.place .a3 false, .place .b2 false] []),
      (.place .b1 false, .place .a3 false, .mk [.place .c3 false, .place .a2 false] []),
      (.slide .c2 .north .d1, .place .a2 false, .mk [.place .a3 false, .place .b2 false] []),
      (.slide .c2 .south .d1, .place .b2 false, .mk [.place .a2 false, .place .b1 false] []),
      (.slide .c2 .west .d1, .place .a3 false, .mk [.place .c3 false, .place .a2 false] []),
      (.place .b2 true, .place .a3 false, .mk [.place .c3 false, .place .a2 false] []),
      (.place .a3 true, .place .b1 false, .mk [.place .c1 false, .place .b2 false] []),
      (.place .c1 true, .place .a3 false, .mk [.place .c3 false, .place .a2 false] []),
      (.place .c3 true, .place .a2 false, .mk [.place .a3 false, .place .b2 false] []),
      (.place .a2 true, .place .b1 false, .mk [.place .c1 false, .place .b2 false] []),
      (.place .b1 true, .place .a3 false, .mk [.place .c3 false, .place .a2 false] [])
    ]),
    (.place .b2 true, .place .c3 false, .mk [] [
      (.place .a3 false, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .c1 false, .place .a3 false, .mk [.place .b3 false, .place .a2 false] []),
      (.place .a2 false, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .b1 false, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
      (.place .b3 false, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .c2 false, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
      (.slide .b2 .north .d1, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.slide .b2 .south .d1, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
      (.slide .b2 .east .d1, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
      (.slide .b2 .west .d1, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .a3 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .c1 true, .place .a3 false, .mk [.place .b3 false, .place .a2 false] []),
      (.place .a2 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .b1 true, .place .a3 false, .mk [.place .a2 false, .place .b3 false] []),
      (.place .b3 true, .place .c1 false, .mk [.place .b1 false, .place .c2 false] []),
      (.place .c2 true, .place .a3 false, .mk [.place .a2 false, .place .b3 false] [])
    ]),
    (.place .a3 true, .place .b2 false, .mk [] [
      (.place .c1 false, .slide .a1 .east .d12, .mk [.place .a2 false, .place .a1 false] []),
      (.place .c3 false, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .a2 false, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .b1 false, .slide .a1 .east .d2, .mk [.place .b3 false, .place .c1 false] []),
      (.place .b3 false, .place .b1 false, .mk [.place .c2 false, .place .c1 false] []),
      (.place .c2 false, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.slide .a3 .south .d1, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
      (.slide .a3 .east .d1, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c1 true, .place .b3 false, .mk [.place .a2 false, .place .b1 false] [
        (.slide .a3 .east .d1, .place .a2 false, .mk [.place .c2 false, .place .a3 false] [])
      ]),
      (.place .c3 true, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .a2 true, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .b1 true, .place .c2 false, .mk [.place .a2 false, .slide .a1 .north .d1] [
        (.slide .a3 .south .d1, .place .c1 false, .mk [.place .c3 false, .place .b3 false,
          .place .b1 false] []),
        (.slide .b1 .north .d1, .place .c1 false, .mk [.place .b1 false,
          .place .c3 false] []),
        (.place .a2 true, .place .c1 false, .mk [.place .b3 false, .place .c3 false,
          .place .b1 false] [])
      ]),
      (.place .b3 true, .place .b1 false, .mk [.place .c2 false, .place .c1 false] []),
      (.place .c2 true, .place .b1 false, .mk [.place .b3 false, .place .c1 false] [])
    ]),
    (.place .c1 true, .place .b2 false, .mk [] [
      (.place .a3 false, .slide .a1 .north .d12, .mk [.place .b1 false, .place .a1 false] []),
      (.place .c3 false, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.place .a2 false, .slide .a1 .north .d2, .mk [.place .b3 false, .place .a3 false] []),
      (.place .b1 false, .place .a2 false, .mk [.place .b3 false, .place .a3 false,
        .place .c2 false] []),
      (.place .b3 false, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c2 false, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.slide .c1 .north .d1, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.slide .c1 .west .d1, .place .a2 false, .mk [.place .b3 false, .place .a3 false,
        .place .c2 false] []),
      (.place .a3 true, .place .b3 false, .mk [.place .a2 false, .place .b1 false] [
        (.slide .a3 .east .d1, .place .a2 false, .mk [.place .c2 false, .place .a3 false] [])
      ]),
      (.place .c3 true, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
      (.place .a2 true, .place .b3 false, .mk [.place .b1 false, .slide .a1 .east .d1] [
        (.slide .a2 .east .d1, .place .a3 false, .mk [.place .a2 false, .place .c3 false] []),
        (.slide .c1 .west .d1, .place .a3 false, .mk [.place .c3 false, .place .c2 false,
          .place .a2 false] []),
        (.place .b1 true, .place .a3 false, .mk [.place .c2 false, .place .c3 false,
          .place .a2 false] [])
      ]),
      (.place .b1 true, .place .a2 false, .mk [.place .b3 false, .place .a3 false,
        .place .c2 false] []),
      (.place .b3 true, .place .a2 false, .mk [.place .c2 false, .place .a3 false] []),
      (.place .c2 true, .place .a2 false, .mk [.place .b3 false, .place .a3 false] [])
    ]),
    (.place .c3 true, .place .b2 false, .mk [] [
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
    (.place .a2 true, .slide .a1 .east .d12, .mk [.place .a1 false] [
      (.place .a1 false, .place .c3 false, .mk [.place .c2 false] [
        (.place .c2 false, .place .b3 false, .mk [.place .a3 false, .place .b2 false] []),
        (.place .c2 true, .place .b3 false, .mk [.place .a3 false, .place .b2 false] [])
      ]),
      (.slide .a2 .south .d1, .place .b2 false, .mk [.place .a2 false, .place .b3 false] [
        (.slide .a1 .east .d1, .place .c2 false, .mk [.place .c3 false, .place .a2 false] [])
      ]),
      (.place .a1 true, .place .c3 false, .mk [.place .c2 false] [
        (.place .c2 false, .place .b3 false, .mk [.place .a3 false, .place .b2 false] []),
        (.place .c2 true, .place .b3 false, .mk [.place .a3 false, .place .b2 false] [])
      ])
    ]),
    (.place .b1 true, .slide .a1 .north .d12, .mk [.place .a1 false] [
      (.place .a1 false, .place .c3 false, .mk [.place .b3 false] [
        (.place .b3 false, .place .c2 false, .mk [.place .c1 false, .place .b2 false] []),
        (.place .b3 true, .place .c2 false, .mk [.place .c1 false, .place .b2 false] [])
      ]),
      (.slide .b1 .west .d1, .place .b2 false, .mk [.place .b1 false, .place .c2 false] [
        (.slide .a1 .north .d1, .place .b3 false, .mk [.place .c3 false, .place .b1 false] [])
      ]),
      (.place .a1 true, .place .c3 false, .mk [.place .b3 false] [
        (.place .b3 false, .place .c2 false, .mk [.place .c1 false, .place .b2 false] []),
        (.place .b3 true, .place .c2 false, .mk [.place .c1 false, .place .b2 false] [])
      ])
    ]),
    (.place .b3 true, .place .a2 false, .mk [.place .a3 false] [
      (.place .a3 false, .slide .a1 .east .d12, .mk [.place .a1 false, .place .b2 false] []),
      (.slide .b3 .west .d1, .slide .a1 .east .d12, .mk [.place .a1 false,
        .place .b2 false] []),
      (.place .a3 true, .slide .a1 .east .d12, .mk [.place .a1 false, .place .b2 false] [])
    ]),
    (.place .c2 true, .place .b1 false, .mk [.place .c1 false] [
      (.place .c1 false, .slide .a1 .north .d12, .mk [.place .a1 false, .place .b2 false] []),
      (.slide .c2 .south .d1, .slide .a1 .north .d12, .mk [.place .a1 false,
        .place .b2 false] []),
      (.place .c1 true, .slide .a1 .north .d12, .mk [.place .a1 false, .place .b2 false] [])
    ])
  ]),
  (.place .a3 true, .slide .a1 .east .d1, .mk [] [
    (.place .b2 false, .place .c1 false, .mk [.slide .a2 .south .d1, .place .a1 false] [
      (.slide .b2 .south .d1, .place .c2 false, .mk [.place .c3 false, .place .b2 false] []),
      (.place .a1 true, .place .c3 false, .mk [.place .c2 false, .place .b3 false,
        .place .b2 false] [])
    ]),
    (.place .a1 false, .place .b2 false, .mk [.place .b3 false, .place .c1 false,
      .place .c2 false] []),
    (.place .c1 false, .place .b2 false, .mk [.place .b3 false, .place .c2 false] []),
    (.place .c3 false, .place .b2 false, .mk [.place .c1 false, .place .b3 false] []),
    (.place .b3 false, .place .c1 false, .mk [.place .a1 false, .place .b2 false] []),
    (.place .c2 false, .place .c1 false, .mk [.place .a1 false, .place .b2 false] [
      (.slide .c2 .south .d1, .place .b2 false, .mk [.place .b3 false, .place .c2 false] [])
    ]),
    (.slide .a3 .south .d1, .place .c3 false, .mk [.place .b3 false] [
      (.place .b2 false, .place .c1 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .a1 false, .place .b3 false, .mk [.place .a3 false, .place .b2 false] []),
      (.place .a3 false, .place .c1 false, .mk [.place .a1 false, .place .c2 false] []),
      (.place .c1 false, .place .b3 false, .mk [.place .a3 false, .place .b2 false] []),
      (.place .b3 false, .place .c1 false, .mk [.place .a1 false, .place .c2 false] []),
      (.place .c2 false, .place .b3 false, .mk [.place .a3 false, .place .b2 false] []),
      (.slide .a2 .north .d1, .place .b2 false, .mk [.place .c1 false, .place .b3 false] []),
      (.slide .a2 .north .d2, .place .b2 false, .mk [.place .b3 false, .place .c2 false] []),
      (.slide .a2 .south .d1, .place .b2 false, .mk [.place .c1 false, .place .a3 false,
        .place .b3 false] []),
      (.slide .a2 .south .d2, .place .b3 false, .mk [.place .a3 false, .place .b2 false] []),
      (.slide .a2 .east .d1, .place .a1 false, .mk [.place .c1 false, .place .a3 false] []),
      (.slide .a2 .east .d2, .place .c1 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .b2 true, .place .c1 false, .mk [.place .c2 false, .place .a1 false] []),
      (.place .a1 true, .place .b3 false, .mk [.place .a3 false, .place .b2 false] []),
      (.place .a3 true, .place .c1 false, .mk [.place .a1 false, .place .c2 false] []),
      (.place .c1 true, .place .b3 false, .mk [.place .a3 false, .place .b2 false] []),
      (.place .b3 true, .place .c1 false, .mk [.place .a1 false, .place .c2 false] []),
      (.place .c2 true, .place .b3 false, .mk [.place .a3 false, .place .b2 false] [])
    ]),
    (.slide .a3 .east .d1, .place .a1 false, .mk [.place .a3 false, .place .c1 false] []),
    (.place .b2 true, .place .c1 false, .mk [.slide .a2 .south .d1, .place .a1 false] [
      (.slide .b2 .south .d1, .place .c2 false, .mk [.place .c3 false, .place .b2 false] []),
      (.place .a1 true, .place .c3 false, .mk [.place .c2 false, .place .b3 false,
        .place .b2 false] [])
    ]),
    (.place .a1 true, .place .b2 false, .mk [.place .b3 false, .place .c1 false,
      .place .c2 false] []),
    (.place .c1 true, .place .b2 false, .mk [.place .b3 false, .place .c2 false] []),
    (.place .c3 true, .place .b2 false, .mk [.place .c1 false, .place .b3 false] []),
    (.place .b3 true, .place .c1 false, .mk [.place .a1 false, .place .b2 false] []),
    (.place .c2 true, .place .c1 false, .mk [.place .a1 false, .place .b2 false] [
      (.slide .c2 .south .d1, .place .b2 false, .mk [.place .b3 false, .place .c2 false] [])
    ])
  ])
]

/-- **Game 1 Forced Win** (`arXiv:2509.05844v1`, Section 4, p. 5, lines 358–445):
From Game 1 (Black at $b1$, White at $a1, a2$), White forces a win within $5$ Black–White rounds
($10$ plies). -/
theorem game1_forcesWhiteWin3 : ForcesWhiteWin3 5 game1Board :=
  verifyBlackNode_sound 5 game1Strategy game1Board (by decide)

/-! ## Section 4 Game 2 Strategy and Forced Win -/

/-- Winning strategy tree for White in **Game 2** (`1. a3 b2, 2. b3`; Section 4, lines 566–650). -/
def game2Strategy : BlackNodeStrategy :=
  .mk [.place .c3 false] [
  (.place .c3 false, .place .a1 false, .mk [.place .a2 false] [
    (.place .a2 false, .slide .a3 .south .d1, .mk [.slide .b3 .west .d1, .place .a3 false] [
      (.slide .b2 .west .d1, .place .b1 false, .mk [.place .c1 false, .place .b2 false] []),
      (.place .a3 true, .place .c1 false, .mk [.place .c2 false, .place .b1 false,
        .place .b2 false] [])
    ]),
    (.slide .b2 .west .d1, .place .b2 false, .mk [.place .b1 false, .place .c2 false,
      .place .a2 false, .slide .b2 .west .d1] []),
    (.place .a2 true, .place .c1 false, .mk [.place .c2 false, .place .b1 false] [
      (.slide .a2 .south .d1, .slide .b3 .east .d1, .mk [.place .b3 false,
        .place .c2 false] []),
      (.slide .b2 .south .d1, .place .b2 false, .mk [.place .a2 false, .place .c2 false,
        .place .b1 false, .place .c3 false, .slide .b2 .south .d1] [])
    ])
  ]),
  (.slide .b2 .north .d1, .place .a2 false, .mk [.place .a1 false] [
    (.place .a1 false, .place .b1 false, .mk [.slide .b1 .west .d1, .place .a1 false,
      .place .c2 false, .place .b2 false] [
      (.slide .a1 .north .d1, .place .a1 false, .mk [.place .c1 false, .place .b2 false,
        .slide .b2 .west .d1] [
        (.place .c1 false, .slide .a3 .south .d1, .mk [.place .a3 false,
          .slide .a2 .north .d2, .slide .a2 .east .d12] []),
        (.slide .a2 .south .d2, .slide .b1 .west .d1, .mk [.place .a2 false,
          .slide .a1 .north .d2, .slide .a1 .north .d12, .slide .a1 .east .d12] []),
        (.place .c1 true, .slide .a3 .south .d1, .mk [.place .a3 false,
          .slide .a2 .north .d2, .slide .a2 .east .d12] [])
      ]),
      (.slide .b3 .west .d2, .place .b2 false, .mk [.place .b3 false, .place .c1 false,
        .place .c2 false] [])
    ]),
    (.slide .b3 .west .d1, .place .b2 false, .mk [.place .c3 false, .place .a1 false,
      .place .b1 false, .place .c2 false] []),
    (.slide .b3 .west .d2, .slide .a2 .north .d1, .mk [.slide .a3 .south .d12,
      .slide .a3 .east .d12] []),
    (.place .a1 true, .place .c2 false, .mk [.place .b2 false, .place .c3 false] [
      (.place .b2 false, .slide .a2 .east .d1, .mk [.place .a2 false, .slide .a3 .south .d1,
        .place .c3 false] [
        (.slide .a1 .north .d1, .place .c1 false, .mk [.place .c3 false,
          .slide .a3 .east .d1] []),
        (.slide .b3 .south .d2, .place .c3 false, .mk [.place .b3 false,
          .place .c1 false] []),
        (.place .a2 true, .place .c1 false, .mk [.place .b1 false, .place .c3 false,
          .place .b3 false] [])
      ]),
      (.slide .a1 .north .d1, .place .c3 false, .mk [.place .c1 false, .slide .b2 .north .d1,
        .place .b2 false] [
        (.place .c1 false, .slide .a3 .east .d1, .mk [.place .a3 false,
          .slide .b3 .south .d12] []),
        (.slide .b3 .east .d2, .slide .c2 .north .d1, .mk [.place .b3 false,
          .slide .c3 .south .d12] []),
        (.place .c1 true, .slide .a3 .east .d1, .mk [.place .a3 false,
          .slide .b3 .south .d12] [])
      ]),
      (.slide .b3 .south .d2, .place .c3 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .b2 true, .place .c3 false, .mk [.place .b1 false, .place .c1 false,
        .slide .c2 .north .d1] [
        (.slide .b2 .east .d1, .slide .c3 .west .d1, .mk [.place .c3 false,
          .slide .b3 .south .d12] []),
        (.slide .b3 .east .d2, .slide .c2 .north .d1, .mk [.place .b3 false,
          .slide .c3 .south .d12] [])
      ])
    ])
  ]),
  (.place .c3 true, .slide .b3 .south .d1, .mk [] [
    (.place .a1 false, .place .b1 false, .mk [.place .a2 false, .place .b3 false] [
      (.slide .a1 .east .d1, .place .a2 false, .mk [.place .c2 false, .place .a1 false] [])
    ]),
    (.place .c1 false, .place .a2 false, .mk [.place .b1 false, .place .a1 false] []),
    (.place .a2 false, .place .b1 false, .mk [.place .b3 false, .slide .a3 .east .d1] [
      (.slide .a2 .east .d1, .place .a1 false, .mk [.place .a2 false, .place .c1 false] []),
      (.slide .c3 .west .d1, .place .a1 false, .mk [.place .c2 false, .place .c1 false,
        .place .a2 false] []),
      (.place .b3 true, .place .a1 false, .mk [.place .c2 false, .place .c1 false,
        .place .a2 false] [])
    ]),
    (.place .b1 false, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
    (.place .b3 false, .place .a2 false, .mk [.place .b1 false, .place .a1 false,
      .place .c2 false] []),
    (.place .c2 false, .place .a2 false, .mk [.place .b1 false, .place .a1 false] []),
    (.slide .c3 .south .d1, .place .a2 false, .mk [.place .b1 false, .place .a1 false] []),
    (.slide .c3 .west .d1, .place .a2 false, .mk [.place .b1 false, .place .a1 false,
      .place .c2 false] []),
    (.place .a1 true, .place .b1 false, .mk [.place .a2 false, .place .b3 false] [
      (.slide .a1 .east .d1, .place .a2 false, .mk [.place .c2 false, .place .a1 false] [])
    ]),
    (.place .c1 true, .place .a2 false, .mk [.place .b1 false, .place .a1 false] []),
    (.place .a2 true, .place .b1 false, .mk [.place .b3 false, .slide .a3 .east .d1] [
      (.slide .a2 .east .d1, .place .a1 false, .mk [.place .a2 false, .place .c1 false] []),
      (.slide .c3 .west .d1, .place .a1 false, .mk [.place .c2 false, .place .c1 false,
        .place .a2 false] []),
      (.place .b3 true, .place .a1 false, .mk [.place .c2 false, .place .c1 false,
        .place .a2 false] [])
    ]),
    (.place .b1 true, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
    (.place .b3 true, .place .a2 false, .mk [.place .b1 false, .place .a1 false,
      .place .c2 false] []),
    (.place .c2 true, .place .a2 false, .mk [.place .b1 false, .place .a1 false] [])
  ])
]

/-- **Game 2 Forced Win** (`arXiv:2509.05844v1`, Section 4, p. 6, lines 566–650):
From Game 2 (Black at $b2$, White at $a3, b3$), White forces a win within $5$ Black–White rounds
($10$ plies). -/
theorem game2_forcesWhiteWin3 : ForcesWhiteWin3 5 game2Board :=
  verifyBlackNode_sound 5 game2Strategy game2Board (by decide)

/-! ## Section 4 Game 3 Strategy and Forced Win -/

/-- Winning strategy tree for White in **Game 3** (`1. c3 b1, 2. b3`; Section 4, lines 654–694). -/
def game3Strategy : BlackNodeStrategy :=
  .mk [.place .a3 false] [
  (.place .a3 false, .place .a2 false, .mk [.slide .a2 .north .d1, .place .a3 false] [
    (.slide .a3 .east .d1, .slide .c3 .west .d1, .mk [] [
      (.place .b2 false, .place .a3 false, .mk [.place .c3 false, .place .a1 false] []),
      (.place .a1 false, .slide .b3 .south .d12, .mk [.place .c1 false, .place .a3 false,
        .place .b3 false, .place .c2 false] []),
      (.place .a3 false, .slide .b3 .south .d12, .mk [.place .c1 false, .place .b3 false] []),
      (.place .c1 false, .slide .b3 .south .d12, .mk [.place .a3 false, .place .b3 false,
        .place .c2 false] []),
      (.place .c3 false, .place .a3 false, .mk [.place .a1 false, .slide .b3 .south .d12] []),
      (.place .c2 false, .place .a3 false, .mk [.place .a1 false, .place .c3 false] []),
      (.slide .b1 .north .d1, .place .a3 false, .mk [.place .c3 false, .place .a1 false] []),
      (.slide .b1 .east .d1, .place .b2 false, .mk [.place .c3 false, .place .a1 false] []),
      (.slide .b1 .west .d1, .place .b2 false, .mk [.place .c3 false, .place .b1 false] []),
      (.place .b2 true, .place .a3 false, .mk [.place .c3 false, .place .a1 false] []),
      (.place .a1 true, .place .a3 false, .mk [.place .c3 false, .slide .b3 .south .d12] []),
      (.place .a3 true, .slide .b3 .south .d12, .mk [.place .c1 false, .place .b3 false] []),
      (.place .c1 true, .place .a3 false, .mk [.place .a1 false, .place .c3 false] []),
      (.place .c3 true, .place .a3 false, .mk [.place .a1 false, .slide .b3 .south .d12] []),
      (.place .c2 true, .place .a3 false, .mk [.place .a1 false, .place .c3 false] [])
    ])
  ]),
  (.place .a3 true, .place .b2 false, .mk [.place .a2 false, .place .a3 false] [
    (.place .a2 false, .place .c1 false, .mk [.place .c2 false, .place .a1 false,
      .place .b1 false] []),
    (.slide .a3 .east .d1, .place .c2 false, .mk [.place .c1 false, .place .a2 false] []),
    (.slide .b1 .north .d1, .slide .b3 .south .d1, .mk [] [
      (.place .a1 false, .place .c2 false, .mk [.place .a2 false, .place .c1 false] []),
      (.place .c1 false, .place .a2 false, .mk [.place .b3 false, .place .c2 false] [
        (.slide .a3 .south .d1, .place .b3 false, .mk [.place .a3 false, .place .b1 false] [])
      ]),
      (.place .a2 false, .place .c2 false, .mk [.place .c1 false, .place .b1 false] []),
      (.place .b1 false, .place .c2 false, .mk [.place .c1 false, .place .a2 false] []),
      (.place .b3 false, .place .c2 false, .mk [.place .c1 false, .place .a2 false] []),
      (.place .c2 false, .slide .b2 .east .d2, .mk [.place .c1 false, .place .a2 false] []),
      (.slide .a3 .south .d1, .place .b3 false, .mk [.place .a3 false, .place .b1 false] []),
      (.slide .a3 .east .d1, .place .c2 false, .mk [.place .c1 false, .place .a2 false] []),
      (.place .a1 true, .place .c2 false, .mk [.place .a2 false, .place .c1 false] []),
      (.place .c1 true, .place .a2 false, .mk [.place .b3 false, .place .c2 false] [
        (.slide .a3 .south .d1, .place .b3 false, .mk [.place .a3 false, .place .b1 false] [])
      ]),
      (.place .a2 true, .place .c2 false, .mk [.place .c1 false, .place .b1 false] []),
      (.place .b1 true, .place .c2 false, .mk [.place .c1 false, .place .a2 false] []),
      (.place .b3 true, .place .c2 false, .mk [.place .c1 false, .place .a2 false] []),
      (.place .c2 true, .place .b1 false, .mk [.place .b3 false, .slide .b2 .north .d2] [
        (.slide .a3 .east .d1, .place .c1 false, .mk [.place .a2 false, .place .a1 false,
          .place .c2 false] []),
        (.slide .c2 .west .d1, .place .c1 false, .mk [.place .c2 false, .place .a1 false] []),
        (.place .b3 true, .place .a1 false, .mk [.place .a2 false, .place .c1 false,
          .place .c2 false] [])
      ])
    ]),
    (.place .a2 true, .place .c1 false, .mk [.place .c2 false, .place .a1 false,
      .place .b1 false] [])
  ])
]

/-- **Game 3 Forced Win** (`arXiv:2509.05844v1`, Section 4, p. 7, lines 654–694):
From Game 3 (Black at $b1$, White at $b3, c3$), White forces a win within $5$ Black–White rounds
($10$ plies). -/
theorem game3_forcesWhiteWin3 : ForcesWhiteWin3 5 game3Board :=
  verifyBlackNode_sound 5 game3Strategy game3Board (by decide)

end Papers.arxiv_2509_05844
