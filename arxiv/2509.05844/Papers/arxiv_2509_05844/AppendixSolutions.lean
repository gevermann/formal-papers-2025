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

public import Papers.arxiv_2509_05844.Symmetry

/-!
# Strategy Certificate Verifier and Appendix Corner-Opening Solutions (Games A, B, C)

This module defines the inductive forced-win predicate `ForcesWhiteWin3`, the strategy tree
certificate carrier `BlackNodeStrategy`, the primitive-recursive verifier `verifyBlackNode` and
its soundness theorem `verifyBlackNode_sound`, and the kernel-verified winning strategies for
the three corner-opening games in the Appendix of Joseph E. Marrow, *"The $3\times 3$ Solution to
the Game of Tak"* (`arXiv:2509.05844v1`, Appendix, pp. 8–11):

* **Game B** (`gameB_forcesWhiteWin3`, lines 791–808 & 1192–1210): White forces a win within
  $4$ Black–White rounds ($8$ plies).
* **Game A** (`gameA_forcesWhiteWin3`, lines 772–789 & 838–989): White forces a win within
  $6$ Black–White rounds ($12$ plies).
* **Game C** (`gameC_forcesWhiteWin3`, lines 810–828 & 1214–1268): White forces a win within
  $6$ Black–White rounds ($12$ plies).
-/

@[expose] public section

namespace Papers.arxiv_2509_05844

/-! ## Forced-Win Predicate and Strategy Certificate Verifier -/

/-- Recursive characterization of a forced win for White within at most `k` Black–White move rounds
from a board position `b : Board3` where it is Black's turn to move (as at the start of Games 1–4
and Games A–C after White's second stone placement):
* At `0` remaining rounds, White has already won on `b` (`b.isWin .white = true`).
* At `k + 1` remaining rounds, either White has already won on `b`, or the game has not ended
  (`b.isWin .black = false` and `b.isFull = false`, ruling out a Black win or a full-board draw)
  and for every legal Black move `mb ∈ legalMoves3 b .black`, the resulting board
  `b₁ = applyMove3 b .black mb` is not a Black win and either is already a White win or is still
  not full (`b₁.isFull = false`) and admits a legal White reply `mw`
  (`isLegalMove3 b₁ .white mw = true`) from which White forces a win within `k` rounds. -/
def ForcesWhiteWin3 : ℕ → Board3 → Prop
  | 0, b => b.isWin .white = true
  | k + 1, b =>
    b.isWin .white = true ∨
    (b.isWin .black = false ∧ b.isFull = false ∧
      ∀ mb ∈ legalMoves3 b .black,
        let b₁ := applyMove3 b .black mb
        b₁.isWin .black = false ∧
        (b₁.isWin .white = true ∨
          (b₁.isFull = false ∧
            ∃ mw : Move3,
              isLegalMove3 b₁ .white mw = true ∧
              ForcesWhiteWin3 k (applyMove3 b₁ .white mw))))

/-- If White has already won on `b`, then `ForcesWhiteWin3 k b` holds for every `k`. -/
theorem ForcesWhiteWin3.of_isWin {k : ℕ} {b : Board3} (hw : b.isWin .white = true) :
    ForcesWhiteWin3 k b := by
  cases k with
  | zero => exact hw
  | succ k => exact Or.inl hw

/-- Monotonicity of `ForcesWhiteWin3` in the round bound `k`. -/
theorem ForcesWhiteWin3.mono : ∀ {k k' : ℕ} {b : Board3},
    ForcesWhiteWin3 k b → k ≤ k' → ForcesWhiteWin3 k' b
  | 0, k', _, hw, _ => ForcesWhiteWin3.of_isWin hw
  | k + 1, 0, _, _, hle => by omega
  | k + 1, k' + 1, b, h, hle => by
    rcases h with hw | ⟨hnb, hnf, hall⟩
    · exact Or.inl hw
    · refine Or.inr ⟨hnb, hnf, fun mb hmb => ?_⟩
      rcases hall mb hmb with ⟨hnb₁, hw₁ | ⟨hnf₁, mw, hmw, hwin⟩⟩
      · exact ⟨hnb₁, Or.inl hw₁⟩
      · exact ⟨hnb₁, Or.inr ⟨hnf₁, mw, hmw, hwin.mono (Nat.le_of_succ_le_succ hle)⟩⟩

/-- Compact strategy certificate tree for White starting from a Black-to-move board `b : Board3`,
mirroring the structure of the paper's move tables (Section 4, line 355, and Appendix, line 834):
* `quickWins`: candidate immediate 1-ply winning White responses covering all Black moves omitted
  from `branches` because they fail to block White's immediate threat.
* `branches`: explicit triples `(blackMove, whiteReply, childStrategy)` for Black moves requiring
  a multi-ply continuation. -/
inductive BlackNodeStrategy : Type where
  | mk (quickWins : List Move3) (branches : List (Move3 × Move3 × BlackNodeStrategy)) :
      BlackNodeStrategy
  deriving Repr, Inhabited

/-- Primitive-recursive boolean verifier checking that `s : BlackNodeStrategy` witnesses a forced
White win within `k` Black–White rounds from `b : Board3`. -/
def verifyBlackNode : ℕ → BlackNodeStrategy → Board3 → Bool
  | 0, _, b => b.isWin .white
  | k + 1, .mk quickWins branches, b =>
    b.isWin .white ||
    (!b.isWin .black && !b.isFull &&
      (legalMoves3 b .black).all (fun mb =>
        let b₁ := applyMove3 b .black mb
        !b₁.isWin .black &&
        (b₁.isWin .white ||
          (!b₁.isFull &&
            match branches.find? (fun entry => Move3.fastEq entry.1 mb) with
            | some (_, mw, child) =>
              isLegalMove3 b₁ .white mw &&
              verifyBlackNode k child (applyMove3 b₁ .white mw)
            | none =>
              quickWins.any (fun mw =>
                isLegalMove3 b₁ .white mw &&
                (applyMove3 b₁ .white mw).isWin .white)))))

/-- Soundness theorem for `verifyBlackNode`: if `verifyBlackNode k s b = true`, then White has a
forced win within `k` Black–White rounds from `b` (`ForcesWhiteWin3 k b`). -/
theorem verifyBlackNode_sound :
    ∀ (k : ℕ) (s : BlackNodeStrategy) (b : Board3),
      verifyBlackNode k s b = true → ForcesWhiteWin3 k b
  | 0, _, _, h => h
  | k + 1, .mk quickWins branches, b, h => by
    simp only [verifyBlackNode, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true] at h
    rcases h with hw | ⟨⟨hnb, hnf⟩, hall⟩
    · exact Or.inl hw
    · refine Or.inr ⟨hnb, hnf, fun mb hmb => ?_⟩
      rcases hall mb hmb with ⟨hnb₁, hw₁ | ⟨hnf₁, hbranch⟩⟩
      · exact ⟨hnb₁, Or.inl hw₁⟩
      · refine ⟨hnb₁, Or.inr ⟨hnf₁, ?_⟩⟩
        split at hbranch
        · next entry mw child _ =>
          simp only [Bool.and_eq_true] at hbranch
          exact ⟨mw, hbranch.1, verifyBlackNode_sound k child _ hbranch.2⟩
        · simp only [List.any_eq_true, Bool.and_eq_true] at hbranch
          rcases hbranch with ⟨mw, _, hleg, hwin⟩
          exact ⟨mw, hleg, ForcesWhiteWin3.of_isWin hwin⟩

/-! ## Appendix Game B Strategy and Forced Win -/

/-- Winning strategy tree for White in **Game B** (`1. a1 a3, 2. b3`; Appendix, lines 1192–1210). -/
def gameBStrategy : BlackNodeStrategy :=
  .mk [.place .c3 false] [
  (.place .c3 false, .place .b2 false, .mk [.place .b1 false, .place .c2 false] [
    (.slide .c3 .west .d1, .place .c2 false, .mk [.place .a2 false, .slide .a3 .south .d1,
      .place .c3 false] [
      (.slide .b3 .south .d2, .place .c3 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .a2 true, .place .c1 false, .mk [.place .b1 false, .place .c3 false,
        .place .b3 false] [])
    ])
  ]),
  (.place .c3 true, .place .b2 false, .mk [.place .b1 false, .place .c2 false] [
    (.slide .c3 .west .d1, .place .c2 false, .mk [.place .a2 false, .slide .a3 .south .d1,
      .place .c3 false] [
      (.slide .b3 .south .d2, .place .c3 false, .mk [.place .b3 false, .place .c1 false] []),
      (.place .a2 true, .place .c1 false, .mk [.place .b1 false, .place .c3 false,
        .place .b3 false] [])
    ])
  ])
]

/-- **Game B Forced Win** (`arXiv:2509.05844v1`, Appendix, p. 10, lines 1192–1210):
From Game B (Black at $a1$, White at $a3, b3$), White forces a win within $4$ Black–White rounds
($8$ plies). -/
theorem gameB_forcesWhiteWin3 : ForcesWhiteWin3 4 gameBBoard :=
  verifyBlackNode_sound 4 gameBStrategy gameBBoard (by decide)

/-! ## Appendix Game A Strategy and Forced Win -/

/-- Winning strategy tree for White in **Game A** (`1. a1 a2, 2. b2`; Appendix, lines 838–989). -/
def gameAStrategy : BlackNodeStrategy :=
  .mk [.place .c2 false] [
  (.place .c2 false, .place .c3 false, .mk [.place .b3 false, .slide .c3 .south .d1,
    .place .c2 false] [
    (.slide .a1 .north .d1, .place .b3 false, .mk [.place .a3 false, .place .b1 false] []),
    (.slide .c2 .west .d1, .place .b3 false, .mk [.slide .a2 .north .d1, .place .a3 false,
      .place .c2 false] [
      (.slide .b2 .north .d2, .place .c2 false, .mk [.place .c1 false, .place .b2 false] []),
      (.place .a3 true, .place .c1 false, .mk [.place .c2 false, .place .b1 false,
        .place .b2 false] [])
    ])
  ]),
  (.slide .a1 .north .d1, .place .a1 false, .mk [.place .b3 false, .place .c2 false,
    .place .a3 false] [
    (.place .a3 false, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
    (.place .c1 false, .place .b3 false, .mk [.place .b1 false, .slide .a1 .east .d1,
      .place .a3 false] [
      (.slide .a2 .east .d2, .place .a3 false, .mk [.place .a2 false, .place .c3 false] []),
      (.place .b1 true, .place .a3 false, .mk [.place .c2 false, .place .c3 false,
        .place .a2 false] [])
    ]),
    (.place .c3 false, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
    (.place .b1 false, .slide .a1 .north .d1, .mk [.place .c2 false] [
      (.place .c2 false, .place .a1 false, .mk [.place .b3 false, .place .a3 false] [
        (.slide .b1 .west .d1, .slide .a2 .south .d2, .mk [.place .b3 false,
          .place .a3 false] [])
      ]),
      (.slide .b1 .north .d1, .slide .a2 .east .d2, .mk [.place .c2 false,
        .slide .b2 .east .d3] [
        (.place .c2 true, .place .a1 false, .mk [.place .b3 false, .place .a3 false] [])
      ]),
      (.place .c2 true, .place .a1 false, .mk [.place .b3 false, .place .a3 false] [
        (.slide .b1 .west .d1, .slide .a2 .south .d2, .mk [.place .b3 false,
          .place .a3 false] [])
      ])
    ]),
    (.place .b3 false, .place .b1 false, .mk [.place .c1 false, .place .c2 false] [
      (.slide .a2 .south .d2, .slide .b1 .west .d1, .mk [.slide .a1 .north .d12,
        .slide .a1 .east .d12] [])
    ]),
    (.place .c2 false, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
    (.slide .a2 .north .d2, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
    (.slide .a2 .south .d2, .place .a2 false, .mk [.place .c2 false] [
      (.place .c2 false, .slide .a2 .south .d1, .mk [.slide .a1 .north .d12,
        .slide .a1 .east .d12] []),
      (.slide .a1 .north .d1, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
      (.slide .a1 .north .d2, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
      (.slide .a1 .north .d3, .place .a1 false, .mk [.place .b3 false, .place .c2 false,
        .place .a3 false] [
        (.place .a3 false, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
        (.place .c1 false, .place .a3 false, .mk [.slide .b2 .west .d1, .place .b3 false,
          .place .b1 false] []),
        (.place .c3 false, .place .a3 false, .mk [.slide .b2 .west .d1, .place .b3 false,
          .place .b1 false] []),
        (.place .b1 false, .slide .b2 .west .d1, .mk [.place .a3 false,
          .slide .a2 .north .d2, .slide .a2 .east .d12] []),
        (.place .b3 false, .place .b1 false, .mk [.place .c1 false, .place .c2 false] []),
        (.place .c2 false, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
        (.place .a3 true, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
        (.place .c1 true, .place .a3 false, .mk [.slide .b2 .west .d1, .place .b3 false,
          .place .b1 false] []),
        (.place .c3 true, .place .a3 false, .mk [.slide .b2 .west .d1, .place .b3 false,
          .place .b1 false] []),
        (.place .b1 true, .slide .b2 .west .d1, .mk [.place .a3 false, .slide .a2 .north .d2,
          .slide .a2 .east .d12] []),
        (.place .b3 true, .place .b1 false, .mk [.place .c1 false, .place .c2 false] []),
        (.place .c2 true, .place .b1 false, .mk [.place .c1 false, .place .b3 false] [])
      ]),
      (.place .c2 true, .slide .a2 .south .d1, .mk [.slide .a1 .north .d12,
        .slide .a1 .east .d12] [])
    ]),
    (.slide .a2 .east .d2, .place .a2 false, .mk [.place .a3 false] [
      (.place .a3 false, .place .c1 false, .mk [.place .b1 false, .place .b3 false] [
        (.place .b1 false, .slide .a1 .east .d1, .mk [.slide .a2 .south .d1,
          .place .a1 false, .place .c2 false] [
          (.slide .b2 .south .d3, .place .c2 false, .mk [.place .c3 false,
            .place .b2 false] []),
          (.place .a1 true, .place .c3 false, .mk [.place .c2 false, .place .b3 false,
            .place .b2 false] [])
        ]),
        (.slide .b2 .south .d3, .place .b2 false, .mk [.place .b3 false, .place .c2 false,
          .slide .b2 .south .d1, .place .b1 false] []),
        (.place .b1 true, .place .c3 false, .mk [.place .c2 false, .place .b3 false] [
          (.slide .b1 .east .d1, .slide .a2 .north .d1, .mk [.place .b3 false,
            .place .a2 false] []),
          (.slide .b2 .east .d3, .place .b2 false, .mk [.slide .b2 .east .d1,
            .place .b1 false, .place .b3 false, .place .c2 false] [])
        ])
      ]),
      (.slide .b2 .west .d1, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
      (.slide .b2 .west .d2, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
      (.slide .b2 .west .d3, .place .b2 false, .mk [.place .b3 false, .place .c2 false,
        .place .a3 false] [
        (.place .a3 false, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
        (.place .c1 false, .place .a3 false, .mk [.slide .b2 .west .d1, .place .b3 false,
          .place .b1 false] []),
        (.place .c3 false, .place .a3 false, .mk [.slide .b2 .west .d1, .place .b3 false,
          .place .b1 false] []),
        (.place .b1 false, .slide .b2 .west .d1, .mk [.place .a3 false,
          .slide .a2 .north .d2, .slide .a2 .east .d12] []),
        (.place .b3 false, .place .b1 false, .mk [.place .c1 false, .place .c2 false] []),
        (.place .c2 false, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
        (.place .a3 true, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
        (.place .c1 true, .place .a3 false, .mk [.slide .b2 .west .d1, .place .b3 false,
          .place .b1 false] []),
        (.place .c3 true, .place .a3 false, .mk [.slide .b2 .west .d1, .place .b3 false,
          .place .b1 false] []),
        (.place .b1 true, .slide .b2 .west .d1, .mk [.place .a3 false, .slide .a2 .north .d2,
          .slide .a2 .east .d12] []),
        (.place .b3 true, .place .b1 false, .mk [.place .c1 false, .place .c2 false] []),
        (.place .c2 true, .place .b1 false, .mk [.place .c1 false, .place .b3 false] [])
      ]),
      (.place .a3 true, .place .c2 false, .mk [.place .a3 false, .place .b2 false,
        .place .b3 false, .place .b1 false] [
        (.place .c1 false, .slide .a2 .east .d1, .mk [.place .a2 false, .place .b1 false] [
          (.slide .c1 .north .d1, .place .b1 false, .mk [.place .b3 false,
            .place .c1 false] [])
        ]),
        (.place .c3 false, .place .c1 false, .mk [.place .b3 false, .place .b1 false,
          .place .b2 false] []),
        (.place .b1 false, .slide .a1 .east .d1, .mk [.slide .b1 .north .d1,
          .place .b2 false, .place .c1 false, .place .a1 false] [
          (.slide .a3 .south .d1, .place .c1 false, .mk [.place .c3 false,
            .place .a1 false] []),
          (.slide .b2 .east .d3, .place .b2 false, .mk [.place .c1 false, .place .b3 false,
            .slide .b1 .north .d1] []),
          (.slide .b2 .west .d3, .place .b2 false, .mk [.place .c3 false, .place .a1 false,
            .slide .a2 .east .d1, .place .c1 false, .slide .b1 .north .d1] [])
        ]),
        (.place .b3 false, .place .b1 false, .mk [.place .c3 false, .place .c1 false,
          .place .b2 false] []),
        (.slide .a3 .south .d1, .place .c1 false, .mk [.place .c3 false,
          .place .b1 false] []),
        (.slide .b2 .east .d3, .place .b2 false, .mk [.place .b3 false, .place .a3 false,
          .slide .c2 .west .d1, .place .b1 false] [
          (.place .b3 false, .place .c1 false, .mk [.place .b1 false, .place .c3 false] []),
          (.slide .a3 .south .d1, .place .b1 false, .mk [.place .c1 false,
            .place .b3 false] []),
          (.slide .c2 .west .d3, .place .c1 false, .mk [.place .b1 false,
            .place .c3 false] []),
          (.place .b3 true, .place .c1 false, .mk [.place .b1 false, .place .c3 false] [])
        ]),
        (.slide .b2 .west .d3, .place .c1 false, .mk [.place .c3 false, .place .b1 false] []),
        (.place .c1 true, .slide .a2 .east .d1, .mk [.place .a2 false, .place .b1 false] [
          (.slide .c1 .north .d1, .place .b1 false, .mk [.place .b3 false,
            .place .c1 false] [])
        ]),
        (.place .c3 true, .place .c1 false, .mk [.place .b3 false, .place .b1 false,
          .place .b2 false] []),
        (.place .b1 true, .slide .a2 .east .d1, .mk [.place .a2 false,
          .slide .a1 .north .d1] [
          (.slide .a3 .south .d1, .place .c1 false, .mk [.place .c3 false, .place .b3 false,
            .place .b1 false] []),
          (.slide .b1 .north .d1, .place .c1 false, .mk [.place .b1 false,
            .place .c3 false] []),
          (.place .a2 true, .place .c1 false, .mk [.place .b3 false, .place .c3 false,
            .place .b1 false] [])
        ]),
        (.place .b3 true, .place .c1 false, .mk [.place .b1 false, .place .c3 false] [])
      ])
    ]),
    (.slide .a2 .east .d11, .place .a2 false, .mk [.place .b3 false, .place .a3 false] []),
    (.place .a3 true, .place .b1 false, .mk [.place .b3 false, .place .c1 false] []),
    (.place .c1 true, .place .b3 false, .mk [.place .b1 false, .slide .a1 .east .d1,
      .place .a3 false] [
      (.slide .a2 .east .d2, .place .a3 false, .mk [.place .a2 false, .place .c3 false] []),
      (.slide .c1 .west .d1, .place .a3 false, .mk [.place .c3 false, .place .c2 false,
        .place .a2 false] []),
      (.place .b1 true, .place .a3 false, .mk [.place .c2 false, .place .c3 false,
        .place .a2 false] [])
    ]),
    (.place .c3 true, .place .b1 false, .mk [.place .c1 false, .place .b3 false] []),
    (.place .b1 true, .place .a3 false, .mk [.slide .b2 .west .d1, .place .b3 false,
      .place .c2 false, .place .a2 false] [
      (.slide .a2 .north .d2, .place .a2 false, .mk [.place .b3 false, .place .c2 false,
        .slide .a3 .south .d1, .slide .b2 .west .d1] [
        (.slide .a3 .south .d3, .slide .b2 .west .d1, .mk [.place .a3 false,
          .slide .a2 .north .d2, .slide .a2 .east .d12] []),
        (.slide .b1 .north .d1, .slide .a2 .north .d1, .mk [.place .a2 false,
          .slide .a3 .south .d2, .slide .a3 .east .d12] [])
      ]),
      (.slide .a2 .south .d2, .place .b3 false, .mk [.place .c3 false, .place .c2 false] []),
      (.slide .b1 .north .d1, .place .c1 false, .mk [.place .b1 false, .slide .b2 .west .d1] [
        (.place .b1 false, .place .c3 false, .mk [.place .c2 false, .place .b3 false] []),
        (.slide .a2 .south .d1, .place .c3 false, .mk [.place .b3 false,
          .place .c2 false] []),
        (.slide .a2 .south .d2, .place .c3 false, .mk [.place .b3 false,
          .place .c2 false] []),
        (.slide .b2 .south .d2, .place .c3 false, .mk [.place .b3 false,
          .place .c2 false] []),
        (.place .b1 true, .place .c3 false, .mk [.place .c2 false, .place .b3 false] [])
      ]),
      (.slide .b1 .west .d1, .place .b3 false, .mk [.place .c3 false, .place .b1 false] [])
    ]),
    (.place .b3 true, .place .b1 false, .mk [.place .c1 false, .place .c2 false] [
      (.slide .a2 .south .d2, .slide .b1 .west .d1, .mk [.slide .a1 .north .d12,
        .slide .a1 .east .d12] [])
    ]),
    (.place .c2 true, .place .b1 false, .mk [.place .c1 false, .place .b3 false] [])
  ]),
  (.place .c2 true, .place .a3 false, .mk [.place .b1 false, .place .a1 false] [
    (.place .b1 false, .place .c1 false, .mk [.place .b3 false, .place .c3 false,
      .place .a1 false, .place .b1 false, .place .c2 false] [
      (.slide .a1 .north .d1, .place .b3 false, .mk [.place .c3 false, .place .a1 false,
        .slide .c1 .west .d1] []),
      (.slide .b1 .north .d1, .slide .a2 .south .d1, .mk [.place .a2 false,
        .place .b1 false] []),
      (.slide .c2 .west .d1, .place .c3 false, .mk [.place .c2 false, .place .b3 false] [])
    ]),
    (.slide .a1 .north .d1, .place .b3 false, .mk [.place .c3 false, .place .b1 false] []),
    (.slide .c2 .west .d1, .place .c1 false, .mk [.place .a1 false, .place .b1 false,
      .place .c2 false] [
      (.place .c3 false, .slide .a2 .south .d1, .mk [.place .b1 false, .place .a2 false] []),
      (.place .b1 false, .place .c3 false, .mk [.place .c2 false, .place .b3 false] []),
      (.place .b3 false, .slide .a2 .south .d1, .mk [.place .a2 false, .place .b1 false] []),
      (.place .c2 false, .slide .a2 .south .d1, .mk [.place .a2 false, .place .b1 false] []),
      (.slide .a1 .north .d1, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
      (.slide .b2 .north .d2, .place .b1 false, .mk [.slide .a2 .south .d1, .place .a1 false,
        .place .c2 false] []),
      (.slide .b2 .south .d2, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
      (.slide .b2 .east .d2, .place .b1 false, .mk [.slide .a2 .south .d1, .place .a1 false,
        .place .b2 false, .place .b3 false] []),
      (.slide .b2 .west .d1, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
      (.slide .b2 .west .d2, .place .c3 false, .mk [.place .b3 false, .place .c2 false] []),
      (.place .c3 true, .slide .a2 .south .d1, .mk [.place .b1 false, .place .a2 false] []),
      (.place .b1 true, .place .c3 false, .mk [.place .c2 false, .place .b3 false] []),
      (.place .b3 true, .slide .a2 .south .d1, .mk [.place .a2 false, .place .b1 false] []),
      (.place .c2 true, .slide .a2 .south .d1, .mk [.place .a2 false, .place .b1 false] [])
    ]),
    (.place .b1 true, .place .c3 false, .mk [.place .b3 false, .place .c1 false,
      .place .c2 false] [])
  ])
]

/-- **Game A Forced Win** (`arXiv:2509.05844v1`, Appendix, p. 9, lines 838–989):
From Game A (Black at $a1$, White at $a2, b2$), White forces a win within $6$ Black–White rounds
($12$ plies). -/
theorem gameA_forcesWhiteWin3 : ForcesWhiteWin3 6 gameABoard :=
  verifyBlackNode_sound 6 gameAStrategy gameABoard (by decide)

/-! ## Appendix Game C Strategy and Forced Win -/

/-- Winning strategy tree for White in **Game C** (`1. a1 c3, 2. a3`; Appendix, lines 1214–1268). -/
def gameCStrategy : BlackNodeStrategy :=
  .mk [.place .b3 false] [
  (.place .b3 false, .place .c1 false, .mk [.place .c2 false] [
    (.place .c2 false, .place .b2 false, .mk [.place .b1 false, .place .a2 false,
      .slide .b2 .north .d1, .place .b3 false, .slide .b2 .east .d1, .place .c2 false] [
      (.slide .b3 .east .d1, .place .a2 false, .mk [.place .b3 false, .place .b1 false,
        .place .a1 false] [
        (.slide .a1 .north .d1, .place .b1 false, .mk [.place .b3 false,
          .place .a1 false] []),
        (.slide .c2 .west .d1, .slide .a2 .south .d1, .mk [.place .b1 false,
          .place .a2 false] [])
      ]),
      (.slide .c2 .north .d1, .place .b1 false, .mk [.place .c2 false, .place .a2 false,
        .place .a1 false] [
        (.slide .a1 .east .d1, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
        (.slide .b3 .south .d1, .slide .b1 .west .d1, .mk [.place .b1 false,
          .place .a2 false] [])
      ])
    ]),
    (.slide .b3 .east .d1, .place .b2 false, .mk [.place .b3 false, .place .c2 false] [
      (.place .a2 false, .slide .a3 .south .d1, .mk [.place .b1 false, .place .c2 false] [
        (.slide .a1 .north .d1, .place .b1 false, .mk [.place .b3 false, .place .a1 false] [])
      ]),
      (.place .b1 false, .slide .c1 .west .d1, .mk [.place .a2 false, .place .b3 false] [
        (.slide .a1 .east .d1, .place .a2 false, .mk [.place .c2 false, .place .a1 false] [])
      ]),
      (.place .b3 false, .place .b1 false, .mk [.place .c2 false, .place .a2 false,
        .place .a1 false] [
        (.slide .a1 .east .d1, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
        (.slide .b3 .south .d1, .slide .b1 .west .d1, .mk [.place .b1 false,
          .place .a2 false] [])
      ]),
      (.place .c2 false, .place .a2 false, .mk [.place .b3 false, .place .b1 false,
        .place .a1 false] [
        (.slide .a1 .north .d1, .place .b1 false, .mk [.place .b3 false,
          .place .a1 false] []),
        (.slide .c2 .west .d1, .slide .a2 .south .d1, .mk [.place .b1 false,
          .place .a2 false] [])
      ]),
      (.slide .a1 .north .d1, .place .b1 false, .mk [.place .b3 false, .place .a1 false] []),
      (.slide .a1 .east .d1, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
      (.slide .c3 .south .d2, .place .b3 false, .mk [.place .b1 false, .place .c3 false] []),
      (.slide .c3 .west .d2, .place .c2 false, .mk [.place .a2 false, .place .c3 false] []),
      (.place .a2 true, .place .b3 false, .mk [.place .c2 false, .place .b1 false] [
        (.slide .a2 .east .d1, .slide .b3 .east .d1, .mk [.place .b3 false,
          .place .c2 false] []),
        (.slide .c3 .west .d2, .place .c2 false, .mk [.place .b1 false, .place .c3 false,
          .place .b3 false] [])
      ]),
      (.place .b1 true, .place .b3 false, .mk [.place .c2 false, .place .a2 false,
        .place .c3 false] [
        (.slide .b1 .north .d1, .slide .b3 .east .d1, .mk [.place .b3 false,
          .place .c2 false] []),
        (.slide .c3 .west .d2, .place .c2 false, .mk [.place .a2 false, .place .c3 false] [])
      ]),
      (.place .b3 true, .place .a2 false, .mk [.place .c2 false, .place .b1 false] [
        (.slide .a1 .north .d1, .place .b1 false, .mk [.place .c2 false, .place .a1 false,
          .place .a2 false] []),
        (.slide .b3 .south .d1, .slide .a2 .south .d1, .mk [.place .b1 false,
          .place .a2 false] [])
      ]),
      (.place .c2 true, .place .a2 false, .mk [.place .b3 false, .place .b1 false,
        .place .a1 false] [
        (.slide .a1 .north .d1, .place .b1 false, .mk [.place .b3 false,
          .place .a1 false] []),
        (.slide .c2 .west .d1, .slide .a2 .south .d1, .mk [.place .b1 false,
          .place .a2 false] [])
      ])
    ]),
    (.place .c2 true, .place .a2 false, .mk [.place .b1 false, .place .b2 false,
      .place .a1 false, .place .b3 false, .place .c2 false] [
      (.slide .a1 .north .d1, .place .b1 false, .mk [.place .a1 false, .place .b2 false] [
        (.slide .a2 .south .d2, .place .b2 false, .mk [.place .a1 false, .place .a2 false,
          .slide .b2 .north .d1, .place .b3 false, .place .c2 false] []),
        (.slide .c2 .south .d1, .slide .a3 .east .d1, .mk [.place .a3 false,
          .place .b2 false] [])
      ]),
      (.slide .b3 .east .d1, .place .b1 false, .mk [.place .b3 false, .place .b2 false,
        .place .a1 false, .slide .a2 .south .d1] []),
      (.slide .b3 .west .d1, .slide .a2 .north .d1, .mk [.place .b3 false,
        .slide .a3 .east .d2] [
        (.slide .c2 .north .d1, .slide .a3 .south .d12, .mk [.place .a3 false,
          .place .b1 false] []),
        (.place .b3 true, .slide .a3 .south .d12, .mk [.place .a3 false, .place .b1 false] [])
      ]),
      (.slide .c2 .north .d1, .place .b1 false, .mk [.place .c2 false, .place .b2 false,
        .place .a1 false, .slide .a2 .south .d1] []),
      (.slide .c2 .south .d1, .place .b2 false, .mk [.place .c2 false, .place .b1 false,
        .slide .b2 .north .d1, .place .b3 false] [])
    ])
  ]),
  (.place .b3 true, .place .c1 false, .mk [.place .c2 false] [
    (.place .c2 false, .place .b1 false, .mk [.place .a2 false, .place .b2 false,
      .place .a1 false, .place .b3 false, .place .c2 false] [
      (.slide .a1 .east .d1, .place .a2 false, .mk [.place .a1 false, .place .b2 false] [
        (.slide .b1 .west .d2, .place .b2 false, .mk [.place .b1 false, .slide .b2 .east .d1,
          .place .b3 false, .place .c2 false] []),
        (.slide .b3 .west .d1, .slide .c1 .north .d1, .mk [.place .c1 false,
          .place .b2 false] [])
      ]),
      (.slide .b3 .east .d1, .place .a2 false, .mk [.place .b3 false, .place .b2 false,
        .place .a1 false, .slide .a2 .south .d1] []),
      (.slide .b3 .west .d1, .place .b2 false, .mk [.place .b3 false, .place .a2 false,
        .slide .b2 .east .d1, .place .c2 false] []),
      (.slide .c2 .north .d1, .place .a2 false, .mk [.place .c2 false, .place .b2 false,
        .place .a1 false, .slide .a2 .south .d1] []),
      (.slide .c2 .south .d1, .slide .b1 .east .d1, .mk [.place .c2 false,
        .slide .c1 .north .d2] [
        (.slide .b3 .east .d1, .slide .c1 .west .d12, .mk [.place .c1 false,
          .place .a2 false] []),
        (.place .c2 true, .slide .c1 .west .d12, .mk [.place .c1 false, .place .a2 false] [])
      ])
    ]),
    (.slide .b3 .east .d1, .place .b3 false, .mk [.place .c3 false, .place .c2 false] [
      (.place .b2 false, .place .a2 false, .mk [.place .c2 false, .place .b1 false,
        .place .a1 false, .place .c3 false, .slide .b3 .south .d11] [
        (.slide .a1 .north .d1, .slide .a3 .south .d1, .mk [.slide .a2 .east .d12,
          .place .a3 false, .slide .a2 .east .d2] [
          (.slide .b2 .north .d1, .place .a1 false, .mk [.place .a3 false,
            .place .b1 false] []),
          (.slide .b2 .west .d1, .place .b1 false, .mk [.place .a1 false,
            .place .b2 false] []),
          (.slide .c3 .south .d2, .place .a1 false, .mk [.place .b1 false,
            .place .a3 false] []),
          (.slide .c3 .west .d2, .place .a1 false, .mk [.place .b1 false,
            .place .a3 false] []),
          (.place .c2 true, .place .a1 false, .mk [.place .b1 false, .place .a3 false] [])
        ]),
        (.slide .b2 .north .d1, .place .b1 false, .mk [.place .c2 false, .place .b2 false,
          .place .a1 false, .slide .a2 .south .d1] []),
        (.slide .b2 .south .d1, .place .c2 false, .mk [.place .b2 false, .place .b1 false,
          .place .c3 false] []),
        (.slide .b2 .east .d1, .place .b1 false, .mk [.place .b2 false, .place .a1 false,
          .place .c2 false] []),
        (.slide .b2 .west .d1, .slide .a3 .south .d1, .mk [.slide .a2 .east .d12,
          .place .b2 false] [
          (.slide .a1 .north .d1, .place .b1 false, .mk [.place .a1 false,
            .place .b2 false] []),
          (.slide .c3 .south .d2, .place .a3 false, .mk [.place .c3 false,
            .slide .a2 .south .d2] []),
          (.slide .c3 .west .d2, .place .c2 false, .mk [.place .c3 false,
            .place .b2 false] []),
          (.place .b2 true, .slide .a2 .south .d2, .mk [.place .b1 false,
            .place .a3 false] []),
          (.place .c2 true, .slide .a2 .south .d2, .mk [.place .a3 false,
            .place .b2 false] [])
        ]),
        (.slide .c3 .west .d2, .slide .a2 .south .d1, .mk [.place .a2 false,
          .place .b1 false] [])
      ]),
      (.place .a2 false, .place .b1 false, .mk [.place .c2 false, .place .b2 false] [
        (.slide .a1 .east .d1, .place .c2 false, .mk [.place .a1 false, .place .b2 false,
          .slide .a3 .south .d1, .place .c3 false] [
          (.slide .a2 .east .d1, .place .a2 false, .mk [.place .a1 false, .place .b1 false,
            .place .b2 false, .place .c3 false] []),
          (.slide .b1 .north .d2, .place .b1 false, .mk [.place .a1 false, .place .a2 false,
            .place .b2 false, .place .c3 false] [])
        ]),
        (.slide .a2 .east .d1, .slide .b1 .west .d1, .mk [.place .b1 false,
          .place .a2 false] []),
        (.slide .c3 .west .d2, .place .b2 false, .mk [.place .c2 false, .place .c3 false,
          .place .a1 false, .place .a2 false, .place .b3 false] [
          (.slide .a1 .east .d1, .place .c2 false, .mk [.place .c3 false, .place .a1 false,
            .slide .a3 .south .d1] []),
          (.slide .a2 .east .d1, .slide .b1 .west .d1, .mk [.place .a2 false,
            .place .b1 false] []),
          (.slide .b3 .south .d3, .place .c3 false, .mk [.place .c2 false,
            .place .b3 false] []),
          (.slide .b3 .south .d21, .place .c3 false, .mk [.place .c2 false,
            .place .b3 false] []),
          (.slide .b3 .south .d12, .place .c3 false, .mk [.place .c2 false,
            .place .b3 false] [])
        ])
      ]),
      (.place .b1 false, .place .c2 false, .mk [.place .a2 false, .place .b2 false,
        .place .c3 false] [
        (.slide .b1 .north .d1, .place .a2 false, .mk [.place .a1 false, .place .b2 false,
          .place .c3 false] [
          (.slide .a1 .north .d1, .place .b1 false, .mk [.place .a1 false, .place .a2 false,
            .place .b2 false, .place .c3 false] []),
          (.slide .b2 .east .d1, .place .b1 false, .mk [.place .b2 false, .place .a1 false,
            .place .c2 false] [])
        ])
      ]),
      (.place .c2 false, .place .b1 false, .mk [.place .a2 false, .place .b2 false] [
        (.slide .a1 .east .d1, .place .a2 false, .mk [.place .a1 false, .place .b2 false,
          .slide .b3 .south .d11] [
          (.slide .b1 .west .d2, .place .b1 false, .mk [.place .b2 false, .place .a1 false,
            .place .c2 false] [])
        ]),
        (.slide .c2 .west .d1, .slide .b1 .west .d1, .mk [.place .b1 false,
          .place .a2 false] []),
        (.slide .c3 .west .d1, .place .b2 false, .mk [.place .a1 false, .slide .b2 .east .d1,
          .place .b3 false, .place .a2 false, .place .c2 false] []),
        (.slide .c3 .west .d2, .place .a2 false, .mk [.place .c3 false, .place .b2 false,
          .place .a1 false, .slide .a2 .south .d1, .slide .b2 .east .d1,
          .slide .c1 .north .d1] [])
      ]),
      (.slide .a1 .north .d1, .place .b1 false, .mk [.place .a1 false, .place .b2 false] []),
      (.slide .a1 .east .d1, .place .b2 false, .mk [.place .c2 false, .slide .c1 .north .d1,
        .place .c3 false, .slide .c1 .west .d1] [
        (.slide .b1 .north .d1, .place .a1 false, .mk [.place .b1 false,
          .place .a2 false] []),
        (.slide .c3 .west .d2, .place .a2 false, .mk [.place .c2 false, .place .a1 false] [])
      ]),
      (.slide .c3 .west .d2, .place .a2 false, .mk [.place .a1 false, .place .c3 false,
        .place .c2 false, .slide .b3 .south .d11] [
        (.place .b2 false, .slide .a2 .south .d1, .mk [.place .a2 false,
          .place .b1 false] []),
        (.place .c3 false, .place .b1 false, .mk [.place .c2 false, .place .b2 false,
          .place .a1 false, .slide .a2 .south .d1] []),
        (.place .b1 false, .place .c2 false, .mk [.place .c3 false, .place .b2 false] []),
        (.place .c2 false, .place .b1 false, .mk [.place .c3 false, .place .b2 false,
          .place .a1 false, .slide .a2 .south .d1, .slide .b2 .east .d1,
          .slide .c1 .north .d1] []),
        (.slide .a1 .north .d1, .slide .a3 .south .d1, .mk [.place .a1 false,
          .place .c2 false, .slide .a2 .east .d12] [
          (.place .b2 false, .place .a1 false, .mk [.place .b1 false, .place .a3 false] []),
          (.place .a1 false, .place .c2 false, .mk [.place .c3 false, .place .b2 false] []),
          (.place .a3 false, .place .a1 false, .mk [.place .b1 false,
            .slide .a2 .north .d2] []),
          (.place .c3 false, .place .a1 false, .mk [.place .a3 false, .place .b1 false] []),
          (.place .b1 false, .place .c2 false, .mk [.place .c3 false, .place .b2 false] []),
          (.place .c2 false, .place .a1 false, .mk [.place .a3 false, .place .b1 false] []),
          (.slide .b3 .south .d1, .place .a1 false, .mk [.place .b1 false,
            .place .a3 false] []),
          (.slide .b3 .south .d2, .place .a1 false, .mk [.place .b1 false,
            .place .a3 false] []),
          (.slide .b3 .south .d3, .place .a1 false, .mk [.place .b1 false,
            .place .a3 false] []),
          (.slide .b3 .east .d3, .place .b2 false, .mk [.place .b1 false,
            .place .c2 false] []),
          (.slide .b3 .west .d3, .place .b1 false, .mk [.place .a1 false,
            .place .b2 false] []),
          (.place .b2 true, .place .a1 false, .mk [.place .b1 false, .place .a3 false] []),
          (.place .a1 true, .place .c2 false, .mk [.place .c3 false, .place .b2 false] []),
          (.place .a3 true, .place .b1 false, .mk [.place .a1 false, .place .b2 false,
            .place .c2 false] []),
          (.place .c3 true, .place .a1 false, .mk [.place .a3 false, .place .b1 false] []),
          (.place .b1 true, .place .c2 false, .mk [.place .c3 false, .place .b2 false] []),
          (.place .c2 true, .place .a1 false, .mk [.place .a3 false, .place .b1 false] [])
        ]),
        (.slide .b3 .south .d3, .place .c3 false, .mk [.place .b3 false,
          .place .c2 false] []),
        (.slide .b3 .east .d2, .place .b2 false, .mk [.place .c2 false, .place .b1 false] []),
        (.slide .b3 .east .d3, .place .b1 false, .mk [.slide .a2 .south .d1,
          .place .a1 false, .place .b2 false] []),
        (.slide .b3 .west .d2, .place .b2 false, .mk [.place .b1 false, .place .c3 false] []),
        (.slide .b3 .west .d3, .place .c2 false, .mk [.place .c3 false, .place .b2 false] []),
        (.place .b2 true, .slide .a2 .south .d1, .mk [.place .a2 false, .place .b1 false] []),
        (.place .c3 true, .place .b1 false, .mk [.place .c2 false, .place .b2 false,
          .place .a1 false, .slide .a2 .south .d1] []),
        (.place .b1 true, .place .c2 false, .mk [.place .c3 false, .place .b2 false] []),
        (.place .c2 true, .slide .a2 .south .d1, .mk [.place .a2 false, .place .b1 false] [])
      ]),
      (.slide .c3 .west .d11, .place .c2 false, .mk [.place .c3 false, .place .b2 false] []),
      (.place .b2 true, .place .c2 false, .mk [.place .b1 false, .place .a2 false,
        .place .b2 false, .place .c3 false] [
        (.slide .a1 .north .d1, .place .b1 false, .mk [.place .a1 false, .place .a2 false,
          .place .b2 false, .place .c3 false] []),
        (.slide .a1 .east .d1, .place .a2 false, .mk [.place .a1 false, .place .b1 false,
          .place .b2 false, .place .c3 false] []),
        (.slide .b2 .north .d1, .place .b1 false, .mk [.place .a2 false, .place .b2 false,
          .place .a1 false, .slide .c2 .west .d11] [
          (.slide .a1 .east .d1, .place .a2 false, .mk [.place .a1 false,
            .place .b2 false] []),
          (.slide .b3 .south .d2, .slide .b1 .west .d1, .mk [.place .b1 false,
            .place .a2 false] []),
          (.slide .b3 .west .d2, .place .b2 false, .mk [.place .b3 false,
            .place .a2 false] []),
          (.slide .c3 .south .d1, .place .a2 false, .mk [.place .a1 false, .place .b3 false,
            .place .b2 false, .place .c2 false] []),
          (.slide .c3 .south .d2, .slide .b1 .west .d1, .mk [.place .a2 false,
            .place .b1 false] [])
        ]),
        (.slide .b2 .east .d1, .place .a2 false, .mk [.place .b1 false, .place .b2 false,
          .place .a1 false, .slide .b3 .south .d11] [
          (.slide .a1 .north .d1, .place .b1 false, .mk [.place .a1 false,
            .place .b2 false] []),
          (.slide .c2 .south .d2, .place .b2 false, .mk [.place .c2 false,
            .place .b1 false] []),
          (.slide .c2 .west .d2, .slide .a2 .south .d1, .mk [.place .b1 false,
            .place .a2 false] []),
          (.slide .c3 .west .d1, .place .b1 false, .mk [.place .a1 false, .place .b3 false,
            .place .b2 false, .place .c2 false] []),
          (.slide .c3 .west .d2, .slide .a2 .south .d1, .mk [.place .a2 false,
            .place .b1 false] [])
        ])
      ]),
      (.place .a2 true, .place .b1 false, .mk [.place .c2 false, .place .b2 false] [
        (.slide .a1 .east .d1, .place .c2 false, .mk [.place .a1 false, .place .b2 false,
          .slide .a3 .east .d1, .place .c3 false] [
          (.slide .a2 .east .d1, .place .a2 false, .mk [.place .a1 false, .place .b1 false,
            .place .b2 false, .place .c3 false] []),
          (.slide .b1 .north .d2, .place .b1 false, .mk [.place .a1 false, .place .a2 false,
            .place .b2 false, .place .c3 false] [])
        ]),
        (.slide .a2 .east .d1, .slide .b1 .west .d1, .mk [.place .b1 false,
          .place .a2 false] []),
        (.slide .c3 .west .d2, .place .c2 false, .mk [.place .c3 false, .place .b2 false] [
          (.slide .b3 .east .d3, .place .b3 false, .mk [.place .b2 false, .place .a2 false,
            .place .c3 false] [])
        ])
      ]),
      (.place .b1 true, .place .a2 false, .mk [.place .c2 false, .place .b2 false,
        .place .c3 false] [
        (.slide .a1 .north .d1, .place .c2 false, .mk [.place .a1 false, .place .b2 false,
          .slide .c1 .north .d1, .place .c3 false] [
          (.slide .a2 .east .d2, .place .a2 false, .mk [.place .a1 false, .place .b1 false,
            .place .b2 false, .place .c3 false] []),
          (.slide .b1 .north .d1, .place .b1 false, .mk [.place .a1 false, .place .a2 false,
            .place .b2 false, .place .c3 false] [])
        ]),
        (.slide .b1 .north .d1, .slide .a2 .south .d1, .mk [.place .b1 false,
          .place .a2 false] []),
        (.slide .b1 .east .d1, .place .b2 false, .mk [.place .c2 false, .place .b1 false] []),
        (.slide .b1 .west .d1, .place .b2 false, .mk [.place .c2 false, .place .b1 false] []),
        (.slide .c3 .west .d2, .place .c2 false, .mk [.place .c3 false, .place .b2 false] []),
        (.slide .c3 .west .d11, .place .c2 false, .mk [.place .c3 false, .place .b2 false] [])
      ]),
      (.place .c2 true, .place .a2 false, .mk [.place .b1 false, .place .b2 false,
        .place .a1 false, .slide .b3 .south .d11] [
        (.slide .a1 .north .d1, .place .b1 false, .mk [.place .a1 false,
          .place .b2 false] []),
        (.slide .c2 .south .d1, .place .b2 false, .mk [.place .c2 false,
          .place .b1 false] []),
        (.slide .c2 .west .d1, .slide .a2 .south .d1, .mk [.place .b1 false,
          .place .a2 false] []),
        (.slide .c3 .west .d1, .place .b1 false, .mk [.place .a1 false, .place .b3 false,
          .place .b2 false, .place .c2 false] []),
        (.slide .c3 .west .d2, .slide .a2 .south .d1, .mk [.place .a2 false,
          .place .b1 false] [])
      ])
    ]),
    (.place .c2 true, .place .b2 false, .mk [.place .b1 false, .place .a2 false,
      .place .b3 false, .place .c2 false] [
      (.slide .a1 .north .d1, .place .b1 false, .mk [.place .a1 false, .place .a2 false,
        .place .c2 false] []),
      (.slide .a1 .east .d1, .place .a2 false, .mk [.place .a1 false, .place .b1 false,
        .place .b3 false] []),
      (.slide .b3 .east .d1, .place .a2 false, .mk [.place .b3 false, .place .b1 false,
        .place .a1 false] [
        (.slide .a1 .north .d1, .place .b1 false, .mk [.place .b3 false,
          .place .a1 false] []),
        (.slide .c2 .west .d1, .slide .a2 .south .d1, .mk [.place .b1 false,
          .place .a2 false] [])
      ]),
      (.slide .b3 .west .d1, .place .a2 false, .mk [.place .b3 false, .place .b1 false,
        .place .c2 false] [
        (.slide .a1 .north .d1, .place .b1 false, .mk [.place .b3 false,
          .place .a1 false] []),
        (.slide .a3 .south .d2, .place .b3 false, .mk [.place .b1 false, .place .a3 false] [])
      ]),
      (.slide .c2 .north .d1, .place .a2 false, .mk [.place .c2 false, .place .b1 false] [
        (.slide .a1 .north .d1, .place .b1 false, .mk [.place .c2 false, .place .a1 false,
          .place .a2 false] []),
        (.slide .b3 .south .d1, .slide .a2 .south .d1, .mk [.place .b1 false,
          .place .a2 false] [])
      ]),
      (.slide .c2 .south .d1, .place .b1 false, .mk [.place .c2 false, .place .a2 false,
        .place .b3 false] [
        (.slide .a1 .east .d1, .place .a2 false, .mk [.place .c2 false, .place .a1 false] []),
        (.slide .c1 .west .d2, .place .c2 false, .mk [.place .a2 false, .place .c1 false] [])
      ])
    ])
  ])
]

/-- **Game C Forced Win** (`arXiv:2509.05844v1`, Appendix, p. 11, lines 1214–1268):
From Game C (Black at $a1$, White at $a3, c3$), White forces a win within $6$ Black–White rounds
($12$ plies). -/
theorem gameC_forcesWhiteWin3 : ForcesWhiteWin3 6 gameCBoard :=
  verifyBlackNode_sound 6 gameCStrategy gameCBoard (by decide)

end Papers.arxiv_2509_05844
