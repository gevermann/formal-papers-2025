module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke Bayzid, Alexandre Madeira, and Manuel A. Martins, "A Function-Set Framework: General
Properties and Applications to Modal Logic", arXiv:2509.25880 (v1; EPTCS 430, 2025, pp. 1-7;
DOI: 10.4204/EPTCS.430.1), https://arxiv.org/abs/2509.25880v1. Original paper copyright (c) 2025
L. Bayzid, A. Madeira, & M. A. Martins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2509_25880.Determinability

import Mathlib.Tactic.FinCases

/-!
# Alice-and-Bob Determinability and Two-Player Chess Examples

This module formalizes the two concrete examples from Section 2 and Section 2.1 of Luke Bayzid,
Alexandre Madeira, and Manuel A. Martins, *A Function-Set Framework: General Properties and
Applications to Modal Logic* (`arXiv:2509.25880v1`, EPTCS 430, 2025, pp. 1–7):

1. **Alice-and-Bob determinability (`AliceBobDeterminability`)**: The unrestricted context
   `Papers.arxiv_2509_25880.aliceBobContext` is prefix-closed
   (`Papers.arxiv_2509_25880.aliceBobContext_isPrefixClosed`), admits an iterator
   (`Papers.arxiv_2509_25880.aliceBobContext_hasIterator`), and is therefore determinable
   (`Papers.arxiv_2509_25880.aliceBobContext_isDeterminable`), while remaining non-deterministic
   at positive times (`Papers.arxiv_2509_25880.aliceBobContext_not_isDeterministic`). By
   contrast, restricting Bob to be at home at odd hours breaks determinability
   (`Papers.arxiv_2509_25880.aliceBobOddContext_not_isDeterminable`).
2. **Two-player chess triangulation (`ChessExample`, Example 2)**: Modeling 16-piece two-player
   chess on an `8 × 8` board (`Papers.arxiv_2509_25880.ChessPiecePos`,
   `Papers.arxiv_2509_25880.ChessPlayerState`, `Papers.arxiv_2509_25880.ChessEntity`,
   `Papers.arxiv_2509_25880.initChessPieces`, `Papers.arxiv_2509_25880.initChessTurnState`,
   `Papers.arxiv_2509_25880.IsChessTurnStep`), the turn-extended context
   `Papers.arxiv_2509_25880.chessTurnExtendedContext` is nonempty, prefix-closed, admits an
   iterator, and is determinable
   (`Papers.arxiv_2509_25880.chessTurnExtendedContext_isDeterminable`), whereas forgetting the
   turn bit yields a nonempty board-only context
   `Papers.arxiv_2509_25880.chessBoardOnlyContext` that fails determinability
   (`Papers.arxiv_2509_25880.chessBoardOnlyContext_not_isDeterminable`) via a periodic
   triangulation trajectory reaching the same board at even step `t = 4` and odd step `t' = 9`.

## Main declarations

- `Papers.arxiv_2509_25880.aliceBobContext_isPrefixClosed`,
  `Papers.arxiv_2509_25880.aliceBobContext_hasIterator`,
  `Papers.arxiv_2509_25880.aliceBobContext_isDeterminable`,
  `Papers.arxiv_2509_25880.aliceBobContext_not_isDeterministic`,
  `Papers.arxiv_2509_25880.aliceBobOddContext_not_isDeterminable`.
- `Papers.arxiv_2509_25880.ChessPiecePos`,
  `Papers.arxiv_2509_25880.ChessPlayerState`,
  `Papers.arxiv_2509_25880.ChessEntity`,
  `Papers.arxiv_2509_25880.initChessPieces`,
  `Papers.arxiv_2509_25880.initChessTurnState`,
  `Papers.arxiv_2509_25880.IsChessTurnStep`,
  `Papers.arxiv_2509_25880.chessTurnExtendedContext`,
  `Papers.arxiv_2509_25880.chessBoardOnlyContext`.
- `Papers.arxiv_2509_25880.chessTurnExtendedContext_isPrefixClosed`,
  `Papers.arxiv_2509_25880.chessTurnExtendedContext_hasIterator`,
  `Papers.arxiv_2509_25880.chessTurnExtendedContext_isDeterminable`,
  `Papers.arxiv_2509_25880.chessTurnExtendedContext_nonempty`,
  `Papers.arxiv_2509_25880.chessBoardOnlyContext_nonempty`,
  `Papers.arxiv_2509_25880.chessBoardOnlyContext_not_isDeterminable`.

## Source correspondence

- Section 2, Example 1 and Section 2.1:
  `Papers.arxiv_2509_25880.aliceBobContext_isPrefixClosed`,
  `Papers.arxiv_2509_25880.aliceBobContext_hasIterator`,
  `Papers.arxiv_2509_25880.aliceBobContext_isDeterminable`,
  `Papers.arxiv_2509_25880.aliceBobContext_not_isDeterministic`,
  `Papers.arxiv_2509_25880.aliceBobOddContext_not_isDeterminable`.
- Section 2.1, Example 2 (lines 107–109):
  `Papers.arxiv_2509_25880.initChessPieces`,
  `Papers.arxiv_2509_25880.initChessTurnState`,
  `Papers.arxiv_2509_25880.IsChessTurnStep`,
  `Papers.arxiv_2509_25880.chessTurnExtendedContext`,
  `Papers.arxiv_2509_25880.chessBoardOnlyContext`,
  `Papers.arxiv_2509_25880.chessTurnExtendedContext_isDeterminable`,
  `Papers.arxiv_2509_25880.chessBoardOnlyContext_not_isDeterminable`.

## Formalization notes

Example 2 (`main.tex`, lines 107–109) is an informal prose illustration sketching piece-position
encodings $((\mathbf{8}^2 \cup \mathbf{1})^{16})^{\mathbf{2} \times \mathbb{N}}$ and
turn-extended encodings $((\mathbf{8}^2 \cup \mathbf{1})^{16} \times \mathbf{2})^{\mathbf{2} \times
\mathbb{N}}$, noting that additional rules of chess might require further changes to grant
determinability. `Papers.arxiv_2509_25880.IsChessTurnStep` formalizes a simplified Markovian
alternating single-piece move relation (allowing any non-captured piece of the active player to move
to any square not occupied by that player's pieces or the opponent's King, capturing any opponent
piece there and flipping the turn bits), abstracting away piece-specific movement rules, check,
castling, en passant, promotion, and history-dependent draw rules so that extending states solely by
the turn bit `Fin 2` yields determinability (`chessTurnExtendedContext_isDeterminable`); the
periodic witness `chessTriangulationInstance` showing `chessBoardOnlyContext_not_isDeterminable`
uses only legal standard chess moves.
-/

public section

namespace Papers.arxiv_2509_25880

/-! ### Alice and Bob determinability example -/

section AliceBobDeterminability

/-- The unrestricted Alice-and-Bob context is prefix-closed. -/
theorem aliceBobContext_isPrefixClosed : IsPrefixClosed aliceBobContext := by
  rw [isPrefixClosed_iff]
  intro ω hprefix
  rw [mem_aliceBobContext]
  intro t hbob
  obtain ⟨ω', hω', heq⟩ := hprefix (t + 1)
  have hbob' : ω' (.bob, t) = .home := (heq .bob t (Nat.le_succ t)).trans hbob
  exact (heq .alice (t + 1) le_rfl).symm.trans ((mem_aliceBobContext.mp hω') t hbob')

/-- The unrestricted Alice-and-Bob context admits an iterator. -/
theorem aliceBobContext_hasIterator : HasIterator aliceBobContext := by
  rw [hasIterator_iff_exists_total]
  refine ⟨fun a ↦ {b : PersonEntity → PersonState | a .bob = .home → b .alice = .home}, ?_⟩
  intro ω hω t
  ext b
  simp only [mem_consistencyNextStates, Order.succ_eq_add_one, Set.mem_ofPred_eq, timeCurry_apply]
  constructor
  · rintro ⟨ω', hω', rfl⟩ hbob
    have hbob' : ω' (.bob, t) = .home :=
      ((mem_consistencyContext.mp hω').2 PersonEntity.bob t le_rfl).trans hbob
    exact (mem_aliceBobContext.mp (consistencyContext_subset _ _ _ hω')) t hbob'
  · intro hb
    let ω' : PersonEntity × ℕ → PersonState := fun p ↦
      if p.2 ≤ t then ω p else if p.2 = t + 1 then b p.1 else .home
    refine ⟨ω', mem_consistencyContext.mpr ⟨?_, fun e s hs ↦ by simp [ω', hs]⟩, ?_⟩
    · rw [mem_aliceBobContext]
      intro u hu
      dsimp only [ω'] at hu ⊢
      by_cases h1 : u + 1 ≤ t
      · simp only [Nat.le_of_succ_le h1, ↓reduceIte] at hu
        simp only [h1, ↓reduceIte]
        exact (mem_aliceBobContext.mp hω) u hu
      · by_cases h2 : u + 1 = t + 1
        · obtain rfl : u = t := Nat.succ.inj h2
          simp only [le_rfl, ↓reduceIte] at hu
          simp only [Nat.not_succ_le_self, ↓reduceIte]
          exact hb hu
        · simp only [h1, h2, ↓reduceIte]
    · funext e
      simp [ω']

/-- The unrestricted Alice-and-Bob context is determinable. -/
theorem aliceBobContext_isDeterminable : IsDeterminable aliceBobContext :=
  (isDeterminable_iff_hasIterator_nat aliceBobContext_isPrefixClosed).mpr
    aliceBobContext_hasIterator

/-- The unrestricted Alice-and-Bob context is not deterministic, even at positive times. -/
theorem aliceBobContext_not_isDeterministic : ¬ IsDeterministic aliceBobContext := by
  intro hdet
  rw [isDeterministic_iff] at hdet
  let ω₀ : PersonEntity × ℕ → PersonState := fun _ ↦ .out
  let ω₁ : PersonEntity × ℕ → PersonState := fun p ↦ if 2 ≤ p.2 then .home else .out
  have hω₀ : ω₀ ∈ aliceBobContext := fun t h ↦ by simp [ω₀] at h
  have hω₁ : ω₁ ∈ aliceBobContext := fun t h ↦ by
    dsimp only [ω₁] at h ⊢
    split_ifs at h with h2
    simp only [Nat.le_trans h2 (Nat.le_succ t), ↓reduceIte]
  have hcon₀ : ω₀ ∈ consistencyContext aliceBobContext ω₀ 1 :=
    mem_consistencyContext_self hω₀ 1
  have hcon₁ : ω₁ ∈ consistencyContext aliceBobContext ω₀ 1 :=
    mem_consistencyContext.mpr ⟨hω₁, fun _ s hs ↦ by simp [ω₀, ω₁, show ¬ 2 ≤ s by omega]⟩
  have hnotbot : ¬ IsBot (1 : ℕ) := fun hbot ↦ absurd (hbot 0) (by omega)
  have heq := hdet ω₀ hω₀ 1 hnotbot ⟨ω₀, hcon₀, rfl⟩ ⟨ω₁, hcon₁, rfl⟩
  have hval := congrFun (congrFun heq ⟨2, by decide⟩) .bob
  simp [futureRestrict_apply, timeCurry_apply, ω₀, ω₁] at hval

/-- Restricting the Alice-and-Bob context to require Bob at home during odd hours breaks
determinability. -/
theorem aliceBobOddContext_not_isDeterminable : ¬ IsDeterminable aliceBobOddContext := by
  intro hdet
  let ω₀ : PersonEntity × ℕ → PersonState := fun _ ↦ .home
  have hω₀ : ω₀ ∈ aliceBobOddContext := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have heq : timeCurry ω₀ 0 = timeCurry ω₀ 1 := rfl
  obtain ⟨e, hfut⟩ := isDeterminable_iff_exists_orderIso.mp hdet ω₀ hω₀ ω₀ hω₀ 0 1 heq
  let ω₂ : PersonEntity × ℕ → PersonState := fun p ↦ if p = (.bob, 2) then .out else .home
  have hω₂ : ω₂ ∈ aliceBobOddContext :=
    ⟨fun _ _ ↦ by simp [ω₂], fun t ht ↦ by simp [ω₂, show t ≠ 2 by omega]⟩
  have hcon₂ : ω₂ ∈ consistencyContext aliceBobOddContext ω₀ 1 :=
    mem_consistencyContext.mpr ⟨hω₂, fun _ s hs ↦ by simp [ω₀, ω₂, show s ≠ 2 by omega]⟩
  have hmem : futureRestrict 1 ω₂ ∘ e ∈ (fun f ↦ f ∘ e) '' futureSet aliceBobOddContext ω₀ 1 :=
    ⟨futureRestrict 1 ω₂, ⟨ω₂, hcon₂, rfl⟩, rfl⟩
  rw [← hfut] at hmem
  obtain ⟨ω', hω', hcomp⟩ := hmem
  have hat := congrFun (congrFun hcomp ⟨1, by decide⟩) .bob
  have he1 : e ⟨1, by decide⟩ = ⟨2, by decide⟩ := by
    simpa [Order.succ_eq_add_one] using orderIso_Ici_apply_succ e
  simp only [Function.comp_apply] at hat
  rw [he1] at hat
  simp only [futureRestrict_apply, timeCurry_apply] at hat
  have hbob1 : ω' (.bob, 1) = .home :=
    (mem_aliceBobOddContext.mp (consistencyContext_subset _ _ _ hω')).2 1 (by decide)
  rw [hbob1] at hat
  simp [ω₂] at hat

end AliceBobDeterminability

/-! ### Chess example (board-only vs. turn-extended contexts) -/

section ChessExample

/-- Position of a chess piece: either on a square `(row, col)` of the `8 × 8` board or off the
board (`none`). -/
abbrev ChessPiecePos := Option (Fin 8 × Fin 8)

/-- State of one player's `16` chess pieces. -/
abbrev ChessPlayerState := Fin 16 → ChessPiecePos

/-- Two-player entity index (`0` for White, `1` for Black). -/
abbrev ChessEntity := Fin 2

/-- Standard initial placement of the `16` pieces of each player on rows `0, 1` and `6, 7`. -/
def initChessPieces : ChessEntity → ChessPlayerState
  | 0, k => some (⟨k.1 / 8, by omega⟩, ⟨k.1 % 8, by omega⟩)
  | 1, k => some (⟨7 - k.1 / 8, by omega⟩, ⟨k.1 % 8, by omega⟩)

/-- Definitional expansion of `Papers.arxiv_2509_25880.initChessPieces`. -/
theorem initChessPieces_def :
    initChessPieces =
      fun | 0, k => some (⟨k.1 / 8, by omega⟩, ⟨k.1 % 8, by omega⟩)
          | 1, k => some (⟨7 - k.1 / 8, by omega⟩, ⟨k.1 % 8, by omega⟩) := by
  funext e k
  fin_cases e <;> rfl

/-- Initial placement of White's piece `k`. -/
@[simp, grind =]
theorem initChessPieces_zero (k : Fin 16) :
    initChessPieces 0 k = some (⟨k.1 / 8, by omega⟩, ⟨k.1 % 8, by omega⟩) := by
  rfl

/-- Initial placement of Black's piece `k`. -/
@[simp, grind =]
theorem initChessPieces_one (k : Fin 16) :
    initChessPieces 1 k = some (⟨7 - k.1 / 8, by omega⟩, ⟨k.1 % 8, by omega⟩) := by
  rfl

/-- Initial turn-extended state in which White has turn bit `1` and Black has turn bit `0`. -/
def initChessTurnState : ChessEntity → ChessPlayerState × Fin 2
  | 0 => (initChessPieces 0, 1)
  | 1 => (initChessPieces 1, 0)

/-- Definitional expansion of `Papers.arxiv_2509_25880.initChessTurnState`. -/
theorem initChessTurnState_def :
    initChessTurnState = fun | 0 => (initChessPieces 0, 1) | 1 => (initChessPieces 1, 0) := by
  funext e
  fin_cases e <;> rfl

/-- Initial turn-extended state of White. -/
@[simp, grind =]
theorem initChessTurnState_zero : initChessTurnState 0 = (initChessPieces 0, 1) := by
  rfl

/-- Initial turn-extended state of Black. -/
@[simp, grind =]
theorem initChessTurnState_one : initChessTurnState 1 = (initChessPieces 1, 0) := by
  rfl

/-- Single alternating turn step between turn-extended chess states: the player with turn bit `1`
moves one piece `k` from `some p` to a distinct square `q` unoccupied by their own pieces, capturing
any opponent piece at `q` other than the opponent's King (piece `4`), and flips both turn bits. -/
def IsChessTurnStep (s s' : ChessEntity → ChessPlayerState × Fin 2) : Prop :=
  ∃ (m : ChessEntity) (k : Fin 16) (p q : Fin 8 × Fin 8),
    (s m).2 = 1 ∧ (s (1 - m)).2 = 0 ∧
    (s' m).2 = 0 ∧ (s' (1 - m)).2 = 1 ∧
    (s m).1 k = some p ∧ p ≠ q ∧
    (∀ j : Fin 16, (s m).1 j ≠ some q) ∧
    (s (1 - m)).1 ⟨4, by decide⟩ ≠ some q ∧
    (s' m).1 = Function.update (s m).1 k (some q) ∧
    (s' (1 - m)).1 = fun j ↦ if (s (1 - m)).1 j = some q then none else (s (1 - m)).1 j

/-- Definitional expansion of `Papers.arxiv_2509_25880.IsChessTurnStep`. -/
theorem isChessTurnStep_def (s s' : ChessEntity → ChessPlayerState × Fin 2) :
    IsChessTurnStep s s' =
      (∃ (m : ChessEntity) (k : Fin 16) (p q : Fin 8 × Fin 8),
        (s m).2 = 1 ∧ (s (1 - m)).2 = 0 ∧
        (s' m).2 = 0 ∧ (s' (1 - m)).2 = 1 ∧
        (s m).1 k = some p ∧ p ≠ q ∧
        (∀ j : Fin 16, (s m).1 j ≠ some q) ∧
        (s (1 - m)).1 ⟨4, by decide⟩ ≠ some q ∧
        (s' m).1 = Function.update (s m).1 k (some q) ∧
        (s' (1 - m)).1 =
          fun j ↦ if (s (1 - m)).1 j = some q then none else (s (1 - m)).1 j) := by
  rfl

/-- Unfolding characterization of `Papers.arxiv_2509_25880.IsChessTurnStep`. -/
@[simp, grind =]
theorem isChessTurnStep_iff {s s' : ChessEntity → ChessPlayerState × Fin 2} :
    IsChessTurnStep s s' ↔
      ∃ (m : ChessEntity) (k : Fin 16) (p q : Fin 8 × Fin 8),
        (s m).2 = 1 ∧ (s (1 - m)).2 = 0 ∧
        (s' m).2 = 0 ∧ (s' (1 - m)).2 = 1 ∧
        (s m).1 k = some p ∧ p ≠ q ∧
        (∀ j : Fin 16, (s m).1 j ≠ some q) ∧
        (s (1 - m)).1 ⟨4, by decide⟩ ≠ some q ∧
        (s' m).1 = Function.update (s m).1 k (some q) ∧
        (s' (1 - m)).1 =
          fun j ↦ if (s (1 - m)).1 j = some q then none else (s (1 - m)).1 j := by
  rfl

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma exists_chessTurnStep {s : ChessEntity → ChessPlayerState × Fin 2}
    (hturn : (s 0).2 ≠ (s 1).2) (hkings : ∀ e : ChessEntity, (s e).1 ⟨4, by decide⟩ ≠ none) :
    ∃ s', IsChessTurnStep s s' := by
  have hm_ex : ∃ m : ChessEntity, (s m).2 = 1 ∧ (s (1 - m)).2 = 0 := by
    rcases fin2_eq_zero_or_one (s 0).2 with h0 | h0 <;>
      rcases fin2_eq_zero_or_one (s 1).2 with h1 | h1
    · exact absurd (h0.trans h1.symm) hturn
    · exact ⟨1, h1, h0⟩
    · exact ⟨0, h0, h1⟩
    · exact absurd (h0.trans h1.symm) hturn
  obtain ⟨m, hm1, hm0⟩ := hm_ex
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (hkings m)
  let bad : Finset ChessPiecePos :=
    insert ((s (1 - m)).1 ⟨4, by decide⟩) (Finset.univ.image (s m).1)
  have hbad_card : bad.card ≤ 17 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
      |>.trans (by simp)
  let board : Finset ChessPiecePos := Finset.univ.image (some : Fin 8 × Fin 8 → ChessPiecePos)
  have hboard_card : board.card = 64 := by
    rw [Finset.card_image_of_injective _ (Option.some_injective (Fin 8 × Fin 8))]
    simp
  have hex_free : ∃ x ∈ board, x ∉ bad := by
    by_contra hsub
    push Not at hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨x, hxboard, hxbad⟩ := hex_free
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hxboard
  have hfree_m : ∀ j : Fin 16, (s m).1 j ≠ some q := fun j hj ↦
    hxbad (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
  have hfree_opp : (s (1 - m)).1 ⟨4, by decide⟩ ≠ some q := fun hj ↦
    hxbad (hj ▸ Finset.mem_insert_self _ _)
  have hpq : p ≠ q := fun h ↦ hfree_m ⟨4, by decide⟩ (hp.trans (congrArg some h))
  let s' : ChessEntity → ChessPlayerState × Fin 2 := fun e ↦
    if e = m then (Function.update (s m).1 ⟨4, by decide⟩ (some q), 0)
    else (fun j ↦ if (s (1 - m)).1 j = some q then none else (s (1 - m)).1 j, 1)
  have hne : 1 - m ≠ m := by
    rcases fin2_eq_zero_or_one m with rfl | rfl <;> decide
  refine ⟨s', m, ⟨4, by decide⟩, p, q, hm1, hm0, ?_, ?_, hp, hpq, hfree_m, hfree_opp, ?_, ?_⟩ <;>
    simp [s', hne]

private lemma isChessTurnStep_invariant {s s' : ChessEntity → ChessPlayerState × Fin 2}
    (hstep : IsChessTurnStep s s') (hkings : ∀ e : ChessEntity, (s e).1 ⟨4, by decide⟩ ≠ none) :
    (s' 0).2 ≠ (s' 1).2 ∧ ∀ e : ChessEntity, (s' e).1 ⟨4, by decide⟩ ≠ none := by
  obtain ⟨m, k, _, q, -, -, hm'0, hm'1, -, -, -, hopp_king, hupd_m, hupd_opp⟩ := hstep
  constructor
  · rcases fin2_eq_zero_or_one m with rfl | rfl
    · change (s' 0).2 ≠ (s' (1 - 0)).2; rw [hm'0, hm'1]; decide
    · change (s' (1 - 1)).2 ≠ (s' 1).2; rw [hm'0, hm'1]; decide
  · intro e
    rcases eq_or_ne e m with rfl | hne
    · rw [hupd_m]
      by_cases hk : (⟨4, by decide⟩ : Fin 16) = k
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact hkings e
    · have he : e = 1 - m := by
        rcases fin2_eq_zero_or_one m with rfl | rfl <;>
          rcases fin2_eq_zero_or_one e with rfl | rfl <;> simp_all
      subst he
      rw [hupd_opp]
      dsimp only
      simp only [hopp_king, ↓reduceIte]
      exact hkings (1 - m)

private noncomputable def nextChessTurnState
    (s : ChessEntity → ChessPlayerState × Fin 2) : ChessEntity → ChessPlayerState × Fin 2 := by
  classical
  exact if h : (s 0).2 ≠ (s 1).2 ∧ ∀ e : ChessEntity, (s e).1 ⟨4, by decide⟩ ≠ none then
    Classical.choose (exists_chessTurnStep h.1 h.2)
  else s

private lemma isChessTurnStep_nextChessTurnState {s : ChessEntity → ChessPlayerState × Fin 2}
    (hturn : (s 0).2 ≠ (s 1).2) (hkings : ∀ e : ChessEntity, (s e).1 ⟨4, by decide⟩ ≠ none) :
    IsChessTurnStep s (nextChessTurnState s) := by
  classical
  dsimp only [nextChessTurnState]
  split_ifs with h
  · exact Classical.choose_spec (exists_chessTurnStep h.1 h.2)
  · exact absurd ⟨hturn, hkings⟩ h

/-- The turn-extended chess context over `(ChessPlayerState × Fin 2)` equipped with alternating
move steps from the initial board position. -/
def chessTurnExtendedContext : Set (ChessEntity × ℕ → ChessPlayerState × Fin 2) :=
  {ω | timeCurry ω 0 = initChessTurnState ∧
    ∀ t : ℕ, IsChessTurnStep (timeCurry ω t) (timeCurry ω (t + 1))}

/-- Definitional expansion of `Papers.arxiv_2509_25880.chessTurnExtendedContext`. -/
theorem chessTurnExtendedContext_def :
    chessTurnExtendedContext =
      {ω | timeCurry ω 0 = initChessTurnState ∧
        ∀ t : ℕ, IsChessTurnStep (timeCurry ω t) (timeCurry ω (t + 1))} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2509_25880.chessTurnExtendedContext`. -/
@[simp, grind =]
theorem mem_chessTurnExtendedContext {ω : ChessEntity × ℕ → ChessPlayerState × Fin 2} :
    ω ∈ chessTurnExtendedContext ↔
      timeCurry ω 0 = initChessTurnState ∧
        ∀ t : ℕ, IsChessTurnStep (timeCurry ω t) (timeCurry ω (t + 1)) := by
  rfl

/-- The board-only chess context obtained by forgetting the turn-bit coordinate of each instance in
`chessTurnExtendedContext`. -/
def chessBoardOnlyContext : Set (ChessEntity × ℕ → ChessPlayerState) :=
  {ωb | ∃ ω ∈ chessTurnExtendedContext, ωb = fun p ↦ (ω p).1}

/-- Definitional expansion of `Papers.arxiv_2509_25880.chessBoardOnlyContext`. -/
theorem chessBoardOnlyContext_def :
    chessBoardOnlyContext = {ωb | ∃ ω ∈ chessTurnExtendedContext, ωb = fun p ↦ (ω p).1} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2509_25880.chessBoardOnlyContext`. -/
@[simp, grind =]
theorem mem_chessBoardOnlyContext {ωb : ChessEntity × ℕ → ChessPlayerState} :
    ωb ∈ chessBoardOnlyContext ↔ ∃ ω ∈ chessTurnExtendedContext, ωb = fun p ↦ (ω p).1 := by
  rfl

private lemma chessTurn_invariant_at {ω : ChessEntity × ℕ → ChessPlayerState × Fin 2}
    (hω : ω ∈ chessTurnExtendedContext) (t : ℕ) :
    (timeCurry ω t 0).2 ≠ (timeCurry ω t 1).2 ∧
      ∀ e : ChessEntity, (timeCurry ω t e).1 ⟨4, by decide⟩ ≠ none := by
  induction t with
  | zero =>
    rw [(mem_chessTurnExtendedContext.mp hω).1]
    refine ⟨by decide, fun e ↦ ?_⟩
    fin_cases e <;> simp [initChessTurnState, initChessPieces]
  | succ t ih =>
    exact isChessTurnStep_invariant ((mem_chessTurnExtendedContext.mp hω).2 t) ih.2

private lemma chessTurn_bits_at {ω : ChessEntity × ℕ → ChessPlayerState × Fin 2}
    (hω : ω ∈ chessTurnExtendedContext) (t : ℕ) :
    (t % 2 = 0 → (timeCurry ω t 0).2 = 1 ∧ (timeCurry ω t 1).2 = 0) ∧
    (t % 2 = 1 → (timeCurry ω t 0).2 = 0 ∧ (timeCurry ω t 1).2 = 1) := by
  induction t with
  | zero =>
    refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
    rw [(mem_chessTurnExtendedContext.mp hω).1]
    decide
  | succ t ih =>
    obtain ⟨m, _, _, _, hm1, _, hm'0, hm'1, -⟩ := (mem_chessTurnExtendedContext.mp hω).2 t
    have hm01 : m = 0 ∨ m = 1 := by
      by_cases h : m = 0
      · exact Or.inl h
      · exact Or.inr (Fin.ext (by have := m.isLt; have : m.1 ≠ 0 := fun h' ↦ h (Fin.ext h'); omega))
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · have hbits := ih.1 h0
      rcases hm01 with rfl | rfl
      · exact ⟨fun h ↦ by omega, fun _ ↦ ⟨hm'0, hm'1⟩⟩
      · exact absurd (hbits.2.symm.trans hm1) (by decide)
    · have hbits := ih.2 h1
      rcases hm01 with rfl | rfl
      · exact absurd (hbits.1.symm.trans hm1) (by decide)
      · exact ⟨fun _ ↦ ⟨hm'1, hm'0⟩, fun h ↦ by omega⟩

/-- The turn-extended chess context is prefix-closed. -/
theorem chessTurnExtendedContext_isPrefixClosed : IsPrefixClosed chessTurnExtendedContext := by
  rw [isPrefixClosed_iff]
  intro ω hprefix
  rw [mem_chessTurnExtendedContext]
  constructor
  · obtain ⟨ω', hω', heq⟩ := hprefix 0
    have h0 : timeCurry ω 0 = timeCurry ω' 0 := funext fun e ↦ (heq e 0 le_rfl).symm
    rw [h0, (mem_chessTurnExtendedContext.mp hω').1]
  · intro t
    obtain ⟨ω', hω', heq⟩ := hprefix (t + 1)
    have ht : timeCurry ω t = timeCurry ω' t := funext fun e ↦ (heq e t (Nat.le_succ t)).symm
    have ht1 : timeCurry ω (t + 1) = timeCurry ω' (t + 1) :=
      funext fun e ↦ (heq e (t + 1) le_rfl).symm
    rw [ht, ht1]
    exact (mem_chessTurnExtendedContext.mp hω').2 t

/-- The turn-extended chess context admits an iterator. -/
theorem chessTurnExtendedContext_hasIterator : HasIterator chessTurnExtendedContext := by
  rw [hasIterator_iff_exists_total]
  refine ⟨fun s ↦ {b | IsChessTurnStep s b}, ?_⟩
  intro ω hω t
  ext b
  simp only [mem_consistencyNextStates, Order.succ_eq_add_one, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ω', hω', rfl⟩
    have hcon := mem_consistencyContext.mp hω'
    have heq : timeCurry ω' t = timeCurry ω t := funext fun e ↦ hcon.2 e t le_rfl
    rw [← heq]
    exact (mem_chessTurnExtendedContext.mp hcon.1).2 t
  · intro hb
    have hinv_b := isChessTurnStep_invariant hb (chessTurn_invariant_at hω t).2
    have htail_inv : ∀ k : ℕ,
        ((nextChessTurnState^[k] b) 0).2 ≠ ((nextChessTurnState^[k] b) 1).2 ∧
        ∀ e : ChessEntity, ((nextChessTurnState^[k] b) e).1 ⟨4, by decide⟩ ≠ none := by
      intro k
      induction k with
      | zero => exact hinv_b
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact isChessTurnStep_invariant (isChessTurnStep_nextChessTurnState ih.1 ih.2) ih.2
    let ω' : ChessEntity × ℕ → ChessPlayerState × Fin 2 := fun p ↦
      if p.2 ≤ t then ω p else nextChessTurnState^[p.2 - (t + 1)] b p.1
    refine ⟨ω', mem_consistencyContext.mpr ⟨?_, fun e s hs ↦ by simp [ω', hs]⟩, ?_⟩
    · rw [mem_chessTurnExtendedContext]
      constructor
      · funext e
        simp only [timeCurry_apply, ω', Nat.zero_le, ↓reduceIte]
        exact congrFun (mem_chessTurnExtendedContext.mp hω).1 e
      · intro u
        rcases lt_trichotomy (u + 1) (t + 1) with hlt | heq | hgt
        · have hu : u ≤ t := by omega
          have hu1 : u + 1 ≤ t := by omega
          have h1 : timeCurry ω' u = timeCurry ω u := funext fun e ↦ by simp [ω', hu]
          have h2 : timeCurry ω' (u + 1) = timeCurry ω (u + 1) :=
            funext fun e ↦ by simp [ω', hu1]
          rw [h1, h2]
          exact (mem_chessTurnExtendedContext.mp hω).2 u
        · obtain rfl : u = t := Nat.succ.inj heq
          have h1 : timeCurry ω' u = timeCurry ω u := funext fun e ↦ by simp [ω']
          have h2 : timeCurry ω' (u + 1) = b := funext fun e ↦ by simp [ω']
          rw [h1, h2]
          exact hb
        · have hu_not : ¬ u ≤ t := by omega
          have hu1_not : ¬ u + 1 ≤ t := by omega
          have h1 : timeCurry ω' u = nextChessTurnState^[u - (t + 1)] b :=
            funext fun e ↦ by simp [ω', hu_not]
          have h2 : timeCurry ω' (u + 1) = nextChessTurnState^[u - (t + 1) + 1] b := by
            funext e
            have hsub : u + 1 - (t + 1) = u - (t + 1) + 1 := by omega
            simp [ω', hu1_not, hsub]
          rw [h1, h2, Function.iterate_succ_apply']
          have hi := htail_inv (u - (t + 1))
          exact isChessTurnStep_nextChessTurnState hi.1 hi.2
    · funext e
      simp [ω']

/-- The turn-extended chess context is determinable. -/
theorem chessTurnExtendedContext_isDeterminable : IsDeterminable chessTurnExtendedContext :=
  (isDeterminable_iff_hasIterator_nat chessTurnExtendedContext_isPrefixClosed).mpr
    chessTurnExtendedContext_hasIterator

private def w1Pieces : ChessPlayerState :=
  Function.update (initChessPieces 0) ⟨12, by decide⟩ (some (3, 4))

private def w2Pieces : ChessPlayerState :=
  Function.update w1Pieces ⟨4, by decide⟩ (some (1, 4))

private def w3Pieces : ChessPlayerState :=
  Function.update w2Pieces ⟨4, by decide⟩ (some (2, 3))

private def w4Pieces : ChessPlayerState :=
  Function.update w2Pieces ⟨4, by decide⟩ (some (2, 4))

private def b1Pieces : ChessPlayerState :=
  Function.update (initChessPieces 1) ⟨12, by decide⟩ (some (4, 4))

private def b2Pieces : ChessPlayerState :=
  Function.update b1Pieces ⟨1, by decide⟩ (some (5, 2))

private def chessTriangulationState : ℕ → ChessEntity → ChessPlayerState × Fin 2
  | 0 => initChessTurnState
  | 1 => fun | 0 => (w1Pieces, 0) | 1 => (initChessPieces 1, 1)
  | 2 => fun | 0 => (w1Pieces, 1) | 1 => (b1Pieces, 0)
  | 3 => fun | 0 => (w2Pieces, 0) | 1 => (b1Pieces, 1)
  | 4 => fun | 0 => (w2Pieces, 1) | 1 => (b2Pieces, 0)
  | 5 => fun | 0 => (w3Pieces, 0) | 1 => (b2Pieces, 1)
  | 6 => fun | 0 => (w3Pieces, 1) | 1 => (b1Pieces, 0)
  | 7 => fun | 0 => (w4Pieces, 0) | 1 => (b1Pieces, 1)
  | 8 => fun | 0 => (w4Pieces, 1) | 1 => (b2Pieces, 0)
  | 9 => fun | 0 => (w2Pieces, 0) | 1 => (b2Pieces, 1)
  | t + 10 =>
    match t % 4 with
    | 0 => fun | 0 => (w2Pieces, 1) | 1 => (b1Pieces, 0)
    | 1 => fun | 0 => (w4Pieces, 0) | 1 => (b1Pieces, 1)
    | 2 => fun | 0 => (w4Pieces, 1) | 1 => (b2Pieces, 0)
    | _ => fun | 0 => (w2Pieces, 0) | 1 => (b2Pieces, 1)

private def chessTriangulationInstance : ChessEntity × ℕ → ChessPlayerState × Fin 2 :=
  fun p ↦ chessTriangulationState p.2 p.1

private lemma step_white {w w' b : ChessPlayerState} (k : Fin 16) (p q : Fin 8 × Fin 8)
    (hp : w k = some p) (hpq : p ≠ q) (hfree : ∀ j : Fin 16, w j ≠ some q)
    (hking : b ⟨4, by decide⟩ ≠ some q) (hw' : ∀ j : Fin 16, w' j = Function.update w k (some q) j)
    (hb : ∀ j : Fin 16, b j ≠ some q) :
    IsChessTurnStep (fun | 0 => (w, 1) | 1 => (b, 0)) (fun | 0 => (w', 0) | 1 => (b, 1)) := by
  refine ⟨0, k, p, q, rfl, rfl, rfl, rfl, hp, hpq, hfree, hking, funext hw', ?_⟩
  funext j
  change b j = if b j = some q then none else b j
  simp [hb j]

private lemma step_black {w b b' : ChessPlayerState} (k : Fin 16) (p q : Fin 8 × Fin 8)
    (hp : b k = some p) (hpq : p ≠ q) (hfree : ∀ j : Fin 16, b j ≠ some q)
    (hking : w ⟨4, by decide⟩ ≠ some q) (hb' : ∀ j : Fin 16, b' j = Function.update b k (some q) j)
    (hw : ∀ j : Fin 16, w j ≠ some q) :
    IsChessTurnStep (fun | 0 => (w, 0) | 1 => (b, 1)) (fun | 0 => (w, 1) | 1 => (b', 0)) := by
  refine ⟨1, k, p, q, rfl, rfl, rfl, rfl, hp, hpq, hfree, hking, funext hb', ?_⟩
  funext j
  change w j = if w j = some q then none else w j
  simp [hw j]

private lemma chessTriangulationInstance_mem :
    chessTriangulationInstance ∈ chessTurnExtendedContext := by
  rw [mem_chessTurnExtendedContext]
  refine ⟨rfl, fun t ↦ ?_⟩
  change IsChessTurnStep (chessTriangulationState t) (chessTriangulationState (t + 1))
  match t with
  | 0 =>
    exact step_white ⟨12, by decide⟩ (1, 4) (3, 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 1 =>
    exact step_black ⟨12, by decide⟩ (6, 4) (4, 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 2 =>
    exact step_white ⟨4, by decide⟩ (0, 4) (1, 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 3 =>
    exact step_black ⟨1, by decide⟩ (7, 1) (5, 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 4 =>
    exact step_white ⟨4, by decide⟩ (1, 4) (2, 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 5 =>
    exact step_black ⟨1, by decide⟩ (5, 2) (7, 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 6 =>
    exact step_white ⟨4, by decide⟩ (2, 3) (2, 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 7 =>
    exact step_black ⟨1, by decide⟩ (7, 1) (5, 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 8 =>
    exact step_white ⟨4, by decide⟩ (2, 4) (1, 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 9 =>
    exact step_black ⟨1, by decide⟩ (5, 2) (7, 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | k + 10 =>
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have hk1 : (k + 1) % 4 = 1 := by omega
      simp only [chessTriangulationState, h0, hk1]
      exact step_white ⟨4, by decide⟩ (1, 4) (2, 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hk1 : (k + 1) % 4 = 2 := by omega
      simp only [chessTriangulationState, h1, hk1]
      exact step_black ⟨1, by decide⟩ (7, 1) (5, 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hk1 : (k + 1) % 4 = 3 := by omega
      simp only [chessTriangulationState, h2, hk1]
      exact step_white ⟨4, by decide⟩ (2, 4) (1, 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hk1 : (k + 1) % 4 = 0 := by omega
      simp only [chessTriangulationState, h3, hk1]
      exact step_black ⟨1, by decide⟩ (5, 2) (7, 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The turn-extended chess context is nonempty. -/
theorem chessTurnExtendedContext_nonempty : chessTurnExtendedContext.Nonempty :=
  ⟨chessTriangulationInstance, chessTriangulationInstance_mem⟩

/-- The board-only chess context is nonempty. -/
theorem chessBoardOnlyContext_nonempty : chessBoardOnlyContext.Nonempty :=
  ⟨fun p ↦ (chessTriangulationInstance p).1,
    chessTriangulationInstance, chessTriangulationInstance_mem, rfl⟩

/-- The board-only chess context is not determinable: after reaching the same board position at
an even step (`t = 4`, White to move) and an odd step (`t' = 9`, Black to move), the allowed
next-step board transitions differ. -/
theorem chessBoardOnlyContext_not_isDeterminable : ¬ IsDeterminable chessBoardOnlyContext := by
  intro hdet
  let ωb : ChessEntity × ℕ → ChessPlayerState := fun p ↦ (chessTriangulationInstance p).1
  have hωb : ωb ∈ chessBoardOnlyContext :=
    ⟨chessTriangulationInstance, chessTriangulationInstance_mem, rfl⟩
  have heq : timeCurry ωb 4 = timeCurry ωb 9 := by
    funext e j
    fin_cases e <;> rfl
  obtain ⟨e, hfut⟩ := isDeterminable_iff_exists_orderIso.mp hdet ωb hωb ωb hωb 4 9 heq
  have hmem : futureRestrict 4 ωb ∈ futureSet chessBoardOnlyContext ωb 4 :=
    futureRestrict_mem_futureSet hωb 4
  rw [hfut] at hmem
  obtain ⟨g, ⟨ωb', hωb', rfl⟩, hgf⟩ := hmem
  have he4 : e ⟨5, by decide⟩ = ⟨10, by decide⟩ := by
    simpa [Order.succ_eq_add_one] using orderIso_Ici_apply_succ e
  have hat := congrFun (congrFun hgf ⟨5, by decide⟩) 0
  dsimp only [Function.comp_apply] at hat
  rw [he4] at hat
  simp only [futureRestrict_apply, timeCurry_apply] at hat
  obtain ⟨ω', hω', rfl⟩ := mem_chessBoardOnlyContext.mp (consistencyContext_subset _ _ _ hωb')
  have hcon_board : (ω' (0, 9)).1 = ωb (0, 9) :=
    (mem_consistencyContext.mp hωb').2 0 9 le_rfl
  have hbits9 := (chessTurn_bits_at hω' 9).2 (by decide)
  obtain ⟨m, _, _, q, hm1, -, -, -, -, -, -, -, -, hupd_opp⟩ :=
    (mem_chessTurnExtendedContext.mp hω').2 9
  have hm : m = 1 := by
    by_cases h : m = 0
    · subst h; exact absurd (hbits9.1.symm.trans hm1) (by decide)
    · exact Fin.ext (by have := m.isLt; have : m.1 ≠ 0 := fun h' ↦ h (Fin.ext h'); omega)
  subst hm
  have hw_upd : (ω' (0, 10)).1 =
      fun j ↦ if (ω' (0, 9)).1 j = some q then none else (ω' (0, 9)).1 j := by
    change (timeCurry ω' (9 + 1) (1 - 1)).1 = _
    exact hupd_opp
  have hking9 : (ω' (0, 9)).1 ⟨4, by decide⟩ = some (1, 4) := by
    rw [hcon_board]; decide
  have hking5 : ωb (0, 5) ⟨4, by decide⟩ = some (2, 3) := by decide
  have hking10 := congrFun hat ⟨4, by decide⟩
  change (ω' (0, 10)).1 ⟨4, by decide⟩ = ωb (0, 5) ⟨4, by decide⟩ at hking10
  rw [hw_upd] at hking10
  dsimp only at hking10
  rw [hking9, hking5] at hking10
  split_ifs at hking10
  exact absurd hking10 (by decide)

end ChessExample

end Papers.arxiv_2509_25880
