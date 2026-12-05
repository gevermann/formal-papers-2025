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

public import Papers.arxiv_2509_05844.AturanGame4Main

/-!
# Soundness of `legalMoves3`, $D_4$ Symmetry Equivariance, and Direct Theorem 3

This module proves:
* `mem_legalMoves3_iff`: `m ∈ legalMoves3 b p ↔ isLegalMove3 b p m = true`, establishing that
  the universal quantifier `∀ mb ∈ legalMoves3 b .black` in `ForcesWhiteWin3` ranges over every
  legal Black move on the $3 \times 3$ board.
* $D_4$ symmetry equivariance of all $3 \times 3$ rules (`BoardSym.hasRoad_applyBoard`,
  `BoardSym.isFull_applyBoard`, `BoardSym.flatCount_applyBoard`, `BoardSym.isWin_applyBoard`,
  `BoardSym.isLegalMove3_applyBoard`, `BoardSym.applyMove3_applyBoard`) and of forced wins
  (`ForcesWhiteWin3.applySym`).
* `white_forced_win_direct`: direct, symmetry-unwrapped **Theorem 3**—for every pair of distinct
  starting squares `(qB, qW)` on the $3 \times 3$ board, there exists a legal Turn-2 White
  flat-stone placement `qW2` after which White directly forces a win within $6$ Black–White rounds.
* `white_forced_win_corner_opening`: corollary for the standard Tak corner opening (Appendix,
  p. 8, line 767).
-/

@[expose] public section

namespace Papers.arxiv_2509_05844

/-! ## Soundness and Completeness of `legalMoves3` -/

private theorem mem_addDirSlide1_iff (b : Board3) (q : Sq3) (d : Direction) (acc : List Move3)
    (m : Move3) :
    m ∈ addDirSlide1 b q d acc ↔
      (m = .slide q d .d1 ∧
        ∃ q₁, stepSq1 q d = some q₁ ∧ b.isStackable q₁ = true) ∨ m ∈ acc := by
  rw [addDirSlide1_def]
  cases h : stepSq1 q d with
  | none =>
    simp
  | some q₁ =>
    dsimp only
    cases hs : b.isStackable q₁ with
    | false =>
      simp [hs]
    | true =>
      simp [hs]

private theorem mem_addDirSlides_iff (b : Board3) (q : Sq3) (hlen : ℕ) (hge2 : 2 ≤ hlen)
    (d : Direction) (acc : List Move3) (m : Move3) :
    m ∈ addDirSlides b q hlen d acc ↔
      (∃ dp : DropPattern3, m = .slide q d dp ∧
        dp.total ≤ hlen ∧
        match dp with
        | .d1 | .d2 | .d3 =>
          ∃ q₁, stepSq1 q d = some q₁ ∧ b.isStackable q₁ = true
        | .d11 | .d21 | .d12 =>
          ∃ q₁ q₂, stepSq1 q d = some q₁ ∧ stepSq1 q₁ d = some q₂ ∧
            b.isStackable q₁ = true ∧ b.isStackable q₂ = true
        | .d111 => False) ∨ m ∈ acc := by
  rw [addDirSlides_def]
  cases h1 : stepSq1 q d with
  | none =>
    simp only
    constructor
    · intro hm; exact Or.inr hm
    · rintro (⟨dp, _, _, hdp⟩ | hm)
      · cases dp <;> simp at hdp
      · exact hm
  | some q₁ =>
    dsimp only
    cases hs1 : b.isStackable q₁ with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      constructor
      · intro hm; exact Or.inr hm
      · rintro (⟨dp, _, _, hdp⟩ | hm)
        · cases dp <;> simp [hs1] at hdp
        · exact hm
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h2 : stepSq1 q₁ d with
      | none =>
        dsimp only
        constructor
        · intro hm
          cases h3 : Nat.blt hlen 3 with
          | true =>
            simp only [h3, ↓reduceIte] at hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact Or.inl ⟨.d1, rfl, by simp; omega, q₁, rfl, hs1⟩
            · rcases List.mem_cons.mp hm with rfl | hm
              · exact Or.inl ⟨.d2, rfl, by simp; omega, q₁, rfl, hs1⟩
              · exact Or.inr hm
          | false =>
            have h3' : 3 ≤ hlen := by
              have hne := Bool.eq_false_iff.mp h3
              by_contra hlt
              exact hne (by rw [Nat.blt_eq]; omega)
            simp only [h3, Bool.false_eq_true, ↓reduceIte] at hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact Or.inl ⟨.d3, rfl, h3', q₁, rfl, hs1⟩
            · rcases List.mem_cons.mp hm with rfl | hm
              · exact Or.inl ⟨.d1, rfl, by simp; omega, q₁, rfl, hs1⟩
              · rcases List.mem_cons.mp hm with rfl | hm
                · exact Or.inl ⟨.d2, rfl, by simp; omega, q₁, rfl, hs1⟩
                · exact Or.inr hm
        · rintro (⟨dp, rfl, htot, hdp⟩ | hm)
          · cases dp with
            | d1 => cases Nat.blt hlen 3 <;> simp
            | d2 => cases Nat.blt hlen 3 <;> simp
            | d3 =>
              have h3 : Nat.blt hlen 3 = false :=
                Bool.eq_false_iff.mpr (fun h => by rw [Nat.blt_eq] at h; simp at htot; omega)
              simp [h3]
            | d11 | d21 | d12 => simp [h2] at hdp
            | d111 => exact False.elim hdp
          · cases Nat.blt hlen 3 <;> simp [hm]
      | some q₂ =>
        dsimp only
        cases hs2 : b.isStackable q₂ with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          constructor
          · intro hm
            cases h3 : Nat.blt hlen 3 with
            | true =>
              simp only [h3, ↓reduceIte] at hm
              rcases List.mem_cons.mp hm with rfl | hm
              · exact Or.inl ⟨.d1, rfl, by simp; omega, q₁, rfl, hs1⟩
              · rcases List.mem_cons.mp hm with rfl | hm
                · exact Or.inl ⟨.d2, rfl, by simp; omega, q₁, rfl, hs1⟩
                · exact Or.inr hm
            | false =>
              have h3' : 3 ≤ hlen := by
                have hne := Bool.eq_false_iff.mp h3
                by_contra hlt
                exact hne (by rw [Nat.blt_eq]; omega)
              simp only [h3, Bool.false_eq_true, ↓reduceIte] at hm
              rcases List.mem_cons.mp hm with rfl | hm
              · exact Or.inl ⟨.d3, rfl, h3', q₁, rfl, hs1⟩
              · rcases List.mem_cons.mp hm with rfl | hm
                · exact Or.inl ⟨.d1, rfl, by simp; omega, q₁, rfl, hs1⟩
                · rcases List.mem_cons.mp hm with rfl | hm
                  · exact Or.inl ⟨.d2, rfl, by simp; omega, q₁, rfl, hs1⟩
                  · exact Or.inr hm
          · rintro (⟨dp, rfl, htot, hdp⟩ | hm)
            · cases dp with
              | d1 => cases Nat.blt hlen 3 <;> simp
              | d2 => cases Nat.blt hlen 3 <;> simp
              | d3 =>
                have h3 : Nat.blt hlen 3 = false :=
                  Bool.eq_false_iff.mpr (fun h => by rw [Nat.blt_eq] at h; simp at htot; omega)
                simp [h3]
              | d11 | d21 | d12 => simp [h2, hs2] at hdp
              | d111 => exact False.elim hdp
            · cases Nat.blt hlen 3 <;> simp [hm]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro hm
            cases h3 : Nat.blt hlen 3 with
            | true =>
              simp only [h3, ↓reduceIte] at hm
              rcases List.mem_cons.mp hm with rfl | hm
              · exact Or.inl ⟨.d11, rfl, by simp; omega, q₁, q₂, rfl, h2, hs1, hs2⟩
              · rcases List.mem_cons.mp hm with rfl | hm
                · exact Or.inl ⟨.d1, rfl, by simp; omega, q₁, rfl, hs1⟩
                · rcases List.mem_cons.mp hm with rfl | hm
                  · exact Or.inl ⟨.d2, rfl, by simp; omega, q₁, rfl, hs1⟩
                  · exact Or.inr hm
            | false =>
              have h3' : 3 ≤ hlen := by
                have hne := Bool.eq_false_iff.mp h3
                by_contra hlt
                exact hne (by rw [Nat.blt_eq]; omega)
              simp only [h3, Bool.false_eq_true, ↓reduceIte] at hm
              rcases List.mem_cons.mp hm with rfl | hm
              · exact Or.inl ⟨.d12, rfl, h3', q₁, q₂, rfl, h2, hs1, hs2⟩
              · rcases List.mem_cons.mp hm with rfl | hm
                · exact Or.inl ⟨.d21, rfl, h3', q₁, q₂, rfl, h2, hs1, hs2⟩
                · rcases List.mem_cons.mp hm with rfl | hm
                  · exact Or.inl ⟨.d11, rfl, by simp; omega, q₁, q₂, rfl, h2, hs1, hs2⟩
                  · rcases List.mem_cons.mp hm with rfl | hm
                    · exact Or.inl ⟨.d3, rfl, h3', q₁, rfl, hs1⟩
                    · rcases List.mem_cons.mp hm with rfl | hm
                      · exact Or.inl ⟨.d1, rfl, by simp; omega, q₁, rfl, hs1⟩
                      · rcases List.mem_cons.mp hm with rfl | hm
                        · exact Or.inl ⟨.d2, rfl, by simp; omega, q₁, rfl, hs1⟩
                        · exact Or.inr hm
          · rintro (⟨dp, rfl, htot, hdp⟩ | hm)
            · cases dp with
              | d1 => cases Nat.blt hlen 3 <;> simp
              | d2 => cases Nat.blt hlen 3 <;> simp
              | d11 => cases Nat.blt hlen 3 <;> simp
              | d3 | d21 | d12 =>
                have h3 : Nat.blt hlen 3 = false :=
                  Bool.eq_false_iff.mpr (fun h => by rw [Nat.blt_eq] at h; simp at htot; omega)
                simp [h3]
              | d111 => exact False.elim hdp
            · cases Nat.blt hlen 3 <;> simp [hm]

/-- The source square of a $3 \times 3$ move `m : Move3`. -/
def Move3.sourceSq : Move3 → Sq3
  | .place q _ => q
  | .slide q _ _ => q

private theorem player_fastEq_iff (p₁ p₂ : Player) :
    Player.fastEq p₁ p₂ = true ↔ p₁ = p₂ := by
  cases p₁ <;> cases p₂ <;> decide

private theorem board3_controls_iff (b : Board3) (p : Player) (q : Sq3) :
    b.controls p q = true ↔ ∃ pc rest, b.get q = pc :: rest ∧ pc.owner = p := by
  rw [Board3.controls_def]
  cases h : b.get q with
  | nil => simp
  | cons pc rest =>
    rcases pc with ⟨o, k⟩
    cases o <;> cases p <;> simp

private theorem mem_addSqMoves_iff (b : Board3) (p : Player) (q : Sq3) (acc : List Move3)
    (m : Move3) :
    m ∈ addSqMoves b p q acc ↔ (m.sourceSq = q ∧ isLegalMove3 b p m = true) ∨ m ∈ acc := by
  rw [addSqMoves_def]
  cases hq : b.get q with
  | nil =>
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inl ⟨rfl, by rw [isLegalMove3_place, hq]; rfl⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl ⟨rfl, by rw [isLegalMove3_place, hq]; rfl⟩
        · exact Or.inr hm
    · rintro (⟨hsrc, hleg⟩ | hm)
      · cases m with
        | place q' st =>
          simp only [Move3.sourceSq] at hsrc
          subst hsrc
          cases st <;> simp
        | slide q' d dp =>
          simp only [Move3.sourceSq] at hsrc
          subst hsrc
          rw [isLegalMove3_slide, Board3.controls_def, hq] at hleg
          simp at hleg
      · simp [hm]
  | cons pc rest =>
    cases rest with
    | nil =>
      cases hown : Player.fastEq pc.owner p with
      | false =>
        have hne : pc.owner ≠ p := by
          intro heq
          rw [← player_fastEq_iff] at heq
          rw [heq] at hown
          contradiction
        simp only [hown, Bool.not_false, ↓reduceIte]
        constructor
        · intro hm; exact Or.inr hm
        · rintro (⟨hsrc, hleg⟩ | hm)
          · cases m with
            | place q' st =>
              simp only [Move3.sourceSq] at hsrc; subst hsrc
              rw [isLegalMove3_place, hq] at hleg
              simp at hleg
            | slide q' d dp =>
              simp only [Move3.sourceSq] at hsrc; subst hsrc
              have hc : b.controls p q' = false := by
                rw [Board3.controls_def, hq]
                rcases pc with ⟨o, k⟩
                cases o <;> cases p <;> simp at hne ⊢
              rw [isLegalMove3_slide, hc] at hleg
              simp at hleg
          · exact hm
      | true =>
        have heq : pc.owner = p := (player_fastEq_iff _ _).mp hown
        have hc : b.controls p q = true := (board3_controls_iff b p q).mpr ⟨pc, [], hq, heq⟩
        simp only [hown, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_addDirSlide1_iff]
        constructor
        · intro hm
          rcases hm with ⟨rfl, q₁, hst, hsk⟩ | ⟨rfl, q₁, hst, hsk⟩ |
              ⟨rfl, q₁, hst, hsk⟩ | ⟨rfl, q₁, hst, hsk⟩ | hm
          · exact Or.inl ⟨rfl, by rw [isLegalMove3_slide, hc, hq]; simp [hst, hsk]⟩
          · exact Or.inl ⟨rfl, by rw [isLegalMove3_slide, hc, hq]; simp [hst, hsk]⟩
          · exact Or.inl ⟨rfl, by rw [isLegalMove3_slide, hc, hq]; simp [hst, hsk]⟩
          · exact Or.inl ⟨rfl, by rw [isLegalMove3_slide, hc, hq]; simp [hst, hsk]⟩
          · exact Or.inr hm
        · rintro (⟨hsrc, hleg⟩ | hm)
          · cases m with
            | place q' st =>
              simp only [Move3.sourceSq] at hsrc; subst hsrc
              rw [isLegalMove3_place, hq] at hleg
              simp at hleg
            | slide q' d dp =>
              simp only [Move3.sourceSq] at hsrc; subst hsrc
              rw [isLegalMove3_slide, hc, hq] at hleg
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                List.length_cons, List.length_nil, Nat.zero_add] at hleg
              cases dp with
              | d1 =>
                simp only [DropPattern3.total_d1, Nat.blt_eq, Nat.lt_irrefl, ↓reduceIte] at hleg
                cases hst : stepSq1 q' d with
                | none => simp [hst] at hleg
                | some q₁ =>
                  simp only [hst] at hleg
                  cases d
                  · exact Or.inl ⟨rfl, q₁, hst, hleg⟩
                  · exact Or.inr (Or.inl ⟨rfl, q₁, hst, hleg⟩)
                  · exact Or.inr (Or.inr (Or.inl ⟨rfl, q₁, hst, hleg⟩))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, q₁, hst, hleg⟩)))
              | d2 | d11 | d3 | d21 | d12 | d111 =>
                simp [Nat.blt_eq] at hleg
          · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
    | cons pc₂ rest₂ =>
      have hge2 : 2 ≤ (pc₂ :: rest₂).length + 1 := by simp
      cases hown : Player.fastEq pc.owner p with
      | false =>
        have hne : pc.owner ≠ p := by
          intro heq
          rw [← player_fastEq_iff] at heq
          rw [heq] at hown
          contradiction
        simp only [hown, Bool.not_false, ↓reduceIte]
        constructor
        · intro hm; exact Or.inr hm
        · rintro (⟨hsrc, hleg⟩ | hm)
          · cases m with
            | place q' st =>
              simp only [Move3.sourceSq] at hsrc; subst hsrc
              rw [isLegalMove3_place, hq] at hleg
              simp at hleg
            | slide q' d dp =>
              simp only [Move3.sourceSq] at hsrc; subst hsrc
              have hc : b.controls p q' = false := by
                rw [Board3.controls_def, hq]
                rcases pc with ⟨o, k⟩
                cases o <;> cases p <;> simp at hne ⊢
              rw [isLegalMove3_slide, hc] at hleg
              simp at hleg
          · exact hm
      | true =>
        have heq : pc.owner = p := (player_fastEq_iff _ _).mp hown
        have hc : b.controls p q = true :=
          (board3_controls_iff b p q).mpr ⟨pc, pc₂ :: rest₂, hq, heq⟩
        have hlen_eq : (b.get q).length = (pc₂ :: rest₂).length + 1 := by simp [hq]
        simp only [hown, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          mem_addDirSlides_iff _ _ _ hge2]
        constructor
        · intro hm
          have handle : ∀ d : Direction,
              (∃ dp : DropPattern3, m = .slide q d dp ∧
                dp.total ≤ (pc₂ :: rest₂).length + 1 ∧
                match dp with
                | .d1 | .d2 | .d3 => ∃ q₁, stepSq1 q d = some q₁ ∧ b.isStackable q₁ = true
                | .d11 | .d21 | .d12 =>
                  ∃ q₁ q₂, stepSq1 q d = some q₁ ∧ stepSq1 q₁ d = some q₂ ∧
                    b.isStackable q₁ = true ∧ b.isStackable q₂ = true
                | .d111 => False) → m.sourceSq = q ∧ isLegalMove3 b p m = true := by
            rintro d ⟨dp, rfl, htot, hdp⟩
            refine ⟨rfl, ?_⟩
            have hblt : Nat.blt (b.get q).length dp.total = false := by
              rw [hlen_eq]
              exact Bool.eq_false_iff.mpr (fun h => by rw [Nat.blt_eq] at h; omega)
            rw [isLegalMove3_slide, hc]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hblt]
            cases dp with
            | d1 | d2 | d3 =>
              rcases hdp with ⟨q₁, hst, hsk⟩; simp [hst, hsk]
            | d11 | d21 | d12 =>
              rcases hdp with ⟨q₁, q₂, hst1, hst2, hsk1, hsk2⟩; simp [hst1, hst2, hsk1, hsk2]
            | d111 => exact False.elim hdp
          rcases hm with h | h | h | h | hm
          · exact Or.inl (handle .north h)
          · exact Or.inl (handle .south h)
          · exact Or.inl (handle .east h)
          · exact Or.inl (handle .west h)
          · exact Or.inr hm
        · rintro (⟨hsrc, hleg⟩ | hm)
          · cases m with
            | place q' st =>
              simp only [Move3.sourceSq] at hsrc; subst hsrc
              rw [isLegalMove3_place, hq] at hleg
              simp at hleg
            | slide q' d dp =>
              simp only [Move3.sourceSq] at hsrc; subst hsrc
              rw [isLegalMove3_slide, hc] at hleg
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleg
              cases hblt : Nat.blt (b.get q').length dp.total with
              | true => simp [hblt] at hleg
              | false =>
                simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hleg
                have htot : dp.total ≤ (pc₂ :: rest₂).length + 1 := by
                  have hne := Bool.eq_false_iff.mp hblt
                  rw [hlen_eq] at hne
                  by_contra hlt
                  exact hne (by rw [Nat.blt_eq]; omega)
                let slideOk : DropPattern3 → Prop
                  | .d1 | .d2 | .d3 => ∃ q₁, stepSq1 q' d = some q₁ ∧ b.isStackable q₁ = true
                  | .d11 | .d21 | .d12 =>
                    ∃ q₁ q₂, stepSq1 q' d = some q₁ ∧ stepSq1 q₁ d = some q₂ ∧
                      b.isStackable q₁ = true ∧ b.isStackable q₂ = true
                  | .d111 => False
                have hdp : slideOk dp := by
                  cases dp with
                  | d1 | d2 | d3 =>
                    dsimp only [slideOk] at hleg ⊢
                    cases h1 : stepSq1 q' d with
                    | none => simp [h1] at hleg
                    | some q₁ =>
                      simp only [h1] at hleg
                      exact ⟨q₁, rfl, hleg⟩
                  | d11 | d21 | d12 =>
                    dsimp only [slideOk] at hleg ⊢
                    cases h1 : stepSq1 q' d with
                    | none => simp [h1] at hleg
                    | some q₁ =>
                      cases h2 : stepSq1 q₁ d with
                      | none => simp [h1, h2] at hleg
                      | some q₂ =>
                        simp only [h1, h2, Bool.and_eq_true] at hleg
                        exact ⟨q₁, q₂, rfl, h2, hleg.1, hleg.2⟩
                  | d111 => simp at hleg
                cases d
                · exact Or.inl ⟨dp, rfl, htot, hdp⟩
                · exact Or.inr (Or.inl ⟨dp, rfl, htot, hdp⟩)
                · exact Or.inr (Or.inr (Or.inl ⟨dp, rfl, htot, hdp⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨dp, rfl, htot, hdp⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))

/-- Soundness and completeness of `legalMoves3`: a move `m : Move3` appears in `legalMoves3 b p`
if and only if `isLegalMove3 b p m = true`. Consequently, `ForcesWhiteWin3` universally quantifies
over every legal Black move. -/
theorem mem_legalMoves3_iff (b : Board3) (p : Player) (m : Move3) :
    m ∈ legalMoves3 b p ↔ isLegalMove3 b p m = true := by
  rw [legalMoves3_def]
  simp only [mem_addSqMoves_iff, List.not_mem_nil, or_false]
  cases h : m.sourceSq <;> simp

/-! ## $D_4$ Symmetry Equivariance of Rules and Forced Wins -/

private theorem BoardSym.stepSq1_applySq (s : BoardSym) (q : Sq3) (d : Direction) :
    stepSq1 (s.applySq q) (s.applyDir d) = (stepSq1 q d).map s.applySq := by
  revert s q d
  decide

theorem BoardSym.isRoadSq_applyBoard (s : BoardSym) (b : Board3) (p : Player) (q : Sq3) :
    (s.applyBoard b).isRoadSq p q = b.isRoadSq p (s.inv.applySq q) := by
  rw [Board3.isRoadSq_def, Board3.isRoadSq_def, BoardSym.get_applyBoard]

private theorem BoardSym.isFlatSq_applyBoard (s : BoardSym) (b : Board3) (p : Player) (q : Sq3) :
    (s.applyBoard b).isFlatSq p q = b.isFlatSq p (s.inv.applySq q) := by
  rw [Board3.isFlatSq_def, Board3.isFlatSq_def, BoardSym.get_applyBoard]

private theorem BoardSym.controls_applyBoard (s : BoardSym) (b : Board3) (p : Player) (q : Sq3) :
    (s.applyBoard b).controls p q = b.controls p (s.inv.applySq q) := by
  rw [Board3.controls_def, Board3.controls_def, BoardSym.get_applyBoard]

private theorem BoardSym.isStackable_applyBoard (s : BoardSym) (b : Board3) (q : Sq3) :
    (s.applyBoard b).isStackable q = b.isStackable (s.inv.applySq q) := by
  rw [Board3.isStackable_def, Board3.isStackable_def, BoardSym.get_applyBoard]

private theorem road_bool_sym_equiv (s : BoardSym) (f : Sq3 → Bool) :
    let ns (g : Sq3 → Bool) :=
      (g .a1 && g .a2 && g .a3) || (g .b1 && g .b2 && g .b3) || (g .c1 && g .c2 && g .c3) ||
      (g .a2 && g .b2 && ((g .a1 && g .b3) || (g .b1 && g .a3))) ||
      (g .b2 && g .c2 && ((g .b1 && g .c3) || (g .c1 && g .b3))) ||
      (g .a2 && g .b2 && g .c2 && ((g .a1 && g .c3) || (g .c1 && g .a3)))
    let ew (g : Sq3 → Bool) :=
      (g .a1 && g .b1 && g .c1) || (g .a2 && g .b2 && g .c2) || (g .a3 && g .b3 && g .c3) ||
      (g .b1 && g .b2 && ((g .a1 && g .c2) || (g .a2 && g .c1))) ||
      (g .b2 && g .b3 && ((g .a2 && g .c3) || (g .a3 && g .c2))) ||
      (g .b1 && g .b2 && g .b3 && ((g .a1 && g .c3) || (g .a3 && g .c1)))
    (ns (fun q => f (s.inv.applySq q)) || ew (fun q => f (s.inv.applySq q))) =
      (ns f || ew f) := by
  have h : ∀ (s : BoardSym) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Bool),
      let g : Sq3 → Bool
        | .a1 => a1 | .a2 => a2 | .a3 => a3
        | .b1 => b1 | .b2 => b2 | .b3 => b3
        | .c1 => c1 | .c2 => c2 | .c3 => c3
      let ns (h : Sq3 → Bool) :=
        (h .a1 && h .a2 && h .a3) || (h .b1 && h .b2 && h .b3) || (h .c1 && h .c2 && h .c3) ||
        (h .a2 && h .b2 && ((h .a1 && h .b3) || (h .b1 && h .a3))) ||
        (h .b2 && h .c2 && ((h .b1 && h .c3) || (h .c1 && h .b3))) ||
        (h .a2 && h .b2 && h .c2 && ((h .a1 && h .c3) || (h .c1 && h .a3)))
      let ew (h : Sq3 → Bool) :=
        (h .a1 && h .b1 && h .c1) || (h .a2 && h .b2 && h .c2) || (h .a3 && h .b3 && h .c3) ||
        (h .b1 && h .b2 && ((h .a1 && h .c2) || (h .a2 && h .c1))) ||
        (h .b2 && h .b3 && ((h .a2 && h .c3) || (h .a3 && h .c2))) ||
        (h .b1 && h .b2 && h .b3 && ((h .a1 && h .c3) || (h .a3 && h .c1)))
      (ns (fun q => g (s.inv.applySq q)) || ew (fun q => g (s.inv.applySq q))) =
        (ns g || ew g) := by
    decide
  have hfg : ∀ q : Sq3, (match q with
      | .a1 => f .a1 | .a2 => f .a2 | .a3 => f .a3
      | .b1 => f .b1 | .b2 => f .b2 | .b3 => f .b3
      | .c1 => f .c1 | .c2 => f .c2 | .c3 => f .c3) = f q := by
    intro q; cases q <;> rfl
  simpa only [hfg] using
    h s (f .a1) (f .a2) (f .a3) (f .b1) (f .b2) (f .b3) (f .c1) (f .c2) (f .c3)

/-- $D_4$ board symmetries preserve winning roads (`Board3.hasRoad`). -/
theorem BoardSym.hasRoad_applyBoard (s : BoardSym) (b : Board3) (p : Player) :
    (s.applyBoard b).hasRoad p = b.hasRoad p := by
  rw [Board3.hasRoad_def, Board3.hasRoad_def, Board3.hasNorthSouthRoad_def,
    Board3.hasNorthSouthRoad_def, Board3.hasEastWestRoad_def, Board3.hasEastWestRoad_def]
  simp only [BoardSym.isRoadSq_applyBoard]
  exact road_bool_sym_equiv s (b.isRoadSq p)

/-- $D_4$ board symmetries preserve full-board status (`Board3.isFull`). -/
theorem BoardSym.isFull_applyBoard (s : BoardSym) (b : Board3) :
    (s.applyBoard b).isFull = b.isFull := by
  have h : ∀ (s : BoardSym) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Bool),
      let g : Sq3 → Bool
        | .a1 => a1 | .a2 => a2 | .a3 => a3
        | .b1 => b1 | .b2 => b2 | .b3 => b3
        | .c1 => c1 | .c2 => c2 | .c3 => c3
      (g (s.inv.applySq .a1) && g (s.inv.applySq .a2) && g (s.inv.applySq .a3) &&
       g (s.inv.applySq .b1) && g (s.inv.applySq .b2) && g (s.inv.applySq .b3) &&
       g (s.inv.applySq .c1) && g (s.inv.applySq .c2) && g (s.inv.applySq .c3)) =
      (a1 && a2 && a3 && b1 && b2 && b3 && c1 && c2 && c3) := by
    decide
  let f : Sq3 → Bool := fun q => !(b.get q).isEmpty
  have hfg : ∀ q : Sq3, (match q with
      | .a1 => f .a1 | .a2 => f .a2 | .a3 => f .a3
      | .b1 => f .b1 | .b2 => f .b2 | .b3 => f .b3
      | .c1 => f .c1 | .c2 => f .c2 | .c3 => f .c3) = f q := by
    intro q; cases q <;> rfl
  rw [Board3.isFull_def, Board3.isFull_def]
  simp only [BoardSym.get_applyBoard]
  simpa only [hfg, f] using
    h s (f .a1) (f .a2) (f .a3) (f .b1) (f .b2) (f .b3) (f .c1) (f .c2) (f .c3)

/-- $D_4$ board symmetries preserve flat-stone counts (`Board3.flatCount`). -/
theorem BoardSym.flatCount_applyBoard (s : BoardSym) (b : Board3) (p : Player) :
    (s.applyBoard b).flatCount p = b.flatCount p := by
  have h : ∀ (s : BoardSym) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Bool),
      let g : Sq3 → Bool
        | .a1 => a1 | .a2 => a2 | .a3 => a3
        | .b1 => b1 | .b2 => b2 | .b3 => b3
        | .c1 => c1 | .c2 => c2 | .c3 => c3
      let cnt (h : Sq3 → Bool) : ℕ :=
        (if h .a1 then 1 else 0) + (if h .a2 then 1 else 0) + (if h .a3 then 1 else 0) +
        (if h .b1 then 1 else 0) + (if h .b2 then 1 else 0) + (if h .b3 then 1 else 0) +
        (if h .c1 then 1 else 0) + (if h .c2 then 1 else 0) + (if h .c3 then 1 else 0)
      cnt (fun q => g (s.inv.applySq q)) = cnt g := by
    decide
  let f : Sq3 → Bool := b.isFlatSq p
  have hfg : ∀ q : Sq3, (match q with
      | .a1 => f .a1 | .a2 => f .a2 | .a3 => f .a3
      | .b1 => f .b1 | .b2 => f .b2 | .b3 => f .b3
      | .c1 => f .c1 | .c2 => f .c2 | .c3 => f .c3) = f q := by
    intro q; cases q <;> rfl
  rw [Board3.flatCount_def, Board3.flatCount_def]
  simp only [BoardSym.isFlatSq_applyBoard]
  simpa only [hfg] using
    h s (f .a1) (f .a2) (f .a3) (f .b1) (f .b2) (f .b3) (f .c1) (f .c2) (f .c3)

/-- $D_4$ board symmetries preserve winning positions (`Board3.isWin`). -/
theorem BoardSym.isWin_applyBoard (s : BoardSym) (b : Board3) (p : Player) :
    (s.applyBoard b).isWin p = b.isWin p := by
  rw [Board3.isWin_def, Board3.isWin_def]
  simp only [BoardSym.hasRoad_applyBoard, BoardSym.isFull_applyBoard, BoardSym.flatCount_applyBoard]

/-- $D_4$ board symmetries commute with `Board3.set`. -/
theorem BoardSym.applyBoard_set (s : BoardSym) (b : Board3) (q : Sq3) (st : Stack) :
    s.applyBoard (b.set q st) = (s.applyBoard b).set (s.applySq q) st := by
  ext x
  rw [BoardSym.get_applyBoard]
  by_cases hx : x = s.applySq q
  · subst hx
    rw [BoardSym.inv_applySq, Board3.get_set_self, Board3.get_set_self]
  · have hne : q ≠ s.inv.applySq x := by
      intro heq
      apply hx
      rw [heq, BoardSym.applySq_inv]
    rw [Board3.get_set_ne _ hne, Board3.get_set_ne _ (Ne.symm hx), BoardSym.get_applyBoard]

/-- $D_4$ board symmetries preserve move legality (`isLegalMove3`). -/
theorem BoardSym.isLegalMove3_applyBoard (s : BoardSym) (b : Board3) (p : Player) (m : Move3) :
    isLegalMove3 (s.applyBoard b) p (s.applyMove m) = isLegalMove3 b p m := by
  cases m with
  | place q st =>
    rw [BoardSym.applyMove_place, isLegalMove3_place, isLegalMove3_place,
      BoardSym.get_applyBoard_applySq]
  | slide q d dp =>
    rw [BoardSym.applyMove_slide, isLegalMove3_slide, isLegalMove3_slide,
      BoardSym.controls_applyBoard, BoardSym.inv_applySq, BoardSym.get_applyBoard_applySq]
    cases b.controls p q <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte]
    cases Nat.blt (b.get q).length dp.total <;> simp only [Bool.false_eq_true, ↓reduceIte]
    cases dp with
    | d1 | d2 | d3 =>
      rw [BoardSym.stepSq1_applySq]
      cases h1 : stepSq1 q d with
      | none => rfl
      | some q₁ =>
        simp [BoardSym.isStackable_applyBoard]
    | d11 | d21 | d12 =>
      rw [BoardSym.stepSq1_applySq]
      cases h1 : stepSq1 q d with
      | none => rfl
      | some q₁ =>
        simp only [Option.map_some, BoardSym.stepSq1_applySq]
        cases h2 : stepSq1 q₁ d with
        | none => rfl
        | some q₂ =>
          simp [BoardSym.isStackable_applyBoard]
    | d111 => rfl

/-- $D_4$ board symmetries commute with move execution (`applyMove3`). -/
theorem BoardSym.applyMove3_applyBoard (s : BoardSym) (b : Board3) (p : Player) (m : Move3) :
    applyMove3 (s.applyBoard b) p (s.applyMove m) = s.applyBoard (applyMove3 b p m) := by
  cases m with
  | place q st =>
    cases st
    · rw [BoardSym.applyMove_place, applyMove3_place_false, applyMove3_place_false,
        BoardSym.applyBoard_set]
    · rw [BoardSym.applyMove_place, applyMove3_place_true, applyMove3_place_true,
        BoardSym.applyBoard_set]
  | slide q d dp =>
    rw [BoardSym.applyMove_slide, applyMove3_slide, applyMove3_slide]
    simp only [BoardSym.get_applyBoard_applySq]
    cases dp with
    | d1 | d2 | d3 =>
      rw [BoardSym.stepSq1_applySq]
      cases h1 : stepSq1 q d with
      | none => rfl
      | some q₁ =>
        simp only [Option.map_some, ← BoardSym.applyBoard_set, BoardSym.get_applyBoard_applySq]
    | d11 | d21 =>
      rw [BoardSym.stepSq1_applySq]
      cases h1 : stepSq1 q d with
      | none => rfl
      | some q₁ =>
        simp only [Option.map_some, BoardSym.stepSq1_applySq]
        cases h2 : stepSq1 q₁ d with
        | none => rfl
        | some q₂ =>
          simp only [Option.map_some, ← BoardSym.applyBoard_set, BoardSym.get_applyBoard_applySq]
    | d12 =>
      rw [BoardSym.stepSq1_applySq]
      cases h1 : stepSq1 q d with
      | none => rfl
      | some q₁ =>
        simp only [Option.map_some, BoardSym.stepSq1_applySq]
        cases h2 : stepSq1 q₁ d with
        | none => rfl
        | some q₂ =>
          simp only [Option.map_some, ← BoardSym.applyBoard_set, BoardSym.get_applyBoard_applySq]
    | d111 => rfl

/-- $D_4$ symmetry invariance of `ForcesWhiteWin3`: if White has a forced win within `k` rounds
from `b : Board3`, then White also has a forced win within `k` rounds from `s.applyBoard b` for
every $D_4$ board symmetry `s : BoardSym`. -/
theorem ForcesWhiteWin3.applySym :
    ∀ {k : ℕ} {b : Board3} (s : BoardSym),
      ForcesWhiteWin3 k b → ForcesWhiteWin3 k (s.applyBoard b)
  | 0, b, s, h => by
    simpa [ForcesWhiteWin3, BoardSym.isWin_applyBoard] using h
  | k + 1, b, s, h => by
    rcases h with hw | ⟨hnb, hnf, hall⟩
    · exact Or.inl (by simpa [BoardSym.isWin_applyBoard] using hw)
    · refine Or.inr ⟨by simpa [BoardSym.isWin_applyBoard] using hnb,
        by simpa [BoardSym.isFull_applyBoard] using hnf, fun mb hmb => ?_⟩
      have hleg : isLegalMove3 (s.applyBoard b) .black mb = true :=
        (mem_legalMoves3_iff _ _ _).mp hmb
      have hleg_inv : isLegalMove3 b .black (s.inv.applyMove mb) = true := by
        have := BoardSym.isLegalMove3_applyBoard s b .black (s.inv.applyMove mb)
        rw [BoardSym.applyMove_inv] at this
        rw [← this]
        exact hleg
      have hmem_inv : s.inv.applyMove mb ∈ legalMoves3 b .black :=
        (mem_legalMoves3_iff _ _ _).mpr hleg_inv
      have hboard_eq :
          applyMove3 (s.applyBoard b) .black mb =
          s.applyBoard (applyMove3 b .black (s.inv.applyMove mb)) := by
        have := BoardSym.applyMove3_applyBoard s b .black (s.inv.applyMove mb)
        rwa [BoardSym.applyMove_inv] at this
      rcases hall (s.inv.applyMove mb) hmem_inv with ⟨hnb₁, hw₁ | ⟨hnf₁, mw, hmw, hwin⟩⟩
      · refine ⟨?_, Or.inl ?_⟩
        · rw [hboard_eq, BoardSym.isWin_applyBoard]; exact hnb₁
        · rw [hboard_eq, BoardSym.isWin_applyBoard]; exact hw₁
      · refine ⟨?_, Or.inr ⟨?_, s.applyMove mw, ?_, ?_⟩⟩
        · rw [hboard_eq, BoardSym.isWin_applyBoard]; exact hnb₁
        · rw [hboard_eq, BoardSym.isFull_applyBoard]; exact hnf₁
        · rw [hboard_eq, BoardSym.isLegalMove3_applyBoard]; exact hmw
        · rw [hboard_eq, BoardSym.applyMove3_applyBoard]
          exact hwin.applySym s

/-! ## Direct (Symmetry-Unwrapped) Theorem 3 and Standard-Opening Corollary -/

/-- **Theorem 3 (Direct Forced Win)** (Marrow `arXiv:2509.05844v1`, Section 4, p. 3, lines
261–263):
*"On a $3\times 3$ board, White has a forced win from any initial position."*

For every pair of distinct starting squares `(qB, qW)` on the $3 \times 3$ board ($9 \times 8 = 72$
initial positions), White has a legal Turn-2 flat-stone placement `qW2` after which White directly
forces a win within $6$ Black–White rounds ($12$ plies), without any symmetry quotient remaining
in the conclusion. -/
theorem white_forced_win_direct (qB qW : Sq3) (hne : qB ≠ qW) :
    let b₀ := mkInitialBoard3 qB [qW]
    ∃ qW2 : Sq3,
      isLegalMove3 b₀ .white (.place qW2 false) = true ∧
      ForcesWhiteWin3 6 (applyMove3 b₀ .white (.place qW2 false)) := by
  intro b₀
  rcases white_forced_win_from_any_initial_position qB qW hne with
    ⟨qW2, hleg, g, s, hs, hwin⟩
  refine ⟨qW2, hleg, ?_⟩
  rw [← hs]
  exact hwin.applySym s

/-- **Appendix Corner-Opening Theorem** (Achiam / Marrow `arXiv:2509.05844v1`, Appendix, p. 8,
lines 767–831):
In standard $3 \times 3$ Tak, White begins by placing Black's flat stone in corner $a1$. For every
reply `qW ≠ .a1` by Black placing White's flat stone, White has a legal Turn-2 flat-stone placement
reducing to one of Appendix Games A, B, or C up to symmetry and forcing a win within $6$
Black–White rounds. -/
theorem white_forced_win_corner_opening (qW : Sq3) (hne : Sq3.a1 ≠ qW) :
    let b₀ := mkInitialBoard3 .a1 [qW]
    ∃ qW2 : Sq3,
      isLegalMove3 b₀ .white (.place qW2 false) = true ∧
      ForcesWhiteWin3 6 (applyMove3 b₀ .white (.place qW2 false)) :=
  white_forced_win_direct .a1 qW hne

end Papers.arxiv_2509_05844
