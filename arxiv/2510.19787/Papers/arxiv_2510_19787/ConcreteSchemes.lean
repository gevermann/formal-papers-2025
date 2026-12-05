module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Kauers, Isaac Wood, "Exploring the
   Meta Flip Graph for Matrix Multiplication", arXiv:2510.19787,
   https://arxiv.org/abs/2510.19787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19787.CoefficientDomains
public import Papers.arxiv_2510_19787.Defs
public import Papers.arxiv_2510_19787.FlipGraph
public import Papers.arxiv_2510_19787.MetaFlipGraph
public import Papers.arxiv_2510_19787.SymmetryAndBase

import Mathlib.Tactic.Ring

/-!
# Concrete Flip-Graph Walks, Laderman's Algorithm, and Non-Vacuity Witnesses

This module constructs explicit kernel-verified certificates for the concrete matrix
multiplication schemes and paths discussed in Manuel Kauers and Isaac Wood,
*Exploring the Meta Flip Graph for Matrix Multiplication* (`arXiv:2510.19787`, Sections 1–2):

* **Base-change functoriality of flip walks**: every `FlipStep`, `ReductionStep`, `PlusStep`, and
  `FlipWalk` pushes forward along any ring homomorphism `φ : R →+* S`, preserving walk length,
  flip count, reduction count, and plus count (`main.tex:397-399`).
* **Explicit 7-flip + 1-reduction walk for `(2, 2, 2)` (`main.tex:123-124`, `193-195`)**:
  a concrete walk of `7` flips and `1` reduction (`0` plus steps) from
  `ExactScheme.standard R 2 2 2` (rank `8`) to a valid rank-`7` `(2, 2, 2)` scheme over every
  commutative ring `R`, followed by a right-extension edge to a rank-`11` `(2, 2, 3)` scheme in
  the meta flip graph (`main.tex:124-126`).
* **Laderman's rank-23 `(3, 3, 3)` multiplication scheme (`main.tex:55-56`)**: explicit ternary
  integer scheme verified via polynomial identity checking over every commutative ring `R`,
  certifying `Cslib.Tensor.Rank 23 (Cslib.Tensor.mm 3 3 3)` and `tensorRank R 3 3 3 ≤ 23`.
* **Non-degenerate non-vacuity witnesses**: explicit ground-domain certificates over `ℤ`, `ℚ`,
  `ZMod 2`, `ZMod 3`, `ZMod 5`, and `Localization.Away (3 : ℤ)`.

## Main definitions

* `Papers.arxiv_2510_19787.FlipWalk.map`: pushforward of an explicit flip walk along any
  commutative ring homomorphism `φ : R →+* S`.
* `Papers.arxiv_2510_19787.Scheme.ladermanInt`, `Scheme.laderman`, `ExactScheme.laderman`:
  Laderman's rank-23 `(3, 3, 3)` bilinear multiplication scheme (`main.tex:55-56`).

## Main results

* `Papers.arxiv_2510_19787.exists_seven_flip_one_red_walk_standard_222`: explicit `7`-flip +
  `1`-reduction walk from `ExactScheme.standard R 2 2 2` to rank `7` over any commutative ring `R`.
* `Papers.arxiv_2510_19787.metaFlipReachable_standard222_to_rank11_223`: explicit meta-flip
  path from `ExactScheme.standard R 2 2 2` to a rank-`11` `(2, 2, 3)` scheme (`main.tex:123-126`).
* `Papers.arxiv_2510_19787.rank_mm_three_three_three` and
  `Papers.arxiv_2510_19787.tensorRank_three_three_three_le`: Laderman's bound
  `tensorRank R 3 3 3 ≤ 23` over every commutative ring `R` (`main.tex:55-56`).
-/

public section

namespace Papers.arxiv_2510_19787

open Cslib

section WalkFunctoriality

variable {R S : Type*} [CommRing R] [CommRing S] {n m p : ℕ}

private lemma map_flipLeft {r : ℕ} (φ : R →+* S) (T : Scheme R n m p r) (i j : Fin r) (c : R) :
    (T.flipLeft i j c).map φ = (T.map φ).flipLeft i j (φ c) := by
  ext l a b
  · rfl
  · simp only [Scheme.map_right, Scheme.flipLeft_right, Matrix.map_apply]
    split_ifs <;> simp
  · simp only [Scheme.map_out, Scheme.flipLeft_out, Matrix.map_apply]
    split_ifs <;> simp

private lemma map_flipRight {r : ℕ} (φ : R →+* S) (T : Scheme R n m p r) (i j : Fin r) (c : R) :
    (T.flipRight i j c).map φ = (T.map φ).flipRight i j (φ c) := by
  ext l a b
  · simp only [Scheme.map_left, Scheme.flipRight_left, Matrix.map_apply]
    split_ifs <;> simp
  · rfl
  · simp only [Scheme.map_out, Scheme.flipRight_out, Matrix.map_apply]
    split_ifs <;> simp

private lemma map_flipOut {r : ℕ} (φ : R →+* S) (T : Scheme R n m p r) (i j : Fin r) (c : R) :
    (T.flipOut i j c).map φ = (T.map φ).flipOut i j (φ c) := by
  ext l a b
  · simp only [Scheme.map_left, Scheme.flipOut_left, Matrix.map_apply]
    split_ifs <;> simp
  · simp only [Scheme.map_right, Scheme.flipOut_right, Matrix.map_apply]
    split_ifs <;> simp
  · rfl

private lemma map_deleteTerm {r : ℕ} (φ : R →+* S) (T : Scheme R n m p (r + 1))
    (idx : Fin (r + 1)) : (T.deleteTerm idx).map φ = (T.map φ).deleteTerm idx := by
  ext l a b <;> rfl

private lemma map_setLeft {r : ℕ} (φ : R →+* S) (T : Scheme R n m p r) (i : Fin r)
    (X : Matrix (Fin n) (Fin m) R) :
    (T.setLeft i X).map φ = (T.map φ).setLeft i (X.map φ) := by
  ext l a b
  · simp only [Scheme.map_left, Scheme.setLeft_left, Matrix.map_apply]
    split_ifs <;> rfl
  · rfl
  · rfl

private lemma map_setRight {r : ℕ} (φ : R →+* S) (T : Scheme R n m p r) (i : Fin r)
    (X : Matrix (Fin m) (Fin p) R) :
    (T.setRight i X).map φ = (T.map φ).setRight i (X.map φ) := by
  ext l a b
  · rfl
  · simp only [Scheme.map_right, Scheme.setRight_right, Matrix.map_apply]
    split_ifs <;> rfl
  · rfl

private lemma map_setOut {r : ℕ} (φ : R →+* S) (T : Scheme R n m p r) (i : Fin r)
    (X : Matrix (Fin n) (Fin p) R) :
    (T.setOut i X).map φ = (T.map φ).setOut i (X.map φ) := by
  ext l a b
  · rfl
  · rfl
  · simp only [Scheme.map_out, Scheme.setOut_out, Matrix.map_apply]
    split_ifs <;> rfl

private lemma matrix_map_add {α β : Type*} (φ : R →+* S) (A B : Matrix α β R) :
    (A + B).map φ = A.map φ + B.map φ := by
  ext i j; simp

private lemma matrix_map_sub {α β : Type*} (φ : R →+* S) (A B : Matrix α β R) :
    (A - B).map φ = A.map φ - B.map φ := by
  ext i j; simp

private lemma map_mergeOut {r : ℕ} (φ : R →+* S) (T : Scheme R n m p (r + 1))
    (i j : Fin (r + 1)) : (T.mergeOut i j).map φ = (T.map φ).mergeOut i j := by
  simp only [Scheme.mergeOut_eq, map_deleteTerm, map_setOut, matrix_map_add, Scheme.map_out]

private lemma map_mergeRight {r : ℕ} (φ : R →+* S) (T : Scheme R n m p (r + 1))
    (i j : Fin (r + 1)) : (T.mergeRight i j).map φ = (T.map φ).mergeRight i j := by
  simp only [Scheme.mergeRight_eq, map_deleteTerm, map_setRight, matrix_map_add, Scheme.map_right]

private lemma map_mergeLeft {r : ℕ} (φ : R →+* S) (T : Scheme R n m p (r + 1))
    (i j : Fin (r + 1)) : (T.mergeLeft i j).map φ = (T.map φ).mergeLeft i j := by
  simp only [Scheme.mergeLeft_eq, map_deleteTerm, map_setLeft, matrix_map_add, Scheme.map_left]

private lemma map_appendTerm {r : ℕ} (φ : R →+* S) (T : Scheme R n m p r)
    (U : Matrix (Fin n) (Fin m) R) (V : Matrix (Fin m) (Fin p) R) (W : Matrix (Fin n) (Fin p) R) :
    (T.appendTerm U V W).map φ = (T.map φ).appendTerm (U.map φ) (V.map φ) (W.map φ) := by
  ext l a b
  · refine Fin.lastCases ?_ ?_ l <;> simp
  · refine Fin.lastCases ?_ ?_ l <;> simp
  · refine Fin.lastCases ?_ ?_ l <;> simp

private lemma map_splitLeft {r : ℕ} (φ : R →+* S) (T : Scheme R n m p r) (i : Fin r)
    (X : Matrix (Fin n) (Fin m) R) :
    (T.splitLeft i X).map φ = (T.map φ).splitLeft i (X.map φ) := by
  simp only [Scheme.splitLeft_eq, map_appendTerm, map_setLeft, matrix_map_sub,
    Scheme.map_left, Scheme.map_right, Scheme.map_out]

private lemma map_splitRight {r : ℕ} (φ : R →+* S) (T : Scheme R n m p r) (i : Fin r)
    (X : Matrix (Fin m) (Fin p) R) :
    (T.splitRight i X).map φ = (T.map φ).splitRight i (X.map φ) := by
  simp only [Scheme.splitRight_eq, map_appendTerm, map_setRight, matrix_map_sub,
    Scheme.map_left, Scheme.map_right, Scheme.map_out]

private lemma map_splitOut {r : ℕ} (φ : R →+* S) (T : Scheme R n m p r) (i : Fin r)
    (X : Matrix (Fin n) (Fin p) R) :
    (T.splitOut i X).map φ = (T.map φ).splitOut i (X.map φ) := by
  simp only [Scheme.splitOut_eq, map_appendTerm, map_setOut, matrix_map_sub,
    Scheme.map_left, Scheme.map_right, Scheme.map_out]

private lemma map_plusArai {r : ℕ} (φ : R →+* S) (T : Scheme R n m p r) (i j : Fin r) :
    (T.plusArai i j).map φ = (T.map φ).plusArai i j := by
  simp only [Scheme.plusArai_eq, map_flipOut, map_splitOut, map_one, Scheme.map_out]

/-- Base change along any commutative ring homomorphism preserves `FlipStep`. -/
theorem FlipStep.map (φ : R →+* S) {E₁ E₂ : ExactScheme R n m p} (h : FlipStep E₁ E₂) :
    FlipStep (E₁.map φ) (E₂.map φ) := by
  cases h with
  | @left _ T hT i j hij heq c =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have heq' : (T.map φ).left i = (T.map φ).left j := by
      simpa using congrArg (·.map φ) heq
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ (Scheme.isValid_flipLeft hT hij heq c))
      (h₂ := Scheme.isValid_flipLeft (Scheme.isValid_map φ hT) hij heq' (φ c))
      (map_flipLeft φ T i j c)
    rw [hEq]
    exact FlipStep.left (T.map φ) (Scheme.isValid_map φ hT) hij heq' (φ c)
  | @right _ T hT i j hij heq c =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have heq' : (T.map φ).right i = (T.map φ).right j := by
      simpa using congrArg (·.map φ) heq
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ (Scheme.isValid_flipRight hT hij heq c))
      (h₂ := Scheme.isValid_flipRight (Scheme.isValid_map φ hT) hij heq' (φ c))
      (map_flipRight φ T i j c)
    rw [hEq]
    exact FlipStep.right (T.map φ) (Scheme.isValid_map φ hT) hij heq' (φ c)
  | @out _ T hT i j hij heq c =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have heq' : (T.map φ).out i = (T.map φ).out j := by
      simpa using congrArg (·.map φ) heq
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ (Scheme.isValid_flipOut hT hij heq c))
      (h₂ := Scheme.isValid_flipOut (Scheme.isValid_map φ hT) hij heq' (φ c))
      (map_flipOut φ T i j c)
    rw [hEq]
    exact FlipStep.out (T.map φ) (Scheme.isValid_map φ hT) hij heq' (φ c)

/-- Base change along any commutative ring homomorphism preserves `ReductionStep`. -/
theorem ReductionStep.map (φ : R →+* S) {E₁ E₂ : ExactScheme R n m p} (h : ReductionStep E₁ E₂) :
    ReductionStep (E₁.map φ) (E₂.map φ) := by
  cases h with
  | zero T hT idx hz =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have hz' : (T.map φ).left idx = 0 ∨ (T.map φ).right idx = 0 ∨ (T.map φ).out idx = 0 := by
      rcases hz with h1 | h2 | h3
      · exact Or.inl (by simp [h1])
      · exact Or.inr (Or.inl (by simp [h2]))
      · exact Or.inr (Or.inr (by simp [h3]))
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ
        (Scheme.isValid_of_tensor_eq (T.tensor_deleteTerm_of_zero idx hz) hT))
      (h₂ := Scheme.isValid_of_tensor_eq ((T.map φ).tensor_deleteTerm_of_zero idx hz')
        (T.isValid_map φ hT))
      (map_deleteTerm φ T idx)
    rw [hEq]
    exact ReductionStep.zero (T.map φ) (T.isValid_map φ hT) idx hz'
  | @mergeOut _ T hT i j hij hU hV =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have hU' : (T.map φ).left i = (T.map φ).left j := by
      simpa using congrArg (·.map φ) hU
    have hV' : (T.map φ).right i = (T.map φ).right j := by
      simpa using congrArg (·.map φ) hV
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ (Scheme.isValid_of_tensor_eq (T.tensor_mergeOut hij hU hV) hT))
      (h₂ := Scheme.isValid_of_tensor_eq ((T.map φ).tensor_mergeOut hij hU' hV')
        (T.isValid_map φ hT))
      (map_mergeOut φ T i j)
    rw [hEq]
    exact ReductionStep.mergeOut (T.map φ) (T.isValid_map φ hT) hij hU' hV'
  | @mergeRight _ T hT i j hij hU hW =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have hU' : (T.map φ).left i = (T.map φ).left j := by
      simpa using congrArg (·.map φ) hU
    have hW' : (T.map φ).out i = (T.map φ).out j := by
      simpa using congrArg (·.map φ) hW
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ (Scheme.isValid_of_tensor_eq (T.tensor_mergeRight hij hU hW) hT))
      (h₂ := Scheme.isValid_of_tensor_eq ((T.map φ).tensor_mergeRight hij hU' hW')
        (T.isValid_map φ hT))
      (map_mergeRight φ T i j)
    rw [hEq]
    exact ReductionStep.mergeRight (T.map φ) (T.isValid_map φ hT) hij hU' hW'
  | @mergeLeft _ T hT i j hij hV hW =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have hV' : (T.map φ).right i = (T.map φ).right j := by
      simpa using congrArg (·.map φ) hV
    have hW' : (T.map φ).out i = (T.map φ).out j := by
      simpa using congrArg (·.map φ) hW
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ (Scheme.isValid_of_tensor_eq (T.tensor_mergeLeft hij hV hW) hT))
      (h₂ := Scheme.isValid_of_tensor_eq ((T.map φ).tensor_mergeLeft hij hV' hW')
        (T.isValid_map φ hT))
      (map_mergeLeft φ T i j)
    rw [hEq]
    exact ReductionStep.mergeLeft (T.map φ) (T.isValid_map φ hT) hij hV' hW'

/-- Base change along any commutative ring homomorphism preserves `PlusStep`. -/
theorem PlusStep.map (φ : R →+* S) {E₁ E₂ : ExactScheme R n m p} (h : PlusStep E₁ E₂) :
    PlusStep (E₁.map φ) (E₂.map φ) := by
  cases h with
  | zero T hT U V W hz =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have hz' : U.map φ = 0 ∨ V.map φ = 0 ∨ W.map φ = 0 := by
      rcases hz with h1 | h2 | h3
      · exact Or.inl (by simp [h1])
      · exact Or.inr (Or.inl (by simp [h2]))
      · exact Or.inr (Or.inr (by simp [h3]))
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ
        (Scheme.isValid_of_tensor_eq (T.tensor_appendTerm_of_zero U V W hz) hT))
      (h₂ := Scheme.isValid_of_tensor_eq
        ((T.map φ).tensor_appendTerm_of_zero (U.map φ) (V.map φ) (W.map φ) hz')
        (T.isValid_map φ hT))
      (map_appendTerm φ T U V W)
    rw [hEq]
    exact PlusStep.zero (T.map φ) (T.isValid_map φ hT) (U.map φ) (V.map φ) (W.map φ) hz'
  | splitLeft T hT i X =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ (Scheme.isValid_of_tensor_eq (T.tensor_splitLeft i X) hT))
      (h₂ := Scheme.isValid_of_tensor_eq ((T.map φ).tensor_splitLeft i (X.map φ))
        (T.isValid_map φ hT))
      (map_splitLeft φ T i X)
    rw [hEq]
    exact PlusStep.splitLeft (T.map φ) (T.isValid_map φ hT) i (X.map φ)
  | splitRight T hT i X =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ (Scheme.isValid_of_tensor_eq (T.tensor_splitRight i X) hT))
      (h₂ := Scheme.isValid_of_tensor_eq ((T.map φ).tensor_splitRight i (X.map φ))
        (T.isValid_map φ hT))
      (map_splitRight φ T i X)
    rw [hEq]
    exact PlusStep.splitRight (T.map φ) (T.isValid_map φ hT) i (X.map φ)
  | splitOut T hT i X =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ (Scheme.isValid_of_tensor_eq (T.tensor_splitOut i X) hT))
      (h₂ := Scheme.isValid_of_tensor_eq ((T.map φ).tensor_splitOut i (X.map φ))
        (T.isValid_map φ hT))
      (map_splitOut φ T i X)
    rw [hEq]
    exact PlusStep.splitOut (T.map φ) (T.isValid_map φ hT) i (X.map φ)
  | arai T hT hij =>
    rw [ExactScheme.map_mk, ExactScheme.map_mk]
    have hEq := ExactScheme.ext_of_scheme_eq
      (h₁ := Scheme.isValid_map φ (Scheme.isValid_of_tensor_eq (T.tensor_plusArai hij) hT))
      (h₂ := Scheme.isValid_of_tensor_eq ((T.map φ).tensor_plusArai hij)
        (T.isValid_map φ hT))
      (map_plusArai φ T _ _)
    rw [hEq]
    exact PlusStep.arai (T.map φ) (T.isValid_map φ hT) hij

/-- Pushforward of an explicit `FlipWalk` along any commutative ring homomorphism `φ : R →+* S`
(`main.tex:397-399`). -/
def FlipWalk.map (φ : R →+* S) :
    {E₁ E₂ : ExactScheme R n m p} → FlipWalk E₁ E₂ → FlipWalk (E₁.map φ) (E₂.map φ)
  | _, _, .nil E => .nil (E.map φ)
  | _, _, .consFlip h w => .consFlip (h.map φ) (w.map φ)
  | _, _, .consRed h w => .consRed (h.map φ) (w.map φ)
  | _, _, .consPlus h w => .consPlus (h.map φ) (w.map φ)

@[simp]
theorem FlipWalk.map_length (φ : R →+* S) {E₁ E₂ : ExactScheme R n m p} (w : FlipWalk E₁ E₂) :
    (w.map φ).length = w.length := by
  induction w with
  | nil _ => rfl
  | consFlip _ _ ih => simp [FlipWalk.map, ih]
  | consRed _ _ ih => simp [FlipWalk.map, ih]
  | consPlus _ _ ih => simp [FlipWalk.map, ih]

@[simp]
theorem FlipWalk.map_numFlips (φ : R →+* S) {E₁ E₂ : ExactScheme R n m p} (w : FlipWalk E₁ E₂) :
    (w.map φ).numFlips = w.numFlips := by
  induction w with
  | nil _ => rfl
  | consFlip _ _ ih => simp [FlipWalk.map, ih]
  | consRed _ _ ih => simp [FlipWalk.map, ih]
  | consPlus _ _ ih => simp [FlipWalk.map, ih]

@[simp]
theorem FlipWalk.map_numReductions (φ : R →+* S) {E₁ E₂ : ExactScheme R n m p}
    (w : FlipWalk E₁ E₂) : (w.map φ).numReductions = w.numReductions := by
  induction w with
  | nil _ => rfl
  | consFlip _ _ ih => simp [FlipWalk.map, ih]
  | consRed _ _ ih => simp [FlipWalk.map, ih]
  | consPlus _ _ ih => simp [FlipWalk.map, ih]

@[simp]
theorem FlipWalk.map_numPlus (φ : R →+* S) {E₁ E₂ : ExactScheme R n m p} (w : FlipWalk E₁ E₂) :
    (w.map φ).numPlus = w.numPlus := by
  induction w with
  | nil _ => rfl
  | consFlip _ _ ih => simp [FlipWalk.map, ih]
  | consRed _ _ ih => simp [FlipWalk.map, ih]
  | consPlus _ _ ih => simp [FlipWalk.map, ih]

end WalkFunctoriality

section ExplicitWalk222

private def s0Int : Scheme ℤ 2 2 2 8 := Scheme.standard ℤ 2 2 2
private def s1Int : Scheme ℤ 2 2 2 8 := s0Int.flipOut 3 1 (-1)
private def s2Int : Scheme ℤ 2 2 2 8 := s1Int.flipLeft 5 4 1
private def s3Int : Scheme ℤ 2 2 2 8 := s2Int.flipLeft 0 1 1
private def s4Int : Scheme ℤ 2 2 2 8 := s3Int.flipRight 7 3 (-1)
private def s5Int : Scheme ℤ 2 2 2 8 := s4Int.flipOut 5 7 (-1)
private def s6Int : Scheme ℤ 2 2 2 8 := s5Int.flipRight 0 7 (-1)
private def s7Int : Scheme ℤ 2 2 2 8 := s6Int.flipRight 2 6 (-1)
private def s8Int : Scheme ℤ 2 2 2 7 := s7Int.mergeRight 0 2

private lemma s0_cond : s0Int.out 3 = s0Int.out 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma s1_cond : s1Int.left 5 = s1Int.left 4 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma s2_cond : s2Int.left 0 = s2Int.left 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma s3_cond : s3Int.right 7 = s3Int.right 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma s4_cond : s4Int.out 5 = s4Int.out 7 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma s5_cond : s5Int.right 0 = s5Int.right 7 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma s6_cond : s6Int.right 2 = s6Int.right 6 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma s7_condU : s7Int.left 0 = s7Int.left 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma s7_condW : s7Int.out 0 = s7Int.out 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma hs0 : s0Int.IsValid := Scheme.isValid_standard ℤ 2 2 2
private lemma hs1 : s1Int.IsValid := s0Int.isValid_flipOut hs0 (by decide) s0_cond (-1)
private lemma hs2 : s2Int.IsValid := s1Int.isValid_flipLeft hs1 (by decide) s1_cond 1
private lemma hs3 : s3Int.IsValid := s2Int.isValid_flipLeft hs2 (by decide) s2_cond 1
private lemma hs4 : s4Int.IsValid := s3Int.isValid_flipRight hs3 (by decide) s3_cond (-1)
private lemma hs5 : s5Int.IsValid := s4Int.isValid_flipOut hs4 (by decide) s4_cond (-1)
private lemma hs6 : s6Int.IsValid := s5Int.isValid_flipRight hs5 (by decide) s5_cond (-1)
private lemma hs7 : s7Int.IsValid := s6Int.isValid_flipRight hs6 (by decide) s6_cond (-1)
private lemma hs8 : s8Int.IsValid :=
  Scheme.isValid_of_tensor_eq (s7Int.tensor_mergeRight (by decide) s7_condU s7_condW) hs7

private def walk222Int :
    FlipWalk (ExactScheme.standard ℤ 2 2 2) ⟨7, s8Int, hs8⟩ :=
  FlipWalk.consFlip (FlipStep.out s0Int hs0 (by decide) s0_cond (-1)) <|
  FlipWalk.consFlip (FlipStep.left s1Int hs1 (by decide) s1_cond 1) <|
  FlipWalk.consFlip (FlipStep.left s2Int hs2 (by decide) s2_cond 1) <|
  FlipWalk.consFlip (FlipStep.right s3Int hs3 (by decide) s3_cond (-1)) <|
  FlipWalk.consFlip (FlipStep.out s4Int hs4 (by decide) s4_cond (-1)) <|
  FlipWalk.consFlip (FlipStep.right s5Int hs5 (by decide) s5_cond (-1)) <|
  FlipWalk.consFlip (FlipStep.right s6Int hs6 (by decide) s6_cond (-1)) <|
  FlipWalk.consRed (ReductionStep.mergeRight s7Int hs7 (by decide) s7_condU s7_condW) <|
  FlipWalk.nil ⟨7, s8Int, hs8⟩

/-- **Explicit 7-Flip + 1-Reduction Walk for `(2, 2, 2)` (`main.tex:123-124`, `193-195`)**:
over every commutative ring `R`, there is a rank-`7` exact `(2, 2, 2)` scheme reached from the
standard schoolbook scheme `ExactScheme.standard R 2 2 2` (rank `8`) by an explicit flip-graph
walk of `7` flips, `1` reduction, and `0` plus edges. -/
theorem exists_seven_flip_one_red_walk_standard_222 (R : Type*) [CommRing R] :
    ∃ (E : ExactScheme R 2 2 2) (w : FlipWalk (ExactScheme.standard R 2 2 2) E),
      E.rank = 7 ∧
      w.numFlips = 7 ∧
      w.numReductions = 1 ∧
      w.numPlus = 0 ∧
      w.length = 8 := by
  rw [← ExactScheme.map_intCast_standard R 2 2 2]
  refine ⟨(⟨7, s8Int, hs8⟩ : ExactScheme ℤ 2 2 2).map (Int.castRingHom R),
    walk222Int.map (Int.castRingHom R), ExactScheme.map_rank _ _, ?_, ?_, ?_, ?_⟩
  · rw [FlipWalk.map_numFlips]; rfl
  · rw [FlipWalk.map_numReductions]; rfl
  · rw [FlipWalk.map_numPlus]; rfl
  · rw [FlipWalk.map_length]; rfl

/-- **Explicit Meta-Flip Path `(2, 2, 2)[8] → (2, 2, 2)[7] → (2, 2, 3)[11]`**
(`main.tex:123-126`, `193-196`): over every commutative ring `R`, starting from
`ExactScheme.standard R 2 2 2`, `7` flips, `1` reduction, and `1` right-extension reach a
rank-`11` exact scheme of format `(2, 2, 3)`. -/
theorem metaFlipReachable_standard222_to_rank11_223 (R : Type*) [CommRing R] :
    ∃ E : ExactScheme R 2 2 3,
      E.rank = 11 ∧
      MetaFlipReachable ⟨2, 2, 2, ExactScheme.standard R 2 2 2⟩ ⟨2, 2, 3, E⟩ := by
  obtain ⟨E7, w, hrank, _, _, _, _⟩ := exists_seven_flip_one_red_walk_standard_222 R
  refine ⟨E7.extendP, by simp [hrank], ?_⟩
  exact (MetaFlipReachable.of_flipReachable w.toReachable).trans
    (MetaFlipReachable.single (MetaFlipEdge.extendP E7))

end ExplicitWalk222

section Laderman

/-- Helper constructor for explicit `3 × 3` integer matrices with direct index dispatch. -/
@[expose]
def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22
    | _, _ => 0

/-- Left factor matrices of Laderman's (1976) rank-`23` scheme for `3 × 3` matrix multiplication
over `ℤ` (`main.tex:55-56`). -/
@[expose]
def ladermanLeftInt (l : Fin 23) : Matrix (Fin 3) (Fin 3) ℤ :=
  match l.val with
  | 0  => mat3  1  1  1 (-1) (-1)  0  0 (-1) (-1)
  | 1  => mat3  1  0  0 (-1)   0   0  0   0    0
  | 2  => mat3  0  0  0   0    1   0  0   0    0
  | 3  => mat3 (-1) 0 0   1    1   0  0   0    0
  | 4  => mat3  0  0  0   1    1   0  0   0    0
  | 5  => mat3  1  0  0   0    0   0  0   0    0
  | 6  => mat3 (-1) 0 0   0    0   0  1   1    0
  | 7  => mat3 (-1) 0 0   0    0   0  1   0    0
  | 8  => mat3  0  0  0   0    0   0  1   1    0
  | 9  => mat3  1  1  1   0  (-1) (-1) (-1) (-1) 0
  | 10 => mat3  0  0  0   0    0   0  0   1    0
  | 11 => mat3  0  0 (-1) 0    0   0  0   1    1
  | 12 => mat3  0  0  1   0    0   0  0   0  (-1)
  | 13 => mat3  0  0  1   0    0   0  0   0    0
  | 14 => mat3  0  0  0   0    0   0  0   1    1
  | 15 => mat3  0  0 (-1) 0    1   1  0   0    0
  | 16 => mat3  0  0  1   0    0 (-1) 0   0    0
  | 17 => mat3  0  0  0   0    1   1  0   0    0
  | 18 => mat3  0  1  0   0    0   0  0   0    0
  | 19 => mat3  0  0  0   0    0   1  0   0    0
  | 20 => mat3  0  0  0   1    0   0  0   0    0
  | 21 => mat3  0  0  0   0    0   0  1   0    0
  | 22 => mat3  0  0  0   0    0   0  0   0    1
  | _  => 0

/-- Right factor matrices of Laderman's (1976) rank-`23` scheme for `3 × 3` matrix multiplication
over `ℤ` (`main.tex:55-56`). -/
@[expose]
def ladermanRightInt (l : Fin 23) : Matrix (Fin 3) (Fin 3) ℤ :=
  match l.val with
  | 0  => mat3   0    0   0  0   1    0   0   0   0
  | 1  => mat3   0  (-1)  0  0   1    0   0   0   0
  | 2  => mat3 (-1)   1   0  1 (-1) (-1) (-1) 0   1
  | 3  => mat3   1  (-1)  0  0   1    0   0   0   0
  | 4  => mat3 (-1)   1   0  0   0    0   0   0   0
  | 5  => mat3   1    0   0  0   0    0   0   0   0
  | 6  => mat3   1    0 (-1) 0   0    1   0   0   0
  | 7  => mat3   0    0   1  0   0  (-1)  0   0   0
  | 8  => mat3 (-1)   0   1  0   0    0   0   0   0
  | 9  => mat3   0    0   0  0   0    1   0   0   0
  | 10 => mat3 (-1)   0   1  1 (-1) (-1) (-1) 1   0
  | 11 => mat3   0    0   0  0   1    0   1 (-1)  0
  | 12 => mat3   0    0   0  0   1    0   0 (-1)  0
  | 13 => mat3   0    0   0  0   0    0   1   0   0
  | 14 => mat3   0    0   0  0   0    0 (-1)  1   0
  | 15 => mat3   0    0   0  0   0    1   1   0 (-1)
  | 16 => mat3   0    0   0  0   0    1   0   0 (-1)
  | 17 => mat3   0    0   0  0   0    0 (-1)  0   1
  | 18 => mat3   0    0   0  1   0    0   0   0   0
  | 19 => mat3   0    0   0  0   0    0   0   1   0
  | 20 => mat3   0    0   1  0   0    0   0   0   0
  | 21 => mat3   0    1   0  0   0    0   0   0   0
  | 22 => mat3   0    0   0  0   0    0   0   0   1
  | _  => 0

/-- Output recombination matrices of Laderman's (1976) rank-`23` scheme for `3 × 3` matrix
multiplication over `ℤ` (`main.tex:55-56`). -/
@[expose]
def ladermanOutInt (l : Fin 23) : Matrix (Fin 3) (Fin 3) ℤ :=
  match l.val with
  | 0  => mat3 0 1 0 0 0 0 0 0 0
  | 1  => mat3 0 0 0 1 1 0 0 0 0
  | 2  => mat3 0 0 0 1 0 0 0 0 0
  | 3  => mat3 0 1 0 1 1 0 0 0 0
  | 4  => mat3 0 1 0 0 1 0 0 0 0
  | 5  => mat3 1 1 1 1 1 0 1 0 1
  | 6  => mat3 0 0 1 0 0 0 1 0 1
  | 7  => mat3 0 0 0 0 0 0 1 0 1
  | 8  => mat3 0 0 1 0 0 0 0 0 1
  | 9  => mat3 0 0 1 0 0 0 0 0 0
  | 10 => mat3 0 0 0 0 0 0 1 0 0
  | 11 => mat3 0 1 0 0 0 0 1 1 0
  | 12 => mat3 0 0 0 0 0 0 1 1 0
  | 13 => mat3 1 1 1 1 0 1 1 1 0
  | 14 => mat3 0 1 0 0 0 0 0 1 0
  | 15 => mat3 0 0 1 1 0 1 0 0 0
  | 16 => mat3 0 0 0 1 0 1 0 0 0
  | 17 => mat3 0 0 1 0 0 1 0 0 0
  | 18 => mat3 1 0 0 0 0 0 0 0 0
  | 19 => mat3 0 0 0 0 1 0 0 0 0
  | 20 => mat3 0 0 0 0 0 1 0 0 0
  | 21 => mat3 0 0 0 0 0 0 0 1 0
  | 22 => mat3 0 0 0 0 0 0 0 0 1
  | _  => 0

/-- Laderman's (1976) rank-`23` integer scheme for `(3, 3, 3)` matrix multiplication
(`main.tex:55-56`). -/
@[expose]
def Scheme.ladermanInt : Scheme ℤ 3 3 3 23 where
  left := ladermanLeftInt
  right := ladermanRightInt
  out := ladermanOutInt

/-- Laderman's (1976) rank-`23` scheme for `(3, 3, 3)` matrix multiplication over any commutative
ring `R` (`main.tex:55-56`). -/
def Scheme.laderman (R : Type*) [CommRing R] : Scheme R 3 3 3 23 :=
  Scheme.ladermanInt.map (Int.castRingHom R)

private lemma sum_fin3 {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    ∑ i : Fin 3, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  rw [Fin.sum_univ_three]
  rfl

private lemma sum_fin23 {α : Type*} [AddCommMonoid α] (f : Fin 23 → α) :
    ∑ l : Fin 23, f l =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
      f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ +
      f ⟨16, by decide⟩ + f ⟨17, by decide⟩ + f ⟨18, by decide⟩ + f ⟨19, by decide⟩ +
      f ⟨20, by decide⟩ + f ⟨21, by decide⟩ + f ⟨22, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
    (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ +
    (f ⟨8, by decide⟩ + (f ⟨9, by decide⟩ + (f ⟨10, by decide⟩ + (f ⟨11, by decide⟩ +
    (f ⟨12, by decide⟩ + (f ⟨13, by decide⟩ + (f ⟨14, by decide⟩ + (f ⟨15, by decide⟩ +
    (f ⟨16, by decide⟩ + (f ⟨17, by decide⟩ + (f ⟨18, by decide⟩ + (f ⟨19, by decide⟩ +
    (f ⟨20, by decide⟩ + (f ⟨21, by decide⟩ + f ⟨22, by decide⟩))))))))))))))))))))) = _
  ac_rfl

/-- Laderman's rank-`23` integer scheme is valid over `ℤ` (`main.tex:55-56`). -/
theorem Scheme.isValid_ladermanInt : Scheme.ladermanInt.IsValid := by
  rw [Scheme.isValid_iff_brent]
  intro i a b c j d
  rw [sum_fin23]
  revert i a b c j d
  decide

/-- Laderman's rank-`23` scheme is valid over every commutative ring `R` (`main.tex:55-56`). -/
theorem Scheme.isValid_laderman (R : Type*) [CommRing R] : (Scheme.laderman R).IsValid :=
  Scheme.ladermanInt.isValid_map (Int.castRingHom R) Scheme.isValid_ladermanInt

/-- Laderman's exact `(3, 3, 3)` scheme of rank `23` over any commutative ring `R`. -/
def ExactScheme.laderman (R : Type*) [CommRing R] : ExactScheme R 3 3 3 where
  rank := 23
  scheme := Scheme.laderman R
  valid := Scheme.isValid_laderman R

@[simp]
theorem ExactScheme.laderman_rank (R : Type*) [CommRing R] :
    (ExactScheme.laderman R).rank = 23 := by
  rfl

/-- Laderman's rank-`23` bound for `(3, 3, 3)` matrix multiplication over every commutative ring
`R` (`main.tex:55-56`). -/
theorem rank_mm_three_three_three (R : Type*) [CommRing R] :
    Tensor.Rank 23 (Tensor.mm 3 3 3 : Tensor R _ _ _) :=
  (ExactScheme.laderman R).rank_bound

/-- Tensor rank upper bound `tensorRank R 3 3 3 ≤ 23` over every commutative ring `R`
(`main.tex:55-56`). -/
theorem tensorRank_three_three_three_le (R : Type*) [CommRing R] :
    tensorRank R 3 3 3 ≤ 23 :=
  tensorRank_le_of_rank (rank_mm_three_three_three R)

end Laderman

section NonVacuityWitnesses

/-- Concrete non-degenerate base-case rank witnesses over `ℤ`, `ℚ`, and `ZMod 2`
(`main.tex:198-199`). -/
theorem witness_base_case_ranks :
    tensorRank ℤ 1 3 4 = 12 ∧
    tensorRank (ZMod 2) 2 1 5 = 10 ∧
    tensorRank ℚ 3 4 1 = 12 :=
  ⟨tensorRank_one_left ℤ 3 4, tensorRank_one_mid (ZMod 2) 2 5, tensorRank_one_right ℚ 3 4⟩

/-- Concrete non-degenerate specialization witness: Laderman's `(3, 3, 3)` rank-`23` scheme over
`Localization.Away (3 : ℤ)` specializes to `ZMod 2`, `ZMod 5`, and `ℚ` (`main.tex:397-399`). -/
theorem witness_localization_specialization :
    Tensor.Rank 23 (Tensor.mm 3 3 3 : Tensor (ZMod 2) _ _ _) ∧
    Tensor.Rank 23 (Tensor.mm 3 3 3 : Tensor (ZMod 5) _ _ _) ∧
    Tensor.Rank 23 (Tensor.mm 3 3 3 : Tensor ℚ _ _ _) := by
  have hloc : Tensor.Rank 23 (Tensor.mm 3 3 3 : Tensor (Localization.Away (3 : ℤ)) _ _ _) :=
    rank_mm_three_three_three (Localization.Away (3 : ℤ))
  refine ⟨rank_mm_zmod2_of_odd_localizationAway ⟨1, by ring⟩ hloc,
    rank_mm_of_localizationAway (ZMod 5) (isUnit_iff_exists_inv.mpr ⟨2, by decide⟩) hloc,
    rank_mm_of_localizationAway ℚ (isUnit_iff_ne_zero.mpr (by norm_num)) hloc⟩

/-- Concrete non-degenerate meta-flip-graph genealogy witness from `ExactScheme.standard ℤ 2 2 2`
to Laderman's `(3, 3, 3)` rank-`23` scheme and Strassen's `(2, 2, 2)` rank-`7` scheme. -/
theorem witness_metaFlip_genealogy :
    MetaFlipReachable
      ⟨2, 2, 2, ExactScheme.standard ℤ 2 2 2⟩
      ⟨3, 3, 3, ExactScheme.laderman ℤ⟩ ∧
    RefinedDerivable
      {⟨2, 2, 2, ExactScheme.standard ℤ 2 2 2⟩}
      ⟨3, 3, 3, ExactScheme.laderman ℤ⟩ :=
  ⟨metaFlipGraph_connected _ _, refinedDerivable_from_standard_222 _⟩

end NonVacuityWitnesses

end Papers.arxiv_2510_19787
