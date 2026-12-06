module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Amadou Keita, Brett Stevens,
   "Myrvold's Results on Orthogonal Triples of 10 × 10 Latin Squares: A SAT Investigation",
   arXiv:2503.10504v2, https://arxiv.org/abs/2503.10504, DOI: https://doi.org/10.37236/13960.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10504.Defs

/-!
# Explicit Normal-Form Coloured TRP Witnesses: Cases (S,X), (U,U), (U,W), and (U,X)

Explicit `10 × 10` normal-form coloured transversal representation pairs and orthogonal mates
for the first four open Myrvold pair types `(S,X)`, `(U,U)`, `(U,W)`, and `(U,X)` from the
Appendix of `arXiv:2503.10504v2`, verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.10504».appendixSXFirst`
- `Papers.«arxiv-2503.10504».appendixSXSecond`
- `Papers.«arxiv-2503.10504».appendixSXMateZ`
- `Papers.«arxiv-2503.10504».isValidWitness_appendixSX`
- `Papers.«arxiv-2503.10504».appendixUUFirst`
- `Papers.«arxiv-2503.10504».appendixUUSecond`
- `Papers.«arxiv-2503.10504».appendixUUMateZ`
- `Papers.«arxiv-2503.10504».isValidWitness_appendixUU`
- `Papers.«arxiv-2503.10504».appendixUWFirst`
- `Papers.«arxiv-2503.10504».appendixUWSecond`
- `Papers.«arxiv-2503.10504».appendixUWMateZ`
- `Papers.«arxiv-2503.10504».isValidWitness_appendixUW`
- `Papers.«arxiv-2503.10504».appendixUXFirst`
- `Papers.«arxiv-2503.10504».appendixUXSecond`
- `Papers.«arxiv-2503.10504».appendixUXMateZ`
- `Papers.«arxiv-2503.10504».isValidWitness_appendixUX`

## Source correspondence

- `main-arxiv.tex` (`arXiv:2503.10504v2`):
  - Appendix (`TikZ/SX.tikz`, type `(S, X)`): `appendixSXFirst`,
    `appendixSXSecond`, `appendixSXMateZ`, `isValidWitness_appendixSX`.
  - Appendix (`TikZ/UU.tikz`, type `(U, U)`): `appendixUUFirst`,
    `appendixUUSecond`, `appendixUUMateZ`, `isValidWitness_appendixUU`.
  - Appendix (`TikZ/UW.tikz`, type `(U, W)`): `appendixUWFirst`,
    `appendixUWSecond`, `appendixUWMateZ`, `isValidWitness_appendixUW`.
  - Appendix (`TikZ/UX.tikz`, type `(U, X)`): `appendixUXFirst`,
    `appendixUXSecond`, `appendixUXMateZ`, `isValidWitness_appendixUX`.
-/

public section

namespace Papers.arxiv_2503_10504

private lemma verifyAppendixWitness10
    {P Q : ColouredSquare} {Z : LatinSquare (Fin 10)}
    {fP fQ fZ : Fin 10 → Fin 10 → Fin 10}
    {cP cQ : Fin 10 → Fin 10 → CellColour}
    {hfP : checkLatin10 fP = true} {hfQ : checkLatin10 fQ = true}
    {hfZ : checkLatin10 fZ = true}
    (eP : P = ⟨latinSquareOfCheck10 fP hfP, cP⟩)
    (eQ : Q = ⟨latinSquareOfCheck10 fQ hfQ, cQ⟩)
    (eZ : Z = latinSquareOfCheck10 fZ hfZ)
    {mt₁ mt₂ : MyrvoldType}
    (ht1 : checkHasMyrvoldType10 fP cP mt₁ = true)
    (ht2 : checkHasMyrvoldType10 fQ cQ mt₂ = true)
    (hmul : checkMulEq10 fP fZ fQ = true)
    (hcc : checkColourConsistent10 fP fQ cP cQ = true)
    (hnf : checkNormalForm10 fP fQ cP cQ = true)
    (Ω : LatinSquare (Fin 4)) (hΩ : Ω = omega1 ∨ Ω = omega2)
    (hs1 : checkSquareSubsquareConsistent10 fP Ω = true)
    (hs2 : checkSquareSubsquareConsistent10 fQ Ω = true) :
    IsColouredTRP P Q ∧
      P.HasMyrvoldType mt₁ ∧
      Q.HasMyrvoldType mt₂ ∧
      HasMyrvoldPairType P Q s(mt₁, mt₂) ∧
      IsInNormalForm P Q ∧
      IsSubsquareConsistent P.sq Q.sq ∧
      Z.Orthogonal Q.sq := by
  subst eP eQ eZ
  have hP : ((latinSquareOfCheck10 fP hfP : LatinSquare (Fin 10)) :
      Fin 10 → Fin 10 → Fin 10) = fP :=
    funext fun i ↦ funext fun j ↦ latinSquareOfCheck10_apply _ _ i j
  have hQ : ((latinSquareOfCheck10 fQ hfQ : LatinSquare (Fin 10)) :
      Fin 10 → Fin 10 → Fin 10) = fQ :=
    funext fun i ↦ funext fun j ↦ latinSquareOfCheck10_apply _ _ i j
  have hZ : ((latinSquareOfCheck10 fZ hfZ : LatinSquare (Fin 10)) :
      Fin 10 → Fin 10 → Fin 10) = fZ :=
    funext fun i ↦ funext fun j ↦ latinSquareOfCheck10_apply _ _ i j
  have h1 : (⟨latinSquareOfCheck10 fP hfP, cP⟩ : ColouredSquare).HasMyrvoldType mt₁ :=
    hasMyrvoldType_of_check10 _ mt₁ (by simpa [hP] using ht1)
  have h2 : (⟨latinSquareOfCheck10 fQ hfQ, cQ⟩ : ColouredSquare).HasMyrvoldType mt₂ :=
    hasMyrvoldType_of_check10 _ mt₂ (by simpa [hQ] using ht2)
  have hm := isTRP_and_orthogonal_of_checkMulEq10
    (latinSquareOfCheck10 fP hfP) (latinSquareOfCheck10 fZ hfZ) (latinSquareOfCheck10 fQ hfQ)
    (by simpa [hP, hZ, hQ] using hmul)
  have hc : AreColourConsistent ⟨latinSquareOfCheck10 fP hfP, cP⟩
      ⟨latinSquareOfCheck10 fQ hfQ, cQ⟩ :=
    areColourConsistent_of_check10 _ _ (by simpa [hP, hQ] using hcc)
  have hn : IsInNormalForm ⟨latinSquareOfCheck10 fP hfP, cP⟩
      ⟨latinSquareOfCheck10 fQ hfQ, cQ⟩ :=
    isInNormalForm_of_check10 _ _ (by simpa [hP, hQ] using hnf)
  have hsub : IsSubsquareConsistentWith
      (latinSquareOfCheck10 fP hfP) (latinSquareOfCheck10 fQ hfQ) Ω :=
    isSubsquareConsistentWith_iff.mpr
      ⟨isSquareSubsquareConsistentWith_iff_check10.mpr (by simpa [hP] using hs1),
       isSquareSubsquareConsistentWith_iff_check10.mpr (by simpa [hQ] using hs2)⟩
  have hs : IsSubsquareConsistent (latinSquareOfCheck10 fP hfP) (latinSquareOfCheck10 fQ hfQ) := by
    rcases hΩ with rfl | rfl
    · exact isSubsquareConsistent_iff.mpr (Or.inl hsub)
    · exact isSubsquareConsistent_iff.mpr (Or.inr hsub)
  exact ⟨isColouredTRP_iff.mpr ⟨(ColouredSquare.hasMyrvoldType_iff.mp h1).1,
      (ColouredSquare.hasMyrvoldType_iff.mp h2).1, hm.2.1, hc⟩, h1, h2,
    hasMyrvoldPairType_iff.mpr ⟨mt₁, mt₂, rfl, h1, h2⟩, hn, hs, hm.2.2⟩

/-! ### Appendix witness `(S, X)` (`TikZ/SX.tikz`) -/

private def sxFirstTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 1, 3, 4, 5, 6, 2, 7, 8, 9]
  | 1 => ![1, 6, 9, 2, 3, 4, 0, 8, 5, 7]
  | 2 => ![3, 8, 2, 1, 7, 5, 6, 4, 9, 0]
  | 3 => ![4, 2, 7, 0, 1, 8, 3, 9, 6, 5]
  | 4 => ![5, 0, 8, 9, 2, 3, 7, 1, 4, 6]
  | 5 => ![7, 3, 0, 5, 9, 1, 4, 6, 2, 8]
  | 6 => ![8, 5, 1, 6, 0, 2, 9, 3, 7, 4]
  | 7 => ![2, 4, 5, 7, 6, 9, 8, 0, 3, 1]
  | 8 => ![6, 9, 4, 3, 8, 7, 1, 5, 0, 2]
  | 9 => ![9, 7, 6, 8, 4, 0, 5, 2, 1, 3]

private def sxFirstCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .white, .light, .light, .light, .white, .light, .light, .light]
  | 1 => ![.white, .light, .light, .white, .white, .light, .white, .light, .light, .light]
  | 2 => ![.white, .light, .white, .white, .light, .light, .light, .light, .light, .white]
  | 3 => ![.light, .white, .light, .white, .white, .light, .white, .light, .light, .light]
  | 4 => ![.light, .white, .light, .light, .white, .white, .light, .white, .light, .light]
  | 5 => ![.light, .white, .white, .light, .light, .white, .light, .light, .white, .light]
  | 6 => ![.light, .light, .white, .light, .white, .white, .light, .white, .light, .light]
  | 7 => ![.white, .dark, .light, .dark, .dark, .dark, .light, .white, .white, .white]
  | 8 => ![.dark, .light, .dark, .white, .dark, .dark, .white, .light, .white, .white]
  | 9 => ![.dark, .dark, .dark, .dark, .light, .white, .light, .white, .white, .white]

private def sxSecondTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![2, 6, 1, 4, 7, 3, 5, 9, 0, 8]
  | 1 => ![4, 9, 3, 5, 2, 0, 6, 8, 7, 1]
  | 2 => ![7, 1, 2, 9, 0, 4, 8, 5, 6, 3]
  | 3 => ![8, 0, 5, 3, 1, 6, 4, 2, 9, 7]
  | 4 => ![0, 5, 7, 8, 3, 9, 1, 4, 2, 6]
  | 5 => ![1, 4, 6, 0, 9, 5, 7, 3, 8, 2]
  | 6 => ![3, 7, 9, 6, 8, 1, 2, 0, 4, 5]
  | 7 => ![5, 3, 4, 2, 6, 8, 9, 7, 1, 0]
  | 8 => ![6, 8, 0, 7, 4, 2, 3, 1, 5, 9]
  | 9 => ![9, 2, 8, 1, 5, 7, 0, 6, 3, 4]

private def sxSecondCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .light, .white, .light, .light, .white, .light, .light, .white, .light]
  | 1 => ![.light, .light, .white, .light, .white, .white, .light, .light, .light, .white]
  | 2 => ![.light, .white, .white, .light, .white, .light, .light, .light, .light, .white]
  | 3 => ![.light, .white, .light, .white, .white, .light, .light, .white, .light, .light]
  | 4 => ![.white, .light, .light, .dark, .white, .dark, .white, .light, .white, .light]
  | 5 => ![.white, .dark, .dark, .white, .light, .light, .light, .white, .light, .white]
  | 6 => ![.white, .dark, .light, .light, .dark, .white, .white, .white, .light, .light]
  | 7 => ![.light, .white, .dark, .white, .dark, .light, .light, .light, .white, .white]
  | 8 => ![.dark, .light, .white, .dark, .light, .white, .white, .white, .light, .light]
  | 9 => ![.dark, .white, .light, .white, .light, .dark, .white, .light, .white, .light]

private def sxMateTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![7, 1, 6, 0, 2, 4, 9, 3, 8, 5]
  | 1 => ![3, 8, 0, 5, 4, 9, 2, 1, 6, 7]
  | 2 => ![5, 0, 2, 4, 6, 1, 7, 8, 3, 9]
  | 3 => ![6, 4, 7, 8, 3, 0, 5, 9, 2, 1]
  | 4 => ![0, 6, 3, 9, 1, 7, 8, 2, 5, 4]
  | 5 => ![1, 7, 9, 3, 5, 2, 4, 6, 0, 8]
  | 6 => ![2, 9, 1, 6, 8, 5, 0, 7, 4, 3]
  | 7 => ![4, 5, 8, 1, 7, 3, 6, 0, 9, 2]
  | 8 => ![8, 2, 5, 7, 9, 6, 3, 4, 1, 0]
  | 9 => ![9, 3, 4, 2, 0, 8, 1, 5, 7, 6]

/-- First coloured `10 × 10` Latin square (type `S`) of the `(S, X)` witness. -/
def appendixSXFirst : ColouredSquare where
  sq := latinSquareOfCheck10 sxFirstTable (by decide)
  col := sxFirstCol

/-- Second coloured `10 × 10` Latin square (type `X`) of the `(S, X)` witness. -/
def appendixSXSecond : ColouredSquare where
  sq := latinSquareOfCheck10 sxSecondTable (by decide)
  col := sxSecondCol

/-- Composition square `Z = P⁻¹ * Q` for the `(S, X)` witness, orthogonal to
`appendixSXSecond.sq`. -/
def appendixSXMateZ : LatinSquare (Fin 10) :=
  latinSquareOfCheck10 sxMateTable (by decide)

/-- Complete verification of the `(S, X)` witness: `(appendixSXFirst, appendixSXSecond)` is a
normal-form coloured TRP of Myrvold pair type `s(.S, .X)`, is subsquare-consistent, and yields the
explicit orthogonal `10 × 10` Latin square pair `(appendixSXMateZ, appendixSXSecond.sq)`. -/
theorem isValidWitness_appendixSX :
    IsColouredTRP appendixSXFirst appendixSXSecond ∧
      appendixSXFirst.HasMyrvoldType .S ∧
      appendixSXSecond.HasMyrvoldType .X ∧
      HasMyrvoldPairType appendixSXFirst appendixSXSecond s(.S, .X) ∧
      IsInNormalForm appendixSXFirst appendixSXSecond ∧
      IsSubsquareConsistent appendixSXFirst.sq appendixSXSecond.sq ∧
      appendixSXMateZ.Orthogonal appendixSXSecond.sq := by
  exact verifyAppendixWitness10 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) omega1 (Or.inl rfl) (by decide) (by decide)

/-! ### Appendix witness `(U, U)` (`TikZ/UU.tikz`) -/

private def uuFirstTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 1, 2, 4, 5, 6, 3, 7, 8, 9]
  | 1 => ![1, 7, 8, 0, 4, 2, 5, 9, 3, 6]
  | 2 => ![2, 9, 7, 1, 8, 3, 0, 4, 6, 5]
  | 3 => ![3, 5, 0, 7, 2, 4, 6, 8, 9, 1]
  | 4 => ![4, 2, 6, 3, 0, 9, 7, 1, 5, 8]
  | 5 => ![9, 6, 1, 2, 3, 7, 8, 5, 0, 4]
  | 6 => ![5, 8, 3, 6, 9, 1, 4, 0, 2, 7]
  | 7 => ![8, 3, 4, 9, 1, 5, 2, 6, 7, 0]
  | 8 => ![6, 0, 9, 5, 7, 8, 1, 2, 4, 3]
  | 9 => ![7, 4, 5, 8, 6, 0, 9, 3, 1, 2]

private def uuFirstCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .white, .light, .light, .light, .white, .light, .light, .light]
  | 1 => ![.white, .light, .light, .white, .light, .white, .light, .light, .white, .light]
  | 2 => ![.white, .light, .light, .white, .light, .white, .white, .light, .light, .light]
  | 3 => ![.white, .light, .white, .light, .white, .light, .light, .light, .light, .white]
  | 4 => ![.light, .white, .light, .white, .white, .light, .light, .white, .light, .light]
  | 5 => ![.light, .light, .white, .white, .white, .light, .light, .light, .white, .light]
  | 6 => ![.dark, .dark, .white, .light, .light, .white, .light, .white, .white, .light]
  | 7 => ![.light, .white, .light, .dark, .white, .dark, .white, .light, .light, .white]
  | 8 => ![.light, .white, .dark, .dark, .dark, .dark, .white, .white, .light, .white]
  | 9 => ![.dark, .dark, .dark, .light, .dark, .white, .light, .white, .white, .white]

private def uuSecondTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 3, 6, 1, 9, 7, 5, 8, 4, 2]
  | 1 => ![2, 5, 1, 8, 0, 6, 4, 9, 7, 3]
  | 2 => ![3, 0, 4, 6, 8, 2, 7, 5, 1, 9]
  | 3 => ![6, 9, 2, 0, 1, 4, 8, 3, 5, 7]
  | 4 => ![8, 7, 0, 3, 5, 1, 9, 2, 6, 4]
  | 5 => ![9, 2, 3, 7, 4, 0, 1, 6, 8, 5]
  | 6 => ![1, 6, 5, 4, 7, 3, 2, 0, 9, 8]
  | 7 => ![7, 1, 8, 5, 3, 9, 6, 4, 2, 0]
  | 8 => ![4, 8, 9, 2, 6, 5, 0, 7, 3, 1]
  | 9 => ![5, 4, 7, 9, 2, 8, 3, 1, 0, 6]

private def uuSecondCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .light, .white, .light, .light, .light, .light, .light, .white]
  | 1 => ![.white, .light, .white, .light, .white, .light, .light, .light, .light, .white]
  | 2 => ![.white, .white, .light, .light, .light, .white, .light, .light, .white, .light]
  | 3 => ![.light, .light, .white, .white, .white, .light, .light, .white, .light, .light]
  | 4 => ![.light, .light, .white, .white, .light, .white, .light, .white, .light, .light]
  | 5 => ![.light, .white, .white, .light, .light, .white, .white, .light, .light, .light]
  | 6 => ![.white, .light, .dark, .light, .dark, .white, .white, .white, .light, .light]
  | 7 => ![.dark, .white, .light, .dark, .white, .light, .light, .light, .white, .white]
  | 8 => ![.light, .dark, .dark, .white, .dark, .dark, .white, .light, .white, .white]
  | 9 => ![.dark, .dark, .light, .dark, .white, .dark, .white, .white, .white, .light]

private def uuMateTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 7, 4, 2, 6, 5, 1, 3, 8, 9]
  | 1 => ![2, 3, 5, 9, 4, 0, 6, 1, 7, 8]
  | 2 => ![3, 8, 7, 6, 2, 1, 4, 5, 9, 0]
  | 3 => ![8, 2, 0, 1, 7, 3, 5, 9, 4, 6]
  | 4 => ![7, 1, 3, 4, 0, 6, 9, 8, 2, 5]
  | 5 => ![5, 4, 6, 3, 1, 9, 8, 7, 0, 2]
  | 6 => ![1, 5, 9, 0, 8, 2, 7, 6, 3, 4]
  | 7 => ![9, 0, 1, 8, 5, 4, 3, 2, 6, 7]
  | 8 => ![4, 6, 8, 5, 9, 7, 2, 0, 1, 3]
  | 9 => ![6, 9, 2, 7, 3, 8, 0, 4, 5, 1]

/-- First coloured `10 × 10` Latin square (type `U`) of the `(U, U)` witness. -/
def appendixUUFirst : ColouredSquare where
  sq := latinSquareOfCheck10 uuFirstTable (by decide)
  col := uuFirstCol

/-- Second coloured `10 × 10` Latin square (type `U`) of the `(U, U)` witness. -/
def appendixUUSecond : ColouredSquare where
  sq := latinSquareOfCheck10 uuSecondTable (by decide)
  col := uuSecondCol

/-- Composition square `Z = P⁻¹ * Q` for the `(U, U)` witness, orthogonal to
`appendixUUSecond.sq`. -/
def appendixUUMateZ : LatinSquare (Fin 10) :=
  latinSquareOfCheck10 uuMateTable (by decide)

/-- Complete verification of the `(U, U)` witness: `(appendixUUFirst, appendixUUSecond)` is a
normal-form coloured TRP of Myrvold pair type `s(.U, .U)`, is subsquare-consistent, and yields the
explicit orthogonal `10 × 10` Latin square pair `(appendixUUMateZ, appendixUUSecond.sq)`. -/
theorem isValidWitness_appendixUU :
    IsColouredTRP appendixUUFirst appendixUUSecond ∧
      appendixUUFirst.HasMyrvoldType .U ∧
      appendixUUSecond.HasMyrvoldType .U ∧
      HasMyrvoldPairType appendixUUFirst appendixUUSecond s(.U, .U) ∧
      IsInNormalForm appendixUUFirst appendixUUSecond ∧
      IsSubsquareConsistent appendixUUFirst.sq appendixUUSecond.sq ∧
      appendixUUMateZ.Orthogonal appendixUUSecond.sq := by
  exact verifyAppendixWitness10 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) omega2 (Or.inr rfl) (by decide) (by decide)

/-! ### Appendix witness `(U, W)` (`TikZ/UW.tikz`) -/

private def uwFirstTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 2, 3, 4, 5, 6, 1, 7, 8, 9]
  | 1 => ![1, 4, 6, 0, 9, 2, 3, 8, 5, 7]
  | 2 => ![2, 3, 5, 9, 0, 8, 7, 4, 6, 1]
  | 3 => ![5, 6, 7, 1, 3, 0, 8, 2, 9, 4]
  | 4 => ![6, 0, 1, 2, 8, 5, 4, 9, 7, 3]
  | 5 => ![7, 5, 0, 3, 4, 1, 9, 6, 2, 8]
  | 6 => ![8, 7, 2, 5, 1, 9, 6, 3, 4, 0]
  | 7 => ![9, 1, 4, 8, 2, 7, 0, 5, 3, 6]
  | 8 => ![3, 8, 9, 7, 6, 4, 2, 0, 1, 5]
  | 9 => ![4, 9, 8, 6, 7, 3, 5, 1, 0, 2]

private def uwFirstCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .white, .light, .light, .light, .white, .light, .light, .light]
  | 1 => ![.white, .light, .light, .white, .light, .white, .white, .light, .light, .light]
  | 2 => ![.white, .white, .light, .light, .white, .light, .light, .light, .light, .white]
  | 3 => ![.light, .light, .light, .white, .white, .white, .light, .white, .light, .light]
  | 4 => ![.light, .white, .white, .white, .light, .light, .light, .light, .light, .white]
  | 5 => ![.light, .light, .white, .white, .light, .white, .light, .light, .white, .light]
  | 6 => ![.dark, .light, .white, .dark, .white, .light, .light, .white, .light, .white]
  | 7 => ![.light, .white, .light, .dark, .white, .dark, .white, .light, .white, .light]
  | 8 => ![.white, .dark, .dark, .light, .dark, .dark, .white, .white, .white, .light]
  | 9 => ![.dark, .dark, .dark, .light, .dark, .white, .light, .white, .white, .white]

private def uwSecondTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 3, 7, 2, 4, 9, 5, 8, 1, 6]
  | 1 => ![1, 5, 3, 7, 2, 8, 6, 9, 0, 4]
  | 2 => ![3, 7, 1, 6, 5, 2, 0, 4, 9, 8]
  | 3 => ![5, 0, 4, 9, 1, 3, 2, 6, 8, 7]
  | 4 => ![9, 2, 6, 3, 8, 0, 7, 1, 4, 5]
  | 5 => ![2, 4, 8, 1, 6, 5, 9, 7, 3, 0]
  | 6 => ![6, 1, 5, 0, 7, 4, 8, 3, 2, 9]
  | 7 => ![7, 9, 2, 8, 3, 6, 4, 0, 5, 1]
  | 8 => ![8, 6, 9, 4, 0, 1, 3, 5, 7, 2]
  | 9 => ![4, 8, 0, 5, 9, 7, 1, 2, 6, 3]

private def uwSecondCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .light, .white, .light, .light, .light, .light, .white, .light]
  | 1 => ![.white, .light, .white, .light, .white, .light, .light, .light, .white, .light]
  | 2 => ![.white, .light, .white, .light, .light, .white, .white, .light, .light, .light]
  | 3 => ![.light, .white, .light, .light, .white, .white, .white, .light, .light, .light]
  | 4 => ![.light, .white, .light, .white, .light, .white, .light, .white, .light, .light]
  | 5 => ![.white, .light, .dark, .white, .dark, .light, .light, .light, .white, .white]
  | 6 => ![.light, .white, .light, .white, .dark, .dark, .light, .white, .white, .light]
  | 7 => ![.light, .dark, .white, .dark, .white, .light, .light, .white, .light, .white]
  | 8 => ![.dark, .light, .dark, .light, .white, .white, .white, .light, .light, .white]
  | 9 => ![.dark, .dark, .white, .dark, .light, .dark, .white, .white, .light, .white]

private def uwMateTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 2, 3, 4, 5, 6, 9, 1, 8, 7]
  | 1 => ![1, 5, 0, 8, 7, 2, 6, 4, 9, 3]
  | 2 => ![8, 6, 4, 9, 0, 1, 7, 2, 3, 5]
  | 3 => ![3, 4, 7, 2, 6, 9, 8, 5, 0, 1]
  | 4 => ![7, 0, 1, 5, 4, 3, 2, 9, 6, 8]
  | 5 => ![2, 1, 9, 3, 8, 4, 5, 0, 7, 6]
  | 6 => ![4, 7, 2, 1, 9, 8, 3, 6, 5, 0]
  | 7 => ![5, 9, 6, 7, 3, 0, 4, 8, 1, 2]
  | 8 => ![6, 3, 8, 0, 2, 5, 1, 7, 4, 9]
  | 9 => ![9, 8, 5, 6, 1, 7, 0, 3, 2, 4]

/-- First coloured `10 × 10` Latin square (type `U`) of the `(U, W)` witness. -/
def appendixUWFirst : ColouredSquare where
  sq := latinSquareOfCheck10 uwFirstTable (by decide)
  col := uwFirstCol

/-- Second coloured `10 × 10` Latin square (type `W`) of the `(U, W)` witness. -/
def appendixUWSecond : ColouredSquare where
  sq := latinSquareOfCheck10 uwSecondTable (by decide)
  col := uwSecondCol

/-- Composition square `Z = P⁻¹ * Q` for the `(U, W)` witness, orthogonal to
`appendixUWSecond.sq`. -/
def appendixUWMateZ : LatinSquare (Fin 10) :=
  latinSquareOfCheck10 uwMateTable (by decide)

/-- Complete verification of the `(U, W)` witness: `(appendixUWFirst, appendixUWSecond)` is a
normal-form coloured TRP of Myrvold pair type `s(.U, .W)`, is subsquare-consistent, and yields the
explicit orthogonal `10 × 10` Latin square pair `(appendixUWMateZ, appendixUWSecond.sq)`. -/
theorem isValidWitness_appendixUW :
    IsColouredTRP appendixUWFirst appendixUWSecond ∧
      appendixUWFirst.HasMyrvoldType .U ∧
      appendixUWSecond.HasMyrvoldType .W ∧
      HasMyrvoldPairType appendixUWFirst appendixUWSecond s(.U, .W) ∧
      IsInNormalForm appendixUWFirst appendixUWSecond ∧
      IsSubsquareConsistent appendixUWFirst.sq appendixUWSecond.sq ∧
      appendixUWMateZ.Orthogonal appendixUWSecond.sq := by
  exact verifyAppendixWitness10 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) omega2 (Or.inr rfl) (by decide) (by decide)

/-! ### Appendix witness `(U, X)` (`TikZ/UX.tikz`) -/

private def uxFirstTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 1, 2, 4, 5, 6, 3, 7, 8, 9]
  | 1 => ![1, 3, 8, 2, 6, 4, 7, 5, 9, 0]
  | 2 => ![2, 8, 9, 5, 3, 1, 4, 0, 7, 6]
  | 3 => ![5, 9, 0, 1, 2, 7, 8, 6, 3, 4]
  | 4 => ![7, 0, 4, 3, 1, 9, 2, 8, 6, 5]
  | 5 => ![9, 5, 3, 7, 0, 2, 6, 1, 4, 8]
  | 6 => ![3, 4, 7, 6, 8, 0, 5, 9, 2, 1]
  | 7 => ![6, 7, 1, 0, 4, 8, 9, 3, 5, 2]
  | 8 => ![4, 6, 5, 8, 9, 3, 0, 2, 1, 7]
  | 9 => ![8, 2, 6, 9, 7, 5, 1, 4, 0, 3]

private def uxFirstCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .white, .light, .light, .light, .white, .light, .light, .light]
  | 1 => ![.white, .white, .light, .white, .light, .light, .light, .light, .light, .white]
  | 2 => ![.white, .light, .light, .light, .white, .white, .light, .white, .light, .light]
  | 3 => ![.light, .light, .white, .white, .white, .light, .light, .light, .white, .light]
  | 4 => ![.light, .white, .light, .white, .white, .light, .white, .light, .light, .light]
  | 5 => ![.light, .light, .white, .light, .white, .white, .light, .white, .light, .light]
  | 6 => ![.white, .light, .dark, .dark, .light, .white, .light, .light, .white, .white]
  | 7 => ![.light, .dark, .white, .white, .light, .dark, .light, .white, .light, .white]
  | 8 => ![.dark, .dark, .dark, .light, .dark, .white, .white, .white, .white, .light]
  | 9 => ![.dark, .white, .light, .dark, .dark, .dark, .white, .light, .white, .white]

private def uxSecondTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 5, 9, 1, 8, 3, 7, 4, 6, 2]
  | 1 => ![3, 2, 1, 5, 6, 7, 0, 8, 4, 9]
  | 2 => ![5, 3, 6, 4, 1, 0, 9, 2, 7, 8]
  | 3 => ![6, 4, 0, 8, 3, 2, 1, 7, 9, 5]
  | 4 => ![1, 9, 3, 6, 4, 5, 2, 0, 8, 7]
  | 5 => ![2, 7, 8, 3, 9, 6, 5, 1, 0, 4]
  | 6 => ![4, 8, 2, 0, 7, 9, 6, 5, 3, 1]
  | 7 => ![7, 1, 5, 9, 0, 4, 8, 3, 2, 6]
  | 8 => ![8, 6, 4, 7, 2, 1, 3, 9, 5, 0]
  | 9 => ![9, 0, 7, 2, 5, 8, 4, 6, 1, 3]

private def uxSecondCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .light, .light, .white, .light, .white, .light, .light, .light, .white]
  | 1 => ![.white, .white, .white, .light, .light, .light, .white, .light, .light, .light]
  | 2 => ![.light, .white, .light, .light, .white, .white, .light, .white, .light, .light]
  | 3 => ![.light, .light, .white, .light, .white, .white, .white, .light, .light, .light]
  | 4 => ![.white, .light, .white, .dark, .light, .dark, .white, .white, .light, .light]
  | 5 => ![.white, .dark, .light, .white, .dark, .light, .light, .white, .white, .light]
  | 6 => ![.dark, .light, .white, .white, .dark, .light, .light, .light, .white, .white]
  | 7 => ![.light, .white, .dark, .dark, .white, .light, .light, .white, .white, .light]
  | 8 => ![.dark, .dark, .light, .light, .white, .white, .white, .light, .light, .white]
  | 9 => ![.light, .white, .dark, .white, .light, .dark, .light, .light, .white, .white]

private def uxMateTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 5, 2, 3, 6, 8, 1, 9, 4, 7]
  | 1 => ![6, 9, 7, 2, 1, 3, 8, 4, 5, 0]
  | 2 => ![3, 1, 9, 0, 4, 6, 7, 8, 2, 5]
  | 3 => ![7, 6, 3, 8, 2, 5, 9, 0, 1, 4]
  | 4 => ![1, 3, 5, 6, 7, 9, 4, 2, 0, 8]
  | 5 => ![2, 7, 1, 4, 8, 0, 6, 5, 9, 3]
  | 6 => ![8, 2, 0, 7, 9, 4, 5, 1, 3, 6]
  | 7 => ![4, 0, 8, 9, 5, 1, 3, 7, 6, 2]
  | 8 => ![9, 8, 4, 5, 3, 2, 0, 6, 7, 1]
  | 9 => ![5, 4, 6, 1, 0, 7, 2, 3, 8, 9]

/-- First coloured `10 × 10` Latin square (type `U`) of the `(U, X)` witness. -/
def appendixUXFirst : ColouredSquare where
  sq := latinSquareOfCheck10 uxFirstTable (by decide)
  col := uxFirstCol

/-- Second coloured `10 × 10` Latin square (type `X`) of the `(U, X)` witness. -/
def appendixUXSecond : ColouredSquare where
  sq := latinSquareOfCheck10 uxSecondTable (by decide)
  col := uxSecondCol

/-- Composition square `Z = P⁻¹ * Q` for the `(U, X)` witness, orthogonal to
`appendixUXSecond.sq`. -/
def appendixUXMateZ : LatinSquare (Fin 10) :=
  latinSquareOfCheck10 uxMateTable (by decide)

/-- Complete verification of the `(U, X)` witness: `(appendixUXFirst, appendixUXSecond)` is a
normal-form coloured TRP of Myrvold pair type `s(.U, .X)`, is subsquare-consistent, and yields the
explicit orthogonal `10 × 10` Latin square pair `(appendixUXMateZ, appendixUXSecond.sq)`. -/
theorem isValidWitness_appendixUX :
    IsColouredTRP appendixUXFirst appendixUXSecond ∧
      appendixUXFirst.HasMyrvoldType .U ∧
      appendixUXSecond.HasMyrvoldType .X ∧
      HasMyrvoldPairType appendixUXFirst appendixUXSecond s(.U, .X) ∧
      IsInNormalForm appendixUXFirst appendixUXSecond ∧
      IsSubsquareConsistent appendixUXFirst.sq appendixUXSecond.sq ∧
      appendixUXMateZ.Orthogonal appendixUXSecond.sq := by
  exact verifyAppendixWitness10 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) omega1 (Or.inl rfl) (by decide) (by decide)

attribute [nolint defsWithUnderscore]
  appendixSXFirst appendixSXSecond appendixSXMateZ
  appendixUUFirst appendixUUSecond appendixUUMateZ
  appendixUWFirst appendixUWSecond appendixUWMateZ
  appendixUXFirst appendixUXSecond appendixUXMateZ

end Papers.arxiv_2503_10504
