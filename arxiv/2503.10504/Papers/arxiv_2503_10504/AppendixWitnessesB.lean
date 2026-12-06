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
# Explicit Normal-Form Coloured TRP Witnesses: Cases (V,X), (W,W), (W,X), and (X,X)

Explicit `10 × 10` normal-form coloured transversal representation pairs and orthogonal mates
for the remaining four open Myrvold pair types `(V,X)`, `(W,W)`, `(W,X)`, and `(X,X)` from the
Appendix of `arXiv:2503.10504v2` (including simultaneous `omega1` and `omega2` consistency of the
`(X,X)` witness), verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.10504».appendixVXFirst`
- `Papers.«arxiv-2503.10504».appendixVXSecond`
- `Papers.«arxiv-2503.10504».appendixVXMateZ`
- `Papers.«arxiv-2503.10504».isValidWitness_appendixVX`
- `Papers.«arxiv-2503.10504».appendixWWFirst`
- `Papers.«arxiv-2503.10504».appendixWWSecond`
- `Papers.«arxiv-2503.10504».appendixWWMateZ`
- `Papers.«arxiv-2503.10504».isValidWitness_appendixWW`
- `Papers.«arxiv-2503.10504».appendixWXFirst`
- `Papers.«arxiv-2503.10504».appendixWXSecond`
- `Papers.«arxiv-2503.10504».appendixWXMateZ`
- `Papers.«arxiv-2503.10504».isValidWitness_appendixWX`
- `Papers.«arxiv-2503.10504».appendixXXFirst`
- `Papers.«arxiv-2503.10504».appendixXXSecond`
- `Papers.«arxiv-2503.10504».appendixXXMateZ`
- `Papers.«arxiv-2503.10504».isValidWitness_appendixXX`
- `Papers.«arxiv-2503.10504».isSubsquareConsistent_both_appendixXX`

## Source correspondence

- `main-arxiv.tex` (`arXiv:2503.10504v2`):
  - Appendix (`TikZ/VX.tikz`, type `(V, X)`): `appendixVXFirst`,
    `appendixVXSecond`, `appendixVXMateZ`, `isValidWitness_appendixVX`.
  - Appendix (`TikZ/WW.tikz`, type `(W, W)`): `appendixWWFirst`,
    `appendixWWSecond`, `appendixWWMateZ`, `isValidWitness_appendixWW`.
  - Appendix (`TikZ/WX.tikz`, type `(W, X)`): `appendixWXFirst`,
    `appendixWXSecond`, `appendixWXMateZ`, `isValidWitness_appendixWX`.
  - Appendix (`TikZ/XX.tikz`, type `(X, X)`): `appendixXXFirst`,
    `appendixXXSecond`, `appendixXXMateZ`, `isValidWitness_appendixXX`.
  - Section 5: `isSubsquareConsistent_both_appendixXX`.
-/

public section

namespace Papers.arxiv_2503_10504

private lemma verifyAppendixWitnessB10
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
  have eqP : ((latinSquareOfCheck10 fP hfP : LatinSquare (Fin 10)) :
      Fin 10 → Fin 10 → Fin 10) = fP :=
    funext fun i ↦ funext fun j ↦ latinSquareOfCheck10_apply _ _ i j
  have eqQ : ((latinSquareOfCheck10 fQ hfQ : LatinSquare (Fin 10)) :
      Fin 10 → Fin 10 → Fin 10) = fQ :=
    funext fun i ↦ funext fun j ↦ latinSquareOfCheck10_apply _ _ i j
  have eqZ : ((latinSquareOfCheck10 fZ hfZ : LatinSquare (Fin 10)) :
      Fin 10 → Fin 10 → Fin 10) = fZ :=
    funext fun i ↦ funext fun j ↦ latinSquareOfCheck10_apply _ _ i j
  have hm1 : (⟨latinSquareOfCheck10 fP hfP, cP⟩ : ColouredSquare).HasMyrvoldType mt₁ :=
    hasMyrvoldType_of_check10 _ mt₁ (by simpa [eqP] using ht1)
  have hm2 : (⟨latinSquareOfCheck10 fQ hfQ, cQ⟩ : ColouredSquare).HasMyrvoldType mt₂ :=
    hasMyrvoldType_of_check10 _ mt₂ (by simpa [eqQ] using ht2)
  have hprod := isTRP_and_orthogonal_of_checkMulEq10
    (latinSquareOfCheck10 fP hfP) (latinSquareOfCheck10 fZ hfZ) (latinSquareOfCheck10 fQ hfQ)
    (by simpa [eqP, eqZ, eqQ] using hmul)
  refine ⟨isColouredTRP_iff.mpr ⟨(ColouredSquare.hasMyrvoldType_iff.mp hm1).1,
      (ColouredSquare.hasMyrvoldType_iff.mp hm2).1, hprod.2.1,
      areColourConsistent_of_check10 _ _ (by simpa [eqP, eqQ] using hcc)⟩,
    hm1, hm2, hasMyrvoldPairType_iff.mpr ⟨mt₁, mt₂, rfl, hm1, hm2⟩,
    isInNormalForm_of_check10 _ _ (by simpa [eqP, eqQ] using hnf), ?_, hprod.2.2⟩
  have hsub : IsSubsquareConsistentWith
      (latinSquareOfCheck10 fP hfP) (latinSquareOfCheck10 fQ hfQ) Ω :=
    isSubsquareConsistentWith_iff.mpr
      ⟨isSquareSubsquareConsistentWith_iff_check10.mpr (by simpa [eqP] using hs1),
       isSquareSubsquareConsistentWith_iff_check10.mpr (by simpa [eqQ] using hs2)⟩
  rcases hΩ with rfl | rfl
  · exact isSubsquareConsistent_iff.mpr (Or.inl hsub)
  · exact isSubsquareConsistent_iff.mpr (Or.inr hsub)

/-! ### Appendix witness `(V, X)` (`TikZ/VX.tikz`) -/

private def vxFirstTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 2, 3, 4, 5, 6, 1, 7, 8, 9]
  | 1 => ![1, 3, 7, 5, 0, 9, 4, 8, 2, 6]
  | 2 => ![3, 0, 2, 9, 6, 8, 5, 1, 4, 7]
  | 3 => ![4, 6, 1, 8, 2, 0, 7, 9, 5, 3]
  | 4 => ![5, 1, 0, 3, 9, 7, 2, 4, 6, 8]
  | 5 => ![7, 5, 4, 0, 1, 3, 8, 6, 9, 2]
  | 6 => ![2, 7, 8, 6, 3, 4, 9, 0, 1, 5]
  | 7 => ![6, 8, 9, 2, 7, 1, 3, 5, 0, 4]
  | 8 => ![9, 4, 5, 1, 8, 2, 6, 3, 7, 0]
  | 9 => ![8, 9, 6, 7, 4, 5, 0, 2, 3, 1]

private def vxFirstCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .white, .light, .light, .light, .white, .light, .light, .light]
  | 1 => ![.white, .white, .light, .light, .white, .light, .light, .light, .white, .light]
  | 2 => ![.white, .white, .white, .light, .light, .light, .light, .white, .light, .light]
  | 3 => ![.light, .light, .white, .light, .white, .white, .light, .light, .light, .white]
  | 4 => ![.light, .white, .white, .white, .light, .light, .white, .light, .light, .light]
  | 5 => ![.light, .light, .light, .white, .white, .white, .light, .light, .light, .white]
  | 6 => ![.white, .light, .light, .dark, .white, .dark, .light, .white, .white, .light]
  | 7 => ![.light, .light, .dark, .white, .dark, .white, .white, .light, .white, .light]
  | 8 => ![.dark, .dark, .light, .white, .light, .white, .light, .white, .light, .white]
  | 9 => ![.dark, .dark, .dark, .dark, .dark, .dark, .white, .white, .white, .white]

private def vxSecondTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 3, 4, 9, 8, 1, 7, 2, 6, 5]
  | 1 => ![1, 5, 0, 8, 6, 2, 9, 7, 3, 4]
  | 2 => ![2, 6, 3, 0, 9, 8, 4, 5, 7, 1]
  | 3 => ![4, 1, 5, 2, 3, 9, 0, 6, 8, 7]
  | 4 => ![3, 8, 7, 6, 2, 5, 1, 4, 9, 0]
  | 5 => ![5, 9, 2, 4, 7, 0, 8, 3, 1, 6]
  | 6 => ![6, 4, 8, 7, 0, 3, 2, 1, 5, 9]
  | 7 => ![7, 0, 6, 1, 5, 4, 3, 9, 2, 8]
  | 8 => ![8, 2, 9, 5, 1, 7, 6, 0, 4, 3]
  | 9 => ![9, 7, 1, 3, 4, 6, 5, 8, 0, 2]

private def vxSecondCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .light, .light, .light, .white, .light, .white, .light, .light]
  | 1 => ![.white, .light, .white, .light, .light, .white, .light, .light, .white, .light]
  | 2 => ![.white, .light, .white, .white, .light, .light, .light, .light, .light, .white]
  | 3 => ![.light, .white, .light, .white, .white, .light, .white, .light, .light, .light]
  | 4 => ![.white, .light, .light, .dark, .white, .dark, .white, .light, .light, .white]
  | 5 => ![.light, .dark, .white, .light, .dark, .white, .light, .white, .white, .light]
  | 6 => ![.light, .dark, .light, .dark, .white, .white, .white, .white, .light, .light]
  | 7 => ![.light, .white, .dark, .white, .light, .dark, .white, .light, .white, .light]
  | 8 => ![.dark, .white, .dark, .light, .white, .light, .light, .white, .light, .white]
  | 9 => ![.dark, .light, .white, .white, .dark, .light, .light, .light, .white, .white]

private def vxMateTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 1, 5, 2, 8, 7, 3, 9, 4, 6]
  | 1 => ![1, 5, 4, 3, 2, 8, 6, 0, 9, 7]
  | 2 => ![6, 3, 0, 5, 4, 2, 1, 7, 8, 9]
  | 3 => ![3, 4, 8, 7, 6, 1, 9, 5, 0, 2]
  | 4 => ![2, 7, 1, 6, 3, 9, 0, 4, 5, 8]
  | 5 => ![4, 9, 2, 0, 7, 3, 5, 8, 6, 1]
  | 6 => ![7, 8, 6, 9, 1, 5, 4, 2, 3, 0]
  | 7 => ![5, 2, 9, 8, 0, 6, 7, 3, 1, 4]
  | 8 => ![9, 0, 7, 1, 5, 4, 8, 6, 2, 3]
  | 9 => ![8, 6, 3, 4, 9, 0, 2, 1, 7, 5]

/-- First coloured `10 × 10` Latin square (type `V`) of the `(V, X)` witness. -/
def appendixVXFirst : ColouredSquare where
  sq := latinSquareOfCheck10 vxFirstTable (by decide)
  col := vxFirstCol

/-- Second coloured `10 × 10` Latin square (type `X`) of the `(V, X)` witness. -/
def appendixVXSecond : ColouredSquare where
  sq := latinSquareOfCheck10 vxSecondTable (by decide)
  col := vxSecondCol

/-- Composition square `Z = P⁻¹ * Q` for the `(V, X)` witness, orthogonal to
`appendixVXSecond.sq`. -/
def appendixVXMateZ : LatinSquare (Fin 10) :=
  latinSquareOfCheck10 vxMateTable (by decide)

/-- Complete verification of the `(V, X)` witness: `(appendixVXFirst, appendixVXSecond)` is a
normal-form coloured TRP of Myrvold pair type `s(.V, .X)`, is subsquare-consistent, and yields the
explicit orthogonal `10 × 10` Latin square pair `(appendixVXMateZ, appendixVXSecond.sq)`. -/
theorem isValidWitness_appendixVX :
    IsColouredTRP appendixVXFirst appendixVXSecond ∧
      appendixVXFirst.HasMyrvoldType .V ∧
      appendixVXSecond.HasMyrvoldType .X ∧
      HasMyrvoldPairType appendixVXFirst appendixVXSecond s(.V, .X) ∧
      IsInNormalForm appendixVXFirst appendixVXSecond ∧
      IsSubsquareConsistent appendixVXFirst.sq appendixVXSecond.sq ∧
      appendixVXMateZ.Orthogonal appendixVXSecond.sq := by
  exact verifyAppendixWitnessB10 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) omega2 (Or.inr rfl) (by decide) (by decide)

/-! ### Appendix witness `(W, W)` (`TikZ/WW.tikz`) -/

private def wwFirstTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 2, 3, 4, 5, 6, 1, 7, 8, 9]
  | 1 => ![1, 3, 7, 6, 2, 9, 4, 0, 5, 8]
  | 2 => ![2, 7, 1, 5, 0, 4, 8, 9, 3, 6]
  | 3 => ![3, 5, 4, 0, 8, 1, 7, 6, 9, 2]
  | 4 => ![8, 0, 2, 3, 9, 7, 5, 1, 6, 4]
  | 5 => ![4, 1, 6, 8, 3, 5, 9, 2, 0, 7]
  | 6 => ![5, 8, 9, 7, 1, 2, 6, 3, 4, 0]
  | 7 => ![6, 9, 0, 1, 7, 8, 3, 4, 2, 5]
  | 8 => ![9, 4, 5, 2, 6, 3, 0, 8, 7, 1]
  | 9 => ![7, 6, 8, 9, 4, 0, 2, 5, 1, 3]

private def wwFirstCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .white, .light, .light, .light, .white, .light, .light, .light]
  | 1 => ![.white, .white, .light, .light, .white, .light, .light, .white, .light, .light]
  | 2 => ![.white, .light, .white, .light, .white, .light, .light, .light, .white, .light]
  | 3 => ![.white, .light, .light, .white, .light, .white, .light, .light, .light, .white]
  | 4 => ![.light, .white, .white, .white, .light, .light, .light, .white, .light, .light]
  | 5 => ![.dark, .white, .light, .light, .white, .dark, .light, .white, .white, .light]
  | 6 => ![.light, .light, .dark, .dark, .white, .white, .light, .white, .light, .white]
  | 7 => ![.light, .light, .white, .white, .dark, .dark, .white, .light, .white, .light]
  | 8 => ![.light, .dark, .light, .white, .dark, .white, .white, .light, .light, .white]
  | 9 => ![.dark, .dark, .dark, .dark, .light, .white, .white, .light, .white, .white]

private def wwSecondTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 3, 5, 8, 1, 7, 2, 4, 9, 6]
  | 1 => ![2, 0, 6, 1, 5, 9, 7, 8, 4, 3]
  | 2 => ![5, 9, 3, 2, 4, 1, 8, 0, 6, 7]
  | 3 => ![6, 1, 2, 5, 8, 0, 4, 3, 7, 9]
  | 4 => ![9, 7, 0, 4, 3, 2, 5, 6, 1, 8]
  | 5 => ![1, 5, 8, 3, 6, 4, 9, 7, 2, 0]
  | 6 => ![3, 8, 1, 9, 7, 6, 0, 2, 5, 4]
  | 7 => ![4, 2, 7, 0, 9, 8, 6, 5, 3, 1]
  | 8 => ![8, 6, 4, 7, 2, 3, 1, 9, 0, 5]
  | 9 => ![7, 4, 9, 6, 0, 5, 3, 1, 8, 2]

private def wwSecondCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .light, .light, .white, .light, .white, .light, .light, .light]
  | 1 => ![.white, .white, .light, .white, .light, .light, .light, .light, .light, .white]
  | 2 => ![.light, .light, .white, .white, .light, .white, .light, .white, .light, .light]
  | 3 => ![.light, .white, .white, .light, .light, .white, .light, .white, .light, .light]
  | 4 => ![.light, .light, .white, .light, .white, .white, .light, .light, .white, .light]
  | 5 => ![.white, .light, .dark, .white, .dark, .light, .light, .light, .white, .white]
  | 6 => ![.white, .light, .white, .dark, .dark, .light, .white, .white, .light, .light]
  | 7 => ![.dark, .white, .light, .white, .light, .dark, .light, .light, .white, .white]
  | 8 => ![.light, .dark, .light, .dark, .white, .white, .white, .light, .white, .light]
  | 9 => ![.dark, .dark, .dark, .light, .white, .dark, .white, .white, .light, .white]

private def wwMateTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 1, 8, 5, 6, 4, 9, 7, 3, 2]
  | 1 => ![2, 4, 5, 7, 0, 1, 3, 8, 6, 9]
  | 2 => ![6, 7, 0, 8, 9, 3, 2, 1, 4, 5]
  | 3 => ![7, 5, 4, 2, 3, 9, 1, 6, 8, 0]
  | 4 => ![8, 2, 7, 0, 5, 6, 4, 3, 9, 1]
  | 5 => ![1, 3, 9, 4, 8, 2, 5, 0, 7, 6]
  | 6 => ![3, 6, 2, 9, 7, 0, 8, 5, 1, 4]
  | 7 => ![5, 0, 1, 3, 4, 7, 6, 9, 2, 8]
  | 8 => ![4, 9, 3, 6, 1, 8, 0, 2, 5, 7]
  | 9 => ![9, 8, 6, 1, 2, 5, 7, 4, 0, 3]

/-- First coloured `10 × 10` Latin square (type `W`) of the `(W, W)` witness. -/
def appendixWWFirst : ColouredSquare where
  sq := latinSquareOfCheck10 wwFirstTable (by decide)
  col := wwFirstCol

/-- Second coloured `10 × 10` Latin square (type `W`) of the `(W, W)` witness. -/
def appendixWWSecond : ColouredSquare where
  sq := latinSquareOfCheck10 wwSecondTable (by decide)
  col := wwSecondCol

/-- Composition square `Z = P⁻¹ * Q` for the `(W, W)` witness, orthogonal to
`appendixWWSecond.sq`. -/
def appendixWWMateZ : LatinSquare (Fin 10) :=
  latinSquareOfCheck10 wwMateTable (by decide)

/-- Complete verification of the `(W, W)` witness: `(appendixWWFirst, appendixWWSecond)` is a
normal-form coloured TRP of Myrvold pair type `s(.W, .W)`, is subsquare-consistent, and yields the
explicit orthogonal `10 × 10` Latin square pair `(appendixWWMateZ, appendixWWSecond.sq)`. -/
theorem isValidWitness_appendixWW :
    IsColouredTRP appendixWWFirst appendixWWSecond ∧
      appendixWWFirst.HasMyrvoldType .W ∧
      appendixWWSecond.HasMyrvoldType .W ∧
      HasMyrvoldPairType appendixWWFirst appendixWWSecond s(.W, .W) ∧
      IsInNormalForm appendixWWFirst appendixWWSecond ∧
      IsSubsquareConsistent appendixWWFirst.sq appendixWWSecond.sq ∧
      appendixWWMateZ.Orthogonal appendixWWSecond.sq := by
  exact verifyAppendixWitnessB10 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) omega2 (Or.inr rfl) (by decide) (by decide)

/-! ### Appendix witness `(W, X)` (`TikZ/WX.tikz`) -/

private def wxFirstTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 1, 3, 4, 5, 6, 2, 7, 8, 9]
  | 1 => ![1, 5, 0, 2, 7, 9, 8, 6, 4, 3]
  | 2 => ![2, 6, 9, 0, 8, 1, 3, 4, 7, 5]
  | 3 => ![3, 2, 5, 7, 0, 4, 1, 8, 9, 6]
  | 4 => ![7, 9, 1, 8, 2, 3, 5, 0, 6, 4]
  | 5 => ![4, 0, 7, 5, 6, 2, 9, 3, 1, 8]
  | 6 => ![5, 4, 2, 3, 9, 8, 6, 1, 0, 7]
  | 7 => ![6, 7, 8, 9, 1, 0, 4, 5, 3, 2]
  | 8 => ![8, 3, 6, 1, 4, 5, 7, 9, 2, 0]
  | 9 => ![9, 8, 4, 6, 3, 7, 0, 2, 5, 1]

private def wxFirstCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .white, .light, .light, .light, .white, .light, .light, .light]
  | 1 => ![.white, .light, .white, .white, .light, .light, .light, .light, .light, .white]
  | 2 => ![.white, .light, .light, .white, .light, .white, .white, .light, .light, .light]
  | 3 => ![.white, .white, .light, .light, .white, .light, .white, .light, .light, .light]
  | 4 => ![.light, .light, .white, .light, .white, .white, .light, .white, .light, .light]
  | 5 => ![.dark, .white, .light, .light, .dark, .white, .light, .white, .white, .light]
  | 6 => ![.dark, .dark, .white, .white, .light, .light, .light, .white, .white, .light]
  | 7 => ![.light, .light, .dark, .dark, .white, .white, .light, .light, .white, .white]
  | 8 => ![.light, .white, .light, .white, .dark, .dark, .light, .light, .white, .white]
  | 9 => ![.light, .dark, .dark, .dark, .white, .dark, .white, .white, .light, .white]

private def wxSecondTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![6, 1, 7, 2, 0, 8, 3, 9, 5, 4]
  | 1 => ![7, 3, 0, 5, 9, 1, 4, 2, 8, 6]
  | 2 => ![8, 7, 2, 0, 3, 4, 5, 6, 1, 9]
  | 3 => ![9, 0, 5, 1, 8, 3, 6, 7, 4, 2]
  | 4 => ![0, 2, 4, 8, 6, 9, 7, 1, 3, 5]
  | 5 => ![1, 6, 8, 4, 2, 5, 0, 3, 9, 7]
  | 6 => ![2, 8, 1, 7, 4, 6, 9, 5, 0, 3]
  | 7 => ![3, 4, 6, 9, 5, 2, 8, 0, 7, 1]
  | 8 => ![4, 5, 9, 3, 1, 7, 2, 8, 6, 0]
  | 9 => ![5, 9, 3, 6, 7, 0, 1, 4, 2, 8]

private def wxSecondCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.light, .white, .light, .white, .white, .light, .white, .light, .light, .light]
  | 1 => ![.light, .white, .white, .light, .light, .white, .light, .white, .light, .light]
  | 2 => ![.light, .light, .white, .white, .white, .light, .light, .light, .white, .light]
  | 3 => ![.light, .white, .light, .white, .light, .white, .light, .light, .light, .white]
  | 4 => ![.white, .white, .dark, .light, .dark, .light, .light, .white, .white, .light]
  | 5 => ![.white, .light, .dark, .light, .white, .dark, .white, .white, .light, .light]
  | 6 => ![.white, .dark, .white, .light, .dark, .light, .light, .light, .white, .white]
  | 7 => ![.white, .dark, .light, .dark, .light, .white, .light, .white, .light, .white]
  | 8 => ![.dark, .light, .light, .white, .white, .dark, .white, .light, .light, .white]
  | 9 => ![.dark, .light, .white, .dark, .light, .white, .white, .light, .white, .light]

private def wxMateTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![7, 0, 5, 1, 3, 6, 2, 8, 9, 4]
  | 1 => ![4, 8, 1, 5, 6, 2, 7, 9, 0, 3]
  | 2 => ![8, 7, 6, 2, 9, 3, 4, 1, 5, 0]
  | 3 => ![9, 5, 3, 8, 2, 4, 6, 0, 1, 7]
  | 4 => ![0, 3, 9, 4, 5, 1, 8, 6, 7, 2]
  | 5 => ![1, 2, 7, 0, 4, 8, 9, 5, 3, 6]
  | 6 => ![2, 9, 4, 3, 8, 0, 5, 7, 6, 1]
  | 7 => ![3, 6, 8, 7, 0, 5, 1, 4, 2, 9]
  | 8 => ![5, 1, 2, 6, 7, 9, 0, 3, 4, 8]
  | 9 => ![6, 4, 0, 9, 1, 7, 3, 2, 8, 5]

/-- First coloured `10 × 10` Latin square (type `W`) of the `(W, X)` witness. -/
def appendixWXFirst : ColouredSquare where
  sq := latinSquareOfCheck10 wxFirstTable (by decide)
  col := wxFirstCol

/-- Second coloured `10 × 10` Latin square (type `X`) of the `(W, X)` witness. -/
def appendixWXSecond : ColouredSquare where
  sq := latinSquareOfCheck10 wxSecondTable (by decide)
  col := wxSecondCol

/-- Composition square `Z = P⁻¹ * Q` for the `(W, X)` witness, orthogonal to
`appendixWXSecond.sq`. -/
def appendixWXMateZ : LatinSquare (Fin 10) :=
  latinSquareOfCheck10 wxMateTable (by decide)

/-- Complete verification of the `(W, X)` witness: `(appendixWXFirst, appendixWXSecond)` is a
normal-form coloured TRP of Myrvold pair type `s(.W, .X)`, is subsquare-consistent, and yields the
explicit orthogonal `10 × 10` Latin square pair `(appendixWXMateZ, appendixWXSecond.sq)`. -/
theorem isValidWitness_appendixWX :
    IsColouredTRP appendixWXFirst appendixWXSecond ∧
      appendixWXFirst.HasMyrvoldType .W ∧
      appendixWXSecond.HasMyrvoldType .X ∧
      HasMyrvoldPairType appendixWXFirst appendixWXSecond s(.W, .X) ∧
      IsInNormalForm appendixWXFirst appendixWXSecond ∧
      IsSubsquareConsistent appendixWXFirst.sq appendixWXSecond.sq ∧
      appendixWXMateZ.Orthogonal appendixWXSecond.sq := by
  exact verifyAppendixWitnessB10 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) omega1 (Or.inl rfl) (by decide) (by decide)

/-! ### Appendix witness `(X, X)` (`TikZ/XX.tikz`) -/

private def xxFirstTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 1, 3, 4, 5, 6, 2, 7, 8, 9]
  | 1 => ![1, 7, 6, 3, 2, 8, 5, 9, 4, 0]
  | 2 => ![2, 9, 1, 5, 6, 3, 7, 8, 0, 4]
  | 3 => ![6, 2, 9, 8, 3, 1, 4, 0, 7, 5]
  | 4 => ![3, 6, 0, 7, 8, 4, 9, 2, 5, 1]
  | 5 => ![4, 5, 2, 9, 7, 0, 3, 1, 6, 8]
  | 6 => ![5, 8, 4, 0, 1, 7, 6, 3, 9, 2]
  | 7 => ![7, 0, 5, 2, 4, 9, 8, 6, 1, 3]
  | 8 => ![8, 4, 7, 1, 9, 2, 0, 5, 3, 6]
  | 9 => ![9, 3, 8, 6, 0, 5, 1, 4, 2, 7]

private def xxFirstCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .white, .white, .light, .light, .light, .white, .light, .light, .light]
  | 1 => ![.white, .light, .light, .white, .white, .light, .light, .light, .light, .white]
  | 2 => ![.white, .light, .white, .light, .light, .white, .light, .light, .white, .light]
  | 3 => ![.light, .white, .light, .light, .white, .white, .light, .white, .light, .light]
  | 4 => ![.white, .dark, .white, .light, .dark, .light, .light, .white, .light, .white]
  | 5 => ![.light, .dark, .white, .dark, .light, .white, .white, .white, .light, .light]
  | 6 => ![.light, .light, .dark, .white, .white, .dark, .light, .white, .light, .white]
  | 7 => ![.dark, .white, .light, .white, .light, .dark, .light, .light, .white, .white]
  | 8 => ![.light, .light, .dark, .white, .dark, .white, .white, .light, .white, .light]
  | 9 => ![.dark, .white, .light, .dark, .white, .light, .white, .light, .white, .light]

private def xxSecondTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 7, 2, 8, 1, 5, 9, 6, 3, 4]
  | 1 => ![3, 2, 5, 4, 0, 8, 7, 1, 9, 6]
  | 2 => ![6, 8, 0, 2, 7, 3, 1, 5, 4, 9]
  | 3 => ![8, 9, 3, 0, 4, 1, 5, 2, 6, 7]
  | 4 => ![1, 0, 4, 7, 9, 6, 3, 8, 2, 5]
  | 5 => ![2, 6, 9, 3, 5, 7, 0, 4, 1, 8]
  | 6 => ![4, 3, 7, 5, 2, 9, 6, 0, 8, 1]
  | 7 => ![5, 4, 1, 6, 8, 0, 2, 9, 7, 3]
  | 8 => ![7, 1, 8, 9, 6, 2, 4, 3, 5, 0]
  | 9 => ![9, 5, 6, 1, 3, 4, 8, 7, 0, 2]

private def xxSecondCol : Fin 10 → Fin 10 → CellColour
  | 0 => ![.white, .light, .white, .light, .white, .light, .light, .light, .white, .light]
  | 1 => ![.white, .white, .light, .light, .white, .light, .light, .white, .light, .light]
  | 2 => ![.light, .light, .white, .white, .light, .white, .white, .light, .light, .light]
  | 3 => ![.light, .light, .white, .white, .light, .white, .light, .white, .light, .light]
  | 4 => ![.white, .white, .dark, .light, .dark, .light, .white, .light, .white, .light]
  | 5 => ![.white, .dark, .light, .white, .light, .dark, .white, .light, .white, .light]
  | 6 => ![.light, .white, .dark, .light, .white, .dark, .light, .white, .light, .white]
  | 7 => ![.light, .light, .white, .dark, .dark, .white, .white, .light, .light, .white]
  | 8 => ![.dark, .white, .light, .dark, .light, .white, .light, .white, .light, .white]
  | 9 => ![.dark, .dark, .light, .white, .white, .light, .light, .light, .white, .white]

private def xxMateTable : Fin 10 → Fin 10 → Fin 10
  | 0 => ![0, 1, 5, 3, 6, 9, 4, 7, 8, 2]
  | 1 => ![4, 3, 7, 0, 9, 1, 2, 5, 6, 8]
  | 2 => ![3, 6, 4, 7, 5, 2, 9, 8, 1, 0]
  | 3 => ![8, 2, 0, 6, 7, 3, 1, 4, 5, 9]
  | 4 => ![1, 7, 6, 4, 8, 0, 5, 2, 9, 3]
  | 5 => ![2, 4, 3, 1, 0, 6, 8, 9, 7, 5]
  | 6 => ![5, 9, 8, 2, 1, 7, 6, 3, 0, 4]
  | 7 => ![6, 8, 2, 9, 4, 5, 0, 1, 3, 7]
  | 8 => ![7, 0, 9, 5, 2, 8, 3, 6, 4, 1]
  | 9 => ![9, 5, 1, 8, 3, 4, 7, 0, 2, 6]

/-- First coloured `10 × 10` Latin square (type `X`) of the `(X, X)` witness. -/
def appendixXXFirst : ColouredSquare where
  sq := latinSquareOfCheck10 xxFirstTable (by decide)
  col := xxFirstCol

/-- Second coloured `10 × 10` Latin square (type `X`) of the `(X, X)` witness. -/
def appendixXXSecond : ColouredSquare where
  sq := latinSquareOfCheck10 xxSecondTable (by decide)
  col := xxSecondCol

/-- Composition square `Z = P⁻¹ * Q` for the `(X, X)` witness, orthogonal to
`appendixXXSecond.sq`. -/
def appendixXXMateZ : LatinSquare (Fin 10) :=
  latinSquareOfCheck10 xxMateTable (by decide)

/-- Complete verification of the `(X, X)` witness: `(appendixXXFirst, appendixXXSecond)` is a
normal-form coloured TRP of Myrvold pair type `s(.X, .X)`, is subsquare-consistent, and yields the
explicit orthogonal `10 × 10` Latin square pair `(appendixXXMateZ, appendixXXSecond.sq)`. -/
theorem isValidWitness_appendixXX :
    IsColouredTRP appendixXXFirst appendixXXSecond ∧
      appendixXXFirst.HasMyrvoldType .X ∧
      appendixXXSecond.HasMyrvoldType .X ∧
      HasMyrvoldPairType appendixXXFirst appendixXXSecond s(.X, .X) ∧
      IsInNormalForm appendixXXFirst appendixXXSecond ∧
      IsSubsquareConsistent appendixXXFirst.sq appendixXXSecond.sq ∧
      appendixXXMateZ.Orthogonal appendixXXSecond.sq := by
  exact verifyAppendixWitnessB10 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) omega1 (Or.inl rfl) (by decide) (by decide)

/-- The `(X, X)` witness `(appendixXXFirst, appendixXXSecond)` is simultaneously
subsquare-consistent with both `omega1` and `omega2`. -/
theorem isSubsquareConsistent_both_appendixXX :
    IsSubsquareConsistentWith appendixXXFirst.sq appendixXXSecond.sq omega1 ∧
      IsSubsquareConsistentWith appendixXXFirst.sq appendixXXSecond.sq omega2 := by
  have hP : (appendixXXFirst.sq : Fin 10 → Fin 10 → Fin 10) = xxFirstTable :=
    funext fun i ↦ funext fun j ↦ latinSquareOfCheck10_apply _ _ i j
  have hQ : (appendixXXSecond.sq : Fin 10 → Fin 10 → Fin 10) = xxSecondTable :=
    funext fun i ↦ funext fun j ↦ latinSquareOfCheck10_apply _ _ i j
  exact ⟨isSubsquareConsistentWith_iff.mpr
      ⟨isSquareSubsquareConsistentWith_iff_check10.mpr (by rw [hP]; decide),
       isSquareSubsquareConsistentWith_iff_check10.mpr (by rw [hQ]; decide)⟩,
    isSubsquareConsistentWith_iff.mpr
      ⟨isSquareSubsquareConsistentWith_iff_check10.mpr (by rw [hP]; decide),
       isSquareSubsquareConsistentWith_iff_check10.mpr (by rw [hQ]; decide)⟩⟩

attribute [nolint defsWithUnderscore]
  appendixVXFirst appendixVXSecond appendixVXMateZ
  appendixWWFirst appendixWWSecond appendixWWMateZ
  appendixWXFirst appendixWXSecond appendixWXMateZ
  appendixXXFirst appendixXXSecond appendixXXMateZ

end Papers.arxiv_2503_10504
