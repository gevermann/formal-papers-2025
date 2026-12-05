module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, Wenjuan Chen, "The
   logic of quasi MV star algebras", arXiv:2503.14081, https://arxiv.org/abs/2503.14081v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, and Wenjuan Chen,
"The logic of quasi-MV* algebras", arXiv:2503.14081 (v1), https://arxiv.org/abs/2503.14081v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2503_14081/README.md.
-/

public import PaperLib.Algebra.MVStarAlgebra.QuasiWajsbergStar

/-!
# Equational Calculus and Quasi-Lattice Structure of Quasi-Wajsberg* Algebras

This module formalizes the equational calculus and quasi-lattice structure of quasi-Wajsberg\*
algebras in Section 3 (`\label{Sec-qw}`, lines 456–863 of `main.tex`) of Lei Cai, Yingying Jiang,
and Wenjuan Chen, *"The logic of quasi-MV\* algebras"* (`arXiv:2503.14081v1`), under standard Lean
axioms, on the canonical shared carrier `QuasiWajsbergStarAlgebra`.

## Main declarations

- **Derived meet, negation-implication symmetry, and constant identities**:
  `qwsInf_symm`, `qwsInf_assoc_eq`, `qwsNeg_imp_swap`, `qwsImp_neg_swap`,
  `qwsNeg_qwsImp_eq_qwsImp_qwsNeg`, `qwsImp_diag_eq`, `qwsNeg_qwsImp_self`,
  `qwsZero_eq_qwsImp_self`, `qwsNeg_zero_eq_zero`, `qwsZero_imp_qwsPos`, `qwsPos_qwsZero_qwsImp`,
  `qwsZero_qwsImp_qwsPos_eq`, `qwsZero_imp_qwsNegPart`, `qwsNegPart_qwsZero_qwsImp`,
  `qwsZero_qwsImp_qwsNegPart_eq`, `qwsZero_imp_one`, `qwsZero_qwsImp_neg_one`, `qwsOne_imp_zero`,
  `qwsNeg_one_qwsImp_zero`, `qwsNeg_one_imp_one`, `qwsOne_imp_neg_one`, `qwsPos_zero`,
  `qwsNegPart_zero`, `qwsPos_one`, `qwsNegPart_neg_one`, `qwsNegPart_one`, `qwsPos_neg_one`,
  `qwsZero_imp_qwsImp`, `qwsZero_qwsImp_neg_imp`, `qwsImp_qwsZero_eq_neg`, `qwsNeg_imp_qwsZero`.
- **Join, meet, implication distribution, and regularization laws**:
  `qwsSup_idem_eq`, `qwsInf_self`, `qwsImp_qwsInf`, `qwsInf_qwsImp`, `qwsSup_qwsImp`,
  `qwsImp_reg_left`, `qwsImp_reg_right`, `qwsImp_reg_both`, `qwsZero_qwsImp_qwsSup`,
  `qwsSup_reg_both`, `qwsSup_reg_left`, `qwsSup_reg_right`, `qwsZero_qwsImp_qwsInf`,
  `isRegular_qwsInf`, `qwsInf_eq_qwsInf_zero`, `qwsInf_zero_left`, `qwsInf_zero_right`.
- **Positive/negative-part calculus, decomposition, distribution, and quasi-absorption**:
  `qwsZero_imp_qwsPos_neg`, `qwsZero_imp_qwsNegPart_neg`, `qwsZero_imp_qwsNegPart_qwsPos`,
  `qwsZero_imp_qwsPos_qwsNegPart`, `qwsZero_imp_qwsPos_idem`, `qwsZero_imp_qwsNegPart_idem`,
  `qwsPos_neg_qwsImp`, `qwsImp_qwsPos_neg`, `qwsNegPart_neg_qwsImp`, `qwsImp_qwsNegPart_neg`,
  `qwsNegPart_qwsPos_qwsImp`, `qwsPos_qwsNegPart_qwsImp`, `qwsImp_qwsNegPart_qwsPos`,
  `qwsImp_qwsPos_qwsNegPart`, `qwsPos_idem_qwsImp`, `qwsImp_qwsPos_idem`,
  `qwsNegPart_idem_qwsImp`, `qwsImp_qwsNegPart_idem`, `qwsSup_zero_right_eq`,
  `qwsInf_zero_right_eq`, `qwsPos_qwsSup_zero`, `qwsNegPart_qwsInf_zero`,
  `qwsNegPart_qwsSup_zero`, `qwsPos_qwsInf_zero`, `qwsSup_eq_imp_pos_neg`,
  `qwsInf_eq_imp_pos_neg`, `qwsPos_qwsSup_qwsNegPart`, `qwsPos_qwsInf_qwsNegPart`,
  `qwsZero_qwsImp_eq_neg_pos_imp_negPart`, `qwsPos_qwsSup`, `qwsNegPart_qwsSup`, `qwsPos_qwsInf`,
  `qwsNegPart_qwsInf`, `qwsSup_qwsInf_self`, `qwsInf_qwsSup_self`.
- **Quasi-lattice structure**:
  `IsQuasiLattice`, `isQuasiLattice_def`, `isQuasiLattice_iff`, `qwsSup_qwsSup_self`,
  `qwsInf_qwsInf_self`, `isQuasiLattice_qwsSup_qwsInf`.

## Source correspondence

Corresponds to Section 3 (`\label{Sec-qw}`, `main.tex` lines 456–863) of `arXiv:2503.14081v1`:
- Definition 3.1: canonical `QuasiWajsbergStarAlgebra`.
- Remark 3.3 (`\label{n0.1}`, `main.tex` lines 456–458): `QuasiWajsbergStarAlgebra.qwsInf`,
  `qwsInf_symm`, `qwsInf_assoc_eq`.
- Proposition 3.4 (`\label{l0.2}`, `main.tex` lines 461–481): `(1)` `qwsNeg_imp_swap`,
  `qwsImp_neg_swap`; `(2)` `qwsNeg_qwsImp_eq_qwsImp_qwsNeg`; `(3)` `qwsImp_diag_eq`;
  `(4)` `qwsNeg_qwsImp_self`.
- Remark 3.5 (`\label{r1.1}`, `main.tex` lines 483–485): `QuasiWajsbergStarAlgebra.qwsZero`,
  `qwsZero_eq_qwsImp_self`, `qwsNeg_zero_eq_zero`, `qwsZero_imp_qwsPos`, `qwsPos_qwsZero_qwsImp`,
  `qwsZero_qwsImp_qwsPos_eq`, `qwsZero_imp_qwsNegPart`, `qwsNegPart_qwsZero_qwsImp`,
  `qwsZero_qwsImp_qwsNegPart_eq`.
- Proposition 3.6 (`\label{pr.1}`, `main.tex` lines 487–511): `(1)` `qwsZero_imp_one`,
  `qwsZero_qwsImp_neg_one`; `(2)` `qwsOne_imp_zero`, `qwsNeg_one_qwsImp_zero`;
  `(3)` `qwsNeg_one_imp_one`, `qwsOne_imp_neg_one`; `(4)` `qwsPos_zero`, `qwsNegPart_zero`,
  `qwsPos_one`, `qwsNegPart_neg_one`; `(5)` `qwsNegPart_one`, `qwsPos_neg_one`.
- Lemma 3.7 (`\label{le.1}`, `main.tex` lines 513–525): `(1)` `qwsZero_imp_qwsImp`,
  `qwsZero_qwsImp_neg_imp`; `(2)` `qwsImp_qwsZero_eq_neg`, `qwsNeg_imp_qwsZero`.
- Proposition 3.8 (`\label{pr.3}`, `main.tex` lines 527–605): `(1)` `qwsSup_idem_eq`,
  `qwsInf_self`; `(2)` `qwsImp_qwsInf`, `qwsInf_qwsImp`, `qwsSup_qwsImp`; `(3)` `qwsImp_reg_left`,
  `qwsImp_reg_right`, `qwsImp_reg_both`; `(4)` `qwsZero_qwsImp_qwsSup`, `qwsSup_reg_both`,
  `qwsSup_reg_left`, `qwsSup_reg_right`, `qwsZero_qwsImp_qwsInf`, `isRegular_qwsInf`,
  `qwsInf_eq_qwsInf_zero`, `qwsInf_zero_left`, `qwsInf_zero_right`.
- Proposition 3.9 (`\label{pr.2}`, `main.tex` lines 607–699): `(1)` `qwsZero_imp_qwsPos_neg`,
  `qwsZero_imp_qwsNegPart_neg`; `(2)` `qwsZero_imp_qwsNegPart_qwsPos`,
  `qwsZero_imp_qwsPos_qwsNegPart`; `(3)` `qwsZero_imp_qwsPos_idem`,
  `qwsZero_imp_qwsNegPart_idem`; `(4)` `qwsPos_neg_qwsImp`, `qwsImp_qwsPos_neg`,
  `qwsNegPart_neg_qwsImp`, `qwsImp_qwsNegPart_neg`; `(5)` `qwsNegPart_qwsPos_qwsImp`,
  `qwsPos_qwsNegPart_qwsImp`, `qwsImp_qwsNegPart_qwsPos`, `qwsImp_qwsPos_qwsNegPart`;
  `(6)` `qwsPos_idem_qwsImp`, `qwsImp_qwsPos_idem`, `qwsNegPart_idem_qwsImp`,
  `qwsImp_qwsNegPart_idem`.
- Proposition 3.10 (`\label{pr.4}`, `main.tex` lines 701–854): `(1)` `qwsSup_zero_right_eq`,
  `qwsInf_zero_right_eq`; `(2)` `qwsPos_qwsSup_zero`, `qwsNegPart_qwsInf_zero`,
  `qwsNegPart_qwsSup_zero`, `qwsPos_qwsInf_zero`; `(3)` `qwsSup_eq_imp_pos_neg`,
  `qwsInf_eq_imp_pos_neg`; `(4)` `qwsPos_qwsSup_qwsNegPart`, `qwsPos_qwsInf_qwsNegPart`;
  `(5)` `qwsZero_qwsImp_eq_neg_pos_imp_negPart`; `(6)` `qwsPos_qwsSup`, `qwsNegPart_qwsSup`,
  `qwsPos_qwsInf`, `qwsNegPart_qwsInf`; `(7)` `qwsSup_qwsInf_self`, `qwsInf_qwsSup_self`.
- Corollary 3.11 (`main.tex` lines 856–863): `IsQuasiLattice`, `isQuasiLattice_def`,
  `isQuasiLattice_iff`, `qwsSup_qwsSup_self`, `qwsInf_qwsInf_self`,
  `isQuasiLattice_qwsSup_qwsInf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_14081

open QuasiWajsbergStarAlgebra

section EquationalCalculus
variable {W : Type*} [QuasiWajsbergStarAlgebra W]

/-! ### Derived Meet, Negation-Implication Symmetry, and Constant Identities -/

/-- Commutativity of the derived meet operation `x ∧ y = ¬((¬x) ∨ (¬y))`. -/
theorem qwsInf_symm (x y : W) : qwsInf x y = qwsInf y x := by
  rw [qwsInf_def, qwsSup_comm, ← qwsInf_def]

/-- Associativity of the derived meet operation `x ∧ (y ∧ z) = (x ∧ y) ∧ z`. -/
theorem qwsInf_assoc_eq (x y z : W) : qwsInf x (qwsInf y z) = qwsInf (qwsInf x y) z := by
  rw [qwsInf_def, qwsInf_def y z, qwsNeg_qwsNeg, qwsSup_assoc,
    ← qwsNeg_qwsNeg (qwsSup (qwsNeg x) (qwsNeg y)), ← qwsInf_def x y, ← qwsInf_def]

/-- Left negation-implication exchange `(¬x) → y = (¬y) → x`. -/
theorem qwsNeg_imp_swap (x y : W) : qwsImp (qwsNeg x) y = qwsImp (qwsNeg y) x := by
  rw [qwsImp_contrapose (qwsNeg x) y, qwsNeg_qwsNeg]

/-- Right implication-negation exchange `x → (¬y) = y → (¬x)`. -/
theorem qwsImp_neg_swap (x y : W) : qwsImp x (qwsNeg y) = qwsImp y (qwsNeg x) := by
  rw [qwsImp_contrapose x (qwsNeg y), qwsNeg_qwsNeg]

/-- Negation distributes over implication as `¬(x → y) = (¬x) → (¬y)`. -/
theorem qwsNeg_qwsImp_eq_qwsImp_qwsNeg (x y : W) :
    qwsNeg (qwsImp x y) = qwsImp (qwsNeg x) (qwsNeg y) := by
  rw [qwsNeg_qwsImp, qwsImp_contrapose (qwsNeg x) (qwsNeg y), qwsNeg_qwsNeg, qwsNeg_qwsNeg]

/-- Self-implication is independent of the chosen element: `x → x = y → y`. -/
theorem qwsImp_diag_eq (x y : W) : qwsImp x x = qwsImp y y :=
  (qwsImp_self_qwsImp x x y).symm.trans <| (qwsNeg_qwsImp _ _).symm.trans <|
    (congrArg qwsNeg (qwsImp_self_qwsImp y y x)).trans (qwsNeg_qwsImp y y)

/-- Self-implication is fixed by negation: `¬(x → x) = x → x`. -/
theorem qwsNeg_qwsImp_self (x : W) : qwsNeg (qwsImp x x) = qwsImp x x :=
  (qwsNeg_qwsImp_eq_qwsImp_qwsNeg x x).trans (qwsImp_diag_eq (qwsNeg x) x)

/-- Every self-implication equals the neutral constant `0 = 1 → 1`. -/
theorem qwsZero_eq_qwsImp_self (x : W) : (qwsZero : W) = qwsImp x x := by
  rw [qwsZero_def]; exact qwsImp_diag_eq qwsOne x

/-- The neutral constant `0` is invariant under negation: `¬0 = 0`. -/
theorem qwsNeg_zero_eq_zero : qwsNeg (qwsZero : W) = qwsZero := by
  rw [qwsZero_def]; exact qwsNeg_qwsImp_self qwsOne

/-- Regularization commutes with positive part: `0 → x⁺ = (0 → x)⁺`. -/
theorem qwsZero_imp_qwsPos (x : W) : qwsImp qwsZero (qwsPos x) = qwsPos (qwsImp qwsZero x) := by
  rw [qwsZero_def]; exact qwsZero_qwsImp_qwsPos x

/-- Positive part of a regularized element: `(0 → x)⁺ = (x → 1) → 1`. -/
theorem qwsPos_qwsZero_qwsImp (x : W) :
    qwsPos (qwsImp qwsZero x) = qwsImp (qwsImp x qwsOne) qwsOne := by
  rw [qwsZero_def]; exact qwsPos_qwsZero_qwsImp_eq x

/-- Regularized positive-part formula: `0 → x⁺ = (x → 1) → 1`. -/
theorem qwsZero_qwsImp_qwsPos_eq (x : W) :
    qwsImp qwsZero (qwsPos x) = qwsImp (qwsImp x qwsOne) qwsOne :=
  (qwsZero_imp_qwsPos x).trans (qwsPos_qwsZero_qwsImp x)

/-- Regularization commutes with negative part: `0 → x⁻ = (0 → x)⁻`. -/
theorem qwsZero_imp_qwsNegPart (x : W) :
    qwsImp qwsZero (qwsNegPart x) = qwsNegPart (qwsImp qwsZero x) := by
  rw [qwsZero_def]; exact qwsZero_qwsImp_qwsNegPart x

/-- Negative part of a regularized element: `(0 → x)⁻ = (x → ¬1) → ¬1`. -/
theorem qwsNegPart_qwsZero_qwsImp (x : W) :
    qwsNegPart (qwsImp qwsZero x) = qwsImp (qwsImp x (qwsNeg qwsOne)) (qwsNeg qwsOne) := by
  rw [qwsZero_def]; exact qwsNegPart_qwsZero_qwsImp_eq x

/-- Regularized negative-part formula: `0 → x⁻ = (x → ¬1) → ¬1`. -/
theorem qwsZero_qwsImp_qwsNegPart_eq (x : W) :
    qwsImp qwsZero (qwsNegPart x) = qwsImp (qwsImp x (qwsNeg qwsOne)) (qwsNeg qwsOne) :=
  (qwsZero_imp_qwsNegPart x).trans (qwsNegPart_qwsZero_qwsImp x)

/-- Regularity of top: `0 → 1 = 1`. -/
theorem qwsZero_imp_one : qwsImp (qwsZero : W) qwsOne = qwsOne := by
  rw [qwsZero_def]; exact qwsImp_qwsOne_left qwsOne

/-- Regularity of bottom: `0 → ¬1 = ¬1`. -/
@[scoped simp]
theorem qwsZero_qwsImp_neg_one : qwsImp qwsZero (qwsNeg (qwsOne : W)) = qwsNeg qwsOne := by
  conv_lhs => rw [← qwsNeg_zero_eq_zero]
  rw [← qwsNeg_qwsImp_eq_qwsImp_qwsNeg, qwsZero_imp_one]

/-- Implication from top into zero yields bottom: `1 → 0 = ¬1`. -/
theorem qwsOne_imp_zero : qwsImp (qwsOne : W) qwsZero = qwsNeg qwsOne := by
  rw [← qwsNeg_qwsImp qwsZero qwsOne, qwsZero_imp_one]

/-- Implication from bottom into zero yields top: `(¬1) → 0 = 1`. -/
@[scoped simp]
theorem qwsNeg_one_qwsImp_zero : qwsImp (qwsNeg (qwsOne : W)) qwsZero = qwsOne := by
  rw [qwsNeg_imp_swap, qwsNeg_zero_eq_zero, qwsZero_imp_one]

/-- Implication from bottom into top yields top: `(¬1) → 1 = 1`. -/
theorem qwsNeg_one_imp_one : qwsImp (qwsNeg (qwsOne : W)) qwsOne = qwsOne := by
  have h := qwsImp_qwsOne_left (qwsZero : W)
  rwa [← qwsNeg_qwsImp qwsZero qwsOne, qwsZero_imp_one] at h

/-- Implication from top into bottom yields bottom: `1 → ¬1 = ¬1`. -/
theorem qwsOne_imp_neg_one : qwsImp (qwsOne : W) (qwsNeg qwsOne) = qwsNeg qwsOne :=
  (congrArg (fun a ↦ qwsImp a (qwsNeg qwsOne)) (qwsNeg_qwsNeg qwsOne).symm).trans <|
    (qwsNeg_qwsImp_eq_qwsImp_qwsNeg _ _).symm.trans (congrArg qwsNeg qwsNeg_one_imp_one)

/-- Positive part of zero vanishes: `0⁺ = 0`. -/
theorem qwsPos_zero : qwsPos (qwsZero : W) = qwsZero := by
  conv_lhs => rw [qwsZero_eq_qwsImp_self qwsZero]
  rw [qwsPos_qwsZero_qwsImp, qwsZero_imp_one, ← qwsZero_def]

/-- Negative part of zero vanishes: `0⁻ = 0`. -/
theorem qwsNegPart_zero : qwsNegPart (qwsZero : W) = qwsZero := by
  conv_lhs => rw [qwsZero_eq_qwsImp_self qwsZero]
  rw [qwsNegPart_qwsZero_qwsImp, qwsZero_qwsImp_neg_one, ← qwsZero_eq_qwsImp_self]

/-- Positive part of top is top: `1⁺ = 1`. -/
theorem qwsPos_one : qwsPos (qwsOne : W) = qwsOne := by
  conv_lhs => rw [← qwsZero_imp_one]
  rw [qwsPos_qwsZero_qwsImp, ← qwsZero_def, qwsZero_imp_one]

/-- Negative part of bottom is bottom: `(¬1)⁻ = ¬1`. -/
@[scoped simp]
theorem qwsNegPart_neg_one : qwsNegPart (qwsNeg (qwsOne : W)) = qwsNeg qwsOne := by
  conv_lhs => rw [← qwsZero_qwsImp_neg_one]
  rw [qwsNegPart_qwsZero_qwsImp, ← qwsZero_eq_qwsImp_self (qwsNeg qwsOne), qwsZero_qwsImp_neg_one]

/-- Negative part of top vanishes: `1⁻ = 0`. -/
theorem qwsNegPart_one : qwsNegPart (qwsOne : W) = qwsZero := by
  conv_lhs => rw [← qwsZero_imp_one]
  rw [qwsNegPart_qwsZero_qwsImp, qwsOne_imp_neg_one, ← qwsZero_eq_qwsImp_self]

/-- Positive part of bottom vanishes: `(¬1)⁺ = 0`. -/
@[scoped simp]
theorem qwsPos_neg_one : qwsPos (qwsNeg (qwsOne : W)) = qwsZero := by
  conv_lhs => rw [← qwsZero_qwsImp_neg_one]
  rw [qwsPos_qwsZero_qwsImp, qwsNeg_one_imp_one, ← qwsZero_def]

/-- Zero left-absorbs implications: `0 → (x → y) = x → y`. -/
theorem qwsZero_imp_qwsImp (x y : W) : qwsImp qwsZero (qwsImp x y) = qwsImp x y := by
  rw [qwsZero_def]; exact qwsImp_self_qwsImp x y qwsOne

/-- Zero left-absorbs negated implications: `0 → ¬(x → y) = ¬(x → y)`. -/
theorem qwsZero_qwsImp_neg_imp (x y : W) :
    qwsImp qwsZero (qwsNeg (qwsImp x y)) = qwsNeg (qwsImp x y) := by
  rw [qwsNeg_qwsImp_eq_qwsImp_qwsNeg, qwsZero_imp_qwsImp]

/-- Implication into zero negates an implication: `(x → y) → 0 = ¬(x → y)`. -/
theorem qwsImp_qwsZero_eq_neg (x y : W) :
    qwsImp (qwsImp x y) qwsZero = qwsNeg (qwsImp x y) := by
  rw [qwsImp_contrapose (qwsImp x y) qwsZero, qwsNeg_zero_eq_zero, qwsZero_qwsImp_neg_imp]

/-- Implication from a negated implication into zero recovers `x → y`: `¬(x → y) → 0 = x → y`. -/
theorem qwsNeg_imp_qwsZero (x y : W) :
    qwsImp (qwsNeg (qwsImp x y)) qwsZero = qwsImp x y := by
  rw [qwsImp_contrapose _ qwsZero, qwsNeg_zero_eq_zero, qwsNeg_qwsNeg, qwsZero_imp_qwsImp]

/-! ### Join, Meet, Implication Distribution, and Regularization Laws -/

/-- Self-join regularizes an element: `x ∨ x = 0 → x`. -/
theorem qwsSup_idem_eq (x : W) : qwsSup x x = qwsImp qwsZero x := by
  have hL : qwsImp (qwsPos (qwsImp (qwsPos x) (qwsPos x))) (qwsNegPart (qwsNeg x)) =
      qwsImp (qwsPos x) (qwsNegPart qwsZero) := by
    rw [← qwsZero_eq_qwsImp_self (qwsPos x), qwsPos_zero, qwsZero_qwsImp_qwsNegPart_eq,
      ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg, ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg,
      ← qwsZero_qwsImp_qwsPos_eq, qwsNeg_qwsImp, qwsNegPart_zero]
  have hR : qwsImp (qwsNegPart (qwsImp (qwsNegPart x) (qwsNegPart x))) (qwsNegPart x) =
      qwsImp (qwsPos qwsZero) (qwsNegPart x) := by
    rw [← qwsZero_eq_qwsImp_self (qwsNegPart x), qwsNegPart_zero, qwsPos_zero]
  rw [qwsSup_def, hL, hR, ← qwsImp_decomp qwsZero x]

/-- Self-meet regularizes an element: `x ∧ x = 0 → x`. -/
@[scoped simp]
theorem qwsInf_self (x : W) : qwsInf x x = qwsImp qwsZero x := by
  rw [qwsInf_def, qwsSup_idem_eq, qwsNeg_qwsImp_eq_qwsImp_qwsNeg, qwsNeg_zero_eq_zero,
    qwsNeg_qwsNeg]

/-- Implication distributes on the left over meet: `x → (y ∧ z) = (x → y) ∧ (x → z)`. -/
theorem qwsImp_qwsInf (x y z : W) :
    qwsImp x (qwsInf y z) = qwsInf (qwsImp x y) (qwsImp x z) := by
  rw [qwsInf_def]
  conv_lhs => rw [← qwsNeg_qwsNeg x]
  rw [← qwsNeg_qwsImp_eq_qwsImp_qwsNeg, qwsImp_qwsSup, ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg,
    ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg, ← qwsInf_def]

/-- Implication from a meet turns into a join: `(x ∧ y) → z = (x → z) ∨ (y → z)`. -/
theorem qwsInf_qwsImp (x y z : W) :
    qwsImp (qwsInf x y) z = qwsSup (qwsImp x z) (qwsImp y z) := by
  rw [qwsInf_def, qwsImp_contrapose _ z, qwsNeg_qwsNeg, qwsImp_qwsSup, qwsNeg_qwsImp_qwsNeg,
    qwsNeg_qwsImp_qwsNeg]

/-- Implication from a join turns into a meet: `(x ∨ y) → z = (x → z) ∧ (y → z)`. -/
theorem qwsSup_qwsImp (x y z : W) :
    qwsImp (qwsSup x y) z = qwsInf (qwsImp x z) (qwsImp y z) := by
  have hsup : qwsNeg (qwsSup x y) = qwsInf (qwsNeg x) (qwsNeg y) := by
    rw [qwsInf_def, qwsNeg_qwsNeg, qwsNeg_qwsNeg]
  rw [qwsImp_contrapose _ z, hsup, qwsImp_qwsInf, qwsNeg_qwsImp_qwsNeg, qwsNeg_qwsImp_qwsNeg]

/-- Left regularization leaves implication unchanged: `(0 → x) → y = x → y`. -/
theorem qwsImp_reg_left (x y : W) : qwsImp (qwsImp qwsZero x) y = qwsImp x y := by
  rw [← qwsSup_idem_eq x, qwsSup_qwsImp, qwsInf_self, qwsZero_imp_qwsImp]

/-- Right regularization leaves implication unchanged: `x → (0 → y) = x → y`. -/
theorem qwsImp_reg_right (x y : W) : qwsImp x (qwsImp qwsZero y) = qwsImp x y := by
  rw [← qwsSup_idem_eq y, qwsImp_qwsSup, qwsSup_idem_eq, qwsZero_imp_qwsImp]

/-- Regularizing both arguments leaves implication unchanged: `(0 → x) → (0 → y) = x → y`. -/
theorem qwsImp_reg_both (x y : W) :
    qwsImp (qwsImp qwsZero x) (qwsImp qwsZero y) = qwsImp x y := by
  rw [qwsImp_reg_left, qwsImp_reg_right]

/-- Zero left-neutrality on joins: `0 → (x ∨ y) = x ∨ y`. -/
theorem qwsZero_qwsImp_qwsSup (x y : W) : qwsImp qwsZero (qwsSup x y) = qwsSup x y := by
  rw [qwsSup_def, qwsZero_imp_qwsImp]

/-- Join depends only on the regularizations of its arguments: `(0 → x) ∨ (0 → y) = x ∨ y`. -/
theorem qwsSup_reg_both (x y : W) :
    qwsSup (qwsImp qwsZero x) (qwsImp qwsZero y) = qwsSup x y := by
  rw [← qwsImp_qwsSup, qwsZero_qwsImp_qwsSup]

/-- Left regularization leaves join unchanged: `(0 → x) ∨ y = x ∨ y`. -/
theorem qwsSup_reg_left (x y : W) : qwsSup (qwsImp qwsZero x) y = qwsSup x y := by
  rw [← qwsZero_qwsImp_qwsSup, qwsImp_qwsSup, qwsZero_imp_qwsImp, qwsSup_reg_both]

/-- Right regularization leaves join unchanged: `x ∨ (0 → y) = x ∨ y`. -/
theorem qwsSup_reg_right (x y : W) : qwsSup x (qwsImp qwsZero y) = qwsSup x y := by
  rw [← qwsZero_qwsImp_qwsSup, qwsImp_qwsSup, qwsZero_imp_qwsImp, qwsSup_reg_both]

/-- Zero left-neutrality on meets: `0 → (x ∧ y) = x ∧ y`. -/
@[scoped simp]
theorem qwsZero_qwsImp_qwsInf (x y : W) : qwsImp qwsZero (qwsInf x y) = qwsInf x y := by
  rw [qwsInf_def, qwsSup_def, qwsZero_qwsImp_neg_imp]

/-- Every meet `x ∧ y` is a regular element. -/
theorem isRegular_qwsInf (x y : W) : IsRegular (qwsInf x y) :=
  qwsZero_qwsImp_qwsInf x y

/-- Meet depends only on the regularizations of its arguments: `(0 → x) ∧ (0 → y) = x ∧ y`. -/
theorem qwsInf_eq_qwsInf_zero (x y : W) :
    qwsInf (qwsImp qwsZero x) (qwsImp qwsZero y) = qwsInf x y := by
  rw [← qwsImp_qwsInf, qwsZero_qwsImp_qwsInf]

/-- Left regularization leaves meet unchanged: `(0 → x) ∧ y = x ∧ y`. -/
@[scoped simp]
theorem qwsInf_zero_left (x y : W) : qwsInf (qwsImp qwsZero x) y = qwsInf x y := by
  rw [← qwsZero_qwsImp_qwsInf, qwsImp_qwsInf, qwsZero_imp_qwsImp, qwsInf_eq_qwsInf_zero]

/-- Right regularization leaves meet unchanged: `x ∧ (0 → y) = x ∧ y`. -/
@[scoped simp]
theorem qwsInf_zero_right (x y : W) : qwsInf x (qwsImp qwsZero y) = qwsInf x y := by
  rw [← qwsZero_qwsImp_qwsInf, qwsImp_qwsInf, qwsZero_imp_qwsImp, qwsInf_eq_qwsInf_zero]

/-! ### Positive and Negative Part Identities -/

/-- Regularized positive part of negation: `0 → (¬x)⁺ = 0 → ¬(x⁻)`. -/
theorem qwsZero_imp_qwsPos_neg (x : W) :
    qwsImp qwsZero (qwsPos (qwsNeg x)) = qwsImp qwsZero (qwsNeg (qwsNegPart x)) := by
  rw [qwsZero_qwsImp_qwsPos_eq, ← qwsNeg_zero_eq_zero, ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg,
    qwsZero_qwsImp_qwsNegPart_eq, qwsNeg_qwsImp_eq_qwsImp_qwsNeg, qwsNeg_qwsNeg,
    qwsNeg_qwsImp_eq_qwsImp_qwsNeg, qwsNeg_qwsNeg]

/-- Regularized negative part of negation: `0 → (¬x)⁻ = 0 → ¬(x⁺)`. -/
theorem qwsZero_imp_qwsNegPart_neg (x : W) :
    qwsImp qwsZero (qwsNegPart (qwsNeg x)) = qwsImp qwsZero (qwsNeg (qwsPos x)) := by
  rw [qwsZero_qwsImp_qwsNegPart_eq, ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg,
    ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg, ← qwsZero_qwsImp_qwsPos_eq,
    qwsNeg_qwsImp_eq_qwsImp_qwsNeg, qwsNeg_zero_eq_zero]

/-- Regularized negative part of a positive part vanishes: `0 → (x⁺)⁻ = 0`. -/
theorem qwsZero_imp_qwsNegPart_qwsPos (x : W) :
    qwsImp qwsZero (qwsNegPart (qwsPos x)) = qwsZero := by
  have h : qwsImp (qwsImp (qwsImp x qwsOne) qwsOne) (qwsNeg qwsOne) = qwsNeg qwsOne := by
    rw [← qwsNeg_qwsImp qwsOne (qwsImp x qwsOne), ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg,
      qwsImp_qwsOne_left]
  rw [qwsZero_imp_qwsNegPart, qwsZero_qwsImp_qwsPos_eq, ← qwsZero_imp_qwsImp (qwsImp x qwsOne),
    qwsNegPart_qwsZero_qwsImp, h, ← qwsZero_eq_qwsImp_self]

/-- Regularized positive part of a negative part vanishes: `0 → (x⁻)⁺ = 0`. -/
theorem qwsZero_imp_qwsPos_qwsNegPart (x : W) :
    qwsImp qwsZero (qwsPos (qwsNegPart x)) = qwsZero := by
  rw [qwsZero_imp_qwsPos, qwsZero_qwsImp_qwsNegPart_eq,
    ← qwsZero_imp_qwsImp (qwsImp x (qwsNeg qwsOne)), qwsPos_qwsZero_qwsImp,
    qwsImp_neg_swap _ qwsOne, qwsImp_qwsOne_left, ← qwsZero_def]

/-- Regularized idempotence of positive part: `0 → (x⁺)⁺ = 0 → x⁺`. -/
theorem qwsZero_imp_qwsPos_idem (x : W) :
    qwsImp qwsZero (qwsPos (qwsPos x)) = qwsImp qwsZero (qwsPos x) := by
  let u := qwsImp (qwsImp x qwsOne) qwsOne
  have hinner : qwsImp qwsOne (qwsImp u qwsOne) = qwsNeg u :=
    (congrArg (fun a ↦ qwsImp a (qwsImp u qwsOne)) qwsNeg_one_imp_one.symm).trans <|
      (qwsImp_qwsOne_swap (qwsNeg qwsOne) (qwsImp x qwsOne) qwsOne).trans <| by
        rw [qwsNeg_one_imp_one, ← qwsZero_def, qwsImp_qwsZero_eq_neg]
  rw [qwsZero_imp_qwsPos, qwsZero_qwsImp_qwsPos_eq, ← qwsZero_imp_qwsImp (qwsImp x qwsOne),
    qwsPos_qwsZero_qwsImp, ← qwsNeg_qwsImp qwsOne, hinner, qwsNeg_qwsNeg, qwsZero_imp_qwsImp]

/-- Regularized idempotence of negative part: `0 → (x⁻)⁻ = 0 → x⁻`. -/
theorem qwsZero_imp_qwsNegPart_idem (x : W) :
    qwsImp qwsZero (qwsNegPart (qwsNegPart x)) = qwsImp qwsZero (qwsNegPart x) := by
  let v := qwsImp (qwsImp x (qwsNeg qwsOne)) (qwsNeg qwsOne)
  have hv : v = qwsNeg (qwsImp qwsZero (qwsPos (qwsNeg x))) := by
    dsimp only [v]; conv_lhs => rw [← qwsNeg_qwsNeg x]
    rw [← qwsNeg_qwsImp_eq_qwsImp_qwsNeg, ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg,
      ← qwsZero_qwsImp_qwsPos_eq]
  calc
    qwsImp qwsZero (qwsNegPart (qwsNegPart x))
      = qwsNegPart (qwsImp qwsZero v) := by
      rw [qwsZero_imp_qwsNegPart, qwsZero_qwsImp_qwsNegPart_eq, qwsZero_imp_qwsImp]
    _ = qwsImp (qwsImp v (qwsNeg qwsOne)) (qwsNeg qwsOne) := qwsNegPart_qwsZero_qwsImp v
    _ = qwsNeg (qwsImp (qwsImp (qwsImp qwsZero (qwsPos (qwsNeg x))) qwsOne) qwsOne) := by
      rw [hv, ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg, ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg]
    _ = qwsNeg (qwsImp qwsZero (qwsPos (qwsPos (qwsNeg x)))) := by
      rw [← qwsPos_qwsZero_qwsImp, qwsZero_imp_qwsImp, ← qwsZero_imp_qwsPos]
    _ = qwsImp qwsZero (qwsNegPart x) := by
      rw [qwsZero_imp_qwsPos_idem, qwsZero_imp_qwsPos_neg, qwsNeg_qwsImp_eq_qwsImp_qwsNeg,
        qwsNeg_zero_eq_zero, qwsNeg_qwsNeg]

/-- Left-implication substitution `(¬x)⁺ → y = (¬(x⁻)) → y`. -/
theorem qwsPos_neg_qwsImp (x y : W) :
    qwsImp (qwsPos (qwsNeg x)) y = qwsImp (qwsNeg (qwsNegPart x)) y := by
  rw [← qwsImp_reg_left (qwsPos (qwsNeg x)), qwsZero_imp_qwsPos_neg, qwsImp_reg_left]

/-- Right-implication substitution `x → (¬y)⁺ = x → ¬(y⁻)`. -/
theorem qwsImp_qwsPos_neg (x y : W) :
    qwsImp x (qwsPos (qwsNeg y)) = qwsImp x (qwsNeg (qwsNegPart y)) := by
  rw [← qwsImp_reg_right x (qwsPos (qwsNeg y)), qwsZero_imp_qwsPos_neg, qwsImp_reg_right]

/-- Left-implication substitution `(¬x)⁻ → y = (¬(x⁺)) → y`. -/
theorem qwsNegPart_neg_qwsImp (x y : W) :
    qwsImp (qwsNegPart (qwsNeg x)) y = qwsImp (qwsNeg (qwsPos x)) y := by
  rw [← qwsImp_reg_left (qwsNegPart (qwsNeg x)), qwsZero_imp_qwsNegPart_neg, qwsImp_reg_left]

/-- Right-implication substitution `x → (¬y)⁻ = x → ¬(y⁺)`. -/
theorem qwsImp_qwsNegPart_neg (x y : W) :
    qwsImp x (qwsNegPart (qwsNeg y)) = qwsImp x (qwsNeg (qwsPos y)) := by
  rw [← qwsImp_reg_right x (qwsNegPart (qwsNeg y)), qwsZero_imp_qwsNegPart_neg, qwsImp_reg_right]

/-- Left-implication absorption `(x⁺)⁻ → y = 0 → y`. -/
theorem qwsNegPart_qwsPos_qwsImp (x y : W) :
    qwsImp (qwsNegPart (qwsPos x)) y = qwsImp qwsZero y := by
  rw [← qwsImp_reg_left (qwsNegPart (qwsPos x)), qwsZero_imp_qwsNegPart_qwsPos]

/-- Left-implication absorption `(x⁻)⁺ → y = 0 → y`. -/
theorem qwsPos_qwsNegPart_qwsImp (x y : W) :
    qwsImp (qwsPos (qwsNegPart x)) y = qwsImp qwsZero y := by
  rw [← qwsImp_reg_left (qwsPos (qwsNegPart x)), qwsZero_imp_qwsPos_qwsNegPart]

/-- Right-implication absorption `x → (y⁺)⁻ = x → 0`. -/
theorem qwsImp_qwsNegPart_qwsPos (x y : W) :
    qwsImp x (qwsNegPart (qwsPos y)) = qwsImp x qwsZero := by
  rw [← qwsImp_reg_right x (qwsNegPart (qwsPos y)), qwsZero_imp_qwsNegPart_qwsPos]

/-- Right-implication absorption `x → (y⁻)⁺ = x → 0`. -/
theorem qwsImp_qwsPos_qwsNegPart (x y : W) :
    qwsImp x (qwsPos (qwsNegPart y)) = qwsImp x qwsZero := by
  rw [← qwsImp_reg_right x (qwsPos (qwsNegPart y)), qwsZero_imp_qwsPos_qwsNegPart]

/-- Left-implication idempotence `(x⁺)⁺ → y = x⁺ → y`. -/
theorem qwsPos_idem_qwsImp (x y : W) :
    qwsImp (qwsPos (qwsPos x)) y = qwsImp (qwsPos x) y := by
  rw [← qwsImp_reg_left (qwsPos (qwsPos x)), qwsZero_imp_qwsPos_idem, qwsImp_reg_left]

/-- Right-implication idempotence `x → (y⁺)⁺ = x → y⁺`. -/
theorem qwsImp_qwsPos_idem (x y : W) :
    qwsImp x (qwsPos (qwsPos y)) = qwsImp x (qwsPos y) := by
  rw [← qwsImp_reg_right x (qwsPos (qwsPos y)), qwsZero_imp_qwsPos_idem, qwsImp_reg_right]

/-- Left-implication idempotence `(x⁻)⁻ → y = x⁻ → y`. -/
theorem qwsNegPart_idem_qwsImp (x y : W) :
    qwsImp (qwsNegPart (qwsNegPart x)) y = qwsImp (qwsNegPart x) y := by
  rw [← qwsImp_reg_left (qwsNegPart (qwsNegPart x)), qwsZero_imp_qwsNegPart_idem, qwsImp_reg_left]

/-- Right-implication idempotence `x → (y⁻)⁻ = x → y⁻`. -/
theorem qwsImp_qwsNegPart_idem (x y : W) :
    qwsImp x (qwsNegPart (qwsNegPart y)) = qwsImp x (qwsNegPart y) := by
  rw [← qwsImp_reg_right x (qwsNegPart (qwsNegPart y)), qwsZero_imp_qwsNegPart_idem,
    qwsImp_reg_right]

/-! ### Join/Meet Decomposition, Positive/Negative Distribution, and Absorption -/

/-- Join with zero yields the regularized positive part: `x ∨ 0 = 0 → x⁺`. -/
theorem qwsSup_zero_right_eq (x : W) : qwsSup x qwsZero = qwsImp qwsZero (qwsPos x) := by
  have hL : qwsImp (qwsPos (qwsImp (qwsPos x) (qwsPos qwsZero))) (qwsNegPart (qwsNeg x)) =
      qwsImp qwsZero (qwsNeg (qwsPos x)) := by
    rw [qwsPos_zero, ← qwsNeg_qwsImp qwsZero (qwsPos x), qwsPos_neg_qwsImp,
      ← qwsZero_imp_qwsNegPart, qwsZero_imp_qwsNegPart_qwsPos, qwsNeg_zero_eq_zero,
      qwsImp_qwsNegPart_neg]
  have hR : qwsImp (qwsNegPart (qwsImp (qwsNegPart qwsZero) (qwsNegPart x))) (qwsNegPart x) =
      qwsZero := by
    rw [qwsNegPart_zero, ← qwsZero_imp_qwsNegPart, qwsImp_reg_left, qwsNegPart_idem_qwsImp,
      ← qwsZero_eq_qwsImp_self]
  rw [qwsSup_def, hL, hR, qwsImp_qwsZero_eq_neg, qwsNeg_qwsImp_eq_qwsImp_qwsNeg,
    qwsNeg_zero_eq_zero, qwsNeg_qwsNeg]

/-- Meet with zero yields the regularized negative part: `x ∧ 0 = 0 → x⁻`. -/
theorem qwsInf_zero_right_eq (x : W) : qwsInf x qwsZero = qwsImp qwsZero (qwsNegPart x) := by
  rw [qwsInf_def, qwsNeg_zero_eq_zero, qwsSup_zero_right_eq, qwsZero_imp_qwsPos_neg,
    qwsNeg_qwsImp_eq_qwsImp_qwsNeg, qwsNeg_zero_eq_zero, qwsNeg_qwsNeg]

/-- Join of a positive part with zero: `x⁺ ∨ 0 = 0 → x⁺`. -/
theorem qwsPos_qwsSup_zero (x : W) : qwsSup (qwsPos x) qwsZero = qwsImp qwsZero (qwsPos x) := by
  rw [qwsSup_zero_right_eq, qwsZero_imp_qwsPos_idem]

/-- Meet of a negative part with zero: `x⁻ ∧ 0 = 0 → x⁻`. -/
theorem qwsNegPart_qwsInf_zero (x : W) :
    qwsInf (qwsNegPart x) qwsZero = qwsImp qwsZero (qwsNegPart x) := by
  rw [qwsInf_zero_right_eq, qwsZero_imp_qwsNegPart_idem]

/-- Join of a negative part with zero vanishes: `x⁻ ∨ 0 = 0`. -/
@[scoped simp]
theorem qwsNegPart_qwsSup_zero (x : W) : qwsSup (qwsNegPart x) qwsZero = qwsZero := by
  rw [qwsSup_zero_right_eq, qwsZero_imp_qwsPos_qwsNegPart]

/-- Meet of a positive part with zero vanishes: `x⁺ ∧ 0 = 0`. -/
@[scoped simp]
theorem qwsPos_qwsInf_zero (x : W) : qwsInf (qwsPos x) qwsZero = qwsZero := by
  rw [qwsInf_zero_right_eq, qwsZero_imp_qwsNegPart_qwsPos]

/-- Decomposition of join into positive and negative parts: `x ∨ y = ¬(x⁺ ∨ y⁺) → (x⁻ ∨ y⁻)`. -/
theorem qwsSup_eq_imp_pos_neg (x y : W) :
    qwsSup x y = qwsImp (qwsNeg (qwsSup (qwsPos x) (qwsPos y)))
      (qwsSup (qwsNegPart x) (qwsNegPart y)) := by
  have h1 : qwsSup (qwsPos x) (qwsPos y) =
      qwsNeg (qwsImp (qwsPos (qwsImp (qwsPos x) (qwsPos y))) (qwsNegPart (qwsNeg x))) := by
    rw [qwsSup_def, qwsPos_idem_qwsImp, qwsImp_qwsPos_idem, qwsImp_qwsNegPart_neg,
      qwsImp_neg_swap _ (qwsPos (qwsPos x)), qwsPos_idem_qwsImp, ← qwsImp_neg_swap,
      ← qwsImp_qwsNegPart_neg, qwsNegPart_qwsPos_qwsImp, qwsZero_imp_qwsNegPart_qwsPos,
      qwsNegPart_zero, qwsZero_imp_qwsNegPart_qwsPos, qwsImp_qwsZero_eq_neg]
  have h2 : qwsSup (qwsNegPart x) (qwsNegPart y) =
      qwsImp (qwsNegPart (qwsImp (qwsNegPart y) (qwsNegPart x))) (qwsNegPart x) := by
    rw [qwsSup_def, qwsPos_qwsNegPart_qwsImp, qwsImp_qwsPos_qwsNegPart,
      ← qwsZero_eq_qwsImp_self qwsZero, qwsPos_zero, qwsImp_qwsNegPart_neg,
      ← qwsNeg_zero_eq_zero, ← qwsNeg_qwsImp_eq_qwsImp_qwsNeg, qwsZero_imp_qwsPos_qwsNegPart,
      qwsNeg_zero_eq_zero, qwsNegPart_idem_qwsImp, qwsImp_qwsNegPart_idem, qwsImp_qwsNegPart_idem,
      qwsZero_imp_qwsImp]
  rw [h1, h2, qwsNeg_qwsNeg, qwsSup_def]

/-- Decomposition of meet into positive and negative parts: `x ∧ y = ¬(x⁺ ∧ y⁺) → (x⁻ ∧ y⁻)`. -/
theorem qwsInf_eq_imp_pos_neg (x y : W) :
    qwsInf x y = qwsImp (qwsNeg (qwsInf (qwsPos x) (qwsPos y)))
      (qwsInf (qwsNegPart x) (qwsNegPart y)) := by
  have hp : qwsSup (qwsPos (qwsNeg x)) (qwsPos (qwsNeg y)) =
      qwsNeg (qwsInf (qwsNegPart x) (qwsNegPart y)) := by
    rw [← qwsSup_reg_both, qwsZero_imp_qwsPos_neg, qwsZero_imp_qwsPos_neg, qwsSup_reg_both,
      qwsInf_def, qwsNeg_qwsNeg]
  have hn : qwsSup (qwsNegPart (qwsNeg x)) (qwsNegPart (qwsNeg y)) =
      qwsNeg (qwsInf (qwsPos x) (qwsPos y)) := by
    rw [← qwsSup_reg_both, qwsZero_imp_qwsNegPart_neg, qwsZero_imp_qwsNegPart_neg,
      qwsSup_reg_both, qwsInf_def, qwsNeg_qwsNeg]
  rw [qwsInf_def, qwsSup_eq_imp_pos_neg, hp, hn, qwsNeg_qwsImp, qwsNeg_qwsNeg, qwsNeg_imp_swap]

/-- Join of positive and negative parts: `x⁺ ∨ x⁻ = 0 → x⁺`. -/
theorem qwsPos_qwsSup_qwsNegPart (x : W) :
    qwsSup (qwsPos x) (qwsNegPart x) = qwsImp qwsZero (qwsPos x) := by
  have h1 : qwsSup (qwsPos (qwsPos x)) (qwsPos (qwsNegPart x)) = qwsImp qwsZero (qwsPos x) := by
    rw [← qwsSup_reg_both, qwsZero_imp_qwsPos_idem, qwsZero_imp_qwsPos_qwsNegPart,
      qwsSup_reg_left, qwsPos_qwsSup_zero]
  have h2 : qwsSup (qwsNegPart (qwsPos x)) (qwsNegPart (qwsNegPart x)) = qwsZero := by
    rw [← qwsSup_reg_both, qwsZero_imp_qwsNegPart_qwsPos, qwsZero_imp_qwsNegPart_idem,
      qwsSup_reg_right, qwsSup_comm, qwsNegPart_qwsSup_zero]
  rw [qwsSup_eq_imp_pos_neg, h1, h2, qwsNeg_imp_qwsZero]

/-- Meet of positive and negative parts: `x⁺ ∧ x⁻ = 0 → x⁻`. -/
theorem qwsPos_qwsInf_qwsNegPart (x : W) :
    qwsInf (qwsPos x) (qwsNegPart x) = qwsImp qwsZero (qwsNegPart x) := by
  have h1 : qwsInf (qwsPos (qwsPos x)) (qwsPos (qwsNegPart x)) = qwsZero := by
    rw [← qwsInf_eq_qwsInf_zero, qwsZero_imp_qwsPos_idem, qwsZero_imp_qwsPos_qwsNegPart,
      qwsInf_zero_left, qwsPos_qwsInf_zero]
  have h2 : qwsInf (qwsNegPart (qwsPos x)) (qwsNegPart (qwsNegPart x)) =
      qwsImp qwsZero (qwsNegPart x) := by
    rw [← qwsInf_eq_qwsInf_zero, qwsZero_imp_qwsNegPart_qwsPos, qwsZero_imp_qwsNegPart_idem,
      qwsInf_zero_right, qwsInf_symm, qwsNegPart_qwsInf_zero]
  rw [qwsInf_eq_imp_pos_neg, h1, h2, qwsNeg_zero_eq_zero, qwsZero_imp_qwsImp]

/-- Orthogonal-part decomposition of regularization: `0 → x = (¬(x⁺)) → x⁻`. -/
theorem qwsZero_qwsImp_eq_neg_pos_imp_negPart (x : W) :
    qwsImp qwsZero x = qwsImp (qwsNeg (qwsPos x)) (qwsNegPart x) := by
  rw [qwsImp_decomp qwsZero x, qwsPos_zero, qwsNegPart_zero, ← qwsNeg_qwsImp qwsZero (qwsPos x),
    qwsNeg_qwsImp_eq_qwsImp_qwsNeg, qwsNeg_zero_eq_zero, qwsImp_reg_both]

/-- Positive part distributes over join: `(x ∨ y)⁺ = x⁺ ∨ y⁺`. -/
theorem qwsPos_qwsSup (x y : W) : qwsPos (qwsSup x y) = qwsSup (qwsPos x) (qwsPos y) := by
  conv_lhs => rw [← qwsZero_qwsImp_qwsSup x y]
  rw [qwsPos_qwsZero_qwsImp, qwsSup_qwsImp, qwsInf_qwsImp, ← qwsZero_qwsImp_qwsPos_eq,
    ← qwsZero_qwsImp_qwsPos_eq, qwsSup_reg_both]

/-- Negative part distributes over join: `(x ∨ y)⁻ = x⁻ ∨ y⁻`. -/
theorem qwsNegPart_qwsSup (x y : W) :
    qwsNegPart (qwsSup x y) = qwsSup (qwsNegPart x) (qwsNegPart y) := by
  conv_lhs => rw [← qwsZero_qwsImp_qwsSup x y]
  rw [qwsNegPart_qwsZero_qwsImp, qwsSup_qwsImp, qwsInf_qwsImp, ← qwsZero_qwsImp_qwsNegPart_eq,
    ← qwsZero_qwsImp_qwsNegPart_eq, qwsSup_reg_both]

/-- Positive part distributes over meet: `(x ∧ y)⁺ = x⁺ ∧ y⁺`. -/
theorem qwsPos_qwsInf (x y : W) : qwsPos (qwsInf x y) = qwsInf (qwsPos x) (qwsPos y) := by
  conv_lhs => rw [← qwsZero_qwsImp_qwsInf x y]
  rw [qwsPos_qwsZero_qwsImp, qwsInf_qwsImp, qwsSup_qwsImp, ← qwsZero_qwsImp_qwsPos_eq,
    ← qwsZero_qwsImp_qwsPos_eq, qwsInf_eq_qwsInf_zero]

/-- Negative part distributes over meet: `(x ∧ y)⁻ = x⁻ ∧ y⁻`. -/
theorem qwsNegPart_qwsInf (x y : W) :
    qwsNegPart (qwsInf x y) = qwsInf (qwsNegPart x) (qwsNegPart y) := by
  conv_lhs => rw [← qwsZero_qwsImp_qwsInf x y]
  rw [qwsNegPart_qwsZero_qwsImp, qwsInf_qwsImp, qwsSup_qwsImp, ← qwsZero_qwsImp_qwsNegPart_eq,
    ← qwsZero_qwsImp_qwsNegPart_eq, qwsInf_eq_qwsInf_zero]

/-- Quasi-lattice join-meet absorption: `x ∨ (x ∧ y) = x ∨ x`. -/
theorem qwsSup_qwsInf_self (x y : W) : qwsSup x (qwsInf x y) = qwsSup x x := by
  have hL : qwsImp (qwsPos (qwsImp (qwsPos x) (qwsPos (qwsInf x y)))) (qwsNegPart (qwsNeg x)) =
      qwsImp qwsZero (qwsNeg (qwsPos x)) := by
    rw [qwsPos_qwsInf, qwsImp_qwsInf, ← qwsZero_eq_qwsImp_self (qwsPos x), qwsInf_symm,
      qwsInf_zero_right_eq, ← qwsZero_imp_qwsPos, qwsZero_imp_qwsPos_qwsNegPart,
      qwsImp_qwsNegPart_neg]
  have hR : qwsImp (qwsNegPart (qwsImp (qwsNegPart (qwsInf x y)) (qwsNegPart x))) (qwsNegPart x) =
      qwsImp qwsZero (qwsNegPart x) := by
    rw [qwsNegPart_qwsInf, qwsInf_qwsImp, ← qwsZero_eq_qwsImp_self (qwsNegPart x), qwsSup_comm,
      qwsSup_zero_right_eq, ← qwsZero_imp_qwsNegPart, qwsZero_imp_qwsNegPart_qwsPos]
  rw [qwsSup_def x (qwsInf x y), hL, hR, qwsImp_reg_both, ← qwsZero_qwsImp_eq_neg_pos_imp_negPart,
    ← qwsSup_idem_eq]

/-- Quasi-lattice meet-join absorption: `x ∧ (x ∨ y) = x ∧ x`. -/
theorem qwsInf_qwsSup_self (x y : W) : qwsInf x (qwsSup x y) = qwsInf x x := by
  have hneg : qwsNeg (qwsSup x y) = qwsInf (qwsNeg x) (qwsNeg y) := by
    rw [qwsInf_def, qwsNeg_qwsNeg, qwsNeg_qwsNeg]
  rw [qwsInf_def, hneg, qwsSup_qwsInf_self, ← qwsInf_def]

end EquationalCalculus

/-! ### Quasi-Lattice Structure -/

/-- A pair of binary operations `(sup, inf)` on `α` forms a *quasi-lattice* (in the sense of
Płonka and Castagna–Chen) if `sup` and `inf` are commutative and associative and satisfy the
quasi-absorption laws `sup x (inf x y) = sup x x`, `inf x (sup x y) = inf x x`,
`sup x (sup y y) = sup x y`, and `inf x (inf y y) = inf x y`. -/
def IsQuasiLattice {α : Type*} (sup inf : α → α → α) : Prop :=
  (∀ x y, sup x y = sup y x) ∧
  (∀ x y z, sup x (sup y z) = sup (sup x y) z) ∧
  (∀ x y, inf x y = inf y x) ∧
  (∀ x y z, inf x (inf y z) = inf (inf x y) z) ∧
  (∀ x y, sup x (inf x y) = sup x x) ∧
  (∀ x y, inf x (sup x y) = inf x x) ∧
  (∀ x y, sup x (sup y y) = sup x y) ∧
  (∀ x y, inf x (inf y y) = inf x y)

/-- Unfolding characterization of `IsQuasiLattice`. -/
theorem isQuasiLattice_def {α : Type*} (sup inf : α → α → α) :
    IsQuasiLattice sup inf ↔
      (∀ x y, sup x y = sup y x) ∧
      (∀ x y z, sup x (sup y z) = sup (sup x y) z) ∧
      (∀ x y, inf x y = inf y x) ∧
      (∀ x y z, inf x (inf y z) = inf (inf x y) z) ∧
      (∀ x y, sup x (inf x y) = sup x x) ∧
      (∀ x y, inf x (sup x y) = inf x x) ∧
      (∀ x y, sup x (sup y y) = sup x y) ∧
      (∀ x y, inf x (inf y y) = inf x y) := Iff.rfl

/-- Simp unfolding characterization of `IsQuasiLattice`. -/
@[simp, grind =]
theorem isQuasiLattice_iff {α : Type*} (sup inf : α → α → α) :
    IsQuasiLattice sup inf ↔
      (∀ x y, sup x y = sup y x) ∧
      (∀ x y z, sup x (sup y z) = sup (sup x y) z) ∧
      (∀ x y, inf x y = inf y x) ∧
      (∀ x y z, inf x (inf y z) = inf (inf x y) z) ∧
      (∀ x y, sup x (inf x y) = sup x x) ∧
      (∀ x y, inf x (sup x y) = inf x x) ∧
      (∀ x y, sup x (sup y y) = sup x y) ∧
      (∀ x y, inf x (inf y y) = inf x y) := Iff.rfl

section QuasiWajsbergQuasiLattice
variable {W : Type*} [QuasiWajsbergStarAlgebra W]

/-- Right self-join absorption: `x ∨ (y ∨ y) = x ∨ y`. -/
theorem qwsSup_qwsSup_self (x y : W) : qwsSup x (qwsSup y y) = qwsSup x y := by
  rw [qwsSup_idem_eq, qwsSup_reg_right]

/-- Right self-meet absorption: `x ∧ (y ∧ y) = x ∧ y`. -/
theorem qwsInf_qwsInf_self (x y : W) : qwsInf x (qwsInf y y) = qwsInf x y := by
  rw [qwsInf_self, qwsInf_zero_right]

end QuasiWajsbergQuasiLattice

/-- For every quasi-Wajsberg* algebra `W`, `(W, ∨, ∧)` is a quasi-lattice. -/
theorem isQuasiLattice_qwsSup_qwsInf (W : Type*) [QuasiWajsbergStarAlgebra W] :
    IsQuasiLattice (qwsSup : W → W → W) qwsInf :=
  ⟨qwsSup_comm, qwsSup_assoc, qwsInf_symm, qwsInf_assoc_eq, qwsSup_qwsInf_self,
    qwsInf_qwsSup_self, qwsSup_qwsSup_self, qwsInf_qwsInf_self⟩

end Papers.arxiv_2503_14081
