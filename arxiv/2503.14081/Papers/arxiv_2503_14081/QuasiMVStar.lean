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

public import PaperLib.Algebra.MVStarAlgebra.QuasiMVStar

/-!
# Equational and Natural Quasi-Order Calculus of Quasi-MV* Algebras

This module formalizes the equational calculus and natural quasi-order calculus of quasi-MV\*
algebras in Section 2 of Lei Cai, Yingying Jiang, and Wenjuan Chen, *"The logic of quasi-MV\*
algebras"* (`arXiv:2503.14081v1`), under standard Lean axioms, stated on the canonical shared
carrier `QuasiMVStarAlgebra` (`PaperLib.Algebra.MVStarAlgebra.QuasiMVStar`).

## Main declarations

- **Equational calculus of quasi-MV\* algebras**:
  - Constants and negation under regularization: `qmvZero_add_zero`, `qmvOne_add_zero`,
    `qmvNeg_one_add_zero`, `qmvOne_add_one`, `qmvNeg_one_add_neg_one`, `qmvNeg_add_zero`.
  - Positive/negative parts on constants, negations, and compositions: `qmvPos_zero`,
    `qmvNegPart_zero`, `qmvPos_one`, `qmvNegPart_one`, `qmvPos_neg_one`, `qmvNegPart_neg_one`,
    `qmvPos_neg_add_zero`, `qmvNegPart_neg_add_zero`, `qmvPos_qmvNegPart_add_zero`,
    `qmvNegPart_qmvPos_add_zero`, `qmvPos_qmvPos_add_zero`, `qmvNegPart_qmvNegPart_add_zero`.
  - Joins/meets with zero, idempotence, and regularization absorption: `qmvSup_zero_right_eq`,
    `qmvInf_zero_right_eq`, `qmvPos_qmvSup_zero`, `qmvNegPart_qmvInf_zero`,
    `qmvPos_qmvInf_zero`, `qmvNegPart_qmvSup_zero`, `qmvSup_idem_add_zero`, `qmvInf_self`,
    `qmvAdd_reg_left`, `qmvAdd_reg_right`, `qmvAdd_reg_both`, `qmvSup_add_zero`,
    `qmvSup_reg_left`, `qmvSup_reg_right`, `qmvInf_add_zero`, `isRegular_qmvInf`,
    `qmvInf_zero_left`, `qmvInf_zero_right`.
  - Positive/negative decompositions of join, meet, and regularization: `qmvSup_eq_pos_neg`,
    `qmvInf_eq_pos_neg`, `qmvPos_qmvSup_qmvNegPart`, `qmvPos_qmvInf_qmvNegPart`,
    `qmvAdd_zero_eq_pos_add_negPart`, `qmvAdd_zero_eq_add_zero_pos_negPart`,
    `qmvAdd_zero_eq_sup_add_inf_pos_negPart`.
- **Natural quasi-order calculus of quasi-MV\* algebras**:
  - Regular-subalgebra bridge, antisymmetry modulo regularization, bounds, and regularization
    equivalence: `qmvLe_iff_msLe_regProjHom`, `qmvAdd_zero_eq_of_qmvLe_antisymm`,
    `qmvNeg_one_qmvLe`, `qmvLe_qmvOne`, `qmvLe_add_zero_self`, `add_zero_qmvLe_self`.
  - Monotonicity, antitonicity, meet characterization, and sign criteria: `qmvAdd_mono`,
    `qmvPos_mono`, `qmvNegPart_mono`, `qmvSup_mono`, `qmvInf_mono`, `qmvLe_iff_qmvInf_eq`,
    `qmvNeg_anti`, `qmvNeg_qmvLe_qmvNeg_iff`, `qmvZero_qmvLe_of_add_zero_eq_one_add`,
    `qmvZero_qmvLe_of_exists_one_add`, `qmvLe_qmvZero_of_add_zero_eq_neg_one_add`,
    `qmvLe_qmvZero_of_exists_neg_one_add`, `qmvLe_qmvZero_iff`, `qmvZero_qmvLe_iff`,
    `qmvNegPart_qmvLe`, `qmvLe_qmvPos`.

## Source correspondence

Corresponds to Lemma 2.6 (`\label{l0.1}`, `main.tex` lines 293–327) and Lemma 2.7 (`\label{l0.3}`,
`main.tex` lines 335–363) of `main.tex` (`arXiv:2503.14081v1`):
- Lemma 2.6 `\label{l0.1}`:
  - `(1)` `qmvZero_add_zero`, `qmvOne_add_zero`, `qmvNeg_one_add_zero`, `qmvOne_add_one`,
    `qmvNeg_one_add_neg_one`; `(2)` `qmvNeg_add_zero`; `(3)` `qmvPos_zero`, `qmvNegPart_zero`,
    `qmvPos_one`, `qmvNegPart_one`, `qmvPos_neg_one`, `qmvNegPart_neg_one`;
    `(4)` `qmvPos_neg_add_zero`, `qmvNegPart_neg_add_zero`; `(5)` `qmvPos_qmvNegPart_add_zero`,
    `qmvNegPart_qmvPos_add_zero`; `(6)` `qmvPos_qmvPos_add_zero`,
    `qmvNegPart_qmvNegPart_add_zero`;
    `(7)` `qmvSup_zero_right_eq`, `qmvInf_zero_right_eq`; `(8)` `qmvPos_qmvSup_zero`,
    `qmvNegPart_qmvInf_zero`; `(9)` `qmvPos_qmvInf_zero`, `qmvNegPart_qmvSup_zero`;
    `(10)` `qmvSup_idem_add_zero`, `qmvInf_self`; `(11)` `qmvAdd_reg_left`, `qmvAdd_reg_right`,
    `qmvAdd_reg_both`; `(12)` `qmvSup_add_zero`, `qmvSup_reg_left`, `qmvSup_reg_right`,
    `qmvInf_add_zero`, `isRegular_qmvInf`, `qmvInf_zero_left`, `qmvInf_zero_right`;
    `(13)` `qmvSup_eq_pos_neg`, `qmvInf_eq_pos_neg`; `(14)` `qmvPos_qmvSup_qmvNegPart`,
    `qmvPos_qmvInf_qmvNegPart`; `(15)` `qmvAdd_zero_eq_add_zero_pos_negPart`,
    `qmvAdd_zero_eq_sup_add_inf_pos_negPart`, `qmvAdd_zero_eq_pos_add_negPart`.
- Lemma 2.7 `\label{l0.3}`:
  - `(1)` `qmvAdd_zero_eq_of_qmvLe_antisymm`; `(2)` `qmvNeg_one_qmvLe`, `qmvLe_qmvOne`;
    `(3)` `qmvLe_add_zero_self`, `add_zero_qmvLe_self`; `(4)` `qmvAdd_mono`;
    `(5)` `qmvPos_mono`, `qmvNegPart_mono`; `(6)` `qmvSup_mono`; `(7)` `qmvInf_mono`;
    `(8)` `qmvLe_iff_qmvInf_eq`; `(9)` `qmvNeg_anti`, `qmvNeg_qmvLe_qmvNeg_iff`;
    `(10)` `qmvZero_qmvLe_of_add_zero_eq_one_add`, `qmvZero_qmvLe_of_exists_one_add`;
    `(11)` `qmvLe_qmvZero_of_add_zero_eq_neg_one_add`, `qmvLe_qmvZero_of_exists_neg_one_add`;
    `(12)` `qmvLe_qmvZero_iff`, `qmvZero_qmvLe_iff`; `(13)` `qmvNegPart_qmvLe`, `qmvLe_qmvPos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_14081

open MVStarAlgebra QuasiMVStarAlgebra

/-! ### Equational Calculus of Quasi-MV* Algebras -/

section EquationalCalculus

variable {A : Type*} [QuasiMVStarAlgebra A]

private lemma msSup_zero_mvStar {B : Type*} [MVStarAlgebra B] (r : B) :
    msSup r msZero = posPart r := by
  rw [msSup_def, MVStarAlgebra.posPart_zero, MVStarAlgebra.negPart_zero, msAdd_zero, msAdd_zero,
    ← msNeg_negPart (posPart r), negPart_posPart, msNeg_msZero, msAdd_zero,
    ← msNeg_negPart (negPart r), negPart_idem, msAdd_neg_self, msAdd_zero]

private lemma msSup_pos_neg_mvStar {B : Type*} [MVStarAlgebra B] (r s : B) :
    msSup r s = msAdd (msSup (posPart r) (posPart s)) (msSup (negPart r) (negPart s)) := by
  have hp : msSup (posPart r) (posPart s) =
      msAdd (posPart r) (posPart (msAdd (msNeg (posPart r)) (posPart s))) := by
    rw [msSup_def, posPart_idem, posPart_idem, negPart_posPart, negPart_posPart, msNeg_msZero,
      msAdd_zero, MVStarAlgebra.posPart_zero, msAdd_zero, msAdd_zero]
  have hn : msSup (negPart r) (negPart s) =
      msAdd (negPart r) (posPart (msAdd (msNeg (negPart r)) (negPart s))) := by
    rw [msSup_def, posPart_negPart, posPart_negPart, negPart_idem, negPart_idem, msNeg_msZero,
      msAdd_zero, MVStarAlgebra.posPart_zero, msAdd_zero, msZero_msAdd]
  rw [hp, hn, ← msSup_def]

/-- Right addition of `0` fixes `0`: `0 ⊕ 0 = 0`. -/
theorem qmvZero_add_zero : qmvAdd (qmvZero : A) qmvZero = qmvZero :=
  (congrArg (qmvAdd qmvZero) qmvZero_eq_neg).trans (qmvAdd_neg_self qmvZero)

/-- Right addition of `0` fixes `1`: `1 ⊕ 0 = 1`. -/
theorem qmvOne_add_zero : qmvAdd (qmvOne : A) qmvZero = qmvOne := by
  have h : qmvAdd (qmvAdd (qmvZero : A) qmvOne) qmvOne = qmvOne := qmvAdd_one_one qmvZero
  calc qmvAdd (qmvOne : A) qmvZero
      = qmvAdd (qmvAdd (qmvAdd qmvZero qmvOne) qmvOne) qmvZero := by rw [h]
    _ = qmvAdd (qmvAdd qmvZero qmvOne) qmvOne := qmvAdd_add_zero _ _
    _ = qmvOne := h

/-- Right addition of `0` fixes `-1`: `(-1) ⊕ 0 = -1`. -/
@[scoped simp] theorem qmvNeg_one_add_zero :
    qmvAdd (qmvNeg (qmvOne : A)) qmvZero = qmvNeg qmvOne := by
  calc qmvAdd (qmvNeg (qmvOne : A)) qmvZero
      = qmvAdd (qmvNeg qmvOne) (qmvNeg qmvZero) := congrArg (qmvAdd _) qmvZero_eq_neg
    _ = qmvNeg (qmvAdd qmvOne qmvZero) := (qmvNeg_qmvAdd qmvOne qmvZero).symm
    _ = qmvNeg qmvOne := congrArg qmvNeg qmvOne_add_zero

/-- Idempotence of `1` under `⊕`: `1 ⊕ 1 = 1`. -/
theorem qmvOne_add_one : qmvAdd (qmvOne : A) qmvOne = qmvOne := by
  calc qmvAdd (qmvOne : A) qmvOne
      = qmvAdd (qmvAdd qmvZero qmvOne) qmvOne := by rw [qmvAdd_comm qmvZero, qmvOne_add_zero]
    _ = qmvOne := qmvAdd_one_one qmvZero

/-- Idempotence of `-1` under `⊕`: `(-1) ⊕ (-1) = -1`. -/
@[scoped simp] theorem qmvNeg_one_add_neg_one :
    qmvAdd (qmvNeg (qmvOne : A)) (qmvNeg qmvOne) = qmvNeg qmvOne := by
  rw [← qmvNeg_qmvAdd, qmvOne_add_one]

/-- Negation commutes with right addition of `0`: `-(x ⊕ 0) = (-x) ⊕ 0`. -/
theorem qmvNeg_add_zero (x : A) : qmvNeg (qmvAdd x qmvZero) = qmvAdd (qmvNeg x) qmvZero := by
  rw [qmvNeg_qmvAdd, ← qmvZero_eq_neg]

/-- Positive part of `0`: `0⁺ = 0`. -/
theorem qmvPos_zero : qmvPos (qmvZero : A) = qmvZero := by
  calc qmvPos (qmvZero : A)
      = qmvPos (qmvAdd qmvZero qmvZero) := by rw [qmvZero_add_zero]
    _ = qmvAdd qmvOne (qmvAdd (qmvNeg qmvOne) qmvZero) := qmvPos_add_zero_eq qmvZero
    _ = qmvZero := by rw [qmvNeg_one_add_zero, qmvAdd_neg_self]

/-- Negative part of `0`: `0⁻ = 0`. -/
theorem qmvNegPart_zero : qmvNegPart (qmvZero : A) = qmvZero := by
  calc qmvNegPart (qmvZero : A)
      = qmvNegPart (qmvAdd qmvZero qmvZero) := by rw [qmvZero_add_zero]
    _ = qmvAdd (qmvNeg qmvOne) (qmvAdd qmvOne qmvZero) := qmvNegPart_add_zero_eq qmvZero
    _ = qmvZero := by rw [qmvOne_add_zero, qmvAdd_comm, qmvAdd_neg_self]

/-- Positive part of `1`: `1⁺ = 1`. -/
theorem qmvPos_one : qmvPos (qmvOne : A) = qmvOne := by
  calc qmvPos (qmvOne : A)
      = qmvPos (qmvAdd qmvOne qmvZero) := by rw [qmvOne_add_zero]
    _ = qmvAdd qmvOne (qmvAdd (qmvNeg qmvOne) qmvOne) := qmvPos_add_zero_eq qmvOne
    _ = qmvOne := by rw [qmvAdd_comm (qmvNeg qmvOne), qmvAdd_neg_self, qmvOne_add_zero]

/-- Negative part of `1`: `1⁻ = 0`. -/
theorem qmvNegPart_one : qmvNegPart (qmvOne : A) = qmvZero := by
  calc qmvNegPart (qmvOne : A)
      = qmvNegPart (qmvAdd qmvOne qmvZero) := by rw [qmvOne_add_zero]
    _ = qmvAdd (qmvNeg qmvOne) (qmvAdd qmvOne qmvOne) := qmvNegPart_add_zero_eq qmvOne
    _ = qmvZero := by rw [qmvOne_add_one, qmvAdd_comm, qmvAdd_neg_self]

/-- Positive part of `-1`: `(-1)⁺ = 0`. -/
@[scoped simp] theorem qmvPos_neg_one : qmvPos (qmvNeg (qmvOne : A)) = qmvZero := by
  calc qmvPos (qmvNeg (qmvOne : A))
      = qmvPos (qmvAdd (qmvNeg qmvOne) qmvZero) := by rw [qmvNeg_one_add_zero]
    _ = qmvAdd qmvOne (qmvAdd (qmvNeg qmvOne) (qmvNeg qmvOne)) :=
        qmvPos_add_zero_eq (qmvNeg qmvOne)
    _ = qmvZero := by rw [qmvNeg_one_add_neg_one, qmvAdd_neg_self]

/-- Negative part of `-1`: `(-1)⁻ = -1`. -/
@[scoped simp] theorem qmvNegPart_neg_one :
    qmvNegPart (qmvNeg (qmvOne : A)) = qmvNeg qmvOne := by
  calc qmvNegPart (qmvNeg (qmvOne : A))
      = qmvNegPart (qmvAdd (qmvNeg qmvOne) qmvZero) := by rw [qmvNeg_one_add_zero]
    _ = qmvAdd (qmvNeg qmvOne) (qmvAdd qmvOne (qmvNeg qmvOne)) :=
        qmvNegPart_add_zero_eq (qmvNeg qmvOne)
    _ = qmvNeg qmvOne := by rw [qmvAdd_neg_self, qmvNeg_one_add_zero]

/-- Regularized positive part of `-x` equals regularized negated negative part:
`(-x)⁺ ⊕ 0 = -x⁻ ⊕ 0`. -/
theorem qmvPos_neg_add_zero (x : A) :
    qmvAdd (qmvPos (qmvNeg x)) qmvZero = qmvAdd (qmvNeg (qmvNegPart x)) qmvZero := by
  rw [qmvPos_add_zero, qmvPos_add_zero_eq, ← qmvNeg_add_zero, qmvNegPart_add_zero,
    qmvNegPart_add_zero_eq, qmvNeg_qmvAdd, qmvNeg_qmvAdd, qmvNeg_qmvNeg]

/-- Regularized negative part of `-x` equals regularized negated positive part:
`(-x)⁻ ⊕ 0 = -x⁺ ⊕ 0`. -/
theorem qmvNegPart_neg_add_zero (x : A) :
    qmvAdd (qmvNegPart (qmvNeg x)) qmvZero = qmvAdd (qmvNeg (qmvPos x)) qmvZero := by
  rw [qmvNegPart_add_zero, qmvNegPart_add_zero_eq, ← qmvNeg_add_zero, qmvPos_add_zero,
    qmvPos_add_zero_eq, qmvNeg_qmvAdd, qmvNeg_qmvAdd, qmvNeg_qmvNeg]

/-- Regularized positive part of a negative part vanishes: `(x⁻)⁺ ⊕ 0 = 0`. -/
@[scoped simp] theorem qmvPos_qmvNegPart_add_zero (x : A) :
    qmvAdd (qmvPos (qmvNegPart x)) qmvZero = qmvZero := by
  have h : regProjHom A (qmvPos (qmvNegPart x)) = msZero := by
    rw [(regProjHom A).map_qmvPos, (regProjHom A).map_qmvNegPart, qmvPos_eq_posPart,
      qmvNegPart_eq_negPart, posPart_negPart]
  exact congrArg Subtype.val h

/-- Regularized negative part of a positive part vanishes: `(x⁺)⁻ ⊕ 0 = 0`. -/
@[scoped simp] theorem qmvNegPart_qmvPos_add_zero (x : A) :
    qmvAdd (qmvNegPart (qmvPos x)) qmvZero = qmvZero := by
  have h : regProjHom A (qmvNegPart (qmvPos x)) = msZero := by
    rw [(regProjHom A).map_qmvNegPart, (regProjHom A).map_qmvPos, qmvPos_eq_posPart,
      qmvNegPart_eq_negPart, negPart_posPart]
  exact congrArg Subtype.val h

/-- Idempotence of `qmvPos` modulo regularization: `(x⁺)⁺ ⊕ 0 = x⁺ ⊕ 0`. -/
@[scoped simp] theorem qmvPos_qmvPos_add_zero (x : A) :
    qmvAdd (qmvPos (qmvPos x)) qmvZero = qmvAdd (qmvPos x) qmvZero := by
  have h : regProjHom A (qmvPos (qmvPos x)) = regProjHom A (qmvPos x) := by
    simp only [QuasiMVStarHom.map_qmvPos, qmvPos_eq_posPart, posPart_idem]
  exact congrArg Subtype.val h

/-- Idempotence of `qmvNegPart` modulo regularization: `(x⁻)⁻ ⊕ 0 = x⁻ ⊕ 0`. -/
@[scoped simp] theorem qmvNegPart_qmvNegPart_add_zero (x : A) :
    qmvAdd (qmvNegPart (qmvNegPart x)) qmvZero = qmvAdd (qmvNegPart x) qmvZero := by
  have h : regProjHom A (qmvNegPart (qmvNegPart x)) = regProjHom A (qmvNegPart x) := by
    simp only [QuasiMVStarHom.map_qmvNegPart, qmvNegPart_eq_negPart, negPart_idem]
  exact congrArg Subtype.val h

/-- Joining with `0` yields the regularized positive part: `x ∨ 0 = x⁺ ⊕ 0`. -/
theorem qmvSup_zero_right_eq (x : A) : qmvSup x qmvZero = qmvAdd (qmvPos x) qmvZero := by
  have h : regProjHom A (qmvSup x qmvZero) = regProjHom A (qmvPos x) := by
    rw [(regProjHom A).map_qmvSup, (regProjHom A).map_qmvZero, (regProjHom A).map_qmvPos,
      qmvSup_eq_msSup, qmvZero_eq_msZero, qmvPos_eq_posPart, msSup_zero_mvStar]
  have hval := congrArg Subtype.val h
  rwa [coe_regProjHom, coe_regProjHom, isRegular_qmvSup] at hval

/-- Meeting with `0` yields the regularized negative part: `x ∧ 0 = x⁻ ⊕ 0`. -/
theorem qmvInf_zero_right_eq (x : A) : qmvInf x qmvZero = qmvAdd (qmvNegPart x) qmvZero := by
  rw [qmvInf_def, ← qmvZero_eq_neg, qmvSup_zero_right_eq, qmvPos_neg_add_zero,
    ← qmvNeg_add_zero, qmvNeg_qmvNeg]

/-- Joining `x⁺` with `0` yields `x⁺ ⊕ 0`. -/
theorem qmvPos_qmvSup_zero (x : A) : qmvSup (qmvPos x) qmvZero = qmvAdd (qmvPos x) qmvZero := by
  rw [qmvSup_zero_right_eq, qmvPos_qmvPos_add_zero]

/-- Meeting `x⁻` with `0` yields `x⁻ ⊕ 0`. -/
theorem qmvNegPart_qmvInf_zero (x : A) :
    qmvInf (qmvNegPart x) qmvZero = qmvAdd (qmvNegPart x) qmvZero := by
  rw [qmvInf_zero_right_eq, qmvNegPart_qmvNegPart_add_zero]

/-- Meeting `x⁺` with `0` yields `0`: `x⁺ ∧ 0 = 0`. -/
@[scoped simp] theorem qmvPos_qmvInf_zero (x : A) : qmvInf (qmvPos x) qmvZero = qmvZero := by
  rw [qmvInf_zero_right_eq, qmvNegPart_qmvPos_add_zero]

/-- Joining `x⁻` with `0` yields `0`: `x⁻ ∨ 0 = 0`. -/
@[scoped simp] theorem qmvNegPart_qmvSup_zero (x : A) :
    qmvSup (qmvNegPart x) qmvZero = qmvZero := by
  rw [qmvSup_zero_right_eq, qmvPos_qmvNegPart_add_zero]

/-- Idempotence of join modulo regularization: `x ∨ x = x ⊕ 0`. -/
theorem qmvSup_idem_add_zero (x : A) : qmvSup x x = qmvAdd x qmvZero := by
  rw [qmvSup_def, qmvAdd_comm (qmvNeg (qmvPos x)), qmvAdd_neg_self,
    qmvAdd_comm (qmvNeg (qmvNegPart x)), qmvAdd_neg_self, qmvPos_zero]
  conv_rhs => rw [qmvAdd_eq_pos_neg x qmvZero, qmvPos_zero, qmvNegPart_zero]

/-- Idempotence of meet modulo regularization: `x ∧ x = x ⊕ 0`. -/
@[scoped simp] theorem qmvInf_self (x : A) : qmvInf x x = qmvAdd x qmvZero := by
  rw [qmvInf_def, qmvSup_idem_add_zero, ← qmvNeg_add_zero, qmvNeg_qmvNeg]

/-- Regularizing the right summand leaves `⊕` unchanged: `x ⊕ (y ⊕ 0) = x ⊕ y`. -/
theorem qmvAdd_reg_right (x y : A) : qmvAdd x (qmvAdd y qmvZero) = qmvAdd x y := by
  rw [← qmvSup_idem_add_zero y, qmvAdd_qmvSup x y y, qmvSup_idem_add_zero, qmvAdd_add_zero]

/-- Regularizing the left summand leaves `⊕` unchanged: `(x ⊕ 0) ⊕ y = x ⊕ y`. -/
theorem qmvAdd_reg_left (x y : A) : qmvAdd (qmvAdd x qmvZero) y = qmvAdd x y := by
  rw [qmvAdd_comm, qmvAdd_reg_right, qmvAdd_comm]

/-- Regularizing both summands leaves `⊕` unchanged: `(x ⊕ 0) ⊕ (y ⊕ 0) = x ⊕ y`. -/
theorem qmvAdd_reg_both (x y : A) :
    qmvAdd (qmvAdd x qmvZero) (qmvAdd y qmvZero) = qmvAdd x y := by
  rw [qmvAdd_reg_left, qmvAdd_reg_right]

/-- Every join is fixed by right addition of `0`: `(x ∨ y) ⊕ 0 = x ∨ y`. -/
theorem qmvSup_add_zero (x y : A) : qmvAdd (qmvSup x y) qmvZero = qmvSup x y := by
  rw [qmvSup_def, qmvAdd_add_zero]

private lemma qmvSup_eq_reg_both (x y : A) :
    qmvSup x y = qmvSup (qmvAdd x qmvZero) (qmvAdd y qmvZero) := by
  simp only [qmvSup_def]
  have h1 : qmvAdd (qmvNeg (qmvPos x)) (qmvPos y) =
      qmvAdd (qmvNeg (qmvPos (qmvAdd x qmvZero))) (qmvPos (qmvAdd y qmvZero)) := by
    rw [← qmvAdd_reg_both (qmvNeg (qmvPos x)) (qmvPos y), ← qmvNeg_add_zero,
      qmvPos_add_zero, qmvPos_add_zero]
  have h2 : qmvAdd (qmvNeg (qmvNegPart x)) (qmvNegPart y) =
      qmvAdd (qmvNeg (qmvNegPart (qmvAdd x qmvZero))) (qmvNegPart (qmvAdd y qmvZero)) := by
    rw [← qmvAdd_reg_both (qmvNeg (qmvNegPart x)) (qmvNegPart y), ← qmvNeg_add_zero,
      qmvNegPart_add_zero, qmvNegPart_add_zero]
  rw [h1, h2]
  congr 1
  · rw [← qmvAdd_reg_left (qmvPos x), qmvPos_add_zero]
  · rw [← qmvAdd_reg_left (qmvNegPart x), qmvNegPart_add_zero]

/-- Regularizing the left argument leaves `qmvSup` unchanged: `(x ⊕ 0) ∨ y = x ∨ y`. -/
theorem qmvSup_reg_left (x y : A) : qmvSup (qmvAdd x qmvZero) y = qmvSup x y := by
  rw [qmvSup_eq_reg_both (qmvAdd x qmvZero) y, qmvAdd_add_zero, ← qmvSup_eq_reg_both]

/-- Regularizing the right argument leaves `qmvSup` unchanged: `x ∨ (y ⊕ 0) = x ∨ y`. -/
theorem qmvSup_reg_right (x y : A) : qmvSup x (qmvAdd y qmvZero) = qmvSup x y := by
  rw [qmvSup_eq_reg_both x (qmvAdd y qmvZero), qmvAdd_add_zero, ← qmvSup_eq_reg_both]

/-- Every meet is fixed by right addition of `0`: `(x ∧ y) ⊕ 0 = x ∧ y`. -/
theorem qmvInf_add_zero (x y : A) : qmvAdd (qmvInf x y) qmvZero = qmvInf x y := by
  calc qmvAdd (qmvInf x y) qmvZero
      = qmvNeg (qmvAdd (qmvSup (qmvNeg x) (qmvNeg y)) qmvZero) := by
          rw [qmvInf_def, qmvNeg_add_zero]
    _ = qmvInf x y := by rw [qmvSup_add_zero, qmvInf_def]

/-- Every meet `x ∧ y` is regular (`(x ∧ y) ⊕ 0 = x ∧ y`). -/
theorem isRegular_qmvInf (x y : A) : IsRegular (qmvInf x y) := by
  rw [isRegular_def]
  exact qmvInf_add_zero x y

/-- Regularizing the left argument leaves `qmvInf` unchanged: `(x ⊕ 0) ∧ y = x ∧ y`. -/
@[scoped simp] theorem qmvInf_zero_left (x y : A) :
    qmvInf (qmvAdd x qmvZero) y = qmvInf x y := by
  rw [qmvInf_def, qmvNeg_add_zero, qmvSup_reg_left, ← qmvInf_def]

/-- Regularizing the right argument leaves `qmvInf` unchanged: `x ∧ (y ⊕ 0) = x ∧ y`. -/
@[scoped simp] theorem qmvInf_zero_right (x y : A) :
    qmvInf x (qmvAdd y qmvZero) = qmvInf x y := by
  rw [qmvInf_def, qmvNeg_add_zero, qmvSup_reg_right, ← qmvInf_def]

/-- Positive/negative part decomposition of join: `x ∨ y = (x⁺ ∨ y⁺) ⊕ (x⁻ ∨ y⁻)`. -/
theorem qmvSup_eq_pos_neg (x y : A) :
    qmvSup x y =
      qmvAdd (qmvSup (qmvPos x) (qmvPos y)) (qmvSup (qmvNegPart x) (qmvNegPart y)) := by
  have h : regProjHom A (qmvSup x y) =
      regProjHom A (qmvAdd (qmvSup (qmvPos x) (qmvPos y))
        (qmvSup (qmvNegPart x) (qmvNegPart y))) := by
    simp only [QuasiMVStarHom.map_qmvSup, QuasiMVStarHom.map_qmvAdd, QuasiMVStarHom.map_qmvPos,
      QuasiMVStarHom.map_qmvNegPart, qmvSup_eq_msSup, qmvAdd_eq_msAdd, qmvPos_eq_posPart,
      qmvNegPart_eq_negPart]
    exact msSup_pos_neg_mvStar (regProjHom A x) (regProjHom A y)
  have hval := congrArg Subtype.val h
  rwa [coe_regProjHom, coe_regProjHom, qmvSup_add_zero, qmvAdd_add_zero] at hval

/-- Positive/negative part decomposition of meet: `x ∧ y = (x⁺ ∧ y⁺) ⊕ (x⁻ ∧ y⁻)`. -/
theorem qmvInf_eq_pos_neg (x y : A) :
    qmvInf x y =
      qmvAdd (qmvInf (qmvPos x) (qmvPos y)) (qmvInf (qmvNegPart x) (qmvNegPart y)) := by
  rw [qmvInf_def, qmvSup_eq_pos_neg, qmvNeg_qmvAdd]
  have h1 : qmvNeg (qmvSup (qmvPos (qmvNeg x)) (qmvPos (qmvNeg y))) =
      qmvInf (qmvNegPart x) (qmvNegPart y) := by
    rw [← qmvSup_reg_left (qmvPos (qmvNeg x)), ← qmvSup_reg_right _ (qmvPos (qmvNeg y)),
      qmvPos_neg_add_zero, qmvPos_neg_add_zero, qmvSup_reg_left, qmvSup_reg_right, ← qmvInf_def]
  have h2 : qmvNeg (qmvSup (qmvNegPart (qmvNeg x)) (qmvNegPart (qmvNeg y))) =
      qmvInf (qmvPos x) (qmvPos y) := by
    rw [← qmvSup_reg_left (qmvNegPart (qmvNeg x)), ← qmvSup_reg_right _ (qmvNegPart (qmvNeg y)),
      qmvNegPart_neg_add_zero, qmvNegPart_neg_add_zero, qmvSup_reg_left, qmvSup_reg_right,
      ← qmvInf_def]
  rw [h1, h2, qmvAdd_comm]

/-- Join of positive and negative parts: `x⁺ ∨ x⁻ = x⁺ ⊕ 0`. -/
theorem qmvPos_qmvSup_qmvNegPart (x : A) :
    qmvSup (qmvPos x) (qmvNegPart x) = qmvAdd (qmvPos x) qmvZero := by
  rw [qmvSup_eq_pos_neg, ← qmvSup_reg_left (qmvPos (qmvPos x)),
    ← qmvSup_reg_right _ (qmvPos (qmvNegPart x)), qmvPos_qmvPos_add_zero,
    qmvPos_qmvNegPart_add_zero, qmvSup_reg_left, qmvPos_qmvSup_zero,
    ← qmvSup_reg_left (qmvNegPart (qmvPos x)),
    ← qmvSup_reg_right _ (qmvNegPart (qmvNegPart x)), qmvNegPart_qmvPos_add_zero,
    qmvNegPart_qmvNegPart_add_zero, qmvSup_reg_right, qmvSup_comm qmvZero,
    qmvNegPart_qmvSup_zero, qmvAdd_add_zero]

/-- Meet of positive and negative parts: `x⁺ ∧ x⁻ = x⁻ ⊕ 0`. -/
theorem qmvPos_qmvInf_qmvNegPart (x : A) :
    qmvInf (qmvPos x) (qmvNegPart x) = qmvAdd (qmvNegPart x) qmvZero := by
  rw [qmvInf_eq_pos_neg, ← qmvInf_zero_left (qmvPos (qmvPos x)),
    ← qmvInf_zero_right _ (qmvPos (qmvNegPart x)), qmvPos_qmvPos_add_zero,
    qmvPos_qmvNegPart_add_zero, qmvInf_zero_left, qmvPos_qmvInf_zero,
    ← qmvInf_zero_left (qmvNegPart (qmvPos x)),
    ← qmvInf_zero_right _ (qmvNegPart (qmvNegPart x)), qmvNegPart_qmvPos_add_zero,
    qmvNegPart_qmvNegPart_add_zero, qmvInf_zero_right, qmvInf_comm qmvZero,
    qmvNegPart_qmvInf_zero, qmvAdd_comm qmvZero, qmvAdd_add_zero]

/-- Jordan decomposition modulo regularization: `x ⊕ 0 = x⁺ ⊕ x⁻`. -/
theorem qmvAdd_zero_eq_pos_add_negPart (x : A) :
    qmvAdd x qmvZero = qmvAdd (qmvPos x) (qmvNegPart x) := by
  conv_lhs => rw [qmvAdd_eq_pos_neg x qmvZero, qmvPos_zero, qmvNegPart_zero]
  exact qmvAdd_reg_both (qmvPos x) (qmvNegPart x)

/-- Jordan decomposition via regularized positive and negative parts:
`x ⊕ 0 = (x ⊕ 0)⁺ ⊕ (x ⊕ 0)⁻`. -/
theorem qmvAdd_zero_eq_add_zero_pos_negPart (x : A) :
    qmvAdd x qmvZero = qmvAdd (qmvPos (qmvAdd x qmvZero)) (qmvNegPart (qmvAdd x qmvZero)) := by
  rw [← qmvPos_add_zero, ← qmvNegPart_add_zero, qmvAdd_reg_both, qmvAdd_zero_eq_pos_add_negPart]

/-- Jordan decomposition via join and meet of positive and negative parts:
`x ⊕ 0 = (x⁺ ∨ x⁻) ⊕ (x⁺ ∧ x⁻)`. -/
theorem qmvAdd_zero_eq_sup_add_inf_pos_negPart (x : A) :
    qmvAdd x qmvZero =
      qmvAdd (qmvSup (qmvPos x) (qmvNegPart x)) (qmvInf (qmvPos x) (qmvNegPart x)) := by
  rw [qmvPos_qmvSup_qmvNegPart, qmvPos_qmvInf_qmvNegPart, qmvAdd_reg_both,
    qmvAdd_zero_eq_pos_add_negPart]

end EquationalCalculus

/-! ### Natural Quasi-Order Calculus of Quasi-MV* Algebras -/

section OrderCalculus

variable {A : Type*} [QuasiMVStarAlgebra A]

/-- Order bridge to the regular MV*-subalgebra `R(A)`: `x ≤ y` in `A` if and only if
`regProjHom A x ≤ regProjHom A y` in `RegularSubalgebra A`. -/
theorem qmvLe_iff_msLe_regProjHom {x y : A} :
    qmvLe x y ↔ msLe (regProjHom A x) (regProjHom A y) := by
  rw [msLe_def, Subtype.ext_iff, RegularSubalgebra.coe_msSup, coe_regProjHom, coe_regProjHom,
    qmvSup_reg_left, qmvSup_reg_right, ← qmvLe_def]

/-- Antisymmetry of the natural quasi-order modulo regularization: if `x ≤ y` and `y ≤ x`, then
`x ⊕ 0 = y ⊕ 0`. -/
theorem qmvAdd_zero_eq_of_qmvLe_antisymm {x y : A} (hxy : qmvLe x y) (hyx : qmvLe y x) :
    qmvAdd x qmvZero = qmvAdd y qmvZero := by
  rw [qmvLe_def] at hxy hyx
  rw [← hyx, qmvSup_comm, hxy]

/-- Bottom bound of the natural quasi-order: `-1 ≤ x` for all `x`. -/
theorem qmvNeg_one_qmvLe (x : A) : qmvLe (qmvNeg qmvOne) x := by
  rw [qmvLe_iff_msLe_regProjHom, (regProjHom A).map_qmvNeg, (regProjHom A).map_qmvOne,
    qmvNeg_eq_msNeg, qmvOne_eq_msOne]
  exact neg_one_msLe _

/-- Top bound of the natural quasi-order: `x ≤ 1` for all `x`. -/
theorem qmvLe_qmvOne (x : A) : qmvLe x qmvOne := by
  rw [qmvLe_iff_msLe_regProjHom, (regProjHom A).map_qmvOne, qmvOne_eq_msOne]
  exact msLe_one _

/-- Every element is quasi-below its regularization: `x ≤ x ⊕ 0`. -/
theorem qmvLe_add_zero_self (x : A) : qmvLe x (qmvAdd x qmvZero) := by
  rw [qmvLe_def, qmvSup_reg_right, qmvSup_idem_add_zero, qmvAdd_add_zero]

/-- Every regularization is quasi-below the original element: `x ⊕ 0 ≤ x`. -/
theorem add_zero_qmvLe_self (x : A) : qmvLe (qmvAdd x qmvZero) x := by
  rw [qmvLe_def, qmvSup_reg_left, qmvSup_idem_add_zero]

/-- Monotonicity of `qmvAdd` in both arguments with respect to `qmvLe`. -/
theorem qmvAdd_mono {x y u v : A} (hxy : qmvLe x y) (huv : qmvLe u v) :
    qmvLe (qmvAdd x u) (qmvAdd y v) := by
  have h1 : qmvLe (qmvAdd x u) (qmvAdd y u) := by
    rw [qmvLe_def] at hxy ⊢
    rw [qmvAdd_comm x u, qmvAdd_comm y u, ← qmvAdd_qmvSup, hxy, qmvAdd_reg_right,
      qmvAdd_comm u y, qmvAdd_add_zero]
  have h2 : qmvLe (qmvAdd y u) (qmvAdd y v) := by
    rw [qmvLe_def] at huv ⊢
    rw [← qmvAdd_qmvSup, huv, qmvAdd_reg_right, qmvAdd_add_zero]
  exact qmvLe_trans h1 h2

/-- Monotonicity of `qmvPos` with respect to `qmvLe`. -/
theorem qmvPos_mono {x y : A} (h : qmvLe x y) : qmvLe (qmvPos x) (qmvPos y) := by
  rw [← qmvLe_zero_left_iff, ← qmvLe_zero_right_iff, qmvPos_add_zero, qmvPos_add_zero,
    qmvPos_add_zero_eq, qmvPos_add_zero_eq]
  exact qmvAdd_mono (qmvLe_refl _) (qmvAdd_mono (qmvLe_refl _) h)

/-- Monotonicity of `qmvNegPart` with respect to `qmvLe`. -/
theorem qmvNegPart_mono {x y : A} (h : qmvLe x y) : qmvLe (qmvNegPart x) (qmvNegPart y) := by
  rw [← qmvLe_zero_left_iff, ← qmvLe_zero_right_iff, qmvNegPart_add_zero, qmvNegPart_add_zero,
    qmvNegPart_add_zero_eq, qmvNegPart_add_zero_eq]
  exact qmvAdd_mono (qmvLe_refl _) (qmvAdd_mono (qmvLe_refl _) h)

/-- Monotonicity of `qmvSup` in both arguments with respect to `qmvLe`. -/
theorem qmvSup_mono {x y u v : A} (hxy : qmvLe x y) (huv : qmvLe u v) :
    qmvLe (qmvSup x u) (qmvSup y v) := by
  rw [qmvLe_def] at hxy huv ⊢
  calc qmvSup (qmvSup x u) (qmvSup y v)
      = qmvSup x (qmvSup (qmvSup u y) v) := by rw [← qmvSup_assoc x u, qmvSup_assoc u y v]
    _ = qmvSup (qmvSup x y) (qmvSup u v) := by
        rw [qmvSup_comm u y, ← qmvSup_assoc y u v, qmvSup_assoc x y]
    _ = qmvSup (qmvAdd y qmvZero) (qmvAdd v qmvZero) := by rw [hxy, huv]
    _ = qmvAdd (qmvSup y v) qmvZero := by rw [qmvSup_reg_left, qmvSup_reg_right, qmvSup_add_zero]

/-- Antitonicity of `qmvNeg`: if `x ≤ y`, then `-y ≤ -x`. -/
theorem qmvNeg_anti {x y : A} (h : qmvLe x y) : qmvLe (qmvNeg y) (qmvNeg x) := by
  rw [qmvLe_iff_msLe_regProjHom] at h ⊢
  rw [(regProjHom A).map_qmvNeg, (regProjHom A).map_qmvNeg, qmvNeg_eq_msNeg, qmvNeg_eq_msNeg,
    msNeg_msLe_msNeg_iff]
  exact h

/-- Negation reverses the natural quasi-order: `-x ≤ -y ↔ y ≤ x`. -/
@[scoped simp] theorem qmvNeg_qmvLe_qmvNeg_iff {x y : A} :
    qmvLe (qmvNeg x) (qmvNeg y) ↔ qmvLe y x :=
  ⟨fun h ↦ by simpa only [qmvNeg_qmvNeg] using qmvNeg_anti h, qmvNeg_anti⟩

/-- Monotonicity of `qmvInf` in both arguments with respect to `qmvLe`. -/
theorem qmvInf_mono {x y u v : A} (hxy : qmvLe x y) (huv : qmvLe u v) :
    qmvLe (qmvInf x u) (qmvInf y v) := by
  rw [qmvInf_def, qmvInf_def, qmvNeg_qmvLe_qmvNeg_iff]
  exact qmvSup_mono (qmvNeg_anti hxy) (qmvNeg_anti huv)

/-- Meet characterization of the natural quasi-order: `x ≤ y ↔ x ∧ y = x ⊕ 0`. -/
theorem qmvLe_iff_qmvInf_eq {x y : A} : qmvLe x y ↔ qmvInf x y = qmvAdd x qmvZero := by
  rw [← qmvNeg_qmvLe_qmvNeg_iff, qmvLe_def, qmvSup_comm, ← qmvNeg_add_zero, qmvInf_def]
  exact ⟨fun h ↦ by rw [h, qmvNeg_qmvNeg], fun h ↦ by rw [← h, qmvNeg_qmvNeg]⟩

/-- Any element whose regularization has the form `1 ⊕ z` satisfies `0 ≤ x`. -/
theorem qmvZero_qmvLe_of_add_zero_eq_one_add {x z : A}
    (h : qmvAdd x qmvZero = qmvAdd qmvOne z) : qmvLe qmvZero x := by
  have h1 : qmvLe (qmvAdd qmvOne (qmvNeg qmvOne)) (qmvAdd qmvOne z) :=
    qmvAdd_mono (qmvLe_refl qmvOne) (qmvNeg_one_qmvLe z)
  rwa [qmvAdd_neg_self, ← h, qmvLe_zero_right_iff] at h1

/-- Existential form of the `1 ⊕ z` nonnegativity criterion: if `x ⊕ 0 = 1 ⊕ z` for some `z`,
then `0 ≤ x`. -/
theorem qmvZero_qmvLe_of_exists_one_add {x : A}
    (h : ∃ z : A, qmvAdd x qmvZero = qmvAdd qmvOne z) : qmvLe qmvZero x :=
  let ⟨_, hz⟩ := h; qmvZero_qmvLe_of_add_zero_eq_one_add hz

/-- Any element whose regularization has the form `-1 ⊕ z` satisfies `x ≤ 0`. -/
theorem qmvLe_qmvZero_of_add_zero_eq_neg_one_add {x z : A}
    (h : qmvAdd x qmvZero = qmvAdd (qmvNeg qmvOne) z) : qmvLe x qmvZero := by
  have h1 : qmvLe (qmvAdd (qmvNeg qmvOne) z) (qmvAdd (qmvNeg qmvOne) qmvOne) :=
    qmvAdd_mono (qmvLe_refl _) (qmvLe_qmvOne z)
  rwa [← h, qmvAdd_comm (qmvNeg qmvOne), qmvAdd_neg_self, qmvLe_zero_left_iff] at h1

/-- Existential form of the `-1 ⊕ z` nonpositivity criterion: if `x ⊕ 0 = -1 ⊕ z` for some `z`,
then `x ≤ 0`. -/
theorem qmvLe_qmvZero_of_exists_neg_one_add {x : A}
    (h : ∃ z : A, qmvAdd x qmvZero = qmvAdd (qmvNeg qmvOne) z) : qmvLe x qmvZero :=
  let ⟨_, hz⟩ := h; qmvLe_qmvZero_of_add_zero_eq_neg_one_add hz

/-- Nonpositivity characterization: `x ≤ 0 ↔ x⁺ ⊕ 0 = 0`. -/
theorem qmvLe_qmvZero_iff {x : A} : qmvLe x qmvZero ↔ qmvAdd (qmvPos x) qmvZero = qmvZero := by
  rw [qmvLe_def, qmvSup_zero_right_eq, qmvZero_add_zero]

/-- Nonnegativity characterization: `0 ≤ x ↔ x⁻ ⊕ 0 = 0`. -/
theorem qmvZero_qmvLe_iff {x : A} :
    qmvLe qmvZero x ↔ qmvAdd (qmvNegPart x) qmvZero = qmvZero := by
  rw [qmvLe_iff_qmvInf_eq, qmvInf_comm, qmvInf_zero_right_eq, qmvZero_add_zero]

/-- Negative part is a lower bound: `x⁻ ≤ x`. -/
theorem qmvNegPart_qmvLe (x : A) : qmvLe (qmvNegPart x) x := by
  have hpos : qmvLe qmvZero (qmvPos x) := qmvZero_qmvLe_iff.mpr (qmvNegPart_qmvPos_add_zero x)
  have h1 := qmvAdd_mono hpos (qmvLe_refl (qmvNegPart x))
  rwa [qmvAdd_comm qmvZero, ← qmvAdd_zero_eq_pos_add_negPart, qmvLe_zero_left_iff,
    qmvLe_zero_right_iff] at h1

/-- Positive part is an upper bound: `x ≤ x⁺`. -/
theorem qmvLe_qmvPos (x : A) : qmvLe x (qmvPos x) := by
  have hneg : qmvLe (qmvNegPart x) qmvZero := qmvLe_qmvZero_iff.mpr (qmvPos_qmvNegPart_add_zero x)
  have h1 := qmvAdd_mono (qmvLe_refl (qmvPos x)) hneg
  rwa [← qmvAdd_zero_eq_pos_add_negPart, qmvLe_zero_left_iff, qmvLe_zero_right_iff] at h1

end OrderCalculus

end Papers.arxiv_2503_14081
