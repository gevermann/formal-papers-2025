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
public import PaperLib.Algebra.MVStarAlgebra.QuasiWajsbergStar
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.Linarith

/-!
# Concrete Quasi-MV* and Quasi-Wajsberg* Models and MV*-Algebra Filters

This module formalizes the concrete algebraic models of Sections 2–3 and the MV*-algebra filter
concepts of Section 5 in Lei Cai, Yingying Jiang, and Wenjuan Chen, *"The logic of quasi-MV\*
algebras"* (`arXiv:2503.14081v1`), under standard Lean axioms, building on the shared carriers
`MVStarAlgebra`, `StandardMVStar`, `QuasiMVStarAlgebra`, `WajsbergStarAlgebra`,
`StandardWajsbergStar`, and `QuasiWajsbergStarAlgebra`.

## Main declarations

- **Standard interval formula (`[-1, 1]`)**:
  - `val_msAdd_eq_min_max`: verifies `min 1 (max (-1) (a + b))` on `StandardMVStar`.
- **Cartesian-square quasi-MV\* algebra on `[-1, 1] × [-1, 1]`**:
  - `cartesianSquareQMV`, coordinate simp/real-value lemmas, `isRegular_cartesianSquareQMV_iff`,
    `not_isRegularAlgebra_cartesianSquareQMV`, `not_isFlat_cartesianSquareQMV`.
- **Seven-element finite quasi-MV\* algebra**:
  - `SevenElemQuasiMVStar`, `SevenElemQuasiMVStar.add`, `SevenElemQuasiMVStar.neg`,
    `SevenElemQuasiMVStar.pos`, `SevenElemQuasiMVStar.negPart`,
    `SevenElemQuasiMVStar.instQuasiMVStarAlgebra`, `SevenElemQuasiMVStar.card`,
    `not_isRegularAlgebra_sevenElemQuasiMVStar`, `not_isFlat_sevenElemQuasiMVStar`.
- **Cartesian-square quasi-Wajsberg\* algebra on `[-1, 1] × [-1, 1]`**:
  - `cartesianSquareQWS`, coordinate simp/real-value/order lemmas,
    `isRegular_cartesianSquareQWS_iff`, `not_isRegularAlgebra_cartesianSquareQWS`,
    `not_isFlat_cartesianSquareQWS`.
- **MV\*-algebra subtraction and filters**:
  - `msSub`, `IsMVStarFilter`, `isMVStarFilter_posSet`, `not_isMVStarFilter_empty`,
    `isMVStarFilter_standardNonneg`.

## Source correspondence

Corresponds to Examples 2.2, 2.4, 2.5, Example 3.2, and the Section 5 filter definitions of
`main.tex` (`arXiv:2503.14081v1`):
- Definition 2.1 (`main.tex` lines 155–186): canonical `MVStarAlgebra`.
- Example 2.2 (`\label{e0.0}`, `main.tex` lines 188–190): `StandardMVStar` and
  `val_msAdd_eq_min_max`.
- Definition 2.3 (`\label{d1.1}`, `main.tex` lines 192–226): canonical `QuasiMVStarAlgebra`.
- Example 2.4 (`\label{e0.1}`, `main.tex` lines 228–244): `cartesianSquareQMV` and its coordinate,
  regularity, and non-flatness lemmas.
- Example 2.5 (`\label{e3.3}`, `main.tex` lines 246–290, Tables 1 and 2): `SevenElemQuasiMVStar`
  and `SevenElemQuasiMVStar.instQuasiMVStarAlgebra`.
- Example 3.2 (`\label{e0.2}`, `main.tex` lines 438–452): `cartesianSquareQWS` and its coordinate,
  order, regularity, and non-flatness lemmas.
- MV*-algebra filter definition (`(F1)`–`(F3)`, `main.tex` lines 1695–1703): `msSub`,
  `IsMVStarFilter`, `isMVStarFilter_posSet`, `isMVStarFilter_standardNonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_14081

open MVStarAlgebra QuasiMVStarAlgebra WajsbergStarAlgebra QuasiWajsbergStarAlgebra

/-! ### Standard Real Interval Formula `min 1 (max (-1) (a + b))` -/

/-- In `StandardMVStar`, `MVStarAlgebra.msAdd a b` evaluates to `min 1 (max (-1) (a + b))`,
agreeing with `max (-1) (min 1 (a + b))`. -/
theorem val_msAdd_eq_min_max (a b : StandardMVStar) :
    ((msAdd a b : StandardMVStar) : ℝ) = min 1 (max (-1) ((a : ℝ) + b)) := by
  rw [StandardMVStar.val_msAdd, max_min_distrib_left,
    max_eq_right (neg_le_self (zero_le_one' ℝ))]

private lemma max_min_eq_min_max_real (t : ℝ) : max (-1 : ℝ) (min 1 t) = min 1 (max (-1) t) := by
  simp only [max_def, min_def]; split_ifs <;> linarith

/-! ### Cartesian-Square Quasi-MV* Algebra on `[-1, 1] × [-1, 1]` -/

/-- The Cartesian-square quasi-MV* algebra structure `R*` on `[-1, 1] × [-1, 1]` with
`⟨a, b⟩ ⊕ ⟨c, d⟩ = ⟨max (-1) (min 1 (a + c)), 0⟩`, `-⟨a, b⟩ = ⟨-a, -b⟩`,
`⟨a, b⟩⁺ = ⟨max 0 a, max 0 b⟩`, `⟨a, b⟩⁻ = ⟨min 0 a, min 0 b⟩`, `0 = ⟨0, 0⟩`, and `1 = ⟨1, 0⟩`.
Defined as an explicit `@[instance_reducible]` declaration rather than a global instance so it does
not conflict with the coordinatewise product instance `Prod.instQuasiMVStarAlgebra` (whose unit is
`⟨1, 1⟩`). -/
@[instance_reducible]
def cartesianSquareQMV :
    QuasiMVStarAlgebra (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) where
  qmvAdd x y := (msAdd x.1 y.1, msZero)
  qmvNeg x := (msNeg x.1, msNeg x.2)
  qmvPos x := (MVStarAlgebra.posPart x.1, MVStarAlgebra.posPart x.2)
  qmvNegPart x := (MVStarAlgebra.negPart x.1, MVStarAlgebra.negPart x.2)
  qmvZero := (msZero, msZero)
  qmvOne := (msOne, msZero)
  qmvAdd_comm x y := Prod.ext (msAdd_comm x.1 y.1) rfl
  qmvAdd_assoc_one x y z := Prod.ext (msAdd_assoc_one x.1 y.1 z.1) rfl
  qmvAdd_one_one x := Prod.ext (msAdd_one_one x.1) rfl
  qmvAdd_add_zero x y := Prod.ext (msAdd_zero (msAdd x.1 y.1)) rfl
  qmvPos_add_zero x := Prod.ext
    (by rw [msAdd_zero, msAdd_zero])
    MVStarAlgebra.posPart_zero.symm
  qmvPos_add_zero_eq x := Prod.ext
    (by rw [msAdd_zero, MVStarAlgebra.posPart_def])
    MVStarAlgebra.posPart_zero
  qmvNegPart_add_zero x := Prod.ext
    (by rw [msAdd_zero, msAdd_zero])
    MVStarAlgebra.negPart_zero.symm
  qmvNegPart_add_zero_eq x := Prod.ext
    (by rw [msAdd_zero, MVStarAlgebra.negPart_def])
    MVStarAlgebra.negPart_zero
  qmvAdd_eq_pos_neg x y := Prod.ext (msAdd_eq_posPart_add_negPart x.1 y.1) rfl
  qmvZero_eq_neg := Prod.ext msNeg_msZero.symm msNeg_msZero.symm
  qmvAdd_neg_self x := Prod.ext (msAdd_neg_self x.1) rfl
  qmvNeg_qmvAdd x y := Prod.ext (msNeg_msAdd x.1 y.1) msNeg_msZero
  qmvNeg_qmvNeg x := Prod.ext (msNeg_msNeg x.1) (msNeg_msNeg x.2)
  qmvPos_neg_add_add x y := Prod.ext
    (posPart_neg_add_add x.1 y.1) MVStarAlgebra.posPart_zero
  qmvSup_comm' x y := Prod.ext (msSup_comm x.1 y.1) rfl
  qmvSup_assoc' x y z := Prod.ext
    (by simpa only [msSup_def] using msSup_assoc x.1 y.1 z.1) rfl
  qmvAdd_qmvSup' x y z := Prod.ext
    (by simpa only [msSup_def] using msAdd_msSup x.1 y.1 z.1) rfl

section CartesianSquareQMVAPI
variable (x y : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1)

@[simp] theorem cartesianSquareQMV_qmvAdd :
    @qmvAdd _ cartesianSquareQMV x y = (msAdd x.1 y.1, msZero) := by rfl

/-- First real coordinate of addition in `cartesianSquareQMV`: `max (-1) (min 1 (a + c))`. -/
theorem cartesianSquareQMV_qmvAdd_fst_val :
    ((@qmvAdd _ cartesianSquareQMV x y).1 : ℝ) = max (-1) (min 1 ((x.1 : ℝ) + y.1)) := by rfl

/-- Second real coordinate of addition in `cartesianSquareQMV`: `0`. -/
theorem cartesianSquareQMV_qmvAdd_snd_val :
    ((@qmvAdd _ cartesianSquareQMV x y).2 : ℝ) = 0 := by rfl

@[simp] theorem cartesianSquareQMV_qmvNeg :
    @qmvNeg _ cartesianSquareQMV x = (msNeg x.1, msNeg x.2) := by rfl

/-- First real coordinate of negation in `cartesianSquareQMV`: `-a`. -/
theorem cartesianSquareQMV_qmvNeg_fst_val :
    ((@qmvNeg _ cartesianSquareQMV x).1 : ℝ) = -(x.1 : ℝ) := by rfl

/-- Second real coordinate of negation in `cartesianSquareQMV`: `-b`. -/
theorem cartesianSquareQMV_qmvNeg_snd_val :
    ((@qmvNeg _ cartesianSquareQMV x).2 : ℝ) = -(x.2 : ℝ) := by rfl

@[simp] theorem cartesianSquareQMV_qmvPos :
    @qmvPos _ cartesianSquareQMV x =
      (MVStarAlgebra.posPart x.1, MVStarAlgebra.posPart x.2) := by rfl

/-- First real coordinate of positive part in `cartesianSquareQMV`: `max 0 a`. -/
theorem cartesianSquareQMV_qmvPos_fst_val :
    ((@qmvPos _ cartesianSquareQMV x).1 : ℝ) = max 0 (x.1 : ℝ) := by
  rw [cartesianSquareQMV_qmvPos, StandardMVStar.val_posPart, max_comm]

/-- Second real coordinate of positive part in `cartesianSquareQMV`: `max 0 b`. -/
theorem cartesianSquareQMV_qmvPos_snd_val :
    ((@qmvPos _ cartesianSquareQMV x).2 : ℝ) = max 0 (x.2 : ℝ) := by
  rw [cartesianSquareQMV_qmvPos, StandardMVStar.val_posPart, max_comm]

@[simp] theorem cartesianSquareQMV_qmvNegPart :
    @qmvNegPart _ cartesianSquareQMV x =
      (MVStarAlgebra.negPart x.1, MVStarAlgebra.negPart x.2) := by rfl

/-- First real coordinate of negative part in `cartesianSquareQMV`: `min 0 a`. -/
theorem cartesianSquareQMV_qmvNegPart_fst_val :
    ((@qmvNegPart _ cartesianSquareQMV x).1 : ℝ) = min 0 (x.1 : ℝ) := by
  rw [cartesianSquareQMV_qmvNegPart, StandardMVStar.val_negPart, min_comm]

/-- Second real coordinate of negative part in `cartesianSquareQMV`: `min 0 b`. -/
theorem cartesianSquareQMV_qmvNegPart_snd_val :
    ((@qmvNegPart _ cartesianSquareQMV x).2 : ℝ) = min 0 (x.2 : ℝ) := by
  rw [cartesianSquareQMV_qmvNegPart, StandardMVStar.val_negPart, min_comm]

@[simp] theorem cartesianSquareQMV_qmvZero :
    @qmvZero _ cartesianSquareQMV = (msZero, msZero) := by rfl

@[simp] theorem cartesianSquareQMV_qmvOne :
    @qmvOne _ cartesianSquareQMV = (msOne, msZero) := by rfl

/-- An element `⟨a, b⟩` of `cartesianSquareQMV` is regular if and only if `b = 0`. -/
@[simp] theorem isRegular_cartesianSquareQMV_iff :
    @QuasiMVStarAlgebra.IsRegular _ cartesianSquareQMV x ↔ (x.2 : ℝ) = 0 := by
  let _ := cartesianSquareQMV
  rw [QuasiMVStarAlgebra.isRegular_def, Prod.ext_iff, cartesianSquareQMV_qmvAdd,
    cartesianSquareQMV_qmvZero]
  dsimp only
  rw [msAdd_zero, eq_self, true_and, Subtype.ext_iff, StandardMVStar.val_msZero, eq_comm]

end CartesianSquareQMVAPI

/-- `cartesianSquareQMV` is not a regular quasi-MV* algebra (`⟨0, 1⟩` is non-regular). -/
theorem not_isRegularAlgebra_cartesianSquareQMV :
    ¬ @QuasiMVStarAlgebra.IsRegularAlgebra _ cartesianSquareQMV := by
  let _ := cartesianSquareQMV
  intro h
  have h1 := (isRegular_cartesianSquareQMV_iff (msZero, msOne)).mp (h _)
  exact one_ne_zero h1

/-- `cartesianSquareQMV` is not flat (`⟨0, 0⟩ ≠ ⟨1, 0⟩`). -/
theorem not_isFlat_cartesianSquareQMV : ¬ @QuasiMVStarAlgebra.IsFlat _ cartesianSquareQMV := by
  let _ := cartesianSquareQMV
  rw [QuasiMVStarAlgebra.isFlat_def]
  intro h
  have hv := congrArg (fun p : StandardMVStar × StandardMVStar ↦ (p.1 : ℝ)) h
  rw [cartesianSquareQMV_qmvZero, cartesianSquareQMV_qmvOne, StandardMVStar.val_msZero,
    StandardMVStar.val_msOne] at hv
  exact zero_ne_one hv

/-! ### Seven-Element Finite Quasi-MV* Algebra -/

/-- Carrier `{a, b, c, 0, d, e, 1}` of the 7-element finite non-regular, non-flat quasi-MV*
algebra, where `{a, b, 0, e, 1}` forms the 5-element regular subalgebra and `c`, `d` are
non-regular elements regularizing to `b` and `e`, respectively. -/
inductive SevenElemQuasiMVStar : Type
  /-- Bottom regular element `a = -1`. -/
  | a
  /-- Regular negative midpoint `b`. -/
  | b
  /-- Non-regular negative element `c` with `c ⊕ 0 = b`. -/
  | c
  /-- Neutral constant `0`. -/
  | zero
  /-- Non-regular positive element `d` with `d ⊕ 0 = e`. -/
  | d
  /-- Regular positive midpoint `e`. -/
  | e
  /-- Top regular unit constant `1`. -/
  | one
  deriving DecidableEq

namespace SevenElemQuasiMVStar

/-- Finite enumeration of the 7 elements `{a, b, c, 0, d, e, 1}` of `SevenElemQuasiMVStar`. -/
instance instFintype : Fintype SevenElemQuasiMVStar where
  elems := ⟨Multiset.ofList [.a, .b, .c, .zero, .d, .e, .one], by decide⟩
  complete x := by cases x <;> decide

/-- Binary addition `⊕` on `SevenElemQuasiMVStar`. -/
@[expose] def add : SevenElemQuasiMVStar → SevenElemQuasiMVStar → SevenElemQuasiMVStar
  | .a, .a => .a | .a, .b => .a | .a, .c => .a | .a, .zero => .a
  | .a, .d => .b | .a, .e => .b | .a, .one => .zero
  | .b, .a => .a | .b, .b => .a | .b, .c => .a | .b, .zero => .b
  | .b, .d => .zero | .b, .e => .zero | .b, .one => .e
  | .c, .a => .a | .c, .b => .a | .c, .c => .a | .c, .zero => .b
  | .c, .d => .zero | .c, .e => .zero | .c, .one => .e
  | .zero, .a => .a | .zero, .b => .b | .zero, .c => .b | .zero, .zero => .zero
  | .zero, .d => .e | .zero, .e => .e | .zero, .one => .one
  | .d, .a => .b | .d, .b => .zero | .d, .c => .zero | .d, .zero => .e
  | .d, .d => .one | .d, .e => .one | .d, .one => .one
  | .e, .a => .b | .e, .b => .zero | .e, .c => .zero | .e, .zero => .e
  | .e, .d => .one | .e, .e => .one | .e, .one => .one
  | .one, .a => .zero | .one, .b => .e | .one, .c => .e | .one, .zero => .one
  | .one, .d => .one | .one, .e => .one | .one, .one => .one

/-- Unary involutive negation `-` on `SevenElemQuasiMVStar`. -/
@[expose] def neg : SevenElemQuasiMVStar → SevenElemQuasiMVStar
  | .a => .one | .b => .e | .c => .d | .zero => .zero | .d => .c | .e => .b | .one => .a

/-- Unary positive-part operation `⁺` on `SevenElemQuasiMVStar`. -/
@[expose] def pos : SevenElemQuasiMVStar → SevenElemQuasiMVStar
  | .a => .zero | .b => .zero | .c => .zero | .zero => .zero | .d => .d | .e => .e | .one => .one

/-- Unary negative-part operation `⁻` on `SevenElemQuasiMVStar`. -/
@[expose] def negPart : SevenElemQuasiMVStar → SevenElemQuasiMVStar
  | .a => .a | .b => .b | .c => .c | .zero => .zero | .d => .zero | .e => .zero | .one => .zero

private def sup7 (x y : SevenElemQuasiMVStar) : SevenElemQuasiMVStar :=
  add (add (pos x) (pos (add (neg (pos x)) (pos y))))
    (add (negPart x) (pos (add (neg (negPart x)) (negPart y))))

/-- `QuasiMVStarAlgebra` instance on `SevenElemQuasiMVStar`. -/
instance instQuasiMVStarAlgebra : QuasiMVStarAlgebra SevenElemQuasiMVStar where
  qmvAdd := add
  qmvNeg := neg
  qmvPos := pos
  qmvNegPart := negPart
  qmvZero := .zero
  qmvOne := .one
  qmvAdd_comm x y := by cases x <;> cases y <;> rfl
  qmvAdd_assoc_one x := by cases x <;> decide
  qmvAdd_one_one x := by cases x <;> rfl
  qmvAdd_add_zero x y := by cases x <;> cases y <;> rfl
  qmvPos_add_zero x := by cases x <;> rfl
  qmvPos_add_zero_eq x := by cases x <;> rfl
  qmvNegPart_add_zero x := by cases x <;> rfl
  qmvNegPart_add_zero_eq x := by cases x <;> rfl
  qmvAdd_eq_pos_neg x y := by cases x <;> cases y <;> rfl
  qmvZero_eq_neg := by rfl
  qmvAdd_neg_self x := by cases x <;> rfl
  qmvNeg_qmvAdd x y := by cases x <;> cases y <;> rfl
  qmvNeg_qmvNeg x := by cases x <;> rfl
  qmvPos_neg_add_add x y := by cases x <;> cases y <;> rfl
  qmvSup_comm' x y := by cases x <;> cases y <;> rfl
  qmvSup_assoc' x y z := by
    change sup7 x (sup7 y z) = sup7 (sup7 x y) z
    revert z; revert y; cases x <;> decide
  qmvAdd_qmvSup' x y z := by
    change add x (sup7 y z) = sup7 (add x y) (add x z)
    revert z; revert y; cases x <;> decide

@[simp] theorem qmvAdd_eq_add (x y : SevenElemQuasiMVStar) : qmvAdd x y = add x y := rfl
@[simp] theorem qmvNeg_eq_neg (x : SevenElemQuasiMVStar) : qmvNeg x = neg x := rfl
@[simp] theorem qmvPos_eq_pos (x : SevenElemQuasiMVStar) : qmvPos x = pos x := rfl
@[simp] theorem qmvNegPart_eq_negPart (x : SevenElemQuasiMVStar) :
    qmvNegPart x = negPart x := rfl
@[simp] theorem qmvZero_eq_zero : (qmvZero : SevenElemQuasiMVStar) = .zero := rfl
@[simp] theorem qmvOne_eq_one : (qmvOne : SevenElemQuasiMVStar) = .one := rfl

/-- `SevenElemQuasiMVStar` has cardinality `7`. -/
theorem card : Fintype.card SevenElemQuasiMVStar = 7 := by decide

end SevenElemQuasiMVStar

/-- `SevenElemQuasiMVStar` is not regular (`c ⊕ 0 = b ≠ c`). -/
theorem not_isRegularAlgebra_sevenElemQuasiMVStar :
    ¬ QuasiMVStarAlgebra.IsRegularAlgebra SevenElemQuasiMVStar := by
  intro h
  have hc := h .c
  rw [QuasiMVStarAlgebra.isRegular_def] at hc
  exact absurd hc (by decide)

/-- `SevenElemQuasiMVStar` is not flat (`0 ≠ 1`). -/
theorem not_isFlat_sevenElemQuasiMVStar :
    ¬ QuasiMVStarAlgebra.IsFlat SevenElemQuasiMVStar := by
  rw [QuasiMVStarAlgebra.isFlat_def]
  decide

/-! ### Cartesian-Square Quasi-Wajsberg* Algebra on `[-1, 1] × [-1, 1]` -/

/-- The Cartesian-square quasi-Wajsberg* algebra structure on `[-1, 1] × [-1, 1]` with
`⟨a, b⟩ → ⟨c, d⟩ = ⟨min(1, max(-1, c - a)), 0⟩`, `¬⟨a, b⟩ = ⟨-a, -b⟩`,
`⟨a, b⟩⁺ = ⟨max(0, a), b⟩`, `⟨a, b⟩⁻ = ⟨min(0, a), b⟩`, and `1 = ⟨1, 0⟩`. Kept as an explicit
`@[instance_reducible]` definition rather than a global instance to avoid a diamond with
`Prod.instQuasiWajsbergStarAlgebra`. -/
@[instance_reducible]
def cartesianSquareQWS :
    QuasiWajsbergStarAlgebra (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) where
  qwsImp x y := (wsImp x.1 y.1, wsZero)
  qwsNeg x := (wsNeg x.1, wsNeg x.2)
  qwsPos x := (WajsbergStarAlgebra.posPart x.1, x.2)
  qwsNegPart x := (WajsbergStarAlgebra.negPart x.1, x.2)
  qwsOne := (wsOne, wsZero)
  qwsImp_contrapose x y := Prod.ext (wsImp_contrapose x.1 y.1) rfl
  qwsImp_qwsOne_swap x y z := Prod.ext (wsImp_wsOne_swap x.1 y.1 z.1) rfl
  qwsImp_qwsOne_left x := Prod.ext (wsImp_wsOne_left x.1) rfl
  qwsImp_self_qwsImp x y z := Prod.ext (wsImp_self_wsImp (wsImp x.1 y.1) z.1) rfl
  qwsZero_qwsImp_qwsPos x := Prod.ext (by simp only [wsImp_self_wsImp]) rfl
  qwsPos_qwsZero_qwsImp_eq x :=
    Prod.ext (by dsimp only; rw [wsImp_self_wsImp, WajsbergStarAlgebra.posPart_def]) rfl
  qwsZero_qwsImp_qwsNegPart x := Prod.ext (by simp only [wsImp_self_wsImp]) rfl
  qwsNegPart_qwsZero_qwsImp_eq x :=
    Prod.ext (by dsimp only; rw [wsImp_self_wsImp, WajsbergStarAlgebra.negPart_def]) rfl
  qwsImp_decomp x y := Prod.ext (wsImp_decomp x.1 y.1) rfl
  qwsNeg_qwsImp x y := Prod.ext (wsNeg_wsImp x.1 y.1) wsNeg_wsZero
  qwsNeg_qwsNeg x := Prod.ext (wsNeg_wsNeg x.1) (wsNeg_wsNeg x.2)
  qwsPos_qwsImp_qwsNeg x y := Prod.ext (posPart_wsImp_wsNeg x.1 y.1) rfl
  qwsSup_comm' x y := Prod.ext (wsSup_comm x.1 y.1) rfl
  qwsSup_assoc' x y z := Prod.ext (wsSup_assoc x.1 y.1 z.1) rfl
  qwsImp_qwsSup' x y z := Prod.ext (wsImp_wsSup x.1 y.1 z.1) rfl

section CartesianSquareQWSAPI
variable (x y : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1)

@[simp] theorem cartesianSquareQWS_qwsImp :
    @qwsImp _ cartesianSquareQWS x y = (wsImp x.1 y.1, wsZero) := by rfl

/-- First coordinate of implication in `cartesianSquareQWS`: `min(1, max(-1, c - a))`. -/
theorem cartesianSquareQWS_qwsImp_fst_val :
    (@qwsImp _ cartesianSquareQWS x y).1.val = min 1 (max (-1) (y.1.val - x.1.val)) := by
  rw [cartesianSquareQWS_qwsImp]
  exact max_min_eq_min_max_real (y.1.val - x.1.val)

/-- Second coordinate of implication in `cartesianSquareQWS` vanishes identically. -/
theorem cartesianSquareQWS_qwsImp_snd_val :
    (@qwsImp _ cartesianSquareQWS x y).2.val = 0 := by
  rw [cartesianSquareQWS_qwsImp]
  exact StandardWajsbergStar.val_wsZero

@[simp] theorem cartesianSquareQWS_qwsNeg :
    @qwsNeg _ cartesianSquareQWS x = (wsNeg x.1, wsNeg x.2) := by rfl

@[simp] theorem cartesianSquareQWS_qwsPos :
    @qwsPos _ cartesianSquareQWS x = (WajsbergStarAlgebra.posPart x.1, x.2) := by rfl

/-- First real coordinate of positive part in `cartesianSquareQWS`: `max 0 a`. -/
theorem cartesianSquareQWS_qwsPos_fst_val :
    ((@qwsPos _ cartesianSquareQWS x).1 : ℝ) = max 0 (x.1 : ℝ) := by
  rw [cartesianSquareQWS_qwsPos, StandardWajsbergStar.val_posPart]

/-- Second real coordinate of positive part in `cartesianSquareQWS`: `b`. -/
theorem cartesianSquareQWS_qwsPos_snd_val :
    ((@qwsPos _ cartesianSquareQWS x).2 : ℝ) = (x.2 : ℝ) := by rfl

@[simp] theorem cartesianSquareQWS_qwsNegPart :
    @qwsNegPart _ cartesianSquareQWS x = (WajsbergStarAlgebra.negPart x.1, x.2) := by rfl

/-- First real coordinate of negative part in `cartesianSquareQWS`: `min 0 a`. -/
theorem cartesianSquareQWS_qwsNegPart_fst_val :
    ((@qwsNegPart _ cartesianSquareQWS x).1 : ℝ) = min 0 (x.1 : ℝ) := by
  rw [cartesianSquareQWS_qwsNegPart, StandardWajsbergStar.val_negPart]

/-- Second real coordinate of negative part in `cartesianSquareQWS`: `b`. -/
theorem cartesianSquareQWS_qwsNegPart_snd_val :
    ((@qwsNegPart _ cartesianSquareQWS x).2 : ℝ) = (x.2 : ℝ) := by rfl

@[simp] theorem cartesianSquareQWS_qwsOne :
    @qwsOne _ cartesianSquareQWS = (wsOne, wsZero) := by rfl

@[simp] theorem cartesianSquareQWS_qwsZero :
    @qwsZero _ cartesianSquareQWS = (wsZero, wsZero) := by
  let _ := cartesianSquareQWS
  rw [qwsZero_def, cartesianSquareQWS_qwsOne, cartesianSquareQWS_qwsImp, wsImp_self]

@[simp] theorem cartesianSquareQWS_qwsSup :
    @qwsSup _ cartesianSquareQWS x y = (wsSup x.1 y.1, wsZero) := by rfl

@[simp] theorem cartesianSquareQWS_qwsInf :
    @qwsInf _ cartesianSquareQWS x y = (wsNeg (wsSup (wsNeg x.1) (wsNeg y.1)), wsZero) := by
  let _ := cartesianSquareQWS
  rw [qwsInf_def, cartesianSquareQWS_qwsNeg, cartesianSquareQWS_qwsNeg,
    cartesianSquareQWS_qwsSup, cartesianSquareQWS_qwsNeg]
  exact Prod.ext rfl wsNeg_wsZero

/-- In `cartesianSquareQWS`, the natural quasi-order compares first coordinates only. -/
@[simp] theorem cartesianSquareQWS_qwsLe_iff {x y : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1} :
    @qwsLe _ cartesianSquareQWS x y ↔ x.1 ≤ y.1 := by
  let _ := cartesianSquareQWS
  rw [qwsLe_def, cartesianSquareQWS_qwsSup, cartesianSquareQWS_qwsZero,
    cartesianSquareQWS_qwsImp, Prod.mk.injEq]
  simp only [and_true, wsZero_wsImp, ← wsLe_def, StandardWajsbergStar.wsLe_iff_le,
    Subtype.coe_le_coe]

/-- An element of `cartesianSquareQWS` is regular if and only if its second coordinate is `0`. -/
@[simp] theorem isRegular_cartesianSquareQWS_iff {x : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1} :
    @QuasiWajsbergStarAlgebra.IsRegular _ cartesianSquareQWS x ↔ (x.2 : ℝ) = 0 := by
  let _ := cartesianSquareQWS
  rw [QuasiWajsbergStarAlgebra.isRegular_def, cartesianSquareQWS_qwsZero,
    cartesianSquareQWS_qwsImp, Prod.ext_iff]
  simp only [wsZero_wsImp, true_and, Subtype.ext_iff, StandardWajsbergStar.val_wsZero, eq_comm]

/-- `cartesianSquareQWS` is not a regular quasi-Wajsberg* algebra (`⟨0, 1⟩` is non-regular). -/
theorem not_isRegularAlgebra_cartesianSquareQWS :
    ¬ @QuasiWajsbergStarAlgebra.IsRegularAlgebra _ cartesianSquareQWS := by
  intro h
  have h01 := (isRegular_cartesianSquareQWS_iff (x := (wsZero, wsOne))).mp (h (wsZero, wsOne))
  rw [StandardWajsbergStar.val_wsOne] at h01
  exact one_ne_zero h01

/-- `cartesianSquareQWS` is not flat (`0 = ⟨0, 0⟩ ≠ ⟨1, 0⟩ = 1`). -/
theorem not_isFlat_cartesianSquareQWS :
    ¬ @QuasiWajsbergStarAlgebra.IsFlat _ cartesianSquareQWS := by
  let _ := cartesianSquareQWS
  rw [QuasiWajsbergStarAlgebra.isFlat_def]
  intro h
  have hv := congrArg (fun p : StandardWajsbergStar × StandardWajsbergStar ↦ (p.1 : ℝ)) h
  rw [cartesianSquareQWS_qwsZero, cartesianSquareQWS_qwsOne, StandardWajsbergStar.val_wsZero,
    StandardWajsbergStar.val_wsOne] at hv
  exact zero_ne_one hv

end CartesianSquareQWSAPI

/-! ### MV*-Algebra Subtraction `y ⊖ x` and Filters -/

section MVStarFilter
variable {B : Type*} [MVStarAlgebra B]

/-- Truncated MV*-subtraction `y ⊖ x := y ⊕ (-x)`. -/
def msSub (y x : B) : B := msAdd y (msNeg x)

theorem msSub_def (y x : B) : msSub y x = msAdd y (msNeg x) := by rfl

@[simp] theorem msSub_self (x : B) : msSub x x = msZero := by
  rw [msSub_def, msAdd_neg_self]

@[simp] theorem msSub_msZero (y : B) : msSub y msZero = y := by
  rw [msSub_def, msNeg_msZero, msAdd_zero]

@[simp] theorem msZero_msSub (x : B) : msSub msZero x = msNeg x := by
  rw [msSub_def, msZero_msAdd]

/-- Negating an MV*-difference swaps its arguments: `-(y ⊖ x) = x ⊖ y`. -/
theorem msNeg_msSub (y x : B) : msNeg (msSub y x) = msSub x y := by
  rw [msSub_def, msSub_def, msNeg_msAdd, msNeg_msNeg, msAdd_comm]

/-- A subset `F` of an MV*-algebra `B` is a *filter* if:
- `(F1)` `B⁺ = {x⁺ : x ∈ B} ⊆ F`,
- `(F2)` `x ∈ F` and `y ⊖ x ∈ F` imply `y ∈ F`, and
- `(F3)` `x ⊕ y ∈ F` implies `(x ⊕ t) ⊕ (y ⊖ t) ∈ F` for every `t ∈ B`. -/
def IsMVStarFilter (F : Set B) : Prop :=
  (Set.range (MVStarAlgebra.posPart : B → B) ⊆ F) ∧
    (∀ ⦃x y : B⦄, x ∈ F → msSub y x ∈ F → y ∈ F) ∧
    (∀ ⦃x y : B⦄ (t : B), msAdd x y ∈ F → msAdd (msAdd x t) (msSub y t) ∈ F)

theorem isMVStarFilter_def (F : Set B) :
    IsMVStarFilter F = ((Set.range (MVStarAlgebra.posPart : B → B) ⊆ F) ∧
      (∀ ⦃x y : B⦄, x ∈ F → msSub y x ∈ F → y ∈ F) ∧
      (∀ ⦃x y : B⦄ (t : B), msAdd x y ∈ F → msAdd (msAdd x t) (msSub y t) ∈ F)) := by rfl

@[simp] theorem isMVStarFilter_iff (F : Set B) :
    IsMVStarFilter F ↔ (Set.range (MVStarAlgebra.posPart : B → B) ⊆ F) ∧
      (∀ ⦃x y : B⦄, x ∈ F → msSub y x ∈ F → y ∈ F) ∧
      (∀ ⦃x y : B⦄ (t : B), msAdd x y ∈ F → msAdd (msAdd x t) (msSub y t) ∈ F) := by rfl

/-- Condition `(F1)`: every positive part `x⁺` belongs to an MV*-filter `F`. -/
theorem IsMVStarFilter.posPart_mem {F : Set B} (hF : IsMVStarFilter F) (x : B) :
    MVStarAlgebra.posPart x ∈ F :=
  hF.1 ⟨x, rfl⟩

/-- Every MV*-filter contains `0`. -/
theorem IsMVStarFilter.zero_mem {F : Set B} (hF : IsMVStarFilter F) : msZero ∈ F := by
  simpa only [MVStarAlgebra.posPart_zero] using hF.posPart_mem msZero

/-- Every MV*-filter contains `1`. -/
theorem IsMVStarFilter.one_mem {F : Set B} (hF : IsMVStarFilter F) : msOne ∈ F := by
  simpa only [MVStarAlgebra.posPart_one] using hF.posPart_mem msOne

/-- Condition `(F2)`: detachment under `msSub` (`x ∈ F` and `y ⊖ x ∈ F` imply `y ∈ F`). -/
theorem IsMVStarFilter.of_msSub {F : Set B} (hF : IsMVStarFilter F) {x y : B} (hx : x ∈ F)
    (hyx : msSub y x ∈ F) : y ∈ F :=
  hF.2.1 hx hyx

/-- Condition `(F3)`: translation invariance of sums in `F` (`x ⊕ y ∈ F` implies
`(x ⊕ t) ⊕ (y ⊖ t) ∈ F`). -/
theorem IsMVStarFilter.add_sub_mem {F : Set B} (hF : IsMVStarFilter F) {x y : B} (t : B)
    (hxy : msAdd x y ∈ F) : msAdd (msAdd x t) (msSub y t) ∈ F :=
  hF.2.2 t hxy

/-- Every MV*-filter is upward closed with respect to `msLe`. -/
theorem IsMVStarFilter.of_msLe {F : Set B} (hF : IsMVStarFilter F) {x y : B} (hx : x ∈ F)
    (hxy : msLe x y) : y ∈ F := by
  have hpos : MVStarAlgebra.posPart (msSub y x) = msSub y x := by
    rw [← zero_msLe_iff_posPart_eq, msSub_def, msAdd_comm, ← msLe_iff_zero_msLe_neg_add]
    exact hxy
  exact hF.of_msSub hx (hpos ▸ hF.posPart_mem (msSub y x))

/-- The positive cone `{x : B | 0 ≤ x}` is the least filter of any MV*-algebra `B`. -/
theorem isMVStarFilter_posSet : IsMVStarFilter {x : B | msLe msZero x} := by
  refine ⟨posSet_eq_range_posPart.symm.subset, fun {x y} hx hyx ↦ ?_, fun {x y} t hxy ↦ ?_⟩
  · have hle : msLe x y := by
      rw [msLe_iff_zero_msLe_neg_add, msAdd_comm, ← msSub_def]
      exact hyx
    exact msLe_trans hx hle
  · have hnx : msLe (msNeg x) y := by
      rw [msLe_iff_zero_msLe_neg_add, msNeg_msNeg]
      exact hxy
    have hm : msLe (msNeg (msAdd x t)) (msSub y t) := by
      rw [msNeg_msAdd, msSub_def]
      exact msAdd_mono hnx (msLe_refl (msNeg t))
    rwa [msLe_iff_zero_msLe_neg_add, msNeg_msNeg] at hm

/-- The empty set is never an MV*-filter (`0 ∈ F` for every filter `F`). -/
theorem not_isMVStarFilter_empty : ¬ IsMVStarFilter (∅ : Set B) := fun hF ↦ hF.zero_mem

end MVStarFilter

/-- In `StandardMVStar = Set.Icc (-1 : ℝ) 1`, the nonnegative interval `[0, 1]`
(`{x : StandardMVStar | 0 ≤ x.1}`) is an MV*-filter. -/
theorem isMVStarFilter_standardNonneg :
    IsMVStarFilter {x : StandardMVStar | (0 : ℝ) ≤ x.1} := by
  have heq : {x : StandardMVStar | (0 : ℝ) ≤ x.1} =
      {x : StandardMVStar | msLe msZero x} := by
    ext x
    simp only [Set.mem_ofPred_eq, StandardMVStar.msLe_iff, StandardMVStar.val_msZero]
  rw [heq]
  exact isMVStarFilter_posSet

end Papers.arxiv_2503_14081
