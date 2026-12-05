module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjan Bellamkonda, Laksh Bharani,
   Harivatsan Selvam, "AbsInf: A Lightweight Object to Represent float('inf') in Dijkstra's
   Algorithm", arXiv:2504.04302, https://arxiv.org/abs/2504.04302. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.WithBot

/-!
# The `AbsInf` Object and CPython Rich-Comparison Operational Semantics

This module formalizes the abstract data type `AbsInf` and its C-extension operational semantics
from Section 2.1 (`main.tex:82-167`) of `arXiv:2504.04302`:
*AbsInf: A Lightweight Object to Represent `float('inf')` in Dijkstra's Algorithm* by Anjan
Bellamkonda, Laksh Bharani, and Harivatsan Selvam.

## Main definitions

* `Papers.arxiv_2504_04302.AbsInfVal`: extended numeric domain consisting of finite values
  `finite x` and the symbolic infinity object `absInf`.
* `Papers.arxiv_2504_04302.RichCmpOp`, `Papers.arxiv_2504_04302.RichCmpRes`: CPython's six
  rich-comparison opcodes (`Py_LT`, `Py_LE`, `Py_EQ`, `Py_NE`, `Py_GT`, `Py_GE`), opcode
  reflection, and three-valued return type (`True`, `False`, `NotImplemented`).
* `Papers.arxiv_2504_04302.absInfRichCompare`: exact model of `AbsInf_richcompare`
  (`main.tex:107-117`).
* `Papers.arxiv_2504_04302.pyCompare`, `Papers.arxiv_2504_04302.pyLt`: CPython binary
  comparison dispatch with reflected fallback.
* `Papers.arxiv_2504_04302.absInfAddLeft`: exact model of `AbsInf_add` (`main.tex:119-123`)
  under CPython's `nb_add(self, other)` calling convention (`return self`).
* `Papers.arxiv_2504_04302.toWithTopEquiv`: canonical bijection `AbsInfVal α ≃ WithTop α`.
* `Papers.arxiv_2504_04302.InfRepr`, `Papers.arxiv_2504_04302.opCoercions`: per-operation
  Python `int`-to-`float` coercion cost for `float('inf')` versus `AbsInf`.

## Main results

* `Papers.arxiv_2504_04302.pyCompare_lt_eq_some_decide`: CPython's `<` dispatch on `AbsInfVal`
  never raises `TypeError` and agrees identically with Mathlib's canonical `WithTop` strict order.
* `Papers.arxiv_2504_04302.pyCompare_gt_absInf_finite`,
  `Papers.arxiv_2504_04302.pyCompare_lt_finite_absInf`,
  `Papers.arxiv_2504_04302.absInfAddLeft_absInf`: formal proofs of Comparison Dominance and
  Addition Neutrality (`main.tex:86-88`).
* `Papers.arxiv_2504_04302.pyCompare_gt_absInf_self`,
  `Papers.arxiv_2504_04302.pyCompare_gt_ne_lt_swap`,
  `Papers.arxiv_2504_04302.absInfAddLeft_finite_absInf`: formal characterization of subtle
  edge cases in the C listing (`AbsInf > AbsInf = True`, `<=`/`>=`/`==` returning
  `NotImplemented`, and non-commutativity of `nb_add` when `AbsInf` is on the right).
* `Papers.arxiv_2504_04302.opCoercions_absInf_le_floatInf`,
  `Papers.arxiv_2504_04302.opCoercions_absInf_lt_floatInf_left`: coercion-elimination theorems
  modeling Section 2.1 Item 3 (`main.tex:89`).
-/

public section

namespace Papers.arxiv_2504_04302

universe u

/-- A value in the extended distance domain of `dijkstra_abs` (`main.tex:98-100, 192-193`):
either a finite numeric value `x : α` or the symbolic infinity object `absInf`. -/
inductive AbsInfVal (α : Type u) where
  /-- A finite numeric value. -/
  | finite (x : α)
  /-- The symbolic infinity object `AbsInf()`. -/
  | absInf
  deriving DecidableEq, Repr

/-- CPython's six rich-comparison opcodes passed to `tp_richcompare` (`main.tex:107-117`). -/
inductive RichCmpOp where
  /-- Strict less-than (`Py_LT`, `<`). -/
  | lt
  /-- Less-than-or-equal (`Py_LE`, `<=`). -/
  | le
  /-- Equality (`Py_EQ`, `==`). -/
  | eq
  /-- Inequality (`Py_NE`, `!=`). -/
  | ne
  /-- Strict greater-than (`Py_GT`, `>`). -/
  | gt
  /-- Greater-than-or-equal (`Py_GE`, `>=`). -/
  | ge
  deriving DecidableEq, Repr

/-- Three-valued result of a CPython `tp_richcompare` implementation (`main.tex:108-117`). -/
inductive RichCmpRes where
  /-- `Py_RETURN_TRUE`. -/
  | retTrue
  /-- `Py_RETURN_FALSE`. -/
  | retFalse
  /-- `Py_RETURN_NOTIMPLEMENTED`. -/
  | notImplemented
  deriving DecidableEq, Repr

/-- CPython's reflected comparison opcode table (`Py_LT ↔ Py_GT`, `Py_LE ↔ Py_GE`,
`Py_EQ ↔ Py_EQ`, `Py_NE ↔ Py_NE`). -/
def RichCmpOp.reflect : RichCmpOp → RichCmpOp
  | .lt => .gt
  | .le => .ge
  | .eq => .eq
  | .ne => .ne
  | .gt => .lt
  | .ge => .le

/-- Reflection of `<` is `>`. -/
@[simp]
theorem RichCmpOp.reflect_lt : RichCmpOp.lt.reflect = .gt := by rfl

/-- Reflection of `<=` is `>=`. -/
@[simp]
theorem RichCmpOp.reflect_le : RichCmpOp.le.reflect = .ge := by rfl

/-- Reflection of `==` is `==`. -/
@[simp]
theorem RichCmpOp.reflect_eq : RichCmpOp.eq.reflect = .eq := by rfl

/-- Reflection of `!=` is `!=`. -/
@[simp]
theorem RichCmpOp.reflect_ne : RichCmpOp.ne.reflect = .ne := by rfl

/-- Reflection of `>` is `<`. -/
@[simp]
theorem RichCmpOp.reflect_gt : RichCmpOp.gt.reflect = .lt := by rfl

/-- Reflection of `>=` is `<=`. -/
@[simp]
theorem RichCmpOp.reflect_ge : RichCmpOp.ge.reflect = .le := by rfl

/-- Opcode reflection is an involution. -/
@[simp]
theorem RichCmpOp.reflect_reflect (op : RichCmpOp) : op.reflect.reflect = op := by
  cases op <;> rfl

/-- Exact model of `AbsInf_richcompare(self, other, op)` from `main.tex:107-117`:
returns `retTrue` on `Py_GT`, `retFalse` on `Py_LT`, and `notImplemented` otherwise,
independently of `other`. -/
def absInfRichCompare : RichCmpOp → RichCmpRes
  | .gt => .retTrue
  | .lt => .retFalse
  | _ => .notImplemented

/-- `AbsInf_richcompare` returns `True` on `Py_GT`. -/
@[simp]
theorem absInfRichCompare_gt : absInfRichCompare .gt = .retTrue := by rfl

/-- `AbsInf_richcompare` returns `False` on `Py_LT`. -/
@[simp]
theorem absInfRichCompare_lt : absInfRichCompare .lt = .retFalse := by rfl

/-- `AbsInf_richcompare` returns `NotImplemented` on `Py_LE`. -/
@[simp]
theorem absInfRichCompare_le : absInfRichCompare .le = .notImplemented := by rfl

/-- `AbsInf_richcompare` returns `NotImplemented` on `Py_GE`. -/
@[simp]
theorem absInfRichCompare_ge : absInfRichCompare .ge = .notImplemented := by rfl

/-- `AbsInf_richcompare` returns `NotImplemented` on `Py_EQ`. -/
@[simp]
theorem absInfRichCompare_eq : absInfRichCompare .eq = .notImplemented := by rfl

/-- `AbsInf_richcompare` returns `NotImplemented` on `Py_NE`. -/
@[simp]
theorem absInfRichCompare_ne : absInfRichCompare .ne = .notImplemented := by rfl

/-- Evaluate a rich-comparison opcode on two finite values in a linearly ordered type. -/
def evalFiniteCmp {α : Type u} [LinearOrder α] (op : RichCmpOp) (a b : α) : Bool :=
  match op with
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)
  | .gt => decide (b < a)
  | .ge => decide (b ≤ a)

/-- Evaluation of `<` on finite values. -/
@[simp]
theorem evalFiniteCmp_lt {α : Type u} [LinearOrder α] (a b : α) :
    evalFiniteCmp .lt a b = decide (a < b) := by rfl

/-- Evaluation of `>` on finite values. -/
@[simp]
theorem evalFiniteCmp_gt {α : Type u} [LinearOrder α] (a b : α) :
    evalFiniteCmp .gt a b = decide (b < a) := by rfl

/-- Interpret a `RichCmpRes` as `Option Bool` (`none` represents `NotImplemented`). -/
def RichCmpRes.toOptionBool : RichCmpRes → Option Bool
  | .retTrue => some true
  | .retFalse => some false
  | .notImplemented => none

/-- `retTrue` converts to `some true`. -/
@[simp]
theorem RichCmpRes.toOptionBool_retTrue : RichCmpRes.retTrue.toOptionBool = some true := by rfl

/-- `retFalse` converts to `some false`. -/
@[simp]
theorem RichCmpRes.toOptionBool_retFalse : RichCmpRes.retFalse.toOptionBool = some false := by rfl

/-- `notImplemented` converts to `none`. -/
@[simp]
theorem RichCmpRes.toOptionBool_notImplemented :
    RichCmpRes.notImplemented.toOptionBool = none := by rfl

/-- Parameterized CPython binary comparison dispatch (`do_richcompare`) for an arbitrary
C-level `AbsInf` comparison handler `cmp : RichCmpOp → AbsInfVal α → RichCmpRes` (matching
`AbsInf_richcompare(self, other, op)`).

* On `(finite a, finite b)`, numeric comparison succeeds directly.
* On `(absInf, y)`, `cmp op y` is tried first; if it returns `notImplemented` and `y = absInf`,
  CPython tries the reflected call `cmp op.reflect .absInf`.
* On `(finite a, absInf)`, numeric comparison returns `NotImplemented`, so CPython falls back to
  the reflected call `cmp op.reflect (.finite a)`.

Returning `none` indicates that both operands returned `NotImplemented` (which raises `TypeError`
for `<, <=, >, >=` and falls back to object identity for `==, !=`). -/
def pyCompareWith {α : Type u} [LinearOrder α]
    (cmp : RichCmpOp → AbsInfVal α → RichCmpRes) (op : RichCmpOp) :
    AbsInfVal α → AbsInfVal α → Option Bool
  | .finite a, .finite b => some (evalFiniteCmp op a b)
  | .finite a, .absInf => (cmp op.reflect (.finite a)).toOptionBool
  | .absInf, .finite b => (cmp op (.finite b)).toOptionBool
  | .absInf, .absInf =>
    match (cmp op .absInf).toOptionBool with
    | some r => some r
    | none => (cmp op.reflect .absInf).toOptionBool

/-- CPython binary comparison dispatch using the paper's `AbsInf_richcompare` (`main.tex:107-117`).
-/
def pyCompare {α : Type u} [LinearOrder α] (op : RichCmpOp) (x y : AbsInfVal α) :
    Option Bool :=
  pyCompareWith (fun o _ ↦ absInfRichCompare o) op x y

/-- `pyCompare` on two finite values delegates directly to numeric comparison. -/
@[simp]
theorem pyCompare_finite_finite {α : Type u} [LinearOrder α] (op : RichCmpOp) (a b : α) :
    pyCompare op (.finite a) (.finite b) = some (evalFiniteCmp op a b) := by rfl

/-- `pyCompare` on `(finite a, absInf)` reflects to `absInfRichCompare op.reflect`. -/
@[simp]
theorem pyCompare_finite_absInf {α : Type u} [LinearOrder α] (op : RichCmpOp) (a : α) :
    pyCompare op (.finite a) .absInf = (absInfRichCompare op.reflect).toOptionBool := by rfl

/-- `pyCompare` on `(absInf, finite b)` calls `absInfRichCompare op`. -/
@[simp]
theorem pyCompare_absInf_finite {α : Type u} [LinearOrder α] (op : RichCmpOp) (b : α) :
    pyCompare op .absInf (.finite b) = (absInfRichCompare op).toOptionBool := by rfl

/-- `pyCompare` on `(absInf, absInf)` tries `absInfRichCompare op`, then its reflection. -/
@[simp]
theorem pyCompare_absInf_absInf {α : Type u} [LinearOrder α] (op : RichCmpOp) :
    pyCompare (α := α) op .absInf .absInf =
      match (absInfRichCompare op).toOptionBool with
      | some r => some r
      | none => (absInfRichCompare op.reflect).toOptionBool := by rfl

/-- Totalized Boolean strict-less-than operator induced by `pyCompareWith cmp .lt` (returning
`false` if `NotImplemented` occurs). -/
def pyLtWith {α : Type u} [LinearOrder α]
    (cmp : RichCmpOp → AbsInfVal α → RichCmpRes) (x y : AbsInfVal α) : Bool :=
  (pyCompareWith cmp .lt x y).getD false

/-- Boolean strict-less-than operator induced by the paper's `AbsInf_richcompare`. -/
def pyLt {α : Type u} [LinearOrder α] (x y : AbsInfVal α) : Bool :=
  (pyCompare .lt x y).getD false

/-- Canonical map from `AbsInfVal α` to Mathlib's `WithTop α`. -/
def toWithTop {α : Type u} : AbsInfVal α → WithTop α
  | .finite x => (x : WithTop α)
  | .absInf => ⊤

/-- Inverse map from Mathlib's `WithTop α` to `AbsInfVal α`. -/
def ofWithTop {α : Type u} : WithTop α → AbsInfVal α
  | some x => .finite x
  | none => .absInf

/-- `toWithTop` sends `finite x` to `(x : WithTop α)`. -/
@[simp]
theorem toWithTop_finite {α : Type u} (x : α) : toWithTop (.finite x) = (x : WithTop α) := by rfl

/-- `toWithTop` sends `absInf` to `⊤`. -/
@[simp]
theorem toWithTop_absInf {α : Type u} : toWithTop (α := α) .absInf = ⊤ := by rfl

/-- `ofWithTop` sends `(x : WithTop α)` to `finite x`. -/
@[simp]
theorem ofWithTop_coe {α : Type u} (x : α) : ofWithTop (x : WithTop α) = .finite x := by rfl

/-- `ofWithTop` sends `⊤` to `absInf`. -/
@[simp]
theorem ofWithTop_top {α : Type u} : ofWithTop (⊤ : WithTop α) = .absInf := by rfl

/-- `ofWithTop` is a left inverse to `toWithTop`. -/
@[simp]
theorem ofWithTop_toWithTop {α : Type u} (x : AbsInfVal α) : ofWithTop (toWithTop x) = x := by
  cases x <;> rfl

/-- `toWithTop` is a left inverse to `ofWithTop`. -/
@[simp]
theorem toWithTop_ofWithTop {α : Type u} (x : WithTop α) : toWithTop (ofWithTop x) = x := by
  cases x <;> rfl

/-- Canonical equivalence between `AbsInfVal α` and Mathlib's `WithTop α`. -/
def toWithTopEquiv {α : Type u} : AbsInfVal α ≃ WithTop α where
  toFun := toWithTop
  invFun := ofWithTop
  left_inv := ofWithTop_toWithTop
  right_inv := toWithTop_ofWithTop

/-- `toWithTop` is injective. -/
theorem toWithTop_injective {α : Type u} : Function.Injective (toWithTop (α := α)) :=
  toWithTopEquiv.injective

/-- **Specification Property 1 (Comparison Dominance, `main.tex:87`)**: `AbsInf > x` always
evaluates to `True` for every finite numeric value `x`. -/
theorem pyCompare_gt_absInf_finite {α : Type u} [LinearOrder α] (x : α) :
    pyCompare .gt .absInf (.finite x) = some true := by rfl

/-- **Comparison Dominance (reflected `<`, `main.tex:66, 87`)**: `x < AbsInf` evaluates to `True`
for every finite numeric value `x` via CPython's reflected `AbsInf > x` dispatch. -/
theorem pyCompare_lt_finite_absInf {α : Type u} [LinearOrder α] (x : α) :
    pyCompare .lt (.finite x) .absInf = some true := by rfl

/-- **Comparison Dominance (`AbsInf < x`, `main.tex:112-113`)**: `AbsInf < x` evaluates to
`False` for every finite numeric value `x`. -/
theorem pyCompare_lt_absInf_finite {α : Type u} [LinearOrder α] (x : α) :
    pyCompare .lt .absInf (.finite x) = some false := by rfl

/-- **Comparison Dominance (`x > AbsInf`)**: `x > AbsInf` evaluates to `False` for every finite
numeric value `x` via CPython's reflected `AbsInf < x` dispatch. -/
theorem pyCompare_gt_finite_absInf {α : Type u} [LinearOrder α] (x : α) :
    pyCompare .gt (.finite x) .absInf = some false := by rfl

/-- `AbsInf < AbsInf` evaluates to `False`, preserving irreflexivity of `<`. -/
theorem pyCompare_lt_absInf_self {α : Type u} [LinearOrder α] :
    pyCompare (α := α) .lt .absInf .absInf = some false := by rfl

/-- **Exact `<`-Equivalence with `WithTop` (`main.tex:84-90, 107-117`)**: For all values
`x, y : AbsInfVal α`, CPython's `<` comparison using `AbsInf_richcompare` never returns
`NotImplemented` and agrees identically with Mathlib's strict order `<` on `WithTop α`. -/
theorem pyCompare_lt_eq_some_decide {α : Type u} [LinearOrder α] (x y : AbsInfVal α) :
    pyCompare .lt x y = some (decide (toWithTop x < toWithTop y)) := by
  cases x with
  | finite a =>
    cases y with
    | finite b =>
      simp only [pyCompare_finite_finite, evalFiniteCmp_lt, toWithTop_finite, WithTop.coe_lt_coe]
    | absInf =>
      simp only [pyCompare_finite_absInf, RichCmpOp.reflect_lt, absInfRichCompare_gt,
        RichCmpRes.toOptionBool_retTrue, toWithTop_finite, toWithTop_absInf, WithTop.coe_lt_top,
        decide_true]
  | absInf =>
    cases y with
    | finite b =>
      simp only [pyCompare_absInf_finite, absInfRichCompare_lt, RichCmpRes.toOptionBool_retFalse,
        toWithTop_absInf, toWithTop_finite, not_top_lt, decide_false]
    | absInf =>
      simp only [pyCompare_lt_absInf_self, toWithTop_absInf, lt_self_iff_false, decide_false]

/-- The Boolean `<` operator `pyLt` agrees identically with `<` on `WithTop α`. -/
theorem pyLt_eq_decide_toWithTop {α : Type u} [LinearOrder α] (x y : AbsInfVal α) :
    pyLt x y = decide (toWithTop x < toWithTop y) := by
  simp only [pyLt, pyCompare_lt_eq_some_decide, Option.getD_some]

/-- `pyLt x y = true` if and only if `toWithTop x < toWithTop y`. -/
theorem pyLt_eq_true_iff {α : Type u} [LinearOrder α] (x y : AbsInfVal α) :
    pyLt x y = true ↔ toWithTop x < toWithTop y := by
  rw [pyLt_eq_decide_toWithTop, decide_eq_true_eq]

/-- `pyLt` on two finite values agrees with `decide (a < b)`. -/
@[simp]
theorem pyLt_finite_finite {α : Type u} [LinearOrder α] (a b : α) :
    pyLt (.finite a) (.finite b) = decide (a < b) := by
  simp only [pyLt_eq_decide_toWithTop, toWithTop_finite, WithTop.coe_lt_coe]

/-- `pyLt` evaluates `finite a < absInf` to `true`. -/
@[simp]
theorem pyLt_finite_absInf {α : Type u} [LinearOrder α] (a : α) :
    pyLt (.finite a) .absInf = true := by
  simp only [pyLt_eq_decide_toWithTop, toWithTop_finite, toWithTop_absInf, WithTop.coe_lt_top,
    decide_true]

/-- `pyLt` evaluates `absInf < finite b` to `false`. -/
@[simp]
theorem pyLt_absInf_finite {α : Type u} [LinearOrder α] (b : α) :
    pyLt .absInf (.finite b) = false := by
  simp only [pyLt_eq_decide_toWithTop, toWithTop_absInf, toWithTop_finite, not_top_lt,
    decide_false]

/-- `pyLt` evaluates `absInf < absInf` to `false`. -/
@[simp]
theorem pyLt_absInf_absInf {α : Type u} [LinearOrder α] :
    pyLt (α := α) .absInf .absInf = false := by
  simp only [pyLt_eq_decide_toWithTop, toWithTop_absInf, lt_self_iff_false, decide_false]

/-- **Formalization Note (`main.tex:107-117`)**: In the C listing `AbsInf_richcompare`, the
`Py_GT` branch unconditionally executes `Py_RETURN_TRUE` without inspecting `other`. Consequently,
`AbsInf() > AbsInf()` evaluates to `True`, violating irreflexivity of `>`. -/
theorem pyCompare_gt_absInf_self {α : Type u} [LinearOrder α] :
    pyCompare (α := α) .gt .absInf .absInf = some true := by rfl

/-- **Formalization Note (`main.tex:107-117`)**: `AbsInf_richcompare` violates `<`/`>` duality
at `(AbsInf, AbsInf)`: `AbsInf > AbsInf` is `True` whereas `AbsInf < AbsInf` is `False`. -/
theorem pyCompare_gt_ne_lt_swap {α : Type u} [LinearOrder α] :
    pyCompare (α := α) .gt .absInf .absInf ≠ pyCompare (α := α) .lt .absInf .absInf := by
  rw [pyCompare_gt_absInf_self, pyCompare_lt_absInf_self]
  decide

/-- **Formalization Note (`main.tex:114-115`)**: `AbsInf_richcompare` returns `NotImplemented`
for `Py_LE`, so `<=` is undefined (`none`, raising `TypeError` in CPython) whenever either
operand is `AbsInf`. -/
theorem pyCompare_le_absInf_left {α : Type u} [LinearOrder α] (y : AbsInfVal α) :
    pyCompare .le .absInf y = none := by
  cases y <;> rfl

/-- `<=` is undefined (`none`) when `AbsInf` is on the right. -/
theorem pyCompare_le_absInf_right {α : Type u} [LinearOrder α] (x : AbsInfVal α) :
    pyCompare .le x .absInf = none := by
  cases x <;> rfl

/-- `>=` is undefined (`none`, raising `TypeError` in CPython) when `AbsInf` is on the left. -/
theorem pyCompare_ge_absInf_left {α : Type u} [LinearOrder α] (y : AbsInfVal α) :
    pyCompare .ge .absInf y = none := by
  cases y <;> rfl

/-- `>=` is undefined (`none`, raising `TypeError` in CPython) when `AbsInf` is on the right. -/
theorem pyCompare_ge_absInf_right {α : Type u} [LinearOrder α] (x : AbsInfVal α) :
    pyCompare .ge x .absInf = none := by
  cases x <;> rfl

/-- `==` returns `NotImplemented` (`none`, falling back to pointer identity in CPython) whenever
either operand is `AbsInf`. -/
theorem pyCompare_eq_absInf_left {α : Type u} [LinearOrder α] (y : AbsInfVal α) :
    pyCompare .eq .absInf y = none := by
  cases y <;> rfl

/-- `!=` returns `NotImplemented` (`none`, falling back to pointer non-identity in CPython)
whenever either operand is `AbsInf`. -/
theorem pyCompare_ne_absInf_left {α : Type u} [LinearOrder α] (y : AbsInfVal α) :
    pyCompare .ne .absInf y = none := by
  cases y <;> rfl

/-- Exact characterization of when an arbitrary C rich-comparison handler `cmp` yields the same
CPython `<` dispatch as `WithTop`: it must return `retTrue` on `(.gt, finite a)`, `retFalse` on
`(.lt, finite b)`, and `retFalse` on `(.lt, absInf)`. No constraint is imposed on `(.gt, absInf)`
or on `le`/`ge`/`eq`/`ne`. -/
def IsValidAbsInfLtCmp {α : Type u} (cmp : RichCmpOp → AbsInfVal α → RichCmpRes) : Prop :=
  (∀ a : α, cmp .gt (.finite a) = .retTrue) ∧
  (∀ b : α, cmp .lt (.finite b) = .retFalse) ∧
  cmp .lt .absInf = .retFalse

/-- The paper's `AbsInf_richcompare` satisfies `IsValidAbsInfLtCmp`. -/
theorem isValidAbsInfLtCmp_paper {α : Type u} :
    IsValidAbsInfLtCmp (fun (o : RichCmpOp) (_ : AbsInfVal α) ↦ absInfRichCompare o) :=
  ⟨fun _ ↦ by rfl, fun _ ↦ by rfl, by rfl⟩

/-- Any C rich-comparison handler satisfying `IsValidAbsInfLtCmp` produces the exact `WithTop`
strict order under CPython `<` dispatch, regardless of its behavior on `AbsInf > AbsInf`,
`<=`, `>=`, `==`, or `!=`. -/
theorem pyCompareWith_lt_eq_some_decide {α : Type u} [LinearOrder α]
    {cmp : RichCmpOp → AbsInfVal α → RichCmpRes} (hcmp : IsValidAbsInfLtCmp cmp)
    (x y : AbsInfVal α) :
    pyCompareWith cmp .lt x y = some (decide (toWithTop x < toWithTop y)) := by
  rcases hcmp with ⟨hgt, hlt_fin, hlt_inf⟩
  cases x with
  | finite a =>
    cases y with
    | finite b =>
      simp only [pyCompareWith, evalFiniteCmp_lt, toWithTop_finite, WithTop.coe_lt_coe]
    | absInf =>
      simp only [pyCompareWith, RichCmpOp.reflect_lt, hgt a, RichCmpRes.toOptionBool_retTrue,
        toWithTop_finite, toWithTop_absInf, WithTop.coe_lt_top, decide_true]
  | absInf =>
    cases y with
    | finite b =>
      simp only [pyCompareWith, hlt_fin b, RichCmpRes.toOptionBool_retFalse, toWithTop_absInf,
        toWithTop_finite, not_top_lt, decide_false]
    | absInf =>
      simp only [pyCompareWith, hlt_inf, RichCmpRes.toOptionBool_retFalse, toWithTop_absInf,
        lt_self_iff_false, decide_false]

/-- Corollary: `pyLtWith cmp` coincides with `pyLt` for every valid handler `cmp`. -/
theorem pyLtWith_eq_pyLt {α : Type u} [LinearOrder α]
    {cmp : RichCmpOp → AbsInfVal α → RichCmpRes} (hcmp : IsValidAbsInfLtCmp cmp)
    (x y : AbsInfVal α) :
    pyLtWith cmp x y = pyLt x y := by
  simp only [pyLtWith, pyCompareWith_lt_eq_some_decide hcmp, Option.getD_some,
    pyLt_eq_decide_toWithTop]

/-- Exact model of `AbsInf_add(self, other)` from `main.tex:119-123` under CPython's
`PyNumberMethods.nb_add` calling convention (`binary_op1` passes `(v, w)` in left-to-right order
even on fallback, and `AbsInf_add` executes `Py_INCREF(self); return self;`). -/
def absInfAddLeft {α : Type u} [Add α] : AbsInfVal α → AbsInfVal α → AbsInfVal α
  | .finite a, .finite b => .finite (a + b)
  | .absInf, _ => .absInf
  | .finite a, .absInf => .finite a

/-- `absInfAddLeft` adds two finite values directly. -/
@[simp]
theorem absInfAddLeft_finite_finite {α : Type u} [Add α] (a b : α) :
    absInfAddLeft (.finite a) (.finite b) = .finite (a + b) := by rfl

/-- **Specification Property 2 (Left-Addition Neutrality, `main.tex:88, 119-123`)**:
`AbsInf + x` always returns `AbsInf`. -/
@[simp]
theorem absInfAddLeft_absInf {α : Type u} [Add α] (y : AbsInfVal α) :
    absInfAddLeft .absInf y = .absInf := by rfl

/-- **Formalization Note (`main.tex:119-123`)**: Because CPython's C-level `nb_add` slot receives
`(v, w)` in original operand order without swapping, `return self` on `finite a + AbsInf` returns
`finite a` rather than `AbsInf`. -/
theorem absInfAddLeft_finite_absInf {α : Type u} [Add α] (a : α) :
    absInfAddLeft (.finite a) .absInf = .finite a := by rfl

/-- When the right-hand operand is finite (as in `distances[current] + weight` at `main.tex:198`),
`absInfAddLeft` commutes with `toWithTop` and agrees identically with Mathlib's `WithTop`
addition. -/
theorem toWithTop_absInfAddLeft_finite {α : Type u} [Add α] (x : AbsInfVal α) (w : α) :
    toWithTop (absInfAddLeft x (.finite w)) = toWithTop x + (w : WithTop α) := by
  cases x with
  | finite a =>
    simp only [absInfAddLeft_finite_finite, toWithTop_finite, WithTop.coe_add]
  | absInf =>
    simp only [absInfAddLeft_absInf, toWithTop_absInf, WithTop.top_add]

/-- Representation choice for positive infinity in Dijkstra's algorithm (`main.tex:174-203`). -/
inductive InfRepr where
  /-- Python's built-in IEEE-754 `float('inf')`. -/
  | floatInf
  /-- The custom C-extension object `AbsInf()`. -/
  | absInf
  deriving DecidableEq, Repr

/-- Number of Python `int`-to-`float` coercions incurred by a single binary comparison or addition
(`main.tex:66, 89`): under `floatInf`, mixed finite/infinity operations promote the finite integer
to `float` (`1` coercion); under `absInf`, `AbsInf_richcompare` and `AbsInf_add` bypass float
coercion entirely (`0` coercions). -/
def opCoercions {α : Type u} : InfRepr → AbsInfVal α → AbsInfVal α → ℕ
  | .floatInf, .finite _, .absInf => 1
  | .floatInf, .absInf, .finite _ => 1
  | .floatInf, .finite _, .finite _ => 0
  | .floatInf, .absInf, .absInf => 0
  | .absInf, _, _ => 0

/-- Under `InfRepr.absInf`, every operation incurs zero float coercions. -/
@[simp]
theorem opCoercions_absInf {α : Type u} (x y : AbsInfVal α) :
    opCoercions .absInf x y = 0 := by rfl

/-- Under `InfRepr.floatInf`, pairing a finite value with infinity incurs `1` float coercion. -/
@[simp]
theorem opCoercions_floatInf_finite_absInf {α : Type u} (a : α) :
    opCoercions .floatInf (.finite a) .absInf = 1 := by rfl

/-- Under `InfRepr.floatInf`, pairing infinity with a finite value incurs `1` float coercion. -/
@[simp]
theorem opCoercions_floatInf_absInf_finite {α : Type u} (b : α) :
    opCoercions .floatInf .absInf (.finite b) = 1 := by rfl

/-- Under `InfRepr.floatInf`, pairing two finite values incurs `0` float coercions. -/
@[simp]
theorem opCoercions_floatInf_finite_finite {α : Type u} (a b : α) :
    opCoercions .floatInf (.finite a) (.finite b) = 0 := by rfl

/-- Under `InfRepr.floatInf`, pairing two infinities incurs `0` float coercions. -/
@[simp]
theorem opCoercions_floatInf_absInf_absInf {α : Type u} :
    opCoercions (α := α) .floatInf .absInf .absInf = 0 := by rfl

/-- **Specification Property 3 (Coercion Elimination, `main.tex:89`)**: Every `AbsInf` operation
incurs no more float coercions than `float('inf')`. -/
theorem opCoercions_absInf_le_floatInf {α : Type u} (x y : AbsInfVal α) :
    opCoercions .absInf x y ≤ opCoercions .floatInf x y :=
  Nat.zero_le _

/-- Strict coercion reduction for a finite value paired with infinity on the right. -/
theorem opCoercions_absInf_lt_floatInf_left {α : Type u} (a : α) :
    opCoercions .absInf (.finite a) .absInf < opCoercions .floatInf (.finite a) .absInf := by
  exact Nat.zero_lt_one

/-- Strict coercion reduction for infinity on the left paired with a finite value. -/
theorem opCoercions_absInf_lt_floatInf_right {α : Type u} (b : α) :
    opCoercions .absInf .absInf (.finite b) < opCoercions .floatInf .absInf (.finite b) := by
  exact Nat.zero_lt_one

end Papers.arxiv_2504_04302

end
