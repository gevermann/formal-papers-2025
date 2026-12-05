module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Chtioui, M. Elhamdadi, S. Mabrouk, and
   A. Makhlouf, "Rota-Baxter type operators on trusses and derived structures", arXiv:2504.19293,
   https://arxiv.org/abs/2504.19293. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Truss.Heap
public import PaperLib.Algebra.NonAssociative.Truss.Absorber
public import PaperLib.Algebra.NonAssociative.Truss.Product

import Mathlib.Tactic.Ring

/-!
# Averaging Operators, Di-Trusses, and Tri-Trusses (`arXiv:2504.19293`, Section 5)

Formalization of Section 5 of T. Chtioui, M. Elhamdadi, S. Mabrouk, and A. Makhlouf,
*Rota-Baxter type operators on trusses and derived structures* (`arXiv:2504.19293`), covering
di-trusses, tri-trusses, left, right, two-sided, and homomorphic averaging operators on trusses,
characterizations via operator graphs in left, right, and medium hemisemi-direct product trusses,
derived di-truss and tri-truss structures induced by averaging and homomorphic averaging operators,
and concrete nontrivial realizations and separation counterexamples on trusses.

## Main declarations

- **Di-trusses**: `IsDiTrussOps`, `isDiTrussOps_def`, `isDiTrussOps_iff`, `DiTruss`,
  `DiTruss.ofIsDiTrussOps`, `DiTruss.isDiTrussOps`, `DiTruss.op`, `DiTruss.ofTruss`.
- **Tri-trusses**: `IsTriTrussOps`, `isTriTrussOps_def`, `isTriTrussOps_iff`, `TriTruss`,
  `TriTruss.ofIsTriTrussOps`, `TriTruss.isTriTrussOps`, `TriTruss.op`, `TriTruss.ofTruss`.
- **Averaging operators**: `IsLeftAveragingOp`, `IsRightAveragingOp`,
  `IsAveragingOp`, `IsHomAveragingOp` (with `_def`, `@[simp, grind =] _iff`, and `id`
  constructors), and bundled `LeftAveragingOp`, `RightAveragingOp`,
  `AveragingOp`, `HomAveragingOp` (`FunLike`, `@[ext]`, `id`, `@[simp]` APIs).
- **Operator-graph characterizations**: `isLeftAveragingOp_iff_graph_subtruss`,
  `isRightAveragingOp_iff_graph_subtruss`, `isHomAveragingOp_iff_graph_subtruss`.
- **Derived di-trusses and tri-trusses**: `IsAveragingOp.isDiTrussOps`,
  `IsAveragingOp.toDiTruss`, `AveragingOp.toDiTruss`,
  `IsHomAveragingOp.isTriTrussOps`, `IsHomAveragingOp.toTriTruss`,
  `HomAveragingOp.toTriTruss`.
- **Concrete realizations and separation witnesses**: `fstProjHomAveragingOp`,
  `fstProjDiTruss`, `fstProjTriTruss`, `fstProjDiTruss_ops_distinct`,
  `fstProjTriTruss_ops_distinct`, `twoMulAveragingOp`, `twoMulDiTruss`,
  `twoMulDiTruss_nontrivial`, `not_isHomAveragingOp_two_mul_int`,
  `doubleLeftZeroRightAveragingOp`, `not_isLeftAveragingOp_double_leftZeroInt`,
  `doubleRightZeroLeftAveragingOp`, `not_isRightAveragingOp_double_rightZeroInt`,
  `isHeapHom_succ_int`, `not_isLeftAveragingOp_succ_int`.

## Source correspondence

`main.tex` (`\label{Sec5}`, lines 1242–1327):
- `\label{diass}`, `\label{axiom3}`–`\label{axiom5}` (lines 1246–1255): `IsDiTrussOps`, `DiTruss`.
- `\label{axiom6}`–`\label{axiom10}` (lines 1256–1266): `IsTriTrussOps`, `TriTruss`.
- `\label{AverDef}`, `\label{RightAverCon}` (lines 1267–1285):
  `IsLeftAveragingOp`, `IsRightAveragingOp`, `IsAveragingOp`,
  `IsHomAveragingOp`, `LeftAveragingOp`, `RightAveragingOp`,
  `AveragingOp`, `HomAveragingOp`.
- Hemisemi-direct product graph characterizations (lines 1286–1302):
  `isLeftAveragingOp_iff_graph_subtruss`, `isRightAveragingOp_iff_graph_subtruss`,
  `isHomAveragingOp_iff_graph_subtruss`.
- `\label{DiProduct}` (lines 1303–1326): `IsAveragingOp.isDiTrussOps`,
  `IsAveragingOp.toDiTruss`, `AveragingOp.toDiTruss`,
  `IsHomAveragingOp.isTriTrussOps`, `IsHomAveragingOp.toTriTruss`,
  `HomAveragingOp.toTriTruss`.

## Formalization Notes

None (in `arXiv:2504.19293`, lines 1288 and 1304–1308 contain minor typographical slips: writing
`(c, y)` for `(c, z)` in the coordinatewise heap formula on `T × T` and switching the carrier letter
between `T` and `A`, neither affecting the mathematical statements).
-/

@[expose] public section

open PaperLib
open scoped AbelianHeap

namespace Papers.arxiv_2504_19293

section DiTrussDefs
/-- Two binary operations `dashv` (`⊣`) and `vdash` (`⊢`) on an abelian heap `T` form **di-truss
operations** (`IsDiTrussOps dashv vdash`) if both are truss multiplications and satisfy
`(x ⊣ y) ⊢ z = x ⊢ (y ⊢ z)`, `(x ⊣ y) ⊣ z = x ⊣ (y ⊢ z)`, and `(x ⊢ y) ⊣ z = x ⊢ (y ⊣ z)`. -/
def IsDiTrussOps {T : Type*} [AbelianHeap T] (dashv vdash : T → T → T) : Prop :=
  IsTrussMul dashv ∧ IsTrussMul vdash ∧ (∀ x y z : T, vdash (dashv x y) z = vdash x (vdash y z)) ∧
    (∀ x y z : T, dashv (dashv x y) z = dashv x (vdash y z)) ∧
    (∀ x y z : T, dashv (vdash x y) z = vdash x (dashv y z))
/-- Definitional unfolding of `IsDiTrussOps`. -/
theorem isDiTrussOps_def {T : Type*} [AbelianHeap T] (dashv vdash : T → T → T) :
    IsDiTrussOps dashv vdash = (IsTrussMul dashv ∧ IsTrussMul vdash ∧
      (∀ x y z : T, vdash (dashv x y) z = vdash x (vdash y z)) ∧
      (∀ x y z : T, dashv (dashv x y) z = dashv x (vdash y z)) ∧
      (∀ x y z : T, dashv (vdash x y) z = vdash x (dashv y z))) := rfl
@[simp, grind =] theorem isDiTrussOps_iff {T : Type*} [AbelianHeap T] (dashv vdash : T → T → T) :
    IsDiTrussOps dashv vdash ↔ IsTrussMul dashv ∧ IsTrussMul vdash ∧
      (∀ x y z : T, vdash (dashv x y) z = vdash x (vdash y z)) ∧
      (∀ x y z : T, dashv (dashv x y) z = dashv x (vdash y z)) ∧
      (∀ x y z : T, dashv (vdash x y) z = vdash x (dashv y z)) := Iff.rfl

namespace IsDiTrussOps
variable {T : Type*} [AbelianHeap T] {dashv vdash : T → T → T}
/-- The operation `dashv` (`⊣`) is a truss multiplication. -/
theorem isTrussMul_dashv (h : IsDiTrussOps dashv vdash) : IsTrussMul dashv := h.1
/-- The operation `vdash` (`⊢`) is a truss multiplication. -/
theorem isTrussMul_vdash (h : IsDiTrussOps dashv vdash) : IsTrussMul vdash := h.2.1
/-- First di-truss identity `(x ⊣ y) ⊢ z = x ⊢ (y ⊢ z)`. -/
theorem vdash_dashv (h : IsDiTrussOps dashv vdash) (x y z : T) :
    vdash (dashv x y) z = vdash x (vdash y z) := h.2.2.1 x y z
/-- Second di-truss identity `(x ⊣ y) ⊣ z = x ⊣ (y ⊢ z)`. -/
theorem dashv_dashv (h : IsDiTrussOps dashv vdash) (x y z : T) :
    dashv (dashv x y) z = dashv x (vdash y z) := h.2.2.2.1 x y z
/-- Third di-truss identity `(x ⊢ y) ⊣ z = x ⊢ (y ⊣ z)`. -/
theorem dashv_vdash (h : IsDiTrussOps dashv vdash) (x y z : T) :
    dashv (vdash x y) z = vdash x (dashv y z) := h.2.2.2.2 x y z
/-- Opposite duality for `IsDiTrussOps`. -/
theorem op (h : IsDiTrussOps dashv vdash) :
    IsDiTrussOps (fun x y : T ↦ vdash y x) (fun x y : T ↦ dashv y x) :=
  ⟨h.2.1.op, h.1.op, fun x y z ↦ (h.dashv_dashv z y x).symm,
    fun x y z ↦ (h.vdash_dashv z y x).symm, fun x y z ↦ (h.dashv_vdash z y x).symm⟩
end IsDiTrussOps

/-- A **di-truss** (`DiTruss T`) on an abelian heap `T` consists of two associative,
bracket-bidistributive operations `dashv` (`⊣`) and `vdash` (`⊢`) satisfying
`(x ⊣ y) ⊢ z = x ⊢ (y ⊢ z)`, `(x ⊣ y) ⊣ z = x ⊣ (y ⊢ z)`, and `(x ⊢ y) ⊣ z = x ⊢ (y ⊣ z)`. -/
@[ext] structure DiTruss (T : Type*) [AbelianHeap T] where
  /-- Left-pointing product `x ⊣ y`. -/ dashv : T → T → T
  /-- Right-pointing product `x ⊢ y`. -/ vdash : T → T → T
  /-- Associativity of `dashv`. -/
  dashv_assoc : ∀ x y z : T, dashv (dashv x y) z = dashv x (dashv y z)
  /-- Left distributivity of `dashv`. -/
  dashv_bracket : ∀ a b c d : T, dashv a ⦃b, c, d⦄ = ⦃dashv a b, dashv a c, dashv a d⦄
  /-- Right distributivity of `dashv`. -/
  bracket_dashv : ∀ a b c d : T, dashv ⦃a, b, c⦄ d = ⦃dashv a d, dashv b d, dashv c d⦄
  /-- Associativity of `vdash`. -/
  vdash_assoc : ∀ x y z : T, vdash (vdash x y) z = vdash x (vdash y z)
  /-- Left distributivity of `vdash`. -/
  vdash_bracket : ∀ a b c d : T, vdash a ⦃b, c, d⦄ = ⦃vdash a b, vdash a c, vdash a d⦄
  /-- Right distributivity of `vdash`. -/
  bracket_vdash : ∀ a b c d : T, vdash ⦃a, b, c⦄ d = ⦃vdash a d, vdash b d, vdash c d⦄
  /-- Di-truss identity `(x ⊣ y) ⊢ z = x ⊢ (y ⊢ z)`. -/
  vdash_dashv : ∀ x y z : T, vdash (dashv x y) z = vdash x (vdash y z)
  /-- Di-truss identity `(x ⊣ y) ⊣ z = x ⊣ (y ⊢ z)`. -/
  dashv_dashv : ∀ x y z : T, dashv (dashv x y) z = dashv x (vdash y z)
  /-- Di-truss identity `(x ⊢ y) ⊣ z = x ⊢ (y ⊣ z)`. -/
  dashv_vdash : ∀ x y z : T, dashv (vdash x y) z = vdash x (dashv y z)

namespace DiTruss
section
variable {T : Type*} [AbelianHeap T]
attribute [local simp, local grind =] dashv_bracket bracket_dashv vdash_bracket bracket_vdash
/-- Construct a bundled `DiTruss T` from `IsDiTrussOps`. -/
def ofIsDiTrussOps (dashv vdash : T → T → T) (h : IsDiTrussOps dashv vdash) : DiTruss T :=
  ⟨dashv, vdash, h.1.mul_assoc, h.1.mul_bracket, h.1.bracket_mul, h.2.1.mul_assoc,
    h.2.1.mul_bracket, h.2.1.bracket_mul, h.vdash_dashv, h.dashv_dashv, h.dashv_vdash⟩
@[simp, grind =] theorem ofIsDiTrussOps_dashv (dashv vdash : T → T → T)
    (h : IsDiTrussOps dashv vdash) (x y : T) :
    (ofIsDiTrussOps dashv vdash h).dashv x y = dashv x y := rfl
@[simp, grind =] theorem ofIsDiTrussOps_vdash (dashv vdash : T → T → T)
    (h : IsDiTrussOps dashv vdash) (x y : T) :
    (ofIsDiTrussOps dashv vdash h).vdash x y = vdash x y := rfl
/-- The operations of any `DiTruss T` satisfy `IsDiTrussOps`. -/
theorem isDiTrussOps (D : DiTruss T) : IsDiTrussOps D.dashv D.vdash :=
  ⟨⟨D.dashv_assoc, D.dashv_bracket, D.bracket_dashv⟩,
    ⟨D.vdash_assoc, D.vdash_bracket, D.bracket_vdash⟩, D.vdash_dashv, D.dashv_dashv, D.dashv_vdash⟩
/-- `dashv` of a `DiTruss` satisfies `IsTrussMul`. -/
theorem isTrussMul_dashv (D : DiTruss T) : IsTrussMul D.dashv := D.isDiTrussOps.1
/-- `vdash` of a `DiTruss` satisfies `IsTrussMul`. -/
theorem isTrussMul_vdash (D : DiTruss T) : IsTrussMul D.vdash := D.isDiTrussOps.2.1
/-- Right product compatibility `x ⊣ (y ⊣ z) = x ⊣ (y ⊢ z)`. -/
theorem dashv_right_eq (D : DiTruss T) (x y z : T) :
    D.dashv x (D.dashv y z) = D.dashv x (D.vdash y z) :=
  (D.dashv_assoc x y z).symm.trans (D.dashv_dashv x y z)
/-- Left product compatibility `(x ⊣ y) ⊢ z = (x ⊢ y) ⊢ z`. -/
theorem vdash_left_eq (D : DiTruss T) (x y z : T) :
    D.vdash (D.dashv x y) z = D.vdash (D.vdash x y) z :=
  (D.vdash_dashv x y z).trans (D.vdash_assoc x y z).symm
/-- Opposite di-truss obtained by reversing arguments and swapping `dashv` and `vdash`. -/
def op (D : DiTruss T) : DiTruss T :=
  ofIsDiTrussOps (fun x y ↦ D.vdash y x) (fun x y ↦ D.dashv y x) D.isDiTrussOps.op
@[simp, grind =] theorem op_dashv (D : DiTruss T) (x y : T) : D.op.dashv x y = D.vdash y x := rfl
@[simp, grind =] theorem op_vdash (D : DiTruss T) (x y : T) : D.op.vdash x y = D.dashv y x := rfl
@[simp, grind =] theorem op_op (D : DiTruss T) : D.op.op = D := by ext <;> rfl
end
/-- Every truss `S` canonically forms a `DiTruss S` with `dashv = vdash = (· * ·)`. -/
def ofTruss (S : Type*) [Truss S] : DiTruss S :=
  ofIsDiTrussOps (· * ·) (· * ·) ⟨Truss.isTrussMul S, Truss.isTrussMul S,
    mul_assoc, mul_assoc, mul_assoc⟩
@[simp, grind =] theorem ofTruss_dashv {S : Type*} [Truss S] (x y : S) :
    (ofTruss S).dashv x y = x * y := rfl
@[simp, grind =] theorem ofTruss_vdash {S : Type*} [Truss S] (x y : S) :
    (ofTruss S).vdash x y = x * y := rfl
end DiTruss
end DiTrussDefs

section TriTrussDefs
/-- Three binary operations `dashv` (`⊣`), `vdash` (`⊢`), and `botOp` (`⊥`) on an abelian heap `T`
form **tri-truss operations** (`IsTriTrussOps dashv vdash botOp`) if `(dashv, vdash)` satisfy
`IsDiTrussOps`, `botOp` is a truss multiplication, and `(x ⊣ y) ⊣ z = x ⊣ (y ⊥ z)`,
`(x ⊥ y) ⊣ z = x ⊥ (y ⊣ z)`, `(x ⊣ y) ⊥ z = x ⊥ (y ⊢ z)`, `(x ⊢ y) ⊥ z = x ⊢ (y ⊥ z)`, and
`(x ⊥ y) ⊢ z = x ⊢ (y ⊢ z)`. -/
def IsTriTrussOps {T : Type*} [AbelianHeap T] (dashv vdash botOp : T → T → T) : Prop :=
  IsDiTrussOps dashv vdash ∧ IsTrussMul botOp ∧
    (∀ x y z : T, dashv (dashv x y) z = dashv x (botOp y z)) ∧
    (∀ x y z : T, dashv (botOp x y) z = botOp x (dashv y z)) ∧
    (∀ x y z : T, botOp (dashv x y) z = botOp x (vdash y z)) ∧
    (∀ x y z : T, botOp (vdash x y) z = vdash x (botOp y z)) ∧
    (∀ x y z : T, vdash (botOp x y) z = vdash x (vdash y z))
/-- Definitional unfolding of `IsTriTrussOps`. -/
theorem isTriTrussOps_def {T : Type*} [AbelianHeap T] (dashv vdash botOp : T → T → T) :
    IsTriTrussOps dashv vdash botOp = (IsDiTrussOps dashv vdash ∧ IsTrussMul botOp ∧
      (∀ x y z : T, dashv (dashv x y) z = dashv x (botOp y z)) ∧
      (∀ x y z : T, dashv (botOp x y) z = botOp x (dashv y z)) ∧
      (∀ x y z : T, botOp (dashv x y) z = botOp x (vdash y z)) ∧
      (∀ x y z : T, botOp (vdash x y) z = vdash x (botOp y z)) ∧
      (∀ x y z : T, vdash (botOp x y) z = vdash x (vdash y z))) := rfl
@[simp, grind =] theorem isTriTrussOps_iff {T : Type*} [AbelianHeap T]
    (dashv vdash botOp : T → T → T) :
    IsTriTrussOps dashv vdash botOp ↔ IsDiTrussOps dashv vdash ∧ IsTrussMul botOp ∧
      (∀ x y z : T, dashv (dashv x y) z = dashv x (botOp y z)) ∧
      (∀ x y z : T, dashv (botOp x y) z = botOp x (dashv y z)) ∧
      (∀ x y z : T, botOp (dashv x y) z = botOp x (vdash y z)) ∧
      (∀ x y z : T, botOp (vdash x y) z = vdash x (botOp y z)) ∧
      (∀ x y z : T, vdash (botOp x y) z = vdash x (vdash y z)) := Iff.rfl

namespace IsTriTrussOps
variable {T : Type*} [AbelianHeap T] {dashv vdash botOp : T → T → T}
/-- Underlying `IsDiTrussOps` extracted from `IsTriTrussOps`. -/
theorem isDiTrussOps (h : IsTriTrussOps dashv vdash botOp) : IsDiTrussOps dashv vdash := h.1
/-- `botOp` (`⊥`) is a truss multiplication. -/
theorem isTrussMul_botOp (h : IsTriTrussOps dashv vdash botOp) : IsTrussMul botOp := h.2.1
/-- First tri-truss identity `(x ⊣ y) ⊣ z = x ⊣ (y ⊥ z)`. -/
theorem dashv_dashv_eq_dashv_botOp (h : IsTriTrussOps dashv vdash botOp) (x y z : T) :
    dashv (dashv x y) z = dashv x (botOp y z) := h.2.2.1 x y z
/-- Second tri-truss identity `(x ⊥ y) ⊣ z = x ⊥ (y ⊣ z)`. -/
theorem dashv_botOp (h : IsTriTrussOps dashv vdash botOp) (x y z : T) :
    dashv (botOp x y) z = botOp x (dashv y z) := h.2.2.2.1 x y z
/-- Third tri-truss identity `(x ⊣ y) ⊥ z = x ⊥ (y ⊢ z)`. -/
theorem botOp_dashv (h : IsTriTrussOps dashv vdash botOp) (x y z : T) :
    botOp (dashv x y) z = botOp x (vdash y z) := h.2.2.2.2.1 x y z
/-- Fourth tri-truss identity `(x ⊢ y) ⊥ z = x ⊢ (y ⊥ z)`. -/
theorem botOp_vdash (h : IsTriTrussOps dashv vdash botOp) (x y z : T) :
    botOp (vdash x y) z = vdash x (botOp y z) := h.2.2.2.2.2.1 x y z
/-- Fifth tri-truss identity `(x ⊥ y) ⊢ z = x ⊢ (y ⊢ z)`. -/
theorem vdash_botOp (h : IsTriTrussOps dashv vdash botOp) (x y z : T) :
    vdash (botOp x y) z = vdash x (vdash y z) := h.2.2.2.2.2.2 x y z
/-- Opposite duality for `IsTriTrussOps`. -/
theorem op (h : IsTriTrussOps dashv vdash botOp) :
    IsTriTrussOps (fun x y : T ↦ vdash y x) (fun x y : T ↦ dashv y x) (fun x y : T ↦ botOp y x) :=
  ⟨h.1.op, h.2.1.op, fun x y z ↦ (h.vdash_botOp z y x).symm,
    fun x y z ↦ (h.botOp_vdash z y x).symm, fun x y z ↦ (h.botOp_dashv z y x).symm,
    fun x y z ↦ (h.dashv_botOp z y x).symm, fun x y z ↦ (h.dashv_dashv_eq_dashv_botOp z y x).symm⟩
end IsTriTrussOps

/-- A **tri-truss** (`TriTruss T`) on an abelian heap `T` extends `DiTruss T` with an associative,
bracket-bidistributive product `botOp` (`⊥`) satisfying `(x ⊣ y) ⊣ z = x ⊣ (y ⊥ z)`,
`(x ⊥ y) ⊣ z = x ⊥ (y ⊣ z)`, `(x ⊣ y) ⊥ z = x ⊥ (y ⊢ z)`, `(x ⊢ y) ⊥ z = x ⊢ (y ⊥ z)`, and
`(x ⊥ y) ⊢ z = x ⊢ (y ⊢ z)`. -/
@[ext] structure TriTruss (T : Type*) [AbelianHeap T] extends DiTruss T where
  /-- Third associative product `x ⊥ y`. -/ botOp : T → T → T
  /-- Associativity of `botOp`. -/
  botOp_assoc : ∀ x y z : T, botOp (botOp x y) z = botOp x (botOp y z)
  /-- Left distributivity of `botOp`. -/
  botOp_bracket : ∀ a b c d : T, botOp a ⦃b, c, d⦄ = ⦃botOp a b, botOp a c, botOp a d⦄
  /-- Right distributivity of `botOp`. -/
  bracket_botOp : ∀ a b c d : T, botOp ⦃a, b, c⦄ d = ⦃botOp a d, botOp b d, botOp c d⦄
  /-- Tri-truss identity `(x ⊣ y) ⊣ z = x ⊣ (y ⊥ z)`. -/
  dashv_dashv_eq_dashv_botOp : ∀ x y z : T, dashv (dashv x y) z = dashv x (botOp y z)
  /-- Tri-truss identity `(x ⊥ y) ⊣ z = x ⊥ (y ⊣ z)`. -/
  dashv_botOp : ∀ x y z : T, dashv (botOp x y) z = botOp x (dashv y z)
  /-- Tri-truss identity `(x ⊣ y) ⊥ z = x ⊥ (y ⊢ z)`. -/
  botOp_dashv : ∀ x y z : T, botOp (dashv x y) z = botOp x (vdash y z)
  /-- Tri-truss identity `(x ⊢ y) ⊥ z = x ⊢ (y ⊥ z)`. -/
  botOp_vdash : ∀ x y z : T, botOp (vdash x y) z = vdash x (botOp y z)
  /-- Tri-truss identity `(x ⊥ y) ⊢ z = x ⊢ (y ⊢ z)`. -/
  vdash_botOp : ∀ x y z : T, vdash (botOp x y) z = vdash x (vdash y z)
/-- Underlying `DiTruss` of a `TriTruss`. -/ add_decl_doc TriTruss.toDiTruss

namespace TriTruss
section
variable {T : Type*} [AbelianHeap T]
attribute [local simp, local grind =] botOp_bracket bracket_botOp
/-- Construct a bundled `TriTruss T` from `IsTriTrussOps`. -/
def ofIsTriTrussOps (dashv vdash botOp : T → T → T) (h : IsTriTrussOps dashv vdash botOp) :
    TriTruss T :=
  ⟨DiTruss.ofIsDiTrussOps dashv vdash h.1, botOp, h.2.1.mul_assoc, h.2.1.mul_bracket,
    h.2.1.bracket_mul, h.dashv_dashv_eq_dashv_botOp, h.dashv_botOp, h.botOp_dashv, h.botOp_vdash,
    h.vdash_botOp⟩
@[simp, grind =] theorem ofIsTriTrussOps_dashv (dashv vdash botOp : T → T → T)
    (h : IsTriTrussOps dashv vdash botOp) (x y : T) :
    (ofIsTriTrussOps dashv vdash botOp h).dashv x y = dashv x y := rfl
@[simp, grind =] theorem ofIsTriTrussOps_vdash (dashv vdash botOp : T → T → T)
    (h : IsTriTrussOps dashv vdash botOp) (x y : T) :
    (ofIsTriTrussOps dashv vdash botOp h).vdash x y = vdash x y := rfl
@[simp, grind =] theorem ofIsTriTrussOps_botOp (dashv vdash botOp : T → T → T)
    (h : IsTriTrussOps dashv vdash botOp) (x y : T) :
    (ofIsTriTrussOps dashv vdash botOp h).botOp x y = botOp x y := rfl
@[simp] theorem ofIsTriTrussOps_toDiTruss (dashv vdash botOp : T → T → T)
    (h : IsTriTrussOps dashv vdash botOp) :
    (ofIsTriTrussOps dashv vdash botOp h).toDiTruss =
      DiTruss.ofIsDiTrussOps dashv vdash h.isDiTrussOps := rfl
/-- The operations of any `TriTruss T` satisfy `IsTriTrussOps`. -/
theorem isTriTrussOps (M : TriTruss T) : IsTriTrussOps M.dashv M.vdash M.botOp :=
  ⟨M.toDiTruss.isDiTrussOps, ⟨M.botOp_assoc, M.botOp_bracket, M.bracket_botOp⟩,
    M.dashv_dashv_eq_dashv_botOp, M.dashv_botOp, M.botOp_dashv, M.botOp_vdash, M.vdash_botOp⟩
/-- `botOp` of a `TriTruss` satisfies `IsTrussMul`. -/
theorem isTrussMul_botOp (M : TriTruss T) : IsTrussMul M.botOp := M.isTriTrussOps.2.1
/-- Opposite tri-truss obtained by reversing arguments and swapping `dashv` and `vdash`. -/
def op (M : TriTruss T) : TriTruss T :=
  ofIsTriTrussOps (fun x y ↦ M.vdash y x) (fun x y ↦ M.dashv y x) (fun x y ↦ M.botOp y x)
    M.isTriTrussOps.op
@[simp, grind =] theorem op_dashv (M : TriTruss T) (x y : T) : M.op.dashv x y = M.vdash y x := rfl
@[simp, grind =] theorem op_vdash (M : TriTruss T) (x y : T) : M.op.vdash x y = M.dashv y x := rfl
@[simp, grind =] theorem op_botOp (M : TriTruss T) (x y : T) : M.op.botOp x y = M.botOp y x := rfl
@[simp, grind =] theorem op_op (M : TriTruss T) : M.op.op = M := by ext <;> rfl
end
/-- Every truss `S` canonically forms a `TriTruss S` with `dashv = vdash = botOp = (· * ·)`. -/
def ofTruss (S : Type*) [Truss S] : TriTruss S :=
  ofIsTriTrussOps (· * ·) (· * ·) (· * ·) ⟨(DiTruss.ofTruss S).isDiTrussOps, Truss.isTrussMul S,
    mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc⟩
@[simp, grind =] theorem ofTruss_dashv {S : Type*} [Truss S] (x y : S) :
    (ofTruss S).dashv x y = x * y := rfl
@[simp, grind =] theorem ofTruss_vdash {S : Type*} [Truss S] (x y : S) :
    (ofTruss S).vdash x y = x * y := rfl
@[simp, grind =] theorem ofTruss_botOp {S : Type*} [Truss S] (x y : S) :
    (ofTruss S).botOp x y = x * y := rfl
end TriTruss
end TriTrussDefs

section UnbundledAveragingOperators
variable {T : Type*} [Truss T]
/-- A map `K : T → T` on a truss `T` is a **left averaging operator** (`IsLeftAveragingOp K`) if
it is a heap homomorphism satisfying `K x * K y = K (K x * y)` for all `x, y ∈ T`. -/
def IsLeftAveragingOp (K : T → T) : Prop := IsHeapHom K ∧ ∀ x y : T, K x * K y = K (K x * y)
/-- Definitional unfolding of `IsLeftAveragingOp`. -/
theorem isLeftAveragingOp_def (K : T → T) :
    IsLeftAveragingOp K = (IsHeapHom K ∧ ∀ x y : T, K x * K y = K (K x * y)) := rfl
@[simp, grind =] theorem isLeftAveragingOp_iff (K : T → T) :
    IsLeftAveragingOp K ↔ IsHeapHom K ∧ ∀ x y : T, K x * K y = K (K x * y) := Iff.rfl
variable (T) in
/-- The identity map on any truss is a left averaging operator. -/
theorem isLeftAveragingOp_id : IsLeftAveragingOp (_root_.id : T → T) :=
  ⟨isHeapHom_id T, fun _ _ ↦ rfl⟩
/-- Every left averaging operator is a heap homomorphism. -/
theorem IsLeftAveragingOp.isHeapHom {K : T → T} (h : IsLeftAveragingOp K) : IsHeapHom K := h.1
/-- Preservation of the ternary heap bracket by a left averaging operator. -/
theorem IsLeftAveragingOp.map_bracket {K : T → T} (h : IsLeftAveragingOp K) (a b c : T) :
    K ⦃a, b, c⦄ = ⦃K a, K b, K c⦄ := h.1 a b c
/-- Left averaging identity `K x * K y = K (K x * y)`. -/
theorem IsLeftAveragingOp.mul_eq {K : T → T} (h : IsLeftAveragingOp K) (x y : T) :
    K x * K y = K (K x * y) := h.2 x y

/-- A map `K : T → T` on a truss `T` is a **right averaging operator** (`IsRightAveragingOp K`) if
it is a heap homomorphism satisfying `K x * K y = K (x * K y)` for all `x, y ∈ T`. -/
def IsRightAveragingOp (K : T → T) : Prop := IsHeapHom K ∧ ∀ x y : T, K x * K y = K (x * K y)
/-- Definitional unfolding of `IsRightAveragingOp`. -/
theorem isRightAveragingOp_def (K : T → T) :
    IsRightAveragingOp K = (IsHeapHom K ∧ ∀ x y : T, K x * K y = K (x * K y)) := rfl
@[simp, grind =] theorem isRightAveragingOp_iff (K : T → T) :
    IsRightAveragingOp K ↔ IsHeapHom K ∧ ∀ x y : T, K x * K y = K (x * K y) := Iff.rfl
variable (T) in
/-- The identity map on any truss is a right averaging operator. -/
theorem isRightAveragingOp_id : IsRightAveragingOp (_root_.id : T → T) :=
  ⟨isHeapHom_id T, fun _ _ ↦ rfl⟩
/-- Every right averaging operator is a heap homomorphism. -/
theorem IsRightAveragingOp.isHeapHom {K : T → T} (h : IsRightAveragingOp K) : IsHeapHom K := h.1
/-- Preservation of the ternary heap bracket by a right averaging operator. -/
theorem IsRightAveragingOp.map_bracket {K : T → T} (h : IsRightAveragingOp K) (a b c : T) :
    K ⦃a, b, c⦄ = ⦃K a, K b, K c⦄ := h.1 a b c
/-- Right averaging identity `K x * K y = K (x * K y)`. -/
theorem IsRightAveragingOp.mul_eq {K : T → T} (h : IsRightAveragingOp K) (x y : T) :
    K x * K y = K (x * K y) := h.2 x y

/-- A map `K : T → T` on a truss `T` is an **averaging operator** (`IsAveragingOp K`) if it is both
a left averaging operator and a right averaging operator. -/
def IsAveragingOp (K : T → T) : Prop := IsLeftAveragingOp K ∧ IsRightAveragingOp K
/-- Definitional unfolding of `IsAveragingOp`. -/
theorem isAveragingOp_def (K : T → T) :
    IsAveragingOp K = (IsLeftAveragingOp K ∧ IsRightAveragingOp K) := rfl
@[simp, grind =] theorem isAveragingOp_iff (K : T → T) :
    IsAveragingOp K ↔ IsLeftAveragingOp K ∧ IsRightAveragingOp K := Iff.rfl
/-- Explicit equational characterization of `IsAveragingOp`. -/
theorem isAveragingOp_iff_equations (K : T → T) :
    IsAveragingOp K ↔
      IsHeapHom K ∧ (∀ x y : T, K x * K y = K (K x * y)) ∧ (∀ x y : T, K x * K y = K (x * K y)) :=
  ⟨fun ⟨hl, hr⟩ ↦ ⟨hl.1, hl.2, hr.2⟩, fun ⟨hh, hl, hr⟩ ↦ ⟨⟨hh, hl⟩, ⟨hh, hr⟩⟩⟩
variable (T) in
/-- The identity map on any truss is an averaging operator. -/
theorem isAveragingOp_id : IsAveragingOp (_root_.id : T → T) :=
  ⟨isLeftAveragingOp_id T, isRightAveragingOp_id T⟩
/-- Every averaging operator is left averaging. -/
theorem IsAveragingOp.isLeftAveragingOp {K : T → T} (h : IsAveragingOp K) :
    IsLeftAveragingOp K := h.1
/-- Every averaging operator is right averaging. -/
theorem IsAveragingOp.isRightAveragingOp {K : T → T} (h : IsAveragingOp K) :
    IsRightAveragingOp K := h.2
/-- Every averaging operator is a heap homomorphism. -/
theorem IsAveragingOp.isHeapHom {K : T → T} (h : IsAveragingOp K) : IsHeapHom K := h.1.1
/-- Preservation of the ternary heap bracket by an averaging operator. -/
theorem IsAveragingOp.map_bracket {K : T → T} (h : IsAveragingOp K) (a b c : T) :
    K ⦃a, b, c⦄ = ⦃K a, K b, K c⦄ := h.1.1 a b c
/-- Left averaging identity `K x * K y = K (K x * y)`. -/
theorem IsAveragingOp.left_mul_eq {K : T → T} (h : IsAveragingOp K) (x y : T) :
    K x * K y = K (K x * y) := h.1.2 x y
/-- Right averaging identity `K x * K y = K (x * K y)`. -/
theorem IsAveragingOp.right_mul_eq {K : T → T} (h : IsAveragingOp K) (x y : T) :
    K x * K y = K (x * K y) := h.2.2 x y
/-- Symmetry `K (K x * y) = K (x * K y)`. -/
theorem IsAveragingOp.map_left_eq_map_right {K : T → T} (h : IsAveragingOp K) (x y : T) :
    K (K x * y) = K (x * K y) := (h.left_mul_eq x y).symm.trans (h.right_mul_eq x y)

/-- A map `K : T → T` on a truss `T` is a **homomorphic averaging operator** (`IsHomAveragingOp K`)
if it is both a truss homomorphism and an averaging operator. -/
def IsHomAveragingOp (K : T → T) : Prop := IsTrussHom K ∧ IsAveragingOp K
/-- Definitional unfolding of `IsHomAveragingOp`. -/
theorem isHomAveragingOp_def (K : T → T) :
    IsHomAveragingOp K = (IsTrussHom K ∧ IsAveragingOp K) := rfl
@[simp, grind =] theorem isHomAveragingOp_iff (K : T → T) :
    IsHomAveragingOp K ↔ IsTrussHom K ∧ IsAveragingOp K := Iff.rfl
variable (T) in
/-- The identity map on any truss is a homomorphic averaging operator. -/
theorem isHomAveragingOp_id : IsHomAveragingOp (_root_.id : T → T) :=
  ⟨isTrussHom_id T, isAveragingOp_id T⟩
/-- Every homomorphic averaging operator is a truss homomorphism. -/
theorem IsHomAveragingOp.isTrussHom {K : T → T} (h : IsHomAveragingOp K) : IsTrussHom K := h.1
/-- Every homomorphic averaging operator is an averaging operator. -/
theorem IsHomAveragingOp.isAveragingOp {K : T → T} (h : IsHomAveragingOp K) : IsAveragingOp K := h.2
/-- Every homomorphic averaging operator is left averaging. -/
theorem IsHomAveragingOp.isLeftAveragingOp {K : T → T} (h : IsHomAveragingOp K) :
    IsLeftAveragingOp K := h.2.1
/-- Every homomorphic averaging operator is right averaging. -/
theorem IsHomAveragingOp.isRightAveragingOp {K : T → T} (h : IsHomAveragingOp K) :
    IsRightAveragingOp K := h.2.2
/-- Every homomorphic averaging operator is a heap homomorphism. -/
theorem IsHomAveragingOp.isHeapHom {K : T → T} (h : IsHomAveragingOp K) :
    IsHeapHom K := h.1.isHeapHom
/-- Preservation of multiplication `K (x * y) = K x * K y`. -/
theorem IsHomAveragingOp.map_mul {K : T → T} (h : IsHomAveragingOp K) (x y : T) :
    K (x * y) = K x * K y := h.1.map_mul x y
/-- Any idempotent truss endomorphism (`K (K x) = K x` for all `x`) is a homomorphic averaging
operator. -/
theorem IsTrussHom.isHomAveragingOp_of_idempotent {K : T → T} (hK : IsTrussHom K)
    (hidem : ∀ x : T, K (K x) = K x) : IsHomAveragingOp K :=
  ⟨hK, ⟨hK.isHeapHom, fun x y ↦ by rw [hK.map_mul, hidem]⟩,
    ⟨hK.isHeapHom, fun x y ↦ by rw [hK.map_mul, hidem]⟩⟩
end UnbundledAveragingOperators

section BundledAveragingOperators
/-- Bundled **left averaging operator** on a truss `T`. -/
structure LeftAveragingOp (T : Type*) [Truss T] extends HeapHom T T where
  /-- Left averaging identity `K x * K y = K (K x * y)`. -/
  map_left_avg' : ∀ x y : T, toFun x * toFun y = toFun (toFun x * y)
/-- Underlying `HeapHom` of a `LeftAveragingOp`. -/ add_decl_doc LeftAveragingOp.toHeapHom

namespace LeftAveragingOp
variable {T : Type*} [Truss T]
/-- `FunLike` coercion for `LeftAveragingOp T`. -/
instance instFunLike : FunLike (LeftAveragingOp T) T T where
  coe K := K.toFun
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr; exact DFunLike.coe_injective h
/-- Extensionality for `LeftAveragingOp T`. -/
@[ext] theorem ext {K₁ K₂ : LeftAveragingOp T} (h : ∀ x : T, K₁ x = K₂ x) : K₁ = K₂ :=
  DFunLike.ext K₁ K₂ h
@[simp, grind =] theorem coe_toHeapHom (K : LeftAveragingOp T) : ⇑K.toHeapHom = K := rfl
@[simp, grind =] theorem coe_mk (f : HeapHom T T) (h) : ⇑(LeftAveragingOp.mk f h) = f := rfl
@[simp, grind =] theorem map_bracket (K : LeftAveragingOp T) (a b c : T) :
    K ⦃a, b, c⦄ = ⦃K a, K b, K c⦄ := K.map_bracket' a b c
/-- Left averaging identity `K x * K y = K (K x * y)`. -/
theorem mul_eq (K : LeftAveragingOp T) (x y : T) : K x * K y = K (K x * y) := K.map_left_avg' x y
/-- Every `LeftAveragingOp` satisfies `IsLeftAveragingOp`. -/
theorem isLeftAveragingOp (K : LeftAveragingOp T) : IsLeftAveragingOp K :=
  ⟨K.map_bracket', K.map_left_avg'⟩
variable (T) in /-- Identity left averaging operator on `T`. -/
def id : LeftAveragingOp T := ⟨HeapHom.id T, fun _ _ ↦ rfl⟩
/-- `LeftAveragingOp T` is inhabited by `id T`. -/
instance instInhabited : Inhabited (LeftAveragingOp T) := ⟨id T⟩
@[simp, grind =] theorem id_apply (x : T) : id T x = x := rfl
@[simp] theorem toHeapHom_id : (id T).toHeapHom = HeapHom.id T := rfl
end LeftAveragingOp
/-- Bundle `IsLeftAveragingOp` into `LeftAveragingOp`. -/
def IsLeftAveragingOp.toLeftAveragingOp {T : Type*} [Truss T] {K : T → T}
    (h : IsLeftAveragingOp K) : LeftAveragingOp T := ⟨h.isHeapHom.toHeapHom, h.mul_eq⟩
@[simp, grind =] theorem IsLeftAveragingOp.toLeftAveragingOp_apply {T : Type*} [Truss T]
    {K : T → T} (h : IsLeftAveragingOp K) (x : T) : h.toLeftAveragingOp x = K x := rfl

/-- Bundled **right averaging operator** on a truss `T`. -/
structure RightAveragingOp (T : Type*) [Truss T] extends HeapHom T T where
  /-- Right averaging identity `K x * K y = K (x * K y)`. -/
  map_right_avg' : ∀ x y : T, toFun x * toFun y = toFun (x * toFun y)
/-- Underlying `HeapHom` of a `RightAveragingOp`. -/ add_decl_doc RightAveragingOp.toHeapHom

namespace RightAveragingOp
variable {T : Type*} [Truss T]
/-- `FunLike` coercion for `RightAveragingOp T`. -/
instance instFunLike : FunLike (RightAveragingOp T) T T where
  coe K := K.toFun
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr; exact DFunLike.coe_injective h
/-- Extensionality for `RightAveragingOp T`. -/
@[ext] theorem ext {K₁ K₂ : RightAveragingOp T} (h : ∀ x : T, K₁ x = K₂ x) : K₁ = K₂ :=
  DFunLike.ext K₁ K₂ h
@[simp, grind =] theorem coe_toHeapHom (K : RightAveragingOp T) : ⇑K.toHeapHom = K := rfl
@[simp, grind =] theorem coe_mk (f : HeapHom T T) (h) : ⇑(RightAveragingOp.mk f h) = f := rfl
@[simp, grind =] theorem map_bracket (K : RightAveragingOp T) (a b c : T) :
    K ⦃a, b, c⦄ = ⦃K a, K b, K c⦄ := K.map_bracket' a b c
/-- Right averaging identity `K x * K y = K (x * K y)`. -/
theorem mul_eq (K : RightAveragingOp T) (x y : T) : K x * K y = K (x * K y) := K.map_right_avg' x y
/-- Every `RightAveragingOp` satisfies `IsRightAveragingOp`. -/
theorem isRightAveragingOp (K : RightAveragingOp T) : IsRightAveragingOp K :=
  ⟨K.map_bracket', K.map_right_avg'⟩
variable (T) in /-- Identity right averaging operator on `T`. -/
def id : RightAveragingOp T := ⟨HeapHom.id T, fun _ _ ↦ rfl⟩
/-- `RightAveragingOp T` is inhabited by `id T`. -/
instance instInhabited : Inhabited (RightAveragingOp T) := ⟨id T⟩
@[simp, grind =] theorem id_apply (x : T) : id T x = x := rfl
@[simp] theorem toHeapHom_id : (id T).toHeapHom = HeapHom.id T := rfl
end RightAveragingOp
/-- Bundle `IsRightAveragingOp` into `RightAveragingOp`. -/
def IsRightAveragingOp.toRightAveragingOp {T : Type*} [Truss T] {K : T → T}
    (h : IsRightAveragingOp K) : RightAveragingOp T := ⟨h.isHeapHom.toHeapHom, h.mul_eq⟩
@[simp, grind =] theorem IsRightAveragingOp.toRightAveragingOp_apply {T : Type*} [Truss T]
    {K : T → T} (h : IsRightAveragingOp K) (x : T) : h.toRightAveragingOp x = K x := rfl

/-- Bundled **(two-sided) averaging operator** on a truss `T`. -/
structure AveragingOp (T : Type*) [Truss T] extends LeftAveragingOp T, RightAveragingOp T
/-- Underlying `LeftAveragingOp`. -/ add_decl_doc AveragingOp.toLeftAveragingOp
/-- Underlying `RightAveragingOp`. -/ add_decl_doc AveragingOp.toRightAveragingOp

namespace AveragingOp
variable {T : Type*} [Truss T]
/-- `FunLike` coercion for `AveragingOp T`. -/
instance instFunLike : FunLike (AveragingOp T) T T where
  coe K := K.toFun
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr; exact DFunLike.coe_injective h
/-- Extensionality for `AveragingOp T`. -/
@[ext] theorem ext {K₁ K₂ : AveragingOp T} (h : ∀ x : T, K₁ x = K₂ x) : K₁ = K₂ :=
  DFunLike.ext K₁ K₂ h
@[simp, grind =] theorem coe_toLeftAveragingOp (K : AveragingOp T) :
    ⇑K.toLeftAveragingOp = K := rfl
@[simp, grind =] theorem coe_toRightAveragingOp (K : AveragingOp T) :
    ⇑K.toRightAveragingOp = K := rfl
@[simp, grind =] theorem coe_toHeapHom (K : AveragingOp T) : ⇑K.toHeapHom = K := rfl
@[simp, grind =] theorem map_bracket (K : AveragingOp T) (a b c : T) :
    K ⦃a, b, c⦄ = ⦃K a, K b, K c⦄ := K.map_bracket' a b c
/-- Left averaging identity `K x * K y = K (K x * y)`. -/
theorem left_mul_eq (K : AveragingOp T) (x y : T) : K x * K y = K (K x * y) := K.map_left_avg' x y
/-- Right averaging identity `K x * K y = K (x * K y)`. -/
theorem right_mul_eq (K : AveragingOp T) (x y : T) : K x * K y = K (x * K y) :=
  K.map_right_avg' x y
/-- Every `AveragingOp` satisfies `IsAveragingOp`. -/
theorem isAveragingOp (K : AveragingOp T) : IsAveragingOp K :=
  ⟨K.toLeftAveragingOp.isLeftAveragingOp, K.toRightAveragingOp.isRightAveragingOp⟩
variable (T) in /-- Identity averaging operator on `T`. -/
def id : AveragingOp T := ⟨LeftAveragingOp.id T, fun _ _ ↦ rfl⟩
/-- `AveragingOp T` is inhabited by `id T`. -/
instance instInhabited : Inhabited (AveragingOp T) := ⟨id T⟩
@[simp, grind =] theorem id_apply (x : T) : id T x = x := rfl
@[simp] theorem toLeftAveragingOp_id : (id T).toLeftAveragingOp = LeftAveragingOp.id T := rfl
@[simp] theorem toRightAveragingOp_id : (id T).toRightAveragingOp = RightAveragingOp.id T := rfl
end AveragingOp
/-- Bundle `IsAveragingOp` into `AveragingOp`. -/
def IsAveragingOp.toAveragingOp {T : Type*} [Truss T] {K : T → T} (h : IsAveragingOp K) :
    AveragingOp T := ⟨h.isLeftAveragingOp.toLeftAveragingOp, h.right_mul_eq⟩
@[simp, grind =] theorem IsAveragingOp.toAveragingOp_apply {T : Type*} [Truss T] {K : T → T}
    (h : IsAveragingOp K) (x : T) : h.toAveragingOp x = K x := rfl

/-- Bundled **homomorphic averaging operator** on a truss `T`. -/
structure HomAveragingOp (T : Type*) [Truss T] extends TrussHom T T, AveragingOp T
/-- Underlying `TrussHom`. -/ add_decl_doc HomAveragingOp.toTrussHom
/-- Underlying `AveragingOp`. -/ add_decl_doc HomAveragingOp.toAveragingOp

namespace HomAveragingOp
variable {T : Type*} [Truss T]
/-- `FunLike` coercion for `HomAveragingOp T`. -/
instance instFunLike : FunLike (HomAveragingOp T) T T where
  coe K := K.toFun
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr; exact DFunLike.coe_injective h
/-- `MulHomClass` instance for `HomAveragingOp T`. -/
instance instMulHomClass : MulHomClass (HomAveragingOp T) T T where map_mul K := K.map_mul'
/-- Extensionality for `HomAveragingOp T`. -/
@[ext] theorem ext {K₁ K₂ : HomAveragingOp T} (h : ∀ x : T, K₁ x = K₂ x) : K₁ = K₂ :=
  DFunLike.ext K₁ K₂ h
@[simp, grind =] theorem coe_toTrussHom (K : HomAveragingOp T) : ⇑K.toTrussHom = K := rfl
@[simp, grind =] theorem coe_toAveragingOp (K : HomAveragingOp T) : ⇑K.toAveragingOp = K := rfl
@[simp, grind =] theorem map_bracket (K : HomAveragingOp T) (a b c : T) :
    K ⦃a, b, c⦄ = ⦃K a, K b, K c⦄ := K.map_bracket' a b c
/-- Preservation of multiplication `K (x * y) = K x * K y`. -/
protected theorem map_mul (K : HomAveragingOp T) (x y : T) : K (x * y) = K x * K y := K.map_mul' x y
/-- Left averaging identity `K x * K y = K (K x * y)`. -/
theorem left_mul_eq (K : HomAveragingOp T) (x y : T) : K x * K y = K (K x * y) :=
  K.map_left_avg' x y
/-- Right averaging identity `K x * K y = K (x * K y)`. -/
theorem right_mul_eq (K : HomAveragingOp T) (x y : T) : K x * K y = K (x * K y) :=
  K.map_right_avg' x y
/-- Every `HomAveragingOp` satisfies `IsHomAveragingOp`. -/
theorem isHomAveragingOp (K : HomAveragingOp T) : IsHomAveragingOp K :=
  ⟨K.toTrussHom.isTrussHom, K.toAveragingOp.isAveragingOp⟩
variable (T) in /-- Identity homomorphic averaging operator on `T`. -/
def id : HomAveragingOp T := ⟨TrussHom.id T, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- `HomAveragingOp T` is inhabited by `id T`. -/
instance instInhabited : Inhabited (HomAveragingOp T) := ⟨id T⟩
@[simp, grind =] theorem id_apply (x : T) : id T x = x := rfl
@[simp] theorem toTrussHom_id : (id T).toTrussHom = TrussHom.id T := rfl
@[simp] theorem toAveragingOp_id : (id T).toAveragingOp = AveragingOp.id T := rfl
end HomAveragingOp
/-- Bundle `IsHomAveragingOp` into `HomAveragingOp`. -/
def IsHomAveragingOp.toHomAveragingOp {T : Type*} [Truss T] {K : T → T}
    (h : IsHomAveragingOp K) : HomAveragingOp T :=
  ⟨h.isTrussHom.toTrussHom, h.isHeapHom, h.isAveragingOp.left_mul_eq, h.isAveragingOp.right_mul_eq⟩
@[simp, grind =] theorem IsHomAveragingOp.toHomAveragingOp_apply {T : Type*} [Truss T]
    {K : T → T} (h : IsHomAveragingOp K) (x : T) : h.toHomAveragingOp x = K x := rfl
end BundledAveragingOperators

/- Graph characterizations use `Truss.exists_subtruss_graph_*` directly. -/
section GraphCharacterizations
variable {T : Type*} [Truss T]
/-- Operator-graph characterization of left averaging operators via `Truss.LeftHemiProd T`. -/
theorem isLeftAveragingOp_iff_graph_subtruss (K : T → T) :
    IsLeftAveragingOp K ↔
      ∃ S : Subtruss (Truss.LeftHemiProd T),
        (S : Set (Truss.LeftHemiProd T)) = {p | p.toProd.1 = K p.toProd.2} :=
  (Truss.exists_subtruss_graph_leftHemiProd_iff K).symm

/-- Operator-graph characterization of right averaging operators via `Truss.RightHemiProd T`. -/
theorem isRightAveragingOp_iff_graph_subtruss (K : T → T) :
    IsRightAveragingOp K ↔
      ∃ S : Subtruss (Truss.RightHemiProd T),
        (S : Set (Truss.RightHemiProd T)) = {p | p.toProd.1 = K p.toProd.2} :=
  (Truss.exists_subtruss_graph_rightHemiProd_iff K).symm

/-- Operator-graph characterization of homomorphic averaging operators via `Truss.LeftHemiProd T`,
`Truss.RightHemiProd T`, and `Truss.MediumProd T`. -/
theorem isHomAveragingOp_iff_graph_subtruss (K : T → T) :
    IsHomAveragingOp K ↔
      (∃ S : Subtruss (Truss.LeftHemiProd T),
          (S : Set (Truss.LeftHemiProd T)) = {p | p.toProd.1 = K p.toProd.2}) ∧
        (∃ S : Subtruss (Truss.RightHemiProd T),
            (S : Set (Truss.RightHemiProd T)) = {p | p.toProd.1 = K p.toProd.2}) ∧
        (∃ S : Subtruss (Truss.MediumProd T),
            (S : Set (Truss.MediumProd T)) = {p | p.toProd.1 = K p.toProd.2}) := by
  rw [← isLeftAveragingOp_iff_graph_subtruss, ← isRightAveragingOp_iff_graph_subtruss,
    Truss.exists_subtruss_graph_mediumProd_iff]
  exact ⟨fun ⟨hHom, hl, hr⟩ ↦ ⟨hl, hr, hHom.isHeapHom, fun x y ↦ (hHom.map_mul x y).symm⟩,
    fun ⟨hl, hr, hHeap, hMul⟩ ↦ ⟨⟨hHeap, fun x y ↦ (hMul x y).symm⟩, hl, hr⟩⟩
end GraphCharacterizations

section DerivedDiTrussAndTriTruss
variable {T : Type*} [Truss T]
/-- Every left averaging operator `K` induces a truss multiplication `x ⊢_K y := K x * y`. -/
theorem IsLeftAveragingOp.isTrussMul_vdash {K : T → T} (hK : IsLeftAveragingOp K) :
    IsTrussMul (fun x y : T ↦ K x * y) :=
  ⟨fun x y z ↦ by dsimp; rw [← hK.mul_eq x y, mul_assoc],
    fun a b c d ↦ Truss.mul_bracket (K a) b c d,
    fun a b c d ↦ by dsimp; rw [hK.map_bracket, Truss.bracket_mul]⟩

/-- Every right averaging operator `K` induces a truss multiplication `x ⊣_K y := x * K y`. -/
theorem IsRightAveragingOp.isTrussMul_dashv {K : T → T} (hK : IsRightAveragingOp K) :
    IsTrussMul (fun x y : T ↦ x * K y) :=
  ⟨fun x y z ↦ by dsimp; rw [mul_assoc, ← hK.mul_eq y z],
    fun a b c d ↦ by dsimp; rw [hK.map_bracket, Truss.mul_bracket],
    fun a b c d ↦ Truss.bracket_mul a b c (K d)⟩

/-- Every averaging operator `K` induces di-truss operations `x ⊣ y = x * K y` and
`x ⊢ y = K x * y`. -/
theorem IsAveragingOp.isDiTrussOps {K : T → T} (hK : IsAveragingOp K) :
    IsDiTrussOps (fun x y : T ↦ x * K y) (fun x y : T ↦ K x * y) :=
  ⟨hK.isRightAveragingOp.isTrussMul_dashv, hK.isLeftAveragingOp.isTrussMul_vdash,
    fun x y z ↦ by dsimp; rw [← hK.right_mul_eq x y, mul_assoc],
    fun x y z ↦ by dsimp; rw [mul_assoc, hK.left_mul_eq y z], fun x y z ↦ mul_assoc (K x) y (K z)⟩

/-- The `DiTruss T` induced by an unbundled averaging operator `K : T → T`. -/
def IsAveragingOp.toDiTruss {K : T → T} (hK : IsAveragingOp K) : DiTruss T :=
  DiTruss.ofIsDiTrussOps (fun x y ↦ x * K y) (fun x y ↦ K x * y) hK.isDiTrussOps
@[simp, grind =] theorem IsAveragingOp.toDiTruss_dashv {K : T → T} (hK : IsAveragingOp K)
    (x y : T) : hK.toDiTruss.dashv x y = x * K y := rfl
@[simp, grind =] theorem IsAveragingOp.toDiTruss_vdash {K : T → T} (hK : IsAveragingOp K)
    (x y : T) : hK.toDiTruss.vdash x y = K x * y := rfl
/-- The `DiTruss T` induced by a bundled `AveragingOp T`. -/
def AveragingOp.toDiTruss (K : AveragingOp T) : DiTruss T := K.isAveragingOp.toDiTruss
@[simp, grind =] theorem AveragingOp.toDiTruss_dashv (K : AveragingOp T) (x y : T) :
    K.toDiTruss.dashv x y = x * K y := rfl
@[simp, grind =] theorem AveragingOp.toDiTruss_vdash (K : AveragingOp T) (x y : T) :
    K.toDiTruss.vdash x y = K x * y := rfl
@[simp] theorem AveragingOp.toDiTruss_id : (AveragingOp.id T).toDiTruss = DiTruss.ofTruss T := by
  ext <;> rfl

/-- Every homomorphic averaging operator `K` induces tri-truss operations with `⊥ = (· * ·)`. -/
theorem IsHomAveragingOp.isTriTrussOps {K : T → T} (hK : IsHomAveragingOp K) :
    IsTriTrussOps (fun x y : T ↦ x * K y) (fun x y : T ↦ K x * y) (· * ·) :=
  ⟨hK.isAveragingOp.isDiTrussOps, Truss.isTrussMul T,
    fun x y z ↦ by dsimp; rw [mul_assoc, ← hK.map_mul y z],
    fun x y z ↦ mul_assoc x y (K z), fun x y z ↦ mul_assoc x (K y) z,
    fun x y z ↦ mul_assoc (K x) y z, fun x y z ↦ by dsimp; rw [hK.map_mul x y, mul_assoc]⟩

/-- The `TriTruss T` induced by an unbundled homomorphic averaging operator `K : T → T`. -/
def IsHomAveragingOp.toTriTruss {K : T → T} (hK : IsHomAveragingOp K) : TriTruss T :=
  TriTruss.ofIsTriTrussOps (fun x y ↦ x * K y) (fun x y ↦ K x * y) (· * ·) hK.isTriTrussOps
@[simp, grind =] theorem IsHomAveragingOp.toTriTruss_dashv {K : T → T} (hK : IsHomAveragingOp K)
    (x y : T) : hK.toTriTruss.dashv x y = x * K y := rfl
@[simp, grind =] theorem IsHomAveragingOp.toTriTruss_vdash {K : T → T} (hK : IsHomAveragingOp K)
    (x y : T) : hK.toTriTruss.vdash x y = K x * y := rfl
@[simp, grind =] theorem IsHomAveragingOp.toTriTruss_botOp {K : T → T} (hK : IsHomAveragingOp K)
    (x y : T) : hK.toTriTruss.botOp x y = x * y := rfl
@[simp] theorem IsHomAveragingOp.toTriTruss_toDiTruss {K : T → T} (hK : IsHomAveragingOp K) :
    hK.toTriTruss.toDiTruss = hK.isAveragingOp.toDiTruss := rfl
/-- The `TriTruss T` induced by a bundled `HomAveragingOp T`. -/
def HomAveragingOp.toTriTruss (K : HomAveragingOp T) : TriTruss T := K.isHomAveragingOp.toTriTruss
@[simp, grind =] theorem HomAveragingOp.toTriTruss_dashv (K : HomAveragingOp T) (x y : T) :
    K.toTriTruss.dashv x y = x * K y := rfl
@[simp, grind =] theorem HomAveragingOp.toTriTruss_vdash (K : HomAveragingOp T) (x y : T) :
    K.toTriTruss.vdash x y = K x * y := rfl
@[simp, grind =] theorem HomAveragingOp.toTriTruss_botOp (K : HomAveragingOp T) (x y : T) :
    K.toTriTruss.botOp x y = x * y := rfl
@[simp] theorem HomAveragingOp.toTriTruss_toDiTruss (K : HomAveragingOp T) :
    K.toTriTruss.toDiTruss = K.toAveragingOp.toDiTruss := rfl
@[simp] theorem HomAveragingOp.toTriTruss_id :
    (HomAveragingOp.id T).toTriTruss = TriTruss.ofTruss T := by ext <;> rfl
end DerivedDiTrussAndTriTruss

section ConcreteWitnesses
/-- First-coordinate projection `(a, b) ↦ (a, 0)` on `RingTruss (ℤ × ℤ)`. -/
def fstProjIntProd (x : RingTruss (ℤ × ℤ)) : RingTruss (ℤ × ℤ) := RingTruss.ofRing (x.val.1, 0)
@[simp, grind =] theorem val_fstProjIntProd (x : RingTruss (ℤ × ℤ)) :
    (fstProjIntProd x).val = (x.val.1, 0) := rfl
/-- `fstProjIntProd` is a homomorphic averaging operator on `RingTruss (ℤ × ℤ)`. -/
theorem isHomAveragingOp_fstProjIntProd : IsHomAveragingOp fstProjIntProd :=
  IsTrussHom.isHomAveragingOp_of_idempotent
    ⟨fun _ _ _ ↦ RingTruss.ext (Prod.ext rfl (by simp)),
      fun _ _ ↦ RingTruss.ext (Prod.ext rfl (by simp))⟩ fun _ ↦ RingTruss.ext rfl
/-- Bundled nontrivial `HomAveragingOp` on `RingTruss (ℤ × ℤ)` given by `(a, b) ↦ (a, 0)`. -/
def fstProjHomAveragingOp : HomAveragingOp (RingTruss (ℤ × ℤ)) :=
  isHomAveragingOp_fstProjIntProd.toHomAveragingOp
@[simp, grind =] theorem fstProjHomAveragingOp_apply (x : RingTruss (ℤ × ℤ)) :
    fstProjHomAveragingOp x = RingTruss.ofRing (x.val.1, 0) := rfl
/-- `fstProjHomAveragingOp` is neither the identity nor a constant operator. -/
theorem fstProjHomAveragingOp_nontrivial :
    (⇑fstProjHomAveragingOp ≠ _root_.id) ∧
      ∀ c : RingTruss (ℤ × ℤ), ⇑fstProjHomAveragingOp ≠ fun _ ↦ c := by
  refine ⟨fun hid ↦ ?_, fun c hc ↦ ?_⟩
  · have h := congrArg (fun p : RingTruss (ℤ × ℤ) ↦ p.val.2)
      (congrFun hid (RingTruss.ofRing (0, 1))); revert h; decide
  · have h0 := congrArg (fun p : RingTruss (ℤ × ℤ) ↦ p.val.1)
      (congrFun hc (RingTruss.ofRing (0, 0)))
    have h1 := congrArg (fun p : RingTruss (ℤ × ℤ) ↦ p.val.1)
      (congrFun hc (RingTruss.ofRing (1, 0)))
    have h01 : (0 : ℤ) = 1 := h0.trans h1.symm; revert h01; decide

/-- Nontrivial `DiTruss` on `RingTruss (ℤ × ℤ)` induced by `fstProjHomAveragingOp`. -/
def fstProjDiTruss : DiTruss (RingTruss (ℤ × ℤ)) := fstProjHomAveragingOp.toAveragingOp.toDiTruss
/-- Nontrivial `TriTruss` on `RingTruss (ℤ × ℤ)` induced by `fstProjHomAveragingOp`. -/
def fstProjTriTruss : TriTruss (RingTruss (ℤ × ℤ)) := fstProjHomAveragingOp.toTriTruss
/-- `fstProjDiTruss` differs from `DiTruss.ofTruss (RingTruss (ℤ × ℤ))`. -/
theorem fstProjDiTruss_ops_distinct :
    fstProjDiTruss ≠ DiTruss.ofTruss (RingTruss (ℤ × ℤ)) := by
  intro h; let u : RingTruss (ℤ × ℤ) := RingTruss.ofRing (0, 1)
  have hv := congrArg (fun D : DiTruss (RingTruss (ℤ × ℤ)) ↦ (D.dashv u u).val.2) h
  change (u * fstProjHomAveragingOp u).val.2 = (u * u).val.2 at hv
  simp only [u, fstProjHomAveragingOp_apply, RingTruss.ofRing_mul] at hv; revert hv; decide
/-- In `fstProjTriTruss`, `botOp` differs from both `dashv` and `vdash`. -/
theorem fstProjTriTruss_ops_distinct :
    fstProjTriTruss.botOp ≠ fstProjTriTruss.dashv ∧
      fstProjTriTruss.botOp ≠ fstProjTriTruss.vdash := by
  let u : RingTruss (ℤ × ℤ) := RingTruss.ofRing (0, 1)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg (fun p : RingTruss (ℤ × ℤ) ↦ p.val.2) (congrFun (congrFun h u) u)
    change (u * u).val.2 = (u * fstProjHomAveragingOp u).val.2 at hv
    simp only [u, fstProjHomAveragingOp_apply, RingTruss.ofRing_mul] at hv; revert hv; decide
  · have hv := congrArg (fun p : RingTruss (ℤ × ℤ) ↦ p.val.2) (congrFun (congrFun h u) u)
    change (u * u).val.2 = (fstProjHomAveragingOp u * u).val.2 at hv
    simp only [u, fstProjHomAveragingOp_apply, RingTruss.ofRing_mul] at hv; revert hv; decide

/-- Doubling map `x ↦ 2 * x` on `RingTruss ℤ`. -/
def twoMulRingTrussInt (x : RingTruss ℤ) : RingTruss ℤ := RingTruss.ofRing (2 * x.val)
@[simp, grind =] theorem val_twoMulRingTrussInt (x : RingTruss ℤ) :
    (twoMulRingTrussInt x).val = 2 * x.val := rfl
/-- Doubling `x ↦ 2 * x` on `RingTruss ℤ` is a two-sided averaging operator. -/
theorem isAveragingOp_twoMulRingTrussInt : IsAveragingOp twoMulRingTrussInt := by
  rw [isAveragingOp_iff_equations]
  refine ⟨fun _ _ _ ↦ RingTruss.ext ?_, fun _ _ ↦ RingTruss.ext ?_, fun _ _ ↦ RingTruss.ext ?_⟩ <;>
    · simp only [val_twoMulRingTrussInt, RingTruss.val_bracket, RingTruss.val_mul]; ring
/-- Bundled nontrivial `AveragingOp` on `RingTruss ℤ` given by `x ↦ 2 * x`. -/
def twoMulAveragingOp : AveragingOp (RingTruss ℤ) := isAveragingOp_twoMulRingTrussInt.toAveragingOp
@[simp, grind =] theorem twoMulAveragingOp_apply (x : RingTruss ℤ) :
    twoMulAveragingOp x = RingTruss.ofRing (2 * x.val) := rfl
/-- Nontrivial `DiTruss` on `RingTruss ℤ` induced by `twoMulAveragingOp`. -/
def twoMulDiTruss : DiTruss (RingTruss ℤ) := twoMulAveragingOp.toDiTruss
/-- `twoMulDiTruss` differs from `DiTruss.ofTruss (RingTruss ℤ)`. -/
theorem twoMulDiTruss_nontrivial : twoMulDiTruss ≠ DiTruss.ofTruss (RingTruss ℤ) := by
  intro h; let u : RingTruss ℤ := RingTruss.ofRing 1
  have hv := congrArg (fun D : DiTruss (RingTruss ℤ) ↦ (D.dashv u u).val) h
  change (u * twoMulAveragingOp u).val = (u * u).val at hv
  simp only [u, twoMulAveragingOp_apply, RingTruss.ofRing_mul] at hv; revert hv; decide
/-- Separation witness: `x ↦ 2 * x` on `RingTruss ℤ` is an averaging operator that is **not** a
homomorphic averaging operator (`K (1 * 1) = 2 ≠ 4 = K 1 * K 1`). -/
theorem not_isHomAveragingOp_two_mul_int : ¬ IsHomAveragingOp twoMulRingTrussInt := by
  intro h; have hv := congrArg RingTruss.val (h.map_mul (RingTruss.ofRing 1) (RingTruss.ofRing 1))
  simp only [RingTruss.ofRing_mul, val_twoMulRingTrussInt, RingTruss.val_mul] at hv
  revert hv; decide

/-- Doubling map `x ↦ 2 * x` on `AdditiveHeap ℤ`. -/
def doubleAdditiveHeapInt (x : AdditiveHeap ℤ) : AdditiveHeap ℤ := AdditiveHeap.ofAdd (2 * x.val)
@[simp, grind =] theorem val_doubleAdditiveHeapInt (x : AdditiveHeap ℤ) :
    (doubleAdditiveHeapInt x).val = 2 * x.val := rfl
/-- On `Truss.leftZeroInt` (`m * n = m`), doubling `x ↦ 2 * x` is a right averaging operator. -/
theorem isRightAveragingOp_double_leftZeroInt :
    @IsRightAveragingOp (AdditiveHeap ℤ) Truss.leftZeroInt doubleAdditiveHeapInt := by
  refine ⟨fun _ _ _ ↦ AdditiveHeap.ext ?_, fun _ _ ↦ rfl⟩
  simp only [val_doubleAdditiveHeapInt, AdditiveHeap.val_bracket]; ring
/-- Bundled `RightAveragingOp` on `Truss.leftZeroInt` given by `x ↦ 2 * x`. -/
def doubleLeftZeroRightAveragingOp : @RightAveragingOp (AdditiveHeap ℤ) Truss.leftZeroInt :=
  @IsRightAveragingOp.toRightAveragingOp (AdditiveHeap ℤ) Truss.leftZeroInt _
    isRightAveragingOp_double_leftZeroInt
@[simp, grind =] theorem doubleLeftZeroRightAveragingOp_apply (x : AdditiveHeap ℤ) :
    doubleLeftZeroRightAveragingOp.toFun x = doubleAdditiveHeapInt x := rfl
/-- On `Truss.leftZeroInt`, doubling `x ↦ 2 * x` fails `IsLeftAveragingOp`. -/
theorem not_isLeftAveragingOp_double_leftZeroInt :
    ¬ @IsLeftAveragingOp (AdditiveHeap ℤ) Truss.leftZeroInt doubleAdditiveHeapInt := by
  intro h; have hv := congrArg AdditiveHeap.val (h.2 (AdditiveHeap.ofAdd 1) (AdditiveHeap.ofAdd 0))
  change 2 * (1 : ℤ) = 2 * (2 * 1) at hv; revert hv; decide

/-- Right-zero truss structure `m * n = n` on `AdditiveHeap ℤ`. -/
@[instance_reducible] def rightZeroInt : Truss (AdditiveHeap ℤ) :=
  Truss.ofMul (fun _ n ↦ n) Truss.isTrussMul_leftZeroIntMul.op
/-- On `rightZeroInt` (`m * n = n`), doubling `x ↦ 2 * x` is a left averaging operator. -/
theorem isLeftAveragingOp_double_rightZeroInt :
    @IsLeftAveragingOp (AdditiveHeap ℤ) rightZeroInt doubleAdditiveHeapInt := by
  refine ⟨fun _ _ _ ↦ AdditiveHeap.ext ?_, fun _ _ ↦ rfl⟩
  simp only [val_doubleAdditiveHeapInt, AdditiveHeap.val_bracket]; ring
/-- Bundled `LeftAveragingOp` on `rightZeroInt` given by `x ↦ 2 * x`. -/
def doubleRightZeroLeftAveragingOp : @LeftAveragingOp (AdditiveHeap ℤ) rightZeroInt :=
  @IsLeftAveragingOp.toLeftAveragingOp (AdditiveHeap ℤ) rightZeroInt _
    isLeftAveragingOp_double_rightZeroInt
@[simp, grind =] theorem doubleRightZeroLeftAveragingOp_apply (x : AdditiveHeap ℤ) :
    doubleRightZeroLeftAveragingOp.toFun x = doubleAdditiveHeapInt x := rfl
/-- On `rightZeroInt`, doubling `x ↦ 2 * x` fails `IsRightAveragingOp`. -/
theorem not_isRightAveragingOp_double_rightZeroInt :
    ¬ @IsRightAveragingOp (AdditiveHeap ℤ) rightZeroInt doubleAdditiveHeapInt := by
  intro h; have hv := congrArg AdditiveHeap.val (h.2 (AdditiveHeap.ofAdd 0) (AdditiveHeap.ofAdd 1))
  change 2 * (1 : ℤ) = 2 * (2 * 1) at hv; revert hv; decide

/-- The unit shift `x ↦ x + 1` on `RingTruss ℤ` is a heap homomorphism. -/
theorem isHeapHom_succ_int :
    IsHeapHom (fun x : RingTruss ℤ ↦ RingTruss.ofRing (x.val + 1)) := by
  intro a b c; apply RingTruss.ext; simp only [RingTruss.val_bracket]; ring
/-- Negative witness: the heap homomorphism `x ↦ x + 1` on `RingTruss ℤ` is not a left averaging
operator, since `(1 + 1)(1 + 1) = 4 ≠ 3 = (1 + 1) * 1 + 1`. -/
theorem not_isLeftAveragingOp_succ_int :
    ¬ IsLeftAveragingOp (fun x : RingTruss ℤ ↦ RingTruss.ofRing (x.val + 1)) := by
  intro h; have hv := congrArg RingTruss.val (h.mul_eq (RingTruss.ofRing 1) (RingTruss.ofRing 1))
  simp only [RingTruss.val_mul] at hv; revert hv; decide
end ConcreteWitnesses

end Papers.arxiv_2504_19293
