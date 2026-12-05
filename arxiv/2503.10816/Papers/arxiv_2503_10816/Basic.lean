module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Bonzio, Gavin St. John, "On the
   structure and theory of McCarthy algebras", arXiv:2503.10816,
   https://arxiv.org/abs/2503.10816v3, DOI: https://doi.org/10.1007/s00233-026-10641-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis

/-!
# Unital Bands with Involution and De Morgan Duality

This module formalizes the foundational algebraic structures of `arXiv:2503.10816` (*On the
structure and theory of McCarthy algebras*): bands, unital bands, left/right-regular semigroups and
induced absorption orders (`MulLE`, `AddLE`); monoids and unital bands with involution (`IMonoid`,
`IUband`), De Morgan duality (`DeMorganDual`), Boolean algebras as i-ubands (`BooleanIUband`), and
local constant/extremum unary operations (`oneAt`, `zeroAt`, `topAt`, `botAt`, `rightOneAt`,
`rightZeroAt`).

## Main declarations

- `IsBand`, `IsUnitalBand`, `IsLeftRegularSemigroup`, `IsRightRegularSemigroup`,
  `band_comm_iff_isLeftRegularSemigroup_and_isRightRegularSemigroup`.
- `MulLE`, `AddLE`, `instIsPartialOrderMulLE`, `MulLE.mul_left`,
  `exists_leftRegular_monoid_not_mulLE_mul_right`, `monoid_isLeftRegularSemigroup_tfae`.
- `IMonoid`, `IMonoid.ofMulCompl`, `DeMorganDual`, `DeMorganDual.complMulEquiv`,
  `DeMorganDual.complEquiv`, `IUband`, `IUband.ofMulCompl`, `BooleanIUband`,
  `eq_one_and_eq_one_of_mul_eq_one`, `eq_zero_and_eq_zero_of_add_eq_zero`.
- `oneAt`, `zeroAt`, `topAt`, `botAt`, `rightOneAt`, `rightZeroAt`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- Lines 322–351: `IsBand`,
  `IsUnitalBand`, `IsLeftRegularSemigroup`, `IsRightRegularSemigroup`,
  `band_comm_iff_isLeftRegularSemigroup_and_isRightRegularSemigroup`, `MulLE`, `AddLE`,
  `instIsPartialOrderMulLE`, `MulLE.mul_left`, `exists_leftRegular_monoid_not_mulLE_mul_right`.
- `\label{t:leftregEquiv}` (ll. 353–364): `monoid_isLeftRegularSemigroup_tfae`,
  `isPartialOrder_mulLE_iff_isBand_and_antisymm`, `isPartialOrder_mulLE_iff_isLeftRegularSemigroup`,
  `isBand_and_antisymm_mulLE_iff_isLeftRegularSemigroup`.
- Lines 380–386: `IMonoid`, `IMonoid.ofMulCompl`, `DeMorganDual`, `DeMorganDual.complMulEquiv`,
  `DeMorganDual.complEquiv`.
- `\label{def:imonoids}` (ll. 401–403): `IUband`, `BooleanIUband`.
- `\label{fact:noinverses}` (ll. 408–411): `eq_one_and_eq_one_of_mul_eq_one`,
  `eq_zero_and_eq_zero_of_add_eq_zero`.
- Lines 720–734: `oneAt`, `zeroAt`, `topAt`, `botAt`, `rightOneAt`, `rightZeroAt`,
  `compl_add_self`, `compl_mul_self`, `oneAt_op`, `zeroAt_op`.

## Source notes

- Lines 729–730 write `1 + x ≈ x` alongside `0 · x ≈ 0` when summarizing Section 4.3; the dual
  left-boundedness law is `1 + x ≈ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2503_10816

universe u v w

/-! ### Section 1: Bands, Unital Bands, and Left/Right-Regularity -/

/-- A semigroup `S` is a *band* if every element is multiplicatively idempotent (`x * x = x`). -/
class IsBand (S : Type*) [Semigroup S] : Prop where
  /-- Multiplicative idempotency `x * x = x`. -/
  mul_idem (x : S) : x * x = x

/-- Every element in a band is multiplicatively idempotent. -/
@[simp] theorem IsBand.mul_self {S : Type*} [Semigroup S] [IsBand S] (x : S) : x * x = x :=
  IsBand.mul_idem x

/-- A *unital band* (*uband*) is an idempotent monoid. -/
abbrev IsUnitalBand (M : Type*) [Monoid M] : Prop := IsBand M

/-- A semigroup `S` is *left-regular* if `x * y * x = x * y` (suffixed with `Semigroup` to avoid
colliding with Mathlib's elementwise `_root_.IsLeftRegular` cancellativity predicate). -/
class IsLeftRegularSemigroup (S : Type*) [Semigroup S] : Prop where
  /-- The left-regularity identity `x * y * x = x * y`. -/
  mul_mul_self (x y : S) : x * y * x = x * y

/-- A semigroup `S` is *right-regular* if `x * y * x = y * x` (suffixed with `Semigroup` to avoid
colliding with Mathlib's elementwise `_root_.IsRightRegular` cancellativity predicate). -/
class IsRightRegularSemigroup (S : Type*) [Semigroup S] : Prop where
  /-- The right-regularity identity `x * y * x = y * x`. -/
  mul_mul_self_right (x y : S) : x * y * x = y * x

section BandInstances
variable {S T : Type*} [Semigroup S] [Semigroup T]

/-- Every left-regular monoid is automatically a band (`x * x = x * 1 * x = x * 1 = x`). -/
instance instIsBandOfIsLeftRegularSemigroup {M : Type*} [Monoid M] [IsLeftRegularSemigroup M] :
    IsBand M := ⟨fun x ↦ by simpa only [mul_one] using IsLeftRegularSemigroup.mul_mul_self x 1⟩

/-- Every right-regular monoid is automatically a band (`x * x = x * 1 * x = 1 * x = x`). -/
instance instIsBandOfIsRightRegularSemigroup {M : Type*} [Monoid M] [IsRightRegularSemigroup M] :
    IsBand M :=
  ⟨fun x ↦ by simpa only [mul_one, one_mul] using IsRightRegularSemigroup.mul_mul_self_right x 1⟩

/-- `PUnit` is a band. -/
instance instIsBandPUnit : IsBand PUnit.{w + 1} := ⟨fun _ ↦ rfl⟩
/-- `PUnit` is a left-regular semigroup. -/
instance instIsLeftRegularSemigroupPUnit : IsLeftRegularSemigroup PUnit.{w + 1} := ⟨fun _ _ ↦ rfl⟩
/-- `PUnit` is a right-regular semigroup. -/
instance instIsRightRegularSemigroupPUnit : IsRightRegularSemigroup PUnit.{w + 1} := ⟨fun _ _ ↦ rfl⟩

/-- Binary products of bands are bands. -/
instance instIsBandProd [IsBand S] [IsBand T] : IsBand (S × T) :=
  ⟨fun p ↦ Prod.ext (IsBand.mul_self p.1) (IsBand.mul_self p.2)⟩
/-- Binary products of left-regular semigroups are left-regular. -/
instance instIsLeftRegularSemigroupProd [IsLeftRegularSemigroup S] [IsLeftRegularSemigroup T] :
    IsLeftRegularSemigroup (S × T) :=
  ⟨fun p q ↦ Prod.ext (IsLeftRegularSemigroup.mul_mul_self p.1 q.1)
    (IsLeftRegularSemigroup.mul_mul_self p.2 q.2)⟩
/-- Binary products of right-regular semigroups are right-regular. -/
instance instIsRightRegularSemigroupProd [IsRightRegularSemigroup S] [IsRightRegularSemigroup T] :
    IsRightRegularSemigroup (S × T) :=
  ⟨fun p q ↦ Prod.ext (IsRightRegularSemigroup.mul_mul_self_right p.1 q.1)
    (IsRightRegularSemigroup.mul_mul_self_right p.2 q.2)⟩

/-- Dependent products of bands are bands. -/
instance instIsBandPi {ι : Type*} {F : ι → Type*} [∀ i, Semigroup (F i)] [∀ i, IsBand (F i)] :
    IsBand (∀ i, F i) := ⟨fun f ↦ funext fun i ↦ IsBand.mul_self (f i)⟩
/-- Dependent products of left-regular semigroups are left-regular. -/
instance instIsLeftRegularSemigroupPi {ι : Type*} {F : ι → Type*} [∀ i, Semigroup (F i)]
    [∀ i, IsLeftRegularSemigroup (F i)] : IsLeftRegularSemigroup (∀ i, F i) :=
  ⟨fun f g ↦ funext fun i ↦ IsLeftRegularSemigroup.mul_mul_self (f i) (g i)⟩
/-- Dependent products of right-regular semigroups are right-regular. -/
instance instIsRightRegularSemigroupPi {ι : Type*} {F : ι → Type*} [∀ i, Semigroup (F i)]
    [∀ i, IsRightRegularSemigroup (F i)] : IsRightRegularSemigroup (∀ i, F i) :=
  ⟨fun f g ↦ funext fun i ↦ IsRightRegularSemigroup.mul_mul_self_right (f i) (g i)⟩

/-- Universe lifts of bands are bands. -/
instance instIsBandULift [IsBand S] : IsBand (ULift.{w} S) :=
  ⟨fun x ↦ ULift.ext (IsBand.mul_self x.down)⟩
/-- Universe lifts of left-regular semigroups are left-regular. -/
instance instIsLeftRegularSemigroupULift [IsLeftRegularSemigroup S] :
    IsLeftRegularSemigroup (ULift.{w} S) :=
  ⟨fun x y ↦ ULift.ext (IsLeftRegularSemigroup.mul_mul_self x.down y.down)⟩
/-- Universe lifts of right-regular semigroups are right-regular. -/
instance instIsRightRegularSemigroupULift [IsRightRegularSemigroup S] :
    IsRightRegularSemigroup (ULift.{w} S) :=
  ⟨fun x y ↦ ULift.ext (IsRightRegularSemigroup.mul_mul_self_right x.down y.down)⟩

/-- The multiplicative opposite of a band is a band. -/
instance instIsBandMulOpposite [IsBand S] : IsBand Sᵐᵒᵖ :=
  ⟨fun x ↦ MulOpposite.unop_injective (IsBand.mul_self x.unop)⟩
/-- The multiplicative opposite of a right-regular semigroup is left-regular. -/
instance instIsLeftRegularSemigroupMulOpposite [IsRightRegularSemigroup S] :
    IsLeftRegularSemigroup Sᵐᵒᵖ :=
  ⟨fun x y ↦ MulOpposite.unop_injective <| by
    simpa only [MulOpposite.unop_mul, mul_assoc] using
      IsRightRegularSemigroup.mul_mul_self_right x.unop y.unop⟩
/-- The multiplicative opposite of a left-regular semigroup is right-regular. -/
instance instIsRightRegularSemigroupMulOpposite [IsLeftRegularSemigroup S] :
    IsRightRegularSemigroup Sᵐᵒᵖ :=
  ⟨fun x y ↦ MulOpposite.unop_injective <| by
    simpa only [MulOpposite.unop_mul, mul_assoc] using
      IsLeftRegularSemigroup.mul_mul_self x.unop y.unop⟩

/-- `Sᵐᵒᵖ` is a band if and only if `S` is a band. -/
@[simp] theorem isBand_mulOpposite_iff : IsBand Sᵐᵒᵖ ↔ IsBand S :=
  ⟨fun h ↦ ⟨fun x ↦ MulOpposite.op_injective (@IsBand.mul_self Sᵐᵒᵖ _ h (MulOpposite.op x))⟩,
   fun _ ↦ inferInstance⟩

/-- `Sᵐᵒᵖ` is left-regular if and only if `S` is right-regular. -/
@[simp] theorem isLeftRegularSemigroup_mulOpposite_iff :
    IsLeftRegularSemigroup Sᵐᵒᵖ ↔ IsRightRegularSemigroup S :=
  ⟨fun h ↦ ⟨fun x y ↦ MulOpposite.op_injective <| by
      simpa only [MulOpposite.op_mul, mul_assoc] using
        @IsLeftRegularSemigroup.mul_mul_self Sᵐᵒᵖ _ h (MulOpposite.op x) (MulOpposite.op y)⟩,
   fun _ ↦ inferInstance⟩

/-- `Sᵐᵒᵖ` is right-regular if and only if `S` is left-regular. -/
@[simp] theorem isRightRegularSemigroup_mulOpposite_iff :
    IsRightRegularSemigroup Sᵐᵒᵖ ↔ IsLeftRegularSemigroup S :=
  ⟨fun h ↦ ⟨fun x y ↦ MulOpposite.op_injective <| by
      simpa only [MulOpposite.op_mul, mul_assoc] using
        @IsRightRegularSemigroup.mul_mul_self_right Sᵐᵒᵖ _ h (MulOpposite.op x) (MulOpposite.op y)⟩,
   fun _ ↦ inferInstance⟩

/-- A band is commutative if and only if it is both left-regular and right-regular. -/
theorem band_comm_iff_isLeftRegularSemigroup_and_isRightRegularSemigroup [IsBand S] :
    (∀ x y : S, x * y = y * x) ↔ IsLeftRegularSemigroup S ∧ IsRightRegularSemigroup S := by
  refine ⟨fun hc ↦ ⟨⟨fun x y ↦ ?_⟩, ⟨fun x y ↦ ?_⟩⟩, fun ⟨hl, hr⟩ x y ↦ ?_⟩
  · rw [hc x y, mul_assoc, IsBand.mul_self, hc y x]
  · rw [hc x y, mul_assoc, IsBand.mul_self]
  · exact (@IsLeftRegularSemigroup.mul_mul_self S _ hl x y).symm.trans
      (@IsRightRegularSemigroup.mul_mul_self_right S _ hr x y)

end BandInstances

/-! ### Section 2: Induced Multiplicative and Additive Orders -/

/-- The left-absorption relation `a ≤_* b` on a multiplicative type, defined by `a * b = b`. -/
def MulLE {M : Type*} [Mul M] (a b : M) : Prop := a * b = b
theorem mulLE_def {M : Type*} [Mul M] (a b : M) : MulLE a b = (a * b = b) := rfl
@[simp, grind =] theorem mulLE_iff {M : Type*} [Mul M] {a b : M} : MulLE a b ↔ a * b = b := Iff.rfl

/-- The left-absorption relation `a ≤_+ b` on an additive type, defined by `a + b = b`. -/
def AddLE {M : Type*} [Add M] (a b : M) : Prop := a + b = b
theorem addLE_def {M : Type*} [Add M] (a b : M) : AddLE a b = (a + b = b) := rfl
@[simp, grind =] theorem addLE_iff {M : Type*} [Add M] {a b : M} : AddLE a b ↔ a + b = b := Iff.rfl

section MulLEOrder

/-- `MulLE` is reflexive on any band. -/
instance instReflMulLE {S : Type*} [Semigroup S] [IsBand S] : Std.Refl (MulLE (M := S)) :=
  ⟨IsBand.mul_self⟩
/-- `MulLE` is transitive on any semigroup. -/
instance instIsTransMulLE {S : Type*} [Semigroup S] : IsTrans S MulLE :=
  ⟨fun _ _ _ hab hbc ↦ by rw [mulLE_iff] at hab hbc ⊢; rw [← hbc, ← mul_assoc, hab]⟩
/-- `MulLE` is a preorder on any band. -/
instance instIsPreorderMulLE {S : Type*} [Semigroup S] [IsBand S] : IsPreorder S MulLE where
/-- `MulLE` is antisymmetric on any left-regular band. -/
instance instAntisymmMulLE {S : Type*} [Semigroup S] [IsBand S] [IsLeftRegularSemigroup S] :
    Std.Antisymm (MulLE (M := S)) :=
  ⟨fun a b hab hba ↦ by
    rw [mulLE_iff] at hab hba
    calc a = a * (b * a) := by rw [hba, IsBand.mul_self]
      _ = b := by rw [← mul_assoc, IsLeftRegularSemigroup.mul_mul_self, hab]⟩
/-- Over any left-regular band, `MulLE` (`a * b = b`) is a partial order. -/
instance instIsPartialOrderMulLE {S : Type*} [Semigroup S] [IsBand S] [IsLeftRegularSemigroup S] :
    IsPartialOrder S MulLE where

/-- In any `MulOneClass`, `1` is the least element under `MulLE`. -/
theorem one_mulLE {M : Type*} [MulOneClass M] (a : M) : MulLE 1 a := one_mul a

/-- Over any left-regular semigroup, `MulLE` is compatible with multiplication on the left. -/
theorem MulLE.mul_left {S : Type*} [Semigroup S] [IsLeftRegularSemigroup S] {a b c : S}
    (h : MulLE a b) : MulLE (c * a) (c * b) := by
  rw [mulLE_iff] at h ⊢; rw [← mul_assoc, IsLeftRegularSemigroup.mul_mul_self, mul_assoc, h]

private inductive LeftRegThreeMonoid : Type | one | zero | eps deriving DecidableEq
private instance : Monoid LeftRegThreeMonoid where
  mul := fun | .one, y => y | .zero, _ => .zero | .eps, _ => .eps
  one := .one
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
private instance : IsLeftRegularSemigroup LeftRegThreeMonoid :=
  ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩

/-- Concrete 3-element witness demonstrating that `MulLE` on a left-regular monoid is not generally
compatible with multiplication on the right. -/
theorem exists_leftRegular_monoid_not_mulLE_mul_right :
    ∃ (M : Type) (_ : Monoid M) (_ : IsLeftRegularSemigroup M) (a b c : M),
      MulLE a b ∧ ¬ MulLE (a * c) (b * c) :=
  ⟨LeftRegThreeMonoid, inferInstance, inferInstance, .one, .zero, .eps, rfl, fun h ↦ nomatch h⟩

/-- For a monoid `M`, `IsPartialOrder M MulLE`, `IsBand M ∧ Std.Antisymm MulLE`, and
`IsLeftRegularSemigroup M` are equivalent. -/
theorem monoid_isLeftRegularSemigroup_tfae (M : Type*) [Monoid M] :
    List.TFAE [IsPartialOrder M MulLE, IsBand M ∧ Std.Antisymm (MulLE (M := M)),
      IsLeftRegularSemigroup M] := by
  tfae_have 1 → 2 := fun h ↦ ⟨⟨fun x ↦ @Std.Refl.refl M MulLE h.toRefl x⟩, h.toAntisymm⟩
  tfae_have 2 → 3 := fun ⟨hb, ha⟩ ↦ ⟨fun x y ↦
    @Std.Antisymm.antisymm M MulLE ha (x * y * x) (x * y)
      (by rw [mulLE_iff, mul_assoc, ← mul_assoc x x y, @IsBand.mul_self M _ hb x,
            @IsBand.mul_self M _ hb (x * y)])
      (by rw [mulLE_iff, ← mul_assoc, @IsBand.mul_self M _ hb (x * y)])⟩
  tfae_have 3 → 1 := fun _ ↦ inferInstance
  tfae_finish

/-- On a monoid `M`, `MulLE` is a partial order iff `M` is a band and `MulLE` is antisymmetric. -/
theorem isPartialOrder_mulLE_iff_isBand_and_antisymm {M : Type*} [Monoid M] :
    IsPartialOrder M MulLE ↔ IsBand M ∧ Std.Antisymm (MulLE (M := M)) :=
  (monoid_isLeftRegularSemigroup_tfae M).out 1 2

/-- On a monoid `M`, `MulLE` is a partial order iff `M` is left-regular. -/
theorem isPartialOrder_mulLE_iff_isLeftRegularSemigroup {M : Type*} [Monoid M] :
    IsPartialOrder M MulLE ↔ IsLeftRegularSemigroup M :=
  (monoid_isLeftRegularSemigroup_tfae M).out 1 3

/-- On a monoid `M`, `M` is a band with antisymmetric `MulLE` iff `M` is left-regular. -/
theorem isBand_and_antisymm_mulLE_iff_isLeftRegularSemigroup {M : Type*} [Monoid M] :
    IsBand M ∧ Std.Antisymm (MulLE (M := M)) ↔ IsLeftRegularSemigroup M :=
  (monoid_isLeftRegularSemigroup_tfae M).out 2 3

end MulLEOrder

/-! ### Section 3: Monoids with Involution (`IMonoid`) and De Morgan Duality -/

/-- A *monoid with involution* (*i-monoid*) is a monoid `(M, *, 1)` equipped with an involutive
unary operation `ᶜ` (`xᶜᶜ = x`), together with the De Morgan dual constant `0 = 1ᶜ` and binary
operation `x + y = (xᶜ * yᶜ)ᶜ`. -/
class IMonoid (M : Type*) extends Monoid M, Compl M, Add M, Zero M where
  /-- Involution law `xᶜᶜ = x`. -/
  compl_compl (x : M) : xᶜᶜ = x
  /-- Disjunctive unit defined as the involution of the multiplicative unit: `0 = 1ᶜ`. -/
  zero_eq_compl_one : (0 : M) = (1 : M)ᶜ
  /-- Addition defined as the De Morgan dual of multiplication: `x + y = (xᶜ * yᶜ)ᶜ`. -/
  add_eq_compl_mul_compl (x y : M) : x + y = (xᶜ * yᶜ)ᶜ

namespace IMonoid

/-- Build an `IMonoid M` from `[Monoid M] [Compl M]` and `∀ x, xᶜᶜ = x` by setting `0 := 1ᶜ` and
`x + y := (xᶜ * yᶜ)ᶜ`. -/
@[reducible] def ofMulCompl (M : Type*) [Monoid M] [Compl M] (compl_compl : ∀ x : M, xᶜᶜ = x) :
    IMonoid M where
  zero := (1 : M)ᶜ
  add x y := (xᶜ * yᶜ)ᶜ
  compl_compl := compl_compl
  zero_eq_compl_one := rfl
  add_eq_compl_mul_compl _ _ := rfl

section Calculus
variable {M : Type*} [IMonoid M]

@[simp] theorem compl_compl_eq (x : M) : xᶜᶜ = x := compl_compl x
@[simp] theorem compl_one : (1 : M)ᶜ = 0 := zero_eq_compl_one.symm
@[simp] theorem compl_zero : (0 : M)ᶜ = 1 := by rw [zero_eq_compl_one, compl_compl]
@[simp] theorem compl_add (x y : M) : (x + y)ᶜ = xᶜ * yᶜ := by
  rw [add_eq_compl_mul_compl, compl_compl]
@[simp] theorem compl_mul (x y : M) : (x * y)ᶜ = xᶜ + yᶜ := by
  rw [add_eq_compl_mul_compl, compl_compl, compl_compl]
/-- Multiplication expressed as the De Morgan dual of addition: `x * y = (xᶜ + yᶜ)ᶜ`. -/
theorem mul_eq_compl_add_compl (x y : M) : x * y = (xᶜ + yᶜ)ᶜ := by
  rw [compl_add, compl_compl, compl_compl]

/-- Complement is an involution on `M`. -/
theorem compl_involutive : Function.Involutive (compl : M → M) := compl_compl
/-- Complement is injective on `M`. -/
theorem compl_injective : Function.Injective (compl : M → M) := compl_involutive.injective
/-- Complement is surjective on `M`. -/
theorem compl_surjective : Function.Surjective (compl : M → M) := compl_involutive.surjective
/-- Complement is bijective on `M`. -/
theorem compl_bijective : Function.Bijective (compl : M → M) := compl_involutive.bijective
@[simp] theorem compl_inj {x y : M} : xᶜ = yᶜ ↔ x = y := compl_injective.eq_iff
/-- Moving involutive complement across equality: `xᶜ = y ↔ x = yᶜ`. -/
theorem compl_eq_iff_eq_compl {x y : M} : xᶜ = y ↔ x = yᶜ :=
  ⟨fun h ↦ by rw [← h, compl_compl], fun h ↦ by rw [h, compl_compl]⟩

/-- Associativity of the De Morgan dual operation `+` in any `IMonoid`. -/
theorem add_assoc (x y z : M) : x + y + z = x + (y + z) :=
  compl_injective <| by simp only [compl_add, mul_assoc]
@[simp] theorem zero_add (x : M) : 0 + x = x := by
  rw [add_eq_compl_mul_compl, compl_zero, one_mul, compl_compl]
@[simp] theorem add_zero (x : M) : x + 0 = x := by
  rw [add_eq_compl_mul_compl, compl_zero, mul_one, compl_compl]
theorem zero_addLE (x : M) : AddLE 0 x := zero_add x
/-- Complement swaps `AddLE` and `MulLE`: `AddLE a b ↔ MulLE aᶜ bᶜ`. -/
theorem addLE_iff_mulLE_compl {a b : M} : AddLE a b ↔ MulLE aᶜ bᶜ := by
  rw [addLE_iff, mulLE_iff, ← compl_inj, compl_add]
end Calculus
end IMonoid

section IMonoidInstances

/-- Pointwise complement on `Mᵐᵒᵖ`. -/
scoped instance instComplMulOpposite {M : Type*} [Compl M] : Compl Mᵐᵒᵖ :=
  ⟨fun x ↦ MulOpposite.op x.unopᶜ⟩
@[scoped simp] theorem MulOpposite.op_compl {M : Type*} [Compl M] (x : M) :
    (MulOpposite.op x)ᶜ = MulOpposite.op xᶜ := rfl
@[scoped simp] theorem MulOpposite.unop_compl {M : Type*} [Compl M] (x : Mᵐᵒᵖ) :
    xᶜ.unop = x.unopᶜ := rfl

/-- `IMonoid` structure on `Mᵐᵒᵖ`, reversing both `*` and its De Morgan dual `+`. -/
instance instIMonoidMulOpposite {M : Type*} [IMonoid M] : IMonoid Mᵐᵒᵖ where
  add x y := MulOpposite.op (y.unop + x.unop)
  compl_compl x := MulOpposite.unop_injective (IMonoid.compl_compl x.unop)
  zero_eq_compl_one := MulOpposite.unop_injective IMonoid.zero_eq_compl_one
  add_eq_compl_mul_compl x y :=
    MulOpposite.unop_injective (IMonoid.add_eq_compl_mul_compl y.unop x.unop)

/-- Terminal `IMonoid` structure on `PUnit`. -/
instance instIMonoidPUnit : IMonoid PUnit.{w + 1} :=
  { compl := fun _ ↦ PUnit.unit, compl_compl := fun _ ↦ rfl, zero_eq_compl_one := rfl,
    add_eq_compl_mul_compl := fun _ _ ↦ rfl }

/-- Coordinatewise `IMonoid` structure on `M × N`. -/
instance instIMonoidProd {M N : Type*} [IMonoid M] [IMonoid N] : IMonoid (M × N) where
  compl_compl p := Prod.ext (IMonoid.compl_compl p.1) (IMonoid.compl_compl p.2)
  zero_eq_compl_one := Prod.ext IMonoid.zero_eq_compl_one IMonoid.zero_eq_compl_one
  add_eq_compl_mul_compl p q :=
    Prod.ext (IMonoid.add_eq_compl_mul_compl p.1 q.1) (IMonoid.add_eq_compl_mul_compl p.2 q.2)

/-- Coordinatewise `IMonoid` structure on `∀ i, F i`. -/
instance instIMonoidPi {ι : Type*} {F : ι → Type*} [∀ i, IMonoid (F i)] : IMonoid (∀ i, F i) where
  compl_compl f := funext fun i ↦ IMonoid.compl_compl (f i)
  zero_eq_compl_one := funext fun _ ↦ IMonoid.zero_eq_compl_one
  add_eq_compl_mul_compl f g := funext fun i ↦ IMonoid.add_eq_compl_mul_compl (f i) (g i)

/-- Universe-lifted `IMonoid` structure on `ULift.{w} M`. -/
instance instIMonoidULift {M : Type*} [IMonoid M] : IMonoid (ULift.{w} M) where
  compl_compl x := ULift.ext (IMonoid.compl_compl x.down)
  zero_eq_compl_one := ULift.ext IMonoid.zero_eq_compl_one
  add_eq_compl_mul_compl x y := ULift.ext (IMonoid.add_eq_compl_mul_compl x.down y.down)

end IMonoidInstances

/-- Type synonym `M^∂` equipping an `IMonoid` with its De Morgan dual structure, swapping
multiplication with addition and `1` with `0` while keeping the same involution `ᶜ`. -/
def DeMorganDual (M : Type*) : Type _ := M

namespace DeMorganDual

/-- Identity equivalence `M ≃ DeMorganDual M` into the De Morgan dual type synonym. -/
def toDual {M : Type*} : M ≃ DeMorganDual M := Equiv.refl M
/-- Identity equivalence `DeMorganDual M ≃ M` out of the De Morgan dual type synonym. -/
def ofDual {M : Type*} : DeMorganDual M ≃ M := Equiv.refl M

@[simp] theorem toDual_symm {M : Type*} : (@toDual M).symm = ofDual := rfl
@[simp] theorem ofDual_symm {M : Type*} : (@ofDual M).symm = toDual := rfl
@[simp] theorem toDual_ofDual {M : Type*} (x : DeMorganDual M) : toDual (ofDual x) = x := rfl
@[simp] theorem ofDual_toDual {M : Type*} (x : M) : ofDual (toDual x) = x := rfl
theorem toDual_inj {M : Type*} {x y : M} : toDual x = toDual y ↔ x = y := Iff.rfl
theorem ofDual_inj {M : Type*} {x y : DeMorganDual M} :
    ofDual x = ofDual y ↔ x = y := Iff.rfl

/-- `Nonempty` transfers to `DeMorganDual M`. -/
instance instNonempty {M : Type*} [h : Nonempty M] : Nonempty (DeMorganDual M) := h
/-- `Subsingleton` transfers to `DeMorganDual M`. -/
instance instSubsingleton {M : Type*} [h : Subsingleton M] : Subsingleton (DeMorganDual M) := h
/-- `Nontrivial` transfers to `DeMorganDual M`. -/
instance instNontrivial {M : Type*} [h : Nontrivial M] : Nontrivial (DeMorganDual M) := h
/-- `DecidableEq` transfers to `DeMorganDual M`. -/
instance instDecidableEq {M : Type*} [h : DecidableEq M] : DecidableEq (DeMorganDual M) := h
/-- `Fintype` transfers to `DeMorganDual M`. -/
instance instFintype {M : Type*} [h : Fintype M] : Fintype (DeMorganDual M) := h

/-- De Morgan dual `IMonoid` structure on `DeMorganDual M`, where dual `*` is `+`, dual `+` is `*`,
dual `1` is `0`, dual `0` is `1`, and dual `ᶜ` is `ᶜ`. -/
instance instIMonoid {M : Type*} [IMonoid M] : IMonoid (DeMorganDual M) where
  mul x y := toDual (ofDual x + ofDual y)
  one := toDual 0
  add x y := toDual (ofDual x * ofDual y)
  zero := toDual 1
  compl x := toDual (ofDual x)ᶜ
  mul_assoc x y z := IMonoid.add_assoc (ofDual x) (ofDual y) (ofDual z)
  one_mul x := IMonoid.zero_add (ofDual x)
  mul_one x := IMonoid.add_zero (ofDual x)
  compl_compl x := IMonoid.compl_compl (ofDual x)
  zero_eq_compl_one := (IMonoid.compl_zero (M := M)).symm
  add_eq_compl_mul_compl x y := IMonoid.mul_eq_compl_add_compl (ofDual x) (ofDual y)

section DualSimp
variable {M : Type*} [IMonoid M]
@[simp] theorem toDual_zero : toDual (1 : M) = (0 : DeMorganDual M) := rfl
@[simp] theorem toDual_one : toDual (0 : M) = (1 : DeMorganDual M) := rfl
@[simp] theorem ofDual_zero : ofDual (0 : DeMorganDual M) = (1 : M) := rfl
@[simp] theorem ofDual_one : ofDual (1 : DeMorganDual M) = (0 : M) := rfl
@[simp] theorem toDual_add (x y : M) : toDual (x + y) = toDual x * toDual y := rfl
@[simp] theorem toDual_mul (x y : M) : toDual (x * y) = toDual x + toDual y := rfl
@[simp] theorem ofDual_mul (x y : DeMorganDual M) : ofDual (x * y) = ofDual x + ofDual y := rfl
@[simp] theorem ofDual_add (x y : DeMorganDual M) : ofDual (x + y) = ofDual x * ofDual y := rfl
@[simp] theorem toDual_compl (x : M) : toDual xᶜ = (toDual x)ᶜ := rfl
@[simp] theorem ofDual_compl (x : DeMorganDual M) : ofDual xᶜ = (ofDual x)ᶜ := rfl
end DualSimp

/-- Double `DeMorganDual` recovers the exact same `Mul` operation by `rfl`. -/
theorem dual_dual_toMul (M : Type*) [H : IMonoid M] :
    (@instIMonoid (DeMorganDual M) (@instIMonoid M H)).toMul = H.toMul := rfl
/-- Double `DeMorganDual` recovers the exact same `One` constant by `rfl`. -/
theorem dual_dual_toOne (M : Type*) [H : IMonoid M] :
    (@instIMonoid (DeMorganDual M) (@instIMonoid M H)).toOne = H.toOne := rfl
/-- Double `DeMorganDual` recovers the exact same `Add` operation by `rfl`. -/
theorem dual_dual_toAdd (M : Type*) [H : IMonoid M] :
    (@instIMonoid (DeMorganDual M) (@instIMonoid M H)).toAdd = H.toAdd := rfl
/-- Double `DeMorganDual` recovers the exact same `Zero` constant by `rfl`. -/
theorem dual_dual_toZero (M : Type*) [H : IMonoid M] :
    (@instIMonoid (DeMorganDual M) (@instIMonoid M H)).toZero = H.toZero := rfl
/-- Double `DeMorganDual` recovers the exact same `Compl` operation by `rfl`. -/
theorem dual_dual_toCompl (M : Type*) [H : IMonoid M] :
    (@instIMonoid (DeMorganDual M) (@instIMonoid M H)).toCompl = H.toCompl := rfl

/-- Canonical monoid isomorphism `x ↦ toDual xᶜ` from an i-monoid `M` to `DeMorganDual M`. -/
def complMulEquiv (M : Type*) [IMonoid M] : M ≃* DeMorganDual M where
  toFun x := toDual xᶜ
  invFun y := (ofDual y)ᶜ
  left_inv x := IMonoid.compl_compl x
  right_inv y := IMonoid.compl_compl (ofDual y)
  map_mul' x y := by simp only [IMonoid.compl_mul, toDual_add]

theorem complMulEquiv_def (M : Type*) [IMonoid M] :
    (complMulEquiv M : M → DeMorganDual M) = fun x ↦ toDual xᶜ := rfl
@[simp] theorem complMulEquiv_apply {M : Type*} [IMonoid M] (x : M) :
    complMulEquiv M x = toDual xᶜ := rfl
@[simp] theorem complMulEquiv_symm_apply {M : Type*} [IMonoid M] (y : DeMorganDual M) :
    (complMulEquiv M).symm y = (ofDual y)ᶜ := rfl

end DeMorganDual

/-! ### Section 4: Unital Bands with Involution (`IUband`), `BooleanIUband`, and Remark 3.3 -/

/-- A *unital band with involution* (*i-uband*) is an idempotent i-monoid (`x * x = x`). -/
class IUband (M : Type*) extends IMonoid M where
  /-- Multiplicative idempotency `x * x = x`. -/
  mul_idem (x : M) : x * x = x

/-- Every `IUband` is a band (`IsBand`). -/
instance instIsBandOfIUband {M : Type*} [IUband M] : IsBand M := ⟨IUband.mul_idem⟩

namespace IUband

/-- Build an `IUband M` from an idempotent `Monoid M` and an involutive complement `ᶜ`. -/
@[reducible] def ofMulCompl (M : Type*) [Monoid M] [Compl M] (compl_compl : ∀ x : M, xᶜᶜ = x)
    (mul_idem : ∀ x : M, x * x = x) : IUband M :=
  { IMonoid.ofMulCompl M compl_compl with mul_idem := mul_idem }

/-- Multiplicative idempotency `x * x = x` in an `IUband` (simplified via `IsBand.mul_self`). -/
theorem mul_self {M : Type*} [IUband M] (x : M) : x * x = x := IsBand.mul_self x
/-- Additive idempotency `x + x = x` in any `IUband`. -/
@[simp] theorem add_self {M : Type*} [IUband M] (x : M) : x + x = x := by
  rw [IMonoid.add_eq_compl_mul_compl, IsBand.mul_self, IMonoid.compl_compl]

end IUband

section IUbandInstances
/-- `IUband` structure on `Mᵐᵒᵖ`. -/
instance instIUbandMulOpposite {M : Type*} [IUband M] : IUband Mᵐᵒᵖ := ⟨IsBand.mul_self⟩
/-- `IUband` structure on `DeMorganDual M`. -/
instance instIUbandDeMorganDual {M : Type*} [IUband M] : IUband (DeMorganDual M) :=
  ⟨fun x ↦ IUband.add_self (DeMorganDual.ofDual x)⟩
/-- Terminal `IUband` structure on `PUnit`. -/
instance instIUbandPUnit : IUband PUnit.{w + 1} := ⟨fun _ ↦ rfl⟩
/-- Coordinatewise `IUband` structure on `M × N`. -/
instance instIUbandProd {M N : Type*} [IUband M] [IUband N] : IUband (M × N) := ⟨IsBand.mul_self⟩
/-- Coordinatewise `IUband` structure on `∀ i, F i`. -/
instance instIUbandPi {ι : Type*} {F : ι → Type*} [∀ i, IUband (F i)] : IUband (∀ i, F i) :=
  ⟨IsBand.mul_self⟩
/-- Universe-lifted `IUband` structure on `ULift.{w} M`. -/
instance instIUbandULift {M : Type*} [IUband M] : IUband (ULift.{w} M) := ⟨IsBand.mul_self⟩
end IUbandInstances

/-- Type wrapper equipping any Mathlib `BooleanAlgebra` with its canonical `IUband` structure
(`+ := ⊔`, `* := ⊓`, `ᶜ := ᶜ`, `0 := ⊥`, `1 := ⊤`). -/
structure BooleanIUband (B : Type*) where
  /-- Underlying element of the Boolean algebra `B`. -/
  ofBool : B
  deriving DecidableEq

namespace BooleanIUband

/-- Extensionality for `BooleanIUband B`. -/
theorem ext {B : Type*} {x y : BooleanIUband B} (h : x.ofBool = y.ofBool) : x = y := by
  cases x; cases y; exact congrArg mk h

/-- Canonical equivalence `BooleanIUband B ≃ B`. -/
def equivBool (B : Type*) : BooleanIUband B ≃ B := ⟨ofBool, fun b ↦ ⟨b⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Nonempty` transfers to `BooleanIUband B`. -/
instance instNonempty {B : Type*} [h : Nonempty B] : Nonempty (BooleanIUband B) := h.map mk
/-- `Nontrivial` transfers to `BooleanIUband B`. -/
instance instNontrivial {B : Type*} [Nontrivial B] : Nontrivial (BooleanIUband B) :=
  (equivBool B).symm.injective.nontrivial
/-- `Subsingleton` transfers to `BooleanIUband B`. -/
instance instSubsingleton {B : Type*} [Subsingleton B] : Subsingleton (BooleanIUband B) :=
  (equivBool B).injective.subsingleton
/-- `Inhabited` transfers to `BooleanIUband B`. -/
instance instInhabited {B : Type*} [Inhabited B] : Inhabited (BooleanIUband B) := ⟨⟨default⟩⟩
/-- `Fintype` transfers to `BooleanIUband B`. -/
instance instFintype {B : Type*} [Fintype B] : Fintype (BooleanIUband B) :=
  Fintype.ofEquiv B (equivBool B).symm

/-- Every `BooleanAlgebra` induces a canonical `IUband` structure on `BooleanIUband B` with
`+ := ⊔`, `* := ⊓`, `ᶜ := ᶜ`, `0 := ⊥`, and `1 := ⊤`. -/
instance instIUband {B : Type*} [BooleanAlgebra B] : IUband (BooleanIUband B) where
  mul x y := ⟨x.ofBool ⊓ y.ofBool⟩
  one := ⟨⊤⟩
  add x y := ⟨x.ofBool ⊔ y.ofBool⟩
  zero := ⟨⊥⟩
  compl x := ⟨x.ofBoolᶜ⟩
  mul_assoc x y z := ext (inf_assoc x.ofBool y.ofBool z.ofBool)
  one_mul x := ext (top_inf_eq x.ofBool)
  mul_one x := ext (inf_top_eq x.ofBool)
  compl_compl x := ext (_root_.compl_compl x.ofBool)
  zero_eq_compl_one := ext compl_top.symm
  add_eq_compl_mul_compl x y := ext <| by
    change x.ofBool ⊔ y.ofBool = (x.ofBoolᶜ ⊓ y.ofBoolᶜ)ᶜ
    simp only [compl_inf, _root_.compl_compl]
  mul_idem x := ext (inf_idem x.ofBool)

section Simp
variable {B : Type*} [BooleanAlgebra B]
@[simp] theorem ofBool_one : (1 : BooleanIUband B).ofBool = ⊤ := rfl
@[simp] theorem ofBool_zero : (0 : BooleanIUband B).ofBool = ⊥ := rfl
@[simp] theorem ofBool_mul (x y : BooleanIUband B) : (x * y).ofBool = x.ofBool ⊓ y.ofBool := rfl
@[simp] theorem ofBool_add (x y : BooleanIUband B) : (x + y).ofBool = x.ofBool ⊔ y.ofBool := rfl
@[simp] theorem ofBool_compl (x : BooleanIUband B) : xᶜ.ofBool = x.ofBoolᶜ := rfl
end Simp

end BooleanIUband

/-- In any unital band, `x * y = 1` implies `x = 1 ∧ y = 1`. -/
theorem eq_one_and_eq_one_of_mul_eq_one {M : Type*} [Monoid M] [IsBand M] {x y : M}
    (h : x * y = 1) : x = 1 ∧ y = 1 := by
  have hx : x = 1 := by rw [← mul_one x, ← h, ← mul_assoc, IsBand.mul_self, h]
  exact ⟨hx, by simpa only [hx, one_mul] using h⟩

/-- Dual form of absence of inverses in an `IUband`: `x + y = 0` implies `x = 0 ∧ y = 0`. -/
theorem eq_zero_and_eq_zero_of_add_eq_zero {M : Type*} [IUband M] {x y : M}
    (h : x + y = 0) : x = 0 ∧ y = 0 := by
  have hc : xᶜ * yᶜ = 1 := by rw [← IMonoid.compl_add, h, IMonoid.compl_zero]
  obtain ⟨hx, hy⟩ := eq_one_and_eq_one_of_mul_eq_one hc
  exact ⟨IMonoid.compl_eq_iff_eq_compl.mp hx ▸ IMonoid.compl_one,
    IMonoid.compl_eq_iff_eq_compl.mp hy ▸ IMonoid.compl_one⟩

/-! ### Section 5: Local Constants and Local Extrema -/

section LocalOperations

/-- Local unit operation `1_x := x + 1` in an `IMonoid`. -/
def oneAt {M : Type*} [IMonoid M] (x : M) : M := x + 1
theorem oneAt_def {M : Type*} [IMonoid M] (x : M) : oneAt x = x + 1 := rfl
/-- Local zero operation `0_x := x * 0` in an `IMonoid`. -/
def zeroAt {M : Type*} [IMonoid M] (x : M) : M := x * 0
theorem zeroAt_def {M : Type*} [IMonoid M] (x : M) : zeroAt x = x * 0 := rfl
/-- Local top (extremum) operation `t_x := x + xᶜ` in an `IMonoid`. -/
def topAt {M : Type*} [IMonoid M] (x : M) : M := x + xᶜ
theorem topAt_def {M : Type*} [IMonoid M] (x : M) : topAt x = x + xᶜ := rfl
/-- Local bottom (extremum) operation `f_x := x * xᶜ` in an `IMonoid`. -/
def botAt {M : Type*} [IMonoid M] (x : M) : M := x * xᶜ
theorem botAt_def {M : Type*} [IMonoid M] (x : M) : botAt x = x * xᶜ := rfl
/-- Mirrored local unit operation `1 + x` in an `IMonoid`. -/
def rightOneAt {M : Type*} [IMonoid M] (x : M) : M := 1 + x
theorem rightOneAt_def {M : Type*} [IMonoid M] (x : M) : rightOneAt x = 1 + x := rfl
/-- Mirrored local zero operation `0 * x` in an `IMonoid`. -/
def rightZeroAt {M : Type*} [IMonoid M] (x : M) : M := 0 * x
theorem rightZeroAt_def {M : Type*} [IMonoid M] (x : M) : rightZeroAt x = 0 * x := rfl

section IMonoidLocalLemmas
variable {M : Type*} [IMonoid M]
@[simp] theorem compl_oneAt (x : M) : (oneAt x)ᶜ = zeroAt xᶜ := by
  rw [oneAt_def, IMonoid.compl_add, IMonoid.compl_one, zeroAt_def]
@[simp] theorem compl_zeroAt (x : M) : (zeroAt x)ᶜ = oneAt xᶜ := by
  rw [zeroAt_def, IMonoid.compl_mul, IMonoid.compl_zero, oneAt_def]
@[simp] theorem compl_rightOneAt (x : M) : (rightOneAt x)ᶜ = rightZeroAt xᶜ := by
  rw [rightOneAt_def, IMonoid.compl_add, IMonoid.compl_one, rightZeroAt_def]
@[simp] theorem compl_rightZeroAt (x : M) : (rightZeroAt x)ᶜ = rightOneAt xᶜ := by
  rw [rightZeroAt_def, IMonoid.compl_mul, IMonoid.compl_zero, rightOneAt_def]
@[simp] theorem compl_topAt (x : M) : (topAt x)ᶜ = botAt xᶜ := by
  rw [topAt_def, IMonoid.compl_add, botAt_def]
@[simp] theorem compl_botAt (x : M) : (botAt x)ᶜ = topAt xᶜ := by
  rw [botAt_def, IMonoid.compl_mul, topAt_def]
/-- Mirrored local top `xᶜ + x` equals `topAt xᶜ`. -/
theorem compl_add_self (x : M) : xᶜ + x = topAt xᶜ := by rw [topAt_def, IMonoid.compl_compl]
/-- Mirrored local bottom `xᶜ * x` equals `botAt xᶜ`. -/
theorem compl_mul_self (x : M) : xᶜ * x = botAt xᶜ := by rw [botAt_def, IMonoid.compl_compl]
@[simp] theorem oneAt_zero : oneAt (0 : M) = 1 := by rw [oneAt_def, IMonoid.zero_add]
@[simp] theorem zeroAt_one : zeroAt (1 : M) = 0 := by rw [zeroAt_def, one_mul]
@[simp] theorem rightOneAt_zero : rightOneAt (0 : M) = 1 := by rw [rightOneAt_def, IMonoid.add_zero]
@[simp] theorem rightZeroAt_one : rightZeroAt (1 : M) = 0 := by rw [rightZeroAt_def, mul_one]
@[simp] theorem oneAt_op (x : M) : oneAt (MulOpposite.op x) = MulOpposite.op (rightOneAt x) := rfl
@[simp] theorem zeroAt_op (x : M) :
    zeroAt (MulOpposite.op x) = MulOpposite.op (rightZeroAt x) := rfl
@[simp] theorem rightOneAt_op (x : M) :
    rightOneAt (MulOpposite.op x) = MulOpposite.op (oneAt x) := rfl
@[simp] theorem rightZeroAt_op (x : M) :
    rightZeroAt (MulOpposite.op x) = MulOpposite.op (zeroAt x) := rfl
@[simp] theorem topAt_op (x : M) : topAt (MulOpposite.op x) = MulOpposite.op (topAt xᶜ) :=
  MulOpposite.unop_injective (compl_add_self x)
@[simp] theorem botAt_op (x : M) : botAt (MulOpposite.op x) = MulOpposite.op (botAt xᶜ) :=
  MulOpposite.unop_injective (compl_mul_self x)
end IMonoidLocalLemmas

section IUbandLocalLemmas
variable {M : Type*} [IUband M]
@[simp] theorem oneAt_one : oneAt (1 : M) = 1 := by rw [oneAt_def, IUband.add_self]
@[simp] theorem zeroAt_zero : zeroAt (0 : M) = 0 := by rw [zeroAt_def, IsBand.mul_self]
@[simp] theorem rightOneAt_one : rightOneAt (1 : M) = 1 := by rw [rightOneAt_def, IUband.add_self]
@[simp] theorem rightZeroAt_zero : rightZeroAt (0 : M) = 0 := by
  rw [rightZeroAt_def, IsBand.mul_self]
@[simp] theorem oneAt_oneAt (x : M) : oneAt (oneAt x) = oneAt x := by
  rw [oneAt_def, oneAt_def, IMonoid.add_assoc, IUband.add_self]
@[simp] theorem zeroAt_zeroAt (x : M) : zeroAt (zeroAt x) = zeroAt x := by
  rw [zeroAt_def, zeroAt_def, mul_assoc, IsBand.mul_self]
@[simp] theorem rightOneAt_rightOneAt (x : M) : rightOneAt (rightOneAt x) = rightOneAt x := by
  rw [rightOneAt_def, rightOneAt_def, ← IMonoid.add_assoc, IUband.add_self]
@[simp] theorem rightZeroAt_rightZeroAt (x : M) : rightZeroAt (rightZeroAt x) = rightZeroAt x := by
  rw [rightZeroAt_def, rightZeroAt_def, ← mul_assoc, IsBand.mul_self]
end IUbandLocalLemmas
end LocalOperations


end Papers.arxiv_2503_10816
