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

public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect
public import Papers.arxiv_2503_10816.Signatures

/-!
# Absorption Orders, Two-Element Unital Bands with Involution, and Variety Atoms

This module formalizes the `DeMorganDual` regularity transfers, additive and mirrored absorption
orders (`AddLE`, `RightMulLE`, `RightAddLE`), the two-element i-ubands `C2` and `Two`, and the
atomicity of `slCloseds` (`SL = V(C2)`) and `baCloseds` (`BA = V(Two)`) in the subvariety lattice
of i-ubands for `arXiv:2503.10816` (*On the structure and theory of McCarthy algebras*).

## Main declarations

- `instIsLeftRegularSemigroupDeMorganDual`, `instIsRightRegularSemigroupDeMorganDual`,
  `instIsPartialOrderAddLE`, `AddLE.add_left`, `RightMulLE`, `RightAddLE`,
  `instIsPartialOrderRightAddLE`.
- `C2`, `Two`, `Two.equivBooleanIUbandBool`, `xor_equiv_c2_or_two_of_card_eq_two`, `slCloseds`,
  `baCloseds`, `Two.embedOfOneNeZero`, `unitPointCongruence`, `unitPointQuotientEquivC2`,
  `bot_lt_iff_slCloseds_le_or_baCloseds_le`, `isAtom_slCloseds`, `isAtom_baCloseds`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- `\label{t:leftregEquiv}` (ll. 351, 614): `instIsPartialOrderAddLE`,
  `isPartialOrder_addLE_iff_isLeftRegularSemigroup`, `RightMulLE`, `RightAddLE`,
  `instIsPartialOrderRightAddLE`.
- `\mathsf{SL}`, `\mathsf{BA}` (ll. 415–420): `C2`, `Two`, `Two.equivBooleanIUbandBool`,
  `xor_equiv_c2_or_two_of_card_eq_two`, `slCloseds`, `baCloseds`, `Two.embedOfOneNeZero`,
  `unitPointCongruence`, `unitPointQuotientEquivC2`, `bot_lt_iff_slCloseds_le_or_baCloseds_le`,
  `isAtom_slCloseds`, `isAtom_baCloseds`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_10816

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Section 1: `DeMorganDual` Regularity, `AddLE` Order, and Mirrored Absorption Orders -/

section DeMorganDualRegularity
variable {M : Type*} [IMonoid M]

/-- The De Morgan dual of a band i-monoid is a band. -/
instance instIsBandDeMorganDual [IsBand M] : IsBand (DeMorganDual M) :=
  ⟨fun x ↦ (DeMorganDual.complMulEquiv M).symm.injective <| by simp only [map_mul, IsBand.mul_self]⟩
@[simp] theorem isBand_deMorganDual_iff : IsBand (DeMorganDual M) ↔ IsBand M :=
  ⟨fun h ↦ ⟨fun x ↦ (DeMorganDual.complMulEquiv M).injective <| by
      simpa only [map_mul] using
        @IsBand.mul_self (DeMorganDual M) _ h (DeMorganDual.complMulEquiv M x)⟩,
   fun _ ↦ inferInstance⟩
/-- The De Morgan dual of a left-regular i-monoid is left-regular. -/
instance instIsLeftRegularSemigroupDeMorganDual [IsLeftRegularSemigroup M] :
    IsLeftRegularSemigroup (DeMorganDual M) :=
  ⟨fun x y ↦ (DeMorganDual.complMulEquiv M).symm.injective <| by
    simp only [map_mul, IsLeftRegularSemigroup.mul_mul_self]⟩
@[simp] theorem isLeftRegularSemigroup_deMorganDual_iff :
    IsLeftRegularSemigroup (DeMorganDual M) ↔ IsLeftRegularSemigroup M :=
  ⟨fun h ↦ ⟨fun x y ↦ (DeMorganDual.complMulEquiv M).injective <| by
      simpa only [map_mul] using @IsLeftRegularSemigroup.mul_mul_self (DeMorganDual M) _ h
        (DeMorganDual.complMulEquiv M x) (DeMorganDual.complMulEquiv M y)⟩,
   fun _ ↦ inferInstance⟩
/-- The De Morgan dual of a right-regular i-monoid is right-regular. -/
instance instIsRightRegularSemigroupDeMorganDual [IsRightRegularSemigroup M] :
    IsRightRegularSemigroup (DeMorganDual M) :=
  ⟨fun x y ↦ (DeMorganDual.complMulEquiv M).symm.injective <| by
    simp only [map_mul, IsRightRegularSemigroup.mul_mul_self_right]⟩
@[simp] theorem isRightRegularSemigroup_deMorganDual_iff :
    IsRightRegularSemigroup (DeMorganDual M) ↔ IsRightRegularSemigroup M :=
  ⟨fun h ↦ ⟨fun x y ↦ (DeMorganDual.complMulEquiv M).injective <| by
      simpa only [map_mul] using @IsRightRegularSemigroup.mul_mul_self_right (DeMorganDual M) _ h
        (DeMorganDual.complMulEquiv M x) (DeMorganDual.complMulEquiv M y)⟩,
   fun _ ↦ inferInstance⟩
@[simp] theorem topAt_one : topAt (1 : M) = 1 := by
  rw [topAt_def, IMonoid.compl_one, IMonoid.add_zero]
@[simp] theorem topAt_zero : topAt (0 : M) = 1 := by
  rw [topAt_def, IMonoid.compl_zero, IMonoid.zero_add]
@[simp] theorem botAt_one : botAt (1 : M) = 0 := by rw [botAt_def, IMonoid.compl_one, one_mul]
@[simp] theorem botAt_zero : botAt (0 : M) = 0 := by rw [botAt_def, IMonoid.compl_zero, mul_one]
end DeMorganDualRegularity

section AddLEOrder
theorem zero_addLE {M : Type*} [IMonoid M] (x : M) : AddLE 0 x := IMonoid.zero_addLE x
instance instReflAddLE {M : Type*} [IUband M] : Std.Refl (AddLE (M := M)) := ⟨IUband.add_self⟩
instance instIsTransAddLE {M : Type*} [IMonoid M] : IsTrans M AddLE :=
  ⟨fun _ _ _ hab hbc ↦ by rw [addLE_iff] at hab hbc ⊢; rw [← hbc, ← IMonoid.add_assoc, hab]⟩
instance instIsPreorderAddLE {M : Type*} [IUband M] : IsPreorder M AddLE where
instance instAntisymmAddLE {M : Type*} [IUband M] [IsLeftRegularSemigroup M] :
    Std.Antisymm (AddLE (M := M)) :=
  ⟨fun _ _ hab hba ↦ IMonoid.compl_injective <|
    @Std.Antisymm.antisymm M MulLE inferInstance _ _
      (IMonoid.addLE_iff_mulLE_compl.mp hab) (IMonoid.addLE_iff_mulLE_compl.mp hba)⟩
/-- Over any left-regular `IUband`, `AddLE` (`a + b = b`) is a partial order. -/
instance instIsPartialOrderAddLE {M : Type*} [IUband M] [IsLeftRegularSemigroup M] :
    IsPartialOrder M AddLE where
/-- Over any left-regular `IMonoid`, `AddLE` is compatible with addition on the left. -/
theorem AddLE.add_left {M : Type*} [IMonoid M] [IsLeftRegularSemigroup M] {a b c : M}
    (h : AddLE a b) : AddLE (c + a) (c + b) := by
  rw [IMonoid.addLE_iff_mulLE_compl, IMonoid.compl_add, IMonoid.compl_add]
  exact MulLE.mul_left (IMonoid.addLE_iff_mulLE_compl.mp h)
theorem mulLE_one_iff {M : Type*} [MulOneClass M] {a : M} : MulLE a 1 ↔ a = 1 := by
  rw [mulLE_iff, mul_one]
theorem addLE_zero_iff {M : Type*} [IMonoid M] {a : M} : AddLE a 0 ↔ a = 0 := by
  rw [addLE_iff, IMonoid.add_zero]
theorem addLE_one_iff {M : Type*} [IMonoid M] {a : M} : AddLE a 1 ↔ oneAt a = 1 := by
  rw [addLE_iff, oneAt_def]
/-- On an `IMonoid M`, `AddLE` is a partial order iff `M` is left-regular. -/
theorem isPartialOrder_addLE_iff_isLeftRegularSemigroup {M : Type*} [IMonoid M] :
    IsPartialOrder M AddLE ↔ IsLeftRegularSemigroup M := by
  have hpo : IsPartialOrder M AddLE ↔ IsPartialOrder (DeMorganDual M) MulLE :=
    ⟨fun h ↦ { toIsPreorder := { toRefl := ⟨h.refl⟩, toIsTrans := ⟨h.trans⟩ }
               toAntisymm := ⟨h.antisymm⟩ },
     fun h ↦ { toIsPreorder := { toRefl := ⟨h.refl⟩, toIsTrans := ⟨h.trans⟩ }
               toAntisymm := ⟨h.antisymm⟩ }⟩
  rw [hpo, isPartialOrder_mulLE_iff_isLeftRegularSemigroup, isLeftRegularSemigroup_deMorganDual_iff]
/-- Mirrored right-absorption multiplicative relation `b * a = b` for right-regular bands. -/
def RightMulLE {M : Type*} [Mul M] (a b : M) : Prop := b * a = b
theorem rightMulLE_def {M : Type*} [Mul M] (a b : M) : RightMulLE a b = (b * a = b) := rfl
@[simp, grind =] theorem rightMulLE_iff {M : Type*} [Mul M] {a b : M} :
    RightMulLE a b ↔ b * a = b := Iff.rfl
/-- Mirrored right-absorption additive relation `b + a = b` for right-regular i-ubands. -/
def RightAddLE {M : Type*} [Add M] (a b : M) : Prop := b + a = b
theorem rightAddLE_def {M : Type*} [Add M] (a b : M) : RightAddLE a b = (b + a = b) := rfl
@[simp, grind =] theorem rightAddLE_iff {M : Type*} [Add M] {a b : M} :
    RightAddLE a b ↔ b + a = b := Iff.rfl
instance instReflRightAddLE {M : Type*} [IUband M] : Std.Refl (RightAddLE (M := M)) :=
  ⟨IUband.add_self⟩
instance instIsTransRightAddLE {M : Type*} [IMonoid M] : IsTrans M RightAddLE :=
  ⟨fun _ _ _ hab hbc ↦ by rw [rightAddLE_iff] at hab hbc ⊢; rw [← hbc, IMonoid.add_assoc, hab]⟩
instance instIsPreorderRightAddLE {M : Type*} [IUband M] : IsPreorder M RightAddLE where
instance instAntisymmRightAddLE {M : Type*} [IUband M] [IsRightRegularSemigroup M] :
    Std.Antisymm (RightAddLE (M := M)) :=
  ⟨fun a b hab hba ↦ IMonoid.compl_injective <| by
    have hb : bᶜ * aᶜ = bᶜ := by simpa only [IMonoid.compl_add] using congrArg Compl.compl hab
    have ha : aᶜ * bᶜ = aᶜ := by simpa only [IMonoid.compl_add] using congrArg Compl.compl hba
    calc aᶜ = aᶜ * bᶜ * aᶜ := by rw [ha, IsBand.mul_self]
      _ = bᶜ := by rw [IsRightRegularSemigroup.mul_mul_self_right, hb]⟩
/-- Over any right-regular `IUband`, `RightAddLE` (`b + a = b`) is a partial order. -/
instance instIsPartialOrderRightAddLE {M : Type*} [IUband M] [IsRightRegularSemigroup M] :
    IsPartialOrder M RightAddLE where
end AddLEOrder

/-! ### Section 2: Two-Element i-Ubands `C2` & `Two`, `slCloseds` & `baCloseds`, and Atomicity -/

/-- Carrier of the two-element bounded semilattice i-uband `C₂` (`xᶜ = x`, `0 = 1`). -/
inductive C2 : Type | bot | one deriving DecidableEq
namespace C2
instance instFintype : Fintype C2 := ⟨{.bot, .one}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial C2 := ⟨.bot, .one, by decide⟩
instance instCommMonoid : CommMonoid C2 :=
  { one := .one, mul := fun | .one, y => y | .bot, _ => .bot,
    mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl, one_mul := by rintro ⟨⟩ <;> rfl,
    mul_one := by rintro ⟨⟩ <;> rfl, mul_comm := by rintro ⟨⟩ ⟨⟩ <;> rfl }
instance instCompl : Compl C2 := ⟨id⟩
instance instIUband : IUband C2 :=
  IUband.ofMulCompl C2 (by rintro ⟨⟩ <;> rfl) (by rintro ⟨⟩ <;> rfl)
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup C2 := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
instance instIsRightRegularSemigroup : IsRightRegularSemigroup C2 := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
theorem one_eq : C2.one = (1 : C2) := rfl
@[simp] theorem zero_eq_one : (0 : C2) = 1 := rfl
@[simp] theorem compl_self (x : C2) : xᶜ = x := rfl
@[simp] theorem bot_mul (x : C2) : C2.bot * x = C2.bot := rfl
@[simp] theorem mul_bot (x : C2) : x * C2.bot = C2.bot := by cases x <;> rfl
@[simp] theorem add_eq_mul (x y : C2) : x + y = x * y := rfl
@[simp] theorem bot_ne_one : C2.bot ≠ (1 : C2) := by decide
@[simp] theorem one_ne_bot : (1 : C2) ≠ C2.bot := by decide
theorem natCard_eq : Nat.card C2 = 2 := by rw [Nat.card_eq_fintype_card]; rfl
end C2

/-- Carrier of the two-element Boolean i-uband `2` (`0ᶜ = 1`, `1ᶜ = 0`). -/
inductive Two : Type | zero | one deriving DecidableEq
namespace Two
instance instFintype : Fintype Two := ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial Two := ⟨.zero, .one, by decide⟩
instance instCommMonoid : CommMonoid Two :=
  { one := .one, mul := fun | .one, y => y | .zero, _ => .zero,
    mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl, one_mul := by rintro ⟨⟩ <;> rfl,
    mul_one := by rintro ⟨⟩ <;> rfl, mul_comm := by rintro ⟨⟩ ⟨⟩ <;> rfl }
instance instCompl : Compl Two where compl | .zero => .one | .one => .zero
instance instIUband : IUband Two :=
  IUband.ofMulCompl Two (by rintro ⟨⟩ <;> rfl) (by rintro ⟨⟩ <;> rfl)
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup Two := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
instance instIsRightRegularSemigroup : IsRightRegularSemigroup Two := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
theorem zero_eq : Two.zero = (0 : Two) := rfl
theorem one_eq : Two.one = (1 : Two) := rfl
@[simp] theorem zero_mul (x : Two) : (0 : Two) * x = 0 := rfl
@[simp] theorem mul_zero (x : Two) : x * (0 : Two) = 0 := by cases x <;> rfl
@[simp] theorem one_add (x : Two) : (1 : Two) + x = 1 := rfl
@[simp] theorem add_one (x : Two) : x + (1 : Two) = 1 := by cases x <;> rfl
@[simp] theorem zero_ne_one : (0 : Two) ≠ (1 : Two) := by decide
@[simp] theorem one_ne_zero : (1 : Two) ≠ (0 : Two) := by decide
theorem natCard_eq : Nat.card Two = 2 := by rw [Nat.card_eq_fintype_card]; rfl
/-- Canonical `iUbandLang`-isomorphism between `Two` and `BooleanIUband Bool`. -/
def equivBooleanIUbandBool : Two ≃[iUbandLang] BooleanIUband Bool :=
  IMonoid.mkEquiv
    { toFun := fun | .zero => ⟨false⟩ | .one => ⟨true⟩
      invFun := fun b ↦ if b.ofBool then .one else .zero
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨b⟩ ↦ by cases b <;> rfl }
    (fun x y ↦ by cases x <;> cases y <;> rfl) rfl (fun x ↦ by cases x <;> rfl)
theorem equivBooleanIUbandBool_def :
    (equivBooleanIUbandBool : Two → BooleanIUband Bool) =
      fun | .zero => ⟨false⟩ | .one => ⟨true⟩ := rfl
@[simp] theorem equivBooleanIUbandBool_zero : equivBooleanIUbandBool 0 = ⟨false⟩ := rfl
@[simp] theorem equivBooleanIUbandBool_one : equivBooleanIUbandBool 1 = ⟨true⟩ := rfl
@[simp] theorem equivBooleanIUbandBool_symm_apply (b : BooleanIUband Bool) :
    equivBooleanIUbandBool.symm b = if b.ofBool then 1 else 0 := rfl
/-- Canonical `iUbandLang`-embedding `Two ↪[iUbandLang] M` into any `IUband` with `(1 : M) ≠ 0`. -/
def embedOfOneNeZero {M : Type*} [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] (h : (1 : M) ≠ 0) : Two ↪[iUbandLang] M :=
  IMonoid.mkEmbedding
    ⟨fun x ↦ if x = 1 then 1 else 0,
      show Function.Injective (fun x : Two ↦ if x = 1 then (1 : M) else 0) from fun a b hab ↦ by
        cases a <;> cases b <;> simp only [zero_eq, one_eq, zero_ne_one, ↓reduceIte] at hab
        · rfl
        · exact absurd hab h.symm
        · exact absurd hab h
        · rfl⟩
    (fun a b ↦ by cases a <;> cases b <;>
      simp [Function.Embedding.coeFn_mk, one_mul, mul_one, IsBand.mul_self])
    rfl (fun a ↦ by cases a <;> simp [Function.Embedding.coeFn_mk, zero_eq, one_eq])
theorem embedOfOneNeZero_def {M : Type*} [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] (h : (1 : M) ≠ 0) (x : Two) :
    embedOfOneNeZero h x = if x = 1 then 1 else 0 := rfl
@[simp] theorem embedOfOneNeZero_zero {M : Type*} [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] (h : (1 : M) ≠ 0) : embedOfOneNeZero h 0 = 0 := rfl
@[simp] theorem embedOfOneNeZero_one {M : Type*} [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] (h : (1 : M) ≠ 0) : embedOfOneNeZero h 1 = 1 := rfl
end Two

/-- `C2` and `Two` are non-isomorphic over `iUbandLang`. -/
theorem not_nonempty_c2_equiv_two : ¬ Nonempty (C2 ≃[iUbandLang] Two) := by
  rintro ⟨e⟩; have h1 : e 1 = (1 : Two) := IMonoid.map_one e
  have h0 : e 0 = (0 : Two) := IMonoid.map_zero e
  rw [C2.zero_eq_one, h1] at h0; exact Two.one_ne_zero h0

/-- Classification of two-element i-ubands: every `IUband M` of cardinality `2` is isomorphic over
`iUbandLang` to `C2` or to `Two`, and not to both. -/
theorem xor_equiv_c2_or_two_of_card_eq_two {M : Type*} [IUband M] (hcard : Nat.card M = 2) :
    Xor (Nonempty (M ≃[iUbandLang] C2)) (Nonempty (M ≃[iUbandLang] Two)) := by
  have hfin : Finite M := Nat.finite_of_card_ne_zero (by omega)
  let e : M ≃ Fin 2 := Finite.equivFinOfCardEq hcard
  let σ : Fin 2 ≃ M := (Equiv.swap 0 (e 1)).trans e.symm
  have hσ0 : σ 0 = 1 := by simp [σ]
  let a : M := σ 1
  have ha1 : a ≠ 1 := fun h ↦ by have := σ.injective (h.trans hσ0.symm); omega
  have hexh : ∀ x : M, x = 1 ∨ x = a := fun x ↦ by
    have hx := σ.apply_symm_apply x
    rcases Fin.exists_fin_two.mp ⟨σ.symm x, rfl⟩ with h0 | h1
    · left; rw [← hx, h0, hσ0]
    · right; rw [← hx, h1]
  have hnot : ¬ (Nonempty (M ≃[iUbandLang] C2) ∧ Nonempty (M ≃[iUbandLang] Two)) :=
    fun ⟨⟨e₁⟩, ⟨e₂⟩⟩ ↦ not_nonempty_c2_equiv_two ⟨e₂.comp e₁.symm⟩
  by_cases h10 : (1 : M) = 0
  · let f : C2 → M := fun x ↦ if x = 1 then 1 else a
    have heqv : M ≃[iUbandLang] C2 := (IMonoid.mkEquiv
      { toFun := f, invFun := fun x ↦ by classical exact if x = 1 then 1 else C2.bot
        left_inv := fun x ↦ by cases x <;> simp [f, ha1, C2.one_eq]
        right_inv := fun x ↦ by rcases hexh x with rfl | rfl <;> simp [f, ha1] }
      (fun x y ↦ by cases x <;> cases y <;> simp [Equiv.coe_fn_mk, f, C2.one_eq, one_mul, mul_one,
        IsBand.mul_self]) (by simp [Equiv.coe_fn_mk, f])
      (fun x ↦ by
        have h1c : (1 : M)ᶜ = 1 := by rw [IMonoid.compl_one, ← h10]
        cases x
        · simp only [Equiv.coe_fn_mk, f, C2.bot_ne_one, ↓reduceIte, C2.compl_self]
          exact ((hexh aᶜ).resolve_left fun hc1 ↦
            ha1 (by rw [← IMonoid.compl_compl a, hc1, h1c])).symm
        · simp [Equiv.coe_fn_mk, f, C2.one_eq, h1c])).symm
    exact Or.inl ⟨⟨heqv⟩, fun htwo ↦ hnot ⟨⟨heqv⟩, htwo⟩⟩
  · have ha0 : a = 0 := ((hexh 0).resolve_left (Ne.symm h10)).symm
    let g : Two → M := fun x ↦ if x = 1 then 1 else 0
    have heqv : M ≃[iUbandLang] Two := (IMonoid.mkEquiv
      { toFun := g, invFun := fun x ↦ by classical exact if x = 1 then 1 else 0
        left_inv := fun x ↦ by cases x <;> simp [g, Two.zero_eq, Two.one_eq, Ne.symm h10]
        right_inv := fun x ↦ by rcases hexh x with rfl | rfl <;> simp [g, ha0, Ne.symm h10] }
      (fun x y ↦ by cases x <;> cases y <;> simp [Equiv.coe_fn_mk, g, Two.zero_eq, Two.one_eq,
        one_mul, mul_one, IsBand.mul_self]) (by simp [Equiv.coe_fn_mk, g])
      (fun x ↦ by cases x <;> simp [Equiv.coe_fn_mk, g, Two.zero_eq, Two.one_eq])).symm
    exact Or.inr ⟨⟨heqv⟩, fun hc2 ↦ hnot ⟨hc2, ⟨heqv⟩⟩⟩

/-- Finite-type specialization of `xor_equiv_c2_or_two_of_card_eq_two`. -/
theorem xor_equiv_c2_or_two_of_fintype_card_eq_two {M : Type*} [IUband M] [Fintype M]
    (hcard : Fintype.card M = 2) :
    Xor (Nonempty (M ≃[iUbandLang] C2)) (Nonempty (M ≃[iUbandLang] Two)) :=
  xor_equiv_c2_or_two_of_card_eq_two (by rw [Nat.card_eq_fintype_card, hcard])

/-- Complete lattice of `HSP`-closed equational varieties of `iUbandLang`-structures. -/
scoped instance instCompleteLatticeIUbandHSPCloseds :
    CompleteLattice (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds :=
  (iUbandLang.hspClosureOperator.{0, 0, w}).gi.liftCompleteLattice
/-- The variety `SL := V(C2)` of bounded semilattices inside
`(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
def slCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds := iUbandVarGen C2
theorem slCloseds_def : slCloseds.{w} = iUbandVarGen.{0, w} C2 := rfl
/-- The variety `BA := V(Two)` of Boolean algebras inside
`(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
def baCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds := iUbandVarGen Two
theorem baCloseds_def : baCloseds.{w} = iUbandVarGen.{0, w} Two := rfl

/-- In any `IUband M` with `(1 : M) = 0`, the partition `x = 1 ↔ y = 1` is a congruence. -/
def unitPointCongruence {M : Type*} [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] (h10 : (1 : M) = 0) : iUbandLang.Congruence M where
  toSetoid := ⟨fun x y ↦ (x = 1 ↔ y = 1), ⟨fun _ ↦ Iff.rfl, Iff.symm, Iff.trans⟩⟩
  fun_equiv' := fun {_} f {_ _} hxy ↦ by
    have h1c : (1 : M)ᶜ = 1 := by rw [IMonoid.compl_one, ← h10]
    have hc : ∀ z : M, zᶜ = 1 ↔ z = 1 := fun z ↦
      ⟨fun hz ↦ by rw [← IMonoid.compl_compl z, hz, h1c], fun hz ↦ by rw [hz, h1c]⟩
    have hm : ∀ a b : M, a * b = 1 ↔ a = 1 ∧ b = 1 := fun a b ↦
      ⟨eq_one_and_eq_one_of_mul_eq_one, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, one_mul]⟩
    cases f <;> simp only [CompatibleIMonoidStructure.funMap_zero,
      CompatibleIMonoidStructure.funMap_one, CompatibleIMonoidStructure.funMap_compl,
      CompatibleIMonoidStructure.funMap_add, CompatibleIMonoidStructure.funMap_mul,
      IMonoid.add_eq_compl_mul_compl, hc, hm]
    · exact hxy 0
    · exact and_congr (hxy 0) (hxy 1)
    · exact and_congr (hxy 0) (hxy 1)
theorem unitPointCongruence_def {M : Type*} [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] (h10 : (1 : M) = 0) (x y : M) :
    unitPointCongruence h10 x y = (x = 1 ↔ y = 1) := rfl
@[simp, grind =] theorem unitPointCongruence_rel {M : Type*} [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] (h10 : (1 : M) = 0) {x y : M} :
    unitPointCongruence h10 x y ↔ (x = 1 ↔ y = 1) := Iff.rfl

/-- Canonical `iUbandLang`-homomorphism `M →[iUbandLang] C2` sending `1 ↦ 1` and `M \ {1} ↦ bot`. -/
noncomputable def unitPointToC2Hom {M : Type*} [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] (h10 : (1 : M) = 0) : M →[iUbandLang] C2 := by
  classical
  refine IMonoid.mkHom (fun x ↦ if x = 1 then 1 else C2.bot) (fun x y ↦ ?_) (by simp) (fun x ↦ ?_)
  · have hm : x * y = 1 ↔ x = 1 ∧ y = 1 :=
      ⟨eq_one_and_eq_one_of_mul_eq_one, fun ⟨hx, hy⟩ ↦ by rw [hx, hy, one_mul]⟩
    by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [hm, hx, hy]
  · have h1c : (1 : M)ᶜ = 1 := by rw [IMonoid.compl_one, ← h10]
    have hc : xᶜ = 1 ↔ x = 1 :=
      ⟨fun hx ↦ by rw [← IMonoid.compl_compl x, hx, h1c], fun hx ↦ by rw [hx, h1c]⟩
    simp [hc]

/-- If `[IUband M] [Nontrivial M]` has `(1 : M) = 0`, the quotient modulo `unitPointCongruence h10`
is isomorphic over `iUbandLang` to `C2`. -/
noncomputable def unitPointQuotientEquivC2 {M : Type*} [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] [Nontrivial M] (h10 : (1 : M) = 0) :
    (unitPointCongruence h10).Quotient ≃[iUbandLang] C2 := by
  have hker : unitPointCongruence h10 = Congruence.ker (unitPointToC2Hom h10) := by
    ext x y; classical
    simp only [unitPointCongruence_rel, Congruence.ker_rel, unitPointToC2Hom, IMonoid.mkHom_apply]
    by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [hx, hy]
  have hsurj : Function.Surjective (unitPointToC2Hom h10) := fun c ↦ by
    classical cases c
    · obtain ⟨a, ha⟩ := exists_ne (1 : M); exact ⟨a, by simp [unitPointToC2Hom, ha]⟩
    · exact ⟨1, by simp [unitPointToC2Hom, C2.one_eq]⟩
  exact Language.Equiv.ofBijective ((unitPointCongruence h10).lift (unitPointToC2Hom h10) hker.le)
    ⟨(Congruence.injective_lift_iff hker.le).mpr hker,
     (Congruence.surjective_lift_iff hker.le).mpr hsurj⟩

section VarietyAtoms
/-- `iUbandVarGen` is covariant along `iUbandLang`-embeddings. -/
theorem iUbandVarGen_mono_of_embedding {A : Type u} {B : Type v} [iUbandLang.Structure A]
    [iUbandLang.Structure B] (e : A ↪[iUbandLang] B) :
    iUbandVarGen.{u, w} A ≤ iUbandVarGen.{v, w} B := fun X hX ↦ by
  let _ : iUbandLang.Structure X := X.str
  rw [show X = Bundled.of (c := iUbandLang.Structure) X from rfl, bundled_mem_iUbandVarGen_iff]
    at hX ⊢
  exact fun eq heq ↦ hX eq (finEqTheory_subset_of_embedding e heq)

/-- `iUbandVarGen` reverses surjective `iUbandLang`-homomorphisms. -/
theorem iUbandVarGen_mono_of_surjective {A : Type u} {B : Type v} [iUbandLang.Structure A]
    [iUbandLang.Structure B] (f : A →[iUbandLang] B) (hf : Function.Surjective f) :
    iUbandVarGen.{v, w} B ≤ iUbandVarGen.{u, w} A := fun X hX ↦ by
  let _ : iUbandLang.Structure X := X.str
  rw [show X = Bundled.of (c := iUbandLang.Structure) X from rfl, bundled_mem_iUbandVarGen_iff]
    at hX ⊢
  exact fun eq heq ↦ hX eq (finEqTheory_subset_of_surjective f hf heq)

/-- If `B` satisfies a `Fin n`-equation `s ≈ t` that fails in `A`, then `V(A) ¬≤ V(B)`. -/
theorem not_iUbandVarGen_le_of_not_satisfies {A : Type u} {B : Type v} [iUbandLang.Structure A]
    [iUbandLang.Structure B] {n : ℕ} (s t : iUbandLang.Term (Fin n))
    (hB : iUbandLang.SatisfiesEquation B s t) (hA : ¬ iUbandLang.SatisfiesEquation A s t) :
    ¬ (iUbandVarGen.{u, w} A ≤ iUbandVarGen.{v, w} B) := fun hle ↦ by
  have hder : iUbandLang.Derives (iUbandLang.finEqTheory A) s t :=
    derives_fin_iff_forall_modelsFinEquations_zero.{w}.mpr fun M hM ↦
      mem_modelsFinEquations_iff.mp (hle hM) ⟨n, s, t⟩ hB
  exact hA (hder.sound fun _ he ↦ he)

private lemma mem_bot_hspCloseds_iff_subsingleton {B : Bundled.{w} iUbandLang.Structure} :
    B ∈ ((⊥ : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds) :
      Set (Bundled.{w} iUbandLang.Structure)) ↔ Subsingleton B := by
  change B ∈ iUbandLang.classHSP (∅ : Set (Bundled.{w} iUbandLang.Structure)) ↔ Subsingleton B
  refine ⟨?_, fun hsub ↦ ?_⟩
  · rintro ⟨S, ⟨P, ⟨ι, fam, hfam, ⟨eP⟩⟩, ⟨eS⟩⟩, f, hf⟩
    have hempty : IsEmpty ι := ⟨fun i ↦ Set.notMem_empty _ (hfam i)⟩
    have hsubP : Subsingleton P := eP.injective.subsingleton
    have hsubS : Subsingleton S := eS.injective.subsingleton
    exact hf.subsingleton
  · refine mem_classHSP_of_equiv (punit_mem_classHSP ∅)
      { toFun := fun _ ↦ @Structure.funMap iUbandLang B B.str 0 iUbandOneFunc Fin.elim0
        invFun := fun _ ↦ PUnit.unit, left_inv := fun _ ↦ rfl, right_inv := fun b ↦ hsub.elim _ b
        map_fun' := fun _ _ ↦ hsub.elim _ _, map_rel' := fun r ↦ Empty.elim r }

/-- Any nontrivial `iUbandLang`-algebra generates a strictly positive variety `⊥ < V(A)`. -/
theorem bot_lt_iUbandVarGen_of_nontrivial (A : Type u) [iUbandLang.Structure A]
    [Nontrivial A] :
    (⊥ : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds) < iUbandVarGen.{u, w} A := by
  refine bot_lt_iff_ne_bot.mpr fun hEq ↦ ?_
  have hder : iUbandLang.Derives (iUbandLang.finEqTheory A)
      (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2)) :=
    derives_fin_iff_forall_modelsFinEquations_zero.{w}.mpr fun M hM ↦ by
      have hsub : Subsingleton M :=
        mem_bot_hspCloseds_iff_subsingleton.mp (hEq ▸ hM)
      exact satisfiesEquation_iff.mpr fun _ ↦ hsub.elim _ _
  have hsat : iUbandLang.SatisfiesEquation A (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2)) :=
    hder.sound fun _ he ↦ he
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  exact hxy (satisfiesEquation_iff.mp hsat ![x, y])

/-- Any subvariety `V` containing a nontrivial `IUband M` with `(1 : M) = 0` contains
`slCloseds`. -/
theorem slCloseds_le_of_quotient_c2
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds} {M : Type w}
    [inst : IUband M] [str : iUbandLang.Structure M] [hcomp : CompatibleIMonoidStructure M]
    [hnt : Nontrivial M] (hBV : Bundled.mk M str ∈ (V : Set _)) (h10 : (1 : M) = 0) :
    slCloseds.{w} ≤ V := by
  have hV : (V : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations.{0, 0, w} (iUbandLang.finEquationalTheory (V : Set _)) := by
    rw [modelsFinEquations_finEquationalTheory_eq_classHSP.{0, 0, w}]; exact V.2.symm
  let c := @unitPointCongruence M inst str hcomp h10
  let eqv := @unitPointQuotientEquivC2 M inst str hcomp hnt h10
  let ψ : @Language.Hom iUbandLang M C2 str inferInstance := eqv.toHom.comp c.quotMk
  have hψ : Function.Surjective ψ := eqv.surjective.comp c.quotMk_surjective
  intro B hB
  rw [hV, mem_modelsFinEquations_iff]
  intro e he
  exact hB e (finEqTheory_subset_of_surjective ψ hψ
    ((mem_finEquationalTheory_iff.mp he) (Bundled.mk M str) hBV))

/-- A subvariety `V ≤ iUbandCloseds` is strictly above `⊥` iff `V` contains `slCloseds` or
`baCloseds`. -/
theorem bot_lt_iff_slCloseds_le_or_baCloseds_le
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds} (hV : V ≤ iUbandCloseds.{w}) :
    ⊥ < V ↔ slCloseds.{w} ≤ V ∨ baCloseds.{w} ≤ V := by
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · have hnot : ¬ (V.1 ⊆ (⊥ : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds).1) := hlt.not_ge
    obtain ⟨⟨M, str⟩, hBV, hBbot⟩ := Set.not_subset.mp hnot
    rw [mem_bot_hspCloseds_iff_subsingleton, not_subsingleton_iff_nontrivial] at hBbot
    have hMi : Bundled.mk M str ∈ iUbandVariety.{w} := hV hBV
    let inst : IUband M := @IUband.ofStructure M str hMi
    have hcomp : @CompatibleIMonoidStructure M inst.toIMonoid str :=
      (@IUband.instStructure_ofStructure M str hMi) ▸
        @instCompatibleIMonoidStructure M inst.toIMonoid
    by_cases h10 : @Eq M (@One.one M inst.toOne) (@Zero.zero M inst.toZero)
    · exact Or.inl (@slCloseds_le_of_quotient_c2 V M inst str hcomp hBbot hBV h10)
    · right
      have hVeq : (V : Set (Bundled.{w} iUbandLang.Structure)) =
          iUbandLang.modelsFinEquations.{0, 0, w} (iUbandLang.finEquationalTheory (V : Set _)) := by
        rw [modelsFinEquations_finEquationalTheory_eq_classHSP.{0, 0, w}]; exact V.2.symm
      let emb : @Language.Embedding iUbandLang Two M inferInstance str :=
        @Two.embedOfOneNeZero M inst str hcomp h10
      intro B hB
      rw [hVeq, mem_modelsFinEquations_iff]
      intro e he
      exact hB e (finEqTheory_subset_of_embedding emb
        ((mem_finEquationalTheory_iff.mp he) (Bundled.mk M str) hBV))
  · rintro (hsl | hba)
    · exact (bot_lt_iUbandVarGen_of_nontrivial C2).trans_le hsl
    · exact (bot_lt_iUbandVarGen_of_nontrivial Two).trans_le hba

/-- `baCloseds` is not contained in `slCloseds`. -/
theorem not_baCloseds_le_slCloseds : ¬ (baCloseds.{w} ≤ slCloseds.{w}) :=
  not_iUbandVarGen_le_of_not_satisfies (n := 0) oneTerm zeroTerm
    (satisfiesEquation_iff.mpr fun _ ↦ by simp)
    (fun h ↦ Two.one_ne_zero (by simpa using satisfiesEquation_iff.mp h Fin.elim0))

/-- `slCloseds` is not contained in `baCloseds`. -/
theorem not_slCloseds_le_baCloseds : ¬ (slCloseds.{w} ≤ baCloseds.{w}) :=
  not_iUbandVarGen_le_of_not_satisfies (n := 1) (botAtTerm (.var 0)) zeroTerm
    (satisfiesEquation_iff.mpr fun v ↦ by
      cases h : v 0 <;> simp [botAt_def, h, Two.zero_eq, Two.one_eq])
    (fun h ↦ C2.bot_ne_one (by simpa [botAt_def] using satisfiesEquation_iff.mp h ![C2.bot]))

/-- `slCloseds` (`SL = V(C2)`) is an atom in `(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
theorem isAtom_slCloseds : IsAtom (slCloseds.{w}) := by
  refine isAtom_iff_le_of_ge.mpr ⟨(bot_lt_iUbandVarGen_of_nontrivial C2).ne', fun V hne hle ↦ ?_⟩
  rcases (bot_lt_iff_slCloseds_le_or_baCloseds_le
      (hle.trans (iUbandVarGen_le_iUbandCloseds C2))).mp (bot_lt_iff_ne_bot.mpr hne) with hsl | hba
  · exact hsl
  · exact absurd (hba.trans hle) not_baCloseds_le_slCloseds

/-- `baCloseds` (`BA = V(Two)`) is an atom in
`(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
theorem isAtom_baCloseds : IsAtom (baCloseds.{w}) := by
  refine isAtom_iff_le_of_ge.mpr ⟨(bot_lt_iUbandVarGen_of_nontrivial Two).ne', fun V hne hle ↦ ?_⟩
  rcases (bot_lt_iff_slCloseds_le_or_baCloseds_le
      (hle.trans (iUbandVarGen_le_iUbandCloseds Two))).mp (bot_lt_iff_ne_bot.mpr hne) with hsl | hba
  · exact absurd (hsl.trans hle) not_slCloseds_le_baCloseds
  · exact hba
end VarietyAtoms

end Papers.arxiv_2503_10816
