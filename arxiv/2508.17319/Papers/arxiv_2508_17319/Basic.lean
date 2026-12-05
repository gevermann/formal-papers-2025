module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Kurdachenko, O. O. Pypka, M. M.
   Semko, "Leibniz rings: some basic and structural results", arXiv:2508.17319,
   https://arxiv.org/abs/2508.17319v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Basic Concepts, Substructures, Quotients, and Propositions 1-3 for Leibniz Rings

This module sets up the foundational definitions and elementary properties of left, right, and
symmetric Leibniz rings from the Introduction and Section 1 of Kurdachenko, Pypka, and Semko
(`arXiv:2508.17319v1`), built directly on canonical `PaperLib` and `Mathlib` carriers.

## Main declarations

- `IsSymmetricLeibniz`, `OppositeBracket`: symmetric Leibniz rings and the bracket-opposite
  correspondence between left and right Leibniz rings.
- `prop1_isSymmetricLeibniz_iff`, `prop2_bracket_bracket_swap`, `prop3_lieRing_iff`:
  Propositions 1, 2, and 3 (`LRings.tex`).
- `subgroupBracket`, `IsLeibnizSubring`, `IsLeftIdeal`, `IsRightIdeal`, `IsIdeal`,
  `LeibnizIdeal`: subgroup brackets, subrings, ideals, and quotient `LeftLeibnizRing` instance.
- `IsAbelianLeibniz`, `leibnizKernel`, `derivedIdeal`, `lowerCentralSeries`,
  `subLowerCentralSeries`, `lowerCentralSeriesOrd`, `anticenter`, `leftCenter`, `rightCenter`,
  `center`, `IsAddPiGroup`, `piSubgroup`: central/nilpotent series, kernel, anticenter, centers,
  and additive `pi`-subgroups.

## Source correspondence

- `LRings.tex` lines 50-77: left, right, and symmetric Leibniz rings; opposite bracket transfer.
- `\label{P1}` (`LRings.tex:79-81`): `prop1_isSymmetricLeibniz_iff`.
- `\label{P2}` (`LRings.tex:86-100`): `prop2_bracket_bracket_swap`.
- `\label{P3}` (`LRings.tex:104-127`): `prop3_of_lieRing`, `prop3_toLieRing`, `prop3_lieRing_iff`.
- `LRings.tex` lines 148-170, 269, 304-307, 355-356, 382-387: substructures, series, kernels,
  anticenter, and centers.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_17319

universe u

/-! ### Opposite brackets and symmetric Leibniz rings -/

section OppositeAndSymmetric

/-- A left Leibniz ring is *symmetric* if it also satisfies the right Leibniz identity. -/
def IsSymmetricLeibniz (L : Type u) [LeftLeibnizRing L] : Prop :=
  ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆

/-- Definitional formula for `IsSymmetricLeibniz`. -/
theorem isSymmetricLeibniz_def (L : Type u) [LeftLeibnizRing L] :
    IsSymmetricLeibniz L = ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ := by
  rfl

/-- Characterization of symmetric Leibniz rings via the right Leibniz identity. -/
@[simp] theorem isSymmetricLeibniz_iff (L : Type u) [LeftLeibnizRing L] :
    IsSymmetricLeibniz L ↔ ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ := by
  rfl

/-- Converting a symmetric left Leibniz ring into a `RightLeibnizRing` sharing `+` and `⁅·, ·⁆`. -/
@[expose, instance_reducible]
def IsSymmetricLeibniz.toRightLeibnizRing {L : Type u} [LeftLeibnizRing L]
    (h : IsSymmetricLeibniz L) : RightLeibnizRing L where
  add_lie := LeftLeibnizRing.add_lie
  lie_add := LeftLeibnizRing.lie_add
  lie_leibniz := (isSymmetricLeibniz_iff L).mp h

/-- Every Lie ring is a symmetric Leibniz ring. -/
theorem isSymmetricLeibniz_of_lieRing (L : Type u) [LieRing L] : IsSymmetricLeibniz L :=
  fun x y z ↦ by rw [leibniz_lie, ← lie_skew ⁅x, z⁆ y, sub_neg_eq_add]

/-- Type wrapper equipping an additive group with the reversed bracket `⁅a, b⁆_op = ⁅b, a⁆`. -/
@[ext]
structure OppositeBracket (L : Type u) where
  /-- Underlying element of `L`. -/
  val : L

namespace OppositeBracket

variable {L : Type u}

@[simp] theorem mk_val (x : OppositeBracket L) : mk x.val = x := rfl

section AddCommGroup
variable [AddCommGroup L]

/-- Zero element of `OppositeBracket L`. -/
instance instZero : Zero (OppositeBracket L) := ⟨⟨0⟩⟩
/-- Addition on `OppositeBracket L`. -/
instance instAdd : Add (OppositeBracket L) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `OppositeBracket L`. -/
instance instNeg : Neg (OppositeBracket L) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `OppositeBracket L`. -/
instance instSub : Sub (OppositeBracket L) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp] theorem val_zero : (0 : OppositeBracket L).val = 0 := rfl
@[simp] theorem val_add (x y : OppositeBracket L) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : OppositeBracket L) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : OppositeBracket L) : (x - y).val = x.val - y.val := rfl

/-- Additive commutative group structure on `OppositeBracket L`. -/
instance instAddCommGroup : AddCommGroup (OppositeBracket L) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

/-- Additive equivalence between `OppositeBracket L` and `L`. -/
def addEquiv : OppositeBracket L ≃+ L where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem addEquiv_apply (x : OppositeBracket L) : addEquiv x = x.val := by rfl
@[simp] theorem addEquiv_symm_apply (x : L) : addEquiv.symm x = ⟨x⟩ := by rfl
@[simp] theorem val_nsmul (n : ℕ) (x : OppositeBracket L) : (n • x).val = n • x.val :=
  map_nsmul (addEquiv : OppositeBracket L ≃+ L).toAddMonoidHom n x
@[simp] theorem val_zsmul (z : ℤ) (x : OppositeBracket L) : (z • x).val = z • x.val :=
  map_zsmul (addEquiv : OppositeBracket L ≃+ L).toAddMonoidHom z x

end AddCommGroup

section Bracket
variable [Bracket L L]

/-- Reversed bracket `⁅x, y⁆ = ⁅y.val, x.val⁆` on `OppositeBracket L`. -/
instance instBracket : Bracket (OppositeBracket L) (OppositeBracket L) :=
  ⟨fun x y ↦ ⟨⁅y.val, x.val⁆⟩⟩

@[simp] theorem val_bracket (x y : OppositeBracket L) : ⁅x, y⁆.val = ⁅y.val, x.val⁆ := by rfl

end Bracket

/-- A right Leibniz ring becomes a left Leibniz ring under the opposite bracket. -/
@[expose, instance_reducible]
def toLeftLeibnizRing [RightLeibnizRing L] : LeftLeibnizRing (OppositeBracket L) where
  add_lie _ _ _ := by ext; exact RightLeibnizRing.lie_add _ _ _
  lie_add _ _ _ := by ext; exact RightLeibnizRing.add_lie _ _ _
  leibniz_lie _ _ _ := by
    ext; simp only [val_bracket, val_add]
    rw [RightLeibnizRing.lie_right_leibniz, add_comm]

/-- A left Leibniz ring becomes a right Leibniz ring under the opposite bracket. -/
@[expose, instance_reducible]
def toRightLeibnizRing [LeftLeibnizRing L] : RightLeibnizRing (OppositeBracket L) where
  add_lie _ _ _ := by ext; exact LeftLeibnizRing.lie_add _ _ _
  lie_add _ _ _ := by ext; exact LeftLeibnizRing.add_lie _ _ _
  lie_leibniz _ _ _ := by
    ext; simp only [val_bracket, val_sub]
    rw [LeftLeibnizRing.leibniz_lie, add_sub_cancel_right]

end OppositeBracket

end OppositeAndSymmetric

/-! ### Propositions 1, 2, and 3 -/

section BasicPropositions

variable {L : Type u}

/-- **Proposition 1**: A left Leibniz ring `L` is symmetric if and only if
`⁅b, ⁅a, c⁆⁆ = -⁅⁅a, c⁆, b⁆` for all `a, b, c : L`. -/
theorem prop1_isSymmetricLeibniz_iff [LeftLeibnizRing L] :
    IsSymmetricLeibniz L ↔ ∀ a b c : L, ⁅b, ⁅a, c⁆⁆ = -⁅⁅a, c⁆, b⁆ := by
  rw [isSymmetricLeibniz_iff]
  constructor
  · intro hsym a b c
    have hl := LeftLeibnizRing.leibniz_lie a b c
    have hr := hsym a b c
    rw [hl] at hr
    exact eq_neg_of_add_eq_zero_left <| by
      calc ⁅b, ⁅a, c⁆⁆ + ⁅⁅a, c⁆, b⁆
          = (⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆) - (⁅⁅a, b⁆, c⁆ - ⁅⁅a, c⁆, b⁆) := by abel
        _ = 0 := sub_eq_zero.mpr hr
  · intro hcomm x y z
    rw [LeftLeibnizRing.leibniz_lie, hcomm x y z, sub_eq_add_neg]

/-- **Proposition 2**: In any left Leibniz ring `L`,
`⁅⁅a, b⁆, c⁆ = -⁅⁅b, a⁆, c⁆` for all `a, b, c : L`. -/
theorem prop2_bracket_bracket_swap [LeftLeibnizRing L] (a b c : L) :
    ⁅⁅a, b⁆, c⁆ = -⁅⁅b, a⁆, c⁆ := by
  have h1 : ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆ := LeftLeibnizRing.leibniz_lie a b c
  have h2 : ⁅b, ⁅a, c⁆⁆ = ⁅⁅b, a⁆, c⁆ + ⁅a, ⁅b, c⁆⁆ := LeftLeibnizRing.leibniz_lie b a c
  exact eq_neg_of_add_eq_zero_left <| by
    exact add_left_cancel (a := ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅a, c⁆⁆) <| by
      calc (⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅a, c⁆⁆) + (⁅⁅a, b⁆, c⁆ + ⁅⁅b, a⁆, c⁆)
          = (⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆) + (⁅⁅b, a⁆, c⁆ + ⁅a, ⁅b, c⁆⁆) := by abel
        _ = ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅a, c⁆⁆ := by rw [← h1, ← h2]
        _ = (⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅a, c⁆⁆) + 0 := (add_zero _).symm

/-- **Proposition 3 (`\label{P3}`, forward)**: Every Lie ring is a left Leibniz ring (sharing `+`
and `⁅·, ·⁆`) in which `⁅a, a⁆ = 0` for all `a : L`. -/
theorem prop3_of_lieRing [hL : LieRing L] :
    ∃ inst : LeftLeibnizRing L,
      inst.toAddCommGroup = hL.toAddCommGroup ∧
        inst.toBracket = hL.toBracket ∧ ∀ a : L, ⁅a, a⁆ = 0 :=
  ⟨LieRing.toLeftLeibnizRing, rfl, rfl, lie_self⟩

/-- **Proposition 3 (`\label{P3}`, converse)**: A left Leibniz ring in which `⁅a, a⁆ = 0` for all
`a : L` is a Lie ring. -/
@[expose, instance_reducible]
def prop3_toLieRing [LeftLeibnizRing L] (h : ∀ a : L, ⁅a, a⁆ = 0) : LieRing L :=
  LeftLeibnizRing.toLieRingOfLieSelf h

/-- **Proposition 3 (`\label{P3}`, equivalence)**: For a left Leibniz ring `L`, `L` carries a
matching `LieRing` structure (sharing `+` and `⁅·, ·⁆`) if and only if `∀ a : L, ⁅a, a⁆ = 0`. -/
theorem prop3_lieRing_iff [hL : LeftLeibnizRing L] :
    (∀ a : L, ⁅a, a⁆ = 0) ↔
      ∃ inst : LieRing L,
        inst.toAddCommGroup = hL.toAddCommGroup ∧ inst.toBracket = hL.toBracket :=
  ⟨fun h ↦ ⟨LeftLeibnizRing.toLieRingOfLieSelf h, rfl, rfl⟩,
    fun ⟨inst, hadd, hbr⟩ a ↦ by
      have hs := @lie_self L inst a
      have hz : @Zero.zero L inst.toAddCommGroup.toZero = @Zero.zero L hL.toAddCommGroup.toZero :=
        congrArg (fun (g : AddCommGroup L) ↦ @Zero.zero L g.toZero) hadd
      change @Bracket.bracket L L inst.toBracket a a = @Zero.zero L inst.toAddCommGroup.toZero at hs
      change @Bracket.bracket L L hL.toBracket a a = @Zero.zero L hL.toAddCommGroup.toZero
      rw [hbr] at hs
      exact hs.trans hz⟩

end BasicPropositions

/-! ### Subgroup brackets, subrings, ideals, and quotients -/

section Substructures

variable {L : Type u} [LeftLeibnizRing L]

/-- The additive subgroup `[A, B]` generated by all brackets `⁅a, b⁆` with `a ∈ A`, `b ∈ B`. -/
def subgroupBracket (A B : AddSubgroup L) : AddSubgroup L :=
  AddSubgroup.closure {w : L | ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ = w}

/-- Definitional formula for `subgroupBracket`. -/
theorem subgroupBracket_def (A B : AddSubgroup L) :
    subgroupBracket A B = AddSubgroup.closure {w : L | ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ = w} := by
  rfl

/-- Every bracket `⁅a, b⁆` with `a ∈ A` and `b ∈ B` lies in `subgroupBracket A B`. -/
theorem lie_mem_subgroupBracket {A B : AddSubgroup L} {a b : L} (ha : a ∈ A) (hb : b ∈ B) :
    ⁅a, b⁆ ∈ subgroupBracket A B := by
  rw [subgroupBracket_def]
  exact AddSubgroup.subset_closure ⟨a, ha, b, hb, rfl⟩

/-- `subgroupBracket A B ≤ C` iff `⁅a, b⁆ ∈ C` for all `a ∈ A` and `b ∈ B`. -/
theorem subgroupBracket_le_iff {A B C : AddSubgroup L} :
    subgroupBracket A B ≤ C ↔ ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ C := by
  rw [subgroupBracket_def, AddSubgroup.closure_le]
  exact ⟨fun h a ha b hb ↦ h ⟨a, ha, b, hb, rfl⟩, fun h _ ⟨a, ha, b, hb, hw⟩ ↦ hw ▸ h a ha b hb⟩

/-- Induction principle on elements of `subgroupBracket A B`. -/
theorem subgroupBracket_induction {A B : AddSubgroup L} {P : L → Prop}
    (mem : ∀ a ∈ A, ∀ b ∈ B, P ⁅a, b⁆)
    (zero : P 0)
    (neg : ∀ x, P x → P (-x))
    (add : ∀ x y, P x → P y → P (x + y))
    {x : L} (hx : x ∈ subgroupBracket A B) : P x := by
  rw [subgroupBracket_def] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem _ h => rcases h with ⟨a, ha, b, hb, rfl⟩; exact mem a ha b hb
  | zero => exact zero
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | neg _ _ hx => exact neg _ hx

/-- Monotonicity of `subgroupBracket`. -/
theorem subgroupBracket_mono {A₁ A₂ B₁ B₂ : AddSubgroup L} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    subgroupBracket A₁ B₁ ≤ subgroupBracket A₂ B₂ :=
  subgroupBracket_le_iff.mpr fun _ ha _ hb ↦ lie_mem_subgroupBracket (hA ha) (hB hb)

@[simp] theorem subgroupBracket_bot_left (B : AddSubgroup L) :
    subgroupBracket (⊥ : AddSubgroup L) B = ⊥ :=
  eq_bot_iff.mpr <| subgroupBracket_le_iff.mpr fun _ ha _ _ ↦ by
    rw [AddSubgroup.mem_bot.mp ha, LeftLeibnizRing.zero_lie]; exact AddSubgroup.zero_mem _

@[simp] theorem subgroupBracket_bot_right (A : AddSubgroup L) :
    subgroupBracket A (⊥ : AddSubgroup L) = ⊥ :=
  eq_bot_iff.mpr <| subgroupBracket_le_iff.mpr fun _ _ _ hb ↦ by
    rw [AddSubgroup.mem_bot.mp hb, LeftLeibnizRing.lie_zero]; exact AddSubgroup.zero_mem _

/-- An additive subgroup `A ≤ L` is a *subring* of `L` if `[A, A] ≤ A`. -/
def IsLeibnizSubring (A : AddSubgroup L) : Prop :=
  subgroupBracket A A ≤ A

/-- Definitional formula for `IsLeibnizSubring`. -/
theorem isLeibnizSubring_def (A : AddSubgroup L) :
    IsLeibnizSubring A = (subgroupBracket A A ≤ A) := by rfl

@[simp] theorem isLeibnizSubring_iff_forall {A : AddSubgroup L} :
    IsLeibnizSubring A ↔ ∀ a ∈ A, ∀ b ∈ A, ⁅a, b⁆ ∈ A := by
  rw [isLeibnizSubring_def]
  exact subgroupBracket_le_iff

theorem IsLeibnizSubring.lie_mem {A : AddSubgroup L} (hA : IsLeibnizSubring A)
    {a b : L} (ha : a ∈ A) (hb : b ∈ A) : ⁅a, b⁆ ∈ A :=
  (isLeibnizSubring_iff_forall.mp hA) a ha b hb

/-- A subring `A` of a left Leibniz ring `L` is itself a left Leibniz ring. -/
@[expose, instance_reducible]
def IsLeibnizSubring.toLeftLeibnizRing {A : AddSubgroup L} (hA : IsLeibnizSubring A) :
    LeftLeibnizRing A where
  bracket a b := ⟨⁅a.1, b.1⁆, hA.lie_mem a.2 b.2⟩
  add_lie _ _ _ := Subtype.ext (LeftLeibnizRing.add_lie _ _ _)
  lie_add _ _ _ := Subtype.ext (LeftLeibnizRing.lie_add _ _ _)
  leibniz_lie _ _ _ := Subtype.ext (LeftLeibnizRing.leibniz_lie _ _ _)

@[simp] theorem IsLeibnizSubring.coe_bracket {A : AddSubgroup L} (hA : IsLeibnizSubring A)
    (a b : A) :
    ((@Bracket.bracket A A hA.toLeftLeibnizRing.toBracket a b : A) : L) = ⁅a.1, b.1⁆ :=
  rfl

/-- An additive subgroup `A ≤ L` is a *left ideal* of `L` if `[L, A] ≤ A`. -/
def IsLeftIdeal (A : AddSubgroup L) : Prop :=
  subgroupBracket ⊤ A ≤ A

/-- Definitional formula for `IsLeftIdeal`. -/
theorem isLeftIdeal_def (A : AddSubgroup L) :
    IsLeftIdeal A = (subgroupBracket ⊤ A ≤ A) := by rfl

@[simp] theorem isLeftIdeal_iff_forall {A : AddSubgroup L} :
    IsLeftIdeal A ↔ ∀ x : L, ∀ a ∈ A, ⁅x, a⁆ ∈ A := by
  rw [isLeftIdeal_def, subgroupBracket_le_iff]
  exact ⟨fun h x a ha ↦ h x trivial a ha, fun h x _ a ha ↦ h x a ha⟩

theorem IsLeftIdeal.lie_mem_left {A : AddSubgroup L} (hA : IsLeftIdeal A)
    (x : L) {a : L} (ha : a ∈ A) : ⁅x, a⁆ ∈ A :=
  (isLeftIdeal_iff_forall.mp hA) x a ha

theorem IsLeftIdeal.isLeibnizSubring {A : AddSubgroup L} (hA : IsLeftIdeal A) :
    IsLeibnizSubring A :=
  isLeibnizSubring_iff_forall.mpr fun a _ _ hb ↦ hA.lie_mem_left a hb

/-- An additive subgroup `A ≤ L` is a *right ideal* of `L` if `[A, L] ≤ A`. -/
def IsRightIdeal (A : AddSubgroup L) : Prop :=
  subgroupBracket A ⊤ ≤ A

/-- Definitional formula for `IsRightIdeal`. -/
theorem isRightIdeal_def (A : AddSubgroup L) :
    IsRightIdeal A = (subgroupBracket A ⊤ ≤ A) := by rfl

@[simp] theorem isRightIdeal_iff_forall {A : AddSubgroup L} :
    IsRightIdeal A ↔ ∀ a ∈ A, ∀ x : L, ⁅a, x⁆ ∈ A := by
  rw [isRightIdeal_def, subgroupBracket_le_iff]
  exact ⟨fun h a ha x ↦ h a ha x trivial, fun h a ha x _ ↦ h a ha x⟩

theorem IsRightIdeal.lie_mem_right {A : AddSubgroup L} (hA : IsRightIdeal A)
    {a : L} (ha : a ∈ A) (x : L) : ⁅a, x⁆ ∈ A :=
  (isRightIdeal_iff_forall.mp hA) a ha x

theorem IsRightIdeal.isLeibnizSubring {A : AddSubgroup L} (hA : IsRightIdeal A) :
    IsLeibnizSubring A :=
  isLeibnizSubring_iff_forall.mpr fun _ ha b _ ↦ hA.lie_mem_right ha b

/-- An additive subgroup `H ≤ L` is a *(two-sided) ideal* of `L` if it is both a left ideal and
a right ideal. -/
def IsIdeal (H : AddSubgroup L) : Prop :=
  IsLeftIdeal H ∧ IsRightIdeal H

/-- Definitional formula for `IsIdeal`. -/
theorem isIdeal_def (H : AddSubgroup L) :
    IsIdeal H = (IsLeftIdeal H ∧ IsRightIdeal H) := by rfl

@[simp] theorem isIdeal_iff {H : AddSubgroup L} :
    IsIdeal H ↔ IsLeftIdeal H ∧ IsRightIdeal H := by
  rw [isIdeal_def]

theorem isIdeal_iff_forall {H : AddSubgroup L} :
    IsIdeal H ↔ ∀ x : L, ∀ h ∈ H, ⁅x, h⁆ ∈ H ∧ ⁅h, x⁆ ∈ H := by
  rw [isIdeal_iff, isLeftIdeal_iff_forall, isRightIdeal_iff_forall]
  exact ⟨fun ⟨hl, hr⟩ x h hh ↦ ⟨hl x h hh, hr h hh x⟩,
    fun h ↦ ⟨fun x a ha ↦ (h x a ha).1, fun a ha x ↦ (h x a ha).2⟩⟩

theorem IsIdeal.isLeftIdeal {H : AddSubgroup L} (hH : IsIdeal H) : IsLeftIdeal H := hH.1
theorem IsIdeal.isRightIdeal {H : AddSubgroup L} (hH : IsIdeal H) : IsRightIdeal H := hH.2
theorem IsIdeal.isLeibnizSubring {H : AddSubgroup L} (hH : IsIdeal H) : IsLeibnizSubring H :=
  hH.1.isLeibnizSubring

theorem IsIdeal.lie_mem_left {H : AddSubgroup L} (hH : IsIdeal H)
    (x : L) {h : L} (hh : h ∈ H) : ⁅x, h⁆ ∈ H := hH.1.lie_mem_left x hh

theorem IsIdeal.lie_mem_right {H : AddSubgroup L} (hH : IsIdeal H)
    {h : L} (hh : h ∈ H) (x : L) : ⁅h, x⁆ ∈ H := hH.2.lie_mem_right hh x

variable (L) in
theorem isIdeal_bot : IsIdeal (⊥ : AddSubgroup L) := by
  rw [isIdeal_iff_forall]
  intro x h hh
  rw [AddSubgroup.mem_bot.mp hh]
  simp

variable (L) in
theorem isIdeal_top : IsIdeal (⊤ : AddSubgroup L) :=
  ⟨isLeftIdeal_iff_forall.mpr fun _ _ _ ↦ trivial,
    isRightIdeal_iff_forall.mpr fun _ _ _ ↦ trivial⟩

theorem IsIdeal.inf {H K : AddSubgroup L} (hH : IsIdeal H) (hK : IsIdeal K) :
    IsIdeal (H ⊓ K) :=
  ⟨isLeftIdeal_iff_forall.mpr fun x _ ha ↦ ⟨hH.lie_mem_left x ha.1, hK.lie_mem_left x ha.2⟩,
    isRightIdeal_iff_forall.mpr fun _ ha x ↦ ⟨hH.lie_mem_right ha.1 x, hK.lie_mem_right ha.2 x⟩⟩

theorem IsIdeal.sup {H K : AddSubgroup L} (hH : IsIdeal H) (hK : IsIdeal K) :
    IsIdeal (H ⊔ K) := by
  rw [isIdeal_iff_forall]
  intro x a ha
  obtain ⟨h, hh, k, hk, rfl⟩ := AddSubgroup.mem_sup.mp ha
  rw [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie]
  exact ⟨AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hH.lie_mem_left x hh))
      (AddSubgroup.mem_sup_right (hK.lie_mem_left x hk)),
    AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hH.lie_mem_right hh x))
      (AddSubgroup.mem_sup_right (hK.lie_mem_right hk x))⟩

end Substructures

section LeibnizIdealSection

/-- Bundled two-sided ideal of a left Leibniz ring `L`. -/
@[ext]
structure LeibnizIdeal (L : Type u) [LeftLeibnizRing L] extends AddSubgroup L where
  /-- Ideals are closed under left multiplication by `L`. -/
  left_lie_mem' : ∀ x : L, ∀ h ∈ toAddSubgroup, ⁅x, h⁆ ∈ toAddSubgroup
  /-- Ideals are closed under right multiplication by `L`. -/
  right_lie_mem' : ∀ h ∈ toAddSubgroup, ∀ x : L, ⁅h, x⁆ ∈ toAddSubgroup

variable {L : Type u} [LeftLeibnizRing L]

namespace LeibnizIdeal

instance instSetLike : SetLike (LeibnizIdeal L) L where
  coe I := I.toAddSubgroup
  coe_injective I J h := by cases I; cases J; congr; exact SetLike.coe_injective h

instance instAddSubgroupClass : AddSubgroupClass (LeibnizIdeal L) L where
  zero_mem I := I.toAddSubgroup.zero_mem
  add_mem {I} := I.toAddSubgroup.add_mem
  neg_mem {I} := I.toAddSubgroup.neg_mem

@[simp] theorem mem_toAddSubgroup (I : LeibnizIdeal L) (x : L) :
    x ∈ I.toAddSubgroup ↔ x ∈ I := Iff.rfl

theorem isIdeal (I : LeibnizIdeal L) : IsIdeal I.toAddSubgroup :=
  ⟨isLeftIdeal_iff_forall.mpr I.left_lie_mem', isRightIdeal_iff_forall.mpr I.right_lie_mem'⟩

theorem lie_mem_left (I : LeibnizIdeal L) (x : L) {h : L} (hh : h ∈ I) : ⁅x, h⁆ ∈ I :=
  I.left_lie_mem' x h hh

theorem lie_mem_right (I : LeibnizIdeal L) {h : L} (hh : h ∈ I) (x : L) : ⁅h, x⁆ ∈ I :=
  I.right_lie_mem' h hh x

end LeibnizIdeal

/-- Bundles an `AddSubgroup L` satisfying `IsIdeal H` as a `LeibnizIdeal L`. -/
def IsIdeal.toLeibnizIdeal {H : AddSubgroup L} (hH : IsIdeal H) : LeibnizIdeal L where
  toAddSubgroup := H
  left_lie_mem' x _ ha := hH.lie_mem_left x ha
  right_lie_mem' _ ha x := hH.lie_mem_right ha x

@[simp] theorem IsIdeal.toLeibnizIdeal_toAddSubgroup {H : AddSubgroup L} (hH : IsIdeal H) :
    hH.toLeibnizIdeal.toAddSubgroup = H := by rfl

/-- Quotient of a left Leibniz ring `L` by a two-sided ideal `I`. -/
instance instHasQuotientLeibnizIdeal : HasQuotient L (LeibnizIdeal L) :=
  ⟨fun I ↦ L ⧸ I.toAddSubgroup⟩

namespace Quotient

variable {I : LeibnizIdeal L}

/-- Quotient map sending `x : L` to its coset in `L ⧸ I`. -/
abbrev mk (x : L) : L ⧸ I := QuotientAddGroup.mk x

/-- Additive commutative group instance on the quotient `L ⧸ I`. -/
instance instAddCommGroup : AddCommGroup (L ⧸ I) :=
  QuotientAddGroup.Quotient.addCommGroup I.toAddSubgroup

/-- Quotient bracket on `L ⧸ I` induced by a two-sided ideal `I`. -/
instance instBracket : Bracket (L ⧸ I) (L ⧸ I) :=
  ⟨fun x y ↦ Quotient.liftOn₂' x y
    (fun a b ↦ (mk ⁅a, b⁆ : L ⧸ I))
    fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ by
      rw [QuotientAddGroup.leftRel_apply] at h₁ h₂
      change QuotientAddGroup.mk ⁅a₁, a₂⁆ = (QuotientAddGroup.mk ⁅b₁, b₂⁆ : L ⧸ I.toAddSubgroup)
      refine QuotientAddGroup.eq.mpr ?_
      have hid : -⁅a₁, a₂⁆ + ⁅b₁, b₂⁆ = ⁅a₁, -a₂ + b₂⁆ + ⁅-a₁ + b₁, b₂⁆ := by
        simp [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie, add_assoc]
      rw [hid]
      exact I.toAddSubgroup.add_mem (I.lie_mem_left a₁ h₂) (I.lie_mem_right h₁ b₂)⟩

@[simp] theorem mk_bracket (a b : L) :
    (mk ⁅a, b⁆ : L ⧸ I) = ⁅(mk a : L ⧸ I), (mk b : L ⧸ I)⁆ :=
  rfl

/-- Factor-ring `L ⧸ I` is a left Leibniz ring (textbook quotient construction, line 156). -/
instance instLeftLeibnizRing : LeftLeibnizRing (L ⧸ I) where
  add_lie x y z := by
    induction x using Quotient.inductionOn' with | _ a =>
    induction y using Quotient.inductionOn' with | _ b =>
    induction z using Quotient.inductionOn' with | _ c =>
    change (mk ⁅a + b, c⁆ : L ⧸ I) = (mk ⁅a, c⁆ : L ⧸ I) + (mk ⁅b, c⁆ : L ⧸ I)
    rw [LeftLeibnizRing.add_lie]; rfl
  lie_add x y z := by
    induction x using Quotient.inductionOn' with | _ a =>
    induction y using Quotient.inductionOn' with | _ b =>
    induction z using Quotient.inductionOn' with | _ c =>
    change (mk ⁅a, b + c⁆ : L ⧸ I) = (mk ⁅a, b⁆ : L ⧸ I) + (mk ⁅a, c⁆ : L ⧸ I)
    rw [LeftLeibnizRing.lie_add]; rfl
  leibniz_lie x y z := by
    induction x using Quotient.inductionOn' with | _ a =>
    induction y using Quotient.inductionOn' with | _ b =>
    induction z using Quotient.inductionOn' with | _ c =>
    change (mk ⁅a, ⁅b, c⁆⁆ : L ⧸ I) = (mk ⁅⁅a, b⁆, c⁆ : L ⧸ I) + (mk ⁅b, ⁅a, c⁆⁆ : L ⧸ I)
    rw [LeftLeibnizRing.leibniz_lie]; rfl

end Quotient

/-- Canonical quotient homomorphism `L → L ⧸ I` of left Leibniz rings (as `ℤ`-algebras). -/
def LeibnizIdeal.mkQ (I : LeibnizIdeal L) : LeibnizHom ℤ L (L ⧸ I) where
  toLinearMap := (show L →+ (L ⧸ I) from QuotientAddGroup.mk' I.toAddSubgroup).toIntLinearMap
  map_lie' _ _ := rfl

@[simp] theorem LeibnizIdeal.mkQ_apply (I : LeibnizIdeal L) (x : L) :
    I.mkQ x = (Quotient.mk x : L ⧸ I) := by rfl

theorem LeibnizIdeal.mkQ_surjective (I : LeibnizIdeal L) : Function.Surjective I.mkQ :=
  QuotientAddGroup.mk_surjective

end LeibnizIdealSection

/-! ### Abelian rings, kernel, series, anticenter, centers, and additive pi-subgroups -/

section Invariants

variable (L : Type u) [LeftLeibnizRing L]

/-- A left Leibniz ring is *abelian* (or *trivial*) if every bracket vanishes. -/
def IsAbelianLeibniz : Prop :=
  ∀ a b : L, ⁅a, b⁆ = 0

/-- Definitional formula for `IsAbelianLeibniz`. -/
theorem isAbelianLeibniz_def : IsAbelianLeibniz L = ∀ a b : L, ⁅a, b⁆ = 0 := by rfl

@[simp] theorem isAbelianLeibniz_iff : IsAbelianLeibniz L ↔ ∀ a b : L, ⁅a, b⁆ = 0 := by
  rw [isAbelianLeibniz_def]

variable {L} in
/-- Every abelian Leibniz ring satisfies `⁅a, a⁆ = 0` (hence is a Lie ring). -/
theorem IsAbelianLeibniz.lie_self (h : IsAbelianLeibniz L) (a : L) : ⁅a, a⁆ = 0 :=
  h a a

variable {L} in
/-- Every abelian Leibniz ring is canonically a Lie ring. -/
@[expose, instance_reducible]
def IsAbelianLeibniz.toLieRing (h : IsAbelianLeibniz L) : LieRing L :=
  LeftLeibnizRing.toLieRingOfLieSelf h.lie_self

/-- The *Leibniz kernel* `Leib(L)` as an additive subgroup of `L`, reusing
`LeftLeibnizAlgebra.leibnizKernel ℤ L`. -/
def leibnizKernel : AddSubgroup L :=
  (LeftLeibnizAlgebra.leibnizKernel ℤ L).toAddSubgroup

/-- Definitional formula for `leibnizKernel`. -/
theorem leibnizKernel_def :
    leibnizKernel L = (LeftLeibnizAlgebra.leibnizKernel ℤ L).toAddSubgroup := by rfl

theorem leibnizKernel_eq_closure :
    leibnizKernel L = AddSubgroup.closure (Set.range fun a : L ↦ ⁅a, a⁆) := by
  ext x
  rw [leibnizKernel_def]
  change x ∈ LeftLeibnizAlgebra.leibnizKernel ℤ L ↔ _
  rw [LeftLeibnizAlgebra.leibnizKernel_def]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ h => exact AddSubgroup.subset_closure h
    | zero => exact AddSubgroup.zero_mem _
    | add _ _ _ _ ha hb => exact AddSubgroup.add_mem _ ha hb
    | smul z _ _ ha => exact AddSubgroup.zsmul_mem _ ha z
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem _ h => exact Submodule.subset_span h
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | neg _ _ ha => exact Submodule.neg_mem _ ha

/-- The *derived ideal* `[L, L]` of a left Leibniz ring `L`. -/
def derivedIdeal : AddSubgroup L :=
  subgroupBracket ⊤ ⊤

/-- Definitional formula for `derivedIdeal`. -/
theorem derivedIdeal_def : derivedIdeal L = subgroupBracket ⊤ ⊤ := by rfl

variable {L} in
@[simp] theorem lie_self_mem_leibnizKernel (a : L) : ⁅a, a⁆ ∈ leibnizKernel L := by
  rw [leibnizKernel_def]
  exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel a

variable {L} in
theorem lie_add_swap_mem_leibnizKernel (a b : L) : ⁅a, b⁆ + ⁅b, a⁆ ∈ leibnizKernel L := by
  rw [leibnizKernel_def]
  exact LeftLeibnizAlgebra.lie_add_swap_mem_leibnizKernel a b

theorem leibnizKernel_le_derivedIdeal : leibnizKernel L ≤ derivedIdeal L := by
  rw [leibnizKernel_eq_closure, derivedIdeal_def, AddSubgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  exact lie_mem_subgroupBracket trivial trivial

/-- The 1-indexed finite *lower central series* `γ_n(L)` of a left Leibniz ring `L`
(`γ_0(L) = γ_1(L) = L`, `γ_{n+1}(L) = [L, γ_n(L)]` for `n ≥ 1`). -/
def lowerCentralSeries : ℕ → AddSubgroup L
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => subgroupBracket ⊤ (lowerCentralSeries (n + 1))

@[simp] theorem lowerCentralSeries_zero : lowerCentralSeries L 0 = ⊤ := by rfl
@[simp] theorem lowerCentralSeries_one : lowerCentralSeries L 1 = ⊤ := by rfl
@[simp] theorem lowerCentralSeries_two :
    lowerCentralSeries L 2 = derivedIdeal L := by rw [derivedIdeal_def]; rfl

theorem lowerCentralSeries_succ {n : ℕ} (hn : 0 < n) :
    lowerCentralSeries L (n + 1) = subgroupBracket ⊤ (lowerCentralSeries L n) := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨k, rfl⟩; rfl

/-- The 1-indexed finite lower central series `γ_n(H)` of an additive subgroup `H ≤ L`. -/
def subLowerCentralSeries (H : AddSubgroup L) : ℕ → AddSubgroup L
  | 0 => H
  | 1 => H
  | n + 2 => subgroupBracket H (subLowerCentralSeries H (n + 1))

@[simp] theorem subLowerCentralSeries_zero (H : AddSubgroup L) :
    subLowerCentralSeries L H 0 = H := by rfl

@[simp] theorem subLowerCentralSeries_one (H : AddSubgroup L) :
    subLowerCentralSeries L H 1 = H := by rfl

theorem subLowerCentralSeries_succ (H : AddSubgroup L) {n : ℕ} (hn : 0 < n) :
    subLowerCentralSeries L H (n + 1) =
      subgroupBracket H (subLowerCentralSeries L H n) := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨k, rfl⟩; rfl

@[simp] theorem subLowerCentralSeries_top (n : ℕ) :
    subLowerCentralSeries L ⊤ n = lowerCentralSeries L n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    rw [subLowerCentralSeries_succ L ⊤ (Nat.succ_pos k),
      lowerCentralSeries_succ L (Nat.succ_pos k), subLowerCentralSeries_top (k + 1)]

/-- The transfinite *lower central series* `γ_α(L)` indexed by ordinals `α : Ordinal.{u}`
(`γ_0 = γ_1 = L`, `γ_{α+1} = [L, γ_α]` for `α ≥ 1`, and `γ_λ = ⋂_{μ < λ} γ_μ` at limits). -/
noncomputable def lowerCentralSeriesOrd (α : Ordinal.{u}) : AddSubgroup L :=
  Ordinal.limitRecOn α ⊤ (fun o ih ↦ if o = 0 then ⊤ else subgroupBracket ⊤ ih)
    (fun o _ IH ↦ ⨅ μ : Set.Iio o, IH μ.1 μ.2)

@[simp] theorem lowerCentralSeriesOrd_zero : lowerCentralSeriesOrd L 0 = ⊤ :=
  Ordinal.limitRecOn_zero _ _ _

@[simp] theorem lowerCentralSeriesOrd_one : lowerCentralSeriesOrd L 1 = ⊤ := by
  have h1 : (1 : Ordinal.{u}) = 0 + 1 := (zero_add 1).symm
  rw [lowerCentralSeriesOrd, h1, Ordinal.limitRecOn_add_one]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem lowerCentralSeriesOrd_add_one {α : Ordinal.{u}} (hα : α ≠ 0) :
    lowerCentralSeriesOrd L (α + 1) = subgroupBracket ⊤ (lowerCentralSeriesOrd L α) := by
  rw [lowerCentralSeriesOrd, Ordinal.limitRecOn_add_one]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hα

theorem lowerCentralSeriesOrd_limit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    lowerCentralSeriesOrd L α = ⨅ μ : Set.Iio α, lowerCentralSeriesOrd L μ.1 := by
  rw [lowerCentralSeriesOrd, Ordinal.limitRecOn_limit _ _ _ _ hα]
  rfl

/-- The *anticenter* `α(L) = {a ∈ L | ∀ x, ⁅x, a⁆ = -⁅a, x⁆}` of a left Leibniz ring `L`. -/
def anticenter : AddSubgroup L where
  carrier := {a : L | ∀ x : L, ⁅x, a⁆ = -⁅a, x⁆}
  zero_mem' x := by simp
  add_mem' {a b} ha hb x := by
    rw [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie, ha x, hb x, neg_add]
  neg_mem' {a} ha x := by
    rw [LeftLeibnizRing.lie_neg, LeftLeibnizRing.neg_lie, ha x]

variable {L} in
@[simp] theorem mem_anticenter_iff {a : L} :
    a ∈ anticenter L ↔ ∀ x : L, ⁅x, a⁆ = -⁅a, x⁆ := by rfl

/-- The *left center* `ζ^left(L) = {x ∈ L | ∀ y, ⁅x, y⁆ = 0}` of a left Leibniz ring `L`. -/
def leftCenter : AddSubgroup L where
  carrier := {x : L | ∀ y : L, ⁅x, y⁆ = 0}
  zero_mem' y := LeftLeibnizRing.zero_lie y
  add_mem' {a b} ha hb y := by rw [LeftLeibnizRing.add_lie, ha y, hb y, add_zero]
  neg_mem' {a} ha y := by rw [LeftLeibnizRing.neg_lie, ha y, neg_zero]

variable {L} in
@[simp] theorem mem_leftCenter_iff {x : L} :
    x ∈ leftCenter L ↔ ∀ y : L, ⁅x, y⁆ = 0 := by rfl

/-- The *right center* `ζ^right(L) = {x ∈ L | ∀ y, ⁅y, x⁆ = 0}` of a left Leibniz ring `L`. -/
def rightCenter : AddSubgroup L where
  carrier := {x : L | ∀ y : L, ⁅y, x⁆ = 0}
  zero_mem' y := LeftLeibnizRing.lie_zero y
  add_mem' {a b} ha hb y := by rw [LeftLeibnizRing.lie_add, ha y, hb y, add_zero]
  neg_mem' {a} ha y := by rw [LeftLeibnizRing.lie_neg, ha y, neg_zero]

variable {L} in
@[simp] theorem mem_rightCenter_iff {x : L} :
    x ∈ rightCenter L ↔ ∀ y : L, ⁅y, x⁆ = 0 := by rfl

/-- The *two-sided center* `ζ(L) = {x ∈ L | ∀ y, ⁅x, y⁆ = 0 ∧ ⁅y, x⁆ = 0}` of `L`. -/
def center : AddSubgroup L where
  carrier := {x : L | ∀ y : L, ⁅x, y⁆ = 0 ∧ ⁅y, x⁆ = 0}
  zero_mem' y := ⟨LeftLeibnizRing.zero_lie y, LeftLeibnizRing.lie_zero y⟩
  add_mem' {a b} ha hb y :=
    ⟨by rw [LeftLeibnizRing.add_lie, (ha y).1, (hb y).1, add_zero],
      by rw [LeftLeibnizRing.lie_add, (ha y).2, (hb y).2, add_zero]⟩
  neg_mem' {a} ha y :=
    ⟨by rw [LeftLeibnizRing.neg_lie, (ha y).1, neg_zero],
      by rw [LeftLeibnizRing.lie_neg, (ha y).2, neg_zero]⟩

variable {L} in
@[simp] theorem mem_center_iff {x : L} :
    x ∈ center L ↔ ∀ y : L, ⁅x, y⁆ = 0 ∧ ⁅y, x⁆ = 0 := by rfl

theorem center_eq_leftCenter_inf_rightCenter :
    center L = leftCenter L ⊓ rightCenter L := by
  ext x
  simp only [mem_center_iff, AddSubgroup.mem_inf, mem_leftCenter_iff, mem_rightCenter_iff]
  exact ⟨fun h ↦ ⟨fun y ↦ (h y).1, fun y ↦ (h y).2⟩, fun ⟨hl, hr⟩ y ↦ ⟨hl y, hr y⟩⟩

end Invariants

/-! ### Additive pi-groups and maximal pi-subgroup -/

section PiSubgroups

private lemma orderOf_ofAdd_eq {A : Type u} [AddGroup A] (a : A) :
    orderOf (Multiplicative.ofAdd a) = addOrderOf a := by
  have hpow : ∀ n : ℕ, (Multiplicative.ofAdd a) ^ n = 1 ↔ n • a = 0 := fun n ↦ by
    change Multiplicative.ofAdd (n • a) = Multiplicative.ofAdd 0 ↔ _
    exact Multiplicative.ofAdd.injective.eq_iff
  by_cases ha : IsOfFinAddOrder a
  · have hm : IsOfFinOrder (Multiplicative.ofAdd a) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      obtain ⟨n, hn, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ha
      exact ⟨n, hn, (hpow n).mpr hna⟩
    refine Nat.dvd_antisymm ?_ ?_
    · exact orderOf_dvd_of_pow_eq_one ((hpow (addOrderOf a)).mpr (addOrderOf_nsmul_eq_zero a))
    · exact addOrderOf_dvd_of_nsmul_eq_zero ((hpow (orderOf (Multiplicative.ofAdd a))).mp
        (pow_orderOf_eq_one (Multiplicative.ofAdd a)))
  · have hm : ¬ IsOfFinOrder (Multiplicative.ofAdd a) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      intro ⟨n, hn, hgn⟩
      exact ha (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, (hpow n).mp hgn⟩)
    rw [orderOf_eq_zero_iff.mpr hm, addOrderOf_eq_zero_iff.mpr ha]

/-- An additive group `A` is an *additive `π`-group* if every element has finite additive order
whose prime divisors all belong to `π`, bridged directly to `IsPiGroup`. -/
def IsAddPiGroup (π : Set ℕ) (A : Type u) [AddGroup A] : Prop :=
  IsPiGroup π (Multiplicative A)

theorem isAddPiGroup_iff {π : Set ℕ} {A : Type u} [AddGroup A] :
    IsAddPiGroup π A ↔
      ∀ a : A, IsOfFinAddOrder a ∧ ∀ p : ℕ, p.Prime → p ∣ addOrderOf a → p ∈ π := by
  rw [IsAddPiGroup, isPiGroup_iff]
  have hfin_iff : ∀ a : A, IsOfFinOrder (Multiplicative.ofAdd a) ↔ IsOfFinAddOrder a := fun a ↦ by
    rw [isOfFinOrder_iff_pow_eq_one, isOfFinAddOrder_iff_nsmul_eq_zero]
    rfl
  constructor
  · intro h a
    obtain ⟨hfin, hdvd⟩ := h (Multiplicative.ofAdd a)
    exact ⟨(hfin_iff a).mp hfin, fun p hp hpa ↦ hdvd p hp (orderOf_ofAdd_eq a ▸ hpa)⟩
  · intro h g
    obtain ⟨hfin, hdvd⟩ := h (Multiplicative.toAdd g)
    exact ⟨(hfin_iff (Multiplicative.toAdd g)).mpr hfin,
      fun p hp hpg ↦ hdvd p hp (orderOf_ofAdd_eq (Multiplicative.toAdd g) ▸ hpg)⟩

/-- The maximal additive `π`-subgroup of an additive commutative group `A`. -/
def piSubgroup (π : Set ℕ) (A : Type u) [AddCommGroup A] : AddSubgroup A where
  carrier := {a : A | IsOfFinAddOrder a ∧ ∀ p : ℕ, p.Prime → p ∣ addOrderOf a → p ∈ π}
  zero_mem' := ⟨IsOfFinAddOrder.zero, fun p hp hdvd ↦ by
    rw [addOrderOf_zero] at hdvd; exact (hp.not_dvd_one hdvd).elim⟩
  add_mem' {a b} ha hb := by
    have ha_pos : 0 < addOrderOf a := ha.1.addOrderOf_pos
    have hb_pos : 0 < addOrderOf b := hb.1.addOrderOf_pos
    let L : ℕ := Nat.lcm (addOrderOf a) (addOrderOf b)
    have hL_pos : 0 < L := Nat.lcm_pos ha_pos hb_pos
    have hL_sum : L • (a + b) = 0 := by
      rw [nsmul_add, addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_lcm_left _ _),
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_lcm_right _ _), add_zero]
    have hab_fin : IsOfFinAddOrder (a + b) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨L, hL_pos, hL_sum⟩
    refine ⟨hab_fin, fun p hp hdvd ↦ ?_⟩
    have hdvd_lcm : addOrderOf (a + b) ∣ L := addOrderOf_dvd_of_nsmul_eq_zero hL_sum
    rcases hp.dvd_mul.mp ((hdvd.trans hdvd_lcm).trans (Nat.lcm_dvd_mul _ _)) with hpa | hpb
    · exact ha.2 p hp hpa
    · exact hb.2 p hp hpb
  neg_mem' {a} ha := ⟨ha.1.neg, fun p hp hdvd ↦ ha.2 p hp (addOrderOf_neg a ▸ hdvd)⟩

@[simp] theorem mem_piSubgroup_iff {π : Set ℕ} {A : Type u} [AddCommGroup A] {a : A} :
    a ∈ piSubgroup π A ↔ IsOfFinAddOrder a ∧ ∀ p : ℕ, p.Prime → p ∣ addOrderOf a → p ∈ π := by
  rfl

theorem piSubgroup_isAddPiGroup (π : Set ℕ) (A : Type u) [AddCommGroup A] :
    IsAddPiGroup π (piSubgroup π A) := by
  rw [isAddPiGroup_iff]
  intro ⟨a, ha⟩
  refine ⟨?_, fun p hp hdvd ↦ ha.2 p hp ?_⟩
  · simpa [isOfFinAddOrder_iff_nsmul_eq_zero, Subtype.ext_iff] using ha.1
  · have hcoe : addOrderOf (⟨a, ha⟩ : piSubgroup π A) = addOrderOf a := by simp
    exact hcoe ▸ hdvd

theorem le_piSubgroup_of_isAddPiGroup {π : Set ℕ} {A : Type u} [AddCommGroup A]
    {H : AddSubgroup A} (hH : IsAddPiGroup π H) : H ≤ piSubgroup π A := by
  rw [isAddPiGroup_iff] at hH
  intro a ha
  obtain ⟨hfin, hdvd⟩ := hH ⟨a, ha⟩
  refine ⟨?_, fun p hp hpa ↦ hdvd p hp ?_⟩
  · simpa [isOfFinAddOrder_iff_nsmul_eq_zero] using hfin
  · have hcoe : addOrderOf (⟨a, ha⟩ : H) = addOrderOf a := by simp
    exact hcoe.symm ▸ hpa

end PiSubgroups

end Papers.arxiv_2508_17319
