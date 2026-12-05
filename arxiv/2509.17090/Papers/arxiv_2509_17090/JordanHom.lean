/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Jordan homomorphisms of
   triangular algebras over noncommutative algebras", arXiv:2509.17090 (v1),
   https://arxiv.org/abs/2509.17090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.JordanHom
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import TauCeti.RingTheory.Derivation.Bimodule
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Jordan Homomorphisms, Special Envelopes, and Jordan Bimodule Derivations

Foundational infrastructure for Jordan homomorphisms of triangular algebras (`arXiv:2509.17090v1`):

1. **Non-unital Jordan homomorphisms (`NonUnitalJordanRingHom`, `NonUnitalJordanAlgHom`)**:
   maps preserving `a * a` and `a * b * a` in arbitrary characteristic, polarized identities
   (`map_jordanMul`, `map_mul_add_mul`), conversions, `toAntiCommutatorHom`, and
   `map_idempotent_mul_zero`.
2. **Symmetric diagonal subalgebra (`symmDiagPair`, `symmetricDiagSubalgebra`, `symmDiagMap`,
   `NonUnitalJordanAlgHom.IsStandard`, `prodOpSwap`)**:
   $S\langle A \oplus A^{\mathrm{op}}\rangle \subseteq A \times A^{\mathrm{op}}$, unique
   factorization `IsStandard.existsUnique`, `IsStandard.toAlgHom`, and `prodOpSwap`.
3. **Universal special envelope (`UniversalSpecialEnvelope`, `relIdeal`, `u`, `lift`,
   `uSubalgebra`, `liftNonUnital`, `pi`, `instStarRing`)**: $U(A) = T(A)/J$, universal properties,
   `uSubalgebra Φ A`, `pi Φ A`, and canonical `StarRing` involution.
4. **Antiderivations and Jordan derivations (`BimoduleAntiderivation`,
   `JordanBimoduleDerivation`)**: antiderivations, Jordan derivations, and
   `toTrivSqZeroExtJordanAlgHom`.

## Main declarations

- `NonUnitalJordanRingHom`, `NonUnitalJordanAlgHom`,
  `NonUnitalJordanAlgHom.toAntiCommutatorHom`, `NonUnitalJordanAlgHom.map_idempotent_mul_zero`
- `symmDiagPair`, `symmetricDiagSubalgebra`, `symmDiagMap`, `NonUnitalJordanAlgHom.IsStandard`,
  `NonUnitalJordanAlgHom.IsStandard.existsUnique`, `NonUnitalJordanAlgHom.IsStandard.toAlgHom`,
  `prodOpSwap`
- `UniversalSpecialEnvelope`, `UniversalSpecialEnvelope.relIdeal`, `UniversalSpecialEnvelope.u`,
  `UniversalSpecialEnvelope.lift`, `UniversalSpecialEnvelope.hom_ext`,
  `UniversalSpecialEnvelope.uSubalgebra`, `UniversalSpecialEnvelope.liftNonUnital`,
  `UniversalSpecialEnvelope.u_one_mul_mem`, `UniversalSpecialEnvelope.pi`,
  `UniversalSpecialEnvelope.instStarRing`, `UniversalSpecialEnvelope.pi_star`
- `BimoduleAntiderivation`, `BimoduleAntiderivation.ofAntileibniz`,
  `JordanBimoduleDerivation`, `JordanBimoduleDerivation.toTrivSqZeroExtJordanAlgHom`

## Source correspondence

- `Jordan_hom_triangular_alg.tex`:
  - Section 1 (lines 70–95, 185–214): `NonUnitalJordanRingHom`, `NonUnitalJordanAlgHom`,
    `symmetricDiagSubalgebra`, `IsStandard`, `BimoduleAntiderivation`, `JordanBimoduleDerivation`.
  - Section 2 (lines 221–246, 373–382): `UniversalSpecialEnvelope`, `u`, `lift`,
    `liftNonUnital`, `pi`, `instStarRing`, `pi_star`.
  - Section 3: `IsStandard.existsUnique`, `IsStandard.toAlgHom`.

## Formalization Notes

See `README.md#formalization-notes`: source Section 1 prose defines Jordan homomorphisms
only as additive maps (`NonUnitalJordanRingHom`), omitting the `Φ`-linearity required for
`UniversalSpecialEnvelope` and the main theorems (`NonUnitalJordanAlgHom`).
-/

@[expose] public section

namespace Papers.arxiv_2509_17090

open PaperLib (AntiCommutator)

/-! ### 1. Additive Non-Unital Jordan Ring Homomorphisms -/

/-- An additive map `φ : A →+ B` preserving `a * a` and `(a * b) * a`. -/
structure NonUnitalJordanRingHom (A B : Type*)
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] extends A →+ B where
  /-- Preserves squares `a * a`. -/
  protected map_sq' (a : A) : toFun (a * a) = toFun a * toFun a
  /-- Preserves triple products `(a * b) * a`. -/
  protected map_mul_mul_self' (a b : A) : toFun (a * b * a) = toFun a * toFun b * toFun a

namespace NonUnitalJordanRingHom

section Basic
variable {A B C : Type*}
  [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [NonUnitalNonAssocRing C]

/-- Function coercion for `NonUnitalJordanRingHom`. -/
instance instFunLike : FunLike (NonUnitalJordanRingHom A B) A B where
  coe φ := φ.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- `AddMonoidHomClass` for `NonUnitalJordanRingHom`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (NonUnitalJordanRingHom A B) A B where
  map_add φ := φ.map_add'
  map_zero φ := φ.map_zero'

@[ext] theorem ext {φ ψ : NonUnitalJordanRingHom A B} (h : ∀ a, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h
@[simp, grind =] theorem coe_toAddMonoidHom (φ : NonUnitalJordanRingHom A B) :
    ⇑φ.toAddMonoidHom = φ := rfl
theorem toAddMonoidHom_apply (φ : NonUnitalJordanRingHom A B) (a : A) :
    φ.toAddMonoidHom a = φ a := rfl
@[simp, grind =] theorem map_sq (φ : NonUnitalJordanRingHom A B) (a : A) :
    φ (a * a) = φ a * φ a := φ.map_sq' a
@[simp, grind =] theorem map_mul_mul_self (φ : NonUnitalJordanRingHom A B) (a b : A) :
    φ (a * b * a) = φ a * φ b * φ a := φ.map_mul_mul_self' a b

/-- Polarized anticommutator identity `φ (a * b + b * a) = φ a * φ b + φ b * φ a`. -/
theorem map_jordanMul (φ : NonUnitalJordanRingHom A B) (a b : A) :
    φ (a * b + b * a) = φ a * φ b + φ b * φ a := by
  have hsq : φ ((a + b) * (a + b)) = φ (a + b) * φ (a + b) := φ.map_sq (a + b)
  have hl : (a + b) * (a + b) = a * a + (a * b + b * a) + b * b := by simp [add_mul, mul_add]; abel
  have hr : (φ a + φ b) * (φ a + φ b) = φ a * φ a + (φ a * φ b + φ b * φ a) + φ b * φ b := by
    simp [add_mul, mul_add]; abel
  rw [hl, map_add φ (a * a + _), map_add φ (a * a), map_sq, map_sq, map_add φ a b, hr] at hsq
  exact add_left_cancel (add_right_cancel hsq)

/-- Polarized triple identity `φ (a * b * c + c * b * a) = φ a * φ b * φ c + φ c * φ b * φ a`. -/
theorem map_mul_add_mul (φ : NonUnitalJordanRingHom A B) (a b c : A) :
    φ (a * b * c + c * b * a) = φ a * φ b * φ c + φ c * φ b * φ a := by
  have htr : φ ((a + c) * b * (a + c)) = φ (a + c) * φ b * φ (a + c) :=
    φ.map_mul_mul_self (a + c) b
  have hl : (a + c) * b * (a + c) = a * b * a + (a * b * c + c * b * a) + c * b * c := by
    simp [add_mul, mul_add]; abel
  have hr : (φ a + φ c) * φ b * (φ a + φ c) =
      φ a * φ b * φ a + (φ a * φ b * φ c + φ c * φ b * φ a) + φ c * φ b * φ c := by
    simp [add_mul, mul_add]; abel
  rw [hl, map_add φ (a * b * a + _), map_add φ (a * b * a), map_mul_mul_self, map_mul_mul_self,
    map_add φ a c, hr] at htr
  exact add_left_cancel (add_right_cancel htr)

variable (A) in
/-- Identity non-unital Jordan ring homomorphism. -/
def id : NonUnitalJordanRingHom A A := ⟨AddMonoidHom.id A, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem id_apply (a : A) : id A a = a := rfl

/-- Composition of non-unital Jordan ring homomorphisms. -/
def comp (ψ : NonUnitalJordanRingHom B C) (φ : NonUnitalJordanRingHom A B) :
    NonUnitalJordanRingHom A C :=
  ⟨ψ.toAddMonoidHom.comp φ.toAddMonoidHom,
    fun a ↦ by change ψ (φ (a * a)) = ψ (φ a) * ψ (φ a); rw [map_sq, map_sq],
    fun a b ↦ by
      change ψ (φ (a * b * a)) = ψ (φ a) * ψ (φ b) * ψ (φ a); rw [map_mul_mul_self]; simp⟩
@[simp, grind =] theorem comp_apply (ψ : NonUnitalJordanRingHom B C)
    (φ : NonUnitalJordanRingHom A B) (a : A) : ψ.comp φ a = ψ (φ a) := rfl

/-- Any non-unital ring homomorphism is a non-unital Jordan ring homomorphism. -/
def ofNonUnitalRingHom (f : A →ₙ+* B) : NonUnitalJordanRingHom A B :=
  ⟨f.toAddMonoidHom, fun a ↦ map_mul f a a,
    fun a b ↦ by change f (a * b * a) = f a * f b * f a; rw [map_mul, map_mul]⟩
@[simp, grind =] theorem ofNonUnitalRingHom_apply (f : A →ₙ+* B) (a : A) :
    ofNonUnitalRingHom f a = f a := rfl
end Basic

section Opposite
variable {A B : Type*} [NonUnitalNonAssocRing A] [NonUnitalRing B]

/-- Any non-unital ring antihomomorphism `A →ₙ+* Bᵐᵒᵖ` yields a Jordan ring homomorphism. -/
def ofMulOppositeNonUnitalRingHom (f : A →ₙ+* Bᵐᵒᵖ) : NonUnitalJordanRingHom A B where
  toFun a := MulOpposite.unop (f a)
  map_zero' := by rw [map_zero, MulOpposite.unop_zero]
  map_add' a b := by rw [map_add, MulOpposite.unop_add]
  map_sq' a := by rw [map_mul, MulOpposite.unop_mul]
  map_mul_mul_self' a b := by
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, mul_assoc]
@[simp, grind =] theorem ofMulOppositeNonUnitalRingHom_apply (f : A →ₙ+* Bᵐᵒᵖ) (a : A) :
    ofMulOppositeNonUnitalRingHom f a = MulOpposite.unop (f a) := rfl
end Opposite

end NonUnitalJordanRingHom

/-! ### 2. `Φ`-Linear Non-Unital Jordan Algebra Homomorphisms -/

/-- A `Φ`-linear map `φ : A →ₗ[Φ] B` preserving `a * a` and `(a * b) * a`. -/
structure NonUnitalJordanAlgHom (Φ A B : Type*) [Semiring Φ]
    [NonUnitalNonAssocRing A] [Module Φ A] [NonUnitalNonAssocRing B] [Module Φ B]
    extends A →ₗ[Φ] B where
  /-- Preserves squares `a * a`. -/
  protected map_sq' (a : A) : toFun (a * a) = toFun a * toFun a
  /-- Preserves triple products `(a * b) * a`. -/
  protected map_mul_mul_self' (a b : A) : toFun (a * b * a) = toFun a * toFun b * toFun a

namespace NonUnitalJordanAlgHom

section Basic
variable {Φ A B C : Type*} [Semiring Φ]
  [NonUnitalNonAssocRing A] [Module Φ A] [NonUnitalNonAssocRing B] [Module Φ B]
  [NonUnitalNonAssocRing C] [Module Φ C]

/-- Function coercion for `NonUnitalJordanAlgHom`. -/
instance instFunLike : FunLike (NonUnitalJordanAlgHom Φ A B) A B where
  coe φ := φ.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.coe_injective h
/-- `LinearMapClass` for `NonUnitalJordanAlgHom`. -/
instance instLinearMapClass : LinearMapClass (NonUnitalJordanAlgHom Φ A B) Φ A B where
  map_add φ := φ.map_add'
  map_smulₛₗ φ := φ.map_smul'

@[ext] theorem ext {φ ψ : NonUnitalJordanAlgHom Φ A B} (h : ∀ a, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Underlying `NonUnitalJordanRingHom` obtained by forgetting `Φ`-linearity. -/
def toNonUnitalJordanRingHom (φ : NonUnitalJordanAlgHom Φ A B) : NonUnitalJordanRingHom A B :=
  ⟨φ.toLinearMap.toAddMonoidHom, φ.map_sq', φ.map_mul_mul_self'⟩
@[simp, grind =] theorem toNonUnitalJordanRingHom_apply (φ : NonUnitalJordanAlgHom Φ A B)
    (a : A) : φ.toNonUnitalJordanRingHom a = φ a := rfl
@[simp, grind =] theorem coe_toLinearMap (φ : NonUnitalJordanAlgHom Φ A B) :
    ⇑φ.toLinearMap = φ := rfl
theorem toLinearMap_apply (φ : NonUnitalJordanAlgHom Φ A B) (a : A) : φ.toLinearMap a = φ a := rfl
@[simp, grind =] theorem map_sq (φ : NonUnitalJordanAlgHom Φ A B) (a : A) :
    φ (a * a) = φ a * φ a := φ.map_sq' a
@[simp, grind =] theorem map_mul_mul_self (φ : NonUnitalJordanAlgHom Φ A B) (a b : A) :
    φ (a * b * a) = φ a * φ b * φ a := φ.map_mul_mul_self' a b
/-- Polarized anticommutator identity for `NonUnitalJordanAlgHom`. -/
theorem map_jordanMul (φ : NonUnitalJordanAlgHom Φ A B) (a b : A) :
    φ (a * b + b * a) = φ a * φ b + φ b * φ a := φ.toNonUnitalJordanRingHom.map_jordanMul a b
/-- Polarized triple product identity for `NonUnitalJordanAlgHom`. -/
theorem map_mul_add_mul (φ : NonUnitalJordanAlgHom Φ A B) (a b c : A) :
    φ (a * b * c + c * b * a) = φ a * φ b * φ c + φ c * φ b * φ a :=
  φ.toNonUnitalJordanRingHom.map_mul_add_mul a b c

variable (Φ A) in
/-- Identity non-unital Jordan algebra homomorphism. -/
def id : NonUnitalJordanAlgHom Φ A A :=
  ⟨LinearMap.id (R := Φ) (M := A), fun _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem id_apply (a : A) : id Φ A a = a := rfl

/-- Composition of non-unital Jordan algebra homomorphisms. -/
def comp (ψ : NonUnitalJordanAlgHom Φ B C) (φ : NonUnitalJordanAlgHom Φ A B) :
    NonUnitalJordanAlgHom Φ A C :=
  ⟨ψ.toLinearMap.comp φ.toLinearMap,
    fun a ↦ by change ψ (φ (a * a)) = ψ (φ a) * ψ (φ a); rw [map_sq, map_sq],
    fun a b ↦ by
      change ψ (φ (a * b * a)) = ψ (φ a) * ψ (φ b) * ψ (φ a); rw [map_mul_mul_self]; simp⟩
@[simp, grind =] theorem comp_apply (ψ : NonUnitalJordanAlgHom Φ B C)
    (φ : NonUnitalJordanAlgHom Φ A B) (a : A) : ψ.comp φ a = ψ (φ a) := rfl

/-- Precompose a non-unital Jordan algebra homomorphism with a `NonUnitalAlgHom`. -/
def compNonUnitalAlgHom (φ : NonUnitalJordanAlgHom Φ B C) (f : A →ₙₐ[Φ] B) :
    NonUnitalJordanAlgHom Φ A C :=
  ⟨φ.toLinearMap.comp (f : A →ₗ[Φ] B),
    fun a ↦ by change φ (f (a * a)) = φ (f a) * φ (f a); rw [f.map_mul, map_sq],
    fun a b ↦ by
      change φ (f (a * b * a)) = φ (f a) * φ (f b) * φ (f a); rw [f.map_mul, f.map_mul]; simp⟩
@[simp, grind =] theorem compNonUnitalAlgHom_apply (φ : NonUnitalJordanAlgHom Φ B C)
    (f : A →ₙₐ[Φ] B) (a : A) : φ.compNonUnitalAlgHom f a = φ (f a) := rfl

/-- Any non-unital `Φ`-algebra homomorphism is a non-unital Jordan `Φ`-algebra homomorphism. -/
def ofNonUnitalAlgHom (f : A →ₙₐ[Φ] B) : NonUnitalJordanAlgHom Φ A B :=
  (id Φ B).compNonUnitalAlgHom f
@[simp, grind =] theorem ofNonUnitalAlgHom_apply (f : A →ₙₐ[Φ] B) (a : A) :
    ofNonUnitalAlgHom f a = f a := rfl

/-- Bridge from `NonUnitalJordanAlgHom Φ A B` to `AntiCommutator A →ₙₐ[Φ] AntiCommutator B`. -/
def toAntiCommutatorHom (φ : NonUnitalJordanAlgHom Φ A B) :
    AntiCommutator A →ₙₐ[Φ] AntiCommutator B :=
  _root_.AntiCommutator.homEquiv.symm ⟨(φ : A →ₗ[Φ] B), φ.map_jordanMul⟩
@[simp, grind =] theorem toAntiCommutatorHom_apply (φ : NonUnitalJordanAlgHom Φ A B)
    (x : AntiCommutator A) :
    φ.toAntiCommutatorHom x = AntiCommutator.toAntiComm (φ (AntiCommutator.ofAntiComm x)) := rfl
/-- Compatibility of `toAntiCommutatorHom` with `AntiCommutator.toAntiComm`. -/
theorem ofAntiComm_toAntiCommutatorHom_apply (φ : NonUnitalJordanAlgHom Φ A B) (a : A) :
    AntiCommutator.ofAntiComm (φ.toAntiCommutatorHom (AntiCommutator.toAntiComm a)) = φ a := rfl
end Basic

section AlgComp
variable {Φ A B C : Type*} [CommSemiring Φ] [Ring A] [Algebra Φ A]
  [Ring B] [Algebra Φ B] [NonUnitalNonAssocRing C] [Module Φ C]

/-- Precompose a non-unital Jordan algebra homomorphism with a unital `AlgHom`. -/
def compAlgHom (φ : NonUnitalJordanAlgHom Φ B C) (f : A →ₐ[Φ] B) :
    NonUnitalJordanAlgHom Φ A C := φ.compNonUnitalAlgHom f.toNonUnitalAlgHom
@[simp, grind =] theorem compAlgHom_apply (φ : NonUnitalJordanAlgHom Φ B C) (f : A →ₐ[Φ] B)
    (a : A) : φ.compAlgHom f a = φ (f a) := rfl

/-- Any unital `Φ`-algebra homomorphism is a non-unital Jordan `Φ`-algebra homomorphism. -/
def ofAlgHom (f : A →ₐ[Φ] B) : NonUnitalJordanAlgHom Φ A B :=
  ofNonUnitalAlgHom f.toNonUnitalAlgHom
@[simp, grind =] theorem ofAlgHom_apply (f : A →ₐ[Φ] B) (a : A) : ofAlgHom f a = f a := rfl
end AlgComp

section Opposite
variable {Φ A B : Type*} [Semiring Φ]
  [NonUnitalNonAssocRing A] [Module Φ A] [NonUnitalRing B] [Module Φ B]

/-- Any non-unital `Φ`-algebra antihomomorphism `A →ₙₐ[Φ] Bᵐᵒᵖ` yields a Jordan homomorphism. -/
def ofMulOppositeNonUnitalAlgHom (f : A →ₙₐ[Φ] Bᵐᵒᵖ) : NonUnitalJordanAlgHom Φ A B where
  toFun a := MulOpposite.unop (f a)
  map_add' a b := by rw [map_add, MulOpposite.unop_add]
  map_smul' r a := by
    rw [NonUnitalAlgHom.map_smul, MonoidHom.id_apply, MulOpposite.unop_smul, RingHom.id_apply]
  map_sq' a := by rw [map_mul, MulOpposite.unop_mul]
  map_mul_mul_self' a b := by
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, mul_assoc]
@[simp, grind =] theorem ofMulOppositeNonUnitalAlgHom_apply (f : A →ₙₐ[Φ] Bᵐᵒᵖ) (a : A) :
    ofMulOppositeNonUnitalAlgHom f a = MulOpposite.unop (f a) := rfl
end Opposite

section UnitalDomain
variable {Φ A B : Type*} [CommSemiring Φ] [Ring A] [Algebra Φ A] [NonUnitalRing B] [Module Φ B]

/-- The image of `1` under a Jordan homomorphism is idempotent. -/
theorem map_one_isIdempotentElem (φ : NonUnitalJordanAlgHom Φ A B) : IsIdempotentElem (φ 1) := by
  rw [IsIdempotentElem, ← map_sq, mul_one]

/-- Left multiplication by `φ 1` fixes the image of `φ`. -/
theorem map_one_mul_apply (φ : NonUnitalJordanAlgHom Φ A B) (x : A) : φ 1 * φ x = φ x := by
  have h1 : φ 1 * φ x * φ 1 = φ x := by simpa using (φ.map_mul_mul_self 1 x).symm
  calc φ 1 * φ x = φ 1 * (φ 1 * φ x * φ 1) := by rw [h1]
    _ = φ x := by rw [← mul_assoc, ← mul_assoc, φ.map_one_isIdempotentElem, h1]

/-- Right multiplication by `φ 1` fixes the image of `φ`. -/
theorem apply_mul_map_one (φ : NonUnitalJordanAlgHom Φ A B) (x : A) : φ x * φ 1 = φ x := by
  have h1 : φ 1 * φ x * φ 1 = φ x := by simpa using (φ.map_mul_mul_self 1 x).symm
  calc φ x * φ 1 = (φ 1 * φ x * φ 1) * φ 1 := by rw [h1]
    _ = φ x := by rw [mul_assoc, φ.map_one_isIdempotentElem, h1]

/-- Characteristic-free orthogonality preservation for idempotents. -/
theorem map_idempotent_mul_zero (φ : NonUnitalJordanAlgHom Φ A B) {e f : A}
    (he : e * e = e) (hef : e * f = 0) (hfe : f * e = 0) : φ e * φ f = 0 := by
  have hsum : φ e * φ f + φ f * φ e = 0 := by
    rw [← φ.map_jordanMul, hef, hfe, add_zero, map_zero]
  calc φ e * φ f = (φ e * φ e) * φ f := by rw [← φ.map_sq, he]
    _ = φ e * (-(φ f * φ e)) := by rw [mul_assoc, eq_neg_of_add_eq_zero_left hsum]
    _ = 0 := by rw [mul_neg, ← mul_assoc, ← φ.map_mul_mul_self, hef, zero_mul, map_zero, neg_zero]
end UnitalDomain

end NonUnitalJordanAlgHom

/-! ### 3. Symmetric Diagonal Subalgebra and Standard Jordan Homomorphisms -/

section SymmetricDiagonal

/-- The symmetric diagonal pair `(a, MulOpposite.op a)` in `A × Aᵐᵒᵖ`. -/
def symmDiagPair (A : Type*) (a : A) : A × Aᵐᵒᵖ := (a, MulOpposite.op a)
@[simp, grind =] theorem symmDiagPair_fst (A : Type*) (a : A) : (symmDiagPair A a).1 = a := rfl
@[simp, grind =] theorem symmDiagPair_snd (A : Type*) (a : A) :
    (symmDiagPair A a).2 = MulOpposite.op a := rfl

/-- The subalgebra $S\langle A \oplus A^{\mathrm{op}}\rangle$ of `A × Aᵐᵒᵖ`. -/
def symmetricDiagSubalgebra (Φ A : Type*) [CommSemiring Φ] [Semiring A] [Algebra Φ A] :
    Subalgebra Φ (A × Aᵐᵒᵖ) := Algebra.adjoin Φ (Set.range (symmDiagPair A))
theorem symmetricDiagSubalgebra_def (Φ A : Type*) [CommSemiring Φ] [Semiring A] [Algebra Φ A] :
    symmetricDiagSubalgebra Φ A = Algebra.adjoin Φ (Set.range (symmDiagPair A)) := rfl
theorem mem_symmetricDiagSubalgebra_iff {Φ A : Type*} [CommSemiring Φ] [Semiring A] [Algebra Φ A]
    {x : A × Aᵐᵒᵖ} :
    x ∈ symmetricDiagSubalgebra Φ A ↔ x ∈ Algebra.adjoin Φ (Set.range (symmDiagPair A)) := Iff.rfl
/-- Every symmetric diagonal pair lies in `symmetricDiagSubalgebra Φ A`. -/
theorem symmDiagPair_mem_symmetricDiagSubalgebra (Φ : Type*) {A : Type*}
    [CommSemiring Φ] [Semiring A] [Algebra Φ A] (a : A) :
    symmDiagPair A a ∈ symmetricDiagSubalgebra Φ A := Algebra.subset_adjoin ⟨a, rfl⟩

section SwapInvolution
variable (Φ : Type*) {A : Type*}

/-- The `Φ`-linear swap involution `(x, op y) ↦ (y, op x)` on `A × Aᵐᵒᵖ`. -/
def prodOpSwap [Semiring Φ] [AddCommMonoid A] [Module Φ A] : (A × Aᵐᵒᵖ) →ₗ[Φ] (A × Aᵐᵒᵖ) :=
  ⟨⟨fun p ↦ (MulOpposite.unop p.2, MulOpposite.op p.1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem prodOpSwap_apply [Semiring Φ] [AddCommMonoid A] [Module Φ A]
    (p : A × Aᵐᵒᵖ) : prodOpSwap Φ p = (MulOpposite.unop p.2, MulOpposite.op p.1) := rfl
/-- `prodOpSwap Φ` fixes every symmetric diagonal pair. -/
theorem prodOpSwap_symmDiagPair [Semiring Φ] [AddCommMonoid A] [Module Φ A] (a : A) :
    prodOpSwap Φ (symmDiagPair A a) = symmDiagPair A a := rfl
/-- Applying `prodOpSwap Φ` twice is the identity. -/
theorem prodOpSwap_prodOpSwap [Semiring Φ] [AddCommMonoid A] [Module Φ A] (p : A × Aᵐᵒᵖ) :
    prodOpSwap Φ (prodOpSwap Φ p) = p := rfl
/-- `prodOpSwap Φ` is involutive. -/
theorem prodOpSwap_involutive [Semiring Φ] [AddCommMonoid A] [Module Φ A] :
    Function.Involutive (prodOpSwap Φ (A := A)) := prodOpSwap_prodOpSwap Φ
/-- `prodOpSwap Φ` reverses multiplication on `A × Aᵐᵒᵖ`. -/
theorem prodOpSwap_mul [Semiring Φ] [NonUnitalNonAssocRing A] [Module Φ A] (p q : A × Aᵐᵒᵖ) :
    prodOpSwap Φ (p * q) = prodOpSwap Φ q * prodOpSwap Φ p := by ext <;> simp
/-- `prodOpSwap Φ` fixes `1`. -/
theorem prodOpSwap_one [Semiring Φ] [NonAssocSemiring A] [Module Φ A] :
    prodOpSwap Φ (1 : A × Aᵐᵒᵖ) = 1 := rfl

/-- `symmetricDiagSubalgebra Φ A` is closed under `prodOpSwap Φ`. -/
theorem prodOpSwap_mem_symmetricDiagSubalgebra [CommSemiring Φ] [Ring A] [Algebra Φ A]
    {p : A × Aᵐᵒᵖ} (hp : p ∈ symmetricDiagSubalgebra Φ A) :
    prodOpSwap Φ p ∈ symmetricDiagSubalgebra Φ A := by
  induction hp using Algebra.adjoin_induction with
  | mem _ hx => rcases hx with ⟨a, rfl⟩; exact symmDiagPair_mem_symmetricDiagSubalgebra Φ a
  | algebraMap r =>
    have hr : prodOpSwap Φ (algebraMap Φ (A × Aᵐᵒᵖ) r) = algebraMap Φ (A × Aᵐᵒᵖ) r := by
      ext <;> simp
    rw [hr]; exact Subalgebra.algebraMap_mem _ r
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
  | mul _ _ _ _ ih1 ih2 => rw [prodOpSwap_mul]; exact mul_mem ih2 ih1
end SwapInvolution

section StandardMap
variable (Φ A : Type*) [CommRing Φ] [Ring A] [Algebra Φ A]

/-- Canonical standard Jordan homomorphism `A → symmetricDiagSubalgebra Φ A`. -/
def symmDiagMap : NonUnitalJordanAlgHom Φ A (symmetricDiagSubalgebra Φ A) where
  toFun a := ⟨symmDiagPair A a, symmDiagPair_mem_symmetricDiagSubalgebra Φ a⟩
  map_add' _ _ := Subtype.ext <| by ext <;> simp
  map_smul' _ _ := Subtype.ext <| by ext <;> simp
  map_sq' _ := Subtype.ext <| by ext <;> simp
  map_mul_mul_self' _ _ := Subtype.ext <| by ext <;> simp [mul_assoc]
@[simp, grind =] theorem coe_symmDiagMap_apply (a : A) :
    (symmDiagMap Φ A a : A × Aᵐᵒᵖ) = symmDiagPair A a := rfl
@[simp, grind =] theorem symmDiagMap_one : symmDiagMap Φ A 1 = 1 :=
  Subtype.ext <| Prod.ext (by simp) (by simp)

variable {Φ A}

/-- `symmDiagMap Φ A` is injective. -/
theorem symmDiagMap_injective : Function.Injective (symmDiagMap Φ A) := fun _ _ h ↦ by
  simpa only [coe_symmDiagMap_apply, symmDiagPair_fst] using
    congrArg (fun x : symmetricDiagSubalgebra Φ A ↦ (x : A × Aᵐᵒᵖ).1) h

/-- `symmetricDiagSubalgebra Φ A` is generated as a `Φ`-algebra by `symmDiagMap Φ A`. -/
theorem adjoin_range_symmDiagMap : Algebra.adjoin Φ (Set.range (symmDiagMap Φ A)) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem _ hu => rcases hu with ⟨a, rfl⟩; exact Algebra.subset_adjoin ⟨a, rfl⟩
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
  | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2

/-- `symmetricDiagSubalgebra Φ A` is generated as a non-unital `Φ`-algebra by `symmDiagMap`. -/
theorem nonUnitalAdjoin_range_symmDiagMap :
    NonUnitalAlgebra.adjoin Φ (Set.range (symmDiagMap Φ A)) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem _ hu => rcases hu with ⟨a, rfl⟩; exact NonUnitalAlgebra.subset_adjoin Φ ⟨a, rfl⟩
  | algebraMap r =>
    have hr : (⟨algebraMap Φ (A × Aᵐᵒᵖ) r, Subalgebra.algebraMap_mem _ r⟩ :
        symmetricDiagSubalgebra Φ A) = symmDiagMap Φ A (algebraMap Φ A r) :=
      Subtype.ext <| by ext <;> simp
    rw [hr]; exact NonUnitalAlgebra.subset_adjoin Φ ⟨algebraMap Φ A r, rfl⟩
  | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
  | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2

/-- Extensionality for `NonUnitalAlgHom`s out of `symmetricDiagSubalgebra Φ A`. -/
theorem symmetricDiagSubalgebra_nonUnitalAlgHom_ext {B : Type*}
    [NonUnitalNonAssocRing B] [Module Φ B] {χ₁ χ₂ : symmetricDiagSubalgebra Φ A →ₙₐ[Φ] B}
    (h : ∀ a : A, χ₁ (symmDiagMap Φ A a) = χ₂ (symmDiagMap Φ A a)) : χ₁ = χ₂ := by
  refine NonUnitalAlgHom.ext fun x ↦ ?_
  have hx : x ∈ NonUnitalAlgebra.adjoin Φ (Set.range (symmDiagMap Φ A)) := by
    rw [nonUnitalAdjoin_range_symmDiagMap]; trivial
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem _ hu => rcases hu with ⟨a, rfl⟩; exact h a
  | add _ _ _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]
  | zero => exact (map_zero χ₁).trans (map_zero χ₂).symm
  | mul _ _ _ _ ih1 ih2 => rw [map_mul, map_mul, ih1, ih2]
  | smul _ _ _ ih => rw [NonUnitalAlgHom.map_smul, NonUnitalAlgHom.map_smul, ih]
end StandardMap

end SymmetricDiagonal

namespace NonUnitalJordanAlgHom

section Standard
variable {Φ A B : Type*} [CommRing Φ] [Ring A] [Algebra Φ A]
  [NonUnitalNonAssocRing B] [Module Φ B]

/-- A Jordan homomorphism `φ : A → B` is *standard* if it factors through `symmDiagMap Φ A`. -/
def IsStandard (φ : NonUnitalJordanAlgHom Φ A B) : Prop :=
  ∃ χ : symmetricDiagSubalgebra Φ A →ₙₐ[Φ] B, ∀ a : A, χ (symmDiagMap Φ A a) = φ a
theorem isStandard_def (φ : NonUnitalJordanAlgHom Φ A B) :
    φ.IsStandard =
      (∃ χ : symmetricDiagSubalgebra Φ A →ₙₐ[Φ] B, ∀ a : A, χ (symmDiagMap Φ A a) = φ a) := rfl
theorem isStandard_iff (φ : NonUnitalJordanAlgHom Φ A B) :
    φ.IsStandard ↔
      ∃ χ : symmetricDiagSubalgebra Φ A →ₙₐ[Φ] B, ∀ a : A, χ (symmDiagMap Φ A a) = φ a := Iff.rfl

/-- Unique factorization of a standard Jordan homomorphism through `symmetricDiagSubalgebra`. -/
theorem IsStandard.existsUnique {φ : NonUnitalJordanAlgHom Φ A B} (h : φ.IsStandard) :
    ∃! χ : symmetricDiagSubalgebra Φ A →ₙₐ[Φ] B, ∀ a : A, χ (symmDiagMap Φ A a) = φ a := by
  rcases h with ⟨χ, hχ⟩
  exact ⟨χ, hχ, fun χ' hχ' ↦
    symmetricDiagSubalgebra_nonUnitalAlgHom_ext fun a ↦ (hχ' a).trans (hχ a).symm⟩

/-- Every non-unital `Φ`-algebra homomorphism is a standard Jordan homomorphism. -/
theorem isStandard_ofNonUnitalAlgHom (f : A →ₙₐ[Φ] B) : (ofNonUnitalAlgHom f).IsStandard :=
  let fstSub : symmetricDiagSubalgebra Φ A →ₙₐ[Φ] A :=
    { toFun := fun x ↦ (x : A × Aᵐᵒᵖ).1
      map_smul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  ⟨f.comp fstSub, fun _ ↦ rfl⟩
end Standard

section StandardOpposite
variable {Φ A B : Type*} [CommRing Φ] [Ring A] [Algebra Φ A] [NonUnitalRing B] [Module Φ B]

/-- Every non-unital `Φ`-algebra antihomomorphism is a standard Jordan homomorphism. -/
theorem isStandard_ofMulOppositeNonUnitalAlgHom (f : A →ₙₐ[Φ] Bᵐᵒᵖ) :
    (ofMulOppositeNonUnitalAlgHom f).IsStandard :=
  ⟨{ toFun := fun x ↦ MulOpposite.unop (f (MulOpposite.unop (x : A × Aᵐᵒᵖ).2))
     map_smul' := fun r x ↦ by
       change MulOpposite.unop (f (MulOpposite.unop (r • (x : A × Aᵐᵒᵖ).2))) = _
       rw [MulOpposite.unop_smul, NonUnitalAlgHom.map_smul, MonoidHom.id_apply,
         MulOpposite.unop_smul]
     map_zero' := by simp
     map_add' := fun x y ↦ by
       change MulOpposite.unop (f (MulOpposite.unop ((x : A × Aᵐᵒᵖ).2 + (y : A × Aᵐᵒᵖ).2))) = _
       rw [MulOpposite.unop_add, map_add, MulOpposite.unop_add]
     map_mul' := fun x y ↦ by
       change MulOpposite.unop (f (MulOpposite.unop ((x : A × Aᵐᵒᵖ).2 * (y : A × Aᵐᵒᵖ).2))) = _
       rw [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul] }, fun _ ↦ rfl⟩
end StandardOpposite

section StandardUnital
variable {Φ A B : Type*} [CommRing Φ] [Ring A] [Algebra Φ A] [Ring B] [Algebra Φ B]

/-- Unital lift of a standard Jordan homomorphism with `φ 1 = 1`. -/
noncomputable def IsStandard.toAlgHom {φ : NonUnitalJordanAlgHom Φ A B}
    (h : φ.IsStandard) (h1 : φ 1 = 1) : symmetricDiagSubalgebra Φ A →ₐ[Φ] B :=
  let χ := Classical.choose h
  have hχ1 : χ 1 = 1 := by rw [← symmDiagMap_one Φ A, Classical.choose_spec h 1, h1]
  { toFun := χ, map_one' := hχ1, map_mul' := map_mul χ, map_zero' := map_zero χ,
    map_add' := map_add χ
    commutes' := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        NonUnitalAlgHom.map_smul, MonoidHom.id_apply, hχ1] }

@[simp, grind =] theorem IsStandard.toAlgHom_symmDiagMap {φ : NonUnitalJordanAlgHom Φ A B}
    (h : φ.IsStandard) (h1 : φ 1 = 1) (a : A) :
    h.toAlgHom h1 (symmDiagMap Φ A a) = φ a := Classical.choose_spec h a
end StandardUnital

end NonUnitalJordanAlgHom

/-! ### 4. Universal Special Enveloping Algebra `UniversalSpecialEnvelope` -/

namespace UniversalSpecialEnvelope

/-- The defining two-sided ideal `J` in `TensorAlgebra Φ A`. -/
def relIdeal (Φ A : Type*) [CommRing Φ] [NonUnitalNonAssocRing A] [Module Φ A] :
    TwoSidedIdeal (TensorAlgebra Φ A) :=
  TwoSidedIdeal.span
    {z | (∃ a : A, TensorAlgebra.ι Φ a * TensorAlgebra.ι Φ a - TensorAlgebra.ι Φ (a * a) = z) ∨
      (∃ a b : A, TensorAlgebra.ι Φ a * TensorAlgebra.ι Φ b * TensorAlgebra.ι Φ a -
        TensorAlgebra.ι Φ (a * b * a) = z)}
theorem relIdeal_def (Φ A : Type*) [CommRing Φ] [NonUnitalNonAssocRing A] [Module Φ A] :
    relIdeal Φ A = TwoSidedIdeal.span
      {z | (∃ a : A, TensorAlgebra.ι Φ a * TensorAlgebra.ι Φ a - TensorAlgebra.ι Φ (a * a) = z) ∨
        (∃ a b : A, TensorAlgebra.ι Φ a * TensorAlgebra.ι Φ b * TensorAlgebra.ι Φ a -
          TensorAlgebra.ι Φ (a * b * a) = z)} := rfl

end UniversalSpecialEnvelope

/-- The **universal special enveloping algebra** $U(A) = T(A) / J$. -/
abbrev UniversalSpecialEnvelope (Φ A : Type*) [CommRing Φ] [NonUnitalNonAssocRing A] [Module Φ A] :
    Type _ := TensorAlgebra Φ A ⧸ UniversalSpecialEnvelope.relIdeal Φ A

namespace UniversalSpecialEnvelope

section Envelope
variable {Φ A B : Type*} [CommRing Φ] [NonUnitalNonAssocRing A] [Module Φ A]

variable (Φ A) in
/-- Canonical non-unital Jordan `Φ`-algebra homomorphism `u : A → UniversalSpecialEnvelope Φ A`. -/
def u : NonUnitalJordanAlgHom Φ A (UniversalSpecialEnvelope Φ A) where
  toFun a := TwoSidedIdeal.Quotient.mk (relIdeal Φ A) (TensorAlgebra.ι Φ a)
  map_add' a b := by rw [map_add]; exact map_add (TwoSidedIdeal.Quotient.mk (relIdeal Φ A)) _ _
  map_smul' r a := by
    rw [LinearMap.map_smul, RingHom.id_apply, Algebra.smul_def, map_mul,
      ← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
    exact (Algebra.smul_def r _).symm
  map_sq' a := by
    set q := TwoSidedIdeal.Quotient.mk (relIdeal Φ A)
    rw [eq_comm, ← sub_eq_zero, ← map_mul q, ← map_sub q]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.subset_span (Or.inl ⟨a, rfl⟩))
  map_mul_mul_self' a b := by
    set q := TwoSidedIdeal.Quotient.mk (relIdeal Φ A)
    rw [eq_comm, ← sub_eq_zero, ← map_mul q, ← map_mul q, ← map_sub q]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
      (TwoSidedIdeal.subset_span (Or.inr ⟨a, b, rfl⟩))

theorem u_def (a : A) :
    u Φ A a = TwoSidedIdeal.Quotient.mk (relIdeal Φ A) (TensorAlgebra.ι Φ a) := rfl
@[grind =] theorem u_apply (a : A) :
    u Φ A a = TwoSidedIdeal.Quotient.mk (relIdeal Φ A) (TensorAlgebra.ι Φ a) := rfl
@[simp] theorem mk_ι_eq_u (a : A) :
    TwoSidedIdeal.Quotient.mk (relIdeal Φ A) (TensorAlgebra.ι Φ a) = u Φ A a := rfl
/-- Defining square relation `u Φ A a * u Φ A a = u Φ A (a * a)`. -/
theorem u_mul_self (a : A) : u Φ A a * u Φ A a = u Φ A (a * a) := ((u Φ A).map_sq a).symm
/-- Defining triple relation `u Φ A a * u Φ A b * u Φ A a = u Φ A (a * b * a)`. -/
theorem u_mul_mul_self (a b : A) : u Φ A a * u Φ A b * u Φ A a = u Φ A (a * b * a) :=
  ((u Φ A).map_mul_mul_self a b).symm
/-- Anticommutator relation in `UniversalSpecialEnvelope Φ A`. -/
theorem u_jordanMul (a b : A) : u Φ A (a * b + b * a) = u Φ A a * u Φ A b + u Φ A b * u Φ A a :=
  (u Φ A).map_jordanMul a b
/-- Polarized triple relation in `UniversalSpecialEnvelope Φ A`. -/
theorem u_mul_add_mul (a b c : A) : u Φ A (a * b * c + c * b * a) =
    u Φ A a * u Φ A b * u Φ A c + u Φ A c * u Φ A b * u Φ A a := (u Φ A).map_mul_add_mul a b c

section UnitalTarget
variable [Ring B] [Algebra Φ B]

/-- Uniqueness for `AlgHom`s out of `UniversalSpecialEnvelope Φ A` agreeing on `u Φ A`. -/
theorem hom_ext {ψ₁ ψ₂ : UniversalSpecialEnvelope Φ A →ₐ[Φ] B}
    (h : ∀ a : A, ψ₁ (u Φ A a) = ψ₂ (u Φ A a)) : ψ₁ = ψ₂ := by
  refine AlgHom.ext fun x ↦ ?_
  induction x using TwoSidedIdeal.Quotient.induction_on with | h t =>
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    have hr : TwoSidedIdeal.Quotient.mk (relIdeal Φ A) (algebraMap Φ (TensorAlgebra Φ A) r) =
        algebraMap Φ (UniversalSpecialEnvelope Φ A) r :=
      (TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk _ _).symm
    rw [hr, AlgHom.commutes, AlgHom.commutes]
  | ι a => rw [mk_ι_eq_u]; exact h a
  | mul _ _ ihx ihy => rw [map_mul, map_mul, map_mul, ihx, ihy]
  | add _ _ ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]

/-- Unital `Φ`-algebra homomorphism lifted from `φ : NonUnitalJordanAlgHom Φ A B`. -/
def liftHom (φ : NonUnitalJordanAlgHom Φ A B) : UniversalSpecialEnvelope Φ A →ₐ[Φ] B :=
  let F := TensorAlgebra.lift Φ (φ : A →ₗ[Φ] B)
  have hrel : ∀ z ∈ relIdeal Φ A, (F : TensorAlgebra Φ A →+* B).toNonUnitalRingHom z = 0 := by
    intro z hz
    induction hz using TwoSidedIdeal.span_induction with
    | mem _ hu =>
      rcases hu with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · exact show F (TensorAlgebra.ι Φ a * TensorAlgebra.ι Φ a - TensorAlgebra.ι Φ (a * a)) = 0
          from by simp [F]
      · exact show F (TensorAlgebra.ι Φ a * TensorAlgebra.ι Φ b * TensorAlgebra.ι Φ a -
          TensorAlgebra.ι Φ (a * b * a)) = 0 from by simp [F]
    | zero => exact map_zero _
    | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
    | neg _ _ ih => rw [map_neg, ih, neg_zero]
    | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
    | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]
  { TwoSidedIdeal.Quotient.lift (relIdeal Φ A)
      (F : TensorAlgebra Φ A →+* B).toNonUnitalRingHom hrel with
    map_one' := by
      rw [← TwoSidedIdeal.Quotient.mk_one (relIdeal Φ A)]
      exact (TwoSidedIdeal.Quotient.lift_mk (relIdeal Φ A) _ hrel 1).trans (map_one F)
    commutes' := fun r ↦ by
      rw [show algebraMap Φ (UniversalSpecialEnvelope Φ A) r =
        TwoSidedIdeal.Quotient.mk (relIdeal Φ A) (algebraMap Φ (TensorAlgebra Φ A) r) from
        TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk _ _]
      exact (TwoSidedIdeal.Quotient.lift_mk (relIdeal Φ A) _ hrel _).trans (F.commutes r) }

@[simp, grind =] theorem liftHom_u (φ : NonUnitalJordanAlgHom Φ A B) (a : A) :
    liftHom φ (u Φ A a) = φ a := by
  change TwoSidedIdeal.Quotient.lift (relIdeal Φ A) _ _
    (TwoSidedIdeal.Quotient.mk (relIdeal Φ A) (TensorAlgebra.ι Φ a)) = φ a
  rw [TwoSidedIdeal.Quotient.lift_mk]; exact TensorAlgebra.lift_ι_apply _ _

variable (Φ) in
/-- **Universal property of `UniversalSpecialEnvelope Φ A`**: non-unital Jordan homomorphisms
`A → B` into a unital algebra `B` correspond bijectively to `UniversalSpecialEnvelope Φ A →ₐ[Φ] B`.
-/
def lift : NonUnitalJordanAlgHom Φ A B ≃ (UniversalSpecialEnvelope Φ A →ₐ[Φ] B) where
  toFun := liftHom
  invFun ψ := (NonUnitalJordanAlgHom.ofAlgHom ψ).comp (u Φ A)
  left_inv φ := NonUnitalJordanAlgHom.ext fun a ↦ liftHom_u φ a
  right_inv ψ := hom_ext fun a ↦ liftHom_u ((NonUnitalJordanAlgHom.ofAlgHom ψ).comp (u Φ A)) a
theorem lift_def (φ : NonUnitalJordanAlgHom Φ A B) : lift Φ φ = liftHom φ := rfl
@[simp, grind =] theorem lift_u (φ : NonUnitalJordanAlgHom Φ A B) (a : A) :
    lift Φ φ (u Φ A a) = φ a := liftHom_u φ a
@[simp, grind =] theorem lift_symm_apply (ψ : UniversalSpecialEnvelope Φ A →ₐ[Φ] B) (a : A) :
    (lift Φ).symm ψ a = ψ (u Φ A a) := rfl
end UnitalTarget

section Subalgebra
variable (Φ A) in
/-- The non-unital `Φ`-subalgebra of `UniversalSpecialEnvelope Φ A` generated by `u Φ A`. -/
def uSubalgebra : NonUnitalSubalgebra Φ (UniversalSpecialEnvelope Φ A) :=
  NonUnitalAlgebra.adjoin Φ (Set.range (u Φ A))
theorem uSubalgebra_def : uSubalgebra Φ A = NonUnitalAlgebra.adjoin Φ (Set.range (u Φ A)) := rfl
theorem mem_uSubalgebra_iff {x : UniversalSpecialEnvelope Φ A} :
    x ∈ uSubalgebra Φ A ↔ x ∈ NonUnitalAlgebra.adjoin Φ (Set.range (u Φ A)) := Iff.rfl
/-- Every generator `u Φ A a` belongs to `uSubalgebra Φ A`. -/
theorem u_mem_uSubalgebra (a : A) : u Φ A a ∈ uSubalgebra Φ A :=
  NonUnitalAlgebra.subset_adjoin Φ ⟨a, rfl⟩

/-- `uSubalgebra Φ A` is generated as a non-unital `Φ`-algebra by `u Φ A`. -/
theorem adjoin_range_uSubalgebra :
    NonUnitalAlgebra.adjoin Φ
      (Set.range fun a : A ↦ (⟨u Φ A a, u_mem_uSubalgebra a⟩ : uSubalgebra Φ A)) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, hx⟩ -
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem _ hu => rcases hu with ⟨a, rfl⟩; exact NonUnitalAlgebra.subset_adjoin Φ ⟨a, rfl⟩
  | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
  | zero => exact zero_mem _
  | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2
  | smul r _ _ ih => exact SMulMemClass.smul_mem r ih

/-- Two `NonUnitalAlgHom`s out of `uSubalgebra Φ A` agree when they agree on `u Φ A`. -/
theorem uSubalgebra_hom_ext {C : Type*} [NonUnitalNonAssocRing C] [Module Φ C]
    {ψ₁ ψ₂ : uSubalgebra Φ A →ₙₐ[Φ] C}
    (h : ∀ a : A, ψ₁ ⟨u Φ A a, u_mem_uSubalgebra a⟩ = ψ₂ ⟨u Φ A a, u_mem_uSubalgebra a⟩) :
    ψ₁ = ψ₂ := by
  refine NonUnitalAlgHom.ext fun x ↦ ?_
  have hx : x ∈ NonUnitalAlgebra.adjoin Φ
      (Set.range fun a : A ↦ (⟨u Φ A a, u_mem_uSubalgebra a⟩ : uSubalgebra Φ A)) := by
    rw [adjoin_range_uSubalgebra]; trivial
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem _ hu => rcases hu with ⟨a, rfl⟩; exact h a
  | add _ _ _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]
  | zero => exact (map_zero ψ₁).trans (map_zero ψ₂).symm
  | mul _ _ _ _ ih1 ih2 => rw [map_mul, map_mul, ih1, ih2]
  | smul _ _ _ ih => rw [NonUnitalAlgHom.map_smul, NonUnitalAlgHom.map_smul, ih]

private theorem fst_unitization_lift_eq_zero [NonUnitalRing B] [Module Φ B]
    [IsScalarTower Φ B B] [SMulCommClass Φ B B] (φ : NonUnitalJordanAlgHom Φ A B)
    {x : UniversalSpecialEnvelope Φ A} (hx : x ∈ uSubalgebra Φ A) :
    (lift Φ ((NonUnitalJordanAlgHom.ofNonUnitalAlgHom
      (Unitization.inrNonUnitalAlgHom Φ B)).comp φ) x).fst = 0 := by
  let ψ := lift Φ
    ((NonUnitalJordanAlgHom.ofNonUnitalAlgHom (Unitization.inrNonUnitalAlgHom Φ B)).comp φ)
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem _ hu => rcases hu with ⟨a, rfl⟩; change (ψ (u Φ A a)).fst = 0; simp [ψ]
  | add _ _ _ _ ih1 ih2 =>
    change (ψ (_ + _)).fst = 0; rw [map_add, Unitization.fst_add, ih1, ih2, add_zero]
  | zero => change (ψ 0).fst = 0; rw [map_zero, Unitization.fst_zero]
  | mul _ _ _ _ ih1 ih2 =>
    change (ψ (_ * _)).fst = 0; rw [map_mul, Unitization.fst_mul, ih1, ih2, mul_zero]
  | smul _ _ _ ih => change (ψ (_ • _)).fst = 0; rw [map_smul, Unitization.fst_smul, ih, smul_zero]

variable (Φ) in
/-- Universal lift of `φ : NonUnitalJordanAlgHom Φ A B` into a possibly non-unital algebra `B`. -/
def liftNonUnital [NonUnitalRing B] [Module Φ B] [IsScalarTower Φ B B] [SMulCommClass Φ B B]
    (φ : NonUnitalJordanAlgHom Φ A B) : uSubalgebra Φ A →ₙₐ[Φ] B :=
  let ψ := lift Φ
    ((NonUnitalJordanAlgHom.ofNonUnitalAlgHom (Unitization.inrNonUnitalAlgHom Φ B)).comp φ)
  { toFun := fun x ↦ (ψ x).snd
    map_smul' := fun r x ↦ by
      simp only [MonoidHom.id_apply]
      change (ψ (r • (x : UniversalSpecialEnvelope Φ A))).snd = r • (ψ x).snd
      rw [map_smul, Unitization.snd_smul]
    map_zero' := by change (ψ 0).snd = 0; rw [map_zero, Unitization.snd_zero]
    map_add' := fun x y ↦ by
      change (ψ ((x : UniversalSpecialEnvelope Φ A) + y)).snd = _; rw [map_add, Unitization.snd_add]
    map_mul' := fun x y ↦ by
      change (ψ ((x : UniversalSpecialEnvelope Φ A) * y)).snd = _
      rw [map_mul, Unitization.snd_mul, fst_unitization_lift_eq_zero φ x.2,
        fst_unitization_lift_eq_zero φ y.2, zero_smul, zero_smul, zero_add, zero_add] }

theorem liftNonUnital_def [NonUnitalRing B] [Module Φ B]
    [IsScalarTower Φ B B] [SMulCommClass Φ B B] (φ : NonUnitalJordanAlgHom Φ A B)
    (x : uSubalgebra Φ A) :
    liftNonUnital Φ φ x =
      (lift Φ ((NonUnitalJordanAlgHom.ofNonUnitalAlgHom
        (Unitization.inrNonUnitalAlgHom Φ B)).comp φ) x).snd := rfl
@[simp, grind =] theorem liftNonUnital_u [NonUnitalRing B] [Module Φ B]
    [IsScalarTower Φ B B] [SMulCommClass Φ B B] (φ : NonUnitalJordanAlgHom Φ A B) (a : A)
    (ha : u Φ A a ∈ uSubalgebra Φ A := u_mem_uSubalgebra a) :
    liftNonUnital Φ φ ⟨u Φ A a, ha⟩ = φ a := by simp [liftNonUnital_def]
end Subalgebra

section Star
variable (Φ A) in
/-- Canonical `Φ`-algebra antiautomorphism `U(A) →ₐ[Φ] U(A)ᵐᵒᵖ` fixing `u Φ A`. -/
def starOpHom : UniversalSpecialEnvelope Φ A →ₐ[Φ] (UniversalSpecialEnvelope Φ A)ᵐᵒᵖ :=
  lift Φ
    { toFun := fun a ↦ MulOpposite.op (u Φ A a)
      map_add' := fun a b ↦ by rw [map_add, MulOpposite.op_add]
      map_smul' := fun r a ↦ by rw [map_smul, RingHom.id_apply, MulOpposite.op_smul]
      map_sq' := fun a ↦ by rw [← MulOpposite.op_mul, u_mul_self]
      map_mul_mul_self' := fun a b ↦ by
        rw [mul_assoc, ← MulOpposite.op_mul, ← MulOpposite.op_mul, u_mul_mul_self] }
@[simp, grind =] theorem starOpHom_u (a : A) :
    starOpHom Φ A (u Φ A a) = MulOpposite.op (u Φ A a) := lift_u _ a

/-- Canonical `StarRing` involution on `UniversalSpecialEnvelope Φ A` fixing every `u Φ A a`. -/
scoped instance instStarRing : StarRing (UniversalSpecialEnvelope Φ A) where
  star x := MulOpposite.unop (starOpHom Φ A x)
  star_involutive x := by
    let ψ : UniversalSpecialEnvelope Φ A →ₐ[Φ] UniversalSpecialEnvelope Φ A :=
      ((AlgEquiv.opOp Φ (UniversalSpecialEnvelope Φ A)).symm.toAlgHom.comp
        (AlgHom.op (starOpHom Φ A))).comp (starOpHom Φ A)
    have hψ : ψ = AlgHom.id Φ (UniversalSpecialEnvelope Φ A) := hom_ext fun a ↦ by simp [ψ]
    exact DFunLike.congr_fun hψ x
  star_mul _ _ := by simp only [map_mul, MulOpposite.unop_mul]
  star_add _ _ := by simp only [map_add, MulOpposite.unop_add]

@[simp, grind =] theorem star_u (a : A) : star (u Φ A a) = u Φ A a := by
  change MulOpposite.unop (starOpHom Φ A (u Φ A a)) = u Φ A a; rw [starOpHom_u]; rfl
@[simp, grind =] theorem star_smul (r : Φ) (x : UniversalSpecialEnvelope Φ A) :
    star (r • x) = r • star x := by
  change MulOpposite.unop (starOpHom Φ A (r • x)) = r • MulOpposite.unop (starOpHom Φ A x)
  rw [map_smul, MulOpposite.unop_smul]

/-- `uSubalgebra Φ A` is closed under the canonical involution `star`. -/
theorem star_mem_uSubalgebra {x : UniversalSpecialEnvelope Φ A} (hx : x ∈ uSubalgebra Φ A) :
    star x ∈ uSubalgebra Φ A := by
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem _ hu => rcases hu with ⟨a, rfl⟩; rw [star_u]; exact u_mem_uSubalgebra a
  | add _ _ _ _ ih1 ih2 => rw [star_add]; exact add_mem ih1 ih2
  | zero => rw [star_zero]; exact zero_mem _
  | mul _ _ _ _ ih1 ih2 => rw [star_mul]; exact mul_mem ih2 ih1
  | smul r _ _ ih => rw [star_smul]; exact SMulMemClass.smul_mem r ih
end Star

end Envelope

section UnitalSource
variable (Φ A : Type*) [CommRing Φ] [Ring A] [Algebra Φ A]

/-- Canonical `Φ`-algebra homomorphism
`π : UniversalSpecialEnvelope Φ A →ₐ[Φ] symmetricDiagSubalgebra Φ A`. -/
def pi : UniversalSpecialEnvelope Φ A →ₐ[Φ] symmetricDiagSubalgebra Φ A := lift Φ (symmDiagMap Φ A)
theorem pi_def : pi Φ A = lift Φ (symmDiagMap Φ A) := rfl
@[simp, grind =] theorem pi_u (a : A) : pi Φ A (u Φ A a) = symmDiagMap Φ A a :=
  lift_u (symmDiagMap Φ A) a

variable {Φ A}

/-- `u Φ A` is injective whenever `A` is a unital `Φ`-algebra. -/
theorem u_injective : Function.Injective (u Φ A) := fun _ _ h ↦ by
  have hpi := congrArg (pi Φ A) h; rw [pi_u, pi_u] at hpi; exact symmDiagMap_injective hpi
/-- `UniversalSpecialEnvelope Φ A` is nontrivial whenever `A` is a nontrivial unital algebra. -/
scoped instance instNontrivial [Nontrivial A] : Nontrivial (UniversalSpecialEnvelope Φ A) :=
  u_injective.nontrivial
/-- `u Φ A 1` is a left identity on `uSubalgebra Φ A`. -/
theorem u_one_mul_mem {x : UniversalSpecialEnvelope Φ A} (hx : x ∈ uSubalgebra Φ A) :
    u Φ A 1 * x = x := by
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem _ hu => rcases hu with ⟨a, rfl⟩; exact (u Φ A).map_one_mul_apply a
  | add _ _ _ _ ih1 ih2 => rw [mul_add, ih1, ih2]
  | zero => exact mul_zero _
  | mul _ _ _ _ ih1 _ => rw [← mul_assoc, ih1]
  | smul _ _ _ ih => rw [mul_smul_comm, ih]
/-- `u Φ A 1` is a right identity on `uSubalgebra Φ A`. -/
theorem mul_u_one_mem {x : UniversalSpecialEnvelope Φ A} (hx : x ∈ uSubalgebra Φ A) :
    x * u Φ A 1 = x := by
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem _ hu => rcases hu with ⟨a, rfl⟩; exact (u Φ A).apply_mul_map_one a
  | add _ _ _ _ ih1 ih2 => rw [add_mul, ih1, ih2]
  | zero => exact zero_mul _
  | mul _ _ _ _ _ ih2 => rw [mul_assoc, ih2]
  | smul _ _ _ ih => rw [smul_mul_assoc, ih]
/-- `pi Φ A` intertwines `star` on `UniversalSpecialEnvelope Φ A` with `prodOpSwap Φ`. -/
theorem pi_star (x : UniversalSpecialEnvelope Φ A) :
    (pi Φ A (star x) : A × Aᵐᵒᵖ) = prodOpSwap Φ (pi Φ A x) := by
  induction x using TwoSidedIdeal.Quotient.induction_on with | h t =>
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    have hr : TwoSidedIdeal.Quotient.mk (relIdeal Φ A) (algebraMap Φ (TensorAlgebra Φ A) r) =
        algebraMap Φ (UniversalSpecialEnvelope Φ A) r :=
      (TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk _ _).symm
    have hstar : star (algebraMap Φ (UniversalSpecialEnvelope Φ A) r) =
        algebraMap Φ (UniversalSpecialEnvelope Φ A) r := by
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    rw [hr, hstar]; ext <;> simp [AlgHom.commutes]
  | ι a => rw [mk_ι_eq_u, star_u, pi_u, coe_symmDiagMap_apply, prodOpSwap_symmDiagPair]
  | add _ _ ihx ihy =>
    rw [map_add (TwoSidedIdeal.Quotient.mk (relIdeal Φ A)), star_add, map_add, map_add,
      Subalgebra.coe_add, Subalgebra.coe_add, map_add, ihx, ihy]
  | mul _ _ ihx ihy =>
    rw [map_mul (TwoSidedIdeal.Quotient.mk (relIdeal Φ A)), star_mul, map_mul, map_mul,
      Subalgebra.coe_mul, Subalgebra.coe_mul, ihx, ihy, ← prodOpSwap_mul]
/-- First coordinate of `pi Φ A (star x)`. -/
theorem pi_star_fst (x : UniversalSpecialEnvelope Φ A) :
    (pi Φ A (star x) : A × Aᵐᵒᵖ).1 = MulOpposite.unop (pi Φ A x : A × Aᵐᵒᵖ).2 := by
  rw [pi_star, prodOpSwap_apply]
/-- Second coordinate of `pi Φ A (star x)`. -/
theorem pi_star_snd (x : UniversalSpecialEnvelope Φ A) :
    (pi Φ A (star x) : A × Aᵐᵒᵖ).2 = MulOpposite.op (pi Φ A x : A × Aᵐᵒᵖ).1 := by
  rw [pi_star, prodOpSwap_apply]
end UnitalSource

end UniversalSpecialEnvelope

/-! ### 5. Bimodule Antiderivations and Jordan Bimodule Derivations -/

/-- A `k`-linear antiderivation `A → M` satisfying `D 1 = 0` and
`D (a * b) = b • D a + MulOpposite.op a • D b`. -/
structure BimoduleAntiderivation (k A M : Type*)
    [CommSemiring k] [Semiring A] [AddCommMonoid M] [Algebra k A]
    [Module k M] [Module A M] [Module Aᵐᵒᵖ M] extends A →ₗ[k] M where
  /-- Vanishing on the multiplicative identity `1`. -/
  protected map_one_eq_zero' : toLinearMap 1 = 0
  /-- Antileibniz rule `D (a * b) = b • D a + MulOpposite.op a • D b`. -/
  protected antileibniz' (a b : A) :
    toLinearMap (a * b) = b • toLinearMap a + MulOpposite.op a • toLinearMap b

namespace BimoduleAntiderivation

section Basic
variable {k A M : Type*} [CommSemiring k] [Semiring A] [AddCommMonoid M]
  [Algebra k A] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]

/-- Function coercion for `BimoduleAntiderivation`. -/
instance instFunLike : FunLike (BimoduleAntiderivation k A M) A M where
  coe D := D.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.coe_injective h
/-- `LinearMapClass` for `BimoduleAntiderivation`. -/
instance instLinearMapClass : LinearMapClass (BimoduleAntiderivation k A M) k A M where
  map_add D := D.map_add'
  map_smulₛₗ D := D.map_smul'

@[ext] theorem ext {D E : BimoduleAntiderivation k A M} (h : ∀ a, D a = E a) : D = E :=
  DFunLike.ext D E h
@[simp, grind =] theorem coe_toLinearMap (D : BimoduleAntiderivation k A M) :
    ⇑D.toLinearMap = D := rfl
theorem toLinearMap_apply (D : BimoduleAntiderivation k A M) (a : A) : D.toLinearMap a = D a := rfl
/-- `D 1 = 0` for a bimodule antiderivation `D`. -/
@[simp] theorem map_one_eq_zero (D : BimoduleAntiderivation k A M) : D 1 = 0 := D.map_one_eq_zero'
/-- Antileibniz identity `D (a * b) = b • D a + MulOpposite.op a • D b`. -/
@[simp] theorem antileibniz (D : BimoduleAntiderivation k A M) (a b : A) :
    D (a * b) = b • D a + MulOpposite.op a • D b := D.antileibniz' a b
/-- Every bimodule antiderivation vanishes on `algebraMap k A r`. -/
@[simp] theorem map_algebraMap (D : BimoduleAntiderivation k A M) (r : k) :
    D (algebraMap k A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one_eq_zero, smul_zero]
end Basic

section RingTarget
variable {k A M : Type*} [CommSemiring k] [Ring A] [AddCommGroup M]
  [Algebra k A] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]

/-- Construct a `BimoduleAntiderivation` over `[AddCommGroup M]` from the antileibniz identity. -/
def ofAntileibniz (D : A →ₗ[k] M)
    (hD : ∀ a b : A, D (a * b) = b • D a + MulOpposite.op a • D b) :
    BimoduleAntiderivation k A M where
  toLinearMap := D
  map_one_eq_zero' := by
    have h1 := hD 1 1; rw [mul_one, MulOpposite.op_one, one_smul, one_smul] at h1
    exact add_left_cancel (a := D 1) (by rw [← h1, add_zero])
  antileibniz' := hD
@[simp, grind =] theorem ofAntileibniz_apply (D : A →ₗ[k] M)
    (hD : ∀ a b : A, D (a * b) = b • D a + MulOpposite.op a • D b) (a : A) :
    ofAntileibniz D hD a = D a := rfl
end RingTarget

end BimoduleAntiderivation

/-- A `k`-linear Jordan bimodule derivation `A → M`. -/
structure JordanBimoduleDerivation (k A M : Type*)
    [CommSemiring k] [Semiring A] [AddCommMonoid M] [Algebra k A]
    [Module k M] [Module A M] [Module Aᵐᵒᵖ M] extends A →ₗ[k] M where
  /-- Jordan square rule `D (a * a) = a • D a + MulOpposite.op a • D a`. -/
  protected map_sq' (a : A) :
    toLinearMap (a * a) = a • toLinearMap a + MulOpposite.op a • toLinearMap a
  /-- Jordan triple product rule for `D (a * b * a)`. -/
  protected map_mul_mul_self' (a b : A) :
    toLinearMap (a * b * a) =
      MulOpposite.op (b * a) • toLinearMap a +
        a • (MulOpposite.op a • toLinearMap b) + (a * b) • toLinearMap a

namespace JordanBimoduleDerivation

section Basic
variable {k A M : Type*} [CommSemiring k] [Semiring A] [AddCommMonoid M]
  [Algebra k A] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]

/-- Function coercion for `JordanBimoduleDerivation`. -/
instance instFunLike : FunLike (JordanBimoduleDerivation k A M) A M where
  coe D := D.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.coe_injective h
/-- `LinearMapClass` for `JordanBimoduleDerivation`. -/
instance instLinearMapClass : LinearMapClass (JordanBimoduleDerivation k A M) k A M where
  map_add D := D.map_add'
  map_smulₛₗ D := D.map_smul'

@[ext] theorem ext {D E : JordanBimoduleDerivation k A M} (h : ∀ a, D a = E a) : D = E :=
  DFunLike.ext D E h
@[simp, grind =] theorem coe_toLinearMap (D : JordanBimoduleDerivation k A M) :
    ⇑D.toLinearMap = D := rfl
theorem toLinearMap_apply (D : JordanBimoduleDerivation k A M) (a : A) :
    D.toLinearMap a = D a := rfl
/-- Square derivation rule `D (a * a) = a • D a + MulOpposite.op a • D a`. -/
@[simp] theorem map_sq (D : JordanBimoduleDerivation k A M) (a : A) :
    D (a * a) = a • D a + MulOpposite.op a • D a := D.map_sq' a
/-- Triple product derivation rule for `D (a * b * a)`. -/
@[simp] theorem map_mul_mul_self (D : JordanBimoduleDerivation k A M) (a b : A) :
    D (a * b * a) =
      MulOpposite.op (b * a) • D a + a • (MulOpposite.op a • D b) + (a * b) • D a :=
  D.map_mul_mul_self' a b

/-- Any `TauCeti.BimoduleDerivation k A M` is a `JordanBimoduleDerivation k A M`. -/
def ofBimoduleDerivation [SMulCommClass A Aᵐᵒᵖ M] (D : TauCeti.BimoduleDerivation k A M) :
    JordanBimoduleDerivation k A M where
  toLinearMap := D.toLinearMap
  map_sq' a := by change D (a * a) = a • D a + MulOpposite.op a • D a; rw [D.leibniz]
  map_mul_mul_self' a b := by
    change D (a * b * a) =
      MulOpposite.op (b * a) • D a + a • (MulOpposite.op a • D b) + (a * b) • D a
    rw [D.leibniz (a * b) a, D.leibniz a b, smul_add, smul_smul, ← MulOpposite.op_mul,
      ← smul_comm a (MulOpposite.op a) (D b),
      add_comm (a • (MulOpposite.op a • D b)), add_comm ((a * b) • D a), add_assoc]
@[simp, grind =] theorem ofBimoduleDerivation_apply [SMulCommClass A Aᵐᵒᵖ M]
    (D : TauCeti.BimoduleDerivation k A M) (a : A) : ofBimoduleDerivation D a = D a := rfl
end Basic

section TrivSqZeroExt
variable {k A M : Type*} [CommSemiring k] [Ring A] [AddCommGroup M]
  [Algebra k A] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- Convert a `JordanBimoduleDerivation` to `NonUnitalJordanAlgHom k A (TrivSqZeroExt A M)`. -/
def toTrivSqZeroExtJordanAlgHom (D : JordanBimoduleDerivation k A M) :
    NonUnitalJordanAlgHom k A (TrivSqZeroExt A M) where
  toFun a := TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a)
  map_add' _ _ := TrivSqZeroExt.ext (by simp) (by simp)
  map_smul' _ _ := TrivSqZeroExt.ext (by simp) (by simp)
  map_sq' _ := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul_mul_self' a b := TrivSqZeroExt.ext (by simp) <| by
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      JordanBimoduleDerivation.map_mul_mul_self, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, smul_add]
    rw [← smul_comm a (MulOpposite.op a) (D b), smul_smul (MulOpposite.op a) (MulOpposite.op b),
      ← MulOpposite.op_mul]
    abel
@[simp, grind =] theorem toTrivSqZeroExtJordanAlgHom_apply (D : JordanBimoduleDerivation k A M)
    (a : A) : D.toTrivSqZeroExtJordanAlgHom a = TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a) := rfl
end TrivSqZeroExt

end JordanBimoduleDerivation

end Papers.arxiv_2509_17090
