module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "Cryptoanalysis of a
   tropical triad matrix semiring key exchange protocol", arXiv:2503.04555,
   https://arxiv.org/abs/2503.04555v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.AddIdempotent
public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Tactic.Abel

/-!
# Semirings, Right Semimodules, Tropical Numbers, and the Triad Semiring

This module formalizes Section 3 (`Preliminaries`) of
"Cryptoanalysis of a tropical triad matrix semiring key exchange protocol" (`arXiv:2503.04555v1`),
excluding circulant matrices which are developed alongside the circulant isomorphism in
`CirculantIso.lean`.

## Main declarations

* `Papers.arxiv_2503_04555.IsAddIdempotent`: additive idempotence `∀ a : R, a + a = a`,
  bridging Mathlib's `IdemSemiring` and `AddIdempSemiring`.
* `Papers.arxiv_2503_04555.IsRightSemimodule`: right semimodule axioms over a semiring `R`,
  instantiated on `Module Rᵐᵒᵖ M`, tropical numbers, triad triples, and triad matrices.
* `Papers.arxiv_2503_04555.TropicalExt`, `Papers.arxiv_2503_04555.TropicalInt`: canonical
  max-tropical semiring `MaxTropical (WithBot ℤ)` (and general `MaxTropical (WithBot Γ)`) with
  scoped `IdemCommSemiring` structure and `tropicalIntToRing` embedding.
* `Papers.arxiv_2503_04555.Triad`: the triad carrier `S × S × S`, its `Semiring`,
  `CommSemiring`, `IdemSemiring`, and `IdemCommSemiring` instances, `TriadTropicalInt`,
  `triadTropicalInt_exists_idemCommSemiring`, and concrete non-vacuity / non-degeneracy witnesses.

## Source correspondence

* `Arkiv.tex` (`arXiv:2503.04555v1`):
  * Lines 94–106 (Definition): `Semiring`, `IsAddIdempotent`, `IdemSemiring`.
  * Lines 108–121 (Definition): `IsRightSemimodule`.
  * Lines 123–129 (Definition): `TropicalInt`, `TropicalExt`, `tropicalIntToRing`.
  * Lines 131–138 (Definition): `Triad`, `Triad.instAdd`, `Triad.instMul`.
  * Lines 140–142 (Theorem): `Triad.instSemiring`, `Triad.instCommSemiring`,
    `Triad.instIdemCommSemiring`, `triadTropicalInt_exists_idemCommSemiring`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_04555

/-! ### 1. Additively Idempotent Semirings and Right Semimodules -/

section SemiringsAndSemimodules

/-- Predicate asserting that an additive structure is additively idempotent: `a + a = a` for all
elements `a`. -/
@[expose] def IsAddIdempotent (R : Type*) [Add R] : Prop :=
  ∀ a : R, a + a = a

/-- Definitional unfolding of `IsAddIdempotent`. -/
theorem isAddIdempotent_def (R : Type*) [Add R] :
    IsAddIdempotent R = ∀ a : R, a + a = a :=
  rfl

/-- Characterization of `IsAddIdempotent R`. -/
@[simp, grind =]
theorem isAddIdempotent_iff (R : Type*) [Add R] :
    IsAddIdempotent R ↔ ∀ a : R, a + a = a :=
  Iff.rfl

/-- Every Mathlib `IdemSemiring` is additively idempotent. -/
theorem isAddIdempotent_of_idemSemiring (R : Type*) [IdemSemiring R] :
    IsAddIdempotent R := fun a ↦ by
  rw [IdemSemiring.add_eq_sup, sup_idem]

/-- Every `AddIdempSemiring` is additively idempotent. -/
theorem isAddIdempotent_of_addIdempSemiring (R : Type*) [AddIdempSemiring R] :
    IsAddIdempotent R :=
  AddIdempSemiring.add_self

/-- A semiring `R` with additive idempotence carries a canonical `AddIdempSemiring` instance. -/
@[instance_reducible]
def addIdempSemiringOfSemiring {R : Type*} [Semiring R] (h : IsAddIdempotent R) :
    AddIdempSemiring R where
  add_self := h

/-- Predicate characterizing a right semimodule `M` over a semiring `R` with external right
action `smul : M → R → M` satisfying `(m · a) · b = m · (a · b)`, `m · (a + b) = m · a + m · b`,
`(m + n) · a = m · a + n · a`, and `0_M · a = 0_M`. -/
structure IsRightSemimodule (R : Type*) (M : Type*) [Semiring R] [AddCommMonoid M]
    (smul : M → R → M) : Prop where
  /-- Right scalar action is associative with respect to semiring multiplication. -/
  smul_assoc : ∀ (m : M) (a b : R), smul (smul m a) b = smul m (a * b)
  /-- Right scalar action distributes over addition in the scalar semiring. -/
  smul_add_right : ∀ (m : M) (a b : R), smul m (a + b) = smul m a + smul m b
  /-- Right scalar action distributes over addition in the semimodule. -/
  add_smul_left : ∀ (m n : M) (a : R), smul (m + n) a = smul m a + smul n a
  /-- Zero of the semimodule is absorbed on the left by any scalar. -/
  zero_smul_right : ∀ a : R, smul 0 a = 0

/-- Definitional unfolding of `IsRightSemimodule`. -/
theorem isRightSemimodule_iff {R M : Type*} [Semiring R] [AddCommMonoid M] (smul : M → R → M) :
    IsRightSemimodule R M smul ↔
      (∀ (m : M) (a b : R), smul (smul m a) b = smul m (a * b)) ∧
      (∀ (m : M) (a b : R), smul m (a + b) = smul m a + smul m b) ∧
      (∀ (m n : M) (a : R), smul (m + n) a = smul m a + smul n a) ∧
      (∀ a : R, smul 0 a = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Any Mathlib `Module Rᵐᵒᵖ M` satisfies `IsRightSemimodule R M` under `fun m a ↦ op a • m`. -/
theorem isRightSemimodule_of_moduleOpposite {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] :
    IsRightSemimodule R M (fun m a ↦ MulOpposite.op a • m) where
  smul_assoc m a b := by
    rw [smul_smul, ← MulOpposite.op_mul]
  smul_add_right m a b := by
    rw [MulOpposite.op_add, add_smul]
  add_smul_left m n a :=
    smul_add _ m n
  zero_smul_right _ :=
    smul_zero _

/-- Right multiplication in any semiring `R` satisfies `IsRightSemimodule R R`. -/
theorem isRightSemimodule_self (R : Type*) [Semiring R] :
    IsRightSemimodule R R (· * ·) where
  smul_assoc _ _ _ := mul_assoc _ _ _
  smul_add_right _ _ _ := mul_add _ _ _
  add_smul_left _ _ _ := add_mul _ _ _
  zero_smul_right _ := zero_mul _

end SemiringsAndSemimodules

/-! ### 2. Tropical Semiring `MaxTropical (WithBot Γ)` -/

section TropicalNumbers

/-- Extended max-tropical numbers `Γ ∪ {-∞}` represented on the canonical Mathlib carrier
`MaxTropical (WithBot Γ)`. -/
abbrev TropicalExt (Γ : Type*) :=
  MaxTropical (WithBot Γ)

/-- The integer tropical semiring `ℤ ∪ {-∞}` with `⊕ = max` and `⊙ = +`. -/
abbrev TropicalInt :=
  TropicalExt ℤ

/-- Scoped `IdemCommSemiring` structure on `MaxTropical (WithBot Γ)` for any linearly ordered
additive commutative monoid `Γ`. -/
scoped instance instIdemCommSemiringTropicalExt {Γ : Type*} [AddCommMonoid Γ]
    [LinearOrder Γ] [AddLeftMono Γ] [AddRightMono Γ] : IdemCommSemiring (TropicalExt Γ) where
  add_eq_sup _ _ := MaxTropical.untrop_injective rfl

/-- `TropicalInt` is additively idempotent. -/
theorem tropicalInt_isAddIdempotent : IsAddIdempotent TropicalInt :=
  MaxTropical.add_self

/-- Embed `MaxTropical (WithBot ℤ)` into `MaxTropical (WithBot R)` along `Int.cast` for any
strictly ordered ring `R`. -/
@[expose] def tropicalIntToRing {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    TropicalInt →+* TropicalExt R where
  toFun x := MaxTropical.trop (WithBot.map (Int.cast : ℤ → R) (MaxTropical.untrop x))
  map_one' := MaxTropical.untrop_injective (by simp)
  map_mul' x y := MaxTropical.untrop_injective <| by
    cases hx : MaxTropical.untrop x <;> cases hy : MaxTropical.untrop y <;>
      simp [hx, hy, ← WithBot.coe_add]
  map_zero' := MaxTropical.untrop_injective (by simp)
  map_add' x y := MaxTropical.untrop_injective <| by
    cases hx : MaxTropical.untrop x <;> cases hy : MaxTropical.untrop y
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · rename_i a b
      simp only [MaxTropical.untrop_add, hx, hy, MaxTropical.untrop_trop, ← WithBot.coe_max,
        WithBot.map_coe, Int.cast_max]

/-- Definitional unfolding of `tropicalIntToRing`. -/
theorem tropicalIntToRing_def {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : TropicalInt) :
    tropicalIntToRing (R := R) x =
      MaxTropical.trop (WithBot.map (Int.cast : ℤ → R) (MaxTropical.untrop x)) :=
  rfl

@[simp, grind =]
theorem tropicalIntToRing_apply_coe {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : ℤ) :
    tropicalIntToRing (R := R) (MaxTropical.trop (a : WithBot ℤ)) =
      MaxTropical.trop ((a : R) : WithBot R) :=
  rfl

/-- `tropicalIntToRing` is injective when `R` is a strictly ordered nontrivial ring (such as `ℚ`
or `ℝ`). -/
theorem tropicalIntToRing_injective {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    Function.Injective (tropicalIntToRing (R := R)) := by
  intro x y h
  apply MaxTropical.untrop_injective
  have h' := congrArg MaxTropical.untrop h
  cases hx : MaxTropical.untrop x with
  | bot =>
    cases hy : MaxTropical.untrop y with
    | bot => rfl
    | coe b =>
      simp only [tropicalIntToRing_def, hx, hy, MaxTropical.untrop_trop, WithBot.map_bot,
        WithBot.map_coe] at h'
      exact absurd h' WithBot.bot_ne_coe
  | coe a =>
    cases hy : MaxTropical.untrop y with
    | bot =>
      simp only [tropicalIntToRing_def, hx, hy, MaxTropical.untrop_trop, WithBot.map_coe,
        WithBot.map_bot] at h'
      exact absurd h' WithBot.coe_ne_bot
    | coe b =>
      simp only [tropicalIntToRing_def, hx, hy, MaxTropical.untrop_trop, WithBot.map_coe,
        WithBot.coe_inj, Int.cast_inj] at h'
      rw [h']

/-- `tropicalIntToRing` preserves and reflects `≤`. -/
@[simp]
theorem tropicalIntToRing_le_iff {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {x y : TropicalInt} :
    tropicalIntToRing (R := R) x ≤ tropicalIntToRing (R := R) y ↔ x ≤ y := by
  rw [← MaxTropical.untrop_le_iff, ← MaxTropical.untrop_le_iff]
  cases hx : MaxTropical.untrop x <;> cases hy : MaxTropical.untrop y <;>
    simp [tropicalIntToRing_def, hx, hy, Int.cast_le]

end TropicalNumbers

/-! ### 3. The Triad Semiring -/

/-- The triad carrier `S × S × S` over a coefficient type `S`, modeling triples `(a, b, c)`. -/
@[ext]
structure Triad (S : Type*) where
  /-- First coordinate of a triad triple `(a, b, c)`. -/
  fst : S
  /-- Second coordinate of a triad triple `(a, b, c)`. -/
  snd : S
  /-- Third coordinate of a triad triple `(a, b, c)`. -/
  trd : S
  deriving DecidableEq

namespace Triad

section Basic

variable {S : Type*}

/-- Construct a triad element from three entries `(a, b, c)`. -/
abbrev mkTriple (a b c : S) : Triad S :=
  ⟨a, b, c⟩

/-- Equivalence between `Triad S` and the raw product `S × S × S`. -/
@[expose] def equivProd : Triad S ≃ S × S × S where
  toFun x := (x.fst, x.snd, x.trd)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivProd_apply (x : Triad S) : equivProd x = (x.fst, x.snd, x.trd) :=
  rfl

@[simp]
theorem equivProd_symm_apply (p : S × S × S) : equivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ :=
  rfl

/-- Coordinatewise `Inhabited` instance on `Triad S`. -/
instance instInhabited [Inhabited S] : Inhabited (Triad S) :=
  ⟨⟨default, default, default⟩⟩

/-- Coordinatewise additive identity `(0, 0, 0)` on `Triad S`. -/
instance instZero [Zero S] : Zero (Triad S) :=
  ⟨⟨0, 0, 0⟩⟩

@[simp, grind =]
theorem zero_fst [Zero S] : (0 : Triad S).fst = 0 :=
  rfl

@[simp, grind =]
theorem zero_snd [Zero S] : (0 : Triad S).snd = 0 :=
  rfl

@[simp, grind =]
theorem zero_trd [Zero S] : (0 : Triad S).trd = 0 :=
  rfl

/-- Multiplicative identity `(1, 0, 0)` on `Triad S`. -/
instance instOne [Zero S] [One S] : One (Triad S) :=
  ⟨⟨1, 0, 0⟩⟩

@[simp, grind =]
theorem one_fst [Zero S] [One S] : (1 : Triad S).fst = 1 :=
  rfl

@[simp, grind =]
theorem one_snd [Zero S] [One S] : (1 : Triad S).snd = 0 :=
  rfl

@[simp, grind =]
theorem one_trd [Zero S] [One S] : (1 : Triad S).trd = 0 :=
  rfl

/-- `Triad S` is nontrivial whenever `S` is nontrivial. -/
instance instNontrivial [Nontrivial S] : Nontrivial (Triad S) :=
  let ⟨a, b, hab⟩ := exists_pair_ne S
  ⟨⟨⟨a, a, a⟩, ⟨b, a, a⟩, fun h ↦ hab (congrArg Triad.fst h)⟩⟩

/-- Coordinatewise addition `(a, b, c) + (d, e, f) = (a + d, b + e, c + f)` on `Triad S`. -/
instance instAdd [Add S] : Add (Triad S) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd, x.trd + y.trd⟩

@[simp, grind =]
theorem add_fst [Add S] (x y : Triad S) : (x + y).fst = x.fst + y.fst :=
  rfl

@[simp, grind =]
theorem add_snd [Add S] (x y : Triad S) : (x + y).snd = x.snd + y.snd :=
  rfl

@[simp, grind =]
theorem add_trd [Add S] (x y : Triad S) : (x + y).trd = x.trd + y.trd :=
  rfl

/-- Cyclic-convolution multiplication on `Triad S`:
`(a, b, c) * (d, e, f) = (a*d + b*f + c*e, a*e + b*d + c*f, a*f + b*e + c*d)`. -/
instance instMul [Add S] [Mul S] : Mul (Triad S) where
  mul x y :=
    ⟨x.fst * y.fst + x.snd * y.trd + x.trd * y.snd,
     x.fst * y.snd + x.snd * y.fst + x.trd * y.trd,
     x.fst * y.trd + x.snd * y.snd + x.trd * y.fst⟩

@[simp, grind =]
theorem mul_fst [Add S] [Mul S] (x y : Triad S) :
    (x * y).fst = x.fst * y.fst + x.snd * y.trd + x.trd * y.snd :=
  rfl

@[simp, grind =]
theorem mul_snd [Add S] [Mul S] (x y : Triad S) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst + x.trd * y.trd :=
  rfl

@[simp, grind =]
theorem mul_trd [Add S] [Mul S] (x y : Triad S) :
    (x * y).trd = x.fst * y.trd + x.snd * y.snd + x.trd * y.fst :=
  rfl

/-- Coordinatewise `ℕ`-action on `Triad S`. -/
instance instSMulNat [SMul ℕ S] : SMul ℕ (Triad S) where
  smul n x := ⟨n • x.fst, n • x.snd, n • x.trd⟩

@[simp, grind =]
theorem nsmul_fst [SMul ℕ S] (n : ℕ) (x : Triad S) : (n • x).fst = n • x.fst :=
  rfl

@[simp, grind =]
theorem nsmul_snd [SMul ℕ S] (n : ℕ) (x : Triad S) : (n • x).snd = n • x.snd :=
  rfl

@[simp, grind =]
theorem nsmul_trd [SMul ℕ S] (n : ℕ) (x : Triad S) : (n • x).trd = n • x.trd :=
  rfl

end Basic

section AlgebraicStructures

/-- Semiring structure on `Triad S` over any semiring `S`. -/
instance instSemiring {S : Type*} [Semiring S] : Semiring (Triad S) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by
    ext
    · exact succ_nsmul x.fst n
    · exact succ_nsmul x.snd n
    · exact succ_nsmul x.trd n
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by
    ext
    · simp only [mul_fst, add_fst, add_snd, add_trd, mul_add]
      abel
    · simp only [mul_snd, add_fst, add_snd, add_trd, mul_add]
      abel
    · simp only [mul_trd, add_fst, add_snd, add_trd, mul_add]
      abel
  right_distrib a b c := by
    ext
    · simp only [mul_fst, add_fst, add_snd, add_trd, add_mul]
      abel
    · simp only [mul_snd, add_fst, add_snd, add_trd, add_mul]
      abel
    · simp only [mul_trd, add_fst, add_snd, add_trd, add_mul]
      abel
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc x y z := by
    ext
    · simp only [mul_fst, mul_snd, mul_trd, add_mul, mul_add, mul_assoc]
      abel
    · simp only [mul_fst, mul_snd, mul_trd, add_mul, mul_add, mul_assoc]
      abel
    · simp only [mul_fst, mul_snd, mul_trd, add_mul, mul_add, mul_assoc]
      abel
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast n := ⟨(n : S), 0, 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp

@[simp, grind =]
theorem natCast_fst {S : Type*} [Semiring S] (n : ℕ) : (n : Triad S).fst = n :=
  rfl

@[simp, grind =]
theorem natCast_snd {S : Type*} [Semiring S] (n : ℕ) : (n : Triad S).snd = 0 :=
  rfl

@[simp, grind =]
theorem natCast_trd {S : Type*} [Semiring S] (n : ℕ) : (n : Triad S).trd = 0 :=
  rfl

/-- Commutative semiring structure on `Triad S` over any commutative semiring `S`. -/
instance instCommSemiring {S : Type*} [CommSemiring S] : CommSemiring (Triad S) where
  mul_comm x y := by
    ext
    · simp only [mul_fst, mul_comm]
      abel
    · simp only [mul_snd, mul_comm]
      abel
    · simp only [mul_trd, mul_comm]
      abel

section Order

variable {S : Type*}

/-- Coordinatewise relation `≤` on `Triad S`. -/
instance instLE [LE S] : LE (Triad S) where
  le x y := x.fst ≤ y.fst ∧ x.snd ≤ y.snd ∧ x.trd ≤ y.trd

@[simp, grind =]
theorem le_iff [LE S] {x y : Triad S} :
    x ≤ y ↔ x.fst ≤ y.fst ∧ x.snd ≤ y.snd ∧ x.trd ≤ y.trd :=
  Iff.rfl

/-- Coordinatewise `Preorder` on `Triad S`. -/
instance instPreorder [Preorder S] : Preorder (Triad S) where
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- Coordinatewise `PartialOrder` on `Triad S`. -/
instance instPartialOrder [PartialOrder S] : PartialOrder (Triad S) where
  le_antisymm _ _ h₁ h₂ := by
    ext
    · exact le_antisymm h₁.1 h₂.1
    · exact le_antisymm h₁.2.1 h₂.2.1
    · exact le_antisymm h₁.2.2 h₂.2.2

/-- Coordinatewise `SemilatticeSup` on `Triad S`. -/
instance instSemilatticeSup [SemilatticeSup S] : SemilatticeSup (Triad S) where
  sup x y := ⟨x.fst ⊔ y.fst, x.snd ⊔ y.snd, x.trd ⊔ y.trd⟩
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right, le_sup_right⟩
  sup_le _ _ _ h₁ h₂ :=
    ⟨sup_le h₁.1 h₂.1, sup_le h₁.2.1 h₂.2.1, sup_le h₁.2.2 h₂.2.2⟩

@[simp, grind =]
theorem sup_fst [SemilatticeSup S] (x y : Triad S) : (x ⊔ y).fst = x.fst ⊔ y.fst :=
  rfl

@[simp, grind =]
theorem sup_snd [SemilatticeSup S] (x y : Triad S) : (x ⊔ y).snd = x.snd ⊔ y.snd :=
  rfl

@[simp, grind =]
theorem sup_trd [SemilatticeSup S] (x y : Triad S) : (x ⊔ y).trd = x.trd ⊔ y.trd :=
  rfl

/-- Coordinatewise bottom element `(⊥, ⊥, ⊥)` on `Triad S`. -/
instance instOrderBot [LE S] [OrderBot S] : OrderBot (Triad S) where
  bot := ⟨⊥, ⊥, ⊥⟩
  bot_le _ := ⟨bot_le, bot_le, bot_le⟩

@[simp]
theorem bot_eq_zero [IdemSemiring S] : (⊥ : Triad S) = 0 := by
  ext
  · exact (bot_le : (⊥ : S) ≤ 0).antisymm zero_le
  · exact (bot_le : (⊥ : S) ≤ 0).antisymm zero_le
  · exact (bot_le : (⊥ : S) ≤ 0).antisymm zero_le

/-- Additively idempotent semiring structure on `Triad S` when `S` is an `IdemSemiring`. -/
instance instIdemSemiring [IdemSemiring S] : IdemSemiring (Triad S) where
  add_eq_sup a b := by
    ext <;> simp [IdemSemiring.add_eq_sup]

/-- Additively idempotent commutative semiring structure on `Triad S` when `S` is an
`IdemCommSemiring`. -/
instance instIdemCommSemiring [IdemCommSemiring S] : IdemCommSemiring (Triad S) where
  __ := instCommSemiring
  __ := instIdemSemiring

/-- Additive idempotence of `Triad S` whenever `S` is additively idempotent. -/
theorem isAddIdempotent [Add S] (h : IsAddIdempotent S) :
    IsAddIdempotent (Triad S) := fun a ↦ by
  ext <;> exact h _

end Order

end AlgebraicStructures

end Triad

/-! ### 4. The Tropical Triad Semiring `TriadTropicalInt` and Concrete Witnesses -/

/-- The tropical triad semiring `𝕋̄ = 𝕋 × 𝕋 × 𝕋` over `TropicalInt = MaxTropical (WithBot ℤ)`. -/
abbrev TriadTropicalInt :=
  Triad TropicalInt

/-- The tropical triad carrier `TriadTropicalInt` carries an additively idempotent commutative
semiring structure whose addition, multiplication, zero, and one coincide definitionally with
the triad operations `(⊕, ⊙, 0, 1)`. -/
theorem triadTropicalInt_exists_idemCommSemiring :
    ∃ inst : IdemCommSemiring TriadTropicalInt,
      inst.add = (· + ·) ∧
      inst.mul = (· * ·) ∧
      inst.zero = (0 : TriadTropicalInt) ∧
      inst.one = (1 : TriadTropicalInt) :=
  ⟨inferInstance, rfl, rfl, rfl, rfl⟩

/-- `TriadTropicalInt` is additively idempotent. -/
theorem triadTropicalInt_isAddIdempotent : IsAddIdempotent TriadTropicalInt :=
  Triad.isAddIdempotent tropicalInt_isAddIdempotent

/-- `TriadTropicalInt` is a right semimodule over itself. -/
theorem triadTropicalInt_isRightSemimodule :
    IsRightSemimodule TriadTropicalInt TriadTropicalInt (· * ·) :=
  isRightSemimodule_self TriadTropicalInt

/-- Entrywise right scalar multiplication makes `Matrix (Fin n) (Fin n) TriadTropicalInt` a right
semimodule over `TriadTropicalInt`. -/
theorem matrix_triadTropicalInt_isRightSemimodule (n : ℕ) :
    IsRightSemimodule TriadTropicalInt (Matrix (Fin n) (Fin n) TriadTropicalInt)
      (fun M a ↦ Matrix.of fun i j ↦ M i j * a) where
  smul_assoc M a b := by ext i j <;> simp [mul_assoc]
  smul_add_right M a b := by ext i j <;> simp [mul_add]
  add_smul_left M N a := by ext i j <;> simp [add_mul]
  zero_smul_right a := by ext i j <;> simp

/-- Non-vacuity and concrete arithmetic witness on `TriadTropicalInt`:
`(1, 2, -∞) ⊕ (3, 0, 4) = (3, 2, 4)` and
`(1, 2, 0) ⊙ (3, 4, 5) = (7, 5, 6)`. -/
theorem triadTropicalInt_arithmetic_witness :
    let t : ℤ → TropicalInt := fun k ↦ MaxTropical.trop (k : WithBot ℤ)
    let x : TriadTropicalInt := ⟨t 1, t 2, 0⟩
    let y : TriadTropicalInt := ⟨t 3, t 0, t 4⟩
    let u : TriadTropicalInt := ⟨t 1, t 2, t 0⟩
    let v : TriadTropicalInt := ⟨t 3, t 4, t 5⟩
    x ≠ y ∧ x + y = ⟨t 3, t 2, t 4⟩ ∧ u * v = ⟨t 7, t 5, t 6⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Triad.fst h
    simp only [MaxTropical.trop_inj_iff, WithBot.coe_inj] at h1
    omega
  · ext
    · apply MaxTropical.untrop_injective; decide
    · apply MaxTropical.untrop_injective; decide
    · apply MaxTropical.untrop_injective
      change max (⊥ : WithBot ℤ) (4 : ℤ) = (4 : ℤ)
      simp
  · ext
    · apply MaxTropical.untrop_injective; decide
    · apply MaxTropical.untrop_injective; decide
    · apply MaxTropical.untrop_injective; decide

end Papers.arxiv_2503_04555
