module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Forsman, "Semi-abelian by Design:
   Johnstone Algebras Unifying Implication and Division", arXiv:2504.19877 (v1),
   https://arxiv.org/abs/2504.19877v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Fin.Basic

/-!
# Algebraic Theories of Implication, Division, and Relative Closure Terms

Foundational algebraic structures and relative closure term identities over the signature
`(*, ⇨, 1)` formalizing the examples of algebraic theories, implicative algebras, hoops,
Heyting semilattices, left-loops, pointed semilattices, lattice closure benchmarks, and the
relative closure term theorem for commutative monotone-exchange algebras.

## Main declarations

- `impClosure`, `impV`, `impLe`: the implicative relative closure term `t(x, y) = (x ⇨ y) ⇨ y`,
  the iterated term `v(x, y) = t(t(x, y), x)`, and the implicative relation `x ⇨ y = 1`.
- `GroupAsImp`, `HeytingAsMul`, `LoopAsImp`: type wrappers equipping groups with left division
  `x⁻¹ * y` as `⇨`, generalized Heyting algebras with `(⊓, ⊤, ⇨)` as `(*, 1, ⇨)`, and loops with
  left division `Quasigroup.ldiv` as `⇨`.
- `PointedSemilattice`, `PointedSemilattice.toSemilatticeInf`, `PointedSemilattice.toOrderTop`:
  idempotent commutative monoids and their order-theoretic semilattice bridge.
- `LeftQuasigroup`, `LeftLoop`, `LeftLoop.groupOfMulAssoc`: left-quasigroups, left-loops, and the
  characterization of groups as associative left-loops.
- `Hoop`, `Hoop.toPartialOrder`, `Hoop.toSemilatticeInf`, `Hoop.idempotent_tfae`,
  `HeytingSemilattice`, `NegIntHoop`: hoops, derived identities, induced meet-semilattice order,
  elementwise equivalence of idempotency, fusion, and self-distributivity, Heyting semilattices,
  and the non-idempotent negative-integer hoop witness.
- `ImplicativeAlgebra`, `MCAlgebra`, `MBCAlgebra`, `HBCAlgebra`, `HBCKAlgebra`, `HCTAlgebra`,
  `MCAlgebra.toMBCAlgebra`, `HBCKAlgebra.toHCTAlgebra`, `HCTAlgebra.toHBCKAlgebra`: implicative
  algebras and their varieties and equivalences.
- `impClosure_eq_of_impLe`, `impLe_trans_of_monotone_exchange`, `preorderOfMonotoneExchange`,
  `impLe_iff_impClosure_eq`, `impLe_antitone_left_of_monotone_exchange`,
  `impClosure_flatten_of_monotone_exchange`, `impClosure_stability_of_monotone_exchange`,
  `Lattice.inf_closure_equations`, `Lattice.sup_closure_equations`: preorder and relative closure
  identities for `impClosure` under monotone exchange and for lattice meet and join.

## Source correspondence

`main.tex` (`arXiv:2504.19877v1`):
- `\label{Examples of theories}`:
  - (a) Pointed semilattices: `PointedSemilattice`, `PointedSemilattice.toSemilatticeInf`,
    `PointedSemilattice.toOrderTop`.
  - (b) Left-quasigroups, left-loops, and groups: `LeftQuasigroup`, `LeftLoop`,
    `LeftLoop.groupOfMulAssoc`, `GroupAsImp`, `LoopAsImp`.
  - (c) Hoops and Heyting semilattices: `Hoop`, `Hoop.toPartialOrder`, `Hoop.toSemilatticeInf`,
    `Hoop.idempotent_tfae`, `HeytingSemilattice`, `HeytingAsMul`, `NegIntHoop`.
  - (d) Implicative algebras: `ImplicativeAlgebra`, `MCAlgebra`, `MBCAlgebra`, `HBCAlgebra`,
    `HBCKAlgebra`, `HCTAlgebra`, `imp_mono_right_iff_impClosure`,
    `imp_mono_right_iff_compositionality`, `MCAlgebra.toMBCAlgebra`, `HBCKAlgebra.toHCTAlgebra`,
    `HCTAlgebra.toHBCKAlgebra`.
- `\label{def: closure term}` (remark on lattice meet and join): `Lattice.inf_closure_equations`,
  `Lattice.sup_closure_equations`.
- `\label{thm: MC-algebras have relative closure term}`: `impClosure_eq_of_impLe`,
  `impLe_trans_of_monotone_exchange`, `preorderOfMonotoneExchange`, `impLe_iff_impClosure_eq`,
  `impLe_antitone_left_of_monotone_exchange`, `impClosure_trans_of_monotone_exchange`,
  `impClosure_left_absorb_of_imp_comm`, `impClosure_right_absorb_of_monotone_exchange`,
  `impClosure_left_mono_eq_of_monotone_exchange`, `impClosure_flatten_of_monotone_exchange`,
  `impClosure_stability_of_monotone_exchange`, `impClosure_weak_stability_of_monotone_exchange`.

## Formalization Notes

None.
-/

@[expose] public section

/-! ### Implicative Closure Terms, Implicative Order, and Algebraic Wrappers -/

section ImplicativeTerms
variable {α β : Type*}

/-- The implicative relative closure term `t(x, y) = (x ⇨ y) ⇨ y`, generalizing double negation
relative to `y`. -/
def impClosure [HImp α] (x y : α) : α := (x ⇨ y) ⇨ y

/-- Unfolding identity for `impClosure` (intentionally not `@[simp]` so rewrite rules with
`impClosure` on the left-hand side remain in normal form). -/
theorem impClosure_def [HImp α] (x y : α) : impClosure x y = (x ⇨ y) ⇨ y := rfl

/-- The iterated closure term `v(x, y) = t(t(x, y), x)` used in equational characterizations of
implicative anti-symmetry and the Cornish condition. -/
def impV [HImp α] (x y : α) : α := impClosure (impClosure x y) x

/-- Unfolding identity for `impV` in terms of `impClosure`. -/
theorem impV_def [HImp α] (x y : α) : impV x y = impClosure (impClosure x y) x := rfl

/-- The equationally defined implicative relation `impLe x y` given by `x ⇨ y = 1`. -/
def impLe [HImp α] [One α] (x y : α) : Prop := x ⇨ y = 1

/-- Definitional equality for `impLe`. -/
theorem impLe_def [HImp α] [One α] (x y : α) : impLe x y = (x ⇨ y = 1) := rfl

@[simp, grind =]
theorem impLe_iff [HImp α] [One α] {x y : α} : impLe x y ↔ x ⇨ y = 1 := Iff.rfl

@[simp, grind =]
theorem Prod.impClosure_fst [HImp α] [HImp β] (p q : α × β) :
    (impClosure p q).1 = impClosure p.1 q.1 := rfl

@[simp, grind =]
theorem Prod.impClosure_snd [HImp α] [HImp β] (p q : α × β) :
    (impClosure p q).2 = impClosure p.2 q.2 := rfl

@[simp, grind =]
theorem Prod.impV_fst [HImp α] [HImp β] (p q : α × β) :
    (impV p q).1 = impV p.1 q.1 := rfl

@[simp, grind =]
theorem Prod.impV_snd [HImp α] [HImp β] (p q : α × β) :
    (impV p q).2 = impV p.2 q.2 := rfl

/-- Coordinatewise characterization of `impLe` on a binary product. -/
@[grind =]
theorem Prod.impLe_iff [HImp α] [One α] [HImp β] [One β] {p q : α × β} :
    impLe p q ↔ impLe p.1 q.1 ∧ impLe p.2 q.2 := by
  simp only [impLe, Prod.ext_iff, fst_himp, snd_himp, Prod.fst_one, Prod.snd_one]

end ImplicativeTerms

/-- Wrapper equipping a group `G` with left division `x⁻¹ * y` as the implication operation `⇨`,
avoiding typeclass diamonds with any pre-existing `HImp` structure on `G`. -/
@[ext]
structure GroupAsImp (G : Type*) where
  /-- The underlying element of `G`. -/
  val : G
  deriving DecidableEq

namespace GroupAsImp

/-- Canonical bijection between `GroupAsImp G` and `G`. -/
def equiv (G : Type*) : GroupAsImp G ≃ G where
  toFun := GroupAsImp.val
  invFun := GroupAsImp.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equiv_apply {G : Type*} (x : GroupAsImp G) : equiv G x = x.val := rfl
@[simp, grind =] theorem equiv_symm_apply {G : Type*} (x : G) : (equiv G).symm x = ⟨x⟩ := rfl

/-- Multiplicative structure on `GroupAsImp G` inherited from `G`. -/
instance instMul {G : Type*} [Mul G] : Mul (GroupAsImp G) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- Multiplicative identity on `GroupAsImp G` inherited from `G`. -/
instance instOne {G : Type*} [One G] : One (GroupAsImp G) := ⟨⟨1⟩⟩

/-- Multiplicative inverse on `GroupAsImp G` inherited from `G`. -/
instance instInv {G : Type*} [Inv G] : Inv (GroupAsImp G) := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩

/-- Multiplicative division on `GroupAsImp G` inherited from `G`. -/
instance instDiv {G : Type*} [Div G] : Div (GroupAsImp G) := ⟨fun x y ↦ ⟨x.val / y.val⟩⟩

@[simp, grind =] theorem val_mul {G : Type*} [Mul G] (x y : GroupAsImp G) :
    (x * y).val = x.val * y.val := rfl
@[simp, grind =] theorem val_one {G : Type*} [One G] : (1 : GroupAsImp G).val = 1 := rfl
@[simp, grind =] theorem val_inv {G : Type*} [Inv G] (x : GroupAsImp G) : x⁻¹.val = x.val⁻¹ := rfl
@[simp, grind =] theorem val_div {G : Type*} [Div G] (x y : GroupAsImp G) :
    (x / y).val = x.val / y.val := rfl

/-- Group structure on `GroupAsImp G` induced from `[Group G]`. -/
instance instGroup {G : Type*} [Group G] : Group (GroupAsImp G) where
  mul_assoc x y z := GroupAsImp.ext (mul_assoc x.val y.val z.val)
  one_mul x := GroupAsImp.ext (one_mul x.val)
  mul_one x := GroupAsImp.ext (mul_one x.val)
  div_eq_mul_inv x y := GroupAsImp.ext (div_eq_mul_inv x.val y.val)
  inv_mul_cancel x := GroupAsImp.ext (inv_mul_cancel x.val)

/-- Commutative group structure on `GroupAsImp G` induced from `[CommGroup G]`. -/
instance instCommGroup {G : Type*} [CommGroup G] : CommGroup (GroupAsImp G) :=
  { instGroup with mul_comm := fun x y ↦ GroupAsImp.ext (mul_comm x.val y.val) }

/-- Implication on `GroupAsImp G` defined as left division `x ⇨ y = ⟨x.val⁻¹ * y.val⟩`. -/
instance instHImp {G : Type*} [Group G] : HImp (GroupAsImp G) :=
  ⟨fun x y ↦ ⟨x.val⁻¹ * y.val⟩⟩

@[simp, grind =] theorem val_himp {G : Type*} [Group G] (x y : GroupAsImp G) :
    (x ⇨ y).val = x.val⁻¹ * y.val := rfl

/-- Nontriviality of `GroupAsImp G` inherited from `G`. -/
instance instNontrivial {G : Type*} [Nontrivial G] : Nontrivial (GroupAsImp G) :=
  (equiv G).symm.injective.nontrivial

end GroupAsImp

/-- Wrapper equipping an order with meet `⊓` as multiplication `*`, top `⊤` as unit `1`, and
Heyting implication `⇨` as `⇨`, avoiding diamonds with any pre-existing multiplication. -/
@[ext]
structure HeytingAsMul (H : Type*) where
  /-- The underlying element of `H`. -/
  val : H
  deriving DecidableEq

namespace HeytingAsMul

/-- Canonical bijection between `HeytingAsMul H` and `H`. -/
def equiv (H : Type*) : HeytingAsMul H ≃ H where
  toFun := HeytingAsMul.val
  invFun := HeytingAsMul.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equiv_apply {H : Type*} (x : HeytingAsMul H) : equiv H x = x.val := rfl
@[simp, grind =] theorem equiv_symm_apply {H : Type*} (x : H) : (equiv H).symm x = ⟨x⟩ := rfl

/-- Multiplication on `HeytingAsMul H` given by binary meet `⊓`. -/
instance instMul {H : Type*} [Min H] : Mul (HeytingAsMul H) := ⟨fun x y ↦ ⟨x.val ⊓ y.val⟩⟩

/-- Multiplicative unit on `HeytingAsMul H` given by `⊤`. -/
instance instOne {H : Type*} [Top H] : One (HeytingAsMul H) := ⟨⟨⊤⟩⟩

/-- Implication on `HeytingAsMul H` inherited from `HImp H`. -/
instance instHImp {H : Type*} [HImp H] : HImp (HeytingAsMul H) := ⟨fun x y ↦ ⟨x.val ⇨ y.val⟩⟩

/-- Nontriviality of `HeytingAsMul H` inherited from `H`. -/
instance instNontrivial {H : Type*} [Nontrivial H] : Nontrivial (HeytingAsMul H) :=
  (equiv H).symm.injective.nontrivial

@[simp, grind =] theorem val_mul {H : Type*} [Min H] (x y : HeytingAsMul H) :
    (x * y).val = x.val ⊓ y.val := rfl
@[simp, grind =] theorem val_one {H : Type*} [Top H] : (1 : HeytingAsMul H).val = ⊤ := rfl
@[simp, grind =] theorem val_himp {H : Type*} [HImp H] (x y : HeytingAsMul H) :
    (x ⇨ y).val = x.val ⇨ y.val := rfl

@[simp, grind =]
theorem himp_eq_one_iff {H : Type*} [GeneralizedHeytingAlgebra H] {x y : HeytingAsMul H} :
    x ⇨ y = 1 ↔ x.val ≤ y.val := by
  rw [HeytingAsMul.ext_iff, val_himp, val_one, himp_eq_top_iff]

/-- In `HeytingAsMul H`, the implicative relation `impLe x y` coincides with `x.val ≤ y.val`. -/
theorem impLe_iff_le {H : Type*} [GeneralizedHeytingAlgebra H] {x y : HeytingAsMul H} :
    impLe x y ↔ x.val ≤ y.val := by
  rw [impLe_iff, himp_eq_one_iff]

end HeytingAsMul

/-- Wrapper equipping a loop or quasigroup `L` with left division `Quasigroup.ldiv` as `⇨`,
avoiding diamonds with any pre-existing `HImp` structure on `L`. -/
@[ext]
structure LoopAsImp (L : Type*) where
  /-- The underlying element of `L`. -/
  val : L
  deriving DecidableEq

namespace LoopAsImp

/-- Canonical bijection between `LoopAsImp L` and `L`. -/
def equiv (L : Type*) : LoopAsImp L ≃ L where
  toFun := LoopAsImp.val
  invFun := LoopAsImp.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equiv_apply {L : Type*} (x : LoopAsImp L) : equiv L x = x.val := rfl
@[simp, grind =] theorem equiv_symm_apply {L : Type*} (x : L) : (equiv L).symm x = ⟨x⟩ := rfl

/-- Multiplication on `LoopAsImp L` inherited from `L`. -/
instance instMul {L : Type*} [Mul L] : Mul (LoopAsImp L) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- Multiplicative identity on `LoopAsImp L` inherited from `L`. -/
instance instOne {L : Type*} [One L] : One (LoopAsImp L) := ⟨⟨1⟩⟩

/-- Implication on `LoopAsImp L` given by left division `Quasigroup.ldiv`. -/
instance instHImp {L : Type*} [Quasigroup L] : HImp (LoopAsImp L) :=
  ⟨fun x y ↦ ⟨Quasigroup.ldiv x.val y.val⟩⟩

/-- Nontriviality of `LoopAsImp L` inherited from `L`. -/
instance instNontrivial {L : Type*} [Nontrivial L] : Nontrivial (LoopAsImp L) :=
  (equiv L).symm.injective.nontrivial

@[simp, grind =] theorem val_mul {L : Type*} [Mul L] (x y : LoopAsImp L) :
    (x * y).val = x.val * y.val := rfl
@[simp, grind =] theorem val_one {L : Type*} [One L] : (1 : LoopAsImp L).val = 1 := rfl
@[simp, grind =] theorem val_himp {L : Type*} [Quasigroup L] (x y : LoopAsImp L) :
    (x ⇨ y).val = Quasigroup.ldiv x.val y.val := rfl

end LoopAsImp

/-! ### Pointed Semilattices -/

/-- A pointed semilattice is an idempotent commutative monoid `(S, *, 1)`. -/
class PointedSemilattice (S : Type*) extends CommMonoid S where
  /-- Multiplicative idempotency `x * x = x`. -/
  mul_idem : ∀ x : S, x * x = x

attribute [simp, grind =] PointedSemilattice.mul_idem

/-- Direct product of two pointed semilattices. -/
instance Prod.instPointedSemilattice {S₁ S₂ : Type*}
    [PointedSemilattice S₁] [PointedSemilattice S₂] : PointedSemilattice (S₁ × S₂) where
  mul_idem p := Prod.ext (PointedSemilattice.mul_idem p.1) (PointedSemilattice.mul_idem p.2)

/-- Every meet-semilattice with top element forms a pointed semilattice under `(⊓, ⊤)` via
`HeytingAsMul`. -/
instance HeytingAsMul.instPointedSemilattice {H : Type*} [SemilatticeInf H] [OrderTop H] :
    PointedSemilattice (HeytingAsMul H) where
  mul_assoc x y z := HeytingAsMul.ext (inf_assoc x.val y.val z.val)
  one_mul x := HeytingAsMul.ext (top_inf_eq x.val)
  mul_one x := HeytingAsMul.ext (inf_top_eq x.val)
  mul_comm x y := HeytingAsMul.ext (inf_comm x.val y.val)
  mul_idem x := HeytingAsMul.ext (inf_idem x.val)

namespace PointedSemilattice

/-- Meet-semilattice structure induced by a pointed semilattice, with `a ≤ b ↔ a * b = a` and
meet `a ⊓ b = a * b`. -/
@[instance_reducible]
def toSemilatticeInf (S : Type*) [PointedSemilattice S] : SemilatticeInf S where
  le a b := a * b = a
  inf a b := a * b
  le_refl a := mul_idem a
  le_trans a b c hab hbc := by rw [← hab, mul_assoc, hbc, hab]
  le_antisymm a b hab hba := by rw [← hab, mul_comm, hba]
  inf_le_left a b := by rw [mul_right_comm, mul_idem]
  inf_le_right a b := by rw [mul_assoc, mul_idem]
  le_inf a b c hab hac := by rw [← mul_assoc, hab, hac]

theorem toSemilatticeInf_le_iff {S : Type*} [PointedSemilattice S] {a b : S} :
    @LE.le S (toSemilatticeInf S).toLE a b ↔ a * b = a := Iff.rfl

@[simp]
theorem toSemilatticeInf_inf {S : Type*} [PointedSemilattice S] (a b : S) :
    @Min.min S (toSemilatticeInf S).toMin a b = a * b := rfl

/-- Top-element structure on a pointed semilattice for `toSemilatticeInf`, with `⊤ = 1`. -/
@[instance_reducible]
def toOrderTop (S : Type*) [PointedSemilattice S] :
    @OrderTop S (toSemilatticeInf S).toLE :=
  @OrderTop.mk S (toSemilatticeInf S).toLE { top := 1 } mul_one

/-- The top element of `toOrderTop S` is `1 : S`. -/
theorem toOrderTop_top (S : Type*) [PointedSemilattice S] :
    @Top.top S (@OrderTop.toTop S (toSemilatticeInf S).toLE (toOrderTop S)) = (1 : S) := rfl

end PointedSemilattice

/-! ### Left-Quasigroups, Left-Loops, and Groups -/

/-- A left-quasigroup is an algebra `(Q, *, ⇨)` satisfying the lower and upper left-division
cancellation identities `x * (x ⇨ y) = y` and `x ⇨ (x * y) = y`. -/
class LeftQuasigroup (Q : Type*) extends Mul Q, HImp Q where
  /-- Lower division cancellation: `x * (x ⇨ y) = y`. -/
  mul_himp_cancel : ∀ x y : Q, x * (x ⇨ y) = y
  /-- Upper division cancellation: `x ⇨ (x * y) = y`. -/
  himp_mul_cancel : ∀ x y : Q, x ⇨ (x * y) = y

attribute [simp, grind =] LeftQuasigroup.mul_himp_cancel LeftQuasigroup.himp_mul_cancel

namespace LeftQuasigroup
variable {Q : Type*} [LeftQuasigroup Q]

/-- Left multiplication is cancellative in every left-quasigroup. -/
theorem mul_left_cancel {x y z : Q} (h : x * y = x * z) : y = z := by
  have h' := congrArg (x ⇨ ·) h
  simpa only [himp_mul_cancel] using h'

/-- Characterization of `x ⇨ y = z` via `x * z = y` in a left-quasigroup. -/
theorem himp_eq_iff {x y z : Q} : x ⇨ y = z ↔ x * z = y :=
  ⟨fun h ↦ by rw [← h, mul_himp_cancel], fun h ↦ by rw [← h, himp_mul_cancel]⟩

end LeftQuasigroup

/-- Direct product of two left-quasigroups. -/
instance Prod.instLeftQuasigroup {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] :
    LeftQuasigroup (Q₁ × Q₂) where
  mul_himp_cancel p q :=
    Prod.ext (LeftQuasigroup.mul_himp_cancel p.1 q.1) (LeftQuasigroup.mul_himp_cancel p.2 q.2)
  himp_mul_cancel p q :=
    Prod.ext (LeftQuasigroup.himp_mul_cancel p.1 q.1) (LeftQuasigroup.himp_mul_cancel p.2 q.2)

/-- Every group equipped with `x ⇨ y = x⁻¹ * y` via `GroupAsImp` is a left-quasigroup. -/
instance GroupAsImp.instLeftQuasigroup {G : Type*} [Group G] :
    LeftQuasigroup (GroupAsImp G) where
  mul_himp_cancel x y := GroupAsImp.ext (mul_inv_cancel_left x.val y.val)
  himp_mul_cancel x y := GroupAsImp.ext (inv_mul_cancel_left x.val y.val)

/-- Every quasigroup equipped with `Quasigroup.ldiv` via `LoopAsImp` is a left-quasigroup. -/
instance LoopAsImp.instLeftQuasigroup {L : Type*} [Quasigroup L] :
    LeftQuasigroup (LoopAsImp L) where
  mul_himp_cancel x y := LoopAsImp.ext (Quasigroup.mul_ldiv_cancel x.val y.val)
  himp_mul_cancel x y := LoopAsImp.ext (Quasigroup.ldiv_mul_cancel x.val y.val)

/-- A left-loop is a left-quasigroup equipped with a two-sided multiplicative identity `1`. -/
class LeftLoop (Q : Type*) extends LeftQuasigroup Q, MulOneClass Q

namespace LeftLoop
variable {Q : Type*} [LeftLoop Q]

/-- Reflexivity `x ⇨ x = 1` in any left-loop. -/
@[simp, grind =]
theorem himp_self (x : Q) : x ⇨ x = 1 :=
  LeftQuasigroup.himp_eq_iff.mpr (mul_one x)

/-- Unit-reduction `1 ⇨ x = x` in any left-loop. -/
@[simp, grind =]
theorem one_himp (x : Q) : 1 ⇨ x = x :=
  LeftQuasigroup.himp_eq_iff.mpr (one_mul x)

/-- Left cancellation of multiplication in a left-loop. -/
theorem mul_left_cancel {x y z : Q} (h : x * y = x * z) : y = z :=
  LeftQuasigroup.mul_left_cancel h

@[simp, grind =]
theorem himp_eq_one_iff {x y : Q} : x ⇨ y = 1 ↔ x = y := by
  rw [LeftQuasigroup.himp_eq_iff, mul_one]

/-- The implicative relation `impLe` on a left-loop is the discrete equality relation. -/
theorem impLe_iff_eq {x y : Q} : impLe x y ↔ x = y := by
  rw [impLe_iff, himp_eq_one_iff]

/-- Every associative left-loop forms a `Group` with inverse `x⁻¹ = x ⇨ 1` sharing the underlying
`MulOneClass` structure. -/
@[instance_reducible]
def groupOfMulAssoc (hAssoc : ∀ x y z : Q, (x * y) * z = x * (y * z)) : Group Q where
  toMulOneClass := LeftLoop.toMulOneClass
  mul_assoc := hAssoc
  inv x := x ⇨ 1
  inv_mul_cancel x := mul_left_cancel (x := x) <| by
    rw [← hAssoc, LeftQuasigroup.mul_himp_cancel, one_mul, mul_one]

@[simp]
theorem groupOfMulAssoc_inv (hAssoc : ∀ x y z : Q, (x * y) * z = x * (y * z)) (x : Q) :
    @Inv.inv Q (groupOfMulAssoc hAssoc).toInv x = x ⇨ 1 := rfl

/-- In an associative left-loop, left division `x ⇨ y` equals `(x ⇨ 1) * y` (that is, `x⁻¹ * y`
for `groupOfMulAssoc`). -/
theorem himp_eq_inv_mul_of_mul_assoc (hAssoc : ∀ x y z : Q, (x * y) * z = x * (y * z))
    (x y : Q) : x ⇨ y = (x ⇨ 1) * y := by
  apply mul_left_cancel (x := x)
  rw [LeftQuasigroup.mul_himp_cancel, ← hAssoc, LeftQuasigroup.mul_himp_cancel, one_mul]

end LeftLoop

/-- Every group equipped with `x ⇨ y = x⁻¹ * y` via `GroupAsImp` is a left-loop. -/
instance GroupAsImp.instLeftLoop {G : Type*} [Group G] : LeftLoop (GroupAsImp G) where
  toLeftQuasigroup := GroupAsImp.instLeftQuasigroup
  one_mul := one_mul
  mul_one := mul_one

/-- Every loop equipped with `Quasigroup.ldiv` via `LoopAsImp` is a left-loop. -/
instance LoopAsImp.instLeftLoop {L : Type*} [Loop L] : LeftLoop (LoopAsImp L) where
  toLeftQuasigroup := LoopAsImp.instLeftQuasigroup
  one_mul x := LoopAsImp.ext (one_mul x.val)
  mul_one x := LoopAsImp.ext (mul_one x.val)

/-- Direct product of two left-loops. -/
instance Prod.instLeftLoop {Q₁ Q₂ : Type*} [LeftLoop Q₁] [LeftLoop Q₂] :
    LeftLoop (Q₁ × Q₂) where
  toLeftQuasigroup := Prod.instLeftQuasigroup
  one_mul := one_mul
  mul_one := mul_one

/-- `LoopAsImp Loop.CommLoop6` is a nontrivial non-associative left-loop. -/
theorem LoopAsImp.not_mul_assoc_commLoop6 :
    ¬ ∀ a b c : LoopAsImp Loop.CommLoop6, (a * b) * c = a * (b * c) := by
  intro h
  exact Loop.CommLoop6.not_mul_assoc fun a b c ↦
    congrArg LoopAsImp.val (h ⟨a⟩ ⟨b⟩ ⟨c⟩)

/-! ### Hoops and Heyting Semilattices -/

/-- A hoop is a commutative monoid `(H, *, 1)` equipped with an implication `⇨` satisfying
reflexivity, unit-reduction, hoop-symmetry, and residuation. -/
class Hoop (H : Type*) extends CommMonoid H, HImp H where
  /-- Reflexivity: `x ⇨ x = 1`. -/
  himp_self : ∀ x : H, x ⇨ x = 1
  /-- Unit-reduction: `1 ⇨ x = x`. -/
  one_himp : ∀ x : H, 1 ⇨ x = x
  /-- Hoop-symmetry: `x * (x ⇨ y) = y * (y ⇨ x)`. -/
  hoop_symm : ∀ x y : H, x * (x ⇨ y) = y * (y ⇨ x)
  /-- Residuation: `x ⇨ (y ⇨ z) = (y * x) ⇨ z`. -/
  mul_resid : ∀ x y z : H, x ⇨ (y ⇨ z) = (y * x) ⇨ z

attribute [simp, grind =] Hoop.himp_self Hoop.one_himp

namespace Hoop
variable {H : Type*} [Hoop H]

/-- Unit-absorption (T-axiom): `x ⇨ 1 = 1` in any hoop. -/
@[simp, grind =]
theorem himp_one (x : H) : x ⇨ 1 = 1 := by
  have hx1 : x * (x ⇨ 1) = x := by rw [hoop_symm, one_himp, one_mul]
  calc x ⇨ 1 = (x * (x ⇨ 1)) ⇨ 1 := by rw [hx1]
    _ = (x ⇨ 1) ⇨ (x ⇨ 1) := (mul_resid (x ⇨ 1) x 1).symm
    _ = 1 := himp_self (x ⇨ 1)

/-- Implicative commutativity (C-axiom): `x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)` in any hoop. -/
theorem imp_comm (x y z : H) : x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) := by
  rw [mul_resid, mul_comm, ← mul_resid]

/-- Projection (K-axiom): `x ⇨ (y ⇨ x) = 1` in any hoop. -/
@[simp, grind =]
theorem proj_axiom (x y : H) : x ⇨ (y ⇨ x) = 1 := by
  rw [imp_comm, himp_self, himp_one]

/-- Modus ponens: `x ⇨ impClosure x y = 1` in any hoop. -/
@[simp, grind =]
theorem modus_ponens (x y : H) : x ⇨ impClosure x y = 1 := by
  rw [impClosure_def, imp_comm, himp_self]

/-- Compositionality (B-axiom): `(x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1` in any hoop. -/
theorem compositionality (x y z : H) : (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1 := by
  calc (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y))
      = ((z ⇨ x) * (x ⇨ y)) ⇨ (z ⇨ y) := mul_resid _ _ _
    _ = (z * ((z ⇨ x) * (x ⇨ y))) ⇨ y := mul_resid _ _ _
    _ = ((z * (z ⇨ x)) * (x ⇨ y)) ⇨ y := by rw [← mul_assoc]
    _ = ((x * (x ⇨ z)) * (x ⇨ y)) ⇨ y := by rw [hoop_symm z x]
    _ = ((x ⇨ z) * (x * (x ⇨ y))) ⇨ y := by rw [mul_comm x (x ⇨ z), mul_assoc]
    _ = ((x ⇨ z) * (y * (y ⇨ x))) ⇨ y := by rw [hoop_symm x y]
    _ = (y * ((x ⇨ z) * (y ⇨ x))) ⇨ y := by rw [← mul_assoc, mul_comm (x ⇨ z) y, mul_assoc]
    _ = ((x ⇨ z) * (y ⇨ x)) ⇨ (y ⇨ y) := (mul_resid _ y y).symm
    _ = 1 := by rw [himp_self, himp_one]

/-- Conditional exchange (H-axiom): `(x ⇨ y) ⇨ (x ⇨ z) = (y ⇨ x) ⇨ (y ⇨ z)` in any hoop. -/
theorem cond_exchange (x y z : H) : (x ⇨ y) ⇨ (x ⇨ z) = (y ⇨ x) ⇨ (y ⇨ z) := by
  rw [mul_resid, hoop_symm, ← mul_resid]

/-- Monotone division: `impClosure x y * (impClosure x y ⇨ x) = x` in any hoop. -/
theorem monotone_div (x y : H) : impClosure x y * (impClosure x y ⇨ x) = x := by
  rw [hoop_symm, modus_ponens, mul_one]

/-- Monotone exchange (M-axiom): `(impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z` in any
hoop. -/
theorem monotone_exchange (x y z : H) :
    (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z := by
  rw [mul_resid, monotone_div]

/-- Reflexivity of `impLe` in a hoop. -/
theorem impLe_refl (a : H) : impLe a a := himp_self a

/-- Anti-symmetry of `impLe` in a hoop. -/
theorem impLe_antisymm {a b : H} (hab : impLe a b) (hba : impLe b a) : a = b := by
  rw [impLe_iff] at hab hba
  calc a = a * 1 := (mul_one a).symm
    _ = a * (a ⇨ b) := by rw [hab]
    _ = b * (b ⇨ a) := hoop_symm a b
    _ = b * 1 := by rw [hba]
    _ = b := mul_one b

/-- Transitivity of `impLe` in a hoop. -/
theorem impLe_trans {a b c : H} (hab : impLe a b) (hbc : impLe b c) : impLe a c := by
  rw [impLe_iff] at hab hbc ⊢
  have h := compositionality b c a
  rwa [hbc, one_himp, hab, one_himp] at h

variable (H) in
/-- Canonical partial order on a hoop given by `a ≤ b ↔ impLe a b` (defined as a `def` rather
than a global instance to avoid diamonds with pre-existing orders). -/
@[instance_reducible]
def toPartialOrder : PartialOrder H where
  le := impLe
  le_refl := impLe_refl
  le_trans _ _ _ := impLe_trans
  le_antisymm _ _ := impLe_antisymm

theorem toPartialOrder_le_iff {a b : H} :
    @LE.le H (toPartialOrder H).toLE a b ↔ impLe a b := Iff.rfl

/-- Residuation Galois connection for `impLe` in a hoop: `impLe (x * y) z ↔ impLe y (x ⇨ z)`. -/
theorem mul_le_iff {x y z : H} : impLe (x * y) z ↔ impLe y (x ⇨ z) := by
  rw [impLe_iff, impLe_iff, mul_resid]

/-- Right monotonicity of multiplication with respect to `impLe` in a hoop. -/
theorem mul_mono_right (x : H) {y z : H} (hyz : impLe y z) : impLe (x * y) (x * z) := by
  rw [mul_le_iff]
  have hzz : impLe z (x ⇨ (x * z)) := mul_le_iff.mp (impLe_refl (x * z))
  exact impLe_trans hyz hzz

/-- Left monotonicity of multiplication with respect to `impLe` in a hoop. -/
theorem mul_mono_left {x y : H} (z : H) (hxy : impLe x y) : impLe (x * z) (y * z) := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_mono_right z hxy

/-- Right monotonicity of implication with respect to `impLe` in a hoop. -/
theorem himp_mono_right (x : H) {y z : H} (hyz : impLe y z) : impLe (x ⇨ y) (x ⇨ z) := by
  rw [impLe_iff] at hyz ⊢
  have h := compositionality y z x
  rwa [hyz, one_himp] at h

variable (H) in
/-- Meet-semilattice structure on a hoop extending `toPartialOrder`, with binary meet
`a ⊓ b = a * (a ⇨ b)`. -/
@[instance_reducible]
def toSemilatticeInf : SemilatticeInf H :=
  { toPartialOrder H with
    inf a b := a * (a ⇨ b)
    inf_le_left a b := by
      rw [toPartialOrder_le_iff, impLe_iff, ← mul_resid, himp_self, himp_one]
    inf_le_right a b := by
      rw [toPartialOrder_le_iff, hoop_symm, impLe_iff, ← mul_resid, himp_self, himp_one]
    le_inf c a b hca hcb := by
      rw [toPartialOrder_le_iff] at hca hcb ⊢
      have hc : a * (a ⇨ c) = c := by
        rw [hoop_symm, impLe_iff.mp hca, mul_one]
      have hacb : impLe (a ⇨ c) (a ⇨ b) := by
        rw [impLe_iff, cond_exchange, impLe_iff.mp hca, impLe_iff.mp hcb, himp_self]
      simpa only [hc] using mul_mono_right a hacb }

@[simp]
theorem toSemilatticeInf_inf (a b : H) :
    @Min.min H (toSemilatticeInf H).toMin a b = a * (a ⇨ b) := rfl

/-- In any hoop, multiplication lies below the meet `a * (a ⇨ b)`. -/
theorem impLe_mul_inf (a b : H) : impLe (a * b) (a * (a ⇨ b)) := by
  have ha : impLe (a * b) a := by rw [impLe_iff, ← mul_resid, himp_self, himp_one]
  have hb : impLe (a * b) b := by rw [mul_comm, impLe_iff, ← mul_resid, himp_self, himp_one]
  exact @le_inf H (toSemilatticeInf H) (a * b) a b ha hb

/-- Elementwise equivalence between idempotency `a * a = a` and fusion
`∀ b, a * b = b * (b ⇨ a)` in a hoop. -/
theorem mul_idem_iff_fusion (a : H) :
    a * a = a ↔ ∀ b : H, a * b = b * (b ⇨ a) := by
  constructor
  · intro ha b
    rw [← hoop_symm a b]
    apply impLe_antisymm (impLe_mul_inf a b)
    have hb : impLe (b * (b ⇨ a)) b := by rw [impLe_iff, ← mul_resid, himp_self, himp_one]
    have hab := mul_mono_right a hb
    rwa [← hoop_symm a b, ← mul_assoc, ha] at hab
  · intro hf
    simpa only [himp_self, mul_one] using hf a

/-- Elementwise equivalence between idempotency `a * a = a` and self-distributivity
`∀ b c, (a ⇨ (b ⇨ c)) ⇨ ((a ⇨ b) ⇨ (a ⇨ c)) = 1` in a hoop. -/
theorem mul_idem_iff_self_distrib (a : H) :
    a * a = a ↔ ∀ b c : H, (a ⇨ (b ⇨ c)) ⇨ ((a ⇨ b) ⇨ (a ⇨ c)) = 1 := by
  constructor
  · intro ha b c
    have hcomp : impLe (b ⇨ c) ((a ⇨ b) ⇨ (a ⇨ c)) := impLe_iff.mpr (compositionality b c a)
    have hmono : impLe (a ⇨ (b ⇨ c)) (a ⇨ ((a ⇨ b) ⇨ (a ⇨ c))) := himp_mono_right a hcomp
    have hsimp : a ⇨ ((a ⇨ b) ⇨ (a ⇨ c)) = (a ⇨ b) ⇨ (a ⇨ c) := by
      rw [imp_comm a (a ⇨ b) (a ⇨ c), mul_resid a a c, ha]
    rwa [hsimp, impLe_iff] at hmono
  · intro hsd
    have h1 := hsd a (a * a)
    rw [mul_resid a a (a * a), himp_self (a * a), himp_self a, one_himp, one_himp] at h1
    have h2 : impLe (a * a) a := by rw [impLe_iff, ← mul_resid, himp_self, himp_one]
    exact impLe_antisymm h2 (impLe_iff.mpr h1)

/-- Elementwise equivalence between fusion `∀ b, a * b = b * (b ⇨ a)` and self-distributivity
`∀ b c, (a ⇨ (b ⇨ c)) ⇨ ((a ⇨ b) ⇨ (a ⇨ c)) = 1` in a hoop. -/
theorem fusion_iff_self_distrib (a : H) :
    (∀ b : H, a * b = b * (b ⇨ a)) ↔
      ∀ b c : H, (a ⇨ (b ⇨ c)) ⇨ ((a ⇨ b) ⇨ (a ⇨ c)) = 1 :=
  (mul_idem_iff_fusion a).symm.trans (mul_idem_iff_self_distrib a)

/-- Three-way elementwise equivalence in any hoop between idempotency, fusion, and
self-distributivity. -/
theorem idempotent_tfae (a : H) :
    List.TFAE
      [a * a = a,
       ∀ b : H, a * b = b * (b ⇨ a),
       ∀ b c : H, (a ⇨ (b ⇨ c)) ⇨ ((a ⇨ b) ⇨ (a ⇨ c)) = 1] := by
  have h12 := mul_idem_iff_fusion a
  have h13 := mul_idem_iff_self_distrib a
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨trivial, h12, h13⟩, ⟨h12.symm, trivial, h12.symm.trans h13⟩,
    ⟨h13.symm, h13.symm.trans h12, trivial⟩⟩

end Hoop

/-- Direct product of two hoops. -/
instance Prod.instHoop {H₁ H₂ : Type*} [Hoop H₁] [Hoop H₂] : Hoop (H₁ × H₂) where
  himp_self p := Prod.ext (Hoop.himp_self p.1) (Hoop.himp_self p.2)
  one_himp p := Prod.ext (Hoop.one_himp p.1) (Hoop.one_himp p.2)
  hoop_symm p q := Prod.ext (Hoop.hoop_symm p.1 q.1) (Hoop.hoop_symm p.2 q.2)
  mul_resid p q r := Prod.ext (Hoop.mul_resid p.1 q.1 r.1) (Hoop.mul_resid p.2 q.2 r.2)

/-- A Heyting semilattice is a hoop satisfying the fusion identity `x * y = y * (y ⇨ x)`. -/
class HeytingSemilattice (H : Type*) extends Hoop H where
  /-- Fusion law: `x * y = y * (y ⇨ x)`. -/
  fusion : ∀ x y : H, x * y = y * (y ⇨ x)

/-- Every Heyting semilattice is a pointed semilattice (`x * x = x`), sharing its underlying
commutative monoid structure. -/
instance (priority := 100) HeytingSemilattice.toPointedSemilattice {H : Type*}
    [HeytingSemilattice H] : PointedSemilattice H where
  toCommMonoid := Hoop.toCommMonoid
  mul_idem x := by rw [HeytingSemilattice.fusion x x, Hoop.himp_self, mul_one]

/-- Every generalized Heyting algebra forms a Heyting semilattice under `(⊓, ⊤, ⇨)` via
`HeytingAsMul` (covering in particular `HeytingAsMul Bool` and `HeytingAsMul (Fin 3)`). -/
instance HeytingAsMul.instHeytingSemilattice {H : Type*} [GeneralizedHeytingAlgebra H] :
    HeytingSemilattice (HeytingAsMul H) where
  toCommMonoid := HeytingAsMul.instPointedSemilattice.toCommMonoid
  himp_self x := HeytingAsMul.ext himp_self
  one_himp x := HeytingAsMul.ext top_himp
  hoop_symm x y := HeytingAsMul.ext <| by
    simp only [HeytingAsMul.val_mul, HeytingAsMul.val_himp]
    rw [inf_himp_self, inf_himp_self, inf_comm]
  mul_resid x y z := HeytingAsMul.ext <| by
    simp only [HeytingAsMul.val_mul, HeytingAsMul.val_himp]
    rw [← himp_himp, himp_left_comm]
  fusion x y := HeytingAsMul.ext <| by
    simp only [HeytingAsMul.val_mul, HeytingAsMul.val_himp]
    rw [inf_himp_self, inf_comm]

/-- Direct product of two Heyting semilattices. -/
instance Prod.instHeytingSemilattice {H₁ H₂ : Type*}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] : HeytingSemilattice (H₁ × H₂) where
  toHoop := Prod.instHoop
  fusion p q := Prod.ext (HeytingSemilattice.fusion p.1 q.1) (HeytingSemilattice.fusion p.2 q.2)

/-- Non-Boolean 3-element Heyting semilattice check on `HeytingAsMul (Fin 3)`, witnessing an
intermediate truth value `x` with `(x ⇨ ⊥) ⇨ ⊥ ≠ x` while `HeytingSemilattice` holds. -/
theorem HeytingAsMul.exists_nonBoolean_fin3 :
    ∃ x : HeytingAsMul (Fin 3), x ≠ 1 ∧ x ≠ ⟨0⟩ ∧ (x ⇨ ⟨0⟩) ⇨ ⟨0⟩ ≠ x :=
  ⟨⟨1⟩, by decide, by decide, by decide⟩

/-- The negative-cone hoop `{z : ℤ // z ≤ 0}` with addition as `*`, `0` as `1`, and truncated
difference `min 0 (y - x)` as `x ⇨ y`, providing a concrete non-idempotent hoop. -/
@[ext]
structure NegIntHoop where
  /-- Underlying nonpositive integer. -/
  val : ℤ
  /-- Nonpositivity invariant `val ≤ 0`. -/
  le_zero : val ≤ 0
  deriving DecidableEq

namespace NegIntHoop

/-- Addition of nonpositive integers as multiplication on `NegIntHoop`. -/
instance instMul : Mul NegIntHoop :=
  ⟨fun x y ↦ ⟨x.1 + y.1, Int.add_nonpos x.2 y.2⟩⟩

/-- Zero as the multiplicative identity on `NegIntHoop`. -/
instance instOne : One NegIntHoop := ⟨⟨0, Int.le_refl 0⟩⟩

/-- Truncated difference `min 0 (y - x)` as implication on `NegIntHoop`. -/
instance instHImp : HImp NegIntHoop :=
  ⟨fun x y ↦ ⟨min 0 (y.1 - x.1), Int.min_le_left 0 (y.1 - x.1)⟩⟩

@[simp, grind =] theorem val_mul (x y : NegIntHoop) : (x * y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_one : (1 : NegIntHoop).val = 0 := rfl
@[simp, grind =] theorem val_himp (x y : NegIntHoop) :
    (x ⇨ y).val = min 0 (y.val - x.val) := rfl

/-- `NegIntHoop` is nontrivial. -/
instance instNontrivial : Nontrivial NegIntHoop :=
  ⟨⟨⟨0, by omega⟩, ⟨-1, by omega⟩, by decide⟩⟩

/-- Hoop structure on the nonpositive integers `NegIntHoop`. -/
instance instHoop : Hoop NegIntHoop where
  mul_assoc x y z := NegIntHoop.ext (by simp only [val_mul]; omega)
  one_mul x := NegIntHoop.ext (by simp only [val_mul, val_one]; omega)
  mul_one x := NegIntHoop.ext (by simp only [val_mul, val_one]; omega)
  mul_comm x y := NegIntHoop.ext (by simp only [val_mul]; omega)
  himp_self x := NegIntHoop.ext (by simp only [val_himp, val_one]; omega)
  one_himp x := NegIntHoop.ext (by have hx := x.le_zero; simp only [val_himp, val_one]; omega)
  hoop_symm x y := NegIntHoop.ext (by simp only [val_mul, val_himp]; omega)
  mul_resid x y z := NegIntHoop.ext
    (by have hx := x.le_zero; simp only [val_himp, val_mul]; omega)

/-- `NegIntHoop` is not idempotent, separating `Hoop` from `HeytingSemilattice`. -/
theorem exists_mul_self_ne_self : ∃ a : NegIntHoop, a * a ≠ a :=
  ⟨⟨-1, by omega⟩, by decide⟩

end NegIntHoop

/-! ### Implicative Algebras -/

/-- An implicative algebra is a `(⇨, 1)`-algebra satisfying reflexivity, unit-reduction,
implicative anti-symmetry, and right monotonicity of implication. -/
class ImplicativeAlgebra (M : Type*) extends HImp M, One M where
  /-- Reflexivity: `x ⇨ x = 1`. -/
  himp_self : ∀ x : M, x ⇨ x = 1
  /-- Unit-reduction: `1 ⇨ x = x`. -/
  one_himp : ∀ x : M, 1 ⇨ x = x
  /-- Implicative anti-symmetry: `x ⇨ y = 1` and `y ⇨ x = 1` imply `x = y`. -/
  imp_antisymm : ∀ {x y : M}, x ⇨ y = 1 → y ⇨ x = 1 → x = y
  /-- Right monotonicity of implication: `y ⇨ z = 1` implies `(x ⇨ y) ⇨ (x ⇨ z) = 1`. -/
  imp_mono_right : ∀ (x : M) {y z : M}, y ⇨ z = 1 → (x ⇨ y) ⇨ (x ⇨ z) = 1

attribute [simp, grind =] ImplicativeAlgebra.himp_self ImplicativeAlgebra.one_himp

namespace ImplicativeAlgebra
variable {M : Type*} [ImplicativeAlgebra M]

/-- Reflexivity of `impLe` in an implicative algebra. -/
theorem impLe_refl (a : M) : impLe a a := himp_self a

/-- Anti-symmetry of `impLe` in an implicative algebra. -/
theorem impLe_antisymm {a b : M} (hab : impLe a b) (hba : impLe b a) : a = b :=
  imp_antisymm hab hba

/-- Transitivity of `impLe` in an implicative algebra. -/
theorem impLe_trans {a b c : M} (hab : impLe a b) (hbc : impLe b c) : impLe a c := by
  rw [impLe_iff] at hab hbc ⊢
  have h := imp_mono_right a hbc
  rwa [hab, one_himp] at h

variable (M) in
/-- Canonical partial order on an implicative algebra defined by `a ≤ b ↔ impLe a b`. -/
@[instance_reducible]
def toPartialOrder : PartialOrder M where
  le := impLe
  le_refl := impLe_refl
  le_trans _ _ _ := impLe_trans
  le_antisymm _ _ := impLe_antisymm

theorem toPartialOrder_le_iff {a b : M} :
    @LE.le M (toPartialOrder M).toLE a b ↔ impLe a b := Iff.rfl

end ImplicativeAlgebra

/-- An MC-algebra is an implicative algebra satisfying implicative commutativity (C-axiom) and
monotone exchange (M-axiom). -/
class MCAlgebra (M : Type*) extends ImplicativeAlgebra M where
  /-- Implicative commutativity (C-axiom): `x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)`. -/
  imp_comm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)
  /-- Monotone exchange (M-axiom): `(impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z`. -/
  monotone_exchange : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z

/-- An MBC-algebra is an MC-algebra additionally satisfying compositionality (B-axiom). -/
class MBCAlgebra (M : Type*) extends MCAlgebra M where
  /-- Compositionality (B-axiom): `(x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1`. -/
  compositionality : ∀ x y z : M, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1

/-- An HBC-algebra is an implicative algebra satisfying conditional exchange (H-axiom),
compositionality (B-axiom), and implicative commutativity (C-axiom). -/
class HBCAlgebra (M : Type*) extends ImplicativeAlgebra M where
  /-- Conditional exchange (H-axiom): `(x ⇨ y) ⇨ (x ⇨ z) = (y ⇨ x) ⇨ (y ⇨ z)`. -/
  cond_exchange : ∀ x y z : M, (x ⇨ y) ⇨ (x ⇨ z) = (y ⇨ x) ⇨ (y ⇨ z)
  /-- Compositionality (B-axiom): `(x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1`. -/
  compositionality : ∀ x y z : M, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1
  /-- Implicative commutativity (C-axiom): `x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)`. -/
  imp_comm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)

/-- An HBCK-algebra is an HBC-algebra additionally satisfying projection (K-axiom). -/
class HBCKAlgebra (M : Type*) extends HBCAlgebra M where
  /-- Projection (K-axiom): `x ⇨ (y ⇨ x) = 1`. -/
  proj_axiom : ∀ x y : M, x ⇨ (y ⇨ x) = 1

/-- An HCT-algebra is an implicative algebra satisfying conditional exchange (H-axiom),
implicative commutativity (C-axiom), and unit-absorption (T-axiom). -/
class HCTAlgebra (M : Type*) extends ImplicativeAlgebra M where
  /-- Conditional exchange (H-axiom): `(x ⇨ y) ⇨ (x ⇨ z) = (y ⇨ x) ⇨ (y ⇨ z)`. -/
  cond_exchange : ∀ x y z : M, (x ⇨ y) ⇨ (x ⇨ z) = (y ⇨ x) ⇨ (y ⇨ z)
  /-- Implicative commutativity (C-axiom): `x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)`. -/
  imp_comm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)
  /-- Unit-absorption (T-axiom): `x ⇨ 1 = 1`. -/
  unit_absorb : ∀ x : M, x ⇨ 1 = 1

/-- Every hoop is an HBCK-algebra under `(⇨, 1)`. -/
instance (priority := 100) Hoop.toHBCKAlgebra {H : Type*} [Hoop H] : HBCKAlgebra H where
  himp_self := Hoop.himp_self
  one_himp := Hoop.one_himp
  imp_antisymm hab hba := Hoop.impLe_antisymm hab hba
  imp_mono_right x {_ _} hyz := Hoop.himp_mono_right x hyz
  cond_exchange := Hoop.cond_exchange
  compositionality := Hoop.compositionality
  imp_comm := Hoop.imp_comm
  proj_axiom := Hoop.proj_axiom

/-- Every HBC-algebra is an MBC-algebra (conditional exchange together with modus ponens implies
monotone exchange). -/
instance (priority := 100) HBCAlgebra.toMBCAlgebra {M : Type*} [HBCAlgebra M] : MBCAlgebra M where
  toImplicativeAlgebra := HBCAlgebra.toImplicativeAlgebra
  imp_comm := HBCAlgebra.imp_comm
  monotone_exchange x y z := by
    have hmp : x ⇨ impClosure x y = 1 := by
      rw [impClosure_def, HBCAlgebra.imp_comm, ImplicativeAlgebra.himp_self]
    rw [HBCAlgebra.cond_exchange, hmp, ImplicativeAlgebra.one_himp]
  compositionality := HBCAlgebra.compositionality

/-- Every HBCK-algebra is an HCT-algebra (`x ⇨ 1 = 1 ⇨ (x ⇨ 1) = 1`). -/
instance (priority := 100) HBCKAlgebra.toHCTAlgebra {M : Type*} [HBCKAlgebra M] :
    HCTAlgebra M where
  toImplicativeAlgebra := HBCAlgebra.toImplicativeAlgebra
  cond_exchange := HBCAlgebra.cond_exchange
  imp_comm := HBCAlgebra.imp_comm
  unit_absorb x := by
    have h := HBCKAlgebra.proj_axiom (1 : M) x
    rwa [ImplicativeAlgebra.one_himp] at h

/-- Every group equipped with `x ⇨ y = x⁻¹ * y` via `GroupAsImp` is an implicative algebra. -/
instance GroupAsImp.instImplicativeAlgebra {G : Type*} [Group G] :
    ImplicativeAlgebra (GroupAsImp G) where
  himp_self := LeftLoop.himp_self
  one_himp := LeftLoop.one_himp
  imp_antisymm hab _ := LeftLoop.himp_eq_one_iff.mp hab
  imp_mono_right x {_ _} hyz := by
    obtain rfl := LeftLoop.himp_eq_one_iff.mp hyz
    exact LeftLoop.himp_self _

/-- Every commutative group equipped with `x ⇨ y = x⁻¹ * y` via `GroupAsImp` is an MBC-algebra. -/
instance GroupAsImp.instMBCAlgebra {G : Type*} [CommGroup G] : MBCAlgebra (GroupAsImp G) where
  toImplicativeAlgebra := GroupAsImp.instImplicativeAlgebra
  imp_comm x y z := GroupAsImp.ext <| by
    simp only [GroupAsImp.val_himp]
    exact mul_left_comm x.val⁻¹ y.val⁻¹ z.val
  monotone_exchange x y z := by
    have hcl : impClosure x y = x := GroupAsImp.ext <| by
      simp only [impClosure_def, GroupAsImp.val_himp, mul_inv_rev, inv_inv]
      rw [mul_right_comm, inv_mul_cancel, one_mul]
    rw [hcl, ImplicativeAlgebra.himp_self, ImplicativeAlgebra.one_himp]
  compositionality x y z := GroupAsImp.ext <| by
    simp only [GroupAsImp.val_himp, GroupAsImp.val_one, mul_inv_rev, inv_inv]
    calc y.val⁻¹ * x.val * (x.val⁻¹ * z.val * (z.val⁻¹ * y.val))
        = y.val⁻¹ * (x.val * (x.val⁻¹ * (z.val * (z.val⁻¹ * y.val)))) := by
            rw [mul_assoc, mul_assoc]
      _ = 1 := by rw [mul_inv_cancel_left, mul_inv_cancel_left, inv_mul_cancel]

/-- `GroupAsImp (Multiplicative ℤ)` is an infinite `MBCAlgebra` that fails unit-absorption
`x ⇨ 1 = 1` (and hence is not an `HBCKAlgebra` or `HCTAlgebra` for its canonical operations). -/
theorem GroupAsImp.exists_himp_one_ne_one_int :
    ∃ x : GroupAsImp (Multiplicative ℤ), x ⇨ 1 ≠ 1 := by
  refine ⟨⟨Multiplicative.ofAdd 1⟩, fun h ↦ ?_⟩
  have hval := congrArg (fun u : GroupAsImp (Multiplicative ℤ) ↦ Multiplicative.toAdd u.val) h
  revert hval
  decide

/-- Direct product of two implicative algebras. -/
instance Prod.instImplicativeAlgebra {M₁ M₂ : Type*}
    [ImplicativeAlgebra M₁] [ImplicativeAlgebra M₂] : ImplicativeAlgebra (M₁ × M₂) where
  himp_self p := Prod.ext (ImplicativeAlgebra.himp_self p.1) (ImplicativeAlgebra.himp_self p.2)
  one_himp p := Prod.ext (ImplicativeAlgebra.one_himp p.1) (ImplicativeAlgebra.one_himp p.2)
  imp_antisymm hab hba := Prod.ext
    (ImplicativeAlgebra.imp_antisymm (congrArg Prod.fst hab) (congrArg Prod.fst hba))
    (ImplicativeAlgebra.imp_antisymm (congrArg Prod.snd hab) (congrArg Prod.snd hba))
  imp_mono_right p {_ _} hqr := Prod.ext
    (ImplicativeAlgebra.imp_mono_right p.1 (congrArg Prod.fst hqr))
    (ImplicativeAlgebra.imp_mono_right p.2 (congrArg Prod.snd hqr))

/-- Direct product of two MC-algebras. -/
instance Prod.instMCAlgebra {M₁ M₂ : Type*} [MCAlgebra M₁] [MCAlgebra M₂] :
    MCAlgebra (M₁ × M₂) where
  toImplicativeAlgebra := Prod.instImplicativeAlgebra
  imp_comm p q r := Prod.ext
    (by simp only [fst_himp]; exact MCAlgebra.imp_comm p.1 q.1 r.1)
    (by simp only [snd_himp]; exact MCAlgebra.imp_comm p.2 q.2 r.2)
  monotone_exchange p q r := Prod.ext
    (by simp only [fst_himp, Prod.impClosure_fst]; exact MCAlgebra.monotone_exchange p.1 q.1 r.1)
    (by simp only [snd_himp, Prod.impClosure_snd]; exact MCAlgebra.monotone_exchange p.2 q.2 r.2)

/-- Direct product of two MBC-algebras. -/
instance Prod.instMBCAlgebra {M₁ M₂ : Type*} [MBCAlgebra M₁] [MBCAlgebra M₂] :
    MBCAlgebra (M₁ × M₂) where
  toMCAlgebra := Prod.instMCAlgebra
  compositionality p q r := Prod.ext
    (by simp only [fst_himp, Prod.fst_one]; exact MBCAlgebra.compositionality p.1 q.1 r.1)
    (by simp only [snd_himp, Prod.snd_one]; exact MBCAlgebra.compositionality p.2 q.2 r.2)

/-- Direct product of two HBC-algebras. -/
instance Prod.instHBCAlgebra {M₁ M₂ : Type*} [HBCAlgebra M₁] [HBCAlgebra M₂] :
    HBCAlgebra (M₁ × M₂) where
  toImplicativeAlgebra := Prod.instImplicativeAlgebra
  cond_exchange p q r := Prod.ext
    (by simp only [fst_himp]; exact HBCAlgebra.cond_exchange p.1 q.1 r.1)
    (by simp only [snd_himp]; exact HBCAlgebra.cond_exchange p.2 q.2 r.2)
  compositionality p q r := Prod.ext
    (by simp only [fst_himp, Prod.fst_one]; exact HBCAlgebra.compositionality p.1 q.1 r.1)
    (by simp only [snd_himp, Prod.snd_one]; exact HBCAlgebra.compositionality p.2 q.2 r.2)
  imp_comm p q r := Prod.ext
    (by simp only [fst_himp]; exact HBCAlgebra.imp_comm p.1 q.1 r.1)
    (by simp only [snd_himp]; exact HBCAlgebra.imp_comm p.2 q.2 r.2)

/-- Direct product of two HBCK-algebras. -/
instance Prod.instHBCKAlgebra {M₁ M₂ : Type*} [HBCKAlgebra M₁] [HBCKAlgebra M₂] :
    HBCKAlgebra (M₁ × M₂) where
  toHBCAlgebra := Prod.instHBCAlgebra
  proj_axiom p q := Prod.ext
    (by simp only [fst_himp, Prod.fst_one]; exact HBCKAlgebra.proj_axiom p.1 q.1)
    (by simp only [snd_himp, Prod.snd_one]; exact HBCKAlgebra.proj_axiom p.2 q.2)

/-- Direct product of two HCT-algebras. -/
instance Prod.instHCTAlgebra {M₁ M₂ : Type*} [HCTAlgebra M₁] [HCTAlgebra M₂] :
    HCTAlgebra (M₁ × M₂) where
  toImplicativeAlgebra := Prod.instImplicativeAlgebra
  cond_exchange p q r := Prod.ext
    (by simp only [fst_himp]; exact HCTAlgebra.cond_exchange p.1 q.1 r.1)
    (by simp only [snd_himp]; exact HCTAlgebra.cond_exchange p.2 q.2 r.2)
  imp_comm p q r := Prod.ext
    (by simp only [fst_himp]; exact HCTAlgebra.imp_comm p.1 q.1 r.1)
    (by simp only [snd_himp]; exact HCTAlgebra.imp_comm p.2 q.2 r.2)
  unit_absorb p := Prod.ext
    (by simp only [fst_himp, Prod.fst_one]; exact HCTAlgebra.unit_absorb p.1)
    (by simp only [snd_himp, Prod.snd_one]; exact HCTAlgebra.unit_absorb p.2)

/-! #### Equivalences Among Implicative Algebra Axioms -/

section ImplicativeEquivalences
variable {M : Type*} [HImp M] [One M]

/-- Under unit-reduction and modus ponens, right monotonicity of implication is equivalent to the
equation `(x ⇨ y) ⇨ (x ⇨ impClosure y z) = 1`. -/
theorem imp_mono_right_iff_impClosure
    (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hMP : ∀ x y : M, x ⇨ impClosure x y = 1) :
    (∀ x y z : M, y ⇨ z = 1 → (x ⇨ y) ⇨ (x ⇨ z) = 1) ↔
      ∀ x y z : M, (x ⇨ y) ⇨ (x ⇨ impClosure y z) = 1 := by
  constructor
  · intro hMono x y z
    exact hMono x y (impClosure y z) (hMP y z)
  · intro hEq x y z hyz
    have hcl : impClosure y z = z := by rw [impClosure_def, hyz, hUnit]
    simpa only [hcl] using hEq x y z

/-- Reflexivity and implicative commutativity imply modus ponens `x ⇨ impClosure x y = 1`. -/
theorem modus_ponens_of_imp_comm
    (hRefl : ∀ x : M, x ⇨ x = 1)
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z))
    (x y : M) : x ⇨ impClosure x y = 1 := by
  rw [impClosure_def, hComm, hRefl]

/-- Under reflexivity, unit-reduction, and implicative commutativity, right monotonicity of
implication is equivalent to compositionality (B-axiom), showing that C-algebras and BC-algebras
coincide. -/
theorem imp_mono_right_iff_compositionality
    (hRefl : ∀ x : M, x ⇨ x = 1)
    (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) :
    (∀ x y z : M, y ⇨ z = 1 → (x ⇨ y) ⇨ (x ⇨ z) = 1) ↔
      ∀ x y z : M, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1 := by
  rw [imp_mono_right_iff_impClosure hUnit (modus_ponens_of_imp_comm hRefl hComm)]
  constructor
  · intro h x y z
    have h1 := h z x y
    rwa [impClosure_def, hComm z (x ⇨ y) y, hComm (z ⇨ x) (x ⇨ y) (z ⇨ y)] at h1
  · intro h x y z
    have h1 := h y z x
    rwa [hComm (y ⇨ z) (x ⇨ y) (x ⇨ z), ← hComm x (y ⇨ z) z, ← impClosure_def] at h1

end ImplicativeEquivalences

/-- Every MC-algebra satisfies compositionality (B-axiom). -/
theorem MCAlgebra.compositionality {M : Type*} [MCAlgebra M] (x y z : M) :
    (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1 :=
  (imp_mono_right_iff_compositionality ImplicativeAlgebra.himp_self ImplicativeAlgebra.one_himp
    MCAlgebra.imp_comm).mp (fun a _ _ hbc ↦ ImplicativeAlgebra.imp_mono_right a hbc) x y z

/-- Every MC-algebra is an MBC-algebra, witnessing that the classes of MC-algebras and
MBC-algebras coincide. -/
@[instance_reducible]
def MCAlgebra.toMBCAlgebra (M : Type*) [MCAlgebra M] : MBCAlgebra M where
  toMCAlgebra := inferInstance
  compositionality := MCAlgebra.compositionality

/-- Every HCT-algebra satisfies projection (K-axiom): `x ⇨ (y ⇨ x) = 1`. -/
theorem HCTAlgebra.proj_axiom {M : Type*} [HCTAlgebra M] (x y : M) : x ⇨ (y ⇨ x) = 1 := by
  rw [HCTAlgebra.imp_comm, ImplicativeAlgebra.himp_self, HCTAlgebra.unit_absorb]

/-- Every HCT-algebra is an HBCK-algebra, witnessing together with `HBCKAlgebra.toHCTAlgebra`
that HCT-algebras and HBCK-algebras coincide. -/
@[instance_reducible]
def HCTAlgebra.toHBCKAlgebra (M : Type*) [HCTAlgebra M] : HBCKAlgebra M where
  toImplicativeAlgebra := HCTAlgebra.toImplicativeAlgebra
  cond_exchange := HCTAlgebra.cond_exchange
  compositionality := (imp_mono_right_iff_compositionality ImplicativeAlgebra.himp_self
    ImplicativeAlgebra.one_himp HCTAlgebra.imp_comm).mp
    (fun a _ _ hbc ↦ ImplicativeAlgebra.imp_mono_right a hbc)
  imp_comm := HCTAlgebra.imp_comm
  proj_axiom := HCTAlgebra.proj_axiom

/-! ### Relative Closure Term Theorem for Monotone Exchange & Lattice Closure Benchmark -/

section MonotoneExchangeClosure
variable {M : Type*} [HImp M] [One M]

/-- Unit-reduction implies that `impLe` is semi-determined by `impClosure`: if `impLe a b`, then
`impClosure a b = b`. -/
theorem impClosure_eq_of_impLe (hUnit : ∀ x : M, 1 ⇨ x = x) {a b : M} (h : impLe a b) :
    impClosure a b = b := by
  rw [impClosure_def, impLe_iff.mp h, hUnit]

/-- Reflexivity and unit-reduction imply `t`-reflexivity `impClosure x x = x`. -/
theorem impClosure_self_of_himp_self (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (x : M) : impClosure x x = x := by
  rw [impClosure_def, hRefl, hUnit]

/-- Reflexivity `x ⇨ x = 1` implies reflexivity of `impLe`. -/
theorem impLe_refl_of_himp_self (hRefl : ∀ x : M, x ⇨ x = 1) (a : M) : impLe a a :=
  hRefl a

/-- In any `(⇨, 1)`-algebra satisfying reflexivity, unit-reduction, and monotone exchange
(M-axiom), the relation `impLe` is transitive (without requiring anti-symmetry). -/
theorem impLe_trans_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hM : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z)
    {a b c : M} (hab : impLe a b) (hbc : impLe b c) : impLe a c := by
  have hab_cl : impClosure a b = b := impClosure_eq_of_impLe hUnit hab
  rw [impLe_iff] at hab hbc ⊢
  calc a ⇨ c = (impClosure a b ⇨ a) ⇨ (impClosure a b ⇨ c) := (hM a b c).symm
    _ = (b ⇨ a) ⇨ (b ⇨ c) := by rw [hab_cl]
    _ = (b ⇨ a) ⇨ 1 := by rw [hbc]
    _ = (b ⇨ a) ⇨ (b ⇨ b) := by rw [hRefl b]
    _ = (impClosure a b ⇨ a) ⇨ (impClosure a b ⇨ b) := by rw [hab_cl]
    _ = a ⇨ b := hM a b b
    _ = 1 := hab

variable (M) in
/-- Preorder on any `(⇨, 1)`-algebra satisfying reflexivity, unit-reduction, and monotone exchange
(M-axiom), with `a ≤ b ↔ impLe a b`. -/
@[instance_reducible]
def preorderOfMonotoneExchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hM : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z) : Preorder M where
  le := impLe
  le_refl := impLe_refl_of_himp_self hRefl
  le_trans _ _ _ := impLe_trans_of_monotone_exchange hRefl hUnit hM

theorem preorderOfMonotoneExchange_le_iff
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hM : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z) {a b : M} :
    @LE.le M (preorderOfMonotoneExchange M hRefl hUnit hM).toLE a b ↔ impLe a b := Iff.rfl

/-- Under reflexivity and implicative commutativity, `impLe x (impClosure x y)` holds for all
`x, y : M`. -/
theorem impLe_impClosure (hRefl : ∀ x : M, x ⇨ x = 1)
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) (x y : M) : impLe x (impClosure x y) :=
  modus_ponens_of_imp_comm hRefl hComm x y

/-- Under reflexivity, unit-reduction, and implicative commutativity, `impLe a b` is determined by
`impClosure`: `impLe a b ↔ impClosure a b = b`. -/
theorem impLe_iff_impClosure_eq (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) (a b : M) :
    impLe a b ↔ impClosure a b = b := by
  refine ⟨impClosure_eq_of_impLe hUnit, fun h ↦ ?_⟩
  have hmp := impLe_impClosure hRefl hComm a b
  rwa [h] at hmp

/-- Under reflexivity, unit-reduction, right monotonicity of `⇨`, and implicative commutativity,
implication `⇨` is antitone in its first argument with respect to `impLe` (without requiring
anti-symmetry). -/
theorem impLe_antitone_left_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hMono : ∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z))
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z))
    {x y : M} (z : M) (hxy : impLe x y) : impLe (y ⇨ z) (x ⇨ z) := by
  have hyz : impLe y (impClosure y z) := impLe_impClosure hRefl hComm y z
  have h1 : (x ⇨ y) ⇨ (x ⇨ impClosure y z) = 1 := impLe_iff.mp (hMono x hyz)
  rw [impLe_iff.mp hxy, hUnit, impClosure_def, hComm] at h1
  exact impLe_iff.mpr h1

/-- Under reflexivity, unit-reduction, right monotonicity of `⇨`, and implicative commutativity,
`impClosure · z` is monotone in its first argument with respect to `impLe`. -/
theorem impClosure_mono_left_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hMono : ∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z))
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z))
    {x y : M} (z : M) (hxy : impLe x y) : impLe (impClosure x z) (impClosure y z) :=
  impLe_antitone_left_of_monotone_exchange hRefl hUnit hMono hComm z
    (impLe_antitone_left_of_monotone_exchange hRefl hUnit hMono hComm z hxy)

/-- `t`-transitivity equation `impClosure x (impClosure (impClosure x y) z) =
impClosure (impClosure x y) z` under reflexivity, unit-reduction, monotone exchange, and
implicative commutativity. -/
theorem impClosure_trans_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hM : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z)
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) (x y z : M) :
    impClosure x (impClosure (impClosure x y) z) = impClosure (impClosure x y) z :=
  impClosure_eq_of_impLe hUnit <|
    impLe_trans_of_monotone_exchange hRefl hUnit hM
      (impLe_impClosure hRefl hComm x y)
      (impLe_impClosure hRefl hComm (impClosure x y) z)

/-- Left-absorption equation `impClosure x (impClosure x y) = impClosure x y` under reflexivity,
unit-reduction, and implicative commutativity. -/
theorem impClosure_left_absorb_of_imp_comm
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z))
    (x y : M) : impClosure x (impClosure x y) = impClosure x y :=
  impClosure_eq_of_impLe hUnit (impLe_impClosure hRefl hComm x y)

/-- Right-absorption inequality `impLe (impClosure (impClosure x y) y) (impClosure x y)`. -/
theorem impLe_right_absorb_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hMono : ∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z))
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z))
    (x y : M) : impLe (impClosure (impClosure x y) y) (impClosure x y) := by
  have h1 : impLe (x ⇨ y) (impClosure x y ⇨ y) := by
    rw [impLe_iff, hComm]; exact hRefl (impClosure x y)
  exact impLe_antitone_left_of_monotone_exchange hRefl hUnit hMono hComm y h1

/-- Right-absorption equation `impClosure (impClosure (impClosure x y) y) (impClosure x y) =
impClosure x y`. -/
theorem impClosure_right_absorb_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hMono : ∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z))
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) (x y : M) :
    impClosure (impClosure (impClosure x y) y) (impClosure x y) = impClosure x y :=
  impClosure_eq_of_impLe hUnit (impLe_right_absorb_of_monotone_exchange hRefl hUnit hMono hComm x y)

/-- Left-monotonicity equation `impClosure (impClosure x z) (impClosure (impClosure x y) z) =
impClosure (impClosure x y) z`. -/
theorem impClosure_left_mono_eq_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hMono : ∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z))
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) (x y z : M) :
    impClosure (impClosure x z) (impClosure (impClosure x y) z) =
      impClosure (impClosure x y) z :=
  impClosure_eq_of_impLe hUnit <|
    impClosure_mono_left_of_monotone_exchange hRefl hUnit hMono hComm z
      (impLe_impClosure hRefl hComm x y)

/-- Flattening equation
`impClosure (impClosure x y) (impClosure x z) = impClosure (impClosure x y) z` under reflexivity,
unit-reduction, monotone exchange, right monotonicity of `⇨`, and implicative commutativity
(without requiring anti-symmetry). -/
theorem impClosure_flatten_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hM : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z)
    (hMono : ∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z))
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) (x y z : M) :
    impClosure (impClosure x y) (impClosure x z) = impClosure (impClosure x y) z := by
  have hle : impLe (impClosure x y ⇨ z) (x ⇨ z) :=
    impLe_antitone_left_of_monotone_exchange hRefl hUnit hMono hComm z
      (impLe_impClosure hRefl hComm x y)
  have hcl : impClosure (impClosure x y ⇨ z) (x ⇨ z) = x ⇨ z := impClosure_eq_of_impLe hUnit hle
  have hm := hM (impClosure x y ⇨ z) (x ⇨ z) z
  rw [hcl] at hm
  calc impClosure (impClosure x y) (impClosure x z)
      = ((x ⇨ z) ⇨ (impClosure x y ⇨ z)) ⇨ ((x ⇨ z) ⇨ z) := by
          rw [impClosure_def (impClosure x y) (impClosure x z), impClosure_def x z,
            hComm (impClosure x y) (x ⇨ z) z]
    _ = impClosure (impClosure x y) z := hm

private theorem impLe_impClosure_step
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hM : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z)
    (hMono : ∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z))
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z))
    {u v w : M} (huv : impLe u v) (hvw : impLe v w) :
    impLe (impClosure (impClosure w v) u) (impClosure w u) := by
  have hwu_wv : impClosure (w ⇨ u) (w ⇨ v) = w ⇨ v := impClosure_eq_of_impLe hUnit (hMono w huv)
  have hm1 : ((w ⇨ v) ⇨ (w ⇨ u)) ⇨ ((w ⇨ v) ⇨ (impClosure w v ⇨ u)) =
      (w ⇨ u) ⇨ (impClosure w v ⇨ u) := by
    simpa only [hwu_wv] using hM (w ⇨ u) (w ⇨ v) (impClosure w v ⇨ u)
  have hm2 : (w ⇨ v) ⇨ (w ⇨ u) = v ⇨ u := by
    simpa only [impClosure_eq_of_impLe hUnit hvw] using hM v w u
  have hvw' : impLe v (impClosure w v) :=
    impLe_trans_of_monotone_exchange hRefl hUnit hM hvw (impLe_impClosure hRefl hComm w v)
  have hm3 : (impClosure w v ⇨ v) ⇨ (impClosure w v ⇨ u) = v ⇨ u := by
    simpa only [impClosure_eq_of_impLe hUnit hvw'] using hM v (impClosure w v) u
  have hadj : impLe (w ⇨ v) (impClosure w v ⇨ v) := by
    rw [impLe_iff, hComm]; exact hRefl (impClosure w v)
  have hstep : impLe ((impClosure w v ⇨ v) ⇨ (impClosure w v ⇨ u))
      ((w ⇨ v) ⇨ (impClosure w v ⇨ u)) :=
    impLe_antitone_left_of_monotone_exchange hRefl hUnit hMono hComm (impClosure w v ⇨ u) hadj
  rw [hm3, ← hm2, impLe_iff, hm1] at hstep
  exact impLe_antitone_left_of_monotone_exchange hRefl hUnit hMono hComm u (impLe_iff.mpr hstep)

/-- Closure stability inequality `impLe (impClosure (impClosure x̄̄ x̄) x) (impClosure x̄̄ x)`
under reflexivity, unit-reduction, monotone exchange, right monotonicity of `⇨`, and implicative
commutativity. -/
theorem impLe_stability_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hM : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z)
    (hMono : ∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z))
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) (x y z : M) :
    impLe (impClosure (impClosure (impClosure (impClosure x y) z) (impClosure x y)) x)
      (impClosure (impClosure (impClosure x y) z) x) :=
  impLe_impClosure_step hRefl hUnit hM hMono hComm
    (impLe_impClosure hRefl hComm x y) (impLe_impClosure hRefl hComm (impClosure x y) z)

/-- Closure stability equation `impClosure (impClosure (impClosure x̄̄ x̄) x) (impClosure x̄̄ x) =
impClosure x̄̄ x` under reflexivity, unit-reduction, monotone exchange, right monotonicity of `⇨`,
and implicative commutativity. -/
theorem impClosure_stability_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hM : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z)
    (hMono : ∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z))
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) (x y z : M) :
    impClosure (impClosure (impClosure (impClosure (impClosure x y) z) (impClosure x y)) x)
      (impClosure (impClosure (impClosure x y) z) x) =
      impClosure (impClosure (impClosure x y) z) x :=
  impClosure_eq_of_impLe hUnit
    (impLe_stability_of_monotone_exchange hRefl hUnit hM hMono hComm x y z)

/-- Weak closure stability inequality `impLe (impClosure (impClosure (impV x y) (impClosure x y)) x)
(impClosure (impV x y) x)` under reflexivity, unit-reduction, monotone exchange, right
monotonicity of `⇨`, and implicative commutativity. -/
theorem impLe_weak_stability_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hM : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z)
    (hMono : ∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z))
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) (x y : M) :
    impLe (impClosure (impClosure (impV x y) (impClosure x y)) x) (impClosure (impV x y) x) := by
  rw [impV_def]
  exact impLe_stability_of_monotone_exchange hRefl hUnit hM hMono hComm x y x

/-- Weak closure stability equation
`impClosure (impClosure (impClosure (impV x y) (impClosure x y)) x) (impClosure (impV x y) x) =
impClosure (impV x y) x` under reflexivity, unit-reduction, monotone exchange, right monotonicity
of `⇨`, and implicative commutativity. -/
theorem impClosure_weak_stability_of_monotone_exchange
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hM : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z)
    (hMono : ∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z))
    (hComm : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) (x y : M) :
    impClosure (impClosure (impClosure (impV x y) (impClosure x y)) x)
      (impClosure (impV x y) x) = impClosure (impV x y) x :=
  impClosure_eq_of_impLe hUnit
    (impLe_weak_stability_of_monotone_exchange hRefl hUnit hM hMono hComm x y)

end MonotoneExchangeClosure

namespace MCAlgebra
variable {M : Type*} [MCAlgebra M]

/-- In any MC-algebra, `impLe a b` is equivalent to `impClosure a b = b`. -/
theorem impLe_iff_impClosure_eq (a b : M) : impLe a b ↔ impClosure a b = b :=
  _root_.impLe_iff_impClosure_eq ImplicativeAlgebra.himp_self ImplicativeAlgebra.one_himp
    MCAlgebra.imp_comm a b

/-- In any MC-algebra, implication is antitone in its first argument with respect to `impLe`. -/
theorem impLe_antitone_left {x y : M} (z : M) (hxy : impLe x y) : impLe (y ⇨ z) (x ⇨ z) :=
  impLe_antitone_left_of_monotone_exchange ImplicativeAlgebra.himp_self ImplicativeAlgebra.one_himp
    ImplicativeAlgebra.imp_mono_right MCAlgebra.imp_comm z hxy

/-- `t`-reflexivity `impClosure x x = x` in an MC-algebra. -/
@[simp, grind =]
theorem impClosure_self (x : M) : impClosure x x = x :=
  impClosure_self_of_himp_self ImplicativeAlgebra.himp_self ImplicativeAlgebra.one_himp x

/-- `t`-transitivity in an MC-algebra. -/
theorem impClosure_trans (x y z : M) :
    impClosure x (impClosure (impClosure x y) z) = impClosure (impClosure x y) z :=
  impClosure_trans_of_monotone_exchange ImplicativeAlgebra.himp_self ImplicativeAlgebra.one_himp
    MCAlgebra.monotone_exchange MCAlgebra.imp_comm x y z

/-- Left-absorption `impClosure x (impClosure x y) = impClosure x y` in an MC-algebra. -/
@[simp, grind =]
theorem impClosure_left_absorb (x y : M) : impClosure x (impClosure x y) = impClosure x y :=
  impClosure_left_absorb_of_imp_comm ImplicativeAlgebra.himp_self ImplicativeAlgebra.one_himp
    MCAlgebra.imp_comm x y

/-- Right-absorption `impClosure (impClosure x y) y = impClosure x y` in an MC-algebra. -/
@[simp, grind =]
theorem impClosure_right_absorb (x y : M) :
    impClosure (impClosure (impClosure x y) y) (impClosure x y) = impClosure x y :=
  impClosure_right_absorb_of_monotone_exchange ImplicativeAlgebra.himp_self
    ImplicativeAlgebra.one_himp ImplicativeAlgebra.imp_mono_right MCAlgebra.imp_comm x y

/-- Left-monotonicity equation for `impClosure` in an MC-algebra. -/
theorem impClosure_left_mono (x y z : M) :
    impClosure (impClosure x z) (impClosure (impClosure x y) z) =
      impClosure (impClosure x y) z :=
  impClosure_left_mono_eq_of_monotone_exchange ImplicativeAlgebra.himp_self
    ImplicativeAlgebra.one_himp ImplicativeAlgebra.imp_mono_right MCAlgebra.imp_comm x y z

/-- Flattening `impClosure (impClosure x y) (impClosure x z) = impClosure (impClosure x y) z` in an
MC-algebra. -/
theorem impClosure_flatten (x y z : M) :
    impClosure (impClosure x y) (impClosure x z) = impClosure (impClosure x y) z :=
  impClosure_flatten_of_monotone_exchange ImplicativeAlgebra.himp_self ImplicativeAlgebra.one_himp
    MCAlgebra.monotone_exchange ImplicativeAlgebra.imp_mono_right MCAlgebra.imp_comm x y z

/-- Closure stability equation for `impClosure` in an MC-algebra. -/
theorem impClosure_stability (x y z : M) :
    impClosure
      (impClosure (impClosure (impClosure (impClosure x y) z) (impClosure x y)) x)
      (impClosure (impClosure (impClosure x y) z) x) =
      impClosure (impClosure (impClosure x y) z) x :=
  impClosure_stability_of_monotone_exchange ImplicativeAlgebra.himp_self
    ImplicativeAlgebra.one_himp MCAlgebra.monotone_exchange ImplicativeAlgebra.imp_mono_right
    MCAlgebra.imp_comm x y z

/-- Weak closure stability equation for `impClosure` in an MC-algebra. -/
theorem impClosure_weak_stability (x y : M) :
    impClosure
      (impClosure (impClosure (impV x y) (impClosure x y)) x)
      (impClosure (impV x y) x) =
      impClosure (impV x y) x :=
  impClosure_weak_stability_of_monotone_exchange ImplicativeAlgebra.himp_self
    ImplicativeAlgebra.one_himp MCAlgebra.monotone_exchange ImplicativeAlgebra.imp_mono_right
    MCAlgebra.imp_comm x y

end MCAlgebra

/-! #### Lattice Meet and Join Closure Term Benchmark -/

/-- In any meet-semilattice `L`, the binary meet `t(x, y) = x ⊓ y` satisfies all nine order-term
and relative-closure-term equations (where `u ≤_t v` is `u ⊓ v = v`). -/
theorem SemilatticeInf.inf_closure_equations {L : Type*} [SemilatticeInf L] (x y z : L) :
    x = x ⊓ x ∧
    x ⊓ ((x ⊓ y) ⊓ z) = (x ⊓ y) ⊓ z ∧
    ((x ⊓ y) ⊓ x) = (((x ⊓ y) ⊓ x) ⊓ y) ∧
    x ⊓ (x ⊓ y) = x ⊓ y ∧
    (((x ⊓ y) ⊓ y) ⊓ (x ⊓ y)) = x ⊓ y ∧
    (x ⊓ z) ⊓ ((x ⊓ y) ⊓ z) = (x ⊓ y) ⊓ z ∧
    (x ⊓ y) ⊓ (x ⊓ z) = (x ⊓ y) ⊓ z ∧
    (((((x ⊓ y) ⊓ z) ⊓ (x ⊓ y)) ⊓ x) ⊓ (((x ⊓ y) ⊓ z) ⊓ x)) = ((x ⊓ y) ⊓ z) ⊓ x ∧
    (((((x ⊓ y) ⊓ x) ⊓ (x ⊓ y)) ⊓ x) ⊓ (((x ⊓ y) ⊓ x) ⊓ x)) = ((x ⊓ y) ⊓ x) ⊓ x := by
  refine ⟨(inf_idem x).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← inf_assoc, ← inf_assoc, inf_idem]
  · rw [inf_right_comm, inf_idem, inf_assoc, inf_idem]
  · rw [← inf_assoc, inf_idem]
  · have hy : (x ⊓ y) ⊓ y = x ⊓ y := by rw [inf_assoc, inf_idem]
    rw [hy, inf_idem]
  · calc (x ⊓ z) ⊓ ((x ⊓ y) ⊓ z)
        = (x ⊓ (x ⊓ y)) ⊓ (z ⊓ z) := inf_inf_inf_comm x z (x ⊓ y) z
      _ = (x ⊓ y) ⊓ z := by rw [← inf_assoc x x y, inf_idem x, inf_idem z]
  · calc (x ⊓ y) ⊓ (x ⊓ z)
        = (x ⊓ x) ⊓ (y ⊓ z) := inf_inf_inf_comm x y x z
      _ = (x ⊓ y) ⊓ z := by rw [inf_idem, inf_assoc]
  · have h1 : ((x ⊓ y) ⊓ z) ⊓ (x ⊓ y) = (x ⊓ y) ⊓ z := by rw [inf_right_comm, inf_idem]
    have h2 : ((x ⊓ y) ⊓ z) ⊓ x = (x ⊓ y) ⊓ z := by
      rw [inf_right_comm (x ⊓ y) z x, inf_right_comm x y x, inf_idem]
    rw [h1, h2, inf_idem]
  · have h1 : (x ⊓ y) ⊓ x = x ⊓ y := by rw [inf_right_comm, inf_idem]
    rw [h1, inf_idem (x ⊓ y), h1, inf_idem]

/-- In any join-semilattice `L`, the binary join `t(x, y) = x ⊔ y` satisfies all nine order-term
and relative-closure-term equations (where `u ≤_t v` is `u ⊔ v = v`). -/
theorem SemilatticeSup.sup_closure_equations {L : Type*} [SemilatticeSup L] (x y z : L) :
    x = x ⊔ x ∧ x ⊔ ((x ⊔ y) ⊔ z) = (x ⊔ y) ⊔ z ∧ ((x ⊔ y) ⊔ x) = (((x ⊔ y) ⊔ x) ⊔ y) ∧
    x ⊔ (x ⊔ y) = x ⊔ y ∧ (((x ⊔ y) ⊔ y) ⊔ (x ⊔ y)) = x ⊔ y ∧
    (x ⊔ z) ⊔ ((x ⊔ y) ⊔ z) = (x ⊔ y) ⊔ z ∧ (x ⊔ y) ⊔ (x ⊔ z) = (x ⊔ y) ⊔ z ∧
    (((((x ⊔ y) ⊔ z) ⊔ (x ⊔ y)) ⊔ x) ⊔ (((x ⊔ y) ⊔ z) ⊔ x)) = ((x ⊔ y) ⊔ z) ⊔ x ∧
    (((((x ⊔ y) ⊔ x) ⊔ (x ⊔ y)) ⊔ x) ⊔ (((x ⊔ y) ⊔ x) ⊔ x)) = ((x ⊔ y) ⊔ x) ⊔ x :=
  @SemilatticeInf.inf_closure_equations Lᵒᵈ _ (OrderDual.toDual x) (OrderDual.toDual y)
    (OrderDual.toDual z)

/-- In any lattice `L`, the binary meet `t(x, y) = x ⊓ y` satisfies all nine order-term and
relative-closure-term equations. -/
theorem Lattice.inf_closure_equations {L : Type*} [Lattice L] (x y z : L) :
    x = x ⊓ x ∧ x ⊓ ((x ⊓ y) ⊓ z) = (x ⊓ y) ⊓ z ∧ ((x ⊓ y) ⊓ x) = (((x ⊓ y) ⊓ x) ⊓ y) ∧
    x ⊓ (x ⊓ y) = x ⊓ y ∧ (((x ⊓ y) ⊓ y) ⊓ (x ⊓ y)) = x ⊓ y ∧
    (x ⊓ z) ⊓ ((x ⊓ y) ⊓ z) = (x ⊓ y) ⊓ z ∧ (x ⊓ y) ⊓ (x ⊓ z) = (x ⊓ y) ⊓ z ∧
    (((((x ⊓ y) ⊓ z) ⊓ (x ⊓ y)) ⊓ x) ⊓ (((x ⊓ y) ⊓ z) ⊓ x)) = ((x ⊓ y) ⊓ z) ⊓ x ∧
    (((((x ⊓ y) ⊓ x) ⊓ (x ⊓ y)) ⊓ x) ⊓ (((x ⊓ y) ⊓ x) ⊓ x)) = ((x ⊓ y) ⊓ x) ⊓ x :=
  SemilatticeInf.inf_closure_equations x y z

/-- In any lattice `L`, the binary join `t(x, y) = x ⊔ y` satisfies all nine order-term and
relative-closure-term equations. -/
theorem Lattice.sup_closure_equations {L : Type*} [Lattice L] (x y z : L) :
    x = x ⊔ x ∧ x ⊔ ((x ⊔ y) ⊔ z) = (x ⊔ y) ⊔ z ∧ ((x ⊔ y) ⊔ x) = (((x ⊔ y) ⊔ x) ⊔ y) ∧
    x ⊔ (x ⊔ y) = x ⊔ y ∧ (((x ⊔ y) ⊔ y) ⊔ (x ⊔ y)) = x ⊔ y ∧
    (x ⊔ z) ⊔ ((x ⊔ y) ⊔ z) = (x ⊔ y) ⊔ z ∧ (x ⊔ y) ⊔ (x ⊔ z) = (x ⊔ y) ⊔ z ∧
    (((((x ⊔ y) ⊔ z) ⊔ (x ⊔ y)) ⊔ x) ⊔ (((x ⊔ y) ⊔ z) ⊔ x)) = ((x ⊔ y) ⊔ z) ⊔ x ∧
    (((((x ⊔ y) ⊔ x) ⊔ (x ⊔ y)) ⊔ x) ⊔ (((x ⊔ y) ⊔ x) ⊔ x)) = ((x ⊔ y) ⊔ x) ⊔ x :=
  SemilatticeSup.sup_closure_equations x y z

end
