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

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2504_19877.Defs

/-!
# Johnstone Algebras and Enhanced Johnstone Algebras

Algebraic and order-theoretic theory of Johnstone algebras (`J`-algebras) over the signature
`(*, ⇨, 1)` and their residuated, compositional, and commutative extensions (`RJ`, `BJ`, `RBJ`,
and `RBCJ`-algebras), unifying division in left-loops and groups with implication in hoops and
Heyting semilattices.

## Main declarations

- `johnstoneTheta`, `johnstoneTheta1`, `johnstoneTheta2`: the Johnstone protomodular operations
  `θ(x₀, x₁, x₂) = (x₁ ⇨ x₀) * x₂`, `θ₁(x, y) = x ⇨ y`, and `θ₂(x, y) = ((x ⇨ y) ⇨ y) ⇨ x`.
- `JohnstoneAlgebra`, `LeftLoop.toJohnstoneAlgebra`, `Hoop.toJohnstoneAlgebra`,
  `Prod.instJohnstoneAlgebra`: Johnstone algebras axiomatized by reflexivity, unit-reduction, and
  monotone division, together with canonical instances from left-loops, hoops, and binary products.
- `JohnstoneAlgebra.mul_one`, `JohnstoneAlgebra.one_mul_one`, `JohnstoneAlgebra.one_himp_one`,
  `JohnstoneAlgebra.johnstoneTheta1_self`, `JohnstoneAlgebra.johnstoneTheta2_self`,
  `JohnstoneAlgebra.johnstoneTheta_recon`, `JohnstoneAlgebra.impLe_refl`,
  `JohnstoneAlgebra.impLe_antisymm`, `JohnstoneAlgebra.impClosure_eq_of_impLe`,
  `johnstone_axioms_iff_theta2_mul_one`: derived right-identity, pointedness, protomodular
  identities, order reflexivity, anti-symmetry, semi-determination, and the equivalent
  `θ₂(x, x) = 1` + `x * 1 = x` axiomatization.
- `JohnstoneAlgebra.monotone_exchange_of_resid`, `JohnstoneAlgebra.impLe_trans_of_resid`,
  `JohnstoneAlgebra.partialOrderOfResid`, `JohnstoneAlgebra.mul_impLe_iff_of_resid`,
  `JohnstoneAlgebra.mul_assoc_of_resid`, `JohnstoneAlgebra.one_mul_of_resid`,
  `JohnstoneAlgebra.monoidOfResid`, `LeftLoop.groupOfResid`, `GroupAsImp.mul_resid`,
  `LeftLoop.exists_group_iff_resid`: residuated Johnstone algebras induce a partial order and a
  monoid structure, and characterize groups among left-loops.
- `JohnstoneAlgebra.impLe_trans_of_comp`, `JohnstoneAlgebra.partialOrderOfComp`,
  `JohnstoneAlgebra.himp_mono_right_of_comp`, `JohnstoneAlgebra.monotone_himp_right_of_comp`,
  `GroupAsImp.compositionality`, `LeftLoop.mul_resid_of_comp`, `LeftLoop.groupOfComp`,
  `LeftLoop.exists_group_iff_comp`: compositional Johnstone algebras induce a partial order with
  right-monotone implication, and characterize groups among left-loops.
- `JohnstoneAlgebra.partialOrderOfResid_eq_partialOrderOfComp`,
  `JohnstoneAlgebra.galoisConnection_mul_himp`, `JohnstoneAlgebra.mul_mono_right_of_resid_comp`,
  `JohnstoneAlgebra.monotone_mul_right_of_resid_comp`, `JohnstoneAlgebra.imp_comm_of_comm_resid`,
  `JohnstoneAlgebra.modus_ponens_of_comm_resid`,
  `JohnstoneAlgebra.mul_mono_left_of_comm_resid_comp`,
  `JohnstoneAlgebra.monotone_mul_left_of_comm_resid_comp`,
  `JohnstoneAlgebra.himp_antitone_left_of_comm_resid_comp`,
  `JohnstoneAlgebra.antitone_himp_left_of_comm_resid_comp`: Galois connection `x * (·) ⊣ x ⇨ (·)`,
  monotonicity of multiplication, implicative commutativity, modus ponens, and left antitonicity
  of implication.
- `ResiduatedJohnstoneAlgebra`, `CompositionalJohnstoneAlgebra`, `RBJAlgebra`, `RBCJAlgebra`,
  `LoopAsImp.not_resid_and_not_comp_commLoop6`,
  `rbjAlgebra_permFin3_prod_heytingFin3_separating`,
  `rbcjAlgebra_int_prod_heytingFin3_separating`: bundled extension classes and non-degenerate
  separating witnesses.

## Source correspondence

`main.tex` (`arXiv:2504.19877v1`):
- Introduction (lines 84–103): `johnstoneTheta`, `johnstoneTheta1`, `johnstoneTheta2`,
  `johnstone_axioms_iff_theta2_mul_one`, `HeytingAsMul.not_forall_johnstoneTheta2_self_eq_self`.
- `\label{Examples of theories}` (e) (lines 228–241): `LeftLoop.toJohnstoneAlgebra`,
  `Hoop.toJohnstoneAlgebra`, `Prod.instJohnstoneAlgebra`.
- `\label{def:johnstone_algebra}` (lines 595–609): `JohnstoneAlgebra`, `johnstoneTheta`,
  `johnstoneTheta1`, `johnstoneTheta2`.
- `\label{thm:J_properties}` (lines 616–665; algebraic and order properties on any
  `JohnstoneAlgebra`, while the syntactic `IsSemiAbelianTheory` and categorical
  `CategoryTheory.IsSemiAbelian` conclusions are formalized in
  `Papers/arxiv_2504_19877/SemiAbelian.lean`): `JohnstoneAlgebra.mul_one`,
  `JohnstoneAlgebra.one_mul_one`, `JohnstoneAlgebra.one_himp_one`,
  `JohnstoneAlgebra.johnstoneTheta1_self`, `JohnstoneAlgebra.johnstoneTheta2_self`,
  `JohnstoneAlgebra.johnstoneTheta_recon`, `JohnstoneAlgebra.impLe_refl`,
  `JohnstoneAlgebra.impLe_antisymm`, `JohnstoneAlgebra.impClosure_eq_of_impLe`.
- `\label{Properties of Johnstone algebras}` (lines 668–732):
  - (1) Residuation: `JohnstoneAlgebra.monotone_exchange_of_resid`,
    `JohnstoneAlgebra.impLe_trans_of_resid`, `JohnstoneAlgebra.partialOrderOfResid`,
    `JohnstoneAlgebra.mul_impLe_iff_of_resid`, `JohnstoneAlgebra.mul_assoc_of_resid`,
    `JohnstoneAlgebra.one_mul_of_resid`, `JohnstoneAlgebra.monoidOfResid`,
    `LeftLoop.groupOfResid`, `GroupAsImp.mul_resid`, `LeftLoop.exists_group_iff_resid`,
    `ResiduatedJohnstoneAlgebra`.
  - (2) Compositionality: `JohnstoneAlgebra.impLe_trans_of_comp`,
    `JohnstoneAlgebra.partialOrderOfComp`, `JohnstoneAlgebra.himp_mono_right_of_comp`,
    `JohnstoneAlgebra.monotone_himp_right_of_comp`, `GroupAsImp.compositionality`,
    `LeftLoop.mul_resid_of_comp`, `LeftLoop.groupOfComp`, `LeftLoop.exists_group_iff_comp`,
    `CompositionalJohnstoneAlgebra`.
  - (3) Residuation and compositionality (`RBJ`-algebras):
    `JohnstoneAlgebra.partialOrderOfResid_eq_partialOrderOfComp`,
    `JohnstoneAlgebra.galoisConnection_mul_himp`,
    `JohnstoneAlgebra.mul_mono_right_of_resid_comp`,
    `JohnstoneAlgebra.monotone_mul_right_of_resid_comp`, `RBJAlgebra`,
    `rbjAlgebra_permFin3_prod_heytingFin3_separating`.
  - (4) Commutativity, residuation, and compositionality (`RBCJ`-algebras):
    `JohnstoneAlgebra.imp_comm_of_comm_resid`, `JohnstoneAlgebra.modus_ponens_of_comm_resid`,
    `JohnstoneAlgebra.mul_mono_left_of_comm_resid_comp`,
    `JohnstoneAlgebra.monotone_mul_left_of_comm_resid_comp`,
    `JohnstoneAlgebra.himp_antitone_left_of_comm_resid_comp`,
    `JohnstoneAlgebra.antitone_himp_left_of_comm_resid_comp`, `RBCJAlgebra`,
    `rbcjAlgebra_int_prod_heytingFin3_separating`.

## Formalization Notes

- Introduction, line 102 (`arXiv:2504.19877v1`): in the prose remark noting that strengthening
  `θ₂(x, x) ≈ e` to `e → x ≈ x` is slight because unit-reduction in `J` can be equivalently
  replaced by two equations via substituting `y := x` in monotone division, the first replacement
  equation is printed as `θ₂(x, x) ≈ x` rather than `θ₂(x, x) ≈ e`. In every Johnstone algebra,
  `θ₂(x, x) = e` (`JohnstoneAlgebra.johnstoneTheta2_self`), so `θ₂(x, x) = x` fails on any
  nontrivial Johnstone algebra (`HeytingAsMul.not_forall_johnstoneTheta2_self_eq_self`); with
  `θ₂(x, x) = 1` and `x * 1 = x`, the equivalence holds (`johnstone_axioms_iff_theta2_mul_one`).
-/

@[expose] public section

/-! ### Johnstone Protomodular Operations and Johnstone Algebras -/

section JohnstoneProtomodularOps
variable {X Y : Type*}

/-- The ternary Johnstone protomodular operation `θ(x₀, x₁, x₂) = (x₁ ⇨ x₀) * x₂`. -/
def johnstoneTheta [Mul X] [HImp X] (x₀ x₁ x₂ : X) : X := (x₁ ⇨ x₀) * x₂

/-- Definitional unfolding of `johnstoneTheta`. -/
theorem johnstoneTheta_def [Mul X] [HImp X] (x₀ x₁ x₂ : X) :
    johnstoneTheta x₀ x₁ x₂ = (x₁ ⇨ x₀) * x₂ := rfl

/-- The first binary Johnstone protomodular operation `θ₁(x, y) = x ⇨ y`. -/
def johnstoneTheta1 [HImp X] (x y : X) : X := x ⇨ y

/-- Definitional unfolding of `johnstoneTheta1`. -/
theorem johnstoneTheta1_def [HImp X] (x y : X) : johnstoneTheta1 x y = x ⇨ y := rfl

/-- The second binary Johnstone protomodular operation `θ₂(x, y) = impClosure x y ⇨ x`, that is,
`((x ⇨ y) ⇨ y) ⇨ x`. -/
def johnstoneTheta2 [HImp X] (x y : X) : X := impClosure x y ⇨ x

/-- Definitional unfolding of `johnstoneTheta2` in terms of `impClosure`. -/
theorem johnstoneTheta2_def [HImp X] (x y : X) : johnstoneTheta2 x y = impClosure x y ⇨ x := rfl

/-- Expanded unfolding of `johnstoneTheta2` solely in terms of `⇨`. -/
theorem johnstoneTheta2_eq_himp [HImp X] (x y : X) :
    johnstoneTheta2 x y = ((x ⇨ y) ⇨ y) ⇨ x := rfl

@[simp, grind =] theorem Prod.johnstoneTheta_fst [Mul X] [HImp X] [Mul Y] [HImp Y]
    (p₀ p₁ p₂ : X × Y) : (johnstoneTheta p₀ p₁ p₂).1 = johnstoneTheta p₀.1 p₁.1 p₂.1 := rfl
@[simp, grind =] theorem Prod.johnstoneTheta_snd [Mul X] [HImp X] [Mul Y] [HImp Y]
    (p₀ p₁ p₂ : X × Y) : (johnstoneTheta p₀ p₁ p₂).2 = johnstoneTheta p₀.2 p₁.2 p₂.2 := rfl
@[simp, grind =] theorem Prod.johnstoneTheta1_fst [HImp X] [HImp Y] (p q : X × Y) :
    (johnstoneTheta1 p q).1 = johnstoneTheta1 p.1 q.1 := rfl
@[simp, grind =] theorem Prod.johnstoneTheta1_snd [HImp X] [HImp Y] (p q : X × Y) :
    (johnstoneTheta1 p q).2 = johnstoneTheta1 p.2 q.2 := rfl
@[simp, grind =] theorem Prod.johnstoneTheta2_fst [HImp X] [HImp Y] (p q : X × Y) :
    (johnstoneTheta2 p q).1 = johnstoneTheta2 p.1 q.1 := rfl
@[simp, grind =] theorem Prod.johnstoneTheta2_snd [HImp X] [HImp Y] (p q : X × Y) :
    (johnstoneTheta2 p q).2 = johnstoneTheta2 p.2 q.2 := rfl

end JohnstoneProtomodularOps

/-- A Johnstone algebra (`J`-algebra) is an algebra `(X, *, ⇨, 1)` satisfying reflexivity
`x ⇨ x = 1`, unit-reduction `1 ⇨ x = x`, and monotone division
`((x ⇨ y) ⇨ y) * (((x ⇨ y) ⇨ y) ⇨ x) = x`. -/
class JohnstoneAlgebra (X : Type*) extends Mul X, HImp X, One X where
  /-- Reflexivity: `x ⇨ x = 1`. -/
  himp_self : ∀ x : X, x ⇨ x = 1
  /-- Unit-reduction: `1 ⇨ x = x`. -/
  one_himp : ∀ x : X, 1 ⇨ x = x
  /-- Monotone division: `((x ⇨ y) ⇨ y) * (((x ⇨ y) ⇨ y) ⇨ x) = x`. -/
  monotone_div : ∀ x y : X, ((x ⇨ y) ⇨ y) * (((x ⇨ y) ⇨ y) ⇨ x) = x

attribute [simp, grind =] JohnstoneAlgebra.himp_self JohnstoneAlgebra.one_himp
  JohnstoneAlgebra.monotone_div

/-- Every left-loop is a Johnstone algebra (covering groups via `GroupAsImp` and non-associative
loops such as `LoopAsImp Loop.CommLoop6`). -/
instance (priority := 100) LeftLoop.toJohnstoneAlgebra {Q : Type*} [LeftLoop Q] :
    JohnstoneAlgebra Q where
  himp_self := LeftLoop.himp_self
  one_himp := LeftLoop.one_himp
  monotone_div x y := LeftQuasigroup.mul_himp_cancel ((x ⇨ y) ⇨ y) x

/-- Every hoop is a Johnstone algebra (covering Heyting semilattices, `HeytingAsMul`, and
non-idempotent hoops such as `NegIntHoop`). -/
instance (priority := 100) Hoop.toJohnstoneAlgebra {H : Type*} [Hoop H] : JohnstoneAlgebra H where
  himp_self := Hoop.himp_self
  one_himp := Hoop.one_himp
  monotone_div := Hoop.monotone_div

/-- Direct product of two Johnstone algebras. -/
instance Prod.instJohnstoneAlgebra {X Y : Type*} [JohnstoneAlgebra X] [JohnstoneAlgebra Y] :
    JohnstoneAlgebra (X × Y) where
  himp_self p := Prod.ext (JohnstoneAlgebra.himp_self p.1) (JohnstoneAlgebra.himp_self p.2)
  one_himp p := Prod.ext (JohnstoneAlgebra.one_himp p.1) (JohnstoneAlgebra.one_himp p.2)
  monotone_div p q := Prod.ext
    (JohnstoneAlgebra.monotone_div p.1 q.1) (JohnstoneAlgebra.monotone_div p.2 q.2)

/-! ### Algebraic, Protomodular, and Order Properties of Johnstone Algebras -/

namespace JohnstoneAlgebra
section BasicProperties
variable {X : Type*} [JohnstoneAlgebra X]

/-- Monotone division written in terms of `impClosure`:
`impClosure x y * (impClosure x y ⇨ x) = x`. -/
@[simp, grind =] theorem impClosure_mul_himp (x y : X) :
    impClosure x y * (impClosure x y ⇨ x) = x := monotone_div x y

/-- Diagonal idempotency of `impClosure` in a Johnstone algebra: `impClosure x x = x`. -/
@[simp, grind =] theorem impClosure_self (x : X) : impClosure x x = x :=
  impClosure_self_of_himp_self himp_self one_himp x

/-- The constant `1` is a right multiplicative identity in every Johnstone algebra: `x * 1 = x`. -/
@[simp, grind =] theorem mul_one (x : X) : x * 1 = x := by
  calc x * 1 = x * (x ⇨ x) := by rw [himp_self x]
    _ = (1 ⇨ x) * ((1 ⇨ x) ⇨ x) := by rw [one_himp x]
    _ = ((x ⇨ x) ⇨ x) * (((x ⇨ x) ⇨ x) ⇨ x) := by rw [himp_self x]
    _ = x := monotone_div x x

/-- Multiplicative pointedness identity `(1 : X) * 1 = 1` in any Johnstone algebra. -/
theorem one_mul_one : (1 : X) * 1 = 1 := mul_one 1

/-- Implicative pointedness identity `(1 : X) ⇨ 1 = 1` in any Johnstone algebra. -/
theorem one_himp_one : (1 : X) ⇨ 1 = 1 := himp_self 1

/-- First protomodularity identity `johnstoneTheta1 x x = 1` in a Johnstone algebra. -/
@[simp, grind =] theorem johnstoneTheta1_self (x : X) : johnstoneTheta1 x x = 1 := himp_self x

/-- Second protomodularity identity `johnstoneTheta2 x x = 1` in a Johnstone algebra. -/
@[simp, grind =] theorem johnstoneTheta2_self (x : X) : johnstoneTheta2 x x = 1 := by
  rw [johnstoneTheta2_def, impClosure_self, himp_self]

/-- Reconstruction protomodularity identity
`johnstoneTheta y (johnstoneTheta1 x y) (johnstoneTheta2 x y) = x` in a Johnstone algebra. -/
@[simp, grind =] theorem johnstoneTheta_recon (x y : X) :
    johnstoneTheta y (johnstoneTheta1 x y) (johnstoneTheta2 x y) = x := monotone_div x y

/-- Reflexivity of the implicative relation `impLe` (`x ⇨ y = 1`) in a Johnstone algebra. -/
theorem impLe_refl (x : X) : impLe x x := himp_self x

/-- Anti-symmetry of the implicative relation `impLe` in a Johnstone algebra. -/
theorem impLe_antisymm {x y : X} (hxy : impLe x y) (hyx : impLe y x) : x = y := by
  rw [impLe_iff] at hxy hyx
  calc x = ((x ⇨ y) ⇨ y) * (((x ⇨ y) ⇨ y) ⇨ x) := (monotone_div x y).symm
    _ = (1 ⇨ y) * ((1 ⇨ y) ⇨ x) := by rw [hxy]
    _ = y * (y ⇨ x) := by rw [one_himp y]
    _ = y * 1 := by rw [hyx]
    _ = y := mul_one y

/-- Semi-determination of `impLe` by `impClosure` in a Johnstone algebra: `impLe x y` implies
`impClosure x y = y`. -/
theorem impClosure_eq_of_impLe {x y : X} (h : impLe x y) : impClosure x y = y :=
  _root_.impClosure_eq_of_impLe one_himp h

end BasicProperties
end JohnstoneAlgebra

/-- Equivalence of the Johnstone algebra axioms with replacing unit-reduction `1 ⇨ x = x` by
`johnstoneTheta2 x x = 1` together with right identity `x * 1 = x`. -/
theorem johnstone_axioms_iff_theta2_mul_one {X : Type*} [Mul X] [HImp X] [One X] :
    ((∀ x : X, x ⇨ x = 1) ∧ (∀ x : X, 1 ⇨ x = x) ∧
      (∀ x y : X, impClosure x y * (impClosure x y ⇨ x) = x)) ↔
    ((∀ x : X, x ⇨ x = 1) ∧ (∀ x : X, johnstoneTheta2 x x = 1) ∧
      (∀ x : X, x * 1 = x) ∧ (∀ x y : X, impClosure x y * (impClosure x y ⇨ x) = x)) := by
  constructor
  · rintro ⟨hRefl, hUnit, hDiv⟩
    let hJ : JohnstoneAlgebra X := { himp_self := hRefl, one_himp := hUnit, monotone_div := hDiv }
    exact ⟨hRefl, @JohnstoneAlgebra.johnstoneTheta2_self X hJ, @JohnstoneAlgebra.mul_one X hJ, hDiv⟩
  · rintro ⟨hRefl, hTheta2, hMulOne, hDiv⟩
    refine ⟨hRefl, fun x ↦ ?_, hDiv⟩
    have hxx := hDiv x x
    rw [← johnstoneTheta2_def, hTheta2 x, hMulOne, impClosure_def, hRefl x] at hxx
    exact hxx

/-- Counterexample showing that the literal equation `johnstoneTheta2 x x = x` fails on the
nontrivial Johnstone algebra `HeytingAsMul Bool` (since `johnstoneTheta2 x x = 1` for all `x`). -/
theorem HeytingAsMul.not_forall_johnstoneTheta2_self_eq_self :
    ¬ ∀ x : HeytingAsMul Bool, johnstoneTheta2 x x = x := by
  intro h
  have hf := h ⟨false⟩
  rw [JohnstoneAlgebra.johnstoneTheta2_self] at hf
  exact absurd (congrArg HeytingAsMul.val hf) (by decide)

/-! ### Unbundled Properties of Enhanced Johnstone Algebras -/

namespace JohnstoneAlgebra
section EnhancedProperties
variable {X : Type*} [JohnstoneAlgebra X]

/-! #### Part 1: Residuation -/

/-- In any Johnstone algebra satisfying residuation `x ⇨ (y ⇨ z) = (y * x) ⇨ z`, the monotone
exchange identity (M-axiom) `(impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z` holds. -/
theorem monotone_exchange_of_resid
    (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z) (x y z : X) :
    (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z := by
  rw [hres, impClosure_mul_himp]

/-- Residuation implies transitivity of `impLe` in any Johnstone algebra. -/
theorem impLe_trans_of_resid (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z)
    {x y z : X} (hxy : impLe x y) (hyz : impLe y z) : impLe x z :=
  impLe_trans_of_monotone_exchange himp_self one_himp (monotone_exchange_of_resid hres) hxy hyz

/-- Partial order structure induced on a Johnstone algebra satisfying residuation, with
`x ≤ y ↔ impLe x y`. -/
@[instance_reducible]
def partialOrderOfResid (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z) : PartialOrder X where
  le := impLe
  le_refl := impLe_refl
  le_trans := fun {a b c} hab hbc ↦ impLe_trans_of_resid hres (x := a) (y := b) (z := c) hab hbc
  le_antisymm := fun {a b} hab hba ↦ impLe_antisymm (x := a) (y := b) hab hba

theorem partialOrderOfResid_le_iff (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z) {x y : X} :
    @LE.le X (partialOrderOfResid hres).toLE x y ↔ impLe x y := Iff.rfl

/-- Residuation equivalence `impLe (x * w) y ↔ impLe w (x ⇨ y)` in a Johnstone algebra satisfying
residuation. -/
theorem mul_impLe_iff_of_resid (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z) {x w y : X} :
    impLe (x * w) y ↔ impLe w (x ⇨ y) := by
  rw [impLe_iff, impLe_iff, hres]

/-- Multiplicative associativity `(x * y) * z = x * (y * z)` in any Johnstone algebra satisfying
residuation, proved via the Yoneda-style characterization of upper bounds under `impLe`. -/
theorem mul_assoc_of_resid (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z) (x y z : X) :
    (x * y) * z = x * (y * z) := by
  have hyoneda : ∀ w : X, impLe ((x * y) * z) w ↔ impLe (x * (y * z)) w := fun w ↦ by
    calc impLe ((x * y) * z) w
        ↔ impLe z ((x * y) ⇨ w) := mul_impLe_iff_of_resid hres
      _ ↔ impLe z (y ⇨ (x ⇨ w)) := by rw [hres y x w]
      _ ↔ impLe (y * z) (x ⇨ w) := (mul_impLe_iff_of_resid hres).symm
      _ ↔ impLe (x * (y * z)) w := (mul_impLe_iff_of_resid hres).symm
  exact impLe_antisymm
    ((hyoneda (x * (y * z))).mpr (impLe_refl (x * (y * z))))
    ((hyoneda ((x * y) * z)).mp (impLe_refl ((x * y) * z)))

/-- Left identity `1 * x = x` in any Johnstone algebra satisfying residuation. -/
theorem one_mul_of_resid (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z) (x : X) : 1 * x = x := by
  have hyoneda : ∀ w : X, impLe (1 * x) w ↔ impLe x w := fun w ↦ by
    rw [mul_impLe_iff_of_resid hres, one_himp]
  exact impLe_antisymm
    ((hyoneda x).mpr (impLe_refl x))
    ((hyoneda (1 * x)).mp (impLe_refl (1 * x)))

/-- Monoid structure on any Johnstone algebra satisfying residuation, extending its underlying
multiplication and identity `1`. -/
@[instance_reducible]
def monoidOfResid (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z) : Monoid X where
  mul_assoc := mul_assoc_of_resid hres
  one_mul := one_mul_of_resid hres
  mul_one := mul_one

@[simp] theorem monoidOfResid_toMul (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z) :
    (monoidOfResid hres).toMul = ‹JohnstoneAlgebra X›.toMul := rfl
@[simp] theorem monoidOfResid_toOne (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z) :
    (monoidOfResid hres).toOne = ‹JohnstoneAlgebra X›.toOne := rfl

/-! #### Part 2: Compositionality -/

/-- Compositionality `(x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1` implies transitivity of `impLe` in any
Johnstone algebra. -/
theorem impLe_trans_of_comp (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1)
    {x y z : X} (hxy : impLe x y) (hyz : impLe y z) : impLe x z := by
  rw [impLe_iff] at hxy hyz ⊢
  have h := hcomp y z x
  rwa [hyz, one_himp, hxy, one_himp] at h

/-- Partial order structure induced on a Johnstone algebra satisfying compositionality, with
`x ≤ y ↔ impLe x y`. -/
@[instance_reducible]
def partialOrderOfComp
    (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) : PartialOrder X where
  le := impLe
  le_refl := impLe_refl
  le_trans := fun {a b c} hab hbc ↦ impLe_trans_of_comp hcomp (x := a) (y := b) (z := c) hab hbc
  le_antisymm := fun {a b} hab hba ↦ impLe_antisymm (x := a) (y := b) hab hba

theorem partialOrderOfComp_le_iff
    (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) {x y : X} :
    @LE.le X (partialOrderOfComp hcomp).toLE x y ↔ impLe x y := Iff.rfl

/-- Right monotonicity of implication with respect to `impLe` in any Johnstone algebra satisfying
compositionality. -/
theorem himp_mono_right_of_comp (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1)
    (x : X) {y z : X} (hyz : impLe y z) : impLe (x ⇨ y) (x ⇨ z) := by
  rw [impLe_iff] at hyz ⊢
  have h := hcomp y z x
  rwa [hyz, one_himp] at h

/-- Order-theoretic monotonicity of `(x ⇨ ·)` with respect to `partialOrderOfComp` in a
compositional Johnstone algebra. -/
theorem monotone_himp_right_of_comp
    (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) (x : X) :
    @Monotone X X (partialOrderOfComp hcomp).toPreorder
      (partialOrderOfComp hcomp).toPreorder (x ⇨ ·) :=
  fun {a b} hab ↦ himp_mono_right_of_comp hcomp x (y := a) (z := b) hab

/-! #### Part 3: Residuation and Compositionality (`RBJ`) -/

/-- When a Johnstone algebra satisfies both residuation and compositionality, the induced partial
orders `partialOrderOfResid` and `partialOrderOfComp` coincide. -/
theorem partialOrderOfResid_eq_partialOrderOfComp
    (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z)
    (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) :
    partialOrderOfResid hres = partialOrderOfComp hcomp := rfl

/-- In a Johnstone algebra satisfying residuation and compositionality, left multiplication
`(x * ·)` and left implication `(x ⇨ ·)` form a Galois connection for every `x : X`. -/
theorem galoisConnection_mul_himp
    (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z)
    (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) (x : X) :
    @GaloisConnection X X (partialOrderOfComp hcomp).toPreorder
      (partialOrderOfComp hcomp).toPreorder (x * ·) (x ⇨ ·) :=
  fun w y ↦ mul_impLe_iff_of_resid hres (x := x) (w := w) (y := y)

/-- Order-theoretic monotonicity of `(x * ·)` with respect to `partialOrderOfComp` in a Johnstone
algebra satisfying residuation and compositionality. -/
theorem monotone_mul_right_of_resid_comp
    (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z)
    (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) (x : X) :
    @Monotone X X (partialOrderOfComp hcomp).toPreorder
      (partialOrderOfComp hcomp).toPreorder (x * ·) :=
  @GaloisConnection.monotone_l X X
    (partialOrderOfComp hcomp).toPreorder (partialOrderOfComp hcomp).toPreorder
    (x ⇨ ·) (x * ·) (galoisConnection_mul_himp hres hcomp x)

/-- Right monotonicity of multiplication with respect to `impLe` in a Johnstone algebra satisfying
residuation and compositionality. -/
theorem mul_mono_right_of_resid_comp
    (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z)
    (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1)
    (x : X) {y z : X} (hyz : impLe y z) : impLe (x * y) (x * z) :=
  monotone_mul_right_of_resid_comp hres hcomp x hyz

/-! #### Part 4: Commutativity, Residuation, and Compositionality (`RBCJ`) -/

/-- Commutativity of multiplication together with residuation implies implicative commutativity
(C-axiom) `x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)` in any Johnstone algebra. -/
theorem imp_comm_of_comm_resid (hcomm : ∀ x y : X, x * y = y * x)
    (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z) (x y z : X) :
    x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) := by
  rw [hres, hcomm y x, ← hres]

/-- Commutativity of multiplication together with residuation implies modus ponens
`x ⇨ impClosure x y = 1` in any Johnstone algebra. -/
theorem modus_ponens_of_comm_resid (hcomm : ∀ x y : X, x * y = y * x)
    (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z) (x y : X) :
    x ⇨ impClosure x y = 1 :=
  modus_ponens_of_imp_comm himp_self (imp_comm_of_comm_resid hcomm hres) x y

/-- Left monotonicity of multiplication with respect to `impLe` in a commutative Johnstone algebra
satisfying residuation and compositionality. -/
theorem mul_mono_left_of_comm_resid_comp (hcomm : ∀ x y : X, x * y = y * x)
    (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z)
    (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1)
    {x y : X} (z : X) (hxy : impLe x y) : impLe (x * z) (y * z) := by
  rw [hcomm x z, hcomm y z]
  exact mul_mono_right_of_resid_comp hres hcomp z hxy

/-- Order-theoretic monotonicity of `(· * z)` with respect to `partialOrderOfComp` in a commutative
Johnstone algebra satisfying residuation and compositionality. -/
theorem monotone_mul_left_of_comm_resid_comp (hcomm : ∀ x y : X, x * y = y * x)
    (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z)
    (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) (z : X) :
    @Monotone X X (partialOrderOfComp hcomp).toPreorder
      (partialOrderOfComp hcomp).toPreorder (· * z) :=
  fun {a b} hab ↦ mul_mono_left_of_comm_resid_comp hcomm hres hcomp z (x := a) (y := b) hab

/-- Left antitonicity of implication with respect to `impLe` in a commutative Johnstone algebra
satisfying residuation and compositionality. -/
theorem himp_antitone_left_of_comm_resid_comp (hcomm : ∀ x y : X, x * y = y * x)
    (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z)
    (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1)
    {x y : X} (z : X) (hxy : impLe x y) : impLe (y ⇨ z) (x ⇨ z) :=
  impLe_antitone_left_of_monotone_exchange himp_self one_himp
    (himp_mono_right_of_comp hcomp) (imp_comm_of_comm_resid hcomm hres) z hxy

/-- Order-theoretic antitonicity of `(· ⇨ z)` with respect to `partialOrderOfComp` in a commutative
Johnstone algebra satisfying residuation and compositionality. -/
theorem antitone_himp_left_of_comm_resid_comp (hcomm : ∀ x y : X, x * y = y * x)
    (hres : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z)
    (hcomp : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) (z : X) :
    @Antitone X X (partialOrderOfComp hcomp).toPreorder
      (partialOrderOfComp hcomp).toPreorder (· ⇨ z) :=
  fun {a b} hab ↦ himp_antitone_left_of_comm_resid_comp hcomm hres hcomp z (x := a) (y := b) hab

end EnhancedProperties
end JohnstoneAlgebra

/-! ### Characterizations of Groups Among Left-Loops via Residuation and Compositionality -/

/-- Every group equipped with left division `x ⇨ y = x⁻¹ * y` via `GroupAsImp` satisfies
residuation `x ⇨ (y ⇨ z) = (y * x) ⇨ z`. -/
theorem GroupAsImp.mul_resid {G : Type*} [Group G] (x y z : GroupAsImp G) :
    x ⇨ (y ⇨ z) = (y * x) ⇨ z :=
  GroupAsImp.ext <| by simp only [GroupAsImp.val_himp, GroupAsImp.val_mul, mul_inv_rev, mul_assoc]

/-- Every group equipped with left division `x ⇨ y = x⁻¹ * y` via `GroupAsImp` satisfies
compositionality `(x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1`. -/
theorem GroupAsImp.compositionality {G : Type*} [Group G] (x y z : GroupAsImp G) :
    (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1 :=
  GroupAsImp.ext <| by
    simp only [GroupAsImp.val_himp, GroupAsImp.val_one, mul_inv_rev, inv_inv]
    have hzx : x.val⁻¹ * z.val * (z.val⁻¹ * y.val) = x.val⁻¹ * y.val := by
      rw [mul_assoc, mul_inv_cancel_left]
    rw [hzx, mul_assoc, mul_inv_cancel_left, inv_mul_cancel]

namespace LeftLoop
variable {Q : Type*} [LeftLoop Q]

/-- Every left-loop satisfying residuation `x ⇨ (y ⇨ z) = (y * x) ⇨ z` forms a `Group` sharing the
underlying multiplication and identity, with inverse `x⁻¹ = x ⇨ 1`. -/
@[instance_reducible]
def groupOfResid (hres : ∀ x y z : Q, x ⇨ (y ⇨ z) = (y * x) ⇨ z) : Group Q :=
  groupOfMulAssoc (JohnstoneAlgebra.mul_assoc_of_resid hres)

@[simp] theorem groupOfResid_inv (hres : ∀ x y z : Q, x ⇨ (y ⇨ z) = (y * x) ⇨ z) (x : Q) :
    @Inv.inv Q (groupOfResid hres).toInv x = x ⇨ 1 := rfl

private theorem mul_resid_of_mul_assoc
    (hAssoc : ∀ x y z : Q, (x * y) * z = x * (y * z)) (x y z : Q) :
    x ⇨ (y ⇨ z) = (y * x) ⇨ z := by
  apply mul_left_cancel (x := y * x)
  rw [hAssoc, LeftQuasigroup.mul_himp_cancel, LeftQuasigroup.mul_himp_cancel,
    LeftQuasigroup.mul_himp_cancel]
private theorem mul_assoc_of_group_eq_mul (grp : Group Q) (hMul : grp.toMul = ‹LeftLoop Q›.toMul)
    (a b c : Q) : (a * b) * c = a * (b * c) := by
  let mulG : Mul Q := grp.toMul
  have hMulG : mulG = ‹LeftLoop Q›.toMul := hMul
  have h := @Semigroup.mul_assoc Q grp.toSemigroup a b c
  change @HMul.hMul Q Q Q (@instHMul Q mulG) (@HMul.hMul Q Q Q (@instHMul Q mulG) a b) c =
    @HMul.hMul Q Q Q (@instHMul Q mulG) a (@HMul.hMul Q Q Q (@instHMul Q mulG) b c) at h
  rwa [hMulG] at h

/-- A left-loop arises from a `Group` structure sharing its `*` and `1` with `x ⇨ y = x⁻¹ * y` if
and only if it satisfies residuation `x ⇨ (y ⇨ z) = (y * x) ⇨ z`. -/
theorem exists_group_iff_resid :
    (∃ grp : Group Q, grp.toMul = ‹LeftLoop Q›.toMul ∧ grp.toOne = ‹LeftLoop Q›.toOne ∧
      ∀ x y : Q, x ⇨ y = @Inv.inv Q grp.toInv x * y) ↔
      ∀ x y z : Q, x ⇨ (y ⇨ z) = (y * x) ⇨ z :=
  ⟨fun ⟨grp, hRest⟩ ↦ mul_resid_of_mul_assoc (mul_assoc_of_group_eq_mul grp hRest.1),
   fun hres ↦ ⟨groupOfResid hres, rfl, rfl,
     himp_eq_inv_mul_of_mul_assoc (JohnstoneAlgebra.mul_assoc_of_resid hres)⟩⟩

/-- Every left-loop satisfying compositionality `(x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1` also satisfies
residuation `x ⇨ (y ⇨ z) = (y * x) ⇨ z`. -/
theorem mul_resid_of_comp
    (hcomp : ∀ x y z : Q, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) (x y z : Q) :
    x ⇨ (y ⇨ z) = (y * x) ⇨ z := by
  have heq : (y * x) ⇨ z = (y ⇨ (y * x)) ⇨ (y ⇨ z) := himp_eq_one_iff.mp (hcomp (y * x) z y)
  rw [LeftQuasigroup.himp_mul_cancel] at heq; exact heq.symm

/-- Every left-loop satisfying compositionality forms a `Group` sharing the underlying
multiplication and identity, with inverse `x⁻¹ = x ⇨ 1`. -/
@[instance_reducible] def groupOfComp
    (hcomp : ∀ x y z : Q, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) : Group Q :=
  groupOfResid (mul_resid_of_comp hcomp)
@[simp] theorem groupOfComp_inv (hcomp : ∀ x y z : Q, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) (x : Q) :
    @Inv.inv Q (groupOfComp hcomp).toInv x = x ⇨ 1 := rfl

private theorem compositionality_of_mul_assoc
    (hAssoc : ∀ x y z : Q, (x * y) * z = x * (y * z)) (x y z : Q) :
    (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1 := by
  have hzy : z ⇨ y = (z ⇨ x) * (x ⇨ y) := by
    apply LeftQuasigroup.himp_eq_iff.mpr
    rw [← hAssoc, LeftQuasigroup.mul_himp_cancel, LeftQuasigroup.mul_himp_cancel]
  rw [hzy, LeftQuasigroup.himp_mul_cancel, himp_self]

/-- A left-loop arises from a `Group` structure sharing its `*` and `1` with `x ⇨ y = x⁻¹ * y` if
and only if it satisfies compositionality `(x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1`. -/
theorem exists_group_iff_comp :
    (∃ grp : Group Q, grp.toMul = ‹LeftLoop Q›.toMul ∧ grp.toOne = ‹LeftLoop Q›.toOne ∧
      ∀ x y : Q, x ⇨ y = @Inv.inv Q grp.toInv x * y) ↔
      ∀ x y z : Q, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1 :=
  ⟨fun ⟨grp, hRest⟩ ↦ compositionality_of_mul_assoc (mul_assoc_of_group_eq_mul grp hRest.1),
   fun hcomp ↦ ⟨groupOfComp hcomp, rfl, rfl,
     himp_eq_inv_mul_of_mul_assoc (JohnstoneAlgebra.mul_assoc_of_resid (mul_resid_of_comp hcomp))⟩⟩
end LeftLoop

/-! ### Bundled Extension Classes (`RJ`, `BJ`, `RBJ`, `RBCJ`) and Canonical Instances -/

/-- A residuated Johnstone algebra (`RJ`-algebra) is a Johnstone algebra satisfying the residuation
identity `x ⇨ (y ⇨ z) = (y * x) ⇨ z`. -/
class ResiduatedJohnstoneAlgebra (X : Type*) extends JohnstoneAlgebra X where
  /-- Residuation: `x ⇨ (y ⇨ z) = (y * x) ⇨ z`. -/
  mul_resid : ∀ x y z : X, x ⇨ (y ⇨ z) = (y * x) ⇨ z

namespace ResiduatedJohnstoneAlgebra
variable {X : Type*} [ResiduatedJohnstoneAlgebra X]

/-- Monotone exchange (M-axiom) in a residuated Johnstone algebra. -/
theorem monotone_exchange (x y z : X) :
    (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z :=
  JohnstoneAlgebra.monotone_exchange_of_resid mul_resid x y z

variable (X) in
/-- Canonical partial order on a residuated Johnstone algebra given by `x ≤ y ↔ impLe x y`. -/
@[instance_reducible] def toPartialOrder : PartialOrder X :=
  JohnstoneAlgebra.partialOrderOfResid mul_resid
theorem toPartialOrder_le_iff {x y : X} :
    @LE.le X (toPartialOrder X).toLE x y ↔ impLe x y := Iff.rfl

variable (X) in
/-- Canonical monoid structure on a residuated Johnstone algebra extending its `*` and `1`. -/
@[instance_reducible] def toMonoid : Monoid X := JohnstoneAlgebra.monoidOfResid mul_resid
@[simp] theorem toMonoid_toMul : (toMonoid X).toMul = ‹ResiduatedJohnstoneAlgebra X›.toMul := rfl
@[simp] theorem toMonoid_toOne : (toMonoid X).toOne = ‹ResiduatedJohnstoneAlgebra X›.toOne := rfl
end ResiduatedJohnstoneAlgebra

/-- Direct product of two residuated Johnstone algebras. -/
instance Prod.instResiduatedJohnstoneAlgebra {X Y : Type*}
    [ResiduatedJohnstoneAlgebra X] [ResiduatedJohnstoneAlgebra Y] :
    ResiduatedJohnstoneAlgebra (X × Y) where
  mul_resid p q r := Prod.ext
    (ResiduatedJohnstoneAlgebra.mul_resid p.1 q.1 r.1)
    (ResiduatedJohnstoneAlgebra.mul_resid p.2 q.2 r.2)

/-- A compositional Johnstone algebra (`BJ`-algebra) is a Johnstone algebra satisfying the
compositionality identity (B-axiom) `(x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1`. -/
class CompositionalJohnstoneAlgebra (X : Type*) extends JohnstoneAlgebra X where
  /-- Compositionality (B-axiom): `(x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1`. -/
  compositionality : ∀ x y z : X, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1

namespace CompositionalJohnstoneAlgebra
variable {X : Type*} [CompositionalJohnstoneAlgebra X]
variable (X) in
/-- Canonical partial order on a compositional Johnstone algebra given by `x ≤ y ↔ impLe x y`. -/
@[instance_reducible] def toPartialOrder : PartialOrder X :=
  JohnstoneAlgebra.partialOrderOfComp compositionality
theorem toPartialOrder_le_iff {x y : X} :
    @LE.le X (toPartialOrder X).toLE x y ↔ impLe x y := Iff.rfl

/-- Right monotonicity of implication with respect to `impLe` in a compositional Johnstone
algebra. -/
theorem himp_mono_right (x : X) {y z : X} (hyz : impLe y z) : impLe (x ⇨ y) (x ⇨ z) :=
  JohnstoneAlgebra.himp_mono_right_of_comp compositionality x hyz
end CompositionalJohnstoneAlgebra

/-- Direct product of two compositional Johnstone algebras. -/
instance Prod.instCompositionalJohnstoneAlgebra {X Y : Type*}
    [CompositionalJohnstoneAlgebra X] [CompositionalJohnstoneAlgebra Y] :
    CompositionalJohnstoneAlgebra (X × Y) where
  compositionality p q r := Prod.ext
    (CompositionalJohnstoneAlgebra.compositionality p.1 q.1 r.1)
    (CompositionalJohnstoneAlgebra.compositionality p.2 q.2 r.2)

/-- An `RBJ`-algebra is a Johnstone algebra satisfying both residuation and compositionality. -/
class RBJAlgebra (X : Type*)
    extends ResiduatedJohnstoneAlgebra X, CompositionalJohnstoneAlgebra X

namespace RBJAlgebra
variable {X : Type*} [RBJAlgebra X]
/-- Galois connection `(x * ·) ⊣ (x ⇨ ·)` with respect to
`CompositionalJohnstoneAlgebra.toPartialOrder` in any `RBJAlgebra`. -/
theorem galoisConnection_mul_himp (x : X) :
    @GaloisConnection X X (CompositionalJohnstoneAlgebra.toPartialOrder X).toPreorder
      (CompositionalJohnstoneAlgebra.toPartialOrder X).toPreorder (x * ·) (x ⇨ ·) :=
  JohnstoneAlgebra.galoisConnection_mul_himp
    ResiduatedJohnstoneAlgebra.mul_resid CompositionalJohnstoneAlgebra.compositionality x

/-- Right monotonicity of multiplication with respect to `impLe` in any `RBJAlgebra`. -/
theorem mul_mono_right (x : X) {y z : X} (hyz : impLe y z) : impLe (x * y) (x * z) :=
  JohnstoneAlgebra.mul_mono_right_of_resid_comp
    ResiduatedJohnstoneAlgebra.mul_resid CompositionalJohnstoneAlgebra.compositionality x hyz
end RBJAlgebra

/-- Every group equipped with `x ⇨ y = x⁻¹ * y` via `GroupAsImp` is an `RBJAlgebra`. -/
instance GroupAsImp.instRBJAlgebra {G : Type*} [Group G] : RBJAlgebra (GroupAsImp G) where
  mul_resid := GroupAsImp.mul_resid
  compositionality := GroupAsImp.compositionality

/-- Direct product of two `RBJ`-algebras. -/
instance Prod.instRBJAlgebra {X Y : Type*} [RBJAlgebra X] [RBJAlgebra Y] : RBJAlgebra (X × Y) where
  toResiduatedJohnstoneAlgebra := Prod.instResiduatedJohnstoneAlgebra
  compositionality := CompositionalJohnstoneAlgebra.compositionality

/-- An `RBCJ`-algebra is a commutative `RBJ`-algebra, generalizing both commutative groups and
hoops. -/
class RBCJAlgebra (X : Type*) extends RBJAlgebra X where
  /-- Multiplicative commutativity: `x * y = y * x`. -/
  mul_comm : ∀ x y : X, x * y = y * x

namespace RBCJAlgebra
variable {X : Type*} [RBCJAlgebra X]
variable (X) in
/-- Canonical commutative monoid structure on an `RBCJAlgebra` extending its `*` and `1`. -/
@[instance_reducible] def toCommMonoid : CommMonoid X :=
  { ResiduatedJohnstoneAlgebra.toMonoid X with mul_comm := mul_comm }
@[simp] theorem toCommMonoid_toMul : (toCommMonoid X).toMul = ‹RBCJAlgebra X›.toMul := rfl
@[simp] theorem toCommMonoid_toOne : (toCommMonoid X).toOne = ‹RBCJAlgebra X›.toOne := rfl

/-- Implicative commutativity (C-axiom) `x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)` in any `RBCJAlgebra`. -/
theorem imp_comm (x y z : X) : x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) :=
  JohnstoneAlgebra.imp_comm_of_comm_resid mul_comm ResiduatedJohnstoneAlgebra.mul_resid x y z

/-- Modus ponens `x ⇨ impClosure x y = 1` in any `RBCJAlgebra`. -/
@[simp, grind =] theorem modus_ponens (x y : X) : x ⇨ impClosure x y = 1 :=
  JohnstoneAlgebra.modus_ponens_of_comm_resid mul_comm ResiduatedJohnstoneAlgebra.mul_resid x y

/-- Left monotonicity of multiplication with respect to `impLe` in any `RBCJAlgebra`. -/
theorem mul_mono_left {x y : X} (z : X) (hxy : impLe x y) : impLe (x * z) (y * z) :=
  JohnstoneAlgebra.mul_mono_left_of_comm_resid_comp mul_comm
    ResiduatedJohnstoneAlgebra.mul_resid CompositionalJohnstoneAlgebra.compositionality z hxy

/-- Left antitonicity of implication with respect to `impLe` in any `RBCJAlgebra`. -/
theorem himp_antitone_left {x y : X} (z : X) (hxy : impLe x y) : impLe (y ⇨ z) (x ⇨ z) :=
  JohnstoneAlgebra.himp_antitone_left_of_comm_resid_comp mul_comm
    ResiduatedJohnstoneAlgebra.mul_resid CompositionalJohnstoneAlgebra.compositionality z hxy

variable (X) in
/-- Every `RBCJAlgebra` induces an `MBCAlgebra` on its underlying `(⇨, 1)` reduct. -/
@[instance_reducible] def toMBCAlgebra : MBCAlgebra X where
  himp_self := JohnstoneAlgebra.himp_self
  one_himp := JohnstoneAlgebra.one_himp
  imp_antisymm hab hba := JohnstoneAlgebra.impLe_antisymm hab hba
  imp_mono_right x {y z} hyz :=
    CompositionalJohnstoneAlgebra.himp_mono_right x (y := y) (z := z) hyz
  imp_comm := imp_comm
  monotone_exchange := ResiduatedJohnstoneAlgebra.monotone_exchange
  compositionality := CompositionalJohnstoneAlgebra.compositionality
end RBCJAlgebra

/-- Every commutative group equipped with `x ⇨ y = x⁻¹ * y` via `GroupAsImp` is an `RBCJAlgebra`. -/
instance GroupAsImp.instRBCJAlgebra {G : Type*} [CommGroup G] : RBCJAlgebra (GroupAsImp G) where
  toRBJAlgebra := GroupAsImp.instRBJAlgebra
  mul_comm := mul_comm

/-- Every hoop is an `RBCJAlgebra` (covering Heyting semilattices, `HeytingAsMul`, and
`NegIntHoop`). -/
instance (priority := 100) Hoop.toRBCJAlgebra {H : Type*} [Hoop H] : RBCJAlgebra H where
  toJohnstoneAlgebra := Hoop.toJohnstoneAlgebra
  mul_resid := Hoop.mul_resid
  compositionality := Hoop.compositionality
  mul_comm := mul_comm

/-- Direct product of two `RBCJ`-algebras. -/
instance Prod.instRBCJAlgebra {X Y : Type*} [RBCJAlgebra X] [RBCJAlgebra Y] :
    RBCJAlgebra (X × Y) where
  toRBJAlgebra := Prod.instRBJAlgebra
  mul_comm p q := Prod.ext (RBCJAlgebra.mul_comm p.1 q.1) (RBCJAlgebra.mul_comm p.2 q.2)

/-! ### Non-Degenerate Intended-Domain Separation Witnesses -/

/-- `LoopAsImp Loop.CommLoop6` is a nontrivial Johnstone algebra that fails both residuation and
compositionality, separating `JohnstoneAlgebra` from `ResiduatedJohnstoneAlgebra` and
`CompositionalJohnstoneAlgebra`. -/
theorem LoopAsImp.not_resid_and_not_comp_commLoop6 :
    Nontrivial (LoopAsImp Loop.CommLoop6) ∧
    Nonempty (JohnstoneAlgebra (LoopAsImp Loop.CommLoop6)) ∧
    (¬ ∀ x y z : LoopAsImp Loop.CommLoop6, x ⇨ (y ⇨ z) = (y * x) ⇨ z) ∧
    (¬ ∀ x y z : LoopAsImp Loop.CommLoop6, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) := by
  refine ⟨inferInstance, ⟨inferInstance⟩, ?_, ?_⟩
  · intro hres
    exact LoopAsImp.not_mul_assoc_commLoop6 (JohnstoneAlgebra.mul_assoc_of_resid hres)
  · intro hcomp
    exact LoopAsImp.not_mul_assoc_commLoop6
      (JohnstoneAlgebra.mul_assoc_of_resid (LeftLoop.mul_resid_of_comp hcomp))

/-- `GroupAsImp (Equiv.Perm (Fin 3)) × HeytingAsMul (Fin 3)` is a non-commutative `RBJAlgebra` with
a non-discrete order `impLe` and a non-top identity `1`, separating `RBJAlgebra` from `RBCJAlgebra`,
from left-loops and groups, and from hoops. -/
theorem rbjAlgebra_permFin3_prod_heytingFin3_separating :
    Nonempty (RBJAlgebra (GroupAsImp (Equiv.Perm (Fin 3)) × HeytingAsMul (Fin 3))) ∧
    (∃ a b : GroupAsImp (Equiv.Perm (Fin 3)) × HeytingAsMul (Fin 3), a * b ≠ b * a) ∧
    (∃ a b : GroupAsImp (Equiv.Perm (Fin 3)) × HeytingAsMul (Fin 3), impLe a b ∧ a ≠ b) ∧
    (∃ a : GroupAsImp (Equiv.Perm (Fin 3)) × HeytingAsMul (Fin 3), a ⇨ 1 ≠ 1) := by
  refine ⟨⟨inferInstance⟩, ?_, ?_, ?_⟩
  · refine ⟨(⟨Equiv.swap (0 : Fin 3) 1⟩, 1), (⟨Equiv.swap (1 : Fin 3) 2⟩, 1), fun h ↦ ?_⟩
    have h0 := congrArg (fun p ↦ p.1.val (0 : Fin 3)) h; revert h0; decide
  · refine ⟨(1, ⟨0⟩), (1, ⟨1⟩), ?_, fun h ↦ ?_⟩
    · rw [Prod.impLe_iff, HeytingAsMul.impLe_iff_le]
      exact ⟨JohnstoneAlgebra.impLe_refl 1, by decide⟩
    · exact absurd (congrArg (fun p ↦ p.2.val) h) (by decide)
  · refine ⟨(⟨Equiv.swap (0 : Fin 3) 1⟩, 1), fun h ↦ ?_⟩
    have h0 := congrArg (fun p ↦ p.1.val (0 : Fin 3)) h; revert h0; decide

/-- `GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3)` is an `RBCJAlgebra` with a non-discrete
order `impLe`, non-idempotent multiplication, and failure of unit-absorption `a ⇨ 1 = 1`,
separating `RBCJAlgebra` simultaneously from left-loops/groups, pointed semilattices, and hoops. -/
theorem rbcjAlgebra_int_prod_heytingFin3_separating :
    Nonempty (RBCJAlgebra (GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3))) ∧
    (∃ a b : GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3), impLe a b ∧ a ≠ b) ∧
    (∃ a : GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3), a * a ≠ a) ∧
    (∃ a : GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3), a ⇨ 1 ≠ 1) := by
  refine ⟨⟨inferInstance⟩, ?_, ?_, ?_⟩
  · refine ⟨(1, ⟨0⟩), (1, ⟨1⟩), ?_, fun h ↦ ?_⟩
    · rw [Prod.impLe_iff, HeytingAsMul.impLe_iff_le]
      exact ⟨JohnstoneAlgebra.impLe_refl 1, by decide⟩
    · exact absurd (congrArg (fun p ↦ p.2.val) h) (by decide)
  · refine ⟨(⟨Multiplicative.ofAdd 1⟩, 1), fun h ↦ ?_⟩
    have hval := congrArg (fun p ↦ Multiplicative.toAdd p.1.val) h; revert hval; decide
  · obtain ⟨x, hx⟩ := GroupAsImp.exists_himp_one_ne_one_int
    exact ⟨(x, 1), fun h ↦ hx (congrArg Prod.fst h)⟩

end
