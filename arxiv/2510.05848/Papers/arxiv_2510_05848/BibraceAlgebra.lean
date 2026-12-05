module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Civino and Valerio Fedele,
   "Classification of small binary bibraces via bilinear maps", arXiv:2510.05848 (v1),
   https://arxiv.org/abs/2510.05848v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Binary Bibraces, Dual Normalisation, and Binary Alternating Algebras

This module develops the foundational algebraic theory of binary bibraces and binary alternating
algebras over $\mathbb{F}_2$ (`ZMod 2`), together with their group-theoretic dual normalisation
characterisation and their structure-preserving bijection:

1. **Binary bibraces (`BinaryBibraceOp`, `BinaryBibraceEquiv`)**: On an $\mathbb{F}_2$-vector space
   $(R, +)$, a binary bibrace equips $R$ with a second elementary abelian $2$-group operation
   $\circ$ satisfying the biskew brace identities $(x + y) \circ z = x \circ z + z + y \circ z$ and
   $x \circ y + z = ((x + z) \circ z) \circ (y + z)$. We prove that the neutral element of
   $(R, \circ)$ coincides with $0$, endow `BinaryBibraceOp.CircSpace` with its induced
   $\mathbb{F}_2$-vector space structure, define `BinaryBibraceOp.trivial`, and construct bundled
   isomorphisms `BinaryBibraceEquiv`.
2. **Dual normalisation (`BinaryBibrace.biskew_identities_iff_dual_normalisation`)**: For any
   elementary abelian $2$-group operation $\circ$ on $R$ sharing neutral element $0$ with $(R, +)$,
   the biskew brace identities hold if and only if the right $\circ$-translation subgroup
   $T_\circ(R) \le \mathrm{Perm}(R)$ normalises $T_+(R)$ and vice versa.
3. **Binary alternating algebras (`IsBinaryAlternatingAlgebra`, `BinaryAlternatingAlgebra`)**: A
   non-unital ring $R$ with `Module (ZMod 2) R` is a binary alternating algebra if $x \cdot x = 0$
   and $(x \cdot y) \cdot z = 0$. We prove automatic $\mathbb{F}_2$-bilinearity, commutativity
   $x \cdot y = y \cdot x$, right class-two nilpotency $x \cdot (y \cdot z) = 0$, the inclusion
   $R^2 \le \mathrm{Ann}(R)$ between `BinaryAlternatingAlgebra.squareSubspace` and
   `BinaryAlternatingAlgebra.annihilator`, and full `RingEquiv` invariance of scalar multiplication,
   `IsBinaryAlternatingAlgebra`, $\mathrm{Ann}(R)$, and $R^2$ (including their `finrank`s).
4. **Bijection between binary bibraces and binary alternating algebras
   (`BinaryBibraceOp.equivAlternatingAlgebraOp`)**: Bundling binary alternating algebra products on
   $R$ via `BinaryAlternatingAlgebraOp` (with ring carrier `BinaryAlternatingAlgebraOp.AlgSpace`),
   $x \cdot y = x + y + x \circ y$ and $x \circ y = x + y + x \cdot y$ establish a canonical
   equivalence `BinaryBibraceOp R ≃ BinaryAlternatingAlgebraOp R` identifying bibrace isomorphisms
   with ring isomorphisms of the associated algebras, witnessed nontrivially in dimension $3$ by
   `BinaryBibrace.nontrivialFin3Bibrace`.

## Main declarations

- `BinaryBibrace.add_self_eq_zero_of_zmod_two`, `BinaryBibrace.neg_eq_self_of_zmod_two`:
  characteristic-$2$ vector space identities $x + x = 0$ and $-x = x$.
- `BinaryBibraceOp`, `BinaryBibraceOp.ident_eq_zero`, `BinaryBibraceOp.CircSpace`,
  `BinaryBibraceOp.trivial`, `BinaryBibraceEquiv`: binary bibrace operations, circle vector space,
  trivial structure, and bundled bibrace isomorphisms.
- `BinaryBibrace.addTranslationPerm`, `BinaryBibrace.addTranslationSubgroup`,
  `BinaryBibrace.circTranslationPerm`, `BinaryBibrace.circTranslationSubgroup`,
  `BinaryBibrace.biskew_identities_iff_dual_normalisation`: translation subgroups $T_+(R)$ and
  $T_\circ(R)$ in $\mathrm{Perm}(R)$ and the dual normalisation theorem.
- `IsBinaryAlternatingAlgebra`, `BinaryAlternatingAlgebra.smul_mul_eq`,
  `BinaryAlternatingAlgebra.mul_smul_eq`,
  `BinaryAlternatingAlgebra.mul_comm_of_isBinaryAlternatingAlgebra`,
  `BinaryAlternatingAlgebra.mul_mul_zero_right`: binary alternating algebra typeclass and
  derived identities.
- `BinaryAlternatingAlgebra.annihilator`, `BinaryAlternatingAlgebra.squareSubspace`,
  `BinaryAlternatingAlgebra.squareSubspace_le_annihilator`,
  `BinaryAlternatingAlgebra.toZModTwoLinearEquiv`,
  `BinaryAlternatingAlgebra.isBinaryAlternatingAlgebra_iff_of_ringEquiv`,
  `BinaryAlternatingAlgebra.finrank_annihilator_eq_of_ringEquiv`,
  `BinaryAlternatingAlgebra.finrank_squareSubspace_eq_of_ringEquiv`: annihilator $\mathrm{Ann}(R)$,
  square subspace $R^2$, $R^2 \le \mathrm{Ann}(R)$, and isomorphism invariance.
- `BinaryAlternatingAlgebraOp`, `BinaryAlternatingAlgebraOp.AlgSpace`,
  `BinaryBibraceOp.equivAlternatingAlgebraOp`, `BinaryBibraceEquiv.equivAlgSpaceRingEquiv`,
  `BinaryBibraceOp.nonempty_equiv_iff_algSpace_ringEquiv`,
  `BinaryBibrace.nontrivialFin3Bibrace`, `BinaryBibrace.nontrivialFin3Bibrace_ne_trivial`:
  bibrace-algebra bijection, isomorphism equivalence, and nontrivial $3$-dimensional witness.

## Source correspondence

- `SmallBibracesClassification.tex`:
  - `\label{def:bibra}`: `BinaryBibraceOp`, `BinaryBibraceOp.ident_eq_zero`,
    `BinaryBibraceOp.CircSpace`, `BinaryBibraceOp.trivial`, `BinaryBibraceEquiv`, and
    `BinaryBibrace.biskew_identities_iff_dual_normalisation`.
  - `\label{def:alg}`: `IsBinaryAlternatingAlgebra`,
    `BinaryAlternatingAlgebra.mul_comm_of_isBinaryAlternatingAlgebra`,
    `BinaryAlternatingAlgebra.annihilator`, `BinaryAlternatingAlgebra.squareSubspace`,
    `BinaryAlternatingAlgebra.squareSubspace_le_annihilator`, and `RingEquiv` invariance.
  - Equivalence between `\label{def:bibra}` and `\label{def:alg}` (Section 2 preamble, lines
    108--115): `BinaryAlternatingAlgebraOp`, `BinaryBibraceOp.equivAlternatingAlgebraOp`,
    `BinaryBibraceEquiv.equivAlgSpaceRingEquiv`, and
    `BinaryBibraceOp.nonempty_equiv_iff_algSpace_ringEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_05848

/-! ### 1. Characteristic-two helpers and binary bibraces -/

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

namespace BinaryBibrace

section ZModTwoHelpers

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]

/-- Every element of an $\mathbb{F}_2$-vector space has additive order dividing $2$: $x + x = 0$. -/
theorem add_self_eq_zero_of_zmod_two (x : R) : x + x = 0 := by
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • x := (add_smul (1 : ZMod 2) 1 x).symm
    _ = (0 : ZMod 2) • x := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11]
    _ = 0 := zero_smul (ZMod 2) x

/-- In an $\mathbb{F}_2$-vector space, additive negation is the identity map: $-x = x$. -/
theorem neg_eq_self_of_zmod_two (x : R) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (add_self_eq_zero_of_zmod_two x)

/-- In an $\mathbb{F}_2$-vector space, $x + y = 0$ implies $x = y$. -/
theorem eq_of_add_eq_zero_of_zmod_two {x y : R} (h : x + y = 0) : x = y := by
  calc
    x = x + (x + y) := by rw [h, add_zero]
    _ = (x + x) + y := (add_assoc x x y).symm
    _ = y := by rw [add_self_eq_zero_of_zmod_two, zero_add]

end ZModTwoHelpers

end BinaryBibrace

/-- A **binary bibrace** structure on an $\mathbb{F}_2$-vector space $(R, +)$ equips $R$ with a
second elementary abelian $2$-group operation $\circ$ with neutral element `ident` satisfying the
two biskew brace compatibility laws $(x + y) \circ z = x \circ z + z + y \circ z$ and
$x \circ y + z = ((x + z) \circ z) \circ (y + z)$. -/
@[ext]
structure BinaryBibraceOp (R : Type*) [AddCommGroup R] [Module (ZMod 2) R] where
  /-- The circle binary operation $\circ : R \to R \to R$. -/
  circ : R → R → R
  /-- The neutral element of $(R, \circ)$. -/
  ident : R
  /-- Associativity of $\circ$: $(x \circ y) \circ z = x \circ (y \circ z)$. -/
  circ_assoc : ∀ x y z : R, circ (circ x y) z = circ x (circ y z)
  /-- Commutativity of $\circ$: $x \circ y = y \circ x$. -/
  circ_comm : ∀ x y : R, circ x y = circ y x
  /-- Right identity law for $\circ$: $x \circ \mathrm{ident} = x$. -/
  circ_ident : ∀ x : R, circ x ident = x
  /-- Elementary abelian $2$-group law for $\circ$: $x \circ x = \mathrm{ident}$. -/
  circ_self : ∀ x : R, circ x x = ident
  /-- First biskew brace identity: $(x + y) \circ z = x \circ z + z + y \circ z$. -/
  add_circ : ∀ x y z : R, circ (x + y) z = circ x z + z + circ y z
  /-- Second biskew brace identity: $x \circ y + z = ((x + z) \circ z) \circ (y + z)$. -/
  circ_add_eq : ∀ x y z : R, circ x y + z = circ (circ (x + z) z) (y + z)

namespace BinaryBibraceOp

section Basic

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]

/-- The neutral element of $(R, \circ)$ in any binary bibrace coincides with $0 \in (R, +)$. -/
@[simp, grind =]
theorem ident_eq_zero (B : BinaryBibraceOp R) : B.ident = 0 := by
  have h := B.add_circ 0 0 0
  rw [add_zero, add_zero, BinaryBibrace.add_self_eq_zero_of_zmod_two] at h
  rw [← B.circ_self 0, h]

/-- Left identity law $0 \circ x = x$ in a binary bibrace. -/
@[simp, grind =]
theorem zero_circ (B : BinaryBibraceOp R) (x : R) : B.circ 0 x = x := by
  rw [B.circ_comm, ← B.ident_eq_zero, B.circ_ident]

/-- Right identity law $x \circ 0 = x$ in a binary bibrace. -/
@[simp, grind =]
theorem circ_zero (B : BinaryBibraceOp R) (x : R) : B.circ x 0 = x := by
  rw [← B.ident_eq_zero, B.circ_ident]

/-- Every element is an involution under $\circ$: $x \circ x = 0$. -/
@[simp, grind =]
theorem circ_self_eq_zero (B : BinaryBibraceOp R) (x : R) : B.circ x x = 0 := by
  rw [B.circ_self, B.ident_eq_zero]

/-- Left involutive cancellation for $\circ$: $x \circ (x \circ y) = y$. -/
@[simp, grind =]
theorem circ_left_cancel (B : BinaryBibraceOp R) (x y : R) : B.circ x (B.circ x y) = y := by
  rw [← B.circ_assoc, B.circ_self_eq_zero, B.zero_circ]

/-- Right involutive cancellation for $\circ$: $(x \circ y) \circ y = x$. -/
@[simp, grind =]
theorem circ_right_cancel (B : BinaryBibraceOp R) (x y : R) : B.circ (B.circ x y) y = x := by
  rw [B.circ_assoc, B.circ_self_eq_zero, B.circ_zero]

/-- Left injectivity of $\circ$: $x \circ y = x \circ z \iff y = z$. -/
@[simp, grind =]
theorem circ_left_inj (B : BinaryBibraceOp R) (x y z : R) :
    B.circ x y = B.circ x z ↔ y = z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa only [B.circ_left_cancel] using congrArg (B.circ x) h

/-- Right injectivity of $\circ$: $x \circ z = y \circ z \iff x = y$. -/
@[simp, grind =]
theorem circ_right_inj (B : BinaryBibraceOp R) (x y z : R) :
    B.circ x z = B.circ y z ↔ x = y := by
  rw [B.circ_comm x z, B.circ_comm y z, B.circ_left_inj]

/-- Right distributivity law for $\circ$ over $+$: $x \circ (y + z) = x \circ y + x + x \circ z$. -/
theorem circ_add (B : BinaryBibraceOp R) (x y z : R) :
    B.circ x (y + z) = B.circ x y + x + B.circ x z := by
  rw [B.circ_comm x (y + z), B.add_circ, B.circ_comm y x, B.circ_comm z x]

/-! #### Circle vector space `CircSpace` -/

/-- Type synonym for the underlying carrier $R$ equipped with $(R, \circ)$ as its additive
$\mathbb{F}_2$-vector space structure. -/
def CircSpace (_B : BinaryBibraceOp R) : Type _ := R

/-- Canonical bijection from $R$ to `B.CircSpace`. -/
def toCircSpace (B : BinaryBibraceOp R) : R ≃ B.CircSpace := Equiv.refl R

/-- Canonical bijection from `B.CircSpace` back to $R$. -/
def ofCircSpace (B : BinaryBibraceOp R) : B.CircSpace ≃ R := Equiv.refl R

@[simp, grind =]
theorem ofCircSpace_toCircSpace (B : BinaryBibraceOp R) (x : R) :
    B.ofCircSpace (B.toCircSpace x) = x := rfl

@[simp, grind =]
theorem toCircSpace_ofCircSpace (B : BinaryBibraceOp R) (x : B.CircSpace) :
    B.toCircSpace (B.ofCircSpace x) = x := rfl

/-- Zero element $0$ of `B.CircSpace`. -/
instance instZeroCircSpace (B : BinaryBibraceOp R) : Zero B.CircSpace := ⟨B.toCircSpace 0⟩

/-- Circle addition `B.circ` on `B.CircSpace`. -/
instance instAddCircSpace (B : BinaryBibraceOp R) : Add B.CircSpace :=
  ⟨fun x y ↦ B.toCircSpace (B.circ (B.ofCircSpace x) (B.ofCircSpace y))⟩

/-- Negation on `B.CircSpace` is the identity map. -/
instance instNegCircSpace (B : BinaryBibraceOp R) : Neg B.CircSpace := ⟨id⟩

/-- Subtraction on `B.CircSpace` coincides with circle addition `B.circ`. -/
instance instSubCircSpace (B : BinaryBibraceOp R) : Sub B.CircSpace :=
  ⟨fun x y ↦ B.toCircSpace (B.circ (B.ofCircSpace x) (B.ofCircSpace y))⟩

/-- Elementary abelian $2$-group structure on `B.CircSpace` with addition given by `B.circ`,
zero element $0$, and negation equal to the identity. -/
instance instAddCommGroupCircSpace (B : BinaryBibraceOp R) : AddCommGroup B.CircSpace where
  add_assoc x y z := B.circ_assoc (B.ofCircSpace x) (B.ofCircSpace y) (B.ofCircSpace z)
  zero_add x := B.zero_circ (B.ofCircSpace x)
  add_zero x := B.circ_zero (B.ofCircSpace x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := B.circ_self_eq_zero (B.ofCircSpace x)
  add_comm x y := B.circ_comm (B.ofCircSpace x) (B.ofCircSpace y)

@[simp, grind =]
theorem ofCircSpace_zero (B : BinaryBibraceOp R) : B.ofCircSpace 0 = 0 := rfl

@[simp, grind =]
theorem toCircSpace_zero (B : BinaryBibraceOp R) : B.toCircSpace 0 = 0 := rfl

@[simp, grind =]
theorem ofCircSpace_add (B : BinaryBibraceOp R) (x y : B.CircSpace) :
    B.ofCircSpace (x + y) = B.circ (B.ofCircSpace x) (B.ofCircSpace y) := rfl

@[simp, grind =]
theorem toCircSpace_circ (B : BinaryBibraceOp R) (x y : R) :
    B.toCircSpace (B.circ x y) = B.toCircSpace x + B.toCircSpace y := rfl

@[simp, grind =]
theorem ofCircSpace_neg (B : BinaryBibraceOp R) (x : B.CircSpace) :
    B.ofCircSpace (-x) = B.ofCircSpace x := rfl

/-- Vector space structure over `ZMod 2` on `B.CircSpace`, demonstrating that $(R, \circ)$ is a
genuine $\mathbb{F}_2$-vector space. -/
instance instModuleZModTwoCircSpace (B : BinaryBibraceOp R) : Module (ZMod 2) B.CircSpace where
  smul c x := B.toCircSpace (c • B.ofCircSpace x)
  one_smul x := congrArg B.toCircSpace (one_smul (ZMod 2) (B.ofCircSpace x))
  mul_smul c₁ c₂ x := congrArg B.toCircSpace (mul_smul c₁ c₂ (B.ofCircSpace x))
  smul_zero c := congrArg B.toCircSpace (smul_zero c)
  smul_add c x y := by
    change B.toCircSpace (c • B.circ (B.ofCircSpace x) (B.ofCircSpace y)) =
      B.toCircSpace (B.circ (c • B.ofCircSpace x) (c • B.ofCircSpace y))
    rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp
  add_smul c₁ c₂ x := by
    change B.toCircSpace ((c₁ + c₂) • B.ofCircSpace x) =
      B.toCircSpace (B.circ (c₁ • B.ofCircSpace x) (c₂ • B.ofCircSpace x))
    rcases zmod_two_eq_zero_or_one c₁ with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one c₂ with rfl | rfl
    · simp
    · simp
    · simp
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, zero_smul, one_smul, B.circ_self_eq_zero]
  zero_smul x := congrArg B.toCircSpace (zero_smul (ZMod 2) (B.ofCircSpace x))

@[simp, grind =]
theorem ofCircSpace_smul (B : BinaryBibraceOp R) (c : ZMod 2) (x : B.CircSpace) :
    B.ofCircSpace (c • x) = c • B.ofCircSpace x := rfl

@[simp, grind =]
theorem toCircSpace_smul (B : BinaryBibraceOp R) (c : ZMod 2) (x : R) :
    B.toCircSpace (c • x) = c • B.toCircSpace x := rfl

/-! #### Trivial binary bibrace -/

variable (R) in
/-- The **trivial binary bibrace** on an $\mathbb{F}_2$-vector space $R$, in which $x \circ y$ is
given by $x + y$ and the neutral element is $0$. -/
def trivial : BinaryBibraceOp R where
  circ := (· + ·)
  ident := 0
  circ_assoc := add_assoc
  circ_comm := add_comm
  circ_ident := add_zero
  circ_self := BinaryBibrace.add_self_eq_zero_of_zmod_two
  add_circ x y z := by
    calc
      x + y + z = x + y + (z + (z + z)) := by
        rw [BinaryBibrace.add_self_eq_zero_of_zmod_two, add_zero]
      _ = x + z + z + (y + z) := by abel
  circ_add_eq x y z := by
    rw [add_assoc x z z, BinaryBibrace.add_self_eq_zero_of_zmod_two, add_zero, add_assoc]

variable (R) in
/-- Definitional unfolding of `BinaryBibraceOp.trivial`. -/
theorem trivial_def :
    trivial R =
      { circ := (· + ·), ident := 0, circ_assoc := add_assoc, circ_comm := add_comm,
        circ_ident := add_zero, circ_self := BinaryBibrace.add_self_eq_zero_of_zmod_two,
        add_circ := (trivial R).add_circ, circ_add_eq := (trivial R).circ_add_eq } := rfl

@[simp, grind =]
theorem trivial_circ (x y : R) : (trivial R).circ x y = x + y := rfl

@[simp, grind =]
theorem trivial_ident : (trivial R).ident = 0 := rfl

end Basic

end BinaryBibraceOp

/-! ### 2. Binary bibrace isomorphisms -/

/-- A bundled **binary bibrace isomorphism** between $(R, +, B_1)$ and $(S, +, B_2)$ consists of an
$\mathbb{F}_2$-linear equivalence $e : R \simeq_{\mathbb{F}_2} S$ intertwining the circle
operations: $e(x \circ_1 y) = e(x) \circ_2 e(y)$. -/
structure BinaryBibraceEquiv {R S : Type*} [AddCommGroup R] [Module (ZMod 2) R]
    [AddCommGroup S] [Module (ZMod 2) S] (B₁ : BinaryBibraceOp R) (B₂ : BinaryBibraceOp S) where
  /-- Underlying $\mathbb{F}_2$-linear equivalence between the additive vector spaces. -/
  toLinearEquiv : R ≃ₗ[ZMod 2] S
  /-- Preservation of the circle operation $\circ$. -/
  map_circ' : ∀ x y : R, toLinearEquiv (B₁.circ x y) = B₂.circ (toLinearEquiv x) (toLinearEquiv y)

namespace BinaryBibraceEquiv

section EquivAPI

variable {R S T : Type*} [AddCommGroup R] [Module (ZMod 2) R]
  [AddCommGroup S] [Module (ZMod 2) S] [AddCommGroup T] [Module (ZMod 2) T]
  {B₁ : BinaryBibraceOp R} {B₂ : BinaryBibraceOp S} {B₃ : BinaryBibraceOp T}

/-- `EquivLike` instance for bundled binary bibrace isomorphisms. -/
instance instEquivLike : EquivLike (BinaryBibraceEquiv B₁ B₂) R S where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance over `ZMod 2` for binary bibrace isomorphisms. -/
instance instLinearEquivClass : LinearEquivClass (BinaryBibraceEquiv B₁ B₂) (ZMod 2) R S where
  map_add e := map_add e.toLinearEquiv
  map_smulₛₗ e := map_smul e.toLinearEquiv

/-- Pointwise extensionality for binary bibrace isomorphisms. -/
@[ext]
theorem ext {e₁ e₂ : BinaryBibraceEquiv B₁ B₂} (h : ∀ x : R, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem toLinearEquiv_apply (e : BinaryBibraceEquiv B₁ B₂) (x : R) : e.toLinearEquiv x = e x := rfl

/-- Every binary bibrace isomorphism preserves the circle operation $\circ$. -/
@[simp, grind =]
theorem map_circ (e : BinaryBibraceEquiv B₁ B₂) (x y : R) :
    e (B₁.circ x y) = B₂.circ (e x) (e y) := e.map_circ' x y

/-- Identity binary bibrace isomorphism on $(R, +, B_1)$. -/
def refl (B₁ : BinaryBibraceOp R) : BinaryBibraceEquiv B₁ B₁ where
  toLinearEquiv := LinearEquiv.refl (ZMod 2) R
  map_circ' _ _ := rfl

/-- Definitional equality for `BinaryBibraceEquiv.refl`. -/
theorem refl_def (B₁ : BinaryBibraceOp R) :
    refl B₁ = { toLinearEquiv := LinearEquiv.refl (ZMod 2) R, map_circ' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem refl_apply (B₁ : BinaryBibraceOp R) (x : R) : refl B₁ x = x := rfl

@[simp, grind =]
theorem refl_toLinearEquiv (B₁ : BinaryBibraceOp R) :
    (refl B₁).toLinearEquiv = LinearEquiv.refl (ZMod 2) R := rfl

/-- Inverse of a binary bibrace isomorphism. -/
def symm (e : BinaryBibraceEquiv B₁ B₂) : BinaryBibraceEquiv B₂ B₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_circ' x y := by
    apply e.toLinearEquiv.injective
    simp only [LinearEquiv.apply_symm_apply, e.map_circ']

/-- Definitional equality for `BinaryBibraceEquiv.symm`. -/
theorem symm_def (e : BinaryBibraceEquiv B₁ B₂) :
    e.symm = { toLinearEquiv := e.toLinearEquiv.symm, map_circ' := e.symm.map_circ' } := rfl

@[simp, grind =]
theorem toLinearEquiv_symm_apply (e : BinaryBibraceEquiv B₁ B₂) (y : S) :
    e.toLinearEquiv.symm y = e.symm y := rfl

@[simp, grind =]
theorem apply_symm_apply (e : BinaryBibraceEquiv B₁ B₂) (y : S) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

@[simp, grind =]
theorem symm_apply_apply (e : BinaryBibraceEquiv B₁ B₂) (x : R) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem symm_symm (e : BinaryBibraceEquiv B₁ B₂) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of binary bibrace isomorphisms $e_1 : B_1 \simeq B_2$ and $e_2 : B_2 \simeq B_3$. -/
def trans (e₁ : BinaryBibraceEquiv B₁ B₂) (e₂ : BinaryBibraceEquiv B₂ B₃) :
    BinaryBibraceEquiv B₁ B₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_circ' x y := by simp only [LinearEquiv.trans_apply, e₁.map_circ', e₂.map_circ']

/-- Definitional equality for `BinaryBibraceEquiv.trans`. -/
theorem trans_def (e₁ : BinaryBibraceEquiv B₁ B₂) (e₂ : BinaryBibraceEquiv B₂ B₃) :
    e₁.trans e₂ =
      { toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
        map_circ' := (e₁.trans e₂).map_circ' } := rfl

@[simp, grind =]
theorem trans_apply (e₁ : BinaryBibraceEquiv B₁ B₂) (e₂ : BinaryBibraceEquiv B₂ B₃) (x : R) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp, grind =]
theorem trans_symm_apply (e₁ : BinaryBibraceEquiv B₁ B₂) (e₂ : BinaryBibraceEquiv B₂ B₃) (z : T) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

@[simp, grind =]
theorem trans_toLinearEquiv (e₁ : BinaryBibraceEquiv B₁ B₂) (e₂ : BinaryBibraceEquiv B₂ B₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := rfl

/-- Induced $\mathbb{F}_2$-linear equivalence between `B₁.CircSpace` and `B₂.CircSpace`. -/
def circSpaceLinearEquiv (e : BinaryBibraceEquiv B₁ B₂) : B₁.CircSpace ≃ₗ[ZMod 2] B₂.CircSpace where
  toFun x := B₂.toCircSpace (e (B₁.ofCircSpace x))
  invFun y := B₁.toCircSpace (e.symm (B₂.ofCircSpace y))
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp
  map_smul' c x := by simp [map_smul]

end EquivAPI

end BinaryBibraceEquiv

/-! ### 3. Translation subgroups and the dual normalisation theorem -/

namespace BinaryBibrace

section AddTranslation

variable {R : Type*} [AddCommGroup R]

/-- Right $+$-translation permutation $y \mapsto y + a$ on an additive commutative group $R$. -/
def addTranslationPerm (a : R) : Equiv.Perm R := Equiv.addRight a

/-- Definitional unfolding of `BinaryBibrace.addTranslationPerm`. -/
theorem addTranslationPerm_def (a : R) : addTranslationPerm a = Equiv.addRight a := rfl

@[simp, grind =]
theorem addTranslationPerm_apply (a y : R) : addTranslationPerm a y = y + a := rfl

@[simp, grind =]
theorem addTranslationPerm_symm_apply (a y : R) : (addTranslationPerm a).symm y = y - a := by
  simp [addTranslationPerm, sub_eq_add_neg]

@[simp, grind =]
theorem addTranslationPerm_zero : addTranslationPerm (0 : R) = 1 := by ext y; simp

/-- Multiplication of right $+$-translations corresponds to addition in $R$. -/
theorem addTranslationPerm_mul (a b : R) :
    addTranslationPerm a * addTranslationPerm b = addTranslationPerm (a + b) := by
  ext y; simp [Equiv.Perm.mul_apply, add_assoc, add_comm b a]

@[simp, grind =]
theorem addTranslationPerm_inv (a : R) : (addTranslationPerm a)⁻¹ = addTranslationPerm (-a) := by
  ext y; simp [Equiv.Perm.inv_def, sub_eq_add_neg]

variable (R) in
/-- The subgroup $T_+(R) = \{y \mapsto y + a \mid a \in R\} \le \mathrm{Perm}(R)$ of
$+$-translations of an additive commutative group $R$. -/
def addTranslationSubgroup : Subgroup (Equiv.Perm R) where
  carrier := Set.range (addTranslationPerm (R := R))
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (addTranslationPerm_mul a b).symm⟩
  one_mem' := ⟨0, addTranslationPerm_zero⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, (addTranslationPerm_inv a).symm⟩

variable (R) in
/-- Definitional equality for `BinaryBibrace.addTranslationSubgroup`. -/
theorem addTranslationSubgroup_def :
    (addTranslationSubgroup R : Set (Equiv.Perm R)) =
      Set.range (addTranslationPerm (R := R)) := rfl

@[simp, grind =]
theorem mem_addTranslationSubgroup_iff {p : Equiv.Perm R} :
    p ∈ addTranslationSubgroup R ↔ ∃ a : R, addTranslationPerm a = p := Iff.rfl

/-- Every $+$-translation `addTranslationPerm a` belongs to `addTranslationSubgroup R`. -/
theorem addTranslationPerm_mem_addTranslationSubgroup (a : R) :
    addTranslationPerm a ∈ addTranslationSubgroup R := ⟨a, rfl⟩

end AddTranslation

section CircTranslation

private lemma zero_circ_of_group_axioms {R : Type*} [Zero R] (circ : R → R → R)
    (hassoc : ∀ x y z : R, circ (circ x y) z = circ x (circ y z))
    (hzero : ∀ x : R, circ x 0 = x) (hself : ∀ x : R, circ x x = 0) (y : R) : circ 0 y = y := by
  rw [← hself y, hassoc, hself, hzero]

private lemma circ_left_cancel_of_group_axioms {R : Type*} [Zero R] (circ : R → R → R)
    (hassoc : ∀ x y z : R, circ (circ x y) z = circ x (circ y z))
    (hzero : ∀ x : R, circ x 0 = x) (hself : ∀ x : R, circ x x = 0) (x y : R) :
    circ x (circ x y) = y := by
  rw [← hassoc, hself, zero_circ_of_group_axioms circ hassoc hzero hself]

/-- Any associative binary operation with right identity $0$ in which every element has order
dividing $2$ (`circ x x = 0`) is automatically commutative. -/
theorem circ_comm_of_self_eq_zero {R : Type*} [Zero R] (circ : R → R → R)
    (hassoc : ∀ x y z : R, circ (circ x y) z = circ x (circ y z))
    (hzero : ∀ x : R, circ x 0 = x) (hself : ∀ x : R, circ x x = 0) (x y : R) :
    circ x y = circ y x := by
  have h1 : circ (circ x y) (circ y x) = circ (circ x y) (circ x y) := by
    rw [hself (circ x y), hassoc x y (circ y x),
      circ_left_cancel_of_group_axioms circ hassoc hzero hself y x, hself x]
  simpa only [circ_left_cancel_of_group_axioms circ hassoc hzero hself] using
    (congrArg (circ (circ x y)) h1).symm

variable {R : Type*} [Zero R] (circ : R → R → R)
  (hassoc : ∀ x y z : R, circ (circ x y) z = circ x (circ y z))
  (hzero : ∀ x : R, circ x 0 = x)
  (hself : ∀ x : R, circ x x = 0)

/-- Right $\circ$-translation permutation $t_x : y \mapsto y \circ x$ associated to an elementary
abelian $2$-group operation `circ` with identity $0$. -/
def circTranslationPerm (x : R) : Equiv.Perm R where
  toFun y := circ y x
  invFun y := circ y x
  left_inv y := by dsimp only; rw [hassoc, hself, hzero]
  right_inv y := by dsimp only; rw [hassoc, hself, hzero]

/-- Definitional unfolding of `BinaryBibrace.circTranslationPerm`. -/
theorem circTranslationPerm_def (x : R) :
    (circTranslationPerm circ hassoc hzero hself x : R → R) = fun y ↦ circ y x := rfl

@[simp, grind =]
theorem circTranslationPerm_apply (x y : R) :
    circTranslationPerm circ hassoc hzero hself x y = circ y x := rfl

@[simp, grind =]
theorem circTranslationPerm_symm_apply (x y : R) :
    (circTranslationPerm circ hassoc hzero hself x).symm y = circ y x := rfl

@[simp, grind =]
theorem circTranslationPerm_inv (x : R) :
    (circTranslationPerm circ hassoc hzero hself x)⁻¹ =
      circTranslationPerm circ hassoc hzero hself x := rfl

@[simp, grind =]
theorem circTranslationPerm_zero : circTranslationPerm circ hassoc hzero hself 0 = 1 := by
  ext y; exact hzero y

/-- Composition of right $\circ$-translations corresponds to $\circ$-multiplication. -/
theorem circTranslationPerm_mul (x z : R) :
    circTranslationPerm circ hassoc hzero hself x *
        circTranslationPerm circ hassoc hzero hself z =
      circTranslationPerm circ hassoc hzero hself (circ x z) := by
  ext y
  simp only [Equiv.Perm.mul_apply, circTranslationPerm_apply, hassoc,
    circ_comm_of_self_eq_zero circ hassoc hzero hself z x]

/-- The subgroup $T_\circ(R) = \{t_x : y \mapsto y \circ x \mid x \in R\} \le \mathrm{Perm}(R)$ of
right $\circ$-translations. -/
def circTranslationSubgroup : Subgroup (Equiv.Perm R) where
  carrier := Set.range (circTranslationPerm circ hassoc hzero hself)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨z, rfl⟩
    exact ⟨circ x z, (circTranslationPerm_mul circ hassoc hzero hself x z).symm⟩
  one_mem' := ⟨0, circTranslationPerm_zero circ hassoc hzero hself⟩
  inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩

/-- Definitional equality for `BinaryBibrace.circTranslationSubgroup`. -/
theorem circTranslationSubgroup_def :
    (circTranslationSubgroup circ hassoc hzero hself : Set (Equiv.Perm R)) =
      Set.range (circTranslationPerm circ hassoc hzero hself) := rfl

@[simp, grind =]
theorem mem_circTranslationSubgroup_iff {p : Equiv.Perm R} :
    p ∈ circTranslationSubgroup circ hassoc hzero hself ↔
      ∃ x : R, circTranslationPerm circ hassoc hzero hself x = p := Iff.rfl

/-- Every $\circ$-translation belongs to `circTranslationSubgroup`. -/
theorem circTranslationPerm_mem_circTranslationSubgroup (x : R) :
    circTranslationPerm circ hassoc hzero hself x ∈
      circTranslationSubgroup circ hassoc hzero hself := ⟨x, rfl⟩

end CircTranslation

section DualNormalisation

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (circ : R → R → R)
  (hassoc : ∀ x y z : R, circ (circ x y) z = circ x (circ y z))
  (hzero : ∀ x : R, circ x 0 = x)
  (hself : ∀ x : R, circ x x = 0)

/-- For an elementary abelian $2$-group operation `circ` on an $\mathbb{F}_2$-vector space $R$ with
identity $0$, $(x + y) \circ z = x \circ z + z + y \circ z$ holds if and only if $T_\circ(R)$
normalises $T_+(R)$ inside $\mathrm{Perm}(R)$. -/
theorem add_circ_iff_circTranslationSubgroup_le_normalizer :
    (∀ x y z : R, circ (x + y) z = circ x z + z + circ y z) ↔
      circTranslationSubgroup circ hassoc hzero hself ≤
        Subgroup.normalizer (addTranslationSubgroup R) := by
  rw [Subgroup.le_normalizer_iff]
  constructor
  · rintro hadd _ ⟨z, rfl⟩ _ ⟨y, rfl⟩
    refine ⟨z + circ y z, ?_⟩
    ext w
    simp only [Equiv.Perm.mul_apply, circTranslationPerm_inv, circTranslationPerm_apply,
      addTranslationPerm_apply]
    rw [hadd (circ w z) y z, hassoc w z z, hself z, hzero w, add_assoc]
  · intro hnorm x y z
    obtain ⟨a, ha⟩ := hnorm _ ⟨z, rfl⟩ _ ⟨y, rfl⟩
    have hfun : ∀ w : R, a + w = circ (circ w z + y) z := fun w ↦ by
      simpa only [Equiv.Perm.mul_apply, circTranslationPerm_inv, circTranslationPerm_apply,
        addTranslationPerm_apply, add_comm w a] using Equiv.Perm.ext_iff.mp ha w
    have hz : a + z = circ y z := by simpa only [hself z, zero_add] using hfun z
    have ha_eq : a = z + circ y z := by
      calc
        a = a + (z + z) := by rw [add_self_eq_zero_of_zmod_two, add_zero]
        _ = z + (a + z) := by abel
        _ = z + circ y z := by rw [hz]
    have hx := hfun (circ x z)
    rw [hassoc x z z, hself z, hzero x, ha_eq] at hx
    calc
      circ (x + y) z = z + circ y z + circ x z := hx.symm
      _ = circ x z + z + circ y z := by abel

/-- For an elementary abelian $2$-group operation `circ` on an $\mathbb{F}_2$-vector space $R$ with
identity $0$, $x \circ y + z = ((x + z) \circ z) \circ (y + z)$ holds if and only if $T_+(R)$
normalises $T_\circ(R)$ inside $\mathrm{Perm}(R)$. -/
theorem circ_add_eq_iff_addTranslationSubgroup_le_normalizer :
    (∀ x y z : R, circ x y + z = circ (circ (x + z) z) (y + z)) ↔
      addTranslationSubgroup R ≤
        Subgroup.normalizer (circTranslationSubgroup circ hassoc hzero hself) := by
  rw [Subgroup.le_normalizer_iff]
  constructor
  · rintro hcirc _ ⟨z, rfl⟩ _ ⟨y, rfl⟩
    refine ⟨circ z (y + z), ?_⟩
    ext w
    simp only [Equiv.Perm.mul_apply, addTranslationPerm_inv, neg_eq_self_of_zmod_two,
      addTranslationPerm_apply, circTranslationPerm_apply]
    rw [hcirc (w + z) y z, add_assoc w z z, add_self_eq_zero_of_zmod_two, add_zero, hassoc]
  · intro hnorm x y z
    obtain ⟨b, hb⟩ := hnorm _ ⟨z, rfl⟩ _ ⟨y, rfl⟩
    have hfun : ∀ w : R, circ w b = circ (w + z) y + z := fun w ↦ by
      simpa only [Equiv.Perm.mul_apply, addTranslationPerm_inv, neg_eq_self_of_zmod_two,
        addTranslationPerm_apply, circTranslationPerm_apply] using Equiv.Perm.ext_iff.mp hb w
    have hz : circ z b = y + z := by
      simpa only [add_self_eq_zero_of_zmod_two,
        zero_circ_of_group_axioms circ hassoc hzero hself] using hfun z
    have hb_eq : b = circ z (y + z) := by
      rw [← hz, circ_left_cancel_of_group_axioms circ hassoc hzero hself]
    have hx := hfun (x + z)
    rw [add_assoc x z z, add_self_eq_zero_of_zmod_two, add_zero, hb_eq,
      ← hassoc (x + z) z (y + z)] at hx
    exact hx.symm

/-- **Dual Normalisation Theorem**: Given an elementary abelian $2$-group operation `circ` on an
$\mathbb{F}_2$-vector space $(R, +)$ sharing the neutral element $0$, the biskew brace identities
hold if and only if the translation subgroups $T_\circ(R)$ and $T_+(R)$ mutually normalise each
other inside $\mathrm{Perm}(R)$. -/
theorem biskew_identities_iff_dual_normalisation :
    ((∀ x y z : R, circ (x + y) z = circ x z + z + circ y z) ∧
        (∀ x y z : R, circ x y + z = circ (circ (x + z) z) (y + z))) ↔
      (circTranslationSubgroup circ hassoc hzero hself ≤
          Subgroup.normalizer (addTranslationSubgroup R) ∧
        addTranslationSubgroup R ≤
          Subgroup.normalizer (circTranslationSubgroup circ hassoc hzero hself)) :=
  and_congr (add_circ_iff_circTranslationSubgroup_le_normalizer circ hassoc hzero hself)
    (circ_add_eq_iff_addTranslationSubgroup_le_normalizer circ hassoc hzero hself)

end DualNormalisation

end BinaryBibrace

/-! ### 4. Binary alternating algebras, annihilators, squares, and isomorphism invariance -/

/-- A non-unital ring $R$ equipped with a `Module (ZMod 2) R` structure is a **binary alternating
algebra** if its multiplication is alternating ($x \cdot x = 0$) and nilpotent of class two
($(x \cdot y) \cdot z = 0$). -/
class IsBinaryAlternatingAlgebra (R : Type*) [NonUnitalRing R] [Module (ZMod 2) R] : Prop where
  /-- Alternating law: every square vanishes ($x \cdot x = 0$). -/
  mul_self : ∀ x : R, x * x = 0
  /-- Nilpotency of class two: every left-normed triple product vanishes
  ($(x \cdot y) \cdot z = 0$). -/
  mul_mul_zero : ∀ x y z : R, x * y * z = 0

namespace BinaryAlternatingAlgebra

section AlgebraProperties

variable {R : Type*} [NonUnitalRing R] [Module (ZMod 2) R]

/-- Left `ZMod 2`-scalar compatibility $(c \bullet x) \cdot y = c \bullet (x \cdot y)$ holds
automatically in any non-unital ring equipped with a `Module (ZMod 2) R` structure. -/
@[simp, grind =]
theorem smul_mul_eq (c : ZMod 2) (x y : R) : (c • x) * y = c • (x * y) := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

/-- Right `ZMod 2`-scalar compatibility $x \cdot (c \bullet y) = c \bullet (x \cdot y)$ holds
automatically in any non-unital ring equipped with a `Module (ZMod 2) R` structure. -/
@[simp, grind =]
theorem mul_smul_eq (c : ZMod 2) (x y : R) : x * (c • y) = c • (x * y) := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

@[simp, grind =]
theorem mul_self_eq_zero [IsBinaryAlternatingAlgebra R] (x : R) : x * x = 0 :=
  IsBinaryAlternatingAlgebra.mul_self x

@[simp, grind =]
theorem mul_mul_eq_zero [IsBinaryAlternatingAlgebra R] (x y z : R) : x * y * z = 0 :=
  IsBinaryAlternatingAlgebra.mul_mul_zero x y z

/-- Every binary alternating algebra is commutative: expanding $(x + y) \cdot (x + y) = 0$ over
$\mathbb{F}_2$ yields $x \cdot y = y \cdot x$. -/
theorem mul_comm_of_isBinaryAlternatingAlgebra [IsBinaryAlternatingAlgebra R] (x y : R) :
    x * y = y * x := by
  apply BinaryBibrace.eq_of_add_eq_zero_of_zmod_two
  have h := IsBinaryAlternatingAlgebra.mul_self (x + y)
  rw [add_mul, mul_add, mul_add, IsBinaryAlternatingAlgebra.mul_self x,
    IsBinaryAlternatingAlgebra.mul_self y, zero_add, add_zero] at h
  exact h

/-- Right-parenthesised triple products vanish in any binary alternating algebra:
$x \cdot (y \cdot z) = 0$. -/
@[simp, grind =]
theorem mul_mul_zero_right [IsBinaryAlternatingAlgebra R] (x y z : R) : x * (y * z) = 0 := by
  rw [mul_comm_of_isBinaryAlternatingAlgebra x (y * z), IsBinaryAlternatingAlgebra.mul_mul_zero]

/-! #### Annihilator and square subspace -/

variable (R) in
/-- The **annihilator** $\mathrm{Ann}(R) = \{a \in R \mid \forall x \in R,\; a \cdot x = 0\}$ of a
non-unital $\mathbb{F}_2$-algebra $R$ as an $\mathbb{F}_2$-linear subspace. -/
def annihilator : Submodule (ZMod 2) R where
  carrier := {a : R | ∀ x : R, a * x = 0}
  add_mem' {a b} ha hb x := by rw [add_mul, ha x, hb x, add_zero]
  zero_mem' x := zero_mul x
  smul_mem' c {a} ha x := by rw [smul_mul_eq, ha x, smul_zero]

variable (R) in
/-- Definitional equality for the carrier of `BinaryAlternatingAlgebra.annihilator`. -/
theorem annihilator_def : (annihilator R : Set R) = {a : R | ∀ x : R, a * x = 0} := rfl

@[simp, grind =]
theorem mem_annihilator_iff {a : R} : a ∈ annihilator R ↔ ∀ x : R, a * x = 0 := Iff.rfl

/-- In a binary alternating algebra, left and right annihilation coincide:
$a \in \mathrm{Ann}(R) \iff \forall x \in R,\; x \cdot a = 0$. -/
theorem mem_annihilator_iff_mul_right [IsBinaryAlternatingAlgebra R] {a : R} :
    a ∈ annihilator R ↔ ∀ x : R, x * a = 0 := by
  simp only [mem_annihilator_iff, mul_comm_of_isBinaryAlternatingAlgebra a]

variable (R) in
/-- The **square subspace** $R^2 = \langle x \cdot y \mid x, y \in R \rangle$ of a non-unital
$\mathbb{F}_2$-algebra $R$. -/
def squareSubspace : Submodule (ZMod 2) R :=
  Submodule.span (ZMod 2) {z : R | ∃ x y : R, x * y = z}

variable (R) in
/-- Definitional unfolding of `BinaryAlternatingAlgebra.squareSubspace`. -/
theorem squareSubspace_def :
    squareSubspace R = Submodule.span (ZMod 2) {z : R | ∃ x y : R, x * y = z} := rfl

/-- Every product $x \cdot y$ belongs to the square subspace $R^2$. -/
theorem mul_mem_squareSubspace (x y : R) : x * y ∈ squareSubspace R :=
  Submodule.subset_span ⟨x, y, rfl⟩

/-- Nilpotency of class two implies $R^2 \le \mathrm{Ann}(R)$ in every binary alternating
algebra. -/
theorem squareSubspace_le_annihilator [IsBinaryAlternatingAlgebra R] :
    squareSubspace R ≤ annihilator R := by
  rw [squareSubspace_def, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩ w
  exact IsBinaryAlternatingAlgebra.mul_mul_zero x y w

end AlgebraProperties

section RingEquivInvariance

variable {R S : Type*} [NonUnitalRing R] [Module (ZMod 2) R]
  [NonUnitalRing S] [Module (ZMod 2) S]

/-- Any ring equivalence $e : R \simeq_{+\ast} S$ between non-unital rings equipped with
`Module (ZMod 2)` structures automatically preserves `ZMod 2`-scalar multiplication. -/
@[simp, grind =]
theorem map_zmod_two_smul (e : R ≃+* S) (c : ZMod 2) (x : R) : e (c • x) = c • e x := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

/-- Underlying $\mathbb{F}_2$-linear equivalence induced by a ring equivalence
$e : R \simeq_{+\ast} S$. -/
def toZModTwoLinearEquiv (e : R ≃+* S) : R ≃ₗ[ZMod 2] S :=
  { e.toAddEquiv with map_smul' := map_zmod_two_smul e }

/-- Definitional unfolding of `BinaryAlternatingAlgebra.toZModTwoLinearEquiv`. -/
theorem toZModTwoLinearEquiv_def (e : R ≃+* S) :
    toZModTwoLinearEquiv e = { e.toAddEquiv with map_smul' := map_zmod_two_smul e } := rfl

@[simp, grind =]
theorem toZModTwoLinearEquiv_apply (e : R ≃+* S) (x : R) : toZModTwoLinearEquiv e x = e x := rfl

@[simp, grind =]
theorem toZModTwoLinearEquiv_symm (e : R ≃+* S) :
    (toZModTwoLinearEquiv e).symm = toZModTwoLinearEquiv e.symm := rfl

/-- Transport `IsBinaryAlternatingAlgebra` along a ring equivalence $e : R \simeq_{+\ast} S$. -/
theorem isBinaryAlternatingAlgebra_of_ringEquiv [IsBinaryAlternatingAlgebra R] (e : R ≃+* S) :
    IsBinaryAlternatingAlgebra S where
  mul_self y := by
    rw [← e.apply_symm_apply y, ← map_mul, IsBinaryAlternatingAlgebra.mul_self, map_zero]
  mul_mul_zero x y z := by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z,
      ← map_mul, ← map_mul, IsBinaryAlternatingAlgebra.mul_mul_zero, map_zero]

/-- Ring equivalences preserve the `IsBinaryAlternatingAlgebra` property in both directions. -/
theorem isBinaryAlternatingAlgebra_iff_of_ringEquiv (e : R ≃+* S) :
    IsBinaryAlternatingAlgebra R ↔ IsBinaryAlternatingAlgebra S :=
  ⟨fun _ ↦ isBinaryAlternatingAlgebra_of_ringEquiv e,
    fun _ ↦ isBinaryAlternatingAlgebra_of_ringEquiv e.symm⟩

/-- A ring equivalence $e : R \simeq_{+\ast} S$ maps `annihilator R` onto `annihilator S`. -/
@[simp, grind =]
theorem map_annihilator (e : R ≃+* S) :
    (annihilator R).map (toZModTwoLinearEquiv e : R →ₗ[ZMod 2] S) = annihilator S := by
  ext b
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, toZModTwoLinearEquiv_apply,
    mem_annihilator_iff]
  refine ⟨?_, fun hb ↦ ⟨e.symm b, fun x ↦ e.injective ?_, e.apply_symm_apply b⟩⟩
  · rintro ⟨a, ha, rfl⟩ y
    rw [← e.apply_symm_apply y, ← map_mul, ha, map_zero]
  · rw [map_mul, e.apply_symm_apply, hb, map_zero]

/-- Linear equivalence $\mathrm{Ann}(R) \simeq_{\mathbb{F}_2} \mathrm{Ann}(S)$ induced by a ring
equivalence $e : R \simeq_{+\ast} S$. -/
def annihilatorLinearEquiv (e : R ≃+* S) : annihilator R ≃ₗ[ZMod 2] annihilator S :=
  (toZModTwoLinearEquiv e).submoduleMap (annihilator R) ≪≫ₗ
    LinearEquiv.ofEq _ _ (map_annihilator e)

@[simp, grind =]
theorem annihilatorLinearEquiv_apply (e : R ≃+* S) (a : annihilator R) :
    (annihilatorLinearEquiv e a : S) = e a := rfl

/-- Isomorphic non-unital $\mathbb{F}_2$-algebras have annihilators of equal `finrank`. -/
theorem finrank_annihilator_eq_of_ringEquiv (e : R ≃+* S) :
    Module.finrank (ZMod 2) (annihilator R) = Module.finrank (ZMod 2) (annihilator S) :=
  LinearEquiv.finrank_eq (annihilatorLinearEquiv e)

/-- A ring equivalence $e : R \simeq_{+\ast} S$ maps `squareSubspace R` onto `squareSubspace S`. -/
@[simp, grind =]
theorem map_squareSubspace (e : R ≃+* S) :
    (squareSubspace R).map (toZModTwoLinearEquiv e : R →ₗ[ZMod 2] S) = squareSubspace S := by
  rw [squareSubspace_def, squareSubspace_def, Submodule.map_span]
  congr 1; ext w
  simp only [Set.mem_image, LinearEquiv.coe_coe, toZModTwoLinearEquiv_apply, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩; exact ⟨e x, e y, (map_mul e x y).symm⟩
  · rintro ⟨u, v, rfl⟩
    refine ⟨e.symm u * e.symm v, ⟨e.symm u, e.symm v, rfl⟩, ?_⟩
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]

/-- Linear equivalence $R^2 \simeq_{\mathbb{F}_2} S^2$ induced by a ring equivalence
$e : R \simeq_{+\ast} S$. -/
def squareSubspaceLinearEquiv (e : R ≃+* S) : squareSubspace R ≃ₗ[ZMod 2] squareSubspace S :=
  (toZModTwoLinearEquiv e).submoduleMap (squareSubspace R) ≪≫ₗ
    LinearEquiv.ofEq _ _ (map_squareSubspace e)

@[simp, grind =]
theorem squareSubspaceLinearEquiv_apply (e : R ≃+* S) (z : squareSubspace R) :
    (squareSubspaceLinearEquiv e z : S) = e z := rfl

/-- Isomorphic non-unital $\mathbb{F}_2$-algebras have square subspaces of equal `finrank`. -/
theorem finrank_squareSubspace_eq_of_ringEquiv (e : R ≃+* S) :
    Module.finrank (ZMod 2) (squareSubspace R) = Module.finrank (ZMod 2) (squareSubspace S) :=
  LinearEquiv.finrank_eq (squareSubspaceLinearEquiv e)

end RingEquivInvariance

end BinaryAlternatingAlgebra

/-! ### 5. Bundled binary alternating algebra operations and the bibrace correspondence -/

/-- A **binary alternating algebra operation** on a fixed $\mathbb{F}_2$-vector space $(R, +)$
bundles a bi-additive multiplication `mul : R → R → R` satisfying the alternating law `mul x x = 0`
and class-two nilpotency `mul (mul x y) z = 0`. -/
@[ext]
structure BinaryAlternatingAlgebraOp (R : Type*) [AddCommGroup R] [Module (ZMod 2) R] where
  /-- The algebra multiplication $\cdot : R \to R \to R$. -/
  mul : R → R → R
  /-- Left distributivity: $x \cdot (y + z) = x \cdot y + x \cdot z$. -/
  left_distrib : ∀ x y z : R, mul x (y + z) = mul x y + mul x z
  /-- Right distributivity: $(x + y) \cdot z = x \cdot z + y \cdot z$. -/
  right_distrib : ∀ x y z : R, mul (x + y) z = mul x z + mul y z
  /-- Alternating law: $x \cdot x = 0$. -/
  mul_self : ∀ x : R, mul x x = 0
  /-- Nilpotency of class two: $(x \cdot y) \cdot z = 0$. -/
  mul_mul_zero : ∀ x y z : R, mul (mul x y) z = 0

namespace BinaryAlternatingAlgebraOp

section Basic

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]

/-- Left multiplication by $0$ vanishes: $0 \cdot x = 0$. -/
@[simp, grind =]
theorem zero_mul (A : BinaryAlternatingAlgebraOp R) (x : R) : A.mul 0 x = 0 := by
  calc
    A.mul 0 x = A.mul (0 + 0) x := by rw [add_zero]
    _ = A.mul 0 x + A.mul 0 x := A.right_distrib 0 0 x
    _ = 0 := BinaryBibrace.add_self_eq_zero_of_zmod_two (A.mul 0 x)

/-- Right multiplication by $0$ vanishes: $x \cdot 0 = 0$. -/
@[simp, grind =]
theorem mul_zero (A : BinaryAlternatingAlgebraOp R) (x : R) : A.mul x 0 = 0 := by
  calc
    A.mul x 0 = A.mul x (0 + 0) := by rw [add_zero]
    _ = A.mul x 0 + A.mul x 0 := A.left_distrib x 0 0
    _ = 0 := BinaryBibrace.add_self_eq_zero_of_zmod_two (A.mul x 0)

/-- Commutativity of multiplication in `BinaryAlternatingAlgebraOp`: $x \cdot y = y \cdot x$. -/
theorem mul_comm (A : BinaryAlternatingAlgebraOp R) (x y : R) : A.mul x y = A.mul y x := by
  apply BinaryBibrace.eq_of_add_eq_zero_of_zmod_two
  have h := A.mul_self (x + y)
  rw [A.right_distrib, A.left_distrib, A.left_distrib, A.mul_self x, A.mul_self y,
    zero_add, add_zero] at h
  exact h

/-- Right-normed triple products vanish: $x \cdot (y \cdot z) = 0$. -/
@[simp, grind =]
theorem mul_mul_zero_right (A : BinaryAlternatingAlgebraOp R) (x y z : R) :
    A.mul x (A.mul y z) = 0 := by
  rw [A.mul_comm x (A.mul y z), A.mul_mul_zero]

/-- Associativity of `A.mul`, since both $(x \cdot y) \cdot z$ and $x \cdot (y \cdot z)$ vanish. -/
theorem mul_assoc (A : BinaryAlternatingAlgebraOp R) (x y z : R) :
    A.mul (A.mul x y) z = A.mul x (A.mul y z) := by
  rw [A.mul_mul_zero, A.mul_mul_zero_right]

@[simp, grind =]
theorem smul_mul (A : BinaryAlternatingAlgebraOp R) (c : ZMod 2) (x y : R) :
    A.mul (c • x) y = c • A.mul x y := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

@[simp, grind =]
theorem mul_smul (A : BinaryAlternatingAlgebraOp R) (c : ZMod 2) (x y : R) :
    A.mul x (c • y) = c • A.mul x y := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

/-! #### Ring carrier `AlgSpace` -/

/-- Type synonym for $R$ endowed with the `NonUnitalCommRing` and `IsBinaryAlternatingAlgebra`
structure specified by `A : BinaryAlternatingAlgebraOp R`. -/
def AlgSpace (_A : BinaryAlternatingAlgebraOp R) : Type _ := R

/-- Canonical bijection from $R$ to `A.AlgSpace`. -/
def toAlgSpace (A : BinaryAlternatingAlgebraOp R) : R ≃ A.AlgSpace := Equiv.refl R

/-- Canonical bijection from `A.AlgSpace` back to $R$. -/
def ofAlgSpace (A : BinaryAlternatingAlgebraOp R) : A.AlgSpace ≃ R := Equiv.refl R

@[simp, grind =]
theorem ofAlgSpace_toAlgSpace (A : BinaryAlternatingAlgebraOp R) (x : R) :
    A.ofAlgSpace (A.toAlgSpace x) = x := rfl

@[simp, grind =]
theorem toAlgSpace_ofAlgSpace (A : BinaryAlternatingAlgebraOp R) (x : A.AlgSpace) :
    A.toAlgSpace (A.ofAlgSpace x) = x := rfl

/-- Non-unital commutative ring structure on `A.AlgSpace` combining the additive group of $R$ with
multiplication `A.mul`. -/
instance instNonUnitalCommRingAlgSpace (A : BinaryAlternatingAlgebraOp R) :
    NonUnitalCommRing A.AlgSpace :=
  { (inferInstance : AddCommGroup R) with
    mul := fun x y ↦ A.toAlgSpace (A.mul (A.ofAlgSpace x) (A.ofAlgSpace y))
    left_distrib := A.left_distrib
    right_distrib := A.right_distrib
    zero_mul := A.zero_mul
    mul_zero := A.mul_zero
    mul_assoc := A.mul_assoc
    mul_comm := A.mul_comm }

/-- Inherited `Module (ZMod 2)` vector space structure on `A.AlgSpace`. -/
instance instModuleZModTwoAlgSpace (A : BinaryAlternatingAlgebraOp R) :
    Module (ZMod 2) A.AlgSpace := (inferInstance : Module (ZMod 2) R)

/-- `A.AlgSpace` is a binary alternating algebra. -/
instance instIsBinaryAlternatingAlgebraAlgSpace (A : BinaryAlternatingAlgebraOp R) :
    IsBinaryAlternatingAlgebra A.AlgSpace where
  mul_self := A.mul_self
  mul_mul_zero := A.mul_mul_zero

@[simp, grind =]
theorem ofAlgSpace_zero (A : BinaryAlternatingAlgebraOp R) : A.ofAlgSpace 0 = 0 := rfl

@[simp, grind =]
theorem toAlgSpace_zero (A : BinaryAlternatingAlgebraOp R) : A.toAlgSpace 0 = 0 := rfl

@[simp, grind =]
theorem ofAlgSpace_add (A : BinaryAlternatingAlgebraOp R) (x y : A.AlgSpace) :
    A.ofAlgSpace (x + y) = A.ofAlgSpace x + A.ofAlgSpace y := rfl

@[simp, grind =]
theorem toAlgSpace_add (A : BinaryAlternatingAlgebraOp R) (x y : R) :
    A.toAlgSpace (x + y) = A.toAlgSpace x + A.toAlgSpace y := rfl

@[simp, grind =]
theorem ofAlgSpace_mul (A : BinaryAlternatingAlgebraOp R) (x y : A.AlgSpace) :
    A.ofAlgSpace (x * y) = A.mul (A.ofAlgSpace x) (A.ofAlgSpace y) := rfl

@[simp, grind =]
theorem toAlgSpace_mul (A : BinaryAlternatingAlgebraOp R) (x y : R) :
    A.toAlgSpace (A.mul x y) = A.toAlgSpace x * A.toAlgSpace y := rfl

@[simp, grind =]
theorem ofAlgSpace_smul (A : BinaryAlternatingAlgebraOp R) (c : ZMod 2) (x : A.AlgSpace) :
    A.ofAlgSpace (c • x) = c • A.ofAlgSpace x := rfl

@[simp, grind =]
theorem toAlgSpace_smul (A : BinaryAlternatingAlgebraOp R) (c : ZMod 2) (x : R) :
    A.toAlgSpace (c • x) = c • A.toAlgSpace x := rfl

/-- Canonical $\mathbb{F}_2$-linear equivalence between $R$ and `A.AlgSpace`. -/
def toAlgSpaceLinearEquiv (A : BinaryAlternatingAlgebraOp R) : R ≃ₗ[ZMod 2] A.AlgSpace where
  toFun := A.toAlgSpace
  invFun := A.ofAlgSpace
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (R) in
/-- The zero-multiplication binary alternating algebra operation on $R$. -/
def trivial : BinaryAlternatingAlgebraOp R where
  mul _ _ := 0
  left_distrib _ _ _ := (add_zero 0).symm
  right_distrib _ _ _ := (add_zero 0).symm
  mul_self _ := rfl
  mul_mul_zero _ _ _ := rfl

@[simp, grind =]
theorem trivial_mul (x y : R) : (trivial R).mul x y = 0 := rfl

/-- Convert a binary alternating algebra operation `A` on $R$ into its corresponding binary bibrace
operation via $x \circ y = x + y + x \cdot y$. -/
def toBibraceOp (A : BinaryAlternatingAlgebraOp R) : BinaryBibraceOp R where
  circ x y := x + y + A.mul x y
  ident := 0
  circ_assoc x y z := by
    rw [A.right_distrib, A.right_distrib, A.mul_mul_zero, add_zero,
      A.left_distrib, A.left_distrib, A.mul_mul_zero_right, add_zero]
    abel
  circ_comm x y := by rw [add_comm x y, A.mul_comm x y]
  circ_ident x := by rw [add_zero, A.mul_zero, add_zero]
  circ_self x := by rw [BinaryBibrace.add_self_eq_zero_of_zmod_two, A.mul_self, add_zero]
  add_circ x y z := by
    rw [A.right_distrib]
    have hzz : z + z = 0 := BinaryBibrace.add_self_eq_zero_of_zmod_two z
    calc
      x + y + z + (A.mul x z + A.mul y z) =
          x + y + (z + (z + z)) + (A.mul x z + A.mul y z) := by rw [hzz, add_zero]
      _ = x + z + A.mul x z + z + (y + z + A.mul y z) := by abel
  circ_add_eq x y z := by
    have h1 : x + z + z + A.mul (x + z) z = x + A.mul x z := by
      rw [add_assoc x z z, BinaryBibrace.add_self_eq_zero_of_zmod_two, add_zero,
        A.right_distrib, A.mul_self, add_zero]
    rw [h1, A.right_distrib, A.left_distrib, A.left_distrib, A.mul_mul_zero, A.mul_mul_zero,
      add_zero, add_zero]
    have hxz : A.mul x z + A.mul x z = 0 :=
      BinaryBibrace.add_self_eq_zero_of_zmod_two (A.mul x z)
    calc
      x + y + A.mul x y + z = x + y + z + A.mul x y + (A.mul x z + A.mul x z) := by
        rw [hxz, add_zero]; abel
      _ = x + A.mul x z + (y + z) + (A.mul x y + A.mul x z) := by abel

/-- Definitional unfolding of `BinaryAlternatingAlgebraOp.toBibraceOp`. -/
theorem toBibraceOp_def (A : BinaryAlternatingAlgebraOp R) :
    A.toBibraceOp =
      { circ := fun x y ↦ x + y + A.mul x y, ident := 0,
        circ_assoc := A.toBibraceOp.circ_assoc, circ_comm := A.toBibraceOp.circ_comm,
        circ_ident := A.toBibraceOp.circ_ident, circ_self := A.toBibraceOp.circ_self,
        add_circ := A.toBibraceOp.add_circ, circ_add_eq := A.toBibraceOp.circ_add_eq } := rfl

@[simp, grind =]
theorem toBibraceOp_circ (A : BinaryAlternatingAlgebraOp R) (x y : R) :
    A.toBibraceOp.circ x y = x + y + A.mul x y := rfl

@[simp, grind =]
theorem toBibraceOp_ident (A : BinaryAlternatingAlgebraOp R) : A.toBibraceOp.ident = 0 := rfl

end Basic

/-- Extract the bundled `BinaryAlternatingAlgebraOp R` from an `IsBinaryAlternatingAlgebra R`
instance. -/
def ofIsBinaryAlternatingAlgebra (R : Type*) [NonUnitalRing R] [Module (ZMod 2) R]
    [IsBinaryAlternatingAlgebra R] : BinaryAlternatingAlgebraOp R where
  mul := (· * ·)
  left_distrib := mul_add
  right_distrib := add_mul
  mul_self := IsBinaryAlternatingAlgebra.mul_self
  mul_mul_zero := IsBinaryAlternatingAlgebra.mul_mul_zero

@[simp, grind =]
theorem ofIsBinaryAlternatingAlgebra_mul {R : Type*} [NonUnitalRing R] [Module (ZMod 2) R]
    [IsBinaryAlternatingAlgebra R] (x y : R) :
    (ofIsBinaryAlternatingAlgebra R).mul x y = x * y := rfl

end BinaryAlternatingAlgebraOp

namespace BinaryBibraceOp

section BibraceAlgebraEquivalence

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]

private lemma mul_right_distrib_of_bibrace (B : BinaryBibraceOp R) (x y z : R) :
    x + y + z + B.circ (x + y) z = (x + z + B.circ x z) + (y + z + B.circ y z) := by
  rw [B.add_circ x y z]; abel

private lemma mul_left_distrib_of_bibrace (B : BinaryBibraceOp R) (x y z : R) :
    x + (y + z) + B.circ x (y + z) = (x + y + B.circ x y) + (x + z + B.circ x z) := by
  rw [B.circ_add x y z]; abel

private lemma circ_eq_add_add_raw_mul (B : BinaryBibraceOp R) (a b : R) :
    B.circ a b = a + b + (a + b + B.circ a b) := by
  calc
    B.circ a b = (a + a) + (b + b) + B.circ a b := by
      rw [BinaryBibrace.add_self_eq_zero_of_zmod_two,
        BinaryBibrace.add_self_eq_zero_of_zmod_two, zero_add, zero_add]
    _ = a + b + (a + b + B.circ a b) := by abel

/-- Convert a binary bibrace operation `B` on $R$ into its corresponding binary alternating algebra
operation via $x \cdot y = x + y + x \circ y$. -/
def toAlternatingAlgebraOp (B : BinaryBibraceOp R) : BinaryAlternatingAlgebraOp R where
  mul x y := x + y + B.circ x y
  left_distrib x y z := by exact mul_left_distrib_of_bibrace B x y z
  right_distrib x y z := by exact mul_right_distrib_of_bibrace B x y z
  mul_self x := by
    rw [BinaryBibrace.add_self_eq_zero_of_zmod_two, B.circ_self_eq_zero, add_zero]
  mul_mul_zero x y z := by
    let m : R → R → R := fun a b ↦ a + b + B.circ a b
    change m (m x y) z = 0
    have hm_right : ∀ a b c : R, m (a + b) c = m a c + m b c := mul_right_distrib_of_bibrace B
    have hm_left : ∀ a b c : R, m a (b + c) = m a b + m a c := mul_left_distrib_of_bibrace B
    have hm_self : ∀ a : R, m a a = 0 := fun a ↦ by
      dsimp only [m]
      rw [BinaryBibrace.add_self_eq_zero_of_zmod_two, B.circ_self_eq_zero, add_zero]
    have hm_zero : ∀ a : R, m a 0 = 0 := fun a ↦ by
      dsimp only [m]
      rw [add_zero, B.circ_zero, BinaryBibrace.add_self_eq_zero_of_zmod_two]
    have hcirc_m : ∀ a b : R, B.circ a b = a + b + m a b := circ_eq_add_add_raw_mul B
    have hsum_zero : ∀ v : R, m (m x y) v + m (m x y) y = 0 := fun v ↦ by
      have h_id := B.circ_add_eq x v y
      have hw : B.circ (x + y) y = x + m x y := by
        rw [hcirc_m (x + y) y, hm_right x y y, hm_self y, add_zero, add_assoc x y y,
          BinaryBibrace.add_self_eq_zero_of_zmod_two, add_zero]
      rw [hw, hcirc_m (x + m x y) (v + y), hm_right x (m x y) (v + y),
        hm_left x v y, hm_left (m x y) v y, hcirc_m x v] at h_id
      have hxy2 : m x y + m x y = 0 := BinaryBibrace.add_self_eq_zero_of_zmod_two (m x y)
      have h_rearr :
          x + m x y + (v + y) + (m x v + m x y + (m (m x y) v + m (m x y) y)) =
            (x + v + m x v + y) + (m (m x y) v + m (m x y) y) := by
        calc
          x + m x y + (v + y) + (m x v + m x y + (m (m x y) v + m (m x y) y)) =
              (x + v + m x v + y) + (m x y + m x y) + (m (m x y) v + m (m x y) y) := by abel
          _ = (x + v + m x v + y) + (m (m x y) v + m (m x y) y) := by rw [hxy2, add_zero]
      rw [h_rearr] at h_id
      exact add_left_cancel (by simpa only [add_zero] using h_id.symm)
    have hy0 : m (m x y) y = 0 := by simpa only [hm_zero (m x y), zero_add] using hsum_zero 0
    simpa only [hy0, add_zero] using hsum_zero z

/-- Definitional unfolding of `BinaryBibraceOp.toAlternatingAlgebraOp`. -/
theorem toAlternatingAlgebraOp_def (B : BinaryBibraceOp R) :
    B.toAlternatingAlgebraOp =
      { mul := fun x y ↦ x + y + B.circ x y,
        left_distrib := B.toAlternatingAlgebraOp.left_distrib,
        right_distrib := B.toAlternatingAlgebraOp.right_distrib,
        mul_self := B.toAlternatingAlgebraOp.mul_self,
        mul_mul_zero := B.toAlternatingAlgebraOp.mul_mul_zero } := rfl

@[simp, grind =]
theorem toAlternatingAlgebraOp_mul (B : BinaryBibraceOp R) (x y : R) :
    B.toAlternatingAlgebraOp.mul x y = x + y + B.circ x y := rfl

variable (R) in
/-- Canonical involutive bijection between binary bibrace structures and binary alternating algebra
structures on an $\mathbb{F}_2$-vector space $R$, given by $x \cdot y = x + y + x \circ y$ and
$x \circ y = x + y + x \cdot y$. -/
def equivAlternatingAlgebraOp : BinaryBibraceOp R ≃ BinaryAlternatingAlgebraOp R where
  toFun := toAlternatingAlgebraOp
  invFun := BinaryAlternatingAlgebraOp.toBibraceOp
  left_inv B := by
    ext x y
    · exact (circ_eq_add_add_raw_mul B x y).symm
    · exact B.ident_eq_zero.symm
  right_inv A := by
    ext x y
    calc
      x + y + (x + y + A.mul x y) = (x + x) + (y + y) + A.mul x y := by abel
      _ = A.mul x y := by
        rw [BinaryBibrace.add_self_eq_zero_of_zmod_two,
          BinaryBibrace.add_self_eq_zero_of_zmod_two, zero_add, zero_add]

variable (R) in
/-- Definitional unfolding of `BinaryBibraceOp.equivAlternatingAlgebraOp`. -/
theorem equivAlternatingAlgebraOp_def :
    equivAlternatingAlgebraOp R =
      { toFun := toAlternatingAlgebraOp, invFun := BinaryAlternatingAlgebraOp.toBibraceOp,
        left_inv := (equivAlternatingAlgebraOp R).left_inv,
        right_inv := (equivAlternatingAlgebraOp R).right_inv } := rfl

@[simp, grind =]
theorem equivAlternatingAlgebraOp_apply_mul (B : BinaryBibraceOp R) (x y : R) :
    (equivAlternatingAlgebraOp R B).mul x y = x + y + B.circ x y := rfl

@[simp, grind =]
theorem equivAlternatingAlgebraOp_symm_apply_circ (A : BinaryAlternatingAlgebraOp R) (x y : R) :
    ((equivAlternatingAlgebraOp R).symm A).circ x y = x + y + A.mul x y := rfl

@[simp, grind =]
theorem equivAlternatingAlgebraOp_symm_apply_ident (A : BinaryAlternatingAlgebraOp R) :
    ((equivAlternatingAlgebraOp R).symm A).ident = 0 := rfl

/-- Recovery of `B.circ x y` from the associated binary alternating algebra product. -/
theorem circ_eq_add_add_mul (B : BinaryBibraceOp R) (x y : R) :
    B.circ x y = x + y + (equivAlternatingAlgebraOp R B).mul x y :=
  circ_eq_add_add_raw_mul B x y

@[simp, grind =]
theorem equivAlternatingAlgebraOp_trivial :
    equivAlternatingAlgebraOp R (trivial R) = BinaryAlternatingAlgebraOp.trivial R := by
  ext x y
  simp only [equivAlternatingAlgebraOp_apply_mul, trivial_circ,
    BinaryAlternatingAlgebraOp.trivial_mul]
  calc
    x + y + (x + y) = (x + x) + (y + y) := by abel
    _ = 0 := by
      rw [BinaryBibrace.add_self_eq_zero_of_zmod_two,
        BinaryBibrace.add_self_eq_zero_of_zmod_two, add_zero]

end BibraceAlgebraEquivalence

end BinaryBibraceOp

namespace BinaryBibraceEquiv

section AlgSpaceEquiv

variable {R S : Type*} [AddCommGroup R] [Module (ZMod 2) R]
  [AddCommGroup S] [Module (ZMod 2) S]

/-- Canonical equivalence between bundled binary bibrace isomorphisms `BinaryBibraceEquiv B₁ B₂`
and ring isomorphisms between the associated binary alternating algebras `AlgSpace`. -/
def equivAlgSpaceRingEquiv (B₁ : BinaryBibraceOp R) (B₂ : BinaryBibraceOp S) :
    BinaryBibraceEquiv B₁ B₂ ≃
      ((BinaryBibraceOp.equivAlternatingAlgebraOp R B₁).AlgSpace ≃+*
        (BinaryBibraceOp.equivAlternatingAlgebraOp S B₂).AlgSpace) where
  toFun e :=
    let A₁ := BinaryBibraceOp.equivAlternatingAlgebraOp R B₁
    let A₂ := BinaryBibraceOp.equivAlternatingAlgebraOp S B₂
    { toFun := fun x ↦ A₂.toAlgSpace (e (A₁.ofAlgSpace x))
      invFun := fun y ↦ A₁.toAlgSpace (e.symm (A₂.ofAlgSpace y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_add' := fun x y ↦ by simp [map_add]
      map_mul' := fun x y ↦ by
        change A₂.toAlgSpace (e (A₁.ofAlgSpace x + A₁.ofAlgSpace y +
            B₁.circ (A₁.ofAlgSpace x) (A₁.ofAlgSpace y))) =
          A₂.toAlgSpace (e (A₁.ofAlgSpace x) + e (A₁.ofAlgSpace y) +
            B₂.circ (e (A₁.ofAlgSpace x)) (e (A₁.ofAlgSpace y)))
        simp only [map_add, e.map_circ] }
  invFun f :=
    let A₁ := BinaryBibraceOp.equivAlternatingAlgebraOp R B₁
    let A₂ := BinaryBibraceOp.equivAlternatingAlgebraOp S B₂
    let lf := BinaryAlternatingAlgebra.toZModTwoLinearEquiv f
    { toLinearEquiv := A₁.toAlgSpaceLinearEquiv.trans (lf.trans A₂.toAlgSpaceLinearEquiv.symm)
      map_circ' := fun x y ↦ by
        change A₂.ofAlgSpace (f (A₁.toAlgSpace (B₁.circ x y))) =
          B₂.circ (A₂.ofAlgSpace (f (A₁.toAlgSpace x))) (A₂.ofAlgSpace (f (A₁.toAlgSpace y)))
        rw [B₁.circ_eq_add_add_mul x y, B₂.circ_eq_add_add_mul]
        change A₂.ofAlgSpace (f (A₁.toAlgSpace x + A₁.toAlgSpace y +
            A₁.toAlgSpace x * A₁.toAlgSpace y)) =
          A₂.ofAlgSpace (f (A₁.toAlgSpace x)) + A₂.ofAlgSpace (f (A₁.toAlgSpace y)) +
            A₂.ofAlgSpace (f (A₁.toAlgSpace x) * f (A₁.toAlgSpace y))
        rw [map_add f, map_add f, map_mul f, A₂.ofAlgSpace_add, A₂.ofAlgSpace_add] }
  left_inv e := by ext x; rfl
  right_inv f := by ext x; rfl

@[simp, grind =]
theorem ofAlgSpace_equivAlgSpaceRingEquiv_apply (B₁ : BinaryBibraceOp R) (B₂ : BinaryBibraceOp S)
    (e : BinaryBibraceEquiv B₁ B₂)
    (x : (BinaryBibraceOp.equivAlternatingAlgebraOp R B₁).AlgSpace) :
    (BinaryBibraceOp.equivAlternatingAlgebraOp S B₂).ofAlgSpace
      (equivAlgSpaceRingEquiv B₁ B₂ e x) =
      e ((BinaryBibraceOp.equivAlternatingAlgebraOp R B₁).ofAlgSpace x) := rfl

@[simp, grind =]
theorem equivAlgSpaceRingEquiv_symm_apply (B₁ : BinaryBibraceOp R) (B₂ : BinaryBibraceOp S)
    (f : (BinaryBibraceOp.equivAlternatingAlgebraOp R B₁).AlgSpace ≃+*
      (BinaryBibraceOp.equivAlternatingAlgebraOp S B₂).AlgSpace)
    (x : R) :
    (equivAlgSpaceRingEquiv B₁ B₂).symm f x =
      (BinaryBibraceOp.equivAlternatingAlgebraOp S B₂).ofAlgSpace
        (f ((BinaryBibraceOp.equivAlternatingAlgebraOp R B₁).toAlgSpace x)) := rfl

end AlgSpaceEquiv

end BinaryBibraceEquiv

namespace BinaryBibraceOp

/-- Two binary bibraces $(R, +, B_1)$ and $(S, +, B_2)$ are isomorphic if and only if their
associated binary alternating algebras are isomorphic as rings. -/
theorem nonempty_equiv_iff_algSpace_ringEquiv {R S : Type*} [AddCommGroup R] [Module (ZMod 2) R]
    [AddCommGroup S] [Module (ZMod 2) S] (B₁ : BinaryBibraceOp R) (B₂ : BinaryBibraceOp S) :
    Nonempty (BinaryBibraceEquiv B₁ B₂) ↔
      Nonempty
        ((BinaryBibraceOp.equivAlternatingAlgebraOp R B₁).AlgSpace ≃+*
          (BinaryBibraceOp.equivAlternatingAlgebraOp S B₂).AlgSpace) :=
  (BinaryBibraceEquiv.equivAlgSpaceRingEquiv B₁ B₂).nonempty_congr

end BinaryBibraceOp

/-! ### 6. Concrete nontrivial 3-dimensional binary bibrace witness -/

namespace BinaryBibrace

/-- The nontrivial $3$-dimensional binary alternating algebra operation on `Fin 3 → ZMod 2` with
multiplication $(x_0, x_1, x_2) \cdot (y_0, y_1, y_2) = (0, 0, x_0 y_1 + x_1 y_0)$. -/
def nontrivialFin3AlternatingAlgebra : BinaryAlternatingAlgebraOp (Fin 3 → ZMod 2) where
  mul x y i := if i = 2 then x 0 * y 1 + x 1 * y 0 else 0
  left_distrib x y z := by
    ext i; simp only [Pi.add_apply]; split_ifs with hi
    · ring
    · rw [add_zero]
  right_distrib x y z := by
    ext i; simp only [Pi.add_apply]; split_ifs with hi
    · ring
    · rw [add_zero]
  mul_self x := by
    ext i; simp only [Pi.zero_apply]; split_ifs with hi
    · rw [mul_comm (x 1) (x 0)]; exact add_self_eq_zero_of_zmod_two (x 0 * x 1)
    · rfl
  mul_mul_zero x y z := by
    ext i; simp only [Pi.zero_apply]
    by_cases hi : i = 2
    · have h0 : (0 : Fin 3) ≠ 2 := by decide
      have h1 : (1 : Fin 3) ≠ 2 := by decide
      simp only [hi, h0, h1, ↓reduceIte, zero_mul, add_zero]
    · simp only [hi, ↓reduceIte]

@[simp, grind =]
theorem nontrivialFin3AlternatingAlgebra_mul_apply (x y : Fin 3 → ZMod 2) (i : Fin 3) :
    nontrivialFin3AlternatingAlgebra.mul x y i =
      if i = 2 then x 0 * y 1 + x 1 * y 0 else 0 := rfl

/-- Concrete nontrivial binary bibrace on the $3$-dimensional $\mathbb{F}_2$-vector space
`Fin 3 → ZMod 2`, defined via $(x \circ y)_i = x_i + y_i$ for $i \in \{0, 1\}$ and
$(x \circ y)_2 = x_2 + y_2 + x_0 y_1 + x_1 y_0$. -/
def nontrivialFin3Bibrace : BinaryBibraceOp (Fin 3 → ZMod 2) :=
  (BinaryBibraceOp.equivAlternatingAlgebraOp (Fin 3 → ZMod 2)).symm
    nontrivialFin3AlternatingAlgebra

/-- Definitional unfolding of `BinaryBibrace.nontrivialFin3Bibrace`. -/
theorem nontrivialFin3Bibrace_def :
    nontrivialFin3Bibrace =
      (BinaryBibraceOp.equivAlternatingAlgebraOp (Fin 3 → ZMod 2)).symm
        nontrivialFin3AlternatingAlgebra := rfl

@[simp, grind =]
theorem nontrivialFin3Bibrace_circ_apply (x y : Fin 3 → ZMod 2) (i : Fin 3) :
    nontrivialFin3Bibrace.circ x y i =
      x i + y i + if i = 2 then x 0 * y 1 + x 1 * y 0 else 0 := rfl

/-- `nontrivialFin3Bibrace` is genuinely distinct from the trivial binary bibrace on
`Fin 3 → ZMod 2`. -/
theorem nontrivialFin3Bibrace_ne_trivial :
    nontrivialFin3Bibrace ≠ BinaryBibraceOp.trivial (Fin 3 → ZMod 2) := by
  intro h
  let e₀ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
  have hval : nontrivialFin3Bibrace.circ e₀ e₁ 2 =
      (BinaryBibraceOp.trivial (Fin 3 → ZMod 2)).circ e₀ e₁ 2 := by rw [h]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hlhs : nontrivialFin3Bibrace.circ e₀ e₁ 2 = 1 := by
    simp only [nontrivialFin3Bibrace_circ_apply, e₀, e₁, h20, h21, h10, h01, ↓reduceIte,
      zero_add, add_zero, mul_one, mul_zero]
  have hrhs : (BinaryBibraceOp.trivial (Fin 3 → ZMod 2)).circ e₀ e₁ 2 = 0 := by
    simp only [BinaryBibraceOp.trivial_circ, Pi.add_apply, e₀, e₁, h20, h21, ↓reduceIte, add_zero]
  rw [hlhs, hrhs] at hval
  exact one_ne_zero hval

/-- The square subspace of `nontrivialFin3AlternatingAlgebra.AlgSpace` is nontrivial. -/
theorem squareSubspace_nontrivialFin3AlternatingAlgebra_ne_bot :
    BinaryAlternatingAlgebra.squareSubspace nontrivialFin3AlternatingAlgebra.AlgSpace ≠ ⊥ := by
  intro hbot
  let e₀ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
  have hmem := BinaryAlternatingAlgebra.mul_mem_squareSubspace
    (nontrivialFin3AlternatingAlgebra.toAlgSpace e₀)
    (nontrivialFin3AlternatingAlgebra.toAlgSpace e₁)
  rw [hbot, Submodule.mem_bot] at hmem
  have h2 : nontrivialFin3AlternatingAlgebra.ofAlgSpace
      (nontrivialFin3AlternatingAlgebra.toAlgSpace e₀ *
        nontrivialFin3AlternatingAlgebra.toAlgSpace e₁) 2 = 0 := by rw [hmem]; rfl
  rw [BinaryAlternatingAlgebraOp.ofAlgSpace_mul, BinaryAlternatingAlgebraOp.ofAlgSpace_toAlgSpace,
    BinaryAlternatingAlgebraOp.ofAlgSpace_toAlgSpace] at h2
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp only [nontrivialFin3AlternatingAlgebra_mul_apply, ↓reduceIte, e₀, e₁, h10, h01,
    mul_one, mul_zero, add_zero] at h2
  exact one_ne_zero h2

end BinaryBibrace

end Papers.arxiv_2510_05848
