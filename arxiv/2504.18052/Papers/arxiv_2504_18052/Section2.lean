module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaxi Jiang, Chuangchuang Kang, Jiafeng Lü,
   "Manin triples, bialgebras and Yang-Baxter equation of $A_3$-associative algebras",
   arXiv:2504.18052, https://arxiv.org/abs/2504.18052, DOI:
   https://doi.org/10.1016/j.geomphys.2025.105686. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.A3Associative.Defs
public import PaperLib.Algebra.NonAssociative.A3Associative.Representation
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2.1: $A_3$-Associative Algebras, Representations, and Matched Pairs

This module formalizes Section 2.1 of `A3bialgebras.tex`
(lines 517–850) over a field `K` of characteristic zero (`[Field K] [CharZero K]`) and over `ℂ`,
building on the canonical carriers in `PaperLib.Algebra.A3Associative.Defs` and
`PaperLib.Algebra.A3Associative.Representation`.

## Mathematical contents

- **$A_3$-associative algebras, morphisms, subalgebras, and basic examples**:
  cyclic associator characterization (`a3Associative_iff_cyclic_mul`), invariance under surjective
  homomorphisms (`a3Associative_of_surjective`), algebra equivalences (`a3Associative_of_equiv`),
  and subalgebras (`subalgebra_isA3Associative`), together with inclusions from associative
  algebras (`assoc_isA3Associative`), admissible Poisson algebras over characteristic-zero fields
  (`admissiblePoisson_isA3Associative`), and Lie-admissible algebras
  (`a3Associative_isLieAdmissible`).
- **Representations, adjoint and dual representations**:
  expanded representation equations (`representation_iff_expanded`), associative bimodules as
  $A_3$-associative representations (`assocRep_isRepresentation`), the adjoint representation
  (`adjoint_isRepresentation`), dual action characterization (`dualRep_isRepresentation_iff`),
  negated dual action characterization (`negDual_isRepresentation_iff`),
  failure of `(r* - l*, l*)` in general (`diffDualAction_not_always_representation`), and
  preservation of admissibility under dualization (`admissibleRep_dual`).
- **Admissible $A_3$-associative algebras, coadjoint representation, and pre-Lie collapse**:
  anti-flexibility characterization (`isAdmissibleA3_iff`), the coadjoint representation
  (`coadjoint_isRepresentation`, `coadjoint_isAdmissibleRep`), the two-dimensional complex
  non-associative admissible $A_3$-associative algebra `ComplexExample213`, and collapse of
  left-symmetric (`leftPreLie_assoc_symm`,
  `admissible_leftPreLie_isAssociative`) and right-symmetric (`rightPreLie_assoc_symm`,
  `admissible_rightPreLie_isAssociative`) admissible $A_3$-associative algebras to associative
  algebras.
- **Representation equivalences, matched pairs, and semi-direct products**:
  equivalence of representations (`repEquiv_iff_expanded`),
  bicrossed product characterization of matched pairs
  (`matchedPair_iff_bicrossed_isA3Associative`), semi-direct product characterization
  (`semidirect_isA3Associative_iff`), and admissibility of the adjoint semi-direct product
  (`semidirect_adjoint_isAdmissible`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_18052

open PaperLib

/-! ### 1. $A_3$-Associative Algebras, Homomorphisms, Subalgebras, and Basic Classes -/

section BasicAlgebras

variable {K A A₁ A₂ : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A]
  [NonUnitalNonAssocRing A₁] [Module K A₁]
  [NonUnitalNonAssocRing A₂] [Module K A₂]

/-- Expanded cyclic multiplication characterization of an $A_3$-associative algebra:
`(x * y) * z + (y * z) * x + (z * x) * y = x * (y * z) + y * (z * x) + z * (x * y)`. -/
theorem a3Associative_iff_cyclic_mul :
    A3Associative.IsA3Associative A ↔
      ∀ x y z : A,
        (x * y) * z + (y * z) * x + (z * x) * y =
          x * (y * z) + y * (z * x) + z * (x * y) :=
  A3Associative.isA3Associative_iff

/-- A `K`-linear map `φ : A₁ →ₗ[K] A₂` defines a homomorphism of $A_3$-associative algebras
(`A₁ →ₙₐ[K] A₂`) when `φ (x * y) = φ x * φ y` for all `x, y : A₁`. -/
theorem hom_map_mul (φ : A₁ →ₙₐ[K] A₂) (x y : A₁) :
    φ (x * y) = φ x * φ y :=
  map_mul φ x y

/-- A surjective homomorphism of non-unital `K`-algebras pushes forward the $A_3$-associative
identity. -/
theorem a3Associative_of_surjective [A3Associative.IsA3Associative A₁] (φ : A₁ →ₙₐ[K] A₂)
    (hφ : Function.Surjective φ) : A3Associative.IsA3Associative A₂ :=
  A3Associative.isA3Associative_of_surjective hφ

/-- A bijective homomorphism `φ : A₁ →ₙₐ[K] A₂` of non-unital `K`-algebras transfers the
$A_3$-associative property from `A₁` to `A₂`. -/
theorem a3Associative_of_equiv [A3Associative.IsA3Associative A₁] (φ : A₁ →ₙₐ[K] A₂)
    (hφ : Function.Bijective φ) : A3Associative.IsA3Associative A₂ :=
  A3Associative.isA3Associative_of_surjective hφ.surjective

/-- Every non-unital subalgebra of an $A_3$-associative `K`-algebra is itself an
$A_3$-associative `K`-algebra. -/
theorem subalgebra_isA3Associative [A3Associative.IsA3Associative A] (S : NonUnitalSubalgebra K A) :
    A3Associative.IsA3Associative S :=
  A3Associative.IsA3Associative.nonUnitalSubalgebra S

/-- Every associative non-unital `K`-algebra is an $A_3$-associative `K`-algebra: rotating
`(x * y) * z = x * (y * z)` cyclically and summing yields the $A_3$-associative identity. -/
theorem assoc_isA3Associative {B : Type*} [NonUnitalRing B] :
    A3Associative.IsA3Associative B :=
  A3Associative.instIsA3AssociativeOfNonUnitalRing

/-- Expanded defining identity of an admissible Poisson `K`-algebra. -/
theorem admissiblePoisson_iff_expanded :
    A3Associative.IsAdmissiblePoisson A ↔
      ∀ x y z : A,
        (3 : K) • ((x * y) * z) =
          (3 : K) • (x * (y * z)) + (x * z) * y + (y * z) * x -
            (y * x) * z - (z * x) * y := by
  rw [A3Associative.isAdmissiblePoisson_iff]
  have h3 : ∀ u : A, (3 : K) • u = 3 • u := fun u ↦ by
    rw [← Nat.cast_ofNat (n := 3) (R := K), Nat.cast_smul_eq_nsmul]
  simp only [h3]

/-- Over a field `K` of characteristic zero, every admissible Poisson `K`-algebra is an
$A_3$-associative `K`-algebra. -/
theorem admissiblePoisson_isA3Associative [CharZero K] [A3Associative.IsAdmissiblePoisson A] :
    A3Associative.IsA3Associative A := by
  let _ : Invertible (3 : K) := invertibleOfNonzero (by norm_num)
  exact A3Associative.isA3Associative_of_isAdmissiblePoisson_invertible K

/-- Equivalence between the expanded Lie-admissible associator identity and the Jacobi identity
for the commutator bracket `⁅x, y⁆ = x * y - y * x` on `A3Associative.CommutatorLie A`. -/
theorem lieAdmissible_jacobi_iff :
    (∀ x y z : A,
      (x * y - y * x) * z + (y * z - z * y) * x + (z * x - x * z) * y =
        x * (y * z - z * y) + y * (z * x - x * z) + z * (x * y - y * x)) ↔
      ∀ x y z : A3Associative.CommutatorLie A,
        ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · ext
    have hx := sub_eq_zero.mpr (h x.val y.val z.val)
    simp only [A3Associative.CommutatorLie.add_val, A3Associative.CommutatorLie.lie_val,
      A3Associative.CommutatorLie.zero_val, mul_sub, sub_mul] at hx ⊢
    abel_nf at hx ⊢
    exact hx
  · have hx := congrArg A3Associative.CommutatorLie.val
      (h (⟨x⟩ : A3Associative.CommutatorLie A)
        (⟨y⟩ : A3Associative.CommutatorLie A)
        (⟨z⟩ : A3Associative.CommutatorLie A))
    simp only [A3Associative.CommutatorLie.add_val, A3Associative.CommutatorLie.lie_val,
      A3Associative.CommutatorLie.zero_val, mul_sub, sub_mul] at hx
    apply sub_eq_zero.mp
    simp only [mul_sub, sub_mul]
    abel_nf at hx ⊢
    exact hx

/-- Every $A_3$-associative `K`-algebra is Lie-admissible: its commutator bracket satisfies the
Jacobi identity and equips `A3Associative.CommutatorLie A` with a `LieAlgebra K` structure. -/
theorem a3Associative_isLieAdmissible [A3Associative.IsA3Associative A] [IsScalarTower K A A]
    [SMulCommClass K A A] :
    (∀ x y z : A, ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0) ∧
      Nonempty (LieAlgebra K (A3Associative.CommutatorLie A)) :=
  ⟨A3Associative.IsA3Associative.commutator_jacobi, ⟨inferInstance⟩⟩

end BasicAlgebras

/-! ### 2. Representations, Adjoint Representation, and Dual Actions -/

section Representations

variable {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- Pointwise characterization of a representation `(l, r, V)` of an $A_3$-associative
`K`-algebra `A`. -/
theorem representation_iff_expanded (l r : A →ₗ[K] Module.End K V) :
    A3Associative.IsRepresentation l r ↔
      ∀ x y : A, ∀ v : V,
        l (x * y) v - r (x * y) v + r x (l y v) - l x (l y v) +
          r y (r x v) - l y (r x v) = 0 :=
  A3Associative.isRepresentation_iff_apply

/-- Every representation `(l, r, V)` of an associative `K`-algebra `B` is a representation of `B`
regarded as an $A_3$-associative algebra. -/
theorem assocRep_isRepresentation {B : Type*} [NonUnitalRing B] [Module K B]
    (l r : B →ₗ[K] Module.End K V)
    (hl : ∀ x y : B, ∀ v : V, l (x * y) v = l x (l y v))
    (hr : ∀ x y : B, ∀ v : V, r (x * y) v = r y (r x v))
    (hcomm : ∀ x y : B, ∀ v : V, l x (r y v) = r y (l x v)) :
    A3Associative.IsRepresentation l r :=
  A3Associative.isRepresentation_of_assocBimodule
    (fun x y ↦ LinearMap.ext fun v ↦ hl x y v)
    (fun x y ↦ LinearMap.ext fun v ↦ hr x y v)
    (fun x y ↦ LinearMap.ext fun v ↦ hcomm x y v)

/-- The adjoint pair `(A3Associative.leftMul K A, A3Associative.rightMul K A)` is a
representation of an $A_3$-associative `K`-algebra `A` on itself. -/
theorem adjoint_isRepresentation [A3Associative.IsA3Associative A] [IsScalarTower K A A]
    [SMulCommClass K A A] :
    A3Associative.IsRepresentation (A3Associative.leftMul K A) (A3Associative.rightMul K A) :=
  A3Associative.isRepresentation_adjoint K A

/-- For an associative `K`-algebra `B`, `(leftMul K B, rightMul K B)` is a representation of `B`
both as an associative algebra and as an $A_3$-associative algebra. -/
theorem assoc_adjoint_isRepresentation {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] :
    (∀ x y z : B,
      A3Associative.leftMul K B (x * y) z =
        A3Associative.leftMul K B x (A3Associative.leftMul K B y z)) ∧
    (∀ x y z : B,
      A3Associative.rightMul K B (x * y) z =
        A3Associative.rightMul K B y (A3Associative.rightMul K B x z)) ∧
    (∀ x y z : B,
      A3Associative.leftMul K B x (A3Associative.rightMul K B y z) =
        A3Associative.rightMul K B y (A3Associative.leftMul K B x z)) ∧
    A3Associative.IsRepresentation (A3Associative.leftMul K B) (A3Associative.rightMul K B) :=
  ⟨fun x y z ↦ by simp [mul_assoc],
   fun x y z ↦ by simp [mul_assoc],
   fun x y z ↦ by simp [mul_assoc],
   A3Associative.isRepresentation_adjoint K B⟩

/-- Evaluation formula for the dual left action `A3Associative.dualAction l`. -/
theorem dualAction_eval_left (l : A →ₗ[K] Module.End K V) (x : A)
    (uStar : Module.Dual K V) (v : V) :
    A3Associative.dualAction l x uStar v = uStar (l x v) :=
  A3Associative.dualAction_apply l x uStar v

/-- Evaluation formula for the dual right action `A3Associative.dualAction r`. -/
theorem dualAction_eval_right (r : A →ₗ[K] Module.End K V) (x : A)
    (uStar : Module.Dual K V) (v : V) :
    A3Associative.dualAction r x uStar v = uStar (r x v) :=
  A3Associative.dualAction_apply r x uStar v

/-- Characterization of when the negated dual action
`(-A3Associative.dualAction r, -A3Associative.dualAction l)` is a representation of `A` on
`Module.Dual K V`. -/
theorem negDual_isRepresentation_iff {l r : A →ₗ[K] Module.End K V}
    (h : A3Associative.IsRepresentation l r) :
    A3Associative.IsRepresentation (-A3Associative.dualAction r) (-A3Associative.dualAction l) ↔
      ∀ x y : A,
        (r y ∘ₗ l x - l x ∘ₗ r y) - (r x ∘ₗ l y - l y ∘ₗ r x) =
          (2 : K) • (r y ∘ₗ r x) - (2 : K) • (l x ∘ₗ l y) := by
  rw [h.isRepresentation_negDual_iff_of_free]
  have h2 : ∀ f : Module.End K V, (2 : K) • f = 2 • f := fun f ↦ by
    rw [← Nat.cast_ofNat (n := 2) (R := K), Nat.cast_smul_eq_nsmul]
  simp only [h2]

/-- Characterization of when `(A3Associative.dualAction r, A3Associative.dualAction l)` is a
representation of `A` on `Module.Dual K V`: it holds if and only if `(l, r, V)` satisfies the
admissibility condition `r y (l x v) - l x (r y v) + r x (l y v) - l y (r x v) = 0`. -/
theorem dualRep_isRepresentation_iff {l r : A →ₗ[K] Module.End K V}
    (h : A3Associative.IsRepresentation l r) :
    A3Associative.IsRepresentation (A3Associative.dualAction r) (A3Associative.dualAction l) ↔
      ∀ x y : A, ∀ v : V,
        r y (l x v) - l x (r y v) + r x (l y v) - l y (r x v) = 0 := by
  rw [h.isRepresentation_dual_iff_of_free, A3Associative.isAdmissibleRep_iff_apply]

/-- Over `ℂ`, the two-dimensional non-abelian Lie algebra `A3Associative.NonAbelianLie2D ℂ`
viewed as an $A_3$-associative algebra witnesses that `(r* - l*, l*, A*)` is not automatically a
representation without additional hypotheses. -/
theorem diffDualAction_not_always_representation :
    ¬ A3Associative.IsRepresentation
        (A3Associative.dualAction
            (A3Associative.rightMul ℂ (A := A3Associative.NonAbelianLie2D ℂ)) -
          A3Associative.dualAction
            (A3Associative.leftMul ℂ (A := A3Associative.NonAbelianLie2D ℂ)))
        (A3Associative.dualAction
          (A3Associative.leftMul ℂ (A := A3Associative.NonAbelianLie2D ℂ))) := by
  intro h
  let φ : Module.Dual ℂ (A3Associative.NonAbelianLie2D ℂ) :=
    (A3Associative.NonAbelianLie2D.basis (R := ℂ)).coord 1
  have h0 := DFunLike.congr_fun
    (h.rep_apply A3Associative.NonAbelianLie2D.e₀ A3Associative.NonAbelianLie2D.e₀ φ)
    A3Associative.NonAbelianLie2D.e₁
  have hφ1 : φ A3Associative.NonAbelianLie2D.e₁ = 1 := by
    rw [← A3Associative.NonAbelianLie2D.basis_one (R := ℂ)]
    simp [φ]
  simp [A3Associative.dualAction_apply, A3Associative.leftMul_apply,
    A3Associative.rightMul_apply, hφ1] at h0
  norm_num at h0

/-- Expanded defining identity of an admissible representation `(l, r, V)` of an
$A_3$-associative `K`-algebra `A`. -/
theorem admissibleRep_iff_expanded (l r : A →ₗ[K] Module.End K V) :
    A3Associative.IsAdmissibleRep l r ↔
      ∀ x y : A, ∀ v : V,
        r y (l x v) - l x (r y v) + r x (l y v) - l y (r x v) = 0 :=
  A3Associative.isAdmissibleRep_iff_apply

/-- If `(l, r, V)` is an admissible representation of an $A_3$-associative `K`-algebra `A`, then
`(A3Associative.dualAction r, A3Associative.dualAction l)` is an admissible representation of `A`
on `Module.Dual K V`. -/
theorem admissibleRep_dual {l r : A →ₗ[K] Module.End K V}
    (h : A3Associative.IsRepresentation l r) (hadm : A3Associative.IsAdmissibleRep l r) :
    A3Associative.IsRepresentation (A3Associative.dualAction r) (A3Associative.dualAction l) ∧
      A3Associative.IsAdmissibleRep (A3Associative.dualAction r) (A3Associative.dualAction l) :=
  hadm.dual h

end Representations

/-! ### 3. Admissible $A_3$-Associative Algebras, Coadjoint Representation, and Example -/

section AdmissibleAndExample

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- Characterization of an admissible $A_3$-associative `K`-algebra by the anti-flexible
identity `(x * z) * y - x * (z * y) = y * (z * x) - (y * z) * x`. -/
theorem isAdmissibleA3_iff :
    (A3Associative.IsA3Associative A ∧ A3Associative.IsAntiFlexible A) ↔
      A3Associative.IsA3Associative A ∧
        ∀ x y z : A, (x * z) * y - x * (z * y) = y * (z * x) - (y * z) * x :=
  and_congr_right fun _ ↦ A3Associative.isAntiFlexible_iff

/-- The coadjoint pair
`(A3Associative.dualAction (A3Associative.rightMul K A),`
` A3Associative.dualAction (A3Associative.leftMul K A))`
is a representation of an admissible $A_3$-associative `K`-algebra `A` on `Module.Dual K A`. -/
theorem coadjoint_isRepresentation [A3Associative.IsA3Associative A]
    [A3Associative.IsAntiFlexible A]
    [IsScalarTower K A A] [SMulCommClass K A A] :
    A3Associative.IsRepresentation
      (A3Associative.dualAction (A3Associative.rightMul K A))
      (A3Associative.dualAction (A3Associative.leftMul K A)) :=
  (A3Associative.isRepresentation_adjoint K A).isRepresentation_dual
    (A3Associative.isAdmissibleRep_adjoint K A)

/-- The coadjoint representation of an admissible $A_3$-associative `K`-algebra `A` is itself
an admissible representation on `Module.Dual K A`. -/
theorem coadjoint_isAdmissibleRep [A3Associative.IsAntiFlexible A]
    [IsScalarTower K A A] [SMulCommClass K A A] :
    A3Associative.IsAdmissibleRep
      (A3Associative.dualAction (A3Associative.rightMul K A))
      (A3Associative.dualAction (A3Associative.leftMul K A)) :=
  (A3Associative.isAdmissibleRep_adjoint K A).dual_self

/-- Two-dimensional complex vector space `A = ℂe₁ ⊕ ℂe₂` carrying the commutative non-associative
admissible $A_3$-associative multiplication `e₁ * e₁ = e₁ * e₂ = e₂ * e₁ = e₁ + 2 • e₂`,
`e₂ * e₂ = e₂`. -/
abbrev ComplexExample213 := A3Associative.AdmissibleEx213 ℂ

/-- First basis element `e₁` of `ComplexExample213`. -/
def complexExample213_e₁ : ComplexExample213 := A3Associative.AdmissibleEx213.e₀

/-- Second basis element `e₂` of `ComplexExample213`. -/
def complexExample213_e₂ : ComplexExample213 := A3Associative.AdmissibleEx213.e₁

/-- `ComplexExample213` has complex vector space dimension `2`. -/
theorem complexExample213_finrank : Module.finrank ℂ ComplexExample213 = 2 := by
  rw [Module.finrank_eq_card_basis (A3Associative.AdmissibleEx213.basis (R := ℂ)), Fintype.card_fin]

/-- Multiplication table of `ComplexExample213` on the basis `{e₁, e₂}`. -/
theorem complexExample213_mul_table :
    complexExample213_e₁ * complexExample213_e₁ =
      complexExample213_e₁ + (2 : ℂ) • complexExample213_e₂ ∧
    complexExample213_e₁ * complexExample213_e₂ =
      complexExample213_e₁ + (2 : ℂ) • complexExample213_e₂ ∧
    complexExample213_e₂ * complexExample213_e₁ =
      complexExample213_e₁ + (2 : ℂ) • complexExample213_e₂ ∧
    complexExample213_e₂ * complexExample213_e₂ = complexExample213_e₂ :=
  ⟨A3Associative.AdmissibleEx213.e₀_mul_e₀,
   A3Associative.AdmissibleEx213.e₀_mul_e₁,
   A3Associative.AdmissibleEx213.e₁_mul_e₀,
   A3Associative.AdmissibleEx213.e₁_mul_e₁⟩

/-- `ComplexExample213` is an $A_3$-associative complex algebra. -/
theorem complexExample213_isA3Associative : A3Associative.IsA3Associative ComplexExample213 :=
  inferInstance

/-- `ComplexExample213` is an anti-flexible (hence admissible) $A_3$-associative complex algebra. -/
theorem complexExample213_isAntiFlexible : A3Associative.IsAntiFlexible ComplexExample213 :=
  inferInstance

/-- Explicit non-associativity calculation `(e₁ * e₂) * e₂ - e₁ * (e₂ * e₂) = 2 • e₂ ≠ 0` in
`ComplexExample213`. -/
theorem complexExample213_associator_ne_zero :
    (complexExample213_e₁ * complexExample213_e₂) * complexExample213_e₂ -
        complexExample213_e₁ * (complexExample213_e₂ * complexExample213_e₂) =
      (2 : ℂ) • complexExample213_e₂ ∧
    (complexExample213_e₁ * complexExample213_e₂) * complexExample213_e₂ -
        complexExample213_e₁ * (complexExample213_e₂ * complexExample213_e₂) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simpa [associator_apply, complexExample213_e₁, complexExample213_e₂] using
      (A3Associative.AdmissibleEx213.associator_e₀_e₁_e₁ (R := ℂ))
  · simpa [associator_apply, complexExample213_e₁, complexExample213_e₂] using
      (A3Associative.AdmissibleEx213.associator_e₀_e₁_e₁_ne_zero (R := ℂ))

/-- `ComplexExample213` is not an associative complex algebra. -/
theorem complexExample213_not_associative :
    ¬ Std.Associative (· * · : ComplexExample213 → ComplexExample213 → ComplexExample213) :=
  A3Associative.AdmissibleEx213.not_associative (R := ℂ)

end AdmissibleAndExample

/-! ### 4. Collapse of Left-Symmetric and Right-Symmetric Admissible $A_3$-Associative Algebras -/

section PreLieCollapse

variable {K A : Type*} [Field K]

/-- Defining left-symmetric (left pre-Lie) identity
`(x * y) * z - x * (y * z) = (y * x) * z - y * (x * z)`. -/
theorem leftPreLie_assoc_symm [LeftPreLieRing A] (x y z : A) :
    (x * y) * z - x * (y * z) = (y * x) * z - y * (x * z) :=
  LeftPreLieRing.assoc_symm x y z

/-- If an admissible $A_3$-associative `K`-algebra is also left-symmetric, then its multiplication
is associative. -/
theorem admissible_leftPreLie_isAssociative [LeftPreLieRing A]
    [A3Associative.IsA3Associative A] [A3Associative.IsAntiFlexible A] (x y z : A) :
    (x * y) * z = x * (y * z) :=
  sub_eq_zero.mp (A3Associative.IsA3Associative.associator_eq_zero_of_leftPreLie x y z)

/-- Bundled associative `NonUnitalRing` structure on a left-symmetric admissible
$A_3$-associative `K`-algebra. -/
@[instance_reducible]
def admissible_leftPreLie_toNonUnitalRing [LeftPreLieRing A]
    [A3Associative.IsA3Associative A] [A3Associative.IsAntiFlexible A] : NonUnitalRing A :=
  A3Associative.IsA3Associative.toNonUnitalRingOfLeftPreLie

/-- Defining right-symmetric (right pre-Lie) identity
`(x * y) * z - x * (y * z) = (x * z) * y - x * (z * y)`. -/
theorem rightPreLie_assoc_symm [RightPreLieRing A] (x y z : A) :
    (x * y) * z - x * (y * z) = (x * z) * y - x * (z * y) :=
  RightPreLieRing.assoc_symm x y z

/-- If an admissible $A_3$-associative `K`-algebra is also right-symmetric, then its multiplication
is associative. -/
theorem admissible_rightPreLie_isAssociative [RightPreLieRing A]
    [A3Associative.IsA3Associative A] [A3Associative.IsAntiFlexible A] (x y z : A) :
    (x * y) * z = x * (y * z) :=
  sub_eq_zero.mp (A3Associative.IsA3Associative.associator_eq_zero_of_rightPreLie x y z)

/-- Bundled associative `NonUnitalRing` structure on a right-symmetric admissible
$A_3$-associative `K`-algebra. -/
@[instance_reducible]
def admissible_rightPreLie_toNonUnitalRing [RightPreLieRing A]
    [A3Associative.IsA3Associative A] [A3Associative.IsAntiFlexible A] : NonUnitalRing A :=
  A3Associative.IsA3Associative.toNonUnitalRingOfRightPreLie

end PreLieCollapse

/-! ### 5. Equivalence of Representations, Matched Pairs, and Semi-Direct Products -/

section MatchedPairsAndSemidirect

variable {K A B V V' : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A]
  [NonUnitalNonAssocRing B] [Module K B]
  [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V']

/-- Equivalence of two representations `(l, r, V)` and `(l', r', V')` of an $A_3$-associative
`K`-algebra `A` via a `K`-linear isomorphism `φ : V ≃ₗ[K] V'`. -/
theorem repEquiv_iff_expanded (l r : A →ₗ[K] Module.End K V)
    (l' r' : A →ₗ[K] Module.End K V') (φ : V ≃ₗ[K] V') :
    A3Associative.IsRepEquiv l r l' r' φ ↔
      ∀ x : A, ∀ v : V, φ (l x v) = l' x (φ v) ∧ φ (r x v) = r' x (φ v) :=
  iff_of_eq (A3Associative.isRepEquiv_def l r l' r' φ)

/-- Direct-sum multiplication formula on `A3Associative.Bicrossed lA rA lB rB`:
`(x + a) * (y + b) = (x * y + lB a y + rB b x) + (a * b + lA x b + rA y a)`. -/
theorem bicrossed_mul_formula (lA rA : A →ₗ[K] Module.End K B)
    (lB rB : B →ₗ[K] Module.End K A) (x y : A) (a b : B) :
    (A3Associative.Bicrossed.inl lA rA lB rB x + A3Associative.Bicrossed.inr lA rA lB rB a) *
        (A3Associative.Bicrossed.inl lA rA lB rB y + A3Associative.Bicrossed.inr lA rA lB rB b) =
      A3Associative.Bicrossed.inl lA rA lB rB (x * y + lB a y + rB b x) +
        A3Associative.Bicrossed.inr lA rA lB rB (a * b + lA x b + rA y a) := by
  ext <;> simp

/-- Characterization of matched pairs of $A_3$-associative algebras:
`(A, B, lA, rA, lB, rB)` is a matched pair (meaning `A3Associative.Bicrossed lA rA lB rB` is
$A_3$-associative) if and only if `(lA, rA, B)` is a representation of `A`, `(lB, rB, A)` is a
representation of `B`, and the two coupled compatibility equations hold. -/
theorem matchedPair_iff_bicrossed_isA3Associative [A3Associative.IsA3Associative A]
    [A3Associative.IsA3Associative B]
    (lA rA : A →ₗ[K] Module.End K B) (lB rB : B →ₗ[K] Module.End K A) :
    A3Associative.IsMatchedPair lA rA lB rB ↔
      A3Associative.IsA3Associative (A3Associative.Bicrossed lA rA lB rB) :=
  A3Associative.isMatchedPair_iff_isA3Associative_bicrossed

/-- Semi-direct product multiplication formula on `A3Associative.Semidirect l r`:
`(x + u) * (y + v) = x * y + (l x v + r y u)`. -/
theorem semidirect_mul_formula (l r : A →ₗ[K] Module.End K V) (x y : A) (u v : V) :
    (A3Associative.Semidirect.inl l r x + A3Associative.Semidirect.inr l r u) *
        (A3Associative.Semidirect.inl l r y + A3Associative.Semidirect.inr l r v) =
      A3Associative.Semidirect.inl l r (x * y) +
        A3Associative.Semidirect.inr l r (l x v + r y u) := by
  ext <;> simp

/-- Semi-direct product characterization: for an $A_3$-associative `K`-algebra `A`, `(l, r, V)`
is a representation of `A` if and only if `A3Associative.Semidirect l r` is an
$A_3$-associative `K`-algebra. -/
theorem semidirect_isA3Associative_iff [A3Associative.IsA3Associative A] (l r : A →ₗ[K]
    Module.End K V) :
    A3Associative.IsRepresentation l r ↔
      A3Associative.IsA3Associative (A3Associative.Semidirect l r) :=
  A3Associative.isRepresentation_iff_isA3Associative_semidirect

/-- For an admissible $A_3$-associative `K`-algebra `A`, the adjoint semi-direct product
`A3Associative.Semidirect (A3Associative.leftMul K A) (A3Associative.rightMul K A)` is an
admissible $A_3$-associative `K`-algebra. -/
theorem semidirect_adjoint_isAdmissible [A3Associative.IsA3Associative A]
    [A3Associative.IsAntiFlexible A]
    [IsScalarTower K A A] [SMulCommClass K A A] :
    A3Associative.IsA3Associative
        (A3Associative.Semidirect (A3Associative.leftMul K A) (A3Associative.rightMul K A)) ∧
      A3Associative.IsAntiFlexible
        (A3Associative.Semidirect (A3Associative.leftMul K A) (A3Associative.rightMul K A)) :=
  ⟨A3Associative.IsA3Associative.semidirect_adjoint K A,
   A3Associative.IsAntiFlexible.semidirect_adjoint K A⟩

end MatchedPairsAndSemidirect

end Papers.arxiv_2504_18052
