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

public import PaperLib.Algebra.NonAssociative.A3Associative.Coalgebra
public import PaperLib.Algebra.NonAssociative.A3Associative.Defs
public import PaperLib.Algebra.NonAssociative.A3Associative.ManinTriple
public import PaperLib.Algebra.NonAssociative.A3Associative.Representation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2.2 & Section 3: Quadratic Algebras, Manin Triples, and $A_3$-Associative Bialgebras

This module formalizes Section 2.2 (lines 852–950) and Section 3 (lines 952–1233) of
`A3bialgebras.tex` over a field `K` of characteristic zero
(`[Field K] [CharZero K]`) and over `ℂ`, building on `PaperLib.Algebra.A3Associative.{Defs,
Representation, Coalgebra, ManinTriple}`.

## Mathematical contents

- **Quadratic $A_3$-associative algebras (Section 2.2)**:
  expanded characterization (`quadraticA3_iff`), cyclic invariance
  (`invariantBilin_cyclic_right`), equivalence between the adjoint and
  coadjoint representations along `B^\natural : A ≃ₗ[K] Module.Dual K A`
  (`quadraticA3_adjoint_iff_coadjoint`, `quadraticA3_adjoint_equiv_coadjoint`), quadratic
  structure on the coadjoint semi-direct product `A ⋉_{R*, L*} A*`
  (`coadjointDouble_isQuadraticA3`), and the tensor-form invariance
  criterion (`tensorAdjointOp_formula`, `tensorAdjoint_invariant_iff`).
- **Manin triples of $A_3$-associative algebras (Section 3.1)**:
  expanded Manin triple characterization (`maninTriple_iff`) and the
  equivalence between Manin triples and matched pairs of coadjoint representations
  (`maninTriple_iff_matchedPair`, `maninTriple_dualAlgebra_iff_matchedPair`).
- **$A_3$-associative coalgebras, bialgebras, and the three-way equivalence (Section 3.2)**:
  duality between $A_3$-associative coalgebras and dual $A_3$-associative algebras
  (`a3Coalgebra_iff_dualAlgebra`, `a3Coalgebra_iff_dualMul`), coassociative coalgebras as
  admissible $A_3$-associative coalgebras
  (`coassoc_isCoalgebra`, `coassoc_isAdmissibleCoalgebra`), bialgebra
  compatibility equations (`a3Bialgebra_iff`), duality for admissible
  $A_3$-associative coalgebras (`admissibleCoalgebra_iff_dualAdmissible`,
  `admissibleCoalgebra_iff_dualMulAdmissible`), equivalence between
  coadjoint matched pairs and $A_3$-associative bialgebras (`matchedPair_iff_a3Bialgebra`,
  `matchedPair_iff_a3Bialgebra_of_pairing`), the three-way equivalence
  theorem (`maninTriple_matchedPair_bialgebra_tfae`,
  `maninTriple_matchedPair_bialgebra_tfae_of_pairing`), and the
  two-dimensional complex bialgebra example (`complexExample39Comul`,
  `complexExample39_isBialgebra`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open scoped TensorProduct

public section

namespace Papers.arxiv_2504_18052

open PaperLib

/-! ### 1. Quadratic $A_3$-Associative Algebras (Section 2.2) -/

section QuadraticAlgebras

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- Characterization of a quadratic $A_3$-associative `K`-algebra `(A, ·, B)`: `(A, ·)` is
$A_3$-associative and `B : A →ₗ[K] A →ₗ[K] K` is a nondegenerate symmetric invariant bilinear
form (`B (x * y) z = B x (y * z)`). -/
theorem quadraticA3_iff (B : A →ₗ[K] A →ₗ[K] K) :
    A3Associative.IsQuadraticA3 B ↔
      A3Associative.IsA3Associative A ∧ B.IsSymm ∧ B.Nondegenerate ∧
        ∀ x y z : A, B (x * y) z = B x (y * z) := by
  rw [A3Associative.isQuadraticA3_def, A3Associative.isInvariantBilin_def]

/-- Cyclic invariance `B (x * y) z = B y (z * x)` for a quadratic $A_3$-associative `K`-algebra
`(A, ·, B)`. -/
theorem invariantBilin_cyclic_right {B : A →ₗ[K] A →ₗ[K] K}
    (hQ : A3Associative.IsQuadraticA3 B) (x y z : A) :
    B (x * y) z = B y (z * x) :=
  hQ.isInvariantBilin.cyclic_right hQ.isSymm x y z

/-- Canonical `K`-linear isomorphism `B^\natural : A ≃ₗ[K] Module.Dual K A` induced by a
nondegenerate bilinear form `B : A →ₗ[K] A →ₗ[K] K` on a finite-dimensional `K`-vector space
`A`, characterized by `B^\natural x y = B x y`. -/
noncomputable def bilinDualEquiv [FiniteDimensional K A]
    {B : A →ₗ[K] A →ₗ[K] K} (hNondeg : B.Nondegenerate) :
    A ≃ₗ[K] Module.Dual K A :=
  have hInj : Function.Injective B := fun x y hxy ↦
    sub_eq_zero.mp <| hNondeg.1 (x - y) fun z ↦ by
      rw [map_sub, LinearMap.sub_apply, DFunLike.congr_fun hxy z, sub_self]
  LinearEquiv.ofBijective B
    ⟨hInj,
     (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
       (Subspace.dual_finrank_eq (K := K) (V := A)).symm).mp hInj⟩

/-- Definitional formula for `bilinDualEquiv`. -/
theorem bilinDualEquiv_def [FiniteDimensional K A]
    {B : A →ₗ[K] A →ₗ[K] K} (hNondeg : B.Nondegenerate) :
    bilinDualEquiv hNondeg =
      let hInj : Function.Injective B := fun x y hxy ↦
        sub_eq_zero.mp <| hNondeg.1 (x - y) fun z ↦ by
          rw [map_sub, LinearMap.sub_apply, DFunLike.congr_fun hxy z, sub_self]
      LinearEquiv.ofBijective B
        ⟨hInj,
         (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
           (Subspace.dual_finrank_eq (K := K) (V := A)).symm).mp hInj⟩ := by
  unfold bilinDualEquiv
  rfl

/-- Evaluation formula `bilinDualEquiv hNondeg x y = B x y`. -/
@[simp, grind =] theorem bilinDualEquiv_apply [FiniteDimensional K A]
    {B : A →ₗ[K] A →ₗ[K] K} (hNondeg : B.Nondegenerate) (x y : A) :
    bilinDualEquiv hNondeg x y = B x y := by
  unfold bilinDualEquiv
  rfl

/-- Given a nondegenerate symmetric bilinear form `B` on an $A_3$-associative `K`-algebra `A` and
a `K`-linear isomorphism `e : A ≃ₗ[K] Module.Dual K A` with `e x y = B x y`, `(A, ·, B)` is
quadratic if and only if the adjoint action `(L, R, A)` is equivalent to the coadjoint action
`(R*, L*, A*)` via `e`. -/
theorem quadraticA3_adjoint_iff_coadjoint [A3Associative.IsA3Associative A] [IsScalarTower K A A]
    [SMulCommClass K A A] {B : A →ₗ[K] A →ₗ[K] K} (hSymm : B.IsSymm)
    (hNondeg : B.Nondegenerate) (e : A ≃ₗ[K] Module.Dual K A)
    (he : ∀ x y : A, e x y = B x y) :
    A3Associative.IsQuadraticA3 B ↔
      A3Associative.IsRepEquiv (A3Associative.leftMul K A) (A3Associative.rightMul K A)
        (A3Associative.dualAction (A3Associative.rightMul K A))
        (A3Associative.dualAction (A3Associative.leftMul K A)) e := by
  refine ⟨fun hQ ↦ hQ.isRepEquiv_adjoint_coadjoint e he, fun hEq ↦ ?_⟩
  rw [A3Associative.isRepEquiv_def] at hEq
  refine ⟨inferInstance, hSymm, hNondeg, fun x y z ↦ ?_⟩
  have h1 := DFunLike.congr_fun (hEq y z).1 x
  simp only [A3Associative.leftMul_apply, A3Associative.dualAction_apply,
    A3Associative.rightMul_apply, he] at h1
  have hs1 : B (x * y) z = B z (x * y) := by
    simpa only [RingHom.id_apply] using hSymm.eq (x * y) z
  have hs2 : B (y * z) x = B x (y * z) := by
    simpa only [RingHom.id_apply] using hSymm.eq (y * z) x
  exact hs1.trans (h1.symm.trans hs2)

/-- For a finite-dimensional admissible quadratic $A_3$-associative `K`-algebra `(A, ·, B)`,
`(R*, L*, A*)` is a representation of `(A, ·)` equivalent to the adjoint representation
`(L, R, A)` along `bilinDualEquiv hQ.nondegenerate`. -/
theorem quadraticA3_adjoint_equiv_coadjoint [FiniteDimensional K A] [A3Associative.IsAntiFlexible A]
    [IsScalarTower K A A] [SMulCommClass K A A] {B : A →ₗ[K] A →ₗ[K] K}
    (hQ : A3Associative.IsQuadraticA3 B) :
    A3Associative.IsRepresentation
        (A3Associative.dualAction (A3Associative.rightMul K A))
        (A3Associative.dualAction (A3Associative.leftMul K A)) ∧
      A3Associative.IsRepEquiv (A3Associative.leftMul K A) (A3Associative.rightMul K A)
        (A3Associative.dualAction (A3Associative.rightMul K A))
        (A3Associative.dualAction (A3Associative.leftMul K A))
        (bilinDualEquiv hQ.nondegenerate) :=
  hQ.isRepEquiv_coadjoint_rep (bilinDualEquiv hQ.nondegenerate)
    (bilinDualEquiv_apply hQ.nondegenerate)

/-- Evaluation of the canonical symmetric bilinear form `B_d` on `A ⋉_{R*, L*} A*`:
`B_d (x + a*, y + b*) = ⟨b*, x⟩ + ⟨a*, y⟩`. -/
theorem coadjointDoublePairing_formula (x y : A) (aStar bStar : Module.Dual K A)
    [IsScalarTower K A A] [SMulCommClass K A A] :
    A3Associative.coadjointDoublePairing K A
        (A3Associative.Semidirect.inl
            (A3Associative.dualAction (A3Associative.rightMul K A))
            (A3Associative.dualAction (A3Associative.leftMul K A)) x +
          A3Associative.Semidirect.inr
            (A3Associative.dualAction (A3Associative.rightMul K A))
            (A3Associative.dualAction (A3Associative.leftMul K A)) aStar)
        (A3Associative.Semidirect.inl
            (A3Associative.dualAction (A3Associative.rightMul K A))
            (A3Associative.dualAction (A3Associative.leftMul K A)) y +
          A3Associative.Semidirect.inr
            (A3Associative.dualAction (A3Associative.rightMul K A))
            (A3Associative.dualAction (A3Associative.leftMul K A)) bStar) =
      bStar x + aStar y := by
  simp

/-- For a finite-dimensional admissible $A_3$-associative `K`-algebra `(A, ·)`, the coadjoint
semi-direct product `A ⋉_{R*, L*} A*` equipped with `A3Associative.coadjointDoublePairing K A` is
a quadratic $A_3$-associative `K`-algebra. -/
theorem coadjointDouble_isQuadraticA3 [FiniteDimensional K A] [A3Associative.IsA3Associative A]
    [A3Associative.IsAntiFlexible A] [IsScalarTower K A A] [SMulCommClass K A A] :
    A3Associative.IsQuadraticA3 (A3Associative.coadjointDoublePairing K A) :=
  A3Associative.coadjointDoublePairing_isQuadraticA3_of_reflexive K A

/-- Pointwise action of `h(x) = id ⊗ L(x) - R(x) ⊗ id` on `u ⊗ₜ[K] v`:
`h(x)(u ⊗ v) = u ⊗ (x * v) - (u * x) ⊗ v`. -/
theorem tensorAdjointOp_formula [IsScalarTower K A A] [SMulCommClass K A A] (x u v : A) :
    A3Associative.tensorAdjointOp K A x (u ⊗ₜ[K] v) =
      u ⊗ₜ[K] (x * v) - (u * x) ⊗ₜ[K] v :=
  A3Associative.tensorAdjointOp_apply_tmul K A x u v

/-- Tensor-form characterization of quadratic $A_3$-associative algebras: on a
finite-dimensional admissible $A_3$-associative `K`-algebra `(A, ·)` with nondegenerate bilinear
form `B : A →ₗ[K] A →ₗ[K] K`, `e : A ≃ₗ[K] Module.Dual K A` (`e x y = B x y`), and `r ∈ A ⊗[K] A`
satisfying `⟨r, a* ⊗ b*⟩ = ⟨b*, e⁻¹(a*)⟩`, `(A, ·, B)` is a quadratic $A_3$-associative algebra
if and only if `r` is symmetric and invariant (`h(x) r = 0` for all `x ∈ A`). -/
theorem tensorAdjoint_invariant_iff [FiniteDimensional K A] [A3Associative.IsA3Associative A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {B : A →ₗ[K] A →ₗ[K] K} (e : A ≃ₗ[K] Module.Dual K A) (he : ∀ x y : A, e x y = B x y)
    {r : A ⊗[K] A}
    (hr : ∀ a b : Module.Dual K A,
      TensorProduct.dualDistrib K A A (a ⊗ₜ[K] b) r = b (e.symm a)) :
    A3Associative.IsQuadraticA3 B ↔
      A3Associative.IsSymmetricTensor r ∧ A3Associative.IsInvariantTensor r :=
  A3Associative.isQuadraticA3_iff_isSymmetricTensor_and_isInvariantTensor e he hr

/-- Specialization of `tensorAdjoint_invariant_iff` to the canonical tensor
`A3Associative.quadraticTensor e` associated to `e : A ≃ₗ[K] Module.Dual K A`. -/
theorem quadraticTensor_isQuadraticA3_iff [FiniteDimensional K A] [A3Associative.IsA3Associative A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {B : A →ₗ[K] A →ₗ[K] K} (e : A ≃ₗ[K] Module.Dual K A) (he : ∀ x y : A, e x y = B x y) :
    A3Associative.IsQuadraticA3 B ↔
      A3Associative.IsSymmetricTensor (A3Associative.quadraticTensor e) ∧
        A3Associative.IsInvariantTensor (A3Associative.quadraticTensor e) :=
  tensorAdjoint_invariant_iff e he (A3Associative.dualDistrib_quadraticTensor e)

end QuadraticAlgebras

/-! ### 2. Manin Triples of $A_3$-Associative Algebras (Section 3.1) -/

section ManinTriples

variable {K D A B : Type*} [Field K]
  [NonUnitalNonAssocRing D] [Module K D]
  [NonUnitalNonAssocRing A] [Module K A]
  [NonUnitalNonAssocRing B] [Module K B]

/-- Expanded characterization of a Manin triple `((D, BD), iA, iB)` of $A_3$-associative
`K`-algebras: `(D, BD)` is quadratic, `iA` and `iB` are injective subalgebra embeddings whose
ranges decompose `D` as a direct sum, and both subalgebras are isotropic with respect to `BD`. -/
theorem maninTriple_iff (BD : D →ₗ[K] D →ₗ[K] K) (iA : A →ₙₐ[K] D) (iB : B →ₙₐ[K] D) :
    A3Associative.IsManinTriple BD iA iB ↔
      A3Associative.IsQuadraticA3 BD ∧
        Function.Injective iA ∧
        Function.Injective iB ∧
        IsCompl (NonUnitalAlgHom.range iA).toSubmodule (NonUnitalAlgHom.range iB).toSubmodule ∧
        (∀ x y : A, BD (iA x) (iA y) = 0) ∧
        (∀ a b : B, BD (iB a) (iB b) = 0) :=
  iff_of_eq (A3Associative.isManinTriple_def BD iA iB)

/-- Manin triple ↔ matched pair equivalence for `(A, ·)` and `(A*, ∘)` identified with
`Module.Dual K A` via `e : B ≃ₗ[K] Module.Dual K A`. -/
theorem maninTriple_iff_matchedPair [FiniteDimensional K A]
    [A3Associative.IsA3Associative A] [IsScalarTower K A A] [SMulCommClass K A A]
    [A3Associative.IsA3Associative B] [IsScalarTower K B B] [SMulCommClass K B B]
    (e : B ≃ₗ[K] Module.Dual K A) :
    A3Associative.IsManinTriple
        (A3Associative.bicrossedManinPairing
          (A3Associative.dualActionOn e (A3Associative.rightMul K A))
          (A3Associative.dualActionOn e (A3Associative.leftMul K A))
          (A3Associative.evalDualActionOn e (A3Associative.rightMul K B))
          (A3Associative.evalDualActionOn e (A3Associative.leftMul K B)) e)
        (A3Associative.Bicrossed.inlHom
          (A3Associative.dualActionOn e (A3Associative.rightMul K A))
          (A3Associative.dualActionOn e (A3Associative.leftMul K A))
          (A3Associative.evalDualActionOn e (A3Associative.rightMul K B))
          (A3Associative.evalDualActionOn e (A3Associative.leftMul K B)))
        (A3Associative.Bicrossed.inrHom
          (A3Associative.dualActionOn e (A3Associative.rightMul K A))
          (A3Associative.dualActionOn e (A3Associative.leftMul K A))
          (A3Associative.evalDualActionOn e (A3Associative.rightMul K B))
          (A3Associative.evalDualActionOn e (A3Associative.leftMul K B))) ↔
      A3Associative.IsMatchedPair
        (A3Associative.dualActionOn e (A3Associative.rightMul K A))
        (A3Associative.dualActionOn e (A3Associative.leftMul K A))
        (A3Associative.evalDualActionOn e (A3Associative.rightMul K B))
        (A3Associative.evalDualActionOn e (A3Associative.leftMul K B)) :=
  A3Associative.isStandardManinTriple_iff_isMatchedPair e

/-- Specialization of `maninTriple_iff_matchedPair` to `B = A3Associative.DualAlgebra Δ`. -/
theorem maninTriple_dualAlgebra_iff_matchedPair [FiniteDimensional K A]
    [A3Associative.IsA3Associative A] [IsScalarTower K A A] [SMulCommClass K A A]
    (Δ : A →ₗ[K] A ⊗[K] A) [A3Associative.IsA3Associative (A3Associative.DualAlgebra Δ)] :
    A3Associative.IsManinTriple
        (A3Associative.bicrossedManinPairing
          (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.rightMul K A))
          (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.leftMul K A))
          (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)))
          (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.leftMul K (A3Associative.DualAlgebra Δ)))
          (A3Associative.DualAlgebra.toDualEquiv Δ))
        (A3Associative.Bicrossed.inlHom
          (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.rightMul K A))
          (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.leftMul K A))
          (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)))
          (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.leftMul K (A3Associative.DualAlgebra Δ))))
        (A3Associative.Bicrossed.inrHom
          (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.rightMul K A))
          (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.leftMul K A))
          (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)))
          (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.leftMul K (A3Associative.DualAlgebra Δ)))) ↔
      A3Associative.IsMatchedPair
        (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.rightMul K A))
        (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.leftMul K A))
        (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)))
        (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.leftMul K (A3Associative.DualAlgebra Δ))) :=
  maninTriple_iff_matchedPair (A3Associative.DualAlgebra.toDualEquiv Δ)

end ManinTriples

/-! ### 3. $A_3$-Associative Coalgebras, Bialgebras, and the Three-Way Equivalence (Section 3.2) -/

section CoalgebrasAndBialgebras

variable {K A B : Type*} [Field K]
  [AddCommGroup A] [Module K A]
  [NonUnitalNonAssocRing B] [Module K B]

private def toDualAlgHomOfPair (Δ : A →ₗ[K] A ⊗[K] A) (e : B ≃ₗ[K] Module.Dual K A)
    (hPair : ∀ (a b : B) (x : A),
      e (a * b) x = TensorProduct.dualDistrib K A A (e a ⊗ₜ[K] e b) (Δ x)) :
    B →ₙₐ[K] A3Associative.DualAlgebra Δ where
  toFun b := ⟨e b⟩
  map_zero' := A3Associative.DualAlgebra.ext (map_zero e)
  map_add' b₁ b₂ := A3Associative.DualAlgebra.ext (map_add e b₁ b₂)
  map_smul' r b := A3Associative.DualAlgebra.ext (map_smul e r b)
  map_mul' b₁ b₂ := A3Associative.DualAlgebra.ext <| LinearMap.ext fun x ↦ by
    simp only [A3Associative.DualAlgebra.mul_val, A3Associative.dualMul_apply, hPair b₁ b₂ x]

private def ofDualAlgHomOfPair (Δ : A →ₗ[K] A ⊗[K] A) (e : B ≃ₗ[K] Module.Dual K A)
    (hPair : ∀ (a b : B) (x : A),
      e (a * b) x = TensorProduct.dualDistrib K A A (e a ⊗ₜ[K] e b) (Δ x)) :
    A3Associative.DualAlgebra Δ →ₙₐ[K] B where
  toFun d := e.symm d.val
  map_zero' := map_zero e.symm
  map_add' d₁ d₂ := map_add e.symm d₁.val d₂.val
  map_smul' r d := map_smul e.symm r d.val
  map_mul' d₁ d₂ := e.injective <| LinearMap.ext fun x ↦ by
    rw [e.apply_symm_apply, hPair (e.symm d₁.val) (e.symm d₂.val) x,
      e.apply_symm_apply, e.apply_symm_apply]
    rfl

private lemma dualAlgebra_equiv_iff_a3_and_antiflexible (Δ : A →ₗ[K] A ⊗[K] A)
    (e : B ≃ₗ[K] Module.Dual K A)
    (hPair : ∀ (a b : B) (x : A),
      e (a * b) x = TensorProduct.dualDistrib K A A (e a ⊗ₜ[K] e b) (Δ x)) :
    (A3Associative.IsA3Associative (A3Associative.DualAlgebra Δ) ↔
        A3Associative.IsA3Associative B) ∧
      (A3Associative.IsAntiFlexible (A3Associative.DualAlgebra Δ) ↔
          A3Associative.IsAntiFlexible B) := by
  have hsurj₁ : Function.Surjective (toDualAlgHomOfPair Δ e hPair) :=
    fun d ↦ ⟨e.symm d.val, A3Associative.DualAlgebra.ext (e.apply_symm_apply d.val)⟩
  have hsurj₂ : Function.Surjective (ofDualAlgHomOfPair Δ e hPair) :=
    fun b ↦ ⟨⟨e b⟩, e.symm_apply_apply b⟩
  exact ⟨⟨fun _ ↦ A3Associative.isA3Associative_of_surjective hsurj₂,
          fun _ ↦ A3Associative.isA3Associative_of_surjective hsurj₁⟩,
         ⟨fun _ ↦ A3Associative.isAntiFlexible_of_surjective hsurj₂,
          fun _ ↦ A3Associative.isAntiFlexible_of_surjective hsurj₁⟩⟩

/-- Pointwise characterization of an $A_3$-associative coalgebra `(A, Δ)`:
`(id + ξ + ξ²)((Δ ⊗ id - id ⊗ Δ) Δ x) = 0` for all `x : A`. -/
theorem a3Coalgebra_iff_expanded (Δ : A →ₗ[K] A ⊗[K] A) :
    A3Associative.IsCoalgebra Δ ↔
      ∀ x : A,
        A3Associative.cyclicSum
          ((TensorProduct.assoc K A A A) (Δ.rTensor A (Δ x)) - Δ.lTensor A (Δ x)) = 0 := by
  rw [A3Associative.isCoalgebra_def, LinearMap.ext_iff]
  rfl

/-- Duality between $A_3$-associative coalgebras `(A, Δ)` and dual $A_3$-associative algebras
`(A3Associative.DualAlgebra Δ, ∘)` on a finite-dimensional `K`-vector space `A`. -/
theorem a3Coalgebra_iff_dualAlgebra [FiniteDimensional K A] (Δ : A →ₗ[K] A ⊗[K] A) :
    A3Associative.IsCoalgebra Δ ↔ A3Associative.IsA3Associative (A3Associative.DualAlgebra Δ) :=
  A3Associative.isCoalgebra_iff_isA3Associative_dualAlgebra Δ

/-- Duality between `(A, Δ)` and any `K`-algebra `(B, ∘)` identified with `Module.Dual K A` via
`e : B ≃ₗ[K] Module.Dual K A` satisfying `⟨e (a * b), x⟩ = ⟨e a ⊗ e b, Δ x⟩`. -/
theorem a3Coalgebra_iff_dualMul [FiniteDimensional K A] (Δ : A →ₗ[K] A ⊗[K] A)
    (e : B ≃ₗ[K] Module.Dual K A)
    (hPair : ∀ (a b : B) (x : A),
      e (a * b) x = TensorProduct.dualDistrib K A A (e a ⊗ₜ[K] e b) (Δ x)) :
    A3Associative.IsCoalgebra Δ ↔ A3Associative.IsA3Associative B :=
  (a3Coalgebra_iff_dualAlgebra Δ).trans (dualAlgebra_equiv_iff_a3_and_antiflexible Δ e hPair).1

/-- Every coassociative comultiplication `(Δ ⊗ id) Δ = (id ⊗ Δ) Δ` defines an $A_3$-associative
coalgebra. -/
theorem coassoc_isCoalgebra {Δ : A →ₗ[K] A ⊗[K] A}
    (hco : (TensorProduct.assoc K A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ) :
    A3Associative.IsCoalgebra Δ :=
  A3Associative.isCoalgebra_of_coassoc hco

/-- Every coassociative comultiplication `(Δ ⊗ id) Δ = (id ⊗ Δ) Δ` defines an admissible
$A_3$-associative coalgebra. -/
theorem coassoc_isAdmissibleCoalgebra {Δ : A →ₗ[K] A ⊗[K] A}
    (hco : (TensorProduct.assoc K A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ) :
    A3Associative.IsAdmissibleCoalgebra Δ :=
  A3Associative.isAdmissibleCoalgebra_of_coassoc hco

/-- Duality between admissible $A_3$-associative coalgebras `(A, Δ)` and admissible
$A_3$-associative dual algebras `(A3Associative.DualAlgebra Δ, ∘)` on a finite-dimensional
`K`-vector space `A`. -/
theorem admissibleCoalgebra_iff_dualAdmissible [FiniteDimensional K A] (Δ : A →ₗ[K] A ⊗[K] A) :
    A3Associative.IsAdmissibleCoalgebra Δ ↔
      A3Associative.IsA3Associative (A3Associative.DualAlgebra Δ) ∧
        A3Associative.IsAntiFlexible (A3Associative.DualAlgebra Δ) :=
  A3Associative.isAdmissibleCoalgebra_iff_dualAlgebra Δ

/-- Duality between admissible $A_3$-associative coalgebras `(A, Δ)` and admissible
$A_3$-associative algebras `(B, ∘)` paired with `Δ` via `e : B ≃ₗ[K] Module.Dual K A`. -/
theorem admissibleCoalgebra_iff_dualMulAdmissible [FiniteDimensional K A] (Δ : A →ₗ[K] A ⊗[K] A)
    (e : B ≃ₗ[K] Module.Dual K A)
    (hPair : ∀ (a b : B) (x : A),
      e (a * b) x = TensorProduct.dualDistrib K A A (e a ⊗ₜ[K] e b) (Δ x)) :
    A3Associative.IsAdmissibleCoalgebra Δ ↔ A3Associative.IsA3Associative B ∧
        A3Associative.IsAntiFlexible B := by
  have heq := dualAlgebra_equiv_iff_a3_and_antiflexible Δ e hPair
  exact (admissibleCoalgebra_iff_dualAdmissible Δ).trans (and_congr heq.1 heq.2)

end CoalgebrasAndBialgebras

section BialgebraEquivalence

variable {K A B : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]

/-- Expanded characterization of an $A_3$-associative bialgebra `(A, ·, Δ)`: `(A, ·)` is an
$A_3$-associative algebra, `(A, Δ)` is an $A_3$-associative coalgebra, and both bialgebra
compatibility equations hold. -/
theorem a3Bialgebra_iff (Δ : A →ₗ[K] A ⊗[K] A) :
    A3Associative.IsBialgebra Δ ↔
      A3Associative.IsA3Associative A ∧ A3Associative.IsCoalgebra Δ ∧
        A3Associative.IsBialgebraCompat1 Δ ∧ A3Associative.IsBialgebraCompat2 Δ :=
  iff_of_eq (A3Associative.isBialgebra_def Δ)

omit [IsScalarTower K A A] [SMulCommClass K A A] [IsScalarTower K B B] [SMulCommClass K B B] in
private lemma dualActionOn_toDualEquiv_eq (Δ : A →ₗ[K] A ⊗[K] A)
    (e : B ≃ₗ[K] Module.Dual K A) (f : A →ₗ[K] Module.End K A) (x : A) (b : B) :
    A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ) f x ⟨e b⟩ =
      ⟨e (A3Associative.dualActionOn e f x b)⟩ := by
  apply A3Associative.DualAlgebra.ext
  ext y
  have h1 := A3Associative.apply_dualActionOn
    (A3Associative.DualAlgebra.toDualEquiv Δ) f x y ⟨e b⟩
  have h2 := A3Associative.apply_dualActionOn e f x y b
  simpa only [A3Associative.DualAlgebra.toDualEquiv_apply] using h1.trans h2.symm

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private lemma evalDualActionOn_toDualEquiv_eq [FiniteDimensional K A]
    (Δ : A →ₗ[K] A ⊗[K] A) (e : B ≃ₗ[K] Module.Dual K A)
    (hPair : ∀ (a b : B) (x : A),
      e (a * b) x = TensorProduct.dualDistrib K A A (e a ⊗ₜ[K] e b) (Δ x))
    (b : B) (x : A) :
    A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
        (A3Associative.leftMul K (A3Associative.DualAlgebra Δ)) ⟨e b⟩ x =
      A3Associative.evalDualActionOn e (A3Associative.leftMul K B) b x ∧
    A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
        (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)) ⟨e b⟩ x =
      A3Associative.evalDualActionOn e (A3Associative.rightMul K B) b x := by
  refine ⟨?_, ?_⟩
  · apply (Module.evalEquiv K A).injective
    ext ψ
    obtain ⟨c, rfl⟩ := e.surjective ψ
    have h1 :
        e c (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.leftMul K (A3Associative.DualAlgebra Δ)) ⟨e b⟩ x) =
          e (b * c) x := by
      have h := A3Associative.apply_evalDualActionOn
        (A3Associative.DualAlgebra.toDualEquiv Δ)
        (A3Associative.leftMul K (A3Associative.DualAlgebra Δ)) ⟨e c⟩ ⟨e b⟩ x
      simpa only [A3Associative.DualAlgebra.toDualEquiv_apply, A3Associative.leftMul_apply,
        A3Associative.DualAlgebra.mul_val, A3Associative.dualMul_apply, ← hPair b c x] using h
    have h2 :
        e c (A3Associative.evalDualActionOn e (A3Associative.leftMul K B) b x) =
          e (b * c) x := by
      simpa only [A3Associative.leftMul_apply] using
        A3Associative.apply_evalDualActionOn e (A3Associative.leftMul K B) c b x
    simpa only [Module.evalEquiv_apply, Module.Dual.eval_apply] using h1.trans h2.symm
  · apply (Module.evalEquiv K A).injective
    ext ψ
    obtain ⟨c, rfl⟩ := e.surjective ψ
    have h1 :
        e c (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)) ⟨e b⟩ x) =
          e (c * b) x := by
      have h := A3Associative.apply_evalDualActionOn
        (A3Associative.DualAlgebra.toDualEquiv Δ)
        (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)) ⟨e c⟩ ⟨e b⟩ x
      simpa only [A3Associative.DualAlgebra.toDualEquiv_apply, A3Associative.rightMul_apply,
        A3Associative.DualAlgebra.mul_val, A3Associative.dualMul_apply, ← hPair c b x] using h
    have h2 :
        e c (A3Associative.evalDualActionOn e (A3Associative.rightMul K B) b x) =
          e (c * b) x := by
      simpa only [A3Associative.rightMul_apply] using
        A3Associative.apply_evalDualActionOn e (A3Associative.rightMul K B) c b x
    simpa only [Module.evalEquiv_apply, Module.Dual.eval_apply] using h1.trans h2.symm

private noncomputable def bicrossedToDualAlgHom [FiniteDimensional K A]
    (Δ : A →ₗ[K] A ⊗[K] A) (e : B ≃ₗ[K] Module.Dual K A)
    (hPair : ∀ (a b : B) (x : A),
      e (a * b) x = TensorProduct.dualDistrib K A A (e a ⊗ₜ[K] e b) (Δ x)) :
    A3Associative.Bicrossed
        (A3Associative.dualActionOn e (A3Associative.rightMul K A))
        (A3Associative.dualActionOn e (A3Associative.leftMul K A))
        (A3Associative.evalDualActionOn e (A3Associative.rightMul K B))
        (A3Associative.evalDualActionOn e (A3Associative.leftMul K B)) →ₙₐ[K]
      A3Associative.Bicrossed
        (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.rightMul K A))
        (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.leftMul K A))
        (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)))
        (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.leftMul K (A3Associative.DualAlgebra Δ))) where
  toFun u := ⟨u.fst, ⟨e u.snd⟩⟩
  map_zero' := by ext <;> simp
  map_add' u v := by ext <;> simp
  map_smul' r u := by ext <;> simp
  map_mul' u v := by
    have hev := evalDualActionOn_toDualEquiv_eq Δ e hPair
    ext
    · simp only [A3Associative.Bicrossed.mul_fst, (hev u.snd v.fst).2, (hev v.snd u.fst).1]
    · rename_i x
      simp only [A3Associative.Bicrossed.mul_snd, map_add, LinearMap.add_apply,
        A3Associative.DualAlgebra.add_val, A3Associative.DualAlgebra.mul_val,
        A3Associative.dualMul_apply, hPair u.snd v.snd x,
        A3Associative.apply_dualActionOn]
      have hl := A3Associative.apply_dualActionOn
        (A3Associative.DualAlgebra.toDualEquiv Δ)
        (A3Associative.leftMul K A) v.fst x ⟨e u.snd⟩
      have hr := A3Associative.apply_dualActionOn
        (A3Associative.DualAlgebra.toDualEquiv Δ)
        (A3Associative.rightMul K A) u.fst x ⟨e v.snd⟩
      simp only [A3Associative.DualAlgebra.toDualEquiv_apply] at hl hr
      rw [hl, hr]

private noncomputable def bicrossedOfDualAlgHom [FiniteDimensional K A]
    (Δ : A →ₗ[K] A ⊗[K] A) (e : B ≃ₗ[K] Module.Dual K A)
    (hPair : ∀ (a b : B) (x : A),
      e (a * b) x = TensorProduct.dualDistrib K A A (e a ⊗ₜ[K] e b) (Δ x)) :
    A3Associative.Bicrossed
        (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.rightMul K A))
        (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.leftMul K A))
        (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)))
        (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.leftMul K (A3Associative.DualAlgebra Δ))) →ₙₐ[K]
      A3Associative.Bicrossed
        (A3Associative.dualActionOn e (A3Associative.rightMul K A))
        (A3Associative.dualActionOn e (A3Associative.leftMul K A))
        (A3Associative.evalDualActionOn e (A3Associative.rightMul K B))
        (A3Associative.evalDualActionOn e (A3Associative.leftMul K B)) where
  toFun u := ⟨u.fst, e.symm u.snd.val⟩
  map_zero' := by ext <;> simp
  map_add' u v := by ext <;> simp
  map_smul' r u := by ext <;> simp
  map_mul' u v := by
    have hev := evalDualActionOn_toDualEquiv_eq Δ e hPair
    have hmul :
        e.symm u.snd.val * e.symm v.snd.val =
          e.symm (u.snd * v.snd).val := by
      apply e.injective
      ext x
      rw [e.apply_symm_apply, hPair (e.symm u.snd.val) (e.symm v.snd.val) x,
        e.apply_symm_apply, e.apply_symm_apply]
      rfl
    have hl :
        A3Associative.dualActionOn e (A3Associative.leftMul K A) v.fst (e.symm u.snd.val) =
          e.symm (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.leftMul K A) v.fst u.snd).val := by
      apply e.injective
      ext x
      have h1 := A3Associative.apply_dualActionOn e (A3Associative.leftMul K A) v.fst x
        (e.symm u.snd.val)
      have h2 := A3Associative.apply_dualActionOn
        (A3Associative.DualAlgebra.toDualEquiv Δ)
        (A3Associative.leftMul K A) v.fst x u.snd
      simp only [e.apply_symm_apply, A3Associative.DualAlgebra.toDualEquiv_apply] at h1 h2 ⊢
      exact h1.trans h2.symm
    have hr :
        A3Associative.dualActionOn e (A3Associative.rightMul K A) u.fst (e.symm v.snd.val) =
          e.symm (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.rightMul K A) u.fst v.snd).val := by
      apply e.injective
      ext x
      have h1 := A3Associative.apply_dualActionOn e (A3Associative.rightMul K A) u.fst x
        (e.symm v.snd.val)
      have h2 := A3Associative.apply_dualActionOn
        (A3Associative.DualAlgebra.toDualEquiv Δ)
        (A3Associative.rightMul K A) u.fst x v.snd
      simp only [e.apply_symm_apply, A3Associative.DualAlgebra.toDualEquiv_apply] at h1 h2 ⊢
      exact h1.trans h2.symm
    ext
    · have h1 := (hev (e.symm u.snd.val) v.fst).2
      have h2 := (hev (e.symm v.snd.val) u.fst).1
      simp only [e.apply_symm_apply] at h1 h2
      simp only [A3Associative.Bicrossed.mul_fst, h1, h2]
    · simp only [A3Associative.Bicrossed.mul_snd, A3Associative.DualAlgebra.add_val,
        map_add, hmul, hl, hr]

/-- Matched pair ↔ bialgebra equivalence: for a finite-dimensional admissible $A_3$-associative
`K`-algebra `(A, ·)` and `Δ : A →ₗ[K] A ⊗[K] A` with `DualAlgebra Δ` anti-flexible, the
coadjoint actions of `A` and `DualAlgebra Δ` form a matched pair if and only if `(A, ·, Δ)` is an
$A_3$-associative bialgebra. -/
theorem matchedPair_iff_a3Bialgebra [FiniteDimensional K A] [A3Associative.IsA3Associative A]
    [A3Associative.IsAntiFlexible A]
    (Δ : A →ₗ[K] A ⊗[K] A) [A3Associative.IsAntiFlexible (A3Associative.DualAlgebra Δ)] :
    A3Associative.IsMatchedPair
        (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.rightMul K A))
        (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.leftMul K A))
        (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)))
        (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
          (A3Associative.leftMul K (A3Associative.DualAlgebra Δ))) ↔
      A3Associative.IsBialgebra Δ :=
  A3Associative.isMatchedPair_coadjoint_dualAlgebra_iff_isBialgebra Δ

/-- Matched pair ↔ bialgebra equivalence for any admissible $A_3$-associative `K`-algebra
`(B, ∘)` identified with `Module.Dual K A` via `e : B ≃ₗ[K] Module.Dual K A` satisfying
`\eqref{eq:co-mul}`. -/
theorem matchedPair_iff_a3Bialgebra_of_pairing [FiniteDimensional K A]
    [A3Associative.IsA3Associative A] [A3Associative.IsAntiFlexible A]
        [A3Associative.IsA3Associative B] [A3Associative.IsAntiFlexible B]
    (Δ : A →ₗ[K] A ⊗[K] A) (e : B ≃ₗ[K] Module.Dual K A)
    (hPair : ∀ (a b : B) (x : A),
      e (a * b) x = TensorProduct.dualDistrib K A A (e a ⊗ₜ[K] e b) (Δ x)) :
    A3Associative.IsMatchedPair
        (A3Associative.dualActionOn e (A3Associative.rightMul K A))
        (A3Associative.dualActionOn e (A3Associative.leftMul K A))
        (A3Associative.evalDualActionOn e (A3Associative.rightMul K B))
        (A3Associative.evalDualActionOn e (A3Associative.leftMul K B)) ↔
      A3Associative.IsBialgebra Δ := by
  have _ : A3Associative.IsAntiFlexible (A3Associative.DualAlgebra Δ) :=
    (dualAlgebra_equiv_iff_a3_and_antiflexible Δ e hPair).2.mpr inferInstance
  have _ : A3Associative.IsA3Associative (A3Associative.DualAlgebra Δ) :=
    (dualAlgebra_equiv_iff_a3_and_antiflexible Δ e hPair).1.mpr inferInstance
  have hsurj₁ : Function.Surjective (bicrossedToDualAlgHom Δ e hPair) :=
    fun u ↦ ⟨⟨u.fst, e.symm u.snd.val⟩, by ext <;> simp [bicrossedToDualAlgHom]⟩
  have hsurj₂ : Function.Surjective (bicrossedOfDualAlgHom Δ e hPair) :=
    fun u ↦ ⟨⟨u.fst, ⟨e u.snd⟩⟩, by ext <;> simp [bicrossedOfDualAlgHom]⟩
  rw [A3Associative.isMatchedPair_iff_isA3Associative_bicrossed,
    ← matchedPair_iff_a3Bialgebra Δ,
    A3Associative.isMatchedPair_iff_isA3Associative_bicrossed]
  exact ⟨fun _ ↦ A3Associative.isA3Associative_of_surjective hsurj₁,
    fun _ ↦ A3Associative.isA3Associative_of_surjective hsurj₂⟩

/-- **Fundamental three-way equivalence** (Theorem `equivalent`): for a finite-dimensional
admissible $A_3$-associative `K`-algebra `(A, ·)` and `Δ : A →ₗ[K] A ⊗[K] A` whose dual algebra
`A3Associative.DualAlgebra Δ` is admissible (`[A3Associative.IsAntiFlexible (DualAlgebra Δ)]`),
    the following
three conditions are equivalent:
1. `((A ⊕ A*, ·_d, B_d), A, A*)` is a Manin triple of $A_3$-associative algebras;
2. `((A, ·), (A*, ∘), R_·*, L_·*, R_∘*, L_∘*)` is a matched pair of $A_3$-associative algebras;
3. `(A, ·, Δ)` is an $A_3$-associative bialgebra. -/
theorem maninTriple_matchedPair_bialgebra_tfae [FiniteDimensional K A]
    [A3Associative.IsA3Associative A] [A3Associative.IsAntiFlexible A]
    (Δ : A →ₗ[K] A ⊗[K] A) [A3Associative.IsAntiFlexible (A3Associative.DualAlgebra Δ)] :
    List.TFAE
      [ A3Associative.IsManinTriple
          (A3Associative.bicrossedManinPairing
            (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.rightMul K A))
            (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.leftMul K A))
            (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)))
            (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.leftMul K (A3Associative.DualAlgebra Δ)))
            (A3Associative.DualAlgebra.toDualEquiv Δ))
          (A3Associative.Bicrossed.inlHom
            (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.rightMul K A))
            (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.leftMul K A))
            (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)))
            (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.leftMul K (A3Associative.DualAlgebra Δ))))
          (A3Associative.Bicrossed.inrHom
            (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.rightMul K A))
            (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.leftMul K A))
            (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)))
            (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
              (A3Associative.leftMul K (A3Associative.DualAlgebra Δ)))),
        A3Associative.IsMatchedPair
          (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.rightMul K A))
          (A3Associative.dualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.leftMul K A))
          (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.rightMul K (A3Associative.DualAlgebra Δ)))
          (A3Associative.evalDualActionOn (A3Associative.DualAlgebra.toDualEquiv Δ)
            (A3Associative.leftMul K (A3Associative.DualAlgebra Δ))),
        A3Associative.IsBialgebra Δ ] := by
  have h13 := A3Associative.isStandardManinTriple_dualAlgebra_iff_isBialgebra Δ
  have h23 := A3Associative.isMatchedPair_coadjoint_dualAlgebra_iff_isBialgebra Δ
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Three-way equivalence (`List.TFAE`) for general paired admissible $A_3$-associative
`K`-algebras `(A, ·)` and `(B, ∘)` satisfying `⟨e (a * b), x⟩ = ⟨e a ⊗ e b, Δ x⟩`. -/
theorem maninTriple_matchedPair_bialgebra_tfae_of_pairing [FiniteDimensional K A]
    [A3Associative.IsA3Associative A] [A3Associative.IsAntiFlexible A]
        [A3Associative.IsA3Associative B] [A3Associative.IsAntiFlexible B]
    (Δ : A →ₗ[K] A ⊗[K] A) (e : B ≃ₗ[K] Module.Dual K A)
    (hPair : ∀ (a b : B) (x : A),
      e (a * b) x = TensorProduct.dualDistrib K A A (e a ⊗ₜ[K] e b) (Δ x)) :
    List.TFAE
      [ A3Associative.IsManinTriple
          (A3Associative.bicrossedManinPairing
            (A3Associative.dualActionOn e (A3Associative.rightMul K A))
            (A3Associative.dualActionOn e (A3Associative.leftMul K A))
            (A3Associative.evalDualActionOn e (A3Associative.rightMul K B))
            (A3Associative.evalDualActionOn e (A3Associative.leftMul K B)) e)
          (A3Associative.Bicrossed.inlHom
            (A3Associative.dualActionOn e (A3Associative.rightMul K A))
            (A3Associative.dualActionOn e (A3Associative.leftMul K A))
            (A3Associative.evalDualActionOn e (A3Associative.rightMul K B))
            (A3Associative.evalDualActionOn e (A3Associative.leftMul K B)))
          (A3Associative.Bicrossed.inrHom
            (A3Associative.dualActionOn e (A3Associative.rightMul K A))
            (A3Associative.dualActionOn e (A3Associative.leftMul K A))
            (A3Associative.evalDualActionOn e (A3Associative.rightMul K B))
            (A3Associative.evalDualActionOn e (A3Associative.leftMul K B))),
        A3Associative.IsMatchedPair
          (A3Associative.dualActionOn e (A3Associative.rightMul K A))
          (A3Associative.dualActionOn e (A3Associative.leftMul K A))
          (A3Associative.evalDualActionOn e (A3Associative.rightMul K B))
          (A3Associative.evalDualActionOn e (A3Associative.leftMul K B)),
        A3Associative.IsBialgebra Δ ] := by
  have h12 := maninTriple_iff_matchedPair e
  have h23 := matchedPair_iff_a3Bialgebra_of_pairing Δ e hPair
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

end BialgebraEquivalence

/-! ### 4. Two-Dimensional Complex $A_3$-Associative Bialgebra Example (Example `co-exam`) -/

section ComplexExample

/-- Comultiplication `Δ(e₁) = Δ(e₁ + 2 • e₂) = e₁ ⊗ₜ e₁`, `Δ(e₂) = 0` on the two-dimensional
complex admissible $A_3$-associative algebra `A3Associative.AdmissibleEx213 ℂ`. -/
@[expose] def complexExample39Comul :
    A3Associative.AdmissibleEx213 ℂ →ₗ[ℂ]
      A3Associative.AdmissibleEx213 ℂ ⊗[ℂ] A3Associative.AdmissibleEx213 ℂ where
  toFun x :=
    x.val 0 • (A3Associative.AdmissibleEx213.e₀ ⊗ₜ[ℂ] A3Associative.AdmissibleEx213.e₀)
  map_add' x y := by simp [add_smul]
  map_smul' r x := by simp [smul_smul]

/-- Definitional formula for `complexExample39Comul`. -/
theorem complexExample39Comul_def (x : A3Associative.AdmissibleEx213 ℂ) :
    complexExample39Comul x =
      x.val 0 • (A3Associative.AdmissibleEx213.e₀ ⊗ₜ[ℂ] A3Associative.AdmissibleEx213.e₀) := rfl

/-- Pointwise evaluation of `complexExample39Comul`. -/
@[simp, grind =] theorem complexExample39Comul_apply (x : A3Associative.AdmissibleEx213 ℂ) :
    complexExample39Comul x =
      x.val 0 • (A3Associative.AdmissibleEx213.e₀ ⊗ₜ[ℂ] A3Associative.AdmissibleEx213.e₀) := rfl

/-- Basis table for `complexExample39Comul`:
`Δ(e₁) = e₁ ⊗ e₁`, `Δ(e₁ + 2 • e₂) = e₁ ⊗ e₁`, and `Δ(e₂) = 0`. -/
theorem complexExample39Comul_table :
    complexExample39Comul A3Associative.AdmissibleEx213.e₀ =
        A3Associative.AdmissibleEx213.e₀ ⊗ₜ[ℂ] A3Associative.AdmissibleEx213.e₀ ∧
      complexExample39Comul
          (A3Associative.AdmissibleEx213.e₀ + (2 : ℂ) • A3Associative.AdmissibleEx213.e₁) =
        A3Associative.AdmissibleEx213.e₀ ⊗ₜ[ℂ] A3Associative.AdmissibleEx213.e₀ ∧
      complexExample39Comul A3Associative.AdmissibleEx213.e₁ = 0 := by
  simp

private def complexExCoord₀ : Module.Dual ℂ (A3Associative.AdmissibleEx213 ℂ) where
  toFun x := x.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `(A3Associative.AdmissibleEx213 ℂ, ·, complexExample39Comul)` is a nontrivial admissible
$A_3$-associative coalgebra and $A_3$-associative bialgebra over `ℂ`. -/
theorem complexExample39_isBialgebra :
    complexExample39Comul ≠ 0 ∧
      A3Associative.IsCoalgebra complexExample39Comul ∧
      A3Associative.IsAdmissibleCoalgebra complexExample39Comul ∧
      A3Associative.IsBialgebra complexExample39Comul := by
  have hne : complexExample39Comul ≠ 0 := fun h ↦ by
    have h1 := congrArg
      (TensorProduct.dualDistrib ℂ _ _ (complexExCoord₀ ⊗ₜ[ℂ] complexExCoord₀))
      (DFunLike.congr_fun h A3Associative.AdmissibleEx213.e₀)
    simp [complexExCoord₀] at h1
  have hco :
      (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ
          complexExample39Comul.rTensor (A3Associative.AdmissibleEx213 ℂ) ∘ₗ
          complexExample39Comul =
        complexExample39Comul.lTensor (A3Associative.AdmissibleEx213 ℂ) ∘ₗ
          complexExample39Comul := by
    ext x : 1
    simp [LinearMap.comp_apply]
  have hadm : A3Associative.IsAdmissibleCoalgebra complexExample39Comul :=
    A3Associative.isAdmissibleCoalgebra_of_coassoc hco
  have hcomm (x y : A3Associative.AdmissibleEx213 ℂ) : x * y = y * x :=
    IsMulCommutative.is_comm.comm x y
  have hc1 : A3Associative.IsBialgebraCompat1 complexExample39Comul := fun x y ↦ by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub,
      complexExample39Comul_apply, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.comm_tmul, A3Associative.leftMul_apply, A3Associative.rightMul_apply,
      hcomm _ A3Associative.AdmissibleEx213.e₀]
    rw [sub_self, smul_zero]
    abel
  have hc2 : A3Associative.IsBialgebraCompat2 complexExample39Comul := fun x y ↦ by
    simp only [hcomm y x, sub_self, map_zero, zero_add, LinearMap.sub_apply, LinearMap.add_apply,
      complexExample39Comul_apply, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.comm_tmul, A3Associative.leftMul_apply, A3Associative.rightMul_apply,
      hcomm _ A3Associative.AdmissibleEx213.e₀, sub_self, map_zero, sub_zero]
    abel_nf
    simp
  exact ⟨hne, hadm.isCoalgebra, hadm, ⟨inferInstance, hadm.isCoalgebra, hc1, hc2⟩⟩

end ComplexExample

end Papers.arxiv_2504_18052
