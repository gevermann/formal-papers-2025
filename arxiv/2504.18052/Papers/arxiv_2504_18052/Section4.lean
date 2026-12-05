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
public import PaperLib.Algebra.NonAssociative.A3Associative.RotaBaxter
public import PaperLib.Algebra.NonAssociative.A3Associative.YangBaxter
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Section 4: $A_3$-Associative Yang-Baxter Equation, Triangular Bialgebras, and
# Relative Rota-Baxter Operators

This module formalizes Section 4 (lines 1246–1666) of
`A3bialgebras.tex` over a field `K` (including fields of
characteristic zero), building on the canonical carriers in
`PaperLib.Algebra.A3Associative.{Defs, Representation, Coalgebra, ManinTriple, YangBaxter,
RotaBaxter}`.

## Mathematical contents

- **$A_3$-associative Yang-Baxter equation and triangular $A_3$-associative bialgebras
  (Section 4.1)**:
  the $A_3$-associative Yang-Baxter equation `AY(r) = 0` (`aybeOp_tmul_formula`,
  `aybeBilin_tmul_formula`, `a3YangBaxter_iff`, `assoc_a3YangBaxter_iff`),
  coboundary comultiplication `Δ_r(x) = (id ⊗ L(x) - R(x) ⊗ id)(r)` (`coboundaryComul_formula`,
  `coboundaryComul_tmul_formula`), exact coalgebra and bialgebra criteria
  for `(A, Δ_r)` (`coboundaryComul_isCoalgebra_iff`, `skew_aybe_isCoalgebra`,
  `coboundaryComul_compat1_iff`, `coboundaryComul_compat2_iff`, `coboundaryComul_isBialgebra_iff`,
  `skew_aybe_isBialgebra`), and triangular
  $A_3$-associative bialgebras (`triangularBialgebra_iff`, `triangularBialgebra_isBialgebra`).
- **Relative Rota-Baxter operators and Connes cocycles (Section 4.2)**:
  relative Rota-Baxter operators (`relRotaBaxter_iff`), the contraction
  operator `r♯ : V* → A` (`tensorSharp_pair_formula`, `tensorSharp_tmul_formula`), dual
  multiplication formula and Yang-Baxter defect for skew-symmetric
  tensors (`skew_dualMul_formula`, `tensorSharp_aybe_defect`), equivalence
  between skew-symmetric $A_3$-AYBE solutions and coadjoint relative Rota-Baxter operators
  (`skew_aybe_tensorSharp_mul`, `tensorSharpAlgHom`, `skew_aybe_tensorSharp_isHom`,
  `skew_aybe_iff_coadjoint_relRotaBaxter`, `triangularBialgebra_iff_coadjoint_relRotaBaxter`),
  Connes cocycles and the invertible `r♯` correspondence
  (`connesCocycle_iff`, `skew_aybe_iff_connesCocycle`, `invertible_aybe_dualMul_eq`,
  `invertible_aybe_tensorSharp_iso`), and lifting relative Rota-Baxter
  operators `T : A → A` to `T̃ : D* → D` and to skew-symmetric $A_3$-AYBE solutions
  `r = T - τ(T)` in `A ⋉_{R*, L*} A*` (`doubleRelRotaBaxterMap_formula`,
  `relRotaBaxter_iff_double`, `doubleSkewTensor_isSkewSymmetric`,
  `doubleSkewTensor_tensorSharp_eq`, `relRotaBaxter_iff_double_aybe`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open scoped TensorProduct

public section

namespace Papers.arxiv_2504_18052

open PaperLib

/-! ### 1. $A_3$-Associative Yang-Baxter Equation and Triangular Bialgebras (Section 4.1) -/

section YangBaxterAndTriangular

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

/-- Evaluation of the $A_3$-associative Yang-Baxter operator `AY(r)` on a pure 2-tensor
`u ⊗ₜ[K] v`: `u ⊗ (u ⊗ (v * v)) - u ⊗ ((u * v) ⊗ v) + (u * u) ⊗ (v ⊗ v)`. -/
theorem aybeOp_tmul_formula (u v : A) :
    A3Associative.aybeOp (u ⊗ₜ[K] v) =
      u ⊗ₜ[K] (u ⊗ₜ[K] (v * v)) -
        u ⊗ₜ[K] ((u * v) ⊗ₜ[K] v) +
        (u * u) ⊗ₜ[K] (v ⊗ₜ[K] v) :=
  A3Associative.aybeOp_tmul u v

/-- Evaluation of the polarized $A_3$-associative Yang-Baxter bilinear operator on pure
2-tensors `(u₁ ⊗ₜ v₁, u₂ ⊗ₜ v₂)`. -/
theorem aybeBilin_tmul_formula (u₁ v₁ u₂ v₂ : A) :
    A3Associative.aybeBilin K A (u₁ ⊗ₜ[K] v₁) (u₂ ⊗ₜ[K] v₂) =
      u₁ ⊗ₜ[K] (u₂ ⊗ₜ[K] (v₁ * v₂)) -
        u₁ ⊗ₜ[K] ((u₂ * v₁) ⊗ₜ[K] v₂) +
        (u₂ * u₁) ⊗ₜ[K] (v₂ ⊗ₜ[K] v₁) :=
  A3Associative.aybeBilin_def u₁ v₁ u₂ v₂

/-- Characterization of a solution of the $A_3$-associative Yang-Baxter equation
`\eqref{eq:asso-YB}`: `r : A ⊗[K] A` is a solution if and only if `AY(r) = 0`. -/
theorem a3YangBaxter_iff (r : A ⊗[K] A) :
    A3Associative.IsA3YangBaxterSolution r ↔ A3Associative.aybeOp r = 0 :=
  iff_of_eq (A3Associative.isA3YangBaxterSolution_def r)

/-- Every associative `K`-algebra `(B, ·)` is $A_3$-associative and shares the same
Yang-Baxter equation `AY(r) = 0` (`\eqref{eq:asso-YB}`). -/
theorem assoc_a3YangBaxter_iff {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (r : B ⊗[K] B) :
    A3Associative.IsA3Associative B ∧
      (A3Associative.IsA3YangBaxterSolution r ↔ A3Associative.aybeOp r = 0) :=
  ⟨A3Associative.instIsA3AssociativeOfNonUnitalRing,
   iff_of_eq (A3Associative.isA3YangBaxterSolution_def r)⟩

/-- Formula for the coboundary comultiplication `\eqref{eq:cobound}`:
`Δ_r(x) = (id ⊗ L(x) - R(x) ⊗ id)(r)`. -/
theorem coboundaryComul_formula (r : A ⊗[K] A) (x : A) :
    A3Associative.coboundaryComul r x =
      ((A3Associative.leftMul K A x).lTensor A -
        (A3Associative.rightMul K A x).rTensor A) r :=
  A3Associative.coboundaryComul_def r x

/-- Evaluation of the coboundary comultiplication `Δ_r(x)` on a pure 2-tensor `u ⊗ₜ[K] v`:
`u ⊗ (x * v) - (u * x) ⊗ v`. -/
theorem coboundaryComul_tmul_formula (u v x : A) :
    A3Associative.coboundaryComul (u ⊗ₜ[K] v) x =
      u ⊗ₜ[K] (x * v) - (u * x) ⊗ₜ[K] v :=
  A3Associative.coboundaryComul_apply_tmul u v x

/-- Coalgebra criterion for coboundary comultiplications (Proposition `co-co-AY`,
`\eqref{co-equi}`): for an admissible $A_3$-associative `K`-algebra `(A, ·)` and `r : A ⊗[K] A`,
`(A, Δ_r)` is an $A_3$-associative coalgebra if and only if for all `x : A`, the cyclic sum of
`((R(x) ⊗ id ⊗ id - id ⊗ id ⊗ L(x))(AY(r)) + coboundaryCoalgSymmDefect x r)` vanishes. -/
theorem coboundaryComul_isCoalgebra_iff [A3Associative.IsA3Associative A]
    [A3Associative.IsAntiFlexible A]
    (r : A ⊗[K] A) :
    A3Associative.IsCoalgebra (A3Associative.coboundaryComul r) ↔
      ∀ x : A,
        A3Associative.cyclicSum
          (((A3Associative.rightMul K A x).rTensor (A ⊗[K] A) -
              ((A3Associative.leftMul K A x).lTensor A).lTensor A)
              (A3Associative.aybeOp r) +
            A3Associative.coboundaryCoalgSymmDefect x r) = 0 :=
  A3Associative.isCoalgebra_coboundaryComul_iff r

/-- Sufficiency part of Proposition `co-co-AY`: if `r : A ⊗[K] A` is a skew-symmetric solution
of the $A_3$-associative Yang-Baxter equation over an admissible $A_3$-associative `K`-algebra
`(A, ·)`, then `(A, Δ_r)` is an $A_3$-associative coalgebra. -/
theorem skew_aybe_isCoalgebra [A3Associative.IsA3Associative A] [A3Associative.IsAntiFlexible A]
    {r : A ⊗[K] A} (hskew : A3Associative.IsSkewSymmetricTensor r)
    (hyb : A3Associative.IsA3YangBaxterSolution r) :
    A3Associative.IsCoalgebra (A3Associative.coboundaryComul r) :=
  hyb.isCoalgebra_coboundaryComul hskew

/-- First bialgebra compatibility equivalence `\eqref{eq:bia-iff1}` for `Δ_r` over an admissible
$A_3$-associative `K`-algebra `(A, ·)`. -/
theorem coboundaryComul_compat1_iff [A3Associative.IsA3Associative A]
    [A3Associative.IsAntiFlexible A]
    (r : A ⊗[K] A) :
    A3Associative.IsBialgebraCompat1 (A3Associative.coboundaryComul r) ↔
      ∀ x y : A,
        A3Associative.coboundaryCompat1Op x y (r + TensorProduct.comm K A A r) = 0 :=
  A3Associative.isBialgebraCompat1_coboundaryComul_iff r

/-- Second bialgebra compatibility equivalence `\eqref{eq:bia-iff2}` for `Δ_r` over an admissible
$A_3$-associative `K`-algebra `(A, ·)`. -/
theorem coboundaryComul_compat2_iff [A3Associative.IsA3Associative A]
    [A3Associative.IsAntiFlexible A]
    (r : A ⊗[K] A) :
    A3Associative.IsBialgebraCompat2 (A3Associative.coboundaryComul r) ↔
      ∀ x y : A,
        A3Associative.coboundaryCompat2Op x y (r + TensorProduct.comm K A A r) = 0 :=
  A3Associative.isBialgebraCompat2_coboundaryComul_iff r

/-- Bialgebra criterion for coboundary comultiplications (Theorem `YB-bialg`,
`\eqref{eq:bia-iff1}` and `\eqref{eq:bia-iff2}`): over an admissible $A_3$-associative
`K`-algebra `(A, ·)`, `(A, ·, Δ_r)` is an $A_3$-associative bialgebra if and only if `(A, Δ_r)`
is an $A_3$-associative coalgebra and both compatibility equations `\eqref{eq:bia-iff1}` and
`\eqref{eq:bia-iff2}` hold on `r + τ(r)`. -/
theorem coboundaryComul_isBialgebra_iff [A3Associative.IsA3Associative A]
    [A3Associative.IsAntiFlexible A]
    (r : A ⊗[K] A) :
    A3Associative.IsBialgebra (A3Associative.coboundaryComul r) ↔
      A3Associative.IsCoalgebra (A3Associative.coboundaryComul r) ∧
        (∀ x y : A,
          A3Associative.coboundaryCompat1Op x y (r + TensorProduct.comm K A A r) = 0) ∧
        (∀ x y : A,
          A3Associative.coboundaryCompat2Op x y (r + TensorProduct.comm K A A r) = 0) := by
  rw [A3Associative.isBialgebra_def, coboundaryComul_compat1_iff, coboundaryComul_compat2_iff]
  exact ⟨fun ⟨_, hco, h1, h2⟩ ↦ ⟨hco, h1, h2⟩,
    fun ⟨hco, h1, h2⟩ ↦ ⟨inferInstance, hco, h1, h2⟩⟩

/-- Sufficiency part of Theorem `YB-bialg`: if `r : A ⊗[K] A` is a skew-symmetric solution of
the $A_3$-associative Yang-Baxter equation over an admissible $A_3$-associative `K`-algebra
`(A, ·)`, then `(A, ·, Δ_r)` is an $A_3$-associative bialgebra. -/
theorem skew_aybe_isBialgebra [A3Associative.IsA3Associative A] [A3Associative.IsAntiFlexible A]
    {r : A ⊗[K] A} (hskew : A3Associative.IsSkewSymmetricTensor r)
    (hyb : A3Associative.IsA3YangBaxterSolution r) :
    A3Associative.IsBialgebra (A3Associative.coboundaryComul r) :=
  hyb.isBialgebra_coboundaryComul hskew

/-- Expanded characterization of a triangular $A_3$-associative bialgebra (Definition
`triangular`): `(A, ·)` is an admissible $A_3$-associative `K`-algebra and `r : A ⊗[K] A` is a
skew-symmetric solution of the $A_3$-associative Yang-Baxter equation. -/
theorem triangularBialgebra_iff (r : A ⊗[K] A) :
    A3Associative.IsTriangularBialgebra r ↔
      A3Associative.IsA3Associative A ∧ A3Associative.IsAntiFlexible A ∧
        A3Associative.IsSkewSymmetricTensor r ∧
        A3Associative.IsA3YangBaxterSolution r :=
  iff_of_eq (A3Associative.isTriangularBialgebra_def r)

/-- Every triangular $A_3$-associative bialgebra `(A, ·, Δ_r, r)` defines an $A_3$-associative
bialgebra `(A, ·, Δ_r)`. -/
theorem triangularBialgebra_isBialgebra {r : A ⊗[K] A}
    (h : A3Associative.IsTriangularBialgebra r) :
    A3Associative.IsBialgebra (A3Associative.coboundaryComul r) :=
  h.isBialgebra

end YangBaxterAndTriangular

/-! ### 2. Relative Rota-Baxter Operators and Connes Cocycles (Section 4.2) -/

section RelativeRotaBaxter

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Characterization of a relative Rota-Baxter operator (Definition `R-Boperator`,
`\eqref{eq:T-RBo}`): `T : V →ₗ[K] A` is a relative Rota-Baxter operator of `(A, ·)` associated
to `(l, r, V)` if and only if `T(u) * T(v) = T(l(T u)(v) + r(T v)(u))` for all `u, v : V`. -/
theorem relRotaBaxter_iff {V : Type*} [AddCommGroup V] [Module K V]
    (l r : A →ₗ[K] Module.End K V) (T : V →ₗ[K] A) :
    A3Associative.IsRelRotaBaxter l r T ↔
      ∀ u v : V, T u * T v = T (l (T u) v + r (T v) u) :=
  iff_of_eq (A3Associative.isRelRotaBaxter_def l r T)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Pairing characterization `\eqref{eq:rsharp}` of the contraction map
`r♯ : Module.Dual K V →ₗ[K] A`: `⟨r♯(u*), a*⟩ = ⟨r, u* ⊗ a*⟩`. -/
theorem tensorSharp_pair_formula {V : Type*} [AddCommGroup V] [Module K V]
    (r : V ⊗[K] A) (uStar : Module.Dual K V) (aStar : Module.Dual K A) :
    aStar (A3Associative.tensorSharp r uStar) =
      TensorProduct.dualDistrib K V A (uStar ⊗ₜ[K] aStar) r :=
  A3Associative.pair_tensorSharp r uStar aStar

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Evaluation of `tensorSharp` on a pure tensor `v ⊗ₜ[K] a`: `(v ⊗ a)♯(u*) = u*(v) • a`. -/
theorem tensorSharp_tmul_formula {V : Type*} [AddCommGroup V] [Module K V]
    (v : V) (a : A) (uStar : Module.Dual K V) :
    A3Associative.tensorSharp (v ⊗ₜ[K] a) uStar = uStar v • a :=
  A3Associative.tensorSharp_def v a uStar

/-- Dual multiplication formula `\eqref{eq:acircb}` (Proposition `acircb` (1)): for a
skew-symmetric tensor `r : A ⊗[K] A`, the dual multiplication `a* ∘ b*` induced by `Δ_r` is
`R*(r♯(a*))(b*) + L*(r♯(b*))(a*)`. -/
theorem skew_dualMul_formula {r : A ⊗[K] A}
    (hskew : A3Associative.IsSkewSymmetricTensor r)
    (aStar bStar : Module.Dual K A) :
    A3Associative.dualMul (A3Associative.coboundaryComul r) aStar bStar =
      A3Associative.dualAction (A3Associative.rightMul K A)
          (A3Associative.tensorSharp r aStar) bStar +
        A3Associative.dualAction (A3Associative.leftMul K A)
          (A3Associative.tensorSharp r bStar) aStar :=
  A3Associative.dualMul_coboundaryComul_eq hskew aStar bStar

/-- Yang-Baxter defect formula `\eqref{eq:rshacircb}` (Proposition `acircb` (2)):
`⟨r♯(a*) · r♯(b*) - r♯(a* ∘ b*), c*⟩ = ⟨a* ⊗ b* ⊗ c*, AY(r)⟩`. -/
theorem tensorSharp_aybe_defect (r : A ⊗[K] A)
    (aStar bStar cStar : Module.Dual K A) :
    cStar (A3Associative.tensorSharp r aStar * A3Associative.tensorSharp r bStar -
        A3Associative.tensorSharp r
          (A3Associative.dualMul (A3Associative.coboundaryComul r) aStar bStar)) =
      TensorProduct.dualDistrib K A (A ⊗[K] A)
        (aStar ⊗ₜ[K] TensorProduct.dualDistrib K A A (bStar ⊗ₜ[K] cStar))
        (A3Associative.aybeOp r) :=
  A3Associative.pair_tensorSharp_aybeOp r aStar bStar cStar

/-- Multiplicativity of `r♯` for a solution of the $A_3$-associative Yang-Baxter equation
(Proposition `coadsharp` (1)): `r♯(a* ∘ b*) = r♯(a*) · r♯(b*)`. -/
theorem skew_aybe_tensorSharp_mul [FiniteDimensional K A]
    {r : A ⊗[K] A} (hyb : A3Associative.IsA3YangBaxterSolution r)
    (aStar bStar : Module.Dual K A) :
    A3Associative.tensorSharp r
        (A3Associative.dualMul (A3Associative.coboundaryComul r) aStar bStar) =
      A3Associative.tensorSharp r aStar * A3Associative.tensorSharp r bStar :=
  hyb.tensorSharp_dualMul_eq (Module.evalEquiv K A).injective aStar bStar

/-- Non-unital `K`-algebra homomorphism
`r♯ : A3Associative.DualAlgebra (coboundaryComul r) →ₙₐ[K] A` induced by a solution
`r : A ⊗[K] A` of the $A_3$-associative Yang-Baxter equation on a finite-dimensional
`K`-algebra `A` (Proposition `coadsharp` (1)). -/
@[expose] noncomputable def tensorSharpAlgHom [FiniteDimensional K A]
    {r : A ⊗[K] A} (hyb : A3Associative.IsA3YangBaxterSolution r) :
    A3Associative.DualAlgebra (A3Associative.coboundaryComul r) →ₙₐ[K] A where
  toFun aStar := A3Associative.tensorSharp r aStar.val
  map_mul' aStar bStar := skew_aybe_tensorSharp_mul hyb aStar.val bStar.val
  map_zero' := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Definitional formula for `tensorSharpAlgHom`. -/
theorem tensorSharpAlgHom_def [FiniteDimensional K A]
    {r : A ⊗[K] A} (hyb : A3Associative.IsA3YangBaxterSolution r) :
    tensorSharpAlgHom hyb =
      { toFun := fun aStar ↦ A3Associative.tensorSharp r aStar.val
        map_mul' := fun aStar bStar ↦ skew_aybe_tensorSharp_mul hyb aStar.val bStar.val
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp } := rfl

/-- Pointwise evaluation of `tensorSharpAlgHom`. -/
@[simp, grind =] theorem tensorSharpAlgHom_apply [FiniteDimensional K A]
    {r : A ⊗[K] A} (hyb : A3Associative.IsA3YangBaxterSolution r)
    (aStar : A3Associative.DualAlgebra (A3Associative.coboundaryComul r)) :
    tensorSharpAlgHom hyb aStar = A3Associative.tensorSharp r aStar.val := rfl

/-- Proposition `coadsharp` (1): if `r : A ⊗[K] A` is a solution of the $A_3$-associative
Yang-Baxter equation on a finite-dimensional `K`-algebra `A`, then `r♯` is a homomorphism of
non-unital `K`-algebras from `A3Associative.DualAlgebra (coboundaryComul r)` to `A`. -/
theorem skew_aybe_tensorSharp_isHom [FiniteDimensional K A]
    {r : A ⊗[K] A} (hyb : A3Associative.IsA3YangBaxterSolution r) :
    ∃ φ : A3Associative.DualAlgebra (A3Associative.coboundaryComul r) →ₙₐ[K] A,
      ∀ aStar : Module.Dual K A, φ ⟨aStar⟩ = A3Associative.tensorSharp r aStar :=
  ⟨tensorSharpAlgHom hyb, fun _ ↦ rfl⟩

/-- Equivalence between skew-symmetric solutions of the $A_3$-associative Yang-Baxter equation
and coadjoint relative Rota-Baxter operators (Proposition `coadsharp` (2), `\eqref{eq:RBope}`):
on a finite-dimensional `K`-algebra `A`, a skew-symmetric 2-tensor `r : A ⊗[K] A` solves
`AY(r) = 0` if and only if `r♯ : Module.Dual K A →ₗ[K] A` is a relative Rota-Baxter operator
associated to `(R*, L*, A*)`. -/
theorem skew_aybe_iff_coadjoint_relRotaBaxter [FiniteDimensional K A]
    {r : A ⊗[K] A} (hskew : A3Associative.IsSkewSymmetricTensor r) :
    A3Associative.IsA3YangBaxterSolution r ↔
      A3Associative.IsRelRotaBaxter
        (A3Associative.dualAction (A3Associative.rightMul K A))
        (A3Associative.dualAction (A3Associative.leftMul K A))
        (A3Associative.tensorSharp r) :=
  A3Associative.isA3YangBaxterSolution_iff_isRelRotaBaxter hskew

/-- Triangular bialgebra formulation of Proposition `coadsharp` (2): on a finite-dimensional
admissible $A_3$-associative `K`-algebra `(A, ·)`, a skew-symmetric 2-tensor `r : A ⊗[K] A`
defines a triangular $A_3$-associative bialgebra `(A, ·, Δ_r, r)` if and only if `r♯` is a
relative Rota-Baxter operator associated to `(R*, L*, A*)`. -/
theorem triangularBialgebra_iff_coadjoint_relRotaBaxter [FiniteDimensional K A]
    [A3Associative.IsA3Associative A] [A3Associative.IsAntiFlexible A]
    {r : A ⊗[K] A} (hskew : A3Associative.IsSkewSymmetricTensor r) :
    A3Associative.IsTriangularBialgebra r ↔
      A3Associative.IsRelRotaBaxter
        (A3Associative.dualAction (A3Associative.rightMul K A))
        (A3Associative.dualAction (A3Associative.leftMul K A))
        (A3Associative.tensorSharp r) :=
  A3Associative.isTriangularBialgebra_iff_isRelRotaBaxter hskew

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Expanded characterization of a Connes cocycle `\eqref{Con-co}`: `ω : A →ₗ[K] A →ₗ[K] K` is a
Connes cocycle if and only if `ω` is skew-symmetric and satisfies
`ω(x * y, z) + ω(y * z, x) + ω(z * x, y) = 0` for all `x, y, z : A`. -/
theorem connesCocycle_iff (ω : A →ₗ[K] A →ₗ[K] K) :
    A3Associative.IsConnesCocycle ω ↔
      (∀ x y : A, ω x y = -ω y x) ∧
        (∀ x y z : A, ω (x * y) z + ω (y * z) x + ω (z * x) y = 0) :=
  iff_of_eq (A3Associative.isConnesCocycle_def ω)

/-- Theorem `omegasharp` (`\eqref{eq:omega}`): on a finite-dimensional `K`-algebra `A`, if
`r : A ⊗[K] A` is skew-symmetric and `e : Module.Dual K A ≃ₗ[K] A` realizes `r♯`
(`e a* = r♯(a*)`), then `r` is a solution of the $A_3$-associative Yang-Baxter equation if and
only if `ω(x, y) = ⟨(r♯)⁻¹(x), y⟩` (`A3Associative.connesBilinOfEquiv e`) is a Connes cocycle. -/
theorem skew_aybe_iff_connesCocycle [FiniteDimensional K A]
    {r : A ⊗[K] A} (hskew : A3Associative.IsSkewSymmetricTensor r)
    (e : Module.Dual K A ≃ₗ[K] A)
    (he : ∀ aStar : Module.Dual K A, e aStar = A3Associative.tensorSharp r aStar) :
    A3Associative.IsA3YangBaxterSolution r ↔
      A3Associative.IsConnesCocycle (A3Associative.connesBilinOfEquiv e) :=
  A3Associative.isA3YangBaxterSolution_iff_isConnesCocycle hskew e he
    (A3Associative.connesBilinOfEquiv_apply e)

/-- Formula `\eqref{rsisomor}` in the proof of the invertible `r♯` corollary: when
`r : A ⊗[K] A` solves the $A_3$-associative Yang-Baxter equation and `e : Module.Dual K A ≃ₗ[K] A`
realizes `r♯`, `a* ∘ b* = (r♯)⁻¹(r♯(a*) · r♯(b*))` for all `a*, b* : Module.Dual K A`. -/
theorem invertible_aybe_dualMul_eq [FiniteDimensional K A]
    {r : A ⊗[K] A} (hyb : A3Associative.IsA3YangBaxterSolution r)
    (e : Module.Dual K A ≃ₗ[K] A)
    (he : ∀ aStar : Module.Dual K A, e aStar = A3Associative.tensorSharp r aStar)
    (aStar bStar : Module.Dual K A) :
    A3Associative.dualMul (A3Associative.coboundaryComul r) aStar bStar =
      e.symm (A3Associative.tensorSharp r aStar * A3Associative.tensorSharp r bStar) := by
  rw [← skew_aybe_tensorSharp_mul hyb aStar bStar, ← he, e.symm_apply_apply]

/-- Corollary of Theorem `omegasharp`: when `e : Module.Dual K A ≃ₗ[K] A` realizes `r♯`, `r♯`
induces a `K`-linear isomorphism
`A3Associative.DualAlgebra (coboundaryComul r) ≃ₗ[K] A`. -/
@[expose] noncomputable def invertible_aybe_tensorSharp_iso
    {r : A ⊗[K] A} (e : Module.Dual K A ≃ₗ[K] A)
    (he : ∀ aStar : Module.Dual K A, e aStar = A3Associative.tensorSharp r aStar) :
    A3Associative.DualAlgebra (A3Associative.coboundaryComul r) ≃ₗ[K] A where
  toFun aStar := A3Associative.tensorSharp r aStar.val
  invFun x := ⟨e.symm x⟩
  left_inv aStar := by
    apply A3Associative.DualAlgebra.ext
    dsimp only
    rw [← he, e.symm_apply_apply]
  right_inv x := by
    dsimp only
    rw [← he, e.apply_symm_apply]
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Definitional formula for `invertible_aybe_tensorSharp_iso`. -/
theorem invertible_aybe_tensorSharp_iso_def
    {r : A ⊗[K] A} (e : Module.Dual K A ≃ₗ[K] A)
    (he : ∀ aStar : Module.Dual K A, e aStar = A3Associative.tensorSharp r aStar) :
    invertible_aybe_tensorSharp_iso e he =
      { toFun := fun aStar ↦ A3Associative.tensorSharp r aStar.val
        invFun := fun x ↦ ⟨e.symm x⟩
        left_inv := fun aStar ↦ by
          apply A3Associative.DualAlgebra.ext
          dsimp only
          rw [← he, e.symm_apply_apply]
        right_inv := fun x ↦ by
          dsimp only
          rw [← he, e.apply_symm_apply]
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp } := rfl

/-- Pointwise evaluation of `invertible_aybe_tensorSharp_iso`. -/
@[simp, grind =] theorem invertible_aybe_tensorSharp_iso_apply
    {r : A ⊗[K] A} (e : Module.Dual K A ≃ₗ[K] A)
    (he : ∀ aStar : Module.Dual K A, e aStar = A3Associative.tensorSharp r aStar)
    (aStar : A3Associative.DualAlgebra (A3Associative.coboundaryComul r)) :
    invertible_aybe_tensorSharp_iso e he aStar =
      A3Associative.tensorSharp r aStar.val := rfl

/-- Multiplicativity of `invertible_aybe_tensorSharp_iso` when `r` solves the $A_3$-associative
Yang-Baxter equation, making `r♯` an isomorphism `(A*, ∘) ≃ (A, ·)`. -/
theorem invertible_aybe_tensorSharp_iso_map_mul [FiniteDimensional K A]
    {r : A ⊗[K] A} (hyb : A3Associative.IsA3YangBaxterSolution r)
    (e : Module.Dual K A ≃ₗ[K] A)
    (he : ∀ aStar : Module.Dual K A, e aStar = A3Associative.tensorSharp r aStar)
    (aStar bStar : A3Associative.DualAlgebra (A3Associative.coboundaryComul r)) :
    invertible_aybe_tensorSharp_iso e he (aStar * bStar) =
      invertible_aybe_tensorSharp_iso e he aStar *
        invertible_aybe_tensorSharp_iso e he bStar :=
  skew_aybe_tensorSharp_mul hyb aStar.val bStar.val

/-- Pointwise evaluation of the lifted operator `T̃ : D* →ₗ[K] D` (`T̃(a* + x) = T*(a*) - T(x)`)
on `D = A ⋉_{R*, L*} A*`. -/
theorem doubleRelRotaBaxterMap_formula [FiniteDimensional K A]
    (T : A →ₗ[K] A) (aStar : Module.Dual K A) (x : A) :
    A3Associative.doubleRelRotaBaxterMap T
        (A3Associative.semidirectDualEquiv.symm (aStar, x)) =
      A3Associative.Semidirect.inl
          (A3Associative.dualAction (A3Associative.rightMul K A))
          (A3Associative.dualAction (A3Associative.leftMul K A)) (-T x) +
        A3Associative.Semidirect.inr
          (A3Associative.dualAction (A3Associative.rightMul K A))
          (A3Associative.dualAction (A3Associative.leftMul K A)) (T.dualMap aStar) := by
  simp

/-- Lemma `TT:rRB` (`\eqref{eq:semi-TTm}`): on a finite-dimensional `K`-algebra `(A, ·)`, a
linear map `T : A →ₗ[K] A` is a relative Rota-Baxter operator of `(A, ·)` associated to
`(L, R, A)` if and only if `T̃ : D* →ₗ[K] D` (`A3Associative.doubleRelRotaBaxterMap T`) is a
relative Rota-Baxter operator of `D = A ⋉_{R*, L*} A*` associated to `(R_D*, L_D*, D*)`. -/
theorem relRotaBaxter_iff_double [FiniteDimensional K A] (T : A →ₗ[K] A) :
    A3Associative.IsRelRotaBaxter (A3Associative.leftMul K A)
        (A3Associative.rightMul K A) T ↔
      A3Associative.IsRelRotaBaxter
        (A3Associative.dualAction
          (A3Associative.rightMul K
            (A3Associative.Semidirect
              (A3Associative.dualAction (A3Associative.rightMul K A))
              (A3Associative.dualAction (A3Associative.leftMul K A)))))
        (A3Associative.dualAction
          (A3Associative.leftMul K
            (A3Associative.Semidirect
              (A3Associative.dualAction (A3Associative.rightMul K A))
              (A3Associative.dualAction (A3Associative.leftMul K A)))))
        (A3Associative.doubleRelRotaBaxterMap T) :=
  A3Associative.isRelRotaBaxter_iff_doubleRelRotaBaxter T

/-- The 2-tensor `r = T - τ(T)` (`A3Associative.doubleSkewTensor T`) in `D ⊗[K] D` for
`D = A ⋉_{R*, L*} A*` is skew-symmetric. -/
theorem doubleSkewTensor_isSkewSymmetric [FiniteDimensional K A] (T : A →ₗ[K] A) :
    A3Associative.IsSkewSymmetricTensor (A3Associative.doubleSkewTensor T) :=
  A3Associative.isSkewSymmetricTensor_doubleSkewTensor T

/-- Under the identification `D* ≃ₗ[K] A* × A`, the contraction `(T - τ(T))♯ : D* →ₗ[K] D`
coincides with `T̃ = A3Associative.doubleRelRotaBaxterMap T`. -/
theorem doubleSkewTensor_tensorSharp_eq [FiniteDimensional K A] (T : A →ₗ[K] A) :
    A3Associative.tensorSharp (A3Associative.doubleSkewTensor T) =
      A3Associative.doubleRelRotaBaxterMap T :=
  A3Associative.tensorSharp_doubleSkewTensor T

/-- Main double Yang-Baxter theorem (Section 4.2): on a finite-dimensional admissible
$A_3$-associative `K`-algebra `(A, ·)`, a linear map `T : A →ₗ[K] A` is a relative
Rota-Baxter operator of `(A, ·)` associated to `(L, R, A)` if and only if
`r = T - τ(T)` (`A3Associative.doubleSkewTensor T`) is a skew-symmetric solution of the
$A_3$-associative Yang-Baxter equation in `A ⋉_{R*, L*} A*`. -/
theorem relRotaBaxter_iff_double_aybe [FiniteDimensional K A]
    [A3Associative.IsA3Associative A] [A3Associative.IsAntiFlexible A] (T : A →ₗ[K] A) :
    A3Associative.IsRelRotaBaxter (A3Associative.leftMul K A)
        (A3Associative.rightMul K A) T ↔
      A3Associative.IsSkewSymmetricTensor (A3Associative.doubleSkewTensor T) ∧
        A3Associative.IsA3YangBaxterSolution (A3Associative.doubleSkewTensor T) :=
  ⟨fun h ↦ ⟨A3Associative.isSkewSymmetricTensor_doubleSkewTensor T,
      (A3Associative.isRelRotaBaxter_iff_isA3YangBaxterSolution_double T).mp h⟩,
    fun h ↦ (A3Associative.isRelRotaBaxter_iff_isA3YangBaxterSolution_double T).mpr h.2⟩

end RelativeRotaBaxter

end Papers.arxiv_2504_18052
