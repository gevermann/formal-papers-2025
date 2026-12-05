module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianwen Zhu, Guilai Liu, Qinxiu Sun,
   "Extending structures for pre-Poisson algebras and pre-Poisson bialgebras", arXiv:2504.15092
   (v1), https://arxiv.org/abs/2504.15092, DOI: https://doi.org/10.1080/00927872.2025.2557367.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.RingTheory.RotaBaxter.Tridendriform
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pre-Poisson Algebras, Cocycles, Representations, and Duality

This module formalizes Section 2.1 of Zhu, Liu, and Sun (`arXiv:2504.15092v1`) under standard Lean
axioms, establishing the foundational theory of Zinbiel algebras, pre-Lie algebras, and
pre-Poisson algebras over a field `k` on canonical `Mathlib` and `PaperLib` carriers, together
with Connes cocycles, symplectic Lie algebras, representations, dual representations, regular and
dual regular representations, and the explicit 2-dimensional family of pre-Poisson algebras.

## Main declarations

- `leftMulLin`, `rightMulLin`: `k`-linear left and right multiplication operator maps
  `A →ₗ[k] Module.End k A`.
- `IsConnesCocycle`, `zinbielOfConnesCocycle`: Connes cocycles on commutative associative
  algebras and the induced compatible Zinbiel algebra structure.
- `IsZinbielRep`, `dualEnd`, `IsZinbielRep.dual`, `IsZinbielRep.assocTotal`,
  `IsZinbielRep.assocLeft`, `zinbielRegularRep`: representations of Zinbiel algebras, dual
  representations, induced representations of the associated commutative associative algebra,
  and regular representations (`\label{zr}`).
- `IsSymplecticLie`, `preLieOfSymplecticLie`, `IsPreLieRep`, `IsPreLieRep.dual`,
  `IsPreLieRep.lieSub`, `IsPreLieRep.lieLeft`, `preLieRegularRep`: symplectic Lie algebras,
  induced compatible pre-Lie structures, pre-Lie representations, duals, sub-adjacent Lie
  representations, and regular representations (`\label{pl}`).
- `IsPoissonAlgOps`, `PrePoissonAlgebra`, `PrePoissonHom`,
  `PrePoissonAlgebra.subAdjacentPoisson`, `twoDimPrePoissonAlgebra`: Poisson algebra operations,
  pre-Poisson algebras, homomorphisms, the sub-adjacent Poisson algebra, and the 2-dimensional
  example (`\label{ppa eq1.1}`, `\label{ppa eq1.2}`).
- `IsPoissonRep`, `IsPrePoissonRep`, `IsPrePoissonRep.dual`, `IsPrePoissonRep.poissonTotal`,
  `IsPrePoissonRep.poissonLeft`, `prePoissonRegularRep`: representations of Poisson and
  pre-Poisson algebras, dual representations, induced Poisson representations, and regular
  representations (`\label{rppa 1.1}`–`\label{rppa 1.7}`).

## Source correspondence

- `zls.tex`, Section 2 (lines 181–423):
  - Zinbiel algebra & Connes cocycle Proposition (lines 181–215): `zinbielMul`,
    `zinbiel_mul_assoc_law`, `IsConnesCocycle`, `zinbielOfConnesCocycle`.
  - Zinbiel representation Definition, Proposition `\label{zr}`, Example (lines 217–251):
    `IsZinbielRep`, `dualEnd`, `IsZinbielRep.dual`, `IsZinbielRep.assocTotal`,
    `IsZinbielRep.assocLeft`, `zinbielRegularRep`.
  - Symplectic Lie Proposition, pre-Lie representation Definition, Proposition `\label{pl}`,
    Example (lines 253–301): `IsSymplecticLie`, `preLieOfSymplecticLie`, `IsPreLieRep`,
    `IsPreLieRep.dual`, `IsPreLieRep.lieSub`, `IsPreLieRep.lieLeft`, `preLieRegularRep`.
  - Pre-Poisson algebra Definition `\label{ppa eq1.1}`–`\label{ppa eq1.2}`, sub-adjacent
    Poisson algebra, 2D Example (lines 305–330): `IsPoissonAlgOps`, `PrePoissonAlgebra`,
    `PrePoissonHom`, `PrePoissonAlgebra.subAdjacentPoisson`, `twoDimPrePoissonAlgebra`.
  - Poisson & pre-Poisson representation Definition `\label{rppa 1.1}`–`\label{rppa 1.5}`,
    identities `\label{rppa 1.6}`–`\label{rppa 1.7}`, Dual Proposition, Regular Example
    (lines 332–423): `IsPoissonRep`, `IsPrePoissonRep`, `IsPrePoissonRep.dual`,
    `IsPrePoissonRep.poissonTotal`, `IsPrePoissonRep.poissonLeft`, `prePoissonRegularRep`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15092

open LinearMap

/-! ### 0. Linear Left and Right Multiplication Operators -/

section BilinearOperators

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

/-- `k`-linear left multiplication operator `L_mul : A →ₗ[k] Module.End k A`. -/
def leftMulLin (mul : A →ₗ[k] A →ₗ[k] A) : A →ₗ[k] Module.End k A where
  toFun := leftMul mul
  map_add' := leftMul_add mul
  map_smul' := leftMul_smul mul

theorem leftMulLin_def (mul : A →ₗ[k] A →ₗ[k] A) :
    leftMulLin mul =
      { toFun := leftMul mul
        map_add' := leftMul_add mul
        map_smul' := leftMul_smul mul } := rfl

@[simp] theorem leftMulLin_apply (mul : A →ₗ[k] A →ₗ[k] A) (x y : A) :
    leftMulLin mul x y = mul x y := rfl

/-- `k`-linear right multiplication operator `R_mul : A →ₗ[k] Module.End k A`. -/
def rightMulLin (mul : A →ₗ[k] A →ₗ[k] A) : A →ₗ[k] Module.End k A where
  toFun := rightMul mul
  map_add' := rightMul_add mul
  map_smul' := rightMul_smul mul

theorem rightMulLin_def (mul : A →ₗ[k] A →ₗ[k] A) :
    rightMulLin mul =
      { toFun := rightMul mul
        map_add' := rightMul_add mul
        map_smul' := rightMul_smul mul } := rfl

@[simp] theorem rightMulLin_apply (mul : A →ₗ[k] A →ₗ[k] A) (x y : A) :
    rightMulLin mul x y = mul y x := rfl

end BilinearOperators

/-! ### 1. Zinbiel Algebras, Connes Cocycles, and Representations -/

section Zinbiel

variable {k A V : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- The paper's Zinbiel multiplication `x * y = Z.prec y x` associated to a `ZinbielAlgebra k A`,
satisfying `x * (y * z) = (y * x) * z + (x * y) * z`. -/
def zinbielMul (Z : ZinbielAlgebra k A) : A →ₗ[k] A →ₗ[k] A := Z.prec.flip

theorem zinbielMul_def (Z : ZinbielAlgebra k A) : zinbielMul Z = Z.prec.flip := rfl

@[simp] theorem zinbielMul_apply (Z : ZinbielAlgebra k A) (x y : A) :
    zinbielMul Z x y = Z.prec y x := rfl

/-- The paper's Zinbiel identity `x * (y * z) = (y * x) * z + (x * y) * z`. -/
theorem zinbiel_mul_assoc_law (Z : ZinbielAlgebra k A) (x y z : A) :
    zinbielMul Z x (zinbielMul Z y z) =
      zinbielMul Z (zinbielMul Z y x) z + zinbielMul Z (zinbielMul Z x y) z := by
  simp only [zinbielMul_apply]
  rw [Z.prec_prec z y x, map_add, add_comm]

/-- Construct a `ZinbielAlgebra k A` from a bilinear multiplication `mul` satisfying
`x * (y * z) = (y * x) * z + (x * y) * z`. -/
def zinbielAlgebraOfMul (mul : A →ₗ[k] A →ₗ[k] A)
    (h : ∀ x y z : A, mul x (mul y z) = mul (mul y x) z + mul (mul x y) z) :
    ZinbielAlgebra k A :=
  ZinbielAlgebra.ofIsZinbielOp mul.flip fun x y z ↦ by
    simp only [LinearMap.flip_apply, map_add]
    rw [h z y x, add_comm]

theorem zinbielAlgebraOfMul_def (mul : A →ₗ[k] A →ₗ[k] A)
    (h : ∀ x y z : A, mul x (mul y z) = mul (mul y x) z + mul (mul x y) z) :
    zinbielAlgebraOfMul mul h =
      ZinbielAlgebra.ofIsZinbielOp mul.flip fun x y z ↦ by
        simp only [LinearMap.flip_apply, map_add]
        rw [h z y x, add_comm] := rfl

@[simp] theorem zinbielMul_zinbielAlgebraOfMul (mul : A →ₗ[k] A →ₗ[k] A)
    (h : ∀ x y z : A, mul x (mul y z) = mul (mul y x) z + mul (mul x y) z) :
    zinbielMul (zinbielAlgebraOfMul mul h) = mul := by
  ext x y
  rfl

/-- Associated commutative associative multiplication `x ★ y = x * y + y * x`. -/
theorem zinbiel_totalMul_eq_add_flip (Z : ZinbielAlgebra k A) (x y : A) :
    Z.totalMul x y = zinbielMul Z x y + zinbielMul Z y x := by
  simp only [ZinbielAlgebra.totalMul_apply, zinbielMul_apply, add_comm]

/-- In the canonical symmetric dendriform algebra associated to `Z`, `x * y = x ≻ y = y ≺ x`. -/
theorem zinbielMul_eq_toDendriformAlgebra (Z : ZinbielAlgebra k A) (x y : A) :
    zinbielMul Z x y = Z.toDendriformAlgebra.succ x y ∧
      zinbielMul Z x y = Z.toDendriformAlgebra.prec y x :=
  ⟨rfl, rfl⟩

/-- A non-degenerate antisymmetric bilinear form `ω` on a commutative associative algebra
`(A, star)` is a Connes cocycle if `ω(x ★ y, z) + ω(y ★ z, x) + ω(z ★ x, y) = 0`. -/
def IsConnesCocycle (star : A →ₗ[k] A →ₗ[k] A) (ω : LinearMap.BilinForm k A) : Prop :=
  ω.Nondegenerate ∧ (∀ x y : A, ω x y = -ω y x) ∧
    ∀ x y z : A, ω (star x y) z + ω (star y z) x + ω (star z x) y = 0

theorem isConnesCocycle_def (star : A →ₗ[k] A →ₗ[k] A) (ω : LinearMap.BilinForm k A) :
    IsConnesCocycle star ω = (ω.Nondegenerate ∧ (∀ x y : A, ω x y = -ω y x) ∧
      ∀ x y z : A, ω (star x y) z + ω (star y z) x + ω (star z x) y = 0) := rfl

@[simp] theorem isConnesCocycle_iff {star : A →ₗ[k] A →ₗ[k] A} {ω : LinearMap.BilinForm k A} :
    IsConnesCocycle star ω ↔ ω.Nondegenerate ∧ (∀ x y : A, ω x y = -ω y x) ∧
      ∀ x y z : A, ω (star x y) z + ω (star y z) x + ω (star z x) y = 0 := Iff.rfl

/-- Given a commutative associative algebra `(A, star)` and a Connes cocycle `ω`, any bilinear
operation `mul` satisfying `ω(x * y, z) = ω(y, x ★ z)` defines a compatible Zinbiel algebra
structure on `(A, star)`. -/
def zinbielOfConnesCocycle {star : A →ₗ[k] A →ₗ[k] A}
    (hcomm : ∀ x y : A, star x y = star y x)
    (hassoc : ∀ x y z : A, star (star x y) z = star x (star y z))
    {ω : LinearMap.BilinForm k A} (hω : IsConnesCocycle star ω)
    (mul : A →ₗ[k] A →ₗ[k] A)
    (hcompat : ∀ x y z : A, ω (mul x y) z = ω y (star x z)) :
    ZinbielAlgebra k A :=
  zinbielAlgebraOfMul mul fun x y z ↦ by
    apply sub_eq_zero.mp
    apply hω.1.1
    intro w
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    rw [hcompat x (mul y z) w, hcompat y z (star x w),
      hcompat (mul y x) z w, hcompat (mul x y) z w,
      ← map_add (ω z), ← LinearMap.add_apply (star (mul y x)) (star (mul x y)) w,
      ← map_add star (mul y x) (mul x y), ← hcompat (mul y x + mul x y) z w]
    have hsum : mul y x + mul x y = star x y := by
      apply sub_eq_zero.mp
      apply hω.1.1
      intro u
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
      rw [hcompat y x u, hcompat x y u]
      have hcy := hω.2.2 x y u
      rw [hω.2.1 (star y u) x, hω.2.1 (star u x) y, hcomm u x] at hcy
      linear_combination -hcy
    have heq : star y (star x w) = star w (star x y) := by
      rw [← hassoc y x w, hcomm y x, hcomm (star x y) w]
    rw [hsum, hcompat (star x y) z w, hcomm (star x y) w, heq, sub_self]

/-- Compatibility of `zinbielOfConnesCocycle` with `star`: `x * y + y * x = x ★ y`. -/
theorem zinbielOfConnesCocycle_totalMul {star : A →ₗ[k] A →ₗ[k] A}
    (hcomm : ∀ x y : A, star x y = star y x)
    (hassoc : ∀ x y z : A, star (star x y) z = star x (star y z))
    {ω : LinearMap.BilinForm k A} (hω : IsConnesCocycle star ω)
    (mul : A →ₗ[k] A →ₗ[k] A)
    (hcompat : ∀ x y z : A, ω (mul x y) z = ω y (star x z)) :
    (zinbielOfConnesCocycle hcomm hassoc hω mul hcompat).totalMul = star := by
  ext x y
  apply sub_eq_zero.mp
  apply hω.1.1
  intro z
  have hprec : (zinbielOfConnesCocycle hcomm hassoc hω mul hcompat).prec = mul.flip := rfl
  simp only [ZinbielAlgebra.totalMul_apply, hprec, LinearMap.flip_apply, map_sub, map_add,
    LinearMap.sub_apply, LinearMap.add_apply]
  rw [hcompat y x z, hcompat x y z]
  have hcy := hω.2.2 x y z
  rw [hω.2.1 (star y z) x, hω.2.1 (star z x) y, hcomm z x] at hcy
  linear_combination -hcy

/-- On a finite-dimensional commutative associative algebra `(A, star)` over `k` equipped with a
Connes cocycle `ω`, there exists a unique compatible Zinbiel algebra structure `Z` on `A` defined
by `ω(x * y, z) = ω(y, x ★ z)` for all `x, y, z : A`. -/
theorem existsUnique_zinbielOfConnesCocycle [FiniteDimensional k A]
    {star : A →ₗ[k] A →ₗ[k] A}
    (hcomm : ∀ x y : A, star x y = star y x)
    (hassoc : ∀ x y z : A, star (star x y) z = star x (star y z))
    {ω : LinearMap.BilinForm k A} (hω : IsConnesCocycle star ω) :
    ∃! Z : ZinbielAlgebra k A,
      (∀ x y z : A, ω (zinbielMul Z x y) z = ω y (star x z)) ∧ Z.totalMul = star := by
  let mul : A →ₗ[k] A →ₗ[k] A :=
    LinearMap.mk₂ k (fun x y ↦ (ω.toDual hω.1).symm ((ω y).comp (star x)))
      (fun x₁ x₂ y ↦ (ω.toDual hω.1).injective <| by
        ext z; simp [LinearEquiv.apply_symm_apply])
      (fun c x y ↦ (ω.toDual hω.1).injective <| by
        ext z; simp [LinearEquiv.apply_symm_apply])
      (fun x y₁ y₂ ↦ (ω.toDual hω.1).injective <| by
        ext z; simp [LinearEquiv.apply_symm_apply])
      (fun c x y ↦ (ω.toDual hω.1).injective <| by
        ext z; simp [LinearEquiv.apply_symm_apply])
  have hcompat : ∀ x y z : A, ω (mul x y) z = ω y (star x z) :=
    fun x y z ↦ by simp [mul]
  refine ⟨zinbielOfConnesCocycle hcomm hassoc hω mul hcompat,
    ⟨hcompat, zinbielOfConnesCocycle_totalMul hcomm hassoc hω mul hcompat⟩, ?_⟩
  rintro Z' ⟨hZ', -⟩
  ext x y
  apply sub_eq_zero.mp
  apply hω.1.1
  intro z
  change ω (zinbielMul Z' y x - mul y x) z = 0
  simp only [map_sub, LinearMap.sub_apply, hZ' y x z, hcompat y x z, sub_self]

/-- A representation `(V, l, r)` of a Zinbiel algebra `Z` consists of linear maps
`l, r : A →ₗ[k] Module.End k V` satisfying the Zinbiel representation identities. -/
def IsZinbielRep (Z : ZinbielAlgebra k A) (l r : A →ₗ[k] Module.End k V) : Prop :=
  (∀ x y : A, l x * l y = l (zinbielMul Z x y) + l (zinbielMul Z y x) ∧
    l (zinbielMul Z x y) + l (zinbielMul Z y x) = l y * l x) ∧
  (∀ x y : A, l x * r y = r (zinbielMul Z x y) ∧
    r (zinbielMul Z x y) = r y * r x + r y * l x)

theorem isZinbielRep_def (Z : ZinbielAlgebra k A) (l r : A →ₗ[k] Module.End k V) :
    IsZinbielRep Z l r =
      ((∀ x y : A, l x * l y = l (zinbielMul Z x y) + l (zinbielMul Z y x) ∧
        l (zinbielMul Z x y) + l (zinbielMul Z y x) = l y * l x) ∧
      (∀ x y : A, l x * r y = r (zinbielMul Z x y) ∧
        r (zinbielMul Z x y) = r y * r x + r y * l x)) := rfl

@[simp] theorem isZinbielRep_iff {Z : ZinbielAlgebra k A} {l r : A →ₗ[k] Module.End k V} :
    IsZinbielRep Z l r ↔
      (∀ x y : A, l x * l y = l (zinbielMul Z x y) + l (zinbielMul Z y x) ∧
        l (zinbielMul Z x y) + l (zinbielMul Z y x) = l y * l x) ∧
      (∀ x y : A, l x * r y = r (zinbielMul Z x y) ∧
        r (zinbielMul Z x y) = r y * r x + r y * l x) := Iff.rfl

/-- Dual operator map `f* : A →ₗ[k] Module.End k (Module.Dual k V)` defined by
`⟨f*(x) u*, v⟩ = -⟨u*, f(x) v⟩`. -/
def dualEnd (f : A →ₗ[k] Module.End k V) : A →ₗ[k] Module.End k (Module.Dual k V) where
  toFun x := -(f x).dualMap
  map_add' x y := by
    ext u v
    simp only [map_add, LinearMap.neg_apply, LinearMap.add_apply, dualMap_apply]
    ring
  map_smul' c x := by
    ext u v
    simp only [map_smul, LinearMap.neg_apply, LinearMap.smul_apply, dualMap_apply,
      RingHom.id_apply, smul_eq_mul]
    ring

theorem dualEnd_def (f : A →ₗ[k] Module.End k V) :
    dualEnd f =
      { toFun := fun x ↦ -(f x).dualMap
        map_add' := fun x y ↦ by
          ext u v
          simp only [map_add, LinearMap.neg_apply, LinearMap.add_apply, dualMap_apply]
          ring
        map_smul' := fun c x ↦ by
          ext u v
          simp only [map_smul, LinearMap.neg_apply, LinearMap.smul_apply, dualMap_apply,
            RingHom.id_apply, smul_eq_mul]
          ring } := rfl

@[simp] theorem dualEnd_apply (f : A →ₗ[k] Module.End k V) (x : A)
    (u : Module.Dual k V) (v : V) :
    dualEnd f x u v = -u (f x v) := rfl

/-- Proposition `\label{zr}`(a): If `(V, l, r)` is a representation of a Zinbiel algebra `Z`,
then `(V*, -l* - r*, r*)` is also a representation of `Z`. -/
theorem IsZinbielRep.dual {Z : ZinbielAlgebra k A} {l r : A →ₗ[k] Module.End k V}
    (h : IsZinbielRep Z l r) :
    IsZinbielRep Z (-dualEnd l - dualEnd r) (dualEnd r) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hmain : ∀ z w : A, ∀ u : Module.Dual k V, ∀ v : V,
        ((-dualEnd l - dualEnd r) z * (-dualEnd l - dualEnd r) w) u v =
          ((-dualEnd l - dualEnd r) (zinbielMul Z z w) +
            (-dualEnd l - dualEnd r) (zinbielMul Z w z)) u v := by
      intro z w u v
      have hz1 := (h.1 w z).1
      have hz2 := (h.2 w z).1
      have hz3 := (h.2 z w).2
      simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply,
        LinearMap.add_apply, neg_neg, sub_neg_eq_add]
      have hact : (l w + r w) ((l z + r z) v) =
          (l (zinbielMul Z z w) + l (zinbielMul Z w z) +
            r (zinbielMul Z z w) + r (zinbielMul Z w z)) v := by
        have heq : (l w + r w) * (l z + r z) =
            l (zinbielMul Z z w) + l (zinbielMul Z w z) +
              r (zinbielMul Z z w) + r (zinbielMul Z w z) := by
          rw [add_mul, mul_add, mul_add, hz1, hz2, hz3]
          abel
        exact DFunLike.congr_fun heq v
      have hu := congrArg u hact
      simp only [LinearMap.add_apply, map_add] at hu
      linear_combination hu
    refine ⟨by ext u v; exact hmain x y u v, ?_⟩
    ext u v
    rw [hmain y x u v, add_comm]
  · refine ⟨?_, ?_⟩
    · ext u v
      simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply,
        neg_neg]
      have hact : r y ((l x + r x) v) = r (zinbielMul Z x y) v := by
        have heq : r y * (l x + r x) = r (zinbielMul Z x y) := by
          rw [mul_add, (h.2 x y).2]
          abel
        exact DFunLike.congr_fun heq v
      have hu := congrArg u hact
      simp only [LinearMap.add_apply, map_add] at hu
      linear_combination -hu
    · ext u v
      simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply,
        LinearMap.add_apply, neg_neg, sub_neg_eq_add]
      have hact : l x (r y v) = r (zinbielMul Z x y) v :=
        DFunLike.congr_fun (h.2 x y).1 v
      rw [hact]
      ring

/-- Proposition `\label{zr}`(b): `(V, l + r)` is a representation of the associated commutative
associative algebra `(C(A), ★)`. -/
theorem IsZinbielRep.assocTotal {Z : ZinbielAlgebra k A} {l r : A →ₗ[k] Module.End k V}
    (h : IsZinbielRep Z l r) (x y : A) :
    (l + r) (Z.totalMul x y) = (l + r) x * (l + r) y := by
  rw [zinbiel_totalMul_eq_add_flip, map_add]
  simp only [LinearMap.add_apply]
  rw [add_mul, mul_add, mul_add, (h.1 x y).1, (h.2 x y).1, (h.2 y x).2]
  abel

/-- Proposition `\label{zr}`(c): `(V, l)` is a representation of the associated commutative
associative algebra `(C(A), ★)`. -/
theorem IsZinbielRep.assocLeft {Z : ZinbielAlgebra k A} {l r : A →ₗ[k] Module.End k V}
    (h : IsZinbielRep Z l r) (x y : A) :
    l (Z.totalMul x y) = l x * l y := by
  rw [zinbiel_totalMul_eq_add_flip, map_add, (h.1 x y).1]

/-- Example (lines 244–251): The regular representation `(A, L_*, R_*)` of a Zinbiel algebra `Z`
is a representation of `Z`. -/
theorem zinbielRegularRep (Z : ZinbielAlgebra k A) :
    IsZinbielRep Z (leftMulLin (zinbielMul Z)) (rightMulLin (zinbielMul Z)) := by
  refine ⟨fun x y ↦ ⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩
  · ext z
    simp only [mul_apply_eq_comp, leftMulLin_apply, LinearMap.add_apply]
    rw [zinbiel_mul_assoc_law Z x y z, add_comm]
  · ext z
    simp only [mul_apply_eq_comp, leftMulLin_apply, LinearMap.add_apply]
    exact (zinbiel_mul_assoc_law Z y x z).symm
  · ext z
    simp only [mul_apply_eq_comp, leftMulLin_apply, rightMulLin_apply]
    rw [zinbiel_mul_assoc_law Z x z y, zinbiel_mul_assoc_law Z z x y, add_comm]
  · ext z
    simp only [mul_apply_eq_comp, leftMulLin_apply, rightMulLin_apply, LinearMap.add_apply]
    rw [zinbiel_mul_assoc_law Z z x y, add_comm]

/-- The dual regular representation `(A*, -L_★*, R_**)` of a Zinbiel algebra `Z` satisfies
`-L_★* = -L_** - R_**` and forms a representation of `Z`. -/
theorem zinbielDualRegularRep (Z : ZinbielAlgebra k A) :
    -dualEnd (leftMulLin Z.totalMul) =
        -dualEnd (leftMulLin (zinbielMul Z)) - dualEnd (rightMulLin (zinbielMul Z)) ∧
      IsZinbielRep Z (-dualEnd (leftMulLin Z.totalMul))
        (dualEnd (rightMulLin (zinbielMul Z))) := by
  have heq : -dualEnd (leftMulLin Z.totalMul) =
      -dualEnd (leftMulLin (zinbielMul Z)) - dualEnd (rightMulLin (zinbielMul Z)) := by
    ext x u y
    simp only [LinearMap.neg_apply, LinearMap.sub_apply, dualEnd_apply, leftMulLin_apply,
      rightMulLin_apply, zinbiel_totalMul_eq_add_flip, map_add]
    ring
  exact ⟨heq, heq ▸ (zinbielRegularRep Z).dual⟩

end Zinbiel

/-! ### 2. Pre-Lie Algebras, Symplectic Lie Algebras, and Representations -/

section PreLie

variable {k A V : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- A Lie algebra `(A, bracket)` is symplectic if equipped with a non-degenerate antisymmetric
bilinear form `ω` satisfying the 2-cocycle condition `ω([x,y],z) + ω([y,z],x) + ω([z,x],y) = 0`. -/
def IsSymplecticLie (bracket : A →ₗ[k] A →ₗ[k] A) (ω : LinearMap.BilinForm k A) : Prop :=
  (∀ x : A, bracket x x = 0) ∧
  (∀ x y z : A, bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0) ∧
  ω.Nondegenerate ∧ (∀ x y : A, ω x y = -ω y x) ∧
  ∀ x y z : A, ω (bracket x y) z + ω (bracket y z) x + ω (bracket z x) y = 0

theorem isSymplecticLie_def (bracket : A →ₗ[k] A →ₗ[k] A) (ω : LinearMap.BilinForm k A) :
    IsSymplecticLie bracket ω =
      ((∀ x : A, bracket x x = 0) ∧
      (∀ x y z : A,
        bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0) ∧
      ω.Nondegenerate ∧ (∀ x y : A, ω x y = -ω y x) ∧
      ∀ x y z : A, ω (bracket x y) z + ω (bracket y z) x + ω (bracket z x) y = 0) := rfl

/-- Proposition (lines 267–271): On a symplectic Lie algebra `(A, [·,·], ω)`, any bilinear map
`circ` satisfying `ω(x ∘ y, z) = -ω(y, [x, z])` is left-symmetric (a pre-Lie algebra) with
commutator `[·,·]`. -/
theorem preLieOfSymplecticLie {bracket : A →ₗ[k] A →ₗ[k] A} {ω : LinearMap.BilinForm k A}
    (hω : IsSymplecticLie bracket ω) (circ : A →ₗ[k] A →ₗ[k] A)
    (hcompat : ∀ x y z : A, ω (circ x y) z = -ω y (bracket x z)) :
    IsLeftSymmetric circ ∧ commBracket circ = bracket := by
  have hskew : ∀ x y : A, bracket x y = -bracket y x := by
    intro x y
    have h0 := hω.1 (x + y)
    simp only [map_add, LinearMap.add_apply, hω.1 x, hω.1 y, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hbr : commBracket circ = bracket := by
    ext x y
    apply sub_eq_zero.mp
    apply hω.2.2.1.1
    intro z
    simp only [commBracket_apply, map_sub, LinearMap.sub_apply]
    rw [hcompat x y z, hcompat y x z]
    have hcy := hω.2.2.2.2 x y z
    rw [hω.2.2.2.1 (bracket y z) x, hω.2.2.2.1 (bracket z x) y, hskew z x, map_neg] at hcy
    linear_combination -hcy
  refine ⟨fun x y z ↦ ?_, hbr⟩
  apply sub_eq_zero.mp
  apply hω.2.2.1.1
  intro w
  simp only [mulAssociator_apply, map_sub, LinearMap.sub_apply]
  rw [hcompat (circ x y) z w, hcompat x (circ y z) w, hcompat (circ y x) z w,
    hcompat y (circ x z) w, hcompat y z (bracket x w), hcompat x z (bracket y w)]
  have h3 : ω z (bracket (circ x y) w) - ω z (bracket (circ y x) w) =
      ω z (bracket (bracket x y) w) := by
    have heq : bracket (circ x y) w - bracket (circ y x) w = bracket (bracket x y) w := by
      rw [← LinearMap.sub_apply, ← map_sub, ← commBracket_apply, hbr]
    rw [← map_sub, heq]
  have hjac := hω.2.1 x y w
  rw [hskew w x, map_neg, hskew w (bracket x y)] at hjac
  have hjac' : bracket x (bracket y w) - bracket y (bracket x w) = bracket (bracket x y) w := by
    apply sub_eq_zero.mp
    have hjac'' : bracket x (bracket y w) - bracket y (bracket x w) - bracket (bracket x y) w =
        bracket x (bracket y w) + -bracket y (bracket x w) + -bracket (bracket x y) w := by abel
    rw [hjac'', hjac]
  have h4 : ω z (bracket (circ x y) w) - ω z (bracket (circ y x) w) =
      ω z (bracket x (bracket y w)) - ω z (bracket y (bracket x w)) := by
    rw [h3, ← hjac', map_sub]
  linear_combination -h4

/-- On a finite-dimensional symplectic Lie algebra `(A, bracket, ω)` over `k`, there exists a
unique compatible pre-Lie multiplication `circ` satisfying `ω(x ∘ y, z) = -ω(y, [x, z])`. -/
theorem existsUnique_preLieOfSymplecticLie [FiniteDimensional k A]
    {bracket : A →ₗ[k] A →ₗ[k] A} {ω : LinearMap.BilinForm k A}
    (hω : IsSymplecticLie bracket ω) :
    ∃! circ : A →ₗ[k] A →ₗ[k] A,
      (∀ x y z : A, ω (circ x y) z = -ω y (bracket x z)) ∧
        IsLeftSymmetric circ ∧ commBracket circ = bracket := by
  let circ : A →ₗ[k] A →ₗ[k] A :=
    LinearMap.mk₂ k (fun x y ↦ (ω.toDual hω.2.2.1).symm (-((ω y).comp (bracket x))))
      (fun x₁ x₂ y ↦ (ω.toDual hω.2.2.1).injective <| by
        ext z; simp [LinearEquiv.apply_symm_apply]; abel)
      (fun c x y ↦ (ω.toDual hω.2.2.1).injective <| by
        ext z; simp [LinearEquiv.apply_symm_apply])
      (fun x y₁ y₂ ↦ (ω.toDual hω.2.2.1).injective <| by
        ext z; simp [LinearEquiv.apply_symm_apply]; abel)
      (fun c x y ↦ (ω.toDual hω.2.2.1).injective <| by
        ext z; simp [LinearEquiv.apply_symm_apply])
  have hcompat : ∀ x y z : A, ω (circ x y) z = -ω y (bracket x z) :=
    fun x y z ↦ by simp [circ]
  refine ⟨circ, ⟨hcompat, preLieOfSymplecticLie hω circ hcompat⟩, ?_⟩
  rintro circ' ⟨hc', -⟩
  ext x y
  apply sub_eq_zero.mp
  apply hω.2.2.1.1
  intro z
  simp only [map_sub, LinearMap.sub_apply, hc' x y z, hcompat x y z, sub_self]

/-- A representation (bimodule) `(V, ρ, μ)` of a pre-Lie algebra `(A, circ)`. -/
def IsPreLieRep (circ : A →ₗ[k] A →ₗ[k] A) (ρ μ : A →ₗ[k] Module.End k V) : Prop :=
  (∀ x y : A, ρ x * ρ y - ρ (circ x y) = ρ y * ρ x - ρ (circ y x)) ∧
  (∀ x y : A, ρ x * μ y - μ y * ρ x = μ (circ x y) - μ y * μ x)

theorem isPreLieRep_def (circ : A →ₗ[k] A →ₗ[k] A) (ρ μ : A →ₗ[k] Module.End k V) :
    IsPreLieRep circ ρ μ =
      ((∀ x y : A, ρ x * ρ y - ρ (circ x y) = ρ y * ρ x - ρ (circ y x)) ∧
      (∀ x y : A, ρ x * μ y - μ y * ρ x = μ (circ x y) - μ y * μ x)) := rfl

@[simp] theorem isPreLieRep_iff {circ : A →ₗ[k] A →ₗ[k] A} {ρ μ : A →ₗ[k] Module.End k V} :
    IsPreLieRep circ ρ μ ↔
      (∀ x y : A, ρ x * ρ y - ρ (circ x y) = ρ y * ρ x - ρ (circ y x)) ∧
      (∀ x y : A, ρ x * μ y - μ y * ρ x = μ (circ x y) - μ y * μ x) := Iff.rfl

/-- Proposition `\label{pl}`(a): If `(V, ρ, μ)` is a representation of a pre-Lie algebra
`(A, circ)`, then `(V*, ρ* - μ*, -μ*)` is also a representation of `(A, circ)`. -/
theorem IsPreLieRep.dual {circ : A →ₗ[k] A →ₗ[k] A} {ρ μ : A →ₗ[k] Module.End k V}
    (h : IsPreLieRep circ ρ μ) :
    IsPreLieRep circ (dualEnd ρ - dualEnd μ) (-dualEnd μ) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext u v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, dualEnd_apply, neg_sub]
    have h1 : (ρ y * ρ x - ρ (circ y x)) v = (ρ x * ρ y - ρ (circ x y)) v :=
      DFunLike.congr_fun (h.1 y x) v
    have h2 : (ρ y * μ x - μ x * ρ y) v = (μ (circ y x) - μ x * μ y) v :=
      DFunLike.congr_fun (h.2 y x) v
    have h3 : (ρ x * μ y - μ y * ρ x) v = (μ (circ x y) - μ y * μ x) v :=
      DFunLike.congr_fun (h.2 x y) v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h1 h2 h3
    have htot : (ρ y - μ y) ((ρ x - μ x) v) - (ρ (circ y x) - μ (circ y x)) v =
        (ρ x - μ x) ((ρ y - μ y) v) - (ρ (circ x y) - μ (circ x y)) v := by
      simp only [LinearMap.sub_apply, map_sub]
      apply sub_eq_zero.mp
      have hd1 : ρ y (ρ x v) - ρ (circ y x) v - (ρ x (ρ y v) - ρ (circ x y) v) = 0 :=
        sub_eq_zero.mpr h1
      have hd2 : ρ y (μ x v) - μ x (ρ y v) - (μ (circ y x) v - μ x (μ y v)) = 0 :=
        sub_eq_zero.mpr h2
      have hd3 : ρ x (μ y v) - μ y (ρ x v) - (μ (circ x y) v - μ y (μ x v)) = 0 :=
        sub_eq_zero.mpr h3
      have hcomb : ρ y (ρ x v) - μ y (ρ x v) - (ρ y (μ x v) - μ y (μ x v)) -
          (ρ (circ y x) v - μ (circ y x) v) -
          (ρ x (ρ y v) - μ x (ρ y v) - (ρ x (μ y v) - μ x (μ y v)) -
            (ρ (circ x y) v - μ (circ x y) v)) =
          (ρ y (ρ x v) - ρ (circ y x) v - (ρ x (ρ y v) - ρ (circ x y) v)) -
          (ρ y (μ x v) - μ x (ρ y v) - (μ (circ y x) v - μ x (μ y v))) +
          (ρ x (μ y v) - μ y (ρ x v) - (μ (circ x y) v - μ y (μ x v))) := by abel
      rw [hcomb, hd1, hd2, hd3]
      abel
    have hu := congrArg u htot
    simp only [LinearMap.sub_apply, map_sub] at hu
    linear_combination hu
  · ext u v
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply,
      neg_neg]
    have h2 : (ρ x * μ y - μ y * ρ x) v = (μ (circ x y) - μ y * μ x) v :=
      DFunLike.congr_fun (h.2 x y) v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h2
    have htot : μ y ((ρ x - μ x) v) - (ρ x - μ x) (μ y v) =
        -(μ (circ x y) v - μ x (μ y v)) := by
      simp only [LinearMap.sub_apply, map_sub]
      apply sub_eq_zero.mp
      have hd2 : ρ x (μ y v) - μ y (ρ x v) - (μ (circ x y) v - μ y (μ x v)) = 0 :=
        sub_eq_zero.mpr h2
      have hcomb : μ y (ρ x v) - μ y (μ x v) - (ρ x (μ y v) - μ x (μ y v)) -
          -(μ (circ x y) v - μ x (μ y v)) =
          -(ρ x (μ y v) - μ y (ρ x v) - (μ (circ x y) v - μ y (μ x v))) := by abel
      rw [hcomb, hd2, neg_zero]
    have hu := congrArg u htot
    simp only [LinearMap.sub_apply, map_sub, map_neg] at hu
    linear_combination -hu

/-- Proposition `\label{pl}`(b): `(V, ρ - μ)` is a representation of the sub-adjacent Lie
algebra `(A, [·,·])`. -/
theorem IsPreLieRep.lieSub {circ : A →ₗ[k] A →ₗ[k] A} {ρ μ : A →ₗ[k] Module.End k V}
    (h : IsPreLieRep circ ρ μ) (x y : A) :
    (ρ - μ) (commBracket circ x y) = (ρ - μ) x * (ρ - μ) y - (ρ - μ) y * (ρ - μ) x := by
  simp only [commBracket_apply, map_sub, LinearMap.sub_apply]
  have hd1 : ρ x * ρ y - ρ (circ x y) - (ρ y * ρ x - ρ (circ y x)) = 0 := sub_eq_zero.mpr (h.1 x y)
  have hd2 : ρ x * μ y - μ y * ρ x - (μ (circ x y) - μ y * μ x) = 0 := sub_eq_zero.mpr (h.2 x y)
  have hd3 : ρ y * μ x - μ x * ρ y - (μ (circ y x) - μ x * μ y) = 0 := sub_eq_zero.mpr (h.2 y x)
  apply sub_eq_zero.mp
  rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub]
  have hcomb : ρ (circ x y) - μ (circ x y) - (ρ (circ y x) - μ (circ y x)) -
      (ρ x * ρ y - ρ x * μ y - (μ x * ρ y - μ x * μ y) -
        (ρ y * ρ x - ρ y * μ x - (μ y * ρ x - μ y * μ x))) =
      -(ρ x * ρ y - ρ (circ x y) - (ρ y * ρ x - ρ (circ y x))) +
        (ρ x * μ y - μ y * ρ x - (μ (circ x y) - μ y * μ x)) -
        (ρ y * μ x - μ x * ρ y - (μ (circ y x) - μ x * μ y)) := by abel
  rw [hcomb, hd1, hd2, hd3]
  abel

/-- Proposition `\label{pl}`(c): `(V, ρ)` is a representation of the sub-adjacent Lie algebra
`(A, [·,·])`. -/
theorem IsPreLieRep.lieLeft {circ : A →ₗ[k] A →ₗ[k] A} {ρ μ : A →ₗ[k] Module.End k V}
    (h : IsPreLieRep circ ρ μ) (x y : A) :
    ρ (commBracket circ x y) = ρ x * ρ y - ρ y * ρ x := by
  simp only [commBracket_apply, map_sub]
  have hd1 : ρ x * ρ y - ρ (circ x y) - (ρ y * ρ x - ρ (circ y x)) = 0 := sub_eq_zero.mpr (h.1 x y)
  apply sub_eq_zero.mp
  have hcomb : ρ (circ x y) - ρ (circ y x) - (ρ x * ρ y - ρ y * ρ x) =
      -(ρ x * ρ y - ρ (circ x y) - (ρ y * ρ x - ρ (circ y x))) := by abel
  rw [hcomb, hd1, neg_zero]

/-- Example (lines 294–301): The regular representation `(A, L_∘, R_∘)` of a pre-Lie algebra
`(A, circ)` is a representation of `(A, circ)`. -/
theorem preLieRegularRep {circ : A →ₗ[k] A →ₗ[k] A} (h : IsLeftSymmetric circ) :
    IsPreLieRep circ (leftMulLin circ) (rightMulLin circ) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext z
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, leftMulLin_apply]
    have hs := h x y z
    simp only [mulAssociator_apply] at hs
    apply sub_eq_zero.mp
    have hcomb : circ x (circ y z) - circ (circ x y) z -
        (circ y (circ x z) - circ (circ y x) z) =
        -(circ (circ x y) z - circ x (circ y z) -
          (circ (circ y x) z - circ y (circ x z))) := by abel
    rw [hcomb, sub_eq_zero.mpr hs, neg_zero]
  · ext z
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, leftMulLin_apply, rightMulLin_apply]
    have hs := h x z y
    simp only [mulAssociator_apply] at hs
    apply sub_eq_zero.mp
    have hcomb : circ x (circ z y) - circ (circ x z) y -
        (circ z (circ x y) - circ (circ z x) y) =
        -(circ (circ x z) y - circ x (circ z y) -
          (circ (circ z x) y - circ z (circ x y))) := by abel
    rw [hcomb, sub_eq_zero.mpr hs, neg_zero]

/-- The dual regular representation `(A*, ad*, -R_∘*)` of a pre-Lie algebra `(A, circ)` satisfies
`ad* = L_∘* - R_∘*` and forms a representation of `(A, circ)`. -/
theorem preLieDualRegularRep {circ : A →ₗ[k] A →ₗ[k] A} (h : IsLeftSymmetric circ) :
    dualEnd (leftMulLin (commBracket circ)) =
        dualEnd (leftMulLin circ) - dualEnd (rightMulLin circ) ∧
      IsPreLieRep circ (dualEnd (leftMulLin (commBracket circ))) (-dualEnd (rightMulLin circ)) := by
  have heq : dualEnd (leftMulLin (commBracket circ)) =
      dualEnd (leftMulLin circ) - dualEnd (rightMulLin circ) := by
    ext x u y
    simp only [LinearMap.sub_apply, dualEnd_apply, leftMulLin_apply, rightMulLin_apply,
      commBracket_apply, map_sub]
    ring
  exact ⟨heq, heq ▸ (preLieRegularRep h).dual⟩

end PreLie

/-! ### 3. Pre-Poisson Algebras and Representations -/

section PrePoisson

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

/-- Predicate asserting that `(star, bracket)` defines a Poisson algebra structure on `A`
(commutative associative `star`, Lie bracket `bracket`, and Leibniz identity
`[z, x ★ y] = [z, x] ★ y + x ★ [z, y]`). -/
def IsPoissonAlgOps (star bracket : A →ₗ[k] A →ₗ[k] A) : Prop :=
  IsAssociative star ∧ (∀ x y : A, star x y = star y x) ∧
  (∀ x : A, bracket x x = 0) ∧
  (∀ x y z : A, bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0) ∧
  (∀ x y z : A, bracket z (star x y) = star (bracket z x) y + star x (bracket z y))

theorem isPoissonAlgOps_def (star bracket : A →ₗ[k] A →ₗ[k] A) :
    IsPoissonAlgOps star bracket =
      (IsAssociative star ∧ (∀ x y : A, star x y = star y x) ∧
      (∀ x : A, bracket x x = 0) ∧
      (∀ x y z : A,
        bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0) ∧
      (∀ x y z : A, bracket z (star x y) = star (bracket z x) y + star x (bracket z y))) := rfl

@[simp] theorem isPoissonAlgOps_iff {star bracket : A →ₗ[k] A →ₗ[k] A} :
    IsPoissonAlgOps star bracket ↔
      IsAssociative star ∧ (∀ x y : A, star x y = star y x) ∧
      (∀ x : A, bracket x x = 0) ∧
      (∀ x y z : A,
        bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0) ∧
      (∀ x y z : A, bracket z (star x y) = star (bracket z x) y + star x (bracket z y)) := Iff.rfl

end PrePoisson

section PrePoissonDef

variable (k A : Type*) [Field k] [AddCommGroup A] [Module k A]

/-- A pre-Poisson algebra `(A, *, ∘)` over `k` consists of a Zinbiel algebra `zinbiel` (with
product `x * y = zinbielMul zinbiel x y`) and a left-symmetric (pre-Lie) multiplication `preLie`
satisfying Eqs. `\label{ppa eq1.1}` and `\label{ppa eq1.2}`. -/
structure PrePoissonAlgebra where
  /-- Underlying Zinbiel algebra structure `(A, *)`. -/
  zinbiel : ZinbielAlgebra k A
  /-- Underlying pre-Lie bilinear multiplication `(A, ∘)`. -/
  preLie : A →ₗ[k] A →ₗ[k] A
  /-- Pre-Lie left-symmetry identity. -/
  preLie_leftSymm' : IsLeftSymmetric preLie
  /-- Compatibility `\label{ppa eq1.1}`: `[x, y] * z = x ∘ (y * z) - y * (x ∘ z)`. -/
  comm_zinbiel' : ∀ x y z : A,
    zinbielMul zinbiel (commBracket preLie x y) z =
      preLie x (zinbielMul zinbiel y z) - zinbielMul zinbiel y (preLie x z)
  /-- Compatibility `\label{ppa eq1.2}`: `(x ★ y) ∘ z = x * (y ∘ z) + y * (x ∘ z)`. -/
  total_preLie' : ∀ x y z : A,
    preLie (zinbiel.totalMul x y) z =
      zinbielMul zinbiel x (preLie y z) + zinbielMul zinbiel y (preLie x z)

end PrePoissonDef

namespace PrePoissonAlgebra

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

@[ext] theorem ext {P₁ P₂ : PrePoissonAlgebra k A}
    (hz : P₁.zinbiel = P₂.zinbiel) (hp : P₁.preLie = P₂.preLie) : P₁ = P₂ := by
  rcases P₁ with ⟨z₁, p₁, _, _, _⟩
  rcases P₂ with ⟨z₂, p₂, _, _, _⟩
  subst hz; subst hp; rfl

/-- The Zinbiel multiplication `x * y` of a pre-Poisson algebra `P`. -/
def mul (P : PrePoissonAlgebra k A) : A →ₗ[k] A →ₗ[k] A := zinbielMul P.zinbiel

theorem mul_def (P : PrePoissonAlgebra k A) : P.mul = zinbielMul P.zinbiel := rfl

@[simp] theorem mul_apply (P : PrePoissonAlgebra k A) (x y : A) :
    P.mul x y = P.zinbiel.prec y x := rfl

/-- Associated commutative associative multiplication `x ★ y = x * y + y * x`. -/
def star (P : PrePoissonAlgebra k A) : A →ₗ[k] A →ₗ[k] A := P.zinbiel.totalMul

theorem star_def (P : PrePoissonAlgebra k A) : P.star = P.zinbiel.totalMul := rfl

@[simp] theorem star_apply (P : PrePoissonAlgebra k A) (x y : A) :
    P.star x y = P.mul x y + P.mul y x :=
  zinbiel_totalMul_eq_add_flip P.zinbiel x y

/-- Sub-adjacent Lie bracket `[x, y] = x ∘ y - y ∘ x`. -/
def bracket (P : PrePoissonAlgebra k A) : A →ₗ[k] A →ₗ[k] A := commBracket P.preLie

theorem bracket_def (P : PrePoissonAlgebra k A) : P.bracket = commBracket P.preLie := rfl

@[simp] theorem bracket_apply (P : PrePoissonAlgebra k A) (x y : A) :
    P.bracket x y = P.preLie x y - P.preLie y x := rfl

theorem preLie_leftSymm (P : PrePoissonAlgebra k A) : IsLeftSymmetric P.preLie :=
  P.preLie_leftSymm'

theorem comm_zinbiel (P : PrePoissonAlgebra k A) (x y z : A) :
    P.mul (P.bracket x y) z = P.preLie x (P.mul y z) - P.mul y (P.preLie x z) :=
  P.comm_zinbiel' x y z

theorem total_preLie (P : PrePoissonAlgebra k A) (x y z : A) :
    P.preLie (P.star x y) z = P.mul x (P.preLie y z) + P.mul y (P.preLie x z) :=
  P.total_preLie' x y z

/-- The zero pre-Poisson algebra structure on `A`. -/
instance instZero : Zero (PrePoissonAlgebra k A) where
  zero :=
    { zinbiel := 0
      preLie := 0
      preLie_leftSymm' := fun _ _ _ ↦ by simp [mulAssociator_apply]
      comm_zinbiel' := fun _ _ _ ↦ by simp [zinbielMul_apply, commBracket_apply]
      total_preLie' := fun _ _ _ ↦ by simp [zinbielMul_apply] }

instance instInhabited : Inhabited (PrePoissonAlgebra k A) := ⟨0⟩

@[simp] theorem zero_zinbiel : (0 : PrePoissonAlgebra k A).zinbiel = 0 := rfl

@[simp] theorem zero_preLie : (0 : PrePoissonAlgebra k A).preLie = 0 := rfl

/-- Direct Leibniz identity `[z, x ★ y] = [z, x] ★ y + x ★ [z, y]` on `A`. -/
theorem bracket_star (P : PrePoissonAlgebra k A) (x y z : A) :
    P.bracket z (P.star x y) = P.star (P.bracket z x) y + P.star x (P.bracket z y) := by
  have hd1 : P.mul (P.bracket z x) y - (P.preLie z (P.mul x y) - P.mul x (P.preLie z y)) = 0 :=
    sub_eq_zero.mpr (P.comm_zinbiel z x y)
  have hd2 : P.mul (P.bracket z y) x - (P.preLie z (P.mul y x) - P.mul y (P.preLie z x)) = 0 :=
    sub_eq_zero.mpr (P.comm_zinbiel z y x)
  have hd3 : P.preLie (P.mul x y + P.mul y x) z -
      (P.mul x (P.preLie y z) + P.mul y (P.preLie x z)) = 0 := by
    have h3 := P.total_preLie x y z
    rw [P.star_apply] at h3
    exact sub_eq_zero.mpr h3
  apply sub_eq_zero.mp
  rw [bracket_apply, star_apply, map_add, star_apply, star_apply]
  have hcomb : P.preLie z (P.mul x y) + P.preLie z (P.mul y x) -
      P.preLie (P.mul x y + P.mul y x) z -
      (P.mul (P.bracket z x) y + P.mul y (P.bracket z x) +
        (P.mul x (P.bracket z y) + P.mul (P.bracket z y) x)) =
      -(P.mul (P.bracket z x) y - (P.preLie z (P.mul x y) - P.mul x (P.preLie z y))) -
      (P.mul (P.bracket z y) x - (P.preLie z (P.mul y x) - P.mul y (P.preLie z x))) -
      (P.preLie (P.mul x y + P.mul y x) z -
        (P.mul x (P.preLie y z) + P.mul y (P.preLie x z))) := by
    simp only [bracket_apply, map_sub]
    abel
  rw [hcomb, hd1, hd2, hd3]
  abel

/-- The sub-adjacent Poisson algebra `(A, ★, [·,·])` of a pre-Poisson algebra `P`
(`\label{ppa eq1.1}`–`1.2`). -/
theorem subAdjacentPoisson (P : PrePoissonAlgebra k A) :
    IsPoissonAlgOps P.star P.bracket := by
  refine ⟨P.zinbiel.totalMul_assoc, P.zinbiel.totalMul_comm,
    fun x ↦ commBracket_self P.preLie x, fun x y z ↦ ?_, P.bracket_star⟩
  have h1 := P.preLie_leftSymm x y z
  have h2 := P.preLie_leftSymm y z x
  have h3 := P.preLie_leftSymm z x y
  simp only [mulAssociator_apply] at h1 h2 h3
  simp only [bracket_apply, map_sub]
  apply sub_eq_zero.mp
  have hc : P.preLie x (P.preLie y z) - P.preLie (P.preLie y z) x -
      (P.preLie x (P.preLie z y) - P.preLie (P.preLie z y) x) +
      (P.preLie y (P.preLie z x) - P.preLie (P.preLie z x) y -
        (P.preLie y (P.preLie x z) - P.preLie (P.preLie x z) y)) +
      (P.preLie z (P.preLie x y) - P.preLie (P.preLie x y) z -
        (P.preLie z (P.preLie y x) - P.preLie (P.preLie y x) z)) - 0 =
      -(P.preLie (P.preLie x y) z - P.preLie x (P.preLie y z) -
        (P.preLie (P.preLie y x) z - P.preLie y (P.preLie x z))) -
      (P.preLie (P.preLie y z) x - P.preLie y (P.preLie z x) -
        (P.preLie (P.preLie z y) x - P.preLie z (P.preLie y x))) -
      (P.preLie (P.preLie z x) y - P.preLie z (P.preLie x y) -
        (P.preLie (P.preLie x z) y - P.preLie x (P.preLie z y))) := by abel
  rw [hc, sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, sub_eq_zero.mpr h3]
  abel

end PrePoissonAlgebra

section HomAndExample

variable {k A B : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B]

/-- A homomorphism of pre-Poisson algebras `P₁ → P₂` is a `k`-linear map preserving both `*`
and `∘`. -/
structure PrePoissonHom (P₁ : PrePoissonAlgebra k A) (P₂ : PrePoissonAlgebra k B)
    extends A →ₗ[k] B where
  /-- Preservation of the Zinbiel product. -/
  map_mul' : ∀ x y : A, toFun (P₁.mul x y) = P₂.mul (toFun x) (toFun y)
  /-- Preservation of the pre-Lie product. -/
  map_preLie' : ∀ x y : A, toFun (P₁.preLie x y) = P₂.preLie (toFun x) (toFun y)

namespace PrePoissonHom

instance {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B} :
    FunLike (PrePoissonHom P₁ P₂) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨fₗ, _, _⟩
    rcases g with ⟨gₗ, _, _⟩
    obtain rfl : fₗ = gₗ := DFunLike.coe_injective h
    rfl

instance {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B} :
    LinearMapClass (PrePoissonHom P₁ P₂) k A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

@[ext] theorem ext {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    {f g : PrePoissonHom P₁ P₂} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

theorem map_mul {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonHom P₁ P₂) (x y : A) :
    f (P₁.mul x y) = P₂.mul (f x) (f y) := f.map_mul' x y

@[simp] theorem map_prec {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonHom P₁ P₂) (x y : A) :
    f (P₁.zinbiel.prec x y) = P₂.zinbiel.prec (f x) (f y) := f.map_mul' y x

@[simp] theorem map_preLie {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B}
    (f : PrePoissonHom P₁ P₂) (x y : A) :
    f (P₁.preLie x y) = P₂.preLie (f x) (f y) := f.map_preLie' x y

/-- Identity homomorphism on a pre-Poisson algebra. -/
def id (P : PrePoissonAlgebra k A) : PrePoissonHom P P where
  toLinearMap := LinearMap.id
  map_mul' _ _ := rfl
  map_preLie' _ _ := rfl

@[simp] theorem id_apply (P : PrePoissonAlgebra k A) (x : A) : id P x = x := rfl

/-- Composition of pre-Poisson algebra homomorphisms. -/
def comp {C : Type*} [AddCommGroup C] [Module k C]
    {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B} {P₃ : PrePoissonAlgebra k C}
    (g : PrePoissonHom P₂ P₃) (f : PrePoissonHom P₁ P₂) : PrePoissonHom P₁ P₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_mul' x y := by
    change g (f (P₁.mul x y)) = P₃.mul (g (f x)) (g (f y))
    rw [map_mul, map_mul]
  map_preLie' x y := by
    change g (f (P₁.preLie x y)) = P₃.preLie (g (f x)) (g (f y))
    rw [map_preLie, map_preLie]

@[simp] theorem comp_apply {C : Type*} [AddCommGroup C] [Module k C]
    {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k B} {P₃ : PrePoissonAlgebra k C}
    (g : PrePoissonHom P₂ P₃) (f : PrePoissonHom P₁ P₂) (x : A) :
    comp g f x = g (f x) := rfl

end PrePoissonHom

/-- Example (lines 321–330): On `k × k` with basis `e₁ = (1, 0), e₂ = (0, 1)` and parameters
`a, b, c : k`, `e₁ * e₁ = a e₂` (other basis products `0`) and `e₁ ∘ e₁ = b e₁ + c e₂`,
`e₁ ∘ e₂ = b e₂`, `e₂ ∘ e₁ = b e₂`, `e₂ ∘ e₂ = 0` defines a pre-Poisson algebra. -/
def twoDimPrePoissonAlgebra (a b c : k) : PrePoissonAlgebra k (k × k) :=
  let zMul : (k × k) →ₗ[k] (k × k) →ₗ[k] (k × k) :=
    LinearMap.mk₂ k (fun x y : k × k ↦ ((0 : k), a * (x.1 * y.1)))
      (fun x₁ x₂ y ↦ by ext <;> simp [add_mul, mul_add])
      (fun r x y ↦ by ext <;> simp; ring)
      (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
      (fun r x y ↦ by ext <;> simp; ring)
  let pMul : (k × k) →ₗ[k] (k × k) →ₗ[k] (k × k) :=
    LinearMap.mk₂ k
      (fun x y : k × k ↦ (b * (x.1 * y.1), c * (x.1 * y.1) + b * (x.1 * y.2 + x.2 * y.1)))
      (fun x₁ x₂ y ↦ by ext <;> simp <;> ring)
      (fun r x y ↦ by ext <;> simp <;> ring)
      (fun x y₁ y₂ ↦ by ext <;> simp <;> ring)
      (fun r x y ↦ by ext <;> simp <;> ring)
  { zinbiel := zinbielAlgebraOfMul zMul (fun x y z ↦ by ext <;> simp [zMul])
    preLie := pMul
    preLie_leftSymm' := fun x y z ↦ by
      ext <;> simp [mulAssociator_apply, pMul] <;> ring
    comm_zinbiel' := fun x y z ↦ by
      rw [zinbielMul_zinbielAlgebraOfMul]
      ext <;> simp [commBracket_apply, zMul, pMul]; ring
    total_preLie' := fun x y z ↦ by
      rw [zinbielMul_zinbielAlgebraOfMul, zinbiel_totalMul_eq_add_flip,
        zinbielMul_zinbielAlgebraOfMul]
      ext <;> simp [zMul, pMul]; ring }

/-- Non-degeneracy witness for `twoDimPrePoissonAlgebra`: for `(a, b, c) = (1, 1, 1)`, both
products are nonzero (`e₁ * e₁ = e₂ ≠ 0` and `e₁ ∘ e₁ = e₁ + e₂ ≠ 0`). -/
theorem twoDimPrePoissonAlgebra_nontrivial :
    (twoDimPrePoissonAlgebra (1 : k) 1 1).mul (1, 0) (1, 0) ≠ 0 ∧
      (twoDimPrePoissonAlgebra (1 : k) 1 1).preLie (1, 0) (1, 0) ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congrArg Prod.snd h
    simp [twoDimPrePoissonAlgebra, zinbielAlgebraOfMul] at h2
  · have h1 := congrArg Prod.fst h
    simp [twoDimPrePoissonAlgebra] at h1

end HomAndExample

/-! ### 4. Representations of Poisson and Pre-Poisson Algebras -/

section PrePoissonRep

variable {k A V : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- Definition (lines 334–345): A representation `(V, f, g)` of a Poisson algebra
`(A, star, bracket)`. -/
def IsPoissonRep (star bracket : A →ₗ[k] A →ₗ[k] A)
    (f g : A →ₗ[k] Module.End k V) : Prop :=
  (∀ x y : A, f (star x y) = f x * f y) ∧
  (∀ x y : A, g (bracket x y) = g x * g y - g y * g x) ∧
  (∀ x y : A, g (star x y) = f y * g x + f x * g y) ∧
  (∀ x y : A, f (bracket x y) = g x * f y - f y * g x)

theorem isPoissonRep_def (star bracket : A →ₗ[k] A →ₗ[k] A)
    (f g : A →ₗ[k] Module.End k V) :
    IsPoissonRep star bracket f g =
      ((∀ x y : A, f (star x y) = f x * f y) ∧
      (∀ x y : A, g (bracket x y) = g x * g y - g y * g x) ∧
      (∀ x y : A, g (star x y) = f y * g x + f x * g y) ∧
      (∀ x y : A, f (bracket x y) = g x * f y - f y * g x)) := rfl

@[simp] theorem isPoissonRep_iff {star bracket : A →ₗ[k] A →ₗ[k] A}
    {f g : A →ₗ[k] Module.End k V} :
    IsPoissonRep star bracket f g ↔
      (∀ x y : A, f (star x y) = f x * f y) ∧
      (∀ x y : A, g (bracket x y) = g x * g y - g y * g x) ∧
      (∀ x y : A, g (star x y) = f y * g x + f x * g y) ∧
      (∀ x y : A, f (bracket x y) = g x * f y - f y * g x) := Iff.rfl

/-- Definition (lines 346–361): A representation `(V, l, r, ρ, μ)` of a pre-Poisson algebra
`P`, satisfying `\label{rppa 1.1}`–`\label{rppa 1.5}`. -/
def IsPrePoissonRep (P : PrePoissonAlgebra k A)
    (l r ρ μ : A →ₗ[k] Module.End k V) : Prop :=
  IsZinbielRep P.zinbiel l r ∧
  IsPreLieRep P.preLie ρ μ ∧
  (∀ x y : A, l (P.bracket x y) = ρ x * l y - l y * ρ x) ∧
  (∀ x y : A, ρ (P.star x y) = l x * ρ y + l y * ρ x) ∧
  (∀ x y : A, r x * (ρ y - μ y) = l y * μ x - μ (P.mul y x)) ∧
  (∀ x y : A, μ x * (l y + r y) = r (P.preLie y x) + l y * μ x) ∧
  (∀ x y : A, r x * (ρ y - μ y) = ρ y * r x - r (P.preLie y x))

theorem isPrePoissonRep_def (P : PrePoissonAlgebra k A)
    (l r ρ μ : A →ₗ[k] Module.End k V) :
    IsPrePoissonRep P l r ρ μ =
      (IsZinbielRep P.zinbiel l r ∧
      IsPreLieRep P.preLie ρ μ ∧
      (∀ x y : A, l (P.bracket x y) = ρ x * l y - l y * ρ x) ∧
      (∀ x y : A, ρ (P.star x y) = l x * ρ y + l y * ρ x) ∧
      (∀ x y : A, r x * (ρ y - μ y) = l y * μ x - μ (P.mul y x)) ∧
      (∀ x y : A, μ x * (l y + r y) = r (P.preLie y x) + l y * μ x) ∧
      (∀ x y : A, r x * (ρ y - μ y) = ρ y * r x - r (P.preLie y x))) := rfl

@[simp] theorem isPrePoissonRep_iff {P : PrePoissonAlgebra k A}
    {l r ρ μ : A →ₗ[k] Module.End k V} :
    IsPrePoissonRep P l r ρ μ ↔
      IsZinbielRep P.zinbiel l r ∧
      IsPreLieRep P.preLie ρ μ ∧
      (∀ x y : A, l (P.bracket x y) = ρ x * l y - l y * ρ x) ∧
      (∀ x y : A, ρ (P.star x y) = l x * ρ y + l y * ρ x) ∧
      (∀ x y : A, r x * (ρ y - μ y) = l y * μ x - μ (P.mul y x)) ∧
      (∀ x y : A, μ x * (l y + r y) = r (P.preLie y x) + l y * μ x) ∧
      (∀ x y : A, r x * (ρ y - μ y) = ρ y * r x - r (P.preLie y x)) := Iff.rfl

/-- Equation `\label{rppa 1.6}`: `ρ(x ★ y) = ρ(y) l(x) + ρ(x) l(y)`. -/
theorem IsPrePoissonRep.rho_star_right {P : PrePoissonAlgebra k A}
    {l r ρ μ : A →ₗ[k] Module.End k V} (h : IsPrePoissonRep P l r ρ μ) (x y : A) :
    ρ (P.star x y) = ρ y * l x + ρ x * l y := by
  have hd1 : l (P.bracket x y) - (ρ x * l y - l y * ρ x) = 0 := sub_eq_zero.mpr (h.2.2.1 x y)
  have hd2 : l (P.bracket y x) - (ρ y * l x - l x * ρ y) = 0 := sub_eq_zero.mpr (h.2.2.1 y x)
  have hd3 : ρ (P.star x y) - (l x * ρ y + l y * ρ x) = 0 := sub_eq_zero.mpr (h.2.2.2.1 x y)
  have hbr : P.bracket x y + P.bracket y x = 0 := by
    simp only [PrePoissonAlgebra.bracket_apply]; abel
  have h0 : l (P.bracket x y) + l (P.bracket y x) = 0 := by
    rw [← map_add, hbr, map_zero]
  apply sub_eq_zero.mp
  have hcomb : ρ (P.star x y) - (ρ y * l x + ρ x * l y) =
      (ρ (P.star x y) - (l x * ρ y + l y * ρ x)) +
      (l (P.bracket x y) - (ρ x * l y - l y * ρ x)) +
      (l (P.bracket y x) - (ρ y * l x - l x * ρ y)) -
      (l (P.bracket x y) + l (P.bracket y x)) := by abel
  rw [hcomb, hd3, hd1, hd2, h0]
  abel

/-- Equation `\label{rppa 1.7}`: `r(y ∘ x) - μ(y * x) = ρ(y) r(x) - l(y) μ(x)`. -/
theorem IsPrePoissonRep.right_preLie_sub_mu_mul {P : PrePoissonAlgebra k A}
    {l r ρ μ : A →ₗ[k] Module.End k V} (h : IsPrePoissonRep P l r ρ μ) (x y : A) :
    r (P.preLie y x) - μ (P.mul y x) = ρ y * r x - l y * μ x := by
  have hd1 : r x * (ρ y - μ y) - (l y * μ x - μ (P.mul y x)) = 0 :=
    sub_eq_zero.mpr (h.2.2.2.2.1 x y)
  have hd2 : r x * (ρ y - μ y) - (ρ y * r x - r (P.preLie y x)) = 0 :=
    sub_eq_zero.mpr (h.2.2.2.2.2.2 x y)
  apply sub_eq_zero.mp
  have hcomb : r (P.preLie y x) - μ (P.mul y x) - (ρ y * r x - l y * μ x) =
      (r x * (ρ y - μ y) - (ρ y * r x - r (P.preLie y x))) -
      (r x * (ρ y - μ y) - (l y * μ x - μ (P.mul y x))) := by abel
  rw [hcomb, hd2, hd1, sub_self]

/-- Proposition (lines 372–384)(a): The dual `(V*, -l* - r*, r*, ρ* - μ*, -μ*)` of a
pre-Poisson representation `(V, l, r, ρ, μ)` is a representation of `P`. -/
theorem IsPrePoissonRep.dual {P : PrePoissonAlgebra k A}
    {l r ρ μ : A →ₗ[k] Module.End k V} (h : IsPrePoissonRep P l r ρ μ) :
    IsPrePoissonRep P (-dualEnd l - dualEnd r) (dualEnd r)
      (dualEnd ρ - dualEnd μ) (-dualEnd μ) := by
  refine ⟨h.1.dual, h.2.1.dual, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    ext u v
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply,
      neg_neg]
    have e1 := DFunLike.congr_fun (h.2.2.1 x y) v
    have e2 := DFunLike.congr_fun (h.2.2.2.2.2.2 y x) v
    have e4 := DFunLike.congr_fun (h.2.2.2.2.2.1 x y) v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, mul_sub, mul_add,
      PrePoissonAlgebra.bracket_apply, map_sub] at e1 e2 e4
    have hact : (l y + r y) ((ρ x - μ x) v) - (ρ x - μ x) ((l y + r y) v) =
        -((l (P.bracket x y) + r (P.bracket x y)) v) := by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub,
        PrePoissonAlgebra.bracket_apply]
      calc l y (ρ x v) + r y (ρ x v) - (l y (μ x v) + r y (μ x v)) -
            (ρ x (l y v) - μ x (l y v) + (ρ x (r y v) - μ x (r y v)))
          = -(ρ x (l y v) - l y (ρ x v)) + (r y (ρ x v) - r y (μ x v)) -
              ρ x (r y v) + (μ x (l y v) + μ x (r y v)) - l y (μ x v) := by abel
        _ = -(l (P.preLie x y) v - l (P.preLie y x) v) +
              (ρ x (r y v) - r (P.preLie x y) v) -
              ρ x (r y v) + (r (P.preLie y x) v + l y (μ x v)) - l y (μ x v) := by
              rw [← e1, e2, e4]
        _ = -(l (P.preLie x y) v - l (P.preLie y x) v +
              (r (P.preLie x y) v - r (P.preLie y x) v)) := by abel
    have hu := congrArg u hact
    simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, map_neg] at hu
    linear_combination hu
  · intro x y
    ext u v
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply,
      LinearMap.add_apply, neg_neg, sub_neg_eq_add]
    have e1 := DFunLike.congr_fun (h.rho_star_right x y) v
    have e2 := DFunLike.congr_fun (h.2.2.2.2.2.1 y x) v
    have e3 := DFunLike.congr_fun (h.2.2.2.2.2.1 x y) v
    have e4 := DFunLike.congr_fun (h.right_preLie_sub_mu_mul y x) v
    have e5 := DFunLike.congr_fun (h.right_preLie_sub_mu_mul x y) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_add,
      PrePoissonAlgebra.star_apply, map_add] at e1 e2 e3 e4 e5
    have hact : (ρ y - μ y) ((l x + r x) v) + (ρ x - μ x) ((l y + r y) v) =
        (ρ (P.star x y) - μ (P.star x y)) v := by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add,
        PrePoissonAlgebra.star_apply]
      calc ρ y (l x v) - μ y (l x v) + (ρ y (r x v) - μ y (r x v)) +
            (ρ x (l y v) - μ x (l y v) + (ρ x (r y v) - μ x (r y v)))
          = (ρ y (l x v) + ρ x (l y v)) - (μ y (l x v) + μ y (r x v)) -
              (μ x (l y v) + μ x (r y v)) + ρ x (r y v) + ρ y (r x v) := by abel
        _ = (ρ (P.mul x y) v + ρ (P.mul y x) v) - (r (P.preLie x y) v + l x (μ y v)) -
              (r (P.preLie y x) v + l y (μ x v)) + ρ x (r y v) + ρ y (r x v) := by
              rw [← e1, e2, e3]
        _ = (ρ (P.mul x y) v + ρ (P.mul y x) v) - r (P.preLie x y) v +
              (ρ x (r y v) - l x (μ y v)) - r (P.preLie y x) v +
              (ρ y (r x v) - l y (μ x v)) := by abel
        _ = (ρ (P.mul x y) v + ρ (P.mul y x) v) - r (P.preLie x y) v +
              (r (P.preLie x y) v - μ (P.mul x y) v) - r (P.preLie y x) v +
              (r (P.preLie y x) v - μ (P.mul y x) v) := by rw [← e4, ← e5]
        _ = ρ (P.mul x y) v + ρ (P.mul y x) v - (μ (P.mul x y) v + μ (P.mul y x) v) := by abel
    have hu := congrArg u hact
    simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub] at hu
    linear_combination hu
  · intro x y
    ext u v
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply,
      LinearMap.add_apply, neg_neg, sub_neg_eq_add]
    have e := DFunLike.congr_fun (h.2.2.2.2.2.1 x y) v
    have e' := DFunLike.congr_fun (h.right_preLie_sub_mu_mul x y) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_add] at e e'
    have hact : ρ y (r x v) = μ x ((l y + r y) v) - μ (P.mul y x) v := by
      simp only [LinearMap.add_apply, map_add]
      calc ρ y (r x v) = (ρ y (r x v) - l y (μ x v)) + l y (μ x v) := by abel
        _ = (r (P.preLie y x) v - μ (P.mul y x) v) + l y (μ x v) := by rw [← e']
        _ = (r (P.preLie y x) v + l y (μ x v)) - μ (P.mul y x) v := by abel
        _ = μ x (l y v) + μ x (r y v) - μ (P.mul y x) v := by rw [← e]
    have hu := congrArg u hact
    simp only [LinearMap.add_apply, map_add, map_sub] at hu
    linear_combination hu
  · intro x y
    ext u v
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply,
      LinearMap.add_apply, neg_neg, sub_neg_eq_add]
    have e := DFunLike.congr_fun (h.2.2.2.2.2.1 x y) v
    simp only [LinearMap.add_apply, mul_apply_eq_comp, mul_add] at e
    have hu := congrArg u e
    simp only [map_add] at hu
    linear_combination -hu
  · intro x y
    ext u v
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply,
      LinearMap.add_apply, neg_neg, sub_neg_eq_add]
    have e := DFunLike.congr_fun (h.2.2.2.2.2.2 x y) v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, mul_sub] at e
    have hact : ρ y (r x v) = r x ((ρ y - μ y) v) + r (P.preLie y x) v := by
      simp only [LinearMap.sub_apply, map_sub]
      calc ρ y (r x v) = (ρ y (r x v) - r (P.preLie y x) v) + r (P.preLie y x) v := by abel
        _ = r x (ρ y v) - r x (μ y v) + r (P.preLie y x) v := by rw [← e]
    have hu := congrArg u hact
    simp only [LinearMap.sub_apply, map_add, map_sub] at hu
    linear_combination hu

/-- Proposition (lines 372–384)(b): `(V, l + r, ρ - μ)` is a representation of the sub-adjacent
Poisson algebra `(A, ★, [·,·])`. -/
theorem IsPrePoissonRep.poissonTotal {P : PrePoissonAlgebra k A}
    {l r ρ μ : A →ₗ[k] Module.End k V} (h : IsPrePoissonRep P l r ρ μ) :
    IsPoissonRep P.star P.bracket (l + r) (ρ - μ) := by
  refine ⟨h.1.assocTotal, h.2.1.lieSub, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [P.star_apply, map_add]
    simp only [LinearMap.add_apply, LinearMap.sub_apply]
    have e1 := h.2.2.2.1 x y
    have e2 := h.2.2.2.2.1 y x
    have e3 := h.2.2.2.2.1 x y
    rw [P.star_apply, map_add] at e1
    simp only [mul_sub, add_mul] at *
    calc ρ (P.mul x y) - μ (P.mul x y) + (ρ (P.mul y x) - μ (P.mul y x))
        = (ρ (P.mul x y) + ρ (P.mul y x)) - μ (P.mul x y) - μ (P.mul y x) := by abel
      _ = (l x * ρ y + l y * ρ x) + (r y * ρ x - r y * μ x - l x * μ y) +
            (r x * ρ y - r x * μ y - l y * μ x) := by
            have h2' : -μ (P.mul x y) = r y * ρ x - r y * μ x - l x * μ y := by
              apply sub_eq_zero.mp
              have hd := sub_eq_zero.mpr e2
              have hc : -μ (P.mul x y) - (r y * ρ x - r y * μ x - l x * μ y) =
                  -(r y * ρ x - r y * μ x - (l x * μ y - μ (P.mul x y))) := by abel
              rw [hc, hd, neg_zero]
            have h3' : -μ (P.mul y x) = r x * ρ y - r x * μ y - l y * μ x := by
              apply sub_eq_zero.mp
              have hd := sub_eq_zero.mpr e3
              have hc : -μ (P.mul y x) - (r x * ρ y - r x * μ y - l y * μ x) =
                  -(r x * ρ y - r x * μ y - (l y * μ x - μ (P.mul y x))) := by abel
              rw [hc, hd, neg_zero]
            rw [e1, sub_eq_add_neg, sub_eq_add_neg, h2', h3']
      _ = (l y * ρ x + r y * ρ x - (l y * μ x + r y * μ x)) +
            (l x * ρ y + r x * ρ y - (l x * μ y + r x * μ y)) := by abel
  · rw [P.bracket_apply, map_sub]
    simp only [LinearMap.add_apply, LinearMap.sub_apply]
    have e1 := h.2.2.1 x y
    have e2 := h.2.2.2.2.2.2 y x
    have e3 := h.2.2.2.2.2.1 x y
    rw [P.bracket_apply, map_sub] at e1
    simp only [sub_mul, mul_sub, mul_add, add_mul] at *
    calc l (P.preLie x y) + r (P.preLie x y) - (l (P.preLie y x) + r (P.preLie y x))
        = (l (P.preLie x y) - l (P.preLie y x)) + r (P.preLie x y) - r (P.preLie y x) := by abel
      _ = (ρ x * l y - l y * ρ x) + (ρ x * r y - (r y * ρ x - r y * μ x)) -
            (μ x * l y + μ x * r y - l y * μ x) := by
            have hr1 : r (P.preLie x y) = ρ x * r y - (r y * ρ x - r y * μ x) := by
              apply sub_eq_zero.mp
              have hd := sub_eq_zero.mpr e2
              have hc : r (P.preLie x y) - (ρ x * r y - (r y * ρ x - r y * μ x)) =
                  r y * ρ x - r y * μ x - (ρ x * r y - r (P.preLie x y)) := by abel
              rw [hc, hd]
            have hr2 : r (P.preLie y x) = μ x * l y + μ x * r y - l y * μ x := by
              apply sub_eq_zero.mp
              have hd := sub_eq_zero.mpr e3
              have hc : r (P.preLie y x) - (μ x * l y + μ x * r y - l y * μ x) =
                  -(μ x * l y + μ x * r y - (r (P.preLie y x) + l y * μ x)) := by abel
              rw [hc, hd, neg_zero]
            rw [e1, hr1, hr2]
      _ = ρ x * l y - μ x * l y + (ρ x * r y - μ x * r y) -
            (l y * ρ x + r y * ρ x - (l y * μ x + r y * μ x)) := by abel

/-- Proposition (lines 372–384)(c): `(V, l, ρ)` is a representation of the sub-adjacent
Poisson algebra `(A, ★, [·,·])`. -/
theorem IsPrePoissonRep.poissonLeft {P : PrePoissonAlgebra k A}
    {l r ρ μ : A →ₗ[k] Module.End k V} (h : IsPrePoissonRep P l r ρ μ) :
    IsPoissonRep P.star P.bracket l ρ :=
  ⟨h.1.assocLeft, h.2.1.lieLeft,
    fun x y ↦ by rw [h.2.2.2.1 x y, add_comm],
    fun x y ↦ h.2.2.1 x y⟩

/-- Example (lines 413–423): The regular representation `(A, L_*, R_*, L_∘, R_∘)` of a
pre-Poisson algebra `P` is a representation of `P`. -/
theorem prePoissonRegularRep (P : PrePoissonAlgebra k A) :
    IsPrePoissonRep P (leftMulLin P.mul) (rightMulLin P.mul)
      (leftMulLin P.preLie) (rightMulLin P.preLie) := by
  refine ⟨zinbielRegularRep P.zinbiel, preLieRegularRep P.preLie_leftSymm,
    fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext z
    simp only [mul_apply_eq_comp, leftMulLin_apply, LinearMap.sub_apply]
    exact P.comm_zinbiel x y z
  · ext z
    simp only [mul_apply_eq_comp, leftMulLin_apply, LinearMap.add_apply]
    exact P.total_preLie x y z
  · ext z
    simp only [mul_apply_eq_comp, leftMulLin_apply, rightMulLin_apply, LinearMap.sub_apply,
      map_sub]
    have h1 := P.comm_zinbiel z y x
    simp only [PrePoissonAlgebra.bracket_apply, map_sub, LinearMap.sub_apply] at h1
    apply sub_eq_zero.mp
    have hd := sub_eq_zero.mpr h1
    have hc : P.mul (P.preLie y z) x - P.mul (P.preLie z y) x -
        (P.mul y (P.preLie z x) - P.preLie z (P.mul y x)) =
        -(P.mul (P.preLie z y) x - P.mul (P.preLie y z) x -
          (P.preLie z (P.mul y x) - P.mul y (P.preLie z x))) := by abel
    rw [hc, hd, neg_zero]
  · ext z
    simp only [mul_apply_eq_comp, leftMulLin_apply, rightMulLin_apply, LinearMap.add_apply,
      map_add]
    have h1 := P.total_preLie y z x
    simp only [PrePoissonAlgebra.star_apply, map_add, LinearMap.add_apply] at h1
    rw [add_comm (P.mul z (P.preLie y x))]
    exact h1
  · ext z
    simp only [mul_apply_eq_comp, leftMulLin_apply, rightMulLin_apply, LinearMap.sub_apply,
      map_sub]
    have h1 := P.comm_zinbiel y z x
    simp only [PrePoissonAlgebra.bracket_apply, map_sub, LinearMap.sub_apply] at h1
    exact h1

/-- If `(V, f, g)` is a representation of a Poisson algebra `(A, star, bracket)` (with commutative
`star` and skew-symmetric `bracket`), then `(V*, -f*, g*)` is also a representation of
`(A, star, bracket)`. -/
theorem IsPoissonRep.dual {star bracket : A →ₗ[k] A →ₗ[k] A}
    (hcomm : ∀ x y : A, star x y = star y x)
    (hskew : ∀ x y : A, bracket x y + bracket y x = 0)
    {f g : A →ₗ[k] Module.End k V} (h : IsPoissonRep star bracket f g) :
    IsPoissonRep star bracket (-dualEnd f) (dualEnd g) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext u v
    simp only [LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply, neg_neg]
    have hf : f (star x y) v = f y (f x v) := by
      rw [hcomm x y, h.1 y x]; rfl
    rw [hf]
  · ext u v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, dualEnd_apply, neg_neg]
    have hg : g (bracket x y) v = g x (g y v) - g y (g x v) := DFunLike.congr_fun (h.2.1 x y) v
    rw [hg, map_sub]
    ring
  · ext u v
    simp only [LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply, neg_neg]
    have h1 := DFunLike.congr_fun (h.2.2.1 x y) v
    have h2 := DFunLike.congr_fun (h.2.2.2 x y) v
    have h3 := DFunLike.congr_fun (h.2.2.2 y x) v
    have h0 : f (bracket x y) v + f (bracket y x) v = 0 := by
      rw [← LinearMap.add_apply, ← map_add, hskew x y, map_zero, LinearMap.zero_apply]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp] at h1 h2 h3
    have hact : g (star x y) v = g x (f y v) + g y (f x v) := by
      calc g (star x y) v
          = f y (g x v) + f x (g y v) + (f (bracket x y) v + f (bracket y x) v) := by
              rw [h1, h0, add_zero]
        _ = g x (f y v) + g y (f x v) := by rw [h2, h3]; abel
    rw [hact, map_add]
    ring
  · ext u v
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply, neg_neg]
    have h2 := DFunLike.congr_fun (h.2.2.2 x y) v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h2
    rw [h2, map_sub]
    ring

/-- Dual regular representation `(A*, -L_★*, R_**, ad*, -R_∘*)` of a pre-Poisson algebra `P`,
together with the sub-adjacent Poisson representations `(A, L_*, L_∘)` and `(A*, -L_**, L_∘*)`. -/
theorem prePoissonDualRegularAndPoissonReps (P : PrePoissonAlgebra k A) :
    IsPrePoissonRep P (-dualEnd (leftMulLin P.star)) (dualEnd (rightMulLin P.mul))
        (dualEnd (leftMulLin P.bracket)) (-dualEnd (rightMulLin P.preLie)) ∧
      IsPoissonRep P.star P.bracket (leftMulLin P.mul) (leftMulLin P.preLie) ∧
      IsPoissonRep P.star P.bracket (-dualEnd (leftMulLin P.mul))
        (dualEnd (leftMulLin P.preLie)) := by
  have h1 := (zinbielDualRegularRep P.zinbiel).1
  have h2 := (preLieDualRegularRep P.preLie_leftSymm).1
  have hd : IsPrePoissonRep P (-dualEnd (leftMulLin P.star)) (dualEnd (rightMulLin P.mul))
      (dualEnd (leftMulLin P.bracket)) (-dualEnd (rightMulLin P.preLie)) := by
    change IsPrePoissonRep P (-dualEnd (leftMulLin P.zinbiel.totalMul))
      (dualEnd (rightMulLin P.mul)) (dualEnd (leftMulLin (commBracket P.preLie)))
      (-dualEnd (rightMulLin P.preLie))
    rw [h1, h2]
    exact (prePoissonRegularRep P).dual
  have hp : IsPoissonRep P.star P.bracket (leftMulLin P.mul) (leftMulLin P.preLie) :=
    (prePoissonRegularRep P).poissonLeft
  refine ⟨hd, hp, hp.dual P.zinbiel.totalMul_comm (fun x y ↦ ?_)⟩
  simp only [PrePoissonAlgebra.bracket_apply]
  abel

end PrePoissonRep

end Papers.arxiv_2504_15092
