module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Chtioui, M. Elhamdadi, S. Mabrouk, and
   A. Makhlouf, "Rota-Baxter type operators on trusses and derived structures", arXiv:2504.19293,
   https://arxiv.org/abs/2504.19293. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Truss.Heap
public import PaperLib.Algebra.NonAssociative.Truss.Absorber
public import PaperLib.Algebra.NonAssociative.Truss.Product
public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2504_19293.RotaBaxter
public import Papers.arxiv_2504_19293.NSTruss

import Mathlib.Tactic.Ring

/-!
# Reynolds Operators, Nijenhuis Operators, and Diagram Correspondences (Sections 4.2--4.3)

Formalization of Sections 4.2 and 4.3 of Chtioui, Elhamdadi, Mabrouk, and Makhlouf
(`arXiv:2504.19293`): Reynolds operators on trusses, modified derivations and the inverse
equivalence with Reynolds operators, deformed trusses and split NS-trusses induced by Reynolds
operators, Nijenhuis operators on trusses, their deformed trusses, the Nijenhuis lift of a
weight-$0$ Rota--Baxter operator to $T \ltimes T$, the 4-term NS-truss induced by a Nijenhuis
operator (with a concrete $M_2(\mathbb{Z})$ counterexample for the split NS-truss axioms), and
the commutative diagram of correspondences between rings, trusses, dendriform structures, and
NS-structures.

## Main declarations

- **Reynolds operators & modified derivations**: `IsReynoldsOp`, `isReynoldsOp_def`,
  `isReynoldsOp_iff`, `ReynoldsOp`, `IsModifiedDerivation`, `ModifiedDerivation`,
  `isModifiedDerivation_iff_isReynoldsOp_symm`, `reynoldsDeformedMul`,
  `IsReynoldsOp.deformedTruss`, `IsReynoldsOp.deformedTrussHom`,
  `IsReynoldsOp.toSplitNSTruss`, `IsReynoldsOp.subadjacentTrussHom`.
- **Nijenhuis operators**: `IsNijenhuisOp`, `isNijenhuisOp_def`, `isNijenhuisOp_iff`,
  `NijenhuisOp`, `nijenhuisDeformedMul`, `IsNijenhuisOp.deformedTruss`,
  `IsNijenhuisOp.deformedTrussHom`, `rbSemidirectLift`,
  `IsRotaBaxterOp.isNijenhuisOp_semidirectLift`.
- **Nijenhuis NS-truss & erratum counterexample**: `IsNijenhuisOp.toNSTruss`,
  `matrixIntE11LeftMul`, `isNijenhuisOp_matrixIntE11LeftMul`, `matrixIntE11LeftMul_not_splitNS`.
- **Categorical diagram correspondences**: `section4_categorical_correspondences`.
- **Non-degenerate witnesses**: `exists_nontrivial_modifiedDerivation_and_reynoldsOp`,
  `exists_nontrivial_section4_correspondences`.

## Source correspondence

`main.tex` (Sections 4.2 and 4.3, lines 1052--1240):
- Definition `\label{ReynoldDef}` / `\label{ReynoldCon}` (lines 1055--1061): `IsReynoldsOp`,
  `ReynoldsOp`.
- Example on modified derivations (lines 1063--1070): `IsModifiedDerivation`,
  `ModifiedDerivation`, `isModifiedDerivation_iff_isReynoldsOp_symm`.
- Deformed truss & split NS-truss theorems (lines 1074--1143): `reynoldsDeformedMul`,
  `IsReynoldsOp.deformedTruss`, `IsReynoldsOp.toSplitNSTruss`.
- Nijenhuis operator definition, deformed truss lemma, $T \ltimes T$ lift proposition, and
  NS-truss proposition (lines 1149--1224): `IsNijenhuisOp`, `NijenhuisOp`,
  `IsNijenhuisOp.deformedTruss`, `IsRotaBaxterOp.isNijenhuisOp_semidirectLift`,
  `IsNijenhuisOp.toNSTruss`, `matrixIntE11LeftMul_not_splitNS`.
- Commutative diagram of categories (lines 1225--1240): `section4_categorical_correspondences`.

## Formalization Notes

- **Nijenhuis operators and split vs. 4-term NS-truss axioms (`main.tex` lines 1189--1224)**:
  Proposition 4.12 asserts that for any Nijenhuis operator $N$ on a truss $T$, the operations
  $x \succ y = N(x)y$, $x \ns y = N(xy)$, $x \prec y = x N(y)$ satisfy the split 5-axiom
  NS-truss definition (Definition 4.3, `\label{NS1}`--`\label{NS5}`). While these operations
  always form a general 4-term NS-truss (`IsNijenhuisOp.toNSTruss`, matching Definition 4.1),
  equations `\label{NS4}` (`(x \ns y) \prec z = x \succ (y \ns z)`) and `\label{NS5}` fail on
  non-commutative trusses: on $\mathcal{T}(M_2(\mathbb{Z}))$ with the Nijenhuis operator
  $N(X) = E_{11} X$, evaluating at $(E_{12}, E_{21}, I)$ yields
  $N(E_{12} E_{21}) N(I) = E_{11} \neq 0 = N(E_{12}) N(E_{21} I)$
  (`matrixIntE11LeftMul_not_splitNS`).
-/

@[expose] public section

open PaperLib
open scoped AbelianHeap

namespace Papers.arxiv_2504_19293

section ReynoldsOperators
variable {T : Type*} [instT : Truss T]

/-- A map `P : T → T` on a truss `T` is a **Reynolds operator** (`IsReynoldsOp P`) if it is a
heap homomorphism satisfying `P x * P y = P ⦃P x * y, P x * P y, x * P y⦄` for all `x, y ∈ T`. -/
def IsReynoldsOp (P : T → T) : Prop :=
  IsHeapHom P ∧ ∀ x y : T, P x * P y = P ⦃P x * y, P x * P y, x * P y⦄
/-- Definitional unfolding of `IsReynoldsOp`. -/
theorem isReynoldsOp_def (P : T → T) :
    IsReynoldsOp P =
      (IsHeapHom P ∧ ∀ x y : T, P x * P y = P ⦃P x * y, P x * P y, x * P y⦄) := rfl
@[simp, grind =] theorem isReynoldsOp_iff (P : T → T) :
    IsReynoldsOp P ↔
      IsHeapHom P ∧ ∀ x y : T, P x * P y = P ⦃P x * y, P x * P y, x * P y⦄ := Iff.rfl

namespace IsReynoldsOp
variable {P : T → T}
/-- Every Reynolds operator is a heap homomorphism. -/
theorem isHeapHom (h : IsReynoldsOp P) : IsHeapHom P := h.1
/-- Preservation of the ternary heap bracket. -/
theorem map_bracket (h : IsReynoldsOp P) (a b c : T) :
    P ⦃a, b, c⦄ = ⦃P a, P b, P c⦄ := h.1 a b c
/-- Reynolds identity `P x * P y = P ⦃P x * y, P x * P y, x * P y⦄`. -/
theorem mul_eq (h : IsReynoldsOp P) (x y : T) :
    P x * P y = P ⦃P x * y, P x * P y, x * P y⦄ := h.2 x y
end IsReynoldsOp

end ReynoldsOperators

/-- Bundled **Reynolds operator** on a truss `T`. -/
structure ReynoldsOp (T : Type*) [Truss T] extends HeapHom T T where
  /-- Reynolds identity `P x * P y = P ⦃P x * y, P x * P y, x * P y⦄`. -/
  map_reynolds' : ∀ x y : T, toFun x * toFun y = toFun ⦃toFun x * y, toFun x * toFun y, x * toFun y⦄
/-- Underlying `HeapHom` of a `ReynoldsOp`. -/ add_decl_doc ReynoldsOp.toHeapHom

section ReynoldsOperatorOps
variable {T : Type*} [instT : Truss T]

namespace ReynoldsOp
instance instFunLike : FunLike (ReynoldsOp T) T T where
  coe P := P.toFun
  coe_injective P₁ P₂ h := by cases P₁; cases P₂; congr; exact DFunLike.coe_injective h
@[ext] theorem ext {P₁ P₂ : ReynoldsOp T} (h : ∀ x : T, P₁ x = P₂ x) : P₁ = P₂ :=
  DFunLike.ext P₁ P₂ h
@[simp, grind =] theorem coe_toHeapHom (P : ReynoldsOp T) : ⇑P.toHeapHom = P := rfl
@[simp, grind =] theorem map_bracket (P : ReynoldsOp T) (a b c : T) :
    P ⦃a, b, c⦄ = ⦃P a, P b, P c⦄ := P.map_bracket' a b c
theorem mul_eq (P : ReynoldsOp T) (x y : T) :
    P x * P y = P ⦃P x * y, P x * P y, x * P y⦄ := P.map_reynolds' x y
theorem isReynoldsOp (P : ReynoldsOp T) : IsReynoldsOp P := ⟨P.map_bracket', P.map_reynolds'⟩
end ReynoldsOp

/-- A heap homomorphism `D : T → T` on a truss `T` is a **modified derivation**
(`IsModifiedDerivation D`) if `D (x * y) = ⦃x * D y, x * y, D x * y⦄` for all `x, y ∈ T`. -/
def IsModifiedDerivation (D : T → T) : Prop :=
  IsHeapHom D ∧ ∀ x y : T, D (x * y) = ⦃x * D y, x * y, D x * y⦄
@[simp, grind =] theorem isModifiedDerivation_iff (D : T → T) :
    IsModifiedDerivation D ↔
      IsHeapHom D ∧ ∀ x y : T, D (x * y) = ⦃x * D y, x * y, D x * y⦄ := Iff.rfl

end ReynoldsOperatorOps

/-- Bundled **modified derivation** on a truss `T`. -/
structure ModifiedDerivation (T : Type*) [Truss T] extends HeapHom T T where
  /-- Modified Leibniz rule `D (x * y) = ⦃x * D y, x * y, D x * y⦄`. -/
  map_mul' : ∀ x y : T, toFun (x * y) = ⦃x * toFun y, x * y, toFun x * y⦄

section ReynoldsStructures
variable {T : Type*} [instT : Truss T]

/-- A bijection `f : T ≃ T` on a truss `T` is a modified derivation if and only if its inverse
`f.symm` is a Reynolds operator. -/
theorem isModifiedDerivation_iff_isReynoldsOp_symm (f : T ≃ T) :
    IsModifiedDerivation f ↔ IsReynoldsOp f.symm := by
  constructor
  · rintro ⟨hf, hmul⟩
    refine ⟨fun a b c ↦ f.injective (by simp only [hf _ _ _, f.apply_symm_apply]), fun x y ↦ ?_⟩
    apply f.injective
    rw [hmul, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply, AbelianHeap.bracket_comm]
  · rintro ⟨hfs, hrey⟩
    refine ⟨fun a b c ↦ f.symm.injective (by simp only [hfs _ _ _, f.symm_apply_apply]),
      fun x y ↦ ?_⟩
    apply f.symm.injective
    have h1 := hrey (f x) (f y)
    simp only [f.symm_apply_apply] at h1
    rw [f.symm_apply_apply]
    exact h1

/-- Deformed product `x ∘ y = ⦃P x * y, P x * P y, x * P y⦄` induced by a Reynolds operator `P`. -/
def reynoldsDeformedMul (P : T → T) (x y : T) : T :=
  ⦃P x * y, P x * P y, x * P y⦄
@[simp, grind =] theorem reynoldsDeformedMul_apply (P : T → T) (x y : T) :
    reynoldsDeformedMul P x y = ⦃P x * y, P x * P y, x * P y⦄ := rfl

namespace IsReynoldsOp
variable {P : T → T}

/-- The deformed multiplication `reynoldsDeformedMul P` of a Reynolds operator `P` is a truss
multiplication on `T`. -/
theorem isTrussMul_deformed (h : IsReynoldsOp P) : IsTrussMul (reynoldsDeformedMul P) := by
  refine ⟨fun x y z ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩
  · simp only [reynoldsDeformedMul_apply, ← h.mul_eq, Truss.mul_bracket, Truss.bracket_mul,
      mul_assoc]
    exact (AbelianHeap.bracket_assoc (H := T) _ _ _ _ _).symm
  · simp only [reynoldsDeformedMul_apply, h.map_bracket, Truss.mul_bracket, AbelianHeap.interchange]
  · simp only [reynoldsDeformedMul_apply, h.map_bracket, Truss.bracket_mul, AbelianHeap.interchange]

/-- The deformed truss `(T, ⦃-,-,-⦄, ∘)` induced by a Reynolds operator `P`. -/
@[instance_reducible] def deformedTruss (h : IsReynoldsOp P) : Truss T :=
  Truss.ofMul (reynoldsDeformedMul P) h.isTrussMul_deformed

/-- `P` is a truss homomorphism from `h.deformedTruss` to `T`. -/
def deformedTrussHom (h : IsReynoldsOp P) :
    @TrussHom T T h.deformedTruss instT :=
  @TrussHom.mk T T h.deformedTruss instT P h.map_bracket
    (fun x y ↦ (h.mul_eq x y).symm)

/-- A Reynolds operator `P` induces a `SplitNSTruss T` via `x ≻ y = P x * y`,
`x ⊻ y = P x * P y`, and `x ≺ y = x * P y`. -/
def toSplitNSTruss (h : IsReynoldsOp P) : SplitNSTruss T where
  succ x y := P x * y
  ns x y := P x * P y
  prec x y := x * P y
  bracket_succ _ _ _ _ := by rw [h.map_bracket, Truss.bracket_mul]
  succ_bracket _ _ _ _ := Truss.mul_bracket _ _ _ _
  bracket_ns _ _ _ _ := by rw [h.map_bracket, Truss.bracket_mul]
  ns_bracket _ _ _ _ := by rw [h.map_bracket, Truss.mul_bracket]
  bracket_prec _ _ _ _ := Truss.bracket_mul _ _ _ _
  prec_bracket _ _ _ _ := by rw [h.map_bracket, Truss.mul_bracket]
  prec_prec_total x y z :=
    (mul_assoc x (P y) (P z)).trans (congrArg (x * ·) (h.mul_eq y z))
  prec_succ_eq x y z := mul_assoc (P x) y (P z)
  succ_total_succ x y z := by rw [← h.mul_eq x y, mul_assoc]
  prec_ns_eq x y z := mul_assoc (P x) (P y) (P z)
  ns_total_eq x y z := by rw [← h.mul_eq x y, ← h.mul_eq y z, mul_assoc]

/-- `P` is a truss homomorphism from the subadjacent truss of `h.toSplitNSTruss` to `T`. -/
def subadjacentTrussHom (h : IsReynoldsOp P) :
    @TrussHom T T h.toSplitNSTruss.subadjacentTruss instT :=
  @TrussHom.mk T T h.toSplitNSTruss.subadjacentTruss instT P h.map_bracket
    (fun x y ↦ (h.mul_eq x y).symm)

end IsReynoldsOp
end ReynoldsStructures

section NijenhuisOperators
variable {T : Type*} [instT : Truss T]

/-- A map `N : T → T` on a truss `T` is a **Nijenhuis operator** (`IsNijenhuisOp N`) if it is a
heap homomorphism satisfying `N x * N y = N ⦃N x * y, N (x * y), x * N y⦄` for all `x, y ∈ T`. -/
def IsNijenhuisOp (N : T → T) : Prop :=
  IsHeapHom N ∧ ∀ x y : T, N x * N y = N ⦃N x * y, N (x * y), x * N y⦄
/-- Definitional unfolding of `IsNijenhuisOp`. -/
theorem isNijenhuisOp_def (N : T → T) :
    IsNijenhuisOp N =
      (IsHeapHom N ∧ ∀ x y : T, N x * N y = N ⦃N x * y, N (x * y), x * N y⦄) := rfl
@[simp, grind =] theorem isNijenhuisOp_iff (N : T → T) :
    IsNijenhuisOp N ↔
      IsHeapHom N ∧ ∀ x y : T, N x * N y = N ⦃N x * y, N (x * y), x * N y⦄ := Iff.rfl

namespace IsNijenhuisOp
variable {N : T → T}
/-- Every Nijenhuis operator is a heap homomorphism. -/
theorem isHeapHom (h : IsNijenhuisOp N) : IsHeapHom N := h.1
/-- Preservation of the ternary heap bracket. -/
theorem map_bracket (h : IsNijenhuisOp N) (a b c : T) :
    N ⦃a, b, c⦄ = ⦃N a, N b, N c⦄ := h.1 a b c
/-- Nijenhuis identity `N x * N y = N ⦃N x * y, N (x * y), x * N y⦄`. -/
theorem mul_eq (h : IsNijenhuisOp N) (x y : T) :
    N x * N y = N ⦃N x * y, N (x * y), x * N y⦄ := h.2 x y
end IsNijenhuisOp

end NijenhuisOperators

/-- Bundled **Nijenhuis operator** on a truss `T`. -/
structure NijenhuisOp (T : Type*) [Truss T] extends HeapHom T T where
  /-- Nijenhuis identity `N x * N y = N ⦃N x * y, N (x * y), x * N y⦄`. -/
  map_nijenhuis' : ∀ x y : T, toFun x * toFun y = toFun ⦃toFun x * y, toFun (x * y), x * toFun y⦄
/-- Underlying `HeapHom` of a `NijenhuisOp`. -/ add_decl_doc NijenhuisOp.toHeapHom

section NijenhuisOperatorOps
variable {T : Type*} [instT : Truss T]

namespace NijenhuisOp
instance instFunLike : FunLike (NijenhuisOp T) T T where
  coe N := N.toFun
  coe_injective N₁ N₂ h := by cases N₁; cases N₂; congr; exact DFunLike.coe_injective h
@[ext] theorem ext {N₁ N₂ : NijenhuisOp T} (h : ∀ x : T, N₁ x = N₂ x) : N₁ = N₂ :=
  DFunLike.ext N₁ N₂ h
@[simp, grind =] theorem coe_toHeapHom (N : NijenhuisOp T) : ⇑N.toHeapHom = N := rfl
@[simp, grind =] theorem map_bracket (N : NijenhuisOp T) (a b c : T) :
    N ⦃a, b, c⦄ = ⦃N a, N b, N c⦄ := N.map_bracket' a b c
theorem mul_eq (N : NijenhuisOp T) (x y : T) :
    N x * N y = N ⦃N x * y, N (x * y), x * N y⦄ := N.map_nijenhuis' x y
theorem isNijenhuisOp (N : NijenhuisOp T) : IsNijenhuisOp N := ⟨N.map_bracket', N.map_nijenhuis'⟩
end NijenhuisOp

/-- Deformed product `x ∘ y = ⦃N x * y, N (x * y), x * N y⦄` induced by a Nijenhuis operator `N`. -/
def nijenhuisDeformedMul (N : T → T) (x y : T) : T :=
  ⦃N x * y, N (x * y), x * N y⦄
@[simp, grind =] theorem nijenhuisDeformedMul_apply (N : T → T) (x y : T) :
    nijenhuisDeformedMul N x y = ⦃N x * y, N (x * y), x * N y⦄ := rfl

private theorem heap_nijenhuis_middle {H : Type*} [AbelianHeap H] (A B C D E F : H) :
    ⦃⦃A, B, C⦄, ⦃D, E, C⦄, ⦃F, A, D⦄⦄ = ⦃F, B, E⦄ := by
  calc ⦃⦃A, B, C⦄, ⦃D, E, C⦄, ⦃F, A, D⦄⦄
      = ⦃⦃A, D, F⦄, ⦃B, E, A⦄, ⦃C, C, D⦄⦄ := AbelianHeap.interchange A B C D E C F A D
    _ = ⦃⦃A, D, F⦄, ⦃B, E, A⦄, D⦄ := by rw [AbelianHeap.malcev_left]
    _ = ⦃⦃F, D, A⦄, ⦃B, E, A⦄, D⦄ := by rw [AbelianHeap.bracket_comm A D F]
    _ = ⦃F, D, ⦃A, ⦃B, E, A⦄, D⦄⦄ := AbelianHeap.bracket_assoc F D A ⦃B, E, A⦄ D
    _ = ⦃F, D, ⦃⦃A, B, E⦄, A, D⦄⦄ := by rw [AbelianHeap.bracket_middle A B E A D]
    _ = ⦃F, D, ⦃D, A, ⦃A, B, E⦄⦄⦄ := by rw [AbelianHeap.bracket_comm ⦃A, B, E⦄ A D]
    _ = ⦃F, D, ⦃⦃D, A, A⦄, B, E⦄⦄ := by rw [← AbelianHeap.bracket_assoc D A A B E]
    _ = ⦃F, D, ⦃D, B, E⦄⦄ := by rw [AbelianHeap.malcev_right]
    _ = ⦃⦃F, D, D⦄, B, E⦄ := by rw [← AbelianHeap.bracket_assoc F D D B E]
    _ = ⦃F, B, E⦄ := by rw [AbelianHeap.malcev_right]

namespace IsNijenhuisOp
variable {N : T → T}

/-- A Nijenhuis operator `N` induces a general 4-term `NSTruss T` via `x ≻ y = N x * y`,
`x ⊻ y = N (x * y)`, and `x ≺ y = x * N y`. -/
def toNSTruss (h : IsNijenhuisOp N) : NSTruss T where
  succ x y := N x * y
  ns x y := N (x * y)
  prec x y := x * N y
  bracket_succ _ _ _ _ := by rw [h.map_bracket, Truss.bracket_mul]
  succ_bracket _ _ _ _ := Truss.mul_bracket _ _ _ _
  bracket_ns _ _ _ _ := by rw [Truss.bracket_mul, h.map_bracket]
  ns_bracket _ _ _ _ := by rw [Truss.mul_bracket, h.map_bracket]
  bracket_prec _ _ _ _ := Truss.bracket_mul _ _ _ _
  prec_bracket _ _ _ _ := by rw [h.map_bracket, Truss.mul_bracket]
  prec_prec_total x y z := by rw [mul_assoc, h.mul_eq y z]
  prec_succ_eq x y z := mul_assoc (N x) y (N z)
  succ_total_succ x y z := by rw [← h.mul_eq x y, mul_assoc]
  ns_middle x y z := by
    simp only [h.mul_eq, h.map_bracket, Truss.mul_bracket, Truss.bracket_mul, mul_assoc]
    exact heap_nijenhuis_middle _ _ _ _ _ _

/-- The deformed multiplication `nijenhuisDeformedMul N` of a Nijenhuis operator `N` is a truss
multiplication on `T`. -/
theorem isTrussMul_deformed (h : IsNijenhuisOp N) : IsTrussMul (nijenhuisDeformedMul N) :=
  h.toNSTruss.isTrussMul_subadjacent

/-- The deformed truss `(T, ⦃-,-,-⦄, ∘)` induced by a Nijenhuis operator `N`. -/
@[instance_reducible] def deformedTruss (h : IsNijenhuisOp N) : Truss T :=
  Truss.ofMul (nijenhuisDeformedMul N) h.isTrussMul_deformed

/-- `N` is a truss homomorphism from `h.deformedTruss` to `T`. -/
def deformedTrussHom (h : IsNijenhuisOp N) :
    @TrussHom T T h.deformedTruss instT :=
  @TrussHom.mk T T h.deformedTruss instT N h.map_bracket
    (fun x y ↦ (h.mul_eq x y).symm)

end IsNijenhuisOp

/-- Lift of an operator `R : T → T` to `Truss.Semidirect T e he` defined by `N(x, y) = (R y, e)`. -/
def rbSemidirectLift {e : T} {he : Truss.IsAbsorber e} (R : T → T)
    (p : Truss.Semidirect T e he) : Truss.Semidirect T e he :=
  Truss.Semidirect.of (R p.toProd.2, e)
@[simp, grind =] theorem rbSemidirectLift_toProd {e : T} {he : Truss.IsAbsorber e} (R : T → T)
    (p : Truss.Semidirect T e he) :
    (rbSemidirectLift R p).toProd = (R p.toProd.2, e) := rfl

/-- If `R : T → T` is a Rota--Baxter operator of weight `e`, then `N(x, y) = (R y, e)` is a
Nijenhuis operator on `Truss.Semidirect T e he`. -/
theorem IsRotaBaxterOp.isNijenhuisOp_semidirectLift {e : T} {he : Truss.IsAbsorber e} {R : T → T}
    (hR : IsRotaBaxterOp e he R) :
    @IsNijenhuisOp (Truss.Semidirect T e he) inferInstance (rbSemidirectLift R) := by
  refine ⟨fun a b c ↦ Truss.Semidirect.ext (Prod.ext ?_ ?_), fun p q ↦ ?_⟩
  · simp [hR.map_bracket]
  · simp
  · apply Truss.Semidirect.ext; apply Prod.ext
    · simp only [rbSemidirectLift_toProd, Truss.Semidirect.toProd_mul,
        Truss.Semidirect.toProd_bracket, Truss.semidirectMul_snd, Prod.snd_bracket,
        he.1, he.2, AbelianHeap.malcev_right, AbelianHeap.malcev_left]
      exact hR.mul_eq p.toProd.2 q.toProd.2
    · simp [he.1, he.2]

end NijenhuisOperatorOps

section NijenhuisErratumAndDiagram

/-- Left multiplication by `E₁₁` on `RingTruss (Matrix (Fin 2) (Fin 2) ℤ)`. -/
def matrixIntE11LeftMul (X : RingTruss (Matrix (Fin 2) (Fin 2) ℤ)) :
    RingTruss (Matrix (Fin 2) (Fin 2) ℤ) :=
  RingTruss.ofRing (Matrix.single 0 0 (1 : ℤ) * X.val)
@[simp, grind =] theorem matrixIntE11LeftMul_val (X : RingTruss (Matrix (Fin 2) (Fin 2) ℤ)) :
    (matrixIntE11LeftMul X).val = Matrix.single 0 0 (1 : ℤ) * X.val := rfl

/-- `matrixIntE11LeftMul` is a Nijenhuis operator on `RingTruss (Matrix (Fin 2) (Fin 2) ℤ)`. -/
theorem isNijenhuisOp_matrixIntE11LeftMul : IsNijenhuisOp matrixIntE11LeftMul := by
  have hidem : (Matrix.single 0 0 (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
    rw [Matrix.single_mul_single_same, one_mul]
  refine ⟨fun A B C ↦ RingTruss.ext ?_, fun X Y ↦ RingTruss.ext ?_⟩
  · simp only [matrixIntE11LeftMul_val, RingTruss.val_bracket, mul_add, mul_sub]
  · simp only [matrixIntE11LeftMul_val, RingTruss.val_mul, RingTruss.val_bracket]
    set E := (Matrix.single 0 0 (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
    calc (E * X.val) * (E * Y.val)
        = (E * X.val) * E * Y.val := (mul_assoc (E * X.val) E Y.val).symm
      _ = (E * (E * X.val) * Y.val - E * (E * (X.val * Y.val))) +
            (E * X.val) * E * Y.val := by
          rw [← mul_assoc E E X.val, hidem, ← mul_assoc E E (X.val * Y.val), hidem,
            ← mul_assoc E X.val Y.val, sub_self, zero_add]
      _ = E * ((E * X.val) * Y.val - E * (X.val * Y.val) + X.val * (E * Y.val)) := by
          rw [mul_add, mul_sub, ← mul_assoc E X.val (E * Y.val), ← mul_assoc (E * X.val) E Y.val,
            mul_assoc E (E * X.val) Y.val]

/-- Erratum counterexample for Proposition 4.12 (`main.tex` lines 1189--1224): on
`RingTruss (Matrix (Fin 2) (Fin 2) ℤ)`, the Nijenhuis operator `matrixIntE11LeftMul` fails both
split NS-truss axioms `\label{NS4}` (`(x ⊻ y) ≺ z = x ≻ (y ⊻ z)`) and `\label{NS5}` at
`(E₁₂, E₂₁, 1)`. -/
theorem matrixIntE11LeftMul_not_splitNS :
    let e12 : RingTruss (Matrix (Fin 2) (Fin 2) ℤ) := RingTruss.ofRing (Matrix.single 0 1 1)
    let e21 : RingTruss (Matrix (Fin 2) (Fin 2) ℤ) := RingTruss.ofRing (Matrix.single 1 0 1)
    let one : RingTruss (Matrix (Fin 2) (Fin 2) ℤ) := RingTruss.ofRing 1
    let N := matrixIntE11LeftMul
    N (e12 * e21) * N one ≠ N e12 * N (e21 * one) ∧
    N (⦃N e12 * e21, N (e12 * e21), e12 * N e21⦄ * one) ≠
      N (e12 * ⦃N e21 * one, N (e21 * one), e21 * N one⦄) := by
  intro e12 e21 one N
  have h12_21 : (Matrix.single 0 1 (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.single 1 0 1 = Matrix.single 0 0 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have h00_00 : (Matrix.single 0 0 (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have h00_01 : (Matrix.single 0 0 (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.single 0 1 1 = Matrix.single 0 1 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have h00_10 : (Matrix.single 0 0 (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.single 1 0 1 = 0 :=
    Matrix.single_mul_single_of_ne (1 : ℤ) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (by decide) (1 : ℤ)
  have h10_00 : (Matrix.single 1 0 (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.single 0 0 1 = Matrix.single 1 0 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have h00_ne : (Matrix.single 0 0 (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ≠ 0 := by
    simp [Matrix.single]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg (fun M : RingTruss (Matrix (Fin 2) (Fin 2) ℤ) ↦ M.val 0 0) h
    simp only [N, e12, e21, one, matrixIntE11LeftMul_val, RingTruss.ofRing_mul, RingTruss.val_mul,
      mul_one, h12_21, h00_00, h00_01, h00_10, mul_zero] at hv
    exact h00_ne hv
  · have hv := congrArg (fun M : RingTruss (Matrix (Fin 2) (Fin 2) ℤ) ↦ M.val 0 0) h
    simp only [N, e12, e21, one, matrixIntE11LeftMul_val, RingTruss.ofRing_mul,
      RingTruss.val_bracket, RingTruss.val_mul, mul_one, h12_21, h00_00, h00_01, h00_10,
      h10_00, sub_self, zero_add, mul_zero, Matrix.zero_apply] at hv
    simp [Matrix.single] at hv

/-- Summary of the Section 4.3 commutative diagram of correspondences connecting rings, trusses,
dendriform rings/trusses, and NS-rings/trusses via Rota--Baxter, Reynolds, and Nijenhuis
operators. -/
theorem section4_categorical_correspondences
    (A : Type*) [NonUnitalRing A] (R : A → A) (hR : IsRingRotaBaxterOp R)
    (T : Type*) [Truss T] (P : T → T) (hP : IsReynoldsOp P)
    (N : T → T) (hN : IsNijenhuisOp N) :
    Nonempty (_root_.DendriformRing A) ∧
    Nonempty (DendriformTruss (AdditiveHeap A)) ∧
    Nonempty (SplitNSTruss T) ∧
    Nonempty (NSTruss T) ∧
    Nonempty (@TrussHom T T hP.toSplitNSTruss.subadjacentTruss ‹Truss T›) ∧
    Nonempty (@TrussHom T T hN.toNSTruss.subadjacentTruss ‹Truss T›) :=
  ⟨⟨hR.toDendriformRing⟩, ⟨@DendriformRing.toDendriformTruss A hR.toDendriformRing⟩,
    ⟨hP.toSplitNSTruss⟩, ⟨hN.toNSTruss⟩,
    ⟨hP.subadjacentTrussHom⟩, ⟨hN.deformedTrussHom⟩⟩

end NijenhuisErratumAndDiagram

section NonDegenerateWitnesses

/-- Internal 2-dimensional non-unital ring on `ℚ × ℚ` with multiplication
`(a, b) * (c, d) = (0, a * c)` used to witness non-degenerate modified derivations, Reynolds
operators, Nijenhuis operators, and Section 4 categorical correspondences. -/
private structure RatSqZeroRN where
  val : ℚ × ℚ

private instance instAddCommGroupRatSqZeroRN : AddCommGroup RatSqZeroRN :=
  (⟨RatSqZeroRN.val, RatSqZeroRN.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ : RatSqZeroRN ≃ ℚ × ℚ).addCommGroup

private instance instNonUnitalRingRatSqZeroRN : NonUnitalRing RatSqZeroRN where
  mul x y := ⟨(0, x.val.1 * y.val.1)⟩
  mul_assoc a b c := by
    change RatSqZeroRN.mk (0, 0 * c.val.1) = RatSqZeroRN.mk (0, a.val.1 * 0)
    simp
  left_distrib a b c := by
    change RatSqZeroRN.mk (0, a.val.1 * (b.val.1 + c.val.1)) =
      RatSqZeroRN.mk (0 + 0, a.val.1 * b.val.1 + a.val.1 * c.val.1)
    simp [mul_add]
  right_distrib a b c := by
    change RatSqZeroRN.mk (0, (a.val.1 + b.val.1) * c.val.1) =
      RatSqZeroRN.mk (0 + 0, a.val.1 * c.val.1 + b.val.1 * c.val.1)
    simp [add_mul]
  zero_mul a := by
    change RatSqZeroRN.mk (0, 0 * a.val.1) = RatSqZeroRN.mk (0, 0)
    simp
  mul_zero a := by
    change RatSqZeroRN.mk (0, a.val.1 * 0) = RatSqZeroRN.mk (0, 0)
    simp

private def ratSqZeroModDerivEquiv : RingTruss RatSqZeroRN ≃ RingTruss RatSqZeroRN where
  toFun x := RingTruss.ofRing ⟨(2 * x.val.val.1, 3 * x.val.val.2)⟩
  invFun x := RingTruss.ofRing ⟨(x.val.val.1 / 2, x.val.val.2 / 3)⟩
  left_inv x := RingTruss.ext (congrArg RatSqZeroRN.mk (Prod.ext (by ring) (by ring)))
  right_inv x := RingTruss.ext (congrArg RatSqZeroRN.mk (Prod.ext (by ring) (by ring)))

private theorem isModifiedDerivation_ratSqZeroModDeriv :
    IsModifiedDerivation ratSqZeroModDerivEquiv := by
  refine ⟨fun a b c ↦ RingTruss.ext (congrArg RatSqZeroRN.mk (Prod.ext ?_ ?_)),
    fun x y ↦ RingTruss.ext (congrArg RatSqZeroRN.mk (Prod.ext ?_ ?_))⟩
  · change 2 * (a.val.val.1 - b.val.val.1 + c.val.val.1) =
      2 * a.val.val.1 - 2 * b.val.val.1 + 2 * c.val.val.1
    ring
  · change 3 * (a.val.val.2 - b.val.val.2 + c.val.val.2) =
      3 * a.val.val.2 - 3 * b.val.val.2 + 3 * c.val.val.2
    ring
  · change (2 : ℚ) * 0 = 0 - 0 + 0
    ring
  · change 3 * (x.val.val.1 * y.val.val.1) =
      x.val.val.1 * (2 * y.val.val.1) - x.val.val.1 * y.val.val.1 +
        2 * x.val.val.1 * y.val.val.1
    ring

private theorem isReynoldsOp_ratSqZeroReynolds :
    IsReynoldsOp ratSqZeroModDerivEquiv.symm :=
  (isModifiedDerivation_iff_isReynoldsOp_symm ratSqZeroModDerivEquiv).1
    isModifiedDerivation_ratSqZeroModDeriv

private def ratSqZeroRBRN (x : RatSqZeroRN) : RatSqZeroRN :=
  ⟨(x.val.1, x.val.2 / 2)⟩

private theorem isRingRotaBaxterOp_ratSqZeroRBRN : IsRingRotaBaxterOp ratSqZeroRBRN := by
  refine ⟨fun x y ↦ congrArg RatSqZeroRN.mk (Prod.ext rfl ?_),
    fun x y ↦ congrArg RatSqZeroRN.mk (Prod.ext (by change (0 : ℚ) = 0 + 0; ring) ?_)⟩
  · change (x.val.2 + y.val.2) / 2 = x.val.2 / 2 + y.val.2 / 2; ring
  · change x.val.1 * y.val.1 = (x.val.1 * y.val.1 + x.val.1 * y.val.1) / 2; ring

private def ratSqZeroNij (x : RingTruss RatSqZeroRN) : RingTruss RatSqZeroRN :=
  RingTruss.ofRing ⟨(2 * x.val.val.1, 2 * x.val.val.2)⟩

private theorem isNijenhuisOp_ratSqZeroNij : IsNijenhuisOp ratSqZeroNij := by
  refine ⟨fun a b c ↦ RingTruss.ext (congrArg RatSqZeroRN.mk (Prod.ext ?_ ?_)),
    fun x y ↦ RingTruss.ext (congrArg RatSqZeroRN.mk (Prod.ext ?_ ?_))⟩
  · change 2 * (a.val.val.1 - b.val.val.1 + c.val.val.1) =
      2 * a.val.val.1 - 2 * b.val.val.1 + 2 * c.val.val.1
    ring
  · change 2 * (a.val.val.2 - b.val.val.2 + c.val.val.2) =
      2 * a.val.val.2 - 2 * b.val.val.2 + 2 * c.val.val.2
    ring
  · change (0 : ℚ) = 2 * (0 - 2 * 0 + 0)
    ring
  · change (2 * x.val.val.1) * (2 * y.val.val.1) =
      2 * ((2 * x.val.val.1) * y.val.val.1 - 2 * (x.val.val.1 * y.val.val.1) +
        x.val.val.1 * (2 * y.val.val.1))
    ring

/-- Concrete non-degenerate joint-hypothesis witness for `IsModifiedDerivation`, `IsReynoldsOp`,
`ModifiedDerivation`, `ReynoldsOp`, `isModifiedDerivation_iff_isReynoldsOp_symm`,
`IsReynoldsOp.deformedTruss`, and `IsReynoldsOp.toSplitNSTruss`: on `RingTruss RatSqZeroRN`,
`D(a, b) = (2a, 3b)` is a non-identity bijective modified derivation whose inverse
`P(a, b) = (a/2, b/3)` is a non-zero, non-identity Reynolds operator inducing a non-degenerate
deformed truss and split NS-truss. -/
theorem exists_nontrivial_modifiedDerivation_and_reynoldsOp :
    ∃ (T : Type) (_ : Truss T) (e : T) (_ : Truss.IsAbsorber e) (f : T ≃ T)
      (_ : IsModifiedDerivation f) (hP : IsReynoldsOp f.symm),
      (∃ x y : T, x * y ≠ e) ∧
      (∃ x : T, f x ≠ x) ∧
      (∃ x : T, f.symm x ≠ e) ∧
      (∃ x : T, f.symm x ≠ x) ∧
      Nonempty (ModifiedDerivation T) ∧
      Nonempty (ReynoldsOp T) ∧
      (∃ x y : T, reynoldsDeformedMul f.symm x y ≠ e) ∧
      IsSplitNSTrussOps hP.toSplitNSTruss.succ hP.toSplitNSTruss.ns hP.toSplitNSTruss.prec ∧
      (∃ x y : T, hP.toSplitNSTruss.succ x y ≠ e ∧ hP.toSplitNSTruss.ns x y ≠ e ∧
        hP.toSplitNSTruss.prec x y ≠ e ∧
        hP.toSplitNSTruss.succ x y ≠ hP.toSplitNSTruss.ns x y) := by
  refine ⟨RingTruss RatSqZeroRN, inferInstance, RingTruss.ofRing 0,
    RingTruss.isAbsorber_zero RatSqZeroRN, ratSqZeroModDerivEquiv,
    isModifiedDerivation_ratSqZeroModDeriv, isReynoldsOp_ratSqZeroReynolds,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, isReynoldsOp_ratSqZeroReynolds.toSplitNSTruss.isSplitNSTrussOps,
    ?_⟩
  · refine ⟨RingTruss.ofRing ⟨(1, 0)⟩, RingTruss.ofRing ⟨(1, 0)⟩, fun h ↦ ?_⟩
    have h2 : (1 : ℚ) * 1 = 0 := congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.2) h
    norm_num at h2
  · refine ⟨RingTruss.ofRing ⟨(1, 0)⟩, fun h ↦ ?_⟩
    have h1 : (2 : ℚ) * 1 = 1 := congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.1) h
    norm_num at h1
  · refine ⟨RingTruss.ofRing ⟨(2, 0)⟩, fun h ↦ ?_⟩
    have h1 : (2 : ℚ) / 2 = 0 := congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.1) h
    norm_num at h1
  · refine ⟨RingTruss.ofRing ⟨(2, 0)⟩, fun h ↦ ?_⟩
    have h1 : (2 : ℚ) / 2 = 2 := congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.1) h
    norm_num at h1
  · exact ⟨⟨isModifiedDerivation_ratSqZeroModDeriv.1.toHeapHom,
      isModifiedDerivation_ratSqZeroModDeriv.2⟩⟩
  · exact ⟨⟨isReynoldsOp_ratSqZeroReynolds.1.toHeapHom, isReynoldsOp_ratSqZeroReynolds.2⟩⟩
  · refine ⟨RingTruss.ofRing ⟨(1, 0)⟩, RingTruss.ofRing ⟨(1, 0)⟩, fun h ↦ ?_⟩
    have h2 : ((1 : ℚ) / 2) * 1 - ((1 : ℚ) / 2) * ((1 : ℚ) / 2) + 1 * ((1 : ℚ) / 2) = 0 :=
      congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.2) h
    norm_num at h2
  · refine ⟨RingTruss.ofRing ⟨(1, 0)⟩, RingTruss.ofRing ⟨(1, 0)⟩,
      fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have h2 : ((1 : ℚ) / 2) * 1 = 0 :=
        congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.2) h
      norm_num at h2
    · have h2 : ((1 : ℚ) / 2) * ((1 : ℚ) / 2) = 0 :=
        congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.2) h
      norm_num at h2
    · have h2 : (1 : ℚ) * ((1 : ℚ) / 2) = 0 :=
        congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.2) h
      norm_num at h2
    · have h2 : ((1 : ℚ) / 2) * 1 = ((1 : ℚ) / 2) * ((1 : ℚ) / 2) :=
        congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.2) h
      have h4 : (2 : ℚ) = 1 := by
        calc (2 : ℚ) = 4 * (((1 : ℚ) / 2) * 1) := by ring
          _ = 4 * (((1 : ℚ) / 2) * ((1 : ℚ) / 2)) := by rw [h2]
          _ = 1 := by ring
      norm_num at h4

/-- Concrete non-degenerate joint-hypothesis witness instantiating
`section4_categorical_correspondences` with a nontrivial ring Rota--Baxter operator `R`, a
nontrivial Reynolds operator `P`, and a nontrivial Nijenhuis operator `N` (all non-constant and
non-identity on a non-zero-product carrier). -/
theorem exists_nontrivial_section4_correspondences :
    ∃ (A : Type) (_ : NonUnitalRing A) (R : A → A) (_ : IsRingRotaBaxterOp R)
      (T : Type) (_ : Truss T) (P : T → T) (hP : IsReynoldsOp P)
      (N : T → T) (hN : IsNijenhuisOp N),
      (∃ x y : A, x * y ≠ 0) ∧
      (∃ x : A, R x ≠ 0) ∧
      (∃ x : A, R x ≠ x) ∧
      (∃ x : T, P x ≠ x) ∧
      (∃ x y : T, P x ≠ P y) ∧
      (∃ x : T, N x ≠ x) ∧
      (∃ x y : T, N x ≠ N y) ∧
      Nonempty (_root_.DendriformRing A) ∧
      Nonempty (DendriformTruss (AdditiveHeap A)) ∧
      Nonempty (SplitNSTruss T) ∧
      Nonempty (NSTruss T) ∧
      Nonempty (@TrussHom T T hP.toSplitNSTruss.subadjacentTruss ‹Truss T›) ∧
      Nonempty (@TrussHom T T hN.toNSTruss.subadjacentTruss ‹Truss T›) := by
  refine ⟨RatSqZeroRN, inferInstance, ratSqZeroRBRN, isRingRotaBaxterOp_ratSqZeroRBRN,
    RingTruss RatSqZeroRN, inferInstance, ratSqZeroModDerivEquiv.symm,
    isReynoldsOp_ratSqZeroReynolds, ratSqZeroNij, isNijenhuisOp_ratSqZeroNij,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    section4_categorical_correspondences RatSqZeroRN ratSqZeroRBRN isRingRotaBaxterOp_ratSqZeroRBRN
      (RingTruss RatSqZeroRN) ratSqZeroModDerivEquiv.symm isReynoldsOp_ratSqZeroReynolds
      ratSqZeroNij isNijenhuisOp_ratSqZeroNij⟩
  · refine ⟨⟨(1, 0)⟩, ⟨(1, 0)⟩, fun h ↦ ?_⟩
    have h2 : (1 : ℚ) * 1 = 0 := congrArg (fun u : RatSqZeroRN ↦ u.val.2) h
    norm_num at h2
  · refine ⟨⟨(0, 2)⟩, fun h ↦ ?_⟩
    have h2 : (2 : ℚ) / 2 = 0 := congrArg (fun u : RatSqZeroRN ↦ u.val.2) h
    norm_num at h2
  · refine ⟨⟨(0, 2)⟩, fun h ↦ ?_⟩
    have h2 : (2 : ℚ) / 2 = 2 := congrArg (fun u : RatSqZeroRN ↦ u.val.2) h
    norm_num at h2
  · refine ⟨RingTruss.ofRing ⟨(2, 0)⟩, fun h ↦ ?_⟩
    have h1 : (2 : ℚ) / 2 = 2 := congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.1) h
    norm_num at h1
  · refine ⟨RingTruss.ofRing ⟨(2, 0)⟩, RingTruss.ofRing ⟨(0, 0)⟩, fun h ↦ ?_⟩
    have h1 : (2 : ℚ) / 2 = (0 : ℚ) / 2 :=
      congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.1) h
    norm_num at h1
  · refine ⟨RingTruss.ofRing ⟨(1, 0)⟩, fun h ↦ ?_⟩
    have h1 : (2 : ℚ) * 1 = 1 := congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.1) h
    norm_num at h1
  · refine ⟨RingTruss.ofRing ⟨(1, 0)⟩, RingTruss.ofRing ⟨(0, 0)⟩, fun h ↦ ?_⟩
    have h1 : (2 : ℚ) * 1 = (2 : ℚ) * 0 :=
      congrArg (fun u : RingTruss RatSqZeroRN ↦ u.val.val.1) h
    norm_num at h1

end NonDegenerateWitnesses

end Papers.arxiv_2504_19293
