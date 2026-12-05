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

public import PaperLib.RingTheory.RotaBaxter.Dendriform
public import PaperLib.Algebra.NonAssociative.Truss.Heap
public import PaperLib.Algebra.NonAssociative.Truss.Absorber
public import PaperLib.Algebra.NonAssociative.Truss.Product
public import Papers.arxiv_2504_19293.Examples

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Weight-0 Rota--Baxter Operators, Derivations, and Dendriform Trusses (Section 3.1)

Formalization of Section 3.1 of Chtioui, Elhamdadi, Mabrouk, and Makhlouf (`arXiv:2504.19293`):
Rota--Baxter operators of weight $0$ on trusses with an absorber, concrete examples on
$(\mathbb{Z}, \cdot_a)$ and $\mathbb{Z}_2$, truss derivations and the inverse equivalence with
Rota--Baxter operators, graph characterization in $T \ltimes T$ (including the source erratum on
$R(0) = 0$), deformed truss multiplications, dendriform trusses and dendriform rings (including
the source erratum on two-sided heap distributivity), and Rota--Baxter operators on non-unital
rings.

## Main declarations

- **Rota--Baxter operators of weight $0$**: `IsRotaBaxterOp`, `isRotaBaxterOp_def`,
  `isRotaBaxterOp_iff`, `RotaBaxterOp`, `isRotaBaxterOp_const`.
- **Examples**: `IntConstTruss`, `isAbsorber_intConstTruss`, `intConstRBMap`,
  `isRotaBaxterOp_intConstRBMap`, `zmod2_absorber_classification`, `zmod2Truss3_rb_unique_zero`.
- **Derivations**: `IsTrussDerivation`, `isTrussDerivation_def`, `isTrussDerivation_iff`,
  `TrussDerivation`, `isTrussDerivation_iff_isRotaBaxterOp_symm`,
  `exists_nontrivial_derivation_and_rbOp`.
- **Graph characterization & erratum**: `graph_subtruss_semidirect_iff`,
  `isRotaBaxterOp_iff_graph_subtruss_of_map_absorber`, `constOneInt_graph_subtruss_not_rb`.
- **Deformed truss**: `rbDeformedMul`, `IsRotaBaxterOp.isTrussMul_deformed`,
  `IsRotaBaxterOp.deformedTruss`, `IsRotaBaxterOp.isAbsorber_deformed`,
  `IsRotaBaxterOp.deformedTrussHom`.
- **Dendriform trusses & erratum**: `IsDendriformTrussOps`, `DendriformTruss`,
  `DendriformTruss.isDendriformTrussOps`, `DendriformTruss.subadjacentTruss`,
  `IsRotaBaxterOp.toDendriformTruss`, `unidirectionalDendriform_not_truss`.
- **Dendriform rings & ring Rota--Baxter operators**: `dendriformSubadjacentNonUnitalRing`,
  `dendriformSubadjacent_mul`, `DendriformRing.toDendriformTruss`,
  `DendriformTruss.toDendriformRing`, `dendriformRingTrussEquiv`, `IsRingRotaBaxterOp`,
  `RingRotaBaxterOp`, `IsRingRotaBaxterOp.toDendriformRing`, `isRingRotaBaxterOp_iff_ringTruss`,
  `isRotaBaxterOp_iff_absorberRing`, `exists_nontrivial_ringRotaBaxterOp_and_dendriform`.

## Source correspondence

`main.tex` (Section 3.1, lines 583--820):
- Definition `\label{RBDef}` / `\label{RBCon}` (lines 584--590): `IsRotaBaxterOp`, `RotaBaxterOp`.
- Examples (lines 591--601): `IntConstTruss`, `isAbsorber_intConstTruss`, `intConstRBMap`,
  `isRotaBaxterOp_intConstRBMap`, `zmod2_absorber_classification`, `zmod2Truss3_rb_unique_zero`.
- Remark `\label{derivation}` (lines 605--614): `IsTrussDerivation`, `TrussDerivation`,
  `isTrussDerivation_iff_isRotaBaxterOp_symm`.
- Graph proposition (lines 617--628): `graph_subtruss_semidirect_iff`,
  `constOneInt_graph_subtruss_not_rb`.
- Deformed truss theorem (lines 632--659): `rbDeformedMul`, `IsRotaBaxterOp.deformedTruss`.
- Dendriform truss definition & theorems `\label{DendTrusToTrus}`, `\label{TrusToDendTrus}`
  (lines 663--739): `IsDendriformTrussOps`, `DendriformTruss`, `DendriformTruss.subadjacentTruss`,
  `IsRotaBaxterOp.toDendriformTruss`, `unidirectionalDendriform_not_truss`.
- Dendriform rings, ring Rota--Baxter operators, and correspondences (lines 743--818):
  `_root_.DendriformRing`, `dendriformSubadjacentNonUnitalRing`, `DendriformRing.toDendriformTruss`,
  `DendriformTruss.toDendriformRing`, `dendriformRingTrussEquiv`, `IsRingRotaBaxterOp`,
  `isRingRotaBaxterOp_iff_ringTruss`, `isRotaBaxterOp_iff_absorberRing`.

## Formalization Notes

- **Graph characterization of weight-$0$ Rota--Baxter operators** (`main.tex` lines 617--628):
  ${\sf Gr}(R)$ being a subtruss of $T \ltimes T$ characterizes heap homomorphisms satisfying
  $R(x) R(y) = R[R(x) y, {\bf 0}, x R(y)]$, without implying $R({\bf 0}) = {\bf 0}$ from
  Definition `\label{RBDef}`. On $\mathcal{T}(\mathbb{Z})$ with ${\bf 0} = 0$, the constant map
  $R(x) = 1$ has a subtruss graph in $\mathcal{T}(\mathbb{Z}) \ltimes \mathcal{T}(\mathbb{Z})$
  while $R(0) = 1 \neq 0$ (`constOneInt_graph_subtruss_not_rb`).
- **Two-sided heap distributivity in dendriform trusses** (`main.tex` lines 663--675):
  Definition 3.7 writes only left distributivity in the first argument of $\succ$ and right
  distributivity in the second argument of $\prec$, omitting right distributivity of $\succ$ and
  left distributivity of $\prec$ needed for Theorem `\label{DendTrusToTrus}` (line 698). On
  $(\mathbb{Z}, [\cdot,\cdot,\cdot]_+)$ with $x \prec y = 0$ and
  $x \succ y = x \cdot \mathbf{1}_{y \neq 0}$, all five listed identities hold yet the subadjacent
  operation fails left heap distributivity (`unidirectionalDendriform_not_truss`).
-/

@[expose] public section

open PaperLib
open scoped AbelianHeap

namespace Papers.arxiv_2504_19293

section WeightZeroRotaBaxter
variable {T : Type*} [Truss T]

/-- A map `R : T → T` on a truss `T` with absorber `e` is a **Rota--Baxter operator of weight `e`**
(`IsRotaBaxterOp e he R`) if `R` is a heap homomorphism with `R e = e` satisfying
`R x * R y = R ⦃R x * y, e, x * R y⦄` for all `x, y ∈ T`. -/
def IsRotaBaxterOp (e : T) (_ : Truss.IsAbsorber e) (R : T → T) : Prop :=
  IsHeapHom R ∧ R e = e ∧ ∀ x y : T, R x * R y = R ⦃R x * y, e, x * R y⦄
/-- Definitional unfolding of `IsRotaBaxterOp`. -/
theorem isRotaBaxterOp_def (e : T) (he : Truss.IsAbsorber e) (R : T → T) :
    IsRotaBaxterOp e he R =
      (IsHeapHom R ∧ R e = e ∧ ∀ x y : T, R x * R y = R ⦃R x * y, e, x * R y⦄) := rfl
@[simp, grind =] theorem isRotaBaxterOp_iff (e : T) (he : Truss.IsAbsorber e) (R : T → T) :
    IsRotaBaxterOp e he R ↔
      IsHeapHom R ∧ R e = e ∧ ∀ x y : T, R x * R y = R ⦃R x * y, e, x * R y⦄ := Iff.rfl

namespace IsRotaBaxterOp
variable {e : T} {he : Truss.IsAbsorber e} {R : T → T}
/-- Every weight-`e` Rota--Baxter operator is a heap homomorphism. -/
theorem isHeapHom (h : IsRotaBaxterOp e he R) : IsHeapHom R := h.1
/-- Preservation of the ternary heap bracket. -/
theorem map_bracket (h : IsRotaBaxterOp e he R) (a b c : T) :
    R ⦃a, b, c⦄ = ⦃R a, R b, R c⦄ := h.1 a b c
/-- Preservation of the absorber element `e`. -/
theorem map_absorber (h : IsRotaBaxterOp e he R) : R e = e := h.2.1
/-- Weight-`e` Rota--Baxter identity `R x * R y = R ⦃R x * y, e, x * R y⦄`. -/
theorem mul_eq (h : IsRotaBaxterOp e he R) (x y : T) :
    R x * R y = R ⦃R x * y, e, x * R y⦄ := h.2.2 x y
end IsRotaBaxterOp

/-- The constant map `x ↦ e` is a Rota--Baxter operator of weight `e`. -/
theorem isRotaBaxterOp_const (e : T) (he : Truss.IsAbsorber e) :
    IsRotaBaxterOp e he (fun _ : T ↦ e) :=
  ⟨fun _ _ _ ↦ (AbelianHeap.bracket_self e).symm, rfl, fun _ _ ↦ he.1 e⟩

end WeightZeroRotaBaxter

/-- Bundled **Rota--Baxter operator of weight `e`** on a truss `T` with absorber `e`. -/
structure RotaBaxterOp (T : Type*) [Truss T] (e : T) (he : Truss.IsAbsorber e)
    extends HeapHom T T where
  /-- Preservation of the absorber `e`. -/
  map_absorber' : toFun e = e
  /-- Rota--Baxter identity `R x * R y = R ⦃R x * y, e, x * R y⦄`. -/
  map_rb' : ∀ x y : T, toFun x * toFun y = toFun ⦃toFun x * y, e, x * toFun y⦄
/-- Underlying `HeapHom` of a `RotaBaxterOp`. -/ add_decl_doc RotaBaxterOp.toHeapHom

section WeightZeroRotaBaxterOps
variable {T : Type*} [Truss T]

namespace RotaBaxterOp
variable {e : T} {he : Truss.IsAbsorber e}
/-- `FunLike` coercion for `RotaBaxterOp T e he`. -/
instance instFunLike : FunLike (RotaBaxterOp T e he) T T where
  coe R := R.toFun
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr; exact DFunLike.coe_injective h
/-- Extensionality for `RotaBaxterOp T e he`. -/
@[ext] theorem ext {R₁ R₂ : RotaBaxterOp T e he} (h : ∀ x : T, R₁ x = R₂ x) : R₁ = R₂ :=
  DFunLike.ext R₁ R₂ h
@[simp, grind =] theorem coe_toHeapHom (R : RotaBaxterOp T e he) : ⇑R.toHeapHom = R := rfl
@[simp, grind =] theorem coe_mk (f : HeapHom T T) (h0 : f e = e) (hrb) :
    ⇑(RotaBaxterOp.mk (e := e) (he := he) f h0 hrb) = f := rfl
@[simp, grind =] theorem map_bracket (R : RotaBaxterOp T e he) (a b c : T) :
    R ⦃a, b, c⦄ = ⦃R a, R b, R c⦄ := R.map_bracket' a b c
@[simp, grind =] theorem map_absorber (R : RotaBaxterOp T e he) : R e = e := R.map_absorber'
/-- Rota--Baxter identity for `RotaBaxterOp`. -/
theorem mul_eq (R : RotaBaxterOp T e he) (x y : T) :
    R x * R y = R ⦃R x * y, e, x * R y⦄ := R.map_rb' x y
/-- Every `RotaBaxterOp` satisfies `IsRotaBaxterOp`. -/
theorem isRotaBaxterOp (R : RotaBaxterOp T e he) : IsRotaBaxterOp e he R :=
  ⟨R.map_bracket', R.map_absorber', R.map_rb'⟩
variable (e he) in /-- Constant zero Rota--Baxter operator `x ↦ e`. -/
def const : RotaBaxterOp T e he :=
  ⟨⟨fun _ ↦ e, fun _ _ _ ↦ (AbelianHeap.bracket_self e).symm⟩, rfl, fun _ _ ↦ he.1 e⟩
/-- `RotaBaxterOp T e he` is inhabited by `const e he`. -/
instance instInhabited : Inhabited (RotaBaxterOp T e he) := ⟨const e he⟩
@[simp, grind =] theorem const_apply (x : T) : const e he x = e := rfl
end RotaBaxterOp

/-- Bundle `IsRotaBaxterOp` into `RotaBaxterOp`. -/
def IsRotaBaxterOp.toRotaBaxterOp {e : T} {he : Truss.IsAbsorber e} {R : T → T}
    (h : IsRotaBaxterOp e he R) : RotaBaxterOp T e he :=
  ⟨h.isHeapHom.toHeapHom, h.map_absorber, h.mul_eq⟩
@[simp, grind =] theorem IsRotaBaxterOp.toRotaBaxterOp_apply {e : T} {he : Truss.IsAbsorber e}
    {R : T → T} (h : IsRotaBaxterOp e he R) (x : T) : h.toRotaBaxterOp x = R x := rfl

end WeightZeroRotaBaxterOps

section ExamplesAndDerivations

/-- Constant multiplication `m ·_a n = a` on `AdditiveHeap ℤ`. -/
abbrev IntConstTruss (a : ℤ) : Type :=
  IntAffineTruss 0 0 a (by simp)

/-- In `IntConstTruss a`, the element `a` is a two-sided absorber. -/
theorem isAbsorber_intConstTruss (a : ℤ) :
    Truss.IsAbsorber (AdditiveHeapTruss.of a : IntConstTruss a) :=
  ⟨fun _ ↦ AdditiveHeapTruss.ext (by simp), fun _ ↦ AdditiveHeapTruss.ext (by simp)⟩

/-- The reflection map `R(m) = [m, a, m]_+ = 2m - a` on `IntConstTruss a`. -/
def intConstRBMap (a : ℤ) (m : IntConstTruss a) : IntConstTruss a :=
  ⦃m, AdditiveHeapTruss.of a, m⦄
@[simp, grind =] theorem intConstRBMap_val (a : ℤ) (m : IntConstTruss a) :
    (intConstRBMap a m).val = 2 * m.val - a := by
  simp only [intConstRBMap, AdditiveHeapTruss.val_bracket]; ring

/-- On `IntConstTruss a`, `R(m) = [m, a, m]_+` is a Rota--Baxter operator of weight `a`. -/
theorem isRotaBaxterOp_intConstRBMap (a : ℤ) :
    IsRotaBaxterOp (AdditiveHeapTruss.of a) (isAbsorber_intConstTruss a) (intConstRBMap a) := by
  refine ⟨fun x y z ↦ AdditiveHeapTruss.ext ?_, AdditiveHeapTruss.ext (by simp; omega),
    fun x y ↦ AdditiveHeapTruss.ext ?_⟩
  · simp only [intConstRBMap_val, AdditiveHeapTruss.val_bracket]; ring
  · simp only [intConstRBMap_val, AdditiveHeapTruss.val_mul, intAffineMul_val,
      AdditiveHeapTruss.val_bracket]
    ring

/-- Among the five isomorphism classes `ZMod2Truss1`..`ZMod2Truss5` on $\mathbb{Z}_2$, only
classes (1) and (3) admit two-sided absorbers. -/
theorem zmod2_absorber_classification :
    (∃ e : ZMod2Truss1, Truss.IsAbsorber e) ∧
    (¬ ∃ e : ZMod2Truss2, Truss.IsAbsorber e) ∧
    (∃ e : ZMod2Truss3, Truss.IsAbsorber e) ∧
    (¬ ∃ e : ZMod2Truss4, Truss.IsAbsorber e) ∧
    (¬ ∃ e : ZMod2Truss5, Truss.IsAbsorber e) := by
  refine ⟨⟨AdditiveHeapTruss.of 0, ?_, ?_⟩, ?_, ⟨AdditiveHeapTruss.of 0, ?_, ?_⟩, ?_, ?_⟩
  · intro ⟨x⟩
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    rcases hx with rfl | rfl <;> rfl
  · intro ⟨x⟩
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    rcases hx with rfl | rfl <;> rfl
  · rintro ⟨⟨e⟩, hl, hr⟩
    have h0 := congrArg AdditiveHeapTruss.val (hl (AdditiveHeapTruss.of 1))
    clear hl hr
    have he : e = 0 ∨ e = 1 := by revert e; decide
    rcases he with rfl | rfl <;> revert h0 <;> decide
  · intro ⟨x⟩
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    rcases hx with rfl | rfl <;> rfl
  · intro ⟨x⟩
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    rcases hx with rfl | rfl <;> rfl
  · rintro ⟨⟨e⟩, hl, hr⟩
    have h0 := congrArg AdditiveHeapTruss.val (hr (AdditiveHeapTruss.of 0))
    have h1 := congrArg AdditiveHeapTruss.val (hr (AdditiveHeapTruss.of 1))
    clear hl hr
    have he : e = 0 ∨ e = 1 := by revert e; decide
    rcases he with rfl | rfl <;> revert h0 h1 <;> decide
  · rintro ⟨⟨e⟩, hl, hr⟩
    have h0 := congrArg AdditiveHeapTruss.val (hl (AdditiveHeapTruss.of 0))
    have h1 := congrArg AdditiveHeapTruss.val (hl (AdditiveHeapTruss.of 1))
    clear hl hr
    have he : e = 0 ∨ e = 1 := by revert e; decide
    rcases he with rfl | rfl <;> revert h0 h1 <;> decide

/-- On the nontrivial $\mathbb{Z}_2$-truss `ZMod2Truss3`, the zero map is the unique Rota--Baxter
operator of weight `0`. -/
theorem zmod2Truss3_rb_unique_zero
    (he0 : Truss.IsAbsorber (AdditiveHeapTruss.of 0 : ZMod2Truss3))
    (R : ZMod2Truss3 → ZMod2Truss3) (hR : IsRotaBaxterOp (AdditiveHeapTruss.of 0) he0 R) :
    ∀ x : ZMod2Truss3, R x = AdditiveHeapTruss.of 0 := by
  intro ⟨x⟩
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl
  · exact hR.map_absorber
  · have h1 := congrArg AdditiveHeapTruss.val
      (hR.mul_eq (AdditiveHeapTruss.of 1) (AdditiveHeapTruss.of 1))
    have h0 : (R (AdditiveHeapTruss.of 0)).val = 0 := congrArg AdditiveHeapTruss.val hR.map_absorber
    have hv_all : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases hv_all (R (AdditiveHeapTruss.of 1)).val with hv0 | hv1
    · exact AdditiveHeapTruss.ext hv0
    · exfalso
      have hmul1 : R (AdditiveHeapTruss.of 1) = AdditiveHeapTruss.of 1 :=
        AdditiveHeapTruss.ext hv1
      rw [hmul1] at h1
      have h11 : (AdditiveHeapTruss.of 1 : ZMod2Truss3) * AdditiveHeapTruss.of 1 =
          AdditiveHeapTruss.of 1 := AdditiveHeapTruss.ext (by decide)
      have hbr : ⦃(AdditiveHeapTruss.of 1 : ZMod2Truss3), AdditiveHeapTruss.of 0,
          AdditiveHeapTruss.of 1⦄ = AdditiveHeapTruss.of 0 := AdditiveHeapTruss.ext (by decide)
      rw [h11, hbr, h0] at h1
      revert h1; decide

/-- Bundled **derivation** on a truss `T` with absorber `e`. -/
structure TrussDerivation (T : Type*) [Truss T] (e : T) (he : Truss.IsAbsorber e)
    extends HeapHom T T where
  /-- Preservation of the absorber `e`. -/
  map_absorber' : toFun e = e
  /-- Leibniz rule `D (x * y) = ⦃D x * y, e, x * D y⦄`. -/
  map_mul' : ∀ x y : T, toFun (x * y) = ⦃toFun x * y, e, x * toFun y⦄
/-- Underlying `HeapHom` of a `TrussDerivation`. -/ add_decl_doc TrussDerivation.toHeapHom

section Derivations
variable {T : Type*} [Truss T]

/-- A **derivation** on a truss `T` with absorber `e` (`IsTrussDerivation e he D`) is a heap
homomorphism with `D e = e` satisfying `D (x * y) = ⦃D x * y, e, x * D y⦄` for all `x, y ∈ T`. -/
def IsTrussDerivation (e : T) (_ : Truss.IsAbsorber e) (D : T → T) : Prop :=
  IsHeapHom D ∧ D e = e ∧ ∀ x y : T, D (x * y) = ⦃D x * y, e, x * D y⦄
/-- Definitional unfolding of `IsTrussDerivation`. -/
theorem isTrussDerivation_def (e : T) (he : Truss.IsAbsorber e) (D : T → T) :
    IsTrussDerivation e he D =
      (IsHeapHom D ∧ D e = e ∧ ∀ x y : T, D (x * y) = ⦃D x * y, e, x * D y⦄) := rfl
@[simp, grind =] theorem isTrussDerivation_iff (e : T) (he : Truss.IsAbsorber e) (D : T → T) :
    IsTrussDerivation e he D ↔
      IsHeapHom D ∧ D e = e ∧ ∀ x y : T, D (x * y) = ⦃D x * y, e, x * D y⦄ := Iff.rfl

namespace TrussDerivation
variable {e : T} {he : Truss.IsAbsorber e}
instance instFunLike : FunLike (TrussDerivation T e he) T T where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr; exact DFunLike.coe_injective h
@[ext] theorem ext {D₁ D₂ : TrussDerivation T e he} (h : ∀ x : T, D₁ x = D₂ x) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h
@[simp, grind =] theorem coe_toHeapHom (D : TrussDerivation T e he) : ⇑D.toHeapHom = D := rfl
@[simp, grind =] theorem map_bracket (D : TrussDerivation T e he) (a b c : T) :
    D ⦃a, b, c⦄ = ⦃D a, D b, D c⦄ := D.map_bracket' a b c
@[simp, grind =] theorem map_absorber (D : TrussDerivation T e he) : D e = e := D.map_absorber'
theorem map_mul (D : TrussDerivation T e he) (x y : T) :
    D (x * y) = ⦃D x * y, e, x * D y⦄ := D.map_mul' x y
end TrussDerivation

/-- A bijection `f : T ≃ T` on a truss `T` with absorber `e` is a derivation if and only if its
inverse `f.symm` is a Rota--Baxter operator of weight `e`. -/
theorem isTrussDerivation_iff_isRotaBaxterOp_symm {e : T} (he : Truss.IsAbsorber e) (f : T ≃ T) :
    IsTrussDerivation e he f ↔ IsRotaBaxterOp e he f.symm := by
  constructor
  · rintro ⟨hf, hfe, hmul⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b c; apply f.injective
      simp only [hf _ _ _, f.apply_symm_apply]
    · apply f.injective; rw [f.apply_symm_apply, hfe]
    · intro x y; apply f.injective
      rw [hmul (f.symm x) (f.symm y)]
      simp only [f.apply_symm_apply]
      exact AbelianHeap.bracket_comm _ _ _
  · rintro ⟨hfs, hfse, hrb⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b c; apply f.symm.injective
      simp only [hfs _ _ _, f.symm_apply_apply]
    · apply f.symm.injective; rw [f.symm_apply_apply, hfse]
    · intro x y; apply f.symm.injective
      rw [f.symm_apply_apply]
      have h := hrb (f x) (f y)
      simp only [f.symm_apply_apply] at h
      rw [h]
      exact congrArg f.symm (AbelianHeap.bracket_comm _ _ _)

/-- Graph characterization of the Rota--Baxter equation via subtrusses of `Truss.Semidirect T e he`
(without the absorber preservation condition `R e = e`). -/
theorem graph_subtruss_semidirect_iff {e : T} (he : Truss.IsAbsorber e) (R : T → T) :
    (∃ S : Subtruss (Truss.Semidirect T e he),
        (S : Set (Truss.Semidirect T e he)) = {p | p.toProd.1 = R p.toProd.2}) ↔
      IsHeapHom R ∧ ∀ x y : T, R x * R y = R ⦃R x * y, e, x * R y⦄ :=
  Truss.exists_subtruss_graph_semidirect_iff e he R

/-- When `R e = e` holds, `R` is a weight-`e` Rota--Baxter operator if and only if its graph is a
subtruss of `Truss.Semidirect T e he`. -/
theorem isRotaBaxterOp_iff_graph_subtruss_of_map_absorber {e : T} (he : Truss.IsAbsorber e)
    {R : T → T} (hRe : R e = e) :
    IsRotaBaxterOp e he R ↔
      ∃ S : Subtruss (Truss.Semidirect T e he),
        (S : Set (Truss.Semidirect T e he)) = {p | p.toProd.1 = R p.toProd.2} := by
  rw [isRotaBaxterOp_iff, graph_subtruss_semidirect_iff]
  exact ⟨fun ⟨hh, _, hrb⟩ ↦ ⟨hh, hrb⟩, fun ⟨hh, hrb⟩ ↦ ⟨hh, hRe, hrb⟩⟩

/-- Erratum witness: on `RingTruss ℤ` with absorber `0`, the constant map `R(x) = 1` has a
subtruss graph in `Truss.Semidirect (RingTruss ℤ) 0 _`, yet `R 0 = 1 ≠ 0` so `R` is not a
Rota--Baxter operator of weight `0`. -/
theorem constOneInt_graph_subtruss_not_rb :
    let e : RingTruss ℤ := RingTruss.ofRing 0
    let he : Truss.IsAbsorber e := RingTruss.isAbsorber_zero ℤ
    let R : RingTruss ℤ → RingTruss ℤ := fun _ ↦ RingTruss.ofRing 1
    (∃ S : Subtruss (Truss.Semidirect (RingTruss ℤ) e he),
        (S : Set (Truss.Semidirect (RingTruss ℤ) e he)) = {p | p.toProd.1 = R p.toProd.2}) ∧
      ¬ IsRotaBaxterOp e he R := by
  intro e he R
  refine ⟨(graph_subtruss_semidirect_iff he R).2
    ⟨fun _ _ _ ↦ (AbelianHeap.bracket_self _).symm, fun _ _ ↦ RingTruss.ext (by simp [R])⟩,
    fun hR ↦ ?_⟩
  have h0 := congrArg RingTruss.val hR.map_absorber
  revert h0; decide

end Derivations
end ExamplesAndDerivations

section DeformedAndDendriform
variable {T : Type*} [Truss T]

/-- Deformed product `x ⋄ y = ⦃R x * y, e, x * R y⦄` induced by a map `R : T → T`. -/
def rbDeformedMul (e : T) (R : T → T) (x y : T) : T :=
  ⦃R x * y, e, x * R y⦄
@[simp, grind =] theorem rbDeformedMul_apply (e : T) (R : T → T) (x y : T) :
    rbDeformedMul e R x y = ⦃R x * y, e, x * R y⦄ := rfl

namespace IsRotaBaxterOp
variable {e : T} {he : Truss.IsAbsorber e} {R : T → T}

/-- The deformed multiplication `rbDeformedMul e R` of a weight-`e` Rota--Baxter operator `R` is a
truss multiplication on `T`. -/
theorem isTrussMul_deformed (h : IsRotaBaxterOp e he R) :
    IsTrussMul (rbDeformedMul e R) := by
  have he3 : ⦃e, e, e⦄ = e := AbelianHeap.bracket_self e
  refine ⟨fun x y z ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩
  · simp only [rbDeformedMul_apply, ← h.mul_eq, Truss.mul_bracket, Truss.bracket_mul,
      he.1, he.2, mul_assoc]
    exact (AbelianHeap.bracket_assoc (R x * (R y * z)) e (R x * (y * R z)) e
      (x * (R y * R z))).symm
  · dsimp only [rbDeformedMul]
    rw [h.map_bracket, Truss.mul_bracket, Truss.mul_bracket]
    have hi := AbelianHeap.interchange
      (R a * b) (R a * c) (R a * d) e e e (a * R b) (a * R c) (a * R d)
    rwa [he3] at hi
  · dsimp only [rbDeformedMul]
    rw [h.map_bracket, Truss.bracket_mul, Truss.bracket_mul]
    have hi := AbelianHeap.interchange
      (R a * d) (R b * d) (R c * d) e e e (a * R d) (b * R d) (c * R d)
    rwa [he3] at hi

/-- The deformed truss `(T, ⦃-,-,-⦄, ⋄)` induced by a weight-`e` Rota--Baxter operator `R`. -/
@[instance_reducible] def deformedTruss (h : IsRotaBaxterOp e he R) : Truss T :=
  Truss.ofMul (rbDeformedMul e R) h.isTrussMul_deformed

/-- The absorber `e` of `T` remains a two-sided absorber of `h.deformedTruss`. -/
theorem isAbsorber_deformed (h : IsRotaBaxterOp e he R) :
    @Truss.IsAbsorber T h.deformedTruss e := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    change ⦃R _ * _, e, _ * R _⦄ = e <;>
    simp [h.map_absorber, he.1, he.2]

/-- `R` is a truss homomorphism from `h.deformedTruss` to `T`. -/
def deformedTrussHom (h : IsRotaBaxterOp e he R) :
    @TrussHom T T h.deformedTruss ‹Truss T› :=
  @TrussHom.mk T T h.deformedTruss inferInstance R h.map_bracket
    (fun x y ↦ (h.mul_eq x y).symm)

end IsRotaBaxterOp

end DeformedAndDendriform

section DendriformTrusses

/-- Two binary operations `prec` (`≺`) and `succ` (`≻`) on an abelian heap `T` with distinguished
element `e` form **dendriform truss operations** (`IsDendriformTrussOps e prec succ`) if both are
absorptive at `e`, bi-distributive over the heap bracket, and satisfy the three dendriform
associativity identities. -/
def IsDendriformTrussOps {T : Type*} [AbelianHeap T] (e : T) (prec succ : T → T → T) : Prop :=
  (∀ x : T, succ x e = e ∧ succ e x = e ∧ prec e x = e ∧ prec x e = e) ∧
  (∀ a b c d : T, succ ⦃a, b, c⦄ d = ⦃succ a d, succ b d, succ c d⦄) ∧
  (∀ a b c d : T, succ a ⦃b, c, d⦄ = ⦃succ a b, succ a c, succ a d⦄) ∧
  (∀ a b c d : T, prec ⦃a, b, c⦄ d = ⦃prec a d, prec b d, prec c d⦄) ∧
  (∀ a b c d : T, prec a ⦃b, c, d⦄ = ⦃prec a b, prec a c, prec a d⦄) ∧
  (∀ x y z : T, succ ⦃succ x y, e, prec x y⦄ z = succ x (succ y z)) ∧
  (∀ x y z : T, prec (succ x y) z = succ x (prec y z)) ∧
  (∀ x y z : T, prec (prec x y) z = prec x ⦃succ y z, e, prec y z⦄)

/-- A **dendriform truss** (`DendriformTruss T`) on an abelian heap `T`. -/
@[ext] structure DendriformTruss (T : Type*) [AbelianHeap T] where
  /-- Distinguished absorber element. -/ e : T
  /-- Left dendriform product `x ≺ y`. -/ prec : T → T → T
  /-- Right dendriform product `x ≻ y`. -/ succ : T → T → T
  /-- Right absorption of `succ`. -/ succ_absorber_right : ∀ x : T, succ x e = e
  /-- Left absorption of `succ`. -/ succ_absorber_left : ∀ x : T, succ e x = e
  /-- Left absorption of `prec`. -/ prec_absorber_left : ∀ x : T, prec e x = e
  /-- Right absorption of `prec`. -/ prec_absorber_right : ∀ x : T, prec x e = e
  /-- Left distributivity of `succ`. -/
  bracket_succ : ∀ a b c d : T, succ ⦃a, b, c⦄ d = ⦃succ a d, succ b d, succ c d⦄
  /-- Right distributivity of `succ`. -/
  succ_bracket : ∀ a b c d : T, succ a ⦃b, c, d⦄ = ⦃succ a b, succ a c, succ a d⦄
  /-- Left distributivity of `prec`. -/
  bracket_prec : ∀ a b c d : T, prec ⦃a, b, c⦄ d = ⦃prec a d, prec b d, prec c d⦄
  /-- Right distributivity of `prec`. -/
  prec_bracket : ∀ a b c d : T, prec a ⦃b, c, d⦄ = ⦃prec a b, prec a c, prec a d⦄
  /-- First dendriform identity `⦃x ≻ y, e, x ≺ y⦄ ≻ z = x ≻ (y ≻ z)`. -/
  succ_total_succ : ∀ x y z : T, succ ⦃succ x y, e, prec x y⦄ z = succ x (succ y z)
  /-- Second dendriform identity `(x ≻ y) ≺ z = x ≻ (y ≺ z)`. -/
  prec_succ_eq : ∀ x y z : T, prec (succ x y) z = succ x (prec y z)
  /-- Third dendriform identity `(x ≺ y) ≺ z = x ≺ ⦃y ≻ z, e, y ≺ z⦄`. -/
  prec_prec_total : ∀ x y z : T, prec (prec x y) z = prec x ⦃succ y z, e, prec y z⦄

namespace DendriformTruss
variable {T : Type*} [AbelianHeap T]
attribute [local simp, local grind =] succ_absorber_right succ_absorber_left prec_absorber_left
  prec_absorber_right bracket_succ succ_bracket bracket_prec prec_bracket

/-- Construct a `DendriformTruss` from `IsDendriformTrussOps`. -/
def ofIsDendriformTrussOps (e : T) (prec succ : T → T → T)
    (h : IsDendriformTrussOps e prec succ) : DendriformTruss T where
  e := e; prec := prec; succ := succ
  succ_absorber_right x := (h.1 x).1; succ_absorber_left x := (h.1 x).2.1
  prec_absorber_left x := (h.1 x).2.2.1; prec_absorber_right x := (h.1 x).2.2.2
  bracket_succ := h.2.1; succ_bracket := h.2.2.1
  bracket_prec := h.2.2.2.1; prec_bracket := h.2.2.2.2.1
  succ_total_succ := h.2.2.2.2.2.1; prec_succ_eq := h.2.2.2.2.2.2.1
  prec_prec_total := h.2.2.2.2.2.2.2

/-- Every `DendriformTruss` satisfies `IsDendriformTrussOps`. -/
theorem isDendriformTrussOps (D : DendriformTruss T) :
    IsDendriformTrussOps D.e D.prec D.succ :=
  ⟨fun x ↦ ⟨D.succ_absorber_right x, D.succ_absorber_left x,
    D.prec_absorber_left x, D.prec_absorber_right x⟩,
   D.bracket_succ, D.succ_bracket, D.bracket_prec, D.prec_bracket,
   D.succ_total_succ, D.prec_succ_eq, D.prec_prec_total⟩

/-- Subadjacent multiplication `x ⋄ y = ⦃x ≻ y, e, x ≺ y⦄` of a dendriform truss. -/
def subadjacentMul (D : DendriformTruss T) (x y : T) : T :=
  ⦃D.succ x y, D.e, D.prec x y⦄
@[simp, grind =] theorem subadjacentMul_apply (D : DendriformTruss T) (x y : T) :
    D.subadjacentMul x y = ⦃D.succ x y, D.e, D.prec x y⦄ := rfl

/-- The subadjacent multiplication of a dendriform truss satisfies `IsTrussMul`. -/
theorem isTrussMul_subadjacent (D : DendriformTruss T) : IsTrussMul D.subadjacentMul := by
  have he3 : ⦃D.e, D.e, D.e⦄ = D.e := AbelianHeap.bracket_self D.e
  refine ⟨fun x y z ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩
  · simp only [subadjacentMul_apply]
    rw [D.succ_total_succ]
    simp only [D.bracket_prec, D.succ_bracket, D.prec_bracket,
      D.succ_absorber_right, D.prec_absorber_left, D.prec_absorber_right,
      D.prec_succ_eq, D.prec_prec_total]
    exact (AbelianHeap.bracket_assoc (D.succ x (D.succ y z)) D.e
      (D.succ x (D.prec y z)) D.e ⦃D.prec x (D.succ y z), D.e, D.prec x (D.prec y z)⦄).symm
  · dsimp only [subadjacentMul]
    rw [D.succ_bracket, D.prec_bracket]
    have hi := AbelianHeap.interchange
      (D.succ a b) (D.succ a c) (D.succ a d) D.e D.e D.e (D.prec a b) (D.prec a c) (D.prec a d)
    rwa [he3] at hi
  · dsimp only [subadjacentMul]
    rw [D.bracket_succ, D.bracket_prec]
    have hi := AbelianHeap.interchange
      (D.succ a d) (D.succ b d) (D.succ c d) D.e D.e D.e (D.prec a d) (D.prec b d) (D.prec c d)
    rwa [he3] at hi

/-- The subadjacent truss `(T, ⦃-,-,-⦄, ⋄)` of a dendriform truss `D`. -/
@[instance_reducible] def subadjacentTruss (D : DendriformTruss T) : Truss T :=
  Truss.ofMul D.subadjacentMul D.isTrussMul_subadjacent

/-- `D.e` is a two-sided absorber of `D.subadjacentTruss`. -/
theorem isAbsorber_subadjacent (D : DendriformTruss T) :
    @Truss.IsAbsorber T D.subadjacentTruss D.e :=
  ⟨fun _ ↦ by change ⦃D.succ D.e _, D.e, D.prec D.e _⦄ = D.e; simp,
   fun _ ↦ by change ⦃D.succ _ D.e, D.e, D.prec _ D.e⦄ = D.e; simp⟩

end DendriformTruss

/-- A weight-`e` Rota--Baxter operator `R` induces a `DendriformTruss T` with
`x ≺ y = x * R y` and `x ≻ y = R x * y`. -/
def IsRotaBaxterOp.toDendriformTruss {T : Type*} [Truss T] {e : T} {he : Truss.IsAbsorber e}
    {R : T → T} (h : IsRotaBaxterOp e he R) : DendriformTruss T where
  e := e; prec x y := x * R y; succ x y := R x * y
  succ_absorber_right _ := he.2 _
  succ_absorber_left x := by rw [h.map_absorber, he.1]
  prec_absorber_left _ := he.1 _
  prec_absorber_right x := by rw [h.map_absorber, he.2]
  bracket_succ a b c d := by rw [h.map_bracket, Truss.bracket_mul]
  succ_bracket a b c d := Truss.mul_bracket (R a) b c d
  bracket_prec a b c d := Truss.bracket_mul a b c (R d)
  prec_bracket a b c d := by rw [h.map_bracket, Truss.mul_bracket]
  succ_total_succ x y z := by rw [← h.mul_eq x y, mul_assoc]
  prec_succ_eq x y z := mul_assoc (R x) y (R z)
  prec_prec_total x y z := by rw [mul_assoc, h.mul_eq y z]

/-- Erratum counterexample for Definition 3.7: on `AdditiveHeap ℤ` with `e = 0`,
`x ≺ y = 0`, and `x ≻ y = x * 1_{y ≠ 0}`, all five listed identities in `main.tex` lines 666--672
hold, yet `1 ≻ ⦃1, 0, 1⦄ = 1 ≠ 2 = ⦃1 ≻ 1, 1 ≻ 0, 1 ≻ 1⦄`, so the subadjacent operation fails
left heap distributivity. -/
theorem unidirectionalDendriform_not_truss :
    let e : AdditiveHeap ℤ := AdditiveHeap.ofAdd 0
    let prec : AdditiveHeap ℤ → AdditiveHeap ℤ → AdditiveHeap ℤ := fun _ _ ↦ e
    let succ : AdditiveHeap ℤ → AdditiveHeap ℤ → AdditiveHeap ℤ :=
      fun x y ↦ if y.val = 0 then e else x
    (∀ x, succ x e = e ∧ succ e x = e ∧ prec e x = e ∧ prec x e = e) ∧
    (∀ a b c d, succ ⦃a, b, c⦄ d = ⦃succ a d, succ b d, succ c d⦄) ∧
    (∀ a b c d, prec a ⦃b, c, d⦄ = ⦃prec a b, prec a c, prec a d⦄) ∧
    (∀ x y z, succ ⦃succ x y, e, prec x y⦄ z = succ x (succ y z)) ∧
    (∀ x y z, prec (succ x y) z = succ x (prec y z)) ∧
    (∀ x y z, prec (prec x y) z = prec x ⦃succ y z, e, prec y z⦄) ∧
    ¬ IsTrussMul (fun x y ↦ ⦃succ x y, e, prec x y⦄) := by
  intro e prec succ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; refine ⟨by simp [succ, e], by simp [succ, e], rfl, rfl⟩
  · intro a b c d; by_cases hd : d.val = 0 <;> simp [succ, hd]
  · intro _ _ _ _; simp [prec]
  · intro x y z; apply AdditiveHeap.ext
    by_cases hz : z.val = 0
    · simp [succ, e, hz]
    · by_cases hy : y.val = 0 <;> simp [succ, prec, e, hy, hz]
  · intro x y z; simp [prec, succ, e]
  · intro _ _ _; rfl
  · intro hmul
    have hdist := congrArg AdditiveHeap.val
      (hmul.mul_bracket (.ofAdd 1) (.ofAdd 1) (.ofAdd 0) (.ofAdd 1))
    simp only [succ, prec, e, AdditiveHeap.ofAdd_bracket, AdditiveHeap.val_bracket] at hdist
    revert hdist; decide

end DendriformTrusses

section DendriformRingsAndRingRB

/-- Recall of the subadjacent non-unital ring `(D, +, x ≺ y + x ≻ y)` of a dendriform ring `D`
from `PaperLib.Algebra.NonAssociative.RotaBaxter.Dendriform`. -/
abbrev dendriformSubadjacentNonUnitalRing (D : Type*) [_root_.DendriformRing D] :
    NonUnitalRing (DendriformTotal D) :=
  DendriformTotal.instNonUnitalRing

/-- In the subadjacent non-unital ring `DendriformTotal D`, the product matches `x ≻ y + x ≺ y`. -/
theorem dendriformSubadjacent_mul (D : Type*) [_root_.DendriformRing D] (x y : D) :
    DendriformTotal.ofTotal.symm
        (DendriformTotal.ofTotal x * DendriformTotal.ofTotal y) =
      _root_.DendriformRing.succ x y + _root_.DendriformRing.prec x y := by
  simp only [DendriformTotal.symm_mul, Equiv.symm_apply_apply]
  exact add_comm _ _

/-- Convert a dendriform ring `A` into a `DendriformTruss (AdditiveHeap A)` with absorber `0`. -/
def DendriformRing.toDendriformTruss (A : Type*) [D : _root_.DendriformRing A] :
    DendriformTruss (AdditiveHeap A) where
  e := .ofAdd 0
  prec x y := .ofAdd (D.prec x.val y.val)
  succ x y := .ofAdd (D.succ x.val y.val)
  succ_absorber_right x := AdditiveHeap.ext (_root_.DendriformRing.succ_zero x.val)
  succ_absorber_left x := AdditiveHeap.ext (_root_.DendriformRing.zero_succ x.val)
  prec_absorber_left x := AdditiveHeap.ext (_root_.DendriformRing.zero_prec x.val)
  prec_absorber_right x := AdditiveHeap.ext (_root_.DendriformRing.prec_zero x.val)
  bracket_succ a b c d := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, _root_.DendriformRing.sub_succ, D.add_succ])
  succ_bracket a b c d := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, _root_.DendriformRing.succ_sub, D.succ_add])
  bracket_prec a b c d := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, _root_.DendriformRing.sub_prec, D.add_prec])
  prec_bracket a b c d := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, _root_.DendriformRing.prec_sub, D.prec_add])
  succ_total_succ x y z := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, sub_zero]
    rw [add_comm]
    exact D.add_succ_eq_succ_succ x.val y.val z.val)
  prec_succ_eq x y z := AdditiveHeap.ext (D.succ_prec x.val y.val z.val)
  prec_prec_total x y z := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, sub_zero]
    rw [add_comm]
    exact D.prec_prec x.val y.val z.val)

/-- Convert a `DendriformTruss T` into a `_root_.DendriformRing (AbelianHeap.Retract D.e)` whose
underlying additive group is `AbelianHeap.Retract.instAddCommGroup D.e`. -/
@[instance_reducible] def DendriformTruss.toDendriformRing {T : Type*} [AbelianHeap T]
    (D : DendriformTruss T) : _root_.DendriformRing (AbelianHeap.Retract D.e) where
  toAddCommGroup := inferInstance
  prec x y :=
    AbelianHeap.toRetract D.e (D.prec (AbelianHeap.ofRetract D.e x) (AbelianHeap.ofRetract D.e y))
  succ x y :=
    AbelianHeap.toRetract D.e (D.succ (AbelianHeap.ofRetract D.e x) (AbelianHeap.ofRetract D.e y))
  add_prec x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    exact (D.bracket_prec _ _ _ _).trans (by rw [D.prec_absorber_left]))
  prec_add x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    exact (D.prec_bracket _ _ _ _).trans (by rw [D.prec_absorber_right]))
  add_succ x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    exact (D.bracket_succ _ _ _ _).trans (by rw [D.succ_absorber_left]))
  succ_add x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    exact (D.succ_bracket _ _ _ _).trans (by rw [D.succ_absorber_right]))
  prec_prec x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    rw [AbelianHeap.bracket_comm]
    exact D.prec_prec_total (AbelianHeap.ofRetract D.e x)
      (AbelianHeap.ofRetract D.e y) (AbelianHeap.ofRetract D.e z))
  succ_prec x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract]
    exact D.prec_succ_eq (AbelianHeap.ofRetract D.e x)
      (AbelianHeap.ofRetract D.e y) (AbelianHeap.ofRetract D.e z))
  add_succ_eq_succ_succ x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    rw [AbelianHeap.bracket_comm]
    exact D.succ_total_succ (AbelianHeap.ofRetract D.e x)
      (AbelianHeap.ofRetract D.e y) (AbelianHeap.ofRetract D.e z))

/-- One-to-one correspondence between `_root_.DendriformRing` structures on an abelian group `A`
extending its given `AddCommGroup` and dendriform trusses on `AdditiveHeap A` with absorber `0`. -/
def dendriformRingTrussEquiv (A : Type*) [inst : AddCommGroup A] :
    {D : _root_.DendriformRing A // D.toAddCommGroup = inst} ≃
      {D : DendriformTruss (AdditiveHeap A) // D.e = .ofAdd 0} where
  toFun := fun ⟨D, hD⟩ ↦
    match D, hD with
    | @_root_.DendriformRing.mk _ _ prec succ h1 h2 h3 h4 h5 h6 h7, rfl =>
      ⟨@DendriformRing.toDendriformTruss A
        (@_root_.DendriformRing.mk A inst prec succ h1 h2 h3 h4 h5 h6 h7), rfl⟩
  invFun := fun ⟨D, hDe⟩ ↦
    ⟨{ toAddCommGroup := inst
       prec := fun x y ↦ (D.prec (.ofAdd x) (.ofAdd y)).val
       succ := fun x y ↦ (D.succ (.ofAdd x) (.ofAdd y)).val
       add_prec := fun x y z ↦ by
         have h := congrArg AdditiveHeap.val
           (D.bracket_prec (.ofAdd x) (.ofAdd 0) (.ofAdd y) (.ofAdd z))
         have habs : D.prec (.ofAdd 0) (.ofAdd z) = .ofAdd 0 :=
           hDe ▸ D.prec_absorber_left (.ofAdd z)
         rw [habs] at h
         simpa only [AdditiveHeap.ofAdd_bracket, sub_zero, AdditiveHeap.val_bracket] using h
       prec_add := fun x y z ↦ by
         have h := congrArg AdditiveHeap.val
           (D.prec_bracket (.ofAdd x) (.ofAdd y) (.ofAdd 0) (.ofAdd z))
         have habs : D.prec (.ofAdd x) (.ofAdd 0) = .ofAdd 0 :=
           hDe ▸ D.prec_absorber_right (.ofAdd x)
         rw [habs] at h
         simpa only [AdditiveHeap.ofAdd_bracket, sub_zero, AdditiveHeap.val_bracket] using h
       add_succ := fun x y z ↦ by
         have h := congrArg AdditiveHeap.val
           (D.bracket_succ (.ofAdd x) (.ofAdd 0) (.ofAdd y) (.ofAdd z))
         have habs : D.succ (.ofAdd 0) (.ofAdd z) = .ofAdd 0 :=
           hDe ▸ D.succ_absorber_left (.ofAdd z)
         rw [habs] at h
         simpa only [AdditiveHeap.ofAdd_bracket, sub_zero, AdditiveHeap.val_bracket] using h
       succ_add := fun x y z ↦ by
         have h := congrArg AdditiveHeap.val
           (D.succ_bracket (.ofAdd x) (.ofAdd y) (.ofAdd 0) (.ofAdd z))
         have habs : D.succ (.ofAdd x) (.ofAdd 0) = .ofAdd 0 :=
           hDe ▸ D.succ_absorber_right (.ofAdd x)
         rw [habs] at h
         simpa only [AdditiveHeap.ofAdd_bracket, sub_zero, AdditiveHeap.val_bracket] using h
       prec_prec := fun x y z ↦ by
         have h := congrArg AdditiveHeap.val (D.prec_prec_total (.ofAdd x) (.ofAdd y) (.ofAdd z))
         have hsum : ⦃D.succ (.ofAdd y) (.ofAdd z), D.e, D.prec (.ofAdd y) (.ofAdd z)⦄ =
             .ofAdd ((D.prec (.ofAdd y) (.ofAdd z)).val + (D.succ (.ofAdd y) (.ofAdd z)).val) :=
           AdditiveHeap.ext (by rw [hDe]; simp [AdditiveHeap.val_bracket, add_comm])
         rw [hsum] at h
         exact h
       succ_prec := fun x y z ↦
         congrArg AdditiveHeap.val (D.prec_succ_eq (.ofAdd x) (.ofAdd y) (.ofAdd z))
       add_succ_eq_succ_succ := fun x y z ↦ by
         have h := congrArg AdditiveHeap.val (D.succ_total_succ (.ofAdd x) (.ofAdd y) (.ofAdd z))
         have hsum : ⦃D.succ (.ofAdd x) (.ofAdd y), D.e, D.prec (.ofAdd x) (.ofAdd y)⦄ =
             .ofAdd ((D.prec (.ofAdd x) (.ofAdd y)).val + (D.succ (.ofAdd x) (.ofAdd y)).val) :=
           AdditiveHeap.ext (by rw [hDe]; simp [AdditiveHeap.val_bracket, add_comm])
         rw [hsum] at h
         exact h }, rfl⟩
  left_inv := fun ⟨D, hD⟩ ↦ by
    apply Subtype.ext
    cases D
    dsimp only at hD
    subst hD
    rfl
  right_inv := fun ⟨D, hDe⟩ ↦ by
    apply Subtype.ext
    dsimp only
    cases D
    dsimp only at hDe
    subst hDe
    rfl

/-- A **Rota--Baxter operator on a non-unital ring `A`** (`IsRingRotaBaxterOp R`) is an additive
endomorphism satisfying `R x * R y = R (R x * y + x * R y)` for all `x, y ∈ A`. -/
def IsRingRotaBaxterOp {A : Type*} [NonUnitalRing A] (R : A → A) : Prop :=
  (∀ x y : A, R (x + y) = R x + R y) ∧ ∀ x y : A, R x * R y = R (R x * y + x * R y)
@[simp, grind =] theorem isRingRotaBaxterOp_iff {A : Type*} [NonUnitalRing A] (R : A → A) :
    IsRingRotaBaxterOp R ↔
      (∀ x y : A, R (x + y) = R x + R y) ∧ ∀ x y : A, R x * R y = R (R x * y + x * R y) :=
  Iff.rfl

/-- Bundled **Rota--Baxter operator** on a non-unital ring `A`. -/
structure RingRotaBaxterOp (A : Type*) [NonUnitalRing A] extends A →+ A where
  /-- Rota--Baxter identity `R x * R y = R (R x * y + x * R y)`. -/
  map_rb' : ∀ x y : A, toFun x * toFun y = toFun (toFun x * y + x * toFun y)

/-- A Rota--Baxter operator `R` on a non-unital ring `A` induces a `_root_.DendriformRing A`
extending its additive group via `x ≺ y = x * R y` and `x ≻ y = R x * y`. -/
@[instance_reducible] def IsRingRotaBaxterOp.toDendriformRing {A : Type*} [NonUnitalRing A]
    {R : A → A} (hR : IsRingRotaBaxterOp R) : _root_.DendriformRing A where
  toAddCommGroup := inferInstance
  prec x y := x * R y
  succ x y := R x * y
  add_prec x y z := right_distrib x y (R z)
  prec_add x y z := by rw [hR.1, left_distrib]
  add_succ x y z := by rw [hR.1, right_distrib]
  succ_add x y z := left_distrib (R x) y z
  prec_prec x y z := by rw [mul_assoc, add_comm, hR.2 y z]
  succ_prec x y z := mul_assoc (R x) y (R z)
  add_succ_eq_succ_succ x y z := by rw [add_comm, ← hR.2 x y, mul_assoc]

/-- `R : A → A` is a Rota--Baxter operator on a non-unital ring `A` if and only if its lift to
`RingTruss A` is a Rota--Baxter operator of weight `0`. -/
theorem isRingRotaBaxterOp_iff_ringTruss {A : Type*} [NonUnitalRing A] (R : A → A) :
    IsRingRotaBaxterOp R ↔
      IsRotaBaxterOp (RingTruss.ofRing (0 : A)) (RingTruss.isAbsorber_zero A)
        (fun x : RingTruss A ↦ RingTruss.ofRing (R x.val)) := by
  constructor
  · rintro ⟨hadd, hrb⟩
    have h0 : R 0 = 0 := (AddMonoidHom.mk' R hadd).map_zero
    have hsub : ∀ x y : A, R (x - y) = R x - R y := fun x y ↦ by
      rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
    refine ⟨fun a b c ↦ RingTruss.ext (by simp [hsub, hadd]),
      RingTruss.ext h0, fun x y ↦ RingTruss.ext ?_⟩
    simpa [sub_zero] using hrb x.val y.val
  · rintro ⟨hbr, h0, hrb⟩
    have h0' : R 0 = 0 := congrArg RingTruss.val h0
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h := congrArg RingTruss.val
        (hbr (RingTruss.ofRing x) (RingTruss.ofRing 0) (RingTruss.ofRing y))
      simpa [h0', sub_zero] using h
    · have h := congrArg RingTruss.val (hrb (RingTruss.ofRing x) (RingTruss.ofRing y))
      simpa [sub_zero] using h

/-- `R : T → T` is a Rota--Baxter operator of weight `e` on a truss `T` with absorber `e` if and
only if its lift to `AbsorberRing T e he` is a ring Rota--Baxter operator. -/
theorem isRotaBaxterOp_iff_absorberRing {T : Type*} [Truss T] {e : T} (he : Truss.IsAbsorber e)
    (R : T → T) :
    IsRotaBaxterOp e he R ↔
      IsRingRotaBaxterOp (fun x : AbsorberRing T e he ↦ AbsorberRing.of (R x.val)) := by
  constructor
  · rintro ⟨hbr, hRe, hrb⟩
    refine ⟨fun x y ↦ AbsorberRing.ext ?_, fun x y ↦ AbsorberRing.ext ?_⟩
    · change R ⦃x.val, e, y.val⦄ = ⦃R x.val, e, R y.val⦄
      rw [hbr x.val e y.val, hRe]
    · simp only [AbsorberRing.mul_val, AbsorberRing.add_val]; exact hrb x.val y.val
  · rintro ⟨hadd, hrb⟩
    have h0 : R e = e := by
      have h := congrArg AbsorberRing.val
        (hadd (AbsorberRing.of (e := e) (he := he) e) (AbsorberRing.of e))
      simp only [AbsorberRing.add_val, AbelianHeap.malcev_left] at h
      have h' := congrArg (fun u ↦ ⦃e, R e, u⦄) h
      simp only [← AbelianHeap.bracket_assoc, AbelianHeap.malcev_right,
        AbelianHeap.malcev_left] at h'
      exact h'.symm
    refine ⟨fun a b c ↦ ?_, h0, fun x y ↦ ?_⟩
    · have h1 := congrArg AbsorberRing.val
        (hadd (AbsorberRing.of (e := e) (he := he) a) (AbsorberRing.of ⦃e, b, c⦄))
      have ha : ⦃a, b, c⦄ = ⦃a, e, ⦃e, b, c⦄⦄ := by
        rw [← AbelianHeap.bracket_assoc, AbelianHeap.malcev_right]
      have hbc : ⦃R a, R b, R c⦄ = ⦃R a, e, ⦃e, R b, R c⦄⦄ := by
        rw [← AbelianHeap.bracket_assoc, AbelianHeap.malcev_right]
      have hmid : R ⦃e, b, c⦄ = ⦃e, R b, R c⦄ := by
        have hstep := congrArg AbsorberRing.val
          (hadd (AbsorberRing.of (e := e) (he := he) b) (AbsorberRing.of ⦃e, b, c⦄))
        simp only [AbsorberRing.add_val] at hstep
        have hcancel : ⦃b, e, ⦃e, b, c⦄⦄ = c := by
          rw [← AbelianHeap.bracket_assoc, AbelianHeap.malcev_right, AbelianHeap.malcev_left]
        rw [hcancel] at hstep
        have hstep' := congrArg (fun u ↦ ⦃e, R b, u⦄) hstep
        simp only [← AbelianHeap.bracket_assoc, AbelianHeap.malcev_right,
          AbelianHeap.malcev_left] at hstep'
        exact hstep'.symm
      rw [ha, hbc, ← hmid]
      simpa only [AbsorberRing.add_val] using h1
    · have h := congrArg AbsorberRing.val
        (hrb (AbsorberRing.of (e := e) (he := he) x) (AbsorberRing.of y))
      simpa only [AbsorberRing.mul_val, AbsorberRing.add_val] using h

end DendriformRingsAndRingRB

section NonDegenerateWitnesses

/-- Internal 2-dimensional non-unital ring on `ℚ × ℚ` with multiplication
`(a, b) * (c, d) = (0, a * c)` used to witness non-degenerate derivations, Rota--Baxter
operators, dendriform rings, and dendriform trusses. -/
private structure RatSqZero where
  val : ℚ × ℚ

private instance instAddCommGroupRatSqZero : AddCommGroup RatSqZero :=
  (⟨RatSqZero.val, RatSqZero.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ : RatSqZero ≃ ℚ × ℚ).addCommGroup

private instance instNonUnitalRingRatSqZero : NonUnitalRing RatSqZero where
  mul x y := ⟨(0, x.val.1 * y.val.1)⟩
  mul_assoc a b c := by
    change RatSqZero.mk (0, 0 * c.val.1) = RatSqZero.mk (0, a.val.1 * 0)
    simp
  left_distrib a b c := by
    change RatSqZero.mk (0, a.val.1 * (b.val.1 + c.val.1)) =
      RatSqZero.mk (0 + 0, a.val.1 * b.val.1 + a.val.1 * c.val.1)
    simp [mul_add]
  right_distrib a b c := by
    change RatSqZero.mk (0, (a.val.1 + b.val.1) * c.val.1) =
      RatSqZero.mk (0 + 0, a.val.1 * c.val.1 + b.val.1 * c.val.1)
    simp [add_mul]
  zero_mul a := by
    change RatSqZero.mk (0, 0 * a.val.1) = RatSqZero.mk (0, 0)
    simp
  mul_zero a := by
    change RatSqZero.mk (0, a.val.1 * 0) = RatSqZero.mk (0, 0)
    simp

private def ratSqZeroDerivEquiv : RingTruss RatSqZero ≃ RingTruss RatSqZero where
  toFun x := RingTruss.ofRing ⟨(x.val.val.1, 2 * x.val.val.2)⟩
  invFun x := RingTruss.ofRing ⟨(x.val.val.1, x.val.val.2 / 2)⟩
  left_inv x := RingTruss.ext (congrArg RatSqZero.mk (Prod.ext rfl (by ring)))
  right_inv x := RingTruss.ext (congrArg RatSqZero.mk (Prod.ext rfl (by ring)))

private def ratSqZeroRB (x : RatSqZero) : RatSqZero :=
  ⟨(x.val.1, x.val.2 / 2)⟩

private theorem isRingRotaBaxterOp_ratSqZeroRB : IsRingRotaBaxterOp ratSqZeroRB := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · apply congrArg RatSqZero.mk
    exact Prod.ext rfl (by change (x.val.2 + y.val.2) / 2 = x.val.2 / 2 + y.val.2 / 2; ring)
  · apply congrArg RatSqZero.mk
    refine Prod.ext (by change (0 : ℚ) = 0 + 0; ring) ?_
    change x.val.1 * y.val.1 = (x.val.1 * y.val.1 + x.val.1 * y.val.1) / 2
    ring

/-- Concrete non-degenerate joint-hypothesis witness for
`isTrussDerivation_iff_isRotaBaxterOp_symm`: on `RingTruss RatSqZero` (with nonzero multiplication
and absorber `0`), the bijection `(a, b) ↦ (a, 2b)` is a non-identity truss derivation whose
inverse `(a, b) ↦ (a, b/2)` is a non-constant, non-identity weight-`0` Rota--Baxter operator. -/
theorem exists_nontrivial_derivation_and_rbOp :
    ∃ (T : Type) (_ : Truss T) (e : T) (he : Truss.IsAbsorber e) (f : T ≃ T),
      (∃ x y : T, x * y ≠ e) ∧
      (∃ x : T, f x ≠ x) ∧
      (∃ x : T, f.symm x ≠ e) ∧
      (∃ x : T, f.symm x ≠ x) ∧
      IsTrussDerivation e he f ∧
      IsRotaBaxterOp e he f.symm := by
  refine ⟨RingTruss RatSqZero, inferInstance, RingTruss.ofRing 0,
    RingTruss.isAbsorber_zero RatSqZero, ratSqZeroDerivEquiv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨RingTruss.ofRing ⟨(1, 0)⟩, RingTruss.ofRing ⟨(1, 0)⟩, fun h ↦ ?_⟩
    have h2 : (1 : ℚ) * 1 = 0 := congrArg (fun u : RingTruss RatSqZero ↦ u.val.val.2) h
    norm_num at h2
  · refine ⟨RingTruss.ofRing ⟨(0, 1)⟩, fun h ↦ ?_⟩
    have h2 : (2 : ℚ) * 1 = 1 := congrArg (fun u : RingTruss RatSqZero ↦ u.val.val.2) h
    norm_num at h2
  · refine ⟨RingTruss.ofRing ⟨(0, 2)⟩, fun h ↦ ?_⟩
    have h2 : (2 : ℚ) / 2 = 0 := congrArg (fun u : RingTruss RatSqZero ↦ u.val.val.2) h
    norm_num at h2
  · refine ⟨RingTruss.ofRing ⟨(0, 2)⟩, fun h ↦ ?_⟩
    have h2 : (2 : ℚ) / 2 = 2 := congrArg (fun u : RingTruss RatSqZero ↦ u.val.val.2) h
    norm_num at h2
  · have hrb : IsRotaBaxterOp (RingTruss.ofRing (0 : RatSqZero))
        (RingTruss.isAbsorber_zero RatSqZero) ratSqZeroDerivEquiv.symm :=
      (isRingRotaBaxterOp_iff_ringTruss ratSqZeroRB).1 isRingRotaBaxterOp_ratSqZeroRB
    exact (isTrussDerivation_iff_isRotaBaxterOp_symm
      (RingTruss.isAbsorber_zero RatSqZero) ratSqZeroDerivEquiv).2 hrb
  · exact (isRingRotaBaxterOp_iff_ringTruss ratSqZeroRB).1 isRingRotaBaxterOp_ratSqZeroRB

/-- Concrete non-degenerate witness for `IsRingRotaBaxterOp`, `_root_.DendriformRing`, and
`IsDendriformTrussOps`: there exists a non-unital ring `A` with nonzero multiplication and a
non-zero, non-identity ring Rota--Baxter operator `R` whose induced `_root_.DendriformRing` and
`DendriformTruss` operations are non-degenerate (both `prec` and `succ` attain nonzero values). -/
theorem exists_nontrivial_ringRotaBaxterOp_and_dendriform :
    ∃ (A : Type) (_ : NonUnitalRing A) (R : A → A) (hR : IsRingRotaBaxterOp R),
      (∃ x y : A, x * y ≠ 0) ∧
      (∃ x : A, R x ≠ 0) ∧
      (∃ x : A, R x ≠ x) ∧
      (∃ x y : A, hR.toDendriformRing.prec x y ≠ 0 ∧ hR.toDendriformRing.succ x y ≠ 0) ∧
      let D := @DendriformRing.toDendriformTruss A hR.toDendriformRing
      IsDendriformTrussOps D.e D.prec D.succ ∧
      (∃ x y : AdditiveHeap A, D.prec x y ≠ D.e ∧ D.succ x y ≠ D.e) := by
  refine ⟨RatSqZero, inferInstance, ratSqZeroRB, isRingRotaBaxterOp_ratSqZeroRB,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨(1, 0)⟩, ⟨(1, 0)⟩, fun h ↦ ?_⟩
    have h2 : (1 : ℚ) * 1 = 0 := congrArg (fun u : RatSqZero ↦ u.val.2) h
    norm_num at h2
  · refine ⟨⟨(0, 2)⟩, fun h ↦ ?_⟩
    have h2 : (2 : ℚ) / 2 = 0 := congrArg (fun u : RatSqZero ↦ u.val.2) h
    norm_num at h2
  · refine ⟨⟨(0, 2)⟩, fun h ↦ ?_⟩
    have h2 : (2 : ℚ) / 2 = 2 := congrArg (fun u : RatSqZero ↦ u.val.2) h
    norm_num at h2
  · refine ⟨⟨(1, 0)⟩, ⟨(1, 0)⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · have h2 : (1 : ℚ) * 1 = 0 := congrArg (fun u : RatSqZero ↦ u.val.2) h
      norm_num at h2
    · have h2 : (1 : ℚ) * 1 = 0 := congrArg (fun u : RatSqZero ↦ u.val.2) h
      norm_num at h2
  · exact (@DendriformRing.toDendriformTruss RatSqZero
      isRingRotaBaxterOp_ratSqZeroRB.toDendriformRing).isDendriformTrussOps
  · refine ⟨AdditiveHeap.ofAdd ⟨(1, 0)⟩, AdditiveHeap.ofAdd ⟨(1, 0)⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · have h2 : (1 : ℚ) * 1 = 0 := congrArg (fun u : AdditiveHeap RatSqZero ↦ u.val.val.2) h
      norm_num at h2
    · have h2 : (1 : ℚ) * 1 = 0 := congrArg (fun u : AdditiveHeap RatSqZero ↦ u.val.val.2) h
      norm_num at h2

end NonDegenerateWitnesses

end Papers.arxiv_2504_19293
