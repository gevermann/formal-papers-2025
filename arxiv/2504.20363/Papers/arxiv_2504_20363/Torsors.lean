module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Langmead, "Discrete differential
   geometry in homotopy type theory", arXiv:2504.20363, https://arxiv.org/abs/2504.20363.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Homotopy.HomotopyLimit
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Torsor.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Path
public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree

import PaperLib.Topology.Homotopy.HomotopyPushoutSquare
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Equiv
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane
import TauCeti.Topology.Homotopy.Path

/-!
# Torsors, Eilenberg--Mac Lane Bundles, and Pathovers

This module formalizes Section 2 (`discrete_gauge_theory_torsors.tex`) and Proposition 6.1
(`discrete_gauge_theory_totals.tex`) of Greg Langmead, *Discrete differential geometry in
homotopy type theory* (`arXiv:2504.20363`), under standard Lean axioms.

## Main results

* **Right `G`-objects and `G`-torsors** (Section 2.1): `RightActionHom`, `shearMap`,
  `empty_shear_bijective_and_not_equiv_reg` (showing why inhabitation is required in
  Definition 2.1), repaired `IsRightTorsor` and `RightTorsor`, bridges `Torsor.ofIsRightTorsor`
  and `isRightTorsor_of_torsor`, `rightEquivMapEquivRightEquiv` (Lemma 2.2), `regAutMulEquiv`,
  `isRightTorsor_iff_nonempty_equiv_reg` (Lemma 2.3), and delooping / `K(G, 1)` results
  `rightTorsor_delooping` and `classifyingSpace_isEilenbergMacLaneSpaceOne` (Corollary 2.4).
* **Topological circle-torsors and evaluation homeomorphism** (Proposition 6.1):
  `TopCircleTorsor`, `instTopCircleTorsorCircle`, `TopCircleTorsor.ofHomeomorphCircle`,
  `CircleTorsorEquiv`, topological group isomorphism `autToCircle : CircleTorsorEquiv T T ≃ₜ*
  Circle`, and `evalHomeomorph (b : T) : CircleTorsorEquiv T T ≃ₜ T`.
* **Bundles of Eilenberg--Mac Lane spaces** (Section 2.2): `EMSpace`, `circleEMSpace`,
  `graphRealization`, `CellularEMBundle`, `CellularEMBundle.associatedAction`, and the cellular
  1-skeleton specialization `cellularEMBundle_factors_principal_iff_nullhomotopic` (while the
  unrestricted general-space Theorem 2.7, `emBundle_factors_principal_iff_nullhomotopic`, lives in
  `Papers.arxiv_2504_20363.EMBundles`), together with concrete orientable (trivial) and
  non-orientable (Möbius) circle-bundle witnesses over a loop.
* **Pathovers and transport in path families** (Section 2.3): type-theoretic `transport`,
  `PathOver`, `apd`, and `transport_path_family`, plus topological `pathFamilyTransport` with
  functoriality and homotopy-naturality lemmas matching `HomotopyPushout`.
-/

public section

noncomputable section

open scoped Topology Topology.Homotopy unitInterval

namespace Papers.arxiv_2504_20363

universe u v w z

/-! ### Right `G`-Objects, `G`-Torsors, and Delooping -/

section RightTorsors

/-- A right `G`-action on `X`, given as a group homomorphism `Gᵐᵒᵖ →* Equiv.Perm X`. -/
abbrev RightActionHom (G : Type u) [Group G] (X : Type v) :=
  Gᵐᵒᵖ →* Equiv.Perm X

/-- The unique right `G`-action on the empty type `PEmpty`. -/
def emptyAction (G : Type u) [Group G] : RightActionHom G PEmpty.{v + 1} where
  toFun _ := Equiv.refl PEmpty
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The regular right `G`-action on `G` given by right multiplication `x ↦ x * g`. -/
def regAction (G : Type u) [Group G] : RightActionHom G G where
  toFun a := Equiv.mulRight a.unop
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]

/-- Evaluation of the regular right action `regAction G`. -/
@[simp, grind =]
theorem regAction_apply (G : Type u) [Group G] (a : Gᵐᵒᵖ) (x : G) :
    regAction G a x = x * a.unop := by rfl

variable {G : Type u} [Group G] {X : Type v} {Y : Type w} {Z : Type z}

/-- The shear map `(x, g) ↦ (x, φ (op g) x)` associated to a right `G`-action `φ`. -/
def shearMap (φ : RightActionHom G X) : X × G → X × X :=
  fun p ↦ (p.1, φ (MulOpposite.op p.2) p.1)

/-- Unapplied definitional formula for `shearMap`. -/
theorem shearMap_def (φ : RightActionHom G X) :
    shearMap φ = fun p ↦ (p.1, φ (MulOpposite.op p.2) p.1) := by rfl

/-- Evaluation of `shearMap` on a pair `(x, g)`. -/
@[simp, grind =]
theorem shearMap_apply (φ : RightActionHom G X) (x : X) (g : G) :
    shearMap φ (x, g) = (x, φ (MulOpposite.op g) x) := by rfl

/-- A `G`-equivariant map between right `G`-objects `(X, φ)` and `(Y, ψ)`. -/
structure RightEquivMap (φ : RightActionHom G X) (ψ : RightActionHom G Y) where
  /-- The underlying function `X → Y`. -/
  toFun : X → Y
  /-- Equivariance with respect to the right `G`-actions. -/
  map_act' : ∀ (g : G) (x : X),
    toFun (φ (MulOpposite.op g) x) = ψ (MulOpposite.op g) (toFun x)

instance instFunLikeRightEquivMap (φ : RightActionHom G X) (ψ : RightActionHom G Y) :
    FunLike (RightEquivMap φ ψ) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace RightEquivMap

variable {φ : RightActionHom G X} {ψ : RightActionHom G Y} {χ : RightActionHom G Z}

/-- Extensionality for `G`-equivariant maps. -/
@[ext]
theorem ext {f g : RightEquivMap φ ψ} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Equivariance of a `RightEquivMap`. -/
@[simp]
theorem map_act (f : RightEquivMap φ ψ) (g : G) (x : X) :
    f (φ (MulOpposite.op g) x) = ψ (MulOpposite.op g) (f x) := f.map_act' g x

/-- The identity `G`-equivariant map. -/
def id (φ : RightActionHom G X) : RightEquivMap φ φ where
  toFun := _root_.id
  map_act' _ _ := rfl

/-- Evaluation of the identity `G`-equivariant map. -/
@[simp, grind =]
theorem id_apply (φ : RightActionHom G X) (x : X) : id φ x = x := by rfl

/-- Composition of `G`-equivariant maps. -/
def comp (g : RightEquivMap ψ χ) (f : RightEquivMap φ ψ) : RightEquivMap φ χ where
  toFun x := g (f x)
  map_act' a x := by rw [f.map_act, g.map_act]

/-- Evaluation of the composition of `G`-equivariant maps. -/
@[simp, grind =]
theorem comp_apply (g : RightEquivMap ψ χ) (f : RightEquivMap φ ψ) (x : X) :
    g.comp f x = g (f x) := by rfl

end RightEquivMap

/-- A `G`-equivariant equivalence between right `G`-objects `(X, φ)` and `(Y, ψ)`. -/
structure RightEquiv (φ : RightActionHom G X) (ψ : RightActionHom G Y) extends X ≃ Y where
  /-- Equivariance with respect to the right `G`-actions. -/
  map_act' : ∀ (g : G) (x : X),
    toFun (φ (MulOpposite.op g) x) = ψ (MulOpposite.op g) (toFun x)

instance instEquivLikeRightEquiv (φ : RightActionHom G X) (ψ : RightActionHom G Y) :
    EquivLike (RightEquiv φ ψ) X Y where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f g h₁ _ := by cases f; cases g; congr; exact Equiv.ext (congrFun h₁)

namespace RightEquiv

variable {φ : RightActionHom G X} {ψ : RightActionHom G Y} {χ : RightActionHom G Z}

/-- Extensionality for `G`-equivariant equivalences. -/
@[ext]
theorem ext {f g : RightEquiv φ ψ} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Evaluation of the underlying equivalence of a `RightEquiv`. -/
@[simp, grind =]
theorem toEquiv_apply (f : RightEquiv φ ψ) (x : X) : f.toEquiv x = f x := by rfl

/-- Equivariance of a `RightEquiv`. -/
@[simp]
theorem map_act (f : RightEquiv φ ψ) (g : G) (x : X) :
    f (φ (MulOpposite.op g) x) = ψ (MulOpposite.op g) (f x) := f.map_act' g x

/-- Forgetfulness from `RightEquiv` to `RightEquivMap`. -/
def toRightEquivMap (f : RightEquiv φ ψ) : RightEquivMap φ ψ where
  toFun := f
  map_act' := f.map_act'

/-- Evaluation of `toRightEquivMap`. -/
@[simp, grind =]
theorem toRightEquivMap_apply (f : RightEquiv φ ψ) (x : X) :
    f.toRightEquivMap x = f x := by rfl

/-- Reflexivity of `RightEquiv`. -/
def refl (φ : RightActionHom G X) : RightEquiv φ φ where
  toEquiv := Equiv.refl X
  map_act' _ _ := rfl

/-- Evaluation of `RightEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (φ : RightActionHom G X) (x : X) : refl φ x = x := by rfl

/-- Symmetry (inverse) of a `RightEquiv`. -/
def symm (f : RightEquiv φ ψ) : RightEquiv ψ φ where
  toEquiv := f.toEquiv.symm
  map_act' g y := by
    apply f.toEquiv.injective
    change f.toEquiv (f.toEquiv.symm (ψ (MulOpposite.op g) y)) =
      f.toEquiv (φ (MulOpposite.op g) (f.toEquiv.symm y))
    rw [f.toEquiv.apply_symm_apply, toEquiv_apply, f.map_act, ← toEquiv_apply,
      f.toEquiv.apply_symm_apply]

/-- Left inverse cancellation for `RightEquiv.symm`. -/
@[simp, grind =]
theorem symm_apply_apply (f : RightEquiv φ ψ) (x : X) : f.symm (f x) = x :=
  f.toEquiv.symm_apply_apply x

/-- Right inverse cancellation for `RightEquiv.symm`. -/
@[simp, grind =]
theorem apply_symm_apply (f : RightEquiv φ ψ) (y : Y) : f (f.symm y) = y :=
  f.toEquiv.apply_symm_apply y

/-- Involution law for `RightEquiv.symm`. -/
@[simp]
theorem symm_symm (f : RightEquiv φ ψ) : f.symm.symm = f := by ext x; rfl

/-- Transitivity (composition) of `RightEquiv`. -/
def trans (f : RightEquiv φ ψ) (g : RightEquiv ψ χ) : RightEquiv φ χ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_act' a x := by
    change g (f (φ (MulOpposite.op a) x)) = χ (MulOpposite.op a) (g (f x))
    rw [f.map_act, g.map_act]

/-- Evaluation of `RightEquiv.trans`. -/
@[simp, grind =]
theorem trans_apply (f : RightEquiv φ ψ) (g : RightEquiv ψ χ) (x : X) :
    f.trans g x = g (f x) := by rfl

instance instGroup (φ : RightActionHom G X) : Group (RightEquiv φ φ) where
  one := refl φ
  mul f g := g.trans f
  inv f := f.symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel f := by ext x; exact f.symm_apply_apply x

/-- Evaluation of the identity automorphism `1 : RightEquiv φ φ`. -/
@[simp, grind =]
theorem one_apply (x : X) : (1 : RightEquiv φ φ) x = x := by rfl

/-- Evaluation of the product `f * g : RightEquiv φ φ` (composition order `f ∘ g`). -/
@[simp, grind =]
theorem mul_apply (f g : RightEquiv φ φ) (x : X) : (f * g) x = f (g x) := by rfl

/-- Evaluation of the inverse `f⁻¹ : RightEquiv φ φ`. -/
@[simp, grind =]
theorem inv_apply (f : RightEquiv φ φ) (x : X) : f⁻¹ x = f.symm x := by rfl

end RightEquiv

/-- A right `G`-action `φ` on `X` is a right `G`-torsor when `X` is inhabited and the shear map
`shearMap φ : X × G → X × X` is bijective. -/
def IsRightTorsor (φ : RightActionHom G X) : Prop :=
  Nonempty X ∧ Function.Bijective (shearMap φ)

/-- Definitional unfolding of `IsRightTorsor`. -/
theorem isRightTorsor_def (φ : RightActionHom G X) :
    IsRightTorsor φ = (Nonempty X ∧ Function.Bijective (shearMap φ)) := by rfl

/-- Characterization of `IsRightTorsor` via inhabitation and shear-map bijectivity. -/
@[simp]
theorem isRightTorsor_iff (φ : RightActionHom G X) :
    IsRightTorsor φ ↔ Nonempty X ∧ Function.Bijective (shearMap φ) := Iff.rfl

/-- Every right `G`-torsor `(X, φ)` induces a canonical Mathlib `Torsor Gᵐᵒᵖ X` instance. -/
@[instance_reducible]
def Torsor.ofIsRightTorsor {φ : RightActionHom G X} (hφ : IsRightTorsor φ) : Torsor Gᵐᵒᵖ X :=
  let e : X × G ≃ X × X := Equiv.ofBijective (shearMap φ) hφ.2
  { smul := fun a x ↦ φ a x
    one_smul := fun x ↦ by change φ 1 x = x; simp
    mul_smul := fun a b x ↦ by change φ (a * b) x = φ a (φ b x); simp
    nonempty := hφ.1
    sdiv := fun x₁ x₂ ↦ MulOpposite.op (e.symm (x₂, x₁)).2
    sdiv_smul' := fun x₁ x₂ ↦ by
      change φ (MulOpposite.op (e.symm (x₂, x₁)).2) x₂ = x₁
      have h : shearMap φ (e.symm (x₂, x₁)) = (x₂, x₁) := e.apply_symm_apply (x₂, x₁)
      have h1 : (e.symm (x₂, x₁)).1 = x₂ := congrArg Prod.fst h
      have h2 : φ (MulOpposite.op (e.symm (x₂, x₁)).2) (e.symm (x₂, x₁)).1 = x₁ :=
        congrArg Prod.snd h
      simpa [h1] using h2
    smul_sdiv' := fun a p ↦ by
      change MulOpposite.op (e.symm (p, φ a p)).2 = a
      have h : e (p, a.unop) = (p, φ a p) := by simp [e]
      have h' : e.symm (p, φ a p) = (p, a.unop) := by
        rw [← h]; exact e.symm_apply_apply (p, a.unop)
      rw [h']
      exact MulOpposite.op_unop a }

/-- Scalar action of `Torsor.ofIsRightTorsor` agrees with `φ`. -/
@[simp]
theorem Torsor.ofIsRightTorsor_smul {φ : RightActionHom G X}
    (hφ : IsRightTorsor φ) (a : Gᵐᵒᵖ) (x : X) :
    let _ := Torsor.ofIsRightTorsor hφ
    a • x = φ a x := by rfl

/-- Every `G`-equivariant map between right `G`-torsors is bijective. -/
theorem rightEquivMap_bijective {φ : RightActionHom G X} {ψ : RightActionHom G Y}
    (hφ : IsRightTorsor φ) (hψ : IsRightTorsor ψ) (f : RightEquivMap φ ψ) :
    Function.Bijective f := by
  constructor
  · intro x₁ x₂ hfx
    obtain ⟨⟨x, g⟩, hxg⟩ := hφ.2.2 (x₁, x₂)
    simp only [shearMap_apply, Prod.mk.injEq] at hxg
    rcases hxg with ⟨rfl, rfl⟩
    have hsh : shearMap ψ (f x, g) = shearMap ψ (f x, 1) := by
      simp only [shearMap_apply, Prod.mk.injEq, true_and]
      rw [← f.map_act, hfx]
      simp
    have hg : g = 1 := congrArg Prod.snd (hψ.2.1 hsh)
    subst hg
    simp
  · intro y
    obtain ⟨x₀⟩ := hφ.1
    obtain ⟨⟨y', g⟩, hyg⟩ := hψ.2.2 (f x₀, y)
    simp only [shearMap_apply, Prod.mk.injEq] at hyg
    rcases hyg with ⟨rfl, rfl⟩
    exact ⟨φ (MulOpposite.op g) x₀, f.map_act g x₀⟩

/-- Natural equivalence between `G`-equivariant maps and `G`-equivariant equivalences of right
`G`-torsors. -/
def rightEquivMapEquivRightEquiv {φ : RightActionHom G X} {ψ : RightActionHom G Y}
    (hφ : IsRightTorsor φ) (hψ : IsRightTorsor ψ) :
    RightEquivMap φ ψ ≃ RightEquiv φ ψ where
  toFun f :=
    { toEquiv := Equiv.ofBijective f (rightEquivMap_bijective hφ hψ f)
      map_act' := f.map_act' }
  invFun e := e.toRightEquivMap
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl

/-- Evaluation of `rightEquivMapEquivRightEquiv`. -/
@[simp, grind =]
theorem rightEquivMapEquivRightEquiv_apply_apply {φ : RightActionHom G X}
    {ψ : RightActionHom G Y} (hφ : IsRightTorsor φ) (hψ : IsRightTorsor ψ)
    (f : RightEquivMap φ ψ) (x : X) :
    rightEquivMapEquivRightEquiv hφ hψ f x = f x := by rfl

/-- Inverse of `rightEquivMapEquivRightEquiv`. -/
@[simp, grind =]
theorem rightEquivMapEquivRightEquiv_symm_apply {φ : RightActionHom G X}
    {ψ : RightActionHom G Y} (hφ : IsRightTorsor φ) (hψ : IsRightTorsor ψ)
    (e : RightEquiv φ ψ) :
    (rightEquivMapEquivRightEquiv hφ hψ).symm e = e.toRightEquivMap := by rfl

end RightTorsors

section RightTorsorExplicit

/-- Counterexample showing that bijectivity of the shear map alone does not imply equivalence
with the regular right `G`-torsor: on `PEmpty`, the shear map is vacuously bijective, yet there is
no `G`-equivariant map from `regAction G` to `emptyAction G`. -/
theorem empty_shear_bijective_and_not_equiv_reg (G : Type u) [Group G] :
    Function.Bijective (shearMap (emptyAction.{u, v} G)) ∧
      IsEmpty (RightEquivMap (regAction G) (emptyAction.{u, v} G)) :=
  ⟨⟨fun p ↦ PEmpty.elim p.1, fun p ↦ PEmpty.elim p.1⟩, ⟨fun f ↦ PEmpty.elim (f 1)⟩⟩

/-- The regular right action `regAction G` makes `G` a right `G`-torsor. -/
theorem isRightTorsor_regAction (G : Type u) [Group G] : IsRightTorsor (regAction G) := by
  refine ⟨⟨1⟩, ?_, ?_⟩
  · intro ⟨x₁, g₁⟩ ⟨x₂, g₂⟩ h
    simp only [shearMap_apply, regAction_apply, MulOpposite.unop_op, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hg⟩
    exact Prod.ext rfl (mul_left_cancel hg)
  · intro ⟨x, y⟩
    refine ⟨(x, x⁻¹ * y), ?_⟩
    simp only [shearMap_apply, regAction_apply, MulOpposite.unop_op, mul_inv_cancel_left]

/-- The right `G`-action associated to a canonical Mathlib `Torsor Gᵐᵒᵖ X`. -/
def rightActionOfTorsor (G : Type u) (X : Type v) [Group G] [Torsor Gᵐᵒᵖ X] :
    RightActionHom G X :=
  Equiv.constSMulHom (G := Gᵐᵒᵖ) (P := X)

/-- Evaluation of `rightActionOfTorsor`. -/
@[simp, grind =]
theorem rightActionOfTorsor_apply (G : Type u) (X : Type v) [Group G] [Torsor Gᵐᵒᵖ X]
    (a : Gᵐᵒᵖ) (x : X) :
    rightActionOfTorsor G X a x = a • x := by rfl

/-- Every Mathlib `Torsor Gᵐᵒᵖ X` yields a right `G`-torsor in the sense of `IsRightTorsor`. -/
theorem isRightTorsor_of_torsor (G : Type u) (X : Type v) [Group G] [Torsor Gᵐᵒᵖ X] :
    IsRightTorsor (rightActionOfTorsor G X) := by
  refine ⟨_root_.Torsor.nonempty (G := Gᵐᵒᵖ) (P := X), ?_, ?_⟩
  · intro ⟨x₁, g₁⟩ ⟨x₂, g₂⟩ h
    simp only [shearMap_apply, rightActionOfTorsor_apply, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hg⟩
    exact Prod.ext rfl (MulOpposite.op_injective (smul_right_cancel x₁ hg))
  · intro ⟨x, y⟩
    refine ⟨(x, (y /ₛ x : Gᵐᵒᵖ).unop), ?_⟩
    simp [sdiv_smul]

/-- Group isomorphism between automorphisms of the regular right `G`-torsor and `G`, sending
`f ↦ f 1` with inverse `g ↦ (x ↦ g * x)`. -/
def regAutMulEquiv (G : Type u) [Group G] :
    RightEquiv (regAction G) (regAction G) ≃* G where
  toFun f := f 1
  invFun g := { toEquiv := Equiv.mulLeft g, map_act' := fun _ _ ↦ by simp [mul_assoc] }
  left_inv f := by
    ext x
    change f 1 * x = f x
    simpa [regAction_apply] using (f.map_act x 1).symm
  right_inv g := by change g * 1 = g; exact mul_one g
  map_mul' f₁ f₂ := by
    change f₁ (f₂ 1) = f₁ 1 * f₂ 1
    simpa [regAction_apply] using f₁.map_act (f₂ 1) 1

/-- Evaluation of `regAutMulEquiv`. -/
@[simp, grind =]
theorem regAutMulEquiv_apply (G : Type u) [Group G]
    (f : RightEquiv (regAction G) (regAction G)) :
    regAutMulEquiv G f = f 1 := by rfl

/-- Evaluation of the inverse of `regAutMulEquiv`. -/
@[simp, grind =]
theorem regAutMulEquiv_symm_apply (G : Type u) [Group G] (g x : G) :
    (regAutMulEquiv G).symm g x = g * x := by rfl

/-- A right `G`-object `(X, φ)` is a right `G`-torsor if and only if there merely exists a
`G`-equivariant equivalence `regAction G ≃_G φ`. -/
theorem isRightTorsor_iff_nonempty_equiv_reg {G : Type u} [Group G] {X : Type v}
    (φ : RightActionHom G X) :
    IsRightTorsor φ ↔ Nonempty (RightEquiv (regAction G) φ) := by
  constructor
  · intro hφ
    obtain ⟨x₀⟩ := hφ.1
    let f : RightEquivMap (regAction G) φ :=
      { toFun := fun g ↦ φ (MulOpposite.op g) x₀
        map_act' := fun g h ↦ by
          change φ (MulOpposite.op (h * g)) x₀ = φ (MulOpposite.op g) (φ (MulOpposite.op h) x₀)
          rw [MulOpposite.op_mul, map_mul]
          rfl }
    exact ⟨rightEquivMapEquivRightEquiv (isRightTorsor_regAction G) hφ f⟩
  · rintro ⟨e⟩
    refine ⟨⟨e 1⟩, ?_⟩
    have hcomp : shearMap φ =
        Prod.map e e ∘ shearMap (regAction G) ∘ Prod.map e.symm (@_root_.id G) := by
      funext ⟨x, g⟩
      simp only [Function.comp_apply, Prod.map_apply, _root_.id_eq, shearMap_apply,
        regAction_apply, MulOpposite.unop_op]
      have hact := e.map_act g (e.symm x)
      simp only [regAction_apply, MulOpposite.unop_op, RightEquiv.apply_symm_apply] at hact
      exact Prod.ext (e.apply_symm_apply x).symm hact.symm
    rw [hcomp]
    have h1 : Function.Bijective (Prod.map e e) :=
      Function.Bijective.prodMap e.toEquiv.bijective e.toEquiv.bijective
    have h2 : Function.Bijective (shearMap (regAction G)) := (isRightTorsor_regAction G).2
    have h3 : Function.Bijective (Prod.map e.symm (@_root_.id G)) :=
      Function.Bijective.prodMap e.symm.toEquiv.bijective (Function.bijective_id (α := G))
    exact h1.comp (h2.comp h3)

end RightTorsorExplicit

section RightTorsorDelooping

/-- A bundled right `G`-torsor, forming the objects of the delooping groupoid `BG`. -/
structure RightTorsor (G : Type u) [Group G] where
  /-- Underlying carrier type. -/
  carrier : Type v
  /-- Right `G`-action on `carrier`. -/
  action : RightActionHom G carrier
  /-- Proof that `action` makes `carrier` a right `G`-torsor. -/
  isRightTorsor : IsRightTorsor action

/-- The regular right `G`-torsor as an element of `RightTorsor G`. -/
def RightTorsor.reg (G : Type u) [Group G] : RightTorsor.{u, u} G where
  carrier := G
  action := regAction G
  isRightTorsor := isRightTorsor_regAction G

/-- The carrier of `RightTorsor.reg G` is `G`. -/
@[simp, grind =]
theorem RightTorsor.reg_carrier (G : Type u) [Group G] : (RightTorsor.reg G).carrier = G := by rfl

/-- Groupoid delooping property of right `G`-torsors: every torsor is merely equivalent to the
regular torsor, and the automorphism group of the regular torsor is isomorphic to `G`. -/
theorem rightTorsor_delooping (G : Type u) [Group G] :
    (∀ T : RightTorsor.{u, v} G, Nonempty (RightEquiv (regAction G) T.action)) ∧
      Nonempty (RightEquiv (regAction G) (regAction G) ≃* G) :=
  ⟨fun T ↦ (isRightTorsor_iff_nonempty_equiv_reg T.action).mp T.isRightTorsor,
    ⟨regAutMulEquiv G⟩⟩

/-- The classifying space `TauCeti.classifyingSpace G` is a topological Eilenberg--Mac Lane space
of type `K(G, 1)`. -/
theorem classifyingSpace_isEilenbergMacLaneSpaceOne (G : Type u) [Group G] :
    TauCeti.IsEilenbergMacLaneSpace G 1
      (TauCeti.classifyingSpace G) (TauCeti.classifyingSpaceBasepoint G) :=
  TauCeti.isEilenbergMacLaneSpace_one_iff.mpr
    (TauCeti.isEilenbergMacLaneSpaceOne_classifyingSpace G)

/-- The fundamental group of `TauCeti.classifyingSpace G` at its basepoint is isomorphic to `G`. -/
def classifyingSpaceLoopEquiv (G : Type u) [Group G] :
    FundamentalGroup (TauCeti.classifyingSpace G) (TauCeti.classifyingSpaceBasepoint G) ≃* G :=
  TauCeti.classifyingSpaceFundamentalGroupMulEquiv G

/-- Unfolding of `classifyingSpaceLoopEquiv`. -/
theorem classifyingSpaceLoopEquiv_def (G : Type u) [Group G] :
    classifyingSpaceLoopEquiv G = TauCeti.classifyingSpaceFundamentalGroupMulEquiv G := by rfl

end RightTorsorDelooping

/-! ### Topological Circle-Torsors and Evaluation Homeomorphism -/

section TopCircleTorsors

/-- A topological `Circle`-torsor: a space equipped with a `Circle`-torsor structure whose scalar
action and torsor division `(x, y) ↦ x /ₛ y` are jointly continuous. -/
class TopCircleTorsor (T : Type u) [TopologicalSpace T] extends
    Torsor Circle T, ContinuousSMul Circle T where
  /-- Continuity of the torsor division map `T × T → Circle`. -/
  continuous_sdiv : Continuous (fun p : T × T ↦ (p.1 /ₛ p.2 : Circle))

/-- The circle `Circle` itself is a canonical topological `Circle`-torsor. -/
instance instTopCircleTorsorCircle : TopCircleTorsor Circle where
  continuous_sdiv := continuous_div'

namespace TopCircleTorsor

/-- Transport the canonical topological `Circle`-torsor structure along a homeomorphism
`e : T ≃ₜ Circle`. -/
@[instance_reducible]
def ofHomeomorphCircle {T : Type u} [TopologicalSpace T] (e : T ≃ₜ Circle) :
    TopCircleTorsor T where
  smul z x := e.symm (z * e x)
  one_smul x := by change e.symm (1 * e x) = x; simp
  mul_smul z₁ z₂ x := by
    change e.symm (z₁ * z₂ * e x) = e.symm (z₁ * e (e.symm (z₂ * e x)))
    simp [mul_assoc]
  nonempty := ⟨e.symm 1⟩
  sdiv x y := e x / e y
  sdiv_smul' x y := by change e.symm (e x / e y * e y) = x; simp
  smul_sdiv' z x := by change e (e.symm (z * e x)) / e x = z; simp
  continuous_smul :=
    e.symm.continuous.comp (continuous_fst.mul (e.continuous.comp continuous_snd))
  continuous_sdiv :=
    (e.continuous.comp continuous_fst).div' (e.continuous.comp continuous_snd)

/-- Scalar action formula for `TopCircleTorsor.ofHomeomorphCircle`. -/
@[simp]
theorem ofHomeomorphCircle_smul {T : Type u} [TopologicalSpace T]
    (e : T ≃ₜ Circle) (z : Circle) (x : T) :
    let _ := TopCircleTorsor.ofHomeomorphCircle e
    z • x = e.symm (z * e x) := by rfl

/-- Torsor division formula for `TopCircleTorsor.ofHomeomorphCircle`. -/
@[simp]
theorem ofHomeomorphCircle_sdiv {T : Type u} [TopologicalSpace T]
    (e : T ≃ₜ Circle) (x y : T) :
    let _ := TopCircleTorsor.ofHomeomorphCircle e
    x /ₛ y = e x / e y := by rfl

end TopCircleTorsor

/-- A `Circle`-equivariant homeomorphism between topological `Circle`-torsors. -/
structure CircleTorsorEquiv (T₁ : Type u) (T₂ : Type v)
    [TopologicalSpace T₁] [TopologicalSpace T₂]
    [TopCircleTorsor T₁] [TopCircleTorsor T₂] extends T₁ ≃ₜ T₂ where
  /-- Equivariance with respect to the `Circle` action. -/
  map_smul' : ∀ (z : Circle) (x : T₁), toFun (z • x) = z • toFun x

instance instEquivLikeCircleTorsorEquiv {T₁ : Type u} {T₂ : Type v}
    [TopologicalSpace T₁] [TopologicalSpace T₂]
    [TopCircleTorsor T₁] [TopCircleTorsor T₂] :
    EquivLike (CircleTorsorEquiv T₁ T₂) T₁ T₂ where
  coe f := f.toHomeomorph
  inv f := f.toHomeomorph.symm
  left_inv f := f.toHomeomorph.left_inv
  right_inv f := f.toHomeomorph.right_inv
  coe_injective' f g h₁ _ := by cases f; cases g; congr; exact Homeomorph.ext (congrFun h₁)

namespace CircleTorsorEquiv

/-- The identity `CircleTorsorEquiv`. -/
def refl (T : Type u) [TopologicalSpace T] [TopCircleTorsor T] : CircleTorsorEquiv T T where
  toHomeomorph := Homeomorph.refl T
  map_smul' _ _ := rfl

end CircleTorsorEquiv

variable {T : Type u} {T₁ : Type u} {T₂ : Type v} {T₃ : Type w}
variable [TopologicalSpace T] [TopologicalSpace T₁] [TopologicalSpace T₂] [TopologicalSpace T₃]
variable [TopCircleTorsor T] [TopCircleTorsor T₁] [TopCircleTorsor T₂] [TopCircleTorsor T₃]

namespace CircleTorsorEquiv

/-- Extensionality for `CircleTorsorEquiv`. -/
@[ext]
theorem ext {f g : CircleTorsorEquiv T₁ T₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Evaluation of the underlying homeomorphism of a `CircleTorsorEquiv`. -/
@[simp, grind =]
theorem toHomeomorph_apply (f : CircleTorsorEquiv T₁ T₂) (x : T₁) :
    f.toHomeomorph x = f x := by rfl

/-- Equivariance of a `CircleTorsorEquiv`. -/
@[simp]
theorem map_smul (f : CircleTorsorEquiv T₁ T₂) (z : Circle) (x : T₁) :
    f (z • x) = z • f x := f.map_smul' z x

/-- Preservation of torsor division by a `CircleTorsorEquiv`. -/
@[simp]
theorem map_sdiv (f : CircleTorsorEquiv T₁ T₂) (x y : T₁) : f x /ₛ f y = x /ₛ y := by
  have h : f x = (x /ₛ y) • f y := by rw [← f.map_smul, sdiv_smul]
  rw [h, smul_sdiv]

/-- Continuity of a `CircleTorsorEquiv`. -/
theorem continuous (f : CircleTorsorEquiv T₁ T₂) : Continuous f := f.toHomeomorph.continuous

/-- Evaluation of `CircleTorsorEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (x : T) : refl T x = x := by rfl

/-- Inverse of a `CircleTorsorEquiv`. -/
def symm (f : CircleTorsorEquiv T₁ T₂) : CircleTorsorEquiv T₂ T₁ where
  toHomeomorph := f.toHomeomorph.symm
  map_smul' z y := by
    apply f.toHomeomorph.injective
    change f.toHomeomorph (f.toHomeomorph.symm (z • y)) =
      f.toHomeomorph (z • f.toHomeomorph.symm y)
    rw [f.toHomeomorph.apply_symm_apply, toHomeomorph_apply, f.map_smul, ← toHomeomorph_apply,
      f.toHomeomorph.apply_symm_apply]

/-- Left inverse cancellation for `CircleTorsorEquiv.symm`. -/
@[simp, grind =]
theorem symm_apply_apply (f : CircleTorsorEquiv T₁ T₂) (x : T₁) : f.symm (f x) = x :=
  f.toHomeomorph.symm_apply_apply x

/-- Right inverse cancellation for `CircleTorsorEquiv.symm`. -/
@[simp, grind =]
theorem apply_symm_apply (f : CircleTorsorEquiv T₁ T₂) (y : T₂) : f (f.symm y) = y :=
  f.toHomeomorph.apply_symm_apply y

/-- Involution law for `CircleTorsorEquiv.symm`. -/
@[simp]
theorem symm_symm (f : CircleTorsorEquiv T₁ T₂) : f.symm.symm = f := by ext x; rfl

/-- Composition of `CircleTorsorEquiv`. -/
def trans (f : CircleTorsorEquiv T₁ T₂) (g : CircleTorsorEquiv T₂ T₃) :
    CircleTorsorEquiv T₁ T₃ where
  toHomeomorph := f.toHomeomorph.trans g.toHomeomorph
  map_smul' z x := by change g (f (z • x)) = z • g (f x); rw [f.map_smul, g.map_smul]

/-- Evaluation of `CircleTorsorEquiv.trans`. -/
@[simp, grind =]
theorem trans_apply (f : CircleTorsorEquiv T₁ T₂) (g : CircleTorsorEquiv T₂ T₃) (x : T₁) :
    f.trans g x = g (f x) := by rfl

/-- Every automorphism of a topological `Circle`-torsor acts as translation by `f b /ₛ b`. -/
theorem apply_eq_sdiv_smul (f : CircleTorsorEquiv T T) (b x : T) : f x = (f b /ₛ b) • x := by
  calc f x = f ((x /ₛ b) • b) := by rw [sdiv_smul]
    _ = (x /ₛ b) • f b := f.map_smul (x /ₛ b) b
    _ = (x /ₛ b) • ((f b /ₛ b) • b) := by rw [sdiv_smul]
    _ = ((x /ₛ b) * (f b /ₛ b)) • b := by rw [mul_smul]
    _ = ((f b /ₛ b) * (x /ₛ b)) • b := by rw [mul_comm]
    _ = (f b /ₛ b) • ((x /ₛ b) • b) := by rw [mul_smul]
    _ = (f b /ₛ b) • x := by rw [sdiv_smul]

/-- The rotation element `f x /ₛ x` of a circle-torsor automorphism is independent of `x`. -/
theorem sdiv_self_eq (f : CircleTorsorEquiv T T) (x y : T) : f x /ₛ x = f y /ₛ y := by
  rw [f.apply_eq_sdiv_smul y x, smul_sdiv]

instance instCommGroup : CommGroup (CircleTorsorEquiv T T) where
  one := refl T
  mul f g := g.trans f
  inv f := f.symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel f := by ext x; exact f.symm_apply_apply x
  mul_comm f g := by
    ext x
    obtain ⟨b⟩ := _root_.Torsor.nonempty (G := Circle) (P := T)
    change f (g x) = g (f x)
    rw [f.apply_eq_sdiv_smul b (g x), g.apply_eq_sdiv_smul b x,
      g.apply_eq_sdiv_smul b (f x), f.apply_eq_sdiv_smul b x,
      ← mul_smul, ← mul_smul, mul_comm]

/-- Evaluation of the identity automorphism `1 : CircleTorsorEquiv T T`. -/
@[simp, grind =]
theorem one_apply (x : T) : (1 : CircleTorsorEquiv T T) x = x := by rfl

/-- Evaluation of the product `f * g : CircleTorsorEquiv T T` (composition order `f ∘ g`). -/
@[simp, grind =]
theorem mul_apply (f g : CircleTorsorEquiv T T) (x : T) : (f * g) x = f (g x) := by rfl

/-- Evaluation of the inverse `f⁻¹ : CircleTorsorEquiv T T`. -/
@[simp, grind =]
theorem inv_apply (f : CircleTorsorEquiv T T) (x : T) : f⁻¹ x = f.symm x := by rfl

end CircleTorsorEquiv

/-- Algebraic group isomorphism `CircleTorsorEquiv T T ≃* Circle` sending `f ↦ f b /ₛ b`. -/
def autToCircleEquiv : CircleTorsorEquiv T T ≃* Circle where
  toFun f :=
    let b := (_root_.Torsor.nonempty (G := Circle) (P := T)).some
    f b /ₛ b
  invFun z :=
    { toFun := fun x ↦ z • x
      invFun := fun x ↦ z⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul z x
      right_inv := fun x ↦ smul_inv_smul z x
      continuous_toFun := continuous_const_smul z
      continuous_invFun := continuous_const_smul z⁻¹
      map_smul' := fun w x ↦ by rw [← mul_smul, mul_comm z w, mul_smul] }
  left_inv f := by ext x; exact (f.apply_eq_sdiv_smul _ x).symm
  right_inv z := smul_sdiv z _
  map_mul' f g := by
    let b := (_root_.Torsor.nonempty (G := Circle) (P := T)).some
    change f (g b) /ₛ b = (f b /ₛ b) * (g b /ₛ b)
    rw [f.apply_eq_sdiv_smul b (g b), smul_sdiv_assoc]

/-- Evaluation of `autToCircleEquiv` at any basepoint `x : T`. -/
theorem autToCircleEquiv_apply (f : CircleTorsorEquiv T T) (x : T) :
    autToCircleEquiv f = f x /ₛ x := f.sdiv_self_eq _ x

/-- Evaluation of `autToCircleEquiv.symm`. -/
@[simp, grind =]
theorem autToCircleEquiv_symm_apply (z : Circle) (x : T) :
    autToCircleEquiv.symm z x = z • x := by rfl

instance instTopologicalSpaceCircleTorsorAut : TopologicalSpace (CircleTorsorEquiv T T) :=
  TopologicalSpace.induced autToCircleEquiv inferInstance

instance instIsTopologicalGroupCircleTorsorAut : IsTopologicalGroup (CircleTorsorEquiv T T) :=
  isTopologicalGroup_induced (autToCircleEquiv (T := T))

/-- Topological group isomorphism `CircleTorsorEquiv T T ≃ₜ* Circle`. -/
def autToCircle : CircleTorsorEquiv T T ≃ₜ* Circle where
  toMulEquiv := autToCircleEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun :=
    continuous_induced_rng.mpr (by
      have h : (⇑(autToCircleEquiv (T := T)) ∘ (autToCircleEquiv (T := T)).invFun) = id :=
        funext (autToCircleEquiv (T := T)).right_inv
      rw [h]
      exact continuous_id)

/-- Evaluation of `autToCircle` at any basepoint `x : T`. -/
theorem autToCircle_apply (f : CircleTorsorEquiv T T) (x : T) :
    autToCircle f = f x /ₛ x := autToCircleEquiv_apply f x

/-- Evaluation of `autToCircle.symm`. -/
@[simp, grind =]
theorem autToCircle_symm_apply (z : Circle) (x : T) :
    autToCircle.symm z x = z • x := by rfl

/-- Evaluation at a basepoint `b : T` defines a homeomorphism `CircleTorsorEquiv T T ≃ₜ T`. -/
def evalHomeomorph (b : T) : CircleTorsorEquiv T T ≃ₜ T where
  toFun f := f b
  invFun y := autToCircle.symm (y /ₛ b)
  left_inv f := by ext x; change (f b /ₛ b) • x = f x; exact (f.apply_eq_sdiv_smul b x).symm
  right_inv y := by change (y /ₛ b) • b = y; exact sdiv_smul y b
  continuous_toFun := by
    have h : (fun f : CircleTorsorEquiv T T ↦ f b) =
        (fun z : Circle ↦ z • b) ∘ autToCircle := by
      funext f
      simp only [Function.comp_apply, autToCircle_apply f b, sdiv_smul]
    rw [h]
    exact (continuous_smul.comp (continuous_id.prodMk continuous_const)).comp
      autToCircle.continuous
  continuous_invFun :=
    autToCircle.symm.continuous.comp
      (TopCircleTorsor.continuous_sdiv.comp (continuous_id.prodMk continuous_const))

/-- Evaluation of `evalHomeomorph b`. -/
@[simp, grind =]
theorem evalHomeomorph_apply (b : T) (f : CircleTorsorEquiv T T) :
    evalHomeomorph b f = f b := by rfl

/-- Evaluation of the inverse of `evalHomeomorph b`. -/
@[simp, grind =]
theorem evalHomeomorph_symm_apply (b y x : T) :
    (evalHomeomorph b).symm y x = (y /ₛ b) • x := by rfl

/-- Applying `autToCircle` to `(evalHomeomorph b).symm y` recovers `y /ₛ b`. -/
@[simp, grind =]
theorem autToCircle_evalHomeomorph_symm (b y : T) :
    autToCircle ((evalHomeomorph b).symm y) = y /ₛ b := by
  rw [autToCircle_apply _ b, evalHomeomorph_symm_apply, smul_sdiv]

/-- Evaluating the identity automorphism at `b` returns `b`. -/
theorem evalHomeomorph_one (b : T) : evalHomeomorph b 1 = b := by rfl

end TopCircleTorsors

/-! ### Pathovers and Topological Path-Family Transport -/

section Pathovers

variable {A : Type u} {B : Type v}

/-- Type-theoretic transport along an equality `p : a = b` in a family `P : A → Sort v`. -/
def transport (P : A → Sort v) {a b : A} (p : a = b) (u : P a) : P b := p ▸ u

/-- Transport along reflexivity is the identity. -/
@[simp, grind =]
theorem transport_refl (P : A → Sort v) {a : A} (u : P a) : transport P rfl u = u := by rfl

/-- Functoriality of `transport` along equality transitivity. -/
theorem transport_trans (P : A → Sort v) {a b c : A} (p : a = b) (q : b = c) (u : P a) :
    transport P (p.trans q) u = transport P q (transport P p u) := by cases p; cases q; rfl

/-- A pathover between `u : P a` and `v : P b` lying over `p : a = b`. -/
def PathOver (P : A → Sort v) {a b : A} (p : a = b) (u : P a) (v : P b) : Prop :=
  transport P p u = v

/-- Definitional unfolding of `PathOver`. -/
theorem pathOver_def (P : A → Sort v) {a b : A} (p : a = b) (u : P a) (v : P b) :
    PathOver P p u v = (transport P p u = v) := by rfl

/-- Characterization of `PathOver` as equality after transport. -/
@[simp]
theorem pathOver_iff (P : A → Sort v) {a b : A} (p : a = b) (u : P a) (v : P b) :
    PathOver P p u v ↔ transport P p u = v := Iff.rfl

/-- Equality in a dependent pair type `Sigma P` is equivalent to a base equality together with a
pathover in the fiber. -/
theorem sigma_eq_iff_exists_pathOver {P : A → Type v} (x y : Sigma P) :
    x = y ↔ ∃ p : x.1 = y.1, PathOver P p x.2 y.2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rcases x with ⟨a, u⟩; rcases y with ⟨b, v⟩
    rintro ⟨p, h⟩
    dsimp at p h
    subst p
    cases h
    rfl

/-- Dependent action on paths: any dependent section `X` induces a pathover over `p : a = b`. -/
theorem apd {P : A → Sort v} (X : ∀ a : A, P a) {a b : A} (p : a = b) :
    PathOver P p (X a) (X b) := by cases p; rfl

/-- Transport in a family of paths `x ↦ (φ x = ψ x)` along `p : a = a'` is given by conjugation
`φ(p)⁻¹ · q · ψ(p)`. -/
theorem transport_path_family (φ ψ : A → B) {a a' : A} (p : a = a') (q : φ a = ψ a) :
    transport (fun x ↦ φ x = ψ x) p q =
      (congrArg φ p).symm.trans (q.trans (congrArg ψ p)) := by cases p; rfl

variable [TopologicalSpace A] [TopologicalSpace B]

/-- Topological transport in a path family `x ↦ Path (φ x) (ψ x)` along a continuous path
`p : Path a a'`. -/
def pathFamilyTransport (φ ψ : C(A, B)) {a a' : A} (p : Path a a') (q : Path (φ a) (ψ a)) :
    Path (φ a') (ψ a') :=
  ((p.map φ.continuous).symm.trans q).trans (p.map ψ.continuous)

/-- Unapplied formula for `pathFamilyTransport`. -/
theorem pathFamilyTransport_def (φ ψ : C(A, B)) {a a' : A} (p : Path a a')
    (q : Path (φ a) (ψ a)) :
    pathFamilyTransport φ ψ p q =
      ((p.map φ.continuous).symm.trans q).trans (p.map ψ.continuous) := by rfl

/-- Transport along a constant path is homotopic rel endpoints to the original path. -/
theorem pathFamilyTransport_refl (φ ψ : C(A, B)) {a : A} (q : Path (φ a) (ψ a)) :
    (pathFamilyTransport φ ψ (Path.refl a) q).Homotopic q := by
  rw [pathFamilyTransport_def]
  have hφ : ((Path.refl a).map φ.continuous).symm = Path.refl (φ a) := by ext t; rfl
  have hψ : (Path.refl a).map ψ.continuous = Path.refl (ψ a) := by ext t; rfl
  rw [hφ, hψ]
  exact ((Path.Homotopic.refl_trans q).hcomp (.refl _)).trans (Path.Homotopic.trans_refl q)

private lemma path_symm_trans_homotopic {x y z : B} (r₁ : Path x y) (r₂ : Path y z) :
    (r₁.trans r₂).symm.Homotopic (r₂.symm.trans r₁.symm) := by
  have hcancel : ((r₁.trans r₂).trans (r₂.symm.trans r₁.symm)).Homotopic (Path.refl x) :=
    (Path.Homotopic.trans_assoc r₁ r₂ _).trans <|
      ((Path.Homotopic.refl r₁).hcomp <|
        (Path.Homotopic.trans_assoc r₂ r₂.symm r₁.symm).symm.trans <|
          ((Path.Homotopic.trans_symm r₂).hcomp (.refl r₁.symm)).trans
            (Path.Homotopic.refl_trans r₁.symm)).trans (Path.Homotopic.trans_symm r₁)
  have hL : (r₁.trans r₂).symm.Homotopic
      ((r₁.trans r₂).symm.trans ((r₁.trans r₂).trans (r₂.symm.trans r₁.symm))) :=
    (Path.Homotopic.trans_refl _).symm.trans ((Path.Homotopic.refl _).hcomp hcancel.symm)
  exact hL.trans <| (Path.Homotopic.trans_assoc _ _ _).symm.trans <|
    ((Path.Homotopic.symm_trans _).hcomp (.refl _)).trans (Path.Homotopic.refl_trans _)

/-- Functoriality of `pathFamilyTransport` along path concatenation up to homotopy rel endpoints. -/
theorem pathFamilyTransport_trans (φ ψ : C(A, B)) {a b c : A}
    (p₁ : Path a b) (p₂ : Path b c) (q : Path (φ a) (ψ a)) :
    (pathFamilyTransport φ ψ (p₁.trans p₂) q).Homotopic
      (pathFamilyTransport φ ψ p₂ (pathFamilyTransport φ ψ p₁ q)) := by
  rw [pathFamilyTransport_def, pathFamilyTransport_def, pathFamilyTransport_def,
    Path.map_trans, Path.map_trans]
  let r₁ := (p₁.map φ.continuous).symm
  let r₂ := (p₂.map φ.continuous).symm
  let s₁ := p₁.map ψ.continuous
  let s₂ := p₂.map ψ.continuous
  have h0 : ((((p₁.map φ.continuous).trans (p₂.map φ.continuous)).symm.trans q).trans
      (s₁.trans s₂)).Homotopic (((r₂.trans r₁).trans q).trans (s₁.trans s₂)) :=
    ((path_symm_trans_homotopic _ _).hcomp (.refl q)).hcomp (.refl _)
  have h1 : (((r₂.trans r₁).trans q).trans (s₁.trans s₂)).Homotopic
      ((r₂.trans (r₁.trans q)).trans (s₁.trans s₂)) :=
    (Path.Homotopic.trans_assoc r₂ r₁ q).hcomp (.refl _)
  have h2 : ((r₂.trans (r₁.trans q)).trans (s₁.trans s₂)).Homotopic
      (((r₂.trans (r₁.trans q)).trans s₁).trans s₂) :=
    (Path.Homotopic.trans_assoc _ s₁ s₂).symm
  have h3 : (((r₂.trans (r₁.trans q)).trans s₁).trans s₂).Homotopic
      ((r₂.trans ((r₁.trans q).trans s₁)).trans s₂) :=
    (Path.Homotopic.trans_assoc r₂ (r₁.trans q) s₁).hcomp (.refl s₂)
  exact ((h0.trans h1).trans h2).trans h3

/-- Congruence of `pathFamilyTransport` under path homotopies rel endpoints. -/
theorem pathFamilyTransport_congr (φ ψ : C(A, B)) {a a' : A} {p₁ p₂ : Path a a'}
    {q₁ q₂ : Path (φ a) (ψ a)} (hp : p₁.Homotopic p₂) (hq : q₁.Homotopic q₂) :
    (pathFamilyTransport φ ψ p₁ q₁).Homotopic (pathFamilyTransport φ ψ p₂ q₂) := by
  rw [pathFamilyTransport_def, pathFamilyTransport_def]
  exact (((hp.map φ).symm₂).hcomp hq).hcomp (hp.map ψ)

/-- Reassociation of `pathFamilyTransport` matching the inverted-edge square criterion on
`HomotopyPushout`. -/
theorem pathFamilyTransport_homotopic_symm_trans_right (φ ψ : C(A, B)) {a a' : A}
    (p : Path a a') (q : Path (φ a) (ψ a)) :
    (pathFamilyTransport φ ψ p q).Homotopic
      ((p.map φ.continuous).symm.trans (q.trans (p.map ψ.continuous))) := by
  rw [pathFamilyTransport_def]
  exact Path.Homotopic.trans_assoc _ _ _

private lemma lPath_homotopic_unitSquare :
    let e0 : Path ((0 : I), (0 : I)) (1, 0) :=
      ⟨⟨fun t ↦ (t, 0), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
    let e1 : Path ((1 : I), (0 : I)) (1, 1) :=
      ⟨⟨fun t ↦ (1, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
    let f0 : Path ((0 : I), (0 : I)) (0, 1) :=
      ⟨⟨fun t ↦ (0, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
    let f1 : Path ((0 : I), (1 : I)) (1, 1) :=
      ⟨⟨fun t ↦ (t, 1), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
    (e0.trans e1).Homotopic (f0.trans f1) := by
  intro e0 e1 f0 f1
  let L₁ := e0.trans e1
  let L₂ := f0.trans f1
  refine ⟨{
    toFun := fun p ↦
      (⟨(1 - (p.1 : ℝ)) * (L₁ p.2).1 + (p.1 : ℝ) * (L₂ p.2).1,
        ⟨by nlinarith [p.1.2.1, p.1.2.2, (L₁ p.2).1.2.1, (L₂ p.2).1.2.1],
         by nlinarith [p.1.2.1, p.1.2.2, (L₁ p.2).1.2.2, (L₂ p.2).1.2.2]⟩⟩,
       ⟨(1 - (p.1 : ℝ)) * (L₁ p.2).2 + (p.1 : ℝ) * (L₂ p.2).2,
        ⟨by nlinarith [p.1.2.1, p.1.2.2, (L₁ p.2).2.2.1, (L₂ p.2).2.2.1],
         by nlinarith [p.1.2.1, p.1.2.2, (L₁ p.2).2.2.2, (L₂ p.2).2.2.2]⟩⟩)
    continuous_toFun := by
      have hc1 : Continuous fun p : I × I ↦ (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hL1 : Continuous fun p : I × I ↦ L₁ p.2 := L₁.continuous.comp continuous_snd
      have hL2 : Continuous fun p : I × I ↦ L₂ p.2 := L₂.continuous.comp continuous_snd
      refine Continuous.prodMk ?_ ?_
      · exact Continuous.subtype_mk (((continuous_const.sub hc1).mul
            (continuous_subtype_val.comp (continuous_fst.comp hL1))).add
          (hc1.mul (continuous_subtype_val.comp (continuous_fst.comp hL2)))) _
      · exact Continuous.subtype_mk (((continuous_const.sub hc1).mul
            (continuous_subtype_val.comp (continuous_snd.comp hL1))).add
          (hc1.mul (continuous_subtype_val.comp (continuous_snd.comp hL2)))) _
    map_zero_left := fun t ↦ by ext <;> simp [L₁, L₂]
    map_one_left := fun t ↦ by ext <;> simp [L₁, L₂]
    prop' := fun s t ht ↦ by
      rcases ht with rfl | rfl
      · have h1 : L₁ 0 = (0, 0) := L₁.source
        have h2 : L₂ 0 = (0, 0) := L₂.source
        ext <;> simp [h1, h2]
      · have h1 : L₁ 1 = (1, 1) := L₁.target
        have h2 : L₂ 1 = (1, 1) := L₂.target
        ext <;> simp [h1, h2] }⟩

/-- Naturality square of a homotopy `H : φ.Homotopy ψ` along a path `p : Path a a'`. -/
theorem homotopy_evalAt_trans_homotopic {φ ψ : C(A, B)} (H : φ.Homotopy ψ)
    {a a' : A} (p : Path a a') :
    ((H.evalAt a).trans (p.map ψ.continuous)).Homotopic
      ((p.map φ.continuous).trans (H.evalAt a')) := by
  let S : C(I × I, B) :=
    ⟨fun q ↦ H (q.1, p q.2),
      H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
  have h0 : φ a = S (0, 0) := by simp [S]
  have h1 : ψ a' = S (1, 1) := by simp [S]
  have hsq := (lPath_homotopic_unitSquare.map S).pathCast h0 h1
  have hL : ((Path.trans
      (⟨⟨fun t ↦ (t, 0), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩ :
        Path ((0 : I), (0 : I)) (1, 0))
      (⟨⟨fun t ↦ (1, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩ :
        Path ((1 : I), (0 : I)) (1, 1))).map S.continuous).cast h0 h1 =
      (H.evalAt a).trans (p.map ψ.continuous) := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;> simp [S]
  have hR : ((Path.trans
      (⟨⟨fun t ↦ (0, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩ :
        Path ((0 : I), (0 : I)) (0, 1))
      (⟨⟨fun t ↦ (t, 1), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩ :
        Path ((0 : I), (1 : I)) (1, 1))).map S.continuous).cast h0 h1 =
      (p.map φ.continuous).trans (H.evalAt a') := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;> simp [S]
  simpa only [hL, hR] using hsq

/-- Topological dependent action on paths for a homotopy `H : φ.Homotopy ψ`: transporting
`H.evalAt a` along `p : Path a a'` yields a path homotopic to `H.evalAt a'`. -/
theorem pathFamilyTransport_evalAt_homotopic {φ ψ : C(A, B)} (H : φ.Homotopy ψ)
    {a a' : A} (p : Path a a') :
    (pathFamilyTransport φ ψ p (H.evalAt a)).Homotopic (H.evalAt a') := by
  have h1 := pathFamilyTransport_homotopic_symm_trans_right φ ψ p (H.evalAt a)
  have h2 := (Path.Homotopic.refl (p.map φ.continuous).symm).hcomp
    (homotopy_evalAt_trans_homotopic H p)
  have h3 : ((p.map φ.continuous).symm.trans
      ((p.map φ.continuous).trans (H.evalAt a'))).Homotopic (H.evalAt a') :=
    ((Path.Homotopic.trans_assoc _ _ _).symm.trans
      ((Path.Homotopic.symm_trans (p.map φ.continuous)).hcomp (.refl _))).trans
      (Path.Homotopic.refl_trans _)
  exact (h1.trans h2).trans h3

end Pathovers

/-! ### Bundles of Eilenberg--Mac Lane Spaces over Graphs -/

section EMBundles

/-- A based Eilenberg--Mac Lane space of type `K(G, n)`. -/
structure EMSpace (G : Type u) [Group G] (n : ℕ) [NeZero n] where
  /-- Underlying topological carrier space. -/
  carrier : Type v
  /-- Topology on `carrier`. -/
  top : TopologicalSpace carrier
  /-- Distinguished basepoint. -/
  base : carrier
  /-- Witness that `(carrier, base)` is an Eilenberg--Mac Lane space `K(G, n)`. -/
  isEM : @TauCeti.IsEilenbergMacLaneSpace G _ n _ carrier top base

instance instTopologicalSpaceEMSpace {G : Type u} [Group G] {n : ℕ} [NeZero n]
    (E : EMSpace.{u, v} G n) : TopologicalSpace E.carrier := E.top

/-- The unit circle `Circle` with basepoint `1` is an Eilenberg--Mac Lane space `K(ℤ, 1)`. -/
def circleEMSpace : EMSpace.{0, 0} (Multiplicative ℤ) 1 where
  carrier := Circle
  top := inferInstance
  base := 1
  isEM :=
    (TauCeti.isEilenbergMacLaneSpace_one_iff.mpr
      (AddCircle.isEilenbergMacLaneSpaceOne 1 one_ne_zero 0)).of_homotopyEquiv
      (AddCircle.homeomorphCircle one_ne_zero).toHomotopyEquiv 1

/-- Carrier of `circleEMSpace` is `Circle`. -/
@[simp, grind =]
theorem circleEMSpace_carrier : circleEMSpace.carrier = Circle := by rfl

/-- Endpoint attachment map `E × Bool → V` sending `(e, false) ↦ src e` and `(e, true) ↦ dst e`. -/
def graphAttachMap {V : Type u} {E : Type v}
    [TopologicalSpace V] [TopologicalSpace E] [DiscreteTopology E]
    (src dst : E → V) : C(E × Bool, V) where
  toFun p := cond p.2 (dst p.1) (src p.1)
  continuous_toFun := continuous_of_discreteTopology

/-- Evaluation of `graphAttachMap`. -/
@[simp, grind =]
theorem graphAttachMap_apply {V : Type u} {E : Type v}
    [TopologicalSpace V] [TopologicalSpace E] [DiscreteTopology E]
    (src dst : E → V) (e : E) (b : Bool) :
    graphAttachMap src dst (e, b) = cond b (dst e) (src e) := by rfl

/-- Projection map `E × Bool → E` collapsing the boundary of each edge to its midpoint. -/
def graphProjMap (E : Type v) [TopologicalSpace E] : C(E × Bool, E) where
  toFun := Prod.fst
  continuous_toFun := continuous_fst

/-- Evaluation of `graphProjMap`. -/
@[simp, grind =]
theorem graphProjMap_apply (E : Type v) [TopologicalSpace E] (e : E) (b : Bool) :
    graphProjMap E (e, b) = e := by rfl

/-- The 1-skeleton realization of a discrete graph `(V, E, src, dst)` as the homotopy pushout of
`V ← E × Bool → E`. -/
abbrev graphRealization {V : Type u} {E : Type v}
    [TopologicalSpace V] [TopologicalSpace E] [DiscreteTopology E]
    (src dst : E → V) : Type (max u v) :=
  HomotopyPushout (graphAttachMap src dst) (graphProjMap E)

/-- A cellular `K(G, n)`-bundle over a discrete graph `(V, E, src, dst)` assigns a `K(G, n)` fiber
to each vertex and an induced `πₙ`-isomorphism to each directed edge. -/
structure CellularEMBundle (G : Type w) [Group G] (n : ℕ) [NeZero n]
    {V : Type u} {E : Type v} (src dst : E → V) where
  /-- Eilenberg--Mac Lane space fiber over each vertex. -/
  fiber : V → EMSpace.{w, z} G n
  /-- Induced `πₙ`-isomorphism along each edge from `src e` to `dst e`. -/
  transition : ∀ e : E,
    π_ n (fiber (src e)).carrier (fiber (src e)).base ≃*
      π_ n (fiber (dst e)).carrier (fiber (dst e)).base

namespace CellularEMBundle

variable {G : Type w} [Group G] {n : ℕ} [NeZero n] {V : Type u} {E : Type v} {src dst : E → V}

/-- Reference identification `πₙ(F_v) ≃* G` chosen at each vertex `v`. -/
def vertexRef (B : CellularEMBundle G n src dst) (v : V) :
    π_ n (B.fiber v).carrier (B.fiber v).base ≃* G :=
  (B.fiber v).isEM.nonempty_homotopyGroupMulEquiv.some

/-- Edge monodromy automorphism in `MulAut G` relative to the vertex reference identifications. -/
def edgeMonodromy (B : CellularEMBundle G n src dst) (e : E) : MulAut G :=
  (B.vertexRef (src e)).symm.trans ((B.transition e).trans (B.vertexRef (dst e)))

/-- Evaluation of `edgeMonodromy`. -/
@[simp, grind =]
theorem edgeMonodromy_apply (B : CellularEMBundle G n src dst) (e : E) (g : G) :
    B.edgeMonodromy e g = B.vertexRef (dst e) (B.transition e ((B.vertexRef (src e)).symm g)) := by
  rfl

/-- A consistent `G`-banding of a cellular `K(G, n)`-bundle: vertex-wise identifications
`πₙ(F_v) ≃* G` making every edge transition induce the identity on `G`. -/
def HasConsistentBanding (B : CellularEMBundle G n src dst) : Prop :=
  ∃ ι : ∀ v : V, π_ n (B.fiber v).carrier (B.fiber v).base ≃* G,
    ∀ (e : E) (x : π_ n (B.fiber (src e)).carrier (B.fiber (src e)).base),
      ι (dst e) (B.transition e x) = ι (src e) x

/-- Definitional unfolding of `HasConsistentBanding`. -/
theorem hasConsistentBanding_def (B : CellularEMBundle G n src dst) :
    B.HasConsistentBanding =
      (∃ ι : ∀ v : V, π_ n (B.fiber v).carrier (B.fiber v).base ≃* G,
        ∀ (e : E) (x : π_ n (B.fiber (src e)).carrier (B.fiber (src e)).base),
          ι (dst e) (B.transition e x) = ι (src e) x) := by rfl

/-- Characterization of `HasConsistentBanding`. -/
@[simp]
theorem hasConsistentBanding_iff (B : CellularEMBundle G n src dst) :
    B.HasConsistentBanding ↔
      ∃ ι : ∀ v : V, π_ n (B.fiber v).carrier (B.fiber v).base ≃* G,
        ∀ (e : E) (x : π_ n (B.fiber (src e)).carrier (B.fiber (src e)).base),
          ι (dst e) (B.transition e x) = ι (src e) x := Iff.rfl

private def autLoop (α : MulAut G) :
    Path (TauCeti.classifyingSpaceBasepoint (MulAut G))
      (TauCeti.classifyingSpaceBasepoint (MulAut G)) :=
  Quotient.out (FundamentalGroup.toPath
    ((TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G)).symm α))

private lemma classifyingEquiv_autLoop (α : MulAut G) :
    TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (autLoop α))) = α := by
  change TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Quotient.out _))) = α
  rw [FundamentalGroup.fromPath_mk_out]
  exact (TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G)).apply_symm_apply α

private lemma loop_homotopic_iff_classifyingEquiv_eq
    (p q : Path (TauCeti.classifyingSpaceBasepoint (MulAut G))
      (TauCeti.classifyingSpaceBasepoint (MulAut G))) :
    p.Homotopic q ↔
      TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) := by
  constructor
  · intro h; congr 2; exact Quotient.sound h
  · intro h
    exact Quotient.exact <| congrArg FundamentalGroup.toPath
      ((TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G)).injective h)

private lemma classifyingEquiv_trans
    (p q : Path (TauCeti.classifyingSpaceBasepoint (MulAut G))
      (TauCeti.classifyingSpaceBasepoint (MulAut G))) :
    TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q))) =
      TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) *
        TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := by
  rw [← map_mul]; rfl

/-- The associated action `graphRealization src dst → K(Aut(G), 1)` of a cellular
`K(G, n)`-bundle, mapping every vertex and edge midpoint to the basepoint and each edge's source
half-interval to the loop representing its `πₙ`-monodromy automorphism. -/
def associatedAction [TopologicalSpace V] [TopologicalSpace E] [DiscreteTopology E]
    (B : CellularEMBundle G n src dst) :
    C(graphRealization src dst, TauCeti.classifyingSpace (MulAut G)) :=
  let b₀ := TauCeti.classifyingSpaceBasepoint (MulAut G)
  HomotopyPushout.desc (ContinuousMap.const V b₀) (ContinuousMap.const E b₀)
    { toFun := fun q ↦ if q.2.2 then b₀ else autLoop (B.edgeMonodromy q.2.1) q.1
      continuous_toFun := continuous_prod_of_discrete_right.mpr fun ⟨e, b⟩ ↦ by
        cases b
        · exact (autLoop (B.edgeMonodromy e)).continuous
        · exact continuous_const
      map_zero_left := fun ⟨e, b⟩ ↦ by
        cases b
        · exact (autLoop (B.edgeMonodromy e)).source
        · rfl
      map_one_left := fun ⟨e, b⟩ ↦ by
        cases b
        · exact (autLoop (B.edgeMonodromy e)).target
        · rfl }

/-- Evaluation of `associatedAction` at a vertex `inl v`. -/
@[simp, grind =]
theorem associatedAction_inl [TopologicalSpace V] [TopologicalSpace E] [DiscreteTopology E]
    (B : CellularEMBundle G n src dst) (v : V) :
    B.associatedAction (HomotopyPushout.inl (graphAttachMap src dst) (graphProjMap E) v) =
      TauCeti.classifyingSpaceBasepoint (MulAut G) := by rfl

/-- Evaluation of `associatedAction` at an edge midpoint `inr e`. -/
@[simp, grind =]
theorem associatedAction_inr [TopologicalSpace V] [TopologicalSpace E] [DiscreteTopology E]
    (B : CellularEMBundle G n src dst) (e : E) :
    B.associatedAction (HomotopyPushout.inr (graphAttachMap src dst) (graphProjMap E) e) =
      TauCeti.classifyingSpaceBasepoint (MulAut G) := by rfl

private lemma map_glue_associatedAction_false [TopologicalSpace V] [TopologicalSpace E]
    [DiscreteTopology E] (B : CellularEMBundle G n src dst) (e : E) :
    (HomotopyPushout.glue (graphAttachMap src dst) (graphProjMap E) (e, false)).map
      B.associatedAction.continuous = autLoop (B.edgeMonodromy e) :=
  (HomotopyPushout.map_glue_desc _ _ _ (e, false)).trans (by ext t; rfl)

private lemma map_glue_associatedAction_true [TopologicalSpace V] [TopologicalSpace E]
    [DiscreteTopology E] (B : CellularEMBundle G n src dst) (e : E) :
    (HomotopyPushout.glue (graphAttachMap src dst) (graphProjMap E) (e, true)).map
      B.associatedAction.continuous =
      Path.refl (TauCeti.classifyingSpaceBasepoint (MulAut G)) :=
  (HomotopyPushout.map_glue_desc _ _ _ (e, true)).trans (by ext t; rfl)

end CellularEMBundle

/-- A cellular `K(G, n)`-bundle over a discrete graph admits a consistent `G`-banding (reducing
its structure group from `Aut(G)` to `{1}`) if and only if its associated action into
`K(Aut(G), 1)` is nullhomotopic. -/
theorem cellularEMBundle_factors_principal_iff_nullhomotopic
    {G : Type w} [Group G] {n : ℕ} [NeZero n]
    {V : Type u} {E : Type v} [TopologicalSpace V] [DiscreteTopology V]
    [TopologicalSpace E] [DiscreteTopology E] {src dst : E → V}
    (B : CellularEMBundle.{u, v, w, z} G n src dst) :
    B.associatedAction.Nullhomotopic ↔ B.HasConsistentBanding := by
  let b₀ := TauCeti.classifyingSpaceBasepoint (MulAut G)
  let κ := TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G)
  let f := graphAttachMap src dst
  let g := graphProjMap E
  constructor
  · rintro ⟨c, ⟨H⟩⟩
    have _ : PathConnectedSpace (TauCeti.classifyingSpace (MulAut G)) :=
      (classifyingSpace_isEilenbergMacLaneSpaceOne (MulAut G)).pathConnectedSpace
    let γ₀ : Path c b₀ := PathConnectedSpace.somePath c b₀
    let Hconst : (ContinuousMap.const (graphRealization src dst) c).Homotopy
        (ContinuousMap.const (graphRealization src dst) b₀) :=
      ⟨⟨fun q ↦ γ₀ q.1, γ₀.continuous.comp continuous_fst⟩, fun _ ↦ γ₀.source, fun _ ↦ γ₀.target⟩
    let H' := H.trans Hconst
    let pV : V → Path b₀ b₀ := fun v ↦ H'.evalAt (HomotopyPushout.inl f g v)
    let pE : E → Path b₀ b₀ := fun e ↦ H'.evalAt (HomotopyPushout.inr f g e)
    let α : V → MulAut G := fun v ↦ κ (FundamentalGroup.fromPath (.mk (pV v)))
    let β : E → MulAut G := fun e ↦ κ (FundamentalGroup.fromPath (.mk (pE e)))
    have hdst : ∀ e : E, α (dst e) = β e := by
      intro e
      have hsq := homotopy_evalAt_trans_homotopic H' (HomotopyPushout.glue f g (e, true))
      have hΨ : (HomotopyPushout.glue f g (e, true)).map
          (ContinuousMap.const (graphRealization src dst) b₀).continuous = Path.refl b₀ := by
        ext t; rfl
      rw [hΨ, CellularEMBundle.map_glue_associatedAction_true] at hsq
      have hloop : (pV (dst e)).Homotopic (pE e) :=
        ((Path.Homotopic.trans_refl _).symm.trans hsq).trans (Path.Homotopic.refl_trans _)
      exact (CellularEMBundle.loop_homotopic_iff_classifyingEquiv_eq (pV (dst e)) (pE e)).mp hloop
    have hsrc : ∀ e : E, α (src e) = β e * B.edgeMonodromy e := by
      intro e
      have hsq := homotopy_evalAt_trans_homotopic H' (HomotopyPushout.glue f g (e, false))
      have hΨ : (HomotopyPushout.glue f g (e, false)).map
          (ContinuousMap.const (graphRealization src dst) b₀).continuous = Path.refl b₀ := by
        ext t; rfl
      rw [hΨ, CellularEMBundle.map_glue_associatedAction_false] at hsq
      have hloop : (pV (src e)).Homotopic
          ((CellularEMBundle.autLoop (B.edgeMonodromy e)).trans (pE e)) :=
        (Path.Homotopic.trans_refl _).symm.trans hsq
      have heq := (CellularEMBundle.loop_homotopic_iff_classifyingEquiv_eq
        (pV (src e)) ((CellularEMBundle.autLoop (B.edgeMonodromy e)).trans (pE e))).mp hloop
      rw [CellularEMBundle.classifyingEquiv_trans, CellularEMBundle.classifyingEquiv_autLoop] at heq
      exact heq
    refine ⟨fun v ↦ (B.vertexRef v).trans (α v), fun e x ↦ ?_⟩
    have hrel : α (src e) = α (dst e) * B.edgeMonodromy e := by rw [hsrc e, hdst e]
    change α (dst e) (B.vertexRef (dst e) (B.transition e x)) = α (src e) (B.vertexRef (src e) x)
    have hx : B.edgeMonodromy e (B.vertexRef (src e) x) = B.vertexRef (dst e) (B.transition e x) :=
      by simp
    rw [hrel, MulAut.coe_mul, Function.comp_apply, hx]
  · rintro ⟨ι, hι⟩
    let α : V → MulAut G := fun v ↦ (B.vertexRef v).symm.trans (ι v)
    have hrel : ∀ e : E, α (src e) = α (dst e) * B.edgeMonodromy e := by
      intro e; ext x
      change ι (src e) ((B.vertexRef (src e)).symm x) =
        ι (dst e) ((B.vertexRef (dst e)).symm
          (B.vertexRef (dst e) (B.transition e ((B.vertexRef (src e)).symm x))))
      simp [hι e]
    refine ⟨b₀, ?_⟩
    let HX : (B.associatedAction.comp (HomotopyPushout.inl f g)).Homotopy
        ((ContinuousMap.const (graphRealization src dst) b₀).comp (HomotopyPushout.inl f g)) :=
      ⟨⟨fun q ↦ CellularEMBundle.autLoop (α q.2) q.1,
        continuous_prod_of_discrete_right.mpr fun v ↦ (CellularEMBundle.autLoop (α v)).continuous⟩,
       fun v ↦ (CellularEMBundle.autLoop (α v)).source,
       fun v ↦ (CellularEMBundle.autLoop (α v)).target⟩
    let HY : (B.associatedAction.comp (HomotopyPushout.inr f g)).Homotopy
        ((ContinuousMap.const (graphRealization src dst) b₀).comp (HomotopyPushout.inr f g)) :=
      ⟨⟨fun q ↦ CellularEMBundle.autLoop (α (dst q.2)) q.1,
        continuous_prod_of_discrete_right.mpr fun e ↦
          (CellularEMBundle.autLoop (α (dst e))).continuous⟩,
       fun e ↦ (CellularEMBundle.autLoop (α (dst e))).source,
       fun e ↦ (CellularEMBundle.autLoop (α (dst e))).target⟩
    refine HomotopyPushout.homotopic_of_pathHomotopic HX HY fun ⟨e, b⟩ ↦ ?_
    have hΨ : (HomotopyPushout.glue f g (e, b)).map
        (ContinuousMap.const (graphRealization src dst) b₀).continuous = Path.refl b₀ := by
      ext t; rfl
    cases b
    · have hHX : HX.evalAt (f (e, false)) = CellularEMBundle.autLoop (α (src e)) := by ext t; rfl
      have hHY : HY.evalAt (g (e, false)) = CellularEMBundle.autLoop (α (dst e)) := by ext t; rfl
      rw [hΨ, CellularEMBundle.map_glue_associatedAction_false, hHX, hHY]
      refine (Path.Homotopic.trans_refl _).trans ?_
      change (CellularEMBundle.autLoop (α (src e))).Homotopic
        ((CellularEMBundle.autLoop (B.edgeMonodromy e)).trans
          (CellularEMBundle.autLoop (α (dst e))))
      rw [CellularEMBundle.loop_homotopic_iff_classifyingEquiv_eq,
        CellularEMBundle.classifyingEquiv_trans, CellularEMBundle.classifyingEquiv_autLoop,
        CellularEMBundle.classifyingEquiv_autLoop, CellularEMBundle.classifyingEquiv_autLoop]
      exact hrel e
    · have hHX : HX.evalAt (f (e, true)) = CellularEMBundle.autLoop (α (dst e)) := by ext t; rfl
      have hHY : HY.evalAt (g (e, true)) = CellularEMBundle.autLoop (α (dst e)) := by ext t; rfl
      rw [hΨ, CellularEMBundle.map_glue_associatedAction_true, hHX, hHY]
      exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _).symm

/-- Trivial cellular `S¹`-bundle over the single-vertex, single-loop graph. -/
def trivialCircleLoopBundle :
    CellularEMBundle.{0, 0, 0, 0} (Multiplicative ℤ) 1
      (fun _ : PUnit ↦ PUnit.unit) (fun _ : PUnit ↦ PUnit.unit) where
  fiber _ := circleEMSpace
  transition _ := MulEquiv.refl _

/-- The trivial `S¹`-bundle over a loop has nullhomotopic associated action. -/
theorem trivialCircleLoopBundle_nullhomotopic :
    trivialCircleLoopBundle.associatedAction.Nullhomotopic := by
  rw [cellularEMBundle_factors_principal_iff_nullhomotopic]
  exact ⟨fun _ ↦ circleEMSpace.isEM.nonempty_homotopyGroupMulEquiv.some, fun _ _ ↦ rfl⟩

/-- Reflection automorphism `-1` on `Multiplicative ℤ`, sending `z ↦ z⁻¹`. -/
def mulIntInvAut : MulAut (Multiplicative ℤ) where
  toFun z := z⁻¹
  invFun z := z⁻¹
  left_inv z := inv_inv z
  right_inv z := inv_inv z
  map_mul' x y := (mul_inv_rev x y).trans (mul_comm y⁻¹ x⁻¹)

/-- Evaluation of `mulIntInvAut`. -/
@[simp, grind =]
theorem mulIntInvAut_apply (z : Multiplicative ℤ) : mulIntInvAut z = z⁻¹ := by rfl

private def circlePi1Equiv :
    π_ 1 circleEMSpace.carrier circleEMSpace.base ≃* Multiplicative ℤ :=
  circleEMSpace.isEM.nonempty_homotopyGroupMulEquiv.some

/-- Non-orientable (Möbius) cellular `S¹`-bundle over the single-vertex, single-loop graph, with
reflection monodromy `-1 ∈ Aut(ℤ)`. -/
def mobiusCircleLoopBundle :
    CellularEMBundle.{0, 0, 0, 0} (Multiplicative ℤ) 1
      (fun _ : PUnit ↦ PUnit.unit) (fun _ : PUnit ↦ PUnit.unit) where
  fiber _ := circleEMSpace
  transition _ := circlePi1Equiv.trans (mulIntInvAut.trans circlePi1Equiv.symm)

/-- The non-orientable (Möbius) `S¹`-bundle over a loop does not have nullhomotopic associated
action. -/
theorem mobiusCircleLoopBundle_not_nullhomotopic :
    ¬ mobiusCircleLoopBundle.associatedAction.Nullhomotopic := by
  rw [cellularEMBundle_factors_principal_iff_nullhomotopic]
  rintro ⟨ι, hι⟩
  let x := circlePi1Equiv.symm (Multiplicative.ofAdd (1 : ℤ))
  have hfixed : mobiusCircleLoopBundle.transition PUnit.unit x = x :=
    (ι PUnit.unit).injective (hι PUnit.unit x)
  have heq : circlePi1Equiv (mobiusCircleLoopBundle.transition PUnit.unit x) =
      circlePi1Equiv x := congrArg circlePi1Equiv hfixed
  have htrans : mobiusCircleLoopBundle.transition PUnit.unit x =
      circlePi1Equiv.symm (mulIntInvAut (circlePi1Equiv x)) := rfl
  rw [htrans, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at heq
  have h2 := congrArg Multiplicative.toAdd heq
  simp [mulIntInvAut_apply] at h2

end EMBundles

end Papers.arxiv_2504_20363

end
