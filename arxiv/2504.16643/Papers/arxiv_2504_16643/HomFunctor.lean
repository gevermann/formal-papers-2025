module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun He, Xiaosong Peng, Yi Zhang, "Multiple
   Rota-Baxter algebra and multiple Rota-Baxter modules", arXiv:2504.16643v1,
   https://arxiv.org/abs/2504.16643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Papers.arxiv_2504_16643.Basic

/-!
# The Hom Functor and Categories of Multiple Rota–Baxter Modules

This module formalizes the categorical foundations of left and right multiple Rota–Baxter modules
and the bimodule-induced multiple Rota–Baxter module structures on $\mathrm{Hom}$ spaces under
standard Lean axioms.

## Main declarations

- `uliftLeftOp`, `IsLeftMRBModule.ulift`, `uliftLeftMRBEquiv`, `uliftRightOp`,
  `IsRightMRBModule.ulift`, `uliftRightMRBEquiv`: universe-lifting operator families and bundled
  equivalences for left and right multiple Rota–Baxter modules.
- `LeftMRBModCat`, `RightMRBModCat`, `LeftMRBModCat.mono_iff_injective`,
  `LeftMRBModCat.epi_iff_surjective`, `RightMRBModCat.mono_iff_injective`,
  `RightMRBModCat.epi_iff_surjective`: bundled preadditive categories $_{(R, P_\Omega)}\mathbf{Mod}$
  and $\mathbf{Mod}_{(R, P_\Omega)}$ with characterizations of monomorphisms, epimorphisms, and
  isomorphisms.
- `leftMRBHomAddSubgroup`, `leftMRBHomEquivAddSubgroup`, `leftMRBHomSubmodule`,
  `rightMRBHomAddSubgroup`, `rightMRBHomEquivAddSubgroup`, `rightMRBHomSubmodule`: realization of
  $\mathrm{Hom}_{(R, P_\Omega)}(M, N)$ as an additive subgroup and $k$-submodule of
  $\mathrm{Hom}_R(M, N)$.
- `RightHomCodomainLeft`, `LeftHomCodomainRight`, `LeftHomDomainLeft`, `RightHomDomainRight`,
  `IsMRBBimodule.isLeftMRBModule_rightHomCodomainLeft`,
  `IsMRBBimodule.isRightMRBModule_leftHomCodomainRight`,
  `IsMRBBimodule.isLeftMRBModule_leftHomDomainLeft`,
  `IsMRBBimodule.isRightMRBModule_rightHomDomainRight`, `rightHomDomainRightFunctor`,
  `leftHomDomainLeftFunctor`: bimodule-induced multiple Rota–Baxter module structures on
  $\mathrm{Hom}$ spaces and additive $\mathrm{Hom}$ functors, together with non-commutative
  multi-operator benchmark instantiations.

## Source correspondence

- `main.tex` (`arXiv:2504.16643v1`, Section 3.1, lines 853–1008):
  - Categories $_{(R, P_\Omega)}\mathbf{Mod}$ and $\mathbf{Mod}_{(R, P_\Omega)}$ (lines 853, 1411,
    1417): `LeftMRBModCat`, `RightMRBModCat`.
  - Proposition 3.1 (`\label{D}`, lines 855–868): `leftMRBHomAddSubgroup`,
    `leftMRBHomEquivAddSubgroup`, `leftMRBHomSubmodule`, `rightMRBHomAddSubgroup`,
    `rightMRBHomEquivAddSubgroup`, `rightMRBHomSubmodule`.
  - Proposition 3.2(a, b, c, d) (lines 871–1007):
    `IsMRBBimodule.isLeftMRBModule_rightHomCodomainLeft`,
    `IsMRBBimodule.isRightMRBModule_leftHomCodomainRight`,
    `IsMRBBimodule.isLeftMRBModule_leftHomDomainLeft`,
    `IsMRBBimodule.isRightMRBModule_rightHomDomainRight`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16643

open CategoryTheory

/-! ### Right-module morphism complements and universe-lifting (`ULift`) helpers -/

section RightMorphismComplements

variable {k Ω R M N : Type*} [CommRing k] [Ring R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
  {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}

namespace RightMRBHom

/-- Every bundled `RightMRBHom` satisfies `IsRightMRBHom`. -/
theorem isRightMRBHom (f : RightMRBHom R mOp nOp) : IsRightMRBHom mOp nOp f.toLinearMap :=
  f.map_op'

/-- Construct a `RightMRBHom` from an $R^{\mathrm{op}}$-linear map satisfying `IsRightMRBHom`. -/
def ofIsRightMRBHom (f : M →ₗ[Rᵐᵒᵖ] N) (hf : IsRightMRBHom mOp nOp f) : RightMRBHom R mOp nOp :=
  ⟨f, by exact hf⟩

@[simp, grind =]
lemma ofIsRightMRBHom_apply (f : M →ₗ[Rᵐᵒᵖ] N) (hf : IsRightMRBHom mOp nOp f) (m : M) :
    ofIsRightMRBHom f hf m = f m := rfl

/-- Kernel of a `RightMRBHom` as a right $R$-submodule of the domain. -/
def ker (f : RightMRBHom R mOp nOp) : Submodule Rᵐᵒᵖ M := LinearMap.ker f.toLinearMap

lemma ker_def (f : RightMRBHom R mOp nOp) : f.ker = LinearMap.ker f.toLinearMap := rfl
@[simp, grind =] lemma mem_ker (f : RightMRBHom R mOp nOp) (m : M) : m ∈ f.ker ↔ f m = 0 := Iff.rfl

/-- The kernel of a `RightMRBHom` is an operator-invariant right submodule. -/
theorem isRightMRBSubmodule_ker (f : RightMRBHom R mOp nOp) : IsRightMRBSubmodule mOp f.ker := by
  intro ω x hx; rw [mem_ker] at hx ⊢; rw [f.map_op, hx, map_zero]

/-- Range of a `RightMRBHom` as a right $R$-submodule of the codomain. -/
def range (f : RightMRBHom R mOp nOp) : Submodule Rᵐᵒᵖ N := LinearMap.range f.toLinearMap

lemma range_def (f : RightMRBHom R mOp nOp) : f.range = LinearMap.range f.toLinearMap := rfl
@[simp, grind =]
lemma mem_range (f : RightMRBHom R mOp nOp) (n : N) : n ∈ f.range ↔ ∃ m : M, f m = n := Iff.rfl

/-- The range of a `RightMRBHom` is an operator-invariant right submodule. -/
theorem isRightMRBSubmodule_range (f : RightMRBHom R mOp nOp) :
    IsRightMRBSubmodule nOp f.range := by
  rintro ω _ ⟨m, rfl⟩; exact ⟨mOp ω m, f.map_op ω m⟩

end RightMRBHom

/-- Canonical inclusion of an invariant right submodule as a bundled `RightMRBHom`. -/
def subtypeRightMRBHom [Algebra k R] [IsScalarTower k Rᵐᵒᵖ M]
    (mOp : Ω → M →ₗ[k] M) (S : Submodule Rᵐᵒᵖ M) (hS : IsRightMRBSubmodule mOp S) :
    RightMRBHom R (restrictRightSubmoduleOp mOp S hS) mOp :=
  ⟨S.subtype, by intro _ _; rfl⟩

@[simp, grind =]
lemma subtypeRightMRBHom_apply [Algebra k R] [IsScalarTower k Rᵐᵒᵖ M]
    (mOp : Ω → M →ₗ[k] M) (S : Submodule Rᵐᵒᵖ M) (hS : IsRightMRBSubmodule mOp S) (x : S) :
    subtypeRightMRBHom mOp S hS x = (x : M) := rfl

end RightMorphismComplements

section ULiftHelpers

universe w u₁ u₂ u₃ u₄

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {M : Type u₄}
  [CommRing k] [AddCommGroup M] [Module k M]

/-- Universe-lifted $k$-linear operator family on `ULift.{w} M` for a left operated module. -/
def uliftLeftOp (mOp : Ω → M →ₗ[k] M) (ω : Ω) : ULift.{w} M →ₗ[k] ULift.{w} M where
  toFun x := ULift.up (mOp ω x.down)
  map_add' x y := by exact ULift.ext (map_add (mOp ω) x.down y.down)
  map_smul' c x := by exact ULift.ext (map_smul (mOp ω) c x.down)

@[simp, grind =]
lemma uliftLeftOp_up (mOp : Ω → M →ₗ[k] M) (ω : Ω) (m : M) :
    uliftLeftOp.{w} mOp ω (ULift.up m) = ULift.up (mOp ω m) := rfl
@[simp, grind =]
lemma down_uliftLeftOp (mOp : Ω → M →ₗ[k] M) (ω : Ω) (x : ULift.{w} M) :
    (uliftLeftOp.{w} mOp ω x).down = mOp ω x.down := rfl

/-- Universe lifting preserves the left multiple Rota–Baxter module structure. -/
theorem IsLeftMRBModule.ulift [Ring R] [Algebra k R] [Module R M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) : IsLeftMRBModule wt P (uliftLeftOp.{w} mOp) :=
  fun α β x m ↦ ULift.ext (hM α β x m.down)

/-- Canonical `LeftMRBEquiv` from $M$ to its universe lift `ULift.{w} M`. -/
def uliftLeftMRBEquiv (R : Type u₃) [Ring R] [Module R M] (mOp : Ω → M →ₗ[k] M) :
    LeftMRBEquiv R mOp (uliftLeftOp.{w} mOp) :=
  { toFun := ULift.up, invFun := ULift.down, left_inv := by intro _; rfl,
    right_inv := by intro _; rfl, map_add' := by intro _ _; rfl,
    map_smul' := by intro _ _; rfl, map_op' := by intro _ _; rfl }

@[simp, grind =]
lemma uliftLeftMRBEquiv_apply (R : Type u₃) [Ring R] [Module R M] (mOp : Ω → M →ₗ[k] M) (m : M) :
    uliftLeftMRBEquiv.{w} R mOp m = ULift.up m := rfl
@[simp, grind =]
lemma uliftLeftMRBEquiv_symm_apply (R : Type u₃) [Ring R] [Module R M]
    (mOp : Ω → M →ₗ[k] M) (x : ULift.{w} M) : (uliftLeftMRBEquiv.{w} R mOp).symm x = x.down := rfl

/-- Universe-lifted $k$-linear operator family on `ULift.{w} M` for a right operated module. -/
def uliftRightOp (mOp : Ω → M →ₗ[k] M) (ω : Ω) : ULift.{w} M →ₗ[k] ULift.{w} M where
  toFun x := ULift.up (mOp ω x.down)
  map_add' x y := by exact ULift.ext (map_add (mOp ω) x.down y.down)
  map_smul' c x := by exact ULift.ext (map_smul (mOp ω) c x.down)

@[simp, grind =]
lemma uliftRightOp_up (mOp : Ω → M →ₗ[k] M) (ω : Ω) (m : M) :
    uliftRightOp.{w} mOp ω (ULift.up m) = ULift.up (mOp ω m) := rfl
@[simp, grind =]
lemma down_uliftRightOp (mOp : Ω → M →ₗ[k] M) (ω : Ω) (x : ULift.{w} M) :
    (uliftRightOp.{w} mOp ω x).down = mOp ω x.down := rfl

/-- Universe lifting preserves the right multiple Rota–Baxter module structure. -/
theorem IsRightMRBModule.ulift [Ring R] [Algebra k R] [Module Rᵐᵒᵖ M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsRightMRBModule wt P mOp) : IsRightMRBModule wt P (uliftRightOp.{w} mOp) :=
  fun α β x m ↦ ULift.ext (hM α β x m.down)

/-- Canonical `RightMRBEquiv` from $M$ to its universe lift `ULift.{w} M`. -/
def uliftRightMRBEquiv (R : Type u₃) [Ring R] [Module Rᵐᵒᵖ M] (mOp : Ω → M →ₗ[k] M) :
    RightMRBEquiv R mOp (uliftRightOp.{w} mOp) :=
  { toFun := ULift.up, invFun := ULift.down, left_inv := by intro _; rfl,
    right_inv := by intro _; rfl, map_add' := by intro _ _; rfl,
    map_smul' := by intro _ _; rfl, map_op' := by intro _ _; rfl }

@[simp, grind =]
lemma uliftRightMRBEquiv_apply (R : Type u₃) [Ring R] [Module Rᵐᵒᵖ M]
    (mOp : Ω → M →ₗ[k] M) (m : M) : uliftRightMRBEquiv.{w} R mOp m = ULift.up m := rfl
@[simp, grind =]
lemma uliftRightMRBEquiv_symm_apply (R : Type u₃) [Ring R] [Module Rᵐᵒᵖ M]
    (mOp : Ω → M →ₗ[k] M) (x : ULift.{w} M) :
    (uliftRightMRBEquiv.{w} R mOp).symm x = x.down := rfl

end ULiftHelpers

/-! ### Bundled preadditive categories `LeftMRBModCat` and `RightMRBModCat` -/

section Categories

universe v u₁ u₂ u₃

/-- Bundled category $_{(R, P_\Omega)}\mathbf{Mod}$ of left multiple Rota–Baxter modules in
universe `v` over a multiple Rota–Baxter $k$-algebra $(R, P_\Omega)$ of pair weight
$(\mathrm{wt}, \mathrm{wt})$. -/
structure LeftMRBModCat (k : Type u₁) [CommRing k] {Ω : Type u₂} {R : Type u₃}
    [Ring R] [Algebra k R] (wt : Ω → k) (P : Ω → R →ₗ[k] R) where
  /-- Underlying carrier type of the left $(R, P_\Omega)$-module. -/
  carrier : Type v
  [instAddCommGroup : AddCommGroup carrier]
  [instModuleK : Module k carrier]
  [instModuleR : Module R carrier]
  [instIsScalarTower : IsScalarTower k R carrier]
  /-- Family of $k$-linear operators on `carrier`. -/
  op : Ω → carrier →ₗ[k] carrier
  /-- Proof that `(carrier, op)` satisfies the left multiple Rota–Baxter module identity. -/
  isLeftMRB : IsLeftMRBModule wt P op

attribute [scoped instance] LeftMRBModCat.instAddCommGroup
attribute [scoped instance 1200] LeftMRBModCat.instModuleK
attribute [scoped instance 1100] LeftMRBModCat.instModuleR
attribute [scoped instance 1100] LeftMRBModCat.instIsScalarTower

namespace LeftMRBModCat

variable {k : Type u₁} [CommRing k] {Ω : Type u₂} {R : Type u₃} [Ring R] [Algebra k R]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R}

instance instCoeSort : CoeSort (LeftMRBModCat.{v} k wt P) (Type v) := ⟨LeftMRBModCat.carrier⟩
attribute [coe] LeftMRBModCat.carrier

/-- Construct a bundled object of `LeftMRBModCat.{v} k wt P` from a left $(R, P_\Omega)$-module. -/
def of {M : Type v} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (mOp : Ω → M →ₗ[k] M) (hM : IsLeftMRBModule wt P mOp) : LeftMRBModCat.{v} k wt P :=
  { carrier := M, op := mOp, isLeftMRB := by exact hM }

@[simp, grind =]
lemma coe_of {M : Type v} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (mOp : Ω → M →ₗ[k] M) (hM : IsLeftMRBModule wt P mOp) : (of mOp hM : Type v) = M := rfl
@[simp, grind =]
lemma of_op {M : Type v} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (mOp : Ω → M →ₗ[k] M) (hM : IsLeftMRBModule wt P mOp) : (of mOp hM).op = mOp := rfl

/-- Category structure on `LeftMRBModCat.{v} k wt P` with morphisms `LeftMRBHom R X.op Y.op`. -/
instance instCategory : Category.{v} (LeftMRBModCat.{v} k wt P) where
  Hom X Y := LeftMRBHom R X.op Y.op
  id X := LeftMRBHom.id R X.op
  comp f g := g.comp f
  id_comp f := by exact LeftMRBHom.comp_id f
  comp_id f := by exact LeftMRBHom.id_comp f
  assoc _ _ _ := by rfl

instance instHomFunLike (X Y : LeftMRBModCat.{v} k wt P) : FunLike (X ⟶ Y) X Y :=
  LeftMRBHom.instFunLike
instance instHomLinearMapClass (X Y : LeftMRBModCat.{v} k wt P) : LinearMapClass (X ⟶ Y) R X Y :=
  LeftMRBHom.instLinearMapClass

/-- Morphisms in `LeftMRBModCat` are equal when they agree on every element. -/
theorem hom_ext {X Y : LeftMRBModCat.{v} k wt P} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  LeftMRBHom.ext h

/-- Preadditive category structure on `LeftMRBModCat.{v} k wt P`. -/
instance instPreadditive : Preadditive (LeftMRBModCat.{v} k wt P) where
  homGroup _ _ := LeftMRBHom.instAddCommGroup
  add_comp _ _ _ f f' g := by exact LeftMRBHom.ext fun x ↦ map_add g (f x) (f' x)
  comp_add _ _ _ _ _ _ := by exact LeftMRBHom.ext fun _ ↦ rfl

@[simp, grind =]
lemma id_apply (X : LeftMRBModCat.{v} k wt P) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =]
lemma comp_apply {X Y Z : LeftMRBModCat.{v} k wt P} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl
@[simp] lemma zero_hom_apply {X Y : LeftMRBModCat.{v} k wt P} (x : X) : (0 : X ⟶ Y) x = 0 := rfl
@[simp, grind =]
lemma add_hom_apply {X Y : LeftMRBModCat.{v} k wt P} (f g : X ⟶ Y) (x : X) :
    (f + g) x = f x + g x := rfl
@[simp, grind =]
lemma neg_hom_apply {X Y : LeftMRBModCat.{v} k wt P} (f : X ⟶ Y) (x : X) : (-f) x = -f x := rfl
@[simp, grind =]
lemma sub_hom_apply {X Y : LeftMRBModCat.{v} k wt P} (f g : X ⟶ Y) (x : X) :
    (f - g) x = f x - g x := rfl

/-- Construct a categorical isomorphism in `LeftMRBModCat` from a `LeftMRBEquiv`. -/
def isoOfEquiv {X Y : LeftMRBModCat.{v} k wt P} (e : LeftMRBEquiv R X.op Y.op) : X ≅ Y where
  hom := e.toLeftMRBHom
  inv := e.symm.toLeftMRBHom
  hom_inv_id := by exact LeftMRBHom.ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := by exact LeftMRBHom.ext fun y ↦ e.apply_symm_apply y

@[simp, grind =]
lemma isoOfEquiv_hom {X Y : LeftMRBModCat.{v} k wt P} (e : LeftMRBEquiv R X.op Y.op) :
    (isoOfEquiv e).hom = e.toLeftMRBHom := rfl
@[simp, grind =]
lemma isoOfEquiv_inv {X Y : LeftMRBModCat.{v} k wt P} (e : LeftMRBEquiv R X.op Y.op) :
    (isoOfEquiv e).inv = e.symm.toLeftMRBHom := rfl

/-- Extract a `LeftMRBEquiv` from a categorical isomorphism in `LeftMRBModCat`. -/
def equivOfIso {X Y : LeftMRBModCat.{v} k wt P} (i : X ≅ Y) : LeftMRBEquiv R X.op Y.op where
  toFun := i.hom
  invFun := i.inv
  left_inv x := by exact congr_arg (fun h : X ⟶ X ↦ h x) i.hom_inv_id
  right_inv y := by exact congr_arg (fun h : Y ⟶ Y ↦ h y) i.inv_hom_id
  map_add' := by exact map_add i.hom
  map_smul' := by exact map_smul i.hom
  map_op' := by exact i.hom.map_op

/-- A morphism in `LeftMRBModCat` is an isomorphism if and only if its underlying map is bijective.
-/
theorem isIso_iff_bijective {X Y : LeftMRBModCat.{v} k wt P} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f :=
  ⟨fun _ ↦ (equivOfIso (asIso f)).toLinearEquiv.bijective, fun hf ↦
    ⟨⟨(LeftMRBEquiv.ofBijective f hf).symm.toLeftMRBHom,
      LeftMRBHom.ext fun x ↦ (LeftMRBEquiv.ofBijective f hf).symm_apply_apply x,
      LeftMRBHom.ext fun y ↦ (LeftMRBEquiv.ofBijective f hf).apply_symm_apply y⟩⟩⟩

/-- A morphism in `LeftMRBModCat` is a monomorphism if and only if its underlying function is
injective. -/
theorem mono_iff_injective {X Y : LeftMRBModCat.{v} k wt P} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  constructor
  · intro hf
    rw [injective_iff_map_eq_zero]
    intro x hx
    let K : LeftMRBModCat.{v} k wt P :=
      of (restrictSubmoduleOp X.op f.ker f.isLeftMRBSubmodule_ker)
        (X.isLeftMRB.restrictSubmodule f.isLeftMRBSubmodule_ker)
    let ι : K ⟶ X := subtypeLeftMRBHom X.op f.ker f.isLeftMRBSubmodule_ker
    have hcomp : ι ≫ f = (0 : K ⟶ X) ≫ f :=
      hom_ext fun z ↦ by change f z.1 = f 0; rw [(LeftMRBHom.mem_ker f z.1).mp z.2, map_zero]
    have hι : ι = 0 := (cancel_mono f).mp hcomp
    exact congr_arg (fun g : K ⟶ X ↦ g ⟨x, hx⟩) hι
  · intro hf
    exact ⟨fun g₁ g₂ hg ↦ hom_ext fun z ↦ hf (congr_arg (fun h : _ ⟶ Y ↦ h z) hg)⟩

/-- A morphism in `LeftMRBModCat` is an epimorphism if and only if its underlying function is
surjective. -/
theorem epi_iff_surjective {X Y : LeftMRBModCat.{v} k wt P} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  constructor
  · intro hf y
    let Q : LeftMRBModCat.{v} k wt P :=
      of (quotientLeftOp Y.op f.range f.isLeftMRBSubmodule_range)
        (Y.isLeftMRB.quotient f.isLeftMRBSubmodule_range)
    let π : Y ⟶ Q := quotientMkLeftMRBHom Y.op f.range f.isLeftMRBSubmodule_range
    have hcomp : f ≫ π = f ≫ (0 : Y ⟶ Q) :=
      hom_ext fun x ↦ by
        change Submodule.Quotient.mk (p := f.range) (f x) = 0
        exact (Submodule.Quotient.mk_eq_zero f.range).mpr ⟨x, rfl⟩
    have hπ : π = 0 := (cancel_epi f).mp hcomp
    have hy : Submodule.Quotient.mk (p := f.range) y = 0 :=
      congr_arg (fun g : Y ⟶ Q ↦ g y) hπ
    exact (Submodule.Quotient.mk_eq_zero f.range).mp hy
  · intro hf
    refine ⟨fun g₁ g₂ hg ↦ hom_ext fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hf y
    exact congr_arg (fun h : X ⟶ _ ↦ h x) hg

end LeftMRBModCat

/-- Bundled category $\mathbf{Mod}_{(R, P_\Omega)}$ of right multiple Rota–Baxter modules in
universe `v` over a multiple Rota–Baxter $k$-algebra $(R, P_\Omega)$ of pair weight
$(\mathrm{wt}, \mathrm{wt})$. -/
structure RightMRBModCat (k : Type u₁) [CommRing k] {Ω : Type u₂} {R : Type u₃}
    [Ring R] [Algebra k R] (wt : Ω → k) (P : Ω → R →ₗ[k] R) where
  /-- Underlying carrier type of the right $(R, P_\Omega)$-module. -/
  carrier : Type v
  [instAddCommGroup : AddCommGroup carrier]
  [instModuleK : Module k carrier]
  [instModuleR : Module Rᵐᵒᵖ carrier]
  [instIsScalarTower : IsScalarTower k Rᵐᵒᵖ carrier]
  /-- Family of $k$-linear operators on `carrier`. -/
  op : Ω → carrier →ₗ[k] carrier
  /-- Proof that `(carrier, op)` satisfies the right multiple Rota–Baxter module identity. -/
  isRightMRB : IsRightMRBModule wt P op

attribute [scoped instance] RightMRBModCat.instAddCommGroup
attribute [scoped instance 1200] RightMRBModCat.instModuleK
attribute [scoped instance 1100] RightMRBModCat.instModuleR
attribute [scoped instance 1100] RightMRBModCat.instIsScalarTower

namespace RightMRBModCat

variable {k : Type u₁} [CommRing k] {Ω : Type u₂} {R : Type u₃} [Ring R] [Algebra k R]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R}

instance instCoeSort : CoeSort (RightMRBModCat.{v} k wt P) (Type v) := ⟨RightMRBModCat.carrier⟩
attribute [coe] RightMRBModCat.carrier

/-- Construct a bundled object of `RightMRBModCat.{v} k wt P` from a right $(R, P_\Omega)$-module.
-/
def of {M : Type v} [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
    (mOp : Ω → M →ₗ[k] M) (hM : IsRightMRBModule wt P mOp) : RightMRBModCat.{v} k wt P :=
  { carrier := M, op := mOp, isRightMRB := by exact hM }

@[simp, grind =]
lemma coe_of {M : Type v} [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
    (mOp : Ω → M →ₗ[k] M) (hM : IsRightMRBModule wt P mOp) : (of mOp hM : Type v) = M := rfl
@[simp, grind =]
lemma of_op {M : Type v} [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
    (mOp : Ω → M →ₗ[k] M) (hM : IsRightMRBModule wt P mOp) : (of mOp hM).op = mOp := rfl

/-- Category structure on `RightMRBModCat.{v} k wt P` with morphisms `RightMRBHom R X.op Y.op`. -/
instance instCategory : Category.{v} (RightMRBModCat.{v} k wt P) where
  Hom X Y := RightMRBHom R X.op Y.op
  id X := RightMRBHom.id R X.op
  comp f g := g.comp f
  id_comp f := by exact RightMRBHom.comp_id f
  comp_id f := by exact RightMRBHom.id_comp f
  assoc _ _ _ := by rfl

instance instHomFunLike (X Y : RightMRBModCat.{v} k wt P) : FunLike (X ⟶ Y) X Y :=
  RightMRBHom.instFunLike
instance instHomLinearMapClass (X Y : RightMRBModCat.{v} k wt P) :
    LinearMapClass (X ⟶ Y) Rᵐᵒᵖ X Y := RightMRBHom.instLinearMapClass

/-- Morphisms in `RightMRBModCat` are equal when they agree on every element. -/
theorem hom_ext {X Y : RightMRBModCat.{v} k wt P} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  RightMRBHom.ext h

/-- Preadditive category structure on `RightMRBModCat.{v} k wt P`. -/
instance instPreadditive : Preadditive (RightMRBModCat.{v} k wt P) where
  homGroup _ _ := RightMRBHom.instAddCommGroup
  add_comp _ _ _ f f' g := by exact RightMRBHom.ext fun x ↦ map_add g (f x) (f' x)
  comp_add _ _ _ _ _ _ := by exact RightMRBHom.ext fun _ ↦ rfl

@[simp, grind =]
lemma id_apply (X : RightMRBModCat.{v} k wt P) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =]
lemma comp_apply {X Y Z : RightMRBModCat.{v} k wt P} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl
@[simp] lemma zero_hom_apply {X Y : RightMRBModCat.{v} k wt P} (x : X) : (0 : X ⟶ Y) x = 0 := rfl
@[simp, grind =]
lemma add_hom_apply {X Y : RightMRBModCat.{v} k wt P} (f g : X ⟶ Y) (x : X) :
    (f + g) x = f x + g x := rfl
@[simp, grind =]
lemma neg_hom_apply {X Y : RightMRBModCat.{v} k wt P} (f : X ⟶ Y) (x : X) : (-f) x = -f x := rfl
@[simp, grind =]
lemma sub_hom_apply {X Y : RightMRBModCat.{v} k wt P} (f g : X ⟶ Y) (x : X) :
    (f - g) x = f x - g x := rfl

/-- Construct a categorical isomorphism in `RightMRBModCat` from a `RightMRBEquiv`. -/
def isoOfEquiv {X Y : RightMRBModCat.{v} k wt P} (e : RightMRBEquiv R X.op Y.op) : X ≅ Y where
  hom := e.toRightMRBHom
  inv := e.symm.toRightMRBHom
  hom_inv_id := by exact RightMRBHom.ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := by exact RightMRBHom.ext fun y ↦ e.apply_symm_apply y

@[simp, grind =]
lemma isoOfEquiv_hom {X Y : RightMRBModCat.{v} k wt P} (e : RightMRBEquiv R X.op Y.op) :
    (isoOfEquiv e).hom = e.toRightMRBHom := rfl
@[simp, grind =]
lemma isoOfEquiv_inv {X Y : RightMRBModCat.{v} k wt P} (e : RightMRBEquiv R X.op Y.op) :
    (isoOfEquiv e).inv = e.symm.toRightMRBHom := rfl

/-- Extract a `RightMRBEquiv` from a categorical isomorphism in `RightMRBModCat`. -/
def equivOfIso {X Y : RightMRBModCat.{v} k wt P} (i : X ≅ Y) : RightMRBEquiv R X.op Y.op where
  toFun := i.hom
  invFun := i.inv
  left_inv x := by exact congr_arg (fun h : X ⟶ X ↦ h x) i.hom_inv_id
  right_inv y := by exact congr_arg (fun h : Y ⟶ Y ↦ h y) i.inv_hom_id
  map_add' := by exact map_add i.hom
  map_smul' := by exact map_smul i.hom
  map_op' := by exact i.hom.map_op

/-- A morphism in `RightMRBModCat` is an isomorphism if and only if its underlying map is bijective.
-/
theorem isIso_iff_bijective {X Y : RightMRBModCat.{v} k wt P} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f :=
  ⟨fun _ ↦ (equivOfIso (asIso f)).toLinearEquiv.bijective, fun hf ↦
    ⟨⟨(RightMRBEquiv.ofBijective f hf).symm.toRightMRBHom,
      RightMRBHom.ext fun x ↦ (RightMRBEquiv.ofBijective f hf).symm_apply_apply x,
      RightMRBHom.ext fun y ↦ (RightMRBEquiv.ofBijective f hf).apply_symm_apply y⟩⟩⟩

/-- A morphism in `RightMRBModCat` is a monomorphism if and only if its underlying function is
injective. -/
theorem mono_iff_injective {X Y : RightMRBModCat.{v} k wt P} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  constructor
  · intro hf
    rw [injective_iff_map_eq_zero]
    intro x hx
    let K : RightMRBModCat.{v} k wt P :=
      of (restrictRightSubmoduleOp X.op f.ker f.isRightMRBSubmodule_ker)
        (X.isRightMRB.restrictSubmodule f.isRightMRBSubmodule_ker)
    let ι : K ⟶ X := subtypeRightMRBHom X.op f.ker f.isRightMRBSubmodule_ker
    have hcomp : ι ≫ f = (0 : K ⟶ X) ≫ f :=
      hom_ext fun z ↦ by change f z.1 = f 0; rw [(RightMRBHom.mem_ker f z.1).mp z.2, map_zero]
    have hι : ι = 0 := (cancel_mono f).mp hcomp
    exact congr_arg (fun g : K ⟶ X ↦ g ⟨x, hx⟩) hι
  · intro hf
    exact ⟨fun g₁ g₂ hg ↦ hom_ext fun z ↦ hf (congr_arg (fun h : _ ⟶ Y ↦ h z) hg)⟩

/-- A morphism in `RightMRBModCat` is an epimorphism if and only if its underlying function is
surjective. -/
theorem epi_iff_surjective {X Y : RightMRBModCat.{v} k wt P} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  constructor
  · intro hf y
    let Q : RightMRBModCat.{v} k wt P :=
      of (quotientRightOp Y.op f.range f.isRightMRBSubmodule_range)
        (Y.isRightMRB.quotient f.isRightMRBSubmodule_range)
    let π : Y ⟶ Q := quotientMkRightMRBHom Y.op f.range f.isRightMRBSubmodule_range
    have hcomp : f ≫ π = f ≫ (0 : Y ⟶ Q) :=
      hom_ext fun x ↦ by
        change Submodule.Quotient.mk (p := f.range) (f x) = 0
        exact (Submodule.Quotient.mk_eq_zero f.range).mpr ⟨x, rfl⟩
    have hπ : π = 0 := (cancel_epi f).mp hcomp
    have hy : Submodule.Quotient.mk (p := f.range) y = 0 :=
      congr_arg (fun g : Y ⟶ Q ↦ g y) hπ
    exact (Submodule.Quotient.mk_eq_zero f.range).mp hy
  · intro hf
    refine ⟨fun g₁ g₂ hg ↦ hom_ext fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hf y
    exact congr_arg (fun h : X ⟶ _ ↦ h x) hg

end RightMRBModCat

end Categories

/-! ### Abelian subgroup and $k$-submodule structure on $\mathrm{Hom}_{(R, P_\Omega)}(M, N)$ -/

section HomAddSubgroup

variable {k Ω M N : Type*} (R : Type*) [CommRing k] [Ring R]
  [AddCommGroup M] [Module k M] [Module R M]
  [AddCommGroup N] [Module k N] [Module R N]

/-- The additive subgroup of $\mathrm{Hom}_R(M, N)$ consisting of left $\Omega$-operated $R$-module
homomorphisms intertwining $m_{\mathrm{op}}$ and $n_{\mathrm{op}}$. -/
def leftMRBHomAddSubgroup (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) :
    AddSubgroup (M →ₗ[R] N) where
  carrier := {f : M →ₗ[R] N | IsLeftMRBHom mOp nOp f}
  zero_mem' := by intro ω _; exact (map_zero (nOp ω)).symm
  add_mem' := by
    intro f₁ f₂ hf₁ hf₂ ω m; change f₁ (mOp ω m) + f₂ (mOp ω m) = nOp ω (f₁ m + f₂ m)
    rw [hf₁ ω m, hf₂ ω m, map_add]
  neg_mem' := by intro f hf ω m; change -f (mOp ω m) = nOp ω (-f m); rw [hf ω m, map_neg]

@[simp, grind =]
lemma mem_leftMRBHomAddSubgroup_iff (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (f : M →ₗ[R] N) :
    f ∈ leftMRBHomAddSubgroup R mOp nOp ↔ IsLeftMRBHom mOp nOp f := Iff.rfl

/-- Additive isomorphism identifying `LeftMRBHom R mOp nOp` with the additive subgroup
`leftMRBHomAddSubgroup R mOp nOp` inside `M →ₗ[R] N`. -/
def leftMRBHomEquivAddSubgroup (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) :
    LeftMRBHom R mOp nOp ≃+ leftMRBHomAddSubgroup R mOp nOp :=
  { toFun := fun f ↦ ⟨f.toLinearMap, by exact f.isLeftMRBHom⟩,
    invFun := fun f ↦ LeftMRBHom.ofIsLeftMRBHom f.1 f.2,
    left_inv := by intro _; ext; rfl, right_inv := by intro _; ext; rfl,
    map_add' := by intro _ _; rfl }

@[simp, grind =]
lemma coe_leftMRBHomEquivAddSubgroup_apply (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N)
    (f : LeftMRBHom R mOp nOp) :
    ((leftMRBHomEquivAddSubgroup R mOp nOp f : leftMRBHomAddSubgroup R mOp nOp) : M →ₗ[R] N) =
      f.toLinearMap := rfl
@[simp, grind =]
lemma leftMRBHomEquivAddSubgroup_symm_apply (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N)
    (f : leftMRBHomAddSubgroup R mOp nOp) (m : M) :
    (leftMRBHomEquivAddSubgroup R mOp nOp).symm f m = (f : M →ₗ[R] N) m := rfl

/-- The $k$-submodule of $\mathrm{Hom}_R(M, N)$ consisting of left $\Omega$-operated $R$-module
homomorphisms intertwining $m_{\mathrm{op}}$ and $n_{\mathrm{op}}$. -/
def leftMRBHomSubmodule [Algebra k R] [IsScalarTower k R N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) : Submodule k (M →ₗ[R] N) where
  carrier := {f : M →ₗ[R] N | IsLeftMRBHom mOp nOp f}
  zero_mem' := by intro ω _; exact (map_zero (nOp ω)).symm
  add_mem' := by
    intro f₁ f₂ hf₁ hf₂ ω m; change f₁ (mOp ω m) + f₂ (mOp ω m) = nOp ω (f₁ m + f₂ m)
    rw [hf₁ ω m, hf₂ ω m, map_add]
  smul_mem' := by intro c f hf ω m; change c • f (mOp ω m) = nOp ω (c • f m); rw [hf ω m, map_smul]

@[simp, grind =]
lemma mem_leftMRBHomSubmodule_iff [Algebra k R] [IsScalarTower k R N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (f : M →ₗ[R] N) :
    f ∈ leftMRBHomSubmodule R mOp nOp ↔ IsLeftMRBHom mOp nOp f := Iff.rfl

/-- $k$-linear isomorphism identifying `LeftMRBHom R mOp nOp` with `leftMRBHomSubmodule R mOp nOp`.
-/
def leftMRBHomLinearEquivSubmodule [Algebra k R] [IsScalarTower k R N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) :
    LeftMRBHom R mOp nOp ≃ₗ[k] leftMRBHomSubmodule R mOp nOp :=
  { toFun := fun f ↦ ⟨f.toLinearMap, by exact f.isLeftMRBHom⟩,
    invFun := fun f ↦ LeftMRBHom.ofIsLeftMRBHom f.1 f.2,
    left_inv := by intro _; ext; rfl, right_inv := by intro _; ext; rfl,
    map_add' := by intro _ _; rfl, map_smul' := by intro _ _; rfl }

end HomAddSubgroup

section RightHomAddSubgroup

variable {k Ω M N : Type*} (R : Type*) [CommRing k] [Ring R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]

/-- The additive subgroup of $\mathrm{Hom}_{R^{\mathrm{op}}}(M, N)$ consisting of right
$\Omega$-operated $R$-module homomorphisms intertwining $m_{\mathrm{op}}$ and $n_{\mathrm{op}}$. -/
def rightMRBHomAddSubgroup (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) :
    AddSubgroup (M →ₗ[Rᵐᵒᵖ] N) where
  carrier := {f : M →ₗ[Rᵐᵒᵖ] N | IsRightMRBHom mOp nOp f}
  zero_mem' := by intro ω _; exact (map_zero (nOp ω)).symm
  add_mem' := by
    intro f₁ f₂ hf₁ hf₂ ω m; change f₁ (mOp ω m) + f₂ (mOp ω m) = nOp ω (f₁ m + f₂ m)
    rw [hf₁ ω m, hf₂ ω m, map_add]
  neg_mem' := by intro f hf ω m; change -f (mOp ω m) = nOp ω (-f m); rw [hf ω m, map_neg]

@[simp, grind =]
lemma mem_rightMRBHomAddSubgroup_iff (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N)
    (f : M →ₗ[Rᵐᵒᵖ] N) : f ∈ rightMRBHomAddSubgroup R mOp nOp ↔ IsRightMRBHom mOp nOp f := Iff.rfl

/-- Additive isomorphism identifying `RightMRBHom R mOp nOp` with the additive subgroup
`rightMRBHomAddSubgroup R mOp nOp` inside `M →ₗ[Rᵐᵒᵖ] N`. -/
def rightMRBHomEquivAddSubgroup (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) :
    RightMRBHom R mOp nOp ≃+ rightMRBHomAddSubgroup R mOp nOp :=
  { toFun := fun f ↦ ⟨f.toLinearMap, by exact f.isRightMRBHom⟩,
    invFun := fun f ↦ RightMRBHom.ofIsRightMRBHom f.1 f.2,
    left_inv := by intro _; ext; rfl, right_inv := by intro _; ext; rfl,
    map_add' := by intro _ _; rfl }

@[simp, grind =]
lemma coe_rightMRBHomEquivAddSubgroup_apply (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N)
    (f : RightMRBHom R mOp nOp) :
    ((rightMRBHomEquivAddSubgroup R mOp nOp f : rightMRBHomAddSubgroup R mOp nOp) :
      M →ₗ[Rᵐᵒᵖ] N) = f.toLinearMap := rfl
@[simp, grind =]
lemma rightMRBHomEquivAddSubgroup_symm_apply (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N)
    (f : rightMRBHomAddSubgroup R mOp nOp) (m : M) :
    (rightMRBHomEquivAddSubgroup R mOp nOp).symm f m = (f : M →ₗ[Rᵐᵒᵖ] N) m := rfl

/-- The $k$-submodule of $\mathrm{Hom}_{R^{\mathrm{op}}}(M, N)$ consisting of right
$\Omega$-operated $R$-module homomorphisms intertwining $m_{\mathrm{op}}$ and $n_{\mathrm{op}}$. -/
def rightMRBHomSubmodule [Algebra k R] [IsScalarTower k Rᵐᵒᵖ N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) : Submodule k (M →ₗ[Rᵐᵒᵖ] N) where
  carrier := {f : M →ₗ[Rᵐᵒᵖ] N | IsRightMRBHom mOp nOp f}
  zero_mem' := by intro ω _; exact (map_zero (nOp ω)).symm
  add_mem' := by
    intro f₁ f₂ hf₁ hf₂ ω m; change f₁ (mOp ω m) + f₂ (mOp ω m) = nOp ω (f₁ m + f₂ m)
    rw [hf₁ ω m, hf₂ ω m, map_add]
  smul_mem' := by intro c f hf ω m; change c • f (mOp ω m) = nOp ω (c • f m); rw [hf ω m, map_smul]

@[simp, grind =]
lemma mem_rightMRBHomSubmodule_iff [Algebra k R] [IsScalarTower k Rᵐᵒᵖ N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (f : M →ₗ[Rᵐᵒᵖ] N) :
    f ∈ rightMRBHomSubmodule R mOp nOp ↔ IsRightMRBHom mOp nOp f := Iff.rfl

/-- $k$-linear isomorphism identifying `RightMRBHom R mOp nOp` with
`rightMRBHomSubmodule R mOp nOp`. -/
def rightMRBHomLinearEquivSubmodule [Algebra k R] [IsScalarTower k Rᵐᵒᵖ N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) :
    RightMRBHom R mOp nOp ≃ₗ[k] rightMRBHomSubmodule R mOp nOp :=
  { toFun := fun f ↦ ⟨f.toLinearMap, by exact f.isRightMRBHom⟩,
    invFun := fun f ↦ RightMRBHom.ofIsRightMRBHom f.1 f.2,
    left_inv := by intro _; ext; rfl, right_inv := by intro _; ext; rfl,
    map_add' := by intro _ _; rfl, map_smul' := by intro _ _; rfl }

end RightHomAddSubgroup

/-! ### Bimodule-induced multiple Rota–Baxter module structures on $\mathrm{Hom}$ -/

section HomCodomainLeft

/-- Type wrapper equipping `RightMRBHom R mR nR` with the left $(R'', P''_\Omega)$-module structure
induced by an $(R'', P''_\Omega)$-$(R, P_\Omega)$-bimodule $(N, n_L, n_R)$ via
$(r'' \cdot \varphi)(m) = r'' \cdot \varphi(m)$. -/
structure RightHomCodomainLeft {k Ω M N : Type*} (R'' R : Type*)
    [CommRing k] [Ring R''] [Algebra k R''] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module R'' N] [Module Rᵐᵒᵖ N]
    [IsScalarTower k R'' N] [IsScalarTower k Rᵐᵒᵖ N] [SMulCommClass R'' Rᵐᵒᵖ N]
    {wt : Ω → k} {P'' : Ω → R'' →ₗ[k] R''} {P : Ω → R →ₗ[k] R}
    (mR : Ω → M →ₗ[k] M) (nL nR : Ω → N →ₗ[k] N) (hN : IsMRBBimodule wt P'' P nL nR) where
  /-- Underlying bundled right $(R, P_\Omega)$-module homomorphism. -/
  toRightMRBHom : RightMRBHom R mR nR

variable {k Ω R'' R M N : Type*}
  [CommRing k] [Ring R''] [Algebra k R''] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module R'' N] [Module Rᵐᵒᵖ N]
  [IsScalarTower k R'' N] [IsScalarTower k Rᵐᵒᵖ N] [SMulCommClass R'' Rᵐᵒᵖ N]
  {wt : Ω → k} {P'' : Ω → R'' →ₗ[k] R''} {P : Ω → R →ₗ[k] R}

namespace RightHomCodomainLeft

variable {mR : Ω → M →ₗ[k] M} {nL nR : Ω → N →ₗ[k] N} {hN : IsMRBBimodule wt P'' P nL nR}

lemma toRightMRBHom_injective :
    Function.Injective (toRightMRBHom : RightHomCodomainLeft R'' R mR nL nR hN → _)
  | ⟨_⟩, ⟨_⟩, rfl => rfl

instance instFunLike : FunLike (RightHomCodomainLeft R'' R mR nL nR hN) M N where
  coe φ := φ.toRightMRBHom
  coe_injective _ _ h := by exact toRightMRBHom_injective (DFunLike.coe_injective h)

instance instLinearMapClass :
    LinearMapClass (RightHomCodomainLeft R'' R mR nL nR hN) Rᵐᵒᵖ M N where
  map_add φ := by exact map_add φ.toRightMRBHom
  map_smulₛₗ φ := by exact map_smul φ.toRightMRBHom

@[ext]
theorem ext {φ ψ : RightHomCodomainLeft R'' R mR nL nR hN} (h : ∀ m : M, φ m = ψ m) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =]
lemma toRightMRBHom_apply (φ : RightHomCodomainLeft R'' R mR nL nR hN) (m : M) :
    φ.toRightMRBHom m = φ m := rfl
@[simp]
lemma mk_apply (φ : RightMRBHom R mR nR) (m : M) :
    (⟨φ⟩ : RightHomCodomainLeft R'' R mR nL nR hN) m = φ m := rfl

instance instZero : Zero (RightHomCodomainLeft R'' R mR nL nR hN) := ⟨⟨0⟩⟩
instance instAdd : Add (RightHomCodomainLeft R'' R mR nL nR hN) :=
  ⟨fun φ ψ ↦ ⟨φ.toRightMRBHom + ψ.toRightMRBHom⟩⟩
instance instNeg : Neg (RightHomCodomainLeft R'' R mR nL nR hN) := ⟨fun φ ↦ ⟨-φ.toRightMRBHom⟩⟩
instance instSub : Sub (RightHomCodomainLeft R'' R mR nL nR hN) :=
  ⟨fun φ ψ ↦ ⟨φ.toRightMRBHom - ψ.toRightMRBHom⟩⟩
instance instSMulNat : SMul ℕ (RightHomCodomainLeft R'' R mR nL nR hN) :=
  ⟨fun c φ ↦ ⟨c • φ.toRightMRBHom⟩⟩
instance instSMulInt : SMul ℤ (RightHomCodomainLeft R'' R mR nL nR hN) :=
  ⟨fun z φ ↦ ⟨z • φ.toRightMRBHom⟩⟩
instance instSMulK : SMul k (RightHomCodomainLeft R'' R mR nL nR hN) :=
  ⟨fun c φ ↦ ⟨c • φ.toRightMRBHom⟩⟩

@[simp, grind =] lemma zero_apply (m : M) : (0 : RightHomCodomainLeft R'' R mR nL nR hN) m = 0 :=
  rfl
@[simp, grind =] lemma add_apply (φ ψ : RightHomCodomainLeft R'' R mR nL nR hN) (m : M) :
    (φ + ψ) m = φ m + ψ m := rfl
@[simp, grind =] lemma neg_apply (φ : RightHomCodomainLeft R'' R mR nL nR hN) (m : M) :
    (-φ) m = -φ m := rfl
@[simp, grind =] lemma sub_apply (φ ψ : RightHomCodomainLeft R'' R mR nL nR hN) (m : M) :
    (φ - ψ) m = φ m - ψ m := rfl
@[simp, grind =] lemma smul_k_apply (c : k) (φ : RightHomCodomainLeft R'' R mR nL nR hN) (m : M) :
    (c • φ) m = c • φ m := rfl

instance instAddCommGroup : AddCommGroup (RightHomCodomainLeft R'' R mR nL nR hN) :=
  toRightMRBHom_injective.addCommGroup toRightMRBHom
    (by rfl) (by intro _ _; rfl) (by intro _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)

instance instModuleK : Module k (RightHomCodomainLeft R'' R mR nL nR hN) :=
  toRightMRBHom_injective.module k ⟨⟨toRightMRBHom, by rfl⟩, by intro _ _; rfl⟩ (by intro _ _; rfl)

/-- Canonical $k$-linear equivalence between `RightHomCodomainLeft` and `RightMRBHom R mR nR`. -/
def toRightMRBHomLinearEquiv :
    RightHomCodomainLeft R'' R mR nL nR hN ≃ₗ[k] RightMRBHom R mR nR :=
  { toFun := toRightMRBHom, invFun := mk, left_inv := by intro _; rfl,
    right_inv := by intro _; rfl, map_add' := by intro _ _; rfl, map_smul' := by intro _ _; rfl }

@[simp, grind =] lemma toRightMRBHomLinearEquiv_apply (φ : RightHomCodomainLeft R'' R mR nL nR hN) :
    toRightMRBHomLinearEquiv φ = φ.toRightMRBHom := rfl
@[simp, grind =] lemma toRightMRBHomLinearEquiv_symm_apply (φ : RightMRBHom R mR nR) :
    (toRightMRBHomLinearEquiv (R'' := R'') (hN := hN)).symm φ = ⟨φ⟩ := rfl

instance instSMul : SMul R'' (RightHomCodomainLeft R'' R mR nL nR hN) where
  smul r'' φ :=
    ⟨{ toFun := fun m ↦ r'' • φ m
       map_add' := by intro x y; rw [map_add, smul_add]
       map_smul' := by intro r m; simp only [RingHom.id_apply, map_smul, smul_comm r'' r (φ m)]
       map_op' := by
         intro ω m; change r'' • φ.toRightMRBHom (mR ω m) = nR ω (r'' • φ.toRightMRBHom m)
         rw [φ.toRightMRBHom.map_op, hN.rightOp_smul_left] }⟩

@[simp, grind =] lemma smul_apply (r'' : R'') (φ : RightHomCodomainLeft R'' R mR nL nR hN) (m : M) :
    (r'' • φ) m = r'' • φ m := rfl

/-- Left $R''$-module structure on `RightHomCodomainLeft` via $(r'' \cdot \varphi)(m) = r'' \cdot
\varphi(m)$. -/
instance instModule : Module R'' (RightHomCodomainLeft R'' R mR nL nR hN) :=
  DFunLike.coe_injective.module R'' ⟨⟨DFunLike.coe, by rfl⟩, by intro _ _; rfl⟩ (by intro _ _; rfl)

instance instIsScalarTower : IsScalarTower k R'' (RightHomCodomainLeft R'' R mR nL nR hN) :=
  ⟨fun c r'' φ ↦ ext fun m ↦ smul_assoc c r'' (φ m)⟩

end RightHomCodomainLeft

/-- Induced $k$-linear operator family $\mathfrak{q}_\omega(\varphi)(m) = n_L(\omega, \varphi(m))$
on `RightHomCodomainLeft`. -/
def homCodomainLeftOp (mR : Ω → M →ₗ[k] M) {nL nR : Ω → N →ₗ[k] N}
    (hN : IsMRBBimodule wt P'' P nL nR) (ω : Ω) :
    RightHomCodomainLeft R'' R mR nL nR hN →ₗ[k] RightHomCodomainLeft R'' R mR nL nR hN where
  toFun φ :=
    ⟨{ toFun := fun m ↦ nL ω (φ m)
       map_add' := by intro x y; rw [map_add, map_add]
       map_smul' := by
         intro r m; simp only [RingHom.id_apply, map_smul]
         rw [← MulOpposite.op_unop r, hN.leftOp_smul_right]
       map_op' := by
         intro ω' m; change nL ω (φ.toRightMRBHom (mR ω' m)) = nR ω' (nL ω (φ.toRightMRBHom m))
         rw [φ.toRightMRBHom.map_op, ← hN.op_comm] }⟩
  map_add' φ ψ := by exact RightHomCodomainLeft.ext fun m ↦ map_add (nL ω) (φ m) (ψ m)
  map_smul' c φ := by exact RightHomCodomainLeft.ext fun m ↦ map_smul (nL ω) c (φ m)

@[simp, grind =] lemma homCodomainLeftOp_apply (mR : Ω → M →ₗ[k] M) {nL nR : Ω → N →ₗ[k] N}
    (hN : IsMRBBimodule wt P'' P nL nR) (ω : Ω)
    (φ : RightHomCodomainLeft R'' R mR nL nR hN) (m : M) :
    homCodomainLeftOp mR hN ω φ m = nL ω (φ m) := rfl

/-- If $M$ is a right $\Omega$-operated $R$-module and $N$ is an $(R'', P''_\Omega)$-$(R,
P_\Omega)$-bimodule, then $\mathrm{Hom}_{(R, P_\Omega)}(M, N)$ equipped with `homCodomainLeftOp` is
a left $(R'', P''_\Omega)$-module. -/
theorem IsMRBBimodule.isLeftMRBModule_rightHomCodomainLeft (mR : Ω → M →ₗ[k] M)
    {nL nR : Ω → N →ₗ[k] N} (hN : IsMRBBimodule wt P'' P nL nR) :
    IsLeftMRBModule wt P'' (homCodomainLeftOp mR hN) :=
  fun α β r'' φ ↦ RightHomCodomainLeft.ext fun m ↦ hN.left α β r'' (φ m)

end HomCodomainLeft

section HomCodomainRight

/-- Type wrapper equipping `LeftMRBHom R mL nL` with the right $(R'', P''_\Omega)$-module structure
induced by an $(R, P_\Omega)$-$(R'', P''_\Omega)$-bimodule $(N, n_L, n_R)$ via
$(\varphi \cdot r'')(m) = \varphi(m) \cdot r''$. -/
structure LeftHomCodomainRight {k Ω M N : Type*} (R'' R : Type*)
    [CommRing k] [Ring R''] [Algebra k R''] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M]
    [AddCommGroup N] [Module k N] [Module R N] [Module R''ᵐᵒᵖ N]
    [IsScalarTower k R N] [IsScalarTower k R''ᵐᵒᵖ N] [SMulCommClass R R''ᵐᵒᵖ N]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {P'' : Ω → R'' →ₗ[k] R''}
    (mL : Ω → M →ₗ[k] M) (nL nR : Ω → N →ₗ[k] N) (hN : IsMRBBimodule wt P P'' nL nR) where
  /-- Underlying bundled left $(R, P_\Omega)$-module homomorphism. -/
  toLeftMRBHom : LeftMRBHom R mL nL

variable {k Ω R'' R M N : Type*}
  [CommRing k] [Ring R''] [Algebra k R''] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M]
  [AddCommGroup N] [Module k N] [Module R N] [Module R''ᵐᵒᵖ N]
  [IsScalarTower k R N] [IsScalarTower k R''ᵐᵒᵖ N] [SMulCommClass R R''ᵐᵒᵖ N]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {P'' : Ω → R'' →ₗ[k] R''}

namespace LeftHomCodomainRight

variable {mL : Ω → M →ₗ[k] M} {nL nR : Ω → N →ₗ[k] N} {hN : IsMRBBimodule wt P P'' nL nR}

lemma toLeftMRBHom_injective :
    Function.Injective (toLeftMRBHom : LeftHomCodomainRight R'' R mL nL nR hN → _)
  | ⟨_⟩, ⟨_⟩, rfl => rfl

instance instFunLike : FunLike (LeftHomCodomainRight R'' R mL nL nR hN) M N where
  coe φ := φ.toLeftMRBHom
  coe_injective _ _ h := by exact toLeftMRBHom_injective (DFunLike.coe_injective h)

instance instLinearMapClass : LinearMapClass (LeftHomCodomainRight R'' R mL nL nR hN) R M N where
  map_add φ := by exact map_add φ.toLeftMRBHom
  map_smulₛₗ φ := by exact map_smul φ.toLeftMRBHom

@[ext] theorem ext {φ ψ : LeftHomCodomainRight R'' R mL nL nR hN} (h : ∀ m : M, φ m = ψ m) :
    φ = ψ := DFunLike.ext φ ψ h

@[simp, grind =] lemma toLeftMRBHom_apply (φ : LeftHomCodomainRight R'' R mL nL nR hN) (m : M) :
    φ.toLeftMRBHom m = φ m := rfl
@[simp] lemma mk_apply (φ : LeftMRBHom R mL nL) (m : M) :
    (⟨φ⟩ : LeftHomCodomainRight R'' R mL nL nR hN) m = φ m := rfl

instance instZero : Zero (LeftHomCodomainRight R'' R mL nL nR hN) := ⟨⟨0⟩⟩
instance instAdd : Add (LeftHomCodomainRight R'' R mL nL nR hN) :=
  ⟨fun φ ψ ↦ ⟨φ.toLeftMRBHom + ψ.toLeftMRBHom⟩⟩
instance instNeg : Neg (LeftHomCodomainRight R'' R mL nL nR hN) := ⟨fun φ ↦ ⟨-φ.toLeftMRBHom⟩⟩
instance instSub : Sub (LeftHomCodomainRight R'' R mL nL nR hN) :=
  ⟨fun φ ψ ↦ ⟨φ.toLeftMRBHom - ψ.toLeftMRBHom⟩⟩
instance instSMulNat : SMul ℕ (LeftHomCodomainRight R'' R mL nL nR hN) :=
  ⟨fun c φ ↦ ⟨c • φ.toLeftMRBHom⟩⟩
instance instSMulInt : SMul ℤ (LeftHomCodomainRight R'' R mL nL nR hN) :=
  ⟨fun z φ ↦ ⟨z • φ.toLeftMRBHom⟩⟩
instance instSMulK : SMul k (LeftHomCodomainRight R'' R mL nL nR hN) :=
  ⟨fun c φ ↦ ⟨c • φ.toLeftMRBHom⟩⟩

@[simp, grind =] lemma zero_apply (m : M) : (0 : LeftHomCodomainRight R'' R mL nL nR hN) m = 0 :=
  rfl
@[simp, grind =] lemma add_apply (φ ψ : LeftHomCodomainRight R'' R mL nL nR hN) (m : M) :
    (φ + ψ) m = φ m + ψ m := rfl
@[simp, grind =] lemma neg_apply (φ : LeftHomCodomainRight R'' R mL nL nR hN) (m : M) :
    (-φ) m = -φ m := rfl
@[simp, grind =] lemma sub_apply (φ ψ : LeftHomCodomainRight R'' R mL nL nR hN) (m : M) :
    (φ - ψ) m = φ m - ψ m := rfl
@[simp, grind =] lemma smul_k_apply (c : k) (φ : LeftHomCodomainRight R'' R mL nL nR hN) (m : M) :
    (c • φ) m = c • φ m := rfl

instance instAddCommGroup : AddCommGroup (LeftHomCodomainRight R'' R mL nL nR hN) :=
  toLeftMRBHom_injective.addCommGroup toLeftMRBHom
    (by rfl) (by intro _ _; rfl) (by intro _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)

instance instModuleK : Module k (LeftHomCodomainRight R'' R mL nL nR hN) :=
  toLeftMRBHom_injective.module k ⟨⟨toLeftMRBHom, by rfl⟩, by intro _ _; rfl⟩ (by intro _ _; rfl)

/-- Canonical $k$-linear equivalence between `LeftHomCodomainRight` and `LeftMRBHom R mL nL`. -/
def toLeftMRBHomLinearEquiv :
    LeftHomCodomainRight R'' R mL nL nR hN ≃ₗ[k] LeftMRBHom R mL nL :=
  { toFun := toLeftMRBHom, invFun := mk, left_inv := by intro _; rfl,
    right_inv := by intro _; rfl, map_add' := by intro _ _; rfl, map_smul' := by intro _ _; rfl }

@[simp, grind =] lemma toLeftMRBHomLinearEquiv_apply (φ : LeftHomCodomainRight R'' R mL nL nR hN) :
    toLeftMRBHomLinearEquiv φ = φ.toLeftMRBHom := rfl
@[simp, grind =] lemma toLeftMRBHomLinearEquiv_symm_apply (φ : LeftMRBHom R mL nL) :
    (toLeftMRBHomLinearEquiv (R'' := R'') (hN := hN)).symm φ = ⟨φ⟩ := rfl

instance instSMul : SMul R''ᵐᵒᵖ (LeftHomCodomainRight R'' R mL nL nR hN) where
  smul r'' φ :=
    ⟨{ toFun := fun m ↦ r'' • φ m
       map_add' := by intro x y; rw [map_add, smul_add]
       map_smul' := by intro r m; simp only [RingHom.id_apply, map_smul, smul_comm r r'' (φ m)]
       map_op' := by
         intro ω m; change r'' • φ.toLeftMRBHom (mL ω m) = nL ω (r'' • φ.toLeftMRBHom m)
         rw [φ.toLeftMRBHom.map_op, ← MulOpposite.op_unop r'', hN.leftOp_smul_right] }⟩

@[simp, grind =]
lemma smul_apply (r'' : R''ᵐᵒᵖ) (φ : LeftHomCodomainRight R'' R mL nL nR hN) (m : M) :
    (r'' • φ) m = r'' • φ m := rfl

/-- Right $R''$-module structure (`Module R''ᵐᵒᵖ`) on `LeftHomCodomainRight` via
$(\varphi \cdot r'')(m) = \varphi(m) \cdot r''$. -/
instance instModule : Module R''ᵐᵒᵖ (LeftHomCodomainRight R'' R mL nL nR hN) :=
  DFunLike.coe_injective.module R''ᵐᵒᵖ
    ⟨⟨DFunLike.coe, by rfl⟩, by intro _ _; rfl⟩ (by intro _ _; rfl)

instance instIsScalarTower : IsScalarTower k R''ᵐᵒᵖ (LeftHomCodomainRight R'' R mL nL nR hN) :=
  ⟨fun c r'' φ ↦ ext fun m ↦ smul_assoc c r'' (φ m)⟩

end LeftHomCodomainRight

/-- Induced $k$-linear operator family $\mathfrak{q}_\omega(\varphi)(m) = n_R(\omega, \varphi(m))$
on `LeftHomCodomainRight`. -/
def homCodomainRightOp (mL : Ω → M →ₗ[k] M) {nL nR : Ω → N →ₗ[k] N}
    (hN : IsMRBBimodule wt P P'' nL nR) (ω : Ω) :
    LeftHomCodomainRight R'' R mL nL nR hN →ₗ[k] LeftHomCodomainRight R'' R mL nL nR hN where
  toFun φ :=
    ⟨{ toFun := fun m ↦ nR ω (φ m)
       map_add' := by intro x y; rw [map_add, map_add]
       map_smul' := by
         intro r m; simp only [RingHom.id_apply, map_smul]; exact hN.rightOp_smul_left ω r (φ m)
       map_op' := by
         intro ω' m; change nR ω (φ.toLeftMRBHom (mL ω' m)) = nL ω' (nR ω (φ.toLeftMRBHom m))
         rw [φ.toLeftMRBHom.map_op, hN.op_comm] }⟩
  map_add' φ ψ := by exact LeftHomCodomainRight.ext fun m ↦ map_add (nR ω) (φ m) (ψ m)
  map_smul' c φ := by exact LeftHomCodomainRight.ext fun m ↦ map_smul (nR ω) c (φ m)

@[simp, grind =] lemma homCodomainRightOp_apply (mL : Ω → M →ₗ[k] M) {nL nR : Ω → N →ₗ[k] N}
    (hN : IsMRBBimodule wt P P'' nL nR) (ω : Ω)
    (φ : LeftHomCodomainRight R'' R mL nL nR hN) (m : M) :
    homCodomainRightOp mL hN ω φ m = nR ω (φ m) := rfl

/-- If $M$ is a left $\Omega$-operated $R$-module and $N$ is an $(R, P_\Omega)$-$(R'',
P''_\Omega)$-bimodule, then $\mathrm{Hom}_{(R, P_\Omega)}(M, N)$ equipped with `homCodomainRightOp`
is a right $(R'', P''_\Omega)$-module. -/
theorem IsMRBBimodule.isRightMRBModule_leftHomCodomainRight (mL : Ω → M →ₗ[k] M)
    {nL nR : Ω → N →ₗ[k] N} (hN : IsMRBBimodule wt P P'' nL nR) :
    IsRightMRBModule wt P'' (homCodomainRightOp mL hN) :=
  fun α β r'' φ ↦ LeftHomCodomainRight.ext fun m ↦ hN.right α β r'' (φ m)

end HomCodomainRight

section HomDomainLeft

/-- Type wrapper equipping `LeftMRBHom R mL nL` with the left $(R', P'_\Omega)$-module structure
induced by an $(R, P_\Omega)$-$(R', P'_\Omega)$-bimodule $(M, m_L, m_R)$ via
$(r' \cdot \varphi)(m) = \varphi(m \cdot r')$. -/
structure LeftHomDomainLeft {k Ω M N : Type*} (R' R : Type*)
    [CommRing k] [Ring R'] [Algebra k R'] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [Module R'ᵐᵒᵖ M]
    [IsScalarTower k R M] [IsScalarTower k R'ᵐᵒᵖ M] [SMulCommClass R R'ᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module R N]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {P' : Ω → R' →ₗ[k] R'}
    (mL mR : Ω → M →ₗ[k] M) (nL : Ω → N →ₗ[k] N) (hM : IsMRBBimodule wt P P' mL mR) where
  /-- Underlying bundled left $(R, P_\Omega)$-module homomorphism. -/
  toLeftMRBHom : LeftMRBHom R mL nL

variable {k Ω R' R M N N' : Type*}
  [CommRing k] [Ring R'] [Algebra k R'] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [Module R'ᵐᵒᵖ M]
  [IsScalarTower k R M] [IsScalarTower k R'ᵐᵒᵖ M] [SMulCommClass R R'ᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module R N]
  [AddCommGroup N'] [Module k N'] [Module R N']
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {P' : Ω → R' →ₗ[k] R'}

namespace LeftHomDomainLeft

variable {mL mR : Ω → M →ₗ[k] M} {nL : Ω → N →ₗ[k] N} {hM : IsMRBBimodule wt P P' mL mR}

lemma toLeftMRBHom_injective :
    Function.Injective (toLeftMRBHom : LeftHomDomainLeft R' R mL mR nL hM → _)
  | ⟨_⟩, ⟨_⟩, rfl => rfl

instance instFunLike : FunLike (LeftHomDomainLeft R' R mL mR nL hM) M N where
  coe φ := φ.toLeftMRBHom
  coe_injective _ _ h := by exact toLeftMRBHom_injective (DFunLike.coe_injective h)

instance instLinearMapClass : LinearMapClass (LeftHomDomainLeft R' R mL mR nL hM) R M N where
  map_add φ := by exact map_add φ.toLeftMRBHom
  map_smulₛₗ φ := by exact map_smul φ.toLeftMRBHom

@[ext] theorem ext {φ ψ : LeftHomDomainLeft R' R mL mR nL hM} (h : ∀ m : M, φ m = ψ m) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =] lemma toLeftMRBHom_apply (φ : LeftHomDomainLeft R' R mL mR nL hM) (m : M) :
    φ.toLeftMRBHom m = φ m := rfl
@[simp] lemma mk_apply (φ : LeftMRBHom R mL nL) (m : M) :
    (⟨φ⟩ : LeftHomDomainLeft R' R mL mR nL hM) m = φ m := rfl

lemma map_smul_of_tower [IsScalarTower k R N] (φ : LeftHomDomainLeft R' R mL mR nL hM)
    (c : k) (m : M) : φ (c • m) = c • φ m := φ.toLeftMRBHom.map_smul_of_tower c m

instance instZero : Zero (LeftHomDomainLeft R' R mL mR nL hM) := ⟨⟨0⟩⟩
instance instAdd : Add (LeftHomDomainLeft R' R mL mR nL hM) :=
  ⟨fun φ ψ ↦ ⟨φ.toLeftMRBHom + ψ.toLeftMRBHom⟩⟩
instance instNeg : Neg (LeftHomDomainLeft R' R mL mR nL hM) := ⟨fun φ ↦ ⟨-φ.toLeftMRBHom⟩⟩
instance instSub : Sub (LeftHomDomainLeft R' R mL mR nL hM) :=
  ⟨fun φ ψ ↦ ⟨φ.toLeftMRBHom - ψ.toLeftMRBHom⟩⟩
instance instSMulNat : SMul ℕ (LeftHomDomainLeft R' R mL mR nL hM) :=
  ⟨fun c φ ↦ ⟨c • φ.toLeftMRBHom⟩⟩
instance instSMulInt : SMul ℤ (LeftHomDomainLeft R' R mL mR nL hM) :=
  ⟨fun z φ ↦ ⟨z • φ.toLeftMRBHom⟩⟩
instance instSMulK [IsScalarTower k R N] : SMul k (LeftHomDomainLeft R' R mL mR nL hM) :=
  ⟨fun c φ ↦ ⟨c • φ.toLeftMRBHom⟩⟩

@[simp, grind =] lemma zero_apply (m : M) : (0 : LeftHomDomainLeft R' R mL mR nL hM) m = 0 := rfl
@[simp, grind =] lemma add_apply (φ ψ : LeftHomDomainLeft R' R mL mR nL hM) (m : M) :
    (φ + ψ) m = φ m + ψ m := rfl
@[simp, grind =] lemma neg_apply (φ : LeftHomDomainLeft R' R mL mR nL hM) (m : M) :
    (-φ) m = -φ m := rfl
@[simp, grind =] lemma sub_apply (φ ψ : LeftHomDomainLeft R' R mL mR nL hM) (m : M) :
    (φ - ψ) m = φ m - ψ m := rfl
@[simp, grind =]
lemma smul_k_apply [IsScalarTower k R N] (c : k) (φ : LeftHomDomainLeft R' R mL mR nL hM) (m : M) :
    (c • φ) m = c • φ m := rfl

instance instAddCommGroup : AddCommGroup (LeftHomDomainLeft R' R mL mR nL hM) :=
  toLeftMRBHom_injective.addCommGroup toLeftMRBHom
    (by rfl) (by intro _ _; rfl) (by intro _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)

instance instModuleK [IsScalarTower k R N] : Module k (LeftHomDomainLeft R' R mL mR nL hM) :=
  toLeftMRBHom_injective.module k ⟨⟨toLeftMRBHom, by rfl⟩, by intro _ _; rfl⟩ (by intro _ _; rfl)

/-- Canonical $k$-linear equivalence between `LeftHomDomainLeft` and `LeftMRBHom R mL nL`. -/
def toLeftMRBHomLinearEquiv [IsScalarTower k R N] :
    LeftHomDomainLeft R' R mL mR nL hM ≃ₗ[k] LeftMRBHom R mL nL :=
  { toFun := toLeftMRBHom, invFun := mk, left_inv := by intro _; rfl,
    right_inv := by intro _; rfl, map_add' := by intro _ _; rfl, map_smul' := by intro _ _; rfl }

@[simp, grind =] lemma toLeftMRBHomLinearEquiv_apply [IsScalarTower k R N]
    (φ : LeftHomDomainLeft R' R mL mR nL hM) : toLeftMRBHomLinearEquiv φ = φ.toLeftMRBHom := rfl
@[simp, grind =] lemma toLeftMRBHomLinearEquiv_symm_apply [IsScalarTower k R N]
    (φ : LeftMRBHom R mL nL) : (toLeftMRBHomLinearEquiv (R' := R') (hM := hM)).symm φ = ⟨φ⟩ := rfl

/-- Left $R'$-module structure on `LeftHomDomainLeft` via $(r' \cdot \varphi)(m) = \varphi(m \cdot
r')$. -/
instance instModule : Module R' (LeftHomDomainLeft R' R mL mR nL hM) where
  smul r' φ :=
    ⟨{ toFun := fun m ↦ φ (MulOpposite.op r' • m)
       map_add' := by intro x y; rw [smul_add, map_add]
       map_smul' := by
         intro r m; simp only [RingHom.id_apply]; rw [← smul_comm r (MulOpposite.op r') m, map_smul]
       map_op' := by
         intro ω m
         change φ.toLeftMRBHom (MulOpposite.op r' • mL ω m) =
           nL ω (φ.toLeftMRBHom (MulOpposite.op r' • m))
         rw [← hM.leftOp_smul_right, φ.toLeftMRBHom.map_op] }⟩
  one_smul φ := by
    exact ext fun m ↦ by
      change φ (MulOpposite.op (1 : R') • m) = φ m; rw [MulOpposite.op_one, one_smul]
  mul_smul r₁ r₂ φ := by
    exact ext fun m ↦ by
      change φ (MulOpposite.op (r₁ * r₂) • m) = φ (MulOpposite.op r₂ • (MulOpposite.op r₁ • m))
      rw [MulOpposite.op_mul, mul_smul]
  smul_zero _ := by exact ext fun _ ↦ rfl
  smul_add _ _ _ := by exact ext fun _ ↦ rfl
  add_smul r₁ r₂ φ := by
    exact ext fun m ↦ by
      change φ (MulOpposite.op (r₁ + r₂) • m) =
        φ (MulOpposite.op r₁ • m) + φ (MulOpposite.op r₂ • m)
      rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul φ := by
    exact ext fun m ↦ by
      change φ (MulOpposite.op (0 : R') • m) = 0; rw [MulOpposite.op_zero, zero_smul, map_zero]

@[simp, grind =] lemma smul_apply (r' : R') (φ : LeftHomDomainLeft R' R mL mR nL hM) (m : M) :
    (r' • φ) m = φ (MulOpposite.op r' • m) := rfl

instance instIsScalarTower [IsScalarTower k R N] :
    IsScalarTower k R' (LeftHomDomainLeft R' R mL mR nL hM) where
  smul_assoc c r' φ := by
    ext m; change φ (MulOpposite.op (c • r') • m) = c • φ (MulOpposite.op r' • m)
    rw [MulOpposite.op_smul, smul_assoc, φ.map_smul_of_tower]

end LeftHomDomainLeft

/-- Induced $k$-linear operator family $\mathfrak{q}_\omega(\varphi)(m) = \varphi(m_R(\omega, m))$
on `LeftHomDomainLeft`. -/
def homDomainLeftOp [IsScalarTower k R N] {mL mR : Ω → M →ₗ[k] M}
    (hM : IsMRBBimodule wt P P' mL mR) (nL : Ω → N →ₗ[k] N) (ω : Ω) :
    LeftHomDomainLeft R' R mL mR nL hM →ₗ[k] LeftHomDomainLeft R' R mL mR nL hM where
  toFun φ :=
    ⟨{ toFun := fun m ↦ φ (mR ω m)
       map_add' := by intro x y; rw [map_add, map_add]
       map_smul' := by intro r m; simp only [RingHom.id_apply]; rw [hM.rightOp_smul_left, map_smul]
       map_op' := by
         intro ω' m; change φ.toLeftMRBHom (mR ω (mL ω' m)) = nL ω' (φ.toLeftMRBHom (mR ω m))
         rw [hM.op_comm, φ.toLeftMRBHom.map_op] }⟩
  map_add' _ _ := by exact LeftHomDomainLeft.ext fun _ ↦ rfl
  map_smul' _ _ := by exact LeftHomDomainLeft.ext fun _ ↦ rfl

@[simp, grind =] lemma homDomainLeftOp_apply [IsScalarTower k R N] {mL mR : Ω → M →ₗ[k] M}
    (hM : IsMRBBimodule wt P P' mL mR) (nL : Ω → N →ₗ[k] N) (ω : Ω)
    (φ : LeftHomDomainLeft R' R mL mR nL hM) (m : M) :
    homDomainLeftOp hM nL ω φ m = φ (mR ω m) := rfl

/-- If $M$ is an $(R, P_\Omega)$-$(R', P'_\Omega)$-bimodule and $N$ is a left $\Omega$-operated
$R$-module, then $\mathrm{Hom}_{(R, P_\Omega)}(M, N)$ equipped with `homDomainLeftOp` is a left
$(R', P'_\Omega)$-module. -/
theorem IsMRBBimodule.isLeftMRBModule_leftHomDomainLeft [IsScalarTower k R N]
    {mL mR : Ω → M →ₗ[k] M} (hM : IsMRBBimodule wt P P' mL mR) (nL : Ω → N →ₗ[k] N) :
    IsLeftMRBModule wt P' (homDomainLeftOp hM nL) := by
  intro α β r' φ; ext m
  simp only [LeftHomDomainLeft.smul_apply, LeftHomDomainLeft.add_apply,
    LeftHomDomainLeft.smul_k_apply, homDomainLeftOp_apply]
  rw [hM.right α β r' m, map_add, map_add, map_add, φ.map_smul_of_tower, φ.map_smul_of_tower]

/-- Covariant postcomposition along `g : LeftMRBHom R nL n'L` induces a bundled `LeftMRBHom R'`
on `LeftHomDomainLeft`. -/
def LeftHomDomainLeft.mapCodomain [IsScalarTower k R N] [IsScalarTower k R N']
    {mL mR : Ω → M →ₗ[k] M} {nL : Ω → N →ₗ[k] N} {n'L : Ω → N' →ₗ[k] N'}
    (hM : IsMRBBimodule wt P P' mL mR) (g : LeftMRBHom R nL n'L) :
    LeftMRBHom R' (homDomainLeftOp hM nL) (homDomainLeftOp hM n'L) :=
  { toFun := fun φ ↦ ⟨g.comp φ.toLeftMRBHom⟩,
    map_add' := fun φ ψ ↦ by exact LeftHomDomainLeft.ext fun m ↦ map_add g (φ m) (ψ m),
    map_smul' := fun _ _ ↦ by exact LeftHomDomainLeft.ext fun _ ↦ rfl,
    map_op' := fun _ _ ↦ by exact LeftHomDomainLeft.ext fun _ ↦ rfl }

@[simp, grind =] lemma LeftHomDomainLeft.mapCodomain_apply
    [IsScalarTower k R N] [IsScalarTower k R N']
    {mL mR : Ω → M →ₗ[k] M} {nL : Ω → N →ₗ[k] N} {n'L : Ω → N' →ₗ[k] N'}
    (hM : IsMRBBimodule wt P P' mL mR) (g : LeftMRBHom R nL n'L)
    (φ : LeftHomDomainLeft R' R mL mR nL hM) (m : M) :
    LeftHomDomainLeft.mapCodomain hM g φ m = g (φ m) := rfl

end HomDomainLeft

section HomDomainRight

/-- Type wrapper equipping `RightMRBHom R mR nR` with the right $(R', P'_\Omega)$-module structure
induced by an $(R', P'_\Omega)$-$(R, P_\Omega)$-bimodule $(M, m_L, m_R)$ via
$(\varphi \cdot r')(m) = \varphi(r' \cdot m)$. -/
structure RightHomDomainRight {k Ω M N : Type*} (R' R : Type*)
    [CommRing k] [Ring R'] [Algebra k R'] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R' M] [Module Rᵐᵒᵖ M]
    [IsScalarTower k R' M] [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R' Rᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
    {wt : Ω → k} {P' : Ω → R' →ₗ[k] R'} {P : Ω → R →ₗ[k] R}
    (mL mR : Ω → M →ₗ[k] M) (nR : Ω → N →ₗ[k] N) (hM : IsMRBBimodule wt P' P mL mR) where
  /-- Underlying bundled right $(R, P_\Omega)$-module homomorphism. -/
  toRightMRBHom : RightMRBHom R mR nR

variable {k Ω R' R M N N' N'' : Type*}
  [CommRing k] [Ring R'] [Algebra k R'] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R' M] [Module Rᵐᵒᵖ M]
  [IsScalarTower k R' M] [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R' Rᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
  [AddCommGroup N'] [Module k N'] [Module Rᵐᵒᵖ N']
  [AddCommGroup N''] [Module k N''] [Module Rᵐᵒᵖ N'']
  {wt : Ω → k} {P' : Ω → R' →ₗ[k] R'} {P : Ω → R →ₗ[k] R}

namespace RightHomDomainRight

variable {mL mR : Ω → M →ₗ[k] M} {nR : Ω → N →ₗ[k] N} {hM : IsMRBBimodule wt P' P mL mR}

lemma toRightMRBHom_injective :
    Function.Injective (toRightMRBHom : RightHomDomainRight R' R mL mR nR hM → _)
  | ⟨_⟩, ⟨_⟩, rfl => rfl

instance instFunLike : FunLike (RightHomDomainRight R' R mL mR nR hM) M N where
  coe φ := φ.toRightMRBHom
  coe_injective _ _ h := by exact toRightMRBHom_injective (DFunLike.coe_injective h)

instance instLinearMapClass : LinearMapClass (RightHomDomainRight R' R mL mR nR hM) Rᵐᵒᵖ M N where
  map_add φ := by exact map_add φ.toRightMRBHom
  map_smulₛₗ φ := by exact map_smul φ.toRightMRBHom

@[ext] theorem ext {φ ψ : RightHomDomainRight R' R mL mR nR hM} (h : ∀ m : M, φ m = ψ m) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =] lemma toRightMRBHom_apply (φ : RightHomDomainRight R' R mL mR nR hM) (m : M) :
    φ.toRightMRBHom m = φ m := rfl
@[simp] lemma mk_apply (φ : RightMRBHom R mR nR) (m : M) :
    (⟨φ⟩ : RightHomDomainRight R' R mL mR nR hM) m = φ m := rfl

lemma map_smul_of_tower [IsScalarTower k Rᵐᵒᵖ N] (φ : RightHomDomainRight R' R mL mR nR hM)
    (c : k) (m : M) : φ (c • m) = c • φ m := φ.toRightMRBHom.map_smul_of_tower c m

instance instZero : Zero (RightHomDomainRight R' R mL mR nR hM) := ⟨⟨0⟩⟩
instance instAdd : Add (RightHomDomainRight R' R mL mR nR hM) :=
  ⟨fun φ ψ ↦ ⟨φ.toRightMRBHom + ψ.toRightMRBHom⟩⟩
instance instNeg : Neg (RightHomDomainRight R' R mL mR nR hM) := ⟨fun φ ↦ ⟨-φ.toRightMRBHom⟩⟩
instance instSub : Sub (RightHomDomainRight R' R mL mR nR hM) :=
  ⟨fun φ ψ ↦ ⟨φ.toRightMRBHom - ψ.toRightMRBHom⟩⟩
instance instSMulNat : SMul ℕ (RightHomDomainRight R' R mL mR nR hM) :=
  ⟨fun c φ ↦ ⟨c • φ.toRightMRBHom⟩⟩
instance instSMulInt : SMul ℤ (RightHomDomainRight R' R mL mR nR hM) :=
  ⟨fun z φ ↦ ⟨z • φ.toRightMRBHom⟩⟩
instance instSMulK [IsScalarTower k Rᵐᵒᵖ N] : SMul k (RightHomDomainRight R' R mL mR nR hM) :=
  ⟨fun c φ ↦ ⟨c • φ.toRightMRBHom⟩⟩

@[simp, grind =] lemma zero_apply (m : M) : (0 : RightHomDomainRight R' R mL mR nR hM) m = 0 := rfl
@[simp, grind =] lemma add_apply (φ ψ : RightHomDomainRight R' R mL mR nR hM) (m : M) :
    (φ + ψ) m = φ m + ψ m := rfl
@[simp, grind =] lemma neg_apply (φ : RightHomDomainRight R' R mL mR nR hM) (m : M) :
    (-φ) m = -φ m := rfl
@[simp, grind =] lemma sub_apply (φ ψ : RightHomDomainRight R' R mL mR nR hM) (m : M) :
    (φ - ψ) m = φ m - ψ m := rfl
@[simp, grind =] lemma smul_k_apply [IsScalarTower k Rᵐᵒᵖ N] (c : k)
    (φ : RightHomDomainRight R' R mL mR nR hM) (m : M) : (c • φ) m = c • φ m := rfl

instance instAddCommGroup : AddCommGroup (RightHomDomainRight R' R mL mR nR hM) :=
  toRightMRBHom_injective.addCommGroup toRightMRBHom
    (by rfl) (by intro _ _; rfl) (by intro _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)

instance instModuleK [IsScalarTower k Rᵐᵒᵖ N] :
    Module k (RightHomDomainRight R' R mL mR nR hM) :=
  toRightMRBHom_injective.module k ⟨⟨toRightMRBHom, by rfl⟩, by intro _ _; rfl⟩ (by intro _ _; rfl)

/-- Canonical $k$-linear equivalence between `RightHomDomainRight` and `RightMRBHom R mR nR`. -/
def toRightMRBHomLinearEquiv [IsScalarTower k Rᵐᵒᵖ N] :
    RightHomDomainRight R' R mL mR nR hM ≃ₗ[k] RightMRBHom R mR nR :=
  { toFun := toRightMRBHom, invFun := mk, left_inv := by intro _; rfl,
    right_inv := by intro _; rfl, map_add' := by intro _ _; rfl, map_smul' := by intro _ _; rfl }

@[simp, grind =] lemma toRightMRBHomLinearEquiv_apply [IsScalarTower k Rᵐᵒᵖ N]
    (φ : RightHomDomainRight R' R mL mR nR hM) :
    toRightMRBHomLinearEquiv φ = φ.toRightMRBHom := rfl
@[simp, grind =] lemma toRightMRBHomLinearEquiv_symm_apply [IsScalarTower k Rᵐᵒᵖ N]
    (φ : RightMRBHom R mR nR) : (toRightMRBHomLinearEquiv (R' := R') (hM := hM)).symm φ = ⟨φ⟩ :=
  rfl

/-- Right $R'$-module structure (`Module R'ᵐᵒᵖ`) on `RightHomDomainRight` via
$(\varphi \cdot r')(m) = \varphi(r' \cdot m)$. -/
instance instModule : Module R'ᵐᵒᵖ (RightHomDomainRight R' R mL mR nR hM) where
  smul r' φ :=
    ⟨{ toFun := fun m ↦ φ (MulOpposite.unop r' • m)
       map_add' := by intro x y; rw [smul_add, map_add]
       map_smul' := by
         intro r m; simp only [RingHom.id_apply]; rw [smul_comm (MulOpposite.unop r') r m, map_smul]
       map_op' := by
         intro ω m
         change φ.toRightMRBHom (MulOpposite.unop r' • mR ω m) =
           nR ω (φ.toRightMRBHom (MulOpposite.unop r' • m))
         rw [← hM.rightOp_smul_left, φ.toRightMRBHom.map_op] }⟩
  one_smul φ := by
    exact ext fun m ↦ by
      change φ (MulOpposite.unop (1 : R'ᵐᵒᵖ) • m) = φ m; rw [MulOpposite.unop_one, one_smul]
  mul_smul r₁ r₂ φ := by
    exact ext fun m ↦ by
      change φ (MulOpposite.unop (r₁ * r₂) • m) =
        φ (MulOpposite.unop r₂ • (MulOpposite.unop r₁ • m))
      rw [MulOpposite.unop_mul, mul_smul]
  smul_zero _ := by exact ext fun _ ↦ rfl
  smul_add _ _ _ := by exact ext fun _ ↦ rfl
  add_smul r₁ r₂ φ := by
    exact ext fun m ↦ by
      change φ (MulOpposite.unop (r₁ + r₂) • m) =
        φ (MulOpposite.unop r₁ • m) + φ (MulOpposite.unop r₂ • m)
      rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul φ := by
    exact ext fun m ↦ by
      change φ (MulOpposite.unop (0 : R'ᵐᵒᵖ) • m) = 0
      rw [MulOpposite.unop_zero, zero_smul, map_zero]

@[simp, grind =] lemma smul_apply (r' : R'ᵐᵒᵖ) (φ : RightHomDomainRight R' R mL mR nR hM) (m : M) :
    (r' • φ) m = φ (MulOpposite.unop r' • m) := rfl

instance instIsScalarTower [IsScalarTower k Rᵐᵒᵖ N] :
    IsScalarTower k R'ᵐᵒᵖ (RightHomDomainRight R' R mL mR nR hM) where
  smul_assoc c r' φ := by
    ext m; change φ (MulOpposite.unop (c • r') • m) = c • φ (MulOpposite.unop r' • m)
    rw [MulOpposite.unop_smul, smul_assoc, φ.map_smul_of_tower]

end RightHomDomainRight

section RightHomDomainRightOps

variable [IsScalarTower k Rᵐᵒᵖ N] [IsScalarTower k Rᵐᵒᵖ N'] [IsScalarTower k Rᵐᵒᵖ N'']
  {mL mR : Ω → M →ₗ[k] M} {nR : Ω → N →ₗ[k] N}
  {n'R : Ω → N' →ₗ[k] N'} {n''R : Ω → N'' →ₗ[k] N''}

/-- Induced $k$-linear operator family $\mathfrak{q}_\omega(\varphi)(m) = \varphi(m_L(\omega, m))$
on `RightHomDomainRight`. -/
def homDomainRightOp (hM : IsMRBBimodule wt P' P mL mR) (nR : Ω → N →ₗ[k] N) (ω : Ω) :
    RightHomDomainRight R' R mL mR nR hM →ₗ[k] RightHomDomainRight R' R mL mR nR hM where
  toFun φ :=
    ⟨{ toFun := fun m ↦ φ (mL ω m)
       map_add' := by intro x y; rw [map_add, map_add]
       map_smul' := by
         intro r m; simp only [RingHom.id_apply]
         rw [← MulOpposite.op_unop r, hM.leftOp_smul_right, MulOpposite.op_unop, map_smul]
       map_op' := by
         intro ω' m; change φ.toRightMRBHom (mL ω (mR ω' m)) = nR ω' (φ.toRightMRBHom (mL ω m))
         rw [← hM.op_comm, φ.toRightMRBHom.map_op] }⟩
  map_add' _ _ := by exact RightHomDomainRight.ext fun _ ↦ rfl
  map_smul' _ _ := by exact RightHomDomainRight.ext fun _ ↦ rfl

@[simp, grind =] lemma homDomainRightOp_apply (hM : IsMRBBimodule wt P' P mL mR)
    (nR : Ω → N →ₗ[k] N) (ω : Ω) (φ : RightHomDomainRight R' R mL mR nR hM) (m : M) :
    homDomainRightOp hM nR ω φ m = φ (mL ω m) := rfl

/-- If $M$ is an $(R', P'_\Omega)$-$(R, P_\Omega)$-bimodule and $N$ is a right $\Omega$-operated
$R$-module, then $\mathrm{Hom}_{(R, P_\Omega)}(M, N)$ equipped with `homDomainRightOp` is a right
$(R', P'_\Omega)$-module. -/
theorem IsMRBBimodule.isRightMRBModule_rightHomDomainRight (hM : IsMRBBimodule wt P' P mL mR)
    (nR : Ω → N →ₗ[k] N) : IsRightMRBModule wt P' (homDomainRightOp hM nR) := by
  intro α β r' φ; ext m
  simp only [RightHomDomainRight.smul_apply, RightHomDomainRight.add_apply,
    RightHomDomainRight.smul_k_apply, homDomainRightOp_apply, MulOpposite.unop_op]
  rw [hM.left α β r' m, map_add, map_add, map_add, φ.map_smul_of_tower, φ.map_smul_of_tower]

/-- Covariant postcomposition along `g : RightMRBHom R nR n'R` induces a bundled `RightMRBHom R'`
on `RightHomDomainRight`. -/
def RightHomDomainRight.mapCodomain (hM : IsMRBBimodule wt P' P mL mR)
    (g : RightMRBHom R nR n'R) :
    RightMRBHom R' (homDomainRightOp hM nR) (homDomainRightOp hM n'R) :=
  { toFun := fun φ ↦ ⟨g.comp φ.toRightMRBHom⟩,
    map_add' := fun φ ψ ↦ by exact RightHomDomainRight.ext fun m ↦ map_add g (φ m) (ψ m),
    map_smul' := fun _ _ ↦ by exact RightHomDomainRight.ext fun _ ↦ rfl,
    map_op' := fun _ _ ↦ by exact RightHomDomainRight.ext fun _ ↦ rfl }

@[simp, grind =]
lemma RightHomDomainRight.mapCodomain_apply (hM : IsMRBBimodule wt P' P mL mR)
    (g : RightMRBHom R nR n'R) (φ : RightHomDomainRight R' R mL mR nR hM) (m : M) :
    RightHomDomainRight.mapCodomain hM g φ m = g (φ m) := rfl

@[simp, grind =]
theorem RightHomDomainRight.mapCodomain_id (hM : IsMRBBimodule wt P' P mL mR) :
    RightHomDomainRight.mapCodomain hM (RightMRBHom.id R nR) =
      RightMRBHom.id R' (homDomainRightOp hM nR) := by ext; rfl

@[simp, grind =]
theorem RightHomDomainRight.mapCodomain_comp (hM : IsMRBBimodule wt P' P mL mR)
    (g₂ : RightMRBHom R n'R n''R) (g₁ : RightMRBHom R nR n'R) :
    RightHomDomainRight.mapCodomain hM (g₂.comp g₁) =
      (RightHomDomainRight.mapCodomain hM g₂).comp (RightHomDomainRight.mapCodomain hM g₁) := by
  ext; rfl

@[simp, grind =]
theorem RightHomDomainRight.mapCodomain_add (hM : IsMRBBimodule wt P' P mL mR)
    (g₁ g₂ : RightMRBHom R nR n'R) :
    RightHomDomainRight.mapCodomain hM (g₁ + g₂) =
      RightHomDomainRight.mapCodomain hM g₁ + RightHomDomainRight.mapCodomain hM g₂ := by ext; rfl

end RightHomDomainRightOps

end HomDomainRight

/-! ### Additive $\mathrm{Hom}$ functors on `RightMRBModCat` and `LeftMRBModCat` -/

section HomFunctors

universe v u₁ u₂ u₃ u₄

variable {k : Type u₁} [CommRing k] {Ω : Type u₂} {R' : Type u₃} {R : Type u₄}
  [Ring R'] [Algebra k R'] [Ring R] [Algebra k R] {M : Type v} [AddCommGroup M] [Module k M]
  {wt : Ω → k}

/-- Covariant additive functor $\mathrm{Hom}_{(R, P_\Omega)}(M, -) : \mathbf{Mod}_{(R, P_\Omega)}
\to \mathbf{Mod}_{(R', P'_\Omega)}$ induced by an $(R', P'_\Omega)$-$(R, P_\Omega)$-bimodule $M$. -/
def rightHomDomainRightFunctor [Module R' M] [Module Rᵐᵒᵖ M]
    [IsScalarTower k R' M] [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R' Rᵐᵒᵖ M]
    {P' : Ω → R' →ₗ[k] R'} {P : Ω → R →ₗ[k] R}
    {mL mR : Ω → M →ₗ[k] M} (hM : IsMRBBimodule wt P' P mL mR) :
    RightMRBModCat.{v} k wt P ⥤ RightMRBModCat.{v} k wt P' where
  obj X :=
    RightMRBModCat.of (homDomainRightOp hM X.op) (hM.isRightMRBModule_rightHomDomainRight X.op)
  map f := RightHomDomainRight.mapCodomain hM f
  map_id _ := by exact RightHomDomainRight.mapCodomain_id hM
  map_comp f g := by exact RightHomDomainRight.mapCodomain_comp hM g f

instance instAdditive_rightHomDomainRightFunctor [Module R' M] [Module Rᵐᵒᵖ M]
    [IsScalarTower k R' M] [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R' Rᵐᵒᵖ M]
    {P' : Ω → R' →ₗ[k] R'} {P : Ω → R →ₗ[k] R}
    {mL mR : Ω → M →ₗ[k] M} (hM : IsMRBBimodule wt P' P mL mR) :
    (rightHomDomainRightFunctor.{v} hM).Additive where
  map_add := by intro _ _ _ _; exact RightHomDomainRight.mapCodomain_add hM _ _

/-- Covariant additive functor $\mathrm{Hom}_{(R, P_\Omega)}(M, -) : {}_{(R, P_\Omega)}\mathbf{Mod}
\to {}_{(R', P'_\Omega)}\mathbf{Mod}$ induced by an $(R, P_\Omega)$-$(R', P'_\Omega)$-bimodule $M$.
-/
def leftHomDomainLeftFunctor [Module R M] [Module R'ᵐᵒᵖ M]
    [IsScalarTower k R M] [IsScalarTower k R'ᵐᵒᵖ M] [SMulCommClass R R'ᵐᵒᵖ M]
    {P : Ω → R →ₗ[k] R} {P' : Ω → R' →ₗ[k] R'}
    {mL mR : Ω → M →ₗ[k] M} (hM : IsMRBBimodule wt P P' mL mR) :
    LeftMRBModCat.{v} k wt P ⥤ LeftMRBModCat.{v} k wt P' where
  obj X :=
    LeftMRBModCat.of (homDomainLeftOp hM X.op) (hM.isLeftMRBModule_leftHomDomainLeft X.op)
  map f := LeftHomDomainLeft.mapCodomain hM f
  map_id _ := by exact LeftMRBHom.ext fun _ ↦ LeftHomDomainLeft.ext fun _ ↦ rfl
  map_comp _ _ := by exact LeftMRBHom.ext fun _ ↦ LeftHomDomainLeft.ext fun _ ↦ rfl

instance instAdditive_leftHomDomainLeftFunctor [Module R M] [Module R'ᵐᵒᵖ M]
    [IsScalarTower k R M] [IsScalarTower k R'ᵐᵒᵖ M] [SMulCommClass R R'ᵐᵒᵖ M]
    {P : Ω → R →ₗ[k] R} {P' : Ω → R' →ₗ[k] R'}
    {mL mR : Ω → M →ₗ[k] M} (hM : IsMRBBimodule wt P P' mL mR) :
    (leftHomDomainLeftFunctor.{v} hM).Additive where
  map_add := by intro _ _ _ _; exact LeftMRBHom.ext fun _ ↦ LeftHomDomainLeft.ext fun _ ↦ rfl

end HomFunctors

/-! ### Non-commutative multi-operator intended-domain benchmarks -/

section HomBenchmarks

/-- Instantiation of the codomain-left $\mathrm{Hom}$ module construction on the non-commutative
multi-operator bimodule `isMRBBimodule_benchmark` over $M_2(\mathbb{Z})[\varepsilon]$. -/
theorem isLeftMRBModule_benchmark_rightHomCodomainLeft :
    IsLeftMRBModule (0 : Bool → ℤ) benchmarkBimodOpL
      (homCodomainLeftOp benchmarkBimodOpR isMRBBimodule_benchmark) :=
  isMRBBimodule_benchmark.isLeftMRBModule_rightHomCodomainLeft benchmarkBimodOpR

/-- Instantiation of the codomain-right $\mathrm{Hom}$ module construction on the non-commutative
multi-operator bimodule `isMRBBimodule_benchmark` over $M_2(\mathbb{Z})[\varepsilon]$. -/
theorem isRightMRBModule_benchmark_leftHomCodomainRight :
    IsRightMRBModule (0 : Bool → ℤ) benchmarkBimodOpL
      (homCodomainRightOp benchmarkBimodOpL isMRBBimodule_benchmark) :=
  isMRBBimodule_benchmark.isRightMRBModule_leftHomCodomainRight benchmarkBimodOpL

/-- Instantiation of the domain-left $\mathrm{Hom}$ module construction on the non-commutative
multi-operator bimodule `isMRBBimodule_benchmark` over $M_2(\mathbb{Z})[\varepsilon]$. -/
theorem isLeftMRBModule_benchmark_leftHomDomainLeft :
    IsLeftMRBModule (0 : Bool → ℤ) benchmarkBimodOpL
      (homDomainLeftOp isMRBBimodule_benchmark benchmarkBimodOpL) :=
  isMRBBimodule_benchmark.isLeftMRBModule_leftHomDomainLeft benchmarkBimodOpL

/-- Instantiation of the domain-right $\mathrm{Hom}$ module construction on the non-commutative
multi-operator bimodule `isMRBBimodule_benchmark` over $M_2(\mathbb{Z})[\varepsilon]$. -/
theorem isRightMRBModule_benchmark_rightHomDomainRight :
    IsRightMRBModule (0 : Bool → ℤ) benchmarkBimodOpL
      (homDomainRightOp isMRBBimodule_benchmark benchmarkBimodOpR) :=
  isMRBBimodule_benchmark.isRightMRBModule_rightHomDomainRight benchmarkBimodOpR

/-- The two induced operators `false` and `true` on `RightHomDomainRight` for the non-commutative
benchmark bimodule `isMRBBimodule_benchmark` are distinct and non-zero. -/
theorem homDomainRightOp_benchmark_false_ne_true :
    homDomainRightOp isMRBBimodule_benchmark benchmarkBimodOpR false ≠
      homDomainRightOp isMRBBimodule_benchmark benchmarkBimodOpR true := by
  intro h
  apply benchmarkBimodOpL_false_ne_true
  ext x : 1
  let idHom : RightHomDomainRight
      (DualNumber (Matrix (Fin 2) (Fin 2) ℤ)) (DualNumber (Matrix (Fin 2) (Fin 2) ℤ))
      benchmarkBimodOpL benchmarkBimodOpR benchmarkBimodOpR isMRBBimodule_benchmark :=
    ⟨RightMRBHom.id (DualNumber (Matrix (Fin 2) (Fin 2) ℤ)) benchmarkBimodOpR⟩
  simpa [idHom] using congr_arg (fun q ↦ q idHom x) h

/-- The two induced operators `false` and `true` on `LeftHomDomainLeft` for the non-commutative
benchmark bimodule `isMRBBimodule_benchmark` are distinct. -/
theorem homDomainLeftOp_benchmark_false_ne_true :
    homDomainLeftOp isMRBBimodule_benchmark benchmarkBimodOpL false ≠
      homDomainLeftOp isMRBBimodule_benchmark benchmarkBimodOpL true := by
  intro h
  apply benchmarkBimodOpR_false_ne_true
  ext x : 1
  let idHom : LeftHomDomainLeft
      (DualNumber (Matrix (Fin 2) (Fin 2) ℤ)) (DualNumber (Matrix (Fin 2) (Fin 2) ℤ))
      benchmarkBimodOpL benchmarkBimodOpR benchmarkBimodOpL isMRBBimodule_benchmark :=
    ⟨LeftMRBHom.id (DualNumber (Matrix (Fin 2) (Fin 2) ℤ)) benchmarkBimodOpL⟩
  simpa [idHom] using congr_arg (fun q ↦ q idHom x) h

end HomBenchmarks

end Papers.arxiv_2504_16643

end
