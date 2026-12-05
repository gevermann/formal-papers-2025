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

public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Papers.arxiv_2504_16643.FreeModule
public import Papers.arxiv_2504_16643.HomFunctor
public import Papers.arxiv_2504_16643.OperatorRing

/-!
# Projective and Injective Multiple Rota–Baxter Modules

This module formalizes projective and injective multiple Rota–Baxter modules, the additive
categorical equivalences between multiple Rota–Baxter module categories and module categories over
the operator ring $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$, Baer's criterion for left multiple
Rota–Baxter modules, divisible coinduced injective modules, and the existence of enough projective
and injective objects in $_{(R, P_\Omega)}\mathbf{Mod}$ under standard Lean axioms over a
commutative unital base ring $k$ and arbitrary (not necessarily commutative) unital associative
$k$-algebras $R$.

## Main declarations

- `leftMRBToModuleCatFunctor`, `moduleCatToLeftMRBFunctor`, `leftMRBModCatEquivalence`,
  `rightMRBToModuleCatFunctor`, `moduleCatToRightMRBFunctor`, `rightMRBModCatEquivalence`:
  additive functors, strict object round-trips, and equivalences
  $_{(R, P_\Omega)}\mathbf{Mod} \simeq R_{\mathrm{MRB}}\langle Q_\Omega\rangle\text{-}\mathbf{Mod}$
  and $\mathbf{Mod}_{(R, P_\Omega)} \simeq
  \mathbf{Mod}\text{-}R_{\mathrm{MRB}}\langle Q_\Omega\rangle$.
- `IsProjectiveLeftMRBModule`, `isProjectiveLeftMRBModule_iff_projective`,
  `IsFreeLeftMRBModule.isProjectiveLeftMRBModule`, `isProjectiveLeftMRBModule_freeLeftMRBModule`,
  `IsLeftMRBModule.exists_projective_surjective`, `LeftMRBModCat.instEnoughProjectives`:
  projective left $(R, P_\Omega)$-modules, free-implies-projective, and enough projectives.
- `IsInjectiveLeftMRBModule`, `isInjectiveLeftMRBModule_iff_injective`,
  `isInjectiveLeftMRBModule_iff_moduleInjective`, `IsBaerLeftMRBModule`,
  `IsBaerSubmoduleLeftMRBModule`, `isBaerLeftMRBModule_iff_submodule`,
  `isInjectiveLeftMRBModule_of_baer`, `isInjectiveLeftMRBModule_iff_baer_max`,
  `isInjectiveLeftMRBModule_iff_baer`: injective left $(R, P_\Omega)$-modules and Baer's criterion.
- `CoindMRB`, `coindMRBOp`, `isLeftMRBModule_coindMRB`, `isInjectiveLeftMRBModule_coindMRB`,
  `coindUnitLeftMRBHom`, `coindUnitLeftMRBHom_injective`, `coindMapLeftMRBHom`,
  `coindMapLeftMRBHom_injective`, `injectiveHullEmbedding`, `injectiveHullEmbedding_injective`,
  `IsLeftMRBModule.exists_injective_embedding`, `LeftMRBModCat.instEnoughInjectives`: coinduced
  left $(R, P_\Omega)$-modules, injectivity for divisible $G$, and enough injectives.

## Source correspondence

- `main.tex` (`arXiv:2504.16643v1`, Section 3.2, lines 1010–1342):
  - Definition 3.3 (lines 1013–1021): `IsProjectiveLeftMRBModule`,
    `isProjectiveLeftMRBModule_iff_projective`.
  - Proposition 3.4 (`\label{E}`, lines 1023–1033): `IsFreeLeftMRBModule.isProjectiveLeftMRBModule`,
    `isProjectiveLeftMRBModule_freeLeftMRBModule`, `IsLeftMRBModule.exists_projective_surjective`,
    `LeftMRBModCat.instEnoughProjectives`.
  - Definition 3.5 (lines 1037–1045): `IsInjectiveLeftMRBModule`,
    `isInjectiveLeftMRBModule_iff_injective`, `isInjectiveLeftMRBModule_iff_moduleInjective`.
  - Proposition 3.7 (`\label{F}`, lines 1067–1143): `leftMRBToModuleCatFunctor`,
    `moduleCatToLeftMRBFunctor`, `leftMRBModCatEquivalence`, `rightMRBToModuleCatFunctor`,
    `moduleCatToRightMRBFunctor`, `rightMRBModCatEquivalence`.
  - Proposition 3.8 (`\label{G}`, lines 1147–1209): `IsBaerLeftMRBModule`,
    `IsBaerSubmoduleLeftMRBModule`, `isBaerLeftMRBModule_iff_submodule`,
    `isInjectiveLeftMRBModule_of_baer`, `isInjectiveLeftMRBModule_iff_baer_max`,
    `isInjectiveLeftMRBModule_iff_baer`.
  - Proposition 3.9 (`\label{H}`, lines 1211–1278): `CoindMRB`, `coindMRBOp`,
    `isLeftMRBModule_coindMRB`, `isBaerLeftMRBModule_coindMRB`, `isInjectiveLeftMRBModule_coindMRB`.
  - Theorem 3.10 (lines 1280–1341): `coindUnitLeftMRBHom`, `coindUnitLeftMRBHom_injective`,
    `coindMapLeftMRBHom`, `coindMapLeftMRBHom_injective`, `injectiveHullEmbedding`,
    `injectiveHullEmbedding_injective`, `IsLeftMRBModule.exists_injective_embedding`,
    `LeftMRBModCat.instEnoughInjectives`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16643

open CategoryTheory

/-! ### Additive categorical equivalences with modules over `MRBOperatorRing` -/

section CategoricalEquivalences

universe v u₁ u₂ u₃

variable {k : Type u₁} [CommRing k] {Ω : Type u₂} {R : Type u₃} [Ring R] [Algebra k R]
  (wt : Ω → k) (P : Ω → R →ₗ[k] R)

/-- Functor sending a bundled left $(R, P_\Omega)$-module to its induced left
$R_{\mathrm{MRB}}\langle Q_\Omega\rangle$-module in `ModuleCat.{v} (MRBOperatorRing wt P)`. -/
def leftMRBToModuleCatFunctor :
    LeftMRBModCat.{v} k wt P ⥤ ModuleCat.{v} (MRBOperatorRing wt P) where
  obj X := let _ := X.isLeftMRB.toOperatorRingModule; ModuleCat.of (MRBOperatorRing wt P) X.carrier
  map {X Y} f :=
    let _ := X.isLeftMRB.toOperatorRingModule; let _ := Y.isLeftMRB.toOperatorRingModule
    ModuleCat.ofHom (IsLeftMRBModule.toOperatorLinearMap X.isLeftMRB Y.isLeftMRB f)
  map_id X := by
    let _ := X.isLeftMRB.toOperatorRingModule; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp {X Y Z} _ _ := by
    let _ := X.isLeftMRB.toOperatorRingModule; let _ := Y.isLeftMRB.toOperatorRingModule
    let _ := Z.isLeftMRB.toOperatorRingModule; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

@[grind =] lemma leftMRBToModuleCatFunctor_obj_coe (X : LeftMRBModCat.{v} k wt P) :
    ((leftMRBToModuleCatFunctor.{v} wt P).obj X : Type v) = X.carrier := rfl
@[simp, grind =] lemma leftMRBToModuleCatFunctor_map_apply {X Y : LeftMRBModCat.{v} k wt P}
    (f : X ⟶ Y) (x : X) : ((leftMRBToModuleCatFunctor.{v} wt P).map f) x = f x := rfl

/-- `leftMRBToModuleCatFunctor` is an additive functor. -/
instance instAdditiveLeftMRBToModuleCatFunctor : (leftMRBToModuleCatFunctor.{v} wt P).Additive where
  map_add {X Y} _ _ := by
    let _ := X.isLeftMRB.toOperatorRingModule; let _ := Y.isLeftMRB.toOperatorRingModule
    exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Inverse functor sending a bundled left $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$-module to its
induced left $(R, P_\Omega)$-module in `LeftMRBModCat.{v} k wt P`. -/
def moduleCatToLeftMRBFunctor :
    ModuleCat.{v} (MRBOperatorRing wt P) ⥤ LeftMRBModCat.{v} k wt P where
  obj M :=
    let _ := MRBOperatorRing.toBaseModule wt P M
    have _ := MRBOperatorRing.isScalarTower_toBaseModule wt P M
    let _ := MRBOperatorRing.toRingModule wt P M
    have _ := MRBOperatorRing.isScalarTower_toRingModule wt P M
    LeftMRBModCat.of (operatorFromRing wt P (S := M)) (isLeftMRBModule_operatorFromRing wt P)
  map {M N} g :=
    let _ := MRBOperatorRing.toBaseModule wt P M
    have _ := MRBOperatorRing.isScalarTower_toBaseModule wt P M
    let _ := MRBOperatorRing.toRingModule wt P M
    let _ := MRBOperatorRing.toBaseModule wt P N
    have _ := MRBOperatorRing.isScalarTower_toBaseModule wt P N
    let _ := MRBOperatorRing.toRingModule wt P N
    { toFun := g.hom, map_add' := by exact map_add g.hom,
      map_smul' := by
        intro r m; exact g.hom.map_smul (MRBOperatorRing.ofRing (wt := wt) (P := P) r) m,
      map_op' := by
        intro ω m; exact g.hom.map_smul (MRBOperatorRing.qVar (wt := wt) (P := P) ω) m }
  map_id _ := by exact LeftMRBModCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := by exact LeftMRBModCat.hom_ext fun _ ↦ rfl

@[grind =] lemma moduleCatToLeftMRBFunctor_obj_coe
    (M : ModuleCat.{v} (MRBOperatorRing wt P)) :
    ((moduleCatToLeftMRBFunctor.{v} wt P).obj M : Type v) = M := rfl
@[simp, grind =] lemma moduleCatToLeftMRBFunctor_map_apply
    {M N : ModuleCat.{v} (MRBOperatorRing wt P)} (g : M ⟶ N) (m : M) :
    ((moduleCatToLeftMRBFunctor.{v} wt P).map g) m = g m := rfl

/-- `moduleCatToLeftMRBFunctor` is an additive functor. -/
instance instAdditiveModuleCatToLeftMRBFunctor : (moduleCatToLeftMRBFunctor.{v} wt P).Additive where
  map_add := by intro _ _ _ _; exact LeftMRBModCat.hom_ext fun _ ↦ rfl

private lemma leftMRBModCat_eq_of_eq {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {c : Type v} {ia : AddCommGroup c} {ik₁ ik₂ : Module k c} {ir₁ ir₂ : Module R c}
    {it₁ : @IsScalarTower k R c _ ir₁.toSMul ik₁.toSMul}
    {it₂ : @IsScalarTower k R c _ ir₂.toSMul ik₂.toSMul}
    {op₁ : Ω → @LinearMap k k _ _ (RingHom.id k) c c ia.toAddCommMonoid ia.toAddCommMonoid ik₁ ik₁}
    {op₂ : Ω → @LinearMap k k _ _ (RingHom.id k) c c ia.toAddCommMonoid ia.toAddCommMonoid ik₂ ik₂}
    {h₁ : @IsLeftMRBModule k Ω R c _ _ _ ia ik₁ ir₁ wt P op₁}
    {h₂ : @IsLeftMRBModule k Ω R c _ _ _ ia ik₂ ir₂ wt P op₂}
    (hk : ik₁ = ik₂) (hr : ir₁ = ir₂) (hop : ∀ ω x, op₁ ω x = op₂ ω x) :
    @LeftMRBModCat.mk k _ Ω R _ _ wt P c ia ik₁ ir₁ it₁ op₁ h₁ =
      @LeftMRBModCat.mk k _ Ω R _ _ wt P c ia ik₂ ir₂ it₂ op₂ h₂ := by
  subst hk hr; have hop' : op₁ = op₂ := funext fun ω ↦ LinearMap.ext (hop ω); subst hop'; rfl

/-- Strict object round-trip on `LeftMRBModCat.{v} k wt P`. -/
theorem moduleCatToLeftMRBFunctor_obj_leftMRBToModuleCatFunctor_obj
    (X : LeftMRBModCat.{v} k wt P) :
    (moduleCatToLeftMRBFunctor.{v} wt P).obj ((leftMRBToModuleCatFunctor.{v} wt P).obj X) = X := by
  rcases X with @⟨carrier, instAdd, instK, instR, instTower, op, isLeftMRB⟩
  exact leftMRBModCat_eq_of_eq (toBaseModule_toOperatorRingModule isLeftMRB)
    (toRingModule_toOperatorRingModule isLeftMRB)
    (fun ω x ↦ IsLeftMRBModule.toOperatorRingModule_qVar_smul isLeftMRB ω x)

/-- Strict object round-trip on `ModuleCat.{v} (MRBOperatorRing wt P)`. -/
theorem leftMRBToModuleCatFunctor_obj_moduleCatToLeftMRBFunctor_obj
    (M : ModuleCat.{v} (MRBOperatorRing wt P)) :
    (leftMRBToModuleCatFunctor.{v} wt P).obj ((moduleCatToLeftMRBFunctor.{v} wt P).obj M) = M := by
  have hmod : ((leftMRBToModuleCatFunctor.{v} wt P).obj
      ((moduleCatToLeftMRBFunctor.{v} wt P).obj M)).isModule = M.isModule := by
    let _ := MRBOperatorRing.toBaseModule wt P M
    have _ := MRBOperatorRing.isScalarTower_toBaseModule wt P M
    exact toOperatorRingModule_operatorFromRing wt P (S := M)
  change @ModuleCat.of (MRBOperatorRing wt P) _ M M.isAddCommGroup
    ((leftMRBToModuleCatFunctor.{v} wt P).obj
      ((moduleCatToLeftMRBFunctor.{v} wt P).obj M)).isModule = M
  rw [hmod]

/-- Unit natural isomorphism for `leftMRBModCatEquivalence`, acting as the identity on elements. -/
def leftMRBModCatUnitIso :
    𝟭 (LeftMRBModCat.{v} k wt P) ≅
      leftMRBToModuleCatFunctor.{v} wt P ⋙ moduleCatToLeftMRBFunctor.{v} wt P :=
  NatIso.ofComponents
    (fun X ↦
      { hom :=
          { toFun := id, map_add' := by intro _ _; rfl,
            map_smul' := by
              intro r x
              exact (IsLeftMRBModule.toOperatorRingModule_ofRing_smul X.isLeftMRB r x).symm,
            map_op' := by
              intro ω x
              exact (IsLeftMRBModule.toOperatorRingModule_qVar_smul X.isLeftMRB ω x).symm }
        inv :=
          { toFun := id, map_add' := by intro _ _; rfl,
            map_smul' := by
              intro r x; exact IsLeftMRBModule.toOperatorRingModule_ofRing_smul X.isLeftMRB r x,
            map_op' := by
              intro ω x; exact IsLeftMRBModule.toOperatorRingModule_qVar_smul X.isLeftMRB ω x }
        hom_inv_id := by exact LeftMRBModCat.hom_ext fun _ ↦ rfl
        inv_hom_id := by exact LeftMRBModCat.hom_ext fun _ ↦ rfl })
    (by intro _ _ _; exact LeftMRBModCat.hom_ext fun _ ↦ rfl)

/-- Counit natural isomorphism for `leftMRBModCatEquivalence`, acting as the identity on elements.
-/
def leftMRBModCatCounitIso :
    moduleCatToLeftMRBFunctor.{v} wt P ⋙ leftMRBToModuleCatFunctor.{v} wt P ≅
      𝟭 (ModuleCat.{v} (MRBOperatorRing wt P)) :=
  NatIso.ofComponents
    (fun M ↦
      let M' : ModuleCat.{v} (MRBOperatorRing wt P) :=
        (leftMRBToModuleCatFunctor.{v} wt P).obj ((moduleCatToLeftMRBFunctor.{v} wt P).obj M)
      have hmod : M'.isModule = M.isModule := by
        let _ := MRBOperatorRing.toBaseModule wt P M
        have _ := MRBOperatorRing.isScalarTower_toBaseModule wt P M
        exact toOperatorRingModule_operatorFromRing wt P (S := M)
      have hact : ∀ (a : MRBOperatorRing wt P) (m : M),
          @SMul.smul _ M M'.isModule.toSMul a m = @SMul.smul _ M M.isModule.toSMul a m := by
        rw [hmod]; intro _ _; rfl
      { hom := ModuleCat.ofHom (X := M') (Y := M)
          { toFun := id, map_add' := by intro _ _; rfl, map_smul' := by exact hact }
        inv := ModuleCat.ofHom (X := M) (Y := M')
          { toFun := id, map_add' := by intro _ _; rfl,
            map_smul' := by intro a m; exact (hact a m).symm }
        hom_inv_id := by exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
        inv_hom_id := by exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) })
    (by intro _ _ _; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

/-- Additive equivalence of categories between $_{(R, P_\Omega)}\mathbf{Mod}$ and
$R_{\mathrm{MRB}}\langle Q_\Omega\rangle\text{-}\mathbf{Mod}$. -/
def leftMRBModCatEquivalence :
    LeftMRBModCat.{v} k wt P ≌ ModuleCat.{v} (MRBOperatorRing wt P) where
  functor := leftMRBToModuleCatFunctor.{v} wt P
  inverse := moduleCatToLeftMRBFunctor.{v} wt P
  unitIso := leftMRBModCatUnitIso.{v} wt P
  counitIso := leftMRBModCatCounitIso.{v} wt P
  functor_unitIso_comp _ := by apply ModuleCat.hom_ext; ext; rfl

/-- Functor sending a bundled right $(R, P_\Omega)$-module to its induced right
$R_{\mathrm{MRB}}\langle Q_\Omega\rangle$-module in `ModuleCat.{v} (MRBOperatorRing wt P)ᵐᵒᵖ`. -/
def rightMRBToModuleCatFunctor :
    RightMRBModCat.{v} k wt P ⥤ ModuleCat.{v} (MRBOperatorRing wt P)ᵐᵒᵖ where
  obj X :=
    let _ := X.isRightMRB.toOperatorRingOpModule; ModuleCat.of (MRBOperatorRing wt P)ᵐᵒᵖ X.carrier
  map {X Y} f :=
    let _ := X.isRightMRB.toOperatorRingOpModule; let _ := Y.isRightMRB.toOperatorRingOpModule
    ModuleCat.ofHom (IsRightMRBModule.toOperatorOpLinearMap X.isRightMRB Y.isRightMRB f)
  map_id X := by
    let _ := X.isRightMRB.toOperatorRingOpModule
    exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp {X Y Z} _ _ := by
    let _ := X.isRightMRB.toOperatorRingOpModule; let _ := Y.isRightMRB.toOperatorRingOpModule
    let _ := Z.isRightMRB.toOperatorRingOpModule
    exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

@[grind =] lemma rightMRBToModuleCatFunctor_obj_coe (X : RightMRBModCat.{v} k wt P) :
    ((rightMRBToModuleCatFunctor.{v} wt P).obj X : Type v) = X.carrier := rfl
@[simp, grind =] lemma rightMRBToModuleCatFunctor_map_apply {X Y : RightMRBModCat.{v} k wt P}
    (f : X ⟶ Y) (x : X) : ((rightMRBToModuleCatFunctor.{v} wt P).map f) x = f x := rfl

/-- `rightMRBToModuleCatFunctor` is an additive functor. -/
instance instAdditiveRightMRBToModuleCatFunctor :
    (rightMRBToModuleCatFunctor.{v} wt P).Additive where
  map_add {X Y} _ _ := by
    let _ := X.isRightMRB.toOperatorRingOpModule; let _ := Y.isRightMRB.toOperatorRingOpModule
    exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Inverse functor sending a bundled right $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$-module to its
induced right $(R, P_\Omega)$-module in `RightMRBModCat.{v} k wt P`. -/
def moduleCatToRightMRBFunctor :
    ModuleCat.{v} (MRBOperatorRing wt P)ᵐᵒᵖ ⥤ RightMRBModCat.{v} k wt P where
  obj M :=
    let _ := MRBOperatorRing.toRightBaseModule wt P M
    have _ := MRBOperatorRing.isScalarTower_toRightBaseModule wt P M
    let _ := MRBOperatorRing.toRightRingModule wt P M
    have _ := MRBOperatorRing.isScalarTower_toRightRingModule wt P M
    RightMRBModCat.of (rightOperatorFromRing wt P (M := M))
      (isRightMRBModule_rightOperatorFromRing wt P)
  map {M N} g :=
    let _ := MRBOperatorRing.toRightBaseModule wt P M
    have _ := MRBOperatorRing.isScalarTower_toRightBaseModule wt P M
    let _ := MRBOperatorRing.toRightRingModule wt P M
    let _ := MRBOperatorRing.toRightBaseModule wt P N
    have _ := MRBOperatorRing.isScalarTower_toRightBaseModule wt P N
    let _ := MRBOperatorRing.toRightRingModule wt P N
    { toFun := g.hom, map_add' := by exact map_add g.hom,
      map_smul' := by
        intro r m; induction r using MulOpposite.rec' with
        | h r =>
          exact g.hom.map_smul (MulOpposite.op (MRBOperatorRing.ofRing (wt := wt) (P := P) r)) m,
      map_op' := by
        intro ω m
        exact g.hom.map_smul (MulOpposite.op (MRBOperatorRing.qVar (wt := wt) (P := P) ω)) m }
  map_id _ := by exact RightMRBModCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := by exact RightMRBModCat.hom_ext fun _ ↦ rfl

@[grind =] lemma moduleCatToRightMRBFunctor_obj_coe
    (M : ModuleCat.{v} (MRBOperatorRing wt P)ᵐᵒᵖ) :
    ((moduleCatToRightMRBFunctor.{v} wt P).obj M : Type v) = M := rfl
@[simp, grind =] lemma moduleCatToRightMRBFunctor_map_apply
    {M N : ModuleCat.{v} (MRBOperatorRing wt P)ᵐᵒᵖ} (g : M ⟶ N) (m : M) :
    ((moduleCatToRightMRBFunctor.{v} wt P).map g) m = g m := rfl

/-- `moduleCatToRightMRBFunctor` is an additive functor. -/
instance instAdditiveModuleCatToRightMRBFunctor :
    (moduleCatToRightMRBFunctor.{v} wt P).Additive where
  map_add := by intro _ _ _ _; exact RightMRBModCat.hom_ext fun _ ↦ rfl

private lemma rightMRBModCat_eq_of_eq {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {c : Type v} {ia : AddCommGroup c} {ik₁ ik₂ : Module k c} {ir₁ ir₂ : Module Rᵐᵒᵖ c}
    {it₁ : @IsScalarTower k Rᵐᵒᵖ c _ ir₁.toSMul ik₁.toSMul}
    {it₂ : @IsScalarTower k Rᵐᵒᵖ c _ ir₂.toSMul ik₂.toSMul}
    {op₁ : Ω → @LinearMap k k _ _ (RingHom.id k) c c ia.toAddCommMonoid ia.toAddCommMonoid ik₁ ik₁}
    {op₂ : Ω → @LinearMap k k _ _ (RingHom.id k) c c ia.toAddCommMonoid ia.toAddCommMonoid ik₂ ik₂}
    {h₁ : @IsRightMRBModule k Ω R c _ _ _ ia ik₁ ir₁ wt P op₁}
    {h₂ : @IsRightMRBModule k Ω R c _ _ _ ia ik₂ ir₂ wt P op₂}
    (hk : ik₁ = ik₂) (hr : ir₁ = ir₂) (hop : ∀ ω x, op₁ ω x = op₂ ω x) :
    @RightMRBModCat.mk k _ Ω R _ _ wt P c ia ik₁ ir₁ it₁ op₁ h₁ =
      @RightMRBModCat.mk k _ Ω R _ _ wt P c ia ik₂ ir₂ it₂ op₂ h₂ := by
  subst hk hr; have hop' : op₁ = op₂ := funext fun ω ↦ LinearMap.ext (hop ω); subst hop'; rfl

/-- Strict object round-trip on `RightMRBModCat.{v} k wt P`. -/
theorem moduleCatToRightMRBFunctor_obj_rightMRBToModuleCatFunctor_obj
    (X : RightMRBModCat.{v} k wt P) :
    (moduleCatToRightMRBFunctor.{v} wt P).obj
      ((rightMRBToModuleCatFunctor.{v} wt P).obj X) = X := by
  rcases X with @⟨carrier, instAdd, instK, instR, instTower, op, isRightMRB⟩
  exact rightMRBModCat_eq_of_eq (toRightBaseModule_toOperatorRingOpModule isRightMRB)
    (toRightRingModule_toOperatorRingOpModule isRightMRB)
    (fun ω x ↦ IsRightMRBModule.toOperatorRingOpModule_qVar_smul isRightMRB ω x)

/-- Strict object round-trip on `ModuleCat.{v} (MRBOperatorRing wt P)ᵐᵒᵖ`. -/
theorem rightMRBToModuleCatFunctor_obj_moduleCatToRightMRBFunctor_obj
    (M : ModuleCat.{v} (MRBOperatorRing wt P)ᵐᵒᵖ) :
    (rightMRBToModuleCatFunctor.{v} wt P).obj
      ((moduleCatToRightMRBFunctor.{v} wt P).obj M) = M := by
  have hmod : ((rightMRBToModuleCatFunctor.{v} wt P).obj
      ((moduleCatToRightMRBFunctor.{v} wt P).obj M)).isModule = M.isModule := by
    let _ := MRBOperatorRing.toRightBaseModule wt P M
    have _ := MRBOperatorRing.isScalarTower_toRightBaseModule wt P M
    exact toOperatorRingOpModule_rightOperatorFromRing wt P (M := M)
  change @ModuleCat.of (MRBOperatorRing wt P)ᵐᵒᵖ _ M M.isAddCommGroup
    ((rightMRBToModuleCatFunctor.{v} wt P).obj
      ((moduleCatToRightMRBFunctor.{v} wt P).obj M)).isModule = M
  rw [hmod]

/-- Unit natural isomorphism for `rightMRBModCatEquivalence`. -/
def rightMRBModCatUnitIso :
    𝟭 (RightMRBModCat.{v} k wt P) ≅
      rightMRBToModuleCatFunctor.{v} wt P ⋙ moduleCatToRightMRBFunctor.{v} wt P :=
  NatIso.ofComponents
    (fun X ↦
      { hom :=
          { toFun := id, map_add' := by intro _ _; rfl,
            map_smul' := by
              intro r x; induction r using MulOpposite.rec' with
              | h r =>
                exact (IsRightMRBModule.toOperatorRingOpModule_ofRing_smul X.isRightMRB r x).symm,
            map_op' := by
              intro ω x
              exact (IsRightMRBModule.toOperatorRingOpModule_qVar_smul X.isRightMRB ω x).symm }
        inv :=
          { toFun := id, map_add' := by intro _ _; rfl,
            map_smul' := by
              intro r x; induction r using MulOpposite.rec' with
              | h r => exact IsRightMRBModule.toOperatorRingOpModule_ofRing_smul X.isRightMRB r x,
            map_op' := by
              intro ω x; exact IsRightMRBModule.toOperatorRingOpModule_qVar_smul X.isRightMRB ω x }
        hom_inv_id := by exact RightMRBModCat.hom_ext fun _ ↦ rfl
        inv_hom_id := by exact RightMRBModCat.hom_ext fun _ ↦ rfl })
    (by intro _ _ _; exact RightMRBModCat.hom_ext fun _ ↦ rfl)

/-- Counit natural isomorphism for `rightMRBModCatEquivalence`. -/
def rightMRBModCatCounitIso :
    moduleCatToRightMRBFunctor.{v} wt P ⋙ rightMRBToModuleCatFunctor.{v} wt P ≅
      𝟭 (ModuleCat.{v} (MRBOperatorRing wt P)ᵐᵒᵖ) :=
  NatIso.ofComponents
    (fun M ↦
      let M' : ModuleCat.{v} (MRBOperatorRing wt P)ᵐᵒᵖ :=
        (rightMRBToModuleCatFunctor.{v} wt P).obj ((moduleCatToRightMRBFunctor.{v} wt P).obj M)
      have hmod : M'.isModule = M.isModule := by
        let _ := MRBOperatorRing.toRightBaseModule wt P M
        have _ := MRBOperatorRing.isScalarTower_toRightBaseModule wt P M
        exact toOperatorRingOpModule_rightOperatorFromRing wt P (M := M)
      have hact : ∀ (a : (MRBOperatorRing wt P)ᵐᵒᵖ) (m : M),
          @SMul.smul _ M M'.isModule.toSMul a m = @SMul.smul _ M M.isModule.toSMul a m := by
        rw [hmod]; intro _ _; rfl
      { hom := ModuleCat.ofHom (X := M') (Y := M)
          { toFun := id, map_add' := by intro _ _; rfl, map_smul' := by exact hact }
        inv := ModuleCat.ofHom (X := M) (Y := M')
          { toFun := id, map_add' := by intro _ _; rfl,
            map_smul' := by intro a m; exact (hact a m).symm }
        hom_inv_id := by exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
        inv_hom_id := by exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) })
    (by intro _ _ _; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

/-- Additive equivalence of categories between $\mathbf{Mod}_{(R, P_\Omega)}$ and
$\mathbf{Mod}\text{-}R_{\mathrm{MRB}}\langle Q_\Omega\rangle$. -/
def rightMRBModCatEquivalence :
    RightMRBModCat.{v} k wt P ≌ ModuleCat.{v} (MRBOperatorRing wt P)ᵐᵒᵖ where
  functor := rightMRBToModuleCatFunctor.{v} wt P
  inverse := moduleCatToRightMRBFunctor.{v} wt P
  unitIso := rightMRBModCatUnitIso.{v} wt P
  counitIso := rightMRBModCatCounitIso.{v} wt P
  functor_unitIso_comp _ := by apply ModuleCat.hom_ext; ext; rfl

end CategoricalEquivalences

/-! ### Projective left multiple Rota–Baxter modules and enough projectives -/

section ProjectiveLeftMRBModules

universe w u₁ u₂ u₃ u₄ u₅ u₆

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} [CommRing k] [Ring R] [Algebra k R]

/-- A left $(R, P_\Omega)$-module $(S, s_{\mathrm{op}})$ is projective (with respect to test
modules in `Type w`) if it satisfies the left $(R, P_\Omega)$-module identity and every
homomorphism $(S, s_{\mathrm{op}}) \to (N, n_{\mathrm{op}})$ lifts along every surjective
homomorphism $\theta : (M, m_{\mathrm{op}}) \to (N, n_{\mathrm{op}})$ in `Type w`. -/
def IsProjectiveLeftMRBModule {S : Type u₅} [AddCommGroup S] [Module k S] [Module R S]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (sOp : Ω → S →ₗ[k] S) : Prop :=
  IsLeftMRBModule wt P sOp ∧
    ∀ {M N : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
      {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N},
      IsLeftMRBModule wt P mOp → IsLeftMRBModule wt P nOp →
      ∀ θ : LeftMRBHom R mOp nOp, Function.Surjective θ →
      ∀ φ : LeftMRBHom R sOp nOp, ∃ ψ : LeftMRBHom R sOp mOp, θ.comp ψ = φ

lemma isProjectiveLeftMRBModule_def {S : Type u₅} [AddCommGroup S] [Module k S] [Module R S]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (sOp : Ω → S →ₗ[k] S) :
    IsProjectiveLeftMRBModule.{w} wt P sOp =
      (IsLeftMRBModule wt P sOp ∧
        ∀ {M N : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
          [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
          {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N},
          IsLeftMRBModule wt P mOp → IsLeftMRBModule wt P nOp →
          ∀ θ : LeftMRBHom R mOp nOp, Function.Surjective θ →
          ∀ φ : LeftMRBHom R sOp nOp, ∃ ψ : LeftMRBHom R sOp mOp, θ.comp ψ = φ) := rfl

@[simp, grind =] lemma isProjectiveLeftMRBModule_iff {S : Type u₅} [AddCommGroup S] [Module k S]
    [Module R S] (wt : Ω → k) (P : Ω → R →ₗ[k] R) (sOp : Ω → S →ₗ[k] S) :
    IsProjectiveLeftMRBModule.{w} wt P sOp ↔
      IsLeftMRBModule wt P sOp ∧
        ∀ {M N : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
          [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
          {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N},
          IsLeftMRBModule wt P mOp → IsLeftMRBModule wt P nOp →
          ∀ θ : LeftMRBHom R mOp nOp, Function.Surjective θ →
          ∀ φ : LeftMRBHom R sOp nOp, ∃ ψ : LeftMRBHom R sOp mOp, θ.comp ψ = φ := Iff.rfl

/-- Underlying left $(R, P_\Omega)$-module structure of a projective left $(R, P_\Omega)$-module. -/
theorem IsProjectiveLeftMRBModule.isLeftMRBModule {S : Type u₅} [AddCommGroup S] [Module k S]
    [Module R S] {wt : Ω → k} {P : Ω → R →ₗ[k] R} {sOp : Ω → S →ₗ[k] S}
    (hS : IsProjectiveLeftMRBModule.{w} wt P sOp) : IsLeftMRBModule wt P sOp := hS.1

/-- Lifting property of a projective left $(R, P_\Omega)$-module along a surjective `LeftMRBHom`. -/
theorem IsProjectiveLeftMRBModule.exists_leftMRBHom_comp_eq {S : Type u₅}
    [AddCommGroup S] [Module k S] [Module R S] {M N : Type w}
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {sOp : Ω → S →ₗ[k] S}
    {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N} (hS : IsProjectiveLeftMRBModule.{w} wt P sOp)
    (hM : IsLeftMRBModule wt P mOp) (hN : IsLeftMRBModule wt P nOp)
    (θ : LeftMRBHom R mOp nOp) (hθ : Function.Surjective θ) (φ : LeftMRBHom R sOp nOp) :
    ∃ ψ : LeftMRBHom R sOp mOp, θ.comp ψ = φ := hS.2 hM hN θ hθ φ

/-- Transport of `IsProjectiveLeftMRBModule` forward along a `LeftMRBEquiv`. -/
theorem LeftMRBEquiv.isProjectiveLeftMRBModule {S₁ : Type u₅} {S₂ : Type u₆}
    [AddCommGroup S₁] [Module k S₁] [Module R S₁] [IsScalarTower k R S₁]
    [AddCommGroup S₂] [Module k S₂] [Module R S₂] [IsScalarTower k R S₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {sOp₁ : Ω → S₁ →ₗ[k] S₁} {sOp₂ : Ω → S₂ →ₗ[k] S₂}
    (e : LeftMRBEquiv R sOp₁ sOp₂) (hS₁ : IsProjectiveLeftMRBModule.{w} wt P sOp₁) :
    IsProjectiveLeftMRBModule.{w} wt P sOp₂ := by
  refine ⟨e.isLeftMRBModule hS₁.1, fun hM hN θ hθ φ ↦ ?_⟩
  obtain ⟨ψ₁, hψ₁⟩ := hS₁.2 hM hN θ hθ (φ.comp e.toLeftMRBHom)
  exact ⟨ψ₁.comp e.symm.toLeftMRBHom, LeftMRBHom.ext fun x ↦ by
    simpa only [LeftMRBHom.comp_apply, LeftMRBEquiv.toLeftMRBHom_apply, e.apply_symm_apply] using
      DFunLike.congr_fun hψ₁ (e.symm x)⟩

/-- `IsProjectiveLeftMRBModule` is invariant under `LeftMRBEquiv`. -/
theorem LeftMRBEquiv.isProjectiveLeftMRBModule_iff {S₁ : Type u₅} {S₂ : Type u₆}
    [AddCommGroup S₁] [Module k S₁] [Module R S₁] [IsScalarTower k R S₁]
    [AddCommGroup S₂] [Module k S₂] [Module R S₂] [IsScalarTower k R S₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {sOp₁ : Ω → S₁ →ₗ[k] S₁} {sOp₂ : Ω → S₂ →ₗ[k] S₂}
    (e : LeftMRBEquiv R sOp₁ sOp₂) :
    IsProjectiveLeftMRBModule.{w} wt P sOp₁ ↔ IsProjectiveLeftMRBModule.{w} wt P sOp₂ :=
  ⟨e.isProjectiveLeftMRBModule, e.symm.isProjectiveLeftMRBModule⟩

/-- An object of `LeftMRBModCat.{w} k wt P` is categorically projective iff its operator family
satisfies `IsProjectiveLeftMRBModule.{w}`. -/
theorem LeftMRBModCat.isProjectiveLeftMRBModule_iff_projective
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} (X : LeftMRBModCat.{w} k wt P) :
    IsProjectiveLeftMRBModule.{w} wt P X.op ↔ CategoryTheory.Projective X := by
  refine ⟨fun hX ↦ ⟨fun {E Y} φ θ hEpi ↦
    hX.2 E.isLeftMRB Y.isLeftMRB θ ((LeftMRBModCat.epi_iff_surjective θ).mp hEpi) φ⟩,
    fun hProj ↦ ⟨X.isLeftMRB, fun {M N} _ _ _ _ _ _ _ _ {mOp nOp} hM hN θ hθ φ ↦ ?_⟩⟩
  let E : LeftMRBModCat.{w} k wt P := LeftMRBModCat.of mOp hM
  let Y : LeftMRBModCat.{w} k wt P := LeftMRBModCat.of nOp hN
  have hEpi : @Epi _ _ E Y θ := (LeftMRBModCat.epi_iff_surjective (X := E) (Y := Y) θ).mpr hθ
  exact @Projective.factors _ _ X hProj E Y φ θ hEpi

/-- Explicit module-theoretic projectivity agrees with categorical projectivity in
`LeftMRBModCat.{w} k wt P`. -/
theorem isProjectiveLeftMRBModule_iff_projective {S : Type w}
    [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {sOp : Ω → S →ₗ[k] S} (hS : IsLeftMRBModule wt P sOp) :
    IsProjectiveLeftMRBModule.{w} wt P sOp ↔ CategoryTheory.Projective (LeftMRBModCat.of sOp hS) :=
  LeftMRBModCat.isProjectiveLeftMRBModule_iff_projective (LeftMRBModCat.of sOp hS)

/-- If $S$ is projective as a left `MRBOperatorRing wt P`-module under `hS.toOperatorRingModule`,
then $(S, s_{\mathrm{op}})$ satisfies `IsProjectiveLeftMRBModule.{w}` for every universe `w`. -/
theorem isProjectiveLeftMRBModule_of_moduleProjective {S : Type u₅}
    [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {sOp : Ω → S →ₗ[k] S} (hS : IsLeftMRBModule wt P sOp)
    (hProj : let _ := hS.toOperatorRingModule; Module.Projective (MRBOperatorRing wt P) S) :
    IsProjectiveLeftMRBModule.{w} wt P sOp := by
  let _ : Module (MRBOperatorRing wt P) S := hS.toOperatorRingModule
  refine ⟨hS, fun {M N} _ _ _ _ _ _ _ _ {mOp nOp} hM hN θ hθ φ ↦ ?_⟩
  let _ : Module (MRBOperatorRing wt P) M := hM.toOperatorRingModule
  let _ : Module (MRBOperatorRing wt P) N := hN.toOperatorRingModule
  obtain ⟨ψ₀, hψ₀⟩ := Module.projective_lifting_property
    (IsLeftMRBModule.toOperatorLinearMap hM hN θ)
    (IsLeftMRBModule.toOperatorLinearMap hS hN φ) hθ
  exact ⟨IsLeftMRBModule.ofOperatorLinearMap hS hM ψ₀,
    LeftMRBHom.ext fun s ↦ DFunLike.congr_fun hψ₀ s⟩

/-- Equivalence between `IsProjectiveLeftMRBModule.{w}` and `Module.Projective` over
`MRBOperatorRing wt P` when `MRBOperatorRing wt P` is `Small.{w}`. -/
theorem isProjectiveLeftMRBModule_iff_moduleProjective {S : Type w}
    [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} [Small.{w} (MRBOperatorRing wt P)]
    {sOp : Ω → S →ₗ[k] S} (hS : IsLeftMRBModule wt P sOp) :
    IsProjectiveLeftMRBModule.{w} wt P sOp ↔
      (let _ := hS.toOperatorRingModule; Module.Projective (MRBOperatorRing wt P) S) := by
  let _ : Module (MRBOperatorRing wt P) S := hS.toOperatorRingModule
  rw [isProjectiveLeftMRBModule_iff_projective hS,
    ← (leftMRBModCatEquivalence.{w} wt P).map_projective_iff]
  change CategoryTheory.Projective (ModuleCat.of (MRBOperatorRing wt P) S) ↔
    Module.Projective (MRBOperatorRing wt P) S
  exact (IsProjective.iff_projective (R := MRBOperatorRing wt P) S).symm

/-- Every free left $(R, P_\Omega)$-module is projective in the category of left
$(R, P_\Omega)$-modules. -/
theorem IsFreeLeftMRBModule.isProjectiveLeftMRBModule {X : Type u₄} {F : Type u₅}
    [AddCommGroup F] [Module k F] [Module R F]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {pOp : Ω → F →ₗ[k] F} {j : X → F}
    (hF : IsFreeLeftMRBModule.{w} wt P pOp j) : IsProjectiveLeftMRBModule.{w} wt P pOp := by
  refine ⟨hF.1, fun {M N} _ _ _ _ _ _ _ _ {mOp nOp} hM hN θ hθ φ ↦ ?_⟩
  let φ' : X → M := fun x ↦ (hθ (φ (j x))).choose
  obtain ⟨ψ, hψ, _⟩ := hF.2 mOp hM φ'
  refine ⟨ψ, (hF.2 nOp hN (fun x ↦ φ (j x))).unique ?_ (fun _ ↦ rfl)⟩
  intro x; rw [LeftMRBHom.comp_apply, hψ x, (hθ (φ (j x))).choose_spec]

/-- The constructed free left $(R, P_\Omega)$-module `FreeLeftMRBModule wt P X` is projective with
respect to test modules in every universe `w`. -/
theorem isProjectiveLeftMRBModule_freeLeftMRBModule
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    IsProjectiveLeftMRBModule.{w} wt P (freeLeftMRBOp wt P X) :=
  (isFreeLeftMRBModule_freeLeftMRBModule.{w} wt P X).isProjectiveLeftMRBModule

/-- The operator ring $(R_{\mathrm{MRB}}\langle Q_\Omega\rangle, \overline{P}_\Omega)$ itself is
projective as a left $(R, P_\Omega)$-module with respect to test modules in every universe `w`. -/
theorem isProjectiveLeftMRBModule_barOp (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsProjectiveLeftMRBModule.{w} wt P (MRBOperatorRing.barOp wt P) := by
  refine ⟨MRBOperatorRing.isLeftMRBModule_barOp wt P, fun hM hN θ hθ φ ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := hθ (φ 1)
  exact ⟨MRBOperatorRing.freeLift hM m₀,
    (MRBOperatorRing.existsUnique_leftMRBHom_eval_one hN (φ 1)).unique
      (by rw [LeftMRBHom.comp_apply, MRBOperatorRing.freeLift_one, hm₀]) rfl⟩

/-- Every left $(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$ is the surjective image of a projective
left $(R, P_\Omega)$-module (`FreeLeftMRBModule wt P M` via `freeLeftMRBCounit`). -/
theorem IsLeftMRBModule.exists_projective_surjective {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M} (hM : IsLeftMRBModule wt P mOp) :
    ∃ (S : Type (max u₃ (max (max u₄ u₁) (max u₂ u₃)))) (_ : AddCommGroup S) (_ : Module k S)
      (_ : Module R S) (_ : IsScalarTower k R S) (sOp : Ω → S →ₗ[k] S),
      IsProjectiveLeftMRBModule.{w} wt P sOp ∧
        ∃ π : LeftMRBHom R sOp mOp, Function.Surjective π :=
  ⟨FreeLeftMRBModule wt P M, inferInstance, inferInstance, inferInstance, inferInstance,
    freeLeftMRBOp wt P M, isProjectiveLeftMRBModule_freeLeftMRBModule.{w} wt P M,
    freeLeftMRBCounit hM, freeLeftMRBCounit_surjective hM⟩

/-- Universe-polymorphic enough-projectives theorem for `LeftMRBModCat.{w} k wt P` whenever
`MRBOperatorRing wt P` is `Small.{w}`. -/
theorem LeftMRBModCat.enoughProjectives_of_small {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    [Small.{w} (MRBOperatorRing wt P)] : EnoughProjectives (LeftMRBModCat.{w} k wt P) :=
  (leftMRBModCatEquivalence.{w} wt P).enoughProjectives_iff.mpr inferInstance

end ProjectiveLeftMRBModules

section ProjectiveSingleUniverse

universe u

/-- Explicit projective presentation of `X` in `LeftMRBModCat.{u} k wt P` via `FreeLeftMRBModule`.
-/
noncomputable def LeftMRBModCat.projectivePresentation {k Ω R : Type u}
    [CommRing k] [Ring R] [Algebra k R] {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (X : LeftMRBModCat.{u} k wt P) : ProjectivePresentation X where
  p := LeftMRBModCat.of (freeLeftMRBOp wt P X.carrier)
    (isLeftMRBModule_freeLeftMRBModule wt P X.carrier)
  projective := by
    exact (LeftMRBModCat.isProjectiveLeftMRBModule_iff_projective _).mp
      (isProjectiveLeftMRBModule_freeLeftMRBModule.{u} wt P X.carrier)
  f := freeLeftMRBCounit X.isLeftMRB
  epi := by
    exact (LeftMRBModCat.epi_iff_surjective (X := LeftMRBModCat.of (freeLeftMRBOp wt P X.carrier)
      (isLeftMRBModule_freeLeftMRBModule wt P X.carrier)) (Y := X)
      (freeLeftMRBCounit X.isLeftMRB)).mpr (freeLeftMRBCounit_surjective X.isLeftMRB)

/-- There are enough projective objects in $_{(R, P_\Omega)}\mathbf{Mod}$. -/
instance LeftMRBModCat.instEnoughProjectives {k Ω R : Type u}
    [CommRing k] [Ring R] [Algebra k R] {wt : Ω → k} {P : Ω → R →ₗ[k] R} :
    EnoughProjectives (LeftMRBModCat.{u} k wt P) where
  presentation X := ⟨LeftMRBModCat.projectivePresentation X⟩

end ProjectiveSingleUniverse

/-! ### Injective left multiple Rota–Baxter modules and Baer's criterion -/

section InjectiveAndBaer

universe w v u₁ u₂ u₃ u₄ u₅ u₆

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} [CommRing k] [Ring R] [Algebra k R]

/-- A left $(R, P_\Omega)$-module $(T, t_{\mathrm{op}})$ is injective (with respect to test modules
in `Type w`) if it satisfies the left $(R, P_\Omega)$-module identity and every homomorphism
$(M, m_{\mathrm{op}}) \to (T, t_{\mathrm{op}})$ extends along every injective homomorphism
$\theta : (M, m_{\mathrm{op}}) \to (N, n_{\mathrm{op}})$ in `Type w`. -/
def IsInjectiveLeftMRBModule {T : Type u₅} [AddCommGroup T] [Module k T] [Module R T]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (tOp : Ω → T →ₗ[k] T) : Prop :=
  IsLeftMRBModule wt P tOp ∧
    ∀ {M N : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
      {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N},
      IsLeftMRBModule wt P mOp → IsLeftMRBModule wt P nOp →
      ∀ θ : LeftMRBHom R mOp nOp, Function.Injective θ →
      ∀ φ : LeftMRBHom R mOp tOp, ∃ ψ : LeftMRBHom R nOp tOp, ψ.comp θ = φ

lemma isInjectiveLeftMRBModule_def {T : Type u₅} [AddCommGroup T] [Module k T] [Module R T]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (tOp : Ω → T →ₗ[k] T) :
    IsInjectiveLeftMRBModule.{w} wt P tOp =
      (IsLeftMRBModule wt P tOp ∧
        ∀ {M N : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
          [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
          {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N},
          IsLeftMRBModule wt P mOp → IsLeftMRBModule wt P nOp →
          ∀ θ : LeftMRBHom R mOp nOp, Function.Injective θ →
          ∀ φ : LeftMRBHom R mOp tOp, ∃ ψ : LeftMRBHom R nOp tOp, ψ.comp θ = φ) := rfl

@[simp, grind =] lemma isInjectiveLeftMRBModule_iff {T : Type u₅} [AddCommGroup T] [Module k T]
    [Module R T] (wt : Ω → k) (P : Ω → R →ₗ[k] R) (tOp : Ω → T →ₗ[k] T) :
    IsInjectiveLeftMRBModule.{w} wt P tOp ↔
      IsLeftMRBModule wt P tOp ∧
        ∀ {M N : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
          [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
          {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N},
          IsLeftMRBModule wt P mOp → IsLeftMRBModule wt P nOp →
          ∀ θ : LeftMRBHom R mOp nOp, Function.Injective θ →
          ∀ φ : LeftMRBHom R mOp tOp, ∃ ψ : LeftMRBHom R nOp tOp, ψ.comp θ = φ := Iff.rfl

/-- Underlying left $(R, P_\Omega)$-module structure of an injective left $(R, P_\Omega)$-module. -/
theorem IsInjectiveLeftMRBModule.isLeftMRBModule {T : Type u₅} [AddCommGroup T] [Module k T]
    [Module R T] {wt : Ω → k} {P : Ω → R →ₗ[k] R} {tOp : Ω → T →ₗ[k] T}
    (hT : IsInjectiveLeftMRBModule.{w} wt P tOp) : IsLeftMRBModule wt P tOp := hT.1

/-- Extension property of an injective left $(R, P_\Omega)$-module along an injective `LeftMRBHom`.
-/
theorem IsInjectiveLeftMRBModule.exists_leftMRBHom_comp_eq {T : Type u₅}
    [AddCommGroup T] [Module k T] [Module R T] {M N : Type w}
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {tOp : Ω → T →ₗ[k] T}
    {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N} (hT : IsInjectiveLeftMRBModule.{w} wt P tOp)
    (hM : IsLeftMRBModule wt P mOp) (hN : IsLeftMRBModule wt P nOp)
    (θ : LeftMRBHom R mOp nOp) (hθ : Function.Injective θ) (φ : LeftMRBHom R mOp tOp) :
    ∃ ψ : LeftMRBHom R nOp tOp, ψ.comp θ = φ := hT.2 hM hN θ hθ φ

/-- Transport of `IsInjectiveLeftMRBModule` forward along a `LeftMRBEquiv`. -/
theorem LeftMRBEquiv.isInjectiveLeftMRBModule {T₁ : Type u₅} {T₂ : Type u₆}
    [AddCommGroup T₁] [Module k T₁] [Module R T₁] [IsScalarTower k R T₁]
    [AddCommGroup T₂] [Module k T₂] [Module R T₂] [IsScalarTower k R T₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {tOp₁ : Ω → T₁ →ₗ[k] T₁} {tOp₂ : Ω → T₂ →ₗ[k] T₂}
    (e : LeftMRBEquiv R tOp₁ tOp₂) (hT₁ : IsInjectiveLeftMRBModule.{w} wt P tOp₁) :
    IsInjectiveLeftMRBModule.{w} wt P tOp₂ := by
  refine ⟨e.isLeftMRBModule hT₁.1, fun hM hN θ hθ φ ↦ ?_⟩
  obtain ⟨ψ₁, hψ₁⟩ := hT₁.2 hM hN θ hθ (e.symm.toLeftMRBHom.comp φ)
  exact ⟨e.toLeftMRBHom.comp ψ₁, LeftMRBHom.ext fun x ↦ by
    simpa only [LeftMRBHom.comp_apply, LeftMRBEquiv.toLeftMRBHom_apply, e.apply_symm_apply] using
      congr_arg e (DFunLike.congr_fun hψ₁ x)⟩

/-- `IsInjectiveLeftMRBModule` is invariant under `LeftMRBEquiv`. -/
theorem LeftMRBEquiv.isInjectiveLeftMRBModule_iff {T₁ : Type u₅} {T₂ : Type u₆}
    [AddCommGroup T₁] [Module k T₁] [Module R T₁] [IsScalarTower k R T₁]
    [AddCommGroup T₂] [Module k T₂] [Module R T₂] [IsScalarTower k R T₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {tOp₁ : Ω → T₁ →ₗ[k] T₁} {tOp₂ : Ω → T₂ →ₗ[k] T₂}
    (e : LeftMRBEquiv R tOp₁ tOp₂) :
    IsInjectiveLeftMRBModule.{w} wt P tOp₁ ↔ IsInjectiveLeftMRBModule.{w} wt P tOp₂ :=
  ⟨e.isInjectiveLeftMRBModule, e.symm.isInjectiveLeftMRBModule⟩

/-- An object of `LeftMRBModCat.{w} k wt P` is categorically injective iff its operator family
satisfies `IsInjectiveLeftMRBModule.{w}`. -/
theorem LeftMRBModCat.isInjectiveLeftMRBModule_iff_injective
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} (X : LeftMRBModCat.{w} k wt P) :
    IsInjectiveLeftMRBModule.{w} wt P X.op ↔ CategoryTheory.Injective X := by
  refine ⟨fun hX ↦ ⟨fun {A B} φ θ hMono ↦
    hX.2 A.isLeftMRB B.isLeftMRB θ ((LeftMRBModCat.mono_iff_injective θ).mp hMono) φ⟩,
    fun hInj ↦ ⟨X.isLeftMRB, fun {M N} _ _ _ _ _ _ _ _ {mOp nOp} hM hN θ hθ φ ↦ ?_⟩⟩
  let A : LeftMRBModCat.{w} k wt P := LeftMRBModCat.of mOp hM
  let B : LeftMRBModCat.{w} k wt P := LeftMRBModCat.of nOp hN
  have hMono : @Mono _ _ A B θ := (LeftMRBModCat.mono_iff_injective (X := A) (Y := B) θ).mpr hθ
  exact @Injective.factors _ _ X hInj A B φ θ hMono

/-- Explicit module-theoretic injectivity agrees with categorical injectivity in
`LeftMRBModCat.{w} k wt P`. -/
theorem isInjectiveLeftMRBModule_iff_injective {T : Type w}
    [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {tOp : Ω → T →ₗ[k] T} (hT : IsLeftMRBModule wt P tOp) :
    IsInjectiveLeftMRBModule.{w} wt P tOp ↔ CategoryTheory.Injective (LeftMRBModCat.of tOp hT) :=
  LeftMRBModCat.isInjectiveLeftMRBModule_iff_injective (LeftMRBModCat.of tOp hT)

/-- A left $(R, P_\Omega)$-module $(T, t_{\mathrm{op}})$ in `Type w` satisfies
`IsInjectiveLeftMRBModule.{w}` iff $T$ is an injective left `MRBOperatorRing wt P`-module under
`hT.toOperatorRingModule`. -/
theorem isInjectiveLeftMRBModule_iff_moduleInjective {T : Type w}
    [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {tOp : Ω → T →ₗ[k] T} (hT : IsLeftMRBModule wt P tOp) :
    IsInjectiveLeftMRBModule.{w} wt P tOp ↔
      (let _ := hT.toOperatorRingModule; Module.Injective (MRBOperatorRing wt P) T) := by
  let _ : Module (MRBOperatorRing wt P) T := hT.toOperatorRingModule
  rw [isInjectiveLeftMRBModule_iff_injective hT,
    ← (leftMRBModCatEquivalence.{w} wt P).map_injective_iff]
  change CategoryTheory.Injective (ModuleCat.of (MRBOperatorRing wt P) T) ↔
    Module.Injective (MRBOperatorRing wt P) T
  exact (Module.injective_iff_injective_object (MRBOperatorRing wt P) T).symm

/-- Baer's criterion for a left $(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$, formulated on left
ideals $I$ of $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ equipped with $\overline{P}_\Omega|_I$. -/
def IsBaerLeftMRBModule {M : Type u₄} [AddCommGroup M] [Module k M] [Module R M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) : Prop :=
  IsLeftMRBModule wt P mOp ∧
    ∀ (I : Ideal (MRBOperatorRing wt P))
      (φ : LeftMRBHom R (restrictSubmoduleOp (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
        (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)) mOp),
      ∃ ψ : LeftMRBHom R (MRBOperatorRing.barOp wt P) mOp,
        ψ.comp (subtypeLeftMRBHom (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
          (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)) = φ

lemma isBaerLeftMRBModule_def {M : Type u₄} [AddCommGroup M] [Module k M] [Module R M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsBaerLeftMRBModule wt P mOp =
      (IsLeftMRBModule wt P mOp ∧
        ∀ (I : Ideal (MRBOperatorRing wt P))
          (φ : LeftMRBHom R (restrictSubmoduleOp (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
            (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)) mOp),
          ∃ ψ : LeftMRBHom R (MRBOperatorRing.barOp wt P) mOp,
            ψ.comp (subtypeLeftMRBHom (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
              (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)) = φ) := rfl

@[simp, grind =] lemma isBaerLeftMRBModule_iff {M : Type u₄} [AddCommGroup M] [Module k M]
    [Module R M] (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsBaerLeftMRBModule wt P mOp ↔
      IsLeftMRBModule wt P mOp ∧
        ∀ (I : Ideal (MRBOperatorRing wt P))
          (φ : LeftMRBHom R (restrictSubmoduleOp (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
            (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)) mOp),
          ∃ ψ : LeftMRBHom R (MRBOperatorRing.barOp wt P) mOp,
            ψ.comp (subtypeLeftMRBHom (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
              (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)) = φ := Iff.rfl

/-- Submodule formulation of Baer's criterion for $(M, m_{\mathrm{op}})$, quantifying over all
$\overline{P}_\Omega$-invariant left $R$-submodules $J$ of
$R_{\mathrm{MRB}}\langle Q_\Omega\rangle$. -/
def IsBaerSubmoduleLeftMRBModule {M : Type u₄} [AddCommGroup M] [Module k M] [Module R M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) : Prop :=
  IsLeftMRBModule wt P mOp ∧
    ∀ (J : Submodule R (MRBOperatorRing wt P))
      (hJ : IsLeftMRBSubmodule (MRBOperatorRing.barOp wt P) J)
      (φ : LeftMRBHom R (restrictSubmoduleOp (MRBOperatorRing.barOp wt P) J hJ) mOp),
      ∃ ψ : LeftMRBHom R (MRBOperatorRing.barOp wt P) mOp,
        ψ.comp (subtypeLeftMRBHom (MRBOperatorRing.barOp wt P) J hJ) = φ

lemma isBaerSubmoduleLeftMRBModule_def {M : Type u₄} [AddCommGroup M] [Module k M] [Module R M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsBaerSubmoduleLeftMRBModule wt P mOp =
      (IsLeftMRBModule wt P mOp ∧
        ∀ (J : Submodule R (MRBOperatorRing wt P))
          (hJ : IsLeftMRBSubmodule (MRBOperatorRing.barOp wt P) J)
          (φ : LeftMRBHom R (restrictSubmoduleOp (MRBOperatorRing.barOp wt P) J hJ) mOp),
          ∃ ψ : LeftMRBHom R (MRBOperatorRing.barOp wt P) mOp,
            ψ.comp (subtypeLeftMRBHom (MRBOperatorRing.barOp wt P) J hJ) = φ) := rfl

@[simp, grind =] lemma isBaerSubmoduleLeftMRBModule_iff {M : Type u₄} [AddCommGroup M]
    [Module k M] [Module R M] (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsBaerSubmoduleLeftMRBModule wt P mOp ↔
      IsLeftMRBModule wt P mOp ∧
        ∀ (J : Submodule R (MRBOperatorRing wt P))
          (hJ : IsLeftMRBSubmodule (MRBOperatorRing.barOp wt P) J)
          (φ : LeftMRBHom R (restrictSubmoduleOp (MRBOperatorRing.barOp wt P) J hJ) mOp),
          ∃ ψ : LeftMRBHom R (MRBOperatorRing.barOp wt P) mOp,
            ψ.comp (subtypeLeftMRBHom (MRBOperatorRing.barOp wt P) J hJ) = φ := Iff.rfl

/-- The left-ideal and operator-invariant left-$R$-submodule formulations of Baer's criterion for
left $(R, P_\Omega)$-modules are equivalent. -/
theorem isBaerLeftMRBModule_iff_submodule {M : Type u₄} [AddCommGroup M] [Module k M] [Module R M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsBaerLeftMRBModule wt P mOp ↔ IsBaerSubmoduleLeftMRBModule wt P mOp := by
  refine ⟨fun ⟨hM, hBaer⟩ ↦ ⟨hM, fun J hJ φ ↦ ?_⟩, fun ⟨hM, hSub⟩ ↦
    ⟨hM, fun I φ ↦ hSub (I.restrictScalars R)
      (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I) φ⟩⟩
  let I : Ideal (MRBOperatorRing wt P) :=
    (MRBOperatorRing.leftIdealOrderIsoLeftMRBSubmodule wt P).symm ⟨J, hJ⟩
  let φI : LeftMRBHom R (restrictSubmoduleOp (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
      (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)) mOp :=
    { toFun := fun x ↦ φ ⟨x.1, x.2⟩,
      map_add' := by intro x y; exact map_add φ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩,
      map_smul' := by intro r x; exact map_smul φ r ⟨x.1, x.2⟩,
      map_op' := by intro ω x; exact φ.map_op ω ⟨x.1, x.2⟩ }
  obtain ⟨ψ, hψ⟩ := hBaer I φI
  exact ⟨ψ, LeftMRBHom.ext fun x ↦ DFunLike.congr_fun hψ ⟨x.1, x.2⟩⟩

/-- Equivalence between `IsBaerLeftMRBModule` on $(M, m_{\mathrm{op}})$ and Mathlib's `Module.Baer`
over `MRBOperatorRing wt P` under `hM.toOperatorRingModule`. -/
theorem isBaerLeftMRBModule_iff_moduleBaer {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M} (hM : IsLeftMRBModule wt P mOp) :
    IsBaerLeftMRBModule wt P mOp ↔
      (let _ := hM.toOperatorRingModule; Module.Baer (MRBOperatorRing wt P) M) := by
  let _ : Module (MRBOperatorRing wt P) M := hM.toOperatorRingModule
  constructor
  · rintro ⟨-, hBaer⟩; dsimp only; intro I g
    let iOp := restrictSubmoduleOp (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
      (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)
    obtain ⟨ψ, hψ⟩ := hBaer I
      { toFun := fun x ↦ g ⟨x.1, x.2⟩,
        map_add' := by intro x y; exact map_add g ⟨x.1, x.2⟩ ⟨y.1, y.2⟩,
        map_smul' := by
          intro r x
          have hx : (⟨(r • x).1, (r • x).2⟩ : I) =
              MRBOperatorRing.ofRing (wt := wt) (P := P) r • ⟨x.1, x.2⟩ :=
            Subtype.ext (MRBOperatorRing.ring_smul_def r x.1)
          rw [RingHom.id_apply, hx, g.map_smul,
            IsLeftMRBModule.toOperatorRingModule_ofRing_smul hM],
        map_op' := by
          intro ω x
          have hx : (⟨(iOp ω x).1, (iOp ω x).2⟩ : I) =
              MRBOperatorRing.qVar (wt := wt) (P := P) ω • ⟨x.1, x.2⟩ :=
            Subtype.ext (MRBOperatorRing.barOp_apply wt P ω x.1)
          rw [hx, g.map_smul, IsLeftMRBModule.toOperatorRingModule_qVar_smul hM] }
    refine ⟨LinearMap.toSpanSingleton (MRBOperatorRing wt P) M (ψ 1), fun a ha ↦ ?_⟩
    have hψa : LinearMap.toSpanSingleton (MRBOperatorRing wt P) M (ψ 1) a = ψ a :=
      (MRBOperatorRing.apply_eq_toOperatorEndAlgHom_apply_one hM ψ a).symm
    rw [hψa]; exact DFunLike.congr_fun hψ ⟨a, ha⟩
  · intro hMBaer; refine ⟨hM, fun I φ ↦ ?_⟩
    let iOp := restrictSubmoduleOp (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
      (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)
    have hmul : ∀ (a : MRBOperatorRing wt P) (y : I),
        φ ⟨a * y.1, I.smul_mem a y.2⟩ = a • φ ⟨y.1, y.2⟩ := fun a ↦ by
      induction a using MRBOperatorRing.induction_on with
      | ofRing r =>
        intro y; rw [(Subtype.ext (MRBOperatorRing.ring_smul_def r y.1).symm :
          (⟨MRBOperatorRing.ofRing r * y.1, I.smul_mem _ y.2⟩ : I.restrictScalars R) =
            r • (⟨y.1, y.2⟩ : I.restrictScalars R)),
          map_smul, (IsLeftMRBModule.toOperatorRingModule_ofRing_smul hM r _).symm]
      | qVar ω =>
        intro y; rw [(Subtype.ext (MRBOperatorRing.barOp_apply wt P ω y.1).symm :
          (⟨MRBOperatorRing.qVar ω * y.1, I.smul_mem _ y.2⟩ : I.restrictScalars R) =
            iOp ω ⟨y.1, y.2⟩),
          φ.map_op, (IsLeftMRBModule.toOperatorRingModule_qVar_smul hM ω _).symm]
      | add a₁ a₂ ha₁ ha₂ =>
        intro y; rw [(Subtype.ext (add_mul a₁ a₂ y.1) :
          (⟨(a₁ + a₂) * y.1, I.smul_mem (a₁ + a₂) y.2⟩ : I.restrictScalars R) =
            ⟨a₁ * y.1, I.smul_mem a₁ y.2⟩ + ⟨a₂ * y.1, I.smul_mem a₂ y.2⟩),
          map_add, ha₁ y, ha₂ y, add_smul]
      | mul a₁ a₂ ha₁ ha₂ =>
        intro y; rw [(Subtype.ext (mul_assoc a₁ a₂ y.1) :
          (⟨(a₁ * a₂) * y.1, I.smul_mem (a₁ * a₂) y.2⟩ : I.restrictScalars R) =
            ⟨a₁ * (a₂ * y.1), I.smul_mem a₁ (I.smul_mem a₂ y.2)⟩),
          ha₁ ⟨a₂ * y.1, I.smul_mem a₂ y.2⟩, ha₂ y, mul_smul]
    obtain ⟨g', hg'⟩ := hMBaer I
      { toFun := fun x ↦ φ ⟨x.1, x.2⟩,
        map_add' := by intro x y; exact map_add φ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩,
        map_smul' := by intro a x; exact hmul a x }
    exact ⟨{ toFun := g', map_add' := by exact map_add g',
             map_smul' := by
               intro r a
               rw [RingHom.id_apply, MRBOperatorRing.ring_smul_def, ← smul_eq_mul, g'.map_smul,
                 IsLeftMRBModule.toOperatorRingModule_ofRing_smul hM],
             map_op' := by
               intro ω a
               rw [MRBOperatorRing.barOp_apply, ← smul_eq_mul, g'.map_smul,
                 IsLeftMRBModule.toOperatorRingModule_qVar_smul hM] },
      LeftMRBHom.ext fun x ↦ hg' x.1 x.2⟩

/-- Sufficiency of Baer's criterion: if $(M, m_{\mathrm{op}})$ satisfies `IsBaerLeftMRBModule`, then
it is injective (`IsInjectiveLeftMRBModule.{w}`) with respect to test modules in **every** universe
`w`. -/
theorem isInjectiveLeftMRBModule_of_baer {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hBaer : IsBaerLeftMRBModule wt P mOp) : IsInjectiveLeftMRBModule.{w} wt P mOp := by
  have hM := hBaer.1
  let _ : Module (MRBOperatorRing wt P) M := hM.toOperatorRingModule
  have hMBaer : Module.Baer (MRBOperatorRing wt P) M :=
    (isBaerLeftMRBModule_iff_moduleBaer hM).mp hBaer
  refine ⟨hM, fun {S T} _ _ _ _ _ _ _ _ {sOp tOp} hS hT θ hθ φ ↦ ?_⟩
  let _ : Module (MRBOperatorRing wt P) S := hS.toOperatorRingModule
  let _ : Module (MRBOperatorRing wt P) T := hT.toOperatorRingModule
  obtain ⟨ψ₀, hψ₀⟩ := hMBaer.extension_property
    (IsLeftMRBModule.toOperatorLinearMap hS hT θ) hθ (IsLeftMRBModule.toOperatorLinearMap hS hM φ)
  exact ⟨IsLeftMRBModule.ofOperatorLinearMap hT hM ψ₀,
    LeftMRBHom.ext fun s ↦ DFunLike.congr_fun hψ₀ s⟩

alias IsBaerLeftMRBModule.isInjectiveLeftMRBModule := isInjectiveLeftMRBModule_of_baer

/-- Necessity of Baer's criterion (universe-lifted form, zero `Small` assumptions): if
$(M, m_{\mathrm{op}})$ is injective with respect to test modules in
`Type (max v (max u₁ (max u₃ u₂)))`, then it satisfies `IsBaerLeftMRBModule`. -/
theorem IsInjectiveLeftMRBModule.isBaerLeftMRBModule {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module R M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hInj : IsInjectiveLeftMRBModule.{max v (max u₁ (max u₃ u₂))} wt P mOp) :
    IsBaerLeftMRBModule wt P mOp := by
  refine ⟨hInj.1, fun I φ ↦ ?_⟩
  let iOp := restrictSubmoduleOp (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
    (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)
  let ι := subtypeLeftMRBHom (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
    (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)
  let eI := uliftLeftMRBEquiv.{v} R iOp
  let eA := uliftLeftMRBEquiv.{v} R (MRBOperatorRing.barOp wt P)
  obtain ⟨ψ', hψ'⟩ := hInj.2
    (MRBOperatorRing.isLeftMRBModule_leftIdeal I).ulift.{v}
    (MRBOperatorRing.isLeftMRBModule_barOp wt P).ulift.{v}
    (eA.toLeftMRBHom.comp (ι.comp eI.symm.toLeftMRBHom))
    (ULift.up_injective.comp (Subtype.val_injective.comp ULift.down_injective))
    (φ.comp eI.symm.toLeftMRBHom)
  exact ⟨ψ'.comp eA.toLeftMRBHom, LeftMRBHom.ext fun x ↦ by
    simpa only [eI, eA, LeftMRBHom.comp_apply, LeftMRBEquiv.toLeftMRBHom_apply,
      uliftLeftMRBEquiv_apply, uliftLeftMRBEquiv_symm_apply] using
      DFunLike.congr_fun hψ' (ULift.up x)⟩

/-- Baer's criterion across arbitrary universes `(u₁, u₂, u₃, u₄)` at test universe
`max u₄ (max u₁ (max u₃ u₂))` (zero `Small` assumptions). -/
theorem isInjectiveLeftMRBModule_iff_baer_max {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsInjectiveLeftMRBModule.{max u₄ (max u₁ (max u₃ u₂))} wt P mOp ↔
      IsBaerLeftMRBModule wt P mOp :=
  ⟨IsInjectiveLeftMRBModule.isBaerLeftMRBModule.{u₄}, isInjectiveLeftMRBModule_of_baer⟩

/-- Baer's criterion at the native universe `max u₁ (max u₃ u₂)` of `MRBOperatorRing wt P`. -/
theorem isInjectiveLeftMRBModule_iff_baer_operatorUniv {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsInjectiveLeftMRBModule.{max u₁ (max u₃ u₂)} wt P mOp ↔ IsBaerLeftMRBModule wt P mOp :=
  ⟨IsInjectiveLeftMRBModule.isBaerLeftMRBModule.{0}, isInjectiveLeftMRBModule_of_baer⟩

end InjectiveAndBaer

section BaerSingleUniverse

universe u

/-- Baer's criterion for left $(R, P_\Omega)$-modules in a single universe `u`. -/
theorem isInjectiveLeftMRBModule_iff_baer {k Ω R M : Type u} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsInjectiveLeftMRBModule.{u} wt P mOp ↔ IsBaerLeftMRBModule wt P mOp :=
  isInjectiveLeftMRBModule_iff_baer_max wt P mOp

/-- Operator-invariant left-$R$-submodule formulation of Baer's criterion in universe `u`. -/
theorem isInjectiveLeftMRBModule_iff_baerSubmodule {k Ω R M : Type u}
    [CommRing k] [Ring R] [Algebra k R] [AddCommGroup M] [Module k M] [Module R M]
    [IsScalarTower k R M] (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsInjectiveLeftMRBModule.{u} wt P mOp ↔ IsBaerSubmoduleLeftMRBModule wt P mOp :=
  (isInjectiveLeftMRBModule_iff_baer wt P mOp).trans (isBaerLeftMRBModule_iff_submodule wt P mOp)

end BaerSingleUniverse

/-! ### Divisible coinduced modules and enough injectives -/

section CoinducedAndEnoughInjectives

universe w u₁ u₂ u₃ u₄

/-- Coinduced left $(R, P_\Omega)$-module carrier
$\mathrm{Hom}_{\mathbb{Z}}(R_{\mathrm{MRB}}\langle Q_\Omega\rangle, G)$ associated to an additive
abelian group $G$. -/
structure CoindMRB {k : Type u₁} {Ω : Type u₂} {R : Type u₃} [CommRing k] [Ring R] [Algebra k R]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (G : Type u₄) [AddCommGroup G] where
  /-- Underlying additive group homomorphism $R_{\mathrm{MRB}}\langle Q_\Omega\rangle \to+ G$. -/
  toAddMonoidHom : MRBOperatorRing wt P →+ G

namespace CoindMRB

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {G : Type u₄}
  [CommRing k] [Ring R] [Algebra k R] [AddCommGroup G] {wt : Ω → k} {P : Ω → R →ₗ[k] R}

lemma toAddMonoidHom_injective :
    Function.Injective (toAddMonoidHom : CoindMRB wt P G → (MRBOperatorRing wt P →+ G))
  | ⟨_⟩, ⟨_⟩, rfl => rfl

instance instFunLike : FunLike (CoindMRB wt P G) (MRBOperatorRing wt P) G where
  coe f := f.toAddMonoidHom
  coe_injective _ _ h := by exact toAddMonoidHom_injective (DFunLike.coe_injective h)

instance instAddMonoidHomClass : AddMonoidHomClass (CoindMRB wt P G) (MRBOperatorRing wt P) G where
  map_add f := by exact map_add f.toAddMonoidHom
  map_zero f := by exact map_zero f.toAddMonoidHom

@[ext]
theorem ext {f₁ f₂ : CoindMRB wt P G} (h : ∀ a : MRBOperatorRing wt P, f₁ a = f₂ a) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp, grind =] lemma toAddMonoidHom_apply (f : CoindMRB wt P G) (a : MRBOperatorRing wt P) :
    f.toAddMonoidHom a = f a := rfl
@[simp] lemma mk_apply (f : MRBOperatorRing wt P →+ G) (a : MRBOperatorRing wt P) :
    (⟨f⟩ : CoindMRB wt P G) a = f a := rfl

/-- Base $k$-scalar action on `CoindMRB wt P G` defined by $(c \cdot f)(a) = f(c \cdot a)$. -/
instance instSMulBase : SMul k (CoindMRB wt P G) where
  smul c f := ⟨{ toFun := fun a ↦ f (c • a), map_zero' := by rw [smul_zero, map_zero],
                 map_add' := by intro a b; rw [smul_add, map_add] }⟩

@[simp, grind =] lemma smul_k_apply (c : k) (f : CoindMRB wt P G) (a : MRBOperatorRing wt P) :
    (c • f) a = f (c • a) := rfl

instance instZero : Zero (CoindMRB wt P G) := ⟨⟨0⟩⟩
instance instAdd : Add (CoindMRB wt P G) := ⟨fun f g ↦ ⟨f.toAddMonoidHom + g.toAddMonoidHom⟩⟩
instance instNeg : Neg (CoindMRB wt P G) := ⟨fun f ↦ ⟨-f.toAddMonoidHom⟩⟩
instance instSub : Sub (CoindMRB wt P G) := ⟨fun f g ↦ ⟨f.toAddMonoidHom - g.toAddMonoidHom⟩⟩
instance instSMulNat : SMul ℕ (CoindMRB wt P G) := ⟨fun n f ↦ (n : k) • f⟩
instance instSMulInt : SMul ℤ (CoindMRB wt P G) := ⟨fun z f ↦ (z : k) • f⟩

@[simp, grind =] lemma zero_apply (a : MRBOperatorRing wt P) : (0 : CoindMRB wt P G) a = 0 := rfl
@[simp, grind =] lemma add_apply (f g : CoindMRB wt P G) (a : MRBOperatorRing wt P) :
    (f + g) a = f a + g a := rfl
@[simp, grind =] lemma neg_apply (f : CoindMRB wt P G) (a : MRBOperatorRing wt P) :
    (-f) a = -f a := rfl
@[simp, grind =] lemma sub_apply (f g : CoindMRB wt P G) (a : MRBOperatorRing wt P) :
    (f - g) a = f a - g a := rfl
@[simp, grind =] lemma nsmul_apply (n : ℕ) (f : CoindMRB wt P G) (a : MRBOperatorRing wt P) :
    (n • f) a = n • f a := by
  change f ((n : k) • a) = n • f a; rw [Nat.cast_smul_eq_nsmul, map_nsmul]
@[simp, grind =] lemma zsmul_apply (z : ℤ) (f : CoindMRB wt P G) (a : MRBOperatorRing wt P) :
    (z • f) a = z • f a := by
  change f ((z : k) • a) = z • f a; rw [Int.cast_smul_eq_zsmul, map_zsmul]

/-- Additive abelian group structure on `CoindMRB wt P G`, with `nsmul` and `zsmul` definitionally
aligned with `instSMulBase` so `AddCommGroup.toIntModule` and `instModuleBase` agree definitionally
when $k = \mathbb{Z}$. -/
instance instAddCommGroup : AddCommGroup (CoindMRB wt P G) :=
  toAddMonoidHom_injective.addCommGroup toAddMonoidHom
    (by rfl) (by intro _ _; rfl) (by intro _; rfl) (by intro _ _; rfl)
    (by intro f n; exact AddMonoidHom.ext fun a ↦ nsmul_apply n f a)
    (by intro f z; exact AddMonoidHom.ext fun a ↦ zsmul_apply z f a)

/-- Additive isomorphism identifying `CoindMRB wt P G` with `MRBOperatorRing wt P →+ G`. -/
def toAddMonoidHomAddEquiv : CoindMRB wt P G ≃+ (MRBOperatorRing wt P →+ G) :=
  { toFun := toAddMonoidHom, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl }

/-- Base $k$-module structure on `CoindMRB wt P G` defined by $(c \cdot f)(a) = f(c \cdot a)$. -/
instance instModuleBase : Module k (CoindMRB wt P G) where
  one_smul f := by exact ext fun a ↦ by change f ((1 : k) • a) = f a; rw [one_smul]
  mul_smul c₁ c₂ f := by
    exact ext fun a ↦ by change f ((c₁ * c₂) • a) = f (c₂ • (c₁ • a)); rw [mul_comm c₁ c₂, mul_smul]
  smul_zero _ := by exact ext fun _ ↦ rfl
  smul_add _ _ _ := by exact ext fun _ ↦ rfl
  add_smul c₁ c₂ f := by
    exact ext fun a ↦ by change f ((c₁ + c₂) • a) = f (c₁ • a) + f (c₂ • a); rw [add_smul, map_add]
  zero_smul f := by exact ext fun a ↦ by change f ((0 : k) • a) = 0; rw [zero_smul, map_zero]

/-- Left $R$-module structure on `CoindMRB wt P G`: $(r \cdot f)(a) = f(a \, \mathrm{ofRing}(r))$.
-/
instance instModuleRing : Module R (CoindMRB wt P G) where
  smul r f := ⟨{ toFun := fun a ↦ f (a * MRBOperatorRing.ofRing r),
                 map_zero' := by rw [zero_mul, map_zero],
                 map_add' := by intro a b; rw [add_mul, map_add] }⟩
  one_smul f := by
    refine ext fun a ↦ ?_; change f (a * MRBOperatorRing.ofRing 1) = f a
    rw [map_one (MRBOperatorRing.ofRing (wt := wt) (P := P)), mul_one]
  mul_smul r₁ r₂ f := by
    refine ext fun a ↦ ?_
    change f (a * MRBOperatorRing.ofRing (r₁ * r₂)) =
      f (a * MRBOperatorRing.ofRing r₁ * MRBOperatorRing.ofRing r₂)
    rw [map_mul (MRBOperatorRing.ofRing (wt := wt) (P := P)), mul_assoc]
  smul_zero _ := by exact ext fun _ ↦ rfl
  smul_add _ _ _ := by exact ext fun _ ↦ rfl
  add_smul r₁ r₂ f := by
    refine ext fun a ↦ ?_
    change f (a * MRBOperatorRing.ofRing (r₁ + r₂)) =
      f (a * MRBOperatorRing.ofRing r₁) + f (a * MRBOperatorRing.ofRing r₂)
    rw [map_add (MRBOperatorRing.ofRing (wt := wt) (P := P)), mul_add, map_add]
  zero_smul f := by
    refine ext fun a ↦ ?_; change f (a * MRBOperatorRing.ofRing 0) = 0
    rw [map_zero (MRBOperatorRing.ofRing (wt := wt) (P := P)), mul_zero, map_zero]

@[simp, grind =] lemma smul_ring_apply (r : R) (f : CoindMRB wt P G) (a : MRBOperatorRing wt P) :
    (r • f) a = f (a * MRBOperatorRing.ofRing r) := rfl

/-- Scalar-tower compatibility between the $k$-action and left $R$-action on `CoindMRB wt P G`. -/
instance instIsScalarTower : IsScalarTower k R (CoindMRB wt P G) where
  smul_assoc c r f := by
    refine ext fun a ↦ ?_
    change f (a * MRBOperatorRing.ofRing (c • r)) = f ((c • a) * MRBOperatorRing.ofRing r)
    rw [map_smul (MRBOperatorRing.ofRing (wt := wt) (P := P)), mul_smul_comm, smul_mul_assoc]

end CoindMRB

section CoindOperatorsAndInjectivity

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} [CommRing k] [Ring R] [Algebra k R]

/-- Induced $k$-linear operator family $\mathfrak{q}_\omega(f)(a) = f(a Q_\omega)$ on
`CoindMRB wt P G`. -/
def coindMRBOp (wt : Ω → k) (P : Ω → R →ₗ[k] R) (G : Type u₄) [AddCommGroup G] (ω : Ω) :
    CoindMRB wt P G →ₗ[k] CoindMRB wt P G where
  toFun f := ⟨{ toFun := fun a ↦ f (a * MRBOperatorRing.qVar ω),
                map_zero' := by rw [zero_mul, map_zero],
                map_add' := by intro a b; rw [add_mul, map_add] }⟩
  map_add' _ _ := by exact CoindMRB.ext fun _ ↦ rfl
  map_smul' c f := by
    exact CoindMRB.ext fun a ↦ by
      simp only [RingHom.id_apply, CoindMRB.mk_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        CoindMRB.smul_k_apply, smul_mul_assoc]

@[simp, grind =] lemma coindMRBOp_apply (wt : Ω → k) (P : Ω → R →ₗ[k] R) (G : Type u₄)
    [AddCommGroup G] (ω : Ω) (f : CoindMRB wt P G) (a : MRBOperatorRing wt P) :
    coindMRBOp wt P G ω f a = f (a * MRBOperatorRing.qVar ω) := rfl

/-- Equipped with `coindMRBOp wt P G`, $\mathrm{Hom}_{\mathbb{Z}}(R_{\mathrm{MRB}}\langle
Q_\Omega\rangle, G)$ is a left $(R, P_\Omega)$-module for any additive abelian group $G$. -/
theorem isLeftMRBModule_coindMRB (wt : Ω → k) (P : Ω → R →ₗ[k] R) (G : Type u₄) [AddCommGroup G] :
    IsLeftMRBModule wt P (coindMRBOp wt P G) := by
  rw [isLeftMRBModule_iff]; intro α β r f; ext a
  simp only [CoindMRB.smul_ring_apply, CoindMRB.smul_k_apply, CoindMRB.add_apply, coindMRBOp_apply]
  simpa only [mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc, map_add] using
    congr_arg (fun u ↦ f (a * u)) (MRBOperatorRing.ofRing_apply_mul_qVar (wt := wt) (P := P) α β r)

/-- The induced representation of `MRBOperatorRing wt P` on `CoindMRB wt P G` acts by right
multiplication in the argument: $(b \cdot f)(a) = f(a b)$. -/
theorem coindMRB_toOperatorEndAlgHom_apply {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {G : Type u₄} [AddCommGroup G] (b : MRBOperatorRing wt P) (f : CoindMRB wt P G)
    (a : MRBOperatorRing wt P) :
    IsLeftMRBModule.toOperatorEndAlgHom (isLeftMRBModule_coindMRB wt P G) b f a = f (a * b) := by
  have hgen : ∀ (g : CoindMRB wt P G) (x : MRBOperatorRing wt P),
      IsLeftMRBModule.toOperatorEndAlgHom (isLeftMRBModule_coindMRB wt P G) b g x = g (x * b) := by
    induction b using MRBOperatorRing.induction_on with
    | ofRing r =>
      intro g x; rw [IsLeftMRBModule.toOperatorEndAlgHom_ofRing_apply, CoindMRB.smul_ring_apply]
    | qVar ω =>
      intro g x; rw [IsLeftMRBModule.toOperatorEndAlgHom_qVar_apply, coindMRBOp_apply]
    | add b₁ b₂ hb₁ hb₂ =>
      intro g x; rw [map_add, LinearMap.add_apply, CoindMRB.add_apply, hb₁, hb₂, mul_add, map_add]
    | mul b₁ b₂ hb₁ hb₂ =>
      intro g x; rw [map_mul, mul_apply_eq_comp, hb₁, hb₂, mul_assoc]
  exact hgen f a

/-- When $G$ is a divisible abelian group (`[DivisibleBy G ℤ]`),
$(\mathrm{Hom}_{\mathbb{Z}}(R_{\mathrm{MRB}}\langle Q_\Omega\rangle, G), \mathfrak{q}_\Omega)$
satisfies Baer's criterion `IsBaerLeftMRBModule`. -/
theorem isBaerLeftMRBModule_coindMRB (wt : Ω → k) (P : Ω → R →ₗ[k] R)
    (G : Type u₄) [AddCommGroup G] [DivisibleBy G ℤ] :
    IsBaerLeftMRBModule wt P (coindMRBOp wt P G) := by
  refine ⟨isLeftMRBModule_coindMRB wt P G, fun I ψ ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := (Module.Baer.of_divisible G).extension_property_addMonoidHom
    (I.restrictScalars R).subtype.toAddMonoidHom Subtype.val_injective
    { toFun := fun i ↦ ψ i 1, map_zero' := by rw [map_zero, CoindMRB.zero_apply],
      map_add' := by intro x y; rw [map_add, CoindMRB.add_apply] }
  let θ' : LeftMRBHom R (MRBOperatorRing.barOp wt P) (coindMRBOp wt P G) :=
    { toFun := fun a ↦ ⟨{ toFun := fun b ↦ θ (b * a), map_zero' := by rw [zero_mul, map_zero],
                          map_add' := by intro b₁ b₂; rw [add_mul, map_add] }⟩
      map_add' := by
        intro a₁ a₂; exact CoindMRB.ext fun b ↦ by
          simp only [CoindMRB.mk_apply, CoindMRB.add_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            mul_add, map_add]
      map_smul' := by
        intro r a; exact CoindMRB.ext fun b ↦ by
          simp only [RingHom.id_apply, CoindMRB.mk_apply, CoindMRB.smul_ring_apply,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk, MRBOperatorRing.ring_smul_def, mul_assoc]
      map_op' := by
        intro ω a; exact CoindMRB.ext fun b ↦ by
          simp only [CoindMRB.mk_apply, coindMRBOp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            MRBOperatorRing.barOp_apply, mul_assoc] }
  let iOp := restrictSubmoduleOp (MRBOperatorRing.barOp wt P) (I.restrictScalars R)
    (MRBOperatorRing.isLeftMRBSubmodule_restrictScalars I)
  have hψmul : ∀ (b : MRBOperatorRing wt P) (j : I.restrictScalars R) (c : MRBOperatorRing wt P),
      ψ ⟨b * j.1, I.smul_mem b j.2⟩ c = ψ j (c * b) := fun b ↦ by
    induction b using MRBOperatorRing.induction_on with
    | ofRing r =>
      intro j c; rw [(Subtype.ext (MRBOperatorRing.ring_smul_def r j.1).symm :
        (⟨MRBOperatorRing.ofRing r * j.1, I.smul_mem _ j.2⟩ : I.restrictScalars R) = r • j),
        map_smul, CoindMRB.smul_ring_apply]
    | qVar ω =>
      intro j c; rw [(Subtype.ext (MRBOperatorRing.barOp_apply wt P ω j.1).symm :
        (⟨MRBOperatorRing.qVar ω * j.1, I.smul_mem _ j.2⟩ : I.restrictScalars R) = iOp ω j),
        ψ.map_op, coindMRBOp_apply]
    | add b₁ b₂ hb₁ hb₂ =>
      intro j c; rw [(Subtype.ext (add_mul b₁ b₂ j.1) :
        (⟨(b₁ + b₂) * j.1, I.smul_mem (b₁ + b₂) j.2⟩ : I.restrictScalars R) =
          ⟨b₁ * j.1, I.smul_mem b₁ j.2⟩ + ⟨b₂ * j.1, I.smul_mem b₂ j.2⟩),
        map_add, CoindMRB.add_apply, hb₁, hb₂, mul_add, map_add (ψ j)]
    | mul b₁ b₂ hb₁ hb₂ =>
      intro j c; rw [(Subtype.ext (mul_assoc b₁ b₂ j.1) :
        (⟨(b₁ * b₂) * j.1, I.smul_mem (b₁ * b₂) j.2⟩ : I.restrictScalars R) =
          ⟨b₁ * (b₂ * j.1), I.smul_mem b₁ (I.smul_mem b₂ j.2)⟩),
        hb₁ ⟨b₂ * j.1, I.smul_mem b₂ j.2⟩ c, hb₂ j (c * b₁), mul_assoc]
  refine ⟨θ', LeftMRBHom.ext fun i ↦ CoindMRB.ext fun b ↦ ?_⟩
  have hθi : θ (b * i.1) = ψ ⟨b * i.1, I.smul_mem b i.2⟩ 1 :=
    DFunLike.congr_fun hθ ⟨b * i.1, I.smul_mem b i.2⟩
  change θ (b * i.1) = ψ i b; rw [hθi, hψmul b i 1, one_mul]

/-- When $G$ is a divisible abelian group (`[DivisibleBy G ℤ]`), the coinduced pair
$(\mathrm{Hom}_{\mathbb{Z}}(R_{\mathrm{MRB}}\langle Q_\Omega\rangle, G), \mathfrak{q}_\Omega)$ is an
injective left $(R, P_\Omega)$-module with respect to test modules in **every** universe `w`. -/
theorem isInjectiveLeftMRBModule_coindMRB (wt : Ω → k) (P : Ω → R →ₗ[k] R)
    (G : Type u₄) [AddCommGroup G] [DivisibleBy G ℤ] :
    IsInjectiveLeftMRBModule.{w} wt P (coindMRBOp wt P G) :=
  (isBaerLeftMRBModule_coindMRB wt P G).isInjectiveLeftMRBModule

/-- Canonical action-evaluation monomorphism $m \mapsto (a \mapsto a \cdot m)$ into
`CoindMRB wt P M`. -/
def coindUnitLeftMRBHom {M : Type u₄} [AddCommGroup M] [Module k M] [Module R M]
    [IsScalarTower k R M] {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) : LeftMRBHom R mOp (coindMRBOp wt P M) where
  toFun m := ⟨{ toFun := fun a ↦ IsLeftMRBModule.toOperatorEndAlgHom hM a m,
                map_zero' := by rw [map_zero, LinearMap.zero_apply],
                map_add' := by intro a b; rw [map_add, LinearMap.add_apply] }⟩
  map_add' m₁ m₂ := by
    exact CoindMRB.ext fun a ↦ map_add (IsLeftMRBModule.toOperatorEndAlgHom hM a) m₁ m₂
  map_smul' r m := by
    exact CoindMRB.ext fun a ↦ by
      simp only [RingHom.id_apply, CoindMRB.mk_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        CoindMRB.smul_ring_apply, map_mul, mul_apply_eq_comp,
        IsLeftMRBModule.toOperatorEndAlgHom_ofRing_apply]
  map_op' ω m := by
    exact CoindMRB.ext fun a ↦ by
      simp only [CoindMRB.mk_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coindMRBOp_apply,
        map_mul, mul_apply_eq_comp, IsLeftMRBModule.toOperatorEndAlgHom_qVar_apply]

@[simp, grind =] lemma coindUnitLeftMRBHom_apply {M : Type u₄} [AddCommGroup M] [Module k M]
    [Module R M] [IsScalarTower k R M] {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) (m : M) (a : MRBOperatorRing wt P) :
    coindUnitLeftMRBHom hM m a = IsLeftMRBModule.toOperatorEndAlgHom hM a m := rfl
@[grind =] lemma coindUnitLeftMRBHom_apply_one {M : Type u₄} [AddCommGroup M] [Module k M]
    [Module R M] [IsScalarTower k R M] {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) (m : M) : coindUnitLeftMRBHom hM m 1 = m := by
  rw [coindUnitLeftMRBHom_apply, map_one, one_apply_eq_self]

/-- The canonical evaluation homomorphism `coindUnitLeftMRBHom hM` is injective. -/
theorem coindUnitLeftMRBHom_injective {M : Type u₄} [AddCommGroup M] [Module k M] [Module R M]
    [IsScalarTower k R M] {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) : Function.Injective (coindUnitLeftMRBHom hM) :=
  fun _ _ hm ↦ by
    simpa only [coindUnitLeftMRBHom_apply_one] using congr_arg (fun f : CoindMRB wt P M ↦ f 1) hm

/-- Postcomposition homomorphism $\eta \mapsto \theta' \circ \eta$ on coinduced MRB modules. -/
def coindMapLeftMRBHom (wt : Ω → k) (P : Ω → R →ₗ[k] R)
    {M : Type u₄} {G : Type w} [AddCommGroup M] [AddCommGroup G] (θ' : M →+ G) :
    LeftMRBHom R (coindMRBOp wt P M) (coindMRBOp wt P G) where
  toFun η := ⟨θ'.comp η.toAddMonoidHom⟩
  map_add' η₁ η₂ := by exact CoindMRB.ext fun a ↦ map_add θ' (η₁ a) (η₂ a)
  map_smul' _ _ := by exact CoindMRB.ext fun _ ↦ rfl
  map_op' _ _ := by exact CoindMRB.ext fun _ ↦ rfl

@[simp, grind =] lemma coindMapLeftMRBHom_apply (wt : Ω → k) (P : Ω → R →ₗ[k] R)
    {M : Type u₄} {G : Type w} [AddCommGroup M] [AddCommGroup G]
    (θ' : M →+ G) (η : CoindMRB wt P M) (a : MRBOperatorRing wt P) :
    coindMapLeftMRBHom wt P θ' η a = θ' (η a) := rfl

/-- `coindMapLeftMRBHom wt P θ'` preserves injectivity whenever $\theta'$ is injective. -/
theorem coindMapLeftMRBHom_injective (wt : Ω → k) (P : Ω → R →ₗ[k] R)
    {M : Type u₄} {G : Type w} [AddCommGroup M] [AddCommGroup G]
    {θ' : M →+ G} (hθ' : Function.Injective θ') :
    Function.Injective (coindMapLeftMRBHom wt P θ') :=
  fun _ _ h ↦ CoindMRB.ext fun a ↦ hθ' (congr_arg (fun f : CoindMRB wt P G ↦ f a) h)

/-- Canonical divisible-group embedding $M \hookrightarrow \prod_{\chi \in M^\star} \mathbb{Q}/
\mathbb{Z}$. -/
def divisibleHullEmbedding (M : Type u₄) [AddCommGroup M] :
    M →+ (CharacterModule M → AddCircle (1 : ℚ)) where
  toFun m c := c m; map_zero' := by exact funext fun c ↦ map_zero c
  map_add' x y := by exact funext fun c ↦ map_add c x y

@[simp, grind =] lemma divisibleHullEmbedding_apply (M : Type u₄) [AddCommGroup M] (m : M)
    (c : CharacterModule M) : divisibleHullEmbedding M m c = c m := rfl

/-- `divisibleHullEmbedding M` is injective for every additive abelian group $M$. -/
theorem divisibleHullEmbedding_injective (M : Type u₄) [AddCommGroup M] :
    Function.Injective (divisibleHullEmbedding M) :=
  (injective_iff_map_eq_zero _).mpr fun _ hm ↦
    CharacterModule.eq_zero_of_character_apply fun c ↦ congr_fun hm c

/-- Canonical injective left $(R, P_\Omega)$-module envelope of $M$. -/
abbrev InjectiveEnvelopeMRB (wt : Ω → k) (P : Ω → R →ₗ[k] R) (M : Type u₄) [AddCommGroup M] :
    Type (max (max u₁ (max u₃ u₂)) u₄) :=
  CoindMRB wt P (CharacterModule M → AddCircle (1 : ℚ))

/-- Operator family on `InjectiveEnvelopeMRB wt P M`. -/
def injectiveEnvelopeMRBOp (wt : Ω → k) (P : Ω → R →ₗ[k] R) (M : Type u₄) [AddCommGroup M] :
    Ω → InjectiveEnvelopeMRB wt P M →ₗ[k] InjectiveEnvelopeMRB wt P M :=
  coindMRBOp wt P (CharacterModule M → AddCircle (1 : ℚ))

/-- `InjectiveEnvelopeMRB wt P M` is injective with respect to test modules in every universe `w`.
-/
theorem isInjectiveLeftMRBModule_injectiveEnvelopeMRB
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (M : Type u₄) [AddCommGroup M] :
    IsInjectiveLeftMRBModule.{w} wt P (injectiveEnvelopeMRBOp wt P M) :=
  isInjectiveLeftMRBModule_coindMRB wt P (CharacterModule M → AddCircle (1 : ℚ))

/-- Canonical monomorphism embedding $(M, m_{\mathrm{op}})$ into `InjectiveEnvelopeMRB wt P M`. -/
def injectiveHullEmbedding {M : Type u₄} [AddCommGroup M] [Module k M] [Module R M]
    [IsScalarTower k R M] {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) : LeftMRBHom R mOp (injectiveEnvelopeMRBOp wt P M) :=
  (coindMapLeftMRBHom wt P (divisibleHullEmbedding M)).comp (coindUnitLeftMRBHom hM)

@[simp, grind =] lemma injectiveHullEmbedding_apply {M : Type u₄} [AddCommGroup M] [Module k M]
    [Module R M] [IsScalarTower k R M] {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) (m : M) (a : MRBOperatorRing wt P) (c : CharacterModule M) :
    injectiveHullEmbedding hM m a c = c (IsLeftMRBModule.toOperatorEndAlgHom hM a m) := rfl

/-- The canonical embedding `injectiveHullEmbedding hM` is injective. -/
theorem injectiveHullEmbedding_injective {M : Type u₄} [AddCommGroup M] [Module k M] [Module R M]
    [IsScalarTower k R M] {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) : Function.Injective (injectiveHullEmbedding hM) :=
  (coindMapLeftMRBHom_injective wt P (divisibleHullEmbedding_injective M)).comp
    (coindUnitLeftMRBHom_injective hM)

/-- Every left $(R, P_\Omega)$-module embeds into a divisible coinduced injective module. -/
theorem IsLeftMRBModule.exists_coind_injective_embedding {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M} (hM : IsLeftMRBModule wt P mOp) :
    ∃ (G : Type u₄) (_ : AddCommGroup G) (_ : DivisibleBy G ℤ),
      IsInjectiveLeftMRBModule.{w} wt P (coindMRBOp wt P G) ∧
        ∃ ι : LeftMRBHom R mOp (coindMRBOp wt P G), Function.Injective ι :=
  ⟨CharacterModule M → AddCircle (1 : ℚ), inferInstance, inferInstance,
    isInjectiveLeftMRBModule_injectiveEnvelopeMRB wt P M,
    injectiveHullEmbedding hM, injectiveHullEmbedding_injective hM⟩

/-- Every left $(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$ can be embedded into an injective left
$(R, P_\Omega)$-module. -/
theorem IsLeftMRBModule.exists_injective_embedding {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M} (hM : IsLeftMRBModule wt P mOp) :
    ∃ (J : Type (max (max u₁ (max u₃ u₂)) u₄)) (_ : AddCommGroup J) (_ : Module k J)
      (_ : Module R J) (_ : IsScalarTower k R J) (jOp : Ω → J →ₗ[k] J),
      IsInjectiveLeftMRBModule.{w} wt P jOp ∧
        ∃ ι : LeftMRBHom R mOp jOp, Function.Injective ι :=
  ⟨InjectiveEnvelopeMRB wt P M, inferInstance, inferInstance, inferInstance, inferInstance,
    injectiveEnvelopeMRBOp wt P M, isInjectiveLeftMRBModule_injectiveEnvelopeMRB.{w} wt P M,
    injectiveHullEmbedding hM, injectiveHullEmbedding_injective hM⟩

end CoindOperatorsAndInjectivity

end CoinducedAndEnoughInjectives

section InjectiveSingleUniverse

universe u

/-- Explicit injective presentation of `X` in `LeftMRBModCat.{u} k wt P`. -/
noncomputable def LeftMRBModCat.injectivePresentation {k Ω R : Type u}
    [CommRing k] [Ring R] [Algebra k R] {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (X : LeftMRBModCat.{u} k wt P) : InjectivePresentation X where
  J := LeftMRBModCat.of (injectiveEnvelopeMRBOp wt P X.carrier)
    (isLeftMRBModule_coindMRB wt P (CharacterModule X.carrier → AddCircle (1 : ℚ)))
  injective := by
    exact (LeftMRBModCat.isInjectiveLeftMRBModule_iff_injective _).mp
      (isInjectiveLeftMRBModule_injectiveEnvelopeMRB.{u} wt P X.carrier)
  f := injectiveHullEmbedding X.isLeftMRB
  mono := by
    exact (LeftMRBModCat.mono_iff_injective (X := X)
      (Y := LeftMRBModCat.of (injectiveEnvelopeMRBOp wt P X.carrier)
        (isLeftMRBModule_coindMRB wt P (CharacterModule X.carrier → AddCircle (1 : ℚ))))
      (injectiveHullEmbedding X.isLeftMRB)).mpr (injectiveHullEmbedding_injective X.isLeftMRB)

/-- There are enough injective objects in $_{(R, P_\Omega)}\mathbf{Mod}$. -/
instance LeftMRBModCat.instEnoughInjectives {k Ω R : Type u}
    [CommRing k] [Ring R] [Algebra k R] {wt : Ω → k} {P : Ω → R →ₗ[k] R} :
    EnoughInjectives (LeftMRBModCat.{u} k wt P) where
  presentation X := ⟨LeftMRBModCat.injectivePresentation X⟩

end InjectiveSingleUniverse

/-! ### Non-commutative multi-operator intended-domain benchmarks -/

section Benchmarks

universe w

private def benchEv00 : (Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) →+ ℚ where
  toFun x := (x.1 0 0 : ℚ)
  map_zero' := by exact Int.cast_zero
  map_add' x y := by exact Int.cast_add (x.1 0 0) (y.1 0 0)

@[simp] private lemma benchEv00_apply (x : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
    benchEv00 x = (x.1 0 0 : ℚ) := rfl

/-- Projectivity of the two-generator free left $(R, P_\Omega)$-module over
$M_2(\mathbb{Z}) \times M_2(\mathbb{Z})$. -/
theorem isProjectiveLeftMRBModule_benchmarkOp1_fin2 :
    IsProjectiveLeftMRBModule.{w} benchmarkWeight1 benchmarkOp1
      (freeLeftMRBOp benchmarkWeight1 benchmarkOp1 (Fin 2)) :=
  isProjectiveLeftMRBModule_freeLeftMRBModule.{w} benchmarkWeight1 benchmarkOp1 (Fin 2)

/-- Projectivity of `(MRBOperatorRing benchmarkWeight1 benchmarkOp1, barOp ...)` over
$M_2(\mathbb{Z}) \times M_2(\mathbb{Z})$. -/
theorem isProjectiveLeftMRBModule_benchmarkOperatorRing :
    IsProjectiveLeftMRBModule.{w} benchmarkWeight1 benchmarkOp1
      (MRBOperatorRing.barOp benchmarkWeight1 benchmarkOp1) :=
  isProjectiveLeftMRBModule_barOp.{w} benchmarkWeight1 benchmarkOp1

/-- Injectivity of `CoindMRB benchmarkWeight1 benchmarkOp1 ℚ` over
$M_2(\mathbb{Z}) \times M_2(\mathbb{Z})$. -/
theorem isInjectiveLeftMRBModule_coind_benchmarkOp1_rat :
    IsInjectiveLeftMRBModule.{w} benchmarkWeight1 benchmarkOp1
      (coindMRBOp benchmarkWeight1 benchmarkOp1 ℚ) :=
  isInjectiveLeftMRBModule_coindMRB.{w} benchmarkWeight1 benchmarkOp1 ℚ

/-- Baer property on `CoindMRB benchmarkWeight1 benchmarkOp1 ℚ`. -/
theorem isBaerLeftMRBModule_coind_benchmarkOp1_rat :
    IsBaerLeftMRBModule benchmarkWeight1 benchmarkOp1
      (coindMRBOp benchmarkWeight1 benchmarkOp1 ℚ) :=
  isBaerLeftMRBModule_coindMRB benchmarkWeight1 benchmarkOp1 ℚ

/-- `CoindMRB benchmarkWeight1 benchmarkOp1 ℚ` has distinct operators `false` and `true`. -/
theorem coindMRBOp_benchmarkOp1_rat_false_ne_true :
    coindMRBOp benchmarkWeight1 benchmarkOp1 ℚ false ≠
      coindMRBOp benchmarkWeight1 benchmarkOp1 ℚ true := by
  intro h
  let hSelf := isMultipleRotaBaxterAlgebra_benchmarkOp1.isLeftMRBModule_self
  let f₀ := coindMapLeftMRBHom benchmarkWeight1 benchmarkOp1 benchEv00 (coindUnitLeftMRBHom hSelf 1)
  have hf := congr_arg (fun T ↦ T f₀ 1) h
  simp only [f₀, coindMRBOp_apply, one_mul, coindMapLeftMRBHom_apply, coindUnitLeftMRBHom_apply,
    IsLeftMRBModule.toOperatorEndAlgHom_qVar_apply, benchEv00_apply, benchmarkOp1_false_apply,
    benchmarkOp1_true_apply, Matrix.smul_apply, Prod.fst_one, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hf
  norm_num at hf

/-- Non-vanishing of `coindMRBOp benchmarkWeight1 benchmarkOp1 ℚ false`. -/
theorem coindMRBOp_benchmarkOp1_rat_false_ne_zero :
    coindMRBOp benchmarkWeight1 benchmarkOp1 ℚ false ≠ 0 := by
  intro h
  let hSelf := isMultipleRotaBaxterAlgebra_benchmarkOp1.isLeftMRBModule_self
  let f₀ := coindMapLeftMRBHom benchmarkWeight1 benchmarkOp1 benchEv00 (coindUnitLeftMRBHom hSelf 1)
  have hf := congr_arg (fun T ↦ T f₀ 1) h
  simp only [f₀, coindMRBOp_apply, one_mul, coindMapLeftMRBHom_apply, coindUnitLeftMRBHom_apply,
    IsLeftMRBModule.toOperatorEndAlgHom_qVar_apply, LinearMap.zero_apply, CoindMRB.zero_apply,
    benchEv00_apply, benchmarkOp1_false_apply, Matrix.smul_apply, Prod.fst_one,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at hf
  norm_num at hf

/-- Explicit injective embedding of `(M_2(ℤ) × M_2(ℤ), benchmarkOp1)` into its injective envelope.
-/
theorem benchmarkOp1_injectiveHullEmbedding_injective :
    Function.Injective
      (injectiveHullEmbedding isMultipleRotaBaxterAlgebra_benchmarkOp1.isLeftMRBModule_self) :=
  injectiveHullEmbedding_injective isMultipleRotaBaxterAlgebra_benchmarkOp1.isLeftMRBModule_self

end Benchmarks

end Papers.arxiv_2504_16643

end
