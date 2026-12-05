module

public import PaperLib.Topology.SurfaceMappingClass.DnbSurfaceClassification
public import PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological

import PaperLib.AlgebraicTopology.Singular.SimplicialVolume
import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Manifold.Instances.Torus
import TauCeti.Topology.Circle.AddCircle

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferit Öztürk, "Curves on surfaces with
   prescribed pairwise intersection numbers", arXiv:2508.16323,
   https://arxiv.org/abs/2508.16323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Unimodular Cup-Product Witness on Closed Oriented Surfaces

Establishes that for every closed, connected, oriented topological `2`-manifold `S` of genus
`g ≥ 1`, the integral cup-product pairing on `H¹(S; ℤ)` evaluates to a unit (`±1`) on some pair
of degree-`1` classes, proving unimodularity (`|c| = 1`) of the intersection pairing.
-/

public section

open CategoryTheory Limits AlgebraicTopology Metric Set Topology
open scoped MonoidalCategory TensorProduct

namespace Papers.arxiv_2508_16323

local instance instMonoidalLinearIntModuleCat : MonoidalLinear ℤ (ModuleCat.{0} ℤ) where
  whiskerLeft_smul X _ _ r f := whiskerLeft_zsmul r X f
  smul_whiskerRight r _ _ f X := zsmul_whiskerRight r f X

private lemma isIso_integralCoeffComul : IsIso TauCeti.integralCoeffComul := by
  let invLin : (ULift.{0} ℤ) ⊗[ℤ] (ULift.{0} ℤ) →ₗ[ℤ] ULift.{0} ℤ :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun b ↦ ⟨a.down * b.down⟩
            map_add' := fun _ _ ↦ ULift.ext (mul_add _ _ _)
            map_smul' := fun _ _ ↦ ULift.ext (by simp [mul_left_comm]) }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ ULift.ext (add_mul _ _ _)
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ ULift.ext (by simp [mul_assoc]) }
  refine ⟨ModuleCat.ofHom invLin, ?_, ?_⟩
  · ext a
    change (invLin (TauCeti.integralCoeffComul.hom a)).down = a.down
    rw [TauCeti.integralCoeffComul_apply, map_smul,
      show invLin ((⟨1⟩ : ULift ℤ) ⊗ₜ ⟨1⟩) = ⟨1⟩ by change (⟨1 * 1⟩ : ULift ℤ) = ⟨1⟩; simp]
    simp
  · refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
    change TauCeti.integralCoeffComul.hom (invLin (a ⊗ₜ b)) = a ⊗ₜ b
    rw [show invLin (a ⊗ₜ b) = ⟨a.down * b.down⟩ from rfl, TauCeti.integralCoeffComul_apply]
    have ha : a = a.down • (⟨1⟩ : ULift ℤ) := ULift.ext (by simp)
    have hb : b = b.down • (⟨1⟩ : ULift ℤ) := ULift.ext (by simp)
    rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← ha, ← hb]

private def topProdIso (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TopCat.of (X × Y) ≅ TopCat.of X ⊗ TopCat.of Y where
  hom := CartesianMonoidalCategory.lift
    (TopCat.ofHom ContinuousMap.fst) (TopCat.ofHom ContinuousMap.snd)
  inv := ConcreteCategory.ofHom (C := TopCat)
    ⟨fun p ↦ (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y) p,
        CartesianMonoidalCategory.snd (TopCat.of X) (TopCat.of Y) p),
      (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y)).hom.continuous.prodMk
        (CartesianMonoidalCategory.snd (TopCat.of X) (TopCat.of Y)).hom.continuous⟩
  hom_inv_id := TopCat.ext fun p ↦ Prod.ext
    (ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_fst
      (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X)))
      (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y)))) p)
    (ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_snd
      (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X)))
      (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y)))) p)
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      [rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp];
       rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]] <;> rfl

private lemma exists_singularKronecker_integralCup_fst_snd_eq_mul
    (X Y : TopCat.{0}) (a : X.integralCohomology 1) (b : Y.integralCohomology 1)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj Y) :
    ∃ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (X ⊗ Y),
      ((X ⊗ Y).singularKronecker ℤ 2 ((X ⊗ Y).integralCup 1 1 2 rfl
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst X Y) 1 a)
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd X Y) 1 b))).hom z =
      (X.singularKronecker ℤ 1 a).hom x * (Y.singularKronecker ℤ 1 b).hom y := by
  let _ : IsIso TauCeti.integralCoeffComul := isIso_integralCoeffComul
  let e := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map TauCeti.integralCoeffComul).app
    (TopCat.toSSet.obj (X ⊗ Y))
  have hcup := TauCeti.ChainComplex.cup_precomp (k := ℤ)
    ((X ⊗ Y).alexanderWhitneyDiagonal
      (𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) : ModuleCat.{0} ℤ)))
    TauCeti.integralCoeffMul e 1 1 2 rfl
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst X Y) 1 a)
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd X Y) 1 b)
  rw [show e ≫ (X ⊗ Y).alexanderWhitneyDiagonal
      (𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) : ModuleCat.{0} ℤ)) =
      (X ⊗ Y).alexanderWhitneyDiagonal TauCeti.integralCoeffComul by
        simp [e, TauCeti.alexanderWhitneyDiagonal_def],
    ← TauCeti.singularCup_def, ← TauCeti.singularCup_def,
    ← TauCeti.singularCross_eq_singularCup] at hcup
  have hxy := ConcreteCategory.congr_hom
    (TopCat.singularHomologyCross_comp_singularKronecker_singularCross
      (μ := TauCeti.integralCoeffMul) (k := ℤ) X Y 1 1 2 rfl a b) (x ⊗ₜ y)
  simp only [ConcreteCategory.comp_apply, TopCat.singularKronecker_def] at hxy
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap e 2)).2
    (TopCat.singularHomologyCross X Y (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 1 2 rfl (x ⊗ₜ y))
  refine ⟨z, ?_⟩
  rw [TopCat.integralCup_def, hcup, TopCat.singularKronecker_def]
  refine (ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality e 2
    (TauCeti.singularCross ℤ X Y TauCeti.integralCoeffMul 1 1 2 rfl a b)) z).trans ?_
  rw [ConcreteCategory.comp_apply, hz]
  refine hxy.trans ?_
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, TopCat.singularKronecker_def,
    TopCat.singularKronecker_def]
  exact TauCeti.integralCoeffMul_apply _ _

private def uliftIntModuleIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ where
  hom := ModuleCat.ofHom ULift.moduleEquiv.toLinearMap
  inv := ModuleCat.ofHom ULift.moduleEquiv.symm.toLinearMap
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

/-- Canonical isomorphism between `H₁(X; ULift ℤ)` and `H₁(X; ℤ)` via `TauCeti.singularChains`. -/
noncomputable def singularHomologyOneIso (X : TopCat.{0}) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X ≅
      ((TauCeti.singularChains ℤ).obj X).homology 1 :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso uliftIntModuleIso).app X

theorem singularHomologyOneIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map f) ≫
      (singularHomologyOneIso Y).hom =
    (singularHomologyOneIso X).hom ≫
      HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map f) 1 :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso uliftIntModuleIso).hom.naturality f)

theorem singularHomologyOneIso_hom_inv_apply (X : TopCat.{0})
    (x : ((TauCeti.singularChains ℤ).obj X).homology 1) :
    (singularHomologyOneIso X).hom.hom ((singularHomologyOneIso X).inv.hom x) = x :=
  ConcreteCategory.congr_hom (singularHomologyOneIso X).inv_hom_id x

theorem singularKronecker_one_bijective (X : TopCat.{0}) :
    Function.Bijective (X.singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (M := ModuleCat.of ℤ ℤ) ℤ 1) := by
  have : Module.Free ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) :=
    Module.Free.of_equiv ULift.moduleEquiv.symm
  have : Module.Projective ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) := inferInstance
  have hbij := X.singularKronecker_bijective_of_projective_homology_lt
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ ℤ) 1 fun j hj ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      have : Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :=
        ModuleCat.free_singularHomology_zero (ModuleCat.of ℤ (ULift.{0} ℤ))
      infer_instance
  have hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear := by
    cases h1 : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ))
    cases h2 : (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ))
    congr 1; funext _ _; exact Subsingleton.elim _ _
  have hcast : ∀ (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ)), L₁ = L₂ →
      Function.Bijective (let _ := L₁; X.singularKronecker
        (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (M := ModuleCat.of ℤ ℤ) ℤ 1) →
      Function.Bijective (let _ := L₂; X.singularKronecker
        (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (M := ModuleCat.of ℤ ℤ) ℤ 1) := by
    rintro L _ rfl hb; exact hb
  exact hcast ModuleCat.instLinear Linear.preadditiveIntLinear hL.symm hbij

private def intLinearOfAdd {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [mM : Module ℤ M] [mN : Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    cases Subsingleton.elim mM (AddCommGroup.toIntModule M)
    cases Subsingleton.elim mN (AddCommGroup.toIntModule N)
    exact f.map_zsmul r x

private lemma exists_evalFundamentalClass_integralCup_isUnit_torus
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E (Circle × Circle)]
    (oT : TauCeti.HomologicalOrientation (Circle × Circle) E 2) (hE : Module.finrank ℝ E = 2) :
    ∃ α β : (TopCat.of (Circle × Circle)).integralCohomology 1,
      IsUnit (oT.evalFundamentalClass hE (ModuleCat.of ℤ ℤ)
        (ContinuousMap.id (Circle × Circle))
        ((TopCat.of (Circle × Circle)).integralCup 1 1 2 rfl α β)) := by
  let S1 := TopCat.of Circle
  let φFun : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj S1 → ℤ := fun z ↦
    (Group.Abelianization.lift (Circle.fundamentalGroupMulEquiv (1 : Circle)).toMonoidHom
      (((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (1 : Circle)).symm
        ((singularHomologyOneIso S1).hom z)).toMul)).toAdd
  let φAdd : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj S1 →+ ℤ :=
    { toFun := φFun, map_zero' := by simp [φFun], map_add' := fun _ _ ↦ by simp [φFun] }
  let φH1 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj S1 ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom (intLinearOfAdd φAdd)
  let x1 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj S1 :=
    (singularHomologyOneIso S1).inv
      (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (1 : Circle)
        (Additive.ofMul (Group.Abelianization.of ((Circle.fundamentalGroupMulEquiv 1).symm
          (Multiplicative.ofAdd 1)))))
  have hx1 : φH1.hom x1 = 1 := by
    change φFun x1 = 1; dsimp only [φFun, x1]
    have hinv := ConcreteCategory.congr_hom (singularHomologyOneIso S1).inv_hom_id
      (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (1 : Circle)
        (Additive.ofMul (Group.Abelianization.of ((Circle.fundamentalGroupMulEquiv 1).symm
          (Multiplicative.ofAdd 1)))))
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hinv
    rw [hinv, AddEquiv.symm_apply_apply, toMul_ofMul, Group.Abelianization.lift_apply_of]; simp
  obtain ⟨a, ha⟩ := (singularKronecker_one_bijective S1).2 φH1
  obtain ⟨z, hz⟩ := exists_singularKronecker_integralCup_fst_snd_eq_mul S1 S1 a a x1 x1
  rw [ha, hx1, mul_one] at hz
  let eProd := topProdIso Circle Circle
  let F2 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let z' : F2.obj (TopCat.of (Circle × Circle)) := (F2.map eProd.inv) z
  let α := TopCat.singularCohomologyMap eProd.hom 1
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst S1 S1) 1 a)
  let β := TopCat.singularCohomologyMap eProd.hom 1
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd S1 S1) 1 a)
  have hpair : ((TopCat.of (Circle × Circle)).singularKronecker ℤ 2
      ((TopCat.of (Circle × Circle)).integralCup 1 1 2 rfl α β)).hom z' = 1 := by
    rw [TopCat.integralCup_naturality, TopCat.singularKronecker_naturality]
    change (((S1 ⊗ S1).singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (M := ModuleCat.of ℤ ℤ) ℤ 2 _).hom ((F2.map eProd.hom) z')) = 1
    have hcomp : (F2.map eProd.hom) z' = z := by
      have h := ConcreteCategory.congr_hom
        (show F2.map eProd.inv ≫ F2.map eProd.hom = 𝟙 _ by
          rw [← CategoryTheory.Functor.map_comp, eProd.inv_hom_id,
            CategoryTheory.Functor.map_id]) z
      rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
      exact h
    rw [hcomp, hz]
  obtain ⟨k, hk⟩ := (oT.fundamentalClassEquiv hE).surjective z'
  refine ⟨α, β, ?_⟩
  have h1 : k * oT.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id (Circle × Circle))
      ((TopCat.of (Circle × Circle)).integralCup 1 1 2 rfl α β) = 1 := by
    rw [oT.evalFundamentalClass_apply, oT.mapFundamentalClass_id]
    let κ := ((TopCat.of (Circle × Circle)).singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (M := ModuleCat.of ℤ ℤ) ℤ 2
      ((TopCat.of (Circle × Circle)).integralCup 1 1 2 rfl α β)).hom
    have hpair' : κ (k • oT.fundamentalClass hE) = 1 := by
      rw [← oT.fundamentalClassEquiv_apply hE k, hk]; exact hpair
    simpa [zsmul_eq_mul] using (κ.toAddMonoidHom.map_zsmul k (oT.fundamentalClass hE)).symm.trans
      hpair'
  exact ⟨⟨_, k, mul_comm _ k ▸ h1, h1⟩, rfl⟩

section PolygonalPinch

open Homeomorph.MappingClassGroup

private noncomputable def pinchShiftBase (g : ℕ) (t : ℝ) : ℝ :=
  min (((g : ℝ) - 1) * t) (1 - t)

private noncomputable def pinchShiftCircle (g : ℕ) : Circle → ℝ := fun u ↦
  AddCircle.liftIco 1 0 (pinchShiftBase g)
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm u)

private lemma continuous_pinchShiftCircle {g : ℕ} (hg : 1 ≤ g) :
    Continuous (pinchShiftCircle g) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine (AddCircle.liftIco_zero_continuous (p := (1 : ℝ)) (f := pinchShiftBase g) ?_ ?_).comp
    (AddCircle.homeomorphCircle one_ne_zero).symm.continuous
  · have hg' : (0 : ℝ) ≤ (g : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      linarith
    simp [pinchShiftBase, min_eq_right hg']
  · exact ((continuous_const.mul continuous_id).min
      (continuous_const.sub continuous_id)).continuousOn

private lemma pinchShiftCircle_exp {g : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    pinchShiftCircle g (Circle.exp (2 * Real.pi * θ)) = pinchShiftBase g θ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hexp : (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
      (Circle.exp (2 * Real.pi * θ)) = (θ : AddCircle (1 : ℝ)) := by
    simpa [div_one] using AddCircle.homeomorphCircle_symm_exp (T := (1 : ℝ)) one_ne_zero θ
  simp only [pinchShiftCircle, hexp]
  exact AddCircle.liftIco_zero_coe_apply ⟨h0, h1⟩

private noncomputable def unitDir (z : closedBall (0 : ℂ) 1) : Circle :=
  if h : (z : ℂ) = 0 then (1 : Circle)
  else (⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
    change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]⟩ : Circle)

private lemma unitDir_val_of_ne_zero (z : closedBall (0 : ℂ) 1) (hz : (z : ℂ) ≠ 0) :
    (unitDir z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ) := by
  simp only [unitDir, hz, ↓reduceDIte]

private lemma continuousOn_unitDir :
    ContinuousOn unitDir {z : closedBall (0 : ℂ) 1 | (1 / 2 : ℝ) ≤ ‖(z : ℂ)‖} := by
  let S : Set (closedBall (0 : ℂ) 1) := {z | (1 / 2 : ℝ) ≤ ‖(z : ℂ)‖}
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : ContinuousOn (fun z : closedBall (0 : ℂ) 1 ↦ (z : ℂ) / (‖(z : ℂ)‖ : ℂ)) S :=
    ContinuousOn.div continuous_subtype_val.continuousOn
      (Complex.continuous_ofReal.comp continuous_subtype_val.norm).continuousOn fun z hz ↦
        Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (by norm_num) hz).ne'
  refine ((continuousOn_iff_continuous_domRestrict.mp hcont).congr fun z ↦ ?_).subtype_mk _
  have hz0 : (z.1 : ℂ) ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (by norm_num) z.2).ne'
  exact (unitDir_val_of_ne_zero z.1 hz0).symm

private noncomputable def pinchDiskFun (g : ℕ) (z : closedBall (0 : ℂ) 1) : ℂ :=
  if ‖(z : ℂ)‖ ≤ (1 / 2 : ℝ) then (z : ℂ)
  else (z : ℂ) * Complex.exp (↑(2 * Real.pi * (2 * ‖(z : ℂ)‖ - 1) *
    pinchShiftCircle g (unitDir z)) * Complex.I)

private lemma norm_pinchDiskFun (g : ℕ) (z : closedBall (0 : ℂ) 1) :
    ‖pinchDiskFun g z‖ = ‖(z : ℂ)‖ := by
  unfold pinchDiskFun; split_ifs
  · rfl
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private noncomputable def pinchDisk (g : ℕ) (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨pinchDiskFun g z, by
    rw [mem_closedBall_zero_iff, norm_pinchDiskFun]; exact mem_closedBall_zero_iff.mp z.2⟩

private lemma continuous_pinchDisk {g : ℕ} (hg : 1 ≤ g) : Continuous (pinchDisk g) := by
  refine Continuous.subtype_mk ?_ _
  let S₁ : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ ≤ (1 / 2 : ℝ)}
  let S₂ : Set (closedBall (0 : ℂ) 1) := {z | (1 / 2 : ℝ) ≤ ‖(z : ℂ)‖}
  have hc₁ : ContinuousOn (pinchDiskFun g) S₁ :=
    continuous_subtype_val.continuousOn.congr fun z hz ↦ by
      have hz' : ‖(z : ℂ)‖ ≤ (1 / 2 : ℝ) := hz; simp only [pinchDiskFun, hz', ↓reduceIte]
  have hg₂ : ContinuousOn (fun z : closedBall (0 : ℂ) 1 ↦
      (z : ℂ) * Complex.exp (↑(2 * Real.pi * (2 * ‖(z : ℂ)‖ - 1) *
        pinchShiftCircle g (unitDir z)) * Complex.I)) S₂ :=
    continuous_subtype_val.continuousOn.mul (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul
        ((continuousOn_const.mul continuous_subtype_val.norm.continuousOn).sub
          continuousOn_const)).mul
        ((continuous_pinchShiftCircle hg).comp_continuousOn continuousOn_unitDir))).mul
        continuousOn_const))
  have hc₂ : ContinuousOn (pinchDiskFun g) S₂ := hg₂.congr fun z hz ↦ by
    unfold pinchDiskFun; split_ifs with hle
    · simp [le_antisymm hle hz]
    · rfl
  have huniv : S₁ ∪ S₂ = Set.univ := Set.eq_univ_of_forall fun z ↦ le_total ‖(z : ℂ)‖ (1 / 2 : ℝ)
  rw [← continuousOn_univ, ← huniv]
  exact hc₁.union_of_isClosed hc₂ (isClosed_le continuous_subtype_val.norm continuous_const)
    (isClosed_le continuous_const continuous_subtype_val.norm)

private lemma pinchDisk_of_norm_lt_half (g : ℕ) (z : closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ < (1 / 2 : ℝ)) : pinchDisk g z = z :=
  Subtype.ext (by change pinchDiskFun g z = (z : ℂ); simp only [pinchDiskFun, hz.le, ↓reduceIte])

private lemma pinchDisk_polygonCirclePt {g : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    pinchDisk g (polygonCirclePt θ) = polygonCirclePt (θ + pinchShiftBase g θ) := by
  apply Subtype.ext
  change pinchDiskFun g (polygonCirclePt θ) = (polygonCirclePt (θ + pinchShiftBase g θ) : ℂ)
  have hnorm : ‖(polygonCirclePt θ : ℂ)‖ = 1 := by
    rw [polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]
  have hnot : ¬ (‖(polygonCirclePt θ : ℂ)‖ ≤ (1 / 2 : ℝ)) := by rw [hnorm]; norm_num
  have hne : (polygonCirclePt θ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have hunit : unitDir (polygonCirclePt θ) = Circle.exp (2 * Real.pi * θ) := Subtype.ext <| by
    rw [unitDir_val_of_ne_zero _ hne, hnorm, Complex.ofReal_one, div_one, polygonCirclePt_val,
      Circle.coe_exp]
  simp only [pinchDiskFun, hnot, ↓reduceIte]
  rw [hnorm, hunit, pinchShiftCircle_exp h0 h1, polygonCirclePt_val, polygonCirclePt_val,
    ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma pinchDisk_polygonArc {g : ℕ} (hg2 : 2 ≤ g) (k : Fin (4 * g)) (t : Icc (0 : ℝ) 1) :
    pinchDisk g (polygonArc (4 * g) k t) =
      if hk : k.val < 4 then polygonArc 4 ⟨k.val, hk⟩ t else polygonCirclePt 0 := by
  rw [polygonArc_eq_circlePt]
  have h4g : (0 : ℝ) < (4 * g : ℕ) := by positivity
  set θ : ℝ := ((k.val : ℝ) + t.1) / (4 * g : ℕ)
  have hθ0 : 0 ≤ θ := div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) h4g.le
  by_cases hθ1 : θ = 1
  · have hk4 : ¬ k.val < 4 := by
      have hkt : (k.val : ℝ) + t.1 = (4 * g : ℕ) := (div_eq_one_iff_eq h4g.ne').mp hθ1
      push_cast at hkt; have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
      exact not_lt.mpr (by exact_mod_cast (show (4 : ℝ) ≤ (k.val : ℝ) by linarith [t.2.2]))
    simp only [hk4, ↓reduceDIte, hθ1, show polygonCirclePt 1 = polygonCirclePt 0 by
      simpa using polygonCirclePt_add_one 0, pinchDisk_polygonCirclePt le_rfl zero_lt_one]
    simp [pinchShiftBase]
  · have hθlt : θ < 1 := lt_of_le_of_ne (by
      rw [div_le_one h4g]
      have : (k.val : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast k.isLt
      linarith [t.2.2]) hθ1
    rw [pinchDisk_polygonCirclePt hθ0 hθlt]
    split_ifs with hk
    · have hle : ((g : ℝ) - 1) * θ ≤ 1 - θ := by
        have : (k.val : ℝ) + 1 ≤ 4 := by exact_mod_cast hk
        have hgt : (g : ℝ) * θ ≤ 1 := by
          dsimp only [θ]; rw [mul_div_assoc', div_le_one h4g]; push_cast; nlinarith [t.2.2]
        linarith
      rw [show θ + pinchShiftBase g θ = ((k.val : ℝ) + t.1) / (4 : ℕ) by
        rw [pinchShiftBase, min_eq_left hle]; dsimp only [θ]; push_cast; field_simp; ring,
        polygonArc_eq_circlePt]
    · have hge : 1 - θ ≤ ((g : ℝ) - 1) * θ := by
        have : (4 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast not_lt.mp hk
        have hgt : 1 ≤ (g : ℝ) * θ := by
          dsimp only [θ]; rw [mul_div_assoc', one_le_div h4g]; push_cast; nlinarith [t.2.1]
        linarith
      rw [show θ + pinchShiftBase g θ = 1 by rw [pinchShiftBase, min_eq_right hge]; ring]
      simpa using polygonCirclePt_add_one 0

private lemma orientableWord_getElem_lt_four {g : ℕ} (hg : 1 ≤ g) {k : ℕ} (hk : k < 4) :
    (orientableWord g)[k]'(by simp; omega) = (orientableWord 1)[k]'(by simp; omega) := by
  have hsplit : orientableWord g =
      orientableWord 1 ++ ((List.range' 1 (g - 1)).flatMap fun i ↦
        [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]) := by
    rw [orientableWord_def, orientableWord_def,
      show List.range g = 0 :: List.range' 1 (g - 1) by
        cases g with
        | zero => omega
        | succ m => rw [List.range_eq_range', Nat.add_sub_cancel, List.range'_succ],
      List.flatMap_cons]
    simp [List.range_one]
  simp only [hsplit, List.getElem_append_left (by simp; omega : k < (orientableWord 1).length)]

private lemma orientableWord_label_lt_two_iff {g : ℕ} {k : ℕ} (hk : k < (orientableWord g).length) :
    ((orientableWord g)[k]'hk).1 < 2 ↔ k < 4 := by
  have hidx : ∀ m (j : ℕ) (hj : j < 4 * m),
      ((orientableWord m)[j]'(by simpa using hj)).1 = 2 * (j / 4) + (j % 4) % 2 := by
    intro m; induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      have hstep : orientableWord (m + 1) = orientableWord m ++
          [(2 * m, true), (2 * m + 1, true), (2 * m, false), (2 * m + 1, false)] := by
        rw [orientableWord_def, orientableWord_def, List.range_succ, List.flatMap_append]; simp
      by_cases hjm : j < 4 * m
      · simp only [hstep, List.getElem_append_left (by simp; omega : j < (orientableWord m).length)]
        exact ih j hjm
      · simp only [hstep,
          List.getElem_append_right (by simp; omega : (orientableWord m).length ≤ j),
          orientableWord_length, show j / 4 = m by omega]
        rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with
          h | h | h | h <;> simp [show j - 4 * m = j % 4 by omega, h]
  rw [hidx g k (by simpa using hk)]; omega

private lemma polygonRel_pinchDisk {g : ℕ} (hg2 : 2 ≤ g) {x y : closedBall (0 : ℂ) 1}
    (h : polygonRel (orientableWord g) x y) :
    Relation.EqvGen (polygonRel (orientableWord 1)) (pinchDisk g x) (pinchDisk g y) := by
  rw [polygonRel_def] at h; rcases h with ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
  have hlen := orientableWord_length g; have hlen1 := orientableWord_length 1
  by_cases hk1 : k₁.val < 4
  · have hk2 : k₂.val < 4 := by
      rw [← orientableWord_label_lt_two_iff k₂.isLt, ← hlab,
        orientableWord_label_lt_two_iff k₁.isLt]; exact hk1
    have h1 := orientableWord_getElem_lt_four (by omega : 1 ≤ g) hk1
    have h2 := orientableWord_getElem_lt_four (by omega : 1 ≤ g) hk2
    let j₁ : Fin (orientableWord 1).length := ⟨k₁.val, by rw [hlen1]; exact hk1⟩
    let j₂ : Fin (orientableWord 1).length := ⟨k₂.val, by rw [hlen1]; exact hk2⟩
    refine Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr ⟨j₁, j₂, t,
      fun heq ↦ hne (Fin.ext (by simpa [j₁, j₂] using congrArg Fin.val heq)),
      by rw [← h1, ← h2]; exact hlab, ?_, ?_⟩)
    · rw [polygonArc_cast hlen, pinchDisk_polygonArc hg2]
      simp only [Fin.val_cast, hk1, ↓reduceDIte]
      exact (polygonArc_cast hlen1 j₁ t).symm
    · rw [← h1, ← h2]; split_ifs <;>
        (rw [polygonArc_cast hlen, pinchDisk_polygonArc hg2]
         simp only [Fin.val_cast, hk2, ↓reduceDIte]; exact (polygonArc_cast hlen1 j₂ _).symm)
  · have hk2 : ¬ k₂.val < 4 := fun hlt ↦ hk1 <| by
      rw [← orientableWord_label_lt_two_iff k₁.isLt, hlab,
        orientableWord_label_lt_two_iff k₂.isLt]; exact hlt
    rw [polygonArc_cast hlen, pinchDisk_polygonArc hg2]; simp only [Fin.val_cast, hk1, ↓reduceDIte]
    split_ifs <;>
      (rw [polygonArc_cast hlen, pinchDisk_polygonArc hg2]
       simp only [Fin.val_cast, hk2, ↓reduceDIte]; exact Relation.EqvGen.refl _)

private lemma polygonQuotientMk_eq_of_norm_lt_one {w : List (ℕ × Bool)}
    {x y : closedBall (0 : ℂ) 1} (hx : ‖(x : ℂ)‖ < 1)
    (heq : polygonQuotientMk w x = polygonQuotientMk w y) : x = y := by
  have hrel : ∀ {a b}, Relation.EqvGen (polygonRel w) a b →
      a = b ∨ (‖(a : ℂ)‖ = 1 ∧ ‖(b : ℂ)‖ = 1) := by
    intro a b h; induction h with
    | rel _ _ hab =>
      right; rw [polygonRel_def] at hab; rcases hab with ⟨_, _, _, -, -, rfl, rfl⟩
      refine ⟨by rw [polygonArc_eq_circlePt, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I],
        by split_ifs <;>
          rw [polygonArc_eq_circlePt, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => rcases ih with rfl | ⟨h1, h2⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨h2, h1⟩]
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, _⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨_, h2⟩ <;> exact Or.inr ⟨h1, by assumption⟩
  rcases hrel ((polygonQuotientMk_eq_iff w x y).mp heq) with rfl | ⟨h1, _⟩
  · rfl
  · linarith

private lemma isOpenEmbedding_polygonQuotientMk_openHalf (w : List (ℕ × Bool)) :
    IsOpenEmbedding (fun z : {z : closedBall (0 : ℂ) 1 // ‖(z : ℂ)‖ < (1 / 2 : ℝ)} ↦
      polygonQuotientMk w z.1) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((isQuotientMap_polygonQuotientMk w).continuous.comp continuous_subtype_val)
    (fun a b hab ↦
      Subtype.ext (polygonQuotientMk_eq_of_norm_lt_one (lt_trans a.2 (by norm_num)) hab))
    fun V hV ↦ ?_
  rw [← (isQuotientMap_polygonQuotientMk w).isOpen_preimage]
  have hpre : polygonQuotientMk w ⁻¹'
      ((fun z : {z : closedBall (0 : ℂ) 1 // ‖(z : ℂ)‖ < (1 / 2 : ℝ)} ↦
        polygonQuotientMk w z.1) '' V) = Subtype.val '' V := by
    ext y; constructor
    · rintro ⟨z, hzV, hzeq⟩
      exact ⟨z, hzV, polygonQuotientMk_eq_of_norm_lt_one (lt_trans z.2 (by norm_num)) hzeq⟩
    · rintro ⟨z, hzV, rfl⟩; exact ⟨z, hzV, rfl⟩
  rw [hpre]
  exact (isOpen_lt continuous_subtype_val.norm continuous_const).isOpenEmbedding_subtypeVal
    |>.isOpenMap V hV

private lemma pinchDisk_factors {g : ℕ} (hg2 : 2 ≤ g) :
    Function.FactorsThrough (fun z ↦ polygonQuotientMk (orientableWord 1) (pinchDisk g z))
      (polygonQuotientMk (orientableWord g)) := by
  intro x y hxy
  have hrel := (polygonQuotientMk_eq_iff (orientableWord g) x y).mp hxy
  clear hxy; rw [polygonQuotientMk_eq_iff]
  induction hrel with
  | rel _ _ hab => exact polygonRel_pinchDisk hg2 hab
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma exists_evalFundamentalClass_integralCup_isUnit_hyperbolicSurface
    {g : ℕ} (hg2 : 2 ≤ g)
    (oH : TauCeti.HomologicalOrientation (TauCeti.UpperHalfPlane.HyperbolicSurface hg2) ℂ 2) :
    ∃ α β : (TopCat.of (TauCeti.UpperHalfPlane.HyperbolicSurface hg2)).integralCohomology 1,
      IsUnit (oH.evalFundamentalClass Complex.finrank_real_complex (ModuleCat.of ℤ ℤ)
        (ContinuousMap.id (TauCeti.UpperHalfPlane.HyperbolicSurface hg2))
        ((TopCat.of (TauCeti.UpperHalfPlane.HyperbolicSurface hg2)).integralCup
          1 1 2 rfl α β)) := by
  have : NeZero g := ⟨by omega⟩
  let qG : C(closedBall (0 : ℂ) 1, PolygonQuotient (orientableWord g)) :=
    ⟨polygonQuotientMk (orientableWord g), (isQuotientMap_polygonQuotientMk _).continuous⟩
  have hqG : IsQuotientMap qG := isQuotientMap_polygonQuotientMk (orientableWord g)
  let f1 : C(closedBall (0 : ℂ) 1, PolygonQuotient (orientableWord 1)) :=
    ⟨fun z ↦ polygonQuotientMk (orientableWord 1) (pinchDisk g z),
      (isQuotientMap_polygonQuotientMk (orientableWord 1)).continuous.comp
        (continuous_pinchDisk (by omega : 1 ≤ g))⟩
  let pinchQuot : C(PolygonQuotient (orientableWord g), PolygonQuotient (orientableWord 1)) :=
    hqG.lift f1 (pinchDisk_factors hg2)
  have hpinchQuot (z : closedBall (0 : ℂ) 1) :
      pinchQuot (polygonQuotientMk (orientableWord g) z) =
        polygonQuotientMk (orientableWord 1) (pinchDisk g z) :=
    DFunLike.congr_fun (hqG.lift_comp f1 (pinchDisk_factors hg2)) z
  let eH : PolygonQuotient (orientableWord g) ≃ₜ TauCeti.UpperHalfPlane.HyperbolicSurface hg2 :=
    TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
  obtain ⟨eT⟩ := polygonQuotient_orientableWord_one_homeomorph
  let pinchSurf : C(TauCeti.UpperHalfPlane.HyperbolicSurface hg2, Circle × Circle) :=
    (eT : C(PolygonQuotient (orientableWord 1), Circle × Circle)).comp
      (pinchQuot.comp (eH.symm : C(TauCeti.UpperHalfPlane.HyperbolicSurface hg2,
        PolygonQuotient (orientableWord g))))
  let z0 : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let x0 := eH (polygonQuotientMk (orientableWord g) z0)
  have hfib : pinchSurf ⁻¹' {pinchSurf x0} = {x0} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ rfl⟩
    obtain ⟨z, hz⟩ := (isQuotientMap_polygonQuotientMk (orientableWord g)).surjective (eH.symm x)
    have h2 : pinchQuot (eH.symm x) = pinchQuot (eH.symm x0) := eT.injective hx
    rw [← hz, hpinchQuot, show eH.symm x0 = polygonQuotientMk (orientableWord g) z0 by simp [x0],
      hpinchQuot, pinchDisk_of_norm_lt_half g z0 (by simp [z0])] at h2
    have hdz : z0 = pinchDisk g z := polygonQuotientMk_eq_of_norm_lt_one (by simp [z0]) h2.symm
    have hnormz : ‖(z : ℂ)‖ = 0 := by
      rw [← norm_pinchDiskFun g z]
      simpa [pinchDisk, z0] using congrArg (fun w : closedBall (0 : ℂ) 1 ↦ ‖(w : ℂ)‖) hdz.symm
    have hz0 : z = z0 := Subtype.ext (norm_eq_zero.mp hnormz)
    subst hz0; simpa [x0] using (congrArg eH hz).symm
  let U := {z : closedBall (0 : ℂ) 1 // ‖(z : ℂ)‖ < (1 / 2 : ℝ)}
  let embG : U → TauCeti.UpperHalfPlane.HyperbolicSurface hg2 :=
    fun u ↦ eH (polygonQuotientMk (orientableWord g) u.1)
  let emb1 : U → Circle × Circle := fun u ↦ eT (polygonQuotientMk (orientableWord 1) u.1)
  have hEmbG : IsOpenEmbedding embG :=
    eH.isOpenEmbedding.comp (isOpenEmbedding_polygonQuotientMk_openHalf (orientableWord g))
  have hEmb1 : IsOpenEmbedding emb1 :=
    eT.isOpenEmbedding.comp (isOpenEmbedding_polygonQuotientMk_openHalf (orientableWord 1))
  have hloc : IsLocalHomeomorphOn pinchSurf (Set.range embG) := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro x hx; refine ⟨Set.range embG, hEmbG.isOpen_range.mem_nhds hx, ?_⟩
    let eR : Set.range embG ≃ₜ U := hEmbG.isEmbedding.toHomeomorph.symm
    have hcomp : (Set.range embG).domRestrict pinchSurf = emb1 ∘ eR := by
      funext ⟨_, u, rfl⟩
      change eT (pinchQuot (eH.symm (embG u))) = emb1 (eR ⟨embG u, ⟨u, rfl⟩⟩)
      rw [show eR ⟨embG u, ⟨u, rfl⟩⟩ = u from hEmbG.isEmbedding.toHomeomorph.symm_apply_apply u]
      simp only [embG, emb1, Homeomorph.symm_apply_apply, hpinchQuot,
        pinchDisk_of_norm_lt_half g u.1 u.2]
    rw [hcomp]; exact hEmb1.comp eR.isOpenEmbedding
  let eU : (Circle × Circle) ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) :=
    TauCeti.circleProdHomeomorphUnitAddTorus
  have : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  obtain ⟨csU, ⟨oU⟩⟩ :=
    TauCeti.HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos
      1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  let _ : ChartedSpace (Fin 2 → ℝ) (Fin 2 → AddCircle (1 : ℝ)) := csU
  let _ : ChartedSpace (Fin 2 → ℝ) (Circle × Circle) := eU.symm.chartedSpace
  let oT : TauCeti.HomologicalOrientation (Circle × Circle) (Fin 2 → ℝ) 2 :=
    oU.comap eU.isOpenEmbedding
  have hE_T : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have hdeg := oH.degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oT
    Complex.finrank_real_complex hE_T pinchSurf.continuous.isProperMap hfib hloc
    ⟨⟨z0, by simp [z0]⟩, rfl⟩
  obtain ⟨α, β, hu⟩ := exists_evalFundamentalClass_integralCup_isUnit_torus oT hE_T
  refine ⟨TopCat.singularCohomologyMap (TopCat.ofHom pinchSurf) 1 α,
    TopCat.singularCohomologyMap (TopCat.ofHom pinchSurf) 1 β, ?_⟩
  rw [TopCat.integralCup_naturality,
    oH.evalFundamentalClass_id_singularCohomologyMap_eq_degree_smul Complex.finrank_real_complex
      (ModuleCat.of ℤ ℤ) oT hE_T pinchSurf]
  rcases hdeg with hd | hd
  · simpa [hd] using hu
  · simpa [hd] using hu.neg

end PolygonalPinch

private lemma exists_evalFundamentalClass_integralCup_isUnit_of_homeomorph
    {S T E F : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [TopologicalSpace T] [T2Space T] [CompactSpace T] [PathConnectedSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F T]
    (oS : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (oT : TauCeti.HomologicalOrientation T F 2) (hF : Module.finrank ℝ F = 2) (e : S ≃ₜ T)
    (hT : ∃ α β : (TopCat.of T).integralCohomology 1,
      IsUnit (oT.evalFundamentalClass hF (ModuleCat.of ℤ ℤ) (ContinuousMap.id T)
        ((TopCat.of T).integralCup 1 1 2 rfl α β))) :
    ∃ α β : (TopCat.of S).integralCohomology 1,
      IsUnit (oS.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id S)
        ((TopCat.of S).integralCup 1 1 2 rfl α β)) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  let f : C(S, T) := (e : C(S, T))
  have hloc : IsLocalHomeomorphOn f Set.univ := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    exact fun _ _ ↦ ⟨Set.univ, Filter.univ_mem,
      e.isOpenEmbedding.comp (Homeomorph.Set.univ S).isOpenEmbedding⟩
  have hdeg := oS.degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oT hE hF
    f.continuous.isProperMap (by ext y; simp [f, e.injective.eq_iff]) hloc (Set.mem_univ x₀)
  obtain ⟨α, β, hu⟩ := hT
  refine ⟨TopCat.singularCohomologyMap (TopCat.ofHom f) 1 α,
    TopCat.singularCohomologyMap (TopCat.ofHom f) 1 β, ?_⟩
  rw [TopCat.integralCup_naturality,
    oS.evalFundamentalClass_id_singularCohomologyMap_eq_degree_smul hE (ModuleCat.of ℤ ℤ) oT hF f]
  rcases hdeg with hd | hd
  · simpa [hd] using hu
  · simpa [hd] using hu.neg

/-- On any closed, connected, oriented topological `2`-manifold `S` with `1 ≤ surfaceGenus S`,
some degree-`1` integral cohomology classes have cup product evaluating to `±1` on `[S]_o`. -/
theorem exists_evalFundamentalClass_integralCup_isUnit_of_surface
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (hg : 1 ≤ TauCeti.surfaceGenus S) :
    ∃ α β : (TopCat.of S).integralCohomology 1,
      IsUnit (o.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id S)
        ((TopCat.of S).integralCup 1 1 2 rfl α β)) := by
  rcases Homeomorph.MappingClassGroup.exists_torus_or_hyperbolicSurface_homeomorph hE ⟨o⟩ hg with
    ⟨⟨e⟩⟩ | ⟨g, hg2, ⟨e⟩⟩
  · let _ : ChartedSpace E (Circle × Circle) := e.chartedSpace
    let oT : TauCeti.HomologicalOrientation (Circle × Circle) E 2 := o.comap e.symm.isOpenEmbedding
    exact exists_evalFundamentalClass_integralCup_isUnit_of_homeomorph o hE oT hE e
      (exists_evalFundamentalClass_integralCup_isUnit_torus oT hE)
  · obtain ⟨oH⟩ := TauCeti.UpperHalfPlane.nonempty_homologicalOrientation_hyperbolicSurface hg2
    exact exists_evalFundamentalClass_integralCup_isUnit_of_homeomorph o hE oH
      Complex.finrank_real_complex e
      (exists_evalFundamentalClass_integralCup_isUnit_hyperbolicSurface hg2 oH)

end Papers.arxiv_2508_16323
