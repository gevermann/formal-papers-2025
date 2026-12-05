module

public import Papers.arxiv_2508_16323.Defs
public import Papers.arxiv_2508_16323.SurfacePinch
public import PaperLib.Topology.SurfaceMappingClass.SurfaceGroupSymplectic
public import PaperLib.Topology.SurfaceMappingClass.SymplecticRepresentation
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Topology.Circle.Loop

import PaperLib.Topology.Surface.EulerGenus
import PaperLib.Topology.SurfaceMappingClass.Defs
import PaperLib.Topology.SurfaceMappingClass.DehnNielsenBaer
import PaperLib.Topology.SurfaceMappingClass.PolygonModels
import PaperLib.Topology.SurfaceMappingClass.PolygonNormalization
import PaperLib.Topology.SurfaceMappingClass.SymplecticGeneration
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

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
# Canonical Algebraic Intersection Pairing and Realizability of Intersection Schemes

Defines the homology class `curveHomologyClass γ` of an oriented continuous circle map
`γ : C(Circle, S)`, constructs the canonical Poincaré-duality algebraic intersection pairing
`algebraicIntersection o hE : H₁(S; ℤ) → H₁(S; ℤ) → ℤ` for arbitrary closed, connected, oriented
topological `2`-manifolds `(S, o)` (of any genus `g ≥ 0`), establishes unimodularity (`|c| = 1`)
with respect to symplectic markings when `g ≥ 1`, and defines `RealizesOnSurface`,
`RealizableOnGenus`, `RealizableOnTorus`, `minGenus`, `supMinGenus`, and `IsGEndemic`.
-/

public section

open CategoryTheory AlgebraicTopology Metric Matrix Set Topology
open Homeomorph.MappingClassGroup TauCeti TauCeti.SurfaceGroup.Orientable

namespace Papers.arxiv_2508_16323

private def intLinearOfAdd {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [mM : Module ℤ M] [mN : Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    cases Subsingleton.elim mM (AddCommGroup.toIntModule M)
    cases Subsingleton.elim mN (AddCommGroup.toIntModule N)
    exact f.map_zsmul r x

/-- Fundamental homology class `[S¹] ∈ H₁(Circle; ℤ)` corresponding to generator `1 : ℤ` of
`π₁(Circle, 1)`. -/
noncomputable def circleFundClass :
    ((TauCeti.singularChains ℤ).obj (TopCat.of Circle)).homology 1 :=
  TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (1 : Circle)
    (Additive.ofMul (Group.Abelianization.of ((Circle.fundamentalGroupMulEquiv 1).symm
      (Multiplicative.ofAdd 1))))

theorem circleFundClass_eq_loopClass :
    circleFundClass =
      TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of Circle)
        (TauCeti.HurewiczOne.loopClass Circle.expLoop) := by
  have hgen : (Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd 1) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop) := by
    apply (Circle.fundamentalGroupMulEquiv 1).injective
    rw [MulEquiv.apply_symm_apply, Circle.fundamentalGroupMulEquiv_expLoop]
  rw [circleFundClass, hgen, TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk]

/-- First integral homology class `[γ] ∈ H₁(S; ℤ)` of an oriented continuous circle map
`γ : C(Circle, S)`. -/
noncomputable def curveHomologyClass {S : Type} [TopologicalSpace S] (γ : C(Circle, S)) :
    ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1 :=
  ContinuousMap.singularHomologyMap ℤ 1 γ circleFundClass

theorem curveHomologyClass_def {S : Type} [TopologicalSpace S] (γ : C(Circle, S)) :
    curveHomologyClass γ = ContinuousMap.singularHomologyMap ℤ 1 γ circleFundClass := by rfl

theorem curveHomologyClass_comp {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) (γ : C(Circle, S)) :
    curveHomologyClass (f.comp γ) =
      ContinuousMap.singularHomologyMap ℤ 1 f (curveHomologyClass γ) := by
  rw [curveHomologyClass_def, curveHomologyClass_def,
    ContinuousMap.singularHomologyMap_comp]

theorem curveHomologyClass_eq_of_homotopic {S : Type} [TopologicalSpace S]
    {γ₁ γ₂ : C(Circle, S)} (h : γ₁.Homotopic γ₂) :
    curveHomologyClass γ₁ = curveHomologyClass γ₂ := by
  rw [curveHomologyClass_def, curveHomologyClass_def,
    ContinuousMap.singularHomologyMap_eq_of_homotopic (k := ℤ) (n := 1) h]

theorem curveHomologyClass_const {S : Type} [TopologicalSpace S] (x₀ : S) :
    curveHomologyClass (ContinuousMap.const Circle x₀) = 0 := by
  rw [curveHomologyClass_def, circleFundClass_eq_loopClass,
    ContinuousMap.singularHomologyMap_loopClass]
  have hconst : Circle.expLoop.map (ContinuousMap.const Circle x₀).continuous =
      Path.refl ((ContinuousMap.const Circle x₀) 1) := by
    ext t; rfl
  rw [hconst, TauCeti.HurewiczOne.loopClass_refl, map_zero]

private lemma loopClass_cast {X : Type} [TopologicalSpace X] {x y : X} (h : y = x)
    (p : Path x x) :
    TauCeti.HurewiczOne.loopClass (X := TopCat.of X) (p.cast h h) =
      TauCeti.HurewiczOne.loopClass (X := TopCat.of X) p := by
  subst h
  rfl

theorem curveHomologyClass_reverse {S : Type} [TopologicalSpace S] (γ : C(Circle, S)) :
    curveHomologyClass (γ.comp ⟨Inv.inv, continuous_inv⟩) = -curveHomologyClass γ := by
  have hrev : Circle.expLoop.map continuous_inv =
      Circle.expLoop.symm.cast inv_one inv_one := by
    ext t
    rw [Path.map_coe, Function.comp_apply, Path.cast_coe, Path.symm_apply]
    simp only [Circle.expLoop_apply, Function.comp_apply, unitInterval.symm, Circle.coe_inv_eq_conj,
      Circle.coe_exp, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [show ((2 * Real.pi * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * -Complex.I +
          (2 * Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_add]
    simp [Complex.exp_two_pi_mul_I]
  rw [curveHomologyClass_comp, curveHomologyClass_def, circleFundClass_eq_loopClass,
    ContinuousMap.singularHomologyMap_loopClass, hrev, loopClass_cast]
  have hsymm : TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of Circle)
      (TauCeti.HurewiczOne.loopClass (X := TopCat.of Circle) Circle.expLoop.symm) =
      -circleFundClass := by
    rw [← TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of Circle)
      (x := (1 : Circle)) Circle.expLoop.symm]
    have hinv : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop.symm) =
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop))⁻¹ := rfl
    rw [hinv, map_inv, ofMul_inv, map_neg,
      TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of Circle),
      ← circleFundClass_eq_loopClass]
  rw [hsymm, map_neg]
  rfl

/-- An injective continuous map `γ : C(Circle, S)` into a Hausdorff space `S` has simple closed
curve range (`Circle ≃ₜ Set.range γ`). -/
theorem isSimpleClosedCurve_range_of_injective {S : Type} [TopologicalSpace S] [T2Space S]
    {γ : C(Circle, S)} (hγ : Function.Injective γ) :
    TopologicalSpace.IsSimpleClosedCurve (Set.range γ) := by
  rw [TopologicalSpace.isSimpleClosedCurve_iff]
  exact ⟨(γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph⟩

/-- Integral cup-product bilinear pairing on `H¹(S; ℤ)` evaluated on the fundamental class
`[S]_o`. -/
noncomputable def cupPairing
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2) :
    (TopCat.of S).integralCohomology 1 →ₗ[ℤ] (TopCat.of S).integralCohomology 1 →ₗ[ℤ] ℤ :=
  intLinearOfAdd
    { toFun := fun α ↦ intLinearOfAdd
        { toFun := fun β ↦ o.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id S)
            ((TopCat.of S).integralCup 1 1 2 rfl α β)
          map_zero' := by simp
          map_add' := fun β₁ β₂ ↦ by simp [map_add] }
      map_zero' := LinearMap.ext fun _ ↦ by simp [intLinearOfAdd]
      map_add' := fun α₁ α₂ ↦ LinearMap.ext fun _ ↦ by simp [map_add, intLinearOfAdd] }

theorem cupPairing_apply
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (α β : (TopCat.of S).integralCohomology 1) :
    cupPairing o hE α β =
      o.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id S)
        ((TopCat.of S).integralCup 1 1 2 rfl α β) := by rfl

theorem cupPairing_self
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (α : (TopCat.of S).integralCohomology 1) :
    cupPairing o hE α α = 0 := by
  have h2 := congrArg (o.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id S))
    ((TopCat.of S).integralCup_self_add_self_eq_zero odd_one rfl α)
  rw [map_add, map_zero] at h2
  change cupPairing o hE α α + cupPairing o hE α α = 0 at h2
  omega

theorem cupPairing_skew
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (α β : (TopCat.of S).integralCohomology 1) :
    cupPairing o hE β α = -cupPairing o hE α β := by
  have h := cupPairing_self o hE (α + β)
  simp only [map_add, LinearMap.add_apply, cupPairing_self, zero_add, add_zero] at h
  linarith

theorem cupPairing_neg
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (α β : (TopCat.of S).integralCohomology 1) :
    cupPairing (-o) hE α β = -cupPairing o hE α β := by
  simp only [cupPairing_apply, TauCeti.HomologicalOrientation.evalFundamentalClass_neg,
    LinearMap.neg_apply]

/-- Canonical identification `H₁(S; ℤ) ≃+ (Fin (g + g) → ℤ)` induced by a marking
`eπ : FundamentalGroup S x₀ ≃* Orientable g 0`. -/
noncomputable def h1AddEquiv {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S) ≃+ (Fin (g + g) → ℤ) :=
  let iso1 := singularHomologyOneIso (TopCat.of S)
  let eIso : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S) ≃+
      ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1 :=
    { toFun := iso1.hom.hom, invFun := iso1.inv.hom
      left_inv := fun z ↦ ConcreteCategory.congr_hom iso1.hom_inv_id z
      right_inv := fun z ↦ ConcreteCategory.congr_hom iso1.inv_hom_id z
      map_add' := map_add iso1.hom.hom }
  (eIso.trans (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm).trans
    (eπ.abelianizationCongr.toAdditive.trans (abelianizationFinAddEquiv g))

/-- Direct identification `H₁(S; ℤ) ≃+ (Fin (g + g) → ℤ)` on `TauCeti.singularChains ℤ`. -/
noncomputable def h1ChainsEquiv {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1 ≃+ (Fin (g + g) → ℤ) :=
  ((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm).trans
    (eπ.abelianizationCongr.toAdditive.trans (abelianizationFinAddEquiv g))

theorem h1AddEquiv_eq_h1ChainsEquiv {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :
    h1AddEquiv x₀ eπ z =
      h1ChainsEquiv x₀ eπ ((singularHomologyOneIso (TopCat.of S)).hom.hom z) := by
  rfl

/-- Canonical cohomology map `cohomMap x₀ eπ : (Fin (g + g) → ℤ) → H¹(S; ℤ)` dual to the
marked homology identification `h1AddEquiv x₀ eπ`. -/
noncomputable def cohomMap {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    (Fin (g + g) → ℤ) → (TopCat.of S).integralCohomology 1 := fun u ↦
  let fAdd : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S) →+ ℤ :=
    { toFun := fun z ↦ u ⬝ᵥ h1AddEquiv x₀ eπ z
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [dotProduct_add] }
  (Equiv.ofBijective _ (singularKronecker_one_bijective (TopCat.of S))).symm
    (ModuleCat.ofHom (intLinearOfAdd fAdd))

theorem singularKronecker_cohomMap {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (u : Fin (g + g) → ℤ)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :
    ((TopCat.of S).singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (M := ModuleCat.of ℤ ℤ) ℤ 1 (cohomMap x₀ eπ u)).hom z = u ⬝ᵥ h1AddEquiv x₀ eπ z :=
  ConcreteCategory.congr_hom
    ((Equiv.ofBijective _ (singularKronecker_one_bijective (TopCat.of S))).apply_symm_apply _) z

private lemma cohomMap_zero {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    cohomMap x₀ eπ 0 = 0 := by
  apply (singularKronecker_one_bijective (TopCat.of S)).1
  ext z
  rw [singularKronecker_cohomMap, map_zero]
  simp

private lemma cohomMap_add {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (u₁ u₂ : Fin (g + g) → ℤ) :
    cohomMap x₀ eπ (u₁ + u₂) = cohomMap x₀ eπ u₁ + cohomMap x₀ eπ u₂ := by
  apply (singularKronecker_one_bijective (TopCat.of S)).1
  ext z
  rw [singularKronecker_cohomMap, map_add, ModuleCat.hom_add, LinearMap.add_apply,
    singularKronecker_cohomMap, singularKronecker_cohomMap, add_dotProduct]

private lemma cohomMap_zsmul {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (k : ℤ) (u : Fin (g + g) → ℤ) :
    cohomMap x₀ eπ (k • u) = k • cohomMap x₀ eπ u := by
  apply (singularKronecker_one_bijective (TopCat.of S)).1
  ext z
  rw [singularKronecker_cohomMap, map_zsmul, ModuleCat.hom_smul, LinearMap.smul_apply,
    smul_eq_mul, singularKronecker_cohomMap, smul_dotProduct, smul_eq_mul]

private lemma cohomMap_sum {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    {ι : Type*} (s : Finset ι) (f : ι → Fin (g + g) → ℤ) :
    cohomMap x₀ eπ (∑ i ∈ s, f i) = ∑ i ∈ s, cohomMap x₀ eπ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [cohomMap_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cohomMap_add, ih]

private lemma cohomMap_bijective {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    Function.Bijective (cohomMap x₀ eπ) := by
  constructor
  · intro u₁ u₂ h
    ext i
    have hz := congrArg (fun α ↦ ((TopCat.of S).singularKronecker
        (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (M := ModuleCat.of ℤ ℤ) ℤ 1 α).hom
        ((h1AddEquiv x₀ eπ).symm (Pi.single i 1))) h
    rw [singularKronecker_cohomMap, singularKronecker_cohomMap, AddEquiv.apply_symm_apply] at hz
    simpa using hz
  · intro α
    let u : Fin (g + g) → ℤ := fun i ↦
      ((TopCat.of S).singularKronecker ℤ 1 α).hom ((h1AddEquiv x₀ eπ).symm (Pi.single i 1))
    refine ⟨u, (singularKronecker_one_bijective (TopCat.of S)).1 ?_⟩
    ext z
    rw [singularKronecker_cohomMap]
    let w := h1AddEquiv x₀ eπ z
    have hz : z = ∑ i : Fin (g + g), w i • (h1AddEquiv x₀ eπ).symm (Pi.single i 1) := by
      apply (h1AddEquiv x₀ eπ).injective
      rw [map_sum]
      simp only [map_zsmul, AddEquiv.apply_symm_apply]
      ext j
      simp [w, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hz]
    rw [map_sum]
    simp only [dotProduct, w, mul_comm (u _)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u]

/-- Pushing forward along a homeomorphism `f : S ≃ₜ S` acts on `h1AddEquiv x₀ eπ` via the
symplectic/abelianized mapping-class matrix of `f`. -/
theorem h1AddEquiv_map_homeomorph {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (f : S ≃ₜ S)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :
    h1AddEquiv x₀ eπ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f : C(S, S)))) z) =
      (surfaceGroupAbMatrixHom g
        (MulAut.OutAut.congr eπ
          (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f)))).val *ᵥ
        h1AddEquiv x₀ eπ z := by
  let γ := PathConnectedSpace.somePath x₀ (f x₀)
  let φS := Homeomorph.fundamentalGroupAutOfPath f γ
  let φ : MulAut (TauCeti.SurfaceGroup.Orientable g 0) := eπ.symm.trans (φS.trans eπ)
  have hout :
      MulAut.OutAut.congr eπ (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f)) =
        MulAut.outAutMk (TauCeti.SurfaceGroup.Orientable g 0) φ := by
    rw [toOutFundamentalGroup_mk_eq_outAutMk f γ, MulAut.outAutMk_apply, MulAut.OutAut.congr_mk]
    rfl
  rw [hout, surfaceGroupAbMatrixHom_outAutMk_mulVec]
  let iso1 := singularHomologyOneIso (TopCat.of S)
  let F1 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hnat_iso := ConcreteCategory.congr_hom
    (singularHomologyOneIso_naturality (TopCat.ofHom (f : C(S, S)))) z
  let a : Group.Abelianization (FundamentalGroup S x₀) :=
    ((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm (iso1.hom.hom z)).toMul
  have hmap_hur : (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map
        (TopCat.ofHom (f : C(S, S)))) 1).hom (iso1.hom.hom z) =
      TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀
        (Additive.ofMul (Group.Abelianization.map φS.toMonoidHom a)) := by
    rw [((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).apply_symm_apply (iso1.hom.hom z)).symm]
    change (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map
          (TopCat.ofHom (f : C(S, S)))) 1).hom
        (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀ (Additive.ofMul a)) = _
    rw [TauCeti.HurewiczOne.homologyMap_hurewiczHomologyAddEquiv]
    induction a using QuotientGroup.induction_on with | H α =>
    change TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (f x₀)
        (Additive.ofMul (Group.Abelianization.map (FundamentalGroup.map (f : C(S, S)) x₀)
          (Group.Abelianization.of α))) =
      TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of S) x₀
        (Additive.ofMul (Group.Abelianization.map φS.toMonoidHom (Group.Abelianization.of α)))
    rw [Group.Abelianization.map_of, Group.Abelianization.map_of,
      ← TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_fundamentalGroupMulEquivOfPath
        (X := TopCat.of S) γ.symm (FundamentalGroup.map (f : C(S, S)) x₀ α)]
    simp [φS, Homeomorph.fundamentalGroupAutOfPath_apply]
  have h1 : h1AddEquiv x₀ eπ ((F1.map (TopCat.ofHom (f : C(S, S)))) z) =
      abelianizationFinAddEquiv g (Additive.ofMul (Group.Abelianization.map eπ.toMonoidHom
        (Group.Abelianization.map φS.toMonoidHom a))) := by
    change abelianizationFinAddEquiv g (Additive.ofMul (Group.Abelianization.map eπ.toMonoidHom
      (((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm
        (iso1.hom.hom ((F1.map (TopCat.ofHom (f : C(S, S)))) z))).toMul))) = _
    have hnat' : iso1.hom.hom ((F1.map (TopCat.ofHom (f : C(S, S)))) z) =
        (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map
          (TopCat.ofHom (f : C(S, S)))) 1).hom (iso1.hom.hom z) := hnat_iso
    rw [hnat', hmap_hur, AddEquiv.symm_apply_apply, toMul_ofMul]
  change h1AddEquiv x₀ eπ ((F1.map (TopCat.ofHom (f : C(S, S)))) z) =
    abEnd g φ (abelianizationFinAddEquiv g (Additive.ofMul (Group.Abelianization.map eπ.toMonoidHom
      a)))
  rw [h1]
  induction a using QuotientGroup.induction_on with | H α =>
  change abelianizationFinAddEquiv g (Additive.ofMul (Group.Abelianization.map eπ.toMonoidHom
      (Group.Abelianization.map φS.toMonoidHom (Group.Abelianization.of α)))) =
    abEnd g φ (abelianizationFinAddEquiv g (Additive.ofMul
      (Group.Abelianization.map eπ.toMonoidHom (Group.Abelianization.of α))))
  rw [Group.Abelianization.map_of, Group.Abelianization.map_of, Group.Abelianization.map_of,
    abelianizationFinAddEquiv_ofMul_of, abelianizationFinAddEquiv_ofMul_of, abEnd_apply_toAdd]
  simp [φ]

private lemma singularCohomologyMap_cohomMap {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (f : S ≃ₜ S) (u : Fin (g + g) → ℤ) :
    TopCat.singularCohomologyMap (TopCat.ofHom (f : C(S, S))) 1 (cohomMap x₀ eπ u) =
      cohomMap x₀ eπ
        ((surfaceGroupAbMatrixHom g
          (MulAut.OutAut.congr eπ (toOutFundamentalGroup x₀
            (Homeomorph.MappingClassGroup.mk f)))).valᵀ *ᵥ u) := by
  apply (singularKronecker_one_bijective (TopCat.of S)).1
  rw [TopCat.singularKronecker_naturality]
  ext z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [singularKronecker_cohomMap, singularKronecker_cohomMap,
    h1AddEquiv_map_homeomorph x₀ eπ f z, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma jFin_castAdd_natAdd (g : ℕ) (i j : Fin g) :
    JFin g ℤ (Fin.castAdd g i) (Fin.natAdd g j) = if i = j then -1 else 0 := by
  rw [JFin_eq_submatrix, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  by_cases h : i = j <;> simp [Matrix.J, h]

private lemma JFin_mulVec_dotProduct_JFin_mulVec (g : ℕ) (u v : Fin (g + g) → ℤ) :
    (JFin g ℤ *ᵥ u) ⬝ᵥ (JFin g ℤ *ᵥ v) = u ⬝ᵥ v := by
  have hJu : JFin g ℤ *ᵥ u = -(u ᵥ* JFin g ℤ) := by
    rw [← Matrix.vecMul_transpose, JFin_transpose, Matrix.vecMul_neg]
  rw [hJu, neg_dotProduct, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    JFin_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, neg_neg]

private lemma transpose_symplecticTransvection_JFin (g : ℕ) (v : Fin (g + g) → ℤ) :
    (((GLSymplecticFin.symplecticTransvection (JFin g ℤ *ᵥ v) (-1) :
        GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ)ᵀ =
      (((GLSymplecticFin.symplecticTransvection v 1 :
        GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ) := by
  rw [GLSymplecticFin.coe_symplecticTransvection, GLSymplecticFin.coe_symplecticTransvection]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, neg_one_mul, one_mul, eq_comm (a := j) (b := i)]
  have h1 : ((JFin g ℤ *ᵥ v) ᵥ* JFin g ℤ) i = v i := by
    rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, JFin_transpose, Matrix.neg_mul,
      JFin_mul_self, neg_neg, Matrix.vecMul_one]
  have h2 : (JFin g ℤ *ᵥ v) j = -(v ᵥ* JFin g ℤ) j := by
    have h := congrFun (Matrix.vecMul_transpose (JFin g ℤ) v) j
    rw [JFin_transpose, Matrix.vecMul_neg] at h
    simpa [Pi.neg_apply] using h.symm
  rw [h1, h2]
  ring

private lemma alternating_rigidity_of_transvection_invariant {g : ℕ} (hg : 1 ≤ g)
    (Ω : (Fin (g + g) → ℤ) →ₗ[ℤ] (Fin (g + g) → ℤ) →ₗ[ℤ] ℤ)
    (hAlt : ∀ x, Ω x x = 0)
    (hB : ∀ v x y,
      (v ⬝ᵥ (JFin g ℤ *ᵥ y)) * Ω x v + (v ⬝ᵥ (JFin g ℤ *ᵥ x)) * Ω v y = 0) :
    ∃ c : ℤ, ∀ x y, Ω x y = c * (x ⬝ᵥ (JFin g ℤ *ᵥ y)) := by
  have hSkew : ∀ x y, Ω x y = -Ω y x := fun x y ↦ by
    have h := hAlt (x + y)
    simp only [map_add, LinearMap.add_apply, hAlt, zero_add, add_zero] at h
    linarith
  let e : Fin g → Fin (g + g) → ℤ := fun i ↦ Pi.single (Fin.castAdd g i) 1
  let f : Fin g → Fin (g + g) → ℤ := fun i ↦ Pi.single (Fin.natAdd g i) 1
  have hdot (p q : Fin (g + g)) :
      Pi.single p (1 : ℤ) ⬝ᵥ (JFin g ℤ *ᵥ Pi.single q 1) = JFin g ℤ p q := by simp [mulVec_single]
  have hω_ee (i j : Fin g) : e i ⬝ᵥ (JFin g ℤ *ᵥ e j) = 0 := by
    rw [hdot, JFin_eq_submatrix, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_castAdd]
    simp [Matrix.J]
  have hω_ff (i j : Fin g) : f i ⬝ᵥ (JFin g ℤ *ᵥ f j) = 0 := by
    rw [hdot, JFin_eq_submatrix, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_symm_apply_natAdd]
    simp [Matrix.J]
  have hω_ef (i j : Fin g) : e i ⬝ᵥ (JFin g ℤ *ᵥ f j) = if i = j then -1 else 0 :=
    (hdot _ _).trans (jFin_castAdd_natAdd g i j)
  have hω_fe (i j : Fin g) : f i ⬝ᵥ (JFin g ℤ *ᵥ e j) = if i = j then 1 else 0 := by
    rw [hdot, JFin_eq_submatrix, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_symm_apply_castAdd]
    simp [Matrix.J, Matrix.one_apply]
  have hvanish : ∀ a b y, (b ⬝ᵥ (JFin g ℤ *ᵥ a)) = 0 →
      (b ⬝ᵥ (JFin g ℤ *ᵥ y) = 1 ∨ b ⬝ᵥ (JFin g ℤ *ᵥ y) = -1) → Ω a b = 0 := by
    intro a b y hba hby
    have h := hB b a y
    rw [hba, zero_mul, add_zero] at h
    rcases hby with h1 | h1 <;> rw [h1] at h <;> linarith
  have hΩ_ee (i j : Fin g) : Ω (e i) (e j) = 0 :=
    hvanish (e i) (e j) (f j) (hω_ee j i) (Or.inr (by simp [hω_ef]))
  have hΩ_ff (i j : Fin g) : Ω (f i) (f j) = 0 :=
    hvanish (f i) (f j) (e j) (hω_ff j i) (Or.inl (by simp [hω_fe]))
  have hΩ_ef_ne (i j : Fin g) (hij : i ≠ j) : Ω (e i) (f j) = 0 :=
    hvanish (e i) (f j) (e j) (by simp [hω_fe, hij.symm]) (Or.inl (by simp [hω_fe]))
  let i0 : Fin g := ⟨0, hg⟩
  have hΩ_diag (i : Fin g) : Ω (e i) (f i) = Ω (e i0) (f i0) := by
    by_cases hi : i = i0
    · rw [hi]
    · have h := hB (e i + e i0) (f i) (f i0)
      rw [show (e i + e i0) ⬝ᵥ (JFin g ℤ *ᵥ f i0) = -1 by
          rw [add_dotProduct, hω_ef, hω_ef]; simp [hi],
        show (e i + e i0) ⬝ᵥ (JFin g ℤ *ᵥ f i) = -1 by
          rw [add_dotProduct, hω_ef, hω_ef]; simp [Ne.symm hi],
        show Ω (f i) (e i + e i0) = -Ω (e i) (f i) by
          rw [map_add, hSkew (f i) (e i), hSkew (f i) (e i0), hΩ_ef_ne i0 i (Ne.symm hi),
            neg_zero, add_zero],
        show Ω (e i + e i0) (f i0) = Ω (e i0) (f i0) by
          rw [map_add, LinearMap.add_apply, hΩ_ef_ne i i0 hi, zero_add]] at h
      linarith
  refine ⟨-Ω (e i0) (f i0), fun x y ↦ ?_⟩
  have hexp (z : Fin (g + g) → ℤ) : z = ∑ k : Fin (g + g), z k • Pi.single k (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hbasis : ∀ p q : Fin (g + g),
      Ω (Pi.single p 1) (Pi.single q 1) =
        (-Ω (e i0) (f i0)) * (Pi.single p (1 : ℤ) ⬝ᵥ (JFin g ℤ *ᵥ Pi.single q 1)) := by
    intro p q
    refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) q)
      (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) q) p
    · change Ω (e i) (e j) = _; rw [hΩ_ee, hω_ee, mul_zero]
    · change Ω (e i) (f j) = _; rw [hω_ef]
      by_cases hij : i = j <;> [ (subst hij; simp [hΩ_diag]); simp [hΩ_ef_ne i j hij, hij] ]
    · change Ω (f i) (e j) = _; rw [hω_fe, hSkew]
      by_cases hij : i = j <;> [ (subst hij; simp [hΩ_diag]);
        simp [hΩ_ef_ne j i (Ne.symm hij), hij] ]
    · change Ω (f i) (f j) = _; rw [hΩ_ff, hω_ff, mul_zero]
  conv_lhs => rw [hexp x, hexp y]
  conv_rhs => rw [hexp x, hexp y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hbasis q p]
  ring

/-- **Unimodularity of the integral cup-product pairing**: on any closed, connected, oriented
`2`-manifold `S` of genus `g ≥ 1` with marking `eπ`, `cupPairing` equals `c * JFin g ℤ` with
`c = 1 ∨ c = -1`. -/
theorem cupPairing_eq_c_mul_JFin
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g)
    (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      ∀ u v : Fin (g + g) → ℤ,
        cupPairing o hE (cohomMap x₀ eπ u) (cohomMap x₀ eπ v) = c * (u ⬝ᵥ (JFin g ℤ *ᵥ v)) := by
  have hgS1 : 1 ≤ TauCeti.surfaceGenus S := hgS.symm ▸ hg
  let Ω : (Fin (g + g) → ℤ) →ₗ[ℤ] (Fin (g + g) → ℤ) →ₗ[ℤ] ℤ :=
    intLinearOfAdd
      { toFun := fun u ↦ intLinearOfAdd
          { toFun := fun v ↦ cupPairing o hE (cohomMap x₀ eπ u) (cohomMap x₀ eπ v)
            map_zero' := by
              change cupPairing o hE (cohomMap x₀ eπ u) (cohomMap x₀ eπ 0) = 0
              rw [cohomMap_zero, map_zero]
            map_add' := fun v₁ v₂ ↦ by
              change cupPairing o hE (cohomMap x₀ eπ u) (cohomMap x₀ eπ (v₁ + v₂)) = _
              rw [cohomMap_add, map_add] }
        map_zero' := LinearMap.ext fun v ↦ by
          change cupPairing o hE (cohomMap x₀ eπ 0) (cohomMap x₀ eπ v) = 0
          rw [cohomMap_zero, map_zero, LinearMap.zero_apply]
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
          change cupPairing o hE (cohomMap x₀ eπ (u₁ + u₂)) (cohomMap x₀ eπ v) = _
          rw [cohomMap_add, map_add, LinearMap.add_apply]
          rfl }
  have hAlt : ∀ u, Ω u u = 0 := fun u ↦ cupPairing_self o hE (cohomMap x₀ eπ u)
  have hNat : ∀ (f : S ≃ₜ S) (u v : Fin (g + g) → ℤ),
      Ω ((surfaceGroupAbMatrixHom g
            (MulAut.OutAut.congr eπ
              (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f)))).valᵀ *ᵥ u)
        ((surfaceGroupAbMatrixHom g
            (MulAut.OutAut.congr eπ
              (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f)))).valᵀ *ᵥ v) =
        (o.mappingClassOrientationHom hE (Homeomorph.MappingClassGroup.mk f) : ℤ) * Ω u v := by
    intro f u v
    change cupPairing o hE _ _ = _
    rw [← singularCohomologyMap_cohomMap x₀ eπ f u, ← singularCohomologyMap_cohomMap x₀ eπ f v,
      cupPairing_apply, TopCat.integralCup_naturality]
    change _ = (o.mappingClassOrientationHom hE (Homeomorph.MappingClassGroup.mk f) : ℤ) *
      cupPairing o hE (cohomMap x₀ eπ u) (cohomMap x₀ eπ v)
    rw [cupPairing_apply, TauCeti.HomologicalOrientation.mappingClassOrientationHom_mk,
      TauCeti.HomologicalOrientation.coe_homeomorphOrientationHom_apply, ← smul_eq_mul]
    exact o.evalFundamentalClass_id_singularCohomologyMap_eq_degree_smul hE
      (ModuleCat.of ℤ ℤ) o hE (f : C(S, S))
      ((TopCat.of S).integralCup 1 1 2 rfl (cohomMap x₀ eπ u) (cohomMap x₀ eπ v))
  have hB : ∀ v a b,
      (v ⬝ᵥ (JFin g ℤ *ᵥ b)) * Ω a v + (v ⬝ᵥ (JFin g ℤ *ᵥ a)) * Ω v b = 0 := by
    intro v a b
    obtain ⟨y, hy⟩ := surjective_surfaceGroupSymplecticRep g hg
      (GLSymplecticFin.symplecticTransvection (JFin g ℤ *ᵥ v) (-1))
    obtain ⟨m, hm⟩ := (dehn_nielsen_baer_bijective_toOutFundamentalGroup hE ⟨o⟩ hgS1 x₀).2
      ((MulAut.OutAut.congr eπ).symm y.1)
    obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective S m
    have hMT : (surfaceGroupAbMatrixHom g
        (MulAut.OutAut.congr eπ
          (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f)))).valᵀ =
        (((GLSymplecticFin.symplecticTransvection v 1 :
            GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
            Matrix (Fin (g + g)) (Fin (g + g)) ℤ) := by
      rw [hm, MulEquiv.apply_symm_apply, ← coe_surfaceGroupSymplecticRep g hg y, hy,
        transpose_symplecticTransvection_JFin]
    have hM2T : (surfaceGroupAbMatrixHom g
        (MulAut.OutAut.congr eπ
          (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk (f * f))))).valᵀ =
        (((GLSymplecticFin.symplecticTransvection v 2 :
            GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
            Matrix (Fin (g + g)) (Fin (g + g)) ℤ) := by
      rw [map_mul, map_mul, map_mul, map_mul, Units.val_mul, Matrix.transpose_mul, hMT]
      simpa using (congrArg (fun A : GLSymplecticFin g ℤ ↦
        ((A : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ))
        (GLSymplecticFin.symplecticTransvection_add v (1 : ℤ) (1 : ℤ))).symm
    have hd2 :
        (o.mappingClassOrientationHom hE (Homeomorph.MappingClassGroup.mk (f * f)) : ℤ) = 1 := by
      rw [map_mul, map_mul, Units.val_mul]
      rcases Int.units_eq_one_or
          (o.mappingClassOrientationHom hE (Homeomorph.MappingClassGroup.mk f)) with
        h | h <;> simp [h]
    have hinv := hNat (f * f) a b
    rw [hM2T, hd2, one_mul, GLSymplecticFin.coe_symplecticTransvection_mulVec,
      GLSymplecticFin.coe_symplecticTransvection_mulVec] at hinv
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt,
      mul_zero, add_zero] at hinv
    linarith
  obtain ⟨c, hc⟩ := alternating_rigidity_of_transvection_invariant hg Ω hAlt hB
  obtain ⟨α, β, hu⟩ := exists_evalFundamentalClass_integralCup_isUnit_of_surface o hE hgS1
  obtain ⟨u, rfl⟩ := (cohomMap_bijective x₀ eπ).2 α
  obtain ⟨v, rfl⟩ := (cohomMap_bijective x₀ eπ).2 β
  have hu' : IsUnit (c * (u ⬝ᵥ (JFin g ℤ *ᵥ v))) := by
    rw [← hc u v]
    change IsUnit (cupPairing o hE (cohomMap x₀ eπ u) (cohomMap x₀ eπ v))
    rw [cupPairing_apply]
    exact hu
  exact ⟨c, Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left hu'), hc⟩

private lemma simplyConnected_of_surfaceGenus_zero
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (hg0 : TauCeti.surfaceGenus S = 0) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨w, hw, ⟨ePoly⟩⟩ :=
    exists_surfaceWord_homeomorph_of_closed_surface (S := S) (E := E) hE
  rcases polygonQuotient_orientable_of_homologicalOrientation hE ⟨o⟩ hw ePoly with
    ⟨eSph⟩ | ⟨g, hg1, ⟨eG⟩⟩
  · obtain ⟨eSph'⟩ := eSph
    obtain ⟨eOne⟩ := polygonQuotient_sphereWord_homeomorph
    have heq : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
      rw [Complex.finrank_real_complex]
      rfl
    exact ⟨(eSph'.trans eOne).trans
      (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) heq)⟩
  · exfalso
    by_cases hg_eq : g = 1
    · subst hg_eq
      obtain ⟨eT⟩ := polygonQuotient_orientableWord_one_homeomorph
      have h1 : TauCeti.surfaceGenus S = 1 := by
        rw [(eG.trans eT).surfaceGenus_eq, TauCeti.surfaceGenus_circle_prod_circle]
      omega
    · have hg2 : 2 ≤ g := by omega
      have : NeZero g := ⟨by omega⟩
      have hhyp := (eG.trans
        (TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface
          hg2)).surfaceGenus_eq
      rw [TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg2] at hhyp
      omega

private lemma subsingleton_singularCohomology_one_of_surfaceGenus_zero
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (hg0 : TauCeti.surfaceGenus S = 0) :
    Subsingleton ((TopCat.of S).integralCohomology 1) := by
  obtain ⟨e⟩ := simplyConnected_of_surfaceGenus_zero o hE hg0
  have hsc : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  let hIso1 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S) ≃+
      ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1 :=
    { toFun := (singularHomologyOneIso (TopCat.of S)).hom.hom
      invFun := (singularHomologyOneIso (TopCat.of S)).inv.hom
      left_inv := fun z ↦
        ConcreteCategory.congr_hom (singularHomologyOneIso (TopCat.of S)).hom_inv_id z
      right_inv := fun z ↦
        ConcreteCategory.congr_hom (singularHomologyOneIso (TopCat.of S)).inv_hom_id z
      map_add' := map_add (singularHomologyOneIso (TopCat.of S)).hom.hom }
  have hSubF : Subsingleton (FundamentalGroup S x₀) := by
    refine ⟨fun a b ↦ (FundamentalGroup.homeomorphMulEquiv e x₀).injective ?_⟩
    exact Subsingleton.elim _ _
  have hSubH1 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) := by
    refine ⟨fun z₁ z₂ ↦ hIso1.injective
      ((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm.injective
        (Additive.toMul.injective ?_))⟩
    induction ((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm (hIso1 z₁)).toMul
      using QuotientGroup.induction_on with | H g₁ =>
    induction ((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm (hIso1 z₂)).toMul
      using QuotientGroup.induction_on with | H g₂ =>
    rw [Subsingleton.elim g₁ g₂]
  refine ⟨fun α β ↦ (singularKronecker_one_bijective (TopCat.of S)).1 ?_⟩
  ext z
  rw [Subsingleton.elim z 0, map_zero, map_zero]

private lemma bijective_cupPairing_of_genus
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg1 : 1 ≤ g) :
    Function.Bijective (cupPairing o hE) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨eπ⟩ := TauCeti.HomologicalOrientation.exists_fundamentalGroupMulEquiv_orientable hE ⟨o⟩
    hgS hg1 x₀
  obtain ⟨c, hc, hcup⟩ := cupPairing_eq_c_mul_JFin o hE hgS hg1 x₀ eπ
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hbij := cohomMap_bijective x₀ eπ
  refine ⟨fun α₁ α₂ h ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨u₁, rfl⟩ := hbij.2 α₁
    obtain ⟨u₂, rfl⟩ := hbij.2 α₂
    congr 1
    ext i
    have hsingle : JFin g ℤ *ᵥ (-(JFin g ℤ *ᵥ Pi.single i (1 : ℤ))) = Pi.single i 1 := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, JFin_mul_self, Matrix.neg_mulVec,
        Matrix.one_mulVec, neg_neg]
    have hi2 : c * (u₁ ⬝ᵥ Pi.single i 1) = c * (u₂ ⬝ᵥ Pi.single i 1) := by
      calc c * (u₁ ⬝ᵥ Pi.single i 1)
          = c * (u₁ ⬝ᵥ (JFin g ℤ *ᵥ (-(JFin g ℤ *ᵥ Pi.single i 1)))) := by rw [hsingle]
        _ = cupPairing o hE (cohomMap x₀ eπ u₁)
              (cohomMap x₀ eπ (-(JFin g ℤ *ᵥ Pi.single i 1))) := (hcup _ _).symm
        _ = cupPairing o hE (cohomMap x₀ eπ u₂)
              (cohomMap x₀ eπ (-(JFin g ℤ *ᵥ Pi.single i 1))) := by rw [h]
        _ = c * (u₂ ⬝ᵥ (JFin g ℤ *ᵥ (-(JFin g ℤ *ᵥ Pi.single i 1)))) := hcup _ _
        _ = c * (u₂ ⬝ᵥ Pi.single i 1) := by rw [hsingle]
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> decide
    simpa using mul_left_cancel₀ hc0 hi2
  · let w : Fin (g + g) → ℤ := fun i ↦ φ (cohomMap x₀ eπ (Pi.single i 1))
    let u := c • (JFin g ℤ *ᵥ w)
    refine ⟨cohomMap x₀ eπ u, LinearMap.ext fun β ↦ ?_⟩
    obtain ⟨v, rfl⟩ := hbij.2 β
    rw [hcup]
    have hv_eq : v = ∑ i, v i • Pi.single i (1 : ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin : cohomMap x₀ eπ v = ∑ i, v i • cohomMap x₀ eπ (Pi.single i 1) := by
      conv_lhs => rw [hv_eq, cohomMap_sum]
      refine Finset.sum_congr rfl fun i _ ↦ cohomMap_zsmul x₀ eπ (v i) (Pi.single i 1)
    rw [hlin, map_sum]
    simp only [map_zsmul, smul_eq_mul]
    calc c * (u ⬝ᵥ (JFin g ℤ *ᵥ v))
        = (c * c) * ((JFin g ℤ *ᵥ w) ⬝ᵥ (JFin g ℤ *ᵥ v)) := by
          simp only [u, smul_dotProduct, smul_eq_mul]; ring
      _ = w ⬝ᵥ v := by
          rw [hc2, one_mul, JFin_mulVec_dotProduct_JFin_mulVec]
      _ = ∑ i, v i * φ (cohomMap x₀ eπ (Pi.single i 1)) := by
          simp only [dotProduct, mul_comm, w]

/-- **Poincaré duality isomorphism via cup product**: `cupPairing o hE` is bijective from
`H¹(S; ℤ)` to `Hom_ℤ(H¹(S; ℤ), ℤ)` for every closed, connected, oriented `2`-manifold `(S, o)`
(of any genus `g ≥ 0`). -/
theorem bijective_cupPairing
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2) :
    Function.Bijective (cupPairing o hE) := by
  by_cases hg0 : TauCeti.surfaceGenus S = 0
  · have hsub := subsingleton_singularCohomology_one_of_surfaceGenus_zero o hE hg0
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, fun φ ↦ ⟨0, LinearMap.ext fun β ↦ ?_⟩⟩
    rw [Subsingleton.elim β 0, map_zero, map_zero]
  · exact bijective_cupPairing_of_genus o hE rfl (Nat.pos_of_ne_zero hg0)

private noncomputable def evalHomology
    {S : Type} [TopologicalSpace S]
    (x : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    (TopCat.of S).integralCohomology 1 →ₗ[ℤ] ℤ :=
  intLinearOfAdd
    { toFun := fun β ↦
        ((TopCat.of S).singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
          (M := ModuleCat.of ℤ ℤ) ℤ 1 β).hom ((singularHomologyOneIso (TopCat.of S)).inv.hom x)
      map_zero' := by simp
      map_add' := fun β₁ β₂ ↦ by simp [map_add] }

/-- Poincaré dual cohomology class `PD(x) ∈ H¹(S; ℤ)` of `x ∈ H₁(S; ℤ)`, defined uniquely by
`cupPairing o hE (PD(x)) β = ⟨β, x⟩` for all `β ∈ H¹(S; ℤ)`. -/
noncomputable def poincareDual
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    (TopCat.of S).integralCohomology 1 :=
  (Equiv.ofBijective (cupPairing o hE) (bijective_cupPairing o hE)).symm (evalHomology x)

theorem cupPairing_poincareDual
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1)
    (β : (TopCat.of S).integralCohomology 1) :
    cupPairing o hE (poincareDual o hE x) β =
      ((TopCat.of S).singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
        (M := ModuleCat.of ℤ ℤ) ℤ 1 β).hom ((singularHomologyOneIso (TopCat.of S)).inv.hom x) :=
  congrArg (fun f ↦ f β)
    ((Equiv.ofBijective (cupPairing o hE) (bijective_cupPairing o hE)).apply_symm_apply
      (evalHomology x))

/-- Canonical algebraic intersection number `x · y` on `H₁(S; ℤ)` for a closed, connected,
oriented topological `2`-manifold `(S, o)` of any genus `g ≥ 0`. -/
noncomputable def algebraicIntersection
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) : ℤ :=
  cupPairing o hE (poincareDual o hE x) (poincareDual o hE y)

theorem algebraicIntersection_def
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE x y =
      cupPairing o hE (poincareDual o hE x) (poincareDual o hE y) := by rfl

theorem algebraicIntersection_self
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE x x = 0 :=
  cupPairing_self o hE (poincareDual o hE x)

theorem algebraicIntersection_skew
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE y x = -algebraicIntersection o hE x y :=
  cupPairing_skew o hE (poincareDual o hE x) (poincareDual o hE y)

private lemma poincareDual_add
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x₁ x₂ : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    poincareDual o hE (x₁ + x₂) = poincareDual o hE x₁ + poincareDual o hE x₂ := by
  apply (bijective_cupPairing o hE).1
  ext β
  rw [map_add, LinearMap.add_apply, cupPairing_poincareDual, cupPairing_poincareDual,
    cupPairing_poincareDual, map_add, map_add]

private lemma poincareDual_zsmul
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2) (k : ℤ)
    (x : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    poincareDual o hE (k • x) = k • poincareDual o hE x := by
  apply (bijective_cupPairing o hE).1
  ext β
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, cupPairing_poincareDual,
    cupPairing_poincareDual, map_zsmul, map_zsmul, smul_eq_mul]

private lemma poincareDual_neg_orientation
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    poincareDual (-o) hE x = -poincareDual o hE x := by
  apply (bijective_cupPairing (-o) hE).1
  ext β
  rw [cupPairing_poincareDual, map_neg, LinearMap.neg_apply, cupPairing_neg,
    cupPairing_poincareDual, neg_neg]

theorem algebraicIntersection_add_left
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x₁ x₂ y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE (x₁ + x₂) y =
      algebraicIntersection o hE x₁ y + algebraicIntersection o hE x₂ y := by
  simp only [algebraicIntersection_def, poincareDual_add, map_add, LinearMap.add_apply]

theorem algebraicIntersection_add_right
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x y₁ y₂ : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE x (y₁ + y₂) =
      algebraicIntersection o hE x y₁ + algebraicIntersection o hE x y₂ := by
  simp only [algebraicIntersection_def, poincareDual_add, map_add]

theorem algebraicIntersection_zero_left
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE 0 y = 0 := by
  have h := algebraicIntersection_add_left o hE 0 0 y
  rw [zero_add] at h
  omega

theorem algebraicIntersection_zero_right
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE x 0 = 0 := by
  rw [algebraicIntersection_skew, algebraicIntersection_zero_left, neg_zero]

theorem algebraicIntersection_neg_left
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE (-x) y = -algebraicIntersection o hE x y := by
  have h := algebraicIntersection_add_left o hE x (-x) y
  rw [add_neg_cancel, algebraicIntersection_zero_left] at h
  linarith

theorem algebraicIntersection_neg_right
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE x (-y) = -algebraicIntersection o hE x y := by
  rw [algebraicIntersection_skew, algebraicIntersection_neg_left, algebraicIntersection_skew,
    neg_neg]

theorem algebraicIntersection_zsmul_left
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2) (k : ℤ)
    (x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE (k • x) y = k * algebraicIntersection o hE x y := by
  simp only [algebraicIntersection_def, poincareDual_zsmul, map_zsmul, LinearMap.smul_apply,
    smul_eq_mul]

theorem algebraicIntersection_zsmul_right
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2) (k : ℤ)
    (x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection o hE x (k • y) = k * algebraicIntersection o hE x y := by
  simp only [algebraicIntersection_def, poincareDual_zsmul, map_zsmul, smul_eq_mul]

theorem algebraicIntersection_neg_orientation
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    algebraicIntersection (-o) hE x y = -algebraicIntersection o hE x y := by
  simp only [algebraicIntersection_def, poincareDual_neg_orientation, map_neg,
    LinearMap.neg_apply, cupPairing_neg, neg_neg]

/-- **Symplectic coordinate formula for algebraic intersection**: on a closed oriented surface
`S` of genus `g ≥ 1` with marking `eπ`, there exists `c ∈ {1, -1}` such that
`x · y = c * (h1ChainsEquiv x₀ eπ x ⬝ᵥ (JFin g ℤ *ᵥ h1ChainsEquiv x₀ eπ y))`. -/
theorem algebraicIntersection_eq_symplectic_of_marking
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g)
    (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      ∀ x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1,
        algebraicIntersection o hE x y =
          c * (h1ChainsEquiv x₀ eπ x ⬝ᵥ (JFin g ℤ *ᵥ h1ChainsEquiv x₀ eπ y)) := by
  obtain ⟨c, hc, hcup⟩ := cupPairing_eq_c_mul_JFin o hE hgS hg x₀ eπ
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  refine ⟨c, hc, fun x y ↦ ?_⟩
  let u := h1ChainsEquiv x₀ eπ x
  let v := h1ChainsEquiv x₀ eπ y
  let a := c • (JFin g ℤ *ᵥ u)
  have hPD : poincareDual o hE x = cohomMap x₀ eπ a := by
    apply (bijective_cupPairing o hE).1
    ext β
    obtain ⟨w, rfl⟩ := (cohomMap_bijective x₀ eπ).2 β
    rw [cupPairing_poincareDual, hcup, singularKronecker_cohomMap, h1AddEquiv_eq_h1ChainsEquiv,
      singularHomologyOneIso_hom_inv_apply]
    symm
    change c * (a ⬝ᵥ (JFin g ℤ *ᵥ w)) = w ⬝ᵥ u
    calc c * (a ⬝ᵥ (JFin g ℤ *ᵥ w))
        = (c * c) * ((JFin g ℤ *ᵥ u) ⬝ᵥ (JFin g ℤ *ᵥ w)) := by
          simp only [a, smul_dotProduct, smul_eq_mul]; ring
      _ = w ⬝ᵥ u := by
          rw [hc2, one_mul, JFin_mulVec_dotProduct_JFin_mulVec, dotProduct_comm]
  rw [algebraicIntersection_def, hPD]
  have hy : cupPairing o hE (poincareDual o hE y) (cohomMap x₀ eπ a) =
      c * (v ⬝ᵥ (JFin g ℤ *ᵥ u)) := by
    rw [cupPairing_poincareDual, singularKronecker_cohomMap, h1AddEquiv_eq_h1ChainsEquiv,
      singularHomologyOneIso_hom_inv_apply]
    change a ⬝ᵥ v = c * (v ⬝ᵥ (JFin g ℤ *ᵥ u))
    simp only [a, smul_dotProduct, smul_eq_mul, dotProduct_comm (JFin g ℤ *ᵥ u) v]
  rw [cupPairing_skew, hy]
  calc -(c * (v ⬝ᵥ (JFin g ℤ *ᵥ u)))
      = c * -(v ⬝ᵥ (JFin g ℤ *ᵥ u)) := by ring
    _ = c * (u ⬝ᵥ (JFin g ℤ *ᵥ v)) := by
        congr 1
        rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, JFin_transpose,
          Matrix.neg_mulVec, dotProduct_neg, neg_neg]

/-- Pushing forward along a homeomorphism `f : S ≃ₜ S` acts on `h1ChainsEquiv x₀ eπ` via the
abelianized mapping-class matrix of `f`. -/
theorem h1ChainsEquiv_map_homeomorph
    {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (f : S ≃ₜ S) (x : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1) :
    h1ChainsEquiv x₀ eπ (ContinuousMap.singularHomologyMap ℤ 1 (f : C(S, S)) x) =
      (surfaceGroupAbMatrixHom g
        (MulAut.OutAut.congr eπ
          (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f)))).val *ᵥ
        h1ChainsEquiv x₀ eπ x := by
  let iso1 := singularHomologyOneIso (TopCat.of S)
  let F1 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let z := iso1.inv.hom x
  have hnat := ConcreteCategory.congr_hom
    (singularHomologyOneIso_naturality (TopCat.ofHom (f : C(S, S)))) z
  have hz : iso1.hom.hom z = x := singularHomologyOneIso_hom_inv_apply (TopCat.of S) x
  have hnat' :
      iso1.hom.hom ((F1.map (TopCat.ofHom (f : C(S, S)))) z) =
        (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map
          (TopCat.ofHom (f : C(S, S)))) 1).hom (iso1.hom.hom z) := hnat
  have hmap : ContinuousMap.singularHomologyMap ℤ 1 (f : C(S, S)) x =
      iso1.hom.hom ((F1.map (TopCat.ofHom (f : C(S, S)))) z) := by
    change (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map
      (TopCat.ofHom (f : C(S, S)))) 1).hom x = _
    rw [← hz]
    exact hnat'.symm
  rw [hmap, ← h1AddEquiv_eq_h1ChainsEquiv, h1AddEquiv_map_homeomorph x₀ eπ f z,
    h1AddEquiv_eq_h1ChainsEquiv, hz]

/-- Any integral symplectic matrix `A : GLSymplecticFin g ℤ` is realized on `H₁(S; ℤ)` by a
self-homeomorphism `f : S ≃ₜ S` via `surjective_symplecticRepOfMarking`. -/
theorem exists_homeomorph_h1ChainsEquiv_map_eq
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g)
    (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (A : TauCeti.GLSymplecticFin g ℤ) :
    ∃ f : S ≃ₜ S, ∀ x : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1,
      h1ChainsEquiv x₀ eπ (ContinuousMap.singularHomologyMap ℤ 1 (f : C(S, S)) x) =
        A.1.val *ᵥ h1ChainsEquiv x₀ eπ x := by
  obtain ⟨m, hm⟩ := o.surjective_symplecticRepOfMarking hE hgS hg x₀ eπ A
  obtain ⟨f, hf⟩ := Homeomorph.MappingClassGroup.mk_surjective S m.1
  refine ⟨f, fun x ↦ ?_⟩
  rw [h1ChainsEquiv_map_homeomorph x₀ eπ f x, hf,
    ← o.coe_symplecticRepOfMarking hE hgS hg x₀ eπ m, hm]

/-- Up to flipping orientation (`±o`), the algebraic intersection pairing agrees with the canonical
symplectic form `JFin g ℤ` with unit sign `+1`. -/
theorem exists_symplectic_marking_unit_one
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g)
    (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    ∃ o' : TauCeti.HomologicalOrientation S E 2,
      ∀ x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1,
        algebraicIntersection o' hE x y =
          h1ChainsEquiv x₀ eπ x ⬝ᵥ (JFin g ℤ *ᵥ h1ChainsEquiv x₀ eπ y) := by
  obtain ⟨c, hc, hsymp⟩ := algebraicIntersection_eq_symplectic_of_marking o hE hgS hg x₀ eπ
  rcases hc with rfl | rfl
  · exact ⟨o, fun x y ↦ by simpa using hsymp x y⟩
  · exact ⟨-o, fun x y ↦ by rw [algebraicIntersection_neg_orientation, hsymp x y]; ring⟩

/-- A tuple of `N` oriented simple closed curves `γ : Fin N → C(Circle, S)` realizes an
`N`-scheme `m` on an oriented closed surface `(S, o)` when each `γ i` is an injective continuous
map (embedding of `Circle`) and `γ i · γ j = m i j` for all `i < j`. -/
def RealizesOnSurface
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {N : ℕ} (m : NScheme N) (γ : Fin N → C(Circle, S)) : Prop :=
  (∀ i : Fin N, Function.Injective (γ i)) ∧
    ∀ i j : Fin N, i < j →
      algebraicIntersection o hE (curveHomologyClass (γ i)) (curveHomologyClass (γ j)) = m i j

theorem realizesOnSurface_def
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {N : ℕ} (m : NScheme N) (γ : Fin N → C(Circle, S)) :
    RealizesOnSurface o hE m γ ↔
      (∀ i : Fin N, Function.Injective (γ i)) ∧
        ∀ i j : Fin N, i < j →
          algebraicIntersection o hE (curveHomologyClass (γ i)) (curveHomologyClass (γ j)) =
            m i j := by rfl

theorem realizesOnSurface_all
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    {o : TauCeti.HomologicalOrientation S E 2} {hE : Module.finrank ℝ E = 2}
    {N : ℕ} {m : NScheme N} {γ : Fin N → C(Circle, S)}
    (hγ : RealizesOnSurface o hE m γ) (i j : Fin N) :
    algebraicIntersection o hE (curveHomologyClass (γ i)) (curveHomologyClass (γ j)) = m i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hγ.2 i j hij
  · simp [algebraicIntersection_self]
  · rw [algebraicIntersection_skew, hγ.2 j i hji, m.skew j i]

/-- An `N`-scheme `m` is realizable on a closed, connected, oriented surface of genus `g`. -/
def RealizableOnGenus (g : ℕ) {N : ℕ} (m : NScheme N) : Prop :=
  ∃ (S E : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
    (_ : PathConnectedSpace S) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E S)
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2),
    TauCeti.surfaceGenus S = g ∧ ∃ γ : Fin N → C(Circle, S), RealizesOnSurface o hE m γ

theorem realizableOnGenus_def (g : ℕ) {N : ℕ} (m : NScheme N) :
    RealizableOnGenus g m ↔
      ∃ (S E : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
        (_ : PathConnectedSpace S) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
        (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E S)
        (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2),
        TauCeti.surfaceGenus S = g ∧ ∃ γ : Fin N → C(Circle, S), RealizesOnSurface o hE m γ := by
  rfl

/-- An `N`-scheme `m` is realizable on a torus (`g = 1`). -/
def RealizableOnTorus {N : ℕ} (m : NScheme N) : Prop :=
  RealizableOnGenus 1 m

theorem realizableOnTorus_def {N : ℕ} (m : NScheme N) :
    RealizableOnTorus m ↔ RealizableOnGenus 1 m := by rfl

theorem RealizableOnGenus.perm {g N : ℕ} {m : NScheme N} (hm : RealizableOnGenus g m)
    (σ : Equiv.Perm (Fin N)) : RealizableOnGenus g (m.perm σ) := by
  rcases hm with ⟨S, E, _, _, _, _, _, _, _, _, o, hE, hg, γ, hγ⟩
  refine ⟨S, E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, o, hE, hg, fun i ↦ γ (σ i),
    fun i ↦ hγ.1 (σ i), fun i j _ ↦ ?_⟩
  rw [NScheme.perm_apply]
  exact realizesOnSurface_all hγ (σ i) (σ j)

theorem realizableOnGenus_perm_iff (g : ℕ) {N : ℕ} (m : NScheme N) (σ : Equiv.Perm (Fin N)) :
    RealizableOnGenus g (m.perm σ) ↔ RealizableOnGenus g m := by
  constructor
  · intro h
    have h' := h.perm σ⁻¹
    rwa [← NScheme.perm_mul, mul_inv_cancel, NScheme.perm_one] at h'
  · exact fun h ↦ h.perm σ

theorem RealizableOnTorus.perm {N : ℕ} {m : NScheme N} (hm : RealizableOnTorus m)
    (σ : Equiv.Perm (Fin N)) : RealizableOnTorus (m.perm σ) :=
  RealizableOnGenus.perm hm σ

theorem RealizableOnGenus.neg {g N : ℕ} {m : NScheme N} (hm : RealizableOnGenus g m) :
    RealizableOnGenus g (-m) := by
  rcases hm with ⟨S, E, _, _, _, _, _, _, _, _, o, hE, hg, γ, hγ⟩
  refine ⟨S, E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, -o, hE, hg, γ,
    hγ.1, fun i j hij ↦ ?_⟩
  rw [algebraicIntersection_neg_orientation, hγ.2 i j hij, NScheme.neg_apply]

/-- Minimum genus `g(m)` of a closed oriented surface realizing an `N`-scheme `m`. -/
noncomputable def minGenus {N : ℕ} (m : NScheme N) : ℕ :=
  sInf {g : ℕ | RealizableOnGenus g m}

theorem minGenus_def {N : ℕ} (m : NScheme N) :
    minGenus m = sInf {g : ℕ | RealizableOnGenus g m} := by rfl

/-- Supremum `\mathfrak{g}(N) = \sup_{m} g(m)` of minimal genera over all `N`-schemes. -/
noncomputable def supMinGenus (N : ℕ) : ℕ :=
  sSup (Set.range (fun m : NScheme N ↦ minGenus m))

theorem supMinGenus_def (N : ℕ) :
    supMinGenus N = sSup (Set.range (fun m : NScheme N ↦ minGenus m)) := by rfl

/-- An `N`-scheme `m` is `g`-endemic (`2 ≤ g`) when `minGenus m = g` and `m` cannot be expressed
as `m₁ + m₂` with `m₁, m₂` realizable on surfaces of positive genera `g₁, g₂ ≥ 1` summing to `g`.
-/
def IsGEndemic (g : ℕ) {N : ℕ} (m : NScheme N) : Prop :=
  2 ≤ g ∧ minGenus m = g ∧
    ¬ ∃ g₁ g₂ : ℕ, 1 ≤ g₁ ∧ 1 ≤ g₂ ∧ g₁ + g₂ = g ∧
      ∃ m₁ m₂ : NScheme N, RealizableOnGenus g₁ m₁ ∧ RealizableOnGenus g₂ m₂ ∧ m = m₁ + m₂

theorem isGEndemic_def (g : ℕ) {N : ℕ} (m : NScheme N) :
    IsGEndemic g m ↔ 2 ≤ g ∧ minGenus m = g ∧
      ¬ ∃ g₁ g₂ : ℕ, 1 ≤ g₁ ∧ 1 ≤ g₂ ∧ g₁ + g₂ = g ∧
        ∃ m₁ m₂ : NScheme N, RealizableOnGenus g₁ m₁ ∧ RealizableOnGenus g₂ m₂ ∧ m = m₁ + m₂ := by
  rfl

theorem minGenus_perm {N : ℕ} (m : NScheme N) (σ : Equiv.Perm (Fin N)) :
    minGenus (m.perm σ) = minGenus m := by
  simp only [minGenus_def]
  congr 1
  ext g
  exact realizableOnGenus_perm_iff g m σ

theorem IsGEndemic.perm {g N : ℕ} {m : NScheme N} (hm : IsGEndemic g m)
    (σ : Equiv.Perm (Fin N)) : IsGEndemic g (m.perm σ) := by
  rw [isGEndemic_def] at hm ⊢
  refine ⟨hm.1, (minGenus_perm m σ).trans hm.2.1, ?_⟩
  rintro ⟨g₁, g₂, hg₁, hg₂, hsum, m₁, m₂, hm₁, hm₂, heq⟩
  apply hm.2.2
  refine ⟨g₁, g₂, hg₁, hg₂, hsum, m₁.perm σ⁻¹, m₂.perm σ⁻¹, hm₁.perm σ⁻¹, hm₂.perm σ⁻¹, ?_⟩
  ext i j hij
  have h := congrFun (congrFun (congrArg DFunLike.coe heq) (σ⁻¹ i)) (σ⁻¹ j)
  simpa [NScheme.add_apply, NScheme.perm_apply] using h

end Papers.arxiv_2508_16323
