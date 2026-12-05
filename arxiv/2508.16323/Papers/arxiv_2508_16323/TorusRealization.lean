module

public import Papers.arxiv_2508_16323.SurfaceRealization
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology

import PaperLib.AlgebraicTopology.Singular.SimplicialVolume
import PaperLib.Topology.Surface.EulerGenus
import PaperLib.Topology.SurfaceMappingClass.DnbSurfaceClassification
import PaperLib.Topology.SurfaceMappingClass.TorusPants
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Manifold.Instances.Torus
import TauCeti.Topology.Homotopy.Isotopy.Basic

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
# Torus Vector Characterization, Necessary Conditions, and Connected-Sum Additivity

Establishes:
1. Functoriality of `algebraicIntersection` under surface homeomorphisms up to degree `±1`.
2. Every injective circle map `Circle → Circle × Circle` has homology class either `0` or
   primitive (`IsPrimitiveVec`), via the torus essential-curve classification.
3. Exact vector characterization of torus realizability (`realizableOnTorus_iff_exists_vectors`),
   the `N = 2` realizability theorem (`realizableOnTorus_two`), and necessity of `(□)`
   (`HasSquare`), `PAdicRealizable`, and (when entries are nonzero) `(△)` (`HasTriangle`).
4. Connected-sum additivity (`realizableOnGenus_add_of_vectors`, `realizableOnTorus_add`).
-/

public section

open AlgebraicTopology CategoryTheory Matrix Metric Set Topology
open TauCeti

namespace Papers.arxiv_2508_16323

/-! ### 1. Transport of `algebraicIntersection` Under Homeomorphisms -/

/-- A homeomorphism `e : S ≃ₜ S'` between closed connected oriented `2`-manifolds transports
`algebraicIntersection` up to the sign `d = o.degree o' hE (e : C(S, S')) ∈ {1, -1}`. -/
theorem algebraicIntersection_homeomorph
    {S S' E E' : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [PathConnectedSpace S']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' S']
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (o' : TauCeti.HomologicalOrientation S' E' 2) (hE' : Module.finrank ℝ E' = 2)
    (e : S ≃ₜ S') :
    let d := o.degree o' hE (e : C(S, S'))
    (d = 1 ∨ d = -1) ∧
      ∀ x y : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1,
        algebraicIntersection o hE x y =
          d * algebraicIntersection o' hE'
            (ContinuousMap.singularHomologyMap ℤ 1 (e : C(S, S')) x)
            (ContinuousMap.singularHomologyMap ℤ 1 (e : C(S, S')) y) := by
  intro d
  have hdeg_unit : d = 1 ∨ d = -1 := by
    have hcomp : o'.degree o hE' (e.symm : C(S', S)) * d = 1 := by
      have h := o.degree_comp o' o hE hE' hE (e.symm : C(S', S)).continuous.isProperMap
        (e : C(S, S')).continuous.isProperMap
      have hid : (e.symm : C(S', S)).comp (e : C(S, S')) = ContinuousMap.id S :=
        ContinuousMap.ext fun p ↦ e.symm_apply_apply p
      rw [hid, TauCeti.HomologicalOrientation.degree_id] at h
      exact h.symm
    exact Int.isUnit_iff.mp
      ⟨⟨d, o'.degree o hE' (e.symm : C(S', S)), mul_comm d _ ▸ hcomp, hcomp⟩, rfl⟩
  have hd2 : d * d = 1 := by rcases hdeg_unit with h | h <;> simp [d, h]
  refine ⟨hdeg_unit, fun x y ↦ ?_⟩
  let f : C(S, S') := (e : C(S, S'))
  let fSymm : C(S', S) := (e.symm : C(S', S))
  let F : TopCat.of S ⟶ TopCat.of S' := TopCat.ofHom f
  let FSymm : TopCat.of S' ⟶ TopCat.of S := TopCat.ofHom fSymm
  have hpull : ∀ α β : (TopCat.of S').integralCohomology 1,
      cupPairing o hE (TopCat.singularCohomologyMap F 1 α) (TopCat.singularCohomologyMap F 1 β) =
        d * cupPairing o' hE' α β := by
    intro α β
    rw [cupPairing_apply, TopCat.integralCup_naturality, cupPairing_apply,
      o.evalFundamentalClass_id_singularCohomologyMap_eq_degree_smul hE
        (ModuleCat.of ℤ ℤ) o' hE' f, smul_eq_mul]
  have hpull_id : ∀ β : (TopCat.of S).integralCohomology 1,
      TopCat.singularCohomologyMap F 1 (TopCat.singularCohomologyMap FSymm 1 β) = β := by
    intro β
    change (TopCat.singularCohomologyMap FSymm 1 ≫ TopCat.singularCohomologyMap F 1).hom β = β
    have hcomp : F ≫ FSymm = 𝟙 (TopCat.of S) :=
      ConcreteCategory.hom_ext _ _ fun p ↦ e.symm_apply_apply p
    rw [← TopCat.singularCohomologyMap_comp, hcomp, TopCat.singularCohomologyMap_id]
    rfl
  have hPD : ∀ z : ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1,
      poincareDual o hE z =
        d • TopCat.singularCohomologyMap F 1
          (poincareDual o' hE' (ContinuousMap.singularHomologyMap ℤ 1 f z)) := by
    intro z
    apply (bijective_cupPairing o hE).1
    ext β
    let α := TopCat.singularCohomologyMap FSymm 1 β
    have hβα : β = TopCat.singularCohomologyMap F 1 α := (hpull_id β).symm
    conv_lhs => rw [hβα, cupPairing_poincareDual]
    conv_rhs => rw [hβα, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hpull]
    have hK := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality F ℤ 1 α)
      ((singularHomologyOneIso (TopCat.of S)).inv.hom z)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hK
    have hNat := ConcreteCategory.congr_hom (singularHomologyOneIso_naturality F)
      ((singularHomologyOneIso (TopCat.of S)).inv.hom z)
    simp only [ConcreteCategory.comp_apply] at hNat
    rw [singularHomologyOneIso_hom_inv_apply] at hNat
    have hmap : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map F).hom
        ((singularHomologyOneIso (TopCat.of S)).inv.hom z) =
        (singularHomologyOneIso (TopCat.of S')).inv.hom
          (ContinuousMap.singularHomologyMap ℤ 1 f z) := by
      have hNatInv := congrArg (singularHomologyOneIso (TopCat.of S')).inv.hom hNat
      rw [← ConcreteCategory.comp_apply, (singularHomologyOneIso (TopCat.of S')).hom_inv_id,
        ConcreteCategory.id_apply] at hNatInv
      exact hNatInv
    rw [hK, hmap, ← cupPairing_poincareDual o' hE' (ContinuousMap.singularHomologyMap ℤ 1 f z) α]
    calc cupPairing o' hE' _ α = 1 * cupPairing o' hE' _ α := (one_mul _).symm
      _ = (d * d) * cupPairing o' hE' _ α := by rw [hd2]
      _ = d * (d * cupPairing o' hE' _ α) := by ring
  rw [algebraicIntersection_def, hPD x, hPD y]
  simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, hpull, ← algebraicIntersection_def]
  calc d * (d * (d * algebraicIntersection o' hE' _ _))
      = (d * d) * (d * algebraicIntersection o' hE' _ _) := by ring
    _ = d * algebraicIntersection o' hE' _ _ := by rw [hd2, one_mul]

/-! ### 2. Homology Classes of Simple Closed Curves on the Torus -/

private lemma circleFundClass_eq_hurewicz :
    circleFundClass =
      TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Circle) (1 : Circle)
        (Additive.ofMul (Group.Abelianization.of ((Circle.fundamentalGroupMulEquiv 1).symm
          (Multiplicative.ofAdd 1)))) := by
  have hgen : (Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd 1) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop) := by
    apply (Circle.fundamentalGroupMulEquiv 1).injective
    rw [MulEquiv.apply_symm_apply, Circle.fundamentalGroupMulEquiv_expLoop]
  rw [circleFundClass_eq_loopClass, hgen,
    TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of Circle)]

private noncomputable def circleH1Equiv :
    ((TauCeti.singularChains ℤ).obj (TopCat.of Circle)).homology 1 ≃+ ℤ where
  toFun z :=
    (Group.Abelianization.lift (Circle.fundamentalGroupMulEquiv (1 : Circle)).toMonoidHom
      ((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (1 : Circle)).symm z).toMul).toAdd
  invFun n := n • circleFundClass
  left_inv z := by
    dsimp only
    let eHur := TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Circle) (1 : Circle)
    have hz : z = eHur (Additive.ofMul (eHur.symm z).toMul) := (eHur.apply_symm_apply z).symm
    generalize (eHur.symm z).toMul = a at hz ⊢
    induction a using QuotientGroup.induction_on with | H g =>
    let n : ℤ := (Circle.fundamentalGroupMulEquiv 1 g).toAdd
    have hpow : g = ((Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd 1)) ^ n := by
      apply (Circle.fundamentalGroupMulEquiv 1).injective
      rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]
      rfl
    have hab : (QuotientGroup.mk g : Group.Abelianization (FundamentalGroup Circle 1)) =
        (Group.Abelianization.of
          ((Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd 1))) ^ n := by
      change Group.Abelianization.of g = _
      rw [hpow, map_zpow]
    have hval : (Group.Abelianization.lift (Circle.fundamentalGroupMulEquiv 1).toMonoidHom
        (QuotientGroup.mk g : Group.Abelianization (FundamentalGroup Circle 1))).toAdd = n := by
      change (Group.Abelianization.lift (Circle.fundamentalGroupMulEquiv 1).toMonoidHom
        (Group.Abelianization.of g)).toAdd = n
      rw [Group.Abelianization.lift_apply_of]
      rfl
    rw [hval, hz, hab, ofMul_zpow, map_zsmul, ← circleFundClass_eq_hurewicz]
  right_inv n := by
    dsimp only
    rw [map_zsmul, circleFundClass_eq_hurewicz, AddEquiv.symm_apply_apply, toMul_zsmul,
      toMul_ofMul, map_zpow, Group.Abelianization.lift_apply_of, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one]
    simp
  map_add' z₁ z₂ := by simp [map_mul]

private lemma circleH1Equiv_circleFundClass : circleH1Equiv circleFundClass = 1 := by
  have h := circleH1Equiv.right_inv (1 : ℤ)
  simpa [circleH1Equiv] using h

private lemma curveHomologyClass_homeomorph_circle (ψ : Circle ≃ₜ Circle) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      curveHomologyClass (ψ : C(Circle, Circle)) = d • circleFundClass := by
  let eψ : ((TauCeti.singularChains ℤ).obj (TopCat.of Circle)).homology 1 ≃+
      ((TauCeti.singularChains ℤ).obj (TopCat.of Circle)).homology 1 :=
    { toFun := ContinuousMap.singularHomologyMap ℤ 1 (ψ : C(Circle, Circle))
      invFun := ContinuousMap.singularHomologyMap ℤ 1 (ψ.symm : C(Circle, Circle))
      left_inv := fun z ↦ by
        rw [← ContinuousMap.singularHomologyMap_comp]
        have hcomp : (ψ.symm : C(Circle, Circle)).comp (ψ : C(Circle, Circle)) =
            ContinuousMap.id Circle := ContinuousMap.ext fun x ↦ ψ.symm_apply_apply x
        rw [hcomp, ContinuousMap.singularHomologyMap_id]
      right_inv := fun z ↦ by
        rw [← ContinuousMap.singularHomologyMap_comp]
        have hcomp : (ψ : C(Circle, Circle)).comp (ψ.symm : C(Circle, Circle)) =
            ContinuousMap.id Circle := ContinuousMap.ext fun x ↦ ψ.apply_symm_apply x
        rw [hcomp, ContinuousMap.singularHomologyMap_id]
      map_add' := fun z₁ z₂ ↦ map_add _ z₁ z₂ }
  let Φ : ℤ ≃+ ℤ := (circleH1Equiv.symm.trans eψ).trans circleH1Equiv
  have hunit : Φ 1 = 1 ∨ Φ 1 = -1 := by
    have hmul : Φ.symm 1 * Φ 1 = 1 := by
      have h1 := Φ.apply_symm_apply 1
      have h2 : Φ (Φ.symm 1) = Φ (Φ.symm 1 • 1) := by simp
      rw [h2, map_zsmul, smul_eq_mul] at h1
      exact h1
    exact Int.isUnit_iff.mp ⟨⟨Φ 1, Φ.symm 1, mul_comm (Φ 1) (Φ.symm 1) ▸ hmul, hmul⟩, rfl⟩
  refine ⟨Φ 1, hunit, ?_⟩
  rw [curveHomologyClass_def]
  change eψ circleFundClass = Φ 1 • circleFundClass
  have hinv : circleH1Equiv.symm (1 : ℤ) = circleFundClass := by
    apply circleH1Equiv.injective
    rw [circleH1Equiv.apply_symm_apply, circleH1Equiv_circleFundClass]
  have hΦ : Φ 1 = circleH1Equiv (eψ circleFundClass) := by
    simp [Φ, hinv]
  rw [hΦ]
  exact (circleH1Equiv.left_inv (eψ circleFundClass)).symm

/-- Every injective continuous circle map `γ : C(Circle, Circle × Circle)` has first homology class
either `0` (when null-homotopic) or equal to `torusClass p q` for a primitive pair `(p, q)`. -/
theorem curveHomologyClass_eq_zero_or_primitive_torus {γ : C(Circle, Circle × Circle)}
    (hγ : Function.Injective γ) :
    let v := TauCeti.circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))
      (curveHomologyClass γ)
    v = 0 ∨ IsPrimitiveVec v := by
  intro v
  by_cases hEss : TopologicalSpace.IsEssentialSimpleClosedCurve (Set.range γ)
  · obtain ⟨u, ⟨Φ, hΦ⟩⟩ :=
      TopologicalSpace.exists_primitiveSlope_ambientIsotopic_torusLinearCurve hEss
    have hEmb : IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
    let γ₁ : C(Circle, Circle × Circle) := Φ.final.comp γ
    have hhom : γ.Homotopic γ₁ := (Φ.isotopic hEmb).homotopic
    have hcl_eq : curveHomologyClass γ = curveHomologyClass γ₁ :=
      curveHomologyClass_eq_of_homotopic hhom
    have hγ₁_inj : Function.Injective γ₁ := fun a b hab ↦
      hγ (Φ.finalHomeomorph.injective (by simpa [γ₁, Φ.finalHomeomorph_apply] using hab))
    have hrange₁ : Set.range γ₁ = TopologicalSpace.torusLinearCurve u := by
      rw [← hΦ]
      ext p
      simp only [mem_range, mem_image, γ₁, ContinuousMap.comp_apply, Φ.finalHomeomorph_apply]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨γ a, ⟨a, rfl⟩, ha⟩, fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a, ha⟩⟩
    let η : C(Circle, Circle × Circle) :=
      ⟨fun a ↦ (a ^ u.1.1, a ^ u.1.2),
        (continuous_zpow u.1.1).prodMk (continuous_zpow u.1.2)⟩
    have hη_inj : Function.Injective η := by
      let sa := Int.gcdA u.1.1 u.1.2
      let sb := Int.gcdB u.1.1 u.1.2
      have hbez : u.1.1 * sa + u.1.2 * sb = 1 := by
        have h := Int.gcd_eq_gcd_ab u.1.1 u.1.2
        rw [u.2, Nat.cast_one] at h; exact h.symm
      intro a b hab
      have hfst := congrArg Prod.fst hab
      have hsnd := congrArg Prod.snd hab
      dsimp only [η, ContinuousMap.coe_mk] at hfst hsnd
      calc a = (a ^ u.1.1) ^ sa * (a ^ u.1.2) ^ sb := by
            rw [← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, hbez, zpow_one]
        _ = (b ^ u.1.1) ^ sa * (b ^ u.1.2) ^ sb := by rw [hfst, hsnd]
        _ = b := by
            rw [← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, hbez, zpow_one]
    have hrange_η : Set.range η = TopologicalSpace.torusLinearCurve u := rfl
    have hrange_eq : Set.range γ₁ = Set.range η := hrange₁.trans hrange_η.symm
    let eγ₁ : Circle ≃ₜ Set.range γ₁ :=
      (γ₁.continuous.isClosedEmbedding hγ₁_inj).isEmbedding.toHomeomorph
    let eη : Circle ≃ₜ Set.range η :=
      (η.continuous.isClosedEmbedding hη_inj).isEmbedding.toHomeomorph
    let ψ : Circle ≃ₜ Circle := (eγ₁.trans (Homeomorph.setCongr hrange_eq)).trans eη.symm
    have hcomp_eq : η.comp (ψ : C(Circle, Circle)) = γ₁ := ContinuousMap.ext fun a ↦ by
      change (eη (ψ a) : Circle × Circle) = γ₁ a
      simp [ψ, eη, eγ₁]
    obtain ⟨d, hd, hψ_cl⟩ := curveHomologyClass_homeomorph_circle ψ
    have hcl_η : curveHomologyClass η = TauCeti.torusClass u.1.1 u.1.2 := by
      rw [curveHomologyClass_def, circleFundClass_eq_loopClass,
        ContinuousMap.singularHomologyMap_loopClass, TauCeti.torusClass_def]
      congr 1
      refine TauCeti.HurewiczOne.loopClass_eq_of_apply_eq _ _ fun t ↦ ?_
      change ((Circle.expLoop t) ^ u.1.1, (Circle.expLoop t) ^ u.1.2) = TauCeti.torusCurve _ _ t
      simp only [Circle.expLoop_apply, TauCeti.torusCurve_apply, Prod.mk.injEq]
      constructor <;>
      · apply Subtype.ext
        rw [Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
        congr 1; push_cast; ring
    have hv_eq : v = ![d * u.1.1, d * u.1.2] := by
      dsimp only [v]
      rw [hcl_eq, ← hcomp_eq, curveHomologyClass_comp, hψ_cl, map_zsmul, ← curveHomologyClass_def,
        hcl_η, map_zsmul, TauCeti.circleProdFirstHomologyEquiv_torusClass]
      ext i; fin_cases i <;> simp
    right
    rw [hv_eq, isPrimitiveVec_fin2_iff_gcd]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.gcd_mul_left]
    rcases hd with rfl | rfl <;> simp [u.2]
  · rw [TopologicalSpace.isEssentialSimpleClosedCurve_iff, not_and_or, not_not] at hEss
    rcases hEss with hNotSimple | ⟨x, hx⟩
    · exact absurd (isSimpleClosedCurve_range_of_injective hγ) hNotSimple
    · obtain ⟨H⟩ := hx
      have hγ_null : γ.Homotopic (ContinuousMap.const Circle x) :=
        ⟨⟨⟨fun p ↦ H (p.1, ⟨γ p.2, p.2, rfl⟩),
          H.continuous.comp (continuous_fst.prodMk
            ((γ.continuous.comp continuous_snd).subtype_mk _))⟩,
          fun a ↦ H.apply_zero ⟨γ a, a, rfl⟩,
          fun a ↦ H.apply_one ⟨γ a, a, rfl⟩⟩⟩
      have h0 : curveHomologyClass γ = 0 := by
        rw [curveHomologyClass_eq_of_homotopic hγ_null, curveHomologyClass_const]
      left
      simp only [v, h0, map_zero]

/-! ### 3. Vector Characterization of Torus Realizability & Necessity Conditions -/

private lemma exists_stdTorusOrientation :
    ∃ (cs : ChartedSpace (Fin 2 → ℝ) (Circle × Circle))
      (o : TauCeti.HomologicalOrientation (Circle × Circle) (Fin 2 → ℝ) 2),
      ∀ p q r s : ℤ,
        algebraicIntersection o (by simp) (TauCeti.torusClass p q) (TauCeti.torusClass r s) =
          p * s - q * r := by
  let eU : (Circle × Circle) ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) :=
    TauCeti.circleProdHomeomorphUnitAddTorus
  have : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  obtain ⟨csU, ⟨oU⟩⟩ :=
    TauCeti.HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos
      1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  let _ : ChartedSpace (Fin 2 → ℝ) (Fin 2 → AddCircle (1 : ℝ)) := csU
  let csT : ChartedSpace (Fin 2 → ℝ) (Circle × Circle) := eU.symm.chartedSpace
  let oT : TauCeti.HomologicalOrientation (Circle × Circle) (Fin 2 → ℝ) 2 :=
    oU.comap eU.isOpenEmbedding
  have hE_T : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  let x₀ : Circle × Circle := (1, 1)
  obtain ⟨eπ⟩ := TauCeti.HomologicalOrientation.exists_fundamentalGroupMulEquiv_orientable
    hE_T ⟨oT⟩ TauCeti.surfaceGenus_circle_prod_circle le_rfl x₀
  obtain ⟨c, hc, hsymp⟩ := algebraicIntersection_eq_symplectic_of_marking oT hE_T
    TauCeti.surfaceGenus_circle_prod_circle le_rfl x₀ eπ
  let e₁ := (TauCeti.circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).toAddEquiv
  let e₂ := h1ChainsEquiv x₀ eπ
  let ψ : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) := e₁.symm.trans e₂
  let ψLin : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := AddEquiv.toIntLinearEquiv ψ
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    LinearMap.toMatrix' (ψLin : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ))
  let Binv : Matrix (Fin 2) (Fin 2) ℤ :=
    LinearMap.toMatrix' (ψLin.symm : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ))
  have hBBinv : B * Binv = 1 := by
    dsimp only [B, Binv]
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, ψLin.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hdet : B.det = 1 ∨ B.det = -1 := by
    have hmul : B.det * Binv.det = 1 := by rw [← Matrix.det_mul, hBBinv, Matrix.det_one]
    exact Int.isUnit_iff.mp ⟨⟨B.det, Binv.det, hmul, mul_comm B.det Binv.det ▸ hmul⟩, rfl⟩
  have hB_eq : ∀ z, e₂ z = B *ᵥ e₁ z := fun z ↦ by
    have hz : e₂ z = ψ (e₁ z) := by simp [ψ]
    rw [hz]
    exact (LinearMap.toMatrix'_mulVec ψLin.toLinearMap (e₁ z)).symm
  have hpair : ∀ p q r s : ℤ, algebraicIntersection oT hE_T (torusClass p q) (torusClass r s) =
      (c * B.det) * (q * r - p * s) := by
    intro p q r s
    rw [hsymp, hB_eq, hB_eq, show e₁ (torusClass p q) = ![p, q] from
        TauCeti.circleProdFirstHomologyEquiv_torusClass p q,
      show e₁ (torusClass r s) = ![r, s] from
        TauCeti.circleProdFirstHomologyEquiv_torusClass r s]
    have h0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
    have h1 : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := rfl
    have hquad : (B *ᵥ ![p, q]) ⬝ᵥ (JFin 1 ℤ *ᵥ (B *ᵥ ![r, s])) =
        B.det * (q * r - p * s) := by
      rw [dotProduct_jFin_mulVec (g := 1) (B *ᵥ ![p, q]) (B *ᵥ ![r, s]), Fin.sum_univ_one]
      simp only [h0, h1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad, mul_assoc]
  let d : ℤ := c * B.det
  have hd : d = 1 ∨ d = -1 := by
    rcases hc with rfl | rfl <;> rcases hdet with hd' | hd' <;> simp [d, hd']
  let oFinal : TauCeti.HomologicalOrientation (Circle × Circle) (Fin 2 → ℝ) 2 :=
    if d = 1 then -oT else oT
  refine ⟨csT, oFinal, fun p q r s ↦ ?_⟩
  by_cases hd1 : d = 1
  · simp only [oFinal, hd1, ↓reduceIte, algebraicIntersection_neg_orientation, hpair p q r s]
    change -(d * (q * r - p * s)) = _; rw [hd1]; ring
  · have hdm1 : d = -1 := Or.resolve_left hd hd1
    simp only [oFinal, hd1, ↓reduceIte, hpair p q r s]
    change d * (q * r - p * s) = _; rw [hdm1]; ring

/-- Necessary condition for torus realizability: every torus-realizable `N`-scheme arises from
vectors `v : Fin N → (Fin 2 → ℤ)` whose entries are `0` or primitive. -/
theorem exists_vectors_of_realizableOnTorus {N : ℕ} {m : NScheme N} (hm : RealizableOnTorus m) :
    ∃ v : Fin N → (Fin 2 → ℤ), (∀ i, v i = 0 ∨ IsPrimitiveVec (v i)) ∧
      ∀ i j, i < j → v i 0 * v j 1 - v i 1 * v j 0 = m i j := by
  rw [realizableOnTorus_def, realizableOnGenus_def] at hm
  rcases hm with ⟨S, E, _, _, _, _, _, _, _, _, o, hE, hg1, γ, hγ⟩
  rw [realizesOnSurface_def] at hγ
  obtain ⟨e⟩ : Nonempty (S ≃ₜ Circle × Circle) := by
    rcases Homeomorph.MappingClassGroup.exists_torus_or_hyperbolicSurface_homeomorph hE ⟨o⟩
        hg1.ge with
      ⟨⟨e⟩⟩ | ⟨g, hg2, ⟨e⟩⟩
    · exact ⟨e⟩
    · exfalso
      have hgen := e.surfaceGenus_eq
      rw [hg1, TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg2] at hgen
      omega
  obtain ⟨csT, oT, hoT⟩ := exists_stdTorusOrientation
  have htrans := algebraicIntersection_homeomorph o hE oT (by simp) e
  let d := o.degree oT hE (e : C(S, Circle × Circle))
  have hd : d = 1 ∨ d = -1 := htrans.1
  let e1 := TauCeti.circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))
  let γ' : Fin N → C(Circle, Circle × Circle) := fun i ↦ (e : C(S, Circle × Circle)).comp (γ i)
  let u : Fin N → (Fin 2 → ℤ) := fun i ↦ e1 (curveHomologyClass (γ' i))
  have hu_cl : ∀ i, curveHomologyClass (γ' i) = TauCeti.torusClass (u i 0) (u i 1) := by
    intro i
    obtain ⟨p, q, hpq⟩ := TauCeti.exists_eq_torusClass (curveHomologyClass (γ' i))
    have he1 : u i = ![p, q] := by
      change e1 (curveHomologyClass (γ' i)) = ![p, q]
      rw [hpq]
      exact TauCeti.circleProdFirstHomologyEquiv_torusClass p q
    have h0 : u i 0 = p := by rw [he1]; rfl
    have h1 : u i 1 = q := by rw [he1]; rfl
    rw [h0, h1, hpq]
  let v : Fin N → (Fin 2 → ℤ) := fun i ↦ ![u i 0, d * u i 1]
  refine ⟨v, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hγ'_inj : Function.Injective (γ' i) := e.injective.comp (hγ.1 i)
    rcases curveHomologyClass_eq_zero_or_primitive_torus hγ'_inj with h0 | hprim
    · left
      have hk0 : u i 0 = 0 := by change e1 (curveHomologyClass (γ' i)) 0 = 0; rw [h0]; simp
      have hk1 : u i 1 = 0 := by change e1 (curveHomologyClass (γ' i)) 1 = 0; rw [h0]; simp
      ext k
      fin_cases k <;> simp [v, hk0, hk1]
    · right
      rw [isPrimitiveVec_fin2_iff_gcd] at hprim ⊢
      change Int.gcd (u i 0) (u i 1) = 1 at hprim
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hd with hd1 | hdm1
      · rw [hd1, one_mul]; exact hprim
      · rw [hdm1, neg_one_mul, Int.gcd_neg]; exact hprim
  · have hpair := htrans.2 (curveHomologyClass (γ i)) (curveHomologyClass (γ j))
    rw [hγ.2 i j hij] at hpair
    have hi_cl : ContinuousMap.singularHomologyMap ℤ 1 (e : C(S, Circle × Circle))
        (curveHomologyClass (γ i)) = curveHomologyClass (γ' i) :=
      (curveHomologyClass_comp (e : C(S, Circle × Circle)) (γ i)).symm
    have hj_cl : ContinuousMap.singularHomologyMap ℤ 1 (e : C(S, Circle × Circle))
        (curveHomologyClass (γ j)) = curveHomologyClass (γ' j) :=
      (curveHomologyClass_comp (e : C(S, Circle × Circle)) (γ j)).symm
    rw [hi_cl, hj_cl, hu_cl i, hu_cl j, hoT] at hpair
    change m i j = d * (u i 0 * u j 1 - u i 1 * u j 0) at hpair
    rw [hpair]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **Exact vector characterization of torus realizability**: an `N`-scheme `m` is realizable on
a torus if and only if there exist `0`-or-primitive vectors `v : Fin N → (Fin 2 → ℤ)` whose
pairwise determinants realize `m`. -/
theorem realizableOnTorus_iff_exists_vectors {N : ℕ} (m : NScheme N) :
    RealizableOnTorus m ↔ ∃ v : Fin N → (Fin 2 → ℤ),
      (∀ i, v i = 0 ∨ IsPrimitiveVec (v i)) ∧
        ∀ i j, i < j → v i 0 * v j 1 - v i 1 * v j 0 = m i j :=
  ⟨exists_vectors_of_realizableOnTorus, fun ⟨v, hv, hm⟩ ↦ realizableOnTorus_of_vectors m v hv hm⟩

/-- If `m` is realizable on a torus and `m.AllNonzero` with `2 ≤ N`, then all realizing vectors
are primitive. -/
theorem exists_primitive_vectors_of_realizableOnTorus {N : ℕ} (hN : 2 ≤ N) {m : NScheme N}
    (hm : RealizableOnTorus m) (hnz : m.AllNonzero) :
    ∃ v : Fin N → (Fin 2 → ℤ), (∀ i, IsPrimitiveVec (v i)) ∧
      ∀ i j, i < j → v i 0 * v j 1 - v i 1 * v j 0 = m i j := by
  obtain ⟨v, hv, hdet⟩ := exists_vectors_of_realizableOnTorus hm
  refine ⟨v, fun i ↦ ?_, hdet⟩
  rcases hv i with h0 | hprim
  · exfalso
    rcases (by omega : i.val = 0 ∨ 0 < i.val) with hi0 | hi_pos
    · have hij : i < ⟨1, by omega⟩ := by simp [Fin.lt_def, hi0]
      have hne := NScheme.allNonzero_ne hnz hij.ne
      have heq := hdet i ⟨1, by omega⟩ hij
      rw [h0] at heq
      simp at heq
      exact hne heq.symm
    · have hij : ⟨0, by omega⟩ < i := by simp [Fin.lt_def, hi_pos]
      have hne := NScheme.allNonzero_ne hnz hij.ne
      have heq := hdet ⟨0, by omega⟩ i hij
      rw [h0] at heq
      simp at heq
      exact hne heq.symm
  · exact hprim

/-- Every `2`-scheme is realizable on a torus (in particular `g(m) ≤ 1` for all `2`-schemes). -/
theorem realizableOnTorus_two (m : NScheme 2) : RealizableOnTorus m := by
  refine realizableOnTorus_of_vectors m (fun i ↦ if i.val = 0 then ![1, 0] else ![1, m 0 1])
    (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · right
    fin_cases i
    · exact isPrimitiveVec_of_eq_one 0 rfl
    · exact isPrimitiveVec_of_eq_one 0 rfl
  · fin_cases i <;> fin_cases j <;> simp_all

/-- Every torus-realizable `N`-scheme satisfies the Grassmann–Plücker condition `(□)`. -/
theorem RealizableOnTorus.hasSquare {N : ℕ} {m : NScheme N} (hm : RealizableOnTorus m) :
    HasSquare m := by
  obtain ⟨v, _, hdet⟩ := exists_vectors_of_realizableOnTorus hm
  have hall : ∀ i j : Fin N, v i 0 * v j 1 - v i 1 * v j 0 = m i j := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hdet i j hij
    · simp only [m.diag]; ring
    · rw [m.skew j i, ← hdet j i hji]; ring
  rw [hasSquare_def]
  intro i j k l _ _ _
  rw [pluckerQuad_def, ← hall i j, ← hall k l, ← hall i k, ← hall j l, ← hall i l, ← hall j k]
  ring

/-- Every torus-realizable `N`-scheme with `m.AllNonzero` (`2 ≤ N`) satisfies `HasTriangle` `(△)`.
-/
theorem RealizableOnTorus.hasTriangle {N : ℕ} {m : NScheme N} (hm : RealizableOnTorus m)
    (hnz : m.AllNonzero) : HasTriangle m := by
  by_cases hN : 2 ≤ N
  · obtain ⟨v, hv, hdet⟩ := exists_primitive_vectors_of_realizableOnTorus hN hm hnz
    have hdet' : ∀ a b : Fin N, v a 0 * v b 1 - v a 1 * v b 0 = m a b := fun a b ↦ by
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact hdet a b hab
      · simp only [m.diag]; ring
      · rw [m.skew b a, ← hdet b a hba]; ring
    rw [hasTriangle_def]
    intro i j k hij hjk
    have htri : ∀ a b c : Fin N,
        (Int.gcd (m a b) (m a c) : ℤ) ∣ m b c := by
      intro a b c
      have ha := hv a
      rw [isPrimitiveVec_def] at ha
      obtain ⟨w, hw⟩ := ha
      have hw' : v a 0 * w 0 + v a 1 * w 1 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two] using hw
      have hid : m b c =
          (-(w 0 * v c 0 + w 1 * v c 1) * m a b +
            (w 0 * v b 0 + w 1 * v b 1) * m a c) := by
        rw [← hdet' b c, ← hdet' a b, ← hdet' a c]
        linear_combination -(v b 0 * v c 1 - v b 1 * v c 0) * hw'
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    have h12_13_dvd : Int.gcd (m i j) (m i k) ∣ Int.gcd (m i j) (m j k) :=
      Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (Int.gcd_dvd_left _ _) (htri i j k))
    have h12_23_dvd : Int.gcd (m i j) (m j k) ∣ Int.gcd (m i k) (m j k) := by
      have h := htri j i k
      rw [m.skew i j, Int.neg_gcd] at h
      exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h (Int.gcd_dvd_right _ _))
    have h13_23_dvd : Int.gcd (m i k) (m j k) ∣ Int.gcd (m i j) (m i k) := by
      have h := htri k i j
      rw [m.skew i k, m.skew j k, Int.neg_gcd, Int.gcd_neg] at h
      exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h (Int.gcd_dvd_left _ _))
    exact ⟨Nat.dvd_antisymm h12_13_dvd (h12_23_dvd.trans h13_23_dvd),
      Nat.dvd_antisymm h12_23_dvd (h13_23_dvd.trans h12_13_dvd)⟩
  · rw [hasTriangle_def]
    intro i j k hij hjk
    exfalso; omega

/-- Every torus-realizable `N`-scheme with `m.AllNonzero` (`2 ≤ N`) satisfies `PAdicRealizable`
at every prime `p`. -/
theorem RealizableOnTorus.pAdicRealizable {N : ℕ} {m : NScheme N} (hm : RealizableOnTorus m)
    (hnz : m.AllNonzero) {p : ℕ} (hp : p.Prime) : PAdicRealizable m p := by
  rw [pAdicRealizable_def]
  intro k hk
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  by_cases hN : 2 ≤ N
  · obtain ⟨v, hv, hdet⟩ := exists_primitive_vectors_of_realizableOnTorus hN hm hnz
    refine ⟨fun i ↦ ((v i 0 : ZMod (p ^ k)), (v i 1 : ZMod (p ^ k))), fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rintro ⟨h1, h2⟩
      have hi := hv i
      rw [isPrimitiveVec_def] at hi
      obtain ⟨w, hw⟩ := hi
      have hw' : v i 0 * w 0 + v i 1 * w 1 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two] using hw
      have hdvd : ∀ z : ℤ, p ∣ (z : ZMod (p ^ k)).val → (p : ℤ) ∣ z := by
        intro z hz
        have hzero : ((z - ((z : ZMod (p ^ k)).val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val, sub_self]
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
        have hp_pow : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
          exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
        have hsub : (p : ℤ) ∣ z - ((z : ZMod (p ^ k)).val : ℤ) := hp_pow.trans hzero
        have hval : (p : ℤ) ∣ ((z : ZMod (p ^ k)).val : ℤ) := Int.ofNat_dvd.mpr hz
        have hadd := dvd_add hsub hval
        simpa using hadd
      have hdiv1 : (p : ℤ) ∣ 1 := by
        rw [← hw']
        exact dvd_add (dvd_mul_of_dvd_left (hdvd _ h1) _) (dvd_mul_of_dvd_left (hdvd _ h2) _)
      exact hp.not_dvd_one (Int.ofNat_dvd.mp hdiv1)
    · rw [← hdet i j hij]
      push_cast
      ring
  · have hlt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    refine ⟨fun _ ↦ (1, 0), fun _ ↦ ?_, fun i j hij ↦ by exfalso; omega⟩
    rintro ⟨h1, _⟩
    have hval1 : (1 : ZMod (p ^ k)).val = 1 := by
      have hvn : ((1 : ℕ) : ZMod (p ^ k)).val = 1 % (p ^ k) := ZMod.val_natCast (n := p ^ k) 1
      simpa [Nat.mod_eq_of_lt hlt] using hvn
    rw [hval1] at h1
    exact hp.not_dvd_one h1

/-! ### 4. Connected-Sum Additivity of Vector Realizations -/

/-- Direct sum of two vector realizations of genera `g₁, g₂ ≥ 1` gives a realization of `m₁ + m₂`
on genus `g₁ + g₂`. -/
theorem realizableOnGenus_add_of_vectors {g₁ g₂ N : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    {m₁ m₂ : NScheme N}
    (v₁ : Fin N → (Fin (g₁ + g₁) → ℤ)) (hv₁ : ∀ i, v₁ i = 0 ∨ IsPrimitiveVec (v₁ i))
    (hm₁ : ∀ i j, i < j → v₁ i ⬝ᵥ (JFin g₁ ℤ *ᵥ v₁ j) = m₁ i j)
    (v₂ : Fin N → (Fin (g₂ + g₂) → ℤ)) (hv₂ : ∀ i, v₂ i = 0 ∨ IsPrimitiveVec (v₂ i))
    (hm₂ : ∀ i j, i < j → v₂ i ⬝ᵥ (JFin g₂ ℤ *ᵥ v₂ j) = m₂ i j) :
    RealizableOnGenus (g₁ + g₂) (m₁ + m₂) := by
  let g := g₁ + g₂
  have hg : 1 ≤ g := by omega
  let v : Fin N → Fin (g + g) → ℤ := fun i p ↦
    Fin.addCases
      (fun l ↦ Fin.addCases (fun k ↦ v₁ i (Fin.castAdd g₁ k))
        (fun k ↦ v₂ i (Fin.castAdd g₂ k)) l)
      (fun l ↦ Fin.addCases (fun k ↦ v₁ i (Fin.natAdd g₁ k))
        (fun k ↦ v₂ i (Fin.natAdd g₂ k)) l) p
  have hv_cast₁ : ∀ i (k : Fin g₁),
      v i (Fin.castAdd g (Fin.castAdd g₂ k)) = v₁ i (Fin.castAdd g₁ k) := fun i k ↦ by
    dsimp only [v]; rw [Fin.addCases_left, Fin.addCases_left]
  have hv_cast₂ : ∀ i (k : Fin g₂),
      v i (Fin.castAdd g (Fin.natAdd g₁ k)) = v₂ i (Fin.castAdd g₂ k) := fun i k ↦ by
    dsimp only [v]; rw [Fin.addCases_left, Fin.addCases_right]
  have hv_nat₁ : ∀ i (k : Fin g₁),
      v i (Fin.natAdd g (Fin.castAdd g₂ k)) = v₁ i (Fin.natAdd g₁ k) := fun i k ↦ by
    dsimp only [v]; rw [Fin.addCases_right, Fin.addCases_left]
  have hv_nat₂ : ∀ i (k : Fin g₂),
      v i (Fin.natAdd g (Fin.natAdd g₁ k)) = v₂ i (Fin.natAdd g₂ k) := fun i k ↦ by
    dsimp only [v]; rw [Fin.addCases_right, Fin.addCases_right]
  have hdot_split : ∀ (a b : Fin (g + g) → ℤ) (a₁ b₁ : Fin (g₁ + g₁) → ℤ)
      (a₂ b₂ : Fin (g₂ + g₂) → ℤ),
      (∀ k, a (Fin.castAdd g (Fin.castAdd g₂ k)) = a₁ (Fin.castAdd g₁ k)) →
      (∀ k, a (Fin.castAdd g (Fin.natAdd g₁ k)) = a₂ (Fin.castAdd g₂ k)) →
      (∀ k, a (Fin.natAdd g (Fin.castAdd g₂ k)) = a₁ (Fin.natAdd g₁ k)) →
      (∀ k, a (Fin.natAdd g (Fin.natAdd g₁ k)) = a₂ (Fin.natAdd g₂ k)) →
      (∀ k, b (Fin.castAdd g (Fin.castAdd g₂ k)) = b₁ (Fin.castAdd g₁ k)) →
      (∀ k, b (Fin.castAdd g (Fin.natAdd g₁ k)) = b₂ (Fin.castAdd g₂ k)) →
      (∀ k, b (Fin.natAdd g (Fin.castAdd g₂ k)) = b₁ (Fin.natAdd g₁ k)) →
      (∀ k, b (Fin.natAdd g (Fin.natAdd g₁ k)) = b₂ (Fin.natAdd g₂ k)) →
      a ⬝ᵥ b = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := by
    intro a b a₁ b₁ a₂ b₂ ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
    have hinl : ∀ (m n : ℕ) (k : Fin m),
        (finSumFinEquiv (Sum.inl k) : Fin (m + n)) = Fin.castAdd n k := fun _ _ _ ↦ rfl
    have hinr : ∀ (m n : ℕ) (k : Fin n),
        (finSumFinEquiv (Sum.inr k) : Fin (m + n)) = Fin.natAdd m k := by
      intro m n k; ext; simp
    rw [dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hL : ∑ l : Fin g, a (finSumFinEquiv (Sum.inl l)) * b (finSumFinEquiv (Sum.inl l)) =
        (∑ k : Fin g₁, a₁ (Fin.castAdd g₁ k) * b₁ (Fin.castAdd g₁ k)) +
          ∑ k : Fin g₂, a₂ (Fin.castAdd g₂ k) * b₂ (Fin.castAdd g₂ k) := by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k _ ↦ by
          rw [hinl g g, hinl g₁ g₂, ha1 k, hb1 k])
        (Finset.sum_congr rfl fun k _ ↦ by
          rw [hinl g g, hinr g₁ g₂, ha2 k, hb2 k])
    have hR : ∑ l : Fin g, a (finSumFinEquiv (Sum.inr l)) * b (finSumFinEquiv (Sum.inr l)) =
        (∑ k : Fin g₁, a₁ (Fin.natAdd g₁ k) * b₁ (Fin.natAdd g₁ k)) +
          ∑ k : Fin g₂, a₂ (Fin.natAdd g₂ k) * b₂ (Fin.natAdd g₂ k) := by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k _ ↦ by
          rw [hinr g g, hinl g₁ g₂, ha3 k, hb3 k])
        (Finset.sum_congr rfl fun k _ ↦ by
          rw [hinr g g, hinr g₁ g₂, ha4 k, hb4 k])
    have h1 : a₁ ⬝ᵥ b₁ =
        (∑ k : Fin g₁, a₁ (Fin.castAdd g₁ k) * b₁ (Fin.castAdd g₁ k)) +
          ∑ k : Fin g₁, a₁ (Fin.natAdd g₁ k) * b₁ (Fin.natAdd g₁ k) := by
      rw [dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k _ ↦ by rw [hinl])
        (Finset.sum_congr rfl fun k _ ↦ by rw [hinr])
    have h2 : a₂ ⬝ᵥ b₂ =
        (∑ k : Fin g₂, a₂ (Fin.castAdd g₂ k) * b₂ (Fin.castAdd g₂ k)) +
          ∑ k : Fin g₂, a₂ (Fin.natAdd g₂ k) * b₂ (Fin.natAdd g₂ k) := by
      rw [dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k _ ↦ by rw [hinl])
        (Finset.sum_congr rfl fun k _ ↦ by rw [hinr])
    rw [hL, hR, h1, h2]
    ring
  refine realizableOnGenus_of_vectors hg (m₁ + m₂) v (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · rcases hv₁ i with h01 | hprim1
    · rcases hv₂ i with h02 | hprim2
      · left
        ext p
        refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) p <;>
          refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) l
        · rw [hv_cast₁, h01]; rfl
        · rw [hv_cast₂, h02]; rfl
        · rw [hv_nat₁, h01]; rfl
        · rw [hv_nat₂, h02]; rfl
      · right
        rw [isPrimitiveVec_def] at hprim2 ⊢
        rcases hprim2 with ⟨w₂, hw₂⟩
        let w : Fin (g + g) → ℤ := fun p ↦
          Fin.addCases
            (fun l ↦ Fin.addCases (fun _ ↦ (0 : ℤ)) (fun k ↦ w₂ (Fin.castAdd g₂ k)) l)
            (fun l ↦ Fin.addCases (fun _ ↦ (0 : ℤ)) (fun k ↦ w₂ (Fin.natAdd g₂ k)) l) p
        refine ⟨w, ?_⟩
        rw [hdot_split (v i) w 0 0 (v₂ i) w₂
          (fun k ↦ by rw [hv_cast₁, h01]) (hv_cast₂ i)
          (fun k ↦ by rw [hv_nat₁, h01]) (hv_nat₂ i)
          (fun k ↦ by dsimp only [w]; rw [Fin.addCases_left, Fin.addCases_left]; rfl)
          (fun k ↦ by dsimp only [w]; rw [Fin.addCases_left, Fin.addCases_right])
          (fun k ↦ by dsimp only [w]; rw [Fin.addCases_right, Fin.addCases_left]; rfl)
          (fun k ↦ by dsimp only [w]; rw [Fin.addCases_right, Fin.addCases_right]),
          zero_dotProduct, zero_add]
        exact hw₂
    · right
      rw [isPrimitiveVec_def] at hprim1 ⊢
      rcases hprim1 with ⟨w₁, hw₁⟩
      let w : Fin (g + g) → ℤ := fun p ↦
        Fin.addCases
          (fun l ↦ Fin.addCases (fun k ↦ w₁ (Fin.castAdd g₁ k)) (fun _ ↦ (0 : ℤ)) l)
          (fun l ↦ Fin.addCases (fun k ↦ w₁ (Fin.natAdd g₁ k)) (fun _ ↦ (0 : ℤ)) l) p
      refine ⟨w, ?_⟩
      rw [hdot_split (v i) w (v₁ i) w₁ (v₂ i) 0
        (hv_cast₁ i) (hv_cast₂ i) (hv_nat₁ i) (hv_nat₂ i)
        (fun k ↦ by dsimp only [w]; rw [Fin.addCases_left, Fin.addCases_left])
        (fun k ↦ by dsimp only [w]; rw [Fin.addCases_left, Fin.addCases_right]; rfl)
        (fun k ↦ by dsimp only [w]; rw [Fin.addCases_right, Fin.addCases_left])
        (fun k ↦ by dsimp only [w]; rw [Fin.addCases_right, Fin.addCases_right]; rfl),
        dotProduct_zero, add_zero]
      exact hw₁
  · have hinl : ∀ (m n : ℕ) (k : Fin m),
        (finSumFinEquiv (Sum.inl k) : Fin (m + n)) = Fin.castAdd n k := fun _ _ _ ↦ rfl
    have hinr : ∀ (m n : ℕ) (k : Fin n),
        (finSumFinEquiv (Sum.inr k) : Fin (m + n)) = Fin.natAdd m k := by
      intro m n k; ext; simp
    rw [dotProduct_jFin_mulVec, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hsum₁ : ∑ k : Fin g₁, (v i (Fin.natAdd g (finSumFinEquiv (Sum.inl k))) *
          v j (Fin.castAdd g (finSumFinEquiv (Sum.inl k))) -
          v i (Fin.castAdd g (finSumFinEquiv (Sum.inl k))) *
          v j (Fin.natAdd g (finSumFinEquiv (Sum.inl k)))) = m₁ i j := by
      rw [← hm₁ i j hij, dotProduct_jFin_mulVec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hinl g₁ g₂, hv_nat₁, hv_cast₁, hv_cast₁, hv_nat₁]
    have hsum₂ : ∑ k : Fin g₂, (v i (Fin.natAdd g (finSumFinEquiv (Sum.inr k))) *
          v j (Fin.castAdd g (finSumFinEquiv (Sum.inr k))) -
          v i (Fin.castAdd g (finSumFinEquiv (Sum.inr k))) *
          v j (Fin.natAdd g (finSumFinEquiv (Sum.inr k)))) = m₂ i j := by
      rw [← hm₂ i j hij, dotProduct_jFin_mulVec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hinr g₁ g₂, hv_nat₂, hv_cast₂, hv_cast₂, hv_nat₂]
    change (∑ k : Fin g₁, _) + (∑ k : Fin g₂, _) = m₁ i j + m₂ i j
    rw [hsum₁, hsum₂]

/-- Connected-sum additivity on tori: if `m₁` and `m₂` are realizable on a torus (`g = 1`),
then `m₁ + m₂` is realizable on a closed oriented surface of genus `2`. -/
theorem realizableOnTorus_add {N : ℕ} {m₁ m₂ : NScheme N} (hm₁ : RealizableOnTorus m₁)
    (hm₂ : RealizableOnTorus m₂) : RealizableOnGenus 2 (m₁ + m₂) := by
  obtain ⟨u₁, hu₁, hdet₁⟩ := exists_vectors_of_realizableOnTorus hm₁
  obtain ⟨u₂, hu₂, hdet₂⟩ := exists_vectors_of_realizableOnTorus hm₂
  let liftVec : (Fin N → Fin 2 → ℤ) → (Fin N → Fin (1 + 1) → ℤ) :=
    fun u i p ↦ ![u i 1, u i 0] p
  have hprim : ∀ u (h : ∀ i, u i = 0 ∨ IsPrimitiveVec (u i)),
      ∀ i, liftVec u i = 0 ∨ IsPrimitiveVec (liftVec u i) := by
    intro u h i
    rcases h i with h0 | hprim
    · left; ext p; fin_cases p <;> simp [liftVec, h0]
    · right
      rw [isPrimitiveVec_def] at hprim ⊢
      rcases hprim with ⟨w, hw⟩
      refine ⟨![w 1, w 0], ?_⟩
      rw [dotProduct, Fin.sum_univ_two] at hw ⊢
      simp only [liftVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have hdet_eq : ∀ u (m : NScheme N), (∀ i j, i < j → u i 0 * u j 1 - u i 1 * u j 0 = m i j) →
      ∀ i j, i < j → liftVec u i ⬝ᵥ (JFin 1 ℤ *ᵥ liftVec u j) = m i j := by
    intro u m hm i j hij
    rw [dotProduct_jFin_mulVec, Fin.sum_univ_one]
    change u i 0 * u j 1 - u i 1 * u j 0 = m i j
    exact hm i j hij
  exact realizableOnGenus_add_of_vectors le_rfl le_rfl (liftVec u₁) (hprim u₁ hu₁)
    (hdet_eq u₁ m₁ hdet₁) (liftVec u₂) (hprim u₂ hu₂) (hdet_eq u₂ m₂ hdet₂)

end Papers.arxiv_2508_16323
