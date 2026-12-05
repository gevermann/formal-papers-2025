module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weronika Buczyńska, Jarosław Buczyński,
   Maciej Gałązka, "Grassmann cactus variety and socle dimension", arXiv:2507.21586,
   https://arxiv.org/abs/2507.21586, DOI: https://doi.org/10.4064/ba250729-24-8. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.Limits
public import Papers.arxiv_2507_21586.FiniteSchemeHilb
public import TauCeti.AlgebraicGeometry.Grassmannian.Basic

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.AlgebraicGeometry.Grassmannian.Points
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.RingTheory.Grassmannian.Chart.Transition

/-!
# Finite-Scheme Local Decomposition and Affine Chart Linear Evaluation

This module provides the finite-scheme decomposition and projective-space chart evaluation bridges
used in the proof of Lemma 3.2 and Theorem 1.1 of Buczyńska--Buczyński--Gałązka,
*Grassmann cactus variety and socle dimension* (`arXiv:2507.21586`):

1. **Finite-scheme local decomposition**: any finite `f : R ⟶ Spec 𝕜` is Artinian with finite
   underlying space (`isArtinianScheme_of_isFinite`, `finite_carrier_of_isFinite`), satisfies
   `Γ(R, ⊤) ≃ₐ[𝕜] ∀ x : R, 𝒪_{R, x}` (`finiteSchemeGlobalAlgEquiv`),
   `deg R = ∑ x : R, dim_𝕜 𝒪_{R, x}` (`schemeDegree_eq_sum_stalks`),
   `R ≅ ∐ x : R, Spec 𝒪_{R, x}` (`finiteSchemeIsoCoprodStalks`), and `hasSocleDimLE_specMap_pi`.
2. **Affine chart covering and linear evaluation**: over an infinite field `𝕜`, any finite closed
   subscheme `V(I) ⊂ ℙ V` lies in a standard affine chart `chartι 𝕜 (fun _ ↦ ψ)`
   (`exists_nonvanishing_functional_of_finite`), giving `evalLinearOfChart I ψ hcov`, the ideal
   subscheme correspondence `subschemeOfIdeal`, and the linear-span pullback formula
   `vanishingLinearForms_of_quotient_eq_comap`.

## Main declarations

* `Papers.arxiv_2507_21586.isArtinianScheme_of_isFinite`,
  `Papers.arxiv_2507_21586.finite_carrier_of_isFinite`,
  `Papers.arxiv_2507_21586.finiteSchemeGlobalAlgEquiv`,
  `Papers.arxiv_2507_21586.schemeDegree_eq_sum_stalks`,
  `Papers.arxiv_2507_21586.finiteSchemeIsoCoprodStalks`,
  `Papers.arxiv_2507_21586.hasSocleDimLE_specMap_pi`
* `Papers.arxiv_2507_21586.exists_nonvanishing_functional_of_finite`,
  `Papers.arxiv_2507_21586.evalLinearOfChart`,
  `Papers.arxiv_2507_21586.subschemeOfIdeal`,
  `Papers.arxiv_2507_21586.vanishingLinearForms_of_quotient_eq_comap`

## Source correspondence

* Section 1 & 3 finite-scheme stalk decomposition and affine-chart evaluation prerequisites
  underlying the proofs of Lemma 3.2 and Theorem 1.1.

## Formalization Notes

None.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian
  Scheme.IdealSheafData

namespace Papers.arxiv_2507_21586

/-! ### Private affine-scheme helpers -/

section Helpers

private theorem isoSpec_inv_appTop (X : Scheme.{u}) [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
  have hcomp := congrArg Scheme.Hom.appTop X.isoSpec.inv_hom_id
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at hcomp
  change X.toSpecΓ.appTop ≫ X.isoSpec.inv.appTop = 𝟙 _ at hcomp
  rw [Scheme.toSpecΓ_appTop] at hcomp
  rw [← Category.id_comp X.isoSpec.inv.appTop, ← Iso.inv_hom_id (Scheme.ΓSpecIso Γ(X, ⊤)),
    Category.assoc, hcomp, Category.comp_id]

private theorem specMap_eq_of_appTop {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) (φ : R ⟶ S)
    (h : (Scheme.ΓSpecIso R).inv ≫ f.appTop = φ ≫ (Scheme.ΓSpecIso S).inv) : f = Spec.map φ := by
  have hpre : Spec.map (Scheme.Spec.preimage f).unop = f := Scheme.Spec.map_preimage f
  rw [← hpre]; congr 1
  have hnat := (Scheme.ΓSpecIso_inv_naturality (Scheme.Spec.preimage f).unop).symm
  rw [hpre] at hnat; exact (cancel_mono (Scheme.ΓSpecIso S).inv).1 (hnat.symm.trans h)

end Helpers

/-! ### 1. Finite-scheme local decomposition -/

section FiniteSchemeLocalDecomp

variable (𝕜 : Type u) [Field 𝕜]

/-- Any scheme finite over `Spec 𝕜` is an Artinian scheme. -/
theorem isArtinianScheme_of_isFinite {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) [IsFinite f] :
    IsArtinianScheme R := by
  have : IsAffine R := isAffine_of_isAffineHom f
  have : IsArtinianRing Γ(R, ⊤) := by
    let := schemeGlobalAlgebra 𝕜 f; have := finite_globalSections_of_isFinite 𝕜 f
    exact IsArtinianRing.of_finite 𝕜 Γ(R, ⊤)
  have : IsArtinianScheme (Spec Γ(R, ⊤)) := Scheme.isArtinianScheme_Spec.2 inferInstance
  have : IsLocallyArtinian R := IsLocallyArtinian.of_isImmersion R.isoSpec.hom
  have : CompactSpace R := R.isoSpec.hom.homeomorph.symm.compactSpace
  exact ⟨⟩

/-- Any scheme finite over `Spec 𝕜` has finite underlying topological space. -/
theorem finite_carrier_of_isFinite {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) [IsFinite f] :
    Finite R :=
  have := isArtinianScheme_of_isFinite 𝕜 f; IsArtinianScheme.finite

private theorem germ_top_eq_localization_stalkMap {R : Scheme.{u}} [IsAffine R] (x : R)
    (p : PrimeSpectrum Γ(R, ⊤)) (hp : R.isoSpec.hom x = p) :
    R.presheaf.germ ⊤ x trivial =
      CommRingCat.ofHom (algebraMap Γ(R, ⊤) (Localization.AtPrime p.asIdeal)) ≫
        (Spec.stalkIso Γ(R, ⊤) p).inv ≫ eqToHom (by rw [hp]) ≫ R.isoSpec.hom.stalkMap x := by
  subst hp
  rw [eqToHom_refl, Category.id_comp, ← Category.assoc,
    Spec.algebraMap_stalkIso_inv (R := Γ(R, ⊤)) (R.isoSpec.hom x), Category.assoc]
  have hgerm : (Spec Γ(R, ⊤)).presheaf.germ ⊤ (R.isoSpec.hom x) trivial ≫ R.isoSpec.hom.stalkMap x =
      R.isoSpec.hom.appTop ≫ R.presheaf.germ ⊤ x trivial := by
    simpa [Scheme.Hom.appTop] using R.isoSpec.hom.germ_stalkMap ⊤ x trivial
  rw [hgerm, ← Category.assoc]
  have htop : (Scheme.ΓSpecIso Γ(R, ⊤)).inv ≫ R.isoSpec.hom.appTop = 𝟙 Γ(R, ⊤) := by
    change (Scheme.ΓSpecIso Γ(R, ⊤)).inv ≫ R.toSpecΓ.appTop = 𝟙 Γ(R, ⊤)
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
  rw [htop]; exact (Category.id_comp _).symm

private noncomputable def finiteSchemeGlobalRingEquiv {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜))
    [IsFinite f] : Γ(R, ⊤) ≃+* ∀ x : R, R.presheaf.stalk x := by
  have : IsAffine R := isAffine_of_isAffineHom f
  have : IsArtinianRing Γ(R, ⊤) := by
    let := schemeGlobalAlgebra 𝕜 f; have := finite_globalSections_of_isFinite 𝕜 f
    exact IsArtinianRing.of_finite 𝕜 Γ(R, ⊤)
  let eHomeo : R ≃ PrimeSpectrum Γ(R, ⊤) := R.isoSpec.hom.homeomorph.toEquiv
  let eStalk (x : R) : Localization.AtPrime (eHomeo x).asIdeal ≃+* R.presheaf.stalk x :=
    ((Spec.stalkIso Γ(R, ⊤) (eHomeo x)).symm ≪≫
      @asIso _ _ _ _ (R.isoSpec.hom.stalkMap x)
        (((AlgebraicGeometry.isIso_iff_isIso_stalkMap R.isoSpec.hom).1 inferInstance).2 x)
      ).commRingCatIsoToRingEquiv
  exact ((PrimeSpectrum.toPiLocalizationEquiv Γ(R, ⊤)).toRingEquiv.trans
    (RingEquiv.piCongrLeft' (fun p : PrimeSpectrum Γ(R, ⊤) ↦ Localization.AtPrime p.asIdeal)
      eHomeo.symm)).trans (RingEquiv.piCongrRight eStalk)

private theorem finiteSchemeGlobalRingEquiv_apply {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜))
    [IsFinite f] (a : Γ(R, ⊤)) (x : R) :
    finiteSchemeGlobalRingEquiv 𝕜 f a x = (R.presheaf.germ ⊤ x trivial).hom a := by
  have : IsAffine R := isAffine_of_isAffineHom f
  have h := congrArg (fun g : Γ(R, ⊤) ⟶ R.presheaf.stalk x ↦ g.hom a)
    (germ_top_eq_localization_stalkMap x (R.isoSpec.hom x) rfl)
  simp only [eqToHom_refl, Category.id_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply] at h
  rw [h]; rfl

/-- For a finite `𝕜`-scheme `f : R ⟶ Spec 𝕜`, global sections decompose as a `𝕜`-algebra
isomorphism `Γ(R, ⊤) ≃ₐ[𝕜] ∀ x : R, 𝒪_{R, x}` given in each coordinate by the germ map. -/
noncomputable def finiteSchemeGlobalAlgEquiv {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜))
    [IsFinite f] :
    let := schemeGlobalAlgebra 𝕜 f
    let := fun x : R ↦ schemeStalkAlgebra 𝕜 f x
    Γ(R, ⊤) ≃ₐ[𝕜] ∀ x : R, R.presheaf.stalk x := by
  let := schemeGlobalAlgebra 𝕜 f; let := fun x : R ↦ schemeStalkAlgebra 𝕜 f x
  exact
    { finiteSchemeGlobalRingEquiv 𝕜 f with
      commutes' := fun c ↦ funext fun x ↦ by
        change finiteSchemeGlobalRingEquiv 𝕜 f (algebraMap 𝕜 Γ(R, ⊤) c) x = _
        rw [finiteSchemeGlobalRingEquiv_apply]
        rfl }

/-- In each coordinate `x : R`, `finiteSchemeGlobalAlgEquiv 𝕜 f` is the germ map
`Γ(R, ⊤) → 𝒪_{R, x}`. -/
@[simp]
theorem finiteSchemeGlobalAlgEquiv_apply {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) [IsFinite f]
    (a : Γ(R, ⊤)) (x : R) :
    finiteSchemeGlobalAlgEquiv 𝕜 f a x = (R.presheaf.germ ⊤ x trivial).hom a :=
  finiteSchemeGlobalRingEquiv_apply 𝕜 f a x

/-- Every stalk of a finite `𝕜`-scheme `f : R ⟶ Spec 𝕜` is finite-dimensional over `𝕜`. -/
theorem finite_stalk_of_isFinite {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) [IsFinite f] (x : R) :
    @Module.Finite 𝕜 (R.presheaf.stalk x) _ _ (schemeStalkAlgebra 𝕜 f x).toModule := by
  let := schemeGlobalAlgebra 𝕜 f; let := fun y : R ↦ schemeStalkAlgebra 𝕜 f y
  have := finite_globalSections_of_isFinite 𝕜 f
  let e := finiteSchemeGlobalAlgEquiv 𝕜 f
  exact Module.Finite.of_surjective ((LinearMap.proj x).comp e.toLinearMap)
    ((Function.surjective_eval x).comp e.surjective)

/-- The degree of a finite `𝕜`-scheme equals the sum of the `𝕜`-dimensions of its stalks. -/
theorem schemeDegree_eq_sum_stalks {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜)) [IsFinite f]
    [Fintype R] :
    schemeDegree 𝕜 f =
      ∑ x : R, @Module.finrank 𝕜 (R.presheaf.stalk x) _ _ (schemeStalkAlgebra 𝕜 f x).toModule := by
  rw [schemeDegree_def]
  let := schemeGlobalAlgebra 𝕜 f; let := fun x : R ↦ schemeStalkAlgebra 𝕜 f x
  have : Module.Finite 𝕜 Γ(R, ⊤) := finite_globalSections_of_isFinite 𝕜 f
  have : ∀ x : R, Module.Finite 𝕜 (R.presheaf.stalk x) := finite_stalk_of_isFinite 𝕜 f
  rw [(finiteSchemeGlobalAlgEquiv 𝕜 f).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype 𝕜]

/-- Every finite `𝕜`-scheme `R` decomposes canonically as the finite coproduct of the spectra of
its local stalks `R ≅ ∐ x : R, Spec 𝒪_{R, x}`. -/
noncomputable def finiteSchemeIsoCoprodStalks {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜))
    [IsFinite f] :
    R ≅ ∐ fun x : R ↦ Spec (R.presheaf.stalk x) := by
  have : IsAffine R := isAffine_of_isAffineHom f
  have : Finite R := finite_carrier_of_isFinite 𝕜 f
  exact R.isoSpec ≪≫
    (Scheme.Spec.mapIso (finiteSchemeGlobalRingEquiv 𝕜 f).toCommRingCatIso.op).symm ≪≫
    (asIso (AlgebraicGeometry.sigmaSpec (fun x : R ↦ R.presheaf.stalk x))).symm

/-- `finiteSchemeIsoCoprodStalks` commutes with the structure morphisms to `Spec 𝕜`. -/
@[reassoc (attr := simp)]
theorem finiteSchemeIsoCoprodStalks_inv_comp {R : Scheme.{u}} (f : R ⟶ Spec (.of 𝕜))
    [IsFinite f] :
    (finiteSchemeIsoCoprodStalks 𝕜 f).inv ≫ f =
      Sigma.desc (fun x : R ↦
        Spec.map (CommRingCat.ofHom (@algebraMap 𝕜 (R.presheaf.stalk x) _ _
          (schemeStalkAlgebra 𝕜 f x)))) := by
  have : IsAffine R := isAffine_of_isAffineHom f
  have : Finite R := finite_carrier_of_isFinite 𝕜 f
  let := schemeGlobalAlgebra 𝕜 f; let := fun x : R ↦ schemeStalkAlgebra 𝕜 f x
  refine Sigma.hom_ext _ _ fun x ↦ ?_
  rw [Sigma.ι_comp_desc]
  simp only [finiteSchemeIsoCoprodStalks, Iso.trans_inv, Iso.symm_inv, asIso_hom,
    Functor.mapIso_hom, Category.assoc, AlgebraicGeometry.ι_sigmaSpec_assoc]
  have hf_spec : R.isoSpec.inv ≫ f =
      Spec.map (CommRingCat.ofHom (@algebraMap 𝕜 Γ(R, ⊤) _ _ (schemeGlobalAlgebra 𝕜 f))) :=
    specMap_eq_of_appTop (R.isoSpec.inv ≫ f) _ (by
      rw [Scheme.Hom.comp_appTop, isoSpec_inv_appTop, ← Category.assoc]; rfl)
  change Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i ↦ R.presheaf.stalk i) x)) ≫
      Spec.map (finiteSchemeGlobalRingEquiv 𝕜 f).toCommRingCatIso.hom ≫
      R.isoSpec.inv ≫ f = _
  rw [hf_spec, ← Spec.map_comp, ← Spec.map_comp]
  congr 1; ext c
  change (finiteSchemeGlobalRingEquiv 𝕜 f)
    (@algebraMap 𝕜 Γ(R, ⊤) _ _ (schemeGlobalAlgebra 𝕜 f) c) x = _
  rw [finiteSchemeGlobalRingEquiv_apply]
  rfl

/-- For a finite product of finite local `𝕜`-algebras `∀ i, A i`, `Spec (∀ i, A i)` has socle
dimension at most `l` if and only if every local factor `A i` has `localSocleDim 𝕜 (A i) ≤ l`. -/
theorem hasSocleDimLE_specMap_pi {ι : Type u} [Finite ι] (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra 𝕜 (A i)] [∀ i, Module.Finite 𝕜 (A i)]
    [∀ i, IsLocalRing (A i)] (l : ℕ) :
    HasSocleDimLE 𝕜 (Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (∀ i, A i)))) l ↔
      ∀ i, localSocleDim 𝕜 (A i) ≤ l := by
  let := Fintype.ofFinite ι
  let fPi := Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (∀ i, A i)))
  let u (i : ι) := Spec.map (CommRingCat.ofHom (Pi.evalRingHom A i))
  have hu_comp : ∀ i, u i ≫ fPi = Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (A i))) := fun i ↦ by
    dsimp only [u, fPi]; rw [← Spec.map_comp]; rfl
  have hu_stalk : ∀ (i : ι) (x : Spec (.of (A i))),
      @localSocleDim 𝕜 _ ((Spec (.of (∀ j, A j))).presheaf.stalk (u i x)) _
          (schemeStalkAlgebra 𝕜 fPi (u i x)) _ =
        @localSocleDim 𝕜 _ ((Spec (.of (A i))).presheaf.stalk x) _
          (schemeStalkAlgebra 𝕜 (Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (A i)))) x) _ :=
    fun i x ↦ by
      let := schemeStalkAlgebra 𝕜 fPi (u i x)
      let := schemeStalkAlgebra 𝕜 (Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (A i)))) x
      refine localSocleDim_eq_of_algEquiv 𝕜
        { (asIso ((u i).stalkMap x)).commRingCatIsoToRingEquiv with
          commutes' := fun c ↦ by
            have hgerm : (Spec (.of (∀ j, A j))).presheaf.germ ⊤ (u i x) trivial ≫
                (u i).stalkMap x =
                (u i).appTop ≫ (Spec (.of (A i))).presheaf.germ ⊤ x trivial := by
              simpa [Scheme.Hom.appTop] using (u i).germ_stalkMap ⊤ x trivial
            have h1 := congrArg (fun g : Γ(Spec (.of (∀ j, A j)), ⊤) ⟶
                (Spec (.of (A i))).presheaf.stalk x ↦
              g.hom (fPi.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))) hgerm
            have h2 : (u i).appTop.hom (fPi.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c)) =
                (Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (A i)))).appTop.hom
                  ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c) := by
              rw [← hu_comp i, Scheme.Hom.comp_appTop]; rfl
            change ((u i).stalkMap x).hom (((Spec (.of (∀ j, A j))).presheaf.germ ⊤ (u i x)
                trivial).hom (fPi.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))) =
              ((Spec (.of (A i))).presheaf.germ ⊤ x trivial).hom
                ((Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (A i)))).appTop.hom
                  ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))
            simpa only [CommRingCat.hom_comp, RingHom.comp_apply, h2] using h1 }
  rw [hasSocleDimLE_iff]
  refine ⟨fun h i ↦ ?_, fun h z ↦ ?_⟩
  · rw [← hasSocleDimLE_specMap_local 𝕜 (A i) l, hasSocleDimLE_iff]
    intro x; rw [← hu_stalk i x]; exact h (u i x)
  · obtain ⟨p, hp⟩ := (AlgebraicGeometry.sigmaMk (fun i : ι ↦ Spec (.of (A i)))).surjective
      ((specPiIsoCoprod A).inv z)
    have huz : u p.1 p.2 = z := by
      have h1 : (Sigma.ι (fun i : ι ↦ Spec (.of (A i))) p.1 ≫ (specPiIsoCoprod A).hom) p.2 = z := by
        change (specPiIsoCoprod A).hom (Sigma.ι (fun i : ι ↦ Spec (.of (A i))) p.1 p.2) = z
        rw [← AlgebraicGeometry.sigmaMk_mk (f := fun i : ι ↦ Spec (.of (A i))) p.1 p.2, hp]
        exact congrArg (fun g : Spec (.of (∀ j, A j)) ⟶ Spec (.of (∀ j, A j)) ↦ g z)
          (specPiIsoCoprod A).inv_hom_id
      simpa [u] using h1
    rw [← huz]
    change @localSocleDim 𝕜 _ ((Spec (.of (∀ j, A j))).presheaf.stalk (u p.1 p.2)) _
      (schemeStalkAlgebra 𝕜 fPi (u p.1 p.2)) _ ≤ l
    rw [hu_stalk p.1 p.2]
    exact (hasSocleDimLE_iff _ _ _).1 ((hasSocleDimLE_specMap_local 𝕜 (A p.1) l).2 (h p.1)) p.2

end FiniteSchemeLocalDecomp

/-! ### 2. Affine chart covering, linear evaluation, and ideal subschemes of `ℙ V` -/

section AffineChartEval

variable {𝕜 : Type u} [Field 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V]

private theorem exists_notMem_finset_submodules_of_infinite [Infinite 𝕜] {W : Type*}
    [AddCommGroup W] [Module 𝕜 W] {κ : Type*} (s : Finset κ) (K : κ → Submodule 𝕜 W)
    (hK : ∀ i ∈ s, K i ≠ ⊤) : ∃ v : W, ∀ i ∈ s, v ∉ K i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert a t _ ih =>
    obtain ⟨v, hv⟩ := ih (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))
    by_cases hva : v ∉ K a
    · exact ⟨v, fun i hi ↦ (Finset.mem_insert.1 hi).elim (fun h ↦ h ▸ hva) (hv i)⟩
    · push Not at hva
      obtain ⟨w, hw⟩ : ∃ w : W, w ∉ K a := by
        by_contra hall; push Not at hall
        exact hK a (Finset.mem_insert_self a t) (eq_top_iff.2 fun x _ ↦ hall x)
      have hbad : ∀ i ∈ t, Set.Subsingleton {c : 𝕜 | v + c • w ∈ K i} := fun i hi c₁ hc₁ c₂ hc₂ ↦ by
        by_contra hne
        have hwKi : w ∈ K i := by
          have := (K i).smul_mem (c₁ - c₂)⁻¹
            (by simpa only [add_sub_add_left_eq_sub, ← sub_smul] using (K i).sub_mem hc₁ hc₂)
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
        exact hv i hi (by simpa using (K i).sub_mem hc₁ ((K i).smul_mem c₁ hwKi))
      obtain ⟨c, hc⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff
        ((Set.finite_singleton 0).union (t.finite_toSet.biUnion fun i hi ↦ (hbad i hi).finite)))
      have hc0 : c ≠ 0 := fun h0 ↦ hc.2 (Or.inl (Set.mem_singleton_iff.2 h0))
      refine ⟨v + c • w, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hit
      · intro hmem
        have := (K i).smul_mem c⁻¹ (by simpa using (K i).sub_mem hmem hva)
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this; exact hw this
      · exact fun hmem ↦ hc.2 (Or.inr (Set.mem_biUnion hit hmem))

private theorem exists_proper_subspace_chart_cover (z : projSpace 𝕜 V) :
    ∃ K : Submodule 𝕜 (Module.Dual 𝕜 V), K ≠ ⊤ ∧
      ∀ ψ : Module.Dual 𝕜 V, ψ ∉ K →
        z ∈ Set.range (Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ ψ)) := by
  obtain ⟨x, p, hp⟩ := Module.Grassmannian.chartι_jointly_surjective z
  let eval : Module.Dual 𝕜 V →ₗ[𝕜] ChartAlgebra 𝕜 x :=
    LinearMap.proj (0 : Fin 1) ∘ₗ ChartAlgebra.universalLinearMap 𝕜 x
  let K : Submodule 𝕜 (Module.Dual 𝕜 V) := (p.asIdeal.restrictScalars 𝕜).comap eval
  refine ⟨K, fun htop ↦ p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (by simpa [K, eval, ChartAlgebra.universalLinearMap_apply_self] using
      (htop.symm ▸ Submodule.mem_top : x 0 ∈ K))), fun ψ hψ ↦ ?_⟩
  let y : Fin 1 → Module.Dual 𝕜 V := fun _ ↦ ψ
  obtain ⟨q, hqp⟩ : p ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (ChartAlgebra 𝕜 x) (OverlapAlgebra 𝕜 x y))) := by
    rw [PrimeSpectrum.localization_away_comap_range
      (OverlapAlgebra 𝕜 x y) (ChartAlgebra.transitionDet 𝕜 x y),
      show ChartAlgebra.transitionDet 𝕜 x y = eval ψ by
        rw [ChartAlgebra.transitionDet_def, Matrix.det_fin_one]
        simp [ChartAlgebra.transitionMatrix_apply, eval, y]]
    exact hψ
  let fTrans : Spec (.of (OverlapAlgebra 𝕜 x y)) ⟶ Spec (.of (ChartAlgebra 𝕜 y)) :=
    Spec.map (CommRingCat.ofHom (Module.Grassmannian.transitionAlgEquiv 𝕜 x y :
      OverlapAlgebra 𝕜 y x →+* OverlapAlgebra 𝕜 x y)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra 𝕜 y) (OverlapAlgebra 𝕜 y x)))
  refine ⟨fTrans q, ?_⟩
  have htr := congrArg (fun g : Spec (.of (OverlapAlgebra 𝕜 x y)) ⟶ projSpace 𝕜 V ↦ g q)
    (Module.Grassmannian.transition_chartι x y)
  change chartι 𝕜 y (fTrans q) =
    chartι 𝕜 x (PrimeSpectrum.comap (algebraMap (ChartAlgebra 𝕜 x) (OverlapAlgebra 𝕜 x y)) q) at htr
  rw [htr, hqp, hp]

/-- **Affine chart covering of a finite subscheme of `ℙ V`**: over an infinite field `𝕜`, every
finite closed subscheme `V(I) ⊂ ℙ V` is contained in a single standard affine chart
`chartι 𝕜 (fun _ : Fin 1 ↦ ψ)` for some linear functional `ψ ∈ V^*`. -/
theorem exists_nonvanishing_functional_of_finite [Infinite 𝕜] (I : (projSpace 𝕜 V).IdealSheafData)
    [IsFinite (I.subschemeι ≫ projSpaceToSpec 𝕜 V)] :
    ∃ ψ : Module.Dual 𝕜 V,
      Set.range I.subschemeι ⊆
        Set.range (Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ ψ)) := by
  have : Finite I.subscheme := finite_carrier_of_isFinite 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  let := Fintype.ofFinite I.subscheme
  choose K hK_ne hK_cov using fun x : I.subscheme ↦
    exists_proper_subspace_chart_cover (I.subschemeι x)
  obtain ⟨ψ, hψ⟩ := exists_notMem_finset_submodules_of_infinite Finset.univ K (fun x _ ↦ hK_ne x)
  exact ⟨ψ, by rintro _ ⟨x, rfl⟩; exact hK_cov x ψ (hψ x (Finset.mem_univ x))⟩

/-- The `𝕜`-algebra homomorphism `ChartAlgebra 𝕜 (fun _ ↦ ψ) →ₐ[𝕜] Γ(V(I), ⊤)` obtained by
lifting `I.subschemeι` into the standard affine chart at `ψ`. -/
noncomputable def evalAlgHomOfChart (I : (projSpace 𝕜 V).IdealSheafData) (ψ : Module.Dual 𝕜 V)
    (hcov : Set.range I.subschemeι ⊆
      Set.range (Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ ψ))) :
    let := schemeGlobalAlgebra 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
    ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ ψ) →ₐ[𝕜] Γ(I.subscheme, ⊤) := by
  let := schemeGlobalAlgebra 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  let u : I.subscheme ⟶ Spec (.of (ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ ψ))) :=
    IsOpenImmersion.lift (Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ ψ)) I.subschemeι hcov
  have hu : u ≫ Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ ψ) = I.subschemeι :=
    IsOpenImmersion.lift_fac _ _ _
  exact
    { toRingHom := u.appTop.hom.comp
        (Scheme.ΓSpecIso (.of (ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ ψ)))).inv.hom
      commutes' := fun c ↦ by
        have h1 := congrArg (fun g : CommRingCat.of 𝕜 ⟶
            Γ(Spec (.of (ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ ψ))), ⊤) ↦ u.appTop.hom (g.hom c))
          (Scheme.ΓSpecIso_inv_naturality
            (CommRingCat.ofHom (algebraMap 𝕜 (ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ ψ)))))
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h1
        have h2 := congrArg (fun g : I.subscheme ⟶ Spec (.of 𝕜) ↦
          g.appTop.hom ((Scheme.ΓSpecIso (.of 𝕜)).inv.hom c))
          (show u ≫ Spec.map (CommRingCat.ofHom
                (algebraMap 𝕜 (ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ ψ)))) =
              I.subschemeι ≫ projSpaceToSpec 𝕜 V by
            rw [← Module.Grassmannian.chartι_toSpec, ← Category.assoc, hu])
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h2
        change u.appTop.hom ((Scheme.ΓSpecIso (.of (ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ ψ)))).inv.hom
          (algebraMap 𝕜 (ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ ψ)) c)) = _
        rw [h1, h2]; rfl }

/-- The `𝕜`-linear evaluation map `V^* →ₗ[𝕜] Γ(V(I), ⊤)` attached to an affine chart
`chartι 𝕜 (fun _ ↦ ψ)` containing `V(I)`. -/
noncomputable def evalLinearOfChart (I : (projSpace 𝕜 V).IdealSheafData) (ψ : Module.Dual 𝕜 V)
    (hcov : Set.range I.subschemeι ⊆
      Set.range (Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ ψ))) :
    @LinearMap 𝕜 𝕜 _ _ (RingHom.id 𝕜) (Module.Dual 𝕜 V) Γ(I.subscheme, ⊤) _ _ _
      (schemeGlobalAlgebra 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 V)).toModule := by
  let := schemeGlobalAlgebra 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  exact (evalAlgHomOfChart I ψ hcov).toLinearMap ∘ₗ
    LinearMap.proj (0 : Fin 1) ∘ₗ ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ ψ)

/-- Evaluation formula for `evalLinearOfChart`. -/
theorem evalLinearOfChart_apply (I : (projSpace 𝕜 V).IdealSheafData) (ψ : Module.Dual 𝕜 V)
    (hcov : Set.range I.subschemeι ⊆
      Set.range (Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ ψ)))
    (φ : Module.Dual 𝕜 V) :
    evalLinearOfChart I ψ hcov φ =
      evalAlgHomOfChart I ψ hcov (ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ ψ) φ 0) := by
  rfl

/-- `evalLinearOfChart I ψ hcov` sends the chart functional `ψ` to `1 ∈ Γ(V(I), ⊤)`. -/
@[simp]
theorem evalLinearOfChart_self (I : (projSpace 𝕜 V).IdealSheafData) (ψ : Module.Dual 𝕜 V)
    (hcov : Set.range I.subschemeι ⊆
      Set.range (Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ ψ))) :
    evalLinearOfChart I ψ hcov ψ = 1 := by
  rw [evalLinearOfChart_apply]
  have h0 : ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ ψ) ψ 0 = 1 := by
    simpa using congrFun (ChartAlgebra.universalLinearMap_apply_self 𝕜 (fun _ : Fin 1 ↦ ψ) 0) 0
  rw [h0, map_one]

section IdealSubscheme

variable (I : (projSpace 𝕜 V).IdealSheafData) [IsFinite (I.subschemeι ≫ projSpaceToSpec 𝕜 V)]

/-- The closed immersion `Spec (Γ(V(I), ⊤) ⧸ J) ⟶ V(I)` induced by an ideal `J ⊆ Γ(V(I), ⊤)`. -/
noncomputable def quotientToSubscheme (J : Ideal Γ(I.subscheme, ⊤)) :
    Spec (.of (Γ(I.subscheme, ⊤) ⧸ J)) ⟶ I.subscheme :=
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ I.subscheme.isoSpec.inv

/-- `quotientToSubscheme I J` is a closed immersion. -/
instance isClosedImmersion_quotientToSubscheme (J : Ideal Γ(I.subscheme, ⊤)) :
    IsClosedImmersion (quotientToSubscheme I J) := by
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  unfold quotientToSubscheme; infer_instance

private theorem quotientToSubscheme_appTop (J : Ideal Γ(I.subscheme, ⊤)) :
    (quotientToSubscheme I J).appTop =
      CommRingCat.ofHom (Ideal.Quotient.mk J) ≫
        (Scheme.ΓSpecIso (.of (Γ(I.subscheme, ⊤) ⧸ J))).inv := by
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  dsimp only [quotientToSubscheme]; rw [Scheme.Hom.comp_appTop, isoSpec_inv_appTop]
  exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk J))).symm

private theorem ker_quotientToSubscheme (J : Ideal Γ(I.subscheme, ⊤)) :
    (quotientToSubscheme I J).ker = ofIdealTop J := by
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ofIdealTop_ideal]
  simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
  have hinj :=
    (Scheme.ΓSpecIso (.of (Γ(I.subscheme, ⊤) ⧸ J))).symm.commRingCatIsoToRingEquiv.injective
  change RingHom.ker (quotientToSubscheme I J).appTop.hom = J
  rw [quotientToSubscheme_appTop, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  exact (RingHom.ker_comp_of_injective (Ideal.Quotient.mk J) hinj).trans (Ideal.mk_ker)

/-- The closed subscheme of `ℙ V` cut out inside a finite closed subscheme `V(I) ⊂ ℙ V` by an
ideal `J ⊆ Γ(V(I), ⊤)`. -/
noncomputable def subschemeOfIdeal (J : Ideal Γ(I.subscheme, ⊤)) :
    (projSpace 𝕜 V).IdealSheafData :=
  (quotientToSubscheme I J ≫ I.subschemeι).ker

/-- Canonical isomorphism `Spec (Γ(V(I), ⊤) ⧸ J) ≅ (subschemeOfIdeal I J).subscheme`. -/
noncomputable def subschemeOfIdealIso (J : Ideal Γ(I.subscheme, ⊤)) :
    Spec (.of (Γ(I.subscheme, ⊤) ⧸ J)) ≅ (subschemeOfIdeal I J).subscheme := by
  have hker : (subschemeOfIdeal I J).subschemeι.ker =
      (quotientToSubscheme I J ≫ I.subschemeι).ker := ker_subschemeι _
  have : IsIso (IsClosedImmersion.lift (subschemeOfIdeal I J).subschemeι
      (quotientToSubscheme I J ≫ I.subschemeι) hker.le) :=
    IsClosedImmersion.isIso_lift _ _ hker
  exact asIso (IsClosedImmersion.lift (subschemeOfIdeal I J).subschemeι
    (quotientToSubscheme I J ≫ I.subschemeι) hker.le)

/-- `subschemeOfIdealIso` commutes with the closed immersions into `ℙ V`. -/
@[reassoc (attr := simp)]
theorem subschemeOfIdealIso_hom_subschemeι (J : Ideal Γ(I.subscheme, ⊤)) :
    (subschemeOfIdealIso I J).hom ≫ (subschemeOfIdeal I J).subschemeι =
      quotientToSubscheme I J ≫ I.subschemeι :=
  IsClosedImmersion.lift_fac _ _ _

/-- `subschemeOfIdeal I J` is a closed subscheme of `V(I)` (`I ≤ subschemeOfIdeal I J`). -/
theorem le_subschemeOfIdeal (J : Ideal Γ(I.subscheme, ⊤)) : I ≤ subschemeOfIdeal I J :=
  (Scheme.IdealSheafData.ker_subschemeι I).symm.le.trans
    (Scheme.Hom.le_ker_comp (quotientToSubscheme I J) I.subschemeι)

/-- Pulling `subschemeOfIdeal I J` back along `I.subschemeι` recovers `ofIdealTop J`. -/
@[simp]
theorem comap_subschemeOfIdeal (J : Ideal Γ(I.subscheme, ⊤)) :
    (subschemeOfIdeal I J).comap I.subschemeι = ofIdealTop J := by
  rw [subschemeOfIdeal, Scheme.Hom.comap_ker_comp_of_isClosedImmersion, ker_quotientToSubscheme]

/-- `subschemeOfIdeal I` reflects and preserves order:
`subschemeOfIdeal I J₁ ≤ subschemeOfIdeal I J₂ ↔ J₁ ≤ J₂`. -/
theorem subschemeOfIdeal_le_iff {J₁ J₂ : Ideal Γ(I.subscheme, ⊤)} :
    subschemeOfIdeal I J₁ ≤ subschemeOfIdeal I J₂ ↔ J₁ ≤ J₂ := by
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := Scheme.IdealSheafData.comap_mono I.subschemeι h
    dsimp only at hc; rw [comap_subschemeOfIdeal, comap_subschemeOfIdeal] at hc
    exact (map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := I.subscheme)).symm).1 hc
  · have hfac : quotientToSubscheme I J₂ =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h)) ≫ quotientToSubscheme I J₁ := by
      dsimp only [quotientToSubscheme]; rw [← Category.assoc, ← Spec.map_comp]; rfl
    rw [subschemeOfIdeal, subschemeOfIdeal, hfac, Category.assoc]
    exact Scheme.Hom.le_ker_comp _ _

/-- `subschemeOfIdeal I` is strictly monotone in `J`. -/
theorem subschemeOfIdeal_strictMono : StrictMono (subschemeOfIdeal I) :=
  fun _ _ h ↦ ((subschemeOfIdeal_le_iff I).2 h.le).lt_of_not_ge fun hle ↦
    h.not_ge ((subschemeOfIdeal_le_iff I).1 hle)

/-- `subschemeOfIdeal I` is injective in `J`. -/
theorem subschemeOfIdeal_injective : Function.Injective (subschemeOfIdeal I) :=
  fun _ _ h ↦ le_antisymm ((subschemeOfIdeal_le_iff I).1 h.le) ((subschemeOfIdeal_le_iff I).1 h.ge)

/-- `subschemeOfIdeal I` preserves binary infima (scheme-theoretic unions). -/
@[simp]
theorem subschemeOfIdeal_inf (J₁ J₂ : Ideal Γ(I.subscheme, ⊤)) :
    subschemeOfIdeal I (J₁ ⊓ J₂) = subschemeOfIdeal I J₁ ⊓ subschemeOfIdeal I J₂ := by
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  have hideal : ∀ J : Ideal Γ(I.subscheme, ⊤), (subschemeOfIdeal I J).ideal U =
      ((ofIdealTop J).ideal ⟨I.subschemeι ⁻¹ᵁ U.1, U.2.preimage I.subschemeι⟩).comap
        (I.subschemeι.app U.1).hom := fun J ↦ by
    ext x; rw [subschemeOfIdeal, Scheme.Hom.ker_apply, RingHom.mem_ker, Ideal.mem_comap,
      ← ker_quotientToSubscheme I J, Scheme.Hom.ker_apply, RingHom.mem_ker, Scheme.Hom.comp_app]
    rfl
  rw [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, hideal, hideal, hideal,
    show (ofIdealTop (J₁ ⊓ J₂) : I.subscheme.IdealSheafData) = ofIdealTop J₁ ⊓ ofIdealTop J₂ from
      map_inf (Scheme.IdealSheafData.equivOfIsAffine (X := I.subscheme)).symm J₁ J₂,
    Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, Ideal.comap_inf]

/-- The zero ideal `⊥ ⊆ Γ(V(I), ⊤)` recovers `I`. -/
@[simp]
theorem subschemeOfIdeal_bot : subschemeOfIdeal I ⊥ = I := by
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  have hiso : IsIso (quotientToSubscheme I ⊥) := by
    dsimp only [quotientToSubscheme]
    have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal Γ(I.subscheme, ⊤)))) :=
      (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b hab ↦ by
        simp only [CommRingCat.hom_ofHom] at hab
        exact sub_eq_zero.1 (Ideal.mem_bot.1 (Ideal.Quotient.eq_zero_iff_mem.1
          (by rw [map_sub, hab, sub_self]))), Ideal.Quotient.mk_surjective⟩
    infer_instance
  rw [subschemeOfIdeal, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

/-- Every ideal subscheme `subschemeOfIdeal I J` of a finite subscheme `V(I) ⊂ ℙ V` is finite over
`Spec 𝕜`. -/
instance isFinite_subschemeOfIdeal (J : Ideal Γ(I.subscheme, ⊤)) :
    IsFinite ((subschemeOfIdeal I J).subschemeι ≫ projSpaceToSpec 𝕜 V) := by
  rw [show (subschemeOfIdeal I J).subschemeι ≫ projSpaceToSpec 𝕜 V = (subschemeOfIdealIso I J).inv ≫
      quotientToSubscheme I J ≫ I.subschemeι ≫ projSpaceToSpec 𝕜 V by
    rw [Iso.eq_inv_comp, subschemeOfIdealIso_hom_subschemeι_assoc]]
  infer_instance

/-- The degree of `subschemeOfIdeal I J` equals `dim_𝕜 (Γ(V(I), ⊤) ⧸ J)`. -/
theorem schemeDegree_subschemeOfIdeal (J : Ideal Γ(I.subscheme, ⊤)) :
    let := schemeGlobalAlgebra 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
    schemeDegree 𝕜 ((subschemeOfIdeal I J).subschemeι ≫ projSpaceToSpec 𝕜 V) =
      Module.finrank 𝕜 (Γ(I.subscheme, ⊤) ⧸ J) := by
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  let := schemeGlobalAlgebra 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  rw [← schemeDegree_comp_of_isIso 𝕜 (subschemeOfIdealIso I J).hom,
    subschemeOfIdealIso_hom_subschemeι_assoc, show quotientToSubscheme I J ≫ I.subschemeι ≫
      projSpaceToSpec 𝕜 V = Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (Γ(I.subscheme, ⊤) ⧸ J))) by
    have hbase : I.subscheme.isoSpec.inv ≫ I.subschemeι ≫ projSpaceToSpec 𝕜 V =
        Spec.map (CommRingCat.ofHom (algebraMap 𝕜 Γ(I.subscheme, ⊤))) :=
      specMap_eq_of_appTop _ _ (by
        rw [Scheme.Hom.comp_appTop, isoSpec_inv_appTop, ← Category.assoc]; rfl)
    dsimp only [quotientToSubscheme]; rw [Category.assoc, hbase, ← Spec.map_comp]; rfl,
    schemeDegree_specMap]

/-- **Key linear evaluation formula**: for any affine chart `chartι 𝕜 (fun _ ↦ ψ)` containing
`V(I)` and any ideal `J ⊆ Γ(V(I), ⊤)`, the linear forms vanishing on `subschemeOfIdeal I J` are
precisely the preimage of `J` under `evalLinearOfChart I ψ hcov`. -/
theorem vanishingLinearForms_of_quotient_eq_comap (ψ : Module.Dual 𝕜 V)
    (hcov : Set.range I.subschemeι ⊆
      Set.range (Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ ψ)))
    (J : Ideal Γ(I.subscheme, ⊤)) :
    let := schemeGlobalAlgebra 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
    vanishingLinearForms (subschemeOfIdeal I J) =
      (J.restrictScalars 𝕜).comap (evalLinearOfChart I ψ hcov) := by
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  let := schemeGlobalAlgebra 𝕜 (I.subschemeι ≫ projSpaceToSpec 𝕜 V)
  let u := IsOpenImmersion.lift (Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ ψ)) I.subschemeι hcov
  have hu : u ≫ Module.Grassmannian.chartι 𝕜 (fun _ : Fin 1 ↦ ψ) = I.subschemeι :=
    IsOpenImmersion.lift_fac _ _ _
  let gJ : ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ ψ) →ₐ[𝕜] Γ(I.subscheme, ⊤) ⧸ J :=
    (Ideal.Quotient.mkₐ 𝕜 J).comp (evalAlgHomOfChart I ψ hcov)
  have hqu : quotientToSubscheme I J ≫ u =
      Spec.map (CommRingCat.ofHom (gJ : ChartAlgebra 𝕜 (fun _ : Fin 1 ↦ ψ) →+*
        Γ(I.subscheme, ⊤) ⧸ J)) :=
    specMap_eq_of_appTop _ _ (by
      rw [Scheme.Hom.comp_appTop, quotientToSubscheme_appTop, ← Category.assoc, ← Category.assoc]
      congr 1)
  have hcomp : quotientToSubscheme I J ≫ I.subschemeι =
      toSchemeHom (Module.Grassmannian.chartHomEquiv 𝕜 (fun _ : Fin 1 ↦ ψ)
        (Γ(I.subscheme, ⊤) ⧸ J) gJ).1 := by
    rw [← hu, ← Category.assoc, hqu, Module.Grassmannian.toSchemeHom_chartHomEquiv]
  ext φ
  rw [mem_vanishingLinearForms_iff, subschemeOfIdeal, hcomp,
    Module.Grassmannian.schemeSubmoduleVanishingLocus_le_ker_toSchemeHom_iff,
    Module.Grassmannian.submoduleVanishingIdeal_eq_bot_iff_forall_tmul_mem]
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, evalLinearOfChart_apply]
  refine ⟨fun h ↦ ?_, fun hmem m hm ↦ ?_⟩
  · have hmem := h φ (Submodule.mem_span_singleton_self φ)
    rw [Module.Grassmannian.toSubmodule_chartHomEquiv_apply, LinearMap.mem_ker] at hmem
    have h0 := congrFun hmem 0
    simp only [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
      LinearMap.compLeft_apply, Pi.zero_apply] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0
  · rcases Submodule.mem_span_singleton.1 hm with ⟨c, rfl⟩
    rw [Module.Grassmannian.toSubmodule_chartHomEquiv_apply, LinearMap.mem_ker]
    ext idx; fin_cases idx
    simp only [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
      LinearMap.compLeft_apply, map_smul, Pi.smul_apply, Pi.zero_apply]
    dsimp only [gJ]
    change c • (Ideal.Quotient.mk J) (evalAlgHomOfChart I ψ hcov
      (ChartAlgebra.universalLinearMap 𝕜 (fun _ : Fin 1 ↦ ψ) φ 0)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, smul_zero]

end IdealSubscheme

end AffineChartEval

end Papers.arxiv_2507_21586
