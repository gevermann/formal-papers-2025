module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Kontogeorgis, Orestis Lygdas, "On
   the de Rham cohomology of cyclic covers", arXiv:2511.19696, https://arxiv.org/abs/2511.19696.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19696.Residues
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Cohomology
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
public import TauCeti.AlgebraicGeometry.Modules.Differentials.WeilRegularity
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
public import TauCeti.FieldTheory.FunctionField.Differential.Regular
public import TauCeti.RingTheory.Kaehler.MapSemilinear

/-!
# Two-Chart Curve Sections of Functions and Differentials

This module sets up the standard affine open covering `U₀ = X \ π⁻¹(0)` and `U_∞ = X \ π⁻¹(∞)`
on `X = TauCeti.AlgebraicGeometry.twoChartModel hF hx`, proves affine `H¹` acyclicity on both
charts, and gives exact identifications between sections of `𝒪_X` and `Ω_{X/k}` on nonempty open
sets and rational functions or Kähler differentials regular at all places in that open set.

## Main declarations

* `Papers.«arxiv-2511.19696».chartZero`, `Papers.«arxiv-2511.19696».chartInfty`,
  `Papers.«arxiv-2511.19696».chartOverlap`: the affine charts `U₀`, `U_∞`, and `U₀ ⊓ U_∞`.
* `Papers.«arxiv-2511.19696».isQuasicoherent_unit`,
  `Papers.«arxiv-2511.19696».subsingleton_cohomologyOn_one_chartZero`,
  `Papers.«arxiv-2511.19696».subsingleton_cohomologyOn_one_chartInfty`: quasicoherence of `𝒪_X`
  and affine `H¹` vanishing on the two charts.
* `Papers.«arxiv-2511.19696».functionOfSection`, `Papers.«arxiv-2511.19696».sectionOfFunction`,
  `Papers.«arxiv-2511.19696».mem_range_functionOfSection_iff`: identification of `Γ(X, U)` with
  rational functions regular on `U`.
* `Papers.«arxiv-2511.19696».kaehlerOfDiffSection`,
  `Papers.«arxiv-2511.19696».diffSectionOfKaehler`,
  `Papers.«arxiv-2511.19696».mem_range_kaehlerOfDiffSection_iff`: identification of `Γ(Ω_{X/k}, U)`
  with Kähler differentials in `Ω[F⁄k]` regular on `U`.

## Source correspondence

* `DeRhamCohomologyCyclicCovers-Part1.tex` (§2.2 L370–386, §3.2 L692–703).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.twoChartModel

namespace Papers.arxiv_2511_19696

section Charts

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0)

/-- The affine chart `U₀ = X \ π⁻¹(0)` on `twoChartModel hF hx`, where `x⁻¹` is regular. -/
@[expose] noncomputable def chartZero : (twoChartModel hF hx).Opens :=
  ιInfinity hF hx ''ᵁ ⊤

/-- The affine chart `U_∞ = X \ π⁻¹(∞)` on `twoChartModel hF hx`, where `x` is regular. -/
@[expose] noncomputable def chartInfty : (twoChartModel hF hx).Opens :=
  ιFinite hF hx ''ᵁ ⊤

/-- The overlap `U₀ ⊓ U_∞` on which both `x` and `x⁻¹` are regular. -/
@[expose] noncomputable def chartOverlap : (twoChartModel hF hx).Opens :=
  chartZero hF hx ⊓ chartInfty hF hx

/-- The chart `U₀` is an affine open subscheme. -/
theorem isAffineOpen_chartZero : IsAffineOpen (chartZero hF hx) := by
  rw [chartZero, Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange _

/-- The chart `U_∞` is an affine open subscheme. -/
theorem isAffineOpen_chartInfty : IsAffineOpen (chartInfty hF hx) :=
  isAffineOpen_image_ιFinite_top hF hx

/-- The chart `U₀` is nonempty. -/
instance nonempty_chartZero : Nonempty (chartZero hF hx) := by
  obtain ⟨p⟩ : Nonempty (Spec (.of (holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers}))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum _))
  exact ⟨⟨ιInfinity hF hx p, p, trivial, rfl⟩⟩

/-- The chart `U_∞` is nonempty. -/
instance nonempty_chartInfty : Nonempty (chartInfty hF hx) :=
  inferInstanceAs (Nonempty (ιFinite hF hx ''ᵁ ⊤))

/-- The overlap `U₀ ⊓ U_∞` is nonempty. -/
instance nonempty_chartOverlap : Nonempty (chartOverlap hF hx) := by
  obtain ⟨y, hy0, hyInf⟩ := range_ιInfinity_inter_range_ιFinite_nonempty hF hx
  refine ⟨⟨y, ?_, ?_⟩⟩
  · obtain ⟨q, rfl⟩ := hy0
    exact ⟨q, trivial, rfl⟩
  · obtain ⟨q, rfl⟩ := hyInf
    exact ⟨q, trivial, rfl⟩

/-- The whole scheme `twoChartModel hF hx` is nonempty as an open subset. -/
theorem nonempty_top_twoChartModel : Nonempty (⊤ : (twoChartModel hF hx).Opens) :=
  ⟨⟨(Classical.arbitrary (chartInfty hF hx)).1, trivial⟩⟩

/-- The two charts `U₀` and `U_∞` cover `twoChartModel hF hx`. -/
theorem chartZero_sup_chartInfty_eq_top : chartZero hF hx ⊔ chartInfty hF hx = ⊤ := by
  apply SetLike.coe_injective
  ext p
  simp only [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top,
    Set.mem_union, Set.mem_univ, iff_true]
  rcases (Set.ext_iff.mp (range_ιFinite_union_range_ιInfinity hF hx) p).mpr trivial with
    ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inr ⟨q, trivial, rfl⟩
  · exact Or.inl ⟨q, trivial, rfl⟩

/-- The structure sheaf `SheafOfModules.unit X.ringCatSheaf` of any scheme is quasicoherent. -/
theorem isQuasicoherent_unit (X : Scheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
  TauCeti.AlgebraicGeometry.InvertibleSheaf.isQuasicoherent_obj
    ⟨SheafOfModules.unit X.ringCatSheaf,
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit X⟩

/-- First cohomology of any quasicoherent sheaf vanishes on `U₀`. -/
theorem subsingleton_cohomologyOn_one_chartZero (M : (twoChartModel hF hx).Modules)
    [M.IsQuasicoherent] :
    Subsingleton (Scheme.Modules.cohomologyOn M 1 (chartZero hF hx)) :=
  Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen (X := twoChartModel hF hx)
    M (isAffineOpen_chartZero hF hx) 0

/-- First cohomology of any quasicoherent sheaf vanishes on `U_∞`. -/
theorem subsingleton_cohomologyOn_one_chartInfty (M : (twoChartModel hF hx).Modules)
    [M.IsQuasicoherent] :
    Subsingleton (Scheme.Modules.cohomologyOn M 1 (chartInfty hF hx)) :=
  Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen (X := twoChartModel hF hx)
    M (isAffineOpen_chartInfty hF hx) 0

/-- Identification between sections on `U₀` and `holomorphyRing {P | x⁻¹ ∈ P.integers}`. -/
noncomputable def infinityChartSectionsEquiv :
    Γ(twoChartModel hF hx, chartZero hF hx) ≃+*
      holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers} :=
  ((ιInfinity hF hx).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv

theorem infinityChartSectionsEquiv_apply (a : Γ(twoChartModel hF hx, chartZero hF hx)) :
    infinityChartSectionsEquiv hF hx a =
      (Scheme.ΓSpecIso _).hom (((ιInfinity hF hx).appIso ⊤).hom a) := by
  rfl

private lemma appIso_comp_res_ΓSpecIso
    {X : Scheme.{u}} {A B : CommRingCat.{u}} (f : A ⟶ B)
    (ι : Spec A ⟶ X) [IsOpenImmersion ι] (φ : Spec B ⟶ X) [IsOpenImmersion φ]
    (hφ : φ = Spec.map f ≫ ι) (hW : φ ''ᵁ ⊤ ≤ ι ''ᵁ ⊤) (a : A) :
    (Scheme.ΓSpecIso B).hom ((φ.appIso ⊤).hom
      (X.presheaf.map (homOfLE hW).op ((ι.appIso ⊤).inv ((Scheme.ΓSpecIso A).inv a)))) = f a := by
  subst hφ
  let ψ := Spec.map f
  have hmap : X.presheaf.map (homOfLE hW).op ≫ ((ψ ≫ ι).appIso ⊤).hom =
      (ι.appIso ⊤).hom ≫ ψ.appTop := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom']
    have hle : ⊤ ≤ (ψ ≫ ι) ⁻¹ᵁ (ι ''ᵁ ⊤) :=
      (Scheme.Hom.preimage_image_eq (ψ ≫ ι) ⊤).ge.trans
        ((Opens.map (ψ ≫ ι).base).map (homOfLE hW)).le
    have h1 : X.presheaf.map (homOfLE hW).op ≫
          (ψ ≫ ι).appLE ((ψ ≫ ι) ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq (ψ ≫ ι) ⊤).ge =
        (ψ ≫ ι).appLE (ι ''ᵁ ⊤) ⊤ hle := by
      simp only [Scheme.Hom.appLE, ← Category.assoc]
      rw [(ψ ≫ ι).naturality (homOfLE hW).op, Category.assoc, ← Functor.map_comp]
      rfl
    rw [h1, ← Scheme.Hom.appLE_comp_appLE ψ ι (ι ''ᵁ ⊤) ⊤ ⊤
      (Scheme.Hom.preimage_image_eq ι ⊤).ge le_top]
    congr 1
  have h1 := ConcreteCategory.congr_hom hmap ((ι.appIso ⊤).inv ((Scheme.ΓSpecIso A).inv a))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at h1
  rw [h1]
  have hn := Scheme.ΓSpecIso_inv_naturality f
  have h2 := congrArg (Scheme.ΓSpecIso B).hom (ConcreteCategory.congr_hom hn a)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at h2
  exact h2.symm

private lemma infinityChartSectionsEquiv_symm_to_functionField (hxt : Transcendental k x)
    (b : holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers}) :
    functionFieldEquiv hxt
        ((twoChartModel hF hx).germToFunctionField (chartZero hF hx)
          ((infinityChartSectionsEquiv hF hx).symm b)) =
      (b : F) := by
  let S : Set (Place k F) := {P : Place k F | x ∈ P.integers}
  let T : Set (Place k F) := S ∩ {P : Place k F | x⁻¹ ∈ P.integers}
  let xf : holomorphyRing S := ⟨x, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
  have := isOpenImmersion_specMap_finiteChartRestriction hF hx
  let φ := Spec.map (CommRingCat.ofHom (finiteChartRestriction (k := k) x).toRingHom) ≫
    ιFinite hF hx
  have : IsOpenImmersion φ := inferInstance
  have hφ_eq : φ =
      Spec.map (CommRingCat.ofHom (infinityChartRestriction (k := k) x).toRingHom) ≫
        ιInfinity hF hx :=
    condition hF hx
  let W : (twoChartModel hF hx).Opens := φ ''ᵁ ⊤
  have hW_ne : Nonempty W := by
    obtain ⟨p⟩ : Nonempty (Spec (.of (holomorphyRing T))) :=
      inferInstanceAs (Nonempty (PrimeSpectrum _))
    exact ⟨⟨φ p, p, trivial, rfl⟩⟩
  have hW_le_zero : W ≤ chartZero hF hx := by
    rintro _ ⟨p, -, rfl⟩
    rw [hφ_eq]
    exact ⟨_, trivial, rfl⟩
  have hW_le_infty : W ≤ chartInfty hF hx := by
    rintro _ ⟨p, -, rfl⟩
    exact ⟨_, trivial, rfl⟩
  let eW : Γ(twoChartModel hF hx, W) ≃+* holomorphyRing T :=
    ((φ.appIso ⊤) ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv
  have hsymm_fin (c : holomorphyRing S) :
      ((ιFinite hF hx).appIso ⊤).inv ((Scheme.ΓSpecIso _).inv c) =
        (finiteChartSectionsEquiv hF hx).symm c := by
    rw [eq_comm, RingEquiv.symm_apply_eq, finiteChartSectionsEquiv_apply]
    simp
  have hsymm_inf (c : holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers}) :
      ((ιInfinity hF hx).appIso ⊤).inv ((Scheme.ΓSpecIso _).inv c) =
        (infinityChartSectionsEquiv hF hx).symm c := by
    rfl
  have heW_res_infty (c : holomorphyRing S) :
      eW ((twoChartModel hF hx).presheaf.map (homOfLE hW_le_infty).op
        ((finiteChartSectionsEquiv hF hx).symm c)) = finiteChartRestriction x c := by
    dsimp only [chartInfty] at hW_le_infty ⊢
    rw [← hsymm_fin c]
    exact appIso_comp_res_ΓSpecIso
      (CommRingCat.ofHom (finiteChartRestriction (k := k) x).toRingHom)
      (ιFinite hF hx) φ rfl hW_le_infty c
  have heW_res_zero (c : holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers}) :
      eW ((twoChartModel hF hx).presheaf.map (homOfLE hW_le_zero).op
        ((infinityChartSectionsEquiv hF hx).symm c)) = infinityChartRestriction x c := by
    rw [← hsymm_inf c]
    dsimp only [chartZero] at hW_le_zero ⊢
    exact appIso_comp_res_ΓSpecIso
      (CommRingCat.ofHom (infinityChartRestriction (k := k) x).toRingHom)
      (ιInfinity hF hx) φ hφ_eq hW_le_zero c
  obtain ⟨m, hma⟩ := exists_pow_mul_mem_holomorphyRing (k := k) (F := F) hF xf.2
    (z := (b : F)) fun P _ hP ↦ mem_holomorphyRing_iff.mp b.2 P hP
  let a : holomorphyRing S := ⟨x ^ m * (b : F), hma⟩
  let xfSect : Γ(twoChartModel hF hx, chartInfty hF hx) :=
    (finiteChartSectionsEquiv hF hx).symm xf
  let aSect : Γ(twoChartModel hF hx, chartInfty hF hx) :=
    (finiteChartSectionsEquiv hF hx).symm a
  have hsect :
      ((twoChartModel hF hx).presheaf.map (homOfLE hW_le_infty).op xfSect) ^ m *
        (twoChartModel hF hx).presheaf.map (homOfLE hW_le_zero).op
          ((infinityChartSectionsEquiv hF hx).symm b) =
        (twoChartModel hF hx).presheaf.map (homOfLE hW_le_infty).op aSect := by
    apply eW.injective
    rw [map_mul, map_pow]
    change (eW ((twoChartModel hF hx).presheaf.map (homOfLE hW_le_infty).op
        ((finiteChartSectionsEquiv hF hx).symm xf))) ^ m *
      eW ((twoChartModel hF hx).presheaf.map (homOfLE hW_le_zero).op
        ((infinityChartSectionsEquiv hF hx).symm b)) =
      eW ((twoChartModel hF hx).presheaf.map (homOfLE hW_le_infty).op
        ((finiteChartSectionsEquiv hF hx).symm a))
    rw [heW_res_infty, heW_res_zero, heW_res_infty]
    ext1
    rfl
  have hgerm := congrArg (fun s ↦ functionFieldEquiv hxt ((twoChartModel hF hx).germToFunctionField
    W s)) hsect
  simp only [map_mul, map_pow] at hgerm
  have hgerm_map {U : (twoChartModel hF hx).Opens} [Nonempty U] (hWU : W ≤ U)
      (s : Γ(twoChartModel hF hx, U)) :
      (twoChartModel hF hx).germToFunctionField W ((twoChartModel hF hx).presheaf.map
        (homOfLE hWU).op s) = (twoChartModel hF hx).germToFunctionField U s :=
    (twoChartModel hF hx).presheaf.germ_res_apply (homOfLE hWU) _
      (Scheme.genericPoint_mem W) s
  rw [hgerm_map hW_le_infty, hgerm_map hW_le_zero, hgerm_map hW_le_infty] at hgerm
  have hxf_germ : functionFieldEquiv hxt ((twoChartModel hF hx).germToFunctionField
      (chartInfty hF hx) xfSect) = (xf : F) := by
    change functionFieldEquiv hxt ((twoChartModel hF hx).germToFunctionField _
      ((finiteChartSectionsEquiv hF hx).symm xf)) = _
    rw [functionFieldEquiv_germToFunctionField, RingEquiv.apply_symm_apply]
  have ha_germ : functionFieldEquiv hxt ((twoChartModel hF hx).germToFunctionField
      (chartInfty hF hx) aSect) = (a : F) := by
    change functionFieldEquiv hxt ((twoChartModel hF hx).germToFunctionField _
      ((finiteChartSectionsEquiv hF hx).symm a)) = _
    rw [functionFieldEquiv_germToFunctionField, RingEquiv.apply_symm_apply]
  rw [hxf_germ, ha_germ] at hgerm
  have hmul : (x : F) ^ m * functionFieldEquiv hxt ((twoChartModel hF hx).germToFunctionField
      (chartZero hF hx) ((infinityChartSectionsEquiv hF hx).symm b)) = (x : F) ^ m * (b : F) :=
    hgerm
  exact mul_left_cancel₀ (pow_ne_zero m hx) hmul

private lemma fromSpec_isAffineOpen_chartZero :
    (isAffineOpen_chartZero hF hx).fromSpec =
      Spec.map (CommRingCat.ofHom (infinityChartSectionsEquiv hF hx).symm.toRingHom) ≫
        ιInfinity hF hx := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec (ιInfinity hF hx)
    (isAffineOpen_chartZero hF hx) (isAffineOpen_top _)
    (Scheme.Hom.preimage_image_eq _ _).ge
  dsimp only [chartZero] at h ⊢
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Scheme.Hom.appIso_hom'] at h
  change _ = Spec.map ((ιInfinity hF hx).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).inv ≫ _
  rw [Iso.trans_inv, Spec.map_comp, Category.assoc, ← h, ← Spec.map_comp_assoc,
    Iso.hom_inv_id, Spec.map_id, Category.id_comp]

/-- A codimension-one point of `twoChartModel hF hx` lies on `U₀` (the image of `ιInfinity`)
if and only if `x⁻¹` is regular at its place. -/
theorem mem_range_ιInfinity_iff {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0}
    (hxt : Transcendental k x) (p : CodimensionOnePoint (twoChartModel hF hx)) :
    (p : twoChartModel hF hx) ∈ Set.range (ιInfinity hF hx) ↔
      x⁻¹ ∈ (equivPlace hxt p).integers := by
  have := isCurveOver (hF := hF) (hx := hx) hxt
  let xfInv : holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers} :=
    ⟨x⁻¹, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
  constructor
  · rintro ⟨q, hq⟩
    have hpU : (p : twoChartModel hF hx) ∈ chartZero hF hx := ⟨q, trivial, hq⟩
    refine (mem_integers_equivPlace_iff hxt p x⁻¹).mpr
      ⟨(twoChartModel hF hx).presheaf.germ _ _ hpU ((infinityChartSectionsEquiv hF hx).symm xfInv),
        ?_⟩
    rw [Scheme.algebraMap_germ_eq_germToFunctionField,
      infinityChartSectionsEquiv_symm_to_functionField]
  · intro hxP
    let e := functionFieldEquiv (hF := hF) (hx := hx) hxt
    let P : Place k (twoChartModel hF hx).functionField :=
      (twoChartModel hF hx).toPlace (k := k) (p : twoChartModel hF hx)
    have hmem (f : holomorphyRing {Q : Place k F | x⁻¹ ∈ Q.integers}) :
        e.symm (f : F) ∈ P.integers := by
      have hP : P = (equivPlace hxt p).map e.symm := by
        rw [equivPlace_apply, Place.map_symm_map]
      rw [hP, Place.mem_integers_map_iff, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]
      exact mem_holomorphyRing_iff.mp f.2 _ hxP
    let φ : holomorphyRing {Q : Place k F | x⁻¹ ∈ Q.integers} →+* P.integers :=
      (e.symm.toRingHom.comp (holomorphyRing _).val.toRingHom).codRestrict P.integers hmem
    have hl : Spec.map (CommRingCat.ofHom
          (algebraMap P.integers (twoChartModel hF hx).functionField)) ≫
        Spec.map (CommRingCat.ofHom φ) ≫ ιInfinity hF hx =
          (twoChartModel hF hx).fromSpecStalk (genericPoint (twoChartModel hF hx)) := by
      have hη : genericPoint (twoChartModel hF hx) ∈ chartZero hF hx :=
        Scheme.genericPoint_mem (chartZero hF hx)
      rw [← (isAffineOpen_chartZero hF hx).fromSpecStalk_eq_fromSpecStalk hη,
        IsAffineOpen.fromSpecStalk, fromSpec_isAffineOpen_chartZero,
        ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      congr 2
      ext f
      apply e.injective
      change e (e.symm (f : F)) = e ((twoChartModel hF hx).germToFunctionField _
        ((infinityChartSectionsEquiv hF hx).symm f))
      rw [infinityChartSectionsEquiv_symm_to_functionField, AlgEquiv.apply_symm_apply]
    obtain ⟨y, hy, hyP⟩ := CodimensionOnePoint.exists_toPlace_eq_of_lift
      (fun y ↦ coheight_le_one y) P _ hl
    rw [toPlace_eq_iff] at hyP
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm.trans (hy.symm.trans hyP)⟩

/-- Membership of a codimension-one point in `chartZero` (`U₀`). -/
@[simp]
theorem mem_chartZero_iff {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0}
    (hxt : Transcendental k x) (p : CodimensionOnePoint (twoChartModel hF hx)) :
    (p : twoChartModel hF hx) ∈ chartZero hF hx ↔ x⁻¹ ∈ (equivPlace hxt p).integers := by
  dsimp only [chartZero]
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.mem_opensRange,
    ← mem_range_ιInfinity_iff hxt p]
  rfl

/-- Membership of a codimension-one point in `chartInfty` (`U_∞`). -/
@[simp]
theorem mem_chartInfty_iff {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0}
    (hxt : Transcendental k x) (p : CodimensionOnePoint (twoChartModel hF hx)) :
    (p : twoChartModel hF hx) ∈ chartInfty hF hx ↔ x ∈ (equivPlace hxt p).integers := by
  dsimp only [chartInfty]
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.mem_opensRange,
    ← mem_range_ιFinite_iff hxt p]
  rfl

/-- Membership of a codimension-one point in `chartOverlap` (`U₀ ⊓ U_∞`). -/
@[simp]
theorem mem_chartOverlap_iff {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0}
    (hxt : Transcendental k x) (p : CodimensionOnePoint (twoChartModel hF hx)) :
    (p : twoChartModel hF hx) ∈ chartOverlap hF hx ↔
      x⁻¹ ∈ (equivPlace hxt p).integers ∧ x ∈ (equivPlace hxt p).integers := by
  change (p : twoChartModel hF hx) ∈ chartZero hF hx ∧
    (p : twoChartModel hF hx) ∈ chartInfty hF hx ↔ _
  rw [mem_chartZero_iff, mem_chartInfty_iff]

end Charts

section FunctionSections

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0} (hxt : Transcendental k x)

/-- Embed sections of `𝒪_X` on any nonempty open `U` of `twoChartModel hF hx` into `F`. -/
noncomputable def functionOfSection (U : (twoChartModel hF hx).Opens) [Nonempty U] :
    Γ(twoChartModel hF hx, U) →+* F :=
  (functionFieldEquiv hxt).toRingHom.comp ((twoChartModel hF hx).germToFunctionField U).hom

theorem functionOfSection_apply (U : (twoChartModel hF hx).Opens) [Nonempty U]
    (a : Γ(twoChartModel hF hx, U)) :
    functionOfSection hxt U a =
      functionFieldEquiv hxt ((twoChartModel hF hx).germToFunctionField U a) := by
  rfl

theorem functionOfSection_injective (U : (twoChartModel hF hx).Opens) [Nonempty U] :
    Function.Injective (functionOfSection hxt U) :=
  (functionFieldEquiv hxt).injective.comp (Scheme.germToFunctionField_injective _ U)

@[simp]
theorem functionOfSection_eq_zero_iff (U : (twoChartModel hF hx).Opens) [Nonempty U]
    (a : Γ(twoChartModel hF hx, U)) :
    functionOfSection hxt U a = 0 ↔ a = 0 :=
  (functionOfSection_injective hxt U).eq_iff' (map_zero _)

@[simp]
theorem functionOfSection_map {U V : (twoChartModel hF hx).Opens} [Nonempty U] [Nonempty V]
    (i : U ⟶ V) (a : Γ(twoChartModel hF hx, V)) :
    functionOfSection hxt U ((twoChartModel hF hx).presheaf.map i.op a) =
      functionOfSection hxt V a := by
  rw [functionOfSection_apply, functionOfSection_apply]
  congr 1
  exact (twoChartModel hF hx).presheaf.germ_res_apply i (genericPoint (twoChartModel hF hx))
    (Scheme.genericPoint_mem U) a

theorem functionOfSection_baseRing (U : (twoChartModel hF hx).Opens) [Nonempty U] (c : k) :
    functionOfSection hxt U (((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op U) c) =
      algebraMap k F c := by
  have h1 : (((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op U) c) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫
        ((twoChartModel hF hx) ↘ Spec (.of k)).appLE ⊤ U le_top) c := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
  rw [functionOfSection_apply, h1]
  have h2 : (twoChartModel hF hx).germToFunctionField U
        (((Scheme.ΓSpecIso (.of k)).inv ≫
          ((twoChartModel hF hx) ↘ Spec (.of k)).appLE ⊤ U le_top) c) =
      algebraMap k (twoChartModel hF hx).functionField c := by
    rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToFunctionField_eq_comp_appLE k _ U]
    rfl
  rw [h2, AlgEquiv.commutes]

/-- A rational function `f : F` is the image of a section on `U` iff it lies in the valuation ring
of every place whose codimension-one point lies in `U`. -/
theorem mem_range_functionOfSection_iff (U : (twoChartModel hF hx).Opens) [Nonempty U] (f : F) :
    f ∈ Set.range (functionOfSection hxt U) ↔
      ∀ p : CodimensionOnePoint (twoChartModel hF hx),
        (p : twoChartModel hF hx) ∈ U → f ∈ (equivPlace hxt p).integers := by
  have _ := isCurveOver (hF := hF) (hx := hx) hxt
  have hDVR : ∀ y : CodimensionOnePoint (twoChartModel hF hx),
      (y : twoChartModel hF hx) ∈ U →
        IsDiscreteValuationRing ((twoChartModel hF hx).presheaf.stalk (y : twoChartModel hF hx)) :=
    fun y _ ↦ inferInstance
  have hU : ∀ y ∈ U, coheight y ≤ 1 := fun y _ ↦ coheight_le_one y
  constructor
  · rintro ⟨a, rfl⟩ p hpU
    refine (mem_integers_equivPlace_iff hxt p _).mpr
      ⟨(twoChartModel hF hx).presheaf.germ U (p : twoChartModel hF hx) hpU a, ?_⟩
    rw [Scheme.algebraMap_germ_eq_germToFunctionField, functionOfSection_apply]
  · intro hf
    have := isNoetherian (hF := hF) (hx := hx)
    let g := (functionFieldEquiv (hF := hF) (hx := hx) hxt).symm f
    have hg : ∀ y : CodimensionOnePoint (twoChartModel hF hx),
        (y : twoChartModel hF hx) ∈ U → 0 ≤ (twoChartModel hF hx).ord g (y : twoChartModel hF hx) :=
      fun y hyU ↦ by
        have hyDVR := hDVR y hyU
        rw [← CodimensionOnePoint.toPlace_ord (k := k) y g,
          ← Place.mem_integers_iff_ord_nonneg]
        have hmem := hf y hyU
        rwa [equivPlace_apply, Place.mem_integers_map_iff] at hmem
    obtain ⟨a, ha⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg hDVR hU hg
    refine ⟨a, ?_⟩
    rw [functionOfSection_apply, ha, AlgEquiv.apply_symm_apply]

theorem mem_range_functionOfSection_chartZero_iff (f : F) :
    f ∈ Set.range (functionOfSection hxt (chartZero hF hx)) ↔
      ∀ P : Place k F, x⁻¹ ∈ P.integers → f ∈ P.integers := by
  rw [mem_range_functionOfSection_iff]
  constructor
  · intro hf P hP
    obtain ⟨p, hp⟩ := (equivPlace hxt).surjective P
    exact hp ▸ hf p ((mem_chartZero_iff hxt p).mpr (hp.symm ▸ hP))
  · intro hf p hp
    exact hf (equivPlace hxt p) ((mem_chartZero_iff hxt p).mp hp)

theorem mem_range_functionOfSection_chartInfty_iff (f : F) :
    f ∈ Set.range (functionOfSection hxt (chartInfty hF hx)) ↔
      ∀ P : Place k F, x ∈ P.integers → f ∈ P.integers := by
  rw [mem_range_functionOfSection_iff]
  constructor
  · intro hf P hP
    obtain ⟨p, hp⟩ := (equivPlace hxt).surjective P
    exact hp ▸ hf p ((mem_chartInfty_iff hxt p).mpr (hp.symm ▸ hP))
  · intro hf p hp
    exact hf (equivPlace hxt p) ((mem_chartInfty_iff hxt p).mp hp)

theorem mem_range_functionOfSection_chartOverlap_iff (f : F) :
    f ∈ Set.range (functionOfSection hxt (chartOverlap hF hx)) ↔
      ∀ P : Place k F, x⁻¹ ∈ P.integers → x ∈ P.integers → f ∈ P.integers := by
  rw [mem_range_functionOfSection_iff]
  constructor
  · intro hf P hP0 hPInf
    obtain ⟨p, hp⟩ := (equivPlace hxt).surjective P
    exact hp ▸ hf p ((mem_chartOverlap_iff hxt p).mpr ⟨hp.symm ▸ hP0, hp.symm ▸ hPInf⟩)
  · intro hf p hp
    obtain ⟨h0, hInf⟩ := (mem_chartOverlap_iff hxt p).mp hp
    exact hf (equivPlace hxt p) h0 hInf

theorem mem_range_functionOfSection_top_iff
    [Nonempty (⊤ : (twoChartModel hF hx).Opens)] (f : F) :
    f ∈ Set.range (functionOfSection hxt (⊤ : (twoChartModel hF hx).Opens)) ↔
      ∀ P : Place k F, f ∈ P.integers := by
  rw [mem_range_functionOfSection_iff]
  constructor
  · intro hf P
    obtain ⟨p, hp⟩ := (equivPlace hxt).surjective P
    exact hp ▸ hf p trivial
  · intro hf p _
    exact hf (equivPlace hxt p)

/-- The unique section on `U` corresponding to a rational function `f : F` regular on `U`. -/
noncomputable def sectionOfFunction (U : (twoChartModel hF hx).Opens) [Nonempty U]
    (f : F) (hf : f ∈ Set.range (functionOfSection hxt U)) : Γ(twoChartModel hF hx, U) :=
  Classical.choose hf

@[simp]
theorem functionOfSection_sectionOfFunction (U : (twoChartModel hF hx).Opens) [Nonempty U]
    (f : F) (hf : f ∈ Set.range (functionOfSection hxt U)) :
    functionOfSection hxt U (sectionOfFunction hxt U f hf) = f :=
  Classical.choose_spec hf

end FunctionSections

section DifferentialSections

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0} (hxt : Transcendental k x)

/-- Embed sections of `Ω_{X/k}` on any nonempty open `U` of `twoChartModel hF hx` into
`Ω[F⁄k]`. -/
noncomputable def kaehlerOfDiffSection (U : (twoChartModel hF hx).Opens) [Nonempty U] :
    Γ((twoChartModel hF hx).relativeDifferentials k, U) →+ Ω[F⁄k] :=
  (KaehlerDifferential.mapSemilinear (functionFieldEquiv hxt).toAlgHom).toAddMonoidHom.comp
    (rationalDifferential k U).toAddMonoidHom

theorem kaehlerOfDiffSection_apply (U : (twoChartModel hF hx).Opens) [Nonempty U]
    (s : Γ((twoChartModel hF hx).relativeDifferentials k, U)) :
    kaehlerOfDiffSection hxt U s =
      KaehlerDifferential.mapSemilinear (functionFieldEquiv hxt).toAlgHom
        (rationalDifferential k U s) := by
  rfl

theorem kaehlerOfDiffSection_injective [PerfectField k]
    (U : (twoChartModel hF hx).Opens) [Nonempty U] :
    Function.Injective (kaehlerOfDiffSection hxt U) := by
  have hsm := smoothOfRelativeDimension_one_of_perfectField (hF := hF) (hx := hx) hxt
  have : Smooth (twoChartModel hF hx ↘ Spec (.of k)) :=
    ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (f := twoChartModel hF hx ↘ Spec (.of k)) 1).mp hsm).1
  have := twoChartModel.isInvertible_relativeDifferentials (hF := hF) (hx := hx) hxt
  intro s t hst
  apply rationalDifferential_injective (R := k) U
  let e := functionFieldEquiv (hF := hF) (hx := hx) hxt
  have hst' : KaehlerDifferential.mapSemilinear e.symm.toAlgHom
        (KaehlerDifferential.mapSemilinear e.toAlgHom (rationalDifferential k U s)) =
      KaehlerDifferential.mapSemilinear e.symm.toAlgHom
        (KaehlerDifferential.mapSemilinear e.toAlgHom (rationalDifferential k U t)) :=
    congrArg (KaehlerDifferential.mapSemilinear e.symm.toAlgHom) hst
  simpa only [KaehlerDifferential.mapSemilinear_symm_apply_apply] using hst'

@[simp]
theorem kaehlerOfDiffSection_eq_zero_iff [PerfectField k]
    (U : (twoChartModel hF hx).Opens) [Nonempty U]
    (s : Γ((twoChartModel hF hx).relativeDifferentials k, U)) :
    kaehlerOfDiffSection hxt U s = 0 ↔ s = 0 :=
  (kaehlerOfDiffSection_injective hxt U).eq_iff' (map_zero _)

@[simp]
theorem kaehlerOfDiffSection_map {U V : (twoChartModel hF hx).Opens} [Nonempty U] [Nonempty V]
    (i : U ⟶ V) (s : Γ((twoChartModel hF hx).relativeDifferentials k, V)) :
    kaehlerOfDiffSection hxt U
        (((twoChartModel hF hx).relativeDifferentials k).presheaf.map i.op s) =
      kaehlerOfDiffSection hxt V s := by
  rw [kaehlerOfDiffSection_apply, rationalDifferential_map, kaehlerOfDiffSection_apply]

@[simp]
theorem kaehlerOfDiffSection_d (U : (twoChartModel hF hx).Opens) [Nonempty U]
    (a : Γ(twoChartModel hF hx, U)) :
    kaehlerOfDiffSection hxt U (((twoChartModel hF hx).universalDerivation k).d a) =
      KaehlerDifferential.D k F (functionOfSection hxt U a) := by
  change (KaehlerDifferential.mapSemilinear (functionFieldEquiv hxt).toAlgHom)
      (rationalDifferential k U (((twoChartModel hF hx).universalDerivation k).d a)) =
    KaehlerDifferential.D k F (functionOfSection hxt U a)
  rw [rationalDifferential_d, KaehlerDifferential.mapSemilinear_D, functionOfSection_apply]
  rfl

@[simp]
theorem kaehlerOfDiffSection_smul (U : (twoChartModel hF hx).Opens) [Nonempty U]
    (a : Γ(twoChartModel hF hx, U))
    (s : Γ((twoChartModel hF hx).relativeDifferentials k, U)) :
    kaehlerOfDiffSection hxt U (a • s) =
      functionOfSection hxt U a • kaehlerOfDiffSection hxt U s := by
  change (KaehlerDifferential.mapSemilinear (functionFieldEquiv hxt).toAlgHom)
      (rationalDifferential k U (a • s)) =
    functionOfSection hxt U a • kaehlerOfDiffSection hxt U s
  rw [LinearMap.map_smul, ← algebraMap_smul (twoChartModel hF hx).functionField a,
    KaehlerDifferential.mapSemilinear_smul]
  rfl

theorem kaehlerOfDiffSection_base_smul (U : (twoChartModel hF hx).Opens) [Nonempty U]
    (c : k) (s : Γ((twoChartModel hF hx).relativeDifferentials k, U)) :
    kaehlerOfDiffSection hxt U
        (((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op U) c • s) =
      c • kaehlerOfDiffSection hxt U s := by
  rw [kaehlerOfDiffSection_smul, functionOfSection_baseRing, algebraMap_smul]

theorem kaehlerOfDiffSection_top_smul [Nonempty (⊤ : (twoChartModel hF hx).Opens)]
    (c : k) (s : Γ((twoChartModel hF hx).relativeDifferentials k, ⊤)) :
    kaehlerOfDiffSection hxt ⊤ (c • s) = c • kaehlerOfDiffSection hxt ⊤ s := by
  rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
    kaehlerOfDiffSection_base_smul]

/-- A Kähler differential `η : Ω[F⁄k]` is the image of a differential section on `U` iff it
is regular at every place whose codimension-one point lies in `U`. -/
theorem mem_range_kaehlerOfDiffSection_iff [PerfectField k]
    (U : (twoChartModel hF hx).Opens) [Nonempty U] (η : Ω[F⁄k]) :
    η ∈ Set.range (kaehlerOfDiffSection hxt U) ↔
      ∀ p : CodimensionOnePoint (twoChartModel hF hx),
        (p : twoChartModel hF hx) ∈ U →
          η ∈ (KaehlerDifferential.map k k (equivPlace hxt p).integers F).range := by
  have hsm := smoothOfRelativeDimension_one_of_perfectField (hF := hF) (hx := hx) hxt
  have : Smooth (twoChartModel hF hx ↘ Spec (.of k)) :=
    ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (f := twoChartModel hF hx ↘ Spec (.of k)) 1).mp hsm).1
  have := twoChartModel.isInvertible_relativeDifferentials (hF := hF) (hx := hx) hxt
  let e := functionFieldEquiv (hF := hF) (hx := hx) hxt
  let ξ : Ω[(twoChartModel hF hx).functionField⁄k] :=
    KaehlerDifferential.mapSemilinear e.symm.toAlgHom η
  have hη_eq : η = KaehlerDifferential.mapSemilinear e.toAlgHom ξ :=
    (KaehlerDifferential.mapSemilinear_apply_symm_apply e η).symm
  have hrange : η ∈ Set.range (kaehlerOfDiffSection hxt U) ↔
      ξ ∈ Set.range (rationalDifferential k U) := by
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      have hs' := congrArg (KaehlerDifferential.mapSemilinear e.symm.toAlgHom) hs
      rw [kaehlerOfDiffSection_apply] at hs'
      change KaehlerDifferential.mapSemilinear e.symm.toAlgHom
          (KaehlerDifferential.mapSemilinear e.toAlgHom (rationalDifferential k U s)) = ξ at hs'
      rwa [KaehlerDifferential.mapSemilinear_symm_apply_apply e] at hs'
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      rw [kaehlerOfDiffSection_apply, hs, ← hη_eq]
  rw [hrange, mem_range_rationalDifferential_iff_codimensionOne k U
    (fun y _ ↦ coheight_le_one y)]
  refine forall₂_congr fun p _ ↦ ?_
  have := isCurveOver (hF := hF) (hx := hx) hxt
  rw [mem_range_rationalDifferentialStalk_iff_mem_range_map, equivPlace_apply]
  let P := (twoChartModel hF hx).toPlace (k := k) (p : twoChartModel hF hx)
  let eInt : P.integers ≃ₐ[k] (P.map e).integers :=
    AlgEquiv.ofRingEquiv (f := Place.integersEquivMap e P)
      (Place.integersEquivMap_algebraMap e P)
  have hcomp : (IsScalarTower.toAlgHom k (P.map e).integers F).comp eInt.toAlgHom =
      e.toAlgHom.comp
        (IsScalarTower.toAlgHom k P.integers (twoChartModel hF hx).functionField) := by
    ext a
    exact Place.coe_integersEquivMap e P a
  have hcomm (ω : Ω[P.integers⁄k]) :
      KaehlerDifferential.mapSemilinear e.toAlgHom
          (KaehlerDifferential.map k k P.integers (twoChartModel hF hx).functionField ω) =
        KaehlerDifferential.map k k (P.map e).integers F
          (KaehlerDifferential.mapSemilinear eInt.toAlgHom ω) := by
    rw [← KaehlerDifferential.mapSemilinear_toAlgHom_apply,
      ← KaehlerDifferential.mapSemilinear_comp_apply,
      ← KaehlerDifferential.mapSemilinear_toAlgHom_apply,
      ← KaehlerDifferential.mapSemilinear_comp_apply, hcomp]
  constructor
  · rintro ⟨ω, hω⟩
    refine ⟨KaehlerDifferential.mapSemilinear eInt.toAlgHom ω, ?_⟩
    rw [← hcomm, hω, hη_eq]
  · rintro ⟨ω, hω⟩
    refine ⟨KaehlerDifferential.mapSemilinear eInt.symm.toAlgHom ω, ?_⟩
    apply_fun KaehlerDifferential.mapSemilinear e.toAlgHom using fun a b hab ↦ by
      have hab' := congrArg (KaehlerDifferential.mapSemilinear e.symm.toAlgHom) hab
      simpa only [KaehlerDifferential.mapSemilinear_symm_apply_apply] using hab'
    rw [hcomm, KaehlerDifferential.mapSemilinear_apply_symm_apply, hω, ← hη_eq]

theorem mem_range_kaehlerOfDiffSection_chartZero_iff [PerfectField k] (η : Ω[F⁄k]) :
    η ∈ Set.range (kaehlerOfDiffSection hxt (chartZero hF hx)) ↔
      ∀ P : Place k F, x⁻¹ ∈ P.integers → η ∈ (KaehlerDifferential.map k k P.integers F).range := by
  rw [mem_range_kaehlerOfDiffSection_iff]
  constructor
  · intro hη P hP
    obtain ⟨p, hp⟩ := (equivPlace hxt).surjective P
    exact hp ▸ hη p ((mem_chartZero_iff hxt p).mpr (hp.symm ▸ hP))
  · intro hη p hp
    exact hη (equivPlace hxt p) ((mem_chartZero_iff hxt p).mp hp)

theorem mem_range_kaehlerOfDiffSection_chartInfty_iff [PerfectField k] (η : Ω[F⁄k]) :
    η ∈ Set.range (kaehlerOfDiffSection hxt (chartInfty hF hx)) ↔
      ∀ P : Place k F, x ∈ P.integers → η ∈ (KaehlerDifferential.map k k P.integers F).range := by
  rw [mem_range_kaehlerOfDiffSection_iff]
  constructor
  · intro hη P hP
    obtain ⟨p, hp⟩ := (equivPlace hxt).surjective P
    exact hp ▸ hη p ((mem_chartInfty_iff hxt p).mpr (hp.symm ▸ hP))
  · intro hη p hp
    exact hη (equivPlace hxt p) ((mem_chartInfty_iff hxt p).mp hp)

theorem mem_range_kaehlerOfDiffSection_chartOverlap_iff [PerfectField k] (η : Ω[F⁄k]) :
    η ∈ Set.range (kaehlerOfDiffSection hxt (chartOverlap hF hx)) ↔
      ∀ P : Place k F, x⁻¹ ∈ P.integers → x ∈ P.integers →
        η ∈ (KaehlerDifferential.map k k P.integers F).range := by
  rw [mem_range_kaehlerOfDiffSection_iff]
  constructor
  · intro hη P hP0 hPInf
    obtain ⟨p, hp⟩ := (equivPlace hxt).surjective P
    exact hp ▸ hη p ((mem_chartOverlap_iff hxt p).mpr ⟨hp.symm ▸ hP0, hp.symm ▸ hPInf⟩)
  · intro hη p hp
    obtain ⟨h0, hInf⟩ := (mem_chartOverlap_iff hxt p).mp hp
    exact hη (equivPlace hxt p) h0 hInf

theorem mem_range_kaehlerOfDiffSection_top_iff [PerfectField k]
    [Nonempty (⊤ : (twoChartModel hF hx).Opens)] (η : Ω[F⁄k]) :
    η ∈ Set.range (kaehlerOfDiffSection hxt (⊤ : (twoChartModel hF hx).Opens)) ↔
      ∀ P : Place k F, η ∈ (KaehlerDifferential.map k k P.integers F).range := by
  rw [mem_range_kaehlerOfDiffSection_iff]
  constructor
  · intro hη P
    obtain ⟨p, hp⟩ := (equivPlace hxt).surjective P
    exact hp ▸ hη p trivial
  · intro hη p _
    exact hη (equivPlace hxt p)

/-- The unique differential section on `U` corresponding to a Kähler differential `η : Ω[F⁄k]`
regular on `U`. -/
noncomputable def diffSectionOfKaehler (U : (twoChartModel hF hx).Opens) [Nonempty U]
    (η : Ω[F⁄k]) (hη : η ∈ Set.range (kaehlerOfDiffSection hxt U)) :
    Γ((twoChartModel hF hx).relativeDifferentials k, U) :=
  Classical.choose hη

@[simp]
theorem kaehlerOfDiffSection_diffSectionOfKaehler (U : (twoChartModel hF hx).Opens) [Nonempty U]
    (η : Ω[F⁄k]) (hη : η ∈ Set.range (kaehlerOfDiffSection hxt U)) :
    kaehlerOfDiffSection hxt U (diffSectionOfKaehler hxt U η hη) = η :=
  Classical.choose_spec hη

end DifferentialSections

end Papers.arxiv_2511_19696
