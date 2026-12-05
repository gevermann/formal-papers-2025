module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Ferri, Youichi Shibukawa, "Structure
   groupoids of quiver-theoretic Yang–Baxter maps", arXiv:2503.10327,
   https://arxiv.org/abs/2503.10327, DOI: https://doi.org/10.1016/j.jalgebra.2025.10.045. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_10327/README.md.
-/

public import Papers.arxiv_2503_10327.YBMStructCat

/-!
# Garside Structure of the YBM Structure Category

Formalization of Theorem `teo:Garside-structure` (Section 5.2.4) of Davide Ferri and Youichi
Shibukawa, *Structure groupoids of quiver-theoretic Yang--Baxter maps* (`arXiv:2503.10327`):
embedding of the underlying quiver `V` into `StructCat σ`, quadratic isoperimetric inequality for
`ybmStarRel` (i), absence of nontrivial isomorphisms (ii), left-cancellativity (iii), unique
conditional right-LCMs with complement `⋆` (iv), Noetherianity (v), atom characterization (vi),
minimal Garside family `ybmGarsideFamily` (vii), and the joint witness
`witness_codiscreteBoolXorYBM_garside`. All declarations live inside
`namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Equivalence transport lemmas**: `isoStructCat_isIso_iff`,
  `isoStructCat_eq_id_of_inverse_isIso`, `isoStructCat_leftDiv_iff`, `isoStructCat_isRightLcm_iff`,
  `isoStructCat_hasCondRightLcms`, `isRightCompl_structCat_of_ne`,
  `isRightCompl_structCat_of_pathStar`, `isoStructCat_isAtom_iff_exists_orig`.
* **Garside structure**: `structCat_of_obj_injective`,
  `structCat_of_total_injective`, `hasQuadraticIsoperimetric_ybmStarRel`,
  `hasNoNontrivialIso_structCat`, `isLeftCancellative_structCat`,
  `hasCondRightLcms_structCat`, `hasUniqueCondRightLcms_structCat`,
  `isRightCompl_structCat_of_eq`, `isNoetherian_structCat`, `ybmAtoms`, `isAtom_structCat_iff`,
  `isAtom_structCat_of_map`, `ybmGarsideFamily`, `isGarsideFamily_ybmGarsideFamily`,
  `ybmGarsideFamily_le`.
* **Witness**: `witness_codiscreteBoolXorYBM_garside`.

## Source correspondence

* `main.tex` (`arXiv:2503.10327`):
  - `\label{teo:Garside-structure}` (embedding `j` and items `i`–`vii`).

## Formalization notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2503_10327

open CategoryTheory CategoryTheory.Garside Quiver

section Transport

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

theorem isoStructCat_isIso_iff (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) :
    IsIso f ↔ IsIso ((isoStructCat hYBM hInv hLND).inverse.map f) := by
  refine ⟨fun _ ↦ Functor.map_isIso (isoStructCat hYBM hInv hLND).inverse f, fun _ ↦ ?_⟩
  have h := Functor.map_isIso (isoStructCat hYBM hInv hLND).functor
    ((isoStructCat hYBM hInv hLND).inverse.map f)
  rwa [isoStructCat_map_left_inv] at h

theorem isoStructCat_eq_id_of_inverse_isIso (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) (hf : IsIso f) :
    Quiver.Star.mk f = Quiver.Star.mk (𝟙 X) := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  have hno := hasNoNontrivialIso_structureCategory (UnitCompletion.star (ybmStar hLND))
    (UnitCompletion.isUnitFamily (ybmStar hLND))
    (UnitCompletion.hasUnitFreeStarCond (ybmStar hLND))
  have hstar := hno.eq_id_of_isIso ((isoStructCat hYBM hInv hLND).inverse.map f)
    ((isoStructCat_isIso_iff hYBM hInv hLND f).mp hf)
  have hXY : X = Y :=
    (congrArg (isoStructCat hYBM hInv hLND).functor.obj (congrArg Sigma.fst hstar)).symm
  subst hXY
  have h1 := isoStructCat_inverse_map_inj hYBM hInv hLND
    ((HasNoNontrivialIso.hom_eq_id_of_isIso
      ((isoStructCat hYBM hInv hLND).inverse.map f)).trans
      ((isoStructCat hYBM hInv hLND).inverse.map_id X).symm)
  rw [h1]

theorem isoStructCat_leftDiv_iff (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y Z : StructCat σ} (f : X ⟶ Y) (g : X ⟶ Z) :
    LeftDiv f g ↔
      LeftDiv ((isoStructCat hYBM hInv hLND).inverse.map f)
        ((isoStructCat hYBM hInv hLND).inverse.map g) := by
  let F := (isoStructCat hYBM hInv hLND).functor
  let G := (isoStructCat hYBM hInv hLND).inverse
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨G.map h, (G.map_comp f h).symm⟩
  · rintro ⟨h', hh'⟩
    refine ⟨F.map h', ?_⟩
    have h1 := congrArg F.map hh'
    rwa [F.map_comp, isoStructCat_map_left_inv, isoStructCat_map_left_inv] at h1

theorem isoStructCat_isRightLcm_iff (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y Z W : StructCat σ}
    (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W) :
    IsRightLcm f g m ↔
      IsRightLcm ((isoStructCat hYBM hInv hLND).inverse.map f)
        ((isoStructCat hYBM hInv hLND).inverse.map g)
        ((isoStructCat hYBM hInv hLND).inverse.map m) := by
  let F := (isoStructCat hYBM hInv hLND).functor
  let G := (isoStructCat hYBM hInv hLND).inverse
  rw [isRightLcm_iff, isRightLcm_iff]
  constructor
  · rintro ⟨⟨hf, hg⟩, hmin⟩
    refine ⟨⟨(isoStructCat_leftDiv_iff hYBM hInv hLND f m).mp hf,
      (isoStructCat_leftDiv_iff hYBM hInv hLND g m).mp hg⟩, fun W' m' hm' ↦ ?_⟩
    let m'' : X ⟶ F.obj W' := F.map m'
    have hm_inv : G.map m'' = m' := isoStructCat_map_right_inv hYBM hInv hLND m'
    have h1 : LeftDiv m m'' := hmin m''
      ⟨(isoStructCat_leftDiv_iff hYBM hInv hLND f m'').mpr (by rw [hm_inv]; exact hm'.1),
       (isoStructCat_leftDiv_iff hYBM hInv hLND g m'').mpr (by rw [hm_inv]; exact hm'.2)⟩
    have h2 := (isoStructCat_leftDiv_iff hYBM hInv hLND m m'').mp h1
    rwa [hm_inv] at h2
  · rintro ⟨⟨hf, hg⟩, hmin⟩
    refine ⟨⟨(isoStructCat_leftDiv_iff hYBM hInv hLND f m).mpr hf,
      (isoStructCat_leftDiv_iff hYBM hInv hLND g m).mpr hg⟩, fun _ m' hm' ↦ ?_⟩
    exact (isoStructCat_leftDiv_iff hYBM hInv hLND m m').mpr
      (hmin (G.map m')
        ⟨(isoStructCat_leftDiv_iff hYBM hInv hLND f m').mp hm'.1,
         (isoStructCat_leftDiv_iff hYBM hInv hLND g m').mp hm'.2⟩)

theorem isoStructCat_hasCondRightLcms (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : HasCondRightLcms (StructCat σ) where
  exists_isRightLcm := by
    let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
    let _ := isWeakRC_ybmStar hYBM hInv hLND
    let _ := isLeftNondegenerateWeakRC_ybmStar hLND
    have hlcm := hasCondRightLcms_structureCategory (UnitCompletion.star (ybmStar hLND))
      (UnitCompletion.isUnitFamily (ybmStar hLND))
      (UnitCompletion.hasUnitFreeStarCond (ybmStar hLND))
    let F := (isoStructCat hYBM hInv hLND).functor
    let G := (isoStructCat hYBM hInv hLND).inverse
    intro X Y Z W f g m hm
    obtain ⟨W', m', hm'⟩ := hlcm.exists_isRightLcm (G.map f) (G.map g) (G.map m)
      ⟨(isoStructCat_leftDiv_iff hYBM hInv hLND f m).mp hm.1,
       (isoStructCat_leftDiv_iff hYBM hInv hLND g m).mp hm.2⟩
    let m₀ : X ⟶ F.obj W' := F.map m'
    have hm_inv : G.map m₀ = m' := isoStructCat_map_right_inv hYBM hInv hLND m'
    refine ⟨F.obj W', m₀, (isoStructCat_isRightLcm_iff hYBM hInv hLND f g m₀).mpr ?_⟩
    rwa [hm_inv]

/-- For distinct co-initial arrows `x, y`, the categorical right complement of `x` over `y` in
`StructCat σ` is `(x ⋆ y)`. -/
theorem isRightCompl_structCat_of_ne (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b c : V} (x : a ⟶ b) (y : a ⟶ c)
    (hne : Quiver.Star.mk x ≠ Quiver.Star.mk y) :
    IsRightCompl ((StructCat.of σ).map x) ((StructCat.of σ).map y)
      ((StructCat.of σ).map (ybmStarTotal hLND x y).2) := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  rw [isRightCompl_iff, isoStructCat_isRightLcm_iff hYBM hInv hLND, Functor.map_comp,
    isoStructCat_inverse_map, isoStructCat_inverse_map, isoStructCat_inverse_map]
  exact (isRightCompl_iff _ _ _).mp (isRightCompl_iota_map_of_star
    (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.isUnitFamily (ybmStar hLND))
    (UnitCompletion.hasUnitFreeStarCond (ybmStar hLND))
    (.orig x : UnitCompletion.of a ⟶ UnitCompletion.of b)
    (.orig y : UnitCompletion.of a ⟶ UnitCompletion.of c)
    (unitCompletion_star_orig_ne_unit hLND x y hne).1)

/-- Transport of `isRightCompl_structureCategory_of_pathStar` along `isoStructCat`. -/
theorem isRightCompl_structCat_of_pathStar (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b c d : UnitCompletion V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) {u : Quiver.Path b d}
    (hp : let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
          pathStar (UnitCompletion.star (ybmStar hLND)) p q = some ⟨d, u⟩) :
    let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
    let qF := CategoryTheory.Quotient.functor
      (unitEquivRel (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.unit (V := V)))
    IsRightCompl
      ((isoStructCat hYBM hInv hLND).functor.map (qF.map (p : (Paths.of _).obj a ⟶ _)))
      ((isoStructCat hYBM hInv hLND).functor.map (qF.map (q : (Paths.of _).obj a ⟶ _)))
      ((isoStructCat hYBM hInv hLND).functor.map (qF.map (u : (Paths.of _).obj b ⟶ _))) := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  let F := (isoStructCat hYBM hInv hLND).functor
  let G := (isoStructCat hYBM hInv hLND).inverse
  let qF := CategoryTheory.Quotient.functor
    (unitEquivRel (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.unit (V := V)))
  have h1 := (isoStructCat_isRightLcm_iff hYBM hInv hLND
    (F.map (qF.map (p : (Paths.of _).obj a ⟶ _)))
    (F.map (qF.map (q : (Paths.of _).obj a ⟶ _)))
    (F.map (qF.map (p : (Paths.of _).obj a ⟶ _)) ≫
      F.map (qF.map (u : (Paths.of _).obj b ⟶ _)))).mpr
  rw [isRightCompl_iff]; apply h1
  rw [Functor.map_comp, isoStructCat_map_right_inv, isoStructCat_map_right_inv,
    isoStructCat_map_right_inv]
  exact (isRightCompl_iff _ _ _).mp (isRightCompl_structureCategory_of_pathStar
    (UnitCompletion.star (ybmStar hLND)) (UnitCompletion.isUnitFamily (ybmStar hLND))
    (UnitCompletion.hasUnitFreeStarCond (ybmStar hLND)) p q hp)

theorem isoStructCat_isAtom_iff_exists_orig (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) :
    IsAtom f ↔ ∃ (x : Quiver.Hom (V := V) X.as Y.as), (StructCat.of σ).map x = f := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  let F := (isoStructCat hYBM hInv hLND).functor
  let G := (isoStructCat hYBM hInv hLND).inverse
  have hatom : IsAtom f ↔ IsAtom (G.map f) := by
    refine ⟨fun hf ↦ ?_, fun hGf ↦ ?_⟩
    · rw [Garside.isAtom_iff] at hf ⊢
      refine ⟨fun hGu ↦ hf.1 ((isoStructCat_isIso_iff hYBM hInv hLND f).mpr hGu),
        fun Z' u' v' huv' ↦ ?_⟩
      have h3 := congrArg F.map huv'
      rw [F.map_comp, isoStructCat_map_left_inv] at h3
      exact (hf.2 (F.map u') (F.map v') h3).imp
        (fun hu ↦ by
          have h4 := (isoStructCat_isIso_iff hYBM hInv hLND (F.map u')).mp hu
          rwa [isoStructCat_map_right_inv] at h4)
        (fun hv ↦ by
          have h4 := (isoStructCat_isIso_iff hYBM hInv hLND (F.map v')).mp hv
          rwa [isoStructCat_map_right_inv] at h4)
    · rw [Garside.isAtom_iff] at hGf ⊢
      refine ⟨fun hf ↦ hGf.1 ((isoStructCat_isIso_iff hYBM hInv hLND f).mp hf),
        fun Z u v huv ↦ ?_⟩
      exact (hGf.2 (G.map u) (G.map v) (by rw [← G.map_comp, huv])).imp
        (fun hu ↦ (isoStructCat_isIso_iff hYBM hInv hLND u).mpr hu)
        (fun hv ↦ (isoStructCat_isIso_iff hYBM hInv hLND v).mpr hv)
  rw [hatom, StructureCategory.isAtom_iff (UnitCompletion.star (ybmStar hLND))
    (UnitCompletion.isUnitFamily (ybmStar hLND))
    (UnitCompletion.hasUnitFreeStarCond (ybmStar hLND))]
  constructor
  · rintro ⟨x, hx, hxf⟩
    have hx_cases :
        (∃ f₀ : (G.obj X).vert.val ⟶ (G.obj Y).vert.val, x = .orig f₀) ∨
          (∃ h : (G.obj X).vert = (G.obj Y).vert,
            x = h ▸ UnitCompletion.unit (G.obj X).vert) := by
      have aux : ∀ {u v : UnitCompletion V} (e : u ⟶ v),
          (∃ f₀ : u.val ⟶ v.val, e = .orig f₀) ∨
            (∃ h : u = v, e = h ▸ UnitCompletion.unit u) := by
        intro u v e; change UnitCompletion.Hom u v at e
        cases e with
        | orig f₀ => exact Or.inl ⟨f₀, rfl⟩
        | unit h => obtain rfl := UnitCompletion.ext h; exact Or.inr ⟨rfl, rfl⟩
      exact aux x
    rcases hx_cases with ⟨x₀, rfl⟩ | ⟨hxy, rfl⟩
    · refine ⟨x₀, ?_⟩
      have h1 : F.map ((StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
          (UnitCompletion.unit (V := V))).map (.orig x₀)) = F.map (G.map f) :=
        congrArg F.map hxf
      have hL : F.map ((StructureCategory.iota (UnitCompletion.star (ybmStar hLND))
          (UnitCompletion.unit (V := V))).map (.orig x₀)) = (StructCat.of σ).map x₀ :=
        isoStructCat_functor_map_orig hYBM hInv hLND x₀
      exact hL.symm.trans (h1.trans (isoStructCat_map_left_inv hYBM hInv hLND f))
    · exfalso; apply hx
      have hunit : ∀ {u v : UnitCompletion V} (h : u = v),
          IsUnitEdge (UnitCompletion.unit (V := V)) (h ▸ UnitCompletion.unit u : u ⟶ v) := by
        rintro _ _ rfl; exact isUnitEdge_self _ _
      exact hunit hxy
  · rintro ⟨x₀, rfl⟩
    let x' : (G.obj X).vert.val ⟶ (G.obj Y).vert.val := x₀
    exact ⟨.orig x',
      by rw [← UnitCompletion.isUnit_iff_isUnitEdge]; exact (UnitCompletion.isUnit_orig x').mp,
      (isoStructCat_inverse_map hYBM hInv hLND x').symm⟩

end Transport

/-! ### Theorem `teo:Garside-structure` for `StructCat σ` -/

section GarsideStructure

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

/-- The canonical prefunctor `StructCat.of σ : V ⥤q StructCat σ` is injective on objects. -/
theorem structCat_of_obj_injective (σ : FixedHom (tensor Q Q) (tensor Q Q)) :
    Function.Injective (StructCat.of σ).obj :=
  fun _ _ h ↦ congrArg (fun X : StructCat σ ↦ X.as) h

/-- Embedding of arrows `Quiver.Total V ↪ Quiver.Total (StructCat σ)` via `StructCat.of σ`. -/
theorem structCat_of_total_injective (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    Function.Injective (fun e : Quiver.Total V ↦
      (⟨(StructCat.of σ).obj e.left, (StructCat.of σ).obj e.right,
        (StructCat.of σ).map e.hom⟩ : Quiver.Total (StructCat σ))) := by
  rintro ⟨a₁, b₁, x₁⟩ ⟨a₂, b₂, x₂⟩ heq
  have ha : a₁ = a₂ := structCat_of_obj_injective σ (congrArg Quiver.Total.left heq)
  have hb : b₁ = b₂ := structCat_of_obj_injective σ (congrArg Quiver.Total.right heq)
  subst ha; subst hb
  have hm : (StructCat.of σ).map x₁ = (StructCat.of σ).map x₂ := by
    obtain ⟨_, _, hhom⟩ := Quiver.Total.ext_iff.mp heq
    exact eq_of_heq hhom
  exact congrArg (Quiver.Total.mk a₁ b₁)
    (isoStructCat_inverse_of_map_inj hYBM hInv hLND hm)

/-- Item `i`: `ybmStarRel hLND` satisfies a quadratic isoperimetric inequality (constant `2`). -/
theorem hasQuadraticIsoperimetric_ybmStarRel (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) :
    HasQuadraticIsoperimetric (ybmStarRel hLND) :=
  (hasQuadraticIsoperimetric_iff_quiverPath (ybmStarRel hLND)).mpr
    ⟨2, fun _ _ p q hpq ↦ exists_elemStepN_ybmStarRel_of_eq hYBM hInv hLND p q hpq⟩

/-- Item `ii`: `StructCat σ` has no nontrivial invertible morphisms. -/
theorem hasNoNontrivialIso_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : HasNoNontrivialIso (StructCat σ) :=
  ⟨fun _ _ e he ↦ isoStructCat_eq_id_of_inverse_isIso hYBM hInv hLND e he⟩

/-- Item `iii`: `StructCat σ` is left-cancellative. -/
theorem isLeftCancellative_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : IsLeftCancellative (StructCat σ) where
  cancel_left {X Y Z} f g₁ g₂ h := by
    let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
    let _ := isWeakRC_ybmStar hYBM hInv hLND
    let _ := isLeftNondegenerateWeakRC_ybmStar hLND
    have hlc := isLeftCancellative_structureCategory (UnitCompletion.star (ybmStar hLND))
      (UnitCompletion.isUnitFamily (ybmStar hLND))
      (UnitCompletion.hasUnitFreeStarCond (ybmStar hLND))
    let G := (isoStructCat hYBM hInv hLND).inverse
    have hg : G.map f ≫ G.map g₁ = G.map f ≫ G.map g₂ := by
      rw [← G.map_comp, ← G.map_comp, h]
    exact isoStructCat_inverse_map_inj hYBM hInv hLND (hlc.cancel_left (G.map f) hg)

/-- `StructCat σ` admits conditional right-LCMs. -/
theorem hasCondRightLcms_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : HasCondRightLcms (StructCat σ) :=
  isoStructCat_hasCondRightLcms hYBM hInv hLND

/-- Item `iv`: `StructCat σ` admits unique conditional right-LCMs. -/
theorem hasUniqueCondRightLcms_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : HasUniqueCondRightLcms (StructCat σ) :=
  let _ := isLeftCancellative_structCat hYBM hInv hLND
  hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso.mpr
    ⟨hasCondRightLcms_structCat hYBM hInv hLND, hasNoNontrivialIso_structCat hYBM hInv hLND⟩

/-- The categorical right complement of an arrow over itself in `StructCat σ` is the identity. -/
theorem isRightCompl_structCat_of_eq (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b : V} (x : a ⟶ b) :
    IsRightCompl ((StructCat.of σ).map x) ((StructCat.of σ).map x)
      (𝟙 ((StructCat.of σ).obj b)) :=
  let _ := isLeftCancellative_structCat hYBM hInv hLND
  isRightCompl_self ((StructCat.of σ).map x)

/-- Item `v`: `StructCat σ` is Noetherian. -/
theorem isNoetherian_structCat (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : IsNoetherian (StructCat σ) := by
  let _ := unitCompletion_isWeakRC_ybmStar hYBM hInv hLND
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isLeftNondegenerateWeakRC_ybmStar hLND
  have hN := isNoetherian_structureCategory (UnitCompletion.star (ybmStar hLND))
    (UnitCompletion.isUnitFamily (ybmStar hLND))
    (UnitCompletion.hasUnitFreeStarCond (ybmStar hLND))
  let G := (isoStructCat hYBM hInv hLND).inverse
  refine ⟨Subrelation.wf
    (r := InvImage TotalProperFactor
      (fun x : Quiver.Total (StructCat σ) ↦
        (⟨G.obj x.left, G.obj x.right, G.map x.hom⟩ :
          Quiver.Total (StructureCategory (UnitCompletion.star (ybmStar hLND))
            (UnitCompletion.unit (V := V))))))
    (fun {x y} hxy ↦ ?_) (InvImage.wf _ hN.wf_factor)⟩
  obtain ⟨u, v, huv, hni⟩ := (properFactor_iff x.hom y.hom).mp hxy
  refine (properFactor_iff (G.map x.hom) (G.map y.hom)).mpr ⟨G.map u, G.map v, ?_, ?_⟩
  · rw [← G.map_comp, ← G.map_comp, huv]
  · exact hni.imp
      (fun hu hGu ↦ hu ((isoStructCat_isIso_iff hYBM hInv hLND u).mpr hGu))
      (fun hv hGv ↦ hv ((isoStructCat_isIso_iff hYBM hInv hLND v).mpr hGv))

/-- Morphism property of original arrow generators `(StructCat.of σ).map x` in `StructCat σ`. -/
def ybmAtoms (σ : FixedHom (tensor Q Q) (tensor Q Q)) : MorphismProperty (StructCat σ) :=
  fun X Y f ↦ ∃ (x : Quiver.Hom (V := V) X.as Y.as), (StructCat.of σ).map x = f

theorem ybmAtoms_def (σ : FixedHom (tensor Q Q) (tensor Q Q)) {X Y : StructCat σ} (f : X ⟶ Y) :
    ybmAtoms σ f ↔ ∃ (x : Quiver.Hom (V := V) X.as Y.as), (StructCat.of σ).map x = f := by rfl

@[simp, grind =] theorem ybmAtoms_iff (σ : FixedHom (tensor Q Q) (tensor Q Q))
    {X Y : StructCat σ} (f : X ⟶ Y) :
    ybmAtoms σ f ↔ ∃ (x : Quiver.Hom (V := V) X.as Y.as), (StructCat.of σ).map x = f := by rfl

theorem ybmAtoms_of_map (σ : FixedHom (tensor Q Q) (tensor Q Q)) {a b : V} (x : a ⟶ b) :
    ybmAtoms σ ((StructCat.of σ).map x) := ⟨x, rfl⟩

/-- Item `vi`: the atoms of `StructCat σ` are precisely the images of original arrows of `Q`. -/
theorem isAtom_structCat_iff (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) :
    IsAtom f ↔ ybmAtoms σ f :=
  (isoStructCat_isAtom_iff_exists_orig hYBM hInv hLND f).trans (ybmAtoms_iff σ f).symm

/-- Every original arrow `x : a ⟶ b` maps to an atom of `StructCat σ`. -/
theorem isAtom_structCat_of_map (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {a b : V} (x : a ⟶ b) :
    IsAtom ((StructCat.of σ).map x) :=
  (isAtom_structCat_iff hYBM hInv hLND _).mpr (ybmAtoms_of_map σ x)

/-- Canonical Garside family of `StructCat σ`: the closure of `ybmAtoms σ` under right-LCMs. -/
def ybmGarsideFamily (σ : FixedHom (tensor Q Q) (tensor Q Q)) : MorphismProperty (StructCat σ) :=
  rightLcmClosure (ybmAtoms σ)

theorem ybmGarsideFamily_def (σ : FixedHom (tensor Q Q) (tensor Q Q)) :
    ybmGarsideFamily σ = rightLcmClosure (ybmAtoms σ) := by rfl

@[simp, grind =] theorem ybmGarsideFamily_iff (σ : FixedHom (tensor Q Q) (tensor Q Q))
    {X Y : StructCat σ} (f : X ⟶ Y) :
    ybmGarsideFamily σ f ↔ rightLcmClosure (ybmAtoms σ) f := by rfl

private def ofPath (σ : FixedHom (tensor Q Q) (tensor Q Q)) {a : V} :
    ∀ {b : V}, Quiver.Path a b → Quiver.Path ((StructCat.of σ).obj a) ((StructCat.of σ).obj b)
  | _, .nil => .nil
  | _, .cons p e => (ofPath σ p).cons ((StructCat.of σ).map e)

private lemma pathAll_ofPath (σ : FixedHom (tensor Q Q) (tensor Q Q)) {a b : V}
    (p : Quiver.Path a b) : PathAll (ybmAtoms σ) (ofPath σ p) := by
  induction p with
  | nil => simp [ofPath, pathAll_nil]
  | cons p e ih => simp only [ofPath, pathAll_cons]; exact ⟨ih, ybmAtoms_of_map σ e⟩

private lemma composePath_ofPath (σ : FixedHom (tensor Q Q) (tensor Q Q)) {a b : V}
    (p : Quiver.Path a b) :
    composePath (ofPath σ p) =
      (CategoryTheory.Quotient.functor (structRel σ)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) := by
  induction p with
  | nil => exact ((CategoryTheory.Quotient.functor (structRel σ)).map_id _).symm
  | cons p e ih =>
    simp only [ofPath, composePath_cons, ih]
    rw [← Quiver.Path.comp_toPath_eq_cons]
    exact ((CategoryTheory.Quotient.functor (structRel σ)).map_comp
      (p : (Paths.of V).obj a ⟶ _) (e.toPath : (Paths.of V).obj _ ⟶ _)).symm

private lemma isGenerating_ybmAtoms (σ : FixedHom (tensor Q Q) (tensor Q Q)) :
    IsGenerating (ybmAtoms σ) := by
  rw [isGenerating_iff]; intro X Y f
  obtain ⟨p_raw, rfl⟩ := (CategoryTheory.Quotient.functor (structRel σ)).map_surjective f
  exact ⟨ofPath σ p_raw, pathAll_ofPath σ p_raw, composePath_ofPath σ p_raw⟩

/-- Item `vii` (part 1): `ybmGarsideFamily σ` is a Garside family for `StructCat σ`. -/
theorem isGarsideFamily_ybmGarsideFamily (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) : IsGarsideFamily (ybmGarsideFamily σ) := by
  let _ := isLeftCancellative_structCat hYBM hInv hLND
  let _ := isNoetherian_structCat hYBM hInv hLND
  let _ := hasUniqueCondRightLcms_structCat hYBM hInv hLND
  let _ := hasNoNontrivialIso_structCat hYBM hInv hLND
  rw [ybmGarsideFamily_def]
  refine isGarsideFamily_rightLcmClosure (isGenerating_ybmAtoms σ) ?_
  intro X Y Z W f g h hf hg hh
  obtain ⟨x, rfl⟩ := hf; obtain ⟨y, rfl⟩ := hg
  by_cases hxy : Quiver.Star.mk x = Quiver.Star.mk y
  · obtain ⟨hYZ, hxy'⟩ := Sigma.mk.inj hxy
    obtain rfl : Y = Z := congrArg (StructCat.of σ).obj hYZ
    obtain rfl : y = x := (eq_of_heq hxy').symm
    obtain ⟨_, hh_eq⟩ := Sigma.mk.inj (IsRightCompl.unique (h₁ := Quiver.Star.mk h)
      (h₂ := Quiver.Star.mk (𝟙 Y)) hh (isRightCompl_self _))
    subst W; obtain rfl : h = 𝟙 Y := eq_of_heq hh_eq; exact Or.inl inferInstance
  · obtain ⟨hW, hh_eq⟩ := Sigma.mk.inj (IsRightCompl.unique (h₁ := Quiver.Star.mk h)
      (h₂ := Quiver.Star.mk ((StructCat.of σ).map (ybmStarTotal hLND x y).2))
      hh (isRightCompl_structCat_of_ne hYBM hInv hLND x y hxy))
    obtain rfl : W = (StructCat.of σ).obj (ybmStarTotal hLND x y).1 := hW
    exact Or.inr ⟨(ybmStarTotal hLND x y).2, (eq_of_heq hh_eq).symm⟩

/-- Item `vii` (part 2): `ybmGarsideFamily σ` is the smallest Garside family for `StructCat σ`
containing the atoms `ybmAtoms σ` and all identities. -/
theorem ybmGarsideFamily_le (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) {G : MorphismProperty (StructCat σ)}
    (hG : IsGarsideFamily G) (hSG : ybmAtoms σ ≤ G) (hGid : ∀ X : StructCat σ, G (𝟙 X)) :
    ybmGarsideFamily σ ≤ G :=
  let _ := isLeftCancellative_structCat hYBM hInv hLND
  let _ := hasNoNontrivialIso_structCat hYBM hInv hLND
  rightLcmClosure_le hG (isRightIsoClosed_of_hasNoNontrivialIso G) hSG hGid

end GarsideStructure

/-! ### Joint Satisfiability Witness -/

section Witnesses

/-- Joint satisfiability witness on the nontrivial braided quiver `codiscreteBoolXorYBM`:
weak RLC-system structure, Garside structure-category properties, quadratic isoperimetric
inequality, minimal Garside family, and explicit atom inhabitation. -/
theorem witness_codiscreteBoolXorYBM_garside :
    Nontrivial (StructCat codiscreteBoolXorYBM) ∧
    IsWeakRLC (ybmStar isLeftNondegenerate_codiscreteBoolXorYBM)
      (ybmLStar isRightNondegenerate_codiscreteBoolXorYBM) ∧
    HasQuadraticIsoperimetric (ybmStarRel isLeftNondegenerate_codiscreteBoolXorYBM) ∧
    HasNoNontrivialIso (StructCat codiscreteBoolXorYBM) ∧
    IsLeftCancellative (StructCat codiscreteBoolXorYBM) ∧
    HasUniqueCondRightLcms (StructCat codiscreteBoolXorYBM) ∧
    IsNoetherian (StructCat codiscreteBoolXorYBM) ∧
    IsGarsideFamily (ybmGarsideFamily codiscreteBoolXorYBM) ∧
    IsAtom ((StructCat.of codiscreteBoolXorYBM).map
      (show (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩ from ())) := by
  have hYBM := isYangBaxterMap_codiscreteBoolXorYBM
  have hInv := isInvolutive_codiscreteBoolXorYBM
  have hND := isNondegenerate_codiscreteBoolXorYBM
  have hnt : Nontrivial (StructCat codiscreteBoolXorYBM) :=
    ⟨⟨(StructCat.of codiscreteBoolXorYBM).obj ⟨false⟩,
      (StructCat.of codiscreteBoolXorYBM).obj ⟨true⟩,
      fun h ↦ Bool.false_ne_true
        (congrArg Codiscrete.as (structCat_of_obj_injective codiscreteBoolXorYBM h))⟩⟩
  exact ⟨hnt,
    isWeakRLC_ybmStar_ybmLStar hYBM hInv hND,
    hasQuadraticIsoperimetric_ybmStarRel hYBM hInv hND.1,
    hasNoNontrivialIso_structCat hYBM hInv hND.1,
    isLeftCancellative_structCat hYBM hInv hND.1,
    hasUniqueCondRightLcms_structCat hYBM hInv hND.1,
    isNoetherian_structCat hYBM hInv hND.1,
    isGarsideFamily_ybmGarsideFamily hYBM hInv hND.1,
    isAtom_structCat_of_map hYBM hInv hND.1
      (show (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩ from ())⟩

end Witnesses

end Papers.arxiv_2503_10327
