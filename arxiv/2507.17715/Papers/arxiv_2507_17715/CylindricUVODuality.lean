module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Canonical completion and
   duality for cylindric ortholattices and cylindric Boolean algebras", arXiv:2507.17715 (v1),
   https://arxiv.org/abs/2507.17715. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Equivalence
public import Papers.arxiv_2507_17715.TopologicalRepresentation

/-!
# Cylindric UVO-Maps, Contravariant Functors, and Categorical Duality

Formalizes UVO-maps, monadic UVO-maps, `I`-dimensional cylindric UVO-maps, the category
$\mathcal{CUVO}$ (`CylindricUVOSpaceCat`), Bimbó's preimage preservation on $\mathcal{COB}$, the
contravariant functors $\mathcal{A}_F \colon \mathcal{CUVO} \to \mathcal{COL}$ and
$\mathcal{S}_F \colon \mathcal{COL} \to \mathcal{CUVO}$, and the categorical dual equivalence
$\mathcal{COL}^{\mathrm{op}} \simeq \mathcal{CUVO}$ from Section 6 of Joseph McDonald, *Canonical
completion and duality for cylindric ortholattices and cylindric Boolean algebras*
(`arXiv:2507.17715v1`), formalized under standard Lean axioms. The paper's specialization order
$z \leqslant w$ coincides with `w ⤳ z` (`Specializes w z`), so condition 3 ($z \leqslant f(x)$) is
formalized as `f x ⤳ z`.

## Main declarations

- `IsUVOMap`, `IsUVOMap.preimage_orthCompl`, `IsUVOMap.isBiorthoClosed_preimage`,
  `IsUVOMap.isCoBiortho_preimage`: UVO-maps and Bimbó's preimage preservation.
- `IsMonadicUVOMap`, `IsCylindricUVOMap`, `CylindricUVOMap`, `CylindricUVOSpaceCat`: monadic and
  `I`-dimensional cylindric UVO-maps, bundled morphisms, and the category $\mathcal{CUVO}$.
- `CylindricUVOMap.coBiorthoCylindricHom`, `cylindricUVOSpaceToCylindricOrtholatticeOp`:
  contravariant algebra functor $\mathcal{A}_F$ into $\mathcal{COL}^{\mathrm{op}}$.
- `OrthoProperFilter.comap`, `OrthoProperFilter.pushforwardFilter`,
  `OrthoProperFilter.isUVOMap_comap`, `OrthoProperFilter.isMonadicUVOMap_comap`,
  `OrthoProperFilter.isCylindricUVOMap_comap`, `OrthoProperFilter.spectrumCylindricUVOMap`,
  `cylindricOrtholatticeOpToCylindricUVOSpace`: contravariant spectrum functor $\mathcal{S}_F$.
- `basicSetCylindricEquiv_naturality`, `pointSpectrumCylindricUVORelHomeomorph_naturality`,
  `basicSetCylindricOrtholatticeIso`, `cylindricUVODualityUnitIso`,
  `cylindricUVODualityCounitIso`, `cylindricOrtholatticeOpEquivCylindricUVOSpace`,
  `mol12ProdSetFin2_cylindricUVODuality_witness`: naturality squares, unit/counit isomorphisms,
  categorical dual equivalence $\mathcal{COL}^{\mathrm{op}} \simeq \mathcal{CUVO}$, and witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.17715v1`, Section 6):

- `\label{cuvo map}` and $\mathcal{CUVO}$ (lines 495–508): `IsUVOMap`, `IsMonadicUVOMap`,
  `IsCylindricUVOMap`, `CylindricUVOMap`, `CylindricUVOSpaceCat`,
  `CylindricUVOSpaceCat.isoOfCylindricUVORelHomeomorph`,
  `CylindricUVOSpaceCat.cylindricUVORelHomeomorphOfIso`.
- `\label{prop1 spectral map}` (lines 509–514): `IsUVOMap.preimage_orthCompl`,
  `IsUVOMap.isBiorthoClosed_preimage`, `IsUVOMap.isCoBiortho_preimage`.
- `\label{continuous to homomorphism}` (lines 515–532): `CylindricUVOMap.coBiorthoCylindricHom`,
  `cylindricUVOSpaceToCylindricOrtholatticeOp`.
- `\label{functors}` (lines 535–559): `OrthoProperFilter.comap`,
  `OrthoProperFilter.pushforwardFilter`, `OrthoProperFilter.isUVOMap_comap`,
  `OrthoProperFilter.isMonadicUVOMap_comap`, `OrthoProperFilter.isCylindricUVOMap_comap`,
  `OrthoProperFilter.spectrumCylindricUVOMap`, `cylindricOrtholatticeOpToCylindricUVOSpace`.
- Main duality theorem and diagrams (lines 566–587): `basicSetCylindricEquiv_naturality`,
  `pointSpectrumCylindricUVORelHomeomorph_naturality`, `cylindricUVODualityUnitIso`,
  `cylindricUVODualityCounitIso`, `cylindricOrtholatticeOpEquivCylindricUVOSpace`,
  `mol12ProdSetFin2_cylindricUVODuality_witness`.

-/

@[expose] public section

namespace Papers.arxiv_2507_17715

open CategoryTheory Opposite
open scoped SetRel
open MonadicOrtholattice DiagFreeCylindricOrtholattice CylindricOrtholattice
  DiagFreeCylindricOrthoframe CylindricOrthoframe

universe u v

/-! ### UVO-maps and Bimbó's preimage preservation -/

section UVOMap
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [UVOSpace X] [UVOSpace Y] [UVOSpace Z]

/-- A map `f : X → Y` between upper Vietoris orthospaces is a *UVO-map* (`IsUVOMap f`) if `f` is
a spectral map, preserves non-orthogonality (`¬ x ⊥ y → ¬ f x ⊥ f y`), and lifts `¬ z ⊥ f y` to
some `x : X` with `¬ x ⊥ y` and `f x ⤳ z`. -/
def IsUVOMap (f : X → Y) : Prop :=
  IsSpectralMap f ∧
    (∀ ⦃x y : X⦄, ¬ x ~[Orthoframe.perp] y → ¬ f x ~[Orthoframe.perp] f y) ∧
    ∀ ⦃z : Y⦄ ⦃y : X⦄, ¬ z ~[Orthoframe.perp] f y → ∃ x : X, ¬ x ~[Orthoframe.perp] y ∧ f x ⤳ z
lemma isUVOMap_def (f : X → Y) :
    IsUVOMap f = (IsSpectralMap f ∧
      (∀ ⦃x y : X⦄, ¬ x ~[Orthoframe.perp] y → ¬ f x ~[Orthoframe.perp] f y) ∧
      ∀ ⦃z : Y⦄ ⦃y : X⦄, ¬ z ~[Orthoframe.perp] f y →
        ∃ x : X, ¬ x ~[Orthoframe.perp] y ∧ f x ⤳ z) := rfl
@[grind =] lemma isUVOMap_iff {f : X → Y} :
    IsUVOMap f ↔ IsSpectralMap f ∧
      (∀ ⦃x y : X⦄, ¬ x ~[Orthoframe.perp] y → ¬ f x ~[Orthoframe.perp] f y) ∧
      ∀ ⦃z : Y⦄ ⦃y : X⦄, ¬ z ~[Orthoframe.perp] f y →
        ∃ x : X, ¬ x ~[Orthoframe.perp] y ∧ f x ⤳ z := Iff.rfl
/-- The identity map on any `UVOSpace` is a UVO-map. -/
theorem isUVOMap_id : IsUVOMap (_root_.id : X → X) :=
  ⟨isSpectralMap_id, fun _ _ h ↦ h, fun z _ h ↦ ⟨z, h, specializes_rfl⟩⟩

namespace IsUVOMap
/-- Every UVO-map is a spectral map. -/
theorem isSpectralMap {f : X → Y} (hf : IsUVOMap f) : IsSpectralMap f := hf.1
/-- Every UVO-map is continuous. -/
theorem continuous {f : X → Y} (hf : IsUVOMap f) : Continuous f := hf.1.continuous
lemma map_not_perp {f : X → Y} (hf : IsUVOMap f) {x y : X}
    (hxy : ¬ x ~[Orthoframe.perp] y) : ¬ f x ~[Orthoframe.perp] f y := hf.2.1 hxy
lemma perp_of_map_perp {f : X → Y} (hf : IsUVOMap f) {x y : X}
    (h : f x ~[Orthoframe.perp] f y) : x ~[Orthoframe.perp] y := by
  by_contra hnot; exact hf.map_not_perp hnot h
lemma exists_not_perp_specializes {f : X → Y} (hf : IsUVOMap f) {z : Y} {y : X}
    (hzy : ¬ z ~[Orthoframe.perp] f y) : ∃ x : X, ¬ x ~[Orthoframe.perp] y ∧ f x ⤳ z := hf.2.2 hzy
/-- Composition of UVO-maps is a UVO-map. -/
theorem comp {g : Y → Z} {f : X → Y} (hg : IsUVOMap g) (hf : IsUVOMap f) : IsUVOMap (g ∘ f) := by
  refine ⟨hg.isSpectralMap.comp hf.isSpectralMap,
    fun _ _ hxy ↦ hg.map_not_perp (hf.map_not_perp hxy), fun w y hwy ↦ ?_⟩
  obtain ⟨z, hzy, hgzw⟩ := hg.exists_not_perp_specializes hwy
  obtain ⟨x, hxy, hfxz⟩ := hf.exists_not_perp_specializes hzy
  exact ⟨x, hxy, (hfxz.map hg.continuous).trans hgzw⟩
/-- Bimbó's preimage polarity identity: for any UVO-map `f : X → Y` and biorthogonally closed
subset `U ⊆ Y`, `f ⁻¹' (Orthoframe.orthCompl U) = Orthoframe.orthCompl (f ⁻¹' U)`. -/
theorem preimage_orthCompl {f : X → Y} (hf : IsUVOMap f) {U : Set Y}
    (hU : Orthoframe.IsBiorthoClosed U) :
    f ⁻¹' Orthoframe.orthCompl U = Orthoframe.orthCompl (f ⁻¹' U) := by
  ext y; simp only [Set.mem_preimage, Orthoframe.mem_orthCompl_iff]
  refine ⟨fun hy x hxU ↦ hf.perp_of_map_perp (hy (f x) hxU), fun hy z hzU ↦ ?_⟩
  by_contra hnot
  obtain ⟨x, hxy, hfxz⟩ := hf.exists_not_perp_specializes (Orthoframe.perp_comm.not.mp hnot)
  exact hxy (Orthoframe.perp_symm
    (hy x (UVOSpace.mem_of_specializes_of_isBiorthoClosed hU hfxz hzU)))
/-- Preimage under a UVO-map preserves biorthogonally closed subsets. -/
theorem isBiorthoClosed_preimage {f : X → Y} (hf : IsUVOMap f) {U : Set Y}
    (hU : Orthoframe.IsBiorthoClosed U) : Orthoframe.IsBiorthoClosed (f ⁻¹' U) := by
  rw [Orthoframe.isBiorthoClosed_iff, ← hf.preimage_orthCompl hU,
    ← hf.preimage_orthCompl (Orthoframe.isBiorthoClosed_orthCompl U), hU]
/-- Preimage under a UVO-map preserves `IsCoBiortho`. -/
theorem isCoBiortho_preimage {f : X → Y} (hf : IsUVOMap f) {U : Set Y}
    (hU : IsCoBiortho U) : IsCoBiortho (f ⁻¹' U) :=
  ⟨hf.isSpectralMap.isCompact_preimage_of_isOpen hU.2.1 hU.1,
    hU.2.1.preimage hf.continuous, hf.isBiorthoClosed_preimage hU.2.2⟩
end IsUVOMap

/-- Every relational homeomorphism of UVO-spaces is a UVO-map. -/
theorem UVORelHomeomorph.isUVOMap (e : UVORelHomeomorph X Y) : IsUVOMap e := by
  refine ⟨⟨e.continuous, fun U _ hUc ↦ ?_⟩,
    fun _ _ hxy hperp ↦ hxy (e.map_perp_iff.mp hperp), fun z y hzy ↦ ?_⟩
  · have hEq : e ⁻¹' U = e.symm '' U := Set.ext fun x ↦
      ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
        by rintro ⟨y, hy, rfl⟩; simpa only [Set.mem_preimage, e.apply_symm_apply] using hy⟩
    exact hEq ▸ hUc.image e.toHomeomorph.continuous_invFun
  · refine ⟨e.symm z, fun hperp ↦ hzy ?_, by rw [e.apply_symm_apply]⟩
    simpa only [e.apply_symm_apply] using e.map_perp_iff.mpr hperp
end UVOMap

/-! ### Monadic and `I`-dimensional cylindric UVO-maps and `CylindricUVOSpaceCat` -/

section MonadicUVOMap
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MonadicUVOSpace X] [MonadicUVOSpace Y] [MonadicUVOSpace Z]

/-- A map `f : X → Y` between monadic UVO-spaces is a *monadic UVO-map* (`IsMonadicUVOMap f`) if
`f` is a UVO-map and `f ⁻¹'` commutes with `MonadicOrthoframe.rel.image` on `CoBiortho Y`. -/
def IsMonadicUVOMap (f : X → Y) : Prop :=
  IsUVOMap f ∧ ∀ U : CoBiortho Y,
    MonadicOrthoframe.rel.image (f ⁻¹' (U : Set Y)) =
      f ⁻¹' (MonadicOrthoframe.rel.image (U : Set Y))
lemma isMonadicUVOMap_def (f : X → Y) :
    IsMonadicUVOMap f = (IsUVOMap f ∧ ∀ U : CoBiortho Y,
      MonadicOrthoframe.rel.image (f ⁻¹' (U : Set Y)) =
        f ⁻¹' (MonadicOrthoframe.rel.image (U : Set Y))) := rfl
@[grind =] lemma isMonadicUVOMap_iff {f : X → Y} :
    IsMonadicUVOMap f ↔ IsUVOMap f ∧ ∀ U : CoBiortho Y,
      MonadicOrthoframe.rel.image (f ⁻¹' (U : Set Y)) =
        f ⁻¹' (MonadicOrthoframe.rel.image (U : Set Y)) := Iff.rfl
/-- The identity map on any `MonadicUVOSpace` is a monadic UVO-map. -/
theorem isMonadicUVOMap_id : IsMonadicUVOMap (_root_.id : X → X) := ⟨isUVOMap_id, fun _ ↦ rfl⟩
/-- Composition of monadic UVO-maps is a monadic UVO-map. -/
theorem IsMonadicUVOMap.comp {g : Y → Z} {f : X → Y} (hg : IsMonadicUVOMap g)
    (hf : IsMonadicUVOMap f) : IsMonadicUVOMap (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun U ↦ ?_⟩
  let V : CoBiortho Y :=
    CoBiortho.mk (g ⁻¹' (U : Set Z)) (hg.1.isCoBiortho_preimage U.isCoBiortho)
  change MonadicOrthoframe.rel.image (f ⁻¹' (V : Set Y)) =
    f ⁻¹' (g ⁻¹' (MonadicOrthoframe.rel.image (U : Set Z)))
  rw [hf.2 V, ← hg.2 U]; rfl
/-- Every monadic UVO-map preserves the accessibility relation `MonadicOrthoframe.rel`. -/
theorem IsMonadicUVOMap.map_rel {f : X → Y} (hf : IsMonadicUVOMap f) {x₁ x₂ : X}
    (hrel : x₁ ~[MonadicOrthoframe.rel] x₂) : f x₁ ~[MonadicOrthoframe.rel] f x₂ := by
  by_contra hnot
  obtain ⟨V, hfx₁, hfx₂⟩ := MonadicUVOSpace.exists_coBiortho_of_not_rel hnot
  have hx₂ : x₂ ∈ MonadicOrthoframe.rel.image (f ⁻¹' (V : Set Y)) := ⟨x₁, hfx₁, hrel⟩
  rw [hf.2 V] at hx₂; exact hfx₂ (Orthoframe.subset_orthCompl_orthCompl _ hx₂)
/-- Every relational homeomorphism of monadic UVO-spaces is a monadic UVO-map. -/
theorem MonadicUVORelHomeomorph.isMonadicUVOMap (e : MonadicUVORelHomeomorph X Y) :
    IsMonadicUVOMap e := by
  refine ⟨e.toUVORelHomeomorph.isUVOMap, fun U ↦ Set.ext fun x ↦ ?_⟩
  simp only [SetRel.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨x₀, hx₀, hrel⟩ ↦ ⟨e x₀, hx₀, e.map_rel_iff.mpr hrel⟩,
    fun ⟨y₀, hy₀, hrel⟩ ↦ ⟨e.symm y₀, by simpa only [e.apply_symm_apply] using hy₀,
      e.map_rel_iff.mp (by simpa only [e.apply_symm_apply] using hrel)⟩⟩
end MonadicUVOMap

section CylindricUVOMapPred
variable {I X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CylindricUVOSpace I X] [CylindricUVOSpace I Y] [CylindricUVOSpace I Z]

variable (I) in
/-- A map `f : X → Y` between `I`-dimensional cylindric UVO-spaces is an *`I`-dimensional
cylindric UVO-map* (`IsCylindricUVOMap I f`) if `f` is a UVO-map, `f ⁻¹'` commutes with
`(orthoRel i).image` on `CoBiortho Y`, and `f ⁻¹' (orthoDiag i k) = orthoDiag i k`. -/
def IsCylindricUVOMap (f : X → Y) : Prop :=
  IsUVOMap f ∧
    (∀ (i : I) (U : CoBiortho Y),
      (orthoRel i).image (f ⁻¹' (U : Set Y)) = f ⁻¹' ((orthoRel i).image (U : Set Y))) ∧
    ∀ i k : I, f ⁻¹' (orthoDiag (I := I) i k) = orthoDiag (I := I) i k
variable (I) in
lemma isCylindricUVOMap_def (f : X → Y) :
    IsCylindricUVOMap I f = (IsUVOMap f ∧
      (∀ (i : I) (U : CoBiortho Y),
        (orthoRel i).image (f ⁻¹' (U : Set Y)) = f ⁻¹' ((orthoRel i).image (U : Set Y))) ∧
      ∀ i k : I, f ⁻¹' (orthoDiag (I := I) i k) = orthoDiag (I := I) i k) := rfl
variable (I) in
@[grind =] lemma isCylindricUVOMap_iff {f : X → Y} :
    IsCylindricUVOMap I f ↔ IsUVOMap f ∧
      (∀ (i : I) (U : CoBiortho Y),
        (orthoRel i).image (f ⁻¹' (U : Set Y)) = f ⁻¹' ((orthoRel i).image (U : Set Y))) ∧
      ∀ i k : I, f ⁻¹' (orthoDiag (I := I) i k) = orthoDiag (I := I) i k := Iff.rfl
/-- The identity map on any `CylindricUVOSpace I X` is an `I`-dimensional cylindric UVO-map. -/
theorem isCylindricUVOMap_id : IsCylindricUVOMap I (_root_.id : X → X) :=
  ⟨isUVOMap_id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

namespace IsCylindricUVOMap
lemma isUVOMap {f : X → Y} (hf : IsCylindricUVOMap I f) : IsUVOMap f := hf.1
lemma continuous {f : X → Y} (hf : IsCylindricUVOMap I f) : Continuous f := hf.1.continuous
lemma isSpectralMap {f : X → Y} (hf : IsCylindricUVOMap I f) : IsSpectralMap f :=
  hf.1.isSpectralMap
lemma image_preimage {f : X → Y} (hf : IsCylindricUVOMap I f) (i : I) (U : CoBiortho Y) :
    (orthoRel i).image (f ⁻¹' (U : Set Y)) = f ⁻¹' ((orthoRel i).image (U : Set Y)) := hf.2.1 i U
lemma preimage_orthoDiag {f : X → Y} (hf : IsCylindricUVOMap I f) (i k : I) :
    f ⁻¹' (orthoDiag (I := I) i k) = orthoDiag (I := I) i k := hf.2.2 i k
lemma isMonadicUVOMap {f : X → Y} (hf : IsCylindricUVOMap I f) (i : I) :
    @IsMonadicUVOMap X Y _ _ (DiagFreeCylindricUVOSpace.monadicUVOSpace (I := I) i)
      (DiagFreeCylindricUVOSpace.monadicUVOSpace (I := I) i) f :=
  ⟨hf.isUVOMap, hf.image_preimage i⟩
/-- Every `I`-dimensional cylindric UVO-map preserves `orthoRel i`. -/
theorem map_orthoRel {f : X → Y} (hf : IsCylindricUVOMap I f) {i : I} {x₁ x₂ : X}
    (hrel : x₁ ~[orthoRel (I := I) i] x₂) : f x₁ ~[orthoRel (I := I) i] f x₂ :=
  @IsMonadicUVOMap.map_rel X Y _ _ (DiagFreeCylindricUVOSpace.monadicUVOSpace (I := I) i)
    (DiagFreeCylindricUVOSpace.monadicUVOSpace (I := I) i) f (hf.isMonadicUVOMap i) x₁ x₂ hrel
lemma mem_orthoDiag_iff {f : X → Y} (hf : IsCylindricUVOMap I f) {i k : I} {x : X} :
    f x ∈ orthoDiag (I := I) i k ↔ x ∈ orthoDiag (I := I) i k :=
  Set.ext_iff.mp (hf.preimage_orthoDiag i k) x
/-- Composition of `I`-dimensional cylindric UVO-maps is an `I`-dimensional cylindric UVO-map. -/
theorem comp {g : Y → Z} {f : X → Y} (hg : IsCylindricUVOMap I g) (hf : IsCylindricUVOMap I f) :
    IsCylindricUVOMap I (g ∘ f) := by
  refine ⟨hg.isUVOMap.comp hf.isUVOMap, fun i U ↦ ?_, fun i k ↦ ?_⟩
  · let _ : MonadicUVOSpace X := DiagFreeCylindricUVOSpace.monadicUVOSpace (I := I) i
    let _ : MonadicUVOSpace Y := DiagFreeCylindricUVOSpace.monadicUVOSpace (I := I) i
    let _ : MonadicUVOSpace Z := DiagFreeCylindricUVOSpace.monadicUVOSpace (I := I) i
    exact ((hg.isMonadicUVOMap i).comp (hf.isMonadicUVOMap i)).2 U
  · rw [Set.preimage_comp, hg.preimage_orthoDiag i k, hf.preimage_orthoDiag i k]
end IsCylindricUVOMap

/-- Every relational homeomorphism of `I`-dimensional cylindric UVO-spaces is an `I`-dimensional
cylindric UVO-map. -/
theorem CylindricUVORelHomeomorph.isCylindricUVOMap (e : CylindricUVORelHomeomorph I X Y) :
    IsCylindricUVOMap I e := by
  refine ⟨e.toUVORelHomeomorph.isUVOMap, fun i U ↦ Set.ext fun x ↦ ?_,
    fun _ _ ↦ Set.ext fun _ ↦ e.map_orthoDiag_iff⟩
  simp only [SetRel.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨x₀, hx₀, hrel⟩ ↦ ⟨e x₀, hx₀, e.map_orthoRel_iff.mpr hrel⟩,
    fun ⟨y₀, hy₀, hrel⟩ ↦ ⟨e.symm y₀, by simpa only [e.apply_symm_apply] using hy₀,
      e.map_orthoRel_iff.mp (by simpa only [e.apply_symm_apply] using hrel)⟩⟩
end CylindricUVOMapPred

/-- Bundled `I`-dimensional cylindric UVO-maps (`CylindricUVOMap I X Y`). -/
def CylindricUVOMap (I X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [CylindricUVOSpace I X] [CylindricUVOSpace I Y] : Type _ :=
  {f : X → Y // IsCylindricUVOMap I f}

namespace CylindricUVOMap
variable {I X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] [CylindricUVOSpace I X] [CylindricUVOSpace I Y]
  [CylindricUVOSpace I Z] [CylindricUVOSpace I W]

/-- `FunLike` instance for bundled `CylindricUVOMap` morphisms. -/
instance instFunLike : FunLike (CylindricUVOMap I X Y) X Y where
  coe f := f.1; coe_injective _ _ h := Subtype.ext h
/-- Construct a bundled `CylindricUVOMap` from `f : X → Y` and `IsCylindricUVOMap I f`. -/
def mk (f : X → Y) (hf : IsCylindricUVOMap I f) : CylindricUVOMap I X Y := ⟨f, hf⟩
/-- Pointwise extensionality for `CylindricUVOMap`. -/
@[ext] theorem ext {f g : CylindricUVOMap I X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp] lemma coe_mk (f : X → Y) (hf : IsCylindricUVOMap I f) : (mk f hf : X → Y) = f := rfl
@[grind =] lemma mk_apply (f : X → Y) (hf : IsCylindricUVOMap I f) (x : X) :
    mk f hf x = f x := rfl
variable (I X) in
/-- Identity bundled `CylindricUVOMap` on `X`. -/
protected def id : CylindricUVOMap I X X := mk _root_.id isCylindricUVOMap_id
@[simp] lemma id_apply (x : X) : CylindricUVOMap.id I X x = x := rfl
/-- Composition of bundled `CylindricUVOMap` morphisms. -/
def comp (g : CylindricUVOMap I Y Z) (f : CylindricUVOMap I X Y) : CylindricUVOMap I X Z :=
  mk (g ∘ f) (g.2.comp f.2)
@[simp] lemma comp_apply (g : CylindricUVOMap I Y Z) (f : CylindricUVOMap I X Y) (x : X) :
    g.comp f x = g (f x) := rfl
@[simp] lemma comp_id (f : CylindricUVOMap I X Y) : f.comp (CylindricUVOMap.id I X) = f :=
  ext fun _ ↦ rfl
@[simp] lemma id_comp (f : CylindricUVOMap I X Y) : (CylindricUVOMap.id I Y).comp f = f :=
  ext fun _ ↦ rfl
@[simp] lemma comp_assoc (h : CylindricUVOMap I Z W) (g : CylindricUVOMap I Y Z)
    (f : CylindricUVOMap I X Y) : (h.comp g).comp f = h.comp (g.comp f) := rfl
/-- View a `CylindricUVORelHomeomorph` as a bundled `CylindricUVOMap`. -/
def ofCylindricUVORelHomeomorph (e : CylindricUVORelHomeomorph I X Y) : CylindricUVOMap I X Y :=
  mk e e.isCylindricUVOMap
@[simp] lemma ofCylindricUVORelHomeomorph_apply (e : CylindricUVORelHomeomorph I X Y) (x : X) :
    ofCylindricUVORelHomeomorph e x = e x := rfl
@[simp] lemma ofCylindricUVORelHomeomorph_refl :
    ofCylindricUVORelHomeomorph (CylindricUVORelHomeomorph.refl I X) = CylindricUVOMap.id I X :=
  ext fun _ ↦ rfl
@[simp] lemma symm_comp_ofCylindricUVORelHomeomorph (e : CylindricUVORelHomeomorph I X Y) :
    (ofCylindricUVORelHomeomorph e.symm).comp (ofCylindricUVORelHomeomorph e) =
      CylindricUVOMap.id I X := ext e.symm_apply_apply
@[simp] lemma ofCylindricUVORelHomeomorph_comp_symm (e : CylindricUVORelHomeomorph I X Y) :
    (ofCylindricUVORelHomeomorph e).comp (ofCylindricUVORelHomeomorph e.symm) =
      CylindricUVOMap.id I Y := ext e.apply_symm_apply
lemma isCylindricUVOMap (f : CylindricUVOMap I X Y) : IsCylindricUVOMap I f := f.2
lemma isUVOMap (f : CylindricUVOMap I X Y) : IsUVOMap f := f.2.isUVOMap
lemma continuous (f : CylindricUVOMap I X Y) : Continuous f := f.2.continuous
lemma image_preimage (f : CylindricUVOMap I X Y) (i : I) (U : CoBiortho Y) :
    (orthoRel i).image (f ⁻¹' (U : Set Y)) = f ⁻¹' ((orthoRel i).image (U : Set Y)) :=
  f.2.image_preimage i U
lemma preimage_orthoDiag (f : CylindricUVOMap I X Y) (i k : I) :
    f ⁻¹' (orthoDiag (I := I) i k) = orthoDiag (I := I) i k := f.2.preimage_orthoDiag i k
lemma map_orthoRel (f : CylindricUVOMap I X Y) {i : I} {x₁ x₂ : X}
    (hrel : x₁ ~[orthoRel (I := I) i] x₂) : f x₁ ~[orthoRel (I := I) i] f x₂ :=
  f.2.map_orthoRel hrel
@[simp, grind =] lemma mem_orthoDiag_iff (f : CylindricUVOMap I X Y) {i k : I} {x : X} :
    f x ∈ orthoDiag (I := I) i k ↔ x ∈ orthoDiag (I := I) i k := f.2.mem_orthoDiag_iff

/-- Contravariant `I`-dimensional cylindric ortholattice homomorphism
$\mathcal{A}_1(f) = f^{-1} \colon \mathcal{COB}(Y) \to \mathcal{COB}(X)$. -/
def coBiorthoCylindricHom (f : CylindricUVOMap I X Y) :
    CylindricOrtholatticeHom I (CoBiortho Y) (CoBiortho X) where
  toFun U := CoBiortho.mk (f ⁻¹' (U : Set Y)) (f.isUVOMap.isCoBiortho_preimage U.isCoBiortho)
  map_sup' U V := SetLike.coe_injective <| by
    rw [CoBiortho.coe_mk, CoBiortho.coe_sup, CoBiortho.coe_sup, CoBiortho.coe_mk,
      CoBiortho.coe_mk, f.isUVOMap.preimage_orthCompl (Orthoframe.isBiorthoClosed_orthCompl _),
      Orthoframe.orthCompl_union, Set.preimage_inter,
      f.isUVOMap.preimage_orthCompl U.isBiorthoClosed,
      f.isUVOMap.preimage_orthCompl V.isBiorthoClosed, ← Orthoframe.orthCompl_union]
  map_inf' _ _ := SetLike.coe_injective rfl
  map_top' := SetLike.coe_injective rfl
  map_bot' := SetLike.coe_injective rfl
  map_compl' U := SetLike.coe_injective (f.isUVOMap.preimage_orthCompl U.isBiorthoClosed)
  map_cylExists' i U := SetLike.coe_injective (f.image_preimage i U).symm
  map_cylDiag' i k := SetLike.coe_injective (f.preimage_orthoDiag i k)
@[simp, grind =] lemma coe_coBiorthoCylindricHom_apply (f : CylindricUVOMap I X Y)
    (U : CoBiortho Y) : (f.coBiorthoCylindricHom U : Set X) = f ⁻¹' (U : Set Y) := rfl
@[simp, grind =] lemma mem_coBiorthoCylindricHom_iff (f : CylindricUVOMap I X Y)
    (U : CoBiortho Y) (x : X) : x ∈ f.coBiorthoCylindricHom U ↔ f x ∈ U := Iff.rfl
/-- `coBiorthoCylindricHom` sends `CylindricUVOMap.id` to `CylindricOrtholatticeHom.id`. -/
@[simp] theorem coBiorthoCylindricHom_id :
    (CylindricUVOMap.id I X).coBiorthoCylindricHom =
      CylindricOrtholatticeHom.id I (CoBiortho X) :=
  CylindricOrtholatticeHom.ext fun _ ↦ CoBiortho.ext fun _ ↦ Iff.rfl
/-- `coBiorthoCylindricHom` reverses composition of cylindric UVO-maps. -/
@[simp] theorem coBiorthoCylindricHom_comp (g : CylindricUVOMap I Y Z)
    (f : CylindricUVOMap I X Y) :
    (g.comp f).coBiorthoCylindricHom = f.coBiorthoCylindricHom.comp g.coBiorthoCylindricHom :=
  CylindricOrtholatticeHom.ext fun _ ↦ CoBiortho.ext fun _ ↦ Iff.rfl
end CylindricUVOMap

/-- The bundled category `CylindricUVOSpaceCat I` ($\mathcal{CUVO}$) of `I`-dimensional cylindric
UVO-spaces and `I`-dimensional cylindric UVO-maps. -/
structure CylindricUVOSpaceCat (I : Type v) : Type (max (u + 1) v) where
  /-- Bundle a carrier type with `TopologicalSpace` and `CylindricUVOSpace I`. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- `TopologicalSpace` instance on `carrier`. -/
  [top : TopologicalSpace carrier]
  /-- `CylindricUVOSpace I` instance on `carrier`. -/
  [str : CylindricUVOSpace I carrier]

instance CylindricUVOSpaceCat.instTopologicalSpace {I : Type v}
    (X : CylindricUVOSpaceCat.{u, v} I) : TopologicalSpace X.carrier := X.top

instance CylindricUVOSpaceCat.instCylindricUVOSpace {I : Type v}
    (X : CylindricUVOSpaceCat.{u, v} I) : CylindricUVOSpace I X.carrier := X.str

namespace CylindricUVOSpaceCat
/-- Coercion from `CylindricUVOSpaceCat I` to `Type u`. -/
instance instCoeSort (I : Type v) : CoeSort (CylindricUVOSpaceCat.{u, v} I) (Type u) :=
  ⟨CylindricUVOSpaceCat.carrier⟩
@[simp] lemma coe_of {I : Type v} (X : Type u) [TopologicalSpace X] [CylindricUVOSpace I X] :
    (of (I := I) X : Type u) = X := rfl
/-- Bundled morphisms in `CylindricUVOSpaceCat I`, wrapping `CylindricUVOMap`. -/
@[ext] structure Hom {I : Type v} (X Y : CylindricUVOSpaceCat.{u, v} I) : Type u where
  /-- Wrap a `CylindricUVOMap` into `CylindricUVOSpaceCat.Hom`. -/
  mk ::
  /-- Underlying `CylindricUVOMap`. -/
  hom' : CylindricUVOMap I X Y
/-- `Category` instance on `CylindricUVOSpaceCat I`. -/
instance instCategory (I : Type v) :
    Category.{u, max (u + 1) v} (CylindricUVOSpaceCat.{u, v} I) where
  Hom := Hom; id X := ⟨CylindricUVOMap.id I X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- `ConcreteCategory` instance on `CylindricUVOSpaceCat I` with morphisms `CylindricUVOMap`. -/
instance instConcreteCategory (I : Type v) :
    ConcreteCategory.{u} (CylindricUVOSpaceCat.{u, v} I)
      (fun X Y ↦ CylindricUVOMap I X Y) where
  hom f := f.hom'; ofHom f := ⟨f⟩
/-- Bundle a `CylindricUVOMap` as a morphism in `CylindricUVOSpaceCat I`. -/
abbrev ofHom {I : Type v} {X Y : Type u} [TopologicalSpace X] [CylindricUVOSpace I X]
    [TopologicalSpace Y] [CylindricUVOSpace I Y] (f : CylindricUVOMap I X Y) :
    of (I := I) X ⟶ of (I := I) Y :=
  ConcreteCategory.ofHom (C := CylindricUVOSpaceCat.{u, v} I)
    (X := of (I := I) X) (Y := of (I := I) Y) f

section Morphisms
variable {I : Type v} {X Y Z : CylindricUVOSpaceCat.{u, v} I}
/-- Extract the underlying `CylindricUVOMap` from a morphism in `CylindricUVOSpaceCat I`. -/
abbrev Hom.hom (f : X ⟶ Y) : CylindricUVOMap I X Y :=
  ConcreteCategory.hom (C := CylindricUVOSpaceCat.{u, v} I) f
/-- Pointwise extensionality for morphisms in `CylindricUVOSpaceCat I`. -/
@[ext] theorem ext {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w
@[simp] lemma hom_id : Hom.hom (𝟙 X) = CylindricUVOMap.id I X := rfl
@[simp] lemma hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.hom (f ≫ g) = (Hom.hom g).comp (Hom.hom f) := rfl
@[simp] lemma hom_ofHom {A B : Type u} [TopologicalSpace A] [CylindricUVOSpace I A]
    [TopologicalSpace B] [CylindricUVOSpace I B] (f : CylindricUVOMap I A B) :
    Hom.hom (ofHom f) = f := rfl
/-- Construct `X ≅ Y` in `CylindricUVOSpaceCat I` from a `CylindricUVORelHomeomorph`. -/
@[simps] def isoOfCylindricUVORelHomeomorph (e : CylindricUVORelHomeomorph I X Y) : X ≅ Y where
  hom := ConcreteCategory.ofHom (CylindricUVOMap.ofCylindricUVORelHomeomorph e)
  inv := ConcreteCategory.ofHom (CylindricUVOMap.ofCylindricUVORelHomeomorph e.symm)
  hom_inv_id := Hom.ext (CylindricUVOMap.symm_comp_ofCylindricUVORelHomeomorph e)
  inv_hom_id := Hom.ext (CylindricUVOMap.ofCylindricUVORelHomeomorph_comp_symm e)
/-- Extract a `CylindricUVORelHomeomorph` from an isomorphism `X ≅ Y`. -/
def cylindricUVORelHomeomorphOfIso (iso : X ≅ Y) : CylindricUVORelHomeomorph I X Y :=
  let hL (x : X) : Hom.hom iso.inv (Hom.hom iso.hom x) = x :=
    congrArg (fun f : X ⟶ X ↦ f x) iso.hom_inv_id
  { toEquiv :=
      { toFun := Hom.hom iso.hom, invFun := Hom.hom iso.inv,
        left_inv := hL, right_inv := fun y ↦ congrArg (fun f : Y ⟶ Y ↦ f y) iso.inv_hom_id },
    continuous_toFun := (Hom.hom iso.hom).continuous,
    continuous_invFun := (Hom.hom iso.inv).continuous,
    map_perp_iff' {x₁ x₂} := ⟨(Hom.hom iso.hom).isUVOMap.perp_of_map_perp,
      fun h ↦ (Hom.hom iso.inv).isUVOMap.perp_of_map_perp (by rwa [hL x₁, hL x₂])⟩,
    map_orthoRel_iff' {_ x₁ x₂} := ⟨fun h ↦ by
      simpa only [hL x₁, hL x₂] using (Hom.hom iso.inv).map_orthoRel h,
      fun h ↦ (Hom.hom iso.hom).map_orthoRel h⟩,
    map_orthoDiag_iff' := (Hom.hom iso.hom).mem_orthoDiag_iff }
@[simp] lemma cylindricUVORelHomeomorphOfIso_apply (iso : X ≅ Y) (x : X) :
    cylindricUVORelHomeomorphOfIso iso x = iso.hom x := rfl
@[simp] lemma cylindricUVORelHomeomorphOfIso_symm_apply (iso : X ≅ Y) (y : Y) :
    (cylindricUVORelHomeomorphOfIso iso).symm y = iso.inv y := rfl
end Morphisms
end CylindricUVOSpaceCat

/-! ### Contravariant functors $\mathcal{A}_F$ and $\mathcal{S}_F$ -/

/-- Contravariant compact open biorthogonal algebra functor
$\mathcal{A}_F \colon \mathcal{CUVO} \to \mathcal{COL}^{\mathrm{op}}$. -/
@[simps! obj map]
def cylindricUVOSpaceToCylindricOrtholatticeOp (I : Type v) :
    CylindricUVOSpaceCat.{u, v} I ⥤ (CylindricOrtholatticeCat.{u, v} I)ᵒᵖ where
  obj X := op (CylindricOrtholatticeCat.of (I := I) (CoBiortho X))
  map f := op (CylindricOrtholatticeCat.ofHom
    (CylindricUVOSpaceCat.Hom.hom f).coBiorthoCylindricHom)
  map_id _ := Quiver.Hom.unop_inj <| CylindricOrtholatticeCat.ext fun U ↦ by
    change (CylindricUVOMap.id I _).coBiorthoCylindricHom U = U
    rw [CylindricUVOMap.coBiorthoCylindricHom_id, CylindricOrtholatticeHom.id_apply]
  map_comp _ _ := Quiver.Hom.unop_inj <| CylindricOrtholatticeCat.ext fun U ↦ by
    change ((CylindricUVOSpaceCat.Hom.hom _).comp _).coBiorthoCylindricHom U = _
    rw [CylindricUVOMap.coBiorthoCylindricHom_comp, CylindricOrtholatticeHom.comp_apply]; rfl

namespace OrthoProperFilter
section Comap
variable {A B C : Type*} [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B]
  [Lattice C] [BoundedOrder C]

/-- Contravariant preimage $\mathcal{S}_1(h)(F) = h^{-1}[F]$ of a proper filter `F` along
`h : BoundedLatticeHom A B`. -/
def comap (h : BoundedLatticeHom A B) (F : OrthoProperFilter B) : OrthoProperFilter A :=
  mk ((Order.IsPFilter.of_def (F := {a : A | h a ∈ F})
    ⟨⊤, by simp only [Set.mem_ofPred_eq, map_top, top_mem]⟩
    (fun a₁ ha₁ a₂ ha₂ ↦ ⟨a₁ ⊓ a₂,
      by simp only [Set.mem_ofPred_eq, map_inf]; exact F.inf_mem ha₁ ha₂,
      inf_le_left, inf_le_right⟩)
    (fun hab ha ↦ F.mem_of_le (OrderHomClass.mono h hab) ha)).toPFilter)
    (Order.PFilter.isProper_of_notMem (x := ⊥) fun hb ↦ F.bot_notMem (by
      have hmem : h ⊥ ∈ F := hb; rwa [map_bot] at hmem))
@[simp, grind =] lemma mem_comap_iff {h : BoundedLatticeHom A B} {F : OrthoProperFilter B}
    {a : A} : a ∈ comap h F ↔ h a ∈ F := Iff.rfl
@[simp, grind =] lemma preimage_comap_basicSet (h : BoundedLatticeHom A B) (a : A) :
    comap h ⁻¹' basicSet a = basicSet (h a) := rfl
/-- `OrthoProperFilter.comap` sends `BoundedLatticeHom.id` to the identity map. -/
@[simp] theorem comap_id (F : OrthoProperFilter B) : comap (BoundedLatticeHom.id B) F = F :=
  ext fun _ ↦ Iff.rfl
/-- `OrthoProperFilter.comap` reverses composition of bounded lattice homomorphisms. -/
@[simp] theorem comap_comp (g : BoundedLatticeHom B C) (f : BoundedLatticeHom A B)
    (F : OrthoProperFilter C) : comap (g.comp f) F = comap f (comap g F) := ext fun _ ↦ Iff.rfl
end Comap

section SpectrumMorphisms
/-- Forward-image proper filter `{b : B | ∃ a ∈ z, h a ≤ b}` witnessing back-lifting for
`IsUVOMap (comap h)` whenever `¬ z ~[Orthoframe.perp] comap h y`. -/
def pushforwardFilter {A B : Type*} [Ortholattice A] [Ortholattice B]
    (h : BoundedLatticeHom A B) (hmc : ∀ a : A, h aᶜ = (h a)ᶜ)
    (z : OrthoProperFilter A) {y : OrthoProperFilter B}
    (hzy : ¬ z ~[Orthoframe.perp] comap h y) : OrthoProperFilter B :=
  mk ((Order.IsPFilter.of_def (F := {b : B | ∃ a ∈ z, h a ≤ b}) ⟨⊤, ⊤, z.top_mem, le_top⟩
    (fun b₁ ⟨a₁, ha₁, hb₁⟩ b₂ ⟨a₂, ha₂, hb₂⟩ ↦
      ⟨b₁ ⊓ b₂, ⟨a₁ ⊓ a₂, z.inf_mem ha₁ ha₂, by rw [map_inf]; exact inf_le_inf hb₁ hb₂⟩,
        inf_le_left, inf_le_right⟩)
    (fun h₁₂ ⟨a, ha, hb⟩ ↦ ⟨a, ha, hb.trans h₁₂⟩)).toPFilter)
    (Order.PFilter.isProper_of_notMem (x := ⊥) fun ⟨a, haz, hbot⟩ ↦ hzy <| by
      have hac : h aᶜ = ⊤ := by rw [hmc, le_bot_iff.mp hbot, Ortholattice.compl_bot]
      exact ⟨a, haz, mem_comap_iff.mpr (hac ▸ y.top_mem)⟩)
@[simp, grind =] lemma mem_pushforwardFilter_iff {A B : Type*} [Ortholattice A] [Ortholattice B]
    {h : BoundedLatticeHom A B} {hmc : ∀ a : A, h aᶜ = (h a)ᶜ}
    {z : OrthoProperFilter A} {y : OrthoProperFilter B}
    {hzy : ¬ z ~[Orthoframe.perp] comap h y} {b : B} :
    b ∈ pushforwardFilter h hmc z hzy ↔ ∃ a ∈ z, h a ≤ b := Iff.rfl

/-- Every ortholattice homomorphism `(h, hmc)` induces a UVO-map `comap h`. -/
theorem isUVOMap_comap {A B : Type*} [Ortholattice A] [Ortholattice B]
    (h : BoundedLatticeHom A B) (hmc : ∀ a : A, h aᶜ = (h a)ᶜ) : IsUVOMap (comap h) := by
  refine ⟨isSpectralMap_iff_preimage_isCompact_isOpen.mpr fun U hUc hUo ↦ ?_,
    fun _ _ hxy ⟨a, hax, hacy⟩ ↦ hxy ⟨h a, hax, hmc a ▸ hacy⟩,
    fun z y hzy ↦ ⟨pushforwardFilter h hmc z hzy, ?_,
      specializes_iff_ge.mpr fun a haz ↦ ⟨a, haz, le_rfl⟩⟩⟩
  · obtain ⟨s, rfl⟩ := UVOSpace.exists_finset_coBiortho_eq_of_isCompact_isOpen hUc hUo
    have hEq : comap h ⁻¹' (⋃ W ∈ s, (W : Set (OrthoProperFilter A))) =
        ⋃ W ∈ s, basicSet (h (basicSetOrderIso.symm W)) := by
      ext F; simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop,
        ← basicSet_basicSetOrderIso_symm, mem_basicSet_iff, mem_comap_iff]
    rw [hEq]
    exact ⟨s.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_basicSet _,
      isOpen_biUnion fun _ _ ↦ isOpen_basicSet _⟩
  · rintro ⟨b, ⟨a, haz, hab⟩, hbcy⟩
    have hbc : bᶜ ≤ h aᶜ := by rw [hmc]; exact Ortholattice.compl_anti hab
    exact hzy ⟨a, haz, mem_comap_iff.mpr (y.mem_of_le hbc hbcy)⟩

/-- Every monadic ortholattice homomorphism induces a monadic UVO-map `comap h`. -/
theorem isMonadicUVOMap_comap {A B : Type*} [MonadicOrtholattice A] [MonadicOrtholattice B]
    (h : BoundedLatticeHom A B) (hmc : ∀ a : A, h aᶜ = (h a)ᶜ)
    (hmq : ∀ a : A, h (qExists a) = qExists (h a)) : IsMonadicUVOMap (comap h) := by
  refine ⟨isUVOMap_comap h hmc, fun U ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_basicSet_eq_of_isCoBiortho U.isCoBiortho
  rw [← ha, rel_eq_filterMonadicRel, rel_eq_filterMonadicRel, preimage_comap_basicSet,
    image_filterMonadicRel_basicSet, image_filterMonadicRel_basicSet, preimage_comap_basicSet,
    hmq a]

section CylindricSpectrumMorphisms
variable {I A B C : Type*} [CylindricOrtholattice I A] [CylindricOrtholattice I B]
  [CylindricOrtholattice I C]

/-- Contravariant proper-filter preimage along `h : CylindricOrtholatticeHom I A B` is an
`I`-dimensional cylindric UVO-map. -/
theorem isCylindricUVOMap_comap (h : CylindricOrtholatticeHom I A B) :
    IsCylindricUVOMap I (comap h.toBoundedLatticeHom) := by
  refine ⟨isUVOMap_comap h.toBoundedLatticeHom h.map_compl, fun i U ↦ ?_, fun i k ↦ ?_⟩
  · obtain ⟨a, ha⟩ := exists_basicSet_eq_of_isCoBiortho U.isCoBiortho
    rw [← ha, orthoRel_eq_filterCylRel, orthoRel_eq_filterCylRel, preimage_comap_basicSet,
      image_filterCylRel_basicSet, image_filterCylRel_basicSet, preimage_comap_basicSet,
      CylindricOrtholatticeHom.toBoundedLatticeHom_apply,
      CylindricOrtholatticeHom.toBoundedLatticeHom_apply, h.map_cylExists]
  · rw [orthoDiag_eq_filterCylDiag, orthoDiag_eq_filterCylDiag, filterCylDiag_def,
      filterCylDiag_def, preimage_comap_basicSet,
      CylindricOrtholatticeHom.toBoundedLatticeHom_apply, h.map_cylDiag]

/-- Bundled `I`-dimensional cylindric UVO-map $\mathcal{S}_1(h) = h^{-1}$ induced by `h`. -/
def spectrumCylindricUVOMap (h : CylindricOrtholatticeHom I A B) :
    CylindricUVOMap I (OrthoProperFilter B) (OrthoProperFilter A) :=
  CylindricUVOMap.mk (comap h.toBoundedLatticeHom) (isCylindricUVOMap_comap h)
@[simp, grind =] lemma spectrumCylindricUVOMap_apply (h : CylindricOrtholatticeHom I A B)
    (F : OrthoProperFilter B) : spectrumCylindricUVOMap h F = comap h.toBoundedLatticeHom F := rfl
/-- `spectrumCylindricUVOMap` sends `CylindricOrtholatticeHom.id` to `CylindricUVOMap.id`. -/
@[simp] theorem spectrumCylindricUVOMap_id :
    spectrumCylindricUVOMap (CylindricOrtholatticeHom.id I B) =
      CylindricUVOMap.id I (OrthoProperFilter B) :=
  CylindricUVOMap.ext fun _ ↦ ext fun _ ↦ Iff.rfl
/-- `spectrumCylindricUVOMap` reverses composition of cylindric ortholattice homomorphisms. -/
@[simp] theorem spectrumCylindricUVOMap_comp (g : CylindricOrtholatticeHom I B C)
    (f : CylindricOrtholatticeHom I A B) :
    spectrumCylindricUVOMap (g.comp f) =
      (spectrumCylindricUVOMap f).comp (spectrumCylindricUVOMap g) :=
  CylindricUVOMap.ext fun _ ↦ ext fun _ ↦ Iff.rfl
end CylindricSpectrumMorphisms
end SpectrumMorphisms
end OrthoProperFilter

/-- Contravariant proper-filter spectrum functor
$\mathcal{S}_F \colon \mathcal{COL}^{\mathrm{op}} \to \mathcal{CUVO}$. -/
@[simps! obj map]
def cylindricOrtholatticeOpToCylindricUVOSpace (I : Type v) :
    (CylindricOrtholatticeCat.{u, v} I)ᵒᵖ ⥤ CylindricUVOSpaceCat.{u, v} I where
  obj A := CylindricUVOSpaceCat.of (I := I)
    (OrthoProperFilter (unop A : CylindricOrtholatticeCat.{u, v} I))
  map f := CylindricUVOSpaceCat.ofHom
    (OrthoProperFilter.spectrumCylindricUVOMap (CylindricOrtholatticeCat.Hom.hom f.unop))
  map_id _ := CylindricUVOSpaceCat.ext fun F ↦ by
    change OrthoProperFilter.spectrumCylindricUVOMap (CylindricOrtholatticeHom.id I _) F = F
    rw [OrthoProperFilter.spectrumCylindricUVOMap_id, CylindricUVOMap.id_apply]
  map_comp _ _ := CylindricUVOSpaceCat.ext fun F ↦ by
    change OrthoProperFilter.spectrumCylindricUVOMap (CylindricOrtholatticeHom.comp _ _) F = _
    rw [OrthoProperFilter.spectrumCylindricUVOMap_comp, CylindricUVOMap.comp_apply]; rfl

/-! ### Naturality squares and categorical dual equivalence $\mathcal{COL}^{\mathrm{op}} \simeq
\mathcal{CUVO}$ -/

/-- Naturality of $\phi = \text{`basicSetCylindricEquiv`}$ along
`h : CylindricOrtholatticeHom I A A'`:
$\mathcal{A}_1(\mathcal{S}_1(h)) \circ \phi_A = \phi_{A'} \circ h$. -/
theorem basicSetCylindricEquiv_naturality {I A A' : Type*} [CylindricOrtholattice I A]
    [CylindricOrtholattice I A'] (h : CylindricOrtholatticeHom I A A') :
    ((OrthoProperFilter.spectrumCylindricUVOMap h).coBiorthoCylindricHom).comp
        (OrthoProperFilter.basicSetCylindricEquiv (I := I) (A := A)).toCylindricOrtholatticeHom =
      (OrthoProperFilter.basicSetCylindricEquiv
        (I := I) (A := A')).toCylindricOrtholatticeHom.comp h :=
  CylindricOrtholatticeHom.ext fun _ ↦ CoBiortho.ext fun _ ↦ Iff.rfl

/-- Naturality of $\psi = \text{`pointSpectrumCylindricUVORelHomeomorph`}$ along
`f : CylindricUVOMap I X X'`:
$\mathcal{S}_1(\mathcal{A}_1(f)) \circ \psi_X = \psi_{X'} \circ f$. -/
theorem pointSpectrumCylindricUVORelHomeomorph_naturality {I X X' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [CylindricUVOSpace I X] [CylindricUVOSpace I X']
    (f : CylindricUVOMap I X X') :
    (OrthoProperFilter.spectrumCylindricUVOMap f.coBiorthoCylindricHom).comp
        (CylindricUVOMap.ofCylindricUVORelHomeomorph
          (pointSpectrumCylindricUVORelHomeomorph I X)) =
      (CylindricUVOMap.ofCylindricUVORelHomeomorph
        (pointSpectrumCylindricUVORelHomeomorph I X')).comp f :=
  CylindricUVOMap.ext fun x ↦ OrthoProperFilter.ext fun U ↦ by
    simp only [CylindricUVOMap.comp_apply, OrthoProperFilter.spectrumCylindricUVOMap_apply,
      CylindricUVOMap.ofCylindricUVORelHomeomorph_apply,
      pointSpectrumCylindricUVORelHomeomorph_apply, OrthoProperFilter.mem_comap_iff,
      CylindricOrtholatticeHom.toBoundedLatticeHom_apply, mem_coBiorthoFilterAt_iff,
      CylindricUVOMap.mem_coBiorthoCylindricHom_iff]

/-- Canonical isomorphism $A \cong \mathcal{A}_0(\mathcal{S}_0(A))$ in
`CylindricOrtholatticeCat I` induced by `OrthoProperFilter.basicSetCylindricEquiv`. -/
noncomputable def basicSetCylindricOrtholatticeIso {I : Type v}
    (A : CylindricOrtholatticeCat.{u, v} I) :
    A ≅ CylindricOrtholatticeCat.of (I := I) (CoBiortho (OrthoProperFilter A)) :=
  CylindricOrtholatticeCat.Iso.mk (OrthoProperFilter.basicSetCylindricEquiv (I := I))
@[simp, grind =] lemma basicSetCylindricOrtholatticeIso_hom_apply {I : Type v}
    {A : CylindricOrtholatticeCat.{u, v} I} (a : A) :
    (basicSetCylindricOrtholatticeIso A).hom a =
      OrthoProperFilter.basicSetCylindricEquiv (I := I) a := rfl
@[simp, grind =] lemma basicSetCylindricOrtholatticeIso_inv_apply {I : Type v}
    {A : CylindricOrtholatticeCat.{u, v} I} (U : CoBiortho (OrthoProperFilter A)) :
    (basicSetCylindricOrtholatticeIso A).inv U =
      OrthoProperFilter.basicSetOrderIso.symm U := rfl

/-- Unit natural isomorphism $\mathbf{1}_{\mathcal{COL}^{\mathrm{op}}} \cong
\mathcal{A}_F \circ \mathcal{S}_F$ of cylindric ortholattice duality. -/
@[simps! hom_app inv_app]
noncomputable def cylindricUVODualityUnitIso (I : Type v) :
    𝟭 (CylindricOrtholatticeCat.{u, v} I)ᵒᵖ ≅
      cylindricOrtholatticeOpToCylindricUVOSpace.{u, v} I ⋙
        cylindricUVOSpaceToCylindricOrtholatticeOp.{u, v} I :=
  NatIso.ofComponents (fun A ↦ Iso.op (basicSetCylindricOrtholatticeIso (unop A)).symm)
    (fun {X Y} f ↦ by
      have h : ∀ K : CoBiortho (OrthoProperFilter (unop Y : CylindricOrtholatticeCat.{u, v} I)),
          f.unop ((basicSetCylindricOrtholatticeIso (unop Y)).inv K) =
            (basicSetCylindricOrtholatticeIso (unop X)).inv
              ((OrthoProperFilter.spectrumCylindricUVOMap
                (CylindricOrtholatticeCat.Hom.hom f.unop)).coBiorthoCylindricHom K) := fun K ↦ by
        apply OrthoProperFilter.basicSetOrderIso.injective
        rw [basicSetCylindricOrtholatticeIso_inv_apply,
          basicSetCylindricOrtholatticeIso_inv_apply,
          OrthoProperFilter.basicSetOrderIso.apply_symm_apply]
        obtain ⟨a, rfl⟩ := OrthoProperFilter.basicSetOrderIso.surjective K
        refine CoBiortho.ext fun F ↦ ?_
        simp only [CylindricUVOMap.mem_coBiorthoCylindricHom_iff,
          OrthoProperFilter.spectrumCylindricUVOMap_apply,
          OrthoProperFilter.mem_basicSetOrderIso_iff, OrthoProperFilter.mem_comap_iff,
          OrthoProperFilter.basicSetOrderIso.symm_apply_apply]
        rfl
      exact Quiver.Hom.unop_inj (CylindricOrtholatticeCat.ext h))

/-- Counit natural isomorphism $\mathcal{S}_F \circ \mathcal{A}_F \cong
\mathbf{1}_{\mathcal{CUVO}}$ of cylindric ortholattice duality. -/
@[simps! hom_app inv_app]
noncomputable def cylindricUVODualityCounitIso (I : Type v) :
    cylindricUVOSpaceToCylindricOrtholatticeOp.{u, v} I ⋙
        cylindricOrtholatticeOpToCylindricUVOSpace.{u, v} I ≅
      𝟭 (CylindricUVOSpaceCat.{u, v} I) :=
  NatIso.ofComponents
    (fun X ↦ (CylindricUVOSpaceCat.isoOfCylindricUVORelHomeomorph (X := X)
      (Y := CylindricUVOSpaceCat.of (I := I) (OrthoProperFilter (CoBiortho X)))
      (pointSpectrumCylindricUVORelHomeomorph I X)).symm)
    (fun {X Y} g ↦ by
      have h : ∀ F : OrthoProperFilter (CoBiortho X),
          (pointSpectrumCylindricUVORelHomeomorph I Y).symm
            (OrthoProperFilter.spectrumCylindricUVOMap
              (CylindricUVOSpaceCat.Hom.hom g).coBiorthoCylindricHom F) =
          (CylindricUVOSpaceCat.Hom.hom g)
            ((pointSpectrumCylindricUVORelHomeomorph I X).symm F) := fun F ↦
        UVOSpace.coBiorthoFilterAt_injective <| OrthoProperFilter.ext fun U ↦ by
          rw [pointSpectrumCylindricUVORelHomeomorph_symm_apply,
            coBiorthoFilterAt_pointSpectrumUVOHomeomorph_symm,
            OrthoProperFilter.spectrumCylindricUVOMap_apply, OrthoProperFilter.mem_comap_iff,
            mem_coBiorthoFilterAt_iff, CylindricOrtholatticeHom.toBoundedLatticeHom_apply,
            ← CylindricUVOMap.mem_coBiorthoCylindricHom_iff, ← mem_coBiorthoFilterAt_iff,
            pointSpectrumCylindricUVORelHomeomorph_symm_apply,
            coBiorthoFilterAt_pointSpectrumUVOHomeomorph_symm]
      exact CylindricUVOSpaceCat.ext h)

/-- Categorical dual equivalence $\mathcal{COL}^{\mathrm{op}} \simeq \mathcal{CUVO}$ between the
opposite category of `I`-dimensional cylindric ortholattices and the category of `I`-dimensional
cylindric UVO-spaces. -/
@[simps functor inverse unitIso counitIso]
noncomputable def cylindricOrtholatticeOpEquivCylindricUVOSpace (I : Type v) :
    (CylindricOrtholatticeCat.{u, v} I)ᵒᵖ ≌ CylindricUVOSpaceCat.{u, v} I where
  functor := cylindricOrtholatticeOpToCylindricUVOSpace.{u, v} I
  inverse := cylindricUVOSpaceToCylindricOrtholatticeOp.{u, v} I
  unitIso := cylindricUVODualityUnitIso.{u, v} I
  counitIso := cylindricUVODualityCounitIso.{u, v} I
  functor_unitIso_comp A := by
    have h : ∀ F : OrthoProperFilter (unop A : CylindricOrtholatticeCat.{u, v} I),
        (pointSpectrumCylindricUVORelHomeomorph I
          (OrthoProperFilter (unop A : CylindricOrtholatticeCat.{u, v} I))).symm
          (OrthoProperFilter.spectrumCylindricUVOMap
            (CylindricOrtholatticeCat.Hom.hom (basicSetCylindricOrtholatticeIso (unop A)).inv)
            F) = F := fun F ↦
      UVOSpace.coBiorthoFilterAt_injective <| OrthoProperFilter.ext fun K ↦ by
        obtain ⟨a, rfl⟩ := OrthoProperFilter.basicSetOrderIso.surjective K
        rw [pointSpectrumCylindricUVORelHomeomorph_symm_apply,
          coBiorthoFilterAt_pointSpectrumUVOHomeomorph_symm,
          OrthoProperFilter.spectrumCylindricUVOMap_apply, OrthoProperFilter.mem_comap_iff,
          mem_coBiorthoFilterAt_iff, CylindricOrtholatticeHom.toBoundedLatticeHom_apply]
        change (basicSetCylindricOrtholatticeIso (unop A)).inv
            (OrthoProperFilter.basicSetOrderIso a) ∈ F ↔
          F ∈ OrthoProperFilter.basicSetOrderIso a
        rw [basicSetCylindricOrtholatticeIso_inv_apply,
          OrthoProperFilter.basicSetOrderIso.symm_apply_apply,
          OrthoProperFilter.mem_basicSetOrderIso_iff]
    exact CylindricUVOSpaceCat.ext h

/-! ### Concrete non-distributive 2-dimensional duality witness -/

section ConcreteWitness
attribute [local instance] setCylindricBooleanAlgebra

/-- Concrete intended-domain non-vacuity witness on `X := OrthoProperFilter (MOL12 × Set (Fin 2 →
Bool))` verifying that `X` is a nontrivial, non-discrete 2-dimensional `CylindricUVOSpace` whose
dual algebra `CoBiortho X` is non-distributive, whose coordinate relations satisfy
`orthoRel 0 ≠ orthoRel 1` and `orthoRel 0 ≠ SetRel.id`, and whose diagonal `orthoDiag 0 1` is
strictly proper (`orthoDiag 0 1 ≠ ∅` and `orthoDiag 0 1 ≠ Set.univ`). -/
theorem mol12ProdSetFin2_cylindricUVODuality_witness :
    let A := MOL12 × Set (Fin 2 → Bool); let X := OrthoProperFilter A
    Nontrivial X ∧ ¬ DiscreteTopology X ∧
      (¬ ∀ U V W : CoBiortho X, U ⊓ (V ⊔ W) = (U ⊓ V) ⊔ (U ⊓ W)) ∧
      orthoRel (I := Fin 2) (X := X) 0 ≠ orthoRel (I := Fin 2) (X := X) 1 ∧
      orthoRel (I := Fin 2) (X := X) 0 ≠ SetRel.id ∧
      orthoDiag (I := Fin 2) (X := X) 0 1 ≠ ∅ ∧
      orthoDiag (I := Fin 2) (X := X) 0 1 ≠ Set.univ := by
  let A := MOL12 × Set (Fin 2 → Bool); let X := OrthoProperFilter A
  obtain ⟨hndisc, hndist, hcyl, hd_bot, hd_top, _⟩ :=
    mol12ProdSetFin2_topologicalRepresentation_witness
  obtain ⟨_, _, _, _, hdA_bot, hdA_top⟩ := mol12ProdSetFin2_witness
  have htop_ne : (⊤ : A) ≠ ⊥ := (hdA_bot.trans hdA_top).ne'
  refine ⟨⟨OrthoProperFilter.principal hdA_bot.ne', OrthoProperFilter.principal htop_ne,
      fun hEq ↦ hdA_top.ne (top_le_iff.mp ?_)⟩,
    hndisc, hndist, fun hRel ↦ hcyl (funext fun U ↦ SetLike.coe_injective ?_),
    fun hId ↦ ?_, fun hEmpty ↦ hd_bot.ne' (SetLike.coe_injective hEmpty),
    fun hUniv ↦ hd_top.ne (SetLike.coe_injective hUniv)⟩
  · have hmem : cylDiag (0 : Fin 2) (1 : Fin 2) ∈ OrthoProperFilter.principal htop_ne :=
      hEq ▸ (OrthoProperFilter.mem_principal_iff hdA_bot.ne').mpr le_rfl
    exact (OrthoProperFilter.mem_principal_iff htop_ne).mp hmem
  · change (orthoRel (I := Fin 2) (X := X) 0).image (U : Set X) =
      (orthoRel (I := Fin 2) (X := X) 1).image (U : Set X)
    rw [hRel]
  · have himg : (orthoRel (I := Fin 2) (X := X) 0).image
        (OrthoProperFilter.basicSet (MOL12.i, (Set.univ : Set (Fin 2 → Bool)))) =
        OrthoProperFilter.basicSet (MOL12.i, (Set.univ : Set (Fin 2 → Bool))) := by
      rw [hId, SetRel.image_id]
    rw [OrthoProperFilter.orthoRel_eq_filterCylRel,
      OrthoProperFilter.image_filterCylRel_basicSet, OrthoProperFilter.basicSet_inj] at himg
    have hfst : qExists MOL12.i = MOL12.i := congrArg Prod.fst himg
    nomatch hfst
end ConcreteWitness

end Papers.arxiv_2507_17715
