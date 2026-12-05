module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville, P.
   Christopher Staecker, "The Face Group of a Simplicial Complex", arXiv:2503.23651,
   https://arxiv.org/abs/2503.23651v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville,
and P. Christopher Staecker, "The Face Group of a Simplicial Complex",
arXiv:2503.23651 (v2, 2025-05-21), https://arxiv.org/abs/2503.23651v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2503_23651/README.md.
-/

public import Papers.arxiv_2503_23651.FaceSphere

/-!
# Relative Contiguity, Lattice Translations, and Rectangular Subcomplex Patching

This module formalizes the first half of Section 3 of Lupton, Scoville, and Staecker
(`arXiv:2503.23651v2`) under standard Lean axioms: boundary-relative contiguity and contiguity
equivalence for face spheres and triangulated spheres, integer lattice translations
`T_{p, q} : ℤ × ℤ → ℤ × ℤ`, localized rectangular subcomplex patching, and compatibility of
contiguity equivalence with compositions, categorical product maps `f × g`, and paired maps
`(f, g)`.

## Main declarations

- `Papers.arxiv_2503_23651.FaceSphere.AreContiguous`,
  `Papers.arxiv_2503_23651.FaceSphere.ContiguityEquiv`,
  `Papers.arxiv_2503_23651.TriangulatedSphere.AreContiguous`,
  `Papers.arxiv_2503_23651.TriangulatedSphere.ContiguityEquiv`:
  boundary-relative contiguity and contiguity equivalence on spheres.
- `Papers.arxiv_2503_23651.intGridComplex`, `Papers.arxiv_2503_23651.intTranslateMap`,
  `Papers.arxiv_2503_23651.subRectEmbed`,
  `Papers.arxiv_2503_23651.FaceSphere.restrictSubRect`,
  `Papers.arxiv_2503_23651.FaceSphere.patchSubRect`,
  `Papers.arxiv_2503_23651.FaceSphere.contiguityEquiv_patchSubRect`:
  integer lattice translations `T_{p, q}` and localized sub-rectangle contiguity patching.
- `Papers.arxiv_2503_23651.sameContiguityClass_comp`,
  `Papers.arxiv_2503_23651.sameContiguityClass_prodMap`,
  `Papers.arxiv_2503_23651.sameContiguityClass_prodMk`:
  contiguity equivalence of compositions, product maps `f × g`, and paired maps `(f, g)`.

## Source correspondence

- `\label{sec: extn contiguity}` (`main.tex`, lines 348–351):
  `FaceSphere.AreContiguous`, `FaceSphere.areContiguous_iff_areContiguousPair`,
  `FaceSphere.areContiguous_iff_rectUnitBlock`, `FaceSphere.ContiguityEquiv`,
  `FaceSphere.contiguityEquiv_iff_sameContiguityClassPair`, `TriangulatedSphere.AreContiguous`,
  `TriangulatedSphere.areContiguous_iff_triangles`, `TriangulatedSphere.ContiguityEquiv`.
- `\label{localized contiguity equiv}`, `\label{def: translation Tpq}`
  (`main.tex`, lines 355–375):
  `intGridComplex`, `intTranslateMap`, `subRectEmbed`, `FaceSphere.restrictSubRect`,
  `FaceSphere.patchSubRect`, `FaceSphere.contiguityEquiv_patchSubRect`.
- `\label{prop: contiguity results1}` (`main.tex`, lines 379–433):
  `sameContiguityClass_comp`, `sameContiguityClass_prodMap`, `sameContiguityClass_prodMk`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open PreAbstractSimplicialComplex AbstractSimplicialComplex

private theorem reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ ⦃a b⦄, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.head (hsym hbc)

/-! ### 1. Relative Contiguity on `FaceSphere` and `TriangulatedSphere` -/

namespace FaceSphere

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {X : AbstractSimplicialComplex ι} {x₀ : ι}
variable {Y : AbstractSimplicialComplex κ} {y₀ : κ}
variable {m n : ℕ}

@[simp] theorem cast_cast {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : m = m₁) (hn₁ : n = n₁)
    (hm₂ : m₁ = m₂) (hn₂ : n₁ = n₂) (f : FaceSphere X x₀ m n) :
    (f.cast hm₁ hn₁).cast hm₂ hn₂ = f.cast (hm₁.trans hm₂) (hn₁.trans hn₂) := by
  subst hm₁; subst hn₁; subst hm₂; subst hn₂; simp

/-- Postcomposition with a based simplicial map commutes with dimension casts. -/
theorem cast_comp {m' n' : ℕ} (hm : m = m') (hn : n = n') (f : FaceSphere X x₀ m n)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) : (f.cast hm hn).comp φ hφ = (f.comp φ hφ).cast hm hn := by
  subst hm; subst hn; simp

/-- Two face spheres `f, g : FaceSphere X x₀ m n` are contiguous (`f ~ g`) when for every face
`σ` of `I_m × I_n`, the union `σ.image f ∪ σ.image g` is a face of `X`. -/
def AreContiguous (f g : FaceSphere X x₀ m n) : Prop :=
  PreAbstractSimplicialComplex.AreContiguous f.toSimplicialMap g.toSimplicialMap

theorem areContiguous_def {f g : FaceSphere X x₀ m n} :
    f.AreContiguous g ↔
      PreAbstractSimplicialComplex.AreContiguous f.toSimplicialMap g.toSimplicialMap := by rfl

/-- Because face spheres send `rectBoundary m n` to `{x₀}`, contiguity of face spheres coincides
with pair contiguity relative to `(rectBoundary m n, ofVertex x₀)`. -/
theorem areContiguous_iff_areContiguousPair {f g : FaceSphere X x₀ m n} :
    f.AreContiguous g ↔
      AreContiguousPair (rectBoundary m n) (ofVertex x₀) f.toSimplicialMap g.toSimplicialMap := by
  rw [areContiguous_def, areContiguousPair_iff]
  refine ⟨fun h ↦ ⟨f.mapsSubcomplex_rectBoundary, g.mapsSubcomplex_rectBoundary, h,
    fun σ hσ ↦ ?_⟩, fun h ↦ h.2.2.1⟩
  have hfσ := mem_ofVertex_iff.mp (f.mapsSubcomplex_rectBoundary.map_face hσ)
  have hgσ := mem_ofVertex_iff.mp (g.mapsSubcomplex_rectBoundary.map_face hσ)
  rw [hfσ, hgσ, Finset.union_idempotent]
  exact mem_ofVertex_iff.mpr rfl

@[simp] theorem areContiguousPair_toSimplicialMap_iff {f g : FaceSphere X x₀ m n} :
    AreContiguousPair (rectBoundary m n) (ofVertex x₀) f.toSimplicialMap g.toSimplicialMap ↔
      f.AreContiguous g := areContiguous_iff_areContiguousPair.symm

/-- Contiguity of face spheres reduces to checking every clamped `2 × 2` unit block of
`I_m × I_n`. -/
theorem areContiguous_iff_rectUnitBlock {f g : FaceSphere X x₀ m n} :
    f.AreContiguous g ↔
      ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
        (rectUnitBlock m n i j).image f ∪ (rectUnitBlock m n i j).image g ∈ X := by
  rw [areContiguous_def, PreAbstractSimplicialComplex.areContiguous_iff]
  refine ⟨fun h i j ↦ h (rectUnitBlock_mem_rectComplex m n i j), fun h σ hσ ↦ ?_⟩
  obtain ⟨i, j, hsub⟩ := exists_subset_rectUnitBlock_of_mem_rectComplex hσ
  have hne : (σ.image f.toSimplicialMap ∪ σ.image g.toSimplicialMap).Nonempty :=
    (((rectComplex m n).isRelLowerSet_faces hσ).1.image _).mono Finset.subset_union_left
  refine (X.isRelLowerSet_faces (h i j)).2 ?_ hne
  rw [coe_toSimplicialMap, coe_toSimplicialMap]
  exact Finset.union_subset_union
    (Finset.image_subset_image hsub) (Finset.image_subset_image hsub)

@[simp] theorem AreContiguous.refl (f : FaceSphere X x₀ m n) : f.AreContiguous f :=
  PreAbstractSimplicialComplex.AreContiguous.refl f.toSimplicialMap
theorem AreContiguous.symm {f g : FaceSphere X x₀ m n} (h : f.AreContiguous g) :
    g.AreContiguous f := PreAbstractSimplicialComplex.AreContiguous.symm h

/-- Postcomposition with a based simplicial map preserves contiguity of face spheres. -/
theorem AreContiguous.comp {f g : FaceSphere X x₀ m n} (h : f.AreContiguous g)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) : (f.comp φ hφ).AreContiguous (g.comp φ hφ) := by
  rw [areContiguous_def, toSimplicialMap_comp, toSimplicialMap_comp]
  exact PreAbstractSimplicialComplex.AreContiguous.comp_left φ h

/-- Dimension casts preserve contiguity of face spheres. -/
theorem AreContiguous.cast {m' n' : ℕ} (hm : m = m') (hn : n = n')
    {f g : FaceSphere X x₀ m n} (h : f.AreContiguous g) :
    (f.cast hm hn).AreContiguous (g.cast hm hn) := by
  subst hm; subst hn; simpa only [cast_rfl] using h

@[simp] theorem areContiguous_cast_iff {m' n' : ℕ} (hm : m = m') (hn : n = n')
    {f g : FaceSphere X x₀ m n} :
    (f.cast hm hn).AreContiguous (g.cast hm hn) ↔ f.AreContiguous g := by
  subst hm; subst hn; simp only [cast_rfl]

/-- Two face spheres `f, g : FaceSphere X x₀ m n` are contiguity equivalent (`f ≃ g`) when
connected by a finite sequence of contiguous face spheres (hence relative to `∂(I_m × I_n)`). -/
def ContiguityEquiv (f g : FaceSphere X x₀ m n) : Prop :=
  Relation.ReflTransGen FaceSphere.AreContiguous f g

theorem contiguityEquiv_def {f g : FaceSphere X x₀ m n} :
    f.ContiguityEquiv g ↔ Relation.ReflTransGen FaceSphere.AreContiguous f g := by rfl
@[simp] theorem ContiguityEquiv.refl (f : FaceSphere X x₀ m n) : f.ContiguityEquiv f :=
  Relation.ReflTransGen.refl
theorem ContiguityEquiv.of_areContiguous {f g : FaceSphere X x₀ m n} (h : f.AreContiguous g) :
    f.ContiguityEquiv g := Relation.ReflTransGen.single h
theorem ContiguityEquiv.trans {f g h : FaceSphere X x₀ m n}
    (h₁ : f.ContiguityEquiv g) (h₂ : g.ContiguityEquiv h) : f.ContiguityEquiv h :=
  Relation.ReflTransGen.trans h₁ h₂
theorem ContiguityEquiv.symm {f g : FaceSphere X x₀ m n} (h : f.ContiguityEquiv g) :
    g.ContiguityEquiv f := reflTransGen_symm (fun _ _ ↦ AreContiguous.symm) h

/-- Contiguity equivalence of face spheres of fixed dimensions `(m, n)` is an equivalence
relation. -/
theorem ContiguityEquiv.equivalence (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    Equivalence (@FaceSphere.ContiguityEquiv ι _ X x₀ m n) :=
  ⟨ContiguityEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private theorem contiguityEquiv_ofMapsSubcomplex_of_reflTransGen
    {f₀ g₀ : SimplicialMap
      (rectComplex m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex}
    (hf₀ : f₀.MapsSubcomplex (rectBoundary m n) (ofVertex x₀))
    (hg₀ : g₀.MapsSubcomplex (rectBoundary m n) (ofVertex x₀))
    (hrt : Relation.ReflTransGen (AreContiguousPair (rectBoundary m n) (ofVertex x₀)) f₀ g₀) :
    (ofMapsSubcomplex f₀ hf₀).ContiguityEquiv (ofMapsSubcomplex g₀ hg₀) := by
  induction hrt with
  | refl => exact .refl _
  | tail _ hbc ih =>
    refine (ih hbc.1).trans (.of_areContiguous ?_)
    rw [areContiguous_def, toSimplicialMap_ofMapsSubcomplex, toSimplicialMap_ofMapsSubcomplex]
    exact hbc.2.2.1

/-- Contiguity equivalence of face spheres coincides with `SameContiguityClassPair` relative to
`(rectBoundary m n, ofVertex x₀)`. -/
theorem contiguityEquiv_iff_sameContiguityClassPair {f g : FaceSphere X x₀ m n} :
    f.ContiguityEquiv g ↔
      SameContiguityClassPair (rectBoundary m n) (ofVertex x₀)
        f.toSimplicialMap g.toSimplicialMap := by
  rw [contiguityEquiv_def, sameContiguityClassPair_def]
  refine ⟨fun h ↦ ⟨f.mapsSubcomplex_rectBoundary,
    Relation.ReflTransGen.lift FaceSphere.toSimplicialMap
      (fun _ _ hab ↦ areContiguous_iff_areContiguousPair.mp hab) f g h⟩, fun ⟨hf, hrt⟩ ↦ ?_⟩
  have hg := SameContiguityClassPair.mapsSubcomplex_right ⟨hf, hrt⟩
  have heq_f : ofMapsSubcomplex f.toSimplicialMap hf = f := by ext p; simp
  have heq_g : ofMapsSubcomplex g.toSimplicialMap hg = g := by ext p; simp
  rw [← heq_f, ← heq_g]
  exact contiguityEquiv_ofMapsSubcomplex_of_reflTransGen hf hg hrt

@[simp] theorem sameContiguityClassPair_toSimplicialMap_iff {f g : FaceSphere X x₀ m n} :
    SameContiguityClassPair (rectBoundary m n) (ofVertex x₀)
      f.toSimplicialMap g.toSimplicialMap ↔ f.ContiguityEquiv g :=
  contiguityEquiv_iff_sameContiguityClassPair.symm

/-- Contiguity equivalence of face spheres implies plain contiguity equivalence of underlying
simplicial maps. -/
theorem ContiguityEquiv.sameContiguityClass {f g : FaceSphere X x₀ m n}
    (h : f.ContiguityEquiv g) : SameContiguityClass f.toSimplicialMap g.toSimplicialMap :=
  (contiguityEquiv_iff_sameContiguityClassPair.mp h).sameContiguityClass

/-- Postcomposition with a based simplicial map preserves contiguity equivalence of face
spheres. -/
theorem ContiguityEquiv.comp {f g : FaceSphere X x₀ m n} (h : f.ContiguityEquiv g)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) : (f.comp φ hφ).ContiguityEquiv (g.comp φ hφ) :=
  Relation.ReflTransGen.lift (fun k : FaceSphere X x₀ m n ↦ k.comp φ hφ)
    (fun _ _ hab ↦ hab.comp φ hφ) f g h

/-- Dimension casts preserve contiguity equivalence of face spheres. -/
theorem ContiguityEquiv.cast {m' n' : ℕ} (hm : m = m') (hn : n = n')
    {f g : FaceSphere X x₀ m n} (h : f.ContiguityEquiv g) :
    (f.cast hm hn).ContiguityEquiv (g.cast hm hn) := by
  subst hm; subst hn; simpa only [cast_rfl] using h

@[simp] theorem contiguityEquiv_cast_iff {m' n' : ℕ} (hm : m = m') (hn : n = n')
    {f g : FaceSphere X x₀ m n} :
    (f.cast hm hn).ContiguityEquiv (g.cast hm hn) ↔ f.ContiguityEquiv g := by
  subst hm; subst hn; simp only [cast_rfl]

end FaceSphere

namespace TriangulatedSphere

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {X : AbstractSimplicialComplex ι} {x₀ : ι}
variable {Y : AbstractSimplicialComplex κ} {y₀ : κ}
variable {m n : ℕ}

@[simp] theorem cast_rfl (f : TriangulatedSphere X x₀ m n) : f.cast rfl rfl = f := by ext p; simp
@[simp] theorem toSimplicialMap_comp (f : TriangulatedSphere X x₀ m n)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) : (f.comp φ hφ).toSimplicialMap = φ.comp f.toSimplicialMap :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- Two triangulated spheres `f, g : TriangulatedSphere X x₀ m n` are contiguous when for every
face `σ` of `I_{m, n}`, the union `σ.image f ∪ σ.image g` is a face of `X`. -/
def AreContiguous (f g : TriangulatedSphere X x₀ m n) : Prop :=
  PreAbstractSimplicialComplex.AreContiguous f.toSimplicialMap g.toSimplicialMap

theorem areContiguous_def {f g : TriangulatedSphere X x₀ m n} :
    f.AreContiguous g ↔
      PreAbstractSimplicialComplex.AreContiguous f.toSimplicialMap g.toSimplicialMap := by rfl

/-- Contiguity of triangulated spheres coincides with pair contiguity relative to
`(rectBoundary m n, ofVertex x₀)`. -/
theorem areContiguous_iff_areContiguousPair {f g : TriangulatedSphere X x₀ m n} :
    f.AreContiguous g ↔
      AreContiguousPair (rectBoundary m n) (ofVertex x₀) f.toSimplicialMap g.toSimplicialMap := by
  rw [areContiguous_def, areContiguousPair_iff]
  refine ⟨fun h ↦ ⟨f.mapsSubcomplex_rectBoundary, g.mapsSubcomplex_rectBoundary, h,
    fun σ hσ ↦ ?_⟩, fun h ↦ h.2.2.1⟩
  have hfσ := mem_ofVertex_iff.mp (f.mapsSubcomplex_rectBoundary.map_face hσ)
  have hgσ := mem_ofVertex_iff.mp (g.mapsSubcomplex_rectBoundary.map_face hσ)
  rw [hfσ, hgσ, Finset.union_idempotent]
  exact mem_ofVertex_iff.mpr rfl

@[simp] theorem areContiguousPair_toSimplicialMap_iff {f g : TriangulatedSphere X x₀ m n} :
    AreContiguousPair (rectBoundary m n) (ofVertex x₀) f.toSimplicialMap g.toSimplicialMap ↔
      f.AreContiguous g := areContiguous_iff_areContiguousPair.symm

/-- Contiguity of triangulated spheres reduces to checking upper-left and lower-right clamped unit
triangles of `I_{m, n}`. -/
theorem areContiguous_iff_triangles {f g : TriangulatedSphere X x₀ m n} :
    f.AreContiguous g ↔
      (∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
        (rectUpperTriangle m n i j).image f ∪ (rectUpperTriangle m n i j).image g ∈ X) ∧
      (∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
        (rectLowerTriangle m n i j).image f ∪ (rectLowerTriangle m n i j).image g ∈ X) := by
  rw [areContiguous_def, PreAbstractSimplicialComplex.areContiguous_iff]
  refine ⟨fun h ↦ ⟨fun i j ↦ h (rectUpperTriangle_mem_rectTriangulation m n i j),
    fun i j ↦ h (rectLowerTriangle_mem_rectTriangulation m n i j)⟩, fun ⟨hup, hlow⟩ σ hσ ↦ ?_⟩
  have hne : (σ.image f.toSimplicialMap ∪ σ.image g.toSimplicialMap).Nonempty :=
    (((rectTriangulation m n).isRelLowerSet_faces hσ).1.image _).mono Finset.subset_union_left
  obtain ⟨i, j, hsub | hsub⟩ := exists_subset_rectTriangle_of_mem_rectTriangulation hσ
  · refine (X.isRelLowerSet_faces (hup i j)).2 ?_ hne
    rw [coe_toSimplicialMap, coe_toSimplicialMap]
    exact Finset.union_subset_union
      (Finset.image_subset_image hsub) (Finset.image_subset_image hsub)
  · refine (X.isRelLowerSet_faces (hlow i j)).2 ?_ hne
    rw [coe_toSimplicialMap, coe_toSimplicialMap]
    exact Finset.union_subset_union
      (Finset.image_subset_image hsub) (Finset.image_subset_image hsub)

@[simp] theorem AreContiguous.refl (f : TriangulatedSphere X x₀ m n) : f.AreContiguous f :=
  PreAbstractSimplicialComplex.AreContiguous.refl f.toSimplicialMap
theorem AreContiguous.symm {f g : TriangulatedSphere X x₀ m n} (h : f.AreContiguous g) :
    g.AreContiguous f := PreAbstractSimplicialComplex.AreContiguous.symm h

/-- Postcomposition with a based simplicial map preserves contiguity of triangulated spheres. -/
theorem AreContiguous.comp {f g : TriangulatedSphere X x₀ m n} (h : f.AreContiguous g)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) : (f.comp φ hφ).AreContiguous (g.comp φ hφ) := by
  rw [areContiguous_def, toSimplicialMap_comp, toSimplicialMap_comp]
  exact PreAbstractSimplicialComplex.AreContiguous.comp_left φ h

/-- Dimension casts preserve contiguity of triangulated spheres. -/
theorem AreContiguous.cast {m' n' : ℕ} (hm : m = m') (hn : n = n')
    {f g : TriangulatedSphere X x₀ m n} (h : f.AreContiguous g) :
    (f.cast hm hn).AreContiguous (g.cast hm hn) := by
  subst hm; subst hn; simpa only [cast_rfl] using h

/-- Two triangulated spheres `f, g : TriangulatedSphere X x₀ m n` are contiguity equivalent when
connected by a finite sequence of contiguous triangulated spheres. -/
def ContiguityEquiv (f g : TriangulatedSphere X x₀ m n) : Prop :=
  Relation.ReflTransGen TriangulatedSphere.AreContiguous f g

theorem contiguityEquiv_def {f g : TriangulatedSphere X x₀ m n} :
    f.ContiguityEquiv g ↔ Relation.ReflTransGen TriangulatedSphere.AreContiguous f g := by rfl
@[simp] theorem ContiguityEquiv.refl (f : TriangulatedSphere X x₀ m n) : f.ContiguityEquiv f :=
  Relation.ReflTransGen.refl
theorem ContiguityEquiv.of_areContiguous {f g : TriangulatedSphere X x₀ m n}
    (h : f.AreContiguous g) : f.ContiguityEquiv g := Relation.ReflTransGen.single h
theorem ContiguityEquiv.trans {f g h : TriangulatedSphere X x₀ m n}
    (h₁ : f.ContiguityEquiv g) (h₂ : g.ContiguityEquiv h) : f.ContiguityEquiv h :=
  Relation.ReflTransGen.trans h₁ h₂
theorem ContiguityEquiv.symm {f g : TriangulatedSphere X x₀ m n} (h : f.ContiguityEquiv g) :
    g.ContiguityEquiv f := reflTransGen_symm (fun _ _ ↦ AreContiguous.symm) h

private theorem contiguityEquiv_ofMapsSubcomplex_of_reflTransGen
    {f₀ g₀ : SimplicialMap
      (rectTriangulation m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex}
    (hf₀ : f₀.MapsSubcomplex (rectBoundary m n) (ofVertex x₀))
    (hg₀ : g₀.MapsSubcomplex (rectBoundary m n) (ofVertex x₀))
    (hrt : Relation.ReflTransGen (AreContiguousPair (rectBoundary m n) (ofVertex x₀)) f₀ g₀) :
    (ofMapsSubcomplex f₀ hf₀).ContiguityEquiv (ofMapsSubcomplex g₀ hg₀) := by
  induction hrt with
  | refl => exact .refl _
  | tail _ hbc ih =>
    refine (ih hbc.1).trans (.of_areContiguous ?_)
    rw [areContiguous_def, toSimplicialMap_ofMapsSubcomplex, toSimplicialMap_ofMapsSubcomplex]
    exact hbc.2.2.1

/-- Contiguity equivalence of triangulated spheres coincides with `SameContiguityClassPair`
relative to `(rectBoundary m n, ofVertex x₀)`. -/
theorem contiguityEquiv_iff_sameContiguityClassPair {f g : TriangulatedSphere X x₀ m n} :
    f.ContiguityEquiv g ↔
      SameContiguityClassPair (rectBoundary m n) (ofVertex x₀)
        f.toSimplicialMap g.toSimplicialMap := by
  rw [contiguityEquiv_def, sameContiguityClassPair_def]
  refine ⟨fun h ↦ ⟨f.mapsSubcomplex_rectBoundary,
    Relation.ReflTransGen.lift TriangulatedSphere.toSimplicialMap
      (fun _ _ hab ↦ areContiguous_iff_areContiguousPair.mp hab) f g h⟩, fun ⟨hf, hrt⟩ ↦ ?_⟩
  have hg := SameContiguityClassPair.mapsSubcomplex_right ⟨hf, hrt⟩
  have heq_f : ofMapsSubcomplex f.toSimplicialMap hf = f := by ext p; simp
  have heq_g : ofMapsSubcomplex g.toSimplicialMap hg = g := by ext p; simp
  rw [← heq_f, ← heq_g]
  exact contiguityEquiv_ofMapsSubcomplex_of_reflTransGen hf hg hrt

@[simp] theorem sameContiguityClassPair_toSimplicialMap_iff {f g : TriangulatedSphere X x₀ m n} :
    SameContiguityClassPair (rectBoundary m n) (ofVertex x₀)
      f.toSimplicialMap g.toSimplicialMap ↔ f.ContiguityEquiv g :=
  contiguityEquiv_iff_sameContiguityClassPair.symm

/-- Postcomposition with a based simplicial map preserves contiguity equivalence of triangulated
spheres. -/
theorem ContiguityEquiv.comp {f g : TriangulatedSphere X x₀ m n} (h : f.ContiguityEquiv g)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) : (f.comp φ hφ).ContiguityEquiv (g.comp φ hφ) :=
  Relation.ReflTransGen.lift (fun k : TriangulatedSphere X x₀ m n ↦ k.comp φ hφ)
    (fun _ _ hab ↦ hab.comp φ hφ) f g h

/-- Dimension casts preserve contiguity equivalence of triangulated spheres. -/
theorem ContiguityEquiv.cast {m' n' : ℕ} (hm : m = m') (hn : n = n')
    {f g : TriangulatedSphere X x₀ m n} (h : f.ContiguityEquiv g) :
    (f.cast hm hn).ContiguityEquiv (g.cast hm hn) := by
  subst hm; subst hn; simpa only [cast_rfl] using h

end TriangulatedSphere

/-- Pulling back contiguous face spheres along `E : I_{m, n} → I_m × I_n` yields contiguous
triangulated spheres. -/
theorem FaceSphere.AreContiguous.toTriangulatedSphere {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    {f g : FaceSphere X x₀ m n} (h : f.AreContiguous g) :
    f.toTriangulatedSphere.AreContiguous g.toTriangulatedSphere := by
  rw [TriangulatedSphere.areContiguous_def, FaceSphere.toSimplicialMap_toTriangulatedSphere,
    FaceSphere.toSimplicialMap_toTriangulatedSphere]
  exact PreAbstractSimplicialComplex.AreContiguous.comp_right h (rectBridgeMap m n)

/-- Pulling back contiguity-equivalent face spheres along `E : I_{m, n} → I_m × I_n` yields
contiguity-equivalent triangulated spheres. -/
theorem FaceSphere.ContiguityEquiv.toTriangulatedSphere {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    {f g : FaceSphere X x₀ m n} (h : f.ContiguityEquiv g) :
    f.toTriangulatedSphere.ContiguityEquiv g.toTriangulatedSphere :=
  Relation.ReflTransGen.lift FaceSphere.toTriangulatedSphere
    (fun _ _ hab ↦ hab.toTriangulatedSphere) f g h

/-! ### 2. Integer Lattice Translation `T_{p, q}` and Localized Rectangular Patching -/

/-- The integer grid precomplex `ℤ × ℤ` formed as the categorical product of two copies of the
simplicial integer line `intLineComplex`. -/
def intGridComplex : PreAbstractSimplicialComplex (ℤ × ℤ) :=
  intLineComplex.categoricalProd intLineComplex

theorem intGridComplex_def : intGridComplex = intLineComplex.categoricalProd intLineComplex := by
  rfl

@[simp, grind =] theorem mem_intGridComplex {σ : Finset (ℤ × ℤ)} :
    σ ∈ intGridComplex ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, |u.1 - v.1| ≤ 1 ∧ |u.2 - v.2| ≤ 1 := by
  rw [intGridComplex_def, PreAbstractSimplicialComplex.mem_categoricalProd, mem_intLineComplex,
    mem_intLineComplex, Finset.image_nonempty, Finset.image_nonempty]
  simp only [Finset.forall_mem_image]
  exact ⟨fun ⟨⟨hne, h₁⟩, _, h₂⟩ ↦ ⟨hne, fun u hu v hv ↦ ⟨h₁ hu hv, h₂ hu hv⟩⟩,
    fun ⟨hne, h⟩ ↦ ⟨⟨hne, fun ⦃u⦄ hu ⦃v⦄ hv ↦ (h u hu v hv).1⟩,
      hne, fun ⦃u⦄ hu ⦃v⦄ hv ↦ (h u hu v hv).2⟩⟩

/-- The integer lattice translation `T_{p, q} : ℤ × ℤ → ℤ × ℤ` sending `(i, j) ↦ (i - p, j - q)`
as a simplicial map of `intGridComplex`. -/
def intTranslateMap (p q : ℤ) : SimplicialMap intGridComplex intGridComplex where
  toFun u := (u.1 - p, u.2 - q)
  map_face' σ hσ := by
    obtain ⟨hne, hstep⟩ := mem_intGridComplex.mp hσ
    refine mem_intGridComplex.mpr ⟨hne.image _, fun x hx y hy ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have h := hstep u hu v hv
    exact ⟨by rw [show (u.1 - p) - (v.1 - p) = u.1 - v.1 by ring]; exact h.1,
      by rw [show (u.2 - q) - (v.2 - q) = u.2 - v.2 by ring]; exact h.2⟩

@[simp, grind =] theorem intTranslateMap_apply (p q : ℤ) (u : ℤ × ℤ) :
    intTranslateMap p q u = (u.1 - p, u.2 - q) := by rfl
@[simp] theorem intTranslateMap_zero_zero :
    intTranslateMap 0 0 = SimplicialMap.id intGridComplex :=
  DFunLike.ext _ _ fun ⟨_, _⟩ ↦ by simp

/-- Composition of integer lattice translations adds their shift vectors. -/
theorem intTranslateMap_comp (p₁ q₁ p₂ q₂ : ℤ) :
    (intTranslateMap p₂ q₂).comp (intTranslateMap p₁ q₁) =
      intTranslateMap (p₁ + p₂) (q₁ + q₂) :=
  DFunLike.ext _ _ fun ⟨_, _⟩ ↦ by ext <;> simp <;> ring

/-- Simplicial embedding of the standard rectangle `I_{q - p} × I_{s - r}` onto the sub-rectangle
`[p, q] × [r, s] ⊆ I_m × I_n` for `p ≤ q ≤ m` and `r ≤ s ≤ n` (inverse to `T_{p, r}` on
`[p, q] × [r, s]`). -/
def subRectEmbed {m n p q r s : ℕ} (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n) :
    SimplicialMap (rectComplex (q - p) (s - r)).toPreAbstractSimplicialComplex
      (rectComplex m n).toPreAbstractSimplicialComplex where
  toFun u := (⟨p + u.1.val, by omega⟩, ⟨r + u.2.val, by omega⟩)
  map_face' σ hσ := by
    change σ ∈ rectComplex (q - p) (s - r) at hσ
    change σ.image _ ∈ rectComplex m n
    obtain ⟨hne, hstep⟩ := mem_rectComplex.mp hσ
    refine mem_rectComplex.mpr ⟨hne.image _, fun x hx y hy ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have h := hstep u hu v hv
    simp only; omega

@[simp, grind =] theorem subRectEmbed_apply {m n p q r s : ℕ}
    (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n)
    (u : Fin (q - p + 1) × Fin (s - r + 1)) :
    subRectEmbed hpq hqm hrs hsn u = (⟨p + u.1.val, by omega⟩, ⟨r + u.2.val, by omega⟩) := by rfl

/-- Boundary vertices of `I_{q - p} × I_{s - r}` correspond under `subRectEmbed` to vertices of
`[p, q] × [r, s]` with first coordinate in `{p, q}` or second coordinate in `{r, s}`. -/
theorem forall_subRectEmbed_rectBoundary_iff {m n p q r s : ℕ}
    (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n)
    {P : Fin (m + 1) × Fin (n + 1) → Prop} :
    (∀ u ∈ (rectBoundary (q - p) (s - r)).vertices, P (subRectEmbed hpq hqm hrs hsn u)) ↔
      ∀ u : Fin (m + 1) × Fin (n + 1),
        p ≤ u.1.val → u.1.val ≤ q → r ≤ u.2.val → u.2.val ≤ s →
        (u.1.val = p ∨ u.1.val = q ∨ u.2.val = r ∨ u.2.val = s) → P u := by
  refine ⟨fun h u hp hq hr hs hbd ↦ ?_, fun h u hu ↦ ?_⟩
  · let v : Fin (q - p + 1) × Fin (s - r + 1) :=
      (⟨u.1.val - p, by omega⟩, ⟨u.2.val - r, by omega⟩)
    have hv : v ∈ (rectBoundary (q - p) (s - r)).vertices := by
      rw [mem_vertices_rectBoundary]
      rcases hbd with h₁ | h₁ | h₂ | h₂
      · exact Or.inl (Or.inl (Fin.ext (by dsimp [v]; omega)))
      · exact Or.inl (Or.inr (Fin.ext (by dsimp [v]; omega)))
      · exact Or.inr (Or.inl (Fin.ext (by dsimp [v]; omega)))
      · exact Or.inr (Or.inr (Fin.ext (by dsimp [v]; omega)))
    have heq : subRectEmbed hpq hqm hrs hsn v = u := by ext <;> simp [v] <;> omega
    exact heq ▸ h v hv
  · rw [mem_vertices_rectBoundary] at hu
    apply h (subRectEmbed hpq hqm hrs hsn u) (by simp) (by simp; omega) (by simp) (by simp; omega)
    rcases hu with (h₁ | h₁) | (h₂ | h₂)
    · exact Or.inl (by simp [h₁])
    · exact Or.inr (Or.inl (by simp [h₁, hpq]))
    · exact Or.inr (Or.inr (Or.inl (by simp [h₂])))
    · exact Or.inr (Or.inr (Or.inr (by simp [h₂, hrs])))

namespace FaceSphere

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}

/-- Restriction `f_R` of a face sphere `f : FaceSphere X x₀ m n` to a sub-rectangle
`[p, q] × [r, s]` whose boundary maps to `x₀`, translated to `I_{q - p} × I_{s - r}`. -/
def restrictSubRect {m n p q r s : ℕ} (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n)
    (f : FaceSphere X x₀ m n)
    (hfR : ∀ u ∈ (rectBoundary (q - p) (s - r)).vertices,
      f (subRectEmbed hpq hqm hrs hsn u) = x₀) : FaceSphere X x₀ (q - p) (s - r) where
  toSimplicialMap := f.toSimplicialMap.comp (subRectEmbed hpq hqm hrs hsn)
  map_boundary u hu := by rw [SimplicialMap.comp_apply, toSimplicialMap_apply]; exact hfR u hu

@[simp, grind =] theorem restrictSubRect_apply {m n p q r s : ℕ}
    (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n) (f : FaceSphere X x₀ m n)
    (hfR : ∀ u ∈ (rectBoundary (q - p) (s - r)).vertices,
      f (subRectEmbed hpq hqm hrs hsn u) = x₀)
    (u : Fin (q - p + 1) × Fin (s - r + 1)) :
    f.restrictSubRect hpq hqm hrs hsn hfR u = f (subRectEmbed hpq hqm hrs hsn u) := by
  change (f.toSimplicialMap.comp (subRectEmbed hpq hqm hrs hsn)) u = _
  rw [SimplicialMap.comp_apply, toSimplicialMap_apply]

private def patchSubRectFun {m n p q r s : ℕ} (f : FaceSphere X x₀ m n)
    (g : FaceSphere X x₀ (q - p) (s - r)) (u : Fin (m + 1) × Fin (n + 1)) : ι :=
  if h : p ≤ u.1.val ∧ u.1.val ≤ q ∧ r ≤ u.2.val ∧ u.2.val ≤ s then
    g (⟨u.1.val - p, by omega⟩, ⟨u.2.val - r, by omega⟩)
  else f u

private theorem patchSubRectFun_eq_of_subRect_boundary {m n p q r s : ℕ}
    (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n) (f : FaceSphere X x₀ m n)
    (hfR : ∀ u ∈ (rectBoundary (q - p) (s - r)).vertices,
      f (subRectEmbed hpq hqm hrs hsn u) = x₀)
    (g : FaceSphere X x₀ (q - p) (s - r)) {u : Fin (m + 1) × Fin (n + 1)}
    (hp : p ≤ u.1.val) (hq : u.1.val ≤ q) (hr : r ≤ u.2.val) (hs : u.2.val ≤ s)
    (hbd : u.1.val = p ∨ u.1.val = q ∨ u.2.val = r ∨ u.2.val = s) :
    patchSubRectFun f g u = x₀ ∧ f u = x₀ := by
  have hfu : f u = x₀ :=
    (forall_subRectEmbed_rectBoundary_iff hpq hqm hrs hsn
      (P := fun w ↦ f w = x₀)).mp hfR u hp hq hr hs hbd
  refine ⟨?_, hfu⟩
  dsimp only [patchSubRectFun]
  split_ifs with h
  · apply g.map_boundary
    rw [mem_vertices_rectBoundary]
    rcases hbd with h₁ | h₁ | h₂ | h₂
    · exact Or.inl (Or.inl (Fin.ext (by simp; omega)))
    · exact Or.inl (Or.inr (Fin.ext (by simp; omega)))
    · exact Or.inr (Or.inl (Fin.ext (by simp; omega)))
    · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))
  · exact False.elim (h ⟨hp, hq, hr, hs⟩)

private theorem patchSubRectFun_block_union_mem {m n p q r s : ℕ}
    (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n) (f : FaceSphere X x₀ m n)
    (hfR : ∀ u ∈ (rectBoundary (q - p) (s - r)).vertices,
      f (subRectEmbed hpq hqm hrs hsn u) = x₀)
    {g₁ g₂ : FaceSphere X x₀ (q - p) (s - r)} (hg : g₁.AreContiguous g₂)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (rectUnitBlock m n i j).image (patchSubRectFun f g₁) ∪
      (rectUnitBlock m n i j).image (patchSubRectFun f g₂) ∈ X := by
  by_cases hin :
      p ≤ i.val ∧ (clampSucc m i).val ≤ q ∧ r ≤ j.val ∧ (clampSucc n j).val ≤ s
  · obtain ⟨hpi, hiq, hrj, hjs⟩ := hin
    have him : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
    have hjn : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
    rw [val_clampSucc] at hiq hjs
    let i₀ : Fin (q - p + 1) := ⟨i.val - p, by omega⟩
    let j₀ : Fin (s - r + 1) := ⟨j.val - r, by omega⟩
    have himg : ∀ g : FaceSphere X x₀ (q - p) (s - r),
        (rectUnitBlock m n i j).image (patchSubRectFun f g) =
          (rectUnitBlock (q - p) (s - r) i₀ j₀).image g := by
      intro g
      have hv00 : subRectEmbed hpq hqm hrs hsn (i₀, j₀) = (i, j) := by
        ext <;> simp [i₀, j₀] <;> omega
      have hv10 : subRectEmbed hpq hqm hrs hsn (clampSucc (q - p) i₀, j₀) =
          (clampSucc m i, j) := by ext <;> simp [i₀, j₀] <;> omega
      have hv01 : subRectEmbed hpq hqm hrs hsn (i₀, clampSucc (s - r) j₀) =
          (i, clampSucc n j) := by ext <;> simp [i₀, j₀] <;> omega
      have hv11 : subRectEmbed hpq hqm hrs hsn (clampSucc (q - p) i₀, clampSucc (s - r) j₀) =
          (clampSucc m i, clampSucc n j) := by ext <;> simp [i₀, j₀] <;> omega
      have hsub : rectUnitBlock m n i j =
          (rectUnitBlock (q - p) (s - r) i₀ j₀).image (subRectEmbed hpq hqm hrs hsn) := by
        rw [rectUnitBlock_def, rectUnitBlock_def]
        simp only [Finset.image_insert, Finset.image_singleton, hv00, hv10, hv01, hv11]
      rw [hsub, Finset.image_image]
      refine Finset.image_congr fun v _ ↦ ?_
      have hv1 := v.1.isLt; have hv2 := v.2.isLt
      dsimp only [Function.comp_apply, patchSubRectFun]
      split_ifs with h
      · apply congrArg g; ext <;> simp
      · exfalso; apply h; simp only [subRectEmbed_apply]; omega
    rw [himg g₁, himg g₂]
    exact areContiguous_iff_rectUnitBlock.mp hg i₀ j₀
  · have heq : ∀ g : FaceSphere X x₀ (q - p) (s - r),
        ∀ u ∈ rectUnitBlock m n i j, patchSubRectFun f g u = f u := by
      intro g u hu
      by_cases hu_in : p ≤ u.1.val ∧ u.1.val ≤ q ∧ r ≤ u.2.val ∧ u.2.val ≤ s
      · obtain ⟨hpu, huq, hru, hus⟩ := hu_in
        have him : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
        have hjn : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
        have hubounds :
            i.val ≤ u.1.val ∧ u.1.val ≤ (clampSucc m i).val ∧
            (clampSucc m i).val ≤ i.val + 1 ∧
            j.val ≤ u.2.val ∧ u.2.val ≤ (clampSucc n j).val ∧
            (clampSucc n j).val ≤ j.val + 1 := by
          rcases mem_rectUnitBlock.mp hu with rfl | rfl | rfl | rfl <;>
            simp only [val_clampSucc] <;> omega
        have hbd : u.1.val = p ∨ u.1.val = q ∨ u.2.val = r ∨ u.2.val = s := by omega
        have h₀ := patchSubRectFun_eq_of_subRect_boundary hpq hqm hrs hsn f hfR g
          hpu huq hru hus hbd
        exact h₀.1.trans h₀.2.symm
      · dsimp only [patchSubRectFun]; split_ifs; rfl
    rw [Finset.image_congr (heq g₁), Finset.image_congr (heq g₂), Finset.union_idempotent]
    exact f.map_face (rectUnitBlock_mem_rectComplex m n i j)

/-- Patch a face sphere `g : FaceSphere X x₀ (q - p) (s - r)` into `f : FaceSphere X x₀ m n` on
the sub-rectangle `[p, q] × [r, s]` whenever `f` maps `∂([p, q] × [r, s])` to `x₀`. -/
def patchSubRect {m n p q r s : ℕ} (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n)
    (f : FaceSphere X x₀ m n)
    (hfR : ∀ u ∈ (rectBoundary (q - p) (s - r)).vertices,
      f (subRectEmbed hpq hqm hrs hsn u) = x₀)
    (g : FaceSphere X x₀ (q - p) (s - r)) : FaceSphere X x₀ m n :=
  ofBlocks (patchSubRectFun f g)
    (fun i j ↦ by
      have h := patchSubRectFun_block_union_mem hpq hqm hrs hsn f hfR (.refl g) i j
      rwa [Finset.union_idempotent] at h)
    (fun u hu ↦ by
      by_cases hu_in : p ≤ u.1.val ∧ u.1.val ≤ q ∧ r ≤ u.2.val ∧ u.2.val ≤ s
      · obtain ⟨hpu, huq, hru, hus⟩ := hu_in
        have hbd : u.1.val = p ∨ u.1.val = q ∨ u.2.val = r ∨ u.2.val = s := by
          rcases mem_vertices_rectBoundary.mp hu with (h₁ | h₁) | (h₂ | h₂)
          · have : u.1.val = 0 := congrArg Fin.val h₁; omega
          · have : u.1.val = m := congrArg Fin.val h₁; omega
          · have : u.2.val = 0 := congrArg Fin.val h₂; omega
          · have : u.2.val = n := congrArg Fin.val h₂; omega
        exact (patchSubRectFun_eq_of_subRect_boundary hpq hqm hrs hsn f hfR g
          hpu huq hru hus hbd).1
      · dsimp only [patchSubRectFun]; split_ifs; exact f.map_boundary hu)

@[simp, grind =] theorem patchSubRect_apply {m n p q r s : ℕ}
    (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n) (f : FaceSphere X x₀ m n)
    (hfR : ∀ u ∈ (rectBoundary (q - p) (s - r)).vertices,
      f (subRectEmbed hpq hqm hrs hsn u) = x₀)
    (g : FaceSphere X x₀ (q - p) (s - r)) (u : Fin (m + 1) × Fin (n + 1)) :
    f.patchSubRect hpq hqm hrs hsn hfR g u =
      if h : p ≤ u.1.val ∧ u.1.val ≤ q ∧ r ≤ u.2.val ∧ u.2.val ≤ s then
        g (⟨u.1.val - p, by omega⟩, ⟨u.2.val - r, by omega⟩)
      else f u := ofBlocks_apply _ _ _ u

@[simp] theorem patchSubRect_restrictSubRect {m n p q r s : ℕ}
    (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n) (f : FaceSphere X x₀ m n)
    (hfR : ∀ u ∈ (rectBoundary (q - p) (s - r)).vertices,
      f (subRectEmbed hpq hqm hrs hsn u) = x₀) :
    f.patchSubRect hpq hqm hrs hsn hfR (f.restrictSubRect hpq hqm hrs hsn hfR) = f := by
  ext u; rw [patchSubRect_apply]; split_ifs with h
  · rw [restrictSubRect_apply]; apply congrArg f; ext <;> simp <;> omega
  · rfl

/-- Contiguous maps on the sub-rectangle `[p, q] × [r, s]` patch to contiguous face spheres on
`I_m × I_n`. -/
theorem AreContiguous.patchSubRect {m n p q r s : ℕ}
    (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n) (f : FaceSphere X x₀ m n)
    (hfR : ∀ u ∈ (rectBoundary (q - p) (s - r)).vertices,
      f (subRectEmbed hpq hqm hrs hsn u) = x₀)
    {g₁ g₂ : FaceSphere X x₀ (q - p) (s - r)} (h : g₁.AreContiguous g₂) :
    (f.patchSubRect hpq hqm hrs hsn hfR g₁).AreContiguous
      (f.patchSubRect hpq hqm hrs hsn hfR g₂) := by
  rw [areContiguous_iff_rectUnitBlock]
  intro i j
  change (rectUnitBlock m n i j).image ⇑(ofBlocks (patchSubRectFun f g₁) _ _) ∪
    (rectUnitBlock m n i j).image ⇑(ofBlocks (patchSubRectFun f g₂) _ _) ∈ X
  rw [coe_ofBlocks, coe_ofBlocks]
  exact patchSubRectFun_block_union_mem hpq hqm hrs hsn f hfR h i j

/-- Contiguity-equivalent maps on `[p, q] × [r, s]` patch to contiguity-equivalent face spheres on
`I_m × I_n`. -/
theorem ContiguityEquiv.patchSubRect {m n p q r s : ℕ}
    (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n) (f : FaceSphere X x₀ m n)
    (hfR : ∀ u ∈ (rectBoundary (q - p) (s - r)).vertices,
      f (subRectEmbed hpq hqm hrs hsn u) = x₀)
    {g₁ g₂ : FaceSphere X x₀ (q - p) (s - r)} (h : g₁.ContiguityEquiv g₂) :
    (f.patchSubRect hpq hqm hrs hsn hfR g₁).ContiguityEquiv
      (f.patchSubRect hpq hqm hrs hsn hfR g₂) :=
  Relation.ReflTransGen.lift (f.patchSubRect hpq hqm hrs hsn hfR)
    (fun _ _ hab ↦ hab.patchSubRect hpq hqm hrs hsn f hfR) g₁ g₂ h

/-- Localized contiguity patching: if the restriction `f_R` of `f` to `[p, q] × [r, s]` is
contiguity equivalent (relative to `∂R`) to `g`, then `f` is contiguity equivalent (relative to
`∂(I_m × I_n)`) to the patched face sphere `f.patchSubRect hpq hqm hrs hsn hfR g`. -/
theorem contiguityEquiv_patchSubRect {m n p q r s : ℕ}
    (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n) (f : FaceSphere X x₀ m n)
    (hfR : ∀ u ∈ (rectBoundary (q - p) (s - r)).vertices,
      f (subRectEmbed hpq hqm hrs hsn u) = x₀)
    {g : FaceSphere X x₀ (q - p) (s - r)}
    (h : (f.restrictSubRect hpq hqm hrs hsn hfR).ContiguityEquiv g) :
    f.ContiguityEquiv (f.patchSubRect hpq hqm hrs hsn hfR g) := by
  simpa only [patchSubRect_restrictSubRect] using h.patchSubRect hpq hqm hrs hsn f hfR

end FaceSphere

/-! ### 3. Compositions, Categorical Products, and Pairings of Contiguity-Equivalent Maps -/

/-- Compositions `g ∘ f` and `g' ∘ f'` of contiguity-equivalent simplicial maps `f ≃ f'` and
`g ≃ g'` are contiguity equivalent. -/
theorem sameContiguityClass_comp {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {P : PreAbstractSimplicialComplex γ}
    {f f' : SimplicialMap K L} {g g' : SimplicialMap L P}
    (hf : SameContiguityClass f f') (hg : SameContiguityClass g g') :
    SameContiguityClass (g.comp f) (g'.comp f') := hg.comp hf

/-- Coordinatewise products `f × g` and `f' × g'` of contiguous simplicial maps `f ~ f'` and
`g ~ g'` are contiguous. -/
theorem areContiguous_prodMap {α β γ δ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    {K₁ : PreAbstractSimplicialComplex α} {K₂ : PreAbstractSimplicialComplex β}
    {X₁ : PreAbstractSimplicialComplex γ} {X₂ : PreAbstractSimplicialComplex δ}
    {f f' : SimplicialMap K₁ X₁} {g g' : SimplicialMap K₂ X₂}
    (hf : AreContiguous f f') (hg : AreContiguous g g') :
    AreContiguous (SimplicialMap.prodMap f g) (SimplicialMap.prodMap f' g') := by
  rw [areContiguous_to_categoricalProd_iff]
  have hfst₁ : (SimplicialMap.fst X₁ X₂).comp (SimplicialMap.prodMap f g) =
      f.comp (SimplicialMap.fst K₁ K₂) := DFunLike.ext _ _ fun _ ↦ by simp
  have hfst₂ : (SimplicialMap.fst X₁ X₂).comp (SimplicialMap.prodMap f' g') =
      f'.comp (SimplicialMap.fst K₁ K₂) := DFunLike.ext _ _ fun _ ↦ by simp
  have hsnd₁ : (SimplicialMap.snd X₁ X₂).comp (SimplicialMap.prodMap f g) =
      g.comp (SimplicialMap.snd K₁ K₂) := DFunLike.ext _ _ fun _ ↦ by simp
  have hsnd₂ : (SimplicialMap.snd X₁ X₂).comp (SimplicialMap.prodMap f' g') =
      g'.comp (SimplicialMap.snd K₁ K₂) := DFunLike.ext _ _ fun _ ↦ by simp
  rw [hfst₁, hfst₂, hsnd₁, hsnd₂]
  exact ⟨hf.comp_right _, hg.comp_right _⟩

/-- Coordinatewise products `f × g` and `f' × g'` of contiguity-equivalent simplicial maps
`f ≃ f'` and `g ≃ g'` are contiguity equivalent. -/
theorem sameContiguityClass_prodMap {α β γ δ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    {K₁ : PreAbstractSimplicialComplex α} {K₂ : PreAbstractSimplicialComplex β}
    {X₁ : PreAbstractSimplicialComplex γ} {X₂ : PreAbstractSimplicialComplex δ}
    {f f' : SimplicialMap K₁ X₁} {g g' : SimplicialMap K₂ X₂}
    (hf : SameContiguityClass f f') (hg : SameContiguityClass g g') :
    SameContiguityClass (SimplicialMap.prodMap f g) (SimplicialMap.prodMap f' g') :=
  (Relation.ReflTransGen.lift (fun k ↦ SimplicialMap.prodMap k g)
    (fun _ _ hab ↦ areContiguous_prodMap hab (.refl g)) f f' hf).trans
    (Relation.ReflTransGen.lift (fun k ↦ SimplicialMap.prodMap f' k)
      (fun _ _ hab ↦ areContiguous_prodMap (.refl f') hab) g g' hg)

/-- Pairings `(f, g)` and `(f', g')` into a categorical product `X × Y` of contiguity-equivalent
simplicial maps `f ≃ f'` and `g ≃ g'` are contiguity equivalent. -/
theorem sameContiguityClass_prodMk {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {X : PreAbstractSimplicialComplex β}
    {Y : PreAbstractSimplicialComplex γ}
    {f f' : SimplicialMap K X} {g g' : SimplicialMap K Y}
    (hf : SameContiguityClass f f') (hg : SameContiguityClass g g') :
    SameContiguityClass (SimplicialMap.prodMk f g) (SimplicialMap.prodMk f' g') :=
  sameContiguityClass_prodMk_iff.mpr ⟨hf, hg⟩

end Papers.arxiv_2503_23651
