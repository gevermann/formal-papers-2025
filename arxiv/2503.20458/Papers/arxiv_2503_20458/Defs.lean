module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iwan Praton, Weiran Zeng, "Amicable
   Triangle and Rectangles on the Integer Lattice", arXiv:2503.20458,
   https://arxiv.org/abs/2503.20458. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import PaperLib.Geometry.Polygon.EarClipping
public import PaperLib.Geometry.Polygon.InteriorSector
public import PaperLib.Geometry.Polygon.MidpointInversion
public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.Pick
public import PaperLib.Geometry.Polygon.Quadrilateral
public import PaperLib.Geometry.Polygon.Regular.Basic
public import PaperLib.Geometry.Polygon.Regular.Inradius
public import PaperLib.Geometry.Polygon.Regular.Isoperimetric
public import PaperLib.Geometry.Polygon.RightAngled
public import PaperLib.Geometry.Polygon.SignedArea
public import PaperLib.Geometry.Polygon.Triangulation
public import Mathlib.Geometry.Euclidean.Volume.Triangle
import PaperLib.Geometry.Euclidean.Tetrahedron
import TauCeti.Topology.FilledHull
/-!
# Planar Lattice Polygons, Heronian Triangles, Rectangles, and Amicability

Core definitions, congruence characterizations, and area/perimeter identities for planar polygons,
triangles, and rectangles on the Euclidean plane and integer lattice $\mathbb{Z}^2$:

* **Planar polygon area, equability, congruence, and amicability**: Lebesgue enclosed area
  `polygonArea`, equability `IsEquablePolygon`, rigid-motion congruence `AreCongruentPolygons`,
  and amicability `AreAmicablePolygons` (distinct up to rigid motion with swapped area and
  perimeter).
* **Lattice and Heronian triangles**: `IsLatticeTriangle`, `IsHeronianTriangle`,
  `AreCongruentTriangles`, `AreAmicableTriangles`, side-multiset congruence
  `areCongruentTriangles_iff_side_multiset`, and the natural-number Heron formula
  `heronian_triangle_heron_nat`.
* **Planar and lattice rectangles**: `IsRectangle`, `IsLatticeRectangle`,
  `AreCongruentRectangles`, `AreAmicableRectangles`, edge-length and perimeter formulas,
  simplicity and area formula `IsRectangle.polygonArea_eq`, side-multiset congruence
  `areCongruentRectangles_iff_side_multiset`, concrete constructors `axisAlignedRectangle` and
  `latticeRectangle`, and positive/negative witnesses.

## Main declarations

* `Papers.arxiv_2503_20458.polygonArea`,
  `Papers.arxiv_2503_20458.polygonArea_eq_abs_signedArea`,
  `Papers.arxiv_2503_20458.polygonArea_pos`,
  `Papers.arxiv_2503_20458.polygonArea_triangle_eq_volume`,
  `Papers.arxiv_2503_20458.IsEquablePolygon`,
  `Papers.arxiv_2503_20458.AreCongruentPolygons`,
  `Papers.arxiv_2503_20458.AreAmicablePolygons`.
* `Papers.arxiv_2503_20458.IsLatticeTriangle`,
  `Papers.arxiv_2503_20458.IsHeronianTriangle`,
  `Papers.arxiv_2503_20458.AreCongruentTriangles`,
  `Papers.arxiv_2503_20458.AreAmicableTriangles`,
  `Papers.arxiv_2503_20458.triangleSideMultiset`,
  `Papers.arxiv_2503_20458.areCongruentTriangles_iff_side_multiset`,
  `Papers.arxiv_2503_20458.heronian_triangle_heron_nat`.
* `Papers.arxiv_2503_20458.IsRectangle`,
  `Papers.arxiv_2503_20458.IsLatticeRectangle`,
  `Papers.arxiv_2503_20458.AreCongruentRectangles`,
  `Papers.arxiv_2503_20458.AreAmicableRectangles`,
  `Papers.arxiv_2503_20458.IsRectangle.isSimple`,
  `Papers.arxiv_2503_20458.IsRectangle.polygonArea_eq`,
  `Papers.arxiv_2503_20458.rectangleSideMultiset`,
  `Papers.arxiv_2503_20458.areCongruentRectangles_iff_side_multiset`,
  `Papers.arxiv_2503_20458.axisAlignedRectangle`,
  `Papers.arxiv_2503_20458.latticeRectangle`.

## Source correspondence

* `main.tex` (arXiv:2503.20458):
  - Introduction and Section *Triangles*: definitions of equable polygon (`IsEquablePolygon`),
    lattice polygon (`Polygon.IsLatticePolygon`), amicable polygons (`AreAmicablePolygons`),
    Heronian triangles (`IsHeronianTriangle`), rigid-motion equivalence
    (`AreCongruentPolygons`, `AreCongruentTriangles`), and the companion lattice triangles with
    side lengths `(9, 12, 15)` and `(3, 25, 26)`.
  - Section *Rectangles*: lattice rectangles (`IsRectangle`, `IsLatticeRectangle`), rigid-motion
    equivalence (`AreCongruentRectangles`), amicable rectangles (`AreAmicableRectangles`), area and
    perimeter formulas (`IsRectangle.polygonArea_eq`, `IsRectangle.perimeter_eq`), and concrete
    lattice rectangle witnesses.

## Formalization Notes

None in this module (the linear-system typo in the proof of the rectangle classification theorem is
handled in the rectangle classification module).
-/
@[expose] public section
open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2503_20458

/-! ### Planar polygons, area, congruence, and amicability -/

section PlanarPolygons

/-- The planar Lebesgue area `MeasureTheory.Measure.real MeasureTheory.volume poly.enclosedRegion`
enclosed by a planar `n`-gon `poly` in $\mathbb{R}^2$. -/
noncomputable def polygonArea {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : ℝ :=
  MeasureTheory.Measure.real MeasureTheory.volume poly.enclosedRegion

/-- Definitional unfolding of `polygonArea`. -/
theorem polygonArea_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    polygonArea poly = MeasureTheory.Measure.real MeasureTheory.volume poly.enclosedRegion := rfl

/-- Cyclic relabelling of vertices preserves `polygonArea`. -/
@[simp, grind =]
theorem polygonArea_rotate {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    polygonArea poly.rotate = polygonArea poly := by
  rw [polygonArea_def, polygonArea_def, Polygon.enclosedRegion_rotate]

/-- Reversing vertex order preserves `polygonArea`. -/
@[simp, grind =]
theorem polygonArea_reverse {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    polygonArea poly.reverse = polygonArea poly := by
  rw [polygonArea_def, polygonArea_def, Polygon.enclosedRegion_reverse]

/-- For any simple planar polygon in $\mathbb{R}^2$, `polygonArea poly` equals the absolute value of
its signed area with respect to `EuclideanGeometry.stdPlaneOrientation`. -/
theorem polygonArea_eq_abs_signedArea {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    polygonArea poly = |poly.signedArea EuclideanGeometry.stdPlaneOrientation| := by
  cases n with
  | zero =>
    have hbd : poly.boundary ℝ = ∅ := by
      ext x
      simp [Polygon.mem_boundary_iff]
    have hbdC : (poly.map EuclideanGeometry.planeToComplexL2).boundary ℝ = ∅ := by
      ext z
      simp [Polygon.mem_boundary_iff]
    have hfill :
        TauCeti.filledHull ((poly.map EuclideanGeometry.planeToComplexL2).boundary ℝ) = ∅ := by
      rw [hbdC]
      refine TauCeti.filledHull_eq_self ?_ ?_
      · rw [Set.compl_empty]
        exact isPreconnected_univ
      · rw [Set.compl_empty]
        exact NormedSpace.unbounded_univ ℝ ℂ
    have henc : poly.enclosedRegion = ∅ := by
      rw [Polygon.enclosedRegion_eq_preimage_filledHull, hfill, Set.preimage_empty]
    rw [polygonArea_def, henc, MeasureTheory.measureReal_empty,
      Polygon.signedArea_zero_vertices, abs_zero]
  | succ m =>
    rw [polygonArea_def]
    exact hS.measureReal_enclosedRegion_eq_abs_signedArea

/-- Every nonempty simple planar polygon in $\mathbb{R}^2$ has strictly positive `polygonArea`. -/
theorem polygonArea_pos {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    0 < polygonArea poly := by
  rw [polygonArea_def]
  exact hS.measureReal_enclosedRegion_pos

/-- For any nondegenerate triangle `T` in $\mathbb{R}^2$, `polygonArea T.toPolygon` equals
`T.volume`. -/
theorem polygonArea_triangle_eq_volume (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    polygonArea T.toPolygon = T.volume := by
  rw [polygonArea_eq_abs_signedArea T.toPolygon_isSimple,
    T.abs_signedArea_toPolygon_eq_volume EuclideanGeometry.stdPlaneOrientation]

/-- A planar polygon is **equable** if its enclosed area equals its perimeter. -/
def IsEquablePolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : Prop :=
  polygonArea poly = poly.perimeter

/-- Definitional unfolding of `IsEquablePolygon`. -/
theorem isEquablePolygon_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsEquablePolygon poly ↔ polygonArea poly = poly.perimeter := Iff.rfl

/-- Characterization of `IsEquablePolygon`. -/
@[simp, grind =]
theorem isEquablePolygon_iff {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    IsEquablePolygon poly ↔ polygonArea poly = poly.perimeter := Iff.rfl

/-- Two planar polygons in $\mathbb{R}^2$ are **congruent** (up to rigid motion) if there exists a
global affine isometry equivalence mapping the boundary of the first onto the boundary of the
second. -/
def AreCongruentPolygons {n m : ℕ} (p : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (q : Polygon (EuclideanSpace ℝ (Fin 2)) m) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
    f '' p.boundary ℝ = q.boundary ℝ

/-- Definitional unfolding of `AreCongruentPolygons`. -/
theorem areCongruentPolygons_def {n m : ℕ} (p : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (q : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    AreCongruentPolygons p q ↔
      ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
        f '' p.boundary ℝ = q.boundary ℝ :=
  Iff.rfl

/-- Every planar polygon is congruent to itself. -/
theorem areCongruentPolygons_refl {n : ℕ} (p : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    AreCongruentPolygons p p :=
  ⟨AffineIsometryEquiv.refl ℝ _, Set.image_id _⟩

/-- Congruence of planar polygons is symmetric. -/
theorem AreCongruentPolygons.symm {n m : ℕ} {p : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) m} (h : AreCongruentPolygons p q) :
    AreCongruentPolygons q p := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, ?_⟩
  rw [← hf, ← Set.image_comp]
  simp

/-- Symmetry of `AreCongruentPolygons`. -/
theorem areCongruentPolygons_symm {n m : ℕ} {p : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) m} :
    AreCongruentPolygons p q ↔ AreCongruentPolygons q p :=
  ⟨AreCongruentPolygons.symm, AreCongruentPolygons.symm⟩

/-- Congruence of planar polygons is transitive. -/
theorem AreCongruentPolygons.trans {n m k : ℕ} {p : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) m} {r : Polygon (EuclideanSpace ℝ (Fin 2)) k}
    (hpq : AreCongruentPolygons p q) (hqr : AreCongruentPolygons q r) :
    AreCongruentPolygons p r := by
  obtain ⟨f, hf⟩ := hpq
  obtain ⟨g, hg⟩ := hqr
  refine ⟨f.trans g, ?_⟩
  change (g ∘ f) '' p.boundary ℝ = r.boundary ℝ
  rw [Set.image_comp, hf, hg]

/-- Transitivity of `AreCongruentPolygons`. -/
theorem areCongruentPolygons_trans {n m k : ℕ} {p : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) m} {r : Polygon (EuclideanSpace ℝ (Fin 2)) k}
    (hpq : AreCongruentPolygons p q) (hqr : AreCongruentPolygons q r) :
    AreCongruentPolygons p r :=
  hpq.trans hqr

private lemma extremePoints_image_affineEquiv_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E ≃ᵃ[ℝ] E) (S : Set E) :
    (f '' S).extremePoints ℝ ⊆ f '' S.extremePoints ℝ := by
  rintro _ ⟨⟨y, hyS, rfl⟩, hyext⟩
  refine ⟨y, ⟨hyS, fun u huS v hvS huv ↦ ?_⟩, rfl⟩
  rcases (openSegment_eq_image_lineMap (𝕜 := ℝ) u v).subset huv with ⟨t, ht, hty⟩
  have hline : f y ∈ openSegment ℝ (f u) (f v) :=
    (openSegment_eq_image_lineMap (𝕜 := ℝ) (f u) (f v)).superset
      ⟨t, ht, by simpa [← AffineMap.comp_lineMap] using congrArg f hty⟩
  exact f.injective (hyext (Set.mem_image_of_mem f huS) (Set.mem_image_of_mem f hvS) hline)

private lemma extremePoints_image_affineEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E ≃ᵃ[ℝ] E) (S : Set E) :
    (f '' S).extremePoints ℝ = f '' S.extremePoints ℝ := by
  refine Set.Subset.antisymm (extremePoints_image_affineEquiv_subset f S) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨Set.mem_image_of_mem f hy.1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hseg
  rcases (openSegment_eq_image_lineMap (𝕜 := ℝ) (f u) (f v)).subset hseg with ⟨t, ht, hty⟩
  have hline : y ∈ openSegment ℝ u v :=
    (openSegment_eq_image_lineMap (𝕜 := ℝ) u v).superset
      ⟨t, ht, f.injective (by simpa [← AffineMap.comp_lineMap] using hty)⟩
  exact congrArg f (hy.2 hu hv hline)

private lemma image_vertexSet_eq_of_image_boundary_eq {n m : ℕ}
    {p : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hp : (p.hull ℝ).extremePoints ℝ = p.vertexSet)
    (hq : (q.hull ℝ).extremePoints ℝ = q.vertexSet)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hf : f '' p.boundary ℝ = q.boundary ℝ) :
    f '' p.vertexSet = q.vertexSet := by
  have hhull : f '' p.hull ℝ = q.hull ℝ := by
    rw [← p.convexHull_boundary_eq_hull, ← q.convexHull_boundary_eq_hull]
    have h := f.toAffineMap.image_convexHull (p.boundary ℝ)
    have hf' : (f.toAffineMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ''
        p.boundary ℝ = q.boundary ℝ := hf
    rw [hf'] at h
    exact h
  have hext : (f '' p.hull ℝ).extremePoints ℝ = f '' (p.hull ℝ).extremePoints ℝ := by
    simpa [AffineEquiv.coe_coe] using
      extremePoints_image_affineEquiv f.toAffineEquiv (p.hull ℝ)
  rw [← hp, ← hq, ← hext, hhull]

/-- Two planar polygons in $\mathbb{R}^2$ are **amicable** if they are not congruent up to rigid
motion, the area of the first equals the perimeter of the second, and the area of the second equals
the perimeter of the first. -/
def AreAmicablePolygons {n m : ℕ} (p : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (q : Polygon (EuclideanSpace ℝ (Fin 2)) m) : Prop :=
  ¬ AreCongruentPolygons p q ∧ polygonArea p = q.perimeter ∧ polygonArea q = p.perimeter

/-- Definitional unfolding of `AreAmicablePolygons`. -/
theorem areAmicablePolygons_def {n m : ℕ} (p : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (q : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    AreAmicablePolygons p q ↔
      ¬ AreCongruentPolygons p q ∧ polygonArea p = q.perimeter ∧ polygonArea q = p.perimeter :=
  Iff.rfl

/-- Characterization of `AreAmicablePolygons`. -/
@[simp, grind =]
theorem areAmicablePolygons_iff {n m : ℕ} {p : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) m} :
    AreAmicablePolygons p q ↔
      ¬ AreCongruentPolygons p q ∧ polygonArea p = q.perimeter ∧ polygonArea q = p.perimeter :=
  Iff.rfl

/-- Amicability of planar polygons is symmetric. -/
theorem AreAmicablePolygons.symm {n m : ℕ} {p : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) m} (h : AreAmicablePolygons p q) :
    AreAmicablePolygons q p :=
  ⟨fun hc ↦ h.1 hc.symm, h.2.2, h.2.1⟩

/-- Symmetry of `AreAmicablePolygons`. -/
theorem areAmicablePolygons_symm {n m : ℕ} {p : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) m} :
    AreAmicablePolygons p q ↔ AreAmicablePolygons q p :=
  ⟨AreAmicablePolygons.symm, AreAmicablePolygons.symm⟩

end PlanarPolygons

/-! ### Lattice triangles, Heronian triangles, and triangle congruence -/

section Triangles

/-- A nondegenerate triangle `T` in $\mathbb{R}^2$ is a **lattice triangle** if all three of its
vertices lie on $\mathbb{Z}^2$. -/
def IsLatticeTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  T.toPolygon.IsLatticePolygon

/-- Definitional unfolding of `IsLatticeTriangle`. -/
theorem isLatticeTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsLatticeTriangle T ↔ T.toPolygon.IsLatticePolygon := Iff.rfl

/-- Characterization of `IsLatticeTriangle`. -/
@[simp, grind =]
theorem isLatticeTriangle_iff {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsLatticeTriangle T ↔ T.toPolygon.IsLatticePolygon := Iff.rfl

/-- A nondegenerate triangle `T` in $\mathbb{R}^2$ is **Heronian** if all three of its side
lengths and its area are natural numbers. -/
def IsHeronianTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ i : Fin 3, ∃ k : ℕ, T.toPolygon.edgeLength i = k) ∧ (∃ A : ℕ, T.volume = A)

/-- Definitional unfolding of `IsHeronianTriangle`. -/
theorem isHeronianTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsHeronianTriangle T ↔
      (∀ i : Fin 3, ∃ k : ℕ, T.toPolygon.edgeLength i = k) ∧ (∃ A : ℕ, T.volume = A) :=
  Iff.rfl

/-- Characterization of `IsHeronianTriangle`. -/
@[simp, grind =]
theorem isHeronianTriangle_iff {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsHeronianTriangle T ↔
      (∀ i : Fin 3, ∃ k : ℕ, T.toPolygon.edgeLength i = k) ∧ (∃ A : ℕ, T.volume = A) :=
  Iff.rfl

/-- Two triangles in $\mathbb{R}^2$ are **congruent** if their underlying $3$-gons are congruent up
to rigid motion. -/
def AreCongruentTriangles (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  AreCongruentPolygons T₁.toPolygon T₂.toPolygon

/-- Definitional unfolding of `AreCongruentTriangles`. -/
theorem areCongruentTriangles_def (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    AreCongruentTriangles T₁ T₂ ↔ AreCongruentPolygons T₁.toPolygon T₂.toPolygon := Iff.rfl

/-- Every triangle is congruent to itself. -/
theorem areCongruentTriangles_refl (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    AreCongruentTriangles T T :=
  areCongruentPolygons_refl T.toPolygon

/-- Symmetry of `AreCongruentTriangles`. -/
theorem AreCongruentTriangles.symm {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : AreCongruentTriangles T₁ T₂) : AreCongruentTriangles T₂ T₁ :=
  AreCongruentPolygons.symm h

/-- Transitivity of `AreCongruentTriangles`. -/
theorem AreCongruentTriangles.trans {T₁ T₂ T₃ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h₁₂ : AreCongruentTriangles T₁ T₂) (h₂₃ : AreCongruentTriangles T₂ T₃) :
    AreCongruentTriangles T₁ T₃ :=
  AreCongruentPolygons.trans h₁₂ h₂₃

/-- Two triangles in $\mathbb{R}^2$ are **amicable** if their underlying $3$-gons are amicable. -/
def AreAmicableTriangles (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  AreAmicablePolygons T₁.toPolygon T₂.toPolygon

/-- Definitional unfolding of `AreAmicableTriangles`. -/
theorem areAmicableTriangles_def (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    AreAmicableTriangles T₁ T₂ ↔ AreAmicablePolygons T₁.toPolygon T₂.toPolygon := Iff.rfl

/-- Characterization of `AreAmicableTriangles` in terms of `Affine.Triangle.volume` and
`Polygon.perimeter`. -/
@[simp, grind =]
theorem areAmicableTriangles_iff (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    AreAmicableTriangles T₁ T₂ ↔
      ¬ AreCongruentTriangles T₁ T₂ ∧
        T₁.volume = T₂.toPolygon.perimeter ∧ T₂.volume = T₁.toPolygon.perimeter := by
  rw [areAmicableTriangles_def, areAmicablePolygons_iff, areCongruentTriangles_def,
    polygonArea_triangle_eq_volume, polygonArea_triangle_eq_volume]

/-- Symmetry of `AreAmicableTriangles`. -/
theorem AreAmicableTriangles.symm {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : AreAmicableTriangles T₁ T₂) : AreAmicableTriangles T₂ T₁ :=
  AreAmicablePolygons.symm h

/-- Unordered 3-element multiset of Euclidean side lengths of a triangle in $\mathbb{R}^2$. -/
noncomputable def triangleSideMultiset
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Multiset ℝ :=
  ↑[T.toPolygon.edgeLength 0, T.toPolygon.edgeLength 1, T.toPolygon.edgeLength 2]

/-- Definitional unfolding of `triangleSideMultiset`. -/
theorem triangleSideMultiset_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleSideMultiset T =
      ↑[T.toPolygon.edgeLength 0, T.toPolygon.edgeLength 1, T.toPolygon.edgeLength 2] :=
  rfl

private lemma triangle_edgeLength_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.toPolygon.edgeLength 0 = dist (T.points 0) (T.points 1) := rfl

private lemma triangle_edgeLength_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.toPolygon.edgeLength 1 = dist (T.points 1) (T.points 2) := rfl

private lemma triangle_edgeLength_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.toPolygon.edgeLength 2 = dist (T.points 2) (T.points 0) := rfl

private lemma multiset_three_swap_left {α : Type*} (a b c : α) :
    (↑[a, b, c] : Multiset α) = ↑[b, a, c] :=
  Multiset.coe_eq_coe.mpr (List.Perm.swap a b [c]).symm

private lemma multiset_three_swap_right {α : Type*} (a b c : α) :
    (↑[a, b, c] : Multiset α) = ↑[a, c, b] :=
  Multiset.coe_eq_coe.mpr ((List.Perm.swap b c []).cons a).symm

private lemma dist_multiset_perm_fin3
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin 3)) :
    (↑[dist (p (σ 0)) (p (σ 1)), dist (p (σ 1)) (p (σ 2)), dist (p (σ 2)) (p (σ 0))] :
        Multiset ℝ) =
      ↑[dist (p 0) (p 1), dist (p 1) (p 2), dist (p 2) (p 0)] := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by omega
  have h1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by omega
  have h2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by omega
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals first
    | exact absurd (h0.trans h1.symm) h01
    | exact absurd (h0.trans h2.symm) h02
    | exact absurd (h1.trans h2.symm) h12
    | (rw [h0, h1, h2]; done)
    | (rw [h0, h1, h2]
       first
       | exact (multiset_three_swap_right _ _ _).trans (multiset_three_swap_left _ _ _)
       | exact (multiset_three_swap_left _ _ _).trans (multiset_three_swap_right _ _ _)
       | (rw [dist_comm (p 1) (p 0), dist_comm (p 0) (p 2), dist_comm (p 2) (p 1)]
          exact multiset_three_swap_right _ _ _)
       | (rw [dist_comm (p 0) (p 2), dist_comm (p 2) (p 1), dist_comm (p 1) (p 0)]
          exact (multiset_three_swap_left _ _ _).trans
            ((multiset_three_swap_right _ _ _).trans (multiset_three_swap_left _ _ _)))
       | (rw [dist_comm (p 2) (p 1), dist_comm (p 1) (p 0), dist_comm (p 0) (p 2)]
          exact multiset_three_swap_left _ _ _))

private lemma exists_perm_dist_eq_of_side_multiset_eq
    (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (h : triangleSideMultiset T₁ = triangleSideMultiset T₂) :
    ∃ σ : Equiv.Perm (Fin 3),
      ∀ i j : Fin 3,
        dist (T₁.points i) (T₁.points j) = dist (T₂.points (σ i)) (T₂.points (σ j)) := by
  rw [triangleSideMultiset_def, triangleSideMultiset_def, triangle_edgeLength_zero,
    triangle_edgeLength_one, triangle_edgeLength_two, triangle_edgeLength_zero,
    triangle_edgeLength_one, triangle_edgeLength_two] at h
  set d01 := dist (T₁.points 0) (T₁.points 1)
  set d12 := dist (T₁.points 1) (T₁.points 2)
  set d20 := dist (T₁.points 2) (T₁.points 0)
  set e01 := dist (T₂.points 0) (T₂.points 1)
  set e12 := dist (T₂.points 1) (T₂.points 2)
  set e20 := dist (T₂.points 2) (T₂.points 0)
  have hmem01 : d01 ∈ (↑[e01, e12, e20] : Multiset ℝ) :=
    h ▸ (by simp only [Multiset.mem_coe, List.mem_cons, true_or] :
      d01 ∈ (↑[d01, d12, d20] : Multiset ℝ))
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem01
  have mk_perm : ∀ (σ : Equiv.Perm (Fin 3)),
      dist (T₁.points 0) (T₁.points 1) = dist (T₂.points (σ 0)) (T₂.points (σ 1)) →
      dist (T₁.points 1) (T₁.points 2) = dist (T₂.points (σ 1)) (T₂.points (σ 2)) →
      dist (T₁.points 2) (T₁.points 0) = dist (T₂.points (σ 2)) (T₂.points (σ 0)) →
      ∃ σ : Equiv.Perm (Fin 3),
        ∀ i j : Fin 3,
          dist (T₁.points i) (T₁.points j) = dist (T₂.points (σ i)) (T₂.points (σ j)) := by
    intro σ h01 h12 h20
    refine ⟨σ, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp only [dist_self]
    · exact h01
    · exact (dist_comm _ _).trans (h20.trans (dist_comm _ _))
    · exact (dist_comm _ _).trans (h01.trans (dist_comm _ _))
    · exact h12
    · exact h20
    · exact (dist_comm _ _).trans (h12.trans (dist_comm _ _))
  have two_eq : ∀ {x : ℝ} (y z : ℝ), (↑[x, y] : Multiset ℝ) = ↑[x, z] → y = z :=
    fun {x} _ _ hxy ↦
      (List.cons.inj
        (List.perm_singleton.mp ((List.perm_cons x).mp (Multiset.coe_eq_coe.mp hxy)))).1
  rcases hmem01 with h01 | h01 | h01
  · have hrest : (↑[d12, d20] : Multiset ℝ) = ↑[e12, e20] :=
      (Multiset.cons_inj_right d01).mp (h01 ▸ h)
    have hmem12 : d12 ∈ (↑[e12, e20] : Multiset ℝ) :=
      hrest ▸ (by simp only [Multiset.mem_coe, List.mem_cons, true_or] :
        d12 ∈ (↑[d12, d20] : Multiset ℝ))
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem12
    rcases hmem12 with h12 | h12
    · exact mk_perm 1 h01 h12 (two_eq d20 e20 (h12 ▸ hrest))
    · have h20 : d20 = e12 := two_eq d20 e12
        ((h12 ▸ hrest).trans (Multiset.coe_eq_coe.mpr (List.Perm.swap e12 e20 []).symm))
      exact mk_perm (Equiv.swap 0 1) (h01.trans (dist_comm _ _))
        (h12.trans (dist_comm _ _)) (h20.trans (dist_comm _ _))
  · have h' : (↑[d01, d12, d20] : Multiset ℝ) = ↑[e12, e01, e20] :=
      h.trans (multiset_three_swap_left e01 e12 e20)
    have hrest : (↑[d12, d20] : Multiset ℝ) = ↑[e01, e20] :=
      (Multiset.cons_inj_right d01).mp (h01 ▸ h')
    have hmem12 : d12 ∈ (↑[e01, e20] : Multiset ℝ) :=
      hrest ▸ (by simp only [Multiset.mem_coe, List.mem_cons, true_or] :
        d12 ∈ (↑[d12, d20] : Multiset ℝ))
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem12
    rcases hmem12 with h12 | h12
    · exact mk_perm (Equiv.swap 0 2) (h01.trans (dist_comm _ _))
        (h12.trans (dist_comm _ _)) ((two_eq d20 e20 (h12 ▸ hrest)).trans (dist_comm _ _))
    · have h20 : d20 = e01 := two_eq d20 e01
        ((h12 ▸ hrest).trans (Multiset.coe_eq_coe.mpr (List.Perm.swap e01 e20 []).symm))
      exact mk_perm ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) h01 h12 h20
  · have h' : (↑[d01, d12, d20] : Multiset ℝ) = ↑[e20, e01, e12] := by
      rw [h, multiset_three_swap_right, multiset_three_swap_left]
    have hrest : (↑[d12, d20] : Multiset ℝ) = ↑[e01, e12] :=
      (Multiset.cons_inj_right d01).mp (h01 ▸ h')
    have hmem12 : d12 ∈ (↑[e01, e12] : Multiset ℝ) :=
      hrest ▸ (by simp only [Multiset.mem_coe, List.mem_cons, true_or] :
        d12 ∈ (↑[d12, d20] : Multiset ℝ))
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem12
    rcases hmem12 with h12 | h12
    · exact mk_perm ((Equiv.swap 0 1).trans (Equiv.swap 1 2)) h01 h12
        (two_eq d20 e12 (h12 ▸ hrest))
    · have h20 : d20 = e01 := two_eq d20 e01
        ((h12 ▸ hrest).trans (Multiset.coe_eq_coe.mpr (List.Perm.swap e01 e12 []).symm))
      exact mk_perm (Equiv.swap 1 2) (h01.trans (dist_comm _ _))
        (h12.trans (dist_comm _ _)) (h20.trans (dist_comm _ _))

private lemma affineSegment_subset_triangle_boundary
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {a b : Fin 3} (hab : a ≠ b) :
    affineSegment ℝ (p a) (p b) ⊆
      (⟨p⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).boundary ℝ := by
  intro x hx
  rw [Polygon.boundary]
  simp only [Set.mem_iUnion, Polygon.edgeSet]
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd rfl hab
    | exact ⟨0, hx⟩
    | exact ⟨1, hx⟩
    | exact ⟨2, hx⟩
    | (rw [affineSegment_comm] at hx; first | exact ⟨0, hx⟩ | exact ⟨1, hx⟩ | exact ⟨2, hx⟩)

private lemma triangle_inj_boundary_subset
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {f : Fin 3 → Fin 3} (hf : Function.Injective f) :
    (⟨p ∘ f⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).boundary ℝ ⊆
      (⟨p⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).boundary ℝ := by
  rintro x hx
  rw [Polygon.boundary] at hx
  simp only [Set.mem_iUnion, Polygon.edgeSet] at hx
  rcases hx with ⟨i, hi⟩
  exact affineSegment_subset_triangle_boundary p (hf.ne (by fin_cases i <;> decide)) hi

private lemma triangle_perm_boundary_eq
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin 3)) :
    (⟨fun i ↦ p (σ i)⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).boundary ℝ =
      (⟨p⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).boundary ℝ := by
  refine Set.Subset.antisymm (triangle_inj_boundary_subset p σ.injective) ?_
  have hsub := triangle_inj_boundary_subset (p ∘ σ) σ.symm.injective
  have hcomp : ((p ∘ σ) ∘ σ.symm) = p := by
    ext i
    simp
  rwa [hcomp] at hsub

private lemma triangle_extremePoints_hull
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (T.toPolygon.hull ℝ).extremePoints ℝ = T.toPolygon.vertexSet := by
  have hne : T.toPolygon.signedArea EuclideanGeometry.stdPlaneOrientation ≠ 0 := by
    intro h0
    have h1 := T.abs_signedArea_toPolygon_eq_volume EuclideanGeometry.stdPlaneOrientation
    rw [h0, abs_zero, ← polygonArea_triangle_eq_volume] at h1
    exact (polygonArea_pos T.toPolygon_isSimple).ne' h1.symm
  rcases hne.lt_or_gt with hneg | hpos
  · have hs : 0 < T.toPolygon.reverse.signedArea EuclideanGeometry.stdPlaneOrientation := by
      rw [Polygon.signedArea_reverse]
      exact neg_pos.mpr hneg
    let e : Fin 3 ≃ Fin 3 := Equiv.neg (Fin 3)
    let T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨T.points ∘ e, T.independent.comp_embedding e.toEmbedding⟩
    have hpoly : T'.toPolygon = T.toPolygon.reverse :=
      Polygon.ext fun i ↦ (Polygon.reverse_apply T.toPolygon i).symm
    have hrev : T.toPolygon.reverse.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
      rw [← hpoly]
      exact (T'.toPolygon_isStrictlyPosConvex_iff EuclideanGeometry.stdPlaneOrientation).mpr
        (hpoly ▸ hs)
    simpa [Polygon.hull_reverse, Polygon.vertexSet_reverse] using hrev.extremePoints_hull
  · exact ((T.toPolygon_isStrictlyPosConvex_iff EuclideanGeometry.stdPlaneOrientation).mpr
      hpos).extremePoints_hull

/-- Two triangles in $\mathbb{R}^2$ are congruent up to rigid motion if and only if their
3-element multisets of side lengths coincide (SSS congruence). -/
theorem areCongruentTriangles_iff_side_multiset
    (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    AreCongruentTriangles T₁ T₂ ↔ triangleSideMultiset T₁ = triangleSideMultiset T₂ := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    have hv : f '' T₁.toPolygon.vertexSet = T₂.toPolygon.vertexSet :=
      image_vertexSet_eq_of_image_boundary_eq
        (triangle_extremePoints_hull T₁) (triangle_extremePoints_hull T₂) f hf
    have hmem : ∀ i : Fin 3, ∃ j : Fin 3, f (T₁.points i) = T₂.points j := by
      intro i
      obtain ⟨j, hj⟩ := Polygon.mem_vertexSet_iff.mp
        (hv ▸ Set.mem_image_of_mem f (T₁.toPolygon.apply_mem_vertexSet i))
      exact ⟨j, hj.symm⟩
    choose g hg using hmem
    have hg_inj : Function.Injective g := by
      intro i₁ i₂ heq
      apply T₁.independent.injective
      apply f.injective
      rw [hg i₁, hg i₂, heq]
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hσ : ∀ i : Fin 3, f (T₁.points i) = T₂.points (σ i) := hg
    rw [triangleSideMultiset_def, triangleSideMultiset_def, triangle_edgeLength_zero,
      triangle_edgeLength_one, triangle_edgeLength_two, triangle_edgeLength_zero,
      triangle_edgeLength_one, triangle_edgeLength_two]
    have h01 : dist (T₁.points 0) (T₁.points 1) = dist (T₂.points (σ 0)) (T₂.points (σ 1)) := by
      rw [← hσ 0, ← hσ 1, f.isometry.dist_eq]
    have h12 : dist (T₁.points 1) (T₁.points 2) = dist (T₂.points (σ 1)) (T₂.points (σ 2)) := by
      rw [← hσ 1, ← hσ 2, f.isometry.dist_eq]
    have h20 : dist (T₁.points 2) (T₁.points 0) = dist (T₂.points (σ 2)) (T₂.points (σ 0)) := by
      rw [← hσ 2, ← hσ 0, f.isometry.dist_eq]
    rw [h01, h12, h20]
    exact dist_multiset_perm_fin3 T₂.points σ
  · intro h
    obtain ⟨σ, hσ⟩ := exists_perm_dist_eq_of_side_multiset_eq T₁ T₂ h
    obtain ⟨f, hf⟩ :=
      EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq T₁.points (T₂.points ∘ σ) hσ
    refine ⟨f, ?_⟩
    have hmap : T₁.toPolygon.map f.toAffineMap =
        (⟨fun i ↦ T₂.points (σ i)⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :=
      Polygon.ext fun i ↦ (Polygon.map_apply f.toAffineMap T₁.toPolygon i).trans (hf i)
    have hbd := Polygon.boundary_map f.toAffineMap T₁.toPolygon
    rw [hmap, triangle_perm_boundary_eq T₂.points σ] at hbd
    exact hbd.symm

private lemma sort_three_nat (x y z : ℕ) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ (↑[x, y, z] : Multiset ℕ) = ↑[a, b, c] := by
  by_cases hxy : x ≤ y <;> by_cases hyz : y ≤ z <;> by_cases hxz : x ≤ z
  · exact ⟨x, y, z, hxy, hyz, rfl⟩
  · omega
  · exact ⟨x, z, y, hxz, by omega, multiset_three_swap_right x y z⟩
  · exact ⟨z, x, y, by omega, hxy, by rw [multiset_three_swap_right, multiset_three_swap_left]⟩
  · exact ⟨y, x, z, by omega, hxz, multiset_three_swap_left x y z⟩
  · exact ⟨y, z, x, hyz, by omega, by rw [multiset_three_swap_left, multiset_three_swap_right]⟩
  · omega
  · exact ⟨z, y, x, by omega, by omega, by
      rw [multiset_three_swap_left, multiset_three_swap_right, multiset_three_swap_left]⟩

private lemma heron_real_of_perm {k₀ k₁ k₂ a b c : ℕ}
    (hperm : (↑[k₀, k₁, k₂] : Multiset ℕ) = ↑[a, b, c]) (s : ℝ)
    (hs : s = 2⁻¹ * ((k₀ : ℝ) + k₁ + k₂)) :
    16 * (s * ((s - k₀) * (s - k₁) * (s - k₂))) =
      ((a : ℝ) + b + c) * ((b : ℝ) + c - a) * ((a : ℝ) + c - b) * ((a : ℝ) + b - c) := by
  have hsum_nat : k₀ + k₁ + k₂ = a + b + c := by
    have := congrArg Multiset.sum hperm
    simpa [add_assoc] using this
  have hs_abc : s = 2⁻¹ * ((a : ℝ) + b + c) := by
    rw [hs]
    exact_mod_cast congrArg (fun n : ℕ ↦ (2⁻¹ : ℝ) * (n : ℝ)) hsum_nat
  have hprod_sub : (s - k₀) * (s - k₁) * (s - k₂) = (s - a) * (s - b) * (s - c) := by
    have hm1 : (↑[s - (k₀ : ℝ), s - k₁, s - k₂] : Multiset ℝ) =
        (↑[k₀, k₁, k₂] : Multiset ℕ).map (fun n : ℕ ↦ s - (n : ℝ)) := by
      simp
    have hm2 : (↑[s - (a : ℝ), s - b, s - c] : Multiset ℝ) =
        (↑[a, b, c] : Multiset ℕ).map (fun n : ℕ ↦ s - (n : ℝ)) := by
      simp
    have hprod := congrArg Multiset.prod (hm1.trans ((congrArg _ hperm).trans hm2.symm))
    simpa [mul_assoc] using hprod
  rw [hprod_sub, hs_abc]
  ring

/-- For any Heronian triangle `T`, its sorted integer side lengths `a ≤ b ≤ c` and integer area `A`
are strictly positive, satisfy the strict triangle inequality `c < a + b`, and obey Heron's
identity `16 * A ^ 2 = (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c)`. -/
theorem heronian_triangle_heron_nat {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hH : IsHeronianTriangle T) :
    ∃ a b c A : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < A ∧ a ≤ b ∧ b ≤ c ∧ c < a + b ∧
      triangleSideMultiset T = ↑[(a : ℝ), (b : ℝ), (c : ℝ)] ∧ T.volume = A ∧
      16 * A ^ 2 = (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) := by
  rcases hH with ⟨hsides, A, hA⟩
  obtain ⟨k₀, hk₀⟩ := hsides 0
  obtain ⟨k₁, hk₁⟩ := hsides 1
  obtain ⟨k₂, hk₂⟩ := hsides 2
  have hnd := T.toPolygon_isSimple.hasNondegenerateEdges
  have hk_pos : ∀ (i : Fin 3) (k : ℕ), T.toPolygon.edgeLength i = k → 0 < k := fun i k hk ↦
    Nat.cast_pos.mp (hk ▸ (T.toPolygon.edgeLength_pos_iff i).mpr (hnd i))
  have hA_pos : 0 < A := by
    have hv : 0 < T.volume := by
      rw [← polygonArea_triangle_eq_volume]
      exact polygonArea_pos T.toPolygon_isSimple
    rw [hA] at hv
    exact Nat.cast_pos.mp hv
  obtain ⟨a, b, c, hab, hbc, hperm⟩ := sort_three_nat k₀ k₁ k₂
  have ha_pos : 0 < a := by
    have hmem : a ∈ (↑[k₀, k₁, k₂] : Multiset ℕ) :=
      hperm ▸ (by simp only [Multiset.mem_coe, List.mem_cons, true_or] :
        a ∈ (↑[a, b, c] : Multiset ℕ))
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hk_pos 0 a hk₀
    · exact hk_pos 1 a hk₁
    · exact hk_pos 2 a hk₂
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hc_pos : 0 < c := lt_of_lt_of_le hb_pos hbc
  have htri012 : k₂ ≤ k₀ + k₁ := by
    have hdist : dist (T.points 2) (T.points 0) ≤
        dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) :=
      (dist_triangle (T.points 0) (T.points 1) (T.points 2)).trans_eq' (dist_comm _ _)
    rw [← triangle_edgeLength_two, ← triangle_edgeLength_zero, ← triangle_edgeLength_one,
      hk₀, hk₁, hk₂] at hdist
    exact_mod_cast hdist
  have htri120 : k₀ ≤ k₁ + k₂ := by
    have hdist : dist (T.points 0) (T.points 1) ≤
        dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) :=
      (dist_triangle (T.points 0) (T.points 2) (T.points 1)).trans
        ((add_le_add (dist_comm _ _).le (dist_comm _ _).le).trans_eq (add_comm _ _))
    rw [← triangle_edgeLength_zero, ← triangle_edgeLength_one, ← triangle_edgeLength_two,
      hk₀, hk₁, hk₂] at hdist
    exact_mod_cast hdist
  have htri201 : k₁ ≤ k₂ + k₀ := by
    have hdist : dist (T.points 1) (T.points 2) ≤
        dist (T.points 2) (T.points 0) + dist (T.points 0) (T.points 1) :=
      (dist_triangle (T.points 1) (T.points 0) (T.points 2)).trans
        ((add_le_add (dist_comm _ _).le (dist_comm _ _).le).trans_eq (add_comm _ _))
    rw [← triangle_edgeLength_one, ← triangle_edgeLength_two, ← triangle_edgeLength_zero,
      hk₀, hk₁, hk₂] at hdist
    exact_mod_cast hdist
  have hc_le : c ≤ a + b := by
    have hsum : a + b + c = k₀ + k₁ + k₂ := by
      have := congrArg Multiset.sum hperm
      simpa [add_assoc] using this.symm
    have hmem : c ∈ (↑[k₀, k₁, k₂] : Multiset ℕ) :=
      hperm ▸ Multiset.mem_coe.mpr (by simp : c ∈ [a, b, c])
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> omega
  have hmult_real : triangleSideMultiset T = ↑[(a : ℝ), (b : ℝ), (c : ℝ)] := by
    rw [triangleSideMultiset_def, hk₀, hk₁, hk₂]
    have hmap := congrArg (Multiset.map (Nat.cast (R := ℝ))) hperm
    simpa using hmap
  have hheron_real :
      (16 : ℝ) * (A : ℝ) ^ 2 =
        ((a : ℝ) + b + c) * ((b : ℝ) + c - a) * ((a : ℝ) + c - b) * ((a : ℝ) + b - c) := by
    have hv := T.volume_sq_eq_heron
    rw [hA, Polygon.semiperimeter_def, Polygon.perimeter_def, Fin.sum_univ_three,
      Fin.prod_univ_three, hk₀, hk₁, hk₂] at hv
    have h16 := heron_real_of_perm hperm
      (2⁻¹ * ((k₀ : ℝ) + k₁ + k₂)) rfl
    linarith
  have hheron_nat : 16 * A ^ 2 = (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) := by
    have h1 : a ≤ b + c := by omega
    have h2 : b ≤ a + c := by omega
    have h3 : c ≤ a + b := hc_le
    exact_mod_cast hheron_real
  have hc_lt : c < a + b := by
    by_contra hge
    have heq : c = a + b := by omega
    rw [heq, Nat.sub_self, mul_zero] at hheron_nat
    have hpos : 0 < 16 * A ^ 2 := by positivity
    omega
  exact ⟨a, b, c, A, ha_pos, hb_pos, hc_pos, hA_pos, hab, hbc, hc_lt, hmult_real, hA, hheron_nat⟩

end Triangles

/-! ### Rectangles, lattice rectangles, areas, perimeters, and congruence -/

section Rectangles

/-- A planar quadrilateral `R : Polygon (EuclideanSpace ℝ (Fin 2)) 4` is a **rectangle** if its
first two edges are nondegenerate, opposite edges are equal vectors (`R 3 - R 0 = R 2 - R 1`), and
adjacent edges are orthogonal (`⟪R 1 - R 0, R 2 - R 1⟫ = 0`). -/
def IsRectangle (R : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  R 0 ≠ R 1 ∧ R 1 ≠ R 2 ∧ R 3 - R 0 = R 2 - R 1 ∧ ⟪R 1 - R 0, R 2 - R 1⟫ = 0

/-- Definitional unfolding of `IsRectangle`. -/
theorem isRectangle_def (R : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsRectangle R ↔
      R 0 ≠ R 1 ∧ R 1 ≠ R 2 ∧ R 3 - R 0 = R 2 - R 1 ∧ ⟪R 1 - R 0, R 2 - R 1⟫ = 0 :=
  Iff.rfl

/-- Characterization of `IsRectangle`. -/
@[simp, grind =]
theorem isRectangle_iff {R : Polygon (EuclideanSpace ℝ (Fin 2)) 4} :
    IsRectangle R ↔
      R 0 ≠ R 1 ∧ R 1 ≠ R 2 ∧ R 3 - R 0 = R 2 - R 1 ∧ ⟪R 1 - R 0, R 2 - R 1⟫ = 0 :=
  Iff.rfl

/-- A planar quadrilateral is a **lattice rectangle** if it is both a rectangle and a lattice
polygon. -/
def IsLatticeRectangle (R : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  IsRectangle R ∧ R.IsLatticePolygon

/-- Definitional unfolding of `IsLatticeRectangle`. -/
theorem isLatticeRectangle_def (R : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsLatticeRectangle R ↔ IsRectangle R ∧ R.IsLatticePolygon := Iff.rfl

/-- Characterization of `IsLatticeRectangle`. -/
@[simp, grind =]
theorem isLatticeRectangle_iff {R : Polygon (EuclideanSpace ℝ (Fin 2)) 4} :
    IsLatticeRectangle R ↔ IsRectangle R ∧ R.IsLatticePolygon := Iff.rfl

/-- Two planar rectangles in $\mathbb{R}^2$ are **congruent** if they are congruent as polygons. -/
def AreCongruentRectangles (R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  AreCongruentPolygons R₁ R₂

/-- Definitional unfolding of `AreCongruentRectangles`. -/
theorem areCongruentRectangles_def (R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    AreCongruentRectangles R₁ R₂ ↔ AreCongruentPolygons R₁ R₂ := Iff.rfl

/-- Reflexivity of `AreCongruentRectangles`. -/
theorem areCongruentRectangles_refl (R : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    AreCongruentRectangles R R :=
  areCongruentPolygons_refl R

/-- Symmetry of `AreCongruentRectangles`. -/
theorem AreCongruentRectangles.symm {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : AreCongruentRectangles R₁ R₂) : AreCongruentRectangles R₂ R₁ :=
  AreCongruentPolygons.symm h

/-- Transitivity of `AreCongruentRectangles`. -/
theorem AreCongruentRectangles.trans {R₁ R₂ R₃ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h₁₂ : AreCongruentRectangles R₁ R₂) (h₂₃ : AreCongruentRectangles R₂ R₃) :
    AreCongruentRectangles R₁ R₃ :=
  AreCongruentPolygons.trans h₁₂ h₂₃

/-- Two planar rectangles in $\mathbb{R}^2$ are **amicable** if they are amicable as polygons. -/
def AreAmicableRectangles (R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  AreAmicablePolygons R₁ R₂

/-- Definitional unfolding of `AreAmicableRectangles`. -/
theorem areAmicableRectangles_def (R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    AreAmicableRectangles R₁ R₂ ↔ AreAmicablePolygons R₁ R₂ := Iff.rfl

/-- Characterization of `AreAmicableRectangles`. -/
@[simp, grind =]
theorem areAmicableRectangles_iff {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4} :
    AreAmicableRectangles R₁ R₂ ↔
      ¬ AreCongruentRectangles R₁ R₂ ∧
        polygonArea R₁ = R₂.perimeter ∧ polygonArea R₂ = R₁.perimeter :=
  Iff.rfl

/-- Symmetry of `AreAmicableRectangles`. -/
theorem AreAmicableRectangles.symm {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : AreAmicableRectangles R₁ R₂) : AreAmicableRectangles R₂ R₁ :=
  AreAmicablePolygons.symm h

private lemma lagrange_sq_eq_mul_sq {u v : EuclideanSpace ℝ (Fin 2)} (huv : ⟪u, v⟫ = 0) :
    EuclideanGeometry.stdPlaneOrientation.areaForm u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hinner : u 0 * v 0 + u 1 * v 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at huv
    simp only [RCLike.inner_apply, conj_trivial] at huv
    linarith
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  linear_combination -(u 0 * v 0 + u 1 * v 1) * hinner

namespace IsRectangle

variable {R : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hR : IsRectangle R)
include hR

/-- The first edge length of a rectangle is strictly positive. -/
theorem edgeLength_pos_zero : 0 < R.edgeLength 0 :=
  (R.edgeLength_pos_iff 0).mpr hR.1

/-- The second edge length of a rectangle is strictly positive. -/
theorem edgeLength_pos_one : 0 < R.edgeLength 1 :=
  (R.edgeLength_pos_iff 1).mpr hR.2.1

private lemma sub_two_three : R 2 - R 3 = R 1 - R 0 := by
  have h : R 2 - R 3 + (R 3 - R 0) = R 1 - R 0 + (R 2 - R 1) := by abel
  rw [hR.2.2.1] at h
  exact add_right_cancel h

private lemma sub_three_two : R 3 - R 2 = -(R 1 - R 0) := by
  rw [← neg_sub (R 2) (R 3), hR.sub_two_three]

/-- Opposite edges `2` and `0` of a rectangle have equal length. -/
theorem edgeLength_two : R.edgeLength 2 = R.edgeLength 0 := by
  rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeLength_eq_norm_edgeVec,
    Polygon.edgeVec_def, Polygon.edgeVec_def]
  have hrot0 : finRotate 4 0 = 1 := by decide
  have hrot2 : finRotate 4 2 = 3 := by decide
  rw [hrot0, hrot2, vsub_eq_sub, vsub_eq_sub, hR.sub_three_two, norm_neg]

/-- Opposite edges `3` and `1` of a rectangle have equal length. -/
theorem edgeLength_three : R.edgeLength 3 = R.edgeLength 1 := by
  rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeLength_eq_norm_edgeVec,
    Polygon.edgeVec_def, Polygon.edgeVec_def]
  have hrot1 : finRotate 4 1 = 2 := by decide
  have hrot3 : finRotate 4 3 = 0 := by decide
  rw [hrot1, hrot3, vsub_eq_sub, vsub_eq_sub, norm_sub_rev, hR.2.2.1]

/-- The perimeter of a rectangle equals twice the sum of its two adjacent side lengths. -/
theorem perimeter_eq : R.perimeter = 2 * (R.edgeLength 0 + R.edgeLength 1) := by
  rw [Polygon.perimeter_def, Fin.sum_univ_four, hR.edgeLength_two, hR.edgeLength_three]
  ring

/-- Cyclically rotating a rectangle by one vertex yields a rectangle. -/
theorem rotate : IsRectangle R.rotate := by
  have h0 : R.rotate 0 = R 1 := Polygon.rotate_apply R 0
  have h1 : R.rotate 1 = R 2 := Polygon.rotate_apply R 1
  have h2 : R.rotate 2 = R 3 := Polygon.rotate_apply R 2
  have h3 : R.rotate 3 = R 0 := Polygon.rotate_apply R 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, h1]
    exact hR.2.1
  · rw [h1, h2]
    intro heq
    have hzero : R 3 - R 2 = 0 := sub_eq_zero.mpr heq.symm
    rw [hR.sub_three_two, neg_eq_zero, sub_eq_zero] at hzero
    exact hR.1 hzero.symm
  · rw [h0, h1, h2, h3, ← neg_sub (R 1) (R 0), hR.sub_three_two]
  · rw [h0, h1, h2, hR.sub_three_two, inner_neg_right, real_inner_comm, hR.2.2.2, neg_zero]

private lemma reverse : IsRectangle R.reverse := by
  have h0 : R.reverse 0 = R 0 := Polygon.reverse_apply R 0
  have h1 : R.reverse 1 = R 3 := Polygon.reverse_apply R 1
  have h2 : R.reverse 2 = R 2 := Polygon.reverse_apply R 2
  have h3 : R.reverse 3 = R 1 := Polygon.reverse_apply R 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, h1]
    intro heq
    exact hR.2.1.symm (sub_eq_zero.mp (hR.2.2.1.symm.trans (sub_eq_zero.mpr heq.symm)))
  · rw [h1, h2]
    intro heq
    have hzero : R 3 - R 2 = 0 := sub_eq_zero.mpr heq
    rw [hR.sub_three_two, neg_eq_zero, sub_eq_zero] at hzero
    exact hR.1 hzero.symm
  · rw [h0, h1, h2, h3]
    exact hR.sub_two_three.symm
  · rw [h0, h1, h2, hR.2.2.1, hR.sub_two_three, real_inner_comm, hR.2.2.2]

private lemma isStrictlyPosConvex_of_pos
    (hd : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (R 1 - R 0) (R 2 - R 1)) :
    R.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  set u := R 1 - R 0
  set v := R 2 - R 1
  have hR1 : R 1 = R 0 + u := (add_sub_cancel _ _).symm
  have hR2 : R 2 = R 0 + u + v := by
    dsimp [u, v]
    rw [add_assoc, sub_add_sub_cancel', add_sub_cancel]
  have hR3 : R 3 = R 0 + v := by
    dsimp [v]
    rw [← hR.2.2.1, add_sub_cancel]
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] at hd
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first
    | exact absurd rfl hki
    | exact absurd (by decide) hkr
    | (simp only [finRotate_apply, Fin.reduceAdd, hR1, hR2, hR3, PiLp.add_apply, PiLp.sub_apply]
       linarith)

private lemma strictlyPosConvex_or_reverse :
    R.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
      R.reverse.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  set u := R 1 - R 0
  set v := R 2 - R 1
  set d := EuclideanGeometry.stdPlaneOrientation.areaForm u v
  have hlag : d ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := lagrange_sq_eq_mul_sq hR.2.2.2
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hR.1.symm)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hR.2.1.symm)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h0 : ‖u‖ ^ 2 * ‖v‖ ^ 2 = 0 := by rw [← hlag, hd0, zero_pow two_ne_zero]
    have hpos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by positivity
    linarith
  rcases hd_ne.lt_or_gt with hd_neg | hd_pos
  · refine Or.inr (hR.reverse.isStrictlyPosConvex_of_pos ?_)
    have h10 : R.reverse 1 - R.reverse 0 = v := by
      rw [Polygon.reverse_apply, Polygon.reverse_apply]
      exact hR.2.2.1
    have h21 : R.reverse 2 - R.reverse 1 = u := by
      rw [Polygon.reverse_apply, Polygon.reverse_apply]
      exact hR.sub_two_three
    rw [h10, h21, EuclideanGeometry.stdPlaneOrientation.areaForm_swap v u]
    exact neg_pos.mpr hd_neg
  · exact Or.inl (hR.isStrictlyPosConvex_of_pos hd_pos)

/-- Every planar rectangle in $\mathbb{R}^2$ is a simple polygon. -/
theorem isSimple : R.IsSimple ℝ := by
  rcases hR.strictlyPosConvex_or_reverse with h | h
  · exact h.isSimple
  · exact (Polygon.isSimple_reverse_iff R).mp h.isSimple

private lemma extremePoints_hull : (R.hull ℝ).extremePoints ℝ = R.vertexSet := by
  rcases hR.strictlyPosConvex_or_reverse with h | h
  · exact h.extremePoints_hull
  · simpa [Polygon.hull_reverse, Polygon.vertexSet_reverse] using h.extremePoints_hull

/-- The enclosed area of a rectangle equals the product of its two adjacent side lengths. -/
theorem polygonArea_eq : polygonArea R = R.edgeLength 0 * R.edgeLength 1 := by
  rw [polygonArea_eq_abs_signedArea hR.isSimple,
    Polygon.signedArea_four_eq_diag EuclideanGeometry.stdPlaneOrientation]
  set u := R 1 - R 0
  set v := R 2 - R 1
  have h20 : R 2 -ᵥ R 0 = u + v := by
    rw [vsub_eq_sub]
    dsimp [u, v]
    rw [sub_add_sub_cancel']
  have h31 : R 3 -ᵥ R 1 = v - u := by
    rw [vsub_eq_sub]
    dsimp [u, v]
    rw [← hR.2.2.1, sub_sub_sub_cancel_right]
  have harea :
      EuclideanGeometry.stdPlaneOrientation.areaForm (R 2 -ᵥ R 0) (R 3 -ᵥ R 1) =
        2 * EuclideanGeometry.stdPlaneOrientation.areaForm u v := by
    rw [h20, h31]
    simp only [map_add, map_sub, LinearMap.add_apply,
      EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self,
      EuclideanGeometry.stdPlaneOrientation.areaForm_swap v u]
    ring
  rw [harea, show (2⁻¹ : ℝ) * (2 * EuclideanGeometry.stdPlaneOrientation.areaForm u v) =
    EuclideanGeometry.stdPlaneOrientation.areaForm u v by ring]
  have hlag : EuclideanGeometry.stdPlaneOrientation.areaForm u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 :=
    lagrange_sq_eq_mul_sq hR.2.2.2
  have he0 : R.edgeLength 0 = ‖u‖ := by
    rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def, vsub_eq_sub]
    rfl
  have he1 : R.edgeLength 1 = ‖v‖ := by
    rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def, vsub_eq_sub]
    rfl
  rw [he0, he1]
  refine (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [sq_abs, mul_pow, hlag]

end IsRectangle

/-- Unordered 2-element multiset of adjacent side lengths of a planar rectangle in
$\mathbb{R}^2$. -/
noncomputable def rectangleSideMultiset
    (R : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Multiset ℝ :=
  ↑[R.edgeLength 0, R.edgeLength 1]

/-- Definitional unfolding of `rectangleSideMultiset`. -/
theorem rectangleSideMultiset_def (R : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    rectangleSideMultiset R = ↑[R.edgeLength 0, R.edgeLength 1] := rfl

private lemma rectangle_diag_sq {R : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hR : IsRectangle R) :
    dist (R 0) (R 2) ^ 2 = R.edgeLength 0 ^ 2 + R.edgeLength 1 ^ 2 ∧
      dist (R 1) (R 3) ^ 2 = R.edgeLength 0 ^ 2 + R.edgeLength 1 ^ 2 := by
  set u := R 1 - R 0
  set v := R 2 - R 1
  have he0 : R.edgeLength 0 = ‖u‖ := by
    rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def, vsub_eq_sub]
    rfl
  have he1 : R.edgeLength 1 = ‖v‖ := by
    rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def, vsub_eq_sub]
    rfl
  have h20 : R 2 - R 0 = u + v := by
    dsimp [u, v]
    rw [sub_add_sub_cancel']
  have h31 : R 3 - R 1 = v - u := by
    dsimp [u, v]
    rw [← hR.2.2.1, sub_sub_sub_cancel_right]
  have hsq1 : dist (R 0) (R 2) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm, h20, norm_add_sq_real, hR.2.2.2, mul_zero, add_zero]
  have hsq2 : dist (R 1) (R 3) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm, h31, norm_sub_sq_real, real_inner_comm, hR.2.2.2,
      mul_zero, sub_zero, add_comm]
  rw [he0, he1]
  exact ⟨hsq1, hsq2⟩

private lemma rectangle_dist_eq_of_side_eq {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h₁ : IsRectangle R₁) (h₂ : IsRectangle R₂)
    (h0 : R₁.edgeLength 0 = R₂.edgeLength 0) (h1 : R₁.edgeLength 1 = R₂.edgeLength 1) :
    ∀ i j : Fin 4, dist (R₁ i) (R₁ j) = dist (R₂ i) (R₂ j) := by
  have hd1 := rectangle_diag_sq h₁
  have hd2 := rectangle_diag_sq h₂
  have h02 : dist (R₁ 0) (R₁ 2) = dist (R₂ 0) (R₂ 2) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [hd1.1, hd2.1, h0, h1]
  have h13 : dist (R₁ 1) (R₁ 3) = dist (R₂ 1) (R₂ 3) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [hd1.2, hd2.2, h0, h1]
  have e01 : dist (R₁ 0) (R₁ 1) = dist (R₂ 0) (R₂ 1) := h0
  have e12 : dist (R₁ 1) (R₁ 2) = dist (R₂ 1) (R₂ 2) := h1
  have e23 : dist (R₁ 2) (R₁ 3) = dist (R₂ 2) (R₂ 3) :=
    h₁.edgeLength_two.trans (h0.trans h₂.edgeLength_two.symm)
  have e30 : dist (R₁ 3) (R₁ 0) = dist (R₂ 3) (R₂ 0) :=
    h₁.edgeLength_three.trans (h1.trans h₂.edgeLength_three.symm)
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [dist_self]
  · exact e01
  · exact h02
  · exact (dist_comm _ _).trans (e30.trans (dist_comm _ _))
  · exact (dist_comm _ _).trans (e01.trans (dist_comm _ _))
  · exact e12
  · exact h13
  · exact (dist_comm _ _).trans (h02.trans (dist_comm _ _))
  · exact (dist_comm _ _).trans (e12.trans (dist_comm _ _))
  · exact e23
  · exact e30
  · exact (dist_comm _ _).trans (h13.trans (dist_comm _ _))
  · exact (dist_comm _ _).trans (e23.trans (dist_comm _ _))

private lemma rectangle_vertex_injective {R : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hR : IsRectangle R) : Function.Injective R := by
  have hdiag := rectangle_diag_sq hR
  have h01 : dist (R 0) (R 1) ≠ 0 := hR.edgeLength_pos_zero.ne'
  have h12 : dist (R 1) (R 2) ≠ 0 := hR.edgeLength_pos_one.ne'
  have h23 : dist (R 2) (R 3) ≠ 0 :=
    (hR.edgeLength_two ▸ hR.edgeLength_pos_zero).ne'
  have h30 : dist (R 3) (R 0) ≠ 0 :=
    (hR.edgeLength_three ▸ hR.edgeLength_pos_one).ne'
  have h02 : dist (R 0) (R 2) ≠ 0 := by
    intro hd
    have hsq : R.edgeLength 0 ^ 2 + R.edgeLength 1 ^ 2 = 0 := by
      rw [← hdiag.1, hd, zero_pow two_ne_zero]
    have hpos : 0 < R.edgeLength 0 ^ 2 + R.edgeLength 1 ^ 2 := by
      have := hR.edgeLength_pos_zero
      positivity
    linarith
  have h13 : dist (R 1) (R 3) ≠ 0 := by
    intro hd
    have hsq : R.edgeLength 0 ^ 2 + R.edgeLength 1 ^ 2 = 0 := by
      rw [← hdiag.2, hd, zero_pow two_ne_zero]
    have hpos : 0 < R.edgeLength 0 ^ 2 + R.edgeLength 1 ^ 2 := by
      have := hR.edgeLength_pos_zero
      positivity
    linarith
  have hne : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, dist x y ≠ 0 → x ≠ y :=
    fun {x y} h heq ↦ h (heq ▸ dist_self x)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
  all_goals first
    | exact absurd hij (hne h01)
    | exact absurd hij (hne h02)
    | exact absurd hij (hne h30).symm
    | exact absurd hij (hne h01).symm
    | exact absurd hij (hne h12)
    | exact absurd hij (hne h13)
    | exact absurd hij (hne h02).symm
    | exact absurd hij (hne h12).symm
    | exact absurd hij (hne h23)
    | exact absurd hij (hne h30)
    | exact absurd hij (hne h13).symm
    | exact absurd hij (hne h23).symm

private lemma rectangle_erase_dist_multiset {R : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hR : IsRectangle R) (i₀ : Fin 4) :
    (Finset.univ.erase i₀).val.map (fun j ↦ dist (R i₀) (R j)) =
      ↑[R.edgeLength 0, R.edgeLength 1,
        Real.sqrt (R.edgeLength 0 ^ 2 + R.edgeLength 1 ^ 2)] := by
  have hdiag := rectangle_diag_sq hR
  have h02 : dist (R 0) (R 2) = Real.sqrt (R.edgeLength 0 ^ 2 + R.edgeLength 1 ^ 2) := by
    rw [← hdiag.1, Real.sqrt_sq dist_nonneg]
  have h13 : dist (R 1) (R 3) = Real.sqrt (R.edgeLength 0 ^ 2 + R.edgeLength 1 ^ 2) := by
    rw [← hdiag.2, Real.sqrt_sq dist_nonneg]
  have e01 : dist (R 0) (R 1) = R.edgeLength 0 := rfl
  have e12 : dist (R 1) (R 2) = R.edgeLength 1 := rfl
  have e23 : dist (R 2) (R 3) = R.edgeLength 0 := hR.edgeLength_two
  have e30 : dist (R 3) (R 0) = R.edgeLength 1 := hR.edgeLength_three
  have her0 : (Finset.univ.erase (0 : Fin 4)).val = ↑[(1 : Fin 4), 2, 3] := by decide
  have her1 : (Finset.univ.erase (1 : Fin 4)).val = ↑[(0 : Fin 4), 2, 3] := by decide
  have her2 : (Finset.univ.erase (2 : Fin 4)).val = ↑[(0 : Fin 4), 1, 3] := by decide
  have her3 : (Finset.univ.erase (3 : Fin 4)).val = ↑[(0 : Fin 4), 1, 2] := by decide
  fin_cases i₀
  · change (Finset.univ.erase (0 : Fin 4)).val.map (fun j ↦ dist (R 0) (R j)) = _
    rw [her0]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, e01, h02, dist_comm (R 0) (R 3), e30]
    exact multiset_three_swap_right _ _ _
  · change (Finset.univ.erase (1 : Fin 4)).val.map (fun j ↦ dist (R 1) (R j)) = _
    rw [her1]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, dist_comm (R 1) (R 0), e01, e12, h13]
  · change (Finset.univ.erase (2 : Fin 4)).val.map (fun j ↦ dist (R 2) (R j)) = _
    rw [her2]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, dist_comm (R 2) (R 0), h02,
      dist_comm (R 2) (R 1), e12, e23]
    exact (multiset_three_swap_left _ _ _).trans
      ((multiset_three_swap_right _ _ _).trans (multiset_three_swap_left _ _ _))
  · change (Finset.univ.erase (3 : Fin 4)).val.map (fun j ↦ dist (R 3) (R j)) = _
    rw [her3]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, e30, dist_comm (R 3) (R 1), h13,
      dist_comm (R 3) (R 2), e23]
    exact (multiset_three_swap_right _ _ _).trans (multiset_three_swap_left _ _ _)

/-- Two planar rectangles in $\mathbb{R}^2$ are congruent up to rigid motion if and only if their
2-element multisets of adjacent side lengths coincide. -/
theorem areCongruentRectangles_iff_side_multiset
    {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h₁ : IsRectangle R₁) (h₂ : IsRectangle R₂) :
    AreCongruentRectangles R₁ R₂ ↔ rectangleSideMultiset R₁ = rectangleSideMultiset R₂ := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    have hv : f '' R₁.vertexSet = R₂.vertexSet :=
      image_vertexSet_eq_of_image_boundary_eq h₁.extremePoints_hull h₂.extremePoints_hull f hf
    have hmem : ∀ i : Fin 4, ∃ j : Fin 4, f (R₁ i) = R₂ j := by
      intro i
      have hi : f (R₁ i) ∈ R₂.vertexSet := hv ▸ Set.mem_image_of_mem f (R₁.apply_mem_vertexSet i)
      rw [Polygon.mem_vertexSet_iff] at hi
      obtain ⟨j, hj⟩ := hi
      exact ⟨j, hj.symm⟩
    choose g hg using hmem
    have hg_inj : Function.Injective g := by
      intro i₁ i₂ heq
      apply rectangle_vertex_injective h₁
      apply f.injective
      rw [hg i₁, hg i₂, heq]
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hσ : ∀ i : Fin 4, f (R₁ i) = R₂ (σ i) := hg
    have hmult1 := rectangle_erase_dist_multiset h₁ 0
    have hmult2 := rectangle_erase_dist_multiset h₂ (σ 0)
    have hbij : (Finset.univ.erase (0 : Fin 4)).val.map (fun j ↦ dist (R₁ 0) (R₁ j)) =
        (Finset.univ.erase (σ 0)).val.map (fun k ↦ dist (R₂ (σ 0)) (R₂ k)) := by
      have hmap : (Finset.univ.erase (0 : Fin 4)).val.map σ = (Finset.univ.erase (σ 0)).val := by
        change ((Finset.univ.erase (0 : Fin 4)).map σ.toEmbedding).val =
          (Finset.univ.erase (σ 0)).val
        refine congrArg Finset.val (Finset.ext fun x ↦ ?_)
        simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, Equiv.coe_toEmbedding,
          and_true]
        exact ⟨fun ⟨j, hj, hjx⟩ ↦ hjx ▸ σ.injective.ne hj,
          fun hx ↦ ⟨σ.symm x, fun h ↦ hx (by rw [← h, σ.apply_symm_apply]), σ.apply_symm_apply x⟩⟩
      rw [← hmap, Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ ↦ ?_
      dsimp
      rw [← hσ 0, ← hσ j, f.isometry.dist_eq]
    have heq3 :
        (↑[R₁.edgeLength 0, R₁.edgeLength 1,
            Real.sqrt (R₁.edgeLength 0 ^ 2 + R₁.edgeLength 1 ^ 2)] : Multiset ℝ) =
          ↑[R₂.edgeLength 0, R₂.edgeLength 1,
            Real.sqrt (R₂.edgeLength 0 ^ 2 + R₂.edgeLength 1 ^ 2)] :=
      hmult1.symm.trans (hbij.trans hmult2)
    set a₁ := R₁.edgeLength 0
    set b₁ := R₁.edgeLength 1
    set d₁ := Real.sqrt (a₁ ^ 2 + b₁ ^ 2)
    set a₂ := R₂.edgeLength 0
    set b₂ := R₂.edgeLength 1
    set d₂ := Real.sqrt (a₂ ^ 2 + b₂ ^ 2)
    have hlt_diag : ∀ a b : ℝ, 0 < a → 0 < b →
        a < Real.sqrt (a ^ 2 + b ^ 2) ∧ b < Real.sqrt (a ^ 2 + b ^ 2) := fun a b ha hb ↦
      ⟨(sq_lt_sq₀ ha.le (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt (by positivity)]; linarith [sq_pos_of_pos hb]),
       (sq_lt_sq₀ hb.le (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt (by positivity)]; linarith [sq_pos_of_pos ha])⟩
    have hd_eq : d₁ = d₂ := by
      have hmax : ∀ {a b d : ℝ}, a < d → b < d →
          ∀ x ∈ (↑[a, b, d] : Multiset ℝ), x ≤ d := by
        intro a b d ha hb x hx
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> linarith
      have hm1 : d₁ ∈ (↑[a₁, b₁, d₁] : Multiset ℝ) :=
        Multiset.mem_coe.mpr (by simp : d₁ ∈ [a₁, b₁, d₁])
      have hm2 : d₂ ∈ (↑[a₂, b₂, d₂] : Multiset ℝ) :=
        Multiset.mem_coe.mpr (by simp : d₂ ∈ [a₂, b₂, d₂])
      have hlt2 := hlt_diag a₂ b₂ h₂.edgeLength_pos_zero h₂.edgeLength_pos_one
      have hlt1 := hlt_diag a₁ b₁ h₁.edgeLength_pos_zero h₁.edgeLength_pos_one
      exact le_antisymm
        (hmax hlt2.1 hlt2.2 d₁ (heq3 ▸ hm1))
        (hmax hlt1.1 hlt1.2 d₂ (heq3.symm ▸ hm2))
    rw [rectangleSideMultiset_def, rectangleSideMultiset_def]
    have hcons : d₁ ::ₘ (↑[a₁, b₁] : Multiset ℝ) = d₁ ::ₘ (↑[a₂, b₂] : Multiset ℝ) := by
      have h1 : (↑[a₁, b₁, d₁] : Multiset ℝ) = d₁ ::ₘ (↑[a₁, b₁] : Multiset ℝ) := by
        rw [multiset_three_swap_right, multiset_three_swap_left]
        rfl
      have h2 : (↑[a₂, b₂, d₂] : Multiset ℝ) = d₁ ::ₘ (↑[a₂, b₂] : Multiset ℝ) := by
        rw [hd_eq, multiset_three_swap_right, multiset_three_swap_left]
        rfl
      exact h1.symm.trans (heq3.trans h2)
    exact (Multiset.cons_inj_right d₁).mp hcons
  · intro h
    rw [rectangleSideMultiset_def, rectangleSideMultiset_def] at h
    have hmem : R₁.edgeLength 0 ∈ (↑[R₂.edgeLength 0, R₂.edgeLength 1] : Multiset ℝ) :=
      h ▸ (by simp only [Multiset.mem_coe, List.mem_cons, true_or] :
        R₁.edgeLength 0 ∈ (↑[R₁.edgeLength 0, R₁.edgeLength 1] : Multiset ℝ))
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have two_eq : ∀ {x : ℝ} (y z : ℝ), (↑[x, y] : Multiset ℝ) = ↑[x, z] → y = z :=
      fun {x} _ _ hxy ↦
        (List.cons.inj
          (List.perm_singleton.mp ((List.perm_cons x).mp (Multiset.coe_eq_coe.mp hxy)))).1
    rcases hmem with h0 | h0
    · have h1 : R₁.edgeLength 1 = R₂.edgeLength 1 :=
        two_eq (R₁.edgeLength 1) (R₂.edgeLength 1) (h0 ▸ h)
      obtain ⟨f, hf⟩ := EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq
        R₁.vertices R₂.vertices (rectangle_dist_eq_of_side_eq h₁ h₂ h0 h1)
      refine ⟨f, ?_⟩
      have hmap : R₁.map f.toAffineMap = R₂ :=
        Polygon.ext fun i ↦ (Polygon.map_apply f.toAffineMap R₁ i).trans (hf i)
      have hbd := Polygon.boundary_map f.toAffineMap R₁
      rw [hmap] at hbd
      exact hbd.symm
    · have h1 : R₁.edgeLength 1 = R₂.edgeLength 0 := by
        have hswap : (↑[R₂.edgeLength 0, R₂.edgeLength 1] : Multiset ℝ) =
            ↑[R₂.edgeLength 1, R₂.edgeLength 0] :=
          Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ []).symm
        exact two_eq (R₁.edgeLength 1) (R₂.edgeLength 0) ((h.trans hswap).trans (h0 ▸ rfl))
      have h0' : R₁.edgeLength 0 = R₂.rotate.edgeLength 0 := by
        rw [Polygon.edgeLength_rotate]
        exact h0
      have h1' : R₁.edgeLength 1 = R₂.rotate.edgeLength 1 := by
        rw [Polygon.edgeLength_rotate]
        have hrot1 : finRotate 4 1 = 2 := by decide
        rw [hrot1, h₂.edgeLength_two]
        exact h1
      obtain ⟨f, hf⟩ := EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq
        R₁.vertices R₂.rotate.vertices (rectangle_dist_eq_of_side_eq h₁ h₂.rotate h0' h1')
      refine ⟨f, ?_⟩
      have hmap : R₁.map f.toAffineMap = R₂.rotate :=
        Polygon.ext fun i ↦ (Polygon.map_apply f.toAffineMap R₁ i).trans (hf i)
      have hbd := Polygon.boundary_map f.toAffineMap R₁
      rw [hmap, Polygon.boundary_rotate] at hbd
      exact hbd.symm

/-- Axis-aligned rectangle in $\mathbb{R}^2$ with vertices `(0, 0)`, `(a, 0)`, `(a, b)`, `(0, b)`.
-/
noncomputable def axisAlignedRectangle (a b : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[a, 0], !₂[a, b], !₂[0, b]]⟩

/-- Definitional unfolding of `axisAlignedRectangle`. -/
theorem axisAlignedRectangle_def (a b : ℝ) :
    axisAlignedRectangle a b = ⟨![!₂[0, 0], !₂[a, 0], !₂[a, b], !₂[0, b]]⟩ := rfl

/-- Vertex `0` of `axisAlignedRectangle a b` is `(0, 0)`. -/
@[simp, grind =]
theorem axisAlignedRectangle_zero (a b : ℝ) : axisAlignedRectangle a b 0 = !₂[0, 0] := rfl

/-- Vertex `1` of `axisAlignedRectangle a b` is `(a, 0)`. -/
@[simp, grind =]
theorem axisAlignedRectangle_one (a b : ℝ) : axisAlignedRectangle a b 1 = !₂[a, 0] := rfl

/-- Vertex `2` of `axisAlignedRectangle a b` is `(a, b)`. -/
@[simp, grind =]
theorem axisAlignedRectangle_two (a b : ℝ) : axisAlignedRectangle a b 2 = !₂[a, b] := rfl

/-- Vertex `3` of `axisAlignedRectangle a b` is `(0, b)`. -/
@[simp, grind =]
theorem axisAlignedRectangle_three (a b : ℝ) : axisAlignedRectangle a b 3 = !₂[0, b] := rfl

/-- For `0 < a` and `0 < b`, `axisAlignedRectangle a b` is a rectangle. -/
theorem isRectangle_axisAlignedRectangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsRectangle (axisAlignedRectangle a b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    simp at h0
    linarith
  · intro heq
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
    simp at h1
    linarith
  · ext i
    fin_cases i <;> simp
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp

/-- For `0 ≤ a`, the first edge length of `axisAlignedRectangle a b` equals `a`. -/
theorem edgeLength_axisAlignedRectangle_zero {a b : ℝ} (ha : 0 ≤ a) :
    (axisAlignedRectangle a b).edgeLength 0 = a := by
  refine (sq_eq_sq₀ ((axisAlignedRectangle a b).edgeLength_nonneg 0) ha).mp ?_
  rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [finRotate_apply, Fin.reduceAdd, axisAlignedRectangle_zero, axisAlignedRectangle_one,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- For `0 ≤ b`, the second edge length of `axisAlignedRectangle a b` equals `b`. -/
theorem edgeLength_axisAlignedRectangle_one {a b : ℝ} (hb : 0 ≤ b) :
    (axisAlignedRectangle a b).edgeLength 1 = b := by
  refine (sq_eq_sq₀ ((axisAlignedRectangle a b).edgeLength_nonneg 1) hb).mp ?_
  rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [finRotate_apply, Fin.reduceAdd, axisAlignedRectangle_one, axisAlignedRectangle_two,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- For `0 < a` and `0 < b`, the perimeter of `axisAlignedRectangle a b` equals `2 * (a + b)`. -/
theorem perimeter_axisAlignedRectangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (axisAlignedRectangle a b).perimeter = 2 * (a + b) := by
  rw [(isRectangle_axisAlignedRectangle ha hb).perimeter_eq,
    edgeLength_axisAlignedRectangle_zero ha.le, edgeLength_axisAlignedRectangle_one hb.le]

/-- For `0 < a` and `0 < b`, the enclosed area of `axisAlignedRectangle a b` equals `a * b`. -/
theorem polygonArea_axisAlignedRectangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    polygonArea (axisAlignedRectangle a b) = a * b := by
  rw [(isRectangle_axisAlignedRectangle ha hb).polygonArea_eq,
    edgeLength_axisAlignedRectangle_zero ha.le, edgeLength_axisAlignedRectangle_one hb.le]

/-- Axis-aligned lattice rectangle in $\mathbb{R}^2$ with integer side lengths `a, b : ℕ`. -/
noncomputable def latticeRectangle (a b : ℕ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  axisAlignedRectangle a b

/-- Definitional unfolding of `latticeRectangle`. -/
theorem latticeRectangle_def (a b : ℕ) :
    latticeRectangle a b = axisAlignedRectangle a b := rfl

/-- Every `latticeRectangle a b` is a lattice polygon. -/
theorem isLatticePolygon_latticeRectangle (a b : ℕ) :
    (latticeRectangle a b).IsLatticePolygon := by
  rw [Polygon.isLatticePolygon_iff]
  intro i
  fin_cases i
  · exact ⟨![0, 0], by ext j; fin_cases j <;> simp [latticeRectangle]⟩
  · exact ⟨![(a : ℤ), 0], by ext j; fin_cases j <;> simp [latticeRectangle]⟩
  · exact ⟨![(a : ℤ), (b : ℤ)], by ext j; fin_cases j <;> simp [latticeRectangle]⟩
  · exact ⟨![0, (b : ℤ)], by ext j; fin_cases j <;> simp [latticeRectangle]⟩

/-- For `0 < a` and `0 < b`, `latticeRectangle a b` is a lattice rectangle. -/
theorem isLatticeRectangle_latticeRectangle {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsLatticeRectangle (latticeRectangle a b) :=
  ⟨isRectangle_axisAlignedRectangle (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb),
    isLatticePolygon_latticeRectangle a b⟩

/-- The perimeter of `latticeRectangle a b` equals `2 * ((a : ℝ) + b)`. -/
theorem perimeter_latticeRectangle (a b : ℕ) :
    (latticeRectangle a b).perimeter = 2 * ((a : ℝ) + b) := by
  rw [latticeRectangle_def, Polygon.perimeter_def, Fin.sum_univ_four]
  have he0 : (axisAlignedRectangle (a : ℝ) b).edgeLength 0 = a :=
    edgeLength_axisAlignedRectangle_zero (Nat.cast_nonneg a)
  have he1 : (axisAlignedRectangle (a : ℝ) b).edgeLength 1 = b :=
    edgeLength_axisAlignedRectangle_one (Nat.cast_nonneg b)
  have he2 : (axisAlignedRectangle (a : ℝ) b).edgeLength 2 = a := by
    refine (sq_eq_sq₀ ((axisAlignedRectangle (a : ℝ) b).edgeLength_nonneg 2)
      (Nat.cast_nonneg a)).mp ?_
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [finRotate_apply, Fin.reduceAdd, axisAlignedRectangle_two, axisAlignedRectangle_three,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have he3 : (axisAlignedRectangle (a : ℝ) b).edgeLength 3 = b := by
    refine (sq_eq_sq₀ ((axisAlignedRectangle (a : ℝ) b).edgeLength_nonneg 3)
      (Nat.cast_nonneg b)).mp ?_
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [finRotate_apply, Fin.reduceAdd, axisAlignedRectangle_three,
      axisAlignedRectangle_zero, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [he0, he1, he2, he3]
  ring

/-- For `0 < a` and `0 < b`, the enclosed area of `latticeRectangle a b` equals `(a : ℝ) * b`. -/
theorem polygonArea_latticeRectangle {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    polygonArea (latticeRectangle a b) = (a : ℝ) * b :=
  polygonArea_axisAlignedRectangle (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)

/-! ### Concrete positive and negative witnesses -/

/-- Witness that `latticeRectangle 1 34` is a lattice rectangle. -/
theorem isLatticeRectangle_one_34 : IsLatticeRectangle (latticeRectangle 1 34) :=
  isLatticeRectangle_latticeRectangle (by norm_num) (by norm_num)

/-- Witness that `latticeRectangle 1 34` and `latticeRectangle 7 10` are amicable lattice
rectangles. -/
theorem areAmicableRectangles_one_34_seven_10 :
    AreAmicableRectangles (latticeRectangle 1 34) (latticeRectangle 7 10) := by
  have h1 : IsRectangle (latticeRectangle 1 34) := isLatticeRectangle_one_34.1
  have h2 : IsRectangle (latticeRectangle 7 10) :=
    (isLatticeRectangle_latticeRectangle (by norm_num) (by norm_num)).1
  rw [areAmicableRectangles_iff, areCongruentRectangles_iff_side_multiset h1 h2,
    rectangleSideMultiset_def, rectangleSideMultiset_def,
    polygonArea_latticeRectangle (by norm_num) (by norm_num),
    polygonArea_latticeRectangle (by norm_num) (by norm_num),
    perimeter_latticeRectangle 1 34, perimeter_latticeRectangle 7 10]
  have he01 : (latticeRectangle 1 34).edgeLength 0 = 1 := by
    simpa [latticeRectangle_def] using
      edgeLength_axisAlignedRectangle_zero (by norm_num : (0 : ℝ) ≤ 1)
  have he11 : (latticeRectangle 1 34).edgeLength 1 = 34 := by
    simpa [latticeRectangle_def] using
      edgeLength_axisAlignedRectangle_one (by norm_num : (0 : ℝ) ≤ 34)
  have he02 : (latticeRectangle 7 10).edgeLength 0 = 7 := by
    simpa [latticeRectangle_def] using
      edgeLength_axisAlignedRectangle_zero (by norm_num : (0 : ℝ) ≤ 7)
  have he12 : (latticeRectangle 7 10).edgeLength 1 = 10 := by
    simpa [latticeRectangle_def] using
      edgeLength_axisAlignedRectangle_one (by norm_num : (0 : ℝ) ≤ 10)
  rw [he01, he11, he02, he12]
  refine ⟨fun h ↦ ?_, by norm_num, by norm_num⟩
  have hmem : (1 : ℝ) ∈ (↑[(7 : ℝ), 10] : Multiset ℝ) :=
    h ▸ (by simp only [Multiset.mem_coe, List.mem_cons, true_or] :
      (1 : ℝ) ∈ (↑[(1 : ℝ), 34] : Multiset ℝ))
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
  norm_num at hmem

/-- Negative witness: `Polygon.planarRhombus` is equilateral (`√5`) but not a rectangle. -/
theorem not_isRectangle_planarRhombus : ¬ IsRectangle Polygon.planarRhombus := by
  intro hR
  have horth := hR.2.2.2
  rw [PiLp.inner_apply, Fin.sum_univ_two] at horth
  simp only [Polygon.planarRhombus_zero, Polygon.planarRhombus_one, Polygon.planarRhombus_two,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
    conj_trivial] at horth
  norm_num at horth

end Rectangles

end Papers.arxiv_2503_20458
