module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nathanael Chang, "Dissecting Circles
   to Prove a Square: A Novel Geometric Proof of the Pythagorean Theorem Using Circular Segments
   and Area Decomposition", arXiv:2507.02896 (v1), https://arxiv.org/abs/2507.02896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Geometry.Polygon.OrientedArea
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Volume.Triangle

import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Preliminary Definitions: Circles, Chords, Arcs, Sectors, and Circular Segments

Planar Euclidean definitions and exact Lebesgue area formulas for circles, chords, arcs, circular
sectors, semicircles, and circular segments in `EuclideanSpace ℝ (Fin 2)`, supporting the
formalization of Luca Nathanael Chang's paper (arXiv:2507.02896v1):

* **Circles, disks, chords, arcs, and sectors**: `circleSet`, `diskSet`, `chordSegment`,
  `circularArc`, `circularSector`, degree-to-radian conversion `degToRad`, and exact Lebesgue area
  formulas `measureReal_circularSector` and `measureReal_circularSector_deg` via
  `EuclideanGeometry.measureReal_annularSector_zero`.
* **Null-measure line and triangle helpers**: `volume_affineSpan_pair_eq_zero`,
  `volume_segment_eq_zero`, `measureReal_union_of_inter_null`,
  `measureReal_convexHull_triangle`, `measureReal_convexHull_right_triangle`,
  `measureReal_convexHull_triangle_eq_half_abs_planarCross`,
  `measureReal_convexHull_midpoint_left`, and `measureReal_convexHull_midpoint_right` via
  `Affine.Triangle.volume_eq_mul_sin` and `Affine.Simplex.volume_eq_volume_real_closedInterior`.
* **Circular segments and semicircles**: `circularSegment`, `semicircle`, semicircle coincidence
  `circularSegment_pi_eq_circularSector`, sector decomposition
  `circularSector_eq_circularSegment_union_triangle` with measure-zero intersection, chord-endpoint
  identification `circularSegment_endpoints_eq`, sector-minus-triangle formula
  `measureReal_circularSegment_eq_sector_sub_triangle`, and exact area formulas
  `measureReal_circularSegment` and `measureReal_circularSegment_deg`.

## Main declarations

* `Papers.arxiv_2507_02896.circleSet`, `Papers.arxiv_2507_02896.diskSet`,
  `Papers.arxiv_2507_02896.chordSegment`, `Papers.arxiv_2507_02896.circularArc`,
  `Papers.arxiv_2507_02896.circularSector`, `Papers.arxiv_2507_02896.degToRad`,
  `Papers.arxiv_2507_02896.measureReal_circularSector`,
  `Papers.arxiv_2507_02896.measureReal_circularSector_deg`.
* `Papers.arxiv_2507_02896.volume_affineSpan_pair_eq_zero`,
  `Papers.arxiv_2507_02896.volume_segment_eq_zero`,
  `Papers.arxiv_2507_02896.measureReal_union_of_inter_null`,
  `Papers.arxiv_2507_02896.measureReal_convexHull_triangle`,
  `Papers.arxiv_2507_02896.measureReal_convexHull_right_triangle`,
  `Papers.arxiv_2507_02896.measureReal_convexHull_triangle_eq_half_abs_planarCross`,
  `Papers.arxiv_2507_02896.measureReal_convexHull_midpoint_left`,
  `Papers.arxiv_2507_02896.measureReal_convexHull_midpoint_right`.
* `Papers.arxiv_2507_02896.circularSegment`, `Papers.arxiv_2507_02896.semicircle`,
  `Papers.arxiv_2507_02896.circularSegment_pi_eq_circularSector`,
  `Papers.arxiv_2507_02896.measureReal_circularSegment_pi`,
  `Papers.arxiv_2507_02896.circularSector_eq_circularSegment_union_triangle`,
  `Papers.arxiv_2507_02896.measureReal_circularSegment`,
  `Papers.arxiv_2507_02896.measureReal_circularSegment_deg`,
  `Papers.arxiv_2507_02896.circularSegment_endpoints_eq`,
  `Papers.arxiv_2507_02896.measureReal_circularSegment_eq_sector_sub_triangle`.

## Source correspondence

* Section 1.1 ("Preliminary Definitions") of arXiv:2507.02896v1:
  - Definition of Circle: `circleSet`, `diskSet`.
  - Definition of Chord: `chordSegment`.
  - Definition of Arc: `circularArc`.
  - Definition of Sector: `circularSector`, `degToRad`, `measureReal_circularSector`,
    `measureReal_circularSector_deg`.
  - Definition of Circular Segment: `circularSegment`, `semicircle`,
    `circularSector_eq_circularSegment_union_triangle`, `measureReal_circularSegment`,
    `measureReal_circularSegment_deg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_02896

open MeasureTheory Metric Set EuclideanGeometry
open scoped Affine EuclideanGeometry InnerProductSpace Real

/-! ### Section 1: Circles, Chords, Arcs, Sectors, and Degree Measure -/

section PreliminaryDefinitions

/-- The Euclidean circle of center `c` and radius `r` in `ℝ²`. -/
noncomputable def circleSet (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere c r

/-- Definitional unfolding of `circleSet`. -/
theorem circleSet_def (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleSet c r = Metric.sphere c r := rfl

/-- Membership characterization for `circleSet`. -/
@[simp, grind =]
theorem mem_circleSet_iff {c p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    p ∈ circleSet c r ↔ dist p c = r := Iff.rfl

/-- `circleSet c r` coincides with the point set of `EuclideanGeometry.Sphere` `(c, r)`. -/
theorem circleSet_eq_sphere (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleSet c r =
      (({ center := c, radius := r } : Sphere (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- The closed Euclidean disk of center `c` and radius `r` in `ℝ²`. -/
noncomputable def diskSet (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall c r

/-- Definitional unfolding of `diskSet`. -/
theorem diskSet_def (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    diskSet c r = Metric.closedBall c r := rfl

/-- Membership characterization for `diskSet`. -/
@[simp, grind =]
theorem mem_diskSet_iff {c p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    p ∈ diskSet c r ↔ dist p c ≤ r := Iff.rfl

/-- Every circle `circleSet c r` lies inside `diskSet c r`. -/
theorem circleSet_subset_diskSet (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleSet c r ⊆ diskSet c r := Metric.sphere_subset_closedBall

/-- The closed chord segment joining `p` and `q` in `ℝ²`. -/
def chordSegment (p q : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ p q

/-- Definitional unfolding of `chordSegment`. -/
theorem chordSegment_def (p q : EuclideanSpace ℝ (Fin 2)) :
    chordSegment p q = segment ℝ p q := rfl

/-- Membership characterization for `chordSegment`. -/
@[simp, grind =]
theorem mem_chordSegment_iff {p q x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ chordSegment p q ↔ x ∈ segment ℝ p q := Iff.rfl

/-- Symmetry of `chordSegment` in its endpoints. -/
theorem chordSegment_symm (p q : EuclideanSpace ℝ (Fin 2)) :
    chordSegment p q = chordSegment q p := segment_symm ℝ p q

/-- Any chord whose endpoints lie on `circleSet c r` is contained in `diskSet c r`. -/
theorem chordSegment_subset_diskSet {c p q : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hp : p ∈ circleSet c r) (hq : q ∈ circleSet c r) :
    chordSegment p q ⊆ diskSet c r :=
  (convex_closedBall c r).segment_subset
    (circleSet_subset_diskSet c r hp) (circleSet_subset_diskSet c r hq)

/-- Circular arc of center `c`, radius `r`, central bisector angle `o`, and angular span `θ`. -/
def circularArc (c : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  annularSector c r r o θ

/-- Definitional unfolding of `circularArc`. -/
theorem circularArc_def (c : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    circularArc c r o θ = annularSector c r r o θ := rfl

/-- Membership characterization for `circularArc`. -/
@[simp, grind =]
theorem mem_circularArc_iff {c p : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ} :
    p ∈ circularArc c r o θ ↔
      dist p c = r ∧ ‖p - c‖ * Real.cos (θ / 2) ≤ ⟪unitDir o, p - c⟫_ℝ := by
  rw [circularArc_def, mem_annularSector_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨le_antisymm h2 h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1.ge, h1.le, h3⟩⟩

/-- Every circular arc `circularArc c r o θ` lies on `circleSet c r`. -/
theorem circularArc_subset_circleSet (c : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    circularArc c r o θ ⊆ circleSet c r := fun _ hp ↦
  (mem_circularArc_iff.mp hp).1

/-- Closed circular sector of center `c`, radius `r`, central angle `o`, and aperture `θ`. -/
def circularSector (c : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  annularSector c 0 r o θ

/-- Definitional unfolding of `circularSector`. -/
theorem circularSector_def (c : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    circularSector c r o θ = annularSector c 0 r o θ := rfl

/-- Membership characterization for `circularSector`. -/
@[simp, grind =]
theorem mem_circularSector_iff {c p : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ} :
    p ∈ circularSector c r o θ ↔
      dist p c ≤ r ∧ ‖p - c‖ * Real.cos (θ / 2) ≤ ⟪unitDir o, p - c⟫_ℝ := by
  rw [circularSector_def, mem_annularSector_iff]
  exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h2, h3⟩ ↦ ⟨dist_nonneg, h2, h3⟩⟩

/-- Every `circularSector` is closed in `ℝ²`. -/
theorem isClosed_circularSector (c : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    IsClosed (circularSector c r o θ) :=
  isClosed_annularSector c 0 r o θ

/-- Every `circularSector` is Borel measurable. -/
theorem measurableSet_circularSector (c : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    MeasurableSet (circularSector c r o θ) :=
  measurableSet_annularSector c 0 r o θ

/-- Every `circularSector` is contained in `diskSet c r`. -/
theorem circularSector_subset_diskSet (c : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    circularSector c r o θ ⊆ diskSet c r :=
  annularSector_subset_closedBall c 0 r o θ

/-- Every `circularSector` is compact in `ℝ²`. -/
theorem isCompact_circularSector (c : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    IsCompact (circularSector c r o θ) :=
  isCompact_annularSector c 0 r o θ

/-- Every `circularSector` with `0 ≤ θ ≤ π` is convex. -/
theorem convex_circularSector (c : EuclideanSpace ℝ (Fin 2)) (r o : ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) : Convex ℝ (circularSector c r o θ) := by
  have hcos : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  intro p hp q hq a b ha hb hab
  rw [mem_circularSector_iff] at hp hq ⊢
  refine ⟨convex_closedBall c r hp.1 hq.1 ha hb hab, ?_⟩
  have hsub : a • p + b • q - c = a • (p - c) + b • (q - c) := by
    calc
      a • p + b • q - c = a • p + b • q - (a + b) • c := by rw [hab, one_smul]
      _ = a • (p - c) + b • (q - c) := by module
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  have hnorm : ‖a • (p - c) + b • (q - c)‖ * Real.cos (θ / 2) ≤
      (a * ‖p - c‖ + b * ‖q - c‖) * Real.cos (θ / 2) := by
    refine mul_le_mul_of_nonneg_right ?_ hcos
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc
    ‖a • (p - c) + b • (q - c)‖ * Real.cos (θ / 2)
        ≤ a * (‖p - c‖ * Real.cos (θ / 2)) + b * (‖q - c‖ * Real.cos (θ / 2)) := by
          linarith
    _ ≤ a * ⟪unitDir o, p - c⟫_ℝ + b * ⟪unitDir o, q - c⟫_ℝ :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)

/-- Exact planar Lebesgue area of a circular sector: `θ / 2 * r ^ 2` for `0 ≤ r` and
`0 ≤ θ ≤ 2 * π`. -/
theorem measureReal_circularSector {s : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ}
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * π) :
    volume.real (circularSector s r o θ) = θ / 2 * r ^ 2 := by
  rw [circularSector_def, measureReal_annularSector_zero s hr hθ0 hθ2]

/-- Conversion from degree measure `d` to radians `d * π / 180`. -/
noncomputable def degToRad (d : ℝ) : ℝ := d * π / 180

/-- Definitional unfolding of `degToRad`. -/
theorem degToRad_def (d : ℝ) : degToRad d = d * π / 180 := rfl

/-- Degree conversion of `0` radians. -/
@[simp, grind =]
theorem degToRad_zero : degToRad 0 = 0 := by simp [degToRad_def]

/-- Degree conversion of `180°` is `π`. -/
@[simp, grind =]
theorem degToRad_180 : degToRad 180 = π := by rw [degToRad_def]; ring

/-- Degree conversion of `360°` is `2 * π`. -/
@[simp, grind =]
theorem degToRad_360 : degToRad 360 = 2 * π := by rw [degToRad_def]; ring

/-- Degree-measure circular sector area formula `(θ_deg / 360) * π * r ^ 2`. -/
theorem measureReal_circularSector_deg {s : EuclideanSpace ℝ (Fin 2)} {r o θ_deg : ℝ}
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ_deg) (hθ360 : θ_deg ≤ 360) :
    volume.real (circularSector s r o (degToRad θ_deg)) = (θ_deg / 360) * π * r ^ 2 := by
  have hrad0 : 0 ≤ degToRad θ_deg := by rw [degToRad_def]; positivity
  have hrad2 : degToRad θ_deg ≤ 2 * π := by
    rw [degToRad_def]
    linarith [mul_le_mul_of_nonneg_right hθ360 Real.pi_pos.le]
  rw [measureReal_circularSector hr hrad0 hrad2, degToRad_def]
  ring

end PreliminaryDefinitions

/-! ### Section 2: Reusable Planar Triangle and Null-Line Helpers -/

section PlanarAreaHelpers

/-- Any affine line spanned by two points in `ℝ²` has planar Lebesgue measure `0`. -/
theorem volume_affineSpan_pair_eq_zero (p q : EuclideanSpace ℝ (Fin 2)) :
    volume (line[ℝ, p, q] : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  refine Measure.addHaar_affineSubspace volume line[ℝ, p, q] fun htop ↦ ?_
  have hdir : Module.finrank ℝ line[ℝ, p, q].direction ≤ 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    by_cases hpq : p -ᵥ q = 0
    · rw [hpq, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · exact (finrank_span_singleton hpq).le
  rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdir
  omega

/-- Any closed line segment in `ℝ²` has planar Lebesgue measure `0`. -/
theorem volume_segment_eq_zero (p q : EuclideanSpace ℝ (Fin 2)) :
    volume (segment ℝ p q) = 0 := by
  rw [← convexHull_pair]
  exact measure_mono_null (convexHull_subset_affineSpan _) (volume_affineSpan_pair_eq_zero p q)

/-- Additivity of `volume.real` for planar sets whose intersection has measure `0`. -/
theorem measureReal_union_of_inter_null {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : MeasurableSet B) (hAB_fin : volume (A ∩ B) = 0)
    (hA_fin : volume A ≠ ⊤) (hB_fin : volume B ≠ ⊤) :
    volume.real (A ∪ B) = volume.real A + volume.real B :=
  measureReal_union₀ hB.nullMeasurableSet hAB_fin hA_fin hB_fin

/-- Planar Lebesgue area of the closed convex hull of an affinely independent triangle:
`2⁻¹ * dist p₁ p₂ * dist p₂ p₃ * Real.sin (∠ p₁ p₂ p₃)`. -/
theorem measureReal_convexHull_triangle {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hind : AffineIndependent ℝ ![p₁, p₂, p₃]) :
    volume.real (convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))) =
      2⁻¹ * dist p₁ p₂ * dist p₂ p₃ * Real.sin (∠ p₁ p₂ p₃) := by
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![p₁, p₂, p₃], hind⟩
  have hrange : Set.range t.points = ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [t, Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, Affine.Simplex.convexHull_eq_closedInterior,
    ← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin t,
    t.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)]
  rfl

/-- Planar Lebesgue area of a right triangle with right angle at `p₂`:
`2⁻¹ * dist p₁ p₂ * dist p₂ p₃`. -/
theorem measureReal_convexHull_right_triangle {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hright : ∠ p₁ p₂ p₃ = π / 2) :
    volume.real (convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))) =
      2⁻¹ * dist p₁ p₂ * dist p₂ p₃ := by
  by_cases hp12 : p₁ = p₂
  · subst hp12
    have hset : ({p₁, p₁, p₃} : Set (EuclideanSpace ℝ (Fin 2))) = {p₁, p₃} := by
      ext x
      simp
    rw [hset, convexHull_pair, measureReal_def, volume_segment_eq_zero]
    simp
  · by_cases hp32 : p₃ = p₂
    · subst hp32
      have hset : ({p₁, p₃, p₃} : Set (EuclideanSpace ℝ (Fin 2))) = {p₁, p₃} := by
        ext x
        simp
      rw [hset, convexHull_pair, measureReal_def, volume_segment_eq_zero]
      simp
    · have hsin : Real.sin (∠ p₁ p₂ p₃) = 1 := by rw [hright, Real.sin_pi_div_two]
      have hne_area : stdPlaneOrientation.areaForm (p₁ - p₂) (p₃ - p₂) ≠ 0 := by
        intro hzero
        have habs := stdPlaneOrientation.abs_areaForm_eq_norm_mul_norm_mul_sin_angle
          (p₁ - p₂) (p₃ - p₂)
        change |stdPlaneOrientation.areaForm (p₁ - p₂) (p₃ - p₂)| =
          ‖p₁ - p₂‖ * ‖p₃ - p₂‖ * Real.sin (∠ p₁ p₂ p₃) at habs
        rw [hzero, abs_zero, hsin, mul_one] at habs
        have h1 : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hp12
        have h2 : p₃ - p₂ ≠ 0 := sub_ne_zero.mpr hp32
        exact mul_ne_zero (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2) habs.symm
      have hind' : AffineIndependent ℝ ![p₂, p₁, p₃] :=
        (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent p₂ p₁ p₃).mp hne_area
      have hswap : ![p₁, p₂, p₃] = ![p₂, p₁, p₃] ∘ Equiv.swap (0 : Fin 3) 1 := by
        ext i
        fin_cases i <;> rfl
      have hind : AffineIndependent ℝ ![p₁, p₂, p₃] := by
        rw [hswap]
        exact (affineIndependent_equiv (Equiv.swap (0 : Fin 3) 1)).mpr hind'
      rw [measureReal_convexHull_triangle hind, hsin, mul_one]

/-- Planar Lebesgue area of the convex hull of any three points in `ℝ²` equals half the absolute
value of the planar cross product of two edge vectors from `p₁`. -/
theorem measureReal_convexHull_triangle_eq_half_abs_planarCross
    (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))) =
      2⁻¹ * |planarCross (p₂ - p₁) (p₃ - p₁)| := by
  by_cases hcross : planarCross (p₂ - p₁) (p₃ - p₁) = 0
  · have hcol : Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
      by_contra hncol
      exact (planarCross_ne_zero_iff_not_collinear p₁ p₂ p₃).mpr hncol hcross
    obtain ⟨p₀, v, hpv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
    have hsub : convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (line[ℝ, p₀, v +ᵥ p₀] : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine convexHull_min ?_ (line[ℝ, p₀, v +ᵥ p₀]).convex
      intro p hp
      obtain ⟨r, rfl⟩ := hpv p hp
      have hlm : AffineMap.lineMap p₀ (v +ᵥ p₀) r = r • v +ᵥ p₀ := by
        rw [AffineMap.lineMap_apply, vadd_vsub, vadd_eq_add]
      rw [← hlm]
      exact AffineMap.lineMap_mem_affineSpan_pair r p₀ (v +ᵥ p₀)
    have hvol : volume (convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))) = 0 :=
      measure_mono_null hsub (volume_affineSpan_pair_eq_zero p₀ (v +ᵥ p₀))
    rw [measureReal_def, hvol, ENNReal.toReal_zero, hcross, abs_zero, mul_zero]
  · have hind' : AffineIndependent ℝ ![p₁, p₂, p₃] :=
      (planarCross_ne_zero_iff_affineIndependent p₁ p₂ p₃).mp hcross
    have hswap : ![p₂, p₁, p₃] = ![p₁, p₂, p₃] ∘ Equiv.swap (0 : Fin 3) 1 := by
      ext i
      fin_cases i <;> rfl
    have hind : AffineIndependent ℝ ![p₂, p₁, p₃] := by
      rw [hswap]
      exact (affineIndependent_equiv (Equiv.swap (0 : Fin 3) 1)).mpr hind'
    have habs := stdPlaneOrientation.abs_areaForm_eq_norm_mul_norm_mul_sin_angle
      (p₂ - p₁) (p₃ - p₁)
    have harea : stdPlaneOrientation.areaForm (p₂ - p₁) (p₃ - p₁) =
        planarCross (p₂ - p₁) (p₃ - p₁) := by
      rw [stdPlaneOrientation_areaForm_apply, planarCross_def]
    rw [harea] at habs
    rw [Set.insert_comm p₁ p₂ {p₃}, measureReal_convexHull_triangle hind,
      dist_eq_norm p₂ p₁, dist_comm p₁ p₃, dist_eq_norm p₃ p₁, mul_assoc, mul_assoc]
    change 2⁻¹ * (‖p₂ - p₁‖ * (‖p₃ - p₁‖ * Real.sin (InnerProductGeometry.angle (p₂ - p₁)
      (p₃ - p₁)))) = 2⁻¹ * |planarCross (p₂ - p₁) (p₃ - p₁)|
    rw [← mul_assoc ‖p₂ - p₁‖, ← habs]

/-- Bisecting the edge `p₁p₂` at its midpoint halves the planar area of the triangle
`convexHull ℝ {p₁, p₂, p₃}` on the `p₁` side. -/
theorem measureReal_convexHull_midpoint_left (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ ({p₁, midpoint ℝ p₁ p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))) =
      2⁻¹ * volume.real (convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [measureReal_convexHull_triangle_eq_half_abs_planarCross,
    measureReal_convexHull_triangle_eq_half_abs_planarCross]
  have hmid : midpoint ℝ p₁ p₂ - p₁ = (2 : ℝ)⁻¹ • (p₂ - p₁) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [hmid, planarCross_smul_left, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]

/-- Bisecting the edge `p₁p₂` at its midpoint halves the planar area of the triangle
`convexHull ℝ {p₁, p₂, p₃}` on the `p₂` side. -/
theorem measureReal_convexHull_midpoint_right (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ ({midpoint ℝ p₁ p₂, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))) =
      2⁻¹ * volume.real (convexHull ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [midpoint_comm, Set.insert_comm (midpoint ℝ p₂ p₁) p₂ {p₃},
    measureReal_convexHull_midpoint_left, Set.insert_comm p₂ p₁ {p₃}]

end PlanarAreaHelpers

/-! ### Section 3: Circular Segments, Semicircles, and Exact Area Formulas -/

section CircularSegment

/-- Closed circular segment of a circle of center `s` and radius `r` subtending central angle `θ`
bisected by direction `unitDir o`. -/
def circularSegment (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ Metric.closedBall s r | r * Real.cos (θ / 2) ≤ ⟪unitDir o, p - s⟫_ℝ}

/-- Definitional unfolding of `circularSegment`. -/
theorem circularSegment_def (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    circularSegment s r o θ =
      {p ∈ Metric.closedBall s r | r * Real.cos (θ / 2) ≤ ⟪unitDir o, p - s⟫_ℝ} := rfl

/-- Membership characterization for `circularSegment`. -/
@[simp, grind =]
theorem mem_circularSegment_iff {s p : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ} :
    p ∈ circularSegment s r o θ ↔
      dist p s ≤ r ∧ r * Real.cos (θ / 2) ≤ ⟪unitDir o, p - s⟫_ℝ := Iff.rfl

/-- Every `circularSegment` is closed in `ℝ²`. -/
theorem isClosed_circularSegment (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    IsClosed (circularSegment s r o θ) :=
  Metric.isClosed_closedBall.inter
    (isClosed_le
      (f := fun _ : EuclideanSpace ℝ (Fin 2) ↦ r * Real.cos (θ / 2))
      (g := fun p : EuclideanSpace ℝ (Fin 2) ↦ ⟪unitDir o, p - s⟫_ℝ)
      continuous_const
      (continuous_const.inner (continuous_id.sub continuous_const)))

/-- Every `circularSegment` is Borel measurable. -/
theorem measurableSet_circularSegment (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    MeasurableSet (circularSegment s r o θ) :=
  (isClosed_circularSegment s r o θ).measurableSet

/-- Every `circularSegment` is contained in `Metric.closedBall s r`. -/
theorem circularSegment_subset_closedBall (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    circularSegment s r o θ ⊆ Metric.closedBall s r := fun _ hp ↦ hp.1

/-- Every `circularSegment` is compact in `ℝ²`. -/
theorem isCompact_circularSegment (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    IsCompact (circularSegment s r o θ) :=
  (isCompact_closedBall s r).of_isClosed_subset
    (isClosed_circularSegment s r o θ) (circularSegment_subset_closedBall s r o θ)

/-- Every `circularSegment` is convex. -/
theorem convex_circularSegment (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    Convex ℝ (circularSegment s r o θ) := by
  intro p hp q hq a b ha hb hab
  rw [mem_circularSegment_iff] at hp hq ⊢
  refine ⟨convex_closedBall s r hp.1 hq.1 ha hb hab, ?_⟩
  have hsub : a • p + b • q - s = a • (p - s) + b • (q - s) := by
    calc
      a • p + b • q - s = a • p + b • q - (a + b) • s := by rw [hab, one_smul]
      _ = a • (p - s) + b • (q - s) := by module
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  have hq₁' : r * Real.cos (θ / 2) ≤ ⟪unitDir o, p - s⟫_ℝ := hp.2
  have hq₂' : r * Real.cos (θ / 2) ≤ ⟪unitDir o, q - s⟫_ℝ := hq.2
  calc
    r * Real.cos (θ / 2) = (a + b) * (r * Real.cos (θ / 2)) := by rw [hab, one_mul]
    _ = a * (r * Real.cos (θ / 2)) + b * (r * Real.cos (θ / 2)) := by ring
    _ ≤ a * ⟪unitDir o, p - s⟫_ℝ + b * ⟪unitDir o, q - s⟫_ℝ :=
      add_le_add (mul_le_mul_of_nonneg_left hq₁' ha) (mul_le_mul_of_nonneg_left hq₂' hb)

/-- Every `circularSegment` with `0 ≤ θ ≤ π` is contained in the corresponding `circularSector`. -/
theorem circularSegment_subset_circularSector {s : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    circularSegment s r o θ ⊆ circularSector s r o θ := by
  have hcos : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  intro p hp
  rw [mem_circularSegment_iff] at hp
  rw [mem_circularSector_iff]
  refine ⟨hp.1, ?_⟩
  have hnorm : ‖p - s‖ ≤ r := dist_eq_norm p s ▸ hp.1
  exact le_trans (mul_le_mul_of_nonneg_right hnorm hcos) hp.2

/-- The chord between the two arc endpoints lies inside the circular segment for `0 ≤ r`,
`0 ≤ θ ≤ π`. -/
theorem chordSegment_subset_circularSegment {s : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ}
    (hr : 0 ≤ r) :
    chordSegment (s + r • unitDir (o - θ / 2)) (s + r • unitDir (o + θ / 2)) ⊆
      circularSegment s r o θ := by
  have hmem (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) :
      s + r • unitDir (o + σ * (θ / 2)) ∈ circularSegment s r o θ := by
    rw [mem_circularSegment_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr, norm_unitDir, mul_one, inner_smul_right, inner_unitDir_unitDir]
    refine ⟨le_rfl, ?_⟩
    rcases hσ with rfl | rfl
    · rw [show o - (o + -1 * (θ / 2)) = θ / 2 by ring]
    · rw [show o - (o + 1 * (θ / 2)) = -(θ / 2) by ring, Real.cos_neg]
  refine (convex_circularSegment s r o θ).segment_subset ?_ ?_
  · simpa [sub_eq_add_neg] using hmem (-1) (Or.inl rfl)
  · simpa using hmem 1 (Or.inr rfl)

/-- Semicircle coincidence: at `θ = π`, `circularSegment` equals `circularSector`. -/
theorem circularSegment_pi_eq_circularSector (s : EuclideanSpace ℝ (Fin 2)) (r o : ℝ) :
    circularSegment s r o π = circularSector s r o π := by
  ext p
  simp [Real.cos_pi_div_two]

/-- Exact area of a semicircle as a circular segment: `π / 2 * r ^ 2` for `0 ≤ r`. -/
theorem measureReal_circularSegment_pi {s : EuclideanSpace ℝ (Fin 2)} {r o : ℝ} (hr : 0 ≤ r) :
    volume.real (circularSegment s r o π) = π / 2 * r ^ 2 := by
  rw [circularSegment_pi_eq_circularSector,
    measureReal_circularSector hr (by positivity) (by linarith [Real.pi_pos])]

/-- Closed semicircle of center `s`, radius `r`, and normal direction `unitDir o`. -/
noncomputable def semicircle (s : EuclideanSpace ℝ (Fin 2)) (r o : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  circularSector s r o π

/-- Definitional unfolding of `semicircle`. -/
theorem semicircle_def (s : EuclideanSpace ℝ (Fin 2)) (r o : ℝ) :
    semicircle s r o = circularSector s r o π := rfl

/-- Membership characterization for `semicircle`. -/
@[simp, grind =]
theorem mem_semicircle_iff {s p : EuclideanSpace ℝ (Fin 2)} {r o : ℝ} :
    p ∈ semicircle s r o ↔ dist p s ≤ r ∧ 0 ≤ ⟪unitDir o, p - s⟫_ℝ := by
  rw [semicircle_def, mem_circularSector_iff, Real.cos_pi_div_two, mul_zero]

/-- `semicircle s r o` coincides with `circularSegment s r o π`. -/
theorem semicircle_eq_circularSegment_pi (s : EuclideanSpace ℝ (Fin 2)) (r o : ℝ) :
    semicircle s r o = circularSegment s r o π :=
  (circularSegment_pi_eq_circularSector s r o).symm

/-- Exact planar Lebesgue area of a semicircle: `π / 2 * r ^ 2` for `0 ≤ r`. -/
theorem measureReal_semicircle {s : EuclideanSpace ℝ (Fin 2)} {r o : ℝ} (hr : 0 ≤ r) :
    volume.real (semicircle s r o) = π / 2 * r ^ 2 := by
  rw [semicircle_eq_circularSegment_pi, measureReal_circularSegment_pi hr]

/-- Any unit vector `u` in `ℝ²` equals `unitDir (Real.arctan2 (u 1) (u 0))`. -/
theorem unitDir_arctan2_eq {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    unitDir (Real.arctan2 (u 1) (u 0)) = u := by
  have hnorm : Real.sqrt (u 0 ^ 2 + u 1 ^ 2) = 1 := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h := dist_sq_eq u 0
      simpa [hu] using h.symm
    rw [hsq, Real.sqrt_one]
  ext i
  fin_cases i
  · have h := Real.norm_mul_cos_arctan2 (u 1) (u 0)
    rwa [hnorm, one_mul, ← unitDir_apply_zero] at h
  · have h := Real.norm_mul_sin_arctan2 (u 1) (u 0)
    rwa [hnorm, one_mul, ← unitDir_apply_one] at h

private lemma unitDir_add_half (o α : ℝ) :
    unitDir (o + α) = Real.cos α • unitDir o + Real.sin α • rot90 (unitDir o) := by
  rw [add_comm o α, ← planarRot_unitDir, planarRot_apply]

private lemma unitDir_sub_half (o α : ℝ) :
    unitDir (o - α) = Real.cos α • unitDir o - Real.sin α • rot90 (unitDir o) := by
  rw [sub_eq_add_neg, unitDir_add_half, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]

/-- **Sector-segment-triangle decomposition**: for `0 < r` and `0 < θ < π`, the sector
`circularSector s r o θ` is the union of `circularSegment s r o θ` and the central triangle
`convexHull ℝ {s, p₁, p₂}`, whose intersection has planar Lebesgue measure `0`. -/
theorem circularSector_eq_circularSegment_union_triangle
    {s : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ}
    (hr : 0 < r) (hθ0 : 0 < θ) (hθπ : θ < π) :
    let p₁ : EuclideanSpace ℝ (Fin 2) := s + r • unitDir (o - θ / 2)
    let p₂ : EuclideanSpace ℝ (Fin 2) := s + r • unitDir (o + θ / 2)
    circularSector s r o θ =
        circularSegment s r o θ ∪
          convexHull ℝ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume (circularSegment s r o θ ∩
        convexHull ℝ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  intro p₁ p₂
  set c : ℝ := Real.cos (θ / 2)
  set sn : ℝ := Real.sin (θ / 2)
  set u : EuclideanSpace ℝ (Fin 2) := unitDir o
  set v : EuclideanSpace ℝ (Fin 2) := rot90 u
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsn_pos : 0 < sn := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcs_sq : c ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hu_norm : ‖u‖ = 1 := norm_unitDir o
  have huv : ⟪u, v⟫_ℝ = 0 := inner_self_rot90 u
  have hp₁_sub : p₁ - s = (r * c) • u - (r * sn) • v := by
    dsimp [p₁]
    rw [add_sub_cancel_left, unitDir_sub_half, smul_sub, smul_smul, smul_smul]
  have hp₂_sub : p₂ - s = (r * c) • u + (r * sn) • v := by
    dsimp [p₂]
    rw [add_sub_cancel_left, unitDir_add_half, smul_add, smul_smul, smul_smul]
  have hp₁_mem_sec : p₁ ∈ circularSector s r o θ := by
    rw [mem_circularSector_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, norm_unitDir, mul_one, inner_smul_right, inner_unitDir_unitDir,
      show o - (o - θ / 2) = θ / 2 by ring]
    exact ⟨le_rfl, le_rfl⟩
  have hp₂_mem_sec : p₂ ∈ circularSector s r o θ := by
    rw [mem_circularSector_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, norm_unitDir, mul_one, inner_smul_right, inner_unitDir_unitDir,
      show o - (o + θ / 2) = -(θ / 2) by ring, Real.cos_neg]
    exact ⟨le_rfl, le_rfl⟩
  have hs_mem_sec : s ∈ circularSector s r o θ := by
    rw [mem_circularSector_iff, dist_self, sub_self, norm_zero, zero_mul, inner_zero_right]
    exact ⟨hr.le, le_rfl⟩
  have hconv_sub_sec :
      convexHull ℝ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ circularSector s r o θ := by
    refine convexHull_min ?_ (convex_circularSector s r o hθ0.le hθπ.le)
    intro q hq
    rcases hq with hq | hq | hq <;> rw [hq]
    exacts [hs_mem_sec, hp₁_mem_sec, hp₂_mem_sec]
  refine ⟨Subset.antisymm ?_ (union_subset
    (circularSegment_subset_circularSector hθ0.le hθπ.le) hconv_sub_sec), ?_⟩
  · intro p hp
    rw [mem_circularSector_iff] at hp
    rcases le_or_gt (r * c) ⟪u, p - s⟫_ℝ with hle | hlt
    · exact Or.inl ⟨hp.1, hle⟩
    · refine Or.inr ?_
      set x : ℝ := ⟪u, p - s⟫_ℝ
      set y : ℝ := ⟪v, p - s⟫_ℝ
      have hx_nn : 0 ≤ x := le_trans (mul_nonneg (norm_nonneg _) hc_pos.le) hp.2
      have hnorm_sq : ‖p - s‖ ^ 2 = x ^ 2 + y ^ 2 := by
        have h := norm_sq_eq_inner_sq_add_inner_rot90_sq hu_norm (p - s)
        have h1 : ⟪p - s, u⟫_ℝ = x := real_inner_comm u (p - s)
        have h2 : ⟪p - s, rot90 u⟫_ℝ = y := real_inner_comm v (p - s)
        rw [h1, h2] at h
        exact h
      have hyc_sq : (y * c) ^ 2 ≤ (x * sn) ^ 2 := by
        have hsq : (‖p - s‖ * c) ^ 2 ≤ x ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hc_pos.le) hp.2 2
        rw [mul_pow, hnorm_sq] at hsq
        nlinarith [hcs_sq]
      have hyc_le : |y * c| ≤ x * sn :=
        abs_le.mpr (abs_le_of_sq_le_sq' hyc_sq (mul_nonneg hx_nn hsn_pos.le))
      have hyc_bounds := abs_le.mp hyc_le
      have hden : 0 < 2 * r * c * sn := by positivity
      let w₀ : ℝ := 1 - x / (r * c)
      let w₁ : ℝ := (x * sn - y * c) / (2 * r * c * sn)
      let w₂ : ℝ := (x * sn + y * c) / (2 * r * c * sn)
      let w : Fin 3 → ℝ := ![w₀, w₁, w₂]
      let z : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![s, p₁, p₂]
      have hw_nn : ∀ i : Fin 3, 0 ≤ w i := by
        intro i
        fin_cases i
        · dsimp [w, w₀]
          rw [sub_nonneg, div_le_one (mul_pos hr hc_pos)]
          exact hlt.le
        · exact div_nonneg (by linarith [hyc_bounds.2]) hden.le
        · exact div_nonneg (by linarith [hyc_bounds.1]) hden.le
      have hw_sum : ∑ i : Fin 3, w i = 1 := by
        simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, w₀, w₁, w₂]
        field_simp [hr.ne', hc_pos.ne', hsn_pos.ne']
        ring
      have hz_mem : ∀ i : Fin 3, z i ∈ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro i
        fin_cases i <;> simp [z]
      have hx_comb : ∑ i : Fin 3, w i • z i = p := by
        have hdecomp : p - s = x • u + y • v := by
          have h := eq_inner_smul_add_rot90_of_norm_eq_one hu_norm (p - s)
          have h1 : ⟪p - s, u⟫_ℝ = x := real_inner_comm u (p - s)
          have h2 : ⟪p - s, rot90 u⟫_ℝ = y := real_inner_comm v (p - s)
          rw [h1, h2] at h
          exact h
        have hc1 : (w₁ + w₂) * (r * c) = x := by
          dsimp [w₁, w₂]
          field_simp [hr.ne', hc_pos.ne', hsn_pos.ne']
          ring
        have hc2 : (w₂ - w₁) * (r * sn) = y := by
          dsimp [w₁, w₂]
          field_simp [hr.ne', hc_pos.ne', hsn_pos.ne']
          ring
        have hsum_sub : w₀ • s + w₁ • p₁ + w₂ • p₂ - s = w₁ • (p₁ - s) + w₂ • (p₂ - s) := by
          have hw1 : w₀ + w₁ + w₂ = 1 := by
            simpa [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val] using hw_sum
          calc
            w₀ • s + w₁ • p₁ + w₂ • p₂ - s
                = w₀ • s + w₁ • p₁ + w₂ • p₂ - (w₀ + w₁ + w₂) • s := by rw [hw1, one_smul]
            _ = w₁ • (p₁ - s) + w₂ • (p₂ - s) := by module
        apply sub_eq_zero.mp
        rw [Fin.sum_univ_three]
        change (w₀ • s + w₁ • p₁ + w₂ • p₂) - p = 0
        rw [show w₀ • s + w₁ • p₁ + w₂ • p₂ - p =
          (w₀ • s + w₁ • p₁ + w₂ • p₂ - s) - (p - s) by abel,
          hsum_sub, hp₁_sub, hp₂_sub, hdecomp]
        rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        rw [show (w₁ * (r * c)) • u - (w₁ * (r * sn)) • v +
            ((w₂ * (r * c)) • u + (w₂ * (r * sn)) • v) =
            ((w₁ + w₂) * (r * c)) • u + ((w₂ - w₁) * (r * sn)) • v by module,
          hc1, hc2, sub_self]
      exact mem_convexHull_of_exists_fintype w z hw_nn hw_sum hz_mem hx_comb
  · let H : Set (EuclideanSpace ℝ (Fin 2)) := {q | ⟪u, q - s⟫_ℝ ≤ r * c}
    have hH_conv : Convex ℝ H := by
      intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      change ⟪u, a • q₁ + b • q₂ - s⟫_ℝ ≤ r * c
      have hsub : a • q₁ + b • q₂ - s = a • (q₁ - s) + b • (q₂ - s) := by
        calc
          a • q₁ + b • q₂ - s = a • q₁ + b • q₂ - (a + b) • s := by rw [hab, one_smul]
          _ = a • (q₁ - s) + b • (q₂ - s) := by module
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      have hq₁' : ⟪u, q₁ - s⟫_ℝ ≤ r * c := hq₁
      have hq₂' : ⟪u, q₂ - s⟫_ℝ ≤ r * c := hq₂
      calc
        a * ⟪u, q₁ - s⟫_ℝ + b * ⟪u, q₂ - s⟫_ℝ
            ≤ a * (r * c) + b * (r * c) :=
              add_le_add (mul_le_mul_of_nonneg_left hq₁' ha) (mul_le_mul_of_nonneg_left hq₂' hb)
        _ = (a + b) * (r * c) := by ring
        _ = r * c := by rw [hab, one_mul]
    have hconv_H : convexHull ℝ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ H := by
      refine convexHull_min ?_ hH_conv
      intro q hq
      rcases hq with hq | hq | hq <;> rw [hq]
      · change ⟪u, s - s⟫_ℝ ≤ r * c
        rw [sub_self, inner_zero_right]
        exact mul_nonneg hr.le hc_pos.le
      · change ⟪u, p₁ - s⟫_ℝ ≤ r * c
        rw [hp₁_sub, inner_sub_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, huv, mul_zero, sub_zero]
      · change ⟪u, p₂ - s⟫_ℝ ≤ r * c
        rw [hp₂_sub, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, huv, mul_zero, add_zero]
    have hinter_line :
        circularSegment s r o θ ∩ convexHull ℝ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          (line[ℝ, p₁, p₂] : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro p ⟨hp_seg, hp_hull⟩
      have hx_eq : ⟪u, p - s⟫_ℝ = r * c := le_antisymm (hconv_H hp_hull) hp_seg.2
      have hdecomp : p - s = (r * c) • u + ⟪v, p - s⟫_ℝ • v := by
        have h := eq_inner_smul_add_rot90_of_norm_eq_one hu_norm (p - s)
        have h1 : ⟪p - s, u⟫_ℝ = r * c := (real_inner_comm u (p - s)).trans hx_eq
        have h2 : ⟪p - s, rot90 u⟫_ℝ = ⟪v, p - s⟫_ℝ := real_inner_comm v (p - s)
        rw [h1, h2] at h
        exact h
      let t : ℝ := (⟪v, p - s⟫_ℝ + r * sn) / (2 * r * sn)
      have ht_eq : AffineMap.lineMap p₁ p₂ t = p := by
        rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
        have hp21 : p₂ - p₁ = (2 * r * sn) • v := by
          rw [show p₂ - p₁ = (p₂ - s) - (p₁ - s) by abel, hp₂_sub, hp₁_sub]
          module
        have hp1s : p₁ = s + ((r * c) • u - (r * sn) • v) := by
          rw [← hp₁_sub]
          abel
        have hcoeff : t * (2 * r * sn) - r * sn = ⟪v, p - s⟫_ℝ := by
          dsimp [t]
          field_simp [hr.ne', hsn_pos.ne']
          ring
        rw [hp21, smul_smul, hp1s, show p = s + (p - s) by abel, hdecomp]
        rw [show s + ((r * c) • u - (r * sn) • v) =
          s + (r * c) • u - (r * sn) • v by abel]
        rw [show (t * (2 * r * sn)) • v + (s + (r * c) • u - (r * sn) • v) =
          s + ((r * c) • u + (t * (2 * r * sn) - r * sn) • v) by module, hcoeff]
      rw [← ht_eq]
      exact AffineMap.lineMap_mem_affineSpan_pair t p₁ p₂
    exact measure_mono_null hinter_line (volume_affineSpan_pair_eq_zero p₁ p₂)

private lemma measureReal_convexHull_sector_triangle
    (s : EuclideanSpace ℝ (Fin 2)) {r o θ : ℝ}
    (hr : 0 < r) (hθ0 : 0 < θ) (hθπ : θ < π) :
    let p₁ : EuclideanSpace ℝ (Fin 2) := s + r • unitDir (o - θ / 2)
    let p₂ : EuclideanSpace ℝ (Fin 2) := s + r • unitDir (o + θ / 2)
    volume.real (convexHull ℝ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) =
      1 / 2 * r ^ 2 * Real.sin θ := by
  intro p₁ p₂
  have hcross : planarCross (p₁ - s) (p₂ - s) = r ^ 2 * Real.sin θ := by
    have hsin : Real.sin θ =
        Real.sin (o + θ / 2) * Real.cos (o - θ / 2) -
          Real.cos (o + θ / 2) * Real.sin (o - θ / 2) := by
      rw [← Real.sin_sub]
      ring_nf
    calc
      planarCross (p₁ - s) (p₂ - s) =
          r ^ 2 * (Real.sin (o + θ / 2) * Real.cos (o - θ / 2) -
            Real.cos (o + θ / 2) * Real.sin (o - θ / 2)) := by
        dsimp [p₁, p₂]
        rw [add_sub_cancel_left, add_sub_cancel_left, planarCross_smul_left, planarCross_smul_right,
          planarCross_def, unitDir_apply_zero, unitDir_apply_one, unitDir_apply_zero,
          unitDir_apply_one]
        ring
      _ = r ^ 2 * Real.sin θ := by rw [← hsin]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hcross_ne : planarCross (p₁ - s) (p₂ - s) ≠ 0 := by
    rw [hcross]
    exact (mul_pos (sq_pos_of_pos hr) hsin_pos).ne'
  have hind' : AffineIndependent ℝ ![s, p₁, p₂] :=
    (planarCross_ne_zero_iff_affineIndependent s p₁ p₂).mp hcross_ne
  have hswap : ![p₁, s, p₂] = ![s, p₁, p₂] ∘ Equiv.swap (0 : Fin 3) 1 := by
    ext i
    fin_cases i <;> rfl
  have hind : AffineIndependent ℝ ![p₁, s, p₂] := by
    rw [hswap]
    exact (affineIndependent_equiv (Equiv.swap (0 : Fin 3) 1)).mpr hind'
  have hd1 : dist p₁ s = r := by
    dsimp [p₁]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
      norm_unitDir, mul_one]
  have hd2 : dist s p₂ = r := by
    dsimp [p₂]
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
      norm_unitDir, mul_one]
  have hang : ∠ p₁ s p₂ = θ := by
    dsimp [p₁, p₂]
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left,
      add_sub_cancel_left, InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hr, InnerProductGeometry.angle,
      norm_unitDir, norm_unitDir, mul_one, div_one, inner_unitDir_unitDir,
      show o - θ / 2 - (o + θ / 2) = -θ by ring, Real.cos_neg,
      Real.arccos_cos hθ0.le hθπ.le]
  rw [Set.insert_comm s p₁ {p₂}, measureReal_convexHull_triangle hind, hd1, hd2, hang]
  ring

/-- **Exact planar Lebesgue area of a circular segment**: for `0 ≤ r` and `0 ≤ θ ≤ π`,
`volume.real (circularSegment s r o θ) = θ / 2 * r ^ 2 - 1 / 2 * r ^ 2 * Real.sin θ`. -/
theorem measureReal_circularSegment {s : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ}
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    volume.real (circularSegment s r o θ) = θ / 2 * r ^ 2 - 1 / 2 * r ^ 2 * Real.sin θ := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hsub : circularSegment s 0 o θ ⊆ (line[ℝ, s, s] : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro p hp
      have hps : p = s := dist_eq_zero.mp (le_antisymm hp.1 dist_nonneg)
      rw [hps]
      exact left_mem_affineSpan_pair ℝ s s
    have hvol : volume (circularSegment s 0 o θ) = 0 :=
      measure_mono_null hsub (volume_affineSpan_pair_eq_zero s s)
    rw [measureReal_def, hvol, ENNReal.toReal_zero]
    ring
  · rcases hθ0.eq_or_lt with rfl | hθ_pos
    · have hsub : circularSegment s r o 0 ⊆
          (line[ℝ, s + r • unitDir o, s + r • unitDir o] : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro p hp
        rw [mem_circularSegment_iff, zero_div, Real.cos_zero, mul_one] at hp
        set u : EuclideanSpace ℝ (Fin 2) := unitDir o
        set x : ℝ := ⟪u, p - s⟫_ℝ
        set y : ℝ := ⟪rot90 u, p - s⟫_ℝ
        have hnsq : x ^ 2 + y ^ 2 ≤ r ^ 2 := by
          have h := norm_sq_eq_inner_sq_add_inner_rot90_sq (norm_unitDir o) (p - s)
          have h1 : ⟪p - s, unitDir o⟫_ℝ = x := real_inner_comm u (p - s)
          have h2 : ⟪p - s, rot90 (unitDir o)⟫_ℝ = y := real_inner_comm (rot90 u) (p - s)
          have hd : ‖p - s‖ ^ 2 ≤ r ^ 2 := by
            rw [← dist_eq_norm]
            exact pow_le_pow_left₀ dist_nonneg hp.1 2
          rw [h1, h2] at h
          linarith
        have hx_le : x ≤ r := by
          have := abs_real_inner_le_norm u (p - s)
          rw [norm_unitDir, one_mul, ← dist_eq_norm] at this
          exact (abs_le.mp this).2.trans hp.1
        have hx_eq : x = r := le_antisymm hx_le hp.2
        have hy_eq : y = 0 := by
          have hy2 : y ^ 2 ≤ 0 := by nlinarith [hx_eq]
          nlinarith [sq_nonneg y]
        have hp_eq : p = s + r • u := by
          have h := eq_inner_smul_add_rot90_of_norm_eq_one (norm_unitDir o) (p - s)
          have h1 : ⟪p - s, unitDir o⟫_ℝ = x := real_inner_comm u (p - s)
          have h2 : ⟪p - s, rot90 (unitDir o)⟫_ℝ = y := real_inner_comm (rot90 u) (p - s)
          rw [h1, h2, hx_eq, hy_eq, zero_smul, add_zero] at h
          calc
            p = s + (p - s) := by abel
            _ = s + r • u := by rw [h]
        rw [hp_eq]
        exact left_mem_affineSpan_pair ℝ _ _
      have hvol : volume (circularSegment s r o 0) = 0 :=
        measure_mono_null hsub (volume_affineSpan_pair_eq_zero _ _)
      rw [measureReal_def, hvol, ENNReal.toReal_zero, Real.sin_zero]
      ring
    · rcases hθπ.eq_or_lt with rfl | hθ_lt
      · rw [measureReal_circularSegment_pi hr_pos.le, Real.sin_pi]
        ring
      · obtain ⟨hunion, hinter⟩ :=
          circularSector_eq_circularSegment_union_triangle hr_pos hθ_pos hθ_lt
        let p₁ : EuclideanSpace ℝ (Fin 2) := s + r • unitDir (o - θ / 2)
        let p₂ : EuclideanSpace ℝ (Fin 2) := s + r • unitDir (o + θ / 2)
        have htri_comp : IsCompact (convexHull ℝ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) :=
          (Set.toFinite _).isCompact_convexHull ℝ
        have hadd := measureReal_union_of_inter_null
          htri_comp.isClosed.measurableSet hinter
          (isCompact_circularSegment s r o θ).measure_lt_top.ne htri_comp.measure_lt_top.ne
        have hsec : volume.real (circularSector s r o θ) = θ / 2 * r ^ 2 :=
          measureReal_circularSector hr_pos.le hθ_pos.le (by linarith)
        have htri : volume.real (convexHull ℝ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) =
            1 / 2 * r ^ 2 * Real.sin θ :=
          measureReal_convexHull_sector_triangle s hr_pos hθ_pos hθ_lt
        rw [hunion, hadd, htri] at hsec
        linarith

/-- Degree-measure area of a circular segment:
`θ_deg / 360 * π * r ^ 2 - 1 / 2 * r ^ 2 * Real.sin (degToRad θ_deg)`. -/
theorem measureReal_circularSegment_deg {s : EuclideanSpace ℝ (Fin 2)} {r o θ_deg : ℝ}
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ_deg) (hθ180 : θ_deg ≤ 180) :
    volume.real (circularSegment s r o (degToRad θ_deg)) =
      θ_deg / 360 * π * r ^ 2 - 1 / 2 * r ^ 2 * Real.sin (degToRad θ_deg) := by
  have hrad0 : 0 ≤ degToRad θ_deg := by rw [degToRad_def]; positivity
  have hradπ : degToRad θ_deg ≤ π := by
    rw [degToRad_def]
    linarith [mul_le_mul_of_nonneg_right hθ180 Real.pi_pos.le]
  rw [measureReal_circularSegment hr hrad0 hradπ, degToRad_def]
  ring

/-- Two distinct points `p₁`, `p₂` on the circle of center `s` and radius `r` having the same
projection `r * Real.cos (θ / 2)` along a unit bisector `u` coincide as an unordered pair with
the arc endpoints `s + r • unitDir (o ± θ / 2)` where `o = Real.arctan2 (u 1) (u 0)`. -/
theorem circularSegment_endpoints_eq {s p₁ p₂ u : EuclideanSpace ℝ (Fin 2)} {r θ : ℝ}
    (hr : 0 < r) (hθ0 : 0 < θ) (hθπ : θ < π) (hu : ‖u‖ = 1)
    (hp₁ : dist p₁ s = r) (hp₂ : dist p₂ s = r) (hne : p₁ ≠ p₂)
    (h1 : ⟪u, p₁ - s⟫_ℝ = r * Real.cos (θ / 2))
    (h2 : ⟪u, p₂ - s⟫_ℝ = r * Real.cos (θ / 2)) :
    ({s + r • unitDir (Real.arctan2 (u 1) (u 0) - θ / 2),
      s + r • unitDir (Real.arctan2 (u 1) (u 0) + θ / 2)} :
        Set (EuclideanSpace ℝ (Fin 2))) = {p₁, p₂} := by
  let o : ℝ := Real.arctan2 (u 1) (u 0)
  have hu_eq : unitDir o = u := unitDir_arctan2_eq hu
  let q₁ : EuclideanSpace ℝ (Fin 2) := s + r • unitDir (o - θ / 2)
  let q₂ : EuclideanSpace ℝ (Fin 2) := s + r • unitDir (o + θ / 2)
  have hq₁ : q₁ = s + (r * Real.cos (θ / 2)) • u - (r * Real.sin (θ / 2)) • rot90 u := by
    dsimp [q₁]
    rw [unitDir_sub_half, hu_eq, smul_sub, smul_smul, smul_smul, add_sub_assoc]
  have hq₂ : q₂ = s + (r * Real.cos (θ / 2)) • u + (r * Real.sin (θ / 2)) • rot90 u := by
    dsimp [q₂]
    rw [unitDir_add_half, hu_eq, smul_add, smul_smul, smul_smul, add_assoc]
  have hcoord : ∀ p : EuclideanSpace ℝ (Fin 2),
      dist p s = r → ⟪u, p - s⟫_ℝ = r * Real.cos (θ / 2) →
        p = s + (r * Real.cos (θ / 2)) • u + ⟪p - s, rot90 u⟫_ℝ • rot90 u ∧
          ⟪p - s, rot90 u⟫_ℝ ^ 2 = (r * Real.sin (θ / 2)) ^ 2 := by
    intro p hp hx
    have hnorm : ‖p - s‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hp]
    have hnsq := norm_sq_eq_inner_sq_add_inner_rot90_sq hu (p - s)
    have hx' : ⟪p - s, u⟫_ℝ = r * Real.cos (θ / 2) := (real_inner_comm u (p - s)).trans hx
    rw [hnorm, hx'] at hnsq
    have hysq : ⟪p - s, rot90 u⟫_ℝ ^ 2 = (r * Real.sin (θ / 2)) ^ 2 := by
      have hcs : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
      nlinarith
    have hdecomp : p = s + (r * Real.cos (θ / 2)) • u + ⟪p - s, rot90 u⟫_ℝ • rot90 u := by
      have h := eq_inner_smul_add_rot90_of_norm_eq_one hu (p - s)
      have hp_eq : s + (p - s) = p := add_sub_cancel s p
      conv_lhs at hp_eq =>
        rhs
        rw [h, hx']
      rw [← add_assoc] at hp_eq
      exact hp_eq.symm
    exact ⟨hdecomp, hysq⟩
  obtain ⟨hp1_eq, hy1_sq⟩ := hcoord p₁ hp₁ h1
  obtain ⟨hp2_eq, hy2_sq⟩ := hcoord p₂ hp₂ h2
  set y₁ : ℝ := ⟪p₁ - s, rot90 u⟫_ℝ
  set y₂ : ℝ := ⟪p₂ - s, rot90 u⟫_ℝ
  have hy_ne : y₁ ≠ y₂ := by
    intro hy
    apply hne
    rw [hp1_eq, hp2_eq, hy]
  have hsn_pos : 0 < r * Real.sin (θ / 2) :=
    mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hy12 : (y₁ = -(r * Real.sin (θ / 2)) ∧ y₂ = r * Real.sin (θ / 2)) ∨
      (y₁ = r * Real.sin (θ / 2) ∧ y₂ = -(r * Real.sin (θ / 2))) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy1_sq with h | h <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2_sq with h' | h'
    · exact absurd (h.trans h'.symm) hy_ne
    · exact Or.inr ⟨h, h'⟩
    · exact Or.inl ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) hy_ne
  rcases hy12 with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · have hp1_q1 : p₁ = q₁ := by rw [hp1_eq, hy1, hq₁, neg_smul, sub_eq_add_neg]
    have hp2_q2 : p₂ = q₂ := by rw [hp2_eq, hy2, hq₂]
    rw [hp1_q1, hp2_q2]
  · have hp1_q2 : p₁ = q₂ := by rw [hp1_eq, hy1, hq₂]
    have hp2_q1 : p₂ = q₁ := by rw [hp2_eq, hy2, hq₁, neg_smul, sub_eq_add_neg]
    rw [hp1_q2, hp2_q1, Set.pair_comm]

/-- The planar Lebesgue area of a circular segment equals the area of the corresponding circular
sector minus the area of the central triangle `convexHull ℝ {s, p₁, p₂}` formed with its chord
endpoints. -/
theorem measureReal_circularSegment_eq_sector_sub_triangle
    {s p₁ p₂ u : EuclideanSpace ℝ (Fin 2)} {r θ : ℝ}
    (hr : 0 < r) (hθ0 : 0 < θ) (hθπ : θ < π) (hu : ‖u‖ = 1)
    (hp₁ : dist p₁ s = r) (hp₂ : dist p₂ s = r) (hne : p₁ ≠ p₂)
    (h1 : ⟪u, p₁ - s⟫_ℝ = r * Real.cos (θ / 2))
    (h2 : ⟪u, p₂ - s⟫_ℝ = r * Real.cos (θ / 2)) :
    volume.real (circularSegment s r (Real.arctan2 (u 1) (u 0)) θ) =
      volume.real (circularSector s r (Real.arctan2 (u 1) (u 0)) θ) -
        volume.real (convexHull ℝ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let o : ℝ := Real.arctan2 (u 1) (u 0)
  have hpair : ({s + r • unitDir (o - θ / 2), s + r • unitDir (o + θ / 2)} :
      Set (EuclideanSpace ℝ (Fin 2))) = {p₁, p₂} :=
    circularSegment_endpoints_eq hr hθ0 hθπ hu hp₁ hp₂ hne h1 h2
  have htri_eq : ({s, s + r • unitDir (o - θ / 2), s + r • unitDir (o + θ / 2)} :
      Set (EuclideanSpace ℝ (Fin 2))) = {s, p₁, p₂} :=
    congrArg (Set.insert s) hpair
  obtain ⟨hunion, hinter⟩ :=
    circularSector_eq_circularSegment_union_triangle (s := s) (o := o) hr hθ0 hθπ
  rw [htri_eq] at hunion hinter
  have htri_comp : IsCompact (convexHull ℝ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Set.toFinite _).isCompact_convexHull ℝ
  have hadd := measureReal_union_of_inter_null
    htri_comp.isClosed.measurableSet hinter
    (isCompact_circularSegment s r o θ).measure_lt_top.ne htri_comp.measure_lt_top.ne
  have hsec : volume.real (circularSector s r o θ) =
      volume.real (circularSegment s r o θ) +
        volume.real (convexHull ℝ ({s, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [hunion, hadd]
  linarith

end CircularSegment

end Papers.arxiv_2507_02896
