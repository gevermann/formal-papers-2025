module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Fodor, Florian Grundbacher, "On the
   minimal area of quadrangles circumscribed about planar convex bodies", arXiv:2506.05185,
   https://arxiv.org/abs/2506.05185, DOI: https://doi.org/10.1016/j.disc.2026.115087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05185.Quadrangle

import Mathlib.Analysis.LocallyConvex.Separation
import PaperLib.Geometry.Convex.MinkowskiCaratheodory

/-!
# Minimum-Area Circumscribed Quadrangles and Degenerate Reduction

Existence and degenerate-vertex reduction for minimum-area quadrangles circumscribed about a planar
convex body $K \subset \mathbb{R}^2$ (`arXiv:2506.05185`, Section 2):

* **Minimum-area circumscribed quadrangles**: `IsMinAreaCircumscribedQuadrangle`, affine
  equivariance `isMinAreaCircumscribedQuadrangle_image_affineEquiv_iff`, and compactness-based
  existence `exists_isMinAreaCircumscribedQuadrangle` for every planar convex body.
* **Degenerate-vertex reduction (Section 2, lines 130–136)**: if a minimum-area circumscribed
  quadrangle $Q$ of $K$ is not a proper convex quadrangle, then $Q = K$
  (`eq_of_isMinAreaCircumscribedQuadrangle_not_isProperQuadrangle`).

## Main declarations

* `Papers.arxiv_2506_05185.IsMinAreaCircumscribedQuadrangle`,
  `isMinAreaCircumscribedQuadrangle_def`, `isMinAreaCircumscribedQuadrangle_iff`,
  `IsMinAreaCircumscribedQuadrangle.isQuadrangle`, `IsMinAreaCircumscribedQuadrangle.subset`,
  `IsMinAreaCircumscribedQuadrangle.volumeReal_le`,
  `isMinAreaCircumscribedQuadrangle_image_affineEquiv_iff`.
* `Papers.arxiv_2506_05185.exists_isMinAreaCircumscribedQuadrangle`.
* `Papers.arxiv_2506_05185.eq_of_isMinAreaCircumscribedQuadrangle_not_isProperQuadrangle`.

## Source correspondence

Corresponds to `MinimumAreaCircumscribedQuadrangles.tex`
(`arXiv:2506.05185`), Section 2 (`\label{sec:Ismailescu}`, lines 128–136):
* Existence of a minimum-area circumscribed quadrangle (lines 128–129):
  `exists_isMinAreaCircumscribedQuadrangle`.
* Reduction when $Q$ has fewer than four vertices (lines 130–136):
  `eq_of_isMinAreaCircumscribedQuadrangle_not_isProperQuadrangle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_05185

open MeasureTheory Set Convex Polygon EuclideanGeometry Filter
open scoped ENNReal EuclideanGeometry Pointwise Topology

/-! ### 1. Definition and Affine Equivariance of Minimum-Area Circumscribed Quadrangles -/

/-- A subset `Q` of `EuclideanSpace ℝ (Fin 2)` is a minimum-area circumscribed quadrangle of `K`
if `Q` is a quadrangle containing `K` whose real Lebesgue area is minimal among all quadrangles
containing `K`. -/
def IsMinAreaCircumscribedQuadrangle (K Q : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsQuadrangle Q ∧ K ⊆ Q ∧
  ∀ Q' : Set (EuclideanSpace ℝ (Fin 2)), IsQuadrangle Q' → K ⊆ Q' →
    volume.real Q ≤ volume.real Q'

/-- Definitional unfolding of `IsMinAreaCircumscribedQuadrangle`. -/
theorem isMinAreaCircumscribedQuadrangle_def (K Q : Set (EuclideanSpace ℝ (Fin 2))) :
    IsMinAreaCircumscribedQuadrangle K Q =
      (IsQuadrangle Q ∧ K ⊆ Q ∧
        ∀ Q' : Set (EuclideanSpace ℝ (Fin 2)), IsQuadrangle Q' → K ⊆ Q' →
          volume.real Q ≤ volume.real Q') :=
  rfl

/-- Characterization of `IsMinAreaCircumscribedQuadrangle`. -/
@[simp, grind =]
theorem isMinAreaCircumscribedQuadrangle_iff {K Q : Set (EuclideanSpace ℝ (Fin 2))} :
    IsMinAreaCircumscribedQuadrangle K Q ↔
      IsQuadrangle Q ∧ K ⊆ Q ∧
      ∀ Q' : Set (EuclideanSpace ℝ (Fin 2)), IsQuadrangle Q' → K ⊆ Q' →
        volume.real Q ≤ volume.real Q' :=
  Iff.rfl

/-- A minimum-area circumscribed quadrangle is a quadrangle. -/
theorem IsMinAreaCircumscribedQuadrangle.isQuadrangle
    {K Q : Set (EuclideanSpace ℝ (Fin 2))} (h : IsMinAreaCircumscribedQuadrangle K Q) :
    IsQuadrangle Q :=
  h.1

/-- A minimum-area circumscribed quadrangle contains `K`. -/
theorem IsMinAreaCircumscribedQuadrangle.subset
    {K Q : Set (EuclideanSpace ℝ (Fin 2))} (h : IsMinAreaCircumscribedQuadrangle K Q) :
    K ⊆ Q :=
  h.2.1

/-- A minimum-area circumscribed quadrangle has area at most that of any circumscribing
quadrangle. -/
theorem IsMinAreaCircumscribedQuadrangle.volumeReal_le
    {K Q Q' : Set (EuclideanSpace ℝ (Fin 2))} (h : IsMinAreaCircumscribedQuadrangle K Q)
    (hQ' : IsQuadrangle Q') (hsub : K ⊆ Q') :
    volume.real Q ≤ volume.real Q' :=
  h.2.2 Q' hQ' hsub

/-- Invertible affine equivalences preserve minimum-area circumscribed quadrangles. -/
theorem isMinAreaCircumscribedQuadrangle_image_affineEquiv_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (K Q : Set (EuclideanSpace ℝ (Fin 2))) :
    IsMinAreaCircumscribedQuadrangle (e '' K) (e '' Q) ↔
      IsMinAreaCircumscribedQuadrangle K Q := by
  have hdet_ne : LinearMap.det e.linear.toLinearMap ≠ 0 := by
    intro h0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, e.linear.ker] at h0
    exact h0 rfl
  have hdet_pos : 0 < |LinearMap.det e.linear.toLinearMap| := abs_pos.mpr hdet_ne
  have hsymm_img : ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
      (e.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' (e '' S) = S := by
    intro S; ext x; simp
  constructor
  · rintro ⟨hQ, hsub, hmin⟩
    refine ⟨?_, ?_, fun Q' hQ' hsub' ↦ ?_⟩
    · simpa [hsymm_img] using hQ.image_affineMap e.symm.toAffineMap
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := hsub ⟨x, hx, rfl⟩
      rwa [← e.injective hyx]
    · have hle := hmin (e '' Q') (hQ'.image_affineMap e.toAffineMap) (Set.image_mono hsub')
      rw [volumeReal_image_affineEquiv, volumeReal_image_affineEquiv] at hle
      exact le_of_mul_le_mul_left hle hdet_pos
  · rintro ⟨hQ, hsub, hmin⟩
    refine ⟨hQ.image_affineMap e.toAffineMap, Set.image_mono hsub, fun Q' hQ' hsub' ↦ ?_⟩
    let Q₀ := (e.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' Q'
    have hQ₀ : IsQuadrangle Q₀ := hQ'.image_affineMap e.symm.toAffineMap
    have hsub₀ : K ⊆ Q₀ := fun x hx ↦ ⟨e x, hsub' ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    have heQ₀ : e '' Q₀ = Q' := by
      ext y
      exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    have hle := hmin Q₀ hQ₀ hsub₀
    rw [← heQ₀, volumeReal_image_affineEquiv, volumeReal_image_affineEquiv]
    exact mul_le_mul_of_nonneg_left hle hdet_pos.le

/-! ### 2. Triangle Area and Compactness Helpers -/

section ExistenceHelpers

private lemma plane_ext_mq {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> assumption

private lemma forall_fin_four_mq {p : Fin 4 → Prop} :
    (∀ i : Fin 4, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma isStrictlyPosConvex_four_of_areaForm_pos_mq
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h02 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0))
    (h03 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 3 - poly 0))
    (h10 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 0 - poly 1))
    (h13 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 3 - poly 1))
    (h20 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 0 - poly 2))
    (h21 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 1 - poly 2))
    (h31 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 1 - poly 3))
    (h32 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 2 - poly 3)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := by
  rw [isStrictlyPosConvex_iff]
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | assumption

private lemma isStrictlyPosConvex_three_of_areaForm_pos
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hpos : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := by
  rw [isStrictlyPosConvex_iff]
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  have h1 : stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 0 - poly 1) =
      stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0) := by
    simp only [PiLp.sub_apply, stdPlaneOrientation_areaForm_apply]; ring
  have h2 : stdPlaneOrientation.areaForm (poly 0 - poly 2) (poly 1 - poly 2) =
      stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0) := by
    simp only [PiLp.sub_apply, stdPlaneOrientation_areaForm_apply]; ring
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | exact hpos
    | exact h1.symm ▸ hpos
    | exact h2.symm ▸ hpos

private lemma volumeReal_hull_three_of_areaForm_pos
    {q₀ q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < stdPlaneOrientation.areaForm (q₁ - q₀) (q₂ - q₀)) :
    volume.real (convexHull ℝ {q₀, q₁, q₂}) =
      (1 / 2 : ℝ) * stdPlaneOrientation.areaForm (q₁ - q₀) (q₂ - q₀) := by
  let tri : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := ⟨![q₀, q₁, q₂]⟩
  have htri : tri.IsStrictlyPosConvex stdPlaneOrientation :=
    isStrictlyPosConvex_three_of_areaForm_pos hpos
  have hhull : tri.hull ℝ = convexHull ℝ {q₀, q₁, q₂} := by
    rw [hull_def]
    congr 1
    ext x
    simp only [mem_vertexSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [tri]
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [← hhull, htri.measureReal_hull_eq_signedArea, tri.signedArea_three]
  simp only [tri, vsub_eq_sub]
  change (2 : ℝ)⁻¹ * stdPlaneOrientation.areaForm (q₁ - q₀) (q₂ - q₀) = _
  ring

private lemma volumeReal_lt_of_subset_diff_superset_triangle
    {Q' Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ_comp : IsCompact Q) (hQ'_comp : IsCompact Q')
    (hsub : Q' ⊆ Q) {q₀ q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < stdPlaneOrientation.areaForm (q₁ - q₀) (q₂ - q₀))
    (htri_sub : convexHull ℝ {q₀, q₁, q₂} ⊆ Q)
    (htri_disj : Disjoint (convexHull ℝ {q₀, q₁, q₂}) Q') :
    volume.real Q' < volume.real Q := by
  have hdiff_sub : convexHull ℝ {q₀, q₁, q₂} ⊆ Q \ Q' :=
    Set.subset_sdiff.mpr ⟨htri_sub, htri_disj⟩
  have htri_pos : 0 < volume.real (convexHull ℝ {q₀, q₁, q₂}) := by
    rw [volumeReal_hull_three_of_areaForm_pos hpos]
    positivity
  have hdiff_ne_top : volume (Q \ Q') ≠ ∞ :=
    ne_top_of_le_ne_top hQ_comp.measure_lt_top.ne (measure_mono Set.sdiff_subset)
  have hdiff_le : volume.real (convexHull ℝ {q₀, q₁, q₂}) ≤ volume.real (Q \ Q') :=
    measureReal_mono hdiff_sub hdiff_ne_top
  have hadd : volume.real (Q \ Q') + volume.real Q' = volume.real Q := by
    have hmeas : volume (Q \ Q') + volume Q' = volume Q := by
      have h : volume (Q \ Q') + volume (Q ∩ Q') = volume Q :=
        measure_sdiff_add_inter Q hQ'_comp.measurableSet
      rwa [Set.inter_eq_right.mpr hsub] at h
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add hdiff_ne_top hQ'_comp.measure_lt_top.ne, hmeas]
  linarith

private lemma volumeReal_hull_pair_eq_zero (a b : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ {a, b}) = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ y 0 • (b - a)
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun r x ↦ by simp [mul_smul] }
  have hdet : LinearMap.det L = 0 := by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
    refine ⟨!₂[0, 1], by simp [L], fun h ↦ ?_⟩
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp at h1
  have hsub : convexHull ℝ {a, b} ⊆ a +ᵥ (L '' Set.univ) := by
    refine convexHull_min ?_ ((convex_univ.linear_image L).vadd a)
    rintro _ (rfl | rfl)
    · exact ⟨L 0, ⟨0, Set.mem_univ _, rfl⟩, by simp [L, vadd_eq_add]⟩
    · exact ⟨L !₂[1, 0], ⟨!₂[1, 0], Set.mem_univ _, rfl⟩, by simp [L, vadd_eq_add]⟩
  have hvol0 : volume (a +ᵥ (L '' Set.univ)) = 0 := by
    rw [measure_vadd, Measure.addHaar_image_linearMap, hdet, abs_zero, ENNReal.ofReal_zero,
      zero_mul]
  have hvol_hull : volume (convexHull ℝ {a, b}) = 0 :=
    le_antisymm ((measure_mono hsub).trans (le_of_eq hvol0)) zero_le
  rw [measureReal_def, hvol_hull, ENNReal.toReal_zero]

private lemma exists_closedBall_subset_of_isConvexBody
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ ∧ Metric.closedBall x₀ ρ ⊆ K := by
  obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  refine ⟨x₀, r / 2, half_pos hr_pos, ?_⟩
  exact (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans (hr_sub.trans interior_subset)

private lemma vertex_dist_le_of_closedBall_subset_hull
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall x₀ ρ ⊆ poly.hull ℝ) (i : Fin 4) :
    ‖poly i - x₀‖ ≤ max ρ (2 * volume.real (poly.hull ℝ) / ρ) := by
  set v := poly i - x₀
  rcases le_or_gt ‖v‖ ρ with hle | hgt
  · exact hle.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hv_pos : 0 < ‖v‖ := hρ.trans hgt
    have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    let u : EuclideanSpace ℝ (Fin 2) := !₂[v 1 / ‖v‖, -v 0 / ‖v‖]
    have hu_norm : ‖u‖ = 1 := by
      have hu_sq : ‖u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        field_simp [hv_pos.ne']
        linarith
      nlinarith [norm_nonneg u]
    let q₀ : EuclideanSpace ℝ (Fin 2) := x₀ - (ρ / 2) • u
    let q₁ : EuclideanSpace ℝ (Fin 2) := x₀ + (ρ / 2) • u
    let q₂ : EuclideanSpace ℝ (Fin 2) := poly i
    have hq₀ : q₀ ∈ poly.hull ℝ := by
      apply hball
      rw [Metric.mem_closedBall, dist_eq_norm, show q₀ - x₀ = -(ρ / 2) • u by dsimp [q₀]; module,
        norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hρ)]
      linarith
    have hq₁ : q₁ ∈ poly.hull ℝ := by
      apply hball
      rw [Metric.mem_closedBall, dist_eq_norm, show q₁ - x₀ = (ρ / 2) • u by dsimp [q₁]; module,
        norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
      linarith
    have htri_sub : convexHull ℝ {q₀, q₁, q₂} ⊆ poly.hull ℝ := by
      refine convexHull_min ?_ (poly.convex_hull ℝ)
      rintro _ (rfl | rfl | rfl)
      exacts [hq₀, hq₁, poly.apply_mem_hull ℝ i]
    have harea_eq : stdPlaneOrientation.areaForm (q₁ - q₀) (q₂ - q₀) = ρ * ‖v‖ := by
      have h10 : q₁ - q₀ = ρ • u := by dsimp [q₁, q₀]; module
      have h20 : q₂ - q₀ = v + (ρ / 2) • u := by dsimp [q₂, q₀, v]; module
      rw [h10, h20]
      simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcalc : (ρ * (v 1 / ‖v‖)) * (v 1 + ρ / 2 * (-v 0 / ‖v‖)) -
          (ρ * (-v 0 / ‖v‖)) * (v 0 + ρ / 2 * (v 1 / ‖v‖)) =
          ρ * (v 0 ^ 2 + v 1 ^ 2) / ‖v‖ := by
        field_simp [hv_pos.ne']
        ring
      rw [hcalc, ← hv_sq]
      field_simp [hv_pos.ne']
    have hpos : 0 < stdPlaneOrientation.areaForm (q₁ - q₀) (q₂ - q₀) := by
      rw [harea_eq]; positivity
    have hmono : volume.real (convexHull ℝ {q₀, q₁, q₂}) ≤ volume.real (poly.hull ℝ) :=
      measureReal_mono htri_sub poly.isCompact_hull.measure_lt_top.ne
    rw [volumeReal_hull_three_of_areaForm_pos hpos, harea_eq] at hmono
    rw [le_div_iff₀ hρ]
    linarith

private lemma mem_convexHull_of_tendsto_vertices
    {polySeq : ℕ → Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {polyInf : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (htend : ∀ i : Fin 4, Tendsto (fun k ↦ polySeq k i) atTop (𝓝 (polyInf i)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ∀ k : ℕ, x ∈ (polySeq k).hull ℝ) :
    x ∈ polyInf.hull ℝ := by
  classical
  have hw_ex : ∀ k : ℕ, ∃ w : Fin 4 → ℝ,
      (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin 4, w i = 1 ∧
        ∑ i : Fin 4, w i • polySeq k i = x := by
    intro k
    have hxk := hx k
    rw [hull_def, vertexSet_def, convexHull_range_eq_exists_affineCombination] at hxk
    obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hxk
    let w' : Fin 4 → ℝ := fun i ↦ if i ∈ s then w i else 0
    have hw'_nn : ∀ i, 0 ≤ w' i := fun i ↦ by
      dsimp [w']; split_ifs with hi; exacts [hw_nn i hi, le_rfl]
    have hw'_sum : ∑ i : Fin 4, w' i = 1 := by
      calc ∑ i : Fin 4, w' i
          = ∑ i ∈ s, w' i :=
            (Finset.sum_subset (Finset.subset_univ s) (fun i _ his ↦ by simp [w', his])).symm
        _ = ∑ i ∈ s, w i := Finset.sum_congr rfl fun i hi ↦ by simp [w', hi]
        _ = 1 := hw_sum
    refine ⟨w', fun i ↦ ⟨hw'_nn i, ?_⟩, hw'_sum, ?_⟩
    · calc w' i ≤ ∑ j : Fin 4, w' j :=
            Finset.single_le_sum (fun j _ ↦ hw'_nn j) (Finset.mem_univ i)
        _ = 1 := hw'_sum
    · rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
      exact (Finset.sum_subset (Finset.subset_univ s)
          fun i _ his ↦ by simp [w', his]).symm.trans
        (Finset.sum_congr rfl fun i hi ↦ by simp [w', hi])
  choose w hw_mem hw_sum hw_comb using hw_ex
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin 4 ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨wInf, hwInf_mem, ψ, hψ_mono, hψ_tend⟩ :=
    hcomp.tendsto_subseq (x := fun k i ↦ w k i) fun k i _ ↦ hw_mem k i
  have hwInf_tend : ∀ i : Fin 4, Tendsto (fun j ↦ w (ψ j) i) atTop (𝓝 (wInf i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp hψ_tend
  have hwInf_sum : ∑ i : Fin 4, wInf i = 1 := by
    have hlim : Tendsto (fun j ↦ w (ψ j) 0 + w (ψ j) 1 + w (ψ j) 2 + w (ψ j) 3) atTop
        (𝓝 (wInf 0 + wInf 1 + wInf 2 + wInf 3)) :=
      (((hwInf_tend 0).add (hwInf_tend 1)).add (hwInf_tend 2)).add (hwInf_tend 3)
    have hconst : ∀ j, w (ψ j) 0 + w (ψ j) 1 + w (ψ j) 2 + w (ψ j) 3 = 1 := fun j ↦ by
      simpa [Fin.sum_univ_four] using hw_sum (ψ j)
    simp only [hconst] at hlim
    simpa [Fin.sum_univ_four] using tendsto_nhds_unique hlim tendsto_const_nhds
  have hwInf_comb : ∑ i : Fin 4, wInf i • polyInf i = x := by
    have hterm : ∀ i : Fin 4,
        Tendsto (fun j ↦ w (ψ j) i • polySeq (ψ j) i) atTop (𝓝 (wInf i • polyInf i)) := fun i ↦
      (hwInf_tend i).smul ((htend i).comp hψ_mono.tendsto_atTop)
    have hlim : Tendsto (fun j ↦ w (ψ j) 0 • polySeq (ψ j) 0 + w (ψ j) 1 • polySeq (ψ j) 1 +
          w (ψ j) 2 • polySeq (ψ j) 2 + w (ψ j) 3 • polySeq (ψ j) 3) atTop
        (𝓝 (wInf 0 • polyInf 0 + wInf 1 • polyInf 1 + wInf 2 • polyInf 2 + wInf 3 • polyInf 3)) :=
      (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
    have hconst : ∀ j, w (ψ j) 0 • polySeq (ψ j) 0 + w (ψ j) 1 • polySeq (ψ j) 1 +
          w (ψ j) 2 • polySeq (ψ j) 2 + w (ψ j) 3 • polySeq (ψ j) 3 = x := fun j ↦ by
      simpa [Fin.sum_univ_four] using hw_comb (ψ j)
    simp only [hconst] at hlim
    simpa [Fin.sum_univ_four] using tendsto_nhds_unique hlim tendsto_const_nhds
  rw [hull_def, vertexSet_def, convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, wInf, fun i _ ↦ (hwInf_mem i trivial).1, hwInf_sum, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hwInf_sum]
  exact hwInf_comb

end ExistenceHelpers

/-- **Existence of a minimum-area circumscribed quadrangle (`Section 2`, lines 128–129)**:
for every planar convex body $K \subset \mathbb{R}^2$, there exists a quadrangle
$Q \subset \mathbb{R}^2$ containing $K$ whose real Lebesgue area is minimal among all quadrangles
containing $K$. -/
theorem exists_isMinAreaCircumscribedQuadrangle
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)), IsMinAreaCircumscribedQuadrangle K Q := by
  obtain ⟨x₀, ρ, hρ, hball⟩ := exists_closedBall_subset_of_isConvexBody hK
  obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall x₀
  let R₀ : ℝ := max r₀ 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_box : K ⊆ x₀ +ᵥ (R₀ • lInfBall) := by
    intro x hx
    refine ⟨x - x₀, (mem_smul_lInfBall_iff hR₀).mpr ?_, by simp [vadd_eq_add]⟩
    have hdist : ‖x - x₀‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hr₀ hx
    rw [lInfNorm_le_iff]
    exact ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - x₀) 0).trans
        (hdist.trans (le_max_left _ _)),
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - x₀) 1).trans
        (hdist.trans (le_max_left _ _))⟩
  have hQ₀ : IsQuadrangle (x₀ +ᵥ (R₀ • lInfBall)) :=
    (isProperQuadrangle_lInfBall.isQuadrangle.smul R₀).vadd x₀
  let S : Set ℝ := {a : ℝ | ∃ Q, IsQuadrangle Q ∧ K ⊆ Q ∧ volume.real Q = a}
  have hS_ne : S.Nonempty := ⟨volume.real (x₀ +ᵥ (R₀ • lInfBall)), _, hQ₀, hK_box, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact measureReal_nonneg⟩
  set m := sInf S
  have hm_nonneg : 0 ≤ m := le_csInf hS_ne (by rintro _ ⟨_, _, _, rfl⟩; exact measureReal_nonneg)
  have hseq_ex : ∀ n : ℕ, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      K ⊆ poly.hull ℝ ∧ volume.real (poly.hull ℝ) ≤ m + 1 / (n + 1 : ℝ) := by
    intro n
    have hlt : m < m + 1 / (n + 1 : ℝ) := by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    obtain ⟨a, ⟨Q, ⟨poly, rfl⟩, hsub, rfl⟩, ha_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨poly, hsub, ha_lt.le⟩
  choose polySeq hpoly_sub hpoly_vol using hseq_ex
  let R : ℝ := max ρ (2 * (m + 1) / ρ)
  have hvert_mem : ∀ n : ℕ, ∀ i : Fin 4, polySeq n i ∈ Metric.closedBall x₀ R := by
    intro n i
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖polySeq n i - x₀‖ ≤ max ρ (2 * volume.real ((polySeq n).hull ℝ) / ρ) :=
      vertex_dist_le_of_closedBall_subset_hull hρ (hball.trans (hpoly_sub n)) i
    have h2 : volume.real ((polySeq n).hull ℝ) ≤ m + 1 := by
      have : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [hpoly_vol n]
    exact h1.trans (max_le_max_left ρ (div_le_div_of_nonneg_right (by linarith) hρ.le))
  have hcomp_pi : IsCompact (Set.pi Set.univ fun _ : Fin 4 ↦ Metric.closedBall x₀ R) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall x₀ R
  obtain ⟨vInf, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp_pi.tendsto_subseq (x := fun n i ↦ polySeq n i) fun n i _ ↦ hvert_mem n i
  let polyInf : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨vInf⟩
  have htend : ∀ i : Fin 4, Tendsto (fun k ↦ polySeq (φ k) i) atTop (𝓝 (polyInf i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp hφ_tend
  have hsubInf : K ⊆ polyInf.hull ℝ :=
    fun _ hx ↦ mem_convexHull_of_tendsto_vertices htend fun k ↦ hpoly_sub (φ k) hx
  have hvol_le_eps : ∀ ε : ℝ, 0 < ε → volume.real (polyInf.hull ℝ) ≤ (1 + ε) ^ 2 * m := by
    intro ε hε
    have heps_rho : 0 < ε * ρ := mul_pos hε hρ
    have hev : ∀ᶠ k in atTop, ∀ i : Fin 4, ‖polyInf i - polySeq (φ k) i‖ ≤ ε * ρ := by
      rw [eventually_all]
      intro i
      have hdist : Tendsto (fun k ↦ dist (polyInf i) (polySeq (φ k) i)) atTop (𝓝 0) :=
        (tendsto_iff_dist_tendsto_zero.mp (htend i)).congr fun k ↦ dist_comm _ _
      filter_upwards [(tendsto_order.mp hdist).2 (ε * ρ) heps_rho] with k hk
      rw [dist_eq_norm] at hk
      exact hk.le
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hev
    have hupper : ∀ k : ℕ, volume.real (polyInf.hull ℝ) ≤
        (1 + ε) ^ 2 * (m + 1 / (φ (k + k₀) + 1 : ℝ)) := by
      intro k
      have hclose := hk₀ (k + k₀) (Nat.le_add_left k₀ k)
      let Qk := (polySeq (φ (k + k₀))).hull ℝ
      have hQk_sub : polyInf.hull ℝ ⊆ x₀ +ᵥ ((1 + ε) • (-x₀ +ᵥ Qk)) := by
        rw [hull_def]
        refine convexHull_min ?_ (((convex_convexHull ℝ _).vadd (-x₀)).smul (1 + ε) |>.vadd x₀)
        rintro _ ⟨i, rfl⟩
        let yi : EuclideanSpace ℝ (Fin 2) := x₀ + ε⁻¹ • (polyInf i - polySeq (φ (k + k₀)) i)
        have hyi_mem : yi ∈ Qk := by
          apply hball.trans (hpoly_sub (φ (k + k₀)))
          rw [Metric.mem_closedBall, dist_eq_norm,
            show yi - x₀ = ε⁻¹ • (polyInf i - polySeq (φ (k + k₀)) i) by dsimp [yi]; module,
            norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), inv_mul_le_iff₀ hε]
          exact hclose i
        let zi : EuclideanSpace ℝ (Fin 2) :=
          (1 + ε)⁻¹ • polySeq (φ (k + k₀)) i + (ε * (1 + ε)⁻¹) • yi
        have h1e : 0 < 1 + ε := by linarith
        have hzi_mem : zi ∈ Qk :=
          (polySeq (φ (k + k₀))).convex_hull ℝ ((polySeq (φ (k + k₀))).apply_mem_hull ℝ i) hyi_mem
            (by positivity) (by positivity) (by field_simp [h1e.ne'])
        refine ⟨(1 + ε) • (-x₀ +ᵥ zi), ⟨-x₀ +ᵥ zi, ⟨zi, hzi_mem, rfl⟩, rfl⟩, ?_⟩
        simp only [vadd_eq_add, zi, yi]
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
        field_simp [h1e.ne']
        ring
      have hQk_vol : volume.real Qk ≤ m + 1 / (φ (k + k₀) + 1 : ℝ) := hpoly_vol (φ (k + k₀))
      have hmono := measureReal_mono hQk_sub
        ((((polySeq (φ (k + k₀))).isCompact_hull.vadd (-x₀)).smul (1 + ε) |>.vadd x₀).measure_lt_top
          (μ := volume)).ne
      have hvol_smul : volume.real ((1 + ε) • (-x₀ +ᵥ Qk)) = (1 + ε) ^ 2 * volume.real Qk := by
        rw [measureReal_def, Measure.addHaar_smul, finrank_euclideanSpace_fin,
          abs_of_nonneg (sq_nonneg (1 + ε)), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (sq_nonneg _), ← measureReal_def, volumeReal_vadd, mul_comm]
      rw [volumeReal_vadd, hvol_smul] at hmono
      nlinarith [sq_pos_of_pos (by linarith : 0 < 1 + ε)]
    have hshift : Tendsto (fun k : ℕ ↦ φ (k + k₀) + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat k₀))
    have htend_rhs : Tendsto (fun k : ℕ ↦ (1 + ε) ^ 2 * (m + 1 / (φ (k + k₀) + 1 : ℝ))) atTop
        (𝓝 ((1 + ε) ^ 2 * (m + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add
        ((tendsto_one_div_atTop_nhds_zero_nat.comp
          (tendsto_natCast_atTop_atTop.comp hshift)).congr fun k ↦ by simp))
    rw [add_zero] at htend_rhs
    exact ge_of_tendsto' htend_rhs hupper
  have hvol_le : volume.real (polyInf.hull ℝ) ≤ m := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := min 1 (δ / (3 * (m + 1)))
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_bound : ε * (3 * (m + 1)) ≤ δ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hsq1 : (1 + ε) ^ 2 * m = m + ε * ((2 + ε) * m) := by ring
    have hsq2 : (2 + ε) * m ≤ 3 * (m + 1) := by nlinarith
    have hsq : (1 + ε) ^ 2 * m ≤ m + ε * (3 * (m + 1)) := by nlinarith
    linarith [hvol_le_eps ε hε_pos]
  refine ⟨polyInf.hull ℝ, ⟨polyInf, rfl⟩, hsubInf, fun Q' hQ' hsub' ↦ ?_⟩
  exact hvol_le.trans (csInf_le hS_bdd ⟨Q', hQ', hsub', rfl⟩)

/-! ### 3. Degenerate-Vertex Reduction -/

section DegenerateReductionHelpers

private lemma mem_convexHull_triple_mq {a b c x : EuclideanSpace ℝ (Fin 2)} {w₀ w₁ w₂ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hx : w₀ • a + w₁ • b + w₂ • c = x) :
    x ∈ convexHull ℝ {a, b, c} := by
  have hmem := (convex_convexHull ℝ {a, b, c}).sum_mem (t := (Finset.univ : Finset (Fin 3)))
    (w := ![w₀, w₁, w₂]) (z := ![a, b, c])
    (fun i _ ↦ by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_three, hsum])
    (fun i _ ↦ by
      fin_cases i
      · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  rw [Fin.sum_univ_three] at hmem
  dsimp at hmem
  rwa [hx] at hmem

private lemma mem_convexHull_quad_mq {a b c d x : EuclideanSpace ℝ (Fin 2)} {w₀ w₁ w₂ w₃ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1)
    (hx : w₀ • a + w₁ • b + w₂ • c + w₃ • d = x) :
    x ∈ convexHull ℝ {a, b, c, d} := by
  have hmem := (convex_convexHull ℝ {a, b, c, d}).sum_mem (t := (Finset.univ : Finset (Fin 4)))
    (w := ![w₀, w₁, w₂, w₃]) (z := ![a, b, c, d])
    (fun i _ ↦ by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_four, hsum])
    (fun i _ ↦ by
      fin_cases i
      · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · exact subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
  rw [Fin.sum_univ_four] at hmem
  dsimp at hmem
  rwa [hx] at hmem

private lemma hull_four_eq_convexHull_set (a b c d : EuclideanSpace ℝ (Fin 2)) :
    (⟨![a, b, c, d]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).hull ℝ =
      convexHull ℝ {a, b, c, d} := by
  rw [hull_def]
  congr 1
  ext x
  simp only [mem_vertexSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

private lemma exists_conv_triple_of_mem_convexHull_triple {a b c x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ {a, b, c}) :
    ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      w₀ • a + w₁ • b + w₂ • c = x := by
  classical
  let tri : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := ⟨![a, b, c]⟩
  have htri : convexHull ℝ {a, b, c} = tri.hull ℝ := by
    rw [hull_def]
    congr 1
    ext y
    simp only [mem_vertexSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [tri]
  rw [htri, hull_def, vertexSet_def, convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hx
  let w' : Fin 3 → ℝ := fun i ↦ if i ∈ s then w i else 0
  have hw'_nn : ∀ i, 0 ≤ w' i := fun i ↦ by
    dsimp [w']; split_ifs with hi; exacts [hw_nn i hi, le_rfl]
  have hw'_sum : ∑ i : Fin 3, w' i = 1 := by
    calc ∑ i : Fin 3, w' i
        = ∑ i ∈ s, w' i :=
          (Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ by simp [w', his]).symm
      _ = ∑ i ∈ s, w i := Finset.sum_congr rfl fun i hi ↦ by simp [w', hi]
      _ = 1 := hw_sum
  have hw'_comb : ∑ i : Fin 3, w' i • tri i = x := by
    rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    exact (Finset.sum_subset (Finset.subset_univ s)
        fun i _ his ↦ by simp [w', his]).symm.trans
      (Finset.sum_congr rfl fun i hi ↦ by simp [w', hi])
  refine ⟨w' 0, w' 1, w' 2, hw'_nn 0, hw'_nn 1, hw'_nn 2, ?_, ?_⟩
  · simpa [Fin.sum_univ_three] using hw'_sum
  · simpa [Fin.sum_univ_three, tri] using hw'_comb

private lemma exists_conv_quad_of_mem_convexHull_quad {a b c d x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ {a, b, c, d}) :
    ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
      w₀ • a + w₁ • b + w₂ • c + w₃ • d = x := by
  classical
  let quad : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![a, b, c, d]⟩
  rw [← hull_four_eq_convexHull_set, hull_def, vertexSet_def,
    convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hx
  let w' : Fin 4 → ℝ := fun i ↦ if i ∈ s then w i else 0
  have hw'_nn : ∀ i, 0 ≤ w' i := fun i ↦ by
    dsimp [w']; split_ifs with hi; exacts [hw_nn i hi, le_rfl]
  have hw'_sum : ∑ i : Fin 4, w' i = 1 := by
    calc ∑ i : Fin 4, w' i
        = ∑ i ∈ s, w' i :=
          (Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ by simp [w', his]).symm
      _ = ∑ i ∈ s, w i := Finset.sum_congr rfl fun i hi ↦ by simp [w', hi]
      _ = 1 := hw_sum
  have hw'_comb : ∑ i : Fin 4, w' i • quad i = x := by
    rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    exact (Finset.sum_subset (Finset.subset_univ s)
        fun i _ his ↦ by simp [w', his]).symm.trans
      (Finset.sum_congr rfl fun i hi ↦ by simp [w', hi, quad])
  refine ⟨w' 0, w' 1, w' 2, w' 3, hw'_nn 0, hw'_nn 1, hw'_nn 2, hw'_nn 3, ?_, ?_⟩
  · simpa [Fin.sum_univ_four] using hw'_sum
  · simpa [Fin.sum_univ_four, quad] using hw'_comb

private lemma volumeReal_hull_triple_eq_zero_of_areaForm_eq_zero
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (hd : stdPlaneOrientation.areaForm (b - a) (c - a) = 0) :
    volume.real (convexHull ℝ {a, b, c}) = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ y 0 • (b - a) + y 1 • (c - a)
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; module
      map_smul' := fun r x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hd0 : (b - a) 0 * (c - a) 1 - (b - a) 1 * (c - a) 0 = 0 := by
    rw [stdPlaneOrientation_areaForm_apply] at hd
    exact hd
  have hdet : LinearMap.det L = 0 := by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[-(c - a) 0, (b - a) 0]
    let w : EuclideanSpace ℝ (Fin 2) := !₂[-(c - a) 1, (b - a) 1]
    have hv_ker : v ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      refine plane_ext_mq ?_ ?_
      · simp only [L, v, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · simp only [L, v, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
    have hw_ker : w ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      refine plane_ext_mq ?_ ?_
      · simp only [L, w, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      · simp only [L, w, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    by_cases hv0 : v = 0
    · by_cases hw0 : w = 0
      · refine ⟨!₂[1, 0], ?_, ?_⟩
        · have hv1 : (b - a) 0 = 0 := by
            have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hv0
            simpa [v] using this
          have hw1 : (b - a) 1 = 0 := by
            have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hw0
            simpa [w] using this
          rw [LinearMap.mem_ker]
          refine plane_ext_mq ?_ ?_ <;>
            simp [L, hv1, hw1]
        · intro h0
          have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
          simp at this
      · exact ⟨w, hw_ker, hw0⟩
    · exact ⟨v, hv_ker, hv0⟩
  have hsub : convexHull ℝ {a, b, c} ⊆ a +ᵥ (L '' Set.univ) := by
    refine convexHull_min ?_ ((convex_univ.linear_image L).vadd a)
    rintro _ (rfl | rfl | rfl)
    · exact ⟨L 0, ⟨0, Set.mem_univ _, rfl⟩, by simp [L, vadd_eq_add]⟩
    · exact ⟨L !₂[1, 0], ⟨!₂[1, 0], Set.mem_univ _, rfl⟩, by simp [L, vadd_eq_add]⟩
    · exact ⟨L !₂[0, 1], ⟨!₂[0, 1], Set.mem_univ _, rfl⟩, by simp [L, vadd_eq_add]⟩
  have hvol0 : volume (a +ᵥ (L '' Set.univ)) = 0 := by
    rw [measure_vadd, Measure.addHaar_image_linearMap, hdet, abs_zero, ENNReal.ofReal_zero,
      zero_mul]
  have hvol_hull : volume (convexHull ℝ {a, b, c}) = 0 :=
    le_antisymm ((measure_mono hsub).trans (le_of_eq hvol0)) zero_le
  rw [measureReal_def, hvol_hull, ENNReal.toReal_zero]

private lemma exists_smaller_quadrangle_of_triangle_halfspace_le
    {K Q : Set (EuclideanSpace ℝ (Fin 2))} {a b c : EuclideanSpace ℝ (Fin 2)}
    (hQ_eq : Q = convexHull ℝ {a, b, c}) (hKQ : K ⊆ Q)
    (hd : stdPlaneOrientation.areaForm (b - a) (c - a) ≠ 0)
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (u : ℝ)
    (hfK : ∀ x ∈ K, f x < u) (hfa : u < f a) (hfc : f c ≤ u) :
    ∃ Q' : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q' ∧ K ⊆ Q' ∧ volume.real Q' < volume.real Q := by
  have hQ_comp : IsCompact Q := by
    rw [hQ_eq]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
  have hQ_conv : Convex ℝ Q := hQ_eq ▸ convex_convexHull ℝ _
  have hH_conv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | f x ≤ u} := by
    intro x hx y hy r s hr hs hrs
    change f (r • x + s • y) ≤ u
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : r * f x ≤ r * u := mul_le_mul_of_nonneg_left (show f x ≤ u from hx) hr
    have h2 : s * f y ≤ s * u := mul_le_mul_of_nonneg_left (show f y ≤ u from hy) hs
    linarith [show (r + s) * u = u by rw [hrs, one_mul]]
  have hgt_conv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | u < f x} := by
    intro x hx y hy r s hr hs hrs
    change u < f (r • x + s • y)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : r * u ≤ r * f x := mul_le_mul_of_nonneg_left (le_of_lt hx) hr
    have h2 : s * u ≤ s * f y := mul_le_mul_of_nonneg_left (le_of_lt hy) hs
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp only [zero_add] at hrs; subst hrs; simpa using hy
    · have h1' : r * u < r * f x := mul_lt_mul_of_pos_left hx hr_pos
      linarith [show (r + s) * u = u by rw [hrs, one_mul]]
  rcases le_or_gt (f b) u with hfb | hfb
  · have hfab : 0 < f a - f b := by linarith
    have hfac : 0 < f a - f c := by linarith
    have hfau : 0 < f a - u := by linarith
    let tb : ℝ := (f a - u) / (f a - f b)
    let tc : ℝ := (f a - u) / (f a - f c)
    have htb_pos : 0 < tb := div_pos hfau hfab
    have htc_pos : 0 < tc := div_pos hfau hfac
    have htb_le1 : tb ≤ 1 := (div_le_one hfab).mpr (by linarith)
    have htc_le1 : tc ≤ 1 := (div_le_one hfac).mpr (by linarith)
    let pb : EuclideanSpace ℝ (Fin 2) := (1 - tb) • a + tb • b
    let pc : EuclideanSpace ℝ (Fin 2) := (1 - tc) • a + tc • c
    have hpb_Q : pb ∈ Q := hQ_eq ▸
      mem_convexHull_triple_mq (w₀ := 1 - tb) (w₁ := tb) (w₂ := 0)
        (by linarith) htb_pos.le le_rfl (by ring) (by dsimp [pb]; module)
    have hpc_Q : pc ∈ Q := hQ_eq ▸
      mem_convexHull_triple_mq (w₀ := 1 - tc) (w₁ := 0) (w₂ := tc)
        (by linarith) le_rfl htc_pos.le (by ring) (by dsimp [pc]; module)
    have hfpb : f pb = u := by
      dsimp [pb]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [tb]; field_simp [hfab.ne']; ring
    have hfpc : f pc = u := by
      dsimp [pc]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [tc]; field_simp [hfac.ne']; ring
    let poly' : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![b, c, pc, pb]⟩
    let Q' : Set (EuclideanSpace ℝ (Fin 2)) := poly'.hull ℝ
    have hQ'_hull : Q' = convexHull ℝ {b, c, pc, pb} := hull_four_eq_convexHull_set _ _ _ _
    have hQ'_sub_Q : Q' ⊆ Q := by
      rw [hQ'_hull]
      refine convexHull_min ?_ hQ_conv
      rintro _ (rfl | rfl | rfl | rfl)
      · exact hQ_eq ▸ subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact hQ_eq ▸ subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      · exact hpc_Q
      · exact hpb_Q
    have hQ'_sub_H : Q' ⊆ {x | f x ≤ u} := by
      rw [hQ'_hull]
      refine convexHull_min ?_ hH_conv
      rintro _ (rfl | rfl | rfl | rfl)
      exacts [hfb, hfc, le_of_eq hfpc, le_of_eq hfpb]
    have hK_sub_Q' : K ⊆ Q' := by
      intro x hxK
      have hxQ : x ∈ convexHull ℝ {a, b, c} := hQ_eq ▸ hKQ hxK
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ :=
        exists_conv_triple_of_mem_convexHull_triple hxQ
      rw [hQ'_hull]
      rcases eq_or_lt_of_le hw₀ with hw₀_zero | hw₀_pos
      · rw [← hw₀_zero, zero_smul, zero_add]
        exact mem_convexHull_quad_mq hw₁ hw₂ le_rfl le_rfl (by linarith) (by module)
      · have hfx_le : f (w₀ • a + w₁ • b + w₂ • c) ≤ u := le_of_lt (hfK _ hxK)
        rw [map_add, map_add, map_smul, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul] at hfx_le
        have hlin_f : w₀ * f a + w₁ * f b + w₂ * f c =
            f a - w₁ * (f a - f b) - w₂ * (f a - f c) := by
          linear_combination f a * hsum
        rw [hlin_f] at hfx_le
        have h1_le : 1 ≤ w₁ / tb + w₂ / tc := by
          dsimp [tb, tc]
          rw [div_div_eq_mul_div, div_div_eq_mul_div, ← add_div, one_le_div hfau]
          linarith
        let D : ℝ := (w₁ / tb) * (1 - tb) + (w₂ / tc) * (1 - tc)
        have hD_ge : w₀ ≤ D := by
          have hD_eq : D = (w₁ / tb + w₂ / tc) - (w₁ + w₂) := by
            dsimp [D]; field_simp [htb_pos.ne', htc_pos.ne']; ring
          linarith
        have hD_pos : 0 < D := lt_of_lt_of_le hw₀_pos hD_ge
        let lam : ℝ := w₀ / D
        have hlam_pos : 0 < lam := div_pos hw₀_pos hD_pos
        have hlam_le1 : lam ≤ 1 := (div_le_one hD_pos).mpr hD_ge
        let αb : ℝ := lam * (w₁ / tb)
        let αc : ℝ := lam * (w₂ / tc)
        let βb : ℝ := w₁ - αb * tb
        let βc : ℝ := w₂ - αc * tc
        have hβb_nn : 0 ≤ βb := by
          have : αb * tb = lam * w₁ := by dsimp [αb]; field_simp [htb_pos.ne']
          dsimp [βb]; rw [this]; nlinarith
        have hβc_nn : 0 ≤ βc := by
          have : αc * tc = lam * w₂ := by dsimp [αc]; field_simp [htc_pos.ne']
          dsimp [βc]; rw [this]; nlinarith
        have hα_w0 : αb * (1 - tb) + αc * (1 - tc) = w₀ := by
          have : αb * (1 - tb) + αc * (1 - tc) = lam * D := by dsimp [αb, αc, D]; ring
          rw [this]; dsimp [lam]; field_simp [hD_pos.ne']
        have hweights : βb + βc + αc + αb = 1 := by
          dsimp [βb, βc]; linarith
        refine mem_convexHull_quad_mq hβb_nn hβc_nn (by positivity) (by positivity) hweights ?_
        have hβb_tb : βb + αb * tb = w₁ := by dsimp [βb]; ring
        have hβc_tc : βc + αc * tc = w₂ := by dsimp [βc]; ring
        calc βb • b + βc • c + αc • pc + αb • pb
            = (αb * (1 - tb) + αc * (1 - tc)) • a +
                (βb + αb * tb) • b + (βc + αc * tc) • c := by
              dsimp [pb, pc]; module
          _ = w₀ • a + w₁ • b + w₂ • c := by rw [hα_w0, hβb_tb, hβc_tc]
    let q₁ : EuclideanSpace ℝ (Fin 2) := midpoint ℝ a pb
    let q₂ : EuclideanSpace ℝ (Fin 2) := midpoint ℝ a pc
    have htb2 : tb / 2 ≤ 1 := by linarith
    have htc2 : tc / 2 ≤ 1 := by linarith
    have hq1_eq : q₁ = (1 - tb / 2) • a + (tb / 2) • b := by
      dsimp [q₁]; rw [midpoint_eq_smul_add, invOf_eq_inv]
      dsimp [pb]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hq2_eq : q₂ = (1 - tc / 2) • a + (tc / 2) • c := by
      dsimp [q₂]; rw [midpoint_eq_smul_add, invOf_eq_inv]
      dsimp [pc]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have htri_sub : convexHull ℝ {a, q₁, q₂} ⊆ Q := by
      rw [hQ_eq]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · exact mem_convexHull_triple_mq (w₀ := 1 - tb / 2) (w₁ := tb / 2) (w₂ := 0)
          (by linarith) (by positivity) le_rfl (by ring) (by rw [hq1_eq]; module)
      · exact mem_convexHull_triple_mq (w₀ := 1 - tc / 2) (w₁ := 0) (w₂ := tc / 2)
          (by linarith) le_rfl (by positivity) (by ring) (by rw [hq2_eq]; module)
    have htri_gt : convexHull ℝ {a, q₁, q₂} ⊆ {x | u < f x} := by
      refine convexHull_min ?_ hgt_conv
      rintro _ (rfl | rfl | rfl)
      · exact hfa
      · change u < f (midpoint ℝ a pb)
        rw [midpoint_eq_smul_add, invOf_eq_inv, map_smul, map_add, hfpb, smul_eq_mul]
        linarith
      · change u < f (midpoint ℝ a pc)
        rw [midpoint_eq_smul_add, invOf_eq_inv, map_smul, map_add, hfpc, smul_eq_mul]
        linarith
    have htri_disj : Disjoint (convexHull ℝ {a, q₁, q₂}) Q' :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦
        not_lt_of_ge (show f x ≤ u from hQ'_sub_H hx2) (show u < f x from htri_gt hx1)
    have harea_eq : stdPlaneOrientation.areaForm (q₁ - a) (q₂ - a) =
        (tb / 2) * (tc / 2) * stdPlaneOrientation.areaForm (b - a) (c - a) := by
      have h1 : q₁ - a = (tb / 2) • (b - a) := by rw [hq1_eq]; module
      have h2 : q₂ - a = (tc / 2) • (c - a) := by rw [hq2_eq]; module
      rw [h1, h2]
      simp only [PiLp.smul_apply, smul_eq_mul, stdPlaneOrientation_areaForm_apply]
      ring
    rcases lt_trichotomy 0 (stdPlaneOrientation.areaForm (b - a) (c - a)) with
        hd_pos | hd_zero | hd_neg
    · have hpos : 0 < stdPlaneOrientation.areaForm (q₁ - a) (q₂ - a) := by
        rw [harea_eq]; positivity
      exact ⟨Q', ⟨poly', rfl⟩, hK_sub_Q',
        volumeReal_lt_of_subset_diff_superset_triangle hQ_comp poly'.isCompact_hull hQ'_sub_Q
          hpos htri_sub htri_disj⟩
    · exact (hd hd_zero.symm).elim
    · have hpos : 0 < stdPlaneOrientation.areaForm (q₂ - a) (q₁ - a) := by
        rw [stdPlaneOrientation.areaForm_swap, harea_eq]
        nlinarith [mul_pos (half_pos htb_pos) (half_pos htc_pos)]
      have hswap : ({a, q₂, q₁} : Set (EuclideanSpace ℝ (Fin 2))) = {a, q₁, q₂} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact ⟨Q', ⟨poly', rfl⟩, hK_sub_Q',
        volumeReal_lt_of_subset_diff_superset_triangle hQ_comp poly'.isCompact_hull hQ'_sub_Q
          hpos (hswap ▸ htri_sub) (hswap ▸ htri_disj)⟩
  · have hfac : 0 < f a - f c := by linarith
    have hfbc : 0 < f b - f c := by linarith
    have hfau : 0 < f a - u := by linarith
    have hfbu : 0 < f b - u := by linarith
    let ta : ℝ := (f a - u) / (f a - f c)
    let tb : ℝ := (f b - u) / (f b - f c)
    have hta_pos : 0 < ta := div_pos hfau hfac
    have htb_pos : 0 < tb := div_pos hfbu hfbc
    have hta_le1 : ta ≤ 1 := (div_le_one hfac).mpr (by linarith)
    have htb_le1 : tb ≤ 1 := (div_le_one hfbc).mpr (by linarith)
    let pac : EuclideanSpace ℝ (Fin 2) := (1 - ta) • a + ta • c
    let pbc : EuclideanSpace ℝ (Fin 2) := (1 - tb) • b + tb • c
    have hpac_Q : pac ∈ Q := hQ_eq ▸
      mem_convexHull_triple_mq (w₀ := 1 - ta) (w₁ := 0) (w₂ := ta)
        (by linarith) le_rfl hta_pos.le (by ring) (by dsimp [pac]; module)
    have hpbc_Q : pbc ∈ Q := hQ_eq ▸
      mem_convexHull_triple_mq (w₀ := 0) (w₁ := 1 - tb) (w₂ := tb)
        le_rfl (by linarith) htb_pos.le (by ring) (by dsimp [pbc]; module)
    have hfpac : f pac = u := by
      dsimp [pac]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [ta]; field_simp [hfac.ne']; ring
    have hfpbc : f pbc = u := by
      dsimp [pbc]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [tb]; field_simp [hfbc.ne']; ring
    let poly' : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![c, pbc, pac, pac]⟩
    let Q' : Set (EuclideanSpace ℝ (Fin 2)) := poly'.hull ℝ
    have hQ'_hull : Q' = convexHull ℝ {c, pbc, pac, pac} := hull_four_eq_convexHull_set _ _ _ _
    have hQ'_sub_Q : Q' ⊆ Q := by
      rw [hQ'_hull]
      refine convexHull_min ?_ hQ_conv
      rintro _ (rfl | rfl | rfl | rfl)
      · exact hQ_eq ▸ subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      · exact hpbc_Q
      · exact hpac_Q
      · exact hpac_Q
    have hQ'_sub_H : Q' ⊆ {x | f x ≤ u} := by
      rw [hQ'_hull]
      refine convexHull_min ?_ hH_conv
      rintro _ (rfl | rfl | rfl | rfl)
      exacts [hfc, le_of_eq hfpbc, le_of_eq hfpac, le_of_eq hfpac]
    have hK_sub_Q' : K ⊆ Q' := by
      intro x hxK
      have hxQ : x ∈ convexHull ℝ {a, b, c} := hQ_eq ▸ hKQ hxK
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ :=
        exists_conv_triple_of_mem_convexHull_triple hxQ
      rw [hQ'_hull]
      have hfx_le : f (w₀ • a + w₁ • b + w₂ • c) ≤ u := le_of_lt (hfK _ hxK)
      rw [map_add, map_add, map_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at hfx_le
      have hlin_f : w₀ * f a + w₁ * f b + w₂ * f c =
          w₀ * (f a - f c) + w₁ * (f b - f c) + f c := by
        linear_combination f c * hsum
      rw [hlin_f] at hfx_le
      rcases eq_or_lt_of_le hfc with hfc_eq | hfc_lt
      · rw [hfc_eq] at hfx_le
        have hw0_zero : w₀ = 0 := by nlinarith
        have hw1_zero : w₁ = 0 := by nlinarith
        have hw2_one : w₂ = 1 := by linarith
        refine mem_convexHull_quad_mq one_pos.le le_rfl le_rfl le_rfl (by ring) ?_
        rw [hw0_zero, hw1_zero, hw2_one]; module
      · have huc_pos : 0 < u - f c := sub_pos.mpr hfc_lt
        have h1ta : 1 - ta = (u - f c) / (f a - f c) := by
          dsimp [ta]; field_simp [hfac.ne']; ring
        have h1tb : 1 - tb = (u - f c) / (f b - f c) := by
          dsimp [tb]; field_simp [hfbc.ne']; ring
        have h1ta_pos : 0 < 1 - ta := by rw [h1ta]; positivity
        have h1tb_pos : 0 < 1 - tb := by rw [h1tb]; positivity
        let αa : ℝ := w₀ / (1 - ta)
        let αb : ℝ := w₁ / (1 - tb)
        let αc : ℝ := 1 - αa - αb
        have hα_sum_le : αa + αb ≤ 1 := by
          dsimp [αa, αb]
          rw [h1ta, h1tb, div_div_eq_mul_div, div_div_eq_mul_div, ← add_div, div_le_one huc_pos]
          linarith
        refine mem_convexHull_quad_mq (w₀ := αc) (w₁ := αb) (w₂ := αa) (w₃ := 0)
          (by dsimp [αc]; linarith) (div_nonneg hw₁ h1tb_pos.le)
          (div_nonneg hw₀ h1ta_pos.le) le_rfl (by dsimp [αa, αb, αc]; ring) ?_
        have hαa_mul : αa * (1 - ta) = w₀ := div_mul_cancel₀ w₀ h1ta_pos.ne'
        have hαb_mul : αb * (1 - tb) = w₁ := div_mul_cancel₀ w₁ h1tb_pos.ne'
        calc αc • c + αb • pbc + αa • pac + (0 : ℝ) • pac
            = (αa * (1 - ta)) • a + (αb * (1 - tb)) • b +
                (αc + αa * ta + αb * tb) • c := by
              dsimp [pac, pbc]; module
          _ = w₀ • a + w₁ • b + w₂ • c := by
              rw [hαa_mul, hαb_mul]
              have hc_coeff : αc + αa * ta + αb * tb = w₂ := by
                dsimp [αc]; linarith
              rw [hc_coeff]
    let q₁ : EuclideanSpace ℝ (Fin 2) := midpoint ℝ a pac
    let q₂ : EuclideanSpace ℝ (Fin 2) := midpoint ℝ b pbc
    have hta2 : ta / 2 ≤ 1 := by linarith
    have htb2 : tb / 2 ≤ 1 := by linarith
    have hq1_eq : q₁ = (1 - ta / 2) • a + (ta / 2) • c := by
      dsimp [q₁]; rw [midpoint_eq_smul_add, invOf_eq_inv]
      dsimp [pac]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hq2_eq : q₂ = (1 - tb / 2) • b + (tb / 2) • c := by
      dsimp [q₂]; rw [midpoint_eq_smul_add, invOf_eq_inv]
      dsimp [pbc]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have htri_sub : convexHull ℝ {a, q₁, q₂} ⊆ Q := by
      rw [hQ_eq]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · exact mem_convexHull_triple_mq (w₀ := 1 - ta / 2) (w₁ := 0) (w₂ := ta / 2)
          (by linarith) le_rfl (by positivity) (by ring) (by rw [hq1_eq]; module)
      · exact mem_convexHull_triple_mq (w₀ := 0) (w₁ := 1 - tb / 2) (w₂ := tb / 2)
          le_rfl (by linarith) (by positivity) (by ring) (by rw [hq2_eq]; module)
    have htri_gt : convexHull ℝ {a, q₁, q₂} ⊆ {x | u < f x} := by
      refine convexHull_min ?_ hgt_conv
      rintro _ (rfl | rfl | rfl)
      · exact hfa
      · change u < f (midpoint ℝ a pac)
        rw [midpoint_eq_smul_add, invOf_eq_inv, map_smul, map_add, hfpac, smul_eq_mul]
        linarith
      · change u < f (midpoint ℝ b pbc)
        rw [midpoint_eq_smul_add, invOf_eq_inv, map_smul, map_add, hfpbc, smul_eq_mul]
        linarith
    have htri_disj : Disjoint (convexHull ℝ {a, q₁, q₂}) Q' :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦
        not_lt_of_ge (show f x ≤ u from hQ'_sub_H hx2) (show u < f x from htri_gt hx1)
    have harea_eq : stdPlaneOrientation.areaForm (q₁ - a) (q₂ - a) =
        -(ta / 2) * (1 - tb / 2) * stdPlaneOrientation.areaForm (b - a) (c - a) := by
      have h1 : q₁ - a = (ta / 2) • (c - a) := by rw [hq1_eq]; module
      have h2 : q₂ - a = (1 - tb / 2) • (b - a) + (tb / 2) • (c - a) := by
        rw [hq2_eq]; module
      rw [h1, h2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdPlaneOrientation_areaForm_apply]
      ring
    have h1tb2_pos : 0 < 1 - tb / 2 := by linarith
    rcases lt_trichotomy 0 (stdPlaneOrientation.areaForm (b - a) (c - a)) with
        hd_pos | hd_zero | hd_neg
    · have hpos : 0 < stdPlaneOrientation.areaForm (q₂ - a) (q₁ - a) := by
        rw [stdPlaneOrientation.areaForm_swap, harea_eq]
        have hneg_prod : -(ta / 2) * (1 - tb / 2) < 0 :=
          mul_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos hta_pos)) h1tb2_pos
        linarith [mul_pos_of_neg_of_neg hneg_prod (neg_lt_zero.mpr hd_pos)]
      have hswap : ({a, q₂, q₁} : Set (EuclideanSpace ℝ (Fin 2))) = {a, q₁, q₂} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact ⟨Q', ⟨poly', rfl⟩, hK_sub_Q',
        volumeReal_lt_of_subset_diff_superset_triangle hQ_comp poly'.isCompact_hull hQ'_sub_Q
          hpos (hswap ▸ htri_sub) (hswap ▸ htri_disj)⟩
    · exact (hd hd_zero.symm).elim
    · have hpos : 0 < stdPlaneOrientation.areaForm (q₁ - a) (q₂ - a) := by
        rw [harea_eq]
        have hneg_prod : -(ta / 2) * (1 - tb / 2) < 0 :=
          mul_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos hta_pos)) h1tb2_pos
        exact mul_pos_of_neg_of_neg hneg_prod hd_neg
      exact ⟨Q', ⟨poly', rfl⟩, hK_sub_Q',
        volumeReal_lt_of_subset_diff_superset_triangle hQ_comp poly'.isCompact_hull hQ'_sub_Q
          hpos htri_sub htri_disj⟩

private lemma exists_smaller_quadrangle_of_triangle_vertex_not_mem
    {K Q : Set (EuclideanSpace ℝ (Fin 2))} {a b c : EuclideanSpace ℝ (Fin 2)}
    (hK : IsConvexBody K) (hQ_eq : Q = convexHull ℝ {a, b, c}) (hKQ : K ⊆ Q)
    (hd : stdPlaneOrientation.areaForm (b - a) (c - a) ≠ 0) (ha : a ∉ K) :
    ∃ Q' : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q' ∧ K ⊆ Q' ∧ volume.real Q' < volume.real Q := by
  obtain ⟨f, u, v, hfK, huv, hfa⟩ := geometric_hahn_banach_compact_closed
    hK.convex hK.isCompact (convex_singleton a) isClosed_singleton
    (Set.disjoint_singleton_right.mpr ha)
  have hfa_gt : u < f a := huv.trans (hfa a (Set.mem_singleton a))
  have hbc_or : f b ≤ u ∨ f c ≤ u := by
    by_contra! hall
    obtain ⟨x₀, hx₀⟩ := hK.nonempty
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ :=
      exists_conv_triple_of_mem_convexHull_triple (hQ_eq ▸ hKQ hx₀)
    have hfx₀ := hfK _ hx₀
    rw [map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at hfx₀
    rcases eq_or_lt_of_le hw₀ with hw₀0 | hw₀p
    · rcases eq_or_lt_of_le hw₁ with hw₁0 | hw₁p
      · have hw₂1 : w₂ = 1 := by linarith
        rw [← hw₀0, ← hw₁0, hw₂1] at hfx₀; linarith [hall.2]
      · nlinarith [hall.1, hall.2, show (w₀ + w₁ + w₂) * u = u by rw [hsum, one_mul]]
    · nlinarith [hall.1, hall.2, show (w₀ + w₁ + w₂) * u = u by rw [hsum, one_mul]]
  rcases hbc_or with hfb | hfc
  · have hswap_set : Q = convexHull ℝ {a, c, b} := by
      rw [hQ_eq]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hd_swap : stdPlaneOrientation.areaForm (c - a) (b - a) ≠ 0 := by
      rw [stdPlaneOrientation.areaForm_swap]; exact neg_ne_zero.mpr hd
    exact exists_smaller_quadrangle_of_triangle_halfspace_le hswap_set hKQ hd_swap f u hfK
      hfa_gt hfb
  · exact exists_smaller_quadrangle_of_triangle_halfspace_le hQ_eq hKQ hd f u hfK hfa_gt hfc

end DegenerateReductionHelpers

/-- **Degenerate-vertex reduction (`Section 2`, lines 130–136)**: if $Q$ is a minimum-area
circumscribed quadrangle of a planar convex body $K$ and $Q$ is not a proper convex quadrangle,
then $Q = K$. -/
theorem eq_of_isMinAreaCircumscribedQuadrangle_not_isProperQuadrangle
    {K Q : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K)
    (hmin : IsMinAreaCircumscribedQuadrangle K Q) (hnot : ¬ IsProperQuadrangle Q) :
    Q = K := by
  obtain ⟨poly, rfl⟩ := hmin.isQuadrangle
  have hQ_conv : Convex ℝ (poly.hull ℝ) := poly.convex_hull ℝ
  have hQ_comp : IsCompact (poly.hull ℝ) := poly.isCompact_hull
  have hQ_ext_hull : convexHull ℝ ((poly.hull ℝ).extremePoints ℝ) = poly.hull ℝ :=
    _root_.IsCompact.convexHull_extremePoints hQ_comp hQ_conv
  have hext_sub : (poly.hull ℝ).extremePoints ℝ ⊆ {poly 0, poly 1, poly 2, poly 3} := by
    have heq_poly : poly = ⟨![poly 0, poly 1, poly 2, poly 3]⟩ :=
      congrArg Polygon.mk (funext fun i ↦ by fin_cases i <;> rfl)
    have hp_eq : poly.hull ℝ = convexHull ℝ {poly 0, poly 1, poly 2, poly 3} := by
      rw [heq_poly]; exact hull_four_eq_convexHull_set _ _ _ _
    rw [hp_eq]
    exact extremePoints_convexHull_subset
  have hfin4 : ({poly 0, poly 1, poly 2, poly 3} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by
    simp
  have hcard4 : ({poly 0, poly 1, poly 2, poly 3} : Set (EuclideanSpace ℝ (Fin 2))).ncard ≤ 4 :=
    (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (by simp) 1)) 1)) 1)
  have hext_fin : ((poly.hull ℝ).extremePoints ℝ).Finite := hfin4.subset hext_sub
  have hext_le4 : ((poly.hull ℝ).extremePoints ℝ).ncard ≤ 4 :=
    (Set.ncard_le_ncard hext_sub hfin4).trans hcard4
  have hext_ne4 : ((poly.hull ℝ).extremePoints ℝ).ncard ≠ 4 := fun h4 ↦
    hnot ⟨hQ_conv, hQ_comp, h4⟩
  have hvol_pos : 0 < volume.real (poly.hull ℝ) :=
    lt_of_lt_of_le hK.volumeReal_pos (measureReal_mono hmin.subset hQ_comp.measure_lt_top.ne)
  have hnot_le2 : ¬ ((poly.hull ℝ).extremePoints ℝ).ncard ≤ 2 := by
    intro hle2
    obtain ⟨u, v, huv_sub⟩ : ∃ u v : EuclideanSpace ℝ (Fin 2),
        (poly.hull ℝ).extremePoints ℝ ⊆ {u, v} := by
      have hcases : ((poly.hull ℝ).extremePoints ℝ).ncard = 0 ∨
          ((poly.hull ℝ).extremePoints ℝ).ncard = 1 ∨
          ((poly.hull ℝ).extremePoints ℝ).ncard = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [Set.ncard_eq_zero hext_fin] at h0
        exact ⟨0, 0, by simp [h0]⟩
      · obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp h1
        exact ⟨u, u, by simp [hu]⟩
      · obtain ⟨u, v, _, huv⟩ := Set.ncard_eq_two.mp h2
        exact ⟨u, v, by simp [huv]⟩
    have hsub_pair : poly.hull ℝ ⊆ convexHull ℝ {u, v} := by
      rw [← hQ_ext_hull]
      exact convexHull_mono huv_sub
    have hvol0 : volume.real (poly.hull ℝ) ≤ 0 := by
      rw [← volumeReal_hull_pair_eq_zero u v]
      exact measureReal_mono hsub_pair
        (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (s := {u, v}) (by simp)).measure_lt_top.ne
    linarith
  have hext_eq3 : ((poly.hull ℝ).extremePoints ℝ).ncard = 3 := by omega
  obtain ⟨a, b, c, -, -, -, hext_set⟩ := Set.ncard_eq_three.mp hext_eq3
  have hQ_eq : poly.hull ℝ = convexHull ℝ {a, b, c} :=
    hQ_ext_hull.symm.trans (congrArg (convexHull ℝ) hext_set)
  have hd : stdPlaneOrientation.areaForm (b - a) (c - a) ≠ 0 := by
    intro hd0
    have hv0 := volumeReal_hull_triple_eq_zero_of_areaForm_eq_zero hd0
    rw [← hQ_eq] at hv0
    linarith
  by_contra hne
  have hnot_sub : ¬ ({a, b, c} ⊆ K) := fun hsub ↦
    hne (Subset.antisymm (hQ_eq ▸ convexHull_min hsub hK.convex) hmin.subset)
  have hnot_mem : a ∉ K ∨ b ∉ K ∨ c ∉ K := by
    by_contra! hall
    exact hnot_sub (by rintro _ (rfl | rfl | rfl) <;> tauto)
  have hsmaller : ∃ Q' : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q' ∧ K ⊆ Q' ∧ volume.real Q' < volume.real (poly.hull ℝ) := by
    rcases hnot_mem with ha | hb | hc
    · exact exists_smaller_quadrangle_of_triangle_vertex_not_mem hK hQ_eq hmin.subset hd ha
    · have hQ_bca : poly.hull ℝ = convexHull ℝ {b, c, a} := by
        rw [hQ_eq]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hd_bca : stdPlaneOrientation.areaForm (c - b) (a - b) ≠ 0 := by
        have heq : stdPlaneOrientation.areaForm (c - b) (a - b) =
            stdPlaneOrientation.areaForm (b - a) (c - a) := by
          simp only [PiLp.sub_apply, stdPlaneOrientation_areaForm_apply]; ring
        rwa [heq]
      exact exists_smaller_quadrangle_of_triangle_vertex_not_mem hK hQ_bca hmin.subset hd_bca hb
    · have hQ_cab : poly.hull ℝ = convexHull ℝ {c, a, b} := by
        rw [hQ_eq]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hd_cab : stdPlaneOrientation.areaForm (a - c) (b - c) ≠ 0 := by
        have heq : stdPlaneOrientation.areaForm (a - c) (b - c) =
            stdPlaneOrientation.areaForm (b - a) (c - a) := by
          simp only [PiLp.sub_apply, stdPlaneOrientation_areaForm_apply]; ring
        rwa [heq]
      exact exists_smaller_quadrangle_of_triangle_vertex_not_mem hK hQ_cab hmin.subset hd_cab hc
  obtain ⟨Q', hQ', hsub', hlt⟩ := hsmaller
  exact not_lt_of_ge (hmin.volumeReal_le hQ' hsub') hlt

end Papers.arxiv_2506_05185
