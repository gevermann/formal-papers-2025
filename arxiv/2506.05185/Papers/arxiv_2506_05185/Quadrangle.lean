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

public import PaperLib.Geometry.Polygon.MidpointInversion
public import Papers.arxiv_2506_05185.Basic

import PaperLib.Geometry.Convex.MinkowskiCaratheodory

/-!
# Convex Quadrangles, Edge Midpoints, Parallelograms, and Varignon's Theorem

Geometric predicates, characterizations, and affine-invariance results for convex quadrangles,
proper convex quadrangles, intrinsic edge midpoints, and parallelograms in
`EuclideanSpace ℝ (Fin 2)` (`arXiv:2506.05185`, Section 2):

* **Convex quadrangles and proper convex quadrangles**: `IsQuadrangle`, `IsProperQuadrangle`,
  the characterization `isProperQuadrangle_iff_exists_strictlyPosConvex` via strictly positively
  convex $4$-gons, closure under affine maps and isometries, and convexity/compactness projections.
* **Intrinsic edge midpoints**: `edgeMidpoints`, affine equivariance
  `edgeMidpoints_image_affineEquiv`, and agreement `edgeMidpoints_hull_of_isStrictlyPosConvex`
  with `Polygon.midpointPolygon` on strictly positively convex $4$-gons.
* **Parallelograms and Varignon's theorem**: `IsParallelogram`,
  `isParallelogram_convexHull_edgeMidpoints` (the convex hull of the edge midpoints of any proper
  convex quadrangle is a parallelogram), `volumeReal_eq_two_mul_convexHull_edgeMidpoints`
  ($|Q| = 2 |P|$), and `exists_affineEquiv_image_eq_lInfBall` (every parallelogram is affinely
  equivalent to $\mathbb{B}_\infty^2$).

## Main declarations

* `Papers.arxiv_2506_05185.IsQuadrangle`, `isQuadrangle_def`, `isQuadrangle_iff`,
  `IsQuadrangle.convex`, `IsQuadrangle.isCompact`, `IsQuadrangle.image_affineMap`,
  `IsQuadrangle.vadd`, `IsQuadrangle.smul`.
* `Papers.arxiv_2506_05185.IsProperQuadrangle`, `isProperQuadrangle_def`,
  `isProperQuadrangle_iff`, `isProperQuadrangle_iff_exists_strictlyPosConvex`,
  `IsProperQuadrangle.isQuadrangle`, `IsProperQuadrangle.isConvexBody`,
  `IsProperQuadrangle.image_affineEquiv`, `IsProperQuadrangle.image_linearIsometryEquiv`,
  `isProperQuadrangle_lInfBall`.
* `Papers.arxiv_2506_05185.edgeMidpoints`, `edgeMidpoints_def`, `mem_edgeMidpoints_iff`,
  `edgeMidpoints_subset`, `edgeMidpoints_image_affineEquiv`,
  `edgeMidpoints_hull_of_isStrictlyPosConvex`.
* `Papers.arxiv_2506_05185.IsParallelogram`, `isParallelogram_def`, `isParallelogram_iff`,
  `IsParallelogram.isProperQuadrangle`, `IsParallelogram.image_affineEquiv`,
  `isParallelogram_lInfBall`, `isParallelogram_convexHull_edgeMidpoints`,
  `volumeReal_eq_two_mul_convexHull_edgeMidpoints`, `exists_affineEquiv_image_eq_lInfBall`.
* `Papers.arxiv_2506_05185.exists_isProperQuadrangle_and_not_isParallelogram`,
  `Papers.arxiv_2506_05185.exists_isQuadrangle_and_not_isProperQuadrangle`.

## Source correspondence

Corresponds to `MinimumAreaCircumscribedQuadrangles.tex`
(`arXiv:2506.05185`):
* Section 2 (`\label{sec:Ismailescu}`, lines 128–137): convex quadrangles (`IsQuadrangle`) and
  proper convex quadrangles (`IsProperQuadrangle`).
* `\label{prop:midpoints}` (lines 149–152): Varignon's theorem
  (`isParallelogram_convexHull_edgeMidpoints` and `volumeReal_eq_two_mul_convexHull_edgeMidpoints`).
* Proof of `\label{prop:ismailescu}` (line 166): affine normalization of parallelograms to
  $\mathbb{B}_\infty^2$ (`exists_affineEquiv_image_eq_lInfBall`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_05185

open MeasureTheory Set Convex Polygon EuclideanGeometry
open scoped ENNReal EuclideanGeometry Pointwise Topology

private lemma plane_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> assumption

private lemma forall_fin_four {p : Fin 4 → Prop} :
    (∀ i : Fin 4, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma exists_fin_four {p : Fin 4 → Prop} :
    (∃ i : Fin 4, p i) ↔ p 0 ∨ p 1 ∨ p 2 ∨ p 3 :=
  ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto,
    fun h ↦ by rcases h with h | h | h | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]⟩

private lemma isStrictlyPosConvex_four_of_areaForm_pos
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

private lemma areaForm_comb {u v : EuclideanSpace ℝ (Fin 2)} (a₁ b₁ a₂ b₂ : ℝ) :
    stdPlaneOrientation.areaForm (a₁ • u + b₁ • v) (a₂ • u + b₂ • v) =
      (a₁ * b₂ - b₁ * a₂) * stdPlaneOrientation.areaForm u v := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdPlaneOrientation_areaForm_apply]
  ring

private lemma areaForm_cramer {u v w : EuclideanSpace ℝ (Fin 2)}
    (hd : stdPlaneOrientation.areaForm u v ≠ 0) :
    w = (stdPlaneOrientation.areaForm w v / stdPlaneOrientation.areaForm u v) • u +
        (stdPlaneOrientation.areaForm u w / stdPlaneOrientation.areaForm u v) • v := by
  have hd_ne : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    simpa [stdPlaneOrientation_areaForm_apply] using hd
  ext i
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, stdPlaneOrientation_areaForm_apply, div_mul_eq_mul_div, ← add_div]
      rw [eq_div_iff hd_ne]
      ring

private lemma vertexSet_mk_four (a b c d : EuclideanSpace ℝ (Fin 2)) :
    (⟨![a, b, c, d]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).vertexSet = {a, b, c, d} := by
  ext x
  simp only [mem_vertexSet_iff, exists_fin_four, Set.mem_insert_iff, Set.mem_singleton_iff]
  change (a = x ∨ b = x ∨ c = x ∨ d = x) ↔ (x = a ∨ x = b ∨ x = c ∨ x = d)
  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> tauto,
    fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> tauto⟩

/-! ### 1. Quadrangles and Proper Convex Quadrangles -/

/-- A subset `Q` of `EuclideanSpace ℝ (Fin 2)` is a (convex) quadrangle if it is the convex hull of
at most four vertices (`∃ poly : Polygon _ 4, poly.hull ℝ = Q`). -/
def IsQuadrangle (Q : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4, poly.hull ℝ = Q

/-- Definitional unfolding of `IsQuadrangle`. -/
theorem isQuadrangle_def (Q : Set (EuclideanSpace ℝ (Fin 2))) :
    IsQuadrangle Q = ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4, poly.hull ℝ = Q :=
  rfl

/-- Characterization of `IsQuadrangle`. -/
@[simp, grind =]
theorem isQuadrangle_iff {Q : Set (EuclideanSpace ℝ (Fin 2))} :
    IsQuadrangle Q ↔ ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4, poly.hull ℝ = Q :=
  Iff.rfl

/-- Every quadrangle is convex. -/
theorem IsQuadrangle.convex {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsQuadrangle Q) :
    Convex ℝ Q := by
  obtain ⟨poly, rfl⟩ := hQ
  exact poly.convex_hull ℝ

/-- Every quadrangle is compact. -/
theorem IsQuadrangle.isCompact {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsQuadrangle Q) :
    IsCompact Q := by
  obtain ⟨poly, rfl⟩ := hQ
  exact poly.isCompact_hull

/-- Affine images of quadrangles are quadrangles. -/
theorem IsQuadrangle.image_affineMap {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsQuadrangle Q)
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsQuadrangle (f '' Q) := by
  obtain ⟨poly, rfl⟩ := hQ
  exact ⟨poly.map f, poly.hull_map f⟩

/-- Translations preserve quadrangles. -/
theorem IsQuadrangle.vadd {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsQuadrangle Q)
    (v : EuclideanSpace ℝ (Fin 2)) :
    IsQuadrangle (v +ᵥ Q) := by
  have heq : v +ᵥ Q = (AffineEquiv.vaddConst ℝ v).toAffineMap '' Q := by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_image, AffineEquiv.coe_toAffineMap,
      AffineEquiv.vaddConst_apply, vadd_eq_add, add_comm]
  rw [heq]
  exact hQ.image_affineMap _

/-- Scalar dilations preserve quadrangles. -/
theorem IsQuadrangle.smul {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsQuadrangle Q) (r : ℝ) :
    IsQuadrangle (r • Q) := by
  have heq : r • Q =
      (r • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin 2))).toAffineMap '' Q := by
    ext x
    simp
  rw [heq]
  exact hQ.image_affineMap _

/-- A subset `Q` of `EuclideanSpace ℝ (Fin 2)` is a proper convex quadrangle if it is convex,
compact, and has exactly four extreme points. -/
def IsProperQuadrangle (Q : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Convex ℝ Q ∧ IsCompact Q ∧ (Q.extremePoints ℝ).ncard = 4

/-- Definitional unfolding of `IsProperQuadrangle`. -/
theorem isProperQuadrangle_def (Q : Set (EuclideanSpace ℝ (Fin 2))) :
    IsProperQuadrangle Q = (Convex ℝ Q ∧ IsCompact Q ∧ (Q.extremePoints ℝ).ncard = 4) :=
  rfl

/-- Characterization of `IsProperQuadrangle`. -/
@[simp, grind =]
theorem isProperQuadrangle_iff {Q : Set (EuclideanSpace ℝ (Fin 2))} :
    IsProperQuadrangle Q ↔ Convex ℝ Q ∧ IsCompact Q ∧ (Q.extremePoints ℝ).ncard = 4 :=
  Iff.rfl

section ProperQuadrangleHelpers

private lemma image_extremePoints_affineEquiv_sub
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    e '' s.extremePoints ℝ ⊆ (e '' s).extremePoints ℝ := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_extremePoints_iff_left] at hx ⊢
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hseg
  have hinj : Function.Injective e.toAffineMap := e.injective
  change e.toAffineMap x ∈ openSegment ℝ (e.toAffineMap x₁) (e.toAffineMap x₂) at hseg
  rw [← image_openSegment ℝ e.toAffineMap x₁ x₂, hinj.mem_set_image] at hseg
  exact congrArg e (hx.2 x₁ hx₁ x₂ hx₂ hseg)

private lemma affineEquiv_image_extremePoints_plane
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    (e '' s).extremePoints ℝ = e '' s.extremePoints ℝ := by
  refine Subset.antisymm ?_ (image_extremePoints_affineEquiv_sub e s)
  intro y hy
  have hmem := image_extremePoints_affineEquiv_sub e.symm (e '' s) ⟨y, hy, rfl⟩
  have hpre : (e.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' (e '' s) = s := by
    ext z; simp
  rw [hpre] at hmem
  exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩

private lemma mem_convexHull_triple {a b c x : EuclideanSpace ℝ (Fin 2)} {w₀ w₁ w₂ : ℝ}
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

private lemma areaForm_ne_zero_of_not_mem_convexHull {q₀ q₁ q₂ q₃ : EuclideanSpace ℝ (Fin 2)}
    (hne01 : q₀ ≠ q₁)
    (hnot0 : q₀ ∉ convexHull ℝ {q₁, q₂, q₃})
    (hnot1 : q₁ ∉ convexHull ℝ {q₀, q₂, q₃})
    (hnot2 : q₂ ∉ convexHull ℝ {q₀, q₁, q₃}) :
    stdPlaneOrientation.areaForm (q₁ - q₀) (q₂ - q₀) ≠ 0 := by
  intro hd0
  set u := q₁ - q₀
  set v := q₂ - q₀
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne01.symm
  have hu_coord : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra! hall
    exact hu_ne (plane_ext hall.1 hall.2)
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by
    simpa [stdPlaneOrientation_areaForm_apply] using hd0
  obtain ⟨c, hvc⟩ : ∃ c : ℝ, v = c • u := by
    rcases hu_coord with hu0 | hu1
    · refine ⟨v 0 / u 0, plane_ext (by simp [div_mul_cancel₀ _ hu0]) ?_⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [hu0]
      linarith
    · refine ⟨v 1 / u 1, plane_ext ?_ (by simp [div_mul_cancel₀ _ hu1])⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [hu1]
      linarith
  have hq2 : q₂ = (1 - c) • q₀ + c • q₁ := by
    have hv_eq : q₂ = q₀ + v := (add_sub_cancel q₀ q₂).symm
    rw [hv_eq, hvc]
    dsimp [u]
    module
  rcases lt_or_ge c 0 with hc_neg | hc_nn
  · have hpos : 0 < 1 - c := by linarith
    refine hnot0 (mem_convexHull_triple (w₀ := (-c) / (1 - c)) (w₁ := 1 / (1 - c)) (w₂ := 0)
      (div_nonneg (by linarith) hpos.le) (by positivity) le_rfl
      (by field_simp [hpos.ne']; ring) ?_)
    rw [hq2]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
    field_simp [hpos.ne']
    ring
  · rcases le_or_gt c 1 with hc_le1 | hc_gt1
    · exact hnot2 (mem_convexHull_triple (w₀ := 1 - c) (w₁ := c) (w₂ := 0)
        (by linarith) hc_nn le_rfl (by ring) (by rw [hq2]; module))
    · have hc_pos : 0 < c := by linarith
      refine hnot1 (mem_convexHull_triple (w₀ := (c - 1) / c) (w₁ := 1 / c) (w₂ := 0)
        (div_nonneg (by linarith) hc_pos.le) (by positivity) le_rfl
        (by field_simp [hc_pos.ne']; ring) ?_)
      rw [hq2]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
      field_simp [hc_pos.ne']
      ring

private lemma strictlyPosConvex_region1 {q₀ u v : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hd : 0 < stdPlaneOrientation.areaForm u v)
    (hα : 0 < α) (hβ : 0 < β) (hsum : 1 < α + β) :
    (⟨![q₀, q₀ + u, q₀ + α • u + β • v, q₀ + v]⟩ :
      Polygon (EuclideanSpace ℝ (Fin 2)) 4).IsStrictlyPosConvex stdPlaneOrientation := by
  have harea : ∀ {x y z : EuclideanSpace ℝ (Fin 2)} {a₁ b₁ a₂ b₂ : ℝ},
      y - x = a₁ • u + b₁ • v → z - x = a₂ • u + b₂ • v → 0 < a₁ * b₂ - b₁ * a₂ →
      0 < stdPlaneOrientation.areaForm (y - x) (z - x) := fun hy hz hpos ↦ by
    rw [hy, hz, areaForm_comb]; exact mul_pos hpos hd
  exact isStrictlyPosConvex_four_of_areaForm_pos
    (harea (a₁ := 1) (b₁ := 0) (a₂ := α) (b₂ := β) (by dsimp; module) (by dsimp; module)
      (by linarith))
    (harea (a₁ := 1) (b₁ := 0) (a₂ := 0) (b₂ := 1) (by dsimp; module) (by dsimp; module)
      (by linarith))
    (harea (a₁ := α - 1) (b₁ := β) (a₂ := -1) (b₂ := 0) (by dsimp; module) (by dsimp; module)
      (by linarith))
    (harea (a₁ := α - 1) (b₁ := β) (a₂ := -1) (b₂ := 1) (by dsimp; module) (by dsimp; module)
      (by linarith))
    (harea (a₁ := -α) (b₁ := 1 - β) (a₂ := -α) (b₂ := -β) (by dsimp; module) (by dsimp; module)
      (by linarith))
    (harea (a₁ := -α) (b₁ := 1 - β) (a₂ := 1 - α) (b₂ := -β) (by dsimp; module) (by dsimp; module)
      (by linarith))
    (harea (a₁ := 0) (b₁ := -1) (a₂ := 1) (b₂ := -1) (by dsimp; module) (by dsimp; module)
      (by linarith))
    (harea (a₁ := 0) (b₁ := -1) (a₂ := α) (b₂ := β - 1) (by dsimp; module) (by dsimp; module)
      (by linarith))

private lemma excl_barycentric_quadrants {q₀ q₁ q₂ q₃ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hnot0 : q₀ ∉ convexHull ℝ {q₁, q₂, q₃})
    (hnot1 : q₁ ∉ convexHull ℝ {q₀, q₂, q₃})
    (hnot2 : q₂ ∉ convexHull ℝ {q₀, q₁, q₃})
    (hnot3 : q₃ ∉ convexHull ℝ {q₀, q₁, q₂})
    (hq3_aff : (1 - α - β) • q₀ + α • q₁ + β • q₂ = q₃) :
    (0 < α ∧ 0 < β ∧ 1 < α + β) ∨ (0 < α ∧ β < 0 ∧ α + β < 1) ∨
      (α < 0 ∧ 0 < β ∧ α + β < 1) := by
  have hexcl1 : ¬ (0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1) := fun ⟨hα, hβ, hsum⟩ ↦
    hnot3 (mem_convexHull_triple (by linarith) hα hβ (by ring) hq3_aff)
  have hexcl2 : ¬ (α ≤ 0 ∧ β ≤ 0) := fun ⟨hα, hβ⟩ ↦ by
    have hS : 0 < 1 - α - β := by linarith
    refine hnot0 (mem_convexHull_triple (w₀ := (-α) / (1 - α - β)) (w₁ := (-β) / (1 - α - β))
      (w₂ := 1 / (1 - α - β)) (div_nonneg (by linarith) hS.le) (div_nonneg (by linarith) hS.le)
      (by positivity) (by rw [← add_div, ← add_div, div_eq_one_iff_eq hS.ne']; ring) ?_)
    rw [← hq3_aff]; ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
    rw [div_eq_iff hS.ne']; ring
  have hexcl3 : ¬ (0 ≤ α ∧ β ≤ 0 ∧ 1 ≤ α + β) := fun ⟨_, hβ, hsum⟩ ↦ by
    have hα_pos : 0 < α := by linarith
    refine hnot1 (mem_convexHull_triple (w₀ := (α + β - 1) / α) (w₁ := (-β) / α) (w₂ := 1 / α)
      (div_nonneg (by linarith) hα_pos.le) (div_nonneg (by linarith) hα_pos.le) (by positivity)
      (by rw [← add_div, ← add_div, div_eq_one_iff_eq hα_pos.ne']; ring) ?_)
    rw [← hq3_aff]; ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
    rw [div_eq_iff hα_pos.ne']; ring
  have hexcl4 : ¬ (α ≤ 0 ∧ 0 ≤ β ∧ 1 ≤ α + β) := fun ⟨hα, _, hsum⟩ ↦ by
    have hβ_pos : 0 < β := by linarith
    refine hnot2 (mem_convexHull_triple (w₀ := (α + β - 1) / β) (w₁ := (-α) / β) (w₂ := 1 / β)
      (div_nonneg (by linarith) hβ_pos.le) (div_nonneg (by linarith) hβ_pos.le) (by positivity)
      (by rw [← add_div, ← add_div, div_eq_one_iff_eq hβ_pos.ne']; ring) ?_)
    rw [← hq3_aff]; ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
    rw [div_eq_iff hβ_pos.ne']; ring
  rcases lt_or_ge 0 α with hα_pos | hα_le
  · rcases lt_or_ge 0 β with hβ_pos | hβ_le
    · refine Or.inl ⟨hα_pos, hβ_pos, ?_⟩
      by_contra hle; exact hexcl1 ⟨hα_pos.le, hβ_pos.le, not_lt.mp hle⟩
    · have hsum_lt : α + β < 1 := by
        by_contra hge; exact hexcl3 ⟨hα_pos.le, hβ_le, not_lt.mp hge⟩
      exact Or.inr (Or.inl ⟨hα_pos,
        hβ_le.lt_of_ne fun hb0 ↦ hexcl1 ⟨hα_pos.le, hb0.symm.le, hsum_lt.le⟩, hsum_lt⟩)
  · rcases lt_or_ge 0 β with hβ_pos | hβ_le
    · have hsum_lt : α + β < 1 := by
        by_contra hge; exact hexcl4 ⟨hα_le, hβ_pos.le, not_lt.mp hge⟩
      exact Or.inr (Or.inr ⟨hα_le.lt_of_ne fun ha0 ↦ hexcl1 ⟨ha0.symm.le, hβ_pos.le, hsum_lt.le⟩,
        hβ_pos, hsum_lt⟩)
    · exact (hexcl2 ⟨hα_le, hβ_le⟩).elim

private lemma exists_strictlyPosConvex_of_four_oriented {q₀ q₁ q₂ q₃ : EuclideanSpace ℝ (Fin 2)}
    (hnot0 : q₀ ∉ convexHull ℝ {q₁, q₂, q₃})
    (hnot1 : q₁ ∉ convexHull ℝ {q₀, q₂, q₃})
    (hnot2 : q₂ ∉ convexHull ℝ {q₀, q₁, q₃})
    (hnot3 : q₃ ∉ convexHull ℝ {q₀, q₁, q₂})
    (hd : 0 < stdPlaneOrientation.areaForm (q₁ - q₀) (q₂ - q₀)) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      poly.IsStrictlyPosConvex stdPlaneOrientation ∧ poly.vertexSet = {q₀, q₁, q₂, q₃} := by
  set u := q₁ - q₀
  set v := q₂ - q₀
  obtain ⟨α, β, hw_comb⟩ : ∃ α β : ℝ, q₃ - q₀ = α • u + β • v := ⟨_, _, areaForm_cramer hd.ne'⟩
  have hq1 : q₁ = q₀ + u := (add_sub_cancel q₀ q₁).symm
  have hq2 : q₂ = q₀ + v := (add_sub_cancel q₀ q₂).symm
  have hq3 : q₃ = q₀ + α • u + β • v := by rw [← add_sub_cancel q₀ q₃, hw_comb, add_assoc]
  have hq3_aff : (1 - α - β) • q₀ + α • q₁ + β • q₂ = q₃ := by rw [hq3, hq1, hq2]; module
  rcases excl_barycentric_quadrants hnot0 hnot1 hnot2 hnot3 hq3_aff with
      ⟨hα, hβ, hsum⟩ | ⟨hα, hβ, hsum⟩ | ⟨hα, hβ, hsum⟩
  · refine ⟨⟨![q₀, q₁, q₃, q₂]⟩, ?_, (vertexSet_mk_four _ _ _ _).trans
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)⟩
    have heq : (⟨![q₀, q₀ + u, q₀ + α • u + β • v, q₀ + v]⟩ :
        Polygon (EuclideanSpace ℝ (Fin 2)) 4) = ⟨![q₀, q₁, q₃, q₂]⟩ :=
      congrArg Polygon.mk (funext fun i ↦ by fin_cases i <;> simp [hq1, hq2, hq3])
    exact Eq.mp (congrArg (Polygon.IsStrictlyPosConvex stdPlaneOrientation) heq)
      (strictlyPosConvex_region1 hd hα hβ hsum)
  · refine ⟨⟨![q₂, q₀, q₃, q₁]⟩, ?_, (vertexSet_mk_four _ _ _ _).trans
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)⟩
    have hd' : 0 < stdPlaneOrientation.areaForm (-v) (u - v) := by
      rw [show -v = (0 : ℝ) • u + (-1 : ℝ) • v by module,
        show u - v = (1 : ℝ) • u + (-1 : ℝ) • v by module, areaForm_comb]
      linarith
    have heq : (⟨![q₂, q₂ + -v, q₂ + (1 - α - β) • -v + α • (u - v), q₂ + (u - v)]⟩ :
        Polygon (EuclideanSpace ℝ (Fin 2)) 4) = ⟨![q₂, q₀, q₃, q₁]⟩ :=
      congrArg Polygon.mk (funext fun i ↦ by
        fin_cases i
        · rfl
        · dsimp; rw [hq2]; module
        · dsimp; rw [hq2, hq3]; module
        · dsimp; rw [hq1, hq2]; module)
    exact Eq.mp (congrArg (Polygon.IsStrictlyPosConvex stdPlaneOrientation) heq)
      (strictlyPosConvex_region1 (q₀ := q₂) (α := 1 - α - β) (β := α) hd'
        (by linarith) hα (by linarith))
  · refine ⟨⟨![q₁, q₂, q₃, q₀]⟩, ?_, (vertexSet_mk_four _ _ _ _).trans
      (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)⟩
    have hd' : 0 < stdPlaneOrientation.areaForm (v - u) (-u) := by
      rw [show v - u = (-1 : ℝ) • u + (1 : ℝ) • v by module,
        show -u = (-1 : ℝ) • u + (0 : ℝ) • v by module, areaForm_comb]
      linarith
    have heq : (⟨![q₁, q₁ + (v - u), q₁ + β • (v - u) + (1 - α - β) • -u, q₁ + -u]⟩ :
        Polygon (EuclideanSpace ℝ (Fin 2)) 4) = ⟨![q₁, q₂, q₃, q₀]⟩ :=
      congrArg Polygon.mk (funext fun i ↦ by
        fin_cases i
        · rfl
        · dsimp; rw [hq1, hq2]; module
        · dsimp; rw [hq1, hq3]; module
        · dsimp; rw [hq1]; module)
    exact Eq.mp (congrArg (Polygon.IsStrictlyPosConvex stdPlaneOrientation) heq)
      (strictlyPosConvex_region1 (q₀ := q₁) (α := β) (β := 1 - α - β) hd'
        hβ (by linarith) (by linarith))

end ProperQuadrangleHelpers

/-- **Characterization of proper convex quadrangles**: a subset `Q` of `EuclideanSpace ℝ (Fin 2)`
is a proper convex quadrangle if and only if `Q = poly.hull ℝ` for some strictly positively convex
$4$-gon `poly`. -/
theorem isProperQuadrangle_iff_exists_strictlyPosConvex {Q : Set (EuclideanSpace ℝ (Fin 2))} :
    IsProperQuadrangle Q ↔
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
        poly.IsStrictlyPosConvex stdPlaneOrientation ∧ poly.hull ℝ = Q := by
  constructor
  · rintro ⟨hconv, hcomp, hcard⟩
    have hfin : (Q.extremePoints ℝ).Finite := Set.finite_of_ncard_ne_zero (by omega)
    let : Fintype (Q.extremePoints ℝ) := hfin.fintype
    have hfc : Fintype.card (Q.extremePoints ℝ) = 4 := by
      rw [Set.fintypeCard_eq_ncard, hcard]
    let eqv : Fin 4 ≃ Q.extremePoints ℝ := (Fintype.equivFinOfCardEq hfc).symm
    let p : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (eqv i : EuclideanSpace ℝ (Fin 2))
    have hp_inj : Function.Injective p := Subtype.val_injective.comp eqv.injective
    have hp_set : {p 0, p 1, p 2, p 3} = Q.extremePoints ℝ := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
      · rcases h with rfl | rfl | rfl | rfl <;> exact (eqv _).2
      · have hi : ∃ i : Fin 4, p i = x := ⟨eqv.symm ⟨x, hx⟩, by simp [p]⟩
        rcases exists_fin_four.mp hi with rfl | rfl | rfl | rfl <;> tauto
    have hQ_hull : convexHull ℝ {p 0, p 1, p 2, p 3} = Q := by
      rw [hp_set]
      exact hcomp.convexHull_extremePoints hconv
    have hnot_sub : ∀ (S : Set (EuclideanSpace ℝ (Fin 2))), S.Finite → S.ncard ≤ 3 →
        S ⊆ {p 0, p 1, p 2, p 3} → ¬ ({p 0, p 1, p 2, p 3} ⊆ convexHull ℝ S) :=
      fun S hSfin hS hSp hsub ↦ by
        have hSQ : S ⊆ Q := hSp.trans (hp_set.trans_subset extremePoints_subset)
        have hQ_eq : Q = convexHull ℝ S := Subset.antisymm
          (hQ_hull ▸ convexHull_min hsub (convex_convexHull ℝ S))
          (convexHull_min hSQ hconv)
        have hext_sub : Q.extremePoints ℝ ⊆ S := hQ_eq ▸ extremePoints_convexHull_subset
        have hle := Set.ncard_le_ncard hext_sub hSfin
        omega
    have hcard3 : ∀ a b c : EuclideanSpace ℝ (Fin 2), ({a, b, c} : Set _).ncard ≤ 3 :=
      fun a b c ↦ (Set.ncard_insert_le a {b, c}).trans
        (Nat.add_le_add_right ((Set.ncard_insert_le b {c}).trans
          (Nat.add_le_add_right (by simp) 1)) 1)
    have hnot_perm : ∀ {x a b c : EuclideanSpace ℝ (Fin 2)},
        ({x, a, b, c} : Set _) = {p 0, p 1, p 2, p 3} → x ∉ convexHull ℝ {a, b, c} :=
      fun {x a b c} heq hx ↦ hnot_sub {a, b, c} (by simp) (hcard3 a b c)
        (fun z hz ↦ heq ▸ Set.mem_insert_of_mem x hz) fun z hz ↦ by
          rcases Set.mem_insert_iff.mp (heq.symm ▸ hz) with rfl | hz'
          · exact hx
          · exact subset_convexHull ℝ _ hz'
    have hnot0 : p 0 ∉ convexHull ℝ {p 1, p 2, p 3} := hnot_perm rfl
    have hnot1 : p 1 ∉ convexHull ℝ {p 0, p 2, p 3} :=
      hnot_perm (Set.insert_comm _ _ _)
    have hnot2 : p 2 ∉ convexHull ℝ {p 0, p 1, p 3} :=
      hnot_perm (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
    have hnot3 : p 3 ∉ convexHull ℝ {p 0, p 1, p 2} :=
      hnot_perm (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
    have hd_ne : stdPlaneOrientation.areaForm (p 1 - p 0) (p 2 - p 0) ≠ 0 :=
      areaForm_ne_zero_of_not_mem_convexHull (hp_inj.ne (by decide)) hnot0 hnot1 hnot2
    rcases lt_trichotomy 0 (stdPlaneOrientation.areaForm (p 1 - p 0) (p 2 - p 0)) with
        hd_pos | hd_eq | hd_neg
    · obtain ⟨poly, hpoly, hv⟩ :=
        exists_strictlyPosConvex_of_four_oriented hnot0 hnot1 hnot2 hnot3 hd_pos
      exact ⟨poly, hpoly, by rw [hull_def, hv, hQ_hull]⟩
    · exact (hd_ne hd_eq.symm).elim
    · have hd_swap : 0 < stdPlaneOrientation.areaForm (p 2 - p 0) (p 1 - p 0) := by
        rw [stdPlaneOrientation.areaForm_swap]
        linarith
      have hswap0 : ({p 2, p 1, p 3} : Set _) = {p 1, p 2, p 3} := Set.insert_comm _ _ _
      have hswap3 : ({p 0, p 2, p 1} : Set _) = {p 0, p 1, p 2} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      obtain ⟨poly, hpoly, hv⟩ := exists_strictlyPosConvex_of_four_oriented
        (hswap0 ▸ hnot0) hnot2 hnot1 (hswap3 ▸ hnot3) hd_swap
      have hv_eq : ({p 0, p 2, p 1, p 3} : Set _) = {p 0, p 1, p 2, p 3} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact ⟨poly, hpoly, by rw [hull_def, hv, hv_eq, hQ_hull]⟩
  · rintro ⟨poly, hpoly, rfl⟩
    refine ⟨poly.convex_hull ℝ, poly.isCompact_hull, ?_⟩
    rw [hpoly.extremePoints_hull, vertexSet_def, Set.ncard_range_of_injective hpoly.injective,
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every proper convex quadrangle is a quadrangle. -/
theorem IsProperQuadrangle.isQuadrangle {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsProperQuadrangle Q) : IsQuadrangle Q :=
  let ⟨poly, _, h⟩ := isProperQuadrangle_iff_exists_strictlyPosConvex.mp hQ
  ⟨poly, h⟩

/-- Every proper convex quadrangle is a full-dimensional convex body. -/
theorem IsProperQuadrangle.isConvexBody {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsProperQuadrangle Q) : IsConvexBody Q := by
  obtain ⟨poly, hpoly, rfl⟩ := isProperQuadrangle_iff_exists_strictlyPosConvex.mp hQ
  exact isConvexBody_iff.mpr
    ⟨poly.convex_hull ℝ, poly.isCompact_hull, ⟨_, hpoly.centroid_mem_interior_hull⟩⟩

/-- Affine equivalences preserve proper convex quadrangles. -/
theorem IsProperQuadrangle.image_affineEquiv {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsProperQuadrangle Q)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsProperQuadrangle (e '' Q) := by
  refine ⟨hQ.1.affine_image e.toAffineMap, hQ.2.1.image e.toContinuousAffineEquiv.continuous, ?_⟩
  rw [affineEquiv_image_extremePoints_plane, Set.ncard_image_of_injective _ e.injective, hQ.2.2]

/-- Linear isometric equivalences preserve proper convex quadrangles. -/
theorem IsProperQuadrangle.image_linearIsometryEquiv {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsProperQuadrangle Q)
    (φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsProperQuadrangle (φ '' Q) :=
  hQ.image_affineEquiv φ.toLinearEquiv.toAffineEquiv

/-- `lInfBall` is a proper convex quadrangle. -/
theorem isProperQuadrangle_lInfBall : IsProperQuadrangle lInfBall :=
  isProperQuadrangle_iff_exists_strictlyPosConvex.mpr
    ⟨lInfSquarePolygon, isStrictlyPosConvex_lInfSquarePolygon, hull_lInfSquarePolygon⟩

/-! ### 2. Intrinsic Edge Midpoints and Polygon Bridge -/

/-- Intrinsic set of midpoints of extreme-point segments that form `1`-dimensional extreme faces
(edges) of `Q`. -/
def edgeMidpoints (Q : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {m | ∃ u ∈ Q.extremePoints ℝ, ∃ v ∈ Q.extremePoints ℝ,
    u ≠ v ∧ IsExtreme ℝ Q (segment ℝ u v) ∧ m = midpoint ℝ u v}

/-- Definitional unfolding of `edgeMidpoints`. -/
theorem edgeMidpoints_def (Q : Set (EuclideanSpace ℝ (Fin 2))) :
    edgeMidpoints Q = {m | ∃ u ∈ Q.extremePoints ℝ, ∃ v ∈ Q.extremePoints ℝ,
      u ≠ v ∧ IsExtreme ℝ Q (segment ℝ u v) ∧ m = midpoint ℝ u v} :=
  rfl

/-- Membership characterization for `edgeMidpoints`. -/
@[simp, grind =]
theorem mem_edgeMidpoints_iff {Q : Set (EuclideanSpace ℝ (Fin 2))}
    {m : EuclideanSpace ℝ (Fin 2)} :
    m ∈ edgeMidpoints Q ↔ ∃ u ∈ Q.extremePoints ℝ, ∃ v ∈ Q.extremePoints ℝ,
      u ≠ v ∧ IsExtreme ℝ Q (segment ℝ u v) ∧ m = midpoint ℝ u v :=
  Iff.rfl

/-- For any convex set `Q`, every intrinsic edge midpoint belongs to `Q`. -/
theorem edgeMidpoints_subset {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : Convex ℝ Q) :
    edgeMidpoints Q ⊆ Q := by
  rintro _ ⟨u, hu, v, hv, -, -, rfl⟩
  exact hQ.midpoint_mem (extremePoints_subset hu) (extremePoints_subset hv)

private lemma isExtreme_image_affineEquiv_plane
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A F : Set (EuclideanSpace ℝ (Fin 2))} (h : IsExtreme ℝ A F) :
    IsExtreme ℝ (e '' A) (e '' F) := by
  refine ⟨Set.image_mono h.subset, ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ _ ⟨x, hxF, rfl⟩ hseg
  have hinj : Function.Injective e.toAffineMap := e.injective
  change e.toAffineMap x ∈ openSegment ℝ (e.toAffineMap x₁) (e.toAffineMap x₂) at hseg
  rw [← image_openSegment ℝ e.toAffineMap x₁ x₂, hinj.mem_set_image] at hseg
  exact ⟨x₁, h.left_mem_of_mem_openSegment hx₁ hx₂ hxF hseg, rfl⟩

private lemma isExtreme_image_affineEquiv_iff_plane
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (A F : Set (EuclideanSpace ℝ (Fin 2))) :
    IsExtreme ℝ (e '' A) (e '' F) ↔ IsExtreme ℝ A F := by
  refine ⟨fun h ↦ ?_, isExtreme_image_affineEquiv_plane e⟩
  have hback := isExtreme_image_affineEquiv_plane e.symm h
  have hA : (e.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' (e '' A) = A := by
    ext x; simp
  have hF : (e.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' (e '' F) = F := by
    ext x; simp
  rwa [hA, hF] at hback

private lemma affineEquiv_image_segment_plane
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    e '' segment ℝ u v = segment ℝ (e u) (e v) :=
  image_segment ℝ e.toAffineMap u v

/-- Affine equivariance of `edgeMidpoints`. -/
theorem edgeMidpoints_image_affineEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Set (EuclideanSpace ℝ (Fin 2))) :
    edgeMidpoints (e '' Q) = e '' edgeMidpoints Q := by
  ext y
  constructor
  · rintro ⟨u', hu', v', hv', hne', hext', rfl⟩
    rw [affineEquiv_image_extremePoints_plane] at hu' hv'
    obtain ⟨u, hu, rfl⟩ := hu'
    obtain ⟨v, hv, rfl⟩ := hv'
    rw [← affineEquiv_image_segment_plane e u v, isExtreme_image_affineEquiv_iff_plane] at hext'
    exact ⟨midpoint ℝ u v, ⟨u, hu, v, hv, fun h ↦ hne' (congrArg e h), hext', rfl⟩,
      show e (midpoint ℝ u v) = midpoint ℝ (e u) (e v) from e.toAffineMap.map_midpoint u v⟩
  · rintro ⟨_, ⟨u, hu, v, hv, hne, hext, rfl⟩, rfl⟩
    refine ⟨e u, ?_, e v, ?_, e.injective.ne hne, ?_,
      show e (midpoint ℝ u v) = midpoint ℝ (e u) (e v) from e.toAffineMap.map_midpoint u v⟩
    · rw [affineEquiv_image_extremePoints_plane]; exact ⟨u, hu, rfl⟩
    · rw [affineEquiv_image_extremePoints_plane]; exact ⟨v, hv, rfl⟩
    · rw [← affineEquiv_image_segment_plane e u v]
      exact isExtreme_image_affineEquiv_plane e hext

section EdgeMidpointsBridge

private lemma isExtreme_edge_segment_of_strictlyPosConvex
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin 4) :
    IsExtreme ℝ (poly.hull ℝ) (segment ℝ (poly i) (poly (finRotate 4 i))) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ stdPlaneOrientation.areaForm (poly.edgeVec i) (x - poly i)
  have hφ_nonneg : ∀ x ∈ poly.hull ℝ, 0 ≤ φ x := fun x hx ↦ by
    have hmem := Set.mem_iInter.mp (h.hull_eq_iInter_closedEdgeHalfPlane ▸ hx) i
    simpa [φ, mem_closedEdgeHalfPlane_iff, vsub_eq_sub] using hmem
  have hφ_seg : ∀ x ∈ segment ℝ (poly i) (poly (finRotate 4 i)), φ x = 0 := by
    rintro x ⟨a, b, -, -, hab, rfl⟩
    have hsub : a • poly i + b • poly (finRotate 4 i) - poly i = b • poly.edgeVec i := by
      have hp : poly i = (a + b) • poly i := by rw [hab, one_smul]
      rw [edgeVec_def, vsub_eq_sub]
      nth_rw 2 [hp]
      module
    dsimp [φ]
    rw [hsub, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero]
  have hφ_zero_mem :
      ∀ x ∈ poly.hull ℝ, φ x = 0 → x ∈ segment ℝ (poly i) (poly (finRotate 4 i)) := by
    classical
    intro x hx hx0
    rw [hull_def, vertexSet_def, convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw_nn, hw_sum, rfl⟩ := hx
    let w' : Fin 4 → ℝ := fun k ↦ if k ∈ s then w k else 0
    have hw'_nn : ∀ k : Fin 4, 0 ≤ w' k := fun k ↦ by
      dsimp [w']; split_ifs with hk; exacts [hw_nn k hk, le_rfl]
    have hw'_sum : ∑ k : Fin 4, w' k = 1 := by
      rw [← hw_sum]
      refine ((Finset.sum_congr rfl fun k hk ↦ ?_).trans
        (Finset.sum_subset (Finset.subset_univ s) fun k _ hks ↦ by simp [w', hks])).symm
      simp [w', hk]
    have hlin_eq : s.affineCombination ℝ poly w = ∑ k : Fin 4, w' k • poly k := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
      refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
        (Finset.sum_subset (Finset.subset_univ s) fun k _ hks ↦ by simp [w', hks])
      simp [w', hk]
    have hφ_sum : φ (∑ k : Fin 4, w' k • poly k) = ∑ k : Fin 4, w' k * φ (poly k) := by
      have hdiff : (∑ k : Fin 4, w' k • poly k) - poly i =
          ∑ k : Fin 4, w' k • (poly k - poly i) := by
        have hp : poly i = (∑ k : Fin 4, w' k) • poly i := by rw [hw'_sum, one_smul]
        nth_rw 1 [hp]
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
      dsimp [φ]
      rw [hdiff, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]
    rw [hlin_eq] at hx0 ⊢
    rw [hφ_sum] at hx0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hw'_nn k) (hφ_nonneg _ (poly.apply_mem_hull ℝ k))).mp hx0
    have hw'_vanish : ∀ k : Fin 4, k ≠ i → k ≠ finRotate 4 i → w' k = 0 := fun k hki hkr ↦ by
      have hpos : 0 < φ (poly k) := by
        simpa [φ, mem_openEdgeHalfPlane_iff, vsub_eq_sub] using
          h.vertex_mem_openEdgeHalfPlane i k hki hkr
      exact (mul_eq_zero.mp (hall k (Finset.mem_univ k))).resolve_right hpos.ne'
    have hne_ir : i ≠ finRotate 4 i := by fin_cases i <;> decide
    have hpair_sum : w' i + w' (finRotate 4 i) = 1 := by
      rw [← Finset.sum_pair hne_ir, ← hw'_sum]
      exact Finset.sum_subset (Finset.subset_univ {i, finRotate 4 i}) fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hw'_vanish k hk.1 hk.2
    have hpair_vec : w' i • poly i + w' (finRotate 4 i) • poly (finRotate 4 i) =
        ∑ k : Fin 4, w' k • poly k := by
      rw [← Finset.sum_pair (f := fun k ↦ w' k • poly k) hne_ir]
      exact Finset.sum_subset (Finset.subset_univ {i, finRotate 4 i}) fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hw'_vanish k hk.1 hk.2, zero_smul]
    exact ⟨w' i, w' (finRotate 4 i), hw'_nn i, hw'_nn _, hpair_sum, hpair_vec⟩
  refine ⟨(poly.convex_hull ℝ).segment_subset (poly.apply_mem_hull ℝ i)
    (poly.apply_mem_hull ℝ (finRotate 4 i)), fun x₁ hx₁ x₂ hx₂ x hx_seg hx_open ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx_open
  have hcomb : φ (a • x₁ + b • x₂) = a * φ x₁ + b * φ x₂ := by
    have hsub : a • x₁ + b • x₂ - poly i = a • (x₁ - poly i) + b • (x₂ - poly i) := by
      have hp : poly i = (a + b) • poly i := by rw [hab, one_smul]
      nth_rw 1 [hp]
      module
    dsimp [φ]
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hz : a * φ x₁ + b * φ x₂ = 0 := hcomb.symm.trans (hφ_seg _ hx_seg)
  have hx1_nn := hφ_nonneg x₁ hx₁
  have hx2_nn := hφ_nonneg x₂ hx₂
  exact hφ_zero_mem x₁ hx₁ (by nlinarith)

private lemma not_isExtreme_diag_zero_two {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    ¬ IsExtreme ℝ (poly.hull ℝ) (segment ℝ (poly 0) (poly 2)) := by
  intro hext
  set p₀ := poly 0
  set p₁ := poly 1
  set p₂ := poly 2
  set p₃ := poly 3
  let c₀ : ℝ := stdPlaneOrientation.areaForm (p₂ - p₁) (p₃ - p₁)
  let c₁ : ℝ := stdPlaneOrientation.areaForm (p₃ - p₂) (p₀ - p₂)
  let c₂ : ℝ := stdPlaneOrientation.areaForm (p₀ - p₃) (p₁ - p₃)
  let c₃ : ℝ := stdPlaneOrientation.areaForm (p₁ - p₀) (p₂ - p₀)
  have hc0 : 0 < c₀ := by
    have hm := h.vertex_mem_openEdgeHalfPlane 1 3 (by decide) (by decide)
    simp only [mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub] at hm
    exact hm
  have hc1 : 0 < c₁ := by
    have hm := h.vertex_mem_openEdgeHalfPlane 2 0 (by decide) (by decide)
    simp only [mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub] at hm
    exact hm
  have hc2 : 0 < c₂ := by
    have hm := h.vertex_mem_openEdgeHalfPlane 3 1 (by decide) (by decide)
    simp only [mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub] at hm
    exact hm
  have hc3 : 0 < c₃ := by
    have hm := h.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide)
    simp only [mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub] at hm
    exact hm
  have hsum_eq : c₀ + c₂ = c₁ + c₃ := by
    simp only [c₀, c₁, c₂, c₃, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply]
    ring
  have hvec_eq : c₀ • p₀ + c₂ • p₂ = c₁ • p₁ + c₃ • p₃ := by
    ext r
    fin_cases r <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, c₀, c₁, c₂, c₃, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, stdPlaneOrientation_areaForm_apply]
        ring
  set S := c₀ + c₂
  have hS : 0 < S := by linarith
  let z : EuclideanSpace ℝ (Fin 2) := (c₀ / S) • p₀ + (c₂ / S) • p₂
  have hz_seg : z ∈ segment ℝ p₀ p₂ :=
    ⟨c₀ / S, c₂ / S, by positivity, by positivity, by rw [← add_div, div_self hS.ne'], rfl⟩
  have hz_open : z ∈ openSegment ℝ p₁ p₃ := by
    refine ⟨c₁ / S, c₃ / S, by positivity, by positivity,
      by rw [← add_div, ← hsum_eq, div_self hS.ne'], ?_⟩
    dsimp [z]
    simp only [div_eq_inv_mul, mul_smul, ← smul_add, hvec_eq]
  have hp1_seg := hext.left_mem_of_mem_openSegment
    (poly.apply_mem_hull ℝ 1) (poly.apply_mem_hull ℝ 3) hz_seg hz_open
  obtain ⟨a, b, -, -, hab, hp1_eq⟩ := hp1_seg
  change a • p₀ + b • p₂ = p₁ at hp1_eq
  have hdiff : p₁ - p₀ = b • (p₂ - p₀) := by
    rw [← hp1_eq]
    have hp : p₀ = (a + b) • p₀ := by rw [hab, one_smul]
    nth_rw 2 [hp]
    module
  have hc3_zero : c₃ = 0 := by
    dsimp [c₃]
    rw [hdiff, map_smul, LinearMap.smul_apply, stdPlaneOrientation.areaForm_apply_self, smul_zero]
  exact hc3.ne' hc3_zero

end EdgeMidpointsBridge

/-- For a strictly positively convex $4$-gon `poly`, the intrinsic edge midpoints of `poly.hull ℝ`
coincide with the vertices of `poly.midpointPolygon ℝ`. -/
theorem edgeMidpoints_hull_of_isStrictlyPosConvex {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    edgeMidpoints (poly.hull ℝ) = (poly.midpointPolygon ℝ).vertexSet := by
  ext m
  rw [mem_edgeMidpoints_iff, h.extremePoints_hull, mem_vertexSet_iff]
  constructor
  · rintro ⟨u, hu, v, hv, hne, hext, rfl⟩
    obtain ⟨j, rfl⟩ := mem_vertexSet_iff.mp hu
    obtain ⟨k, rfl⟩ := mem_vertexSet_iff.mp hv
    have hjk : j ≠ k := fun h_eq ↦ hne (congrArg poly h_eq)
    have hdiag02 := not_isExtreme_diag_zero_two h
    have hdiag13 : ¬ IsExtreme ℝ (poly.hull ℝ) (segment ℝ (poly 1) (poly 3)) := by
      have hrot : poly.rotate.IsStrictlyPosConvex stdPlaneOrientation :=
        (isStrictlyPosConvex_rotate_iff _ poly).mpr h
      simpa [hull_rotate, rotate_apply, finRotate_apply] using not_isExtreme_diag_zero_two hrot
    fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hjk hext ⊢
    all_goals first
      | exact (hjk rfl).elim
      | exact ⟨0, by rw [midpointPolygon_apply]; rfl⟩
      | exact ⟨0, by rw [midpointPolygon_apply, midpoint_comm]; rfl⟩
      | exact ⟨1, by rw [midpointPolygon_apply]; rfl⟩
      | exact ⟨1, by rw [midpointPolygon_apply, midpoint_comm]; rfl⟩
      | exact ⟨2, by rw [midpointPolygon_apply]; rfl⟩
      | exact ⟨2, by rw [midpointPolygon_apply, midpoint_comm]; rfl⟩
      | exact ⟨3, by rw [midpointPolygon_apply]; rfl⟩
      | exact ⟨3, by rw [midpointPolygon_apply, midpoint_comm]; rfl⟩
      | exact (hdiag02 hext).elim
      | exact (hdiag02 (segment_symm ℝ (poly 2) (poly 0) ▸ hext)).elim
      | exact (hdiag13 hext).elim
      | exact (hdiag13 (segment_symm ℝ (poly 3) (poly 1) ▸ hext)).elim
  · rintro ⟨i, rfl⟩
    rw [midpointPolygon_apply]
    refine ⟨poly i, poly.apply_mem_vertexSet i, poly (finRotate 4 i),
      poly.apply_mem_vertexSet (finRotate 4 i),
      h.injective.ne (by fin_cases i <;> decide),
      isExtreme_edge_segment_of_strictlyPosConvex h i, rfl⟩

/-! ### 3. Parallelograms and Varignon's Theorem -/

/-- A subset `P` of `EuclideanSpace ℝ (Fin 2)` is a nondegenerate parallelogram if
`P = {p₀ + s • u + t • v | s ∈ [0, 1], t ∈ [0, 1]}` for linearly independent `u, v`. -/
def IsParallelogram (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ p₀ u v : EuclideanSpace ℝ (Fin 2),
    LinearIndependent ℝ ![u, v] ∧
    P = {p₀ + s • u + t • v | (s ∈ Set.Icc (0 : ℝ) 1) (t ∈ Set.Icc (0 : ℝ) 1)}

/-- Definitional unfolding of `IsParallelogram`. -/
theorem isParallelogram_def (P : Set (EuclideanSpace ℝ (Fin 2))) :
    IsParallelogram P = ∃ p₀ u v : EuclideanSpace ℝ (Fin 2),
      LinearIndependent ℝ ![u, v] ∧
      P = {p₀ + s • u + t • v | (s ∈ Set.Icc (0 : ℝ) 1) (t ∈ Set.Icc (0 : ℝ) 1)} :=
  rfl

/-- Characterization of `IsParallelogram`. -/
@[simp, grind =]
theorem isParallelogram_iff {P : Set (EuclideanSpace ℝ (Fin 2))} :
    IsParallelogram P ↔ ∃ p₀ u v : EuclideanSpace ℝ (Fin 2),
      LinearIndependent ℝ ![u, v] ∧
      P = {p₀ + s • u + t • v | (s ∈ Set.Icc (0 : ℝ) 1) (t ∈ Set.Icc (0 : ℝ) 1)} :=
  Iff.rfl

private lemma parallelogram_hull_of_areaForm_pos (p₀ u v : EuclideanSpace ℝ (Fin 2))
    (hd : 0 < stdPlaneOrientation.areaForm u v) :
    let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![p₀, p₀ + u, p₀ + u + v, p₀ + v]⟩
    poly.IsStrictlyPosConvex stdPlaneOrientation ∧
      poly.hull ℝ = {p₀ + s • u + t • v | (s ∈ Set.Icc (0 : ℝ) 1) (t ∈ Set.Icc (0 : ℝ) 1)} := by
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![p₀, p₀ + u, p₀ + u + v, p₀ + v]⟩
  have hconv : poly.IsStrictlyPosConvex stdPlaneOrientation := by
    have hc := strictlyPosConvex_region1 (q₀ := p₀) (α := 1) (β := 1) hd
      zero_lt_one zero_lt_one (by norm_num)
    simpa [poly] using hc
  refine ⟨hconv, ?_⟩
  rw [hconv.hull_eq_iInter_closedEdgeHalfPlane]
  ext x
  rw [Set.mem_iInter, forall_fin_four]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    let s : ℝ := stdPlaneOrientation.areaForm (x - p₀) v / stdPlaneOrientation.areaForm u v
    let t : ℝ := stdPlaneOrientation.areaForm u (x - p₀) / stdPlaneOrientation.areaForm u v
    have hx_comb : x - p₀ = s • u + t • v := areaForm_cramer hd.ne'
    have hx_eq : p₀ + s • u + t • v = x := by
      rw [← add_sub_cancel p₀ x, hx_comb, add_assoc]
    simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub] at h0 h1 h2 h3
    dsimp [poly] at h0 h1 h2 h3
    have ht0 : 0 ≤ t * stdPlaneOrientation.areaForm u v := by
      have : stdPlaneOrientation.areaForm ((p₀ + u) - p₀) (x - p₀) =
          t * stdPlaneOrientation.areaForm u v := by
        rw [show p₀ + u - p₀ = (1 : ℝ) • u + (0 : ℝ) • v by module, hx_comb, areaForm_comb]; ring
      linarith
    have hs1 : (1 - s) * stdPlaneOrientation.areaForm u v ≥ 0 := by
      have : stdPlaneOrientation.areaForm (p₀ + u + v - (p₀ + u)) (x - (p₀ + u)) =
          (1 - s) * stdPlaneOrientation.areaForm u v := by
        have hx1 : x - (p₀ + u) = (s - 1) • u + t • v := by rw [← hx_eq]; module
        rw [show p₀ + u + v - (p₀ + u) = (0 : ℝ) • u + (1 : ℝ) • v by module, hx1, areaForm_comb]
        ring
      linarith
    have ht1 : (1 - t) * stdPlaneOrientation.areaForm u v ≥ 0 := by
      have : stdPlaneOrientation.areaForm (p₀ + v - (p₀ + u + v)) (x - (p₀ + u + v)) =
          (1 - t) * stdPlaneOrientation.areaForm u v := by
        have hx2 : x - (p₀ + u + v) = (s - 1) • u + (t - 1) • v := by rw [← hx_eq]; module
        rw [show p₀ + v - (p₀ + u + v) = (-1 : ℝ) • u + (0 : ℝ) • v by module, hx2, areaForm_comb]
        ring
      linarith
    have hs0 : 0 ≤ s * stdPlaneOrientation.areaForm u v := by
      have : stdPlaneOrientation.areaForm (p₀ - (p₀ + v)) (x - (p₀ + v)) =
          s * stdPlaneOrientation.areaForm u v := by
        have hx3 : x - (p₀ + v) = s • u + (t - 1) • v := by rw [← hx_eq]; module
        rw [show p₀ - (p₀ + v) = (0 : ℝ) • u + (-1 : ℝ) • v by module, hx3, areaForm_comb]; ring
      linarith
    exact ⟨s, ⟨nonneg_of_mul_nonneg_left hs0 hd, by nlinarith⟩,
      t, ⟨nonneg_of_mul_nonneg_left ht0 hd, by nlinarith⟩, hx_eq⟩
  · rintro ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl⟩
    simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub]
    dsimp [poly]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show p₀ + u - p₀ = (1 : ℝ) • u + (0 : ℝ) • v by module,
        show p₀ + s • u + t • v - p₀ = s • u + t • v by module, areaForm_comb]
      nlinarith
    · rw [show p₀ + u + v - (p₀ + u) = (0 : ℝ) • u + (1 : ℝ) • v by module,
        show p₀ + s • u + t • v - (p₀ + u) = (s - 1) • u + t • v by module, areaForm_comb]
      nlinarith
    · rw [show p₀ + v - (p₀ + u + v) = (-1 : ℝ) • u + (0 : ℝ) • v by module,
        show p₀ + s • u + t • v - (p₀ + u + v) = (s - 1) • u + (t - 1) • v by module,
        areaForm_comb]
      nlinarith
    · rw [show p₀ - (p₀ + v) = (0 : ℝ) • u + (-1 : ℝ) • v by module,
        show p₀ + s • u + t • v - (p₀ + v) = s • u + (t - 1) • v by module, areaForm_comb]
      nlinarith

/-- Every nondegenerate parallelogram is a proper convex quadrangle. -/
theorem IsParallelogram.isProperQuadrangle {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsParallelogram P) : IsProperQuadrangle P := by
  obtain ⟨p₀, u, v, hlin, rfl⟩ := hP
  have hd_ne : stdPlaneOrientation.areaForm u v ≠ 0 :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent).mpr hlin
  rcases lt_trichotomy 0 (stdPlaneOrientation.areaForm u v) with hd_pos | hd_eq | hd_neg
  · obtain ⟨hconv, hhull⟩ := parallelogram_hull_of_areaForm_pos p₀ u v hd_pos
    exact isProperQuadrangle_iff_exists_strictlyPosConvex.mpr ⟨_, hconv, hhull⟩
  · exact (hd_ne hd_eq.symm).elim
  · have hd_swap : 0 < stdPlaneOrientation.areaForm v u := by
      rw [stdPlaneOrientation.areaForm_swap]; linarith
    obtain ⟨hconv, hhull⟩ := parallelogram_hull_of_areaForm_pos p₀ v u hd_swap
    have hset_eq : {p₀ + t • v + s • u | (t ∈ Set.Icc (0 : ℝ) 1) (s ∈ Set.Icc (0 : ℝ) 1)} =
        {p₀ + s • u + t • v | (s ∈ Set.Icc (0 : ℝ) 1) (t ∈ Set.Icc (0 : ℝ) 1)} := by
      ext x
      constructor
      · rintro ⟨t, ht, s, hs, rfl⟩; exact ⟨s, hs, t, ht, by abel⟩
      · rintro ⟨s, hs, t, ht, rfl⟩; exact ⟨t, ht, s, hs, by abel⟩
    exact isProperQuadrangle_iff_exists_strictlyPosConvex.mpr ⟨_, hconv, hhull.trans hset_eq⟩

/-- Affine equivalences preserve nondegenerate parallelograms. -/
theorem IsParallelogram.image_affineEquiv {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsParallelogram P)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsParallelogram (e '' P) := by
  obtain ⟨p₀, u, v, hlin, rfl⟩ := hP
  have he_comb : ∀ s t : ℝ, e (p₀ + s • u + t • v) = e p₀ + s • e.linear u + t • e.linear v :=
    fun s t ↦ by
      have h1 : p₀ + s • u + t • v = (s • u + t • v) +ᵥ p₀ := by
        simp [vadd_eq_add, add_comm, add_assoc]
      rw [h1, e.map_vadd, map_add, map_smul, map_smul, vadd_eq_add]
      abel
  have hlin' : LinearIndependent ℝ ![e.linear u, e.linear v] := by
    have hcomp : (e.linear.toLinearMap ∘ ![u, v]) = ![e.linear u, e.linear v] := by
      ext i; fin_cases i <;> rfl
    rw [← hcomp]
    exact hlin.map' e.linear.toLinearMap e.linear.ker
  refine ⟨e p₀, e.linear u, e.linear v, hlin', ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨s, hs, t, ht, (he_comb s t).symm⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨p₀ + s • u + t • v, ⟨s, hs, t, ht, rfl⟩, he_comb s t⟩

/-- `lInfBall` is a nondegenerate parallelogram. -/
theorem isParallelogram_lInfBall : IsParallelogram lInfBall := by
  refine ⟨!₂[-1, -1], !₂[2, 0], !₂[0, 2], ?_, ?_⟩
  · exact (stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent).mp (by simp)
  · ext x
    rw [mem_lInfBall_iff, abs_le, abs_le]
    constructor
    · rintro ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩
      refine ⟨(x 0 + 1) / 2, ⟨by linarith, by linarith⟩, (x 1 + 1) / 2, ⟨by linarith, by linarith⟩,
        plane_ext ?_ ?_⟩ <;>
        · simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
    · rintro ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl⟩
      simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma midpointPolygon_four_parallelogram_hull
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    let M := poly.midpointPolygon ℝ
    M.IsStrictlyPosConvex stdPlaneOrientation ∧
      LinearIndependent ℝ ![M 1 - M 0, M 3 - M 0] ∧
      M.hull ℝ = {M 0 + s • (M 1 - M 0) + t • (M 3 - M 0) |
        (s ∈ Set.Icc (0 : ℝ) 1) (t ∈ Set.Icc (0 : ℝ) 1)} := by
  set M := poly.midpointPolygon ℝ
  have hm10 : M 1 - M 0 = (2⁻¹ : ℝ) • (poly 2 - poly 0) := by
    simpa [M, vsub_eq_sub, invOf_eq_inv] using poly.midpointPolygon_four_vsub_zero_one (R := ℝ)
  have hm30 : M 3 - M 0 = (2⁻¹ : ℝ) • (poly 3 - poly 1) := by
    simpa [M, vsub_eq_sub, invOf_eq_inv] using poly.midpointPolygon_four_vsub_zero_three (R := ℝ)
  have hm21 : M 2 - M 1 = M 3 - M 0 := by
    simpa [M, vsub_eq_sub] using (poly.midpointPolygon_four_opposite_edges_eq (R := ℝ)).2.symm
  have hdiag : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 0) (poly 3 - poly 1) := by
    have harea := hpoly.signedArea_pos
    rw [poly.signedArea_four_eq_diag stdPlaneOrientation, vsub_eq_sub, vsub_eq_sub] at harea
    linarith
  have hd : 0 < stdPlaneOrientation.areaForm (M 1 - M 0) (M 3 - M 0) := by
    have heq : stdPlaneOrientation.areaForm (M 1 - M 0) (M 3 - M 0) =
        2⁻¹ * (2⁻¹ * stdPlaneOrientation.areaForm (poly 2 - poly 0) (poly 3 - poly 1)) := by
      rw [hm10, hm30]
      simp only [PiLp.smul_apply, smul_eq_mul, stdPlaneOrientation_areaForm_apply]
      ring
    rw [heq]
    positivity
  have hlin : LinearIndependent ℝ ![M 1 - M 0, M 3 - M 0] :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent).mp hd.ne'
  obtain ⟨hconv_box, hhull_box⟩ :=
    parallelogram_hull_of_areaForm_pos (M 0) (M 1 - M 0) (M 3 - M 0) hd
  have hM2 : M 0 + (M 1 - M 0) + (M 3 - M 0) = M 2 := by
    rw [← hm21]
    abel
  have hM_eq : (⟨![M 0, M 0 + (M 1 - M 0), M 0 + (M 1 - M 0) + (M 3 - M 0),
      M 0 + (M 3 - M 0)]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4) = M := by
    refine congrArg Polygon.mk (funext fun i ↦ ?_)
    fin_cases i
    · rfl
    · dsimp; module
    · exact hM2
    · dsimp; module
  rw [hM_eq] at hconv_box hhull_box
  exact ⟨hconv_box, hlin, hhull_box⟩

/-- **Varignon's theorem, part I**: for any proper convex quadrangle `Q`,
the convex hull of the edge midpoints of `Q` is a parallelogram. -/
theorem isParallelogram_convexHull_edgeMidpoints
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsProperQuadrangle Q) :
    IsParallelogram (convexHull ℝ (edgeMidpoints Q)) := by
  obtain ⟨poly, hpoly, rfl⟩ := isProperQuadrangle_iff_exists_strictlyPosConvex.mp hQ
  rw [edgeMidpoints_hull_of_isStrictlyPosConvex hpoly, ← hull_def]
  obtain ⟨-, hlin, hhull⟩ := midpointPolygon_four_parallelogram_hull hpoly
  exact ⟨poly.midpointPolygon ℝ 0, poly.midpointPolygon ℝ 1 - poly.midpointPolygon ℝ 0,
    poly.midpointPolygon ℝ 3 - poly.midpointPolygon ℝ 0, hlin, hhull⟩

/-- **Varignon's theorem, part II**: for any proper convex quadrangle
`Q`, the real Lebesgue area of `Q` is twice the real Lebesgue area of the midpoint parallelogram
`convexHull ℝ (edgeMidpoints Q)`. -/
theorem volumeReal_eq_two_mul_convexHull_edgeMidpoints
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsProperQuadrangle Q) :
    volume.real Q = 2 * volume.real (convexHull ℝ (edgeMidpoints Q)) := by
  obtain ⟨poly, hpoly, rfl⟩ := isProperQuadrangle_iff_exists_strictlyPosConvex.mp hQ
  rw [edgeMidpoints_hull_of_isStrictlyPosConvex hpoly, ← hull_def]
  obtain ⟨hM_conv, -, -⟩ := midpointPolygon_four_parallelogram_hull hpoly
  rw [hpoly.measureReal_hull_eq_signedArea, hM_conv.measureReal_hull_eq_signedArea,
    poly.two_mul_signedArea_midpointPolygon_four stdPlaneOrientation]

/-- **Affine normalization of parallelograms**: for every nondegenerate parallelogram `P` in
`EuclideanSpace ℝ (Fin 2)`, there exists an invertible affine equivalence `e` mapping `P` onto
`lInfBall`. -/
theorem exists_affineEquiv_image_eq_lInfBall
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsParallelogram P) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), e '' P = lInfBall := by
  obtain ⟨p₀, u, v, hlin, rfl⟩ := hP
  have hD : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    simpa [stdPlaneOrientation_areaForm_apply] using
      (stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent).mpr hlin
  let D : ℝ := u 0 * v 1 - u 1 * v 0
  have hD_inv : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ !₂[2 * (x 0 * v 1 - x 1 * v 0) / D, 2 * (u 0 * x 1 - u 1 * x 0) / D]
      map_add' := fun x y ↦ plane_ext
        (by simp only [PiLp.add_apply, Matrix.cons_val_zero]; ring)
        (by simp only [PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring)
      map_smul' := fun r x ↦ plane_ext
        (by simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, RingHom.id_apply]; ring)
        (by simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
              RingHom.id_apply]; ring)
      invFun := fun y ↦ (y 0 / 2) • u + (y 1 / 2) • v
      left_inv := fun x ↦ plane_ext
        (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
              Matrix.cons_val_one, div_eq_mul_inv]
            linear_combination x 0 * hD_inv)
        (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
              Matrix.cons_val_one, div_eq_mul_inv]
            linear_combination x 1 * hD_inv)
      right_inv := fun y ↦ plane_ext
        (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
              div_eq_mul_inv]
            linear_combination y 0 * hD_inv)
        (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
              Matrix.cons_val_one, div_eq_mul_inv]
            linear_combination y 1 * hD_inv) }
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineEquiv.vaddConst ℝ (-p₀)).trans
      (L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ !₂[-1, -1]))
  have hLu : L u = !₂[2, 0] := plane_ext
    (by simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
          div_eq_mul_inv]
        linear_combination (2 : ℝ) * hD_inv)
    (by simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
          Matrix.cons_val_zero]; ring)
  have hLv : L v = !₂[0, 2] := plane_ext
    (by simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
        ring)
    (by simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
          Matrix.cons_val_zero, div_eq_mul_inv]
        linear_combination (2 : ℝ) * hD_inv)
  have he_pt : ∀ s t : ℝ,
      e (p₀ + s • u + t • v) = !₂[-1, -1] + s • !₂[2, 0] + t • !₂[0, 2] := fun s t ↦ by
    have hsub : (p₀ + s • u + t • v) +ᵥ (-p₀) = s • u + t • v := by
      rw [vadd_eq_add]; abel
    simp only [e, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply, hsub,
      LinearEquiv.coe_toAffineEquiv, map_add, map_smul, hLu, hLv, vadd_eq_add]
    abel
  refine ⟨e, ?_⟩
  have hlInf : lInfBall =
      {!₂[-1, -1] + s • !₂[2, 0] + t • !₂[0, 2] |
        (s ∈ Set.Icc (0 : ℝ) 1) (t ∈ Set.Icc (0 : ℝ) 1)} := by
    ext x
    rw [mem_lInfBall_iff, abs_le, abs_le]
    constructor
    · rintro ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩
      refine ⟨(x 0 + 1) / 2, ⟨by linarith, by linarith⟩, (x 1 + 1) / 2, ⟨by linarith, by linarith⟩,
        plane_ext ?_ ?_⟩ <;>
        · simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
    · rintro ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl⟩
      simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hlInf]
  ext y
  constructor
  · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨s, hs, t, ht, (he_pt s t).symm⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨p₀ + s • u + t • v, ⟨s, hs, t, ht, rfl⟩, he_pt s t⟩

/-! ### 4. Separation Witnesses -/

private lemma exists_center_extremePoints_of_isParallelogram {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsParallelogram P) :
    ∃ w : EuclideanSpace ℝ (Fin 2), ∀ x ∈ P.extremePoints ℝ, w - x ∈ P.extremePoints ℝ := by
  obtain ⟨p₀, u, v, hlin, rfl⟩ := hP
  have hd_ne : stdPlaneOrientation.areaForm u v ≠ 0 :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent).mpr hlin
  have hverts :
      {p₀ + s • u + t • v | (s ∈ Set.Icc (0 : ℝ) 1) (t ∈ Set.Icc (0 : ℝ) 1)}.extremePoints ℝ =
      {p₀, p₀ + u, p₀ + u + v, p₀ + v} := by
    rcases lt_trichotomy 0 (stdPlaneOrientation.areaForm u v) with hd_pos | hd_eq | hd_neg
    · obtain ⟨hconv, hhull⟩ := parallelogram_hull_of_areaForm_pos p₀ u v hd_pos
      rw [← hhull, hconv.extremePoints_hull, vertexSet_mk_four]
    · exact (hd_ne hd_eq.symm).elim
    · have hd_swap : 0 < stdPlaneOrientation.areaForm v u := by
        rw [stdPlaneOrientation.areaForm_swap]; linarith
      obtain ⟨hconv, hhull⟩ := parallelogram_hull_of_areaForm_pos p₀ v u hd_swap
      have hset_eq : {p₀ + s • u + t • v | (s ∈ Set.Icc (0 : ℝ) 1) (t ∈ Set.Icc (0 : ℝ) 1)} =
          {p₀ + t • v + s • u | (t ∈ Set.Icc (0 : ℝ) 1) (s ∈ Set.Icc (0 : ℝ) 1)} := by
        ext x
        exact ⟨fun ⟨s, hs, t, ht, hx⟩ ↦ ⟨t, ht, s, hs, by rw [← hx]; abel⟩,
          fun ⟨t, ht, s, hs, hx⟩ ↦ ⟨s, hs, t, ht, by rw [← hx]; abel⟩⟩
      rw [hset_eq, ← hhull, hconv.extremePoints_hull, vertexSet_mk_four,
        show p₀ + v + u = p₀ + u + v by abel]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨(2 : ℝ) • p₀ + u + v, fun x hx ↦ ?_⟩
  rw [hverts] at hx ⊢
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (by module)))
  · exact Or.inr (Or.inr (Or.inr (by module)))
  · exact Or.inl (by module)
  · exact Or.inr (Or.inl (by module))

/-- **Separation witness**: there exists a proper convex quadrangle (the trapezoid with vertices
`(0, 0), (2, 0), (1, 1), (0, 1)`) that is not a parallelogram. -/
theorem exists_isProperQuadrangle_and_not_isParallelogram :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)), IsProperQuadrangle Q ∧ ¬ IsParallelogram Q := by
  let trap : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
    ⟨![!₂[0, 0], !₂[2, 0], !₂[1, 1], !₂[0, 1]]⟩
  have htrap : trap.IsStrictlyPosConvex stdPlaneOrientation := by
    refine isStrictlyPosConvex_four_of_areaForm_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [trap, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
          stdPlaneOrientation_areaForm_apply]
        norm_num
  refine ⟨trap.hull ℝ, isProperQuadrangle_iff_exists_strictlyPosConvex.mpr ⟨trap, htrap, rfl⟩,
    fun hpar ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_center_extremePoints_of_isParallelogram hpar
  rw [htrap.extremePoints_hull] at hw
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ trap.vertexSet ↔ z = !₂[0, 0] ∨ z = !₂[2, 0] ∨ z = !₂[1, 1] ∨ z = !₂[0, 1] := by
    intro z
    rw [show trap.vertexSet = _ from vertexSet_mk_four _ _ _ _]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hw0 : w ∈ trap.vertexSet := by
    have := hw !₂[0, 0] ((hmem _).mpr (Or.inl rfl))
    rwa [show !₂[0, 0] = (0 : EuclideanSpace ℝ (Fin 2)) from plane_ext (by simp) (by simp),
      sub_zero] at this
  have hnot_coord : ∀ (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      z ∈ trap.vertexSet → z i ≠ -2 ∧ z i ≠ -1 := by
    intro z i hz
    rcases (hmem z).mp hz with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp <;> norm_num
  rcases (hmem w).mp hw0 with rfl | rfl | rfl | rfl
  · exact (hnot_coord _ 0 (hw !₂[2, 0] ((hmem _).mpr (Or.inr (Or.inl rfl))))).1 (by simp)
  · exact (hnot_coord _ 1 (hw !₂[0, 1] ((hmem _).mpr (Or.inr (Or.inr (Or.inr rfl)))))).2 (by simp)
  · exact (hnot_coord _ 0 (hw !₂[2, 0] ((hmem _).mpr (Or.inr (Or.inl rfl))))).2 (by simp; norm_num)
  · exact (hnot_coord _ 0 (hw !₂[2, 0] ((hmem _).mpr (Or.inr (Or.inl rfl))))).1 (by simp)

/-- **Separation witness**: there exists a quadrangle (a triangle represented with a repeated fourth
vertex) that is not a proper convex quadrangle. -/
theorem exists_isQuadrangle_and_not_isProperQuadrangle :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)), IsQuadrangle Q ∧ ¬ IsProperQuadrangle Q := by
  let tri : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
    ⟨![!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[0, 1]]⟩
  refine ⟨tri.hull ℝ, ⟨tri, rfl⟩, fun hprop ↦ ?_⟩
  have hsub : (tri.hull ℝ).extremePoints ℝ ⊆ {!₂[0, 0], !₂[1, 0], !₂[0, 1]} := by
    refine (hull_def ℝ tri ▸ extremePoints_convexHull_subset).trans ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [tri]
  have hfin : ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by simp
  have hle3 : ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))).ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right (by simp) 1)) 1)
  have hle := (Set.ncard_le_ncard hsub hfin).trans hle3
  linarith [hprop.2.2]

end Papers.arxiv_2506_05185
