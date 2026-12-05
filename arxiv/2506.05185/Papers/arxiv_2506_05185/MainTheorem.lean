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

public import Papers.arxiv_2506_05185.BallBounds
public import Papers.arxiv_2506_05185.MidpointTouching
public import Papers.arxiv_2506_05185.Octagon

import PaperLib.Geometry.Convex.MinkowskiCaratheodory

/-!
# Minimum-Area Circumscribed Quadrangles: Ismailescu's Bound and Quantitative Improvement

Complete proofs of Ismailescu's upper bound and the main theorem of `arXiv:2506.05185`, together
with a counterexample verifying the source
erratum on line 166:

* **Normalized octagon and bounding box setup (`\eqref{eq:main_estimate}`)**: when a minimum-area
  circumscribed quadrangle $Q$ of a planar convex body $K$ is proper and normalized so that its
  edge-midpoint parallelogram is $\mathbb{B}_\infty^2$, extreme boundary points $v^1, v^2, w^1, w^2
  \in K$ define an axis-parallel box $Q'$ of area $x y \ge 8$ and an inscribed octagon
  $\mathcal{O} = \mathrm{conv}(\{v^1, v^2, w^1, w^2\} \cup \mathbb{B}_\infty^2) \subseteq K$ of
  area at least $x + y$.
* **Ismailescu's upper bound (`\label{prop:ismailescu}`, lines 156–197)**: every planar convex
  body $K \subset \mathbb{R}^2$ is contained in a quadrangle $Q \subset \mathbb{R}^2$ with
  $|Q| \le \sqrt{2} \, |K|$ (`exists_isQuadrangle_superset_volumeReal_le_sqrt_two_mul`).
* **Main quantitative stability theorem (`\label{thm:main}`, lines 103–106 & 667–808)**: every
  planar convex body $K \subset \mathbb{R}^2$ is contained in a quadrangle $Q \subset \mathbb{R}^2$
  with $|Q| < (1 - 2.6 \cdot 10^{-7}) \sqrt{2} \, |K|$
  (`exists_isQuadrangle_superset_volumeReal_lt`).
* **Source erratum witness**: `line166_crossPolytope_ne_lInfBall` shows that the coordinate set
  $\mathrm{conv}(\{(\pm 1, 0), (0, \pm 1)\})$ written on line 166 of the source TeX is the
  cross-polytope $\mathbb{B}_1^2$ rather than $\mathbb{B}_\infty^2 = [-1, 1]^2$.

## Main declarations

* `Papers.arxiv_2506_05185.exists_isQuadrangle_superset_volumeReal_le_sqrt_two_mul`
* `Papers.arxiv_2506_05185.exists_isQuadrangle_superset_volumeReal_lt`
* `Papers.arxiv_2506_05185.line166_crossPolytope_ne_lInfBall`
* `Papers.arxiv_2506_05185.exists_nonTrivial_convexBody_circumscribed_bound`

## Source correspondence

Corresponds to `MinimumAreaCircumscribedQuadrangles.tex`
(`arXiv:2506.05185`):
* Section 1 (`\label{thm:main}`, lines 103–106) and Section 4 (`\label{sec:main}`, lines 667–808):
  `exists_isQuadrangle_superset_volumeReal_lt`.
* Section 2 (`\label{prop:ismailescu}`, lines 156–197):
  `exists_isQuadrangle_superset_volumeReal_le_sqrt_two_mul`.

## Formalization Notes

On line 166 of `MinimumAreaCircumscribedQuadrangles.tex`, $P = \mathbb{B}_\infty^2$ is written as
$\mathrm{conv}(\{(\pm 1, 0), (0, \pm 1)\})$ instead of $\mathrm{conv}(\{(\pm 1, \pm 1)\})$;
formalized in `line166_crossPolytope_ne_lInfBall` and documented in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2506_05185

open MeasureTheory Set Convex Polygon EuclideanGeometry
open scoped ENNReal EuclideanGeometry Pointwise

/-! ### 1. Rectangles, Four-Wedge Octagon Area Lower Bound, and Normalized Setup -/

section SetupHelpers

private lemma plane_ext_main {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> assumption

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt
  have hpos : 0 < a + b := by linarith
  have hmul : 0 < (a - b) * (a + b) := mul_pos (sub_pos.mpr hlt) hpos
  linarith [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra! hle
  have hnn : 0 ≤ a + b := by linarith
  have hmul : 0 ≤ (a - b) * (a + b) := mul_nonneg (sub_nonneg.mpr hle) hnn
  linarith [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]

private lemma forall_fin_four_main {p : Fin 4 → Prop} :
    (∀ i : Fin 4, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma isStrictlyPosConvex_four_of_areaForm_pos_main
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

private noncomputable def rectPoly (a₁ b₁ a₂ b₂ : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[a₁, a₂], !₂[b₁, a₂], !₂[b₁, b₂], !₂[a₁, b₂]]⟩

private lemma rectPoly_zero (a₁ b₁ a₂ b₂ : ℝ) : rectPoly a₁ b₁ a₂ b₂ 0 = !₂[a₁, a₂] := rfl
private lemma rectPoly_one (a₁ b₁ a₂ b₂ : ℝ) : rectPoly a₁ b₁ a₂ b₂ 1 = !₂[b₁, a₂] := rfl
private lemma rectPoly_two (a₁ b₁ a₂ b₂ : ℝ) : rectPoly a₁ b₁ a₂ b₂ 2 = !₂[b₁, b₂] := rfl
private lemma rectPoly_three (a₁ b₁ a₂ b₂ : ℝ) : rectPoly a₁ b₁ a₂ b₂ 3 = !₂[a₁, b₂] := rfl

private lemma isStrictlyPosConvex_rectPoly {a₁ b₁ a₂ b₂ : ℝ} (hx : a₁ < b₁) (hy : a₂ < b₂) :
    (rectPoly a₁ b₁ a₂ b₂).IsStrictlyPosConvex stdPlaneOrientation := by
  have hxy : 0 < (b₁ - a₁) * (b₂ - a₂) := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
  refine isStrictlyPosConvex_four_of_areaForm_pos_main ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [rectPoly_zero, rectPoly_one, rectPoly_two, rectPoly_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
        stdPlaneOrientation_areaForm_apply]
      linarith

private lemma hull_rectPoly_eq {a₁ b₁ a₂ b₂ : ℝ} (hx : a₁ < b₁) (hy : a₂ < b₂) :
    (rectPoly a₁ b₁ a₂ b₂).hull ℝ = {x | a₁ ≤ x 0 ∧ x 0 ≤ b₁ ∧ a₂ ≤ x 1 ∧ x 1 ≤ b₂} := by
  have hconv := isStrictlyPosConvex_rectPoly hx hy
  rw [hconv.hull_eq_iInter_closedEdgeHalfPlane]
  have hx_pos : 0 < b₁ - a₁ := sub_pos.mpr hx
  have hy_pos : 0 < b₂ - a₂ := sub_pos.mpr hy
  ext z
  rw [Set.mem_iInter, forall_fin_four_main]
  simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
    rectPoly_zero, rectPoly_one, rectPoly_two, rectPoly_three, vsub_eq_sub, PiLp.sub_apply,
    stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have h0' : 0 ≤ (b₁ - a₁) * (z 1 - a₂) := by linarith
    have h1' : 0 ≤ (b₂ - a₂) * (b₁ - z 0) := by linarith
    have h2' : 0 ≤ (b₁ - a₁) * (b₂ - z 1) := by linarith
    have h3' : 0 ≤ (b₂ - a₂) * (z 0 - a₁) := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [nonneg_of_mul_nonneg_right h3' hy_pos]
    · linarith [nonneg_of_mul_nonneg_right h1' hy_pos]
    · linarith [nonneg_of_mul_nonneg_right h0' hx_pos]
    · linarith [nonneg_of_mul_nonneg_right h2' hx_pos]
  · rintro ⟨hz0a, hz0b, hz1a, hz1b⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma volumeReal_hull_rectPoly {a₁ b₁ a₂ b₂ : ℝ} (hx : a₁ < b₁) (hy : a₂ < b₂) :
    volume.real ((rectPoly a₁ b₁ a₂ b₂).hull ℝ) = (b₁ - a₁) * (b₂ - a₂) := by
  rw [(isStrictlyPosConvex_rectPoly hx hy).measureReal_hull_eq_signedArea,
    signedArea_four_eq_diag]
  simp only [rectPoly_zero, rectPoly_one, rectPoly_two, rectPoly_three, vsub_eq_sub,
    PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma hull_four_eq_convexHull_main (a b c d : EuclideanSpace ℝ (Fin 2)) :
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

private lemma volumeReal_leftWedge {v₁ : EuclideanSpace ℝ (Fin 2)}
    (hv₁₀ : v₁ 0 ≤ -1) (hv₁₁ : v₁ 1 ∈ Set.Icc (-1 : ℝ) 1) :
    volume.real (convexHull ℝ ({0, !₂[-1, 1], v₁, !₂[-1, -1]} :
      Set (EuclideanSpace ℝ (Fin 2)))) = -v₁ 0 := by
  rcases eq_or_lt_of_le hv₁₀ with hv1_eq | hv1_lt
  · have hv1_mem : v₁ ∈ convexHull ℝ ({0, !₂[-1, 1], !₂[-1, -1]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
      have hw : v₁ = (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) +
          ((1 + v₁ 1) / 2) • !₂[-1, 1] + ((1 - v₁ 1) / 2) • !₂[-1, -1] :=
        plane_ext_main (by simp [hv1_eq]; ring) (by simp; ring)
      have hmem := (convex_convexHull ℝ ({0, !₂[-1, 1], !₂[-1, -1]} :
          Set (EuclideanSpace ℝ (Fin 2)))).sum_mem
        (t := (Finset.univ : Finset (Fin 3)))
        (w := ![0, (1 + v₁ 1) / 2, (1 - v₁ 1) / 2])
        (z := ![0, !₂[-1, 1], !₂[-1, -1]])
        (fun i _ ↦ by
          fin_cases i
          · exact le_rfl
          · dsimp; linarith [hv₁₁.1]
          · dsimp; linarith [hv₁₁.2])
        (by simp [Fin.sum_univ_three]; ring)
        (fun i _ ↦ by
          fin_cases i
          · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
          · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      rw [Fin.sum_univ_three] at hmem
      dsimp at hmem
      convert hmem using 1
    have hset : convexHull ℝ ({0, !₂[-1, 1], v₁, !₂[-1, -1]} :
        Set (EuclideanSpace ℝ (Fin 2))) =
        convexHull ℝ ({0, !₂[-1, 1], !₂[-1, -1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
      · rintro _ (rfl | rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
        · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · exact hv1_mem
        · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      · rintro _ (rfl | rfl | rfl)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    let tri : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := ⟨![0, !₂[-1, 1], !₂[-1, -1]]⟩
    have ht0 : tri 0 = 0 := rfl
    have ht1 : tri 1 = !₂[-1, 1] := rfl
    have ht2 : tri 2 = !₂[-1, -1] := rfl
    have htri : tri.IsStrictlyPosConvex stdPlaneOrientation := by
      rw [isStrictlyPosConvex_iff]
      refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
      rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
      fin_cases i <;> fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, tri,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, PiLp.zero_apply,
          PiLp.sub_apply, stdPlaneOrientation_areaForm_apply] at hki hkr ⊢
      all_goals first
        | exact (hki rfl).elim
        | exact (hkr (by decide)).elim
        | norm_num
    have hhull : tri.hull ℝ = convexHull ℝ ({0, !₂[-1, 1], !₂[-1, -1]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [hull_def]; congr 1; ext x
      simp only [mem_vertexSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [tri] at hi ⊢ <;> tauto,
        fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
    rw [hset, ← hhull, htri.measureReal_hull_eq_signedArea, tri.signedArea_three]
    simp only [ht0, ht1, ht2, vsub_eq_sub, PiLp.zero_apply, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · let polyL : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![0, !₂[-1, 1], v₁, !₂[-1, -1]]⟩
    have hp0 : polyL 0 = 0 := rfl
    have hp1 : polyL 1 = !₂[-1, 1] := rfl
    have hp2 : polyL 2 = v₁ := rfl
    have hp3 : polyL 3 = !₂[-1, -1] := rfl
    have hpolyL : polyL.IsStrictlyPosConvex stdPlaneOrientation := by
      refine isStrictlyPosConvex_four_of_areaForm_pos_main ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        · simp only [hp0, hp1, hp2, hp3, PiLp.zero_apply, PiLp.sub_apply,
            stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith [hv₁₁.1, hv₁₁.2]
    rw [← hull_four_eq_convexHull_main, show (⟨![0, !₂[-1, 1], v₁, !₂[-1, -1]]⟩ :
        Polygon (EuclideanSpace ℝ (Fin 2)) 4) = polyL from rfl,
      hpolyL.measureReal_hull_eq_signedArea, signedArea_four_eq_diag]
    simp only [hp0, hp1, hp2, hp3, vsub_eq_sub, PiLp.zero_apply, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma line_diag_measure_zero :
    volume ({x : EuclideanSpace ℝ (Fin 2) | x 0 = x 1} ∪
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = -x 1}) = 0 := by
  have hline : ∀ s : ℝ, volume ({x : EuclideanSpace ℝ (Fin 2) | x 1 = s * x 0}) = 0 := by
    intro s
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun y ↦ !₂[y 0, s * y 0]
        map_add' := fun x y ↦ plane_ext_main (by simp) (by simp; ring)
        map_smul' := fun r x ↦ plane_ext_main (by simp) (by simp; ring) }
    have hdet : LinearMap.det L = 0 := by
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
      refine ⟨!₂[0, 1], ?_, ?_⟩
      · rw [LinearMap.mem_ker]; simp [L]
      · intro h0; have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0; simp at this
    have hsub : {x : EuclideanSpace ℝ (Fin 2) | x 1 = s * x 0} ⊆ L '' Set.univ := by
      intro x hx
      refine ⟨x, Set.mem_univ x, plane_ext_main rfl ?_⟩
      simp [L, show x 1 = s * x 0 from hx]
    have hL0 : volume (L '' Set.univ) = 0 := by
      rw [Measure.addHaar_image_linearMap, hdet, abs_zero, ENNReal.ofReal_zero, zero_mul]
    exact le_antisymm ((measure_mono hsub).trans (le_of_eq hL0)) zero_le
  have h1 : {x : EuclideanSpace ℝ (Fin 2) | x 0 = x 1} =
      {x : EuclideanSpace ℝ (Fin 2) | x 1 = 1 * x 0} := by
    ext x; simp [eq_comm]
  have h2 : {x : EuclideanSpace ℝ (Fin 2) | x 0 = -x 1} =
      {x : EuclideanSpace ℝ (Fin 2) | x 1 = (-1) * x 0} := by
    ext x; simp only [Set.mem_ofPred_eq, neg_mul, one_mul]; constructor <;> intro h <;> linarith
  rw [h1, h2]
  exact measure_union_null (hline 1) (hline (-1))

private lemma volumeReal_union_of_inter_eq_zero {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompact A) (hB : IsCompact B) (hAB : volume (A ∩ B) = 0) :
    volume.real (A ∪ B) = volume.real A + volume.real B := by
  have h := measure_union_add_inter A hB.measurableSet (μ := volume)
  rw [hAB, add_zero] at h
  simp only [measureReal_def, h, ENNReal.toReal_add hA.measure_lt_top.ne hB.measure_lt_top.ne]

private lemma continuous_coord (i : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  Metric.continuous_iff.mpr fun p ε hε ↦ ⟨ε, hε, fun q hq ↦ by
    rw [dist_eq_norm] at hq
    rw [Real.dist_eq, ← PiLp.sub_apply]
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q - p) i).trans_lt hq⟩

private lemma isCompact_insert_lInfBall (v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (convexHull ℝ ({v₁, v₂, w₁, w₂} ∪ lInfBall)) := by
  have heq : convexHull ℝ ({v₁, v₂, w₁, w₂} ∪ lInfBall) =
      convexHull ℝ ({v₁, v₂, w₁, w₂, !₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    have hlInf_eq : lInfBall =
        convexHull ℝ ({!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← hull_lInfSquarePolygon, lInfSquarePolygon_def, hull_four_eq_convexHull_main]
    refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_min ?_ (convex_convexHull ℝ _))
    · rintro z (hz | hz)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl <;>
          exact subset_convexHull ℝ _ (by simp)
      · rw [hlInf_eq] at hz
        exact convexHull_mono (fun y hy ↦ by simp at hy ⊢; tauto) hz
    · rintro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (Or.inl (by simp))
      · exact subset_convexHull ℝ _ (Or.inl (by simp))
      · exact subset_convexHull ℝ _ (Or.inl (by simp))
      · exact subset_convexHull ℝ _ (Or.inl (by simp))
      · exact subset_convexHull ℝ _ (Or.inr (by simp))
      · exact subset_convexHull ℝ _ (Or.inr (by simp))
      · exact subset_convexHull ℝ _ (Or.inr (by simp))
      · exact subset_convexHull ℝ _ (Or.inr (by simp))
  rw [heq]
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)

private lemma area_le_octagon_hull {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hv₁₁ : v₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hv₂₀ : v₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hw₁₁ : w₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hw₂₀ : w₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hv₁₀ : v₁ 0 ≤ -1) (hv₂₁ : v₂ 1 ≤ -1) (hw₁₀ : 1 ≤ w₁ 0) (hw₂₁ : 1 ≤ w₂ 1) :
    (w₁ 0 - v₁ 0) + (w₂ 1 - v₂ 1) ≤
      volume.real (convexHull ℝ ({v₁, v₂, w₁, w₂} ∪ lInfBall)) := by
  let O := convexHull ℝ ({v₁, v₂, w₁, w₂} ∪ lInfBall)
  let WL := convexHull ℝ ({0, !₂[-1, 1], v₁, !₂[-1, -1]} : Set (EuclideanSpace ℝ (Fin 2)))
  let WB := convexHull ℝ ({0, !₂[-1, -1], v₂, !₂[1, -1]} : Set (EuclideanSpace ℝ (Fin 2)))
  let WR := convexHull ℝ ({0, !₂[1, -1], w₁, !₂[1, 1]} : Set (EuclideanSpace ℝ (Fin 2)))
  let WT := convexHull ℝ ({0, !₂[1, 1], w₂, !₂[-1, 1]} : Set (EuclideanSpace ℝ (Fin 2)))
  have hc00 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ lInfBall := zero_mem_lInfBall
  have hc11 : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ lInfBall := by simp
  have hcm11 : (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ lInfBall := by simp
  have hcm1m1 : (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) ∈ lInfBall := by simp
  have hc1m1 : (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)) ∈ lInfBall := by simp
  have hO_conv : Convex ℝ O := convex_convexHull ℝ _
  have hWL_sub : WL ⊆ O := by
    refine convexHull_min ?_ hO_conv
    rintro _ (rfl | rfl | rfl | rfl)
    · exact subset_convexHull ℝ _ (Or.inr hc00)
    · exact subset_convexHull ℝ _ (Or.inr hcm11)
    · exact subset_convexHull ℝ _ (Or.inl (by simp))
    · exact subset_convexHull ℝ _ (Or.inr hcm1m1)
  have hWB_sub : WB ⊆ O := by
    refine convexHull_min ?_ hO_conv
    rintro _ (rfl | rfl | rfl | rfl)
    · exact subset_convexHull ℝ _ (Or.inr hc00)
    · exact subset_convexHull ℝ _ (Or.inr hcm1m1)
    · exact subset_convexHull ℝ _ (Or.inl (by simp))
    · exact subset_convexHull ℝ _ (Or.inr hc1m1)
  have hWR_sub : WR ⊆ O := by
    refine convexHull_min ?_ hO_conv
    rintro _ (rfl | rfl | rfl | rfl)
    · exact subset_convexHull ℝ _ (Or.inr hc00)
    · exact subset_convexHull ℝ _ (Or.inr hc1m1)
    · exact subset_convexHull ℝ _ (Or.inl (by simp))
    · exact subset_convexHull ℝ _ (Or.inr hc11)
  have hWT_sub : WT ⊆ O := by
    refine convexHull_min ?_ hO_conv
    rintro _ (rfl | rfl | rfl | rfl)
    · exact subset_convexHull ℝ _ (Or.inr hc00)
    · exact subset_convexHull ℝ _ (Or.inr hc11)
    · exact subset_convexHull ℝ _ (Or.inl (by simp))
    · exact subset_convexHull ℝ _ (Or.inr hcm11)
  have himg_conv : ∀ (φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (s : Set (EuclideanSpace ℝ (Fin 2))), φ '' convexHull ℝ s = convexHull ℝ (φ '' s) := by
    intro φ s
    simpa using φ.toLinearEquiv.toLinearMap.image_convexHull s
  have hWB_eq : WB = swapXY '' convexHull ℝ ({0, !₂[-1, 1], swapXY v₂, !₂[-1, -1]} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp [WB]
    rw [himg_conv]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | hx | rfl)
      · exact ⟨0, Or.inl rfl, plane_ext_main (by simp) (by simp)⟩
      · exact ⟨!₂[-1, -1], Or.inr (Or.inr (Or.inr rfl)), plane_ext_main (by simp) (by simp)⟩
      · exact ⟨swapXY v₂, Or.inr (Or.inr (Or.inl rfl)), hx ▸ swapXY_swapXY v₂⟩
      · exact ⟨!₂[-1, 1], Or.inr (Or.inl rfl), plane_ext_main (by simp) (by simp)⟩
    · rintro ⟨y, rfl | rfl | hy | rfl, rfl⟩
      · exact Or.inl (plane_ext_main (by simp) (by simp))
      · exact Or.inr (Or.inr (Or.inr (plane_ext_main (by simp) (by simp))))
      · exact Or.inr (Or.inr (Or.inl (by rw [hy, swapXY_swapXY])))
      · exact Or.inr (Or.inl (plane_ext_main (by simp) (by simp)))
  have hWR_eq : WR = reflectX '' convexHull ℝ ({0, !₂[-1, 1], reflectX w₁, !₂[-1, -1]} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp [WR]
    rw [himg_conv]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | hx | rfl)
      · exact ⟨0, Or.inl rfl, plane_ext_main (by simp) (by simp)⟩
      · exact ⟨!₂[-1, -1], Or.inr (Or.inr (Or.inr rfl)), plane_ext_main (by simp) (by simp)⟩
      · exact ⟨reflectX w₁, Or.inr (Or.inr (Or.inl rfl)), hx ▸ reflectX_reflectX w₁⟩
      · exact ⟨!₂[-1, 1], Or.inr (Or.inl rfl), plane_ext_main (by simp) (by simp)⟩
    · rintro ⟨y, rfl | rfl | hy | rfl, rfl⟩
      · exact Or.inl (plane_ext_main (by simp) (by simp))
      · exact Or.inr (Or.inr (Or.inr (plane_ext_main (by simp) (by simp))))
      · exact Or.inr (Or.inr (Or.inl (by rw [hy, reflectX_reflectX])))
      · exact Or.inr (Or.inl (plane_ext_main (by simp) (by simp)))
  let w₂' := reflectX (swapXY w₂)
  have hWT_eq : WT = swapXY '' (reflectX '' convexHull ℝ ({0, !₂[-1, 1], w₂', !₂[-1, -1]} :
      Set (EuclideanSpace ℝ (Fin 2)))) := by
    dsimp [WT]
    rw [himg_conv, himg_conv]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, ⟨0, Or.inl rfl, plane_ext_main (by simp) (by simp)⟩,
          plane_ext_main (by simp) (by simp)⟩
      · exact ⟨!₂[1, 1], ⟨!₂[-1, 1], Or.inr (Or.inl rfl), plane_ext_main (by simp) (by simp)⟩,
          plane_ext_main (by simp) (by simp)⟩
      · exact ⟨reflectX w₂', ⟨w₂', Or.inr (Or.inr (Or.inl rfl)), rfl⟩, by
          dsimp [w₂']; rw [reflectX_reflectX, swapXY_swapXY]⟩
      · exact ⟨!₂[1, -1], ⟨!₂[-1, -1], Or.inr (Or.inr (Or.inr rfl)),
          plane_ext_main (by simp) (by simp)⟩, plane_ext_main (by simp) (by simp)⟩
    · rintro ⟨_, ⟨y, rfl | rfl | rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inl (plane_ext_main (by simp) (by simp))
      · exact Or.inr (Or.inl (plane_ext_main (by simp) (by simp)))
      · exact Or.inr (Or.inr (Or.inl (by dsimp [w₂']; rw [reflectX_reflectX, swapXY_swapXY])))
      · exact Or.inr (Or.inr (Or.inr (plane_ext_main (by simp) (by simp))))
  have hvol_WL : volume.real WL = -v₁ 0 := volumeReal_leftWedge hv₁₀ hv₁₁
  have hvol_WB : volume.real WB = -v₂ 1 := by
    rw [hWB_eq, volumeReal_image_linearIsometryEquiv,
      volumeReal_leftWedge (by simpa using hv₂₁) hv₂₀]
    simp
  have hvol_WR : volume.real WR = w₁ 0 := by
    rw [hWR_eq, volumeReal_image_linearIsometryEquiv,
      volumeReal_leftWedge (v₁ := reflectX w₁)
        (by simp only [Fin.isValue, reflectX_apply_zero, neg_le_neg_iff]; exact hw₁₀)
        (by simpa using hw₁₁)]
    simp
  have hvol_WT : volume.real WT = w₂ 1 := by
    rw [hWT_eq, volumeReal_image_linearIsometryEquiv, volumeReal_image_linearIsometryEquiv,
      volumeReal_leftWedge (v₁ := w₂') (by simp [w₂']; linarith) (by simpa [w₂'] using hw₂₀)]
    simp [w₂']
  have hWL_comp : IsCompact WL := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
  have hWB_comp : IsCompact WB := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
  have hWR_comp : IsCompact WR := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
  have hWT_comp : IsCompact WT := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
  let ConeL : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 0 ∧ x 0 ≤ x 1 ∧ x 0 ≤ -x 1}
  let ConeB : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ≤ 0 ∧ x 1 ≤ x 0 ∧ x 1 ≤ -x 0}
  let ConeR : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 1 ≤ x 0 ∧ -x 1 ≤ x 0}
  let ConeT : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 1 ∧ x 0 ≤ x 1 ∧ -x 0 ≤ x 1}
  have hWL_cone : WL ⊆ ConeL := by
    refine convexHull_min ?_ fun x hx y hy a b ha hb _ ↦ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;>
        refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [hv₁₀, hv₁₁.1, hv₁₁.2]
    · simp only [ConeL, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hWB_cone : WB ⊆ ConeB := by
    refine convexHull_min ?_ fun x hx y hy a b ha hb _ ↦ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;>
        refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [hv₂₁, hv₂₀.1, hv₂₀.2]
    · simp only [ConeB, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hWR_cone : WR ⊆ ConeR := by
    refine convexHull_min ?_ fun x hx y hy a b ha hb _ ↦ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;>
        refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [hw₁₀, hw₁₁.1, hw₁₁.2]
    · simp only [ConeR, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hWT_cone : WT ⊆ ConeT := by
    refine convexHull_min ?_ fun x hx y hy a b ha hb _ ↦ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;>
        refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [hw₂₁, hw₂₀.1, hw₂₀.2]
    · simp only [ConeT, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  let N := {x : EuclideanSpace ℝ (Fin 2) | x 0 = x 1} ∪
    {x : EuclideanSpace ℝ (Fin 2) | x 0 = -x 1}
  have hN_zero : volume N = 0 := line_diag_measure_zero
  have hLB : volume (WL ∩ WB) = 0 :=
    measure_mono_null (fun x ⟨hxL, hxB⟩ ↦ Or.inl (by
      have := hWL_cone hxL; have := hWB_cone hxB
      simp only [ConeL, ConeB, Set.mem_ofPred_eq] at *; linarith)) hN_zero
  have hLR : volume (WL ∩ WR) = 0 :=
    measure_mono_null (fun x ⟨hxL, hxR⟩ ↦ Or.inl (by
      have := hWL_cone hxL; have := hWR_cone hxR
      simp only [ConeL, ConeR, Set.mem_ofPred_eq] at *; linarith)) hN_zero
  have hLT : volume (WL ∩ WT) = 0 :=
    measure_mono_null (fun x ⟨hxL, hxT⟩ ↦ Or.inr (by
      have := hWL_cone hxL; have := hWT_cone hxT
      simp only [ConeL, ConeT, Set.mem_ofPred_eq] at *; linarith)) hN_zero
  have hBR : volume (WB ∩ WR) = 0 :=
    measure_mono_null (fun x ⟨hxB, hxR⟩ ↦ Or.inr (by
      have := hWB_cone hxB; have := hWR_cone hxR
      simp only [ConeB, ConeR, Set.mem_ofPred_eq] at *; linarith)) hN_zero
  have hBT : volume (WB ∩ WT) = 0 :=
    measure_mono_null (fun x ⟨hxB, hxT⟩ ↦ Or.inl (by
      have := hWB_cone hxB; have := hWT_cone hxT
      simp only [ConeB, ConeT, Set.mem_ofPred_eq] at *; linarith)) hN_zero
  have hRT : volume (WR ∩ WT) = 0 :=
    measure_mono_null (fun x ⟨hxR, hxT⟩ ↦ Or.inl (by
      have := hWR_cone hxR; have := hWT_cone hxT
      simp only [ConeR, ConeT, Set.mem_ofPred_eq] at *; linarith)) hN_zero
  have hu1 : volume.real (WL ∪ WB) = volume.real WL + volume.real WB :=
    volumeReal_union_of_inter_eq_zero hWL_comp hWB_comp hLB
  have hu2 : volume.real ((WL ∪ WB) ∪ WR) = volume.real (WL ∪ WB) + volume.real WR := by
    refine volumeReal_union_of_inter_eq_zero (hWL_comp.union hWB_comp) hWR_comp ?_
    rw [Set.union_inter_distrib_right]
    exact measure_union_null hLR hBR
  have hu3 : volume.real (((WL ∪ WB) ∪ WR) ∪ WT) =
      volume.real ((WL ∪ WB) ∪ WR) + volume.real WT := by
    refine volumeReal_union_of_inter_eq_zero ((hWL_comp.union hWB_comp).union hWR_comp) hWT_comp ?_
    rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
    exact measure_union_null (measure_union_null hLT hBT) hRT
  have hO_comp : IsCompact O := isCompact_insert_lInfBall v₁ v₂ w₁ w₂
  have hmono := measureReal_mono
    (Set.union_subset (Set.union_subset (Set.union_subset hWL_sub hWB_sub) hWR_sub) hWT_sub)
    (hO_comp.measure_lt_top (μ := volume)).ne
  linarith

private lemma exists_normalized_octagon_setup
    {K Q : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K)
    (hQ : IsProperQuadrangle Q) (hmin : IsMinAreaCircumscribedQuadrangle K Q)
    (hmid : edgeMidpoints Q = lInfBall.extremePoints ℝ) :
    ∃ v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2),
      v₁ ∈ K ∧ v₂ ∈ K ∧ w₁ ∈ K ∧ w₂ ∈ K ∧
      v₁ 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ v₂ 0 ∈ Set.Icc (-1 : ℝ) 1 ∧
      w₁ 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ w₂ 0 ∈ Set.Icc (-1 : ℝ) 1 ∧
      v₁ 0 ≤ -1 ∧ v₂ 1 ≤ -1 ∧ 1 ≤ w₁ 0 ∧ 1 ≤ w₂ 1 ∧
      lInfBall ⊆ K ∧
      volume.real Q = 8 ∧
      8 ≤ (w₁ 0 - v₁ 0) * (w₂ 1 - v₂ 1) ∧
      (w₁ 0 - v₁ 0) + (w₂ 1 - v₂ 1) ≤
        volume.real (convexHull ℝ ({v₁, v₂, w₁, w₂} ∪ lInfBall)) := by
  have hlInf_K : lInfBall ⊆ K := by
    have h1 : convexHull ℝ (edgeMidpoints Q) ⊆ convexHull ℝ K :=
      convexHull_mono (edgeMidpoints_subset_of_isMinAreaCircumscribedQuadrangle hK hQ hmin)
    rw [hK.convex.convexHull_eq, hmid] at h1
    rwa [_root_.IsCompact.convexHull_extremePoints
      isProperQuadrangle_lInfBall.2.1 isProperQuadrangle_lInfBall.1] at h1
  have hvolQ : volume.real Q = 8 := by
    rw [volumeReal_eq_two_mul_convexHull_edgeMidpoints hQ, hmid,
      _root_.IsCompact.convexHull_extremePoints
        isProperQuadrangle_lInfBall.2.1 isProperQuadrangle_lInfBall.1,
      volumeReal_lInfBall]
    norm_num
  have hcont0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := continuous_coord 0
  have hcont1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := continuous_coord 1
  obtain ⟨u₁, hu₁K, hu₁_min⟩ :=
    hK.isCompact.exists_isMinOn hK.nonempty hcont0.continuousOn
  obtain ⟨z₁, hz₁K, hz₁_max⟩ :=
    hK.isCompact.exists_isMaxOn hK.nonempty hcont0.continuousOn
  obtain ⟨u₂, hu₂K, hu₂_min⟩ :=
    hK.isCompact.exists_isMinOn hK.nonempty hcont1.continuousOn
  obtain ⟨z₂, hz₂K, hz₂_max⟩ :=
    hK.isCompact.exists_isMaxOn hK.nonempty hcont1.continuousOn
  have hm10_K : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ K := hlInf_K (by simp)
  have hp10_K : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ K := hlInf_K (by simp)
  have h0m1_K : (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) ∈ K := hlInf_K (by simp)
  have h0p1_K : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ K := hlInf_K (by simp)
  have hu₁0 : u₁ 0 ≤ -1 := by simpa using hu₁_min hm10_K
  have hz₁0 : 1 ≤ z₁ 0 := by simpa using hz₁_max hp10_K
  have hu₂1 : u₂ 1 ≤ -1 := by simpa using hu₂_min h0m1_K
  have hz₂1 : 1 ≤ z₂ 1 := by simpa using hz₂_max h0p1_K
  have hex_v₁ : ∃ v₁ ∈ K, v₁ 0 = u₁ 0 ∧ v₁ 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases eq_or_lt_of_le hu₁0 with h_eq | h_lt
    · exact ⟨!₂[-1, 0], hm10_K, by simp [h_eq], by simp⟩
    · have hslab := abs_fst_le_one_or_abs_snd_le_one_of_edgeMidpoints_eq hQ hmid (hmin.subset hu₁K)
      rcases hslab with h0 | h1
      · linarith [(abs_le.mp h0).1]
      · exact ⟨u₁, hu₁K, rfl, abs_le.mp h1⟩
  have hex_v₂ : ∃ v₂ ∈ K, v₂ 1 = u₂ 1 ∧ v₂ 0 ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases eq_or_lt_of_le hu₂1 with h_eq | h_lt
    · exact ⟨!₂[0, -1], h0m1_K, by simp [h_eq], by simp⟩
    · have hslab := abs_fst_le_one_or_abs_snd_le_one_of_edgeMidpoints_eq hQ hmid (hmin.subset hu₂K)
      rcases hslab with h0 | h1
      · exact ⟨u₂, hu₂K, rfl, abs_le.mp h0⟩
      · linarith [(abs_le.mp h1).1]
  have hex_w₁ : ∃ w₁ ∈ K, w₁ 0 = z₁ 0 ∧ w₁ 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases eq_or_lt_of_le hz₁0 with h_eq | h_lt
    · exact ⟨!₂[1, 0], hp10_K, by simp [h_eq], by simp⟩
    · have hslab := abs_fst_le_one_or_abs_snd_le_one_of_edgeMidpoints_eq hQ hmid (hmin.subset hz₁K)
      rcases hslab with h0 | h1
      · linarith [(abs_le.mp h0).2]
      · exact ⟨z₁, hz₁K, rfl, abs_le.mp h1⟩
  have hex_w₂ : ∃ w₂ ∈ K, w₂ 1 = z₂ 1 ∧ w₂ 0 ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases eq_or_lt_of_le hz₂1 with h_eq | h_lt
    · exact ⟨!₂[0, 1], h0p1_K, by simp [h_eq], by simp⟩
    · have hslab := abs_fst_le_one_or_abs_snd_le_one_of_edgeMidpoints_eq hQ hmid (hmin.subset hz₂K)
      rcases hslab with h0 | h1
      · exact ⟨z₂, hz₂K, rfl, abs_le.mp h0⟩
      · linarith [(abs_le.mp h1).2]
  obtain ⟨v₁, hv₁K, hv₁_eq, hv₁₁⟩ := hex_v₁
  obtain ⟨v₂, hv₂K, hv₂_eq, hv₂₀⟩ := hex_v₂
  obtain ⟨w₁, hw₁K, hw₁_eq, hw₁₁⟩ := hex_w₁
  obtain ⟨w₂, hw₂K, hw₂_eq, hw₂₀⟩ := hex_w₂
  have hv₁₀ : v₁ 0 ≤ -1 := hv₁_eq ▸ hu₁0
  have hv₂₁ : v₂ 1 ≤ -1 := hv₂_eq ▸ hu₂1
  have hw₁₀ : 1 ≤ w₁ 0 := hw₁_eq ▸ hz₁0
  have hw₂₁ : 1 ≤ w₂ 1 := hw₂_eq ▸ hz₂1
  have hx_lt : v₁ 0 < w₁ 0 := by linarith
  have hy_lt : v₂ 1 < w₂ 1 := by linarith
  let Q' := (rectPoly (v₁ 0) (w₁ 0) (v₂ 1) (w₂ 1)).hull ℝ
  have hK_Q' : K ⊆ Q' := by
    dsimp [Q']
    rw [hull_rectPoly_eq hx_lt hy_lt]
    intro z hz
    exact ⟨hv₁_eq ▸ hu₁_min hz, hw₁_eq ▸ hz₁_max hz,
      hv₂_eq ▸ hu₂_min hz, hw₂_eq ▸ hz₂_max hz⟩
  have hbox_ge : 8 ≤ (w₁ 0 - v₁ 0) * (w₂ 1 - v₂ 1) := by
    have hle := hmin.volumeReal_le ⟨_, rfl⟩ hK_Q'
    rw [hvolQ, volumeReal_hull_rectPoly hx_lt hy_lt] at hle
    exact hle
  exact ⟨v₁, v₂, w₁, w₂, hv₁K, hv₂K, hw₁K, hw₂K, hv₁₁, hv₂₀, hw₁₁, hw₂₀,
    hv₁₀, hv₂₁, hw₁₀, hw₂₁, hlInf_K, hvolQ, hbox_ge,
    area_le_octagon_hull hv₁₁ hv₂₀ hw₁₁ hw₂₀ hv₁₀ hv₂₁ hw₁₀ hw₂₁⟩

private lemma exists_normalized_proper_minQuadrangle
    {K Q₀ : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K)
    (hQ₀ : IsProperQuadrangle Q₀) (hmin₀ : IsMinAreaCircumscribedQuadrangle K Q₀) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsConvexBody (e '' K) ∧
      IsProperQuadrangle (e '' Q₀) ∧
      IsMinAreaCircumscribedQuadrangle (e '' K) (e '' Q₀) ∧
      edgeMidpoints (e '' Q₀) = lInfBall.extremePoints ℝ := by
  have hP₀ : IsParallelogram (convexHull ℝ (edgeMidpoints Q₀)) :=
    isParallelogram_convexHull_edgeMidpoints hQ₀
  obtain ⟨e, heP⟩ := exists_affineEquiv_image_eq_lInfBall hP₀
  have hQ' : IsProperQuadrangle (e '' Q₀) := hQ₀.image_affineEquiv e
  obtain ⟨poly, hpoly, hpoly_eq⟩ := isProperQuadrangle_iff_exists_strictlyPosConvex.mp hQ'
  have hmid_fin : (edgeMidpoints (e '' Q₀)).Finite := by
    rw [← hpoly_eq, edgeMidpoints_hull_of_isStrictlyPosConvex hpoly]
    exact Set.finite_range _
  have hmid_card : (edgeMidpoints (e '' Q₀)).ncard ≤ 4 := by
    rw [← hpoly_eq, edgeMidpoints_hull_of_isStrictlyPosConvex hpoly, vertexSet_def,
      ← Set.image_univ]
    exact (Set.ncard_image_le (s := (Set.univ : Set (Fin 4)))).trans (by simp)
  have hext_sub : lInfBall.extremePoints ℝ ⊆ edgeMidpoints (e '' Q₀) := by
    have himg_hull : e '' convexHull ℝ (edgeMidpoints Q₀) =
        convexHull ℝ (edgeMidpoints (e '' Q₀)) := by
      have hmap : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ''
          convexHull ℝ (edgeMidpoints Q₀) =
          e.toAffineMap '' convexHull ℝ (edgeMidpoints Q₀) := rfl
      rw [hmap, AffineMap.image_convexHull]
      have hmap2 : e.toAffineMap '' edgeMidpoints Q₀ =
          (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' edgeMidpoints Q₀ := rfl
      rw [hmap2, ← edgeMidpoints_image_affineEquiv]
    rw [← heP, himg_hull]
    exact extremePoints_convexHull_subset
  have hmid_eq : edgeMidpoints (e '' Q₀) = lInfBall.extremePoints ℝ :=
    (Set.eq_of_subset_of_ncard_le hext_sub
      (isProperQuadrangle_lInfBall.2.2 ▸ hmid_card) hmid_fin).symm
  exact ⟨e, hK.image_affineEquiv e, hQ',
    (isMinAreaCircumscribedQuadrangle_image_affineEquiv_iff e K Q₀).mpr hmin₀, hmid_eq⟩

private lemma pullback_quadrangle_bound
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {K Q_norm : Set (EuclideanSpace ℝ (Fin 2))} (hQ_norm : IsQuadrangle Q_norm)
    (hsub : (e '' K) ⊆ Q_norm) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q ∧ K ⊆ Q ∧ e '' Q = Q_norm := by
  refine ⟨e.symm.toAffineMap '' Q_norm, hQ_norm.image_affineMap e.symm.toAffineMap,
    fun x hx ↦ ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩, ?_⟩
  ext y
  exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
    fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩

end SetupHelpers

/-! ### 2. Ismailescu's Upper Bound -/

/-- **Ismailescu's upper bound (`\label{prop:ismailescu}`, lines 156–197)**: for every planar
convex body $K \subset \mathbb{R}^2$, there exists a quadrangle $Q \subset \mathbb{R}^2$
containing $K$ with real Lebesgue area at most $\sqrt{2} \, |K|$. -/
theorem exists_isQuadrangle_superset_volumeReal_le_sqrt_two_mul
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q ∧ K ⊆ Q ∧ volume.real Q ≤ Real.sqrt 2 * volume.real K := by
  obtain ⟨Q₀, hmin₀⟩ := exists_isMinAreaCircumscribedQuadrangle hK
  by_cases hprop : IsProperQuadrangle Q₀
  · obtain ⟨e, hK', hQ', hmin', hmid'⟩ := exists_normalized_proper_minQuadrangle hK hprop hmin₀
    obtain ⟨v₁, v₂, w₁, w₂, hv₁K, hv₂K, hw₁K, hw₂K, _, _, _, _,
      _, _, _, _, hlInf_K', hvolQ', hbox_ge, hoct_ge⟩ :=
      exists_normalized_octagon_setup hK' hQ' hmin' hmid'
    let O := convexHull ℝ ({v₁, v₂, w₁, w₂} ∪ lInfBall)
    have hO_sub : O ⊆ e '' K := by
      refine convexHull_min ?_ hK'.convex
      rintro z (hz | hz)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · exact hlInf_K' hz
    have hoct_le_K : volume.real O ≤ volume.real (e '' K) :=
      measureReal_mono hO_sub hK'.volume_ne_top
    set x := w₁ 0 - v₁ 0
    set y := w₂ 1 - v₂ 1
    have hxy_nn : 0 ≤ x + y := by linarith [show (0 : ℝ) ≤ volume.real O from measureReal_nonneg]
    have hamgm : 32 ≤ (volume.real (e '' K)) ^ 2 := by
      have h1 : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
      have h2 : (x + y) ^ 2 ≤ (volume.real (e '' K)) ^ 2 := by
        nlinarith [show x + y ≤ volume.real (e '' K) from hoct_ge.trans hoct_le_K]
      linarith
    have h8_le : 8 ≤ Real.sqrt 2 * volume.real (e '' K) := by
      have hsq : (8 : ℝ) ^ 2 ≤ (Real.sqrt 2 * volume.real (e '' K)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        linarith
      exact le_of_sq_le_sq_nonneg (by positivity) hsq
    obtain ⟨Q, hQ_quad, hKQ, heQ⟩ := pullback_quadrangle_bound e hQ'.isQuadrangle hmin'.subset
    have hdet_ne : LinearMap.det e.linear.toLinearMap ≠ 0 := by
      intro h0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, e.linear.ker] at h0
      exact h0 rfl
    have hdet_pos : 0 < |LinearMap.det e.linear.toLinearMap| := abs_pos.mpr hdet_ne
    refine ⟨Q, hQ_quad, hKQ, ?_⟩
    have hscaled : |LinearMap.det e.linear.toLinearMap| * volume.real Q ≤
        |LinearMap.det e.linear.toLinearMap| * (Real.sqrt 2 * volume.real K) := by
      have h1 : volume.real (e '' Q) = 8 := heQ ▸ hvolQ'
      rw [volumeReal_image_affineEquiv] at h1
      rw [volumeReal_image_affineEquiv] at h8_le
      linarith
    exact le_of_mul_le_mul_left hscaled hdet_pos
  · have hQK : Q₀ = K :=
      eq_of_isMinAreaCircumscribedQuadrangle_not_isProperQuadrangle hK hmin₀ hprop
    refine ⟨Q₀, hmin₀.isQuadrangle, hmin₀.subset, ?_⟩
    rw [hQK]
    have hsqrt2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [hK.volumeReal_pos]

/-! ### 3. Explicit Stability Constants and Main Theorem -/

section MainNumericalHelpers

private noncomputable def mainC1 : ℝ := 1 + 53 / 10 ^ 8
private noncomputable def mainC2 : ℝ := 1 + Real.sqrt (8 * mainC1 * (mainC1 - 1))
private noncomputable def mainR : ℝ := Real.sqrt (32 * (Real.sqrt mainC1 - 1))
private noncomputable def mainC3 : ℝ := 283134 / 10 ^ 5
private noncomputable def mainDelta : ℝ := 2824 / 10 ^ 5

private lemma mainC1_gt_one : 1 < mainC1 := by
  dsimp [mainC1]; norm_num

private lemma mainC2_bounds : 1 < mainC2 ∧ mainC2 < 100206 / 10 ^ 5 := by
  have hrad_pos : 0 < 8 * mainC1 * (mainC1 - 1) := by dsimp [mainC1]; norm_num
  have hrad_lt : 8 * mainC1 * (mainC1 - 1) < (206 / 10 ^ 5 : ℝ) ^ 2 := by
    dsimp [mainC1]; norm_num
  have hsqrt_pos : 0 < Real.sqrt (8 * mainC1 * (mainC1 - 1)) := Real.sqrt_pos.mpr hrad_pos
  have hsqrt_lt : Real.sqrt (8 * mainC1 * (mainC1 - 1)) < 206 / 10 ^ 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    exact hrad_lt
  dsimp [mainC2]
  exact ⟨by linarith, by linarith⟩

private lemma mainR_bounds : 0 < mainR ∧ mainR < 2913 / 10 ^ 6 := by
  have hc1_gt : 1 < Real.sqrt mainC1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one mainC1_gt_one
  have hrad_pos : 0 < 32 * (Real.sqrt mainC1 - 1) := by linarith
  have hsub_lt : Real.sqrt mainC1 - 1 < (mainC1 - 1) / 2 := by
    have hsq : Real.sqrt mainC1 ^ 2 = mainC1 := Real.sq_sqrt (by linarith [mainC1_gt_one])
    nlinarith
  have hrad_lt : 32 * (Real.sqrt mainC1 - 1) < (2913 / 10 ^ 6 : ℝ) ^ 2 := by
    have hc1_val : mainC1 - 1 = 53 / 10 ^ 8 := by dsimp [mainC1]; norm_num
    linarith [show (32 : ℝ) * ((53 / 10 ^ 8) / 2) < (2913 / 10 ^ 6 : ℝ) ^ 2 by norm_num]
  dsimp [mainR]
  exact ⟨Real.sqrt_pos.mpr hrad_pos, (Real.sqrt_lt' (by norm_num)).mpr hrad_lt⟩

private lemma sqrt_eight_c1_c2_le_c3 : Real.sqrt (8 * mainC1 * mainC2) ≤ mainC3 := by
  have hc2_lt := mainC2_bounds.2
  have hprod_lt : 8 * mainC1 * mainC2 < mainC3 ^ 2 := by
    have h1 : 8 * mainC1 * mainC2 < 8 * mainC1 * (100206 / 10 ^ 5) :=
      mul_lt_mul_of_pos_left hc2_lt (by linarith [mainC1_gt_one])
    have h2 : 8 * mainC1 * (100206 / 10 ^ 5) < mainC3 ^ 2 := by
      dsimp [mainC1, mainC3]; norm_num
    linarith
  exact (Real.sqrt_le_left (by dsimp [mainC3]; norm_num)).mpr hprod_lt.le

private lemma main_octagon_bound_lt_eight :
    (1 + mainR) ^ 2 *
      max (mainC3 * (mainC3 * (1 + mainDelta) + 2 * mainDelta) / (1 + 2 * mainDelta))
        (octagonZeta mainC3 mainDelta (-mainC3 / 2)) < 8 := by
  have hb1 : mainC3 * (mainC3 * (1 + mainDelta) + 2 * mainDelta) / (1 + 2 * mainDelta) <
      795359 / 10 ^ 5 := by
    dsimp [mainC3, mainDelta]; norm_num
  have hb2 : octagonZeta mainC3 mainDelta (-mainC3 / 2) < 795359 / 10 ^ 5 := by
    rw [octagonZeta_def]; dsimp [mainC3, mainDelta]; norm_num
  have hmax : max (mainC3 * (mainC3 * (1 + mainDelta) + 2 * mainDelta) / (1 + 2 * mainDelta))
      (octagonZeta mainC3 mainDelta (-mainC3 / 2)) < 795359 / 10 ^ 5 :=
    max_lt hb1 hb2
  have hr_pos := mainR_bounds.1
  have hr_lt := mainR_bounds.2
  have h1 : (1 + mainR) ^ 2 *
      max (mainC3 * (mainC3 * (1 + mainDelta) + 2 * mainDelta) / (1 + 2 * mainDelta))
        (octagonZeta mainC3 mainDelta (-mainC3 / 2)) ≤
      (1 + mainR) ^ 2 * (795359 / 10 ^ 5) :=
    mul_le_mul_of_nonneg_left hmax.le (sq_nonneg _)
  have h2 : (1 + mainR) ^ 2 * (795359 / 10 ^ 5) <
      (1 + 2913 / 10 ^ 6 : ℝ) ^ 2 * (795359 / 10 ^ 5) := by
    nlinarith
  have h3 : (1 + 2913 / 10 ^ 6 : ℝ) ^ 2 * (795359 / 10 ^ 5) < 8 := by norm_num
  linarith

private lemma inv_sqrt_mainC1_lt :
    1 / Real.sqrt mainC1 < 1 - 26 / 10 ^ 8 := by
  have hc1_pos : 0 < mainC1 := by linarith [mainC1_gt_one]
  have hsqrt_pos : 0 < Real.sqrt mainC1 := Real.sqrt_pos.mpr hc1_pos
  rw [div_lt_iff₀ hsqrt_pos]
  have hsq : (1 : ℝ) ^ 2 < ((1 - 26 / 10 ^ 8) * Real.sqrt mainC1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc1_pos.le]
    dsimp [mainC1]; norm_num
  nlinarith [show (0 : ℝ) < (1 - 26 / 10 ^ 8) * Real.sqrt mainC1 by positivity]

private lemma mainC2_factor_eq :
    1 + (mainC2 - 1) ^ 2 / (8 * mainC1) = mainC1 := by
  have hc1_pos : 0 < mainC1 := by linarith [mainC1_gt_one]
  have hrad_nn : 0 ≤ 8 * mainC1 * (mainC1 - 1) := by dsimp [mainC1]; norm_num
  have hsub : mainC2 - 1 = Real.sqrt (8 * mainC1 * (mainC1 - 1)) := by dsimp [mainC2]; ring
  rw [hsub, Real.sq_sqrt hrad_nn]
  field_simp [hc1_pos.ne']
  ring

private lemma mainR_factor_eq :
    1 + mainR ^ 2 / 32 = Real.sqrt mainC1 := by
  have hc1_gt : 1 < Real.sqrt mainC1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one mainC1_gt_one
  dsimp [mainR]
  rw [Real.sq_sqrt (by linarith)]
  ring

end MainNumericalHelpers

private lemma main_quantitative_area_inequality {x y volO volK : ℝ}
    (hx_ge2 : 2 ≤ x) (hy_ge2 : 2 ≤ y) (hbox_ge : 8 ≤ x * y)
    (hoct_ge : x + y ≤ volO) (hoct_le_K : volO ≤ volK) (hvolK_pos : 0 < volK)
    (hcase3 : x ≤ mainC3 → y ≤ mainC3 → (1 + mainR ^ 2 / 32) * volO ≤ volK) :
    8 < (1 - 26 / 10 ^ 8) * Real.sqrt 2 * volK := by
  have hc1_gt : 1 < mainC1 := mainC1_gt_one
  have hc1_pos : 0 < mainC1 := zero_lt_one.trans hc1_gt
  have hsqrt_c1_pos : 0 < Real.sqrt mainC1 := Real.sqrt_pos.mpr hc1_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hvolO_nn : 0 ≤ volO := by linarith
  have hfinish : ∀ hlt1 : 8 * Real.sqrt mainC1 < Real.sqrt 2 * volK,
      8 < (1 - 26 / 10 ^ 8) * Real.sqrt 2 * volK := by
    intro hlt1
    have hlt2 : 8 < (1 / Real.sqrt mainC1) * Real.sqrt 2 * volK := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hsqrt_c1_pos]
      linarith
    have hlt3 : (1 / Real.sqrt mainC1) * Real.sqrt 2 * volK <
        (1 - 26 / 10 ^ 8) * Real.sqrt 2 * volK :=
      mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right inv_sqrt_mainC1_lt hsqrt2_pos) hvolK_pos
    linarith
  by_cases hcase1 : mainC1 * 8 < x * y
  · have hsq1 : 4 * (mainC1 * 8) < (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have hsq2 : (x + y) ^ 2 ≤ volK ^ 2 := by
      nlinarith [show x + y ≤ volK from hoct_ge.trans hoct_le_K]
    have hsq_bound : (8 * Real.sqrt mainC1) ^ 2 < (Real.sqrt 2 * volK) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hc1_pos.le, Real.sq_sqrt (by norm_num)]
      linarith
    exact hfinish (lt_of_sq_lt_sq_nonneg (by positivity) hsq_bound)
  · push Not at hcase1
    by_cases hcase2 : mainC2 * y < x
    · have hc2_gt : 1 < mainC2 := mainC2_bounds.1
      have hdiff_gt : 2 * (mainC2 - 1) < x - y := by nlinarith
      have hdiff_sq : 4 * (mainC2 - 1) ^ 2 < (x - y) ^ 2 := by
        nlinarith [show 0 < mainC2 - 1 by linarith]
      have hsum_sq : 4 * (x * y) + 4 * (mainC2 - 1) ^ 2 < volK ^ 2 := by
        have h1 : 4 * (x * y) + (x - y) ^ 2 = (x + y) ^ 2 := by ring
        have h2 : (x + y) ^ 2 ≤ volK ^ 2 := by
          nlinarith [show x + y ≤ volK from hoct_ge.trans hoct_le_K]
        linarith
      have hfac_eq := mainC2_factor_eq
      have hprod_bound : (8 : ℝ) ^ 2 * mainC1 < 2 * volK ^ 2 := by
        have hstep1 : (8 : ℝ) ^ 2 * (1 + (mainC2 - 1) ^ 2 / (8 * mainC1)) ≤
            (8 * (x * y)) * (1 + (mainC2 - 1) ^ 2 / (8 * mainC1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by rw [hfac_eq]; positivity)
        have hstep2 : (8 * (x * y)) * (1 + (mainC2 - 1) ^ 2 / (8 * mainC1)) ≤
            2 * (4 * (x * y) + 4 * (mainC2 - 1) ^ 2) := by
          have hdiv : (x * y) / (8 * mainC1) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by linarith)
          have hsq_nn : 0 ≤ (mainC2 - 1) ^ 2 := sq_nonneg _
          have hid : (8 * (x * y)) * (1 + (mainC2 - 1) ^ 2 / (8 * mainC1)) =
              8 * (x * y) + 8 * (mainC2 - 1) ^ 2 * ((x * y) / (8 * mainC1)) := by ring
          rw [hid]
          nlinarith
        rw [hfac_eq] at hstep1 hstep2
        linarith
      have hsq_bound : (8 * Real.sqrt mainC1) ^ 2 < (Real.sqrt 2 * volK) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hc1_pos.le, Real.sq_sqrt (by norm_num)]
        linarith
      exact hfinish (lt_of_sq_lt_sq_nonneg (by positivity) hsq_bound)
    · push Not at hcase2
      by_cases hcase2' : mainC2 * x < y
      · have hc2_gt : 1 < mainC2 := mainC2_bounds.1
        have hdiff_gt : 2 * (mainC2 - 1) < y - x := by nlinarith
        have hdiff_sq : 4 * (mainC2 - 1) ^ 2 < (y - x) ^ 2 := by
          nlinarith [show 0 < mainC2 - 1 by linarith]
        have hsum_sq : 4 * (x * y) + 4 * (mainC2 - 1) ^ 2 < volK ^ 2 := by
          have h1 : 4 * (x * y) + (y - x) ^ 2 = (x + y) ^ 2 := by ring
          have h2 : (x + y) ^ 2 ≤ volK ^ 2 := by
            nlinarith [show x + y ≤ volK from hoct_ge.trans hoct_le_K]
          linarith
        have hfac_eq := mainC2_factor_eq
        have hprod_bound : (8 : ℝ) ^ 2 * mainC1 < 2 * volK ^ 2 := by
          have hstep1 : (8 : ℝ) ^ 2 * (1 + (mainC2 - 1) ^ 2 / (8 * mainC1)) ≤
              (8 * (x * y)) * (1 + (mainC2 - 1) ^ 2 / (8 * mainC1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by rw [hfac_eq]; positivity)
          have hstep2 : (8 * (x * y)) * (1 + (mainC2 - 1) ^ 2 / (8 * mainC1)) ≤
              2 * (4 * (x * y) + 4 * (mainC2 - 1) ^ 2) := by
            have hdiv : (x * y) / (8 * mainC1) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith)
            have hsq_nn : 0 ≤ (mainC2 - 1) ^ 2 := sq_nonneg _
            have hid : (8 * (x * y)) * (1 + (mainC2 - 1) ^ 2 / (8 * mainC1)) =
                8 * (x * y) + 8 * (mainC2 - 1) ^ 2 * ((x * y) / (8 * mainC1)) := by ring
            rw [hid]
            nlinarith
          rw [hfac_eq] at hstep1 hstep2
          linarith
        have hsq_bound : (8 * Real.sqrt mainC1) ^ 2 < (Real.sqrt 2 * volK) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hc1_pos.le, Real.sq_sqrt (by norm_num)]
          linarith
        exact hfinish (lt_of_sq_lt_sq_nonneg (by positivity) hsq_bound)
      · push Not at hcase2'
        have hc2_pos : 0 ≤ mainC2 := zero_le_one.trans mainC2_bounds.1.le
        have hx_nn : 0 ≤ x := by linarith
        have hy_nn : 0 ≤ y := by linarith
        have hx_le_c3 : x ≤ mainC3 := by
          have hx_sq : x ^ 2 ≤ 8 * mainC1 * mainC2 :=
            calc x ^ 2 = x * x := sq x
              _ ≤ x * (mainC2 * y) := mul_le_mul_of_nonneg_left hcase2 hx_nn
              _ = mainC2 * (x * y) := by ring
              _ ≤ mainC2 * (mainC1 * 8) := mul_le_mul_of_nonneg_left hcase1 hc2_pos
              _ = 8 * mainC1 * mainC2 := by ring
          exact ((Real.le_sqrt hx_nn (by positivity)).mpr hx_sq).trans sqrt_eight_c1_c2_le_c3
        have hy_le_c3 : y ≤ mainC3 := by
          have hy_sq : y ^ 2 ≤ 8 * mainC1 * mainC2 :=
            calc y ^ 2 = y * y := sq y
              _ ≤ y * (mainC2 * x) := mul_le_mul_of_nonneg_left hcase2' hy_nn
              _ = mainC2 * (x * y) := by ring
              _ ≤ mainC2 * (mainC1 * 8) := mul_le_mul_of_nonneg_left hcase1 hc2_pos
              _ = 8 * mainC1 * mainC2 := by ring
          exact ((Real.le_sqrt hy_nn (by positivity)).mpr hy_sq).trans sqrt_eight_c1_c2_le_c3
        have hvolK_ge := hcase3 hx_le_c3 hy_le_c3
        have h8_le_O : 8 ≤ Real.sqrt 2 * volO := by
          have hsq1 : 32 ≤ volO ^ 2 := by nlinarith [sq_nonneg (x - y)]
          have hsq2 : (8 : ℝ) ^ 2 ≤ (Real.sqrt 2 * volO) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
            linarith
          exact le_of_sq_le_sq_nonneg (by positivity) hsq2
        have hlt1 : 8 * Real.sqrt mainC1 ≤ Real.sqrt 2 * volK := by
          rw [← mainR_factor_eq]
          calc 8 * (1 + mainR ^ 2 / 32)
              ≤ (Real.sqrt 2 * volO) * (1 + mainR ^ 2 / 32) :=
                mul_le_mul_of_nonneg_right h8_le_O (by positivity)
            _ = Real.sqrt 2 * ((1 + mainR ^ 2 / 32) * volO) := by ring
            _ ≤ Real.sqrt 2 * volK := mul_le_mul_of_nonneg_left hvolK_ge hsqrt2_pos.le
        have hlt2 : 8 ≤ (1 / Real.sqrt mainC1) * Real.sqrt 2 * volK := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hsqrt_c1_pos, one_mul]
          exact hlt1
        have hlt3 : (1 / Real.sqrt mainC1) * Real.sqrt 2 * volK <
            (1 - 26 / 10 ^ 8) * Real.sqrt 2 * volK :=
          mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_right inv_sqrt_mainC1_lt hsqrt2_pos) hvolK_pos
        linarith

/-- **Main theorem (`\label{thm:main}`, lines 103–106 & 667–808)**: for every planar convex body
$K \subset \mathbb{R}^2$, there exists a quadrangle $Q \subset \mathbb{R}^2$ containing $K$ with
real Lebesgue area strictly less than $(1 - 2.6 \cdot 10^{-7}) \sqrt{2} \, |K|$. -/
theorem exists_isQuadrangle_superset_volumeReal_lt
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q ∧ K ⊆ Q ∧
      volume.real Q < (1 - 26 / 10 ^ 8) * Real.sqrt 2 * volume.real K := by
  obtain ⟨Q₀, hmin₀⟩ := exists_isMinAreaCircumscribedQuadrangle hK
  by_cases hprop : IsProperQuadrangle Q₀
  · obtain ⟨e, hK', hQ', hmin', hmid'⟩ := exists_normalized_proper_minQuadrangle hK hprop hmin₀
    obtain ⟨v₁, v₂, w₁, w₂, hv₁K, hv₂K, hw₁K, hw₂K, hv₁₁, hv₂₀, hw₁₁, hw₂₀,
      hv₁₀, hv₂₁, hw₁₀, hw₂₁, hlInf_K', hvolQ', hbox_ge, hoct_ge⟩ :=
      exists_normalized_octagon_setup hK' hQ' hmin' hmid'
    obtain ⟨O, hO_def⟩ : ∃ O, O = convexHull ℝ ({v₁, v₂, w₁, w₂} ∪ lInfBall) := ⟨_, rfl⟩
    set x := w₁ 0 - v₁ 0
    set y := w₂ 1 - v₂ 1
    have hoct_ge' : x + y ≤ volume.real O := hO_def ▸ hoct_ge
    have hO_sub : O ⊆ e '' K := by
      rw [hO_def]
      refine convexHull_min ?_ hK'.convex
      rintro z (hz | hz)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · exact hlInf_K' hz
    have hoct_le_K : volume.real O ≤ volume.real (e '' K) :=
      measureReal_mono hO_sub hK'.volume_ne_top
    have hx_ge2 : 2 ≤ x := by dsimp [x]; linarith
    have hy_ge2 : 2 ≤ y := by dsimp [y]; linarith
    have hgoal_norm : 8 < (1 - 26 / 10 ^ 8) * Real.sqrt 2 * volume.real (e '' K) := by
      refine main_quantitative_area_inequality hx_ge2 hy_ge2 hbox_ge hoct_ge' hoct_le_K
        hK'.volumeReal_pos fun hx_le_c3 hy_le_c3 ↦ ?_
      have hr_pos := mainR_bounds.1
      have hr_lt := mainR_bounds.2
      by_cases hcase3 : ∃ v ∈ e '' K, Disjoint (v +ᵥ (mainR • lInfBall)) O
      · obtain ⟨v, hvK', hdisj⟩ := hcase3
        have hv_3 : v ∈ (3 : ℝ) • lInfBall :=
          subset_three_smul_lInfBall_of_edgeMidpoints_eq hQ' hmid' (hmin'.subset hvK')
        have hr_icc : mainR ∈ Set.Icc (0 : ℝ) (3 + 1) := ⟨hr_pos.le, by linarith⟩
        obtain ⟨Bin, hBin_def⟩ :
            ∃ Bin, Bin = ((1 - mainR / (3 + 1)) • v) +ᵥ ((mainR / (3 + 1)) • lInfBall) :=
          ⟨_, rfl⟩
        have hBin_sub : Bin ⊆ convexHull ℝ ({v} ∪ lInfBall) ∩ (v +ᵥ (mainR • lInfBall)) :=
          hBin_def ▸ vadd_smul_lInfBall_subset_convexHull_inter (by norm_num) hv_3 hr_icc
        have hBin_K' : Bin ⊆ e '' K := by
          refine (hBin_sub.trans Set.inter_subset_left).trans (convexHull_min ?_ hK'.convex)
          rintro z (rfl | hz)
          · exact hvK'
          · exact hlInf_K' hz
        have hBin_disj : Disjoint Bin O :=
          hdisj.mono_left (hBin_sub.trans Set.inter_subset_right)
        have hBin_comp : IsCompact Bin := by
          rw [hBin_def]
          exact (isConvexBody_lInfBall.isCompact.smul (mainR / (3 + 1))).vadd _
        have hO_comp : IsCompact O := hO_def ▸ isCompact_insert_lInfBall v₁ v₂ w₁ w₂
        have hBin_vol : volume.real Bin = mainR ^ 2 / 4 := by
          rw [hBin_def, volumeReal_vadd, volumeReal_smul_lInfBall]
          ring
        have hO_le_8 : volume.real O ≤ 8 := by
          rw [← hvolQ']
          exact measureReal_mono (hO_sub.trans hmin'.subset)
            hQ'.isQuadrangle.isCompact.measure_lt_top.ne
        have hunion_vol : volume.real (Bin ∪ O) = volume.real Bin + volume.real O :=
          volumeReal_union_of_inter_eq_zero hBin_comp hO_comp
            (by rw [hBin_disj.inter_eq, measure_empty])
        have hmono := measureReal_mono (Set.union_subset hBin_K' hO_sub) hK'.volume_ne_top
        rw [hunion_vol, hBin_vol] at hmono
        have hmul := mul_le_mul_of_nonneg_left hO_le_8
          (show (0 : ℝ) ≤ mainR ^ 2 / 32 by positivity)
        linarith
      · push Not at hcase3
        exfalso
        have hK'_dil : e '' K ⊆ (1 + mainR) • O := by
          intro v hvK'
          obtain ⟨z, hz_ball, hzO⟩ := Set.not_disjoint_iff.mp (hcase3 v hvK')
          obtain ⟨u, hu_smul, huv⟩ := hz_ball
          obtain ⟨w, hw_lInf, rfl⟩ := hu_smul
          have hvz : v - z = mainR • (-w) := by
            change v + mainR • w = z at huv
            rw [← huv, smul_neg]
            abel
          have hnw_lInf : -w ∈ lInfBall := by
            rw [← neg_lInfBall]
            exact Set.neg_mem_neg.mpr hw_lInf
          have huO : -w ∈ O := hO_def ▸ subset_convexHull ℝ _ (Or.inr hnw_lInf)
          have h1r : 0 < 1 + mainR := by linarith
          refine ⟨(1 + mainR)⁻¹ • z + (mainR / (1 + mainR)) • (-w), ?_, ?_⟩
          · exact (hO_def ▸ convex_convexHull ℝ _) hzO huO
              (by positivity) (by positivity) (by field_simp [h1r.ne'])
          · dsimp only
            rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h1r.ne', one_smul,
              mul_div_cancel₀ _ h1r.ne', ← hvz]
            abel
        obtain ⟨Qtilde, hQtilde, hS_sub, hQtilde_vol⟩ :=
          exists_isQuadrangle_superset_and_volumeReal_le_max
            hv₁₁ hv₂₀ hw₁₁ hw₂₀
            (by linarith) (by linarith) hw₁₀ hw₂₁
            hx_le_c3 hy_le_c3
            (by dsimp [mainC3]; norm_num)
            ⟨by change (0 : ℝ) ≤ 2824 / 10 ^ 5; norm_num,
              by change (2824 / 10 ^ 5 : ℝ) ≤ 1 / 10; norm_num⟩
        have hO_Qtilde : O ⊆ Qtilde := by
          rw [hO_def]
          exact convexHull_min hS_sub hQtilde.convex
        have hK'_Qtilde : e '' K ⊆ (1 + mainR) • Qtilde :=
          hK'_dil.trans (Set.smul_set_mono hO_Qtilde)
        have hmin_le := hmin'.volumeReal_le (hQtilde.smul (1 + mainR)) hK'_Qtilde
        have hsmul_vol : volume.real ((1 + mainR) • Qtilde) =
            (1 + mainR) ^ 2 * volume.real Qtilde := by
          rw [measureReal_def, Measure.addHaar_smul, finrank_euclideanSpace_fin,
            abs_of_nonneg (sq_nonneg (1 + mainR)), ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (sq_nonneg _), ← measureReal_def, mul_comm]
        rw [hvolQ', hsmul_vol] at hmin_le
        have hlt8 : (1 + mainR) ^ 2 * volume.real Qtilde < 8 := by
          calc (1 + mainR) ^ 2 * volume.real Qtilde
              ≤ (1 + mainR) ^ 2 *
                  max (mainC3 * (mainC3 * (1 + mainDelta) + 2 * mainDelta) /
                    (1 + 2 * mainDelta)) (octagonZeta mainC3 mainDelta (-mainC3 / 2)) :=
                mul_le_mul_of_nonneg_left hQtilde_vol (sq_nonneg _)
            _ < 8 := main_octagon_bound_lt_eight
        linarith
    obtain ⟨Q, hQ_quad, hKQ, heQ⟩ := pullback_quadrangle_bound e hQ'.isQuadrangle hmin'.subset
    have hdet_ne : LinearMap.det e.linear.toLinearMap ≠ 0 := by
      intro h0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, e.linear.ker] at h0
      exact h0 rfl
    have hdet_pos : 0 < |LinearMap.det e.linear.toLinearMap| := abs_pos.mpr hdet_ne
    refine ⟨Q, hQ_quad, hKQ, ?_⟩
    have hscaled : |LinearMap.det e.linear.toLinearMap| * volume.real Q <
        |LinearMap.det e.linear.toLinearMap| *
          ((1 - 26 / 10 ^ 8) * Real.sqrt 2 * volume.real K) := by
      have h1 : volume.real (e '' Q) = 8 := heQ ▸ hvolQ'
      rw [volumeReal_image_affineEquiv] at h1
      rw [volumeReal_image_affineEquiv] at hgoal_norm
      linarith
    exact lt_of_mul_lt_mul_left hscaled hdet_pos.le
  · have hQK : Q₀ = K :=
      eq_of_isMinAreaCircumscribedQuadrangle_not_isProperQuadrangle hK hmin₀ hprop
    refine ⟨Q₀, hmin₀.isQuadrangle, hmin₀.subset, ?_⟩
    rw [hQK]
    have hgt1 : 1 < (1 - 26 / 10 ^ 8) * Real.sqrt 2 := by
      have hsq : (1 : ℝ) ^ 2 < ((1 - 26 / 10 ^ 8) * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact lt_of_sq_lt_sq_nonneg (by positivity) hsq
    nlinarith [hK.volumeReal_pos]

/-! ### 4. Source Erratum Counterexample and Non-Vacuity Witness -/

/-- **Compiled source erratum witness (`MinimumAreaCircumscribedQuadrangles.tex`, line 166)**:
the cross-polytope $\mathrm{conv}(\{(\pm 1, 0), (0, \pm 1)\})$ written on line 166 of the source
TeX is strictly smaller than $\mathbb{B}_\infty^2 = [-1, 1]^2$ (for instance, $(1, 1)$ belongs to
$\mathbb{B}_\infty^2$ but not to $\mathrm{conv}(\{(\pm 1, 0), (0, \pm 1)\})$). -/
theorem line166_crossPolytope_ne_lInfBall :
    convexHull ℝ
        ({!₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1]} : Set (EuclideanSpace ℝ (Fin 2))) ≠
      lInfBall := by
  intro heq
  have h11_lInf : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ lInfBall := by simp
  rw [← heq] at h11_lInf
  have hsub : convexHull ℝ
      ({!₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1]} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| + |x 1| ≤ 1} := by
    refine convexHull_min ?_ fun x hx y hy a b ha hb hab ↦ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp
    · simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      calc |a * x 0 + b * y 0| + |a * x 1 + b * y 1|
          ≤ (|a * x 0| + |b * y 0|) + (|a * x 1| + |b * y 1|) :=
            add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ = a * (|x 0| + |x 1|) + b * (|y 0| + |y 1|) := by
            simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
        _ ≤ a * 1 + b * 1 := by nlinarith
        _ = 1 := by linarith
  have hle := hsub h11_lInf
  simp at hle
  norm_num at hle

/-- **Non-vacuity witness**: applying `exists_isQuadrangle_superset_volumeReal_lt` to the planar
Euclidean unit disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` yields a circumscribing
quadrangle of area strictly less than $(1 - 2.6 \cdot 10^{-7}) \sqrt{2}$ times the disk area. -/
theorem exists_nonTrivial_convexBody_circumscribed_bound :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    IsConvexBody K ∧
      ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
        IsQuadrangle Q ∧ K ⊆ Q ∧
        volume.real Q < (1 - 26 / 10 ^ 8) * Real.sqrt 2 * volume.real K := by
  have hK : IsConvexBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConvexBody_closedBall 0 zero_lt_one
  exact ⟨hK, exists_isQuadrangle_superset_volumeReal_lt hK⟩

end Papers.arxiv_2506_05185
