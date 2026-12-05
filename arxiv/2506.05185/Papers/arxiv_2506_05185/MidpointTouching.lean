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

public import Papers.arxiv_2506_05185.MinQuadrangle

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Edge-Midpoint Touching for Minimum-Area Circumscribed Quadrangles

Proof of Proposition 2.1 of `arXiv:2506.05185`: for every proper convex
quadrangle $Q$ of minimum area circumscribed about a planar convex body $K \subset \mathbb{R}^2$,
all four edge midpoints of $Q$ belong to $K$.

## Main declarations

* `Papers.arxiv_2506_05185.edgeMidpoints_subset_of_isMinAreaCircumscribedQuadrangle`

## Source correspondence

Corresponds to `MinimumAreaCircumscribedQuadrangles.tex`
(`arXiv:2506.05185`), Section 2, Proposition 2.1
(`\label{prop:min_quad}`, lines 141–145).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_05185

open MeasureTheory Set Convex Polygon EuclideanGeometry
open scoped EuclideanGeometry Pointwise

section EdgeMidpointTouchingHelpers

private lemma plane_ext_mt {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> assumption

private lemma forall_fin_four_mt {p : Fin 4 → Prop} :
    (∀ i : Fin 4, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma isStrictlyPosConvex_four_of_areaForm_pos_mt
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

private lemma hull_four_eq_convexHull_set_mt (a b c d : EuclideanSpace ℝ (Fin 2)) :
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

private lemma exists_conv_quad_of_mem_convexHull_quad_mt {a b c d x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ {a, b, c, d}) :
    ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
      w₀ • a + w₁ • b + w₂ • c + w₃ • d = x := by
  classical
  let quad : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![a, b, c, d]⟩
  rw [← hull_four_eq_convexHull_set_mt, hull_def, vertexSet_def,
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

private lemma areaForm_comb_mq {u v : EuclideanSpace ℝ (Fin 2)} (a₁ b₁ a₂ b₂ : ℝ) :
    stdPlaneOrientation.areaForm (a₁ • u + b₁ • v) (a₂ • u + b₂ • v) =
      (a₁ * b₂ - b₁ * a₂) * stdPlaneOrientation.areaForm u v := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdPlaneOrientation_areaForm_apply]
  ring

private lemma areaForm_cramer_mq {u v w : EuclideanSpace ℝ (Fin 2)}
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

private lemma canonicalQuad_mem_bounds {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : 1 < α + β)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (⟨![!₂[0, 0], !₂[1, 0], !₂[α, β], !₂[0, 1]]⟩ :
      Polygon (EuclideanSpace ℝ (Fin 2)) 4).hull ℝ) :
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ β * (x 0 - 1) ≤ (α - 1) * x 1 ∧
      (1 - β) * x 0 + α * (x 1 - 1) ≤ 0 := by
  rw [hull_four_eq_convexHull_set_mt] at hx
  obtain ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hweights, rfl⟩ :=
    exists_conv_quad_of_mem_convexHull_quad_mt hx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · have hid : β * ((w₀ * 0 + w₁ * 1 + w₂ * α + w₃ * 0) - 1) -
        (α - 1) * (w₀ * 0 + w₁ * 0 + w₂ * β + w₃ * 1) =
        -(β * w₀ + (α + β - 1) * w₃) + β * (w₀ + w₁ + w₂ + w₃ - 1) := by ring
    nlinarith
  · have hid : (1 - β) * (w₀ * 0 + w₁ * 1 + w₂ * α + w₃ * 0) +
        α * ((w₀ * 0 + w₁ * 0 + w₂ * β + w₃ * 1) - 1) =
        -(α * w₀ + (α + β - 1) * w₁) + α * (w₀ + w₁ + w₂ + w₃ - 1) := by ring
    nlinarith

private lemma tiltedQuad_strictlyPosConvex_and_area {α β ε δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsum : 1 < α + β)
    (hε_abs : |ε| ≤ β / (4 * (|α - 1| + 2))) (hε_quarter : |ε| ≤ 1 / 4)
    (hδ_pos : 0 < δ) (hδ_abs : δ ≤ β / (4 * (|α - 1| + 2))) (hδ_quarter : δ ≤ 1 / 4)
    (hnum_pos : 0 < 2 * β * δ + (α - 1) * (δ - ε / 2) ^ 2) :
    let D := β - ε * (α - 1)
    let t := (δ + ε / 2) / D
    let poly' : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
      ⟨![!₂[0, δ - ε / 2], !₂[1 + t * (α - 1), t * β], !₂[α, β], !₂[0, 1]]⟩
    poly'.IsStrictlyPosConvex stdPlaneOrientation ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        0 ≤ x 0 → β * (x 0 - 1) ≤ (α - 1) * x 1 →
        (1 - β) * x 0 + α * (x 1 - 1) ≤ 0 → ε * (x 0 - 1 / 2) + δ ≤ x 1 →
        x ∈ poly'.hull ℝ) ∧
      volume.real (poly'.hull ℝ) <
        volume.real ((⟨![!₂[0, 0], !₂[1, 0], !₂[α, β], !₂[0, 1]]⟩ :
          Polygon (EuclideanSpace ℝ (Fin 2)) 4).hull ℝ) := by
  intro D t poly'
  have hε_bounds := abs_le.mp hε_abs
  have hε_qbounds := abs_le.mp hε_quarter
  have hα1_bounds := abs_le.mp (le_rfl : |α - 1| ≤ |α - 1|)
  have hε_α1 : |ε * (α - 1)| ≤ β / 4 := by
    rw [abs_mul]
    have h1 : |ε| * |α - 1| ≤ (β / (4 * (|α - 1| + 2))) * (|α - 1| + 2) :=
      mul_le_mul hε_abs (by linarith [abs_nonneg (α - 1)]) (abs_nonneg _) (by positivity)
    have h2 : (β / (4 * (|α - 1| + 2))) * (|α - 1| + 2) = β / 4 := by
      have : (|α - 1| + 2) ≠ 0 := by linarith [abs_nonneg (α - 1)]
      field_simp
    linarith
  have hD_ge : 3 * β / 4 ≤ D := by
    dsimp [D]; linarith [(abs_le.mp hε_α1).2]
  have hD_pos : 0 < D := by linarith
  have hnum_t_abs : |δ + ε / 2| ≤ 3 * β / (8 * (|α - 1| + 2)) := by
    have h1 : |δ + ε / 2| ≤ δ + |ε| / 2 := by
      calc |δ + ε / 2| ≤ |δ| + |ε / 2| := abs_add_le _ _
        _ = δ + |ε| / 2 := by
            rw [abs_of_pos hδ_pos, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h2 : δ + |ε| / 2 ≤ 3 * β / (8 * (|α - 1| + 2)) := by
      have : (|α - 1| + 2) ≠ 0 := by linarith [abs_nonneg (α - 1)]
      have heq : β / (4 * (|α - 1| + 2)) + (β / (4 * (|α - 1| + 2))) / 2 =
          3 * β / (8 * (|α - 1| + 2)) := by
        field_simp; ring
      linarith
    linarith
  have ht_abs : |t| ≤ 1 / (2 * (|α - 1| + 2)) := by
    dsimp [t]
    rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
    have h1 : (1 / (2 * (|α - 1| + 2))) * D ≥ (1 / (2 * (|α - 1| + 2))) * (3 * β / 4) :=
      mul_le_mul_of_nonneg_left hD_ge (by positivity)
    have h2 : (1 / (2 * (|α - 1| + 2))) * (3 * β / 4) = 3 * β / (8 * (|α - 1| + 2)) := by
      have : (|α - 1| + 2) ≠ 0 := by linarith [abs_nonneg (α - 1)]
      field_simp; ring
    linarith
  have ht_α1_abs : |t * (α - 1)| ≤ 1 / 2 := by
    rw [abs_mul]
    have h1 : |t| * |α - 1| ≤ (1 / (2 * (|α - 1| + 2))) * (|α - 1| + 2) :=
      mul_le_mul ht_abs (by linarith [abs_nonneg (α - 1)]) (abs_nonneg _) (by positivity)
    have h2 : (1 / (2 * (|α - 1| + 2))) * (|α - 1| + 2) = 1 / 2 := by
      have : (|α - 1| + 2) ≠ 0 := by linarith [abs_nonneg (α - 1)]
      field_simp
    linarith
  have h1tα_pos : 0 < 1 + t * (α - 1) := by linarith [(abs_le.mp ht_α1_abs).1]
  have ht_lt1 : t < 1 := by
    have hle := (abs_le.mp ht_abs).2
    have h1 : 1 / (2 * (|α - 1| + 2)) < 1 := by
      rw [div_lt_one (by linarith [abs_nonneg (α - 1)])]
      linarith [abs_nonneg (α - 1)]
    linarith
  have hyL_lt1 : δ - ε / 2 < 1 := by linarith [hε_qbounds.1, hδ_quarter]
  have hyL_gt_neg : -(1 / 2 : ℝ) < δ - ε / 2 := by linarith [hε_qbounds.2, hδ_pos]
  have hδ_le_b4 : δ ≤ β / 4 := by
    have h1 : β / (4 * (|α - 1| + 2)) ≤ β / 4 :=
      div_le_div_of_nonneg_left hβ.le (by positivity) (by linarith [abs_nonneg (α - 1)])
    linarith
  have hε_le_b4 : |ε| ≤ β / 4 := by
    have h1 : β / (4 * (|α - 1| + 2)) ≤ β / 4 :=
      div_le_div_of_nonneg_left hβ.le (by positivity) (by linarith [abs_nonneg (α - 1)])
    linarith
  have h20_factor : 0 < β - δ - ε * (α - 1 / 2) := by
    have h1 : |ε * (α - 1 / 2)| ≤ β / 2 := by
      rw [abs_mul]
      have ha12 : |α - 1 / 2| ≤ |α - 1| + 2 := by
        rw [abs_le]
        constructor <;> linarith [hα1_bounds.1, hα1_bounds.2]
      have hmul : |ε| * |α - 1 / 2| ≤ (β / (4 * (|α - 1| + 2))) * (|α - 1| + 2) :=
        mul_le_mul hε_abs ha12 (abs_nonneg _) (by positivity)
      have heq : (β / (4 * (|α - 1| + 2))) * (|α - 1| + 2) = β / 4 := by
        have : (|α - 1| + 2) ≠ 0 := by linarith [abs_nonneg (α - 1)]
        field_simp
      linarith
    linarith [(abs_le.mp h1).2]
  have ht_id : t * β - (δ - ε / 2) = ε * (1 + t * (α - 1)) := by
    have htD : t * D = δ + ε / 2 := div_mul_cancel₀ _ hD_pos.ne'
    dsimp [D] at htD
    linear_combination htD
  have hpoly'_0 : poly' 0 = !₂[0, δ - ε / 2] := rfl
  have hpoly'_1 : poly' 1 = !₂[1 + t * (α - 1), t * β] := rfl
  have hpoly'_2 : poly' 2 = !₂[α, β] := rfl
  have hpoly'_3 : poly' 3 = !₂[0, 1] := rfl
  have hconv' : poly'.IsStrictlyPosConvex stdPlaneOrientation := by
    refine isStrictlyPosConvex_four_of_areaForm_pos_mt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [hpoly'_0, hpoly'_1, hpoly'_2, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : (1 + t * (α - 1) - 0) * (β - (δ - ε / 2)) -
          (t * β - (δ - ε / 2)) * (α - 0) =
          (1 + t * (α - 1)) * (β - δ - ε * (α - 1 / 2)) := by
        linear_combination -α * ht_id
      rw [hid]
      exact mul_pos h1tα_pos h20_factor
    · simp only [hpoly'_0, hpoly'_1, hpoly'_3, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : (1 + t * (α - 1) - 0) * (1 - (δ - ε / 2)) -
          (t * β - (δ - ε / 2)) * (0 - 0) =
          (1 + t * (α - 1)) * (1 - (δ - ε / 2)) := by ring
      rw [hid]
      exact mul_pos h1tα_pos (by linarith)
    · simp only [hpoly'_0, hpoly'_1, hpoly'_2, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : (α - (1 + t * (α - 1))) * (δ - ε / 2 - t * β) -
          (β - t * β) * (0 - (1 + t * (α - 1))) =
          (1 - t) * (1 + t * (α - 1)) * D := by
        dsimp [D]; linear_combination -(1 - t) * (α - 1) * ht_id
      rw [hid]
      exact mul_pos (mul_pos (by linarith) h1tα_pos) hD_pos
    · simp only [hpoly'_1, hpoly'_2, hpoly'_3, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : (α - (1 + t * (α - 1))) * (1 - t * β) -
          (β - t * β) * (0 - (1 + t * (α - 1))) =
          (1 - t) * (α + β - 1) := by ring
      rw [hid]
      exact mul_pos (by linarith) (by linarith)
    · simp only [hpoly'_0, hpoly'_2, hpoly'_3, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : (0 - α) * (δ - ε / 2 - β) - (1 - β) * (0 - α) =
          α * (1 - (δ - ε / 2)) := by ring
      rw [hid]
      exact mul_pos hα (by linarith)
    · simp only [hpoly'_1, hpoly'_2, hpoly'_3, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : (0 - α) * (t * β - β) - (1 - β) * (1 + t * (α - 1) - α) =
          (1 - t) * (α + β - 1) := by ring
      rw [hid]
      exact mul_pos (by linarith) (by linarith)
    · simp only [hpoly'_0, hpoly'_1, hpoly'_3, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : (0 - 0) * (t * β - 1) - (δ - ε / 2 - 1) * (1 + t * (α - 1) - 0) =
          (1 - (δ - ε / 2)) * (1 + t * (α - 1)) := by ring
      rw [hid]
      exact mul_pos (by linarith) h1tα_pos
    · simp only [hpoly'_0, hpoly'_2, hpoly'_3, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : (0 - 0) * (β - 1) - (δ - ε / 2 - 1) * (α - 0) =
          (1 - (δ - ε / 2)) * α := by ring
      rw [hid]
      exact mul_pos (by linarith) hα
  refine ⟨hconv', ?_, ?_⟩
  · intro x hx0 hright htop hbot
    rw [hconv'.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter, forall_fin_four_mt]
    simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      vsub_eq_sub, hpoly'_0, hpoly'_1, hpoly'_2, hpoly'_3, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hid : (1 + t * (α - 1) - 0) * (x 1 - (δ - ε / 2)) -
          (t * β - (δ - ε / 2)) * (x 0 - 0) =
          (1 + t * (α - 1)) * (x 1 - (ε * (x 0 - 1 / 2) + δ)) := by
        linear_combination -x 0 * ht_id
      rw [hid]
      exact mul_nonneg h1tα_pos.le (by linarith)
    · have hid : (α - (1 + t * (α - 1))) * (x 1 - t * β) -
          (β - t * β) * (x 0 - (1 + t * (α - 1))) =
          (1 - t) * ((α - 1) * x 1 - β * (x 0 - 1)) := by ring
      rw [hid]
      exact mul_nonneg (by linarith) (by linarith)
    · have hid : (0 - α) * (x 1 - β) - (1 - β) * (x 0 - α) =
          -((1 - β) * x 0 + α * (x 1 - 1)) := by ring
      rw [hid]
      linarith
    · have hid : (0 - 0) * (x 1 - 1) - (δ - ε / 2 - 1) * (x 0 - 0) =
          (1 - (δ - ε / 2)) * x 0 := by ring
      rw [hid]
      exact mul_nonneg (by linarith) hx0
  · let poly₀ : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
      ⟨![!₂[0, 0], !₂[1, 0], !₂[α, β], !₂[0, 1]]⟩
    have hpoly0_0 : poly₀ 0 = !₂[0, 0] := rfl
    have hpoly0_1 : poly₀ 1 = !₂[1, 0] := rfl
    have hpoly0_2 : poly₀ 2 = !₂[α, β] := rfl
    have hpoly0_3 : poly₀ 3 = !₂[0, 1] := rfl
    have hconv₀ : poly₀.IsStrictlyPosConvex stdPlaneOrientation := by
      refine isStrictlyPosConvex_four_of_areaForm_pos_mt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        · simp only [hpoly0_0, hpoly0_1, hpoly0_2, hpoly0_3, PiLp.sub_apply,
            stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
    rw [hconv'.measureReal_hull_eq_signedArea, hconv₀.measureReal_hull_eq_signedArea,
      poly'.signedArea_four_eq_diag, poly₀.signedArea_four_eq_diag]
    simp only [hpoly'_0, hpoly'_1, hpoly'_2, hpoly'_3, hpoly0_0, hpoly0_1, hpoly0_2, hpoly0_3,
      vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have ha₀ : (α - 0) * (1 - 0) - (β - 0) * (0 - 1) = α + β := by ring
    have ha' : (α - 0) * (1 - t * β) - (β - (δ - ε / 2)) * (0 - (1 + t * (α - 1))) =
        α + β - (δ - ε / 2) - t * (β + (α - 1) * (δ - ε / 2)) := by ring
    rw [ha₀, ha']
    have hdiff : (α + β - (δ - ε / 2) - t * (β + (α - 1) * (δ - ε / 2))) - (α + β) =
        -(2 * β * δ + (α - 1) * (δ - ε / 2) ^ 2) / D := by
      dsimp [t]
      field_simp [hD_pos.ne']
      dsimp [D]
      ring
    have hneg : -(2 * β * δ + (α - 1) * (δ - ε / 2) ^ 2) / D < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hD_pos
    linarith

private lemma midpoint_zero_mem_of_isMinAreaCircumscribedQuadrangle
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hmin : IsMinAreaCircumscribedQuadrangle K (poly.hull ℝ)) :
    poly.midpointPolygon ℝ 0 ∈ K := by
  let p₀ := poly 0
  let p₁ := poly 1
  let p₂ := poly 2
  let p₃ := poly 3
  let u := p₁ - p₀
  let v := p₃ - p₀
  have hd : 0 < stdPlaneOrientation.areaForm u v := by
    have hm := hpoly.vertex_mem_openEdgeHalfPlane 0 3 (by decide) (by decide)
    simpa [p₀, p₁, p₃, u, v, mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply,
      Fin.reduceAdd, vsub_eq_sub] using hm
  let α : ℝ := stdPlaneOrientation.areaForm (p₂ - p₀) v / stdPlaneOrientation.areaForm u v
  let β : ℝ := stdPlaneOrientation.areaForm u (p₂ - p₀) / stdPlaneOrientation.areaForm u v
  have hp2_comb : p₂ - p₀ = α • u + β • v := areaForm_cramer_mq hd.ne'
  have hβ_pos : 0 < β := by
    have hm := hpoly.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide)
    have hpos : 0 < stdPlaneOrientation.areaForm u (p₂ - p₀) := by
      simpa [p₀, p₁, p₂, u, mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply,
        Fin.reduceAdd, vsub_eq_sub] using hm
    exact div_pos hpos hd
  have hα_pos : 0 < α := by
    have hm := hpoly.vertex_mem_openEdgeHalfPlane 3 2 (by decide) (by decide)
    have hpos : 0 < stdPlaneOrientation.areaForm (p₀ - p₃) (p₂ - p₃) := by
      simpa [p₀, p₂, p₃, mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply,
        Fin.reduceAdd, vsub_eq_sub] using hm
    have heq : stdPlaneOrientation.areaForm (p₀ - p₃) (p₂ - p₃) =
        α * stdPlaneOrientation.areaForm u v := by
      have h1 : p₀ - p₃ = (0 : ℝ) • u + (-1 : ℝ) • v := by dsimp [v]; module
      have h2 : p₂ - p₃ = α • u + (β - 1) • v := by
        have : p₂ - p₃ = (p₂ - p₀) - v := by dsimp [v]; module
        rw [this, hp2_comb]; module
      rw [h1, h2, areaForm_comb_mq]
      ring
    rw [heq] at hpos
    exact pos_of_mul_pos_left hpos hd.le
  have hsum_gt1 : 1 < α + β := by
    have hm := hpoly.vertex_mem_openEdgeHalfPlane 1 3 (by decide) (by decide)
    have hpos : 0 < stdPlaneOrientation.areaForm (p₂ - p₁) (p₃ - p₁) := by
      simpa [p₁, p₂, p₃, mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_apply,
        Fin.reduceAdd, vsub_eq_sub] using hm
    have heq : stdPlaneOrientation.areaForm (p₂ - p₁) (p₃ - p₁) =
        (α + β - 1) * stdPlaneOrientation.areaForm u v := by
      have h1 : p₂ - p₁ = (α - 1) • u + β • v := by
        have : p₂ - p₁ = (p₂ - p₀) - u := by dsimp [u]; module
        rw [this, hp2_comb]; module
      have h2 : p₃ - p₁ = (-1 : ℝ) • u + (1 : ℝ) • v := by dsimp [u, v]; module
      rw [h1, h2, areaForm_comb_mq]
      ring
    rw [heq] at hpos
    have hsub : 0 < α + β - 1 := pos_of_mul_pos_left hpos hd.le
    linarith
  let D : ℝ := u 0 * v 1 - u 1 * v 0
  have hD_ne : D ≠ 0 := by simpa [D, stdPlaneOrientation_areaForm_apply] using hd.ne'
  have hD_inv : D * D⁻¹ = 1 := mul_inv_cancel₀ hD_ne
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ !₂[(x 0 * v 1 - x 1 * v 0) / D, (u 0 * x 1 - u 1 * x 0) / D]
      map_add' := fun x y ↦ plane_ext_mt
        (by simp only [PiLp.add_apply, Matrix.cons_val_zero]; ring)
        (by simp only [PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring)
      map_smul' := fun r x ↦ plane_ext_mt
        (by simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, RingHom.id_apply]; ring)
        (by simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
              RingHom.id_apply]; ring)
      invFun := fun y ↦ y 0 • u + y 1 • v
      left_inv := fun x ↦ plane_ext_mt
        (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
              Matrix.cons_val_one, div_eq_mul_inv]
            linear_combination x 0 * hD_inv)
        (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
              Matrix.cons_val_one, div_eq_mul_inv]
            linear_combination x 1 * hD_inv)
      right_inv := fun y ↦ plane_ext_mt
        (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
              div_eq_mul_inv]
            linear_combination y 0 * hD_inv)
        (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
              Matrix.cons_val_one, div_eq_mul_inv]
            linear_combination y 1 * hD_inv) }
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineEquiv.vaddConst ℝ (-p₀)).trans L.toAffineEquiv
  have he_apply : ∀ x : EuclideanSpace ℝ (Fin 2), e x = L (x - p₀) := fun x ↦ by
    dsimp [e]
    rw [← sub_eq_add_neg]
  have hLu : L u = !₂[1, 0] := plane_ext_mt
    (by simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
          div_eq_mul_inv]
        linear_combination (1 : ℝ) * hD_inv)
    (by simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
          Matrix.cons_val_zero]; ring)
  have hLv : L v = !₂[0, 1] := plane_ext_mt
    (by simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
        ring)
    (by simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
          Matrix.cons_val_zero, div_eq_mul_inv]
        linear_combination (1 : ℝ) * hD_inv)
  have hep0 : e p₀ = !₂[0, 0] := by
    rw [he_apply, sub_self, map_zero]
    exact plane_ext_mt (by simp) (by simp)
  have hep1 : e p₁ = !₂[1, 0] := by
    rw [he_apply]; change L u = !₂[1, 0]; exact hLu
  have hep2 : e p₂ = !₂[α, β] := by
    rw [he_apply, hp2_comb, map_add, map_smul, map_smul, hLu, hLv]
    exact plane_ext_mt (by simp) (by simp)
  have hep3 : e p₃ = !₂[0, 1] := by
    rw [he_apply]; change L v = !₂[0, 1]; exact hLv
  let poly₀ : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
    ⟨![!₂[0, 0], !₂[1, 0], !₂[α, β], !₂[0, 1]]⟩
  have he_poly : poly.map e.toAffineMap = poly₀ := by
    refine congrArg Polygon.mk (funext fun i ↦ ?_)
    fin_cases i <;>
      simp only [map_apply, AffineEquiv.coe_toAffineMap, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    exacts [hep0, hep1, hep2, hep3]
  have he_hull : e '' poly.hull ℝ = poly₀.hull ℝ := by
    rw [show (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' poly.hull ℝ =
        e.toAffineMap '' poly.hull ℝ from rfl, ← poly.hull_map e.toAffineMap, he_poly]
  let K' : Set (EuclideanSpace ℝ (Fin 2)) := e '' K
  have hK' : IsConvexBody K' := hK.image_affineEquiv e
  have hmin' : IsMinAreaCircumscribedQuadrangle K' (poly₀.hull ℝ) := by
    rw [← he_hull]
    exact (isMinAreaCircumscribedQuadrangle_image_affineEquiv_iff e K (poly.hull ℝ)).mpr hmin
  have hm0_eq : e (poly.midpointPolygon ℝ 0) = !₂[1 / 2, 0] := by
    rw [midpointPolygon_apply, finRotate_apply]
    change e (midpoint ℝ p₀ p₁) = !₂[1 / 2, 0]
    rw [show e (midpoint ℝ p₀ p₁) = midpoint ℝ (e p₀) (e p₁) from
      e.toAffineMap.map_midpoint p₀ p₁, hep0, hep1, midpoint_eq_smul_add, invOf_eq_inv]
    exact plane_ext_mt (by simp) (by simp)
  suffices hmem' : !₂[1 / 2, 0] ∈ K' by
    rw [← hm0_eq] at hmem'
    obtain ⟨y, hy, hy_eq⟩ := hmem'
    rwa [← e.injective hy_eq]
  by_contra hm0_not
  obtain ⟨f, u_sep, v_sep, hfK', huv_sep, hfm0⟩ := geometric_hahn_banach_compact_closed
    hK'.convex hK'.isCompact (convex_singleton !₂[1 / 2, 0]) isClosed_singleton
    (Set.disjoint_singleton_right.mpr hm0_not)
  let a : ℝ := f !₂[1, 0]
  let b : ℝ := f !₂[0, 1]
  have hf_coord : ∀ x : EuclideanSpace ℝ (Fin 2), f x = a * x 0 + b * x 1 := by
    intro x
    have hx_decomp : x = x 0 • !₂[1, 0] + x 1 • !₂[0, 1] :=
      plane_ext_mt (by simp) (by simp)
    conv_lhs => rw [hx_decomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hfm0_val : f !₂[1 / 2, 0] = a / 2 := by
    rw [hf_coord]; simp; ring
  have ha2_gt : u_sep < a / 2 := by
    linarith [huv_sep, hfm0 !₂[1 / 2, 0] (Set.mem_singleton _), hfm0_val]
  let η : ℝ := a / 2 - u_sep
  have hη : 0 < η := by dsimp [η]; linarith
  have hK'_sep : ∀ x ∈ K', a * (x 0 - 1 / 2) + b * x 1 ≤ -η := by
    intro x hx
    have hfx := hfK' x hx
    rw [hf_coord] at hfx
    dsimp [η]
    linarith
  let B : ℝ := β / (4 * (|α - 1| + 2))
  have hB : 0 < B := by dsimp [B]; positivity
  let κ : ℝ := min (1 / (|b| + 1))
    (min (min (B / (|a| + 1)) (B / η))
      (min (min (1 / (4 * (|a| + 1))) (1 / (4 * η)))
        ((β * η) / (|α - 1| * (η - a / 2) ^ 2 + 1))))
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    refine lt_min (by positivity) (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity)))
  have hκ_b : κ ≤ 1 / (|b| + 1) := min_le_left _ _
  have hκ_rest : κ ≤ min (min (B / (|a| + 1)) (B / η))
      (min (min (1 / (4 * (|a| + 1))) (1 / (4 * η)))
        ((β * η) / (|α - 1| * (η - a / 2) ^ 2 + 1))) :=
    min_le_right _ _
  have hκ_B := hκ_rest.trans (min_le_left _ _)
  have hκ_qnum := hκ_rest.trans (min_le_right _ _)
  have hκ_q := hκ_qnum.trans (min_le_left _ _)
  have hκ_num := hκ_qnum.trans (min_le_right _ _)
  let ε : ℝ := κ * a
  let δ : ℝ := κ * η
  have hε_abs : |ε| ≤ B := by
    dsimp [ε]
    rw [abs_mul, abs_of_pos hκ_pos]
    have h1 : κ ≤ B / (|a| + 1) := hκ_B.trans (min_le_left _ _)
    have h2 : κ * (|a| + 1) ≤ B := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [abs_nonneg a]
  have hε_quarter : |ε| ≤ 1 / 4 := by
    dsimp [ε]
    rw [abs_mul, abs_of_pos hκ_pos]
    have h1 : κ ≤ 1 / (4 * (|a| + 1)) := hκ_q.trans (min_le_left _ _)
    have h2 : κ * (4 * (|a| + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [abs_nonneg a]
  have hδ_pos : 0 < δ := mul_pos hκ_pos hη
  have hδ_abs : δ ≤ B := by
    dsimp [δ]
    have h1 : κ ≤ B / η := hκ_B.trans (min_le_right _ _)
    exact (le_div_iff₀ hη).mp h1
  have hδ_quarter : δ ≤ 1 / 4 := by
    dsimp [δ]
    have h1 : κ ≤ 1 / (4 * η) := hκ_q.trans (min_le_right _ _)
    have h2 : κ * (4 * η) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hnum_pos : 0 < 2 * β * δ + (α - 1) * (δ - ε / 2) ^ 2 := by
    have hquad_bound : κ * (|α - 1| * (η - a / 2) ^ 2 + 1) ≤ β * η :=
      (le_div_iff₀ (by positivity)).mp hκ_num
    have habs_le : -(|α - 1| * (η - a / 2) ^ 2) ≤ (α - 1) * (η - a / 2) ^ 2 := by
      have : |α - 1| * (η - a / 2) ^ 2 = |(α - 1) * (η - a / 2) ^ 2| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (η - a / 2))]
      rw [this]
      exact neg_abs_le _
    have hid : 2 * β * δ + (α - 1) * (δ - ε / 2) ^ 2 =
        κ * (2 * β * η + κ * ((α - 1) * (η - a / 2) ^ 2)) := by
      dsimp [ε, δ]; ring
    rw [hid]
    refine mul_pos hκ_pos ?_
    have hmul_le : κ * (-(|α - 1| * (η - a / 2) ^ 2)) ≤
        κ * ((α - 1) * (η - a / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left habs_le hκ_pos.le
    have hquad_le : κ * (|α - 1| * (η - a / 2) ^ 2) ≤ β * η := by
      linarith [hquad_bound, hκ_pos]
    have hβ_η : 0 < β * η := mul_pos hβ_pos hη
    linarith
  have hκb_le1 : κ * |b| ≤ 1 := by
    have h1 : κ * (|b| + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hκ_b
    linarith
  dsimp [B] at hε_abs hδ_abs
  clear hκ_b hκ_rest hκ_B hκ_qnum hκ_q hκ_num
  have htilted := tiltedQuad_strictlyPosConvex_and_area
    hα_pos hβ_pos hsum_gt1 hε_abs hε_quarter hδ_pos hδ_abs hδ_quarter hnum_pos
  dsimp only at htilted
  rcases htilted with ⟨_, hmem_tilted, hvol_lt⟩
  set t := (δ + ε / 2) / (β - ε * (α - 1))
  let poly' : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
    ⟨![!₂[0, δ - ε / 2], !₂[1 + t * (α - 1), t * β], !₂[α, β], !₂[0, 1]]⟩
  have hK'_sub_poly' : K' ⊆ poly'.hull ℝ := by
    intro x hx
    obtain ⟨hx0, hx1, hright, htop⟩ :=
      canonicalQuad_mem_bounds hα_pos hβ_pos hsum_gt1 (hmin'.subset hx)
    have hsep := hK'_sep x hx
    have hbot : ε * (x 0 - 1 / 2) + δ ≤ x 1 := by
      have hb_mul : -b * x 1 ≤ |b| * x 1 := mul_le_mul_of_nonneg_right (neg_le_abs b) hx1
      have h1 : a * (x 0 - 1 / 2) + η ≤ |b| * x 1 := by linarith [hsep]
      have h2 : κ * (a * (x 0 - 1 / 2) + η) ≤ (κ * |b|) * x 1 := by
        calc κ * (a * (x 0 - 1 / 2) + η) ≤ κ * (|b| * x 1) :=
              mul_le_mul_of_nonneg_left h1 hκ_pos.le
          _ = (κ * |b|) * x 1 := by ring
      have h3 : (κ * |b|) * x 1 ≤ x 1 := mul_le_of_le_one_left hx1 hκb_le1
      have h4 : ε * (x 0 - 1 / 2) + δ = κ * (a * (x 0 - 1 / 2) + η) := by
        dsimp [ε, δ]; ring
      linarith
    dsimp [poly', t]
    exact hmem_tilted x hx0 hright htop hbot
  dsimp [poly', t] at hvol_lt
  exact not_lt_of_ge (hmin'.volumeReal_le ⟨poly', rfl⟩ hK'_sub_poly') hvol_lt

end EdgeMidpointTouchingHelpers

/-- **Edge-midpoint touching (`\label{prop:min_quad}`, lines 141–145)**: for every proper convex
quadrangle $Q$ of minimum area circumscribed about a planar convex body $K$, all four edge
midpoints of $Q$ belong to $K$. -/
theorem edgeMidpoints_subset_of_isMinAreaCircumscribedQuadrangle
    {K Q : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K)
    (hQ : IsProperQuadrangle Q) (hmin : IsMinAreaCircumscribedQuadrangle K Q) :
    edgeMidpoints Q ⊆ K := by
  obtain ⟨poly, hpoly, rfl⟩ := isProperQuadrangle_iff_exists_strictlyPosConvex.mp hQ
  rw [edgeMidpoints_hull_of_isStrictlyPosConvex hpoly]
  rintro _ ⟨i, rfl⟩
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact midpoint_zero_mem_of_isMinAreaCircumscribedQuadrangle hK hpoly hmin
  · have hrot1 : poly.rotate.IsStrictlyPosConvex stdPlaneOrientation :=
      (isStrictlyPosConvex_rotate_iff _ poly).mpr hpoly
    have hmin1 : IsMinAreaCircumscribedQuadrangle K (poly.rotate.hull ℝ) := by
      rwa [hull_rotate]
    have hm1 : poly.rotate.midpointPolygon ℝ 0 = poly.midpointPolygon ℝ 1 := by
      rw [midpointPolygon_apply, midpointPolygon_apply, rotate_apply, rotate_apply, finRotate_apply]
      rfl
    rw [← hm1]
    exact midpoint_zero_mem_of_isMinAreaCircumscribedQuadrangle hK hrot1 hmin1
  · have hrot2 : poly.rotate.rotate.IsStrictlyPosConvex stdPlaneOrientation :=
      (isStrictlyPosConvex_rotate_iff _ poly.rotate).mpr
        ((isStrictlyPosConvex_rotate_iff _ poly).mpr hpoly)
    have hmin2 : IsMinAreaCircumscribedQuadrangle K (poly.rotate.rotate.hull ℝ) := by
      rwa [hull_rotate, hull_rotate]
    have hm2 : poly.rotate.rotate.midpointPolygon ℝ 0 = poly.midpointPolygon ℝ 2 := by
      rw [midpointPolygon_apply, midpointPolygon_apply, rotate_apply, rotate_apply,
        rotate_apply, rotate_apply, finRotate_apply]
      rfl
    rw [← hm2]
    exact midpoint_zero_mem_of_isMinAreaCircumscribedQuadrangle hK hrot2 hmin2
  · have hrot3 : poly.rotate.rotate.rotate.IsStrictlyPosConvex stdPlaneOrientation :=
      (isStrictlyPosConvex_rotate_iff _ poly.rotate.rotate).mpr
        ((isStrictlyPosConvex_rotate_iff _ poly.rotate).mpr
          ((isStrictlyPosConvex_rotate_iff _ poly).mpr hpoly))
    have hmin3 : IsMinAreaCircumscribedQuadrangle K (poly.rotate.rotate.rotate.hull ℝ) := by
      rwa [hull_rotate, hull_rotate, hull_rotate]
    have hm3 : poly.rotate.rotate.rotate.midpointPolygon ℝ 0 = poly.midpointPolygon ℝ 3 := by
      rw [midpointPolygon_apply, midpointPolygon_apply, rotate_apply, rotate_apply,
        rotate_apply, rotate_apply, rotate_apply, rotate_apply, finRotate_apply]
      rfl
    rw [← hm3]
    exact midpoint_zero_mem_of_isMinAreaCircumscribedQuadrangle hK hrot3 hmin3

end Papers.arxiv_2506_05185
