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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2506_05185.Quadrangle

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quadrangle Area Improvement for Nearly Square Circumscribed Octagons

Stability area-improvement constructions in `EuclideanSpace ℝ (Fin 2)` for octagons of the form
$\mathrm{conv}(\{v^1, v^2, w^1, w^2\} \cup \mathbb{B}_\infty^2)$ inscribed in an axis-parallel box
of side lengths at most $c \ge \frac{14}{5}$ (`arXiv:2506.05185`, Section 3):

* **Rational area profile $\zeta_{c,\delta}(t)$**: `octagonZeta`, its closed-form derivative
  `hasDerivAt_octagonZeta`, derivative negativity `deriv_octagonZeta_neg`, strict antitonicity
  `strictAntiOn_octagonZeta` on $[-\frac{c}{2}, \infty)$, the upper bound
  `octagonZeta_le_at_neg_half`, and the endpoint identity `octagonZeta_neg_half_eq`.
* **Circumscribing quadrangle improvement**: for any points
  $v^1, v^2, w^1, w^2 \in \mathbb{R}^2$ around $\mathbb{B}_\infty^2$ with $w^1_1 - v^1_1 \le c$
  and $w^2_2 - v^2_2 \le c$ ($c \ge \frac{14}{5}$) and any $\delta \in [0, \frac{1}{10}]$, there
  exists a convex quadrangle containing $\{v^1, v^2, w^1, w^2\} \cup \mathbb{B}_\infty^2$ of area at
  most $\max\left(\frac{c(c(1+\delta)+2\delta)}{1+2\delta}, \zeta_{c,\delta}(-\frac{c}{2})\right)$
  (`exists_isQuadrangle_superset_and_volumeReal_le_max`).
* **Non-vacuity witness**: explicit asymmetric $4$-point configuration for which the constructed
  circumscribing quadrangle has area strictly smaller than $c^2$
  (`exists_isQuadrangle_superset_asymmetric_volumeReal_lt_sq`).

## Main declarations

* `Papers.arxiv_2506_05185.octagonZeta`, `octagonZeta_def`
* `Papers.arxiv_2506_05185.hasDerivAt_octagonZeta`, `deriv_octagonZeta_neg`,
  `strictAntiOn_octagonZeta`, `octagonZeta_le_at_neg_half`, `octagonZeta_neg_half_eq`
* `Papers.arxiv_2506_05185.exists_isQuadrangle_superset_and_volumeReal_le_max`
* `Papers.arxiv_2506_05185.exists_isQuadrangle_superset_asymmetric_volumeReal_lt_sq`

## Source correspondence

Corresponds to `MinimumAreaCircumscribedQuadrangles.tex`
(`arXiv:2506.05185`), Section 3 (`\label{sec:improvements}`, lines 258–611):
* Rational function $\zeta_{c,\delta}(t)$, derivative negativity, and `\eqref{eq:zeta_dec}`
  (lines 263–298): `octagonZeta`, `hasDerivAt_octagonZeta`, `deriv_octagonZeta_neg`,
  `strictAntiOn_octagonZeta`, `octagonZeta_le_at_neg_half`, and `octagonZeta_neg_half_eq`.
* `\label{lem:octagon}` (lines 300–610): `exists_isQuadrangle_superset_and_volumeReal_le_max`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_05185

open MeasureTheory Set Convex Polygon EuclideanGeometry
open scoped EuclideanGeometry Pointwise

/-! ### 1. The Rational Area Profile `octagonZeta` and Its Monotonicity -/

/-- Auxiliary rational function $\zeta_{c,\delta}(t)$ giving the area of the second-stage
circumscribing quadrangle as a function of the left coordinate $t$. -/
noncomputable def octagonZeta (c δ t : ℝ) : ℝ :=
  c / (5 * (1 - 2 * δ)) *
    ((c * (3 - 4 * δ) + t - 1) *
      (4 * c * (3 - 4 * δ) + (7 + 4 * δ - 20 * δ ^ 2) * (t - 1)) /
      (c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (t - 1))) -
  c / (5 * (1 - 2 * δ)) * (3 - 4 * δ) * (t - 1)

/-- Definitional unfolding of `octagonZeta`. -/
theorem octagonZeta_def (c δ t : ℝ) :
    octagonZeta c δ t =
      c / (5 * (1 - 2 * δ)) *
        ((c * (3 - 4 * δ) + t - 1) *
          (4 * c * (3 - 4 * δ) + (7 + 4 * δ - 20 * δ ^ 2) * (t - 1)) /
          (c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (t - 1))) -
      c / (5 * (1 - 2 * δ)) * (3 - 4 * δ) * (t - 1) :=
  rfl

private lemma one_sub_two_mul_pos {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    0 < 1 - 2 * δ := by
  linarith [hδ.2]

private lemma octagonZeta_endDen_pos {c δ : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    0 < c * (7 - 20 * δ + 20 * δ ^ 2) - 4 := by
  have hsq : 16 / 25 ≤ (1 - 2 * δ) ^ 2 := by nlinarith [hδ.2]
  have hquad : 26 / 5 ≤ 7 - 20 * δ + 20 * δ ^ 2 := by
    have heq : 7 - 20 * δ + 20 * δ ^ 2 = 5 * (1 - 2 * δ) ^ 2 + 2 := by ring
    linarith
  nlinarith

private lemma octagonZeta_den_pos {c δ t : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) (ht : -c / 2 ≤ t) :
    0 < c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (t - 1) := by
  have hend := octagonZeta_endDen_pos hc hδ
  linarith

private lemma octagonZeta_deriv_num_pos {c δ t : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) (ht : -c / 2 ≤ t) :
    0 < c ^ 2 * (9 - 48 * δ + 108 * δ ^ 2 - 80 * δ ^ 3) +
      c * (9 - 20 * δ + 20 * δ ^ 2) * (t - 1) + 2 * (t - 1) ^ 2 := by
  have hfac : c ^ 2 * (9 - 48 * δ + 108 * δ ^ 2 - 80 * δ ^ 3) +
      c * (9 - 20 * δ + 20 * δ ^ 2) * (t - 1) + 2 * (t - 1) ^ 2 =
      (t - (1 - c * (3 - 4 * δ))) * (2 * (t - 1) + c * (3 - 12 * δ + 20 * δ ^ 2)) := by
    ring
  have hf1 : 0 < t - (1 - c * (3 - 4 * δ)) := by
    nlinarith [hδ.2]
  have hq : 2 ≤ 3 - 12 * δ + 20 * δ ^ 2 := by
    have heq : 3 - 12 * δ + 20 * δ ^ 2 - 2 = (1 - 2 * δ) * (1 - 10 * δ) := by ring
    have hp : 0 ≤ (1 - 2 * δ) * (1 - 10 * δ) :=
      mul_nonneg (by linarith [hδ.2]) (by linarith [hδ.2])
    linarith
  have hf2 : 0 < 2 * (t - 1) + c * (3 - 12 * δ + 20 * δ ^ 2) := by
    nlinarith
  rw [hfac]
  exact mul_pos hf1 hf2

/-- Exact derivative of `octagonZeta c δ` at any `t ≥ -c / 2` for `c ≥ 14 / 5` and
`δ ∈ [0, 1 / 10]`. -/
theorem hasDerivAt_octagonZeta {c δ t : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) (ht : -c / 2 ≤ t) :
    HasDerivAt (octagonZeta c δ)
      (-(2 * c * (1 - 2 * δ) *
          (c ^ 2 * (9 - 48 * δ + 108 * δ ^ 2 - 80 * δ ^ 3) +
            c * (9 - 20 * δ + 20 * δ ^ 2) * (t - 1) + 2 * (t - 1) ^ 2)) /
        (c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (t - 1)) ^ 2) t := by
  have h1 : 0 < 1 - 2 * δ := one_sub_two_mul_pos hδ
  have hden_pos : 0 < c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (t - 1) := octagonZeta_den_pos hc hδ ht
  have hden_sq_pos : 0 < (c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (t - 1)) ^ 2 := sq_pos_of_pos hden_pos
  have hid : HasDerivAt (fun x : ℝ ↦ x - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have hf1 : HasDerivAt (fun x : ℝ ↦ c * (3 - 4 * δ) + x - 1) 1 t := by
    simpa using ((hasDerivAt_id t).const_add (c * (3 - 4 * δ))).sub_const 1
  have hf2 : HasDerivAt
      (fun x : ℝ ↦ 4 * c * (3 - 4 * δ) + (7 + 4 * δ - 20 * δ ^ 2) * (x - 1))
      (7 + 4 * δ - 20 * δ ^ 2) t := by
    simpa using (hid.const_mul (7 + 4 * δ - 20 * δ ^ 2)).const_add (4 * c * (3 - 4 * δ))
  have hden : HasDerivAt (fun x : ℝ ↦ c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (x - 1)) 4 t := by
    simpa using (hid.const_mul 4).const_add (c * (9 - 20 * δ + 20 * δ ^ 2))
  have hlin : HasDerivAt (fun x : ℝ ↦ c / (5 * (1 - 2 * δ)) * (3 - 4 * δ) * (x - 1))
      (c / (5 * (1 - 2 * δ)) * (3 - 4 * δ) * 1) t :=
    hid.const_mul (c / (5 * (1 - 2 * δ)) * (3 - 4 * δ))
  have hraw := (((hf1.mul hf2).div hden hden_pos.ne').const_mul (c / (5 * (1 - 2 * δ)))).sub hlin
  refine hraw.congr_deriv ?_
  dsimp only [Pi.mul_apply]
  field_simp (disch := linarith)
  ring

/-- For `c ≥ 14 / 5`, `δ ∈ [0, 1 / 10]`, and `t ≥ -c / 2`, the derivative of `octagonZeta c δ` at
`t` is strictly negative. -/
theorem deriv_octagonZeta_neg {c δ t : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) (ht : -c / 2 ≤ t) :
    deriv (octagonZeta c δ) t < 0 := by
  rw [(hasDerivAt_octagonZeta hc hδ ht).deriv]
  have hc_pos : 0 < c := by linarith
  have h1 : 0 < 1 - 2 * δ := one_sub_two_mul_pos hδ
  have hnum : 0 < c ^ 2 * (9 - 48 * δ + 108 * δ ^ 2 - 80 * δ ^ 3) +
      c * (9 - 20 * δ + 20 * δ ^ 2) * (t - 1) + 2 * (t - 1) ^ 2 :=
    octagonZeta_deriv_num_pos hc hδ ht
  have hden : 0 < c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (t - 1) := octagonZeta_den_pos hc hδ ht
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (sq_pos_of_pos hden)

/-- For `c ≥ 14 / 5` and `δ ∈ [0, 1 / 10]`, `octagonZeta c δ` is strictly decreasing on
`[-c / 2, ∞)`. -/
theorem strictAntiOn_octagonZeta {c δ : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    StrictAntiOn (octagonZeta c δ) (Set.Ici (-c / 2)) :=
  strictAntiOn_of_deriv_neg (convex_Ici (-c / 2))
    (fun _ hx ↦ (hasDerivAt_octagonZeta hc hδ hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ deriv_octagonZeta_neg hc hδ (interior_subset hx))

/-- For `c ≥ 14 / 5`, `δ ∈ [0, 1 / 10]`, and `t ≥ -c / 2`, `octagonZeta c δ t` is bounded above by
its endpoint value at `-c / 2`. -/
theorem octagonZeta_le_at_neg_half {c δ t : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) (ht : -c / 2 ≤ t) :
    octagonZeta c δ t ≤ octagonZeta c δ (-c / 2) :=
  (strictAntiOn_octagonZeta hc hδ).antitoneOn le_rfl ht ht

/-- Closed-form partial-fraction identity for `octagonZeta c δ (-c / 2)` when `c ≥ 14 / 5` and
`δ ∈ [0, 1 / 10]`. -/
theorem octagonZeta_neg_half_eq {c δ : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    octagonZeta c δ (-c / 2) =
      c / 20 * (8 * (c + 2) + 4 * c / (1 - 2 * δ) +
        (c - 2) * (c * (43 - 54 * δ) - 22 - 20 * δ) /
          (c * (7 - 20 * δ + 20 * δ ^ 2) - 4)) := by
  have h1 : 0 < 1 - 2 * δ := one_sub_two_mul_pos hδ
  have h2 : 0 < c * (7 - 20 * δ + 20 * δ ^ 2) - 4 := octagonZeta_endDen_pos hc hδ
  have hden_eq : c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (-c / 2 - 1) =
      c * (7 - 20 * δ + 20 * δ ^ 2) - 4 := by ring
  rw [octagonZeta_def, hden_eq]
  field_simp (disch := linarith)
  ring

/-! ### 2. Axis-Anchored Convex Quadrangle Helpers -/

section QuadHelpers

private lemma plane_ext_oct {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i <;> assumption

private lemma forall_fin_four_oct {p : Fin 4 → Prop} :
    (∀ i : Fin 4, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma isStrictlyPosConvex_four_of_areaForm_pos_oct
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

private noncomputable def rightBaseQuad (a b w₁ w₂ y₁ y₂ : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[a, b], !₂[a + w₁, b], !₂[a + w₂, b + y₁], !₂[a, b + y₂]]⟩

@[simp]
private lemma rightBaseQuad_zero (a b w₁ w₂ y₁ y₂ : ℝ) :
    rightBaseQuad a b w₁ w₂ y₁ y₂ 0 = !₂[a, b] := rfl

@[simp]
private lemma rightBaseQuad_one (a b w₁ w₂ y₁ y₂ : ℝ) :
    rightBaseQuad a b w₁ w₂ y₁ y₂ 1 = !₂[a + w₁, b] := rfl

@[simp]
private lemma rightBaseQuad_two (a b w₁ w₂ y₁ y₂ : ℝ) :
    rightBaseQuad a b w₁ w₂ y₁ y₂ 2 = !₂[a + w₂, b + y₁] := rfl

@[simp]
private lemma rightBaseQuad_three (a b w₁ w₂ y₁ y₂ : ℝ) :
    rightBaseQuad a b w₁ w₂ y₁ y₂ 3 = !₂[a, b + y₂] := rfl

private lemma isStrictlyPosConvex_rightBaseQuad {a b w₁ w₂ y₁ y₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hcross : 0 < w₁ * y₁ + (w₂ - w₁) * y₂) :
    (rightBaseQuad a b w₁ w₂ y₁ y₂).IsStrictlyPosConvex stdPlaneOrientation := by
  have hw1y1 : 0 < w₁ * y₁ := mul_pos hw₁ hy₁
  have hw1y2 : 0 < w₁ * y₂ := mul_pos hw₁ hy₂
  have hw2y2 : 0 < w₂ * y₂ := mul_pos hw₂ hy₂
  refine isStrictlyPosConvex_four_of_areaForm_pos_oct ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [rightBaseQuad_zero, rightBaseQuad_one, rightBaseQuad_two, rightBaseQuad_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
        stdPlaneOrientation_areaForm_apply]
      linarith

private lemma volumeReal_hull_rightBaseQuad {a b w₁ w₂ y₁ y₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hcross : 0 < w₁ * y₁ + (w₂ - w₁) * y₂) :
    volume.real ((rightBaseQuad a b w₁ w₂ y₁ y₂).hull ℝ) = (w₁ * y₁ + w₂ * y₂) / 2 := by
  rw [(isStrictlyPosConvex_rightBaseQuad hw₁ hw₂ hy₁ hy₂ hcross).measureReal_hull_eq_signedArea,
    signedArea_four_eq_diag]
  simp only [rightBaseQuad_zero, rightBaseQuad_one, rightBaseQuad_two, rightBaseQuad_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub, PiLp.sub_apply,
    stdPlaneOrientation_areaForm_apply]
  ring

private lemma mem_hull_rightBaseQuad {a b w₁ w₂ y₁ y₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hcross : 0 < w₁ * y₁ + (w₂ - w₁) * y₂)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : a ≤ x 0) (hx1 : b ≤ x 1)
    (he1 : y₁ * (x 0 - a - w₁) ≤ (w₂ - w₁) * (x 1 - b))
    (he2 : w₂ * (x 1 - b - y₁) + (y₂ - y₁) * (x 0 - a - w₂) ≤ 0) :
    x ∈ (rightBaseQuad a b w₁ w₂ y₁ y₂).hull ℝ := by
  rw [(isStrictlyPosConvex_rightBaseQuad hw₁ hw₂ hy₁ hy₂ hcross).hull_eq_iInter_closedEdgeHalfPlane,
    Set.mem_iInter, forall_fin_four_oct]
  simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
    rightBaseQuad_zero, rightBaseQuad_one, rightBaseQuad_two, rightBaseQuad_three, Fin.isValue,
    vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · linarith
  · nlinarith

private lemma isQuadrangle_image_linearIsometryEquiv {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsQuadrangle Q) (φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsQuadrangle (φ '' Q) :=
  hQ.image_affineMap φ.toLinearEquiv.toAffineEquiv.toAffineMap

private lemma union_lInfBall_subset_image_involutive
    {φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hinv : ∀ x, φ (φ x) = x) (hball : φ '' lInfBall = lInfBall)
    {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hv₁ : φ v₁ ∈ Q) (hv₂ : φ v₂ ∈ Q) (hw₁ : φ w₁ ∈ Q) (hw₂ : φ w₂ ∈ Q)
    (hlb : lInfBall ⊆ Q) :
    ({v₁, v₂, w₁, w₂} ∪ lInfBall) ⊆ φ '' Q := by
  intro x hx
  refine ⟨φ x, ?_, hinv x⟩
  rcases hx with hx | hx
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · apply hlb
    rw [← hball]
    exact ⟨x, hx, rfl⟩

private lemma subset_union_lInfBall_iff {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    {Q : Set (EuclideanSpace ℝ (Fin 2))} :
    ({v₁, v₂, w₁, w₂} ∪ lInfBall) ⊆ Q ↔
      v₁ ∈ Q ∧ v₂ ∈ Q ∧ w₁ ∈ Q ∧ w₂ ∈ Q ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
        -1 ≤ x 0 → x 0 ≤ 1 → -1 ≤ x 1 → x 1 ≤ 1 → x ∈ Q := by
  constructor
  · intro h
    refine ⟨h (Or.inl (by simp)), h (Or.inl (by simp)), h (Or.inl (by simp)),
      h (Or.inl (by simp)), fun x hx0a hx0b hx1a hx1b ↦ h (Or.inr ?_)⟩
    rw [mem_lInfBall_iff, abs_le, abs_le]
    exact ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩
  · rintro ⟨hv1, hv2, hw1, hw2, hball⟩ x hx
    rcases hx with hx | hx
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [mem_lInfBall_iff, abs_le, abs_le] at hx
      exact hball x hx.1.1 hx.1.2 hx.2.1 hx.2.2

end QuadHelpers

/-! ### 3. Step 1 and Step 2 Quadrangle Constructions -/

section CaseConstructions

private lemma step1_params_pos {a c δ : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) (ha_le : 1 ≤ -a) (ha_ge : -c / 2 ≤ a) :
    0 < 1 / 2 + δ ∧ 0 < a + c - 1 ∧ 0 < 1 - a + (a + c - 1) / (1 / 2 + δ) ∧
      0 < 1 - a ∧ 0 < c ∧
      0 < (1 - a + (a + c - 1) / (1 / 2 + δ)) * c +
        (1 - a - (1 - a + (a + c - 1) / (1 / 2 + δ))) * c := by
  have hd_pos : 0 < 1 / 2 + δ := by linarith [hδ.1]
  have hac : 0 < a + c - 1 := by linarith
  have hL : 0 < (a + c - 1) / (1 / 2 + δ) := div_pos hac hd_pos
  have hw2 : 0 < 1 - a := by linarith
  have hw1 : 0 < 1 - a + (a + c - 1) / (1 / 2 + δ) := by linarith
  have hc_pos : 0 < c := by linarith
  refine ⟨hd_pos, hac, hw1, hw2, hc_pos, ?_⟩
  have heq : (1 - a + (a + c - 1) / (1 / 2 + δ)) * c +
      (1 - a - (1 - a + (a + c - 1) / (1 / 2 + δ))) * c = (1 - a) * c := by ring
  rw [heq]
  positivity

private lemma step1_mem_hull {a b c δ : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) (ha_le : 1 ≤ -a) (ha_ge : -c / 2 ≤ a)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : a ≤ x 0) (hx1_lo : b ≤ x 1) (hx1_hi : x 1 ≤ b + c)
    (hsl : c * (1 / 2 + δ) * (x 0 - 1) ≤ (a + c - 1) * (b + c - x 1)) :
    x ∈ (rightBaseQuad a b (1 - a + (a + c - 1) / (1 / 2 + δ)) (1 - a) c c).hull ℝ := by
  obtain ⟨hd_pos, _, hw1, hw2, hc_pos, hcross⟩ := step1_params_pos hc hδ ha_le ha_ge
  refine mem_hull_rightBaseQuad hw1 hw2 hc_pos hc_pos hcross hx0 hx1_lo ?_ ?_
  · have hmul : (1 / 2 + δ) * (c * (x 0 - a - (1 - a + (a + c - 1) / (1 / 2 + δ)))) ≤
        (1 / 2 + δ) * ((1 - a - (1 - a + (a + c - 1) / (1 / 2 + δ))) * (x 1 - b)) := by
      have hL_eq : (1 / 2 + δ) * ((a + c - 1) / (1 / 2 + δ)) = a + c - 1 :=
        mul_div_cancel₀ _ hd_pos.ne'
      nlinarith
    exact le_of_mul_le_mul_left hmul hd_pos
  · nlinarith

private lemma step1_quad_exists_lower
    {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {c δ : ℝ}
    (hv₁ : v₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hv₂ : v₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hw₁ : w₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hw₂ : w₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hv₁₀ : 1 ≤ -v₁ 0) (hv₂₁ : 1 ≤ -v₂ 1) (hw₁₀ : 1 ≤ w₁ 0) (hw₂₁ : 1 ≤ w₂ 1)
    (hc₁ : w₁ 0 - v₁ 0 ≤ c) (hc₂ : w₂ 1 - v₂ 1 ≤ c)
    (hc : 14 / 5 ≤ c) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10))
    (ha_ge : -c / 2 ≤ v₁ 0) (hb_ge : -c / 2 ≤ v₂ 1)
    (hlow : w₁ 1 ≤ v₂ 1 + (1 / 2 - δ) * c) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q ∧
      ({v₁, v₂, w₁, w₂} ∪ lInfBall) ⊆ Q ∧
      volume.real Q ≤ c * (c * (1 + δ) + 2 * δ) / (1 + 2 * δ) := by
  set a := v₁ 0
  set b := v₂ 1
  let poly := rightBaseQuad a b (1 - a + (a + c - 1) / (1 / 2 + δ)) (1 - a) c c
  obtain ⟨_, hac, hw1, hw2, hc_pos, hcross⟩ := step1_params_pos hc hδ hv₁₀ ha_ge
  have hd2_pos : 0 < 1 + 2 * δ := by linarith [hδ.1]
  have hx_left : ∀ x : EuclideanSpace ℝ (Fin 2),
      a ≤ x 0 → x 0 ≤ 1 → b ≤ x 1 → x 1 ≤ b + c → x ∈ poly.hull ℝ := fun x hx0 hx0_hi hx1 hx1_hi ↦
    step1_mem_hull hc hδ hv₁₀ ha_ge hx0 hx1 hx1_hi
      (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        (mul_nonneg hac.le (by linarith)))
  refine ⟨poly.hull ℝ, ⟨poly, rfl⟩, subset_union_lInfBall_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hx_left v₁ le_rfl (by linarith) (by linarith [hv₁.1]) (by linarith [hv₁.2])
  · exact hx_left v₂ (by linarith [hv₂.1]) hv₂.2 le_rfl (by linarith)
  · refine step1_mem_hull hc hδ hv₁₀ ha_ge (by linarith) (by linarith [hw₁.1])
      (by linarith [hw₁.2]) ?_
    have hw_y : c * (1 / 2 + δ) ≤ b + c - w₁ 1 := by linarith
    calc c * (1 / 2 + δ) * (w₁ 0 - 1)
        ≤ c * (1 / 2 + δ) * (a + c - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (a + c - 1) * (c * (1 / 2 + δ)) := mul_comm _ _
      _ ≤ (a + c - 1) * (b + c - w₁ 1) := mul_le_mul_of_nonneg_left hw_y hac.le
  · exact hx_left w₂ (by linarith [hw₂.1]) hw₂.2 (by linarith) (by linarith)
  · intro x hx0a hx0b hx1a hx1b
    exact hx_left x (by linarith) hx0b (by linarith) (by linarith)
  · rw [show poly = _ from rfl, volumeReal_hull_rightBaseQuad hw1 hw2 hc_pos hc_pos hcross]
    have hvol_eq : ((1 - a + (a + c - 1) / (1 / 2 + δ)) * c + (1 - a) * c) / 2 =
        c * (c + 2 * δ - 2 * a * δ) / (1 + 2 * δ) := by
      field_simp (disch := linarith)
      ring
    rw [hvol_eq]
    refine div_le_div_of_nonneg_right ?_ hd2_pos.le
    exact mul_le_mul_of_nonneg_left (by nlinarith [hδ.1]) hc_pos.le

private lemma step1_quad_exists_upper
    {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {c δ : ℝ}
    (hv₁ : v₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hv₂ : v₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hw₁ : w₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hw₂ : w₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hv₁₀ : 1 ≤ -v₁ 0) (hv₂₁ : 1 ≤ -v₂ 1) (hw₁₀ : 1 ≤ w₁ 0) (hw₂₁ : 1 ≤ w₂ 1)
    (hc₁ : w₁ 0 - v₁ 0 ≤ c) (hc₂ : w₂ 1 - v₂ 1 ≤ c)
    (hc : 14 / 5 ≤ c) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10))
    (ha_ge : -c / 2 ≤ v₁ 0) (hb_ge : -c / 2 ≤ v₂ 1)
    (hupp : v₂ 1 + (1 / 2 + δ) * c ≤ w₁ 1) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q ∧
      ({v₁, v₂, w₁, w₂} ∪ lInfBall) ⊆ Q ∧
      volume.real Q ≤ c * (c * (1 + δ) + 2 * δ) / (1 + 2 * δ) := by
  set a := v₁ 0
  set b := v₂ 1
  let Q₀ := (rightBaseQuad a b (1 - a + (a + c - 1) / (1 / 2 + δ)) (1 - a) c c).hull ℝ
  let shift : EuclideanSpace ℝ (Fin 2) := !₂[0, 2 * b + c]
  let Q := shift +ᵥ (reflectY '' Q₀)
  obtain ⟨_, hac, hw1, hw2, hc_pos, hcross⟩ := step1_params_pos hc hδ hv₁₀ ha_ge
  have hd2_pos : 0 < 1 + 2 * δ := by linarith [hδ.1]
  have hmem_Q : ∀ x : EuclideanSpace ℝ (Fin 2),
      a ≤ x 0 → b ≤ x 1 → x 1 ≤ b + c →
      c * (1 / 2 + δ) * (x 0 - 1) ≤ (a + c - 1) * (x 1 - b) → x ∈ Q := by
    intro x hx0 hx1_lo hx1_hi hsl
    let y : EuclideanSpace ℝ (Fin 2) := !₂[x 0, 2 * b + c - x 1]
    have hy0 : y 0 = x 0 := rfl
    have hy1 : y 1 = 2 * b + c - x 1 := rfl
    have hy : y ∈ Q₀ := step1_mem_hull hc hδ hv₁₀ ha_ge
      (by rw [hy0]; exact hx0) (by rw [hy1]; linarith) (by rw [hy1]; linarith)
      (by rw [hy0, hy1]; linarith)
    refine ⟨reflectY y, ⟨y, hy, rfl⟩, plane_ext_oct ?_ ?_⟩
    · simp [shift, hy0]
    · simp [shift, hy1, vadd_eq_add]
  have hx_left : ∀ x : EuclideanSpace ℝ (Fin 2),
      a ≤ x 0 → x 0 ≤ 1 → b ≤ x 1 → x 1 ≤ b + c → x ∈ Q := fun x hx0 hx0_hi hx1 hx1_hi ↦
    hmem_Q x hx0 hx1 hx1_hi
      (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        (mul_nonneg hac.le (by linarith)))
  refine ⟨Q, (isQuadrangle_image_linearIsometryEquiv ⟨_, rfl⟩ reflectY).vadd shift,
    subset_union_lInfBall_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hx_left v₁ le_rfl (by linarith) (by linarith [hv₁.1]) (by linarith [hv₁.2])
  · exact hx_left v₂ (by linarith [hv₂.1]) hv₂.2 le_rfl (by linarith)
  · refine hmem_Q w₁ (by linarith) (by linarith [hw₁.1]) (by linarith [hw₁.2]) ?_
    have hw_y : c * (1 / 2 + δ) ≤ w₁ 1 - b := by linarith
    calc c * (1 / 2 + δ) * (w₁ 0 - 1)
        ≤ c * (1 / 2 + δ) * (a + c - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (a + c - 1) * (c * (1 / 2 + δ)) := mul_comm _ _
      _ ≤ (a + c - 1) * (w₁ 1 - b) := mul_le_mul_of_nonneg_left hw_y hac.le
  · exact hx_left w₂ (by linarith [hw₂.1]) hw₂.2 (by linarith) (by linarith)
  · intro x hx0a hx0b hx1a hx1b
    exact hx_left x (by linarith) hx0b (by linarith) (by linarith)
  · dsimp only [Q, Q₀]
    rw [volumeReal_vadd, volumeReal_image_linearIsometryEquiv,
      volumeReal_hull_rightBaseQuad hw1 hw2 hc_pos hc_pos hcross]
    have hvol_eq : ((1 - a + (a + c - 1) / (1 / 2 + δ)) * c + (1 - a) * c) / 2 =
        c * (c + 2 * δ - 2 * a * δ) / (1 + 2 * δ) := by
      field_simp (disch := linarith)
      ring
    rw [hvol_eq]
    refine div_le_div_of_nonneg_right ?_ hd2_pos.le
    exact mul_le_mul_of_nonneg_left (by nlinarith [hδ.1]) hc_pos.le

private lemma step1_quad_exists_horiz
    {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {c δ : ℝ}
    (hv₁ : v₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hv₂ : v₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hw₁ : w₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hw₂ : w₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hv₁₀ : 1 ≤ -v₁ 0) (hv₂₁ : 1 ≤ -v₂ 1) (hw₁₀ : 1 ≤ w₁ 0) (hw₂₁ : 1 ≤ w₂ 1)
    (hc₁ : w₁ 0 - v₁ 0 ≤ c) (hc₂ : w₂ 1 - v₂ 1 ≤ c)
    (hc : 14 / 5 ≤ c) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10))
    (ha_ge : -c / 2 ≤ v₁ 0) (hb_ge : -c / 2 ≤ v₂ 1)
    (hoff : δ * c < |w₁ 1 - (v₂ 1 + c / 2)|) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q ∧
      ({v₁, v₂, w₁, w₂} ∪ lInfBall) ⊆ Q ∧
      volume.real Q ≤ c * (c * (1 + δ) + 2 * δ) / (1 + 2 * δ) := by
  rcases lt_abs.mp hoff with hgt | hlt
  · exact step1_quad_exists_upper hv₁ hv₂ hw₁ hw₂ hv₁₀ hv₂₁ hw₁₀ hw₂₁ hc₁ hc₂ hc hδ ha_ge hb_ge
      (by linarith)
  · exact step1_quad_exists_lower hv₁ hv₂ hw₁ hw₂ hv₁₀ hv₂₁ hw₁₀ hw₂₁ hc₁ hc₂ hc hδ ha_ge hb_ge
      (by linarith)

private lemma step2_w_sub_eq {c δ a : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) (ha_ge : -c / 2 ≤ a) :
    c * (4 * c * (3 - 4 * δ) + (7 + 4 * δ - 20 * δ ^ 2) * (a - 1)) /
        (c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (a - 1)) - (1 - a) =
      4 * (c * (3 - 4 * δ) + a - 1) * (a + c - 1) /
        (c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (a - 1)) := by
  have hD : 0 < c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (a - 1) := octagonZeta_den_pos hc hδ ha_ge
  field_simp (disch := linarith)
  ring

private lemma step2_y_sub_eq {c δ a : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) (ha_ge : -c / 2 ≤ a) :
    2 * c * (3 - 4 * δ) / (5 * (1 - 2 * δ)) -
        2 * c * (1 - 2 * δ) * (c * (3 - 4 * δ) + a - 1) /
          (c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (a - 1)) =
      2 / (5 * (1 - 2 * δ)) *
        (c * (4 * c * (3 - 4 * δ) + (7 + 4 * δ - 20 * δ ^ 2) * (a - 1)) /
          (c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (a - 1))) := by
  have h1 : 0 < 1 - 2 * δ := one_sub_two_mul_pos hδ
  have hD : 0 < c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (a - 1) := octagonZeta_den_pos hc hδ ha_ge
  field_simp (disch := linarith)
  ring

private lemma step2_area_eq_octagonZeta {c δ a : ℝ} (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) (ha_ge : -c / 2 ≤ a) :
    ((1 - a) * (2 * c * (1 - 2 * δ) * (c * (3 - 4 * δ) + a - 1) /
          (c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (a - 1))) +
        (c * (4 * c * (3 - 4 * δ) + (7 + 4 * δ - 20 * δ ^ 2) * (a - 1)) /
          (c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (a - 1))) *
          (2 * c * (3 - 4 * δ) / (5 * (1 - 2 * δ)))) / 2 =
      octagonZeta c δ a := by
  have h1 : 0 < 1 - 2 * δ := one_sub_two_mul_pos hδ
  have hD : 0 < c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (a - 1) := octagonZeta_den_pos hc hδ ha_ge
  rw [octagonZeta_def]
  field_simp (disch := linarith)
  ring

private lemma step2_quad_exists
    {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {c δ : ℝ}
    (hv₁ : v₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hv₂ : v₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hw₁ : w₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hw₂ : w₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hv₁₀ : 1 ≤ -v₁ 0) (hv₂₁ : 1 ≤ -v₂ 1) (hw₁₀ : 1 ≤ w₁ 0) (hw₂₁ : 1 ≤ w₂ 1)
    (hc₁ : w₁ 0 - v₁ 0 ≤ c) (hc₂ : w₂ 1 - v₂ 1 ≤ c)
    (hc : 14 / 5 ≤ c) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10))
    (ha_ge : -c / 2 ≤ v₁ 0) (hb_ge : -c / 2 ≤ v₂ 1)
    (hmid₁ : |w₁ 1 - (v₂ 1 + c / 2)| ≤ δ * c)
    (hmid₂ : |w₂ 0 - (v₁ 0 + c / 2)| ≤ δ * c) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q ∧
      ({v₁, v₂, w₁, w₂} ∪ lInfBall) ⊆ Q ∧
      volume.real Q ≤ octagonZeta c δ (-c / 2) := by
  set a := v₁ 0
  set b := v₂ 1
  set D := c * (9 - 20 * δ + 20 * δ ^ 2) + 4 * (a - 1)
  let w₁_len : ℝ := 1 - a
  let w₂_len : ℝ := c * (4 * c * (3 - 4 * δ) + (7 + 4 * δ - 20 * δ ^ 2) * (a - 1)) / D
  let y₁_len : ℝ := 2 * c * (1 - 2 * δ) * (c * (3 - 4 * δ) + a - 1) / D
  let y₂_len : ℝ := 2 * c * (3 - 4 * δ) / (5 * (1 - 2 * δ))
  let poly := rightBaseQuad a b w₁_len w₂_len y₁_len y₂_len
  have h1 : 0 < 1 - 2 * δ := one_sub_two_mul_pos hδ
  have h5 : 0 < 5 * (1 - 2 * δ) := by positivity
  have hc_pos : 0 < c := by linarith
  have hD : 0 < D := octagonZeta_den_pos hc hδ ha_ge
  have hac : 0 < a + c - 1 := by linarith
  have hc3 : 0 < c * (3 - 4 * δ) + a - 1 := by nlinarith [hδ.2]
  have hw1_pos : 0 < w₁_len := by dsimp [w₁_len]; linarith
  have hw_diff_eq : w₂_len - w₁_len = 4 * (c * (3 - 4 * δ) + a - 1) * (a + c - 1) / D :=
    step2_w_sub_eq hc hδ ha_ge
  have hw_diff_pos : 0 < w₂_len - w₁_len := by
    rw [hw_diff_eq]
    positivity
  have hw2_pos : 0 < w₂_len := by linarith
  have hy1_pos : 0 < y₁_len := by
    dsimp [y₁_len]
    positivity
  have hy2_pos : 0 < y₂_len := by
    dsimp [y₂_len]
    have : 0 < 3 - 4 * δ := by linarith [hδ.2]
    positivity
  have hcross : 0 < w₁_len * y₁_len + (w₂_len - w₁_len) * y₂_len := by positivity
  have hy_sub : y₂_len - y₁_len = 2 / (5 * (1 - 2 * δ)) * w₂_len :=
    step2_y_sub_eq hc hδ ha_ge
  have hmem_poly : ∀ x : EuclideanSpace ℝ (Fin 2),
      a ≤ x 0 → b ≤ x 1 →
      c * (1 - 2 * δ) * (x 0 - 1) ≤ 2 * (a + c - 1) * (x 1 - b) →
      5 * (1 - 2 * δ) * (x 1 - b) + 2 * (x 0 - a) ≤ 2 * c * (3 - 4 * δ) →
      x ∈ poly.hull ℝ := by
    intro x hx0 hx1 he1_lin he2_lin
    refine mem_hull_rightBaseQuad hw1_pos hw2_pos hy1_pos hy2_pos hcross hx0 hx1 ?_ ?_
    · rw [hw_diff_eq]
      have hK : 0 < 2 * (c * (3 - 4 * δ) + a - 1) / D := by positivity
      have he1_id : y₁_len * (x 0 - a - w₁_len) =
          (2 * (c * (3 - 4 * δ) + a - 1) / D) * (c * (1 - 2 * δ) * (x 0 - 1)) := by
        dsimp [y₁_len, w₁_len]; ring
      have he1_rhs : 4 * (c * (3 - 4 * δ) + a - 1) * (a + c - 1) / D * (x 1 - b) =
          (2 * (c * (3 - 4 * δ) + a - 1) / D) * (2 * (a + c - 1) * (x 1 - b)) := by
        ring
      rw [he1_id, he1_rhs]
      exact mul_le_mul_of_nonneg_left he1_lin hK.le
    · have hy1_eq : y₁_len = y₂_len - 2 / (5 * (1 - 2 * δ)) * w₂_len := by linarith
      have he2_id : w₂_len * (x 1 - b - y₁_len) + (y₂_len - y₁_len) * (x 0 - a - w₂_len) =
          (w₂_len / (5 * (1 - 2 * δ))) *
            (5 * (1 - 2 * δ) * (x 1 - b) + 2 * (x 0 - a) - 2 * c * (3 - 4 * δ)) := by
        rw [hy_sub, hy1_eq]
        dsimp [y₂_len]
        field_simp (disch := linarith)
        ring
      rw [he2_id]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hw2_pos.le h5.le) (by linarith)
  have hx_box : ∀ x : EuclideanSpace ℝ (Fin 2),
      a ≤ x 0 → x 0 ≤ 1 → b ≤ x 1 → x 1 ≤ 1 → x ∈ poly.hull ℝ := by
    intro x hx0 hx0_hi hx1 hx1_hi
    refine hmem_poly x hx0 hx1
      (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        (mul_nonneg (by linarith) (by linarith))) ?_
    have hstep1 : 5 * (1 - 2 * δ) * (x 1 - b) + 2 * (x 0 - a) ≤
        (7 - 10 * δ) * (1 + c / 2) := by
      nlinarith [hδ.2]
    have hstep2 : (7 - 10 * δ) * (1 + c / 2) ≤ 2 * c * (3 - 4 * δ) := by
      nlinarith [hδ.1, hδ.2]
    linarith
  obtain ⟨hw1_lo, hw1_hi⟩ := abs_le.mp hmid₁
  obtain ⟨-, hw2_hi⟩ := abs_le.mp hmid₂
  refine ⟨poly.hull ℝ, ⟨poly, rfl⟩, subset_union_lInfBall_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hx_box v₁ le_rfl (by linarith) (by linarith [hv₁.1]) hv₁.2
  · exact hx_box v₂ (by linarith [hv₂.1]) hv₂.2 le_rfl (by linarith)
  · refine hmem_poly w₁ (by linarith) (by linarith [hw₁.1]) ?_ ?_
    · have hw1_y : c * (1 - 2 * δ) ≤ 2 * (w₁ 1 - b) := by linarith
      calc c * (1 - 2 * δ) * (w₁ 0 - 1)
          ≤ c * (1 - 2 * δ) * (a + c - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (a + c - 1) * (c * (1 - 2 * δ)) := mul_comm _ _
        _ ≤ (a + c - 1) * (2 * (w₁ 1 - b)) := mul_le_mul_of_nonneg_left hw1_y hac.le
        _ = 2 * (a + c - 1) * (w₁ 1 - b) := by ring
    · have hw1_top : w₁ 1 - b ≤ (1 / 2 + δ) * c := by linarith
      have htop : 5 * (1 - 2 * δ) * (w₁ 1 - b) ≤ 5 * (1 - 2 * δ) * ((1 / 2 + δ) * c) :=
        mul_le_mul_of_nonneg_left hw1_top h5.le
      nlinarith [hδ.1, hδ.2]
  · refine hmem_poly w₂ (by linarith [hw₂.1]) (by linarith)
      (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hw₂.2]))
        (mul_nonneg (by linarith) (by linarith))) ?_
    have hw2_top : w₂ 1 - b ≤ c := by linarith
    have htop : 5 * (1 - 2 * δ) * (w₂ 1 - b) ≤ 5 * (1 - 2 * δ) * c :=
      mul_le_mul_of_nonneg_left hw2_top h5.le
    linarith
  · intro x hx0a hx0b hx1a hx1b
    exact hx_box x (by linarith) hx0b (by linarith) hx1b
  · rw [show poly = _ from rfl,
      volumeReal_hull_rightBaseQuad hw1_pos hw2_pos hy1_pos hy2_pos hcross,
      step2_area_eq_octagonZeta hc hδ ha_ge]
    exact octagonZeta_le_at_neg_half hc hδ ha_ge

private lemma exists_quad_of_aligned
    {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {c δ : ℝ}
    (hv₁ : v₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hv₂ : v₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hw₁ : w₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hw₂ : w₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hv₁₀ : 1 ≤ -v₁ 0) (hv₂₁ : 1 ≤ -v₂ 1) (hw₁₀ : 1 ≤ w₁ 0) (hw₂₁ : 1 ≤ w₂ 1)
    (hc₁ : w₁ 0 - v₁ 0 ≤ c) (hc₂ : w₂ 1 - v₂ 1 ≤ c)
    (hc : 14 / 5 ≤ c) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10))
    (halign₁ : -v₁ 0 ≤ w₁ 0) (halign₂ : -v₂ 1 ≤ w₂ 1) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q ∧
      ({v₁, v₂, w₁, w₂} ∪ lInfBall) ⊆ Q ∧
      volume.real Q ≤ max (c * (c * (1 + δ) + 2 * δ) / (1 + 2 * δ)) (octagonZeta c δ (-c / 2)) := by
  have ha_ge : -c / 2 ≤ v₁ 0 := by linarith
  have hb_ge : -c / 2 ≤ v₂ 1 := by linarith
  rcases lt_or_ge (δ * c) (|w₁ 1 - (v₂ 1 + c / 2)|) with hoff₁ | hmid₁
  · obtain ⟨Q, hQ, hsub, hvol⟩ :=
      step1_quad_exists_horiz hv₁ hv₂ hw₁ hw₂ hv₁₀ hv₂₁ hw₁₀ hw₂₁ hc₁ hc₂ hc hδ ha_ge hb_ge hoff₁
    exact ⟨Q, hQ, hsub, hvol.trans (le_max_left _ _)⟩
  · rcases lt_or_ge (δ * c) (|w₂ 0 - (v₁ 0 + c / 2)|) with hoff₂ | hmid₂
    · obtain ⟨Q, hQ, hsub, hvol⟩ :=
        step1_quad_exists_horiz
          (v₁ := swapXY v₂) (v₂ := swapXY v₁) (w₁ := swapXY w₂) (w₂ := swapXY w₁)
          hv₂ hv₁ hw₂ hw₁ hv₂₁ hv₁₀ hw₂₁ hw₁₀ hc₂ hc₁ hc hδ hb_ge ha_ge hoff₂
      refine ⟨swapXY '' Q, isQuadrangle_image_linearIsometryEquiv hQ swapXY,
        union_lInfBall_subset_image_involutive swapXY_swapXY swapXY_image_lInfBall
          (hsub (Or.inl (by simp))) (hsub (Or.inl (by simp)))
          (hsub (Or.inl (by simp))) (hsub (Or.inl (by simp)))
          (fun z hz ↦ hsub (Or.inr hz)), ?_⟩
      rw [volumeReal_image_linearIsometryEquiv]
      exact hvol.trans (le_max_left _ _)
    · obtain ⟨Q, hQ, hsub, hvol⟩ :=
        step2_quad_exists hv₁ hv₂ hw₁ hw₂ hv₁₀ hv₂₁ hw₁₀ hw₂₁ hc₁ hc₂ hc hδ ha_ge hb_ge hmid₁ hmid₂
      exact ⟨Q, hQ, hsub, hvol.trans (le_max_right _ _)⟩

private lemma exists_quad_of_horiz_aligned
    {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {c δ : ℝ}
    (hv₁ : v₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hv₂ : v₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hw₁ : w₁ 1 ∈ Set.Icc (-1 : ℝ) 1) (hw₂ : w₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hv₁₀ : 1 ≤ -v₁ 0) (hv₂₁ : 1 ≤ -v₂ 1) (hw₁₀ : 1 ≤ w₁ 0) (hw₂₁ : 1 ≤ w₂ 1)
    (hc₁ : w₁ 0 - v₁ 0 ≤ c) (hc₂ : w₂ 1 - v₂ 1 ≤ c)
    (hc : 14 / 5 ≤ c) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10))
    (halign₁ : -v₁ 0 ≤ w₁ 0) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q ∧
      ({v₁, v₂, w₁, w₂} ∪ lInfBall) ⊆ Q ∧
      volume.real Q ≤ max (c * (c * (1 + δ) + 2 * δ) / (1 + 2 * δ)) (octagonZeta c δ (-c / 2)) := by
  rcases le_or_gt (-v₂ 1) (w₂ 1) with halign₂ | hflip₂
  · exact exists_quad_of_aligned hv₁ hv₂ hw₁ hw₂ hv₁₀ hv₂₁ hw₁₀ hw₂₁ hc₁ hc₂ hc hδ halign₁ halign₂
  · obtain ⟨Q, hQ, hsub, hvol⟩ := exists_quad_of_aligned
      (v₁ := reflectY v₁) (v₂ := reflectY w₂) (w₁ := reflectY w₁) (w₂ := reflectY v₂)
      ⟨by rw [reflectY_apply_one]; linarith [hv₁.2], by rw [reflectY_apply_one]; linarith [hv₁.1]⟩
      hw₂
      ⟨by rw [reflectY_apply_one]; linarith [hw₁.2], by rw [reflectY_apply_one]; linarith [hw₁.1]⟩
      hv₂
      (by simpa using hv₁₀) (by simpa using hw₂₁) (by simpa using hw₁₀) (by simpa using hv₂₁)
      (by simpa using hc₁)
      (by rw [reflectY_apply_one, reflectY_apply_one]; linarith)
      hc hδ (by simpa using halign₁)
      (by rw [reflectY_apply_one, reflectY_apply_one]; linarith)
    refine ⟨reflectY '' Q, isQuadrangle_image_linearIsometryEquiv hQ reflectY,
      union_lInfBall_subset_image_involutive reflectY_reflectY reflectY_image_lInfBall
        (hsub (Or.inl (by simp))) (hsub (Or.inl (by simp)))
        (hsub (Or.inl (by simp))) (hsub (Or.inl (by simp)))
        (fun z hz ↦ hsub (Or.inr hz)), ?_⟩
    rwa [volumeReal_image_linearIsometryEquiv]

end CaseConstructions

/-! ### 4. Main Octagon Area-Improvement Theorem and Non-Vacuity Witness -/

/-- **Octagon circumscribing quadrangle improvement**: for any four points
`v₁, v₂, w₁, w₂ ∈ EuclideanSpace ℝ (Fin 2)` around `lInfBall` with `v₁ 1, v₂ 0, w₁ 1,
w₂ 0 ∈ [-1, 1]`, `-v₁ 0, -v₂ 1, w₁ 0, w₂ 1 ≥ 1`, and `w₁ 0 - v₁ 0, w₂ 1 - v₂ 1 ≤ c` for
`c ≥ 14 / 5`, and any `δ ∈ [0, 1 / 10]`, there exists a convex quadrangle containing
`{v₁, v₂, w₁, w₂} ∪ lInfBall` of area at most
`max (c * (c * (1 + δ) + 2 * δ) / (1 + 2 * δ)) (octagonZeta c δ (-c / 2))`. -/
theorem exists_isQuadrangle_superset_and_volumeReal_le_max
    {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {c δ : ℝ}
    (hv₁ : v₁ 1 ∈ Set.Icc (-1 : ℝ) 1)
    (hv₂ : v₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hw₁ : w₁ 1 ∈ Set.Icc (-1 : ℝ) 1)
    (hw₂ : w₂ 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hv₁₀ : 1 ≤ -v₁ 0)
    (hv₂₁ : 1 ≤ -v₂ 1)
    (hw₁₀ : 1 ≤ w₁ 0)
    (hw₂₁ : 1 ≤ w₂ 1)
    (hc₁ : w₁ 0 - v₁ 0 ≤ c)
    (hc₂ : w₂ 1 - v₂ 1 ≤ c)
    (hc : 14 / 5 ≤ c)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q ∧
      ({v₁, v₂, w₁, w₂} ∪ lInfBall) ⊆ Q ∧
      volume.real Q ≤ max (c * (c * (1 + δ) + 2 * δ) / (1 + 2 * δ)) (octagonZeta c δ (-c / 2)) := by
  rcases le_or_gt (-v₁ 0) (w₁ 0) with halign₁ | hflip₁
  · exact exists_quad_of_horiz_aligned hv₁ hv₂ hw₁ hw₂ hv₁₀ hv₂₁ hw₁₀ hw₂₁ hc₁ hc₂ hc hδ halign₁
  · obtain ⟨Q, hQ, hsub, hvol⟩ := exists_quad_of_horiz_aligned
      (v₁ := reflectX w₁) (v₂ := reflectX v₂) (w₁ := reflectX v₁) (w₂ := reflectX w₂)
      hw₁
      ⟨by rw [reflectX_apply_zero]; linarith [hv₂.2], by rw [reflectX_apply_zero]; linarith [hv₂.1]⟩
      hv₁
      ⟨by rw [reflectX_apply_zero]; linarith [hw₂.2], by rw [reflectX_apply_zero]; linarith [hw₂.1]⟩
      (by simpa using hw₁₀) (by simpa using hv₂₁) (by simpa using hv₁₀) (by simpa using hw₂₁)
      (by rw [reflectX_apply_zero, reflectX_apply_zero]; linarith)
      (by simpa using hc₂) hc hδ
      (by rw [reflectX_apply_zero, reflectX_apply_zero]; linarith)
    refine ⟨reflectX '' Q, isQuadrangle_image_linearIsometryEquiv hQ reflectX,
      union_lInfBall_subset_image_involutive reflectX_reflectX reflectX_image_lInfBall
        (hsub (Or.inl (by simp))) (hsub (Or.inl (by simp)))
        (hsub (Or.inl (by simp))) (hsub (Or.inl (by simp)))
        (fun z hz ↦ hsub (Or.inr hz)), ?_⟩
    rwa [volumeReal_image_linearIsometryEquiv]

/-- **Non-vacuity witness**: for the asymmetric four-point configuration
`v₁ = (-6 / 5, -3 / 10)`, `v₂ = (1 / 2, -7 / 5)`, `w₁ = (3 / 2, 1 / 5)`, `w₂ = (1 / 4, 7 / 5)`
and `c = 57 / 20`, `exists_isQuadrangle_superset_and_volumeReal_le_max` (instantiated at
`δ = 1 / 40`) produces a convex quadrangle containing `{v₁, v₂, w₁, w₂} ∪ lInfBall` of
area strictly smaller than `c ^ 2`. -/
theorem exists_isQuadrangle_superset_asymmetric_volumeReal_lt_sq :
    let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[-6 / 5, -3 / 10]
    let v₂ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, -7 / 5]
    let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, 1 / 5]
    let w₂ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 7 / 5]
    let c : ℝ := 57 / 20
    ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsQuadrangle Q ∧
      ({v₁, v₂, w₁, w₂} ∪ lInfBall) ⊆ Q ∧
      volume.real Q < c ^ 2 := by
  dsimp only
  obtain ⟨Q, hQ, hsub, hvol⟩ :=
    exists_isQuadrangle_superset_and_volumeReal_le_max
      (v₁ := !₂[-6 / 5, -3 / 10]) (v₂ := !₂[1 / 2, -7 / 5])
      (w₁ := !₂[3 / 2, 1 / 5]) (w₂ := !₂[1 / 4, 7 / 5])
      (c := 57 / 20) (δ := 1 / 40)
      (by simp only [Matrix.cons_val_one]; norm_num)
      (by simp only [Matrix.cons_val_zero]; norm_num)
      (by simp only [Matrix.cons_val_one]; norm_num)
      (by simp only [Matrix.cons_val_zero]; norm_num)
      (by simp only [Matrix.cons_val_zero]; norm_num)
      (by simp only [Matrix.cons_val_one]; norm_num)
      (by simp only [Matrix.cons_val_zero]; norm_num)
      (by simp only [Matrix.cons_val_one]; norm_num)
      (by simp only [Matrix.cons_val_zero]; norm_num)
      (by simp only [Matrix.cons_val_one]; norm_num)
      (by norm_num) (by norm_num)
  refine ⟨Q, hQ, hsub, hvol.trans_lt ?_⟩
  rw [octagonZeta_def]
  norm_num

end Papers.arxiv_2506_05185
