module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lael Edwards-Costa, "Outer length billiards
   on polygons", arXiv:2510.11869, https://arxiv.org/abs/2510.11869. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2510_11869.Defs
public import Papers.arxiv_2510_11869.FocalEllipses

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Visual Angle, Auxiliary Radius, and Circle-Center Asymptotics

This module formalizes the support visual angle, minimum directional width, aspect ratio, and
small-table asymptotic expansions of the visual angle, auxiliary circle radius, and auxiliary
circle center for planar outer length billiards from Lael Edwards-Costa, *Outer length billiards on
polygons* (`arXiv:2510.11869v1`), proved under standard Lean axioms.

- **Main declarations**: `supportVisualAngle`, `minPlanarWidth`, `aspectRatio`, `polarAngle`,
  `lemma_phi`, `lemma_radius`, `circleCenter_sub_symplecticPolarDual_bound`, `unitDiamSquare`,
  `unitDiamSquareBody`, `not_unscaled_lemma_phi`, `not_unscaled_lemma_radius`.
- **Source correspondence**: `fourth_polygons.tex` (`arXiv:2510.11869v1`), `lem:phi`, `lem:radius`,
  and the asymptotic step of `thm:centers`.
- **Formalization notes**: In `lem:phi` and `lem:radius`, the printed hypothesis
  $|r - 1| \le C_1$ omits the table-diameter factor $d$ from the scaled annulus width
  $|r - 1| \le d C_1$; the literal unscaled statements fail on the unit-diameter centered square
  `unitDiamSquare` at $x = (2, 0)$ (`not_unscaled_lemma_phi`, `not_unscaled_lemma_radius`), and
  hold under $|r - 1| \le d C_1$ (`lemma_phi`, `lemma_radius`).
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set ConvexBody
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Internal 2D Euclidean, Trigonometric, and Rotation Helpers -/

private noncomputable def perpVec (u : Plane) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u 1, u 0]

private lemma perpVec_zero (u : Plane) : perpVec u 0 = -u 1 := rfl
private lemma perpVec_one (u : Plane) : perpVec u 1 = u 0 := rfl

private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma abs_coord_le_norm (v : Plane) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  fin_cases i <;>
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      (by simp only [Fin.zero_eta, Fin.mk_one]; rw [sq_abs, norm_sq_fin2]; nlinarith)

private lemma norm_perpVec (u : Plane) : ‖perpVec u‖ = ‖u‖ := by
  nlinarith [norm_nonneg (perpVec u), norm_nonneg u, show ‖perpVec u‖ ^ 2 = ‖u‖ ^ 2 by
    rw [norm_sq_fin2, norm_sq_fin2, perpVec_zero, perpVec_one]; ring]

private lemma neg_perpVec_sub_perpVec (u v : Plane) :
    -perpVec u - perpVec v = -perpVec (u + v) := by
  ext i; fin_cases i <;> simp [perpVec_zero, perpVec_one]; ring

private lemma perpVec_planarUnitVec (θ : ℝ) : perpVec (planarUnitVec θ) = planarTangentVec θ := by
  ext i; fin_cases i <;> simp [perpVec_zero, perpVec_one]

private lemma inner_sq_add_areaForm_sq (u v : Plane) :
    inner ℝ u v ^ 2 + areaForm u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_fin2, stdPlaneOrientation_areaForm_apply, norm_sq_fin2, norm_sq_fin2]; ring

private lemma smul_of_areaForm_eq_zero {u v : Plane} (hu : u ≠ 0) (h : areaForm u v = 0) :
    v = (inner ℝ u v / ‖u‖ ^ 2) • u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by rwa [stdPlaneOrientation_areaForm_apply] at h
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div] <;> rw [eq_div_iff hn, inner_fin2, norm_sq_fin2] <;>
    first | linear_combination -u 1 * hdet | linear_combination u 0 * hdet

private lemma finrank_direction_line {p q : Plane} (hpq : p ≠ q) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]

private lemma eq_line_of_finrank_one {ℓ : AffineSubspace ℝ Plane}
    (hfr : Module.finrank ℝ ℓ.direction = 1) {p q : Plane} (hp : p ∈ ℓ) (hq : q ∈ ℓ)
    (hpq : p ≠ q) : ℓ = line[ℝ, p, q] :=
  (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (affineSpan_le.mpr (pair_subset hp hq)))
      ((finrank_direction_line hpq).trans hfr.symm))
    ⟨p, left_mem_affineSpan_pair ℝ p q⟩ (affineSpan_le.mpr (pair_subset hp hq))).symm

private lemma mem_line_iff_areaForm_eq_zero {p q z : Plane} (hpq : p ≠ q) :
    z ∈ line[ℝ, p, q] ↔ areaForm (q - p) (z - p) = 0 := by
  refine ⟨fun hz ↦ ?_, fun h0 ↦ (show AffineMap.lineMap p q
      (inner ℝ (q - p) (z - p) / ‖q - p‖ ^ 2) = z by
        rw [AffineMap.lineMap_apply_module',
          ← smul_of_areaForm_eq_zero (sub_ne_zero.mpr hpq.symm) h0, sub_add_cancel]) ▸
    AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q)⟩
  rcases Submodule.mem_span_singleton.mp (by
    simpa [direction_affineSpan, vectorSpan_pair] using
      AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)) with ⟨t, ht⟩
  rw [← show t • (p - q) = z - p from ht, map_smul, smul_eq_mul, show p - q = -(q - p) by abel,
    map_neg, Orientation.areaForm_apply_self, neg_zero, mul_zero]

private lemma exists_pos_smul_of_mem_line {K : Set Plane} {x : Plane} {ℓ : AffineSubspace ℝ Plane}
    (hKv : Convex ℝ K) (hxo : x ∉ K) (hfr : Module.finrank ℝ ℓ.direction = 1) (hxℓ : x ∈ ℓ)
    {p q : Plane} (hpK : p ∈ K) (hpℓ : p ∈ ℓ) (hqK : q ∈ K) (hqℓ : q ∈ ℓ) :
    ∃ t > (0 : ℝ), q - x = t • (p - x) := by
  have hxp : x ≠ p := fun h ↦ hxo (h ▸ hpK)
  have hxq : x ≠ q := fun h ↦ hxo (h ▸ hqK)
  let t : ℝ := inner ℝ (p - x) (q - x) / ‖p - x‖ ^ 2
  have hq : q - x = t • (p - x) := smul_of_areaForm_eq_zero (sub_ne_zero.mpr hxp.symm)
    ((mem_line_iff_areaForm_eq_zero hxp).mp (eq_line_of_finrank_one hfr hxℓ hpℓ hxp ▸ hqℓ))
  have ht0 : t ≠ 0 := fun h0 ↦ hxq (by rw [h0, zero_smul, sub_eq_zero] at hq; exact hq.symm)
  refine ⟨t, lt_of_le_of_ne ?_ ht0.symm, hq⟩
  by_contra ht_neg; push Not at ht_neg; have hd : 0 < 1 - t := by linarith
  refine hxo ?_; convert hKv hpK hqK (a := -t / (1 - t)) (b := 1 / (1 - t))
    (div_nonneg (by linarith) hd.le) (div_nonneg zero_le_one hd.le)
    (by rw [← add_div, div_eq_one_iff_eq hd.ne']; ring) using 1
  rw [eq_add_of_sub_eq' hq]; ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hd.ne']
  ring

private lemma sub_cube_le_arctan {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 ≤ Real.arctan u := by
  rcases le_or_gt 1 u with hu1 | hu1
  · have hu2 : u ≤ u ^ 2 := by nlinarith
    have hu3 : u ^ 2 ≤ u ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hu1 (sq_nonneg u)]
    exact (by linarith : u - u ^ 3 ≤ 0).trans (Real.arctan_nonneg.mpr hu)
  · set θ := Real.arctan u
    have hθ0 : 0 ≤ θ := Real.arctan_nonneg.mpr hu
    have hθu : θ ≤ u := Real.arctan_le_self hu
    have hsqrt_pos : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_le : √(1 + u ^ 2) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
      rw [Real.cos_arctan u, div_le_div_iff₀ (by norm_num) hsqrt_pos]; linarith
    have htan : Real.sin θ = u * Real.cos θ := by
      have ht := Real.tan_arctan u; rw [Real.tan_eq_sin_div_cos, div_eq_iff (by linarith)] at ht
      exact ht
    nlinarith [Real.sin_le hθ0, Real.one_sub_sq_div_two_le_cos (x := θ),
      pow_le_pow_left₀ hθ0 hθu 3]

private lemma abs_inv_tan_sub_inv_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ Real.pi / 4) :
    |1 / Real.tan u - 1 / u| ≤ u := by
  have hpi2 : u < Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have htan_ge : u ≤ Real.tan u := Real.le_tan hu0.le hpi2
  rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le hu0 htan_ge)), neg_sub,
    show 1 / u - 1 / Real.tan u = (Real.sin u - u * Real.cos u) / (u * Real.sin u) by
      rw [Real.tan_eq_sin_div_cos, one_div_div]; field_simp [hu0.ne', hsin_pos.ne'],
    div_le_iff₀ (mul_pos hu0 hsin_pos)]
  have hnum : Real.sin u - u * Real.cos u ≤ u ^ 3 / 2 := by
    nlinarith [Real.sin_le hu0.le, Real.one_sub_sq_div_two_le_cos (x := u)]
  have hsin_ge : u / 2 ≤ Real.sin u := by
    have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
    nlinarith [Real.mul_le_sin hu0.le hpi2.le]
  have hprod := mul_le_mul_of_nonneg_left hsin_ge (sq_nonneg u)
  linarith

private noncomputable def planarRot (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun v := WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1,
    Real.sin θ * v 0 + Real.cos θ * v 1]
  invFun w := WithLp.toLp 2 ![Real.cos θ * w 0 + Real.sin θ * w 1,
    -Real.sin θ * w 0 + Real.cos θ * w 1]
  left_inv v := by
    ext i; fin_cases i
    · change Real.cos θ * (Real.cos θ * v 0 - Real.sin θ * v 1) +
        Real.sin θ * (Real.sin θ * v 0 + Real.cos θ * v 1) = v 0
      linear_combination (v 0) * Real.cos_sq_add_sin_sq θ
    · change -Real.sin θ * (Real.cos θ * v 0 - Real.sin θ * v 1) +
        Real.cos θ * (Real.sin θ * v 0 + Real.cos θ * v 1) = v 1
      linear_combination (v 1) * Real.cos_sq_add_sin_sq θ
  right_inv w := by
    ext i; fin_cases i
    · change Real.cos θ * (Real.cos θ * w 0 + Real.sin θ * w 1) -
        Real.sin θ * (-Real.sin θ * w 0 + Real.cos θ * w 1) = w 0
      linear_combination (w 0) * Real.cos_sq_add_sin_sq θ
    · change Real.sin θ * (Real.cos θ * w 0 + Real.sin θ * w 1) +
        Real.cos θ * (-Real.sin θ * w 0 + Real.cos θ * w 1) = w 1
      linear_combination (w 1) * Real.cos_sq_add_sin_sq θ
  map_add' u v := by
    ext i; fin_cases i
    · simp; ring
    · simp; ring
  map_smul' r v := by
    ext i; fin_cases i
    · simp; ring
    · simp; ring
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fin2, norm_sq_fin2]
    change (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
      (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq θ

private lemma planarRot_zero (θ : ℝ) (v : Plane) :
    planarRot θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := rfl
private lemma planarRot_one (θ : ℝ) (v : Plane) :
    planarRot θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := rfl
private lemma planarRot_symm_zero (θ : ℝ) (w : Plane) :
    (planarRot θ).symm w 0 = Real.cos θ * w 0 + Real.sin θ * w 1 := rfl
private lemma planarRot_symm_one (θ : ℝ) (w : Plane) :
    (planarRot θ).symm w 1 = -Real.sin θ * w 0 + Real.cos θ * w 1 := rfl

private lemma areaForm_planarRot (θ : ℝ) (u v : Plane) :
    areaForm (planarRot θ u) (planarRot θ v) = areaForm u v := by
  rw [stdPlaneOrientation_areaForm_apply, stdPlaneOrientation_areaForm_apply,
    planarRot_zero, planarRot_one, planarRot_zero, planarRot_one]
  linear_combination (u 0 * v 1 - u 1 * v 0) * Real.cos_sq_add_sin_sq θ

private lemma planarRot_neg_planarUnitVec (θ : ℝ) :
    planarRot (-θ) (planarUnitVec θ) = WithLp.toLp 2 ![1, 0] := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [planarRot_zero, Real.cos_neg, Real.sin_neg, planarUnitVec_zero_coord,
      planarUnitVec_one_coord]; simp [← sq, Real.cos_sq_add_sin_sq]
  · rw [planarRot_one, Real.cos_neg, Real.sin_neg, planarUnitVec_zero_coord,
      planarUnitVec_one_coord]; simp; ring

private lemma planarRot_symm_planarUnitVec (θ η : ℝ) :
    (planarRot (-θ)).symm (planarUnitVec η) = planarUnitVec (θ + η) := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [planarRot_symm_zero, Real.cos_neg, Real.sin_neg, planarUnitVec_zero_coord,
      planarUnitVec_one_coord, planarUnitVec_zero_coord, Real.cos_add]; ring
  · rw [planarRot_symm_one, Real.cos_neg, Real.sin_neg, planarUnitVec_zero_coord,
      planarUnitVec_one_coord, planarUnitVec_one_coord, Real.sin_add]; ring

/-! ### Support Visual Angle, Minimum Planar Width, Aspect Ratio, and Polar Angle -/

/-- The support visual angle $\phi = \angle q_1 x q_2 \in (0, \pi)$ subtended by `K` at `x`. -/
noncomputable def supportVisualAngle (K : Set Plane) (x : Plane) : ℝ :=
  @dite _ (K ∩ (leftSupportLine K x : Set Plane)).Nonempty (Classical.propDecidable _)
    (fun h ↦ EuclideanGeometry.angle (Classical.choose h) x (rightTouchPoint K x)) (fun _ ↦ 0)

/-- Definitional expansion of `supportVisualAngle`. -/
theorem supportVisualAngle_def (K : Set Plane) (x : Plane) :
    supportVisualAngle K x =
      @dite _ (K ∩ (leftSupportLine K x : Set Plane)).Nonempty (Classical.propDecidable _)
        (fun h ↦ EuclideanGeometry.angle (Classical.choose h) x (rightTouchPoint K x))
        (fun _ ↦ 0) := by rfl

/-- The support visual angle of the empty set is `0`. -/
@[simp] theorem supportVisualAngle_empty (x : Plane) :
    supportVisualAngle (∅ : Set Plane) x = 0 := by rw [supportVisualAngle_def]; simp

/-- `supportVisualAngle K x` equals $\angle q_1 x q_2$ for any left/right support touch points. -/
theorem supportVisualAngle_eq_angle {K : Set Plane} {x : Plane}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) (hxo : x ∉ K)
    {q₁ : Plane} (hq₁ : q₁ ∈ K ∩ (leftSupportLine K x : Set Plane))
    {q₂ : Plane} (hq₂ : q₂ ∈ K ∩ (rightSupportLine K x : Set Plane)) :
    supportVisualAngle K x = EuclideanGeometry.angle q₁ x q₂ := by
  have hl := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo)
  have hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hxo)
  have hne : (K ∩ (leftSupportLine K x : Set Plane)).Nonempty := ⟨q₁, hq₁⟩
  rw [supportVisualAngle_def]; simp only [hne, ↓reduceDIte]
  have hq₀ : Classical.choose hne ∈ K ∩ (leftSupportLine K x : Set Plane) :=
    Classical.choose_spec hne
  obtain ⟨t₁, ht₁, heq₁⟩ := exists_pos_smul_of_mem_line hKv hxo hl.1 hl.2.1 hq₁.1 hq₁.2 hq₀.1 hq₀.2
  obtain ⟨t₂, ht₂, heq₂⟩ := exists_pos_smul_of_mem_line hKv hxo hr.1 hr.2.1 hq₂.1 hq₂.2
    (rightTouchPoint_mem_K hKc hKv hKne hxo)
    (rightTouchPoint_mem_rightSupportLine hKc hKv hKne hxo)
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub,
    vsub_eq_sub, heq₁, heq₂, InnerProductGeometry.angle_smul_left_of_pos _ _ ht₁,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht₂]

/-- For non-collinear `insert x K`, `supportVisualAngle K x` lies strictly in `(0, π)`. -/
theorem supportVisualAngle_mem_Ioo {K : Set Plane} {x : Plane}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) (hxo : x ∉ K)
    (hxnc : ¬ Collinear ℝ (insert x K)) :
    supportVisualAngle K x ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨q₁, hq₁⟩ :=
    (isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo)).2.2.1
  set p := rightTouchPoint K x
  have hp : p ∈ K ∩ (rightSupportLine K x : Set Plane) :=
    ⟨rightTouchPoint_mem_K hKc hKv hKne hxo, rightTouchPoint_mem_rightSupportLine hKc hKv hKne hxo⟩
  rw [supportVisualAngle_eq_angle hKc hKv hKne hxo hq₁ hp, EuclideanGeometry.angle,
    vsub_eq_sub, vsub_eq_sub]
  have hxp_ne : x ≠ p := (rightTouchPoint_ne_self hKc hKv hKne hxo).symm
  have hxq₁ : q₁ - x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hxo (h.symm ▸ hq₁.1))
  have hxp : p - x ≠ 0 := sub_ne_zero.mpr hxp_ne.symm
  have harea_ne : areaForm (p - x) (q₁ - x) ≠ 0 := fun h0 ↦ by
    have hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hxo)
    have hmem : q₁ ∈ ({x} : Set Plane) :=
      leftSupportLine_inter_rightSupportLine_eq_singleton hKc hKv hKne hxo hxnc ▸
        ⟨hq₁.2, eq_line_of_finrank_one hr.1 hr.2.1 hp.2 hxp_ne ▸
          (mem_line_iff_areaForm_eq_zero hxp_ne).mpr h0⟩
    exact hxq₁ (sub_eq_zero.mpr (mem_singleton_iff.mp hmem))
  have hsq := inner_sq_add_areaForm_sq (p - x) (q₁ - x)
  have harea_pos : 0 < areaForm (p - x) (q₁ - x) ^ 2 := sq_pos_of_ne_zero harea_ne
  have hn : 0 < ‖q₁ - x‖ * ‖p - x‖ := mul_pos (norm_pos_iff.mpr hxq₁) (norm_pos_iff.mpr hxp)
  have hcos_abs : |Real.cos (InnerProductGeometry.angle (q₁ - x) (p - x))| < 1 := by
    rw [InnerProductGeometry.cos_angle, abs_div, abs_of_pos hn, div_lt_one hn]
    rw [real_inner_comm] at hsq
    exact (sq_lt_sq₀ (abs_nonneg _) hn.le).mp (by rw [sq_abs, mul_pow]; linarith)
  refine ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ ?_,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun hpi ↦ ?_⟩
  · rw [← h0, Real.cos_zero, abs_one] at hcos_abs; exact lt_irrefl _ hcos_abs
  · rw [hpi, Real.cos_pi, abs_neg, abs_one] at hcos_abs; exact lt_irrefl _ hcos_abs

/-- Half-angle tangent formula $\rho = d(x, p) / \tan(\phi / 2)$ in terms of
`supportVisualAngle`. -/
theorem auxRadius_eq_div_tan_supportVisualAngle {K : Set Plane} {x : Plane}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) (hxo : x ∉ K)
    (hxnc : ¬ Collinear ℝ (insert x K)) :
    auxRadius K x = dist x (rightTouchPoint K x) / Real.tan (supportVisualAngle K x / 2) := by
  obtain ⟨q₁, hq₁⟩ :=
    (isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo)).2.2.1
  rw [auxRadius_eq_div_tan hKc hKv hKne hxo hxnc hq₁,
    supportVisualAngle_eq_angle hKc hKv hKne hxo hq₁
      ⟨rightTouchPoint_mem_K hKc hKv hKne hxo,
        rightTouchPoint_mem_rightSupportLine hKc hKv hKne hxo⟩]

/-- Minimum directional width $\min_{\theta \in \mathbb{R}} w_K(\theta)$ of a planar convex body. -/
noncomputable def minPlanarWidth (K : ConvexBody Plane) : ℝ :=
  sInf (Set.range (planarWidth K))

/-- Definitional expansion of `minPlanarWidth`. -/
theorem minPlanarWidth_def (K : ConvexBody Plane) :
    minPlanarWidth K = sInf (Set.range (planarWidth K)) := by rfl

/-- Aspect ratio $\mathrm{diam}(K) / \min_\theta w_K(\theta)$ of a planar convex body. -/
noncomputable def aspectRatio (K : ConvexBody Plane) : ℝ :=
  Metric.diam (K : Set Plane) / minPlanarWidth K

/-- Definitional expansion of `aspectRatio`. -/
theorem aspectRatio_def (K : ConvexBody Plane) :
    aspectRatio K = Metric.diam (K : Set Plane) / minPlanarWidth K := by rfl

private lemma planarUnitVec_sub_pi_div_two_neg (θ : ℝ) :
    planarUnitVec (θ - Real.pi / 2) = -planarUnitVec (θ + Real.pi / 2) := by
  ext i; fin_cases i <;> simp [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Planar directional width is nonnegative in every direction. -/
theorem planarWidth_nonneg (K : ConvexBody Plane) (θ : ℝ) : 0 ≤ planarWidth K θ := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty; rw [planarWidth_def, planarUnitVec_sub_pi_div_two_neg]
  have h1 := K.inner_le_innerSupportFun (planarUnitVec (θ + Real.pi / 2)) hx₀
  have h2 := K.inner_le_innerSupportFun (-planarUnitVec (θ + Real.pi / 2)) hx₀
  rw [inner_neg_right] at h2; linarith

/-- Planar directional width never exceeds `Metric.diam (K : Set Plane)`. -/
theorem planarWidth_le_diam (K : ConvexBody Plane) (θ : ℝ) :
    planarWidth K θ ≤ Metric.diam (K : Set Plane) := by
  set u := planarUnitVec (θ + Real.pi / 2)
  obtain ⟨x, hx, hxu⟩ := K.exists_mem_inner_eq_innerSupportFun u
  obtain ⟨y, hy, hyu⟩ := K.exists_mem_inner_eq_innerSupportFun (-u)
  rw [planarWidth_def, planarUnitVec_sub_pi_div_two_neg, ← hxu, ← hyu, inner_neg_right,
    ← sub_eq_add_neg, ← inner_sub_left]
  calc inner ℝ (x - y) u ≤ ‖x - y‖ * ‖u‖ := real_inner_le_norm _ _
    _ = dist x y := by rw [norm_planarUnitVec, mul_one, dist_eq_norm]
    _ ≤ Metric.diam (K : Set Plane) := Metric.dist_le_diam_of_mem K.isBounded hx hy

/-- Nonnegative scaling homogeneity of `planarWidth` on `ConvexBody`. -/
@[simp] theorem planarWidth_smul (K : ConvexBody Plane) {d : ℝ} (hd : 0 ≤ d) (θ : ℝ) :
    planarWidth (d • K) θ = d * planarWidth K θ := by
  have hsup (u : Plane) : (d • K).innerSupportFun u = d * K.innerSupportFun u := by
    refine le_antisymm ((d • K).innerSupportFun_le_iff.mpr fun z hz ↦ ?_) ?_
    · change z ∈ d • (K : Set Plane) at hz; rcases hz with ⟨y, hy, rfl⟩
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (K.inner_le_innerSupportFun u hy) hd
    · obtain ⟨y, hy, hyu⟩ := K.exists_mem_inner_eq_innerSupportFun u
      have hle := (d • K).inner_le_innerSupportFun u
        (show d • y ∈ (d • K : ConvexBody Plane) from Set.smul_mem_smul_set hy)
      rwa [real_inner_smul_left, hyu] at hle
  rw [planarWidth_def, planarWidth_def, hsup, hsup, mul_add]

/-- `minPlanarWidth K` bounds `planarWidth K θ` from below in every direction `θ`. -/
theorem minPlanarWidth_le_planarWidth (K : ConvexBody Plane) (θ : ℝ) :
    minPlanarWidth K ≤ planarWidth K θ :=
  csInf_le ⟨0, by rintro _ ⟨η, rfl⟩; exact planarWidth_nonneg K η⟩ ⟨θ, rfl⟩

/-- `minPlanarWidth K` is bounded above by `Metric.diam (K : Set Plane)`. -/
theorem minPlanarWidth_le_diam (K : ConvexBody Plane) :
    minPlanarWidth K ≤ Metric.diam (K : Set Plane) :=
  (minPlanarWidth_le_planarWidth K 0).trans (planarWidth_le_diam K 0)

/-- When the origin lies in `interior K`, `minPlanarWidth K` is strictly positive. -/
theorem minPlanarWidth_pos {K : ConvexBody Plane} (h0 : (0 : Plane) ∈ interior (K : Set Plane)) :
    0 < minPlanarWidth K := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hlo (θ : ℝ) : r₀ ≤ planarWidth K θ := by
    set u := planarUnitVec (θ + Real.pi / 2)
    have hmem (σ : ℝ) (hσ : |σ| = 1) : (σ * (r₀ / 2)) • u ∈ (K : Set Plane) := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_planarUnitVec, mul_one,
        Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos (half_pos hr₀)]
      exact half_lt_self hr₀)
    have h1 := K.inner_le_innerSupportFun u (hmem 1 (by norm_num))
    have h2 := K.inner_le_innerSupportFun (-u) (hmem (-1) (by norm_num))
    rw [one_mul, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_planarUnitVec] at h1
    rw [neg_one_mul, real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq,
      norm_planarUnitVec] at h2
    rw [planarWidth_def, planarUnitVec_sub_pi_div_two_neg]; nlinarith
  exact lt_of_lt_of_le hr₀ (le_csInf (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hlo θ))

/-- The aspect ratio of a planar convex body containing `0` in its interior is at least `1`. -/
theorem one_le_aspectRatio {K : ConvexBody Plane} (h0 : (0 : Plane) ∈ interior (K : Set Plane)) :
    1 ≤ aspectRatio K := by
  rw [aspectRatio_def, one_le_div (minPlanarWidth_pos h0)]; exact minPlanarWidth_le_diam K

/-- Polar angle $\theta = \arg(x_0 + i x_1) \in (-\pi, \pi]$ of a planar vector `x`. -/
noncomputable def polarAngle (x : Plane) : ℝ := Complex.arg ⟨x 0, x 1⟩

/-- Definitional expansion of `polarAngle`. -/
theorem polarAngle_def (x : Plane) : polarAngle x = Complex.arg ⟨x 0, x 1⟩ := by rfl

/-- The polar angle of the origin is `0`. -/
@[simp] theorem polarAngle_zero : polarAngle 0 = 0 := by rw [polarAngle_def]; exact Complex.arg_zero

/-- Polar decomposition `‖x‖ • planarUnitVec (polarAngle x) = x` for every `x : Plane`. -/
@[simp] theorem norm_smul_planarUnitVec_polarAngle (x : Plane) :
    ‖x‖ • planarUnitVec (polarAngle x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · set z : ℂ := ⟨x 0, x 1⟩
    have hzn : ‖z‖ = ‖x‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_sq (norm_nonneg x), norm_sq_fin2]
    have hzne : z ≠ 0 := fun h0 ↦ norm_ne_zero_iff.mpr hx (by rw [← hzn, h0, norm_zero])
    have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    ext i; fin_cases i
    · change ‖x‖ * planarUnitVec z.arg 0 = x 0
      rw [planarUnitVec_zero_coord, Complex.cos_arg hzne, hzn]; exact mul_div_cancel₀ _ hx_ne
    · change ‖x‖ * planarUnitVec z.arg 1 = x 1
      rw [planarUnitVec_one_coord, Complex.sin_arg, hzn]; exact mul_div_cancel₀ _ hx_ne

/-- Polar representation `x = ‖x‖ • planarUnitVec (polarAngle x)`. -/
theorem eq_norm_smul_planarUnitVec_polarAngle (x : Plane) :
    x = ‖x‖ • planarUnitVec (polarAngle x) := (norm_smul_planarUnitVec_polarAngle x).symm

/-- Unit-vector form `planarUnitVec (polarAngle x) = ‖x‖⁻¹ • x` for `x ≠ 0`. -/
theorem planarUnitVec_polarAngle {x : Plane} (hx : x ≠ 0) :
    planarUnitVec (polarAngle x) = ‖x‖⁻¹ • x := by
  calc planarUnitVec (polarAngle x)
      = (‖x‖⁻¹ * ‖x‖) • planarUnitVec (polarAngle x) := by
          rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    _ = ‖x‖⁻¹ • x := by rw [mul_smul, norm_smul_planarUnitVec_polarAngle]

/-! ### Scaled Convex-Body Interior Helpers -/

private lemma smul_mem_interior_smul {S : Set Plane} {p : Plane} (hp : p ∈ interior S) {d : ℝ}
    (hd : 0 < d) : d • p ∈ interior (d • S) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine mem_interior.mpr ⟨Metric.ball (d • p) (d * r), fun z hz ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos hd hr)⟩
  refine ⟨d⁻¹ • z, hball ?_, smul_inv_smul₀ hd.ne' z⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  have hnorm : ‖z - d • p‖ = d * ‖d⁻¹ • z - p‖ := by
    calc ‖z - d • p‖ = ‖d • (d⁻¹ • z - p)‖ := by rw [smul_sub, smul_inv_smul₀ hd.ne']
      _ = d * ‖d⁻¹ • z - p‖ := by rw [norm_smul, Real.norm_of_nonneg hd.le]
  exact (mul_lt_mul_iff_right₀ hd).mp (hnorm ▸ hz)

/-- Positive scaling preserves nonempty interior for planar convex bodies. -/
theorem interior_smul_convexBody_nonempty {K : ConvexBody Plane}
    (hK : (interior (K : Set Plane)).Nonempty) {d : ℝ} (hd : 0 < d) :
    (interior ((d • K : ConvexBody Plane) : Set Plane)).Nonempty := by
  rcases hK with ⟨p₀, hp₀⟩; exact ⟨d • p₀, smul_mem_interior_smul hp₀ hd⟩

private lemma zero_mem_interior_smul_convexBody {K : ConvexBody Plane}
    (h0 : (0 : Plane) ∈ interior (K : Set Plane)) {d : ℝ} (hd : 0 < d) :
    (0 : Plane) ∈ interior ((d • K : ConvexBody Plane) : Set Plane) := by
  simpa using smul_mem_interior_smul h0 hd

/-- Whenever `0 ∈ interior K` and `0 < d`, `0 ∈ interior (symmetrizedBody (d • K))`. -/
theorem zero_mem_interior_symmetrizedBody_smul {K : ConvexBody Plane}
    (h0 : (0 : Plane) ∈ interior (K : Set Plane)) {d : ℝ} (hd : 0 < d) :
    (0 : Plane) ∈ interior (symmetrizedBody (d • K) : Set Plane) :=
  zero_mem_interior_symmetrizedBody (interior_smul_convexBody_nonempty ⟨0, h0⟩ hd)

/-! ### Visual Angle Asymptotics -/

private lemma norm_le_d_of_mem_smul {K : ConvexBody Plane} (h0 : (0 : Plane) ∈ (K : Set Plane))
    (hdiam : Metric.diam (K : Set Plane) ≤ 1) {d : ℝ} (hd : 0 ≤ d) {z : Plane}
    (hz : z ∈ d • (K : Set Plane)) : ‖z‖ ≤ d := by
  rcases hz with ⟨y, hy, rfl⟩; rw [norm_smul, Real.norm_of_nonneg hd]
  have hy_norm : ‖y‖ ≤ Metric.diam (K : Set Plane) := by
    rw [← dist_zero_right]; exact Metric.dist_le_diam_of_mem K.isBounded hy h0
  exact mul_le_of_le_one_right hd (hy_norm.trans hdiam)

private lemma supportVisualAngle_planarRot {K : Set Plane} {x : Plane} (θ : ℝ)
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) (hxo : x ∉ K) :
    supportVisualAngle (planarRot θ '' K) (planarRot θ x) = supportVisualAngle K x := by
  let R := planarRot θ; let f := R.toAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have hinj : Function.Injective R := R.injective
  have hK' : IsCompact (R '' K) := hKc.image R.continuous
  have hKv' : Convex ℝ (R '' K) := hKv.linear_image R.toLinearMap
  have hx' : R x ∉ R '' K := fun ⟨y, hy, hyx⟩ ↦ hxo (hinj hyx ▸ hy)
  obtain ⟨hl1, hl2, ⟨q₁, hq₁K, hq₁ℓ⟩, hl4⟩ :=
    isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo)
  obtain ⟨hr1, hr2, ⟨q₂, hq₂K, hq₂ℓ⟩, hr4⟩ :=
    isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hxo)
  have hfr (L : AffineSubspace ℝ Plane) (h : Module.finrank ℝ L.direction = 1) :
      Module.finrank ℝ (L.map f).direction = 1 := by
    rw [AffineSubspace.map_direction]
    exact (Submodule.equivMapOfInjective _ hinj L.direction).finrank_eq.symm.trans h
  have hL_eq : leftSupportLine (R '' K) (R x) = (leftSupportLine K x).map f :=
    ((eq_leftSupportLine_iff hK' hKv' (hKne.image R) hx').mpr
      (isLeftSupportLineThrough_iff.mpr ⟨hfr _ hl1, AffineSubspace.mem_map_of_mem f hl2,
        ⟨R q₁, mem_image_of_mem R hq₁K, AffineSubspace.mem_map_of_mem f hq₁ℓ⟩,
        by rintro _ ⟨⟨q, hqK, rfl⟩, w, hwℓ, hw⟩ _ ⟨z, hzK, rfl⟩
           rw [← map_sub, ← map_sub, areaForm_planarRot]
           exact hl4 q ⟨hqK, hinj hw ▸ hwℓ⟩ z hzK⟩)).symm
  have hR_eq : rightSupportLine (R '' K) (R x) = (rightSupportLine K x).map f :=
    ((eq_rightSupportLine_iff hK' hKv' (hKne.image R) hx').mpr
      (isRightSupportLineThrough_iff.mpr ⟨hfr _ hr1, AffineSubspace.mem_map_of_mem f hr2,
        ⟨R q₂, mem_image_of_mem R hq₂K, AffineSubspace.mem_map_of_mem f hq₂ℓ⟩,
        by rintro _ ⟨⟨q, hqK, rfl⟩, w, hwℓ, hw⟩ _ ⟨z, hzK, rfl⟩
           rw [← map_sub, ← map_sub, areaForm_planarRot]
           exact hr4 q ⟨hqK, hinj hw ▸ hwℓ⟩ z hzK⟩)).symm
  rw [supportVisualAngle_eq_angle hK' hKv' (hKne.image R) hx'
      ⟨mem_image_of_mem R hq₁K, hL_eq ▸ AffineSubspace.mem_map_of_mem f hq₁ℓ⟩
      ⟨mem_image_of_mem R hq₂K, hR_eq ▸ AffineSubspace.mem_map_of_mem f hq₂ℓ⟩,
    supportVisualAngle_eq_angle hKc hKv hKne hxo ⟨hq₁K, hq₁ℓ⟩ ⟨hq₂K, hq₂ℓ⟩,
    EuclideanGeometry.angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub,
    vsub_eq_sub, ← map_sub, ← map_sub, InnerProductGeometry.angle, InnerProductGeometry.angle,
    R.inner_map_map, R.norm_map, R.norm_map]

private lemma abs_arctan_sub_le_of_slope_bounds {r d C₁ a s : ℝ} (hC₁ : 0 ≤ C₁) (hd0 : 0 < d)
    (hd1 : d ≤ 1 / 4) (hdC : d * C₁ ≤ 1 / 4) (hr : |r - 1| ≤ d * C₁) (ha0 : 0 ≤ a) (had : a ≤ d)
    (hlo : a / (r + d) ≤ s) (hhi : s ≤ a / (r - d)) :
    |Real.arctan s - a| ≤ (2 * C₁ + 4) * d ^ 2 := by
  have hr_lo : 3 / 4 ≤ r := by linarith [(abs_sub_le_iff.mp hr).2]
  have hrd_neg : 1 / 2 ≤ r - d := by linarith
  have hrd_pos : 1 / 2 ≤ r + d := by linarith
  have h1r : |1 - r| ≤ d * C₁ := by rwa [abs_sub_comm]
  set u := a / (r + d)
  have hu0 : 0 ≤ u := div_nonneg ha0 (by linarith)
  have hu_le : u ≤ 2 * d := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hs0 : 0 ≤ s := hu0.trans hlo
  have hup : Real.arctan s - a ≤ (2 * C₁ + 4) * d ^ 2 := by
    have h1 : Real.arctan s ≤ a / (r - d) := (Real.arctan_le_self hs0).trans hhi
    have h2 : a / (r - d) - a = a * (1 - r + d) / (r - d) := by
      field_simp [(by linarith : r - d ≠ 0)]; ring
    have h3 : a * (1 - r + d) / (r - d) ≤ 2 * (C₁ + 1) * d ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have h1rd : 1 - r + d ≤ (C₁ + 1) * d := by linarith [(abs_le.mp h1r).2]
      have hmul : a * (1 - r + d) ≤ d * ((C₁ + 1) * d) := by
        rcases le_or_gt 0 (1 - r + d) with hnn | hneg
        · exact mul_le_mul had h1rd hnn hd0.le
        · exact (mul_nonpos_of_nonneg_of_nonpos ha0 hneg.le).trans (by positivity)
      have hden := mul_le_mul_of_nonneg_left hrd_neg (by positivity : 0 ≤ 2 * (C₁ + 1) * d ^ 2)
      linarith
    nlinarith
  have hdn : a - Real.arctan s ≤ (2 * C₁ + 4) * d ^ 2 := by
    have h1 : u - u ^ 3 ≤ Real.arctan s :=
      (sub_cube_le_arctan hu0).trans (Real.arctan_mono hlo)
    have hu3 : u ^ 3 ≤ 2 * d ^ 2 := by
      have h8 : u ^ 3 ≤ (2 * d) ^ 3 := pow_le_pow_left₀ hu0 hu_le 3; nlinarith
    have h2 : a - u = a * (r + d - 1) / (r + d) := by
      dsimp [u]; field_simp [(by linarith : r + d ≠ 0)]
    have h3 : a * (r + d - 1) / (r + d) ≤ 2 * (C₁ + 1) * d ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hrd1 : r + d - 1 ≤ (C₁ + 1) * d := by linarith [(abs_sub_le_iff.mp hr).1]
      have hmul : a * (r + d - 1) ≤ d * ((C₁ + 1) * d) := by
        rcases le_or_gt 0 (r + d - 1) with hnn | hneg
        · exact mul_le_mul had hrd1 hnn hd0.le
        · exact (mul_nonpos_of_nonneg_of_nonpos ha0 hneg.le).trans (by positivity)
      have hden := mul_le_mul_of_nonneg_left hrd_pos (by positivity : 0 ≤ 2 * (C₁ + 1) * d ^ 2)
      linarith
    nlinarith
  exact abs_sub_le_iff.mpr ⟨hup, hdn⟩

private lemma supportVisualAngle_axis_eq_arctan_add {Q : Set Plane} {r : ℝ} {q p : Plane}
    (hQc : IsCompact Q) (hQv : Convex ℝ Q) (hQne : Q.Nonempty)
    (hx₀ : WithLp.toLp 2 ![r, 0] ∉ Q)
    (hq : q ∈ Q ∩ (leftSupportLine Q (WithLp.toLp 2 ![r, 0]) : Set Plane))
    (hp : p ∈ Q ∩ (rightSupportLine Q (WithLp.toLp 2 ![r, 0]) : Set Plane))
    (hrq : q 0 < r) (hrp : p 0 < r) (hq1 : q 1 ≤ 0) (hp1 : 0 ≤ p 1) :
    supportVisualAngle Q (WithLp.toLp 2 ![r, 0]) =
      Real.arctan (p 1 / (r - p 0)) + Real.arctan (-q 1 / (r - q 0)) := by
  set x₀ : Plane := WithLp.toLp 2 ![r, 0]
  rw [supportVisualAngle_eq_angle hQc hQv hQne hx₀ hq hp, EuclideanGeometry.angle,
    vsub_eq_sub, vsub_eq_sub]
  set sp := p 1 / (r - p 0); set sq := -q 1 / (r - q 0)
  set α := Real.arctan sp; set β := Real.arctan sq
  have hsp0 : 0 ≤ sp := div_nonneg hp1 (sub_pos.mpr hrp).le
  have hsq0 : 0 ≤ sq := div_nonneg (by linarith) (sub_pos.mpr hrq).le
  have hα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo (Real.arctan_mem_Ioo sp)
  have hβ_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo (Real.arctan_mem_Ioo sq)
  let up : Plane := WithLp.toLp 2 ![-Real.cos α, Real.sin α]
  let uq : Plane := WithLp.toLp 2 ![-Real.cos β, -Real.sin β]
  have hp_vec : p - x₀ = ((r - p 0) / Real.cos α) • up := by
    have hsin : Real.sin α = sp * Real.cos α := by
      have ht := Real.tan_arctan sp; rwa [Real.tan_eq_sin_div_cos, div_eq_iff hα_pos.ne'] at ht
    ext i; fin_cases i
    · change p 0 - r = (r - p 0) / Real.cos α * (-Real.cos α); field_simp [hα_pos.ne']; ring
    · change p 1 - 0 = (r - p 0) / Real.cos α * Real.sin α
      rw [hsin]; dsimp [sp]; field_simp [hα_pos.ne', (sub_pos.mpr hrp).ne']; ring
  have hq_vec : q - x₀ = ((r - q 0) / Real.cos β) • uq := by
    have hsin : Real.sin β = sq * Real.cos β := by
      have ht := Real.tan_arctan sq; rwa [Real.tan_eq_sin_div_cos, div_eq_iff hβ_pos.ne'] at ht
    ext i; fin_cases i
    · change q 0 - r = (r - q 0) / Real.cos β * (-Real.cos β); field_simp [hβ_pos.ne']; ring
    · change q 1 - 0 = (r - q 0) / Real.cos β * (-Real.sin β)
      rw [hsin]; dsimp [sq]; field_simp [hβ_pos.ne', (sub_pos.mpr hrq).ne']; ring
  have hup_norm : ‖up‖ = 1 := by
    nlinarith [norm_nonneg up, show ‖up‖ ^ 2 = 1 by
      rw [norm_sq_fin2]; simp [up, Real.cos_sq_add_sin_sq]]
  have huq_norm : ‖uq‖ = 1 := by
    nlinarith [norm_nonneg uq, show ‖uq‖ ^ 2 = 1 by
      rw [norm_sq_fin2]; simp [uq, Real.cos_sq_add_sin_sq]]
  rw [hq_vec, hp_vec,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos (sub_pos.mpr hrq) hβ_pos),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos (sub_pos.mpr hrp) hα_pos),
    InnerProductGeometry.angle, hup_norm, huq_norm, mul_one, div_one,
    show inner ℝ uq up = Real.cos (α + β) by rw [inner_fin2, Real.cos_add]; simp [up, uq]; ring]
  exact Real.arccos_cos (add_nonneg (Real.arctan_nonneg.mpr hsp0) (Real.arctan_nonneg.mpr hsq0))
    (by linarith [(Real.arctan_mem_Ioo sp).2, (Real.arctan_mem_Ioo sq).2])

/-- Asymptotic visual-angle expansion $|\phi - w_{d K}(\theta)| \le M_1 d^2$ on the scaled annulus
$|r - 1| \le d C_1$. -/
theorem lemma_phi (K : ConvexBody Plane) (h0 : (0 : Plane) ∈ interior (K : Set Plane))
    (hdiam : Metric.diam (K : Set Plane) ≤ 1) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ ε₁ > 0, ∃ M₁ ≥ 0, ∀ d ∈ Set.Ioc 0 ε₁, ∀ x : Plane, ∀ θ : ℝ,
      |‖x‖ - 1| ≤ d * C₁ → x = ‖x‖ • planarUnitVec θ →
      |supportVisualAngle (d • (K : Set Plane)) x - planarWidth (d • K) θ| ≤ M₁ * d ^ 2 := by
  refine ⟨min (1 / 4) (1 / (4 * (C₁ + 1))), by positivity, 4 * C₁ + 8, by positivity,
    fun d ⟨hd0, hdε⟩ x θ hxr hxθ ↦ ?_⟩
  have hd1 : d ≤ 1 / 4 := hdε.trans (min_le_left _ _)
  have hdC : d * C₁ ≤ 1 / 4 := by
    have hle := hdε.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at hle; nlinarith
  set r := ‖x‖
  have hr_lo : 3 / 4 ≤ r := by linarith [(abs_sub_le_iff.mp hxr).2]
  have h0K : (0 : Plane) ∈ (K : Set Plane) := interior_subset h0
  have hx_out : x ∉ d • (K : Set Plane) := fun hx_in ↦ by
    linarith [norm_le_d_of_mem_smul h0K hdiam hd0.le hx_in]
  let R := planarRot (-θ)
  let Q' : ConvexBody Plane := (d • K).map R.toContinuousLinearEquiv.toContinuousLinearMap
  have hQ'_coe : (Q' : Set Plane) = R '' (d • (K : Set Plane)) := by rw [ConvexBody.coe_map]; rfl
  have hx₀_eq : R x = WithLp.toLp 2 ![r, 0] := by
    rw [hxθ, map_smul, planarRot_neg_planarUnitVec]; ext i; fin_cases i <;> simp
  have hφ_rot : supportVisualAngle (d • (K : Set Plane)) x =
      supportVisualAngle (Q' : Set Plane) (WithLp.toLp 2 ![r, 0]) := by
    rw [hQ'_coe, ← hx₀_eq]
    exact (supportVisualAngle_planarRot (-θ) (K.isCompact.smul d) (K.convex.smul d)
      K.nonempty.smul_set hx_out).symm
  have hw_rot : planarWidth (d • K) θ = planarWidth Q' 0 := by
    have hsup (η : ℝ) : Q'.innerSupportFun (planarUnitVec η) =
        (d • K).innerSupportFun (planarUnitVec (θ + η)) := by
      rw [← planarRot_symm_planarUnitVec]
      refine le_antisymm (Q'.innerSupportFun_le_iff.mpr fun z hz ↦ ?_) ?_
      · change z ∈ (Q' : Set Plane) at hz; rw [hQ'_coe] at hz; rcases hz with ⟨w, hw, rfl⟩
        calc inner ℝ (R w) (planarUnitVec η)
            = inner ℝ (R w) (R (R.symm (planarUnitVec η))) := by rw [R.apply_symm_apply]
          _ = inner ℝ w (R.symm (planarUnitVec η)) := R.inner_map_map _ _
          _ ≤ (d • K).innerSupportFun (R.symm (planarUnitVec η)) :=
              (d • K).inner_le_innerSupportFun _ hw
      · obtain ⟨z, hz, hzu⟩ :=
          (d • K).exists_mem_inner_eq_innerSupportFun (R.symm (planarUnitVec η))
        have hle := Q'.inner_le_innerSupportFun (planarUnitVec η)
          (show R z ∈ (Q' : Set Plane) by rw [hQ'_coe]; exact mem_image_of_mem R hz)
        have hinner : inner ℝ (R z) (planarUnitVec η) = inner ℝ z (R.symm (planarUnitVec η)) :=
          calc inner ℝ (R z) (planarUnitVec η)
              = inner ℝ (R z) (R (R.symm (planarUnitVec η))) := by rw [R.apply_symm_apply]
            _ = inner ℝ z (R.symm (planarUnitVec η)) := R.inner_map_map _ _
        change (d • K).innerSupportFun (R.symm (planarUnitVec η)) ≤
          Q'.innerSupportFun (planarUnitVec η)
        linarith
    rw [planarWidth_def, planarWidth_def, zero_add, zero_sub, hsup, hsup, sub_eq_add_neg]
  have h0Q' : (0 : Plane) ∈ (Q' : Set Plane) := by
    rw [hQ'_coe, ← map_zero R]; exact mem_image_of_mem R ⟨0, h0K, smul_zero d⟩
  have hcoordQ' : ∀ z ∈ (Q' : Set Plane), |z 0| ≤ d ∧ |z 1| ≤ d := by
    rw [hQ'_coe]; rintro _ ⟨w, hw, rfl⟩
    have hn : ‖R w‖ ≤ d := R.norm_map w ▸ norm_le_d_of_mem_smul h0K hdiam hd0.le hw
    exact ⟨(abs_coord_le_norm _ 0).trans hn, (abs_coord_le_norm _ 1).trans hn⟩
  set x₀ : Plane := WithLp.toLp 2 ![r, 0]
  have hx₀_out : x₀ ∉ (Q' : Set Plane) := by
    rw [← hx₀_eq, hQ'_coe]; exact fun ⟨w, hw, h⟩ ↦ hx_out (R.injective h ▸ hw)
  obtain ⟨q, hq⟩ := (isLeftSupportLineThrough_iff.mp
    (leftSupportLine_spec Q'.isCompact Q'.convex Q'.nonempty hx₀_out)).2.2.1
  obtain ⟨p, hp⟩ := (isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec Q'.isCompact Q'.convex Q'.nonempty hx₀_out)).2.2.1
  have hl_sup := (isLeftSupportLineThrough_iff.mp
    (leftSupportLine_spec Q'.isCompact Q'.convex Q'.nonempty hx₀_out)).2.2.2 q hq
  have hr_sup := (isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec Q'.isCompact Q'.convex Q'.nonempty hx₀_out)).2.2.2 p hp
  have harea_id (w z : Plane) : areaForm (x₀ - w) (z - w) = (r - w 0) * z 1 - (r - z 0) * w 1 := by
    rw [stdPlaneOrientation_areaForm_apply]; simp [x₀]; ring
  have hrz_pos : ∀ z ∈ (Q' : Set Plane), 0 < r - z 0 := fun z hz ↦ by
    linarith [(abs_le.mp (hcoordQ' z hz).1).2]
  have hp1_nn : 0 ≤ p 1 := by have h := hr_sup 0 h0Q'; rw [harea_id] at h; simp at h; nlinarith
  have hq1_np : q 1 ≤ 0 := by have h := hl_sup 0 h0Q'; rw [harea_id] at h; simp at h; nlinarith
  set ay := Q'.innerSupportFun (planarUnitVec (Real.pi / 2))
  set by_ := Q'.innerSupportFun (planarUnitVec (-Real.pi / 2))
  obtain ⟨a, haQ, hay_eq⟩ := Q'.exists_mem_inner_eq_innerSupportFun (planarUnitVec (Real.pi / 2))
  obtain ⟨b, hbQ, hby_eq⟩ := Q'.exists_mem_inner_eq_innerSupportFun (planarUnitVec (-Real.pi / 2))
  have hay_coord (z : Plane) : inner ℝ z (planarUnitVec (Real.pi / 2)) = z 1 := by
    rw [inner_fin2]; simp
  have hby_coord (z : Plane) : inner ℝ z (planarUnitVec (-Real.pi / 2)) = -z 1 := by
    rw [inner_fin2]; simp [neg_div]
  rw [hay_coord] at hay_eq; rw [hby_coord] at hby_eq
  have hay0 : 0 ≤ ay := by
    have h := Q'.inner_le_innerSupportFun (planarUnitVec (Real.pi / 2)) h0Q'
    rwa [hay_coord, PiLp.zero_apply] at h
  have hby0 : 0 ≤ by_ := by
    have h := Q'.inner_le_innerSupportFun (planarUnitVec (-Real.pi / 2)) h0Q'
    rwa [hby_coord, PiLp.zero_apply, neg_zero] at h
  have hay_eq' : a 1 = ay := hay_eq
  have hby_eq' : -b 1 = by_ := hby_eq
  have hay_d : ay ≤ d := by rw [← hay_eq']; exact (abs_le.mp (hcoordQ' a haQ).2).2
  have hby_d : by_ ≤ d := by rw [← hby_eq']; linarith [(abs_le.mp (hcoordQ' b hbQ).2).1]
  have hp_lo : ay / (r + d) ≤ p 1 / (r - p 0) := by
    have ha1 : 0 ≤ a 1 := by linarith [hay0, hay_eq']
    have h1 : ay / (r + d) ≤ a 1 / (r - a 0) := by
      rw [← hay_eq']
      exact div_le_div_of_nonneg_left ha1 (hrz_pos a haQ)
        (by linarith [(abs_le.mp (hcoordQ' a haQ).1).1])
    exact h1.trans ((div_le_div_iff₀ (hrz_pos a haQ) (hrz_pos p hp.1)).mpr
      (by have h := hr_sup a haQ; rw [harea_id] at h; linarith))
  have hp_hi : p 1 / (r - p 0) ≤ ay / (r - d) := by
    have hp_le : p 1 ≤ ay := hay_coord p ▸ Q'.inner_le_innerSupportFun _ hp.1
    exact (div_le_div_of_nonneg_right hp_le (hrz_pos p hp.1).le).trans
      (div_le_div_of_nonneg_left hay0 (by linarith)
        (by linarith [(abs_le.mp (hcoordQ' p hp.1).1).2]))
  have hq_lo : by_ / (r + d) ≤ -q 1 / (r - q 0) := by
    have hb1 : 0 ≤ -b 1 := by linarith [hby0, hby_eq']
    have h1 : by_ / (r + d) ≤ -b 1 / (r - b 0) := by
      rw [← hby_eq']
      exact div_le_div_of_nonneg_left hb1 (hrz_pos b hbQ)
        (by linarith [(abs_le.mp (hcoordQ' b hbQ).1).1])
    exact h1.trans ((div_le_div_iff₀ (hrz_pos b hbQ) (hrz_pos q hq.1)).mpr
      (by have h := hl_sup b hbQ; rw [harea_id] at h; linarith))
  have hq_hi : -q 1 / (r - q 0) ≤ by_ / (r - d) := by
    have hq_le : -q 1 ≤ by_ := hby_coord q ▸ Q'.inner_le_innerSupportFun _ hq.1
    exact (div_le_div_of_nonneg_right hq_le (hrz_pos q hq.1).le).trans
      (div_le_div_of_nonneg_left hby0 (by linarith)
        (by linarith [(abs_le.mp (hcoordQ' q hq.1).1).2]))
  have hα_bd := abs_arctan_sub_le_of_slope_bounds hC₁ hd0 hd1 hdC hxr hay0 hay_d hp_lo hp_hi
  have hβ_bd := abs_arctan_sub_le_of_slope_bounds hC₁ hd0 hd1 hdC hxr hby0 hby_d hq_lo hq_hi
  rw [hφ_rot, hw_rot, supportVisualAngle_axis_eq_arctan_add Q'.isCompact Q'.convex Q'.nonempty
    hx₀_out hq hp (sub_pos.mp (hrz_pos q hq.1)) (sub_pos.mp (hrz_pos p hp.1)) hq1_np hp1_nn,
    planarWidth_def, zero_add, zero_sub, ← neg_div]
  have hsum : Real.arctan (p 1 / (r - p 0)) + Real.arctan (-q 1 / (r - q 0)) -
      (Q'.innerSupportFun (planarUnitVec (Real.pi / 2)) +
        Q'.innerSupportFun (planarUnitVec (-Real.pi / 2))) =
      (Real.arctan (p 1 / (r - p 0)) - ay) + (Real.arctan (-q 1 / (r - q 0)) - by_) := by
    dsimp [ay, by_]; ring
  rw [hsum]
  linarith [abs_add_le (Real.arctan (p 1 / (r - p 0)) - ay)
    (Real.arctan (-q 1 / (r - q 0)) - by_)]

/-- Scaled-width form $|\phi - d \cdot w_K(\theta)| \le M_1 d^2$ of `lemma_phi`. -/
theorem lemma_phi_mul (K : ConvexBody Plane) (h0 : (0 : Plane) ∈ interior (K : Set Plane))
    (hdiam : Metric.diam (K : Set Plane) ≤ 1) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ ε₁ > 0, ∃ M₁ ≥ 0, ∀ d ∈ Set.Ioc 0 ε₁, ∀ x : Plane, ∀ θ : ℝ,
      |‖x‖ - 1| ≤ d * C₁ → x = ‖x‖ • planarUnitVec θ →
      |supportVisualAngle (d • (K : Set Plane)) x - d * planarWidth K θ| ≤ M₁ * d ^ 2 := by
  obtain ⟨ε₁, hε₁, M₁, hM₁, hbd⟩ := lemma_phi K h0 hdiam hC₁
  exact ⟨ε₁, hε₁, M₁, hM₁, fun d hd x θ hxr hxθ ↦ by
    simpa only [planarWidth_smul K hd.1.le θ] using hbd d hd x θ hxr hxθ⟩

/-! ### Auxiliary Radius and Circle-Center Asymptotics -/

/-- Asymptotic auxiliary-radius estimate $|\rho - 2 / w_{d K}(\theta)| \le M_2$ on the scaled
annulus $|r - 1| \le d C_1$. -/
theorem lemma_radius (K : ConvexBody Plane) (h0 : (0 : Plane) ∈ interior (K : Set Plane))
    (hdiam : Metric.diam (K : Set Plane) ≤ 1) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ ε₂ > 0, ∃ M₂ ≥ 0, ∀ d ∈ Set.Ioc 0 ε₂, ∀ x : Plane, ∀ θ : ℝ,
      IsOneStepNonsingular (d • (K : Set Plane)) x →
      |‖x‖ - 1| ≤ d * C₁ → x = ‖x‖ • planarUnitVec θ →
      |auxRadius (d • (K : Set Plane)) x - 2 / planarWidth (d • K) θ| ≤ M₂ := by
  obtain ⟨ε₁, hε₁, M₁, hM₁, hphi⟩ := lemma_phi K h0 hdiam hC₁
  set w₀ := minPlanarWidth K
  have hw₀ : 0 < w₀ := minPlanarWidth_pos h0
  let ε₂ := min ε₁ (min (1 / 2) (min (w₀ / (2 * (M₁ + 1))) (Real.pi / 4)))
  refine ⟨ε₂, by positivity, (C₁ + 2) + 4 * (C₁ + 1 + M₁) / w₀ ^ 2, by positivity,
    fun d ⟨hd0, hdε⟩ x θ hxns hxr hxθ ↦ ?_⟩
  have hd_ε₁ : d ≤ ε₁ := hdε.trans (min_le_left _ _)
  have hd_half : d ≤ 1 / 2 := hdε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd_w₀ : d ≤ w₀ / (2 * (M₁ + 1)) :=
    hdε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd_pi : d ≤ Real.pi / 4 :=
    hdε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set Q : Set Plane := d • (K : Set Plane)
  set φ := supportVisualAngle Q x; set w := planarWidth (d • K) θ
  set p := rightTouchPoint Q x; set ℓ := dist x p
  have hw_eq : w = d * planarWidth K θ := planarWidth_smul K hd0.le θ
  have hw_lo : d * w₀ ≤ w :=
    hw_eq ▸ mul_le_mul_of_nonneg_left (minPlanarWidth_le_planarWidth K θ) hd0.le
  have hw_pos : 0 < w := lt_of_lt_of_le (mul_pos hd0 hw₀) hw_lo
  have hw_hi : w ≤ d :=
    hw_eq ▸ mul_le_of_le_one_right hd0.le ((planarWidth_le_diam K θ).trans hdiam)
  have hφ_err : |φ - w| ≤ M₁ * d ^ 2 := hphi d ⟨hd0, hd_ε₁⟩ x θ hxr hxθ
  have hMd_le : M₁ * d ^ 2 ≤ w / 2 := by
    have h1 : d * (2 * (M₁ + 1)) ≤ w₀ := (le_div_iff₀ (by positivity)).mp hd_w₀
    have h2 : M₁ * d ≤ w₀ / 2 := by nlinarith
    nlinarith
  have hφ_lo : w / 2 ≤ φ := by linarith [(abs_sub_le_iff.mp hφ_err).2]
  have hφ_pos : 0 < φ := lt_of_lt_of_le (half_pos hw_pos) hφ_lo
  have hφ_hi : φ ≤ (3 / 2 : ℝ) * d := by linarith [(abs_sub_le_iff.mp hφ_err).1]
  have hφ_half_pi : φ / 2 ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  have hp_mem : p ∈ Q := rightTouchPoint_mem_K (K.isCompact.smul d) (K.convex.smul d)
    K.nonempty.smul_set hxns.notMem
  have hp_norm : ‖p‖ ≤ d := norm_le_d_of_mem_smul (interior_subset h0) hdiam hd0.le hp_mem
  have hℓ_x : |ℓ - ‖x‖| ≤ d := by
    have h : |‖x - p‖ - ‖x‖| ≤ ‖p‖ := by
      simpa [sub_sub_cancel_left] using abs_norm_sub_norm_le (x - p) x
    rw [← dist_eq_norm] at h; exact h.trans hp_norm
  have hℓ_one : |ℓ - 1| ≤ (C₁ + 1) * d :=
    (by ring_nf : ℓ - 1 = (ℓ - ‖x‖) + (‖x‖ - 1)) ▸
      (abs_add_le _ _).trans (by linarith : |ℓ - ‖x‖| + |‖x‖ - 1| ≤ (C₁ + 1) * d)
  have hℓ_hi : ℓ ≤ C₁ + 2 := by
    have h1 : ℓ ≤ 1 + (C₁ + 1) * d := by linarith [(abs_sub_le_iff.mp hℓ_one).1]
    nlinarith
  rw [auxRadius_eq_div_tan_supportVisualAngle (K.isCompact.smul d) (K.convex.smul d)
    K.nonempty.smul_set hxns.notMem hxns.not_collinear]
  have hcot := abs_inv_tan_sub_inv_le (half_pos hφ_pos) hφ_half_pi
  have hterm1 : |ℓ / Real.tan (φ / 2) - 2 * ℓ / φ| ≤ C₁ + 2 := by
    rw [show ℓ / Real.tan (φ / 2) - 2 * ℓ / φ = ℓ * (1 / Real.tan (φ / 2) - 1 / (φ / 2)) by ring,
      abs_mul, abs_of_nonneg dist_nonneg]
    nlinarith [dist_nonneg (x := x) (y := p)]
  have hterm2 : |2 * ℓ / φ - 2 / w| ≤ 4 * (C₁ + 1 + M₁) / w₀ ^ 2 := by
    rw [show 2 * ℓ / φ - 2 / w = 2 * ((ℓ - 1) * w + (w - φ)) / (φ * w) by
      field_simp [hφ_pos.ne', hw_pos.ne']; ring,
      abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (mul_pos hφ_pos hw_pos)]
    have hnum : 2 * |(ℓ - 1) * w + (w - φ)| ≤ 2 * (C₁ + 1 + M₁) * d ^ 2 := by
      have ha : |(ℓ - 1) * w + (w - φ)| ≤ |ℓ - 1| * w + |φ - w| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hw_pos, abs_sub_comm w φ])
      have hb : |ℓ - 1| * w ≤ (C₁ + 1) * d * d :=
        mul_le_mul hℓ_one hw_hi hw_pos.le (by positivity)
      nlinarith
    have hden : w₀ ^ 2 / 2 * d ^ 2 ≤ φ * w := by
      have hw2 : (d * w₀) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by positivity) hw_lo 2; nlinarith
    calc 2 * |(ℓ - 1) * w + (w - φ)| / (φ * w)
        ≤ 2 * (C₁ + 1 + M₁) * d ^ 2 / (w₀ ^ 2 / 2 * d ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 4 * (C₁ + 1 + M₁) / w₀ ^ 2 := by field_simp [hd0.ne', hw₀.ne']; ring
  calc |ℓ / Real.tan (φ / 2) - 2 / w|
      = |(ℓ / Real.tan (φ / 2) - 2 * ℓ / φ) + (2 * ℓ / φ - 2 / w)| := by ring_nf
    _ ≤ |ℓ / Real.tan (φ / 2) - 2 * ℓ / φ| + |2 * ℓ / φ - 2 / w| := abs_add_le _ _
    _ ≤ (C₁ + 2) + 4 * (C₁ + 1 + M₁) / w₀ ^ 2 := add_le_add hterm1 hterm2

/-- Scaled-width form $|\rho - 2 / (d \cdot w_K(\theta))| \le M_2$ of `lemma_radius`. -/
theorem lemma_radius_mul (K : ConvexBody Plane) (h0 : (0 : Plane) ∈ interior (K : Set Plane))
    (hdiam : Metric.diam (K : Set Plane) ≤ 1) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ ε₂ > 0, ∃ M₂ ≥ 0, ∀ d ∈ Set.Ioc 0 ε₂, ∀ x : Plane, ∀ θ : ℝ,
      IsOneStepNonsingular (d • (K : Set Plane)) x →
      |‖x‖ - 1| ≤ d * C₁ → x = ‖x‖ • planarUnitVec θ →
      |auxRadius (d • (K : Set Plane)) x - 2 / (d * planarWidth K θ)| ≤ M₂ := by
  obtain ⟨ε₂, hε₂, M₂, hM₂, hbd⟩ := lemma_radius K h0 hdiam hC₁
  exact ⟨ε₂, hε₂, M₂, hM₂, fun d hd x θ hxns hxr hxθ ↦ by
    simpa only [planarWidth_smul K hd.1.le θ] using hbd d hd x θ hxns hxr hxθ⟩

/-- Uniform vector bound $\|\chi(x) - (2 / w_{d K}(\theta)) e'(\theta)\| \le C_3$ on the scaled
annulus $|r - 1| \le d C_1$. -/
theorem circleCenter_sub_two_div_planarWidth_bound (K : ConvexBody Plane)
    (h0 : (0 : Plane) ∈ interior (K : Set Plane))
    (hdiam : Metric.diam (K : Set Plane) ≤ 1) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ ε > 0, ∃ C₃ > 0, ∀ d ∈ Set.Ioc 0 ε, ∀ x : Plane, ∀ θ : ℝ,
      IsOneStepNonsingular (d • (K : Set Plane)) x →
      |‖x‖ - 1| ≤ d * C₁ → x = ‖x‖ • planarUnitVec θ →
      ‖circleCenter (d • (K : Set Plane)) x -
        (2 / planarWidth (d • K) θ) • planarTangentVec θ‖ ≤ C₃ := by
  obtain ⟨ε₂, hε₂, M₂, hM₂, hrad⟩ := lemma_radius K h0 hdiam hC₁
  set w₀ := minPlanarWidth K
  have hw₀ : 0 < w₀ := minPlanarWidth_pos h0
  let ε := min ε₂ (min (1 / 4) (1 / (4 * (C₁ + 1))))
  refine ⟨ε, by positivity, 1 + M₂ + 8 / w₀, by positivity,
    fun d ⟨hd0, hdε⟩ x θ hxns hxr hxθ ↦ ?_⟩
  have hd_ε₂ : d ≤ ε₂ := hdε.trans (min_le_left _ _)
  have hd1 : d ≤ 1 / 4 := hdε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdC : d * C₁ ≤ 1 / 4 := by
    have hle := hdε.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at hle; nlinarith
  set Q : Set Plane := d • (K : Set Plane)
  set p := rightTouchPoint Q x; set ℓ := dist x p; set u₂ := ℓ⁻¹ • (p - x)
  set ρ := auxRadius Q x; set Γ := 2 / planarWidth (d • K) θ
  have hp_mem : p ∈ Q := rightTouchPoint_mem_K (K.isCompact.smul d) (K.convex.smul d)
    K.nonempty.smul_set hxns.notMem
  have hp_norm : ‖p‖ ≤ d := norm_le_d_of_mem_smul (interior_subset h0) hdiam hd0.le hp_mem
  have hr_lo : 3 / 4 ≤ ‖x‖ := by linarith [(abs_sub_le_iff.mp hxr).2]
  have hℓ_x : |ℓ - ‖x‖| ≤ d := by
    have h : |‖x - p‖ - ‖x‖| ≤ ‖p‖ := by
      simpa [sub_sub_cancel_left] using abs_norm_sub_norm_le (x - p) x
    rw [← dist_eq_norm] at h; exact h.trans hp_norm
  have hℓ_lo : 1 / 2 ≤ ℓ := by linarith [(abs_sub_le_iff.mp hℓ_x).2]
  have hℓ_pos : 0 < ℓ := by linarith
  have hu₂_norm : ‖u₂‖ = 1 := by
    dsimp [u₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ_pos.le),
      ← dist_eq_norm', inv_mul_cancel₀ hℓ_pos.ne']
  have hdir_vec : ℓ • (u₂ + planarUnitVec θ) = p + (ℓ - ‖x‖) • planarUnitVec θ := by
    have hpx : p - x = p - ‖x‖ • planarUnitVec θ := by rw [← hxθ]
    dsimp [u₂]; rw [hpx, smul_add, smul_smul, mul_inv_cancel₀ hℓ_pos.ne', one_smul, sub_smul]; abel
  have hdir_norm : ‖(-perpVec u₂) - planarTangentVec θ‖ ≤ 4 * d := by
    have h1 : ‖(-perpVec u₂) - planarTangentVec θ‖ = ‖u₂ + planarUnitVec θ‖ := by
      rw [← perpVec_planarUnitVec, neg_perpVec_sub_perpVec, norm_neg, norm_perpVec]
    have h2 : ℓ * ‖u₂ + planarUnitVec θ‖ ≤ 2 * d := by
      rw [← Real.norm_of_nonneg hℓ_pos.le, ← norm_smul, hdir_vec]
      calc ‖p + (ℓ - ‖x‖) • planarUnitVec θ‖
          ≤ ‖p‖ + ‖(ℓ - ‖x‖) • planarUnitVec θ‖ := norm_add_le _ _
        _ = ‖p‖ + |ℓ - ‖x‖| := by rw [norm_smul, norm_planarUnitVec, mul_one, Real.norm_eq_abs]
        _ ≤ d + d := add_le_add hp_norm hℓ_x
        _ = 2 * d := by ring
    rw [h1]; nlinarith [norm_nonneg (u₂ + planarUnitVec θ)]
  have hΓ_pos : 0 < Γ := by
    dsimp [Γ]; rw [planarWidth_smul K hd0.le θ]
    exact div_pos zero_lt_two (mul_pos hd0 (lt_of_lt_of_le hw₀ (minPlanarWidth_le_planarWidth K θ)))
  have hΓ_hi : Γ ≤ 2 / (d * w₀) := by
    dsimp [Γ]; rw [planarWidth_smul K hd0.le θ]
    exact div_le_div_of_nonneg_left zero_le_two (mul_pos hd0 hw₀)
      (mul_le_mul_of_nonneg_left (minPlanarWidth_le_planarWidth K θ) hd0.le)
  have hρ_err : |ρ - Γ| ≤ M₂ := hrad d ⟨hd0, hd_ε₂⟩ x θ hxns hxr hxθ
  have hdecomp : circleCenter Q x - Γ • planarTangentVec θ =
      p + (ρ - Γ) • (-perpVec u₂) + Γ • ((-perpVec u₂) - planarTangentVec θ) := by
    have hc : circleCenter Q x = p - ρ • perpVec u₂ := by rw [circleCenter_def]; rfl
    ext i; simp only [hc, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]; ring
  rw [hdecomp]
  calc ‖p + (ρ - Γ) • (-perpVec u₂) + Γ • ((-perpVec u₂) - planarTangentVec θ)‖
      ≤ ‖p + (ρ - Γ) • (-perpVec u₂)‖ + ‖Γ • ((-perpVec u₂) - planarTangentVec θ)‖ :=
        norm_add_le _ _
    _ ≤ (‖p‖ + ‖(ρ - Γ) • (-perpVec u₂)‖) + ‖Γ • ((-perpVec u₂) - planarTangentVec θ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = ‖p‖ + |ρ - Γ| + Γ * ‖(-perpVec u₂) - planarTangentVec θ‖ := by
        rw [norm_smul, norm_neg, norm_perpVec, hu₂_norm, mul_one, Real.norm_eq_abs,
          norm_smul, Real.norm_of_nonneg hΓ_pos.le]
    _ ≤ 1 + M₂ + 8 / w₀ := by
        have hΓ_prod : Γ * ‖(-perpVec u₂) - planarTangentVec θ‖ ≤ (2 / (d * w₀)) * (4 * d) :=
          mul_le_mul hΓ_hi hdir_norm (norm_nonneg _) (by positivity)
        rw [show (2 / (d * w₀)) * (4 * d) = 8 / w₀ by field_simp [hd0.ne', hw₀.ne']; ring]
          at hΓ_prod
        linarith

/-- Uniform circle-center bound $\|\chi(x) - \Gamma_{(d K)_s^*}(\theta) e'(\theta)\| \le C_3$
matching the radial function of `symplecticPolarDual (symmetrizedBody (d • K))`. -/
theorem circleCenter_sub_symplecticPolarDual_bound (K : ConvexBody Plane)
    (h0 : (0 : Plane) ∈ interior (K : Set Plane))
    (hdiam : Metric.diam (K : Set Plane) ≤ 1) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ ε > 0, ∃ C₃ > 0, ∀ (d : ℝ) (hd : 0 < d), d ≤ ε → ∀ x : Plane, ∀ θ : ℝ,
      IsOneStepNonsingular (d • (K : Set Plane)) x →
      |‖x‖ - 1| ≤ d * C₁ → x = ‖x‖ • planarUnitVec θ →
      ‖circleCenter (d • (K : Set Plane)) x -
        Convex.radialFun
          (symplecticPolarDual (symmetrizedBody (d • K))
            (zero_mem_interior_symmetrizedBody_smul h0 hd) : Set Plane)
          (planarUnitVec θ) • planarTangentVec θ‖ ≤ C₃ := by
  obtain ⟨ε, hε, C₃, hC₃, hbd⟩ := circleCenter_sub_two_div_planarWidth_bound K h0 hdiam hC₁
  refine ⟨ε, hε, C₃, hC₃, fun d hd hdε x θ hxns hxr hxθ ↦ ?_⟩
  rw [radialFun_symplecticPolarDual_symmetrizedBody]
  exact hbd d ⟨hd, hdε⟩ x θ hxns hxr hxθ

/-! ### Genuine-Polygon Counterexamples to the Unscaled Statements -/

/-- Axis-aligned strictly convex square `Polygon Plane 4` of diameter `1` centered at `0`. -/
noncomputable def unitDiamSquare : Polygon Plane 4 :=
  ⟨![WithLp.toLp 2 ![√2 / 4, √2 / 4], WithLp.toLp 2 ![-(√2 / 4), √2 / 4],
    WithLp.toLp 2 ![-(√2 / 4), -(√2 / 4)], WithLp.toLp 2 ![√2 / 4, -(√2 / 4)]]⟩

/-- Definitional expansion of `unitDiamSquare`. -/
theorem unitDiamSquare_def :
    unitDiamSquare =
      ⟨![WithLp.toLp 2 ![√2 / 4, √2 / 4], WithLp.toLp 2 ![-(√2 / 4), √2 / 4],
        WithLp.toLp 2 ![-(√2 / 4), -(√2 / 4)], WithLp.toLp 2 ![√2 / 4, -(√2 / 4)]]⟩ := by rfl

private lemma unitDiamSquare_zero : unitDiamSquare 0 = WithLp.toLp 2 ![√2 / 4, √2 / 4] := rfl
private lemma unitDiamSquare_one : unitDiamSquare 1 = WithLp.toLp 2 ![-(√2 / 4), √2 / 4] := rfl
private lemma unitDiamSquare_two : unitDiamSquare 2 = WithLp.toLp 2 ![-(√2 / 4), -(√2 / 4)] := rfl
private lemma unitDiamSquare_three : unitDiamSquare 3 = WithLp.toLp 2 ![√2 / 4, -(√2 / 4)] := rfl

/-- `unitDiamSquare` is strictly positively convex in the standard plane orientation. -/
theorem isStrictlyPosConvex_unitDiamSquare :
    unitDiamSquare.IsStrictlyPosConvex stdPlaneOrientation := by
  rw [Polygon.isStrictlyPosConvex_iff]
  refine ⟨by decide, fun i k hki hkrot ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply]
  have hs : 0 < √2 / 4 := by positivity
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hki hkrot ⊢ <;>
    (try (exfalso; revert hki hkrot; decide)) <;>
    (try rw [show finRotate 4 (0 : Fin 4) = 1 by decide]) <;>
    (try rw [show finRotate 4 (1 : Fin 4) = 2 by decide]) <;>
    (try rw [show finRotate 4 (2 : Fin 4) = 3 by decide]) <;>
    (try rw [show finRotate 4 (3 : Fin 4) = 0 by decide]) <;>
    simp only [unitDiamSquare_zero, unitDiamSquare_one, unitDiamSquare_two, unitDiamSquare_three,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    nlinarith [sq_pos_of_pos hs]

/-- Exact box description of `unitDiamSquare.hull ℝ`. -/
@[simp] theorem hull_unitDiamSquare :
    unitDiamSquare.hull ℝ = {z : Plane | |z 0| ≤ √2 / 4 ∧ |z 1| ≤ √2 / 4} := by
  set r : ℝ := √2 / 4; have hr : 0 < r := by positivity
  refine Set.Subset.antisymm ?_ ?_
  · rw [Polygon.hull_def]; refine convexHull_min ?_ fun x hx y hy a b ha hb hab ↦ ?_
    · rintro _ ⟨k, rfl⟩
      fin_cases k <;>
        simp [unitDiamSquare_zero, unitDiamSquare_one, unitDiamSquare_two, unitDiamSquare_three,
          r, abs_of_pos hr]
    · have hbnd (i : Fin 2) (hi : |x i| ≤ r) (hj : |y i| ≤ r) : |a * x i + b * y i| ≤ r :=
        calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hi ha)
                (mul_le_mul_of_nonneg_left hj hb)
          _ = r := by rw [← add_mul, hab, one_mul]
      exact ⟨hbnd 0 hx.1 hy.1, hbnd 1 hx.2 hy.2⟩
  · intro z ⟨hz0, hz1⟩
    set u : ℝ := (z 0 + r) / (2 * r); set v : ℝ := (z 1 + r) / (2 * r)
    have hconv := unitDiamSquare.convex_hull ℝ
    have hvmem (k : Fin 4) : unitDiamSquare k ∈ unitDiamSquare.hull ℝ :=
      unitDiamSquare.apply_mem_hull ℝ k
    have hu0 : 0 ≤ u := div_nonneg (by linarith [(abs_le.mp hz0).1]) (by linarith)
    have hu1 : 0 ≤ 1 - u :=
      sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith [(abs_le.mp hz0).2]))
    have hv0 : 0 ≤ v := div_nonneg (by linarith [(abs_le.mp hz1).1]) (by linarith)
    have hv1 : 0 ≤ 1 - v :=
      sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith [(abs_le.mp hz1).2]))
    have hpt : v • (u • unitDiamSquare 0 + (1 - u) • unitDiamSquare 1) +
        (1 - v) • (u • unitDiamSquare 3 + (1 - u) • unitDiamSquare 2) ∈ unitDiamSquare.hull ℝ :=
      hconv (hconv (hvmem 0) (hvmem 1) hu0 hu1 (by ring))
        (hconv (hvmem 3) (hvmem 2) hu0 hu1 (by ring)) hv0 hv1 (by ring)
    convert hpt using 1
    ext i; fin_cases i
    · simp [unitDiamSquare_zero, unitDiamSquare_one, unitDiamSquare_two, unitDiamSquare_three,
        u, v, r]; field_simp [hr.ne']; ring
    · simp [unitDiamSquare_zero, unitDiamSquare_one, unitDiamSquare_two, unitDiamSquare_three,
        u, v, r]; field_simp [hr.ne']; ring

/-- `ConvexBody Plane` associated to `unitDiamSquare`. -/
noncomputable def unitDiamSquareBody : ConvexBody Plane where
  carrier := unitDiamSquare.hull ℝ
  convex' := unitDiamSquare.convex_hull ℝ
  isCompact' := unitDiamSquare.isCompact_hull
  nonempty' := ⟨0, by rw [hull_unitDiamSquare]; simp [(by positivity : (0 : ℝ) ≤ √2 / 4)]⟩

/-- Definitional expansion of `unitDiamSquareBody`. -/
theorem unitDiamSquareBody_def :
    unitDiamSquareBody =
      ⟨unitDiamSquare.hull ℝ, unitDiamSquare.convex_hull ℝ, unitDiamSquare.isCompact_hull,
        ⟨0, by rw [hull_unitDiamSquare]; simp [(by positivity : (0 : ℝ) ≤ √2 / 4)]⟩⟩ := by rfl

/-- Carrier of `unitDiamSquareBody`. -/
@[simp] theorem coe_unitDiamSquareBody :
    (unitDiamSquareBody : Set Plane) = unitDiamSquare.hull ℝ := by rfl

/-- Coordinate membership characterization of `unitDiamSquareBody`. -/
@[simp] theorem mem_unitDiamSquareBody_iff {z : Plane} :
    z ∈ unitDiamSquareBody ↔ |z 0| ≤ √2 / 4 ∧ |z 1| ≤ √2 / 4 := by
  change z ∈ (unitDiamSquareBody : Set Plane) ↔ _
  rw [coe_unitDiamSquareBody, hull_unitDiamSquare, mem_ofPred_eq]

/-- The origin belongs to `interior (unitDiamSquareBody : Set Plane)`. -/
theorem zero_mem_interior_unitDiamSquareBody :
    (0 : Plane) ∈ interior (unitDiamSquareBody : Set Plane) := by
  refine mem_interior.mpr ⟨Metric.ball 0 (√2 / 4), fun z hz ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity)⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [coe_unitDiamSquareBody, hull_unitDiamSquare, mem_ofPred_eq]
  exact ⟨(abs_coord_le_norm z 0).trans hz.le, (abs_coord_le_norm z 1).trans hz.le⟩

/-- `unitDiamSquareBody` has Euclidean diameter `1`. -/
theorem diam_unitDiamSquareBody : Metric.diam (unitDiamSquareBody : Set Plane) = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun y hy z hz ↦ ?_) ?_
  · rw [coe_unitDiamSquareBody, hull_unitDiamSquare, mem_ofPred_eq] at hy hz
    have h0 : |y 0 - z 0| ≤ √2 / 2 := (abs_sub _ _).trans (by linarith [hy.1, hz.1])
    have h1 : |y 1 - z 1| ≤ √2 / 2 := (abs_sub _ _).trans (by linarith [hy.2, hz.2])
    refine (sq_le_sq₀ dist_nonneg zero_le_one).mp ?_
    rw [dist_eq_norm, norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply]
    have hsq0 : (y 0 - z 0) ^ 2 ≤ (√2 / 2) ^ 2 := by
      rw [← sq_abs (y 0 - z 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hsq1 : (y 1 - z 1) ^ 2 ≤ (√2 / 2) ^ 2 := by
      rw [← sq_abs (y 1 - z 1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have htwo : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    linarith
  · have hv0 : unitDiamSquare 0 ∈ (unitDiamSquareBody : Set Plane) :=
      unitDiamSquare.apply_mem_hull ℝ 0
    have hv2 : unitDiamSquare 2 ∈ (unitDiamSquareBody : Set Plane) :=
      unitDiamSquare.apply_mem_hull ℝ 2
    have hdist : dist (unitDiamSquare 0) (unitDiamSquare 2) = 1 := by
      refine (sq_eq_sq₀ dist_nonneg zero_le_one).mp ?_
      rw [dist_eq_norm, norm_sq_fin2, unitDiamSquare_zero, unitDiamSquare_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (1 / 2 : ℝ) * Real.sq_sqrt zero_le_two
    exact hdist ▸ Metric.dist_le_diam_of_mem unitDiamSquareBody.isBounded hv0 hv2

/-- At direction `0`, `planarWidth unitDiamSquareBody 0 = √2 / 2`. -/
theorem planarWidth_unitDiamSquareBody_zero :
    planarWidth unitDiamSquareBody 0 = √2 / 2 := by
  have hnn : (0 : ℝ) ≤ √2 / 4 := by positivity
  have hpos : unitDiamSquareBody.innerSupportFun (planarUnitVec (Real.pi / 2)) = √2 / 4 := by
    refine le_antisymm (unitDiamSquareBody.innerSupportFun_le_iff.mpr fun z hz ↦ ?_) ?_
    · rw [mem_unitDiamSquareBody_iff] at hz; rw [inner_fin2]
      simp only [planarUnitVec_zero_coord, Real.cos_pi_div_two, mul_zero, planarUnitVec_one_coord,
        Real.sin_pi_div_two, mul_one, zero_add]
      exact (abs_le.mp hz.2).2
    · have hm : (WithLp.toLp 2 ![0, √2 / 4] : Plane) ∈ unitDiamSquareBody := by
        rw [mem_unitDiamSquareBody_iff]; simp [hnn, abs_of_nonneg hnn]
      have hle := unitDiamSquareBody.inner_le_innerSupportFun (planarUnitVec (Real.pi / 2)) hm
      rwa [inner_fin2, planarUnitVec_zero_coord, planarUnitVec_one_coord, Real.cos_pi_div_two,
        Real.sin_pi_div_two, mul_zero, mul_one, zero_add] at hle
  have hneg : unitDiamSquareBody.innerSupportFun (planarUnitVec (-Real.pi / 2)) = √2 / 4 := by
    refine le_antisymm (unitDiamSquareBody.innerSupportFun_le_iff.mpr fun z hz ↦ ?_) ?_
    · rw [mem_unitDiamSquareBody_iff] at hz; rw [inner_fin2]; simp [neg_div]
      linarith [(abs_le.mp hz.2).1]
    · have hm : (WithLp.toLp 2 ![0, -(√2 / 4)] : Plane) ∈ unitDiamSquareBody := by
        rw [mem_unitDiamSquareBody_iff]; simp [hnn, abs_of_nonneg hnn]
      have hle := unitDiamSquareBody.inner_le_innerSupportFun (planarUnitVec (-Real.pi / 2)) hm
      rw [inner_fin2] at hle
      simpa [neg_div] using hle
  rw [planarWidth_def, zero_add, zero_sub, ← neg_div, hpos, hneg]; ring

private lemma smul_unitDiamSquareBody_eq {d : ℝ} (hd : 0 < d) :
    d • (unitDiamSquareBody : Set Plane) =
      {z : Plane | |z 0| ≤ d * (√2 / 4) ∧ |z 1| ≤ d * (√2 / 4)} := by
  ext z; simp only [mem_smul_set, coe_unitDiamSquareBody, hull_unitDiamSquare, mem_ofPred_eq]
  refine ⟨fun ⟨y, ⟨hy0, hy1⟩, hyz⟩ ↦ ?_,
    fun ⟨hz0, hz1⟩ ↦ ⟨d⁻¹ • z, ?_, smul_inv_smul₀ hd.ne' z⟩⟩
  · rw [← hyz]; simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hd]
    exact ⟨mul_le_mul_of_nonneg_left hy0 hd.le, mul_le_mul_of_nonneg_left hy1 hd.le⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hd]
    exact ⟨(inv_mul_le_iff₀ hd).mpr hz0, (inv_mul_le_iff₀ hd).mpr hz1⟩

private lemma square_at_two_props {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    let Q := d • (unitDiamSquareBody : Set Plane)
    let x₂ : Plane := WithLp.toLp 2 ![2, 0]
    let r := d * (√2 / 4)
    IsOneStepNonsingular Q x₂ ∧
      supportVisualAngle Q x₂ = 2 * Real.arctan (r / (2 - r)) ∧
      auxRadius Q x₂ = dist x₂ (WithLp.toLp 2 ![r, r]) * (2 - r) / r := by
  set Q := d • (unitDiamSquareBody : Set Plane)
  set x₂ : Plane := WithLp.toLp 2 ![2, 0]; set r := d * (√2 / 4)
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 / 2 := by dsimp [r]; nlinarith
  have hQ_eq : Q = {z : Plane | |z 0| ≤ r ∧ |z 1| ≤ r} := smul_unitDiamSquareBody_eq hd0
  have hQc : IsCompact Q := unitDiamSquareBody.isCompact.smul d
  have hQv : Convex ℝ Q := unitDiamSquareBody.convex.smul d
  have hQne : Q.Nonempty := unitDiamSquareBody.nonempty.smul_set
  have hx₂_out : x₂ ∉ Q := by rw [hQ_eq, mem_ofPred_eq]; intro ⟨h, _⟩; simp [x₂] at h; linarith
  have hx₂_nc : ¬ Collinear ℝ (insert x₂ Q) :=
    not_collinear_insert_of_interior_nonempty
      (interior_smul_convexBody_nonempty ⟨0, zero_mem_interior_unitDiamSquareBody⟩ hd0) x₂
  set p : Plane := WithLp.toLp 2 ![r, r]; set q : Plane := WithLp.toLp 2 ![r, -r]
  have hpQ : p ∈ Q := by rw [hQ_eq]; simp [p, abs_of_pos hr_pos]
  have hqQ : q ∈ Q := by rw [hQ_eq]; simp [q, abs_of_pos hr_pos]
  have hxp_ne : x₂ ≠ p := fun h ↦ hx₂_out (h ▸ hpQ)
  have hxq_ne : x₂ ≠ q := fun h ↦ hx₂_out (h ▸ hqQ)
  have hp_area (z : Plane) :
      areaForm (x₂ - p) (z - p) = (2 - r) * (z 1 - r) - r * (r - z 0) := by
    rw [stdPlaneOrientation_areaForm_apply]; simp [x₂, p]; ring
  have hq_area (z : Plane) :
      areaForm (x₂ - q) (z - q) = (2 - r) * (z 1 + r) + r * (r - z 0) := by
    rw [stdPlaneOrientation_areaForm_apply]; simp [x₂, q]; ring
  have hp_uniq {w : Plane} (hwQ : w ∈ Q) (hwℓ : w ∈ line[ℝ, x₂, p]) : w = p := by
    have hw0 := (mem_line_iff_areaForm_eq_zero hxp_ne).mp hwℓ
    rw [show w - x₂ = (w - p) - (x₂ - p) by abel, show p - x₂ = -(x₂ - p) by abel, map_neg,
      LinearMap.neg_apply, map_sub, Orientation.areaForm_apply_self, sub_zero, neg_eq_zero,
      hp_area] at hw0
    rw [hQ_eq, mem_ofPred_eq] at hwQ
    ext i; fin_cases i <;> simp only [p, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      nlinarith [(abs_le.mp hwQ.1).2, (abs_le.mp hwQ.2).2]
  have hr_line : line[ℝ, x₂, p] = rightSupportLine Q x₂ :=
    (eq_rightSupportLine_iff hQc hQv hQne hx₂_out).mpr <| isRightSupportLineThrough_iff.mpr
      ⟨finrank_direction_line hxp_ne, left_mem_affineSpan_pair ℝ x₂ p,
        ⟨p, hpQ, right_mem_affineSpan_pair ℝ x₂ p⟩, fun w ⟨hwQ, hwℓ⟩ z hzQ ↦ by
          rw [hp_uniq hwQ hwℓ, hp_area]; rw [hQ_eq, mem_ofPred_eq] at hzQ
          nlinarith [(abs_le.mp hzQ.1).2, (abs_le.mp hzQ.2).2]⟩
  have hl_line : line[ℝ, x₂, q] = leftSupportLine Q x₂ :=
    (eq_leftSupportLine_iff hQc hQv hQne hx₂_out).mpr <| isLeftSupportLineThrough_iff.mpr
      ⟨finrank_direction_line hxq_ne, left_mem_affineSpan_pair ℝ x₂ q,
        ⟨q, hqQ, right_mem_affineSpan_pair ℝ x₂ q⟩, fun w ⟨hwQ, hwℓ⟩ z hzQ ↦ by
          have hw0 := (mem_line_iff_areaForm_eq_zero hxq_ne).mp hwℓ
          rw [show w - x₂ = (w - q) - (x₂ - q) by abel, show q - x₂ = -(x₂ - q) by abel,
            map_neg, LinearMap.neg_apply, map_sub, Orientation.areaForm_apply_self, sub_zero,
            neg_eq_zero, hq_area] at hw0
          rw [hQ_eq, mem_ofPred_eq] at hwQ hzQ
          have hw_eq : w = q := by
            ext i; fin_cases i <;> simp only [q, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
              nlinarith [(abs_le.mp hwQ.1).2, (abs_le.mp hwQ.2).1]
          rw [hw_eq, hq_area]; nlinarith [(abs_le.mp hzQ.1).2, (abs_le.mp hzQ.2).1]⟩
  have hp_mem : p ∈ Q ∩ (rightSupportLine Q x₂ : Set Plane) :=
    ⟨hpQ, hr_line ▸ right_mem_affineSpan_pair ℝ x₂ p⟩
  have hq_mem : q ∈ Q ∩ (leftSupportLine Q x₂ : Set Plane) :=
    ⟨hqQ, hl_line ▸ right_mem_affineSpan_pair ℝ x₂ q⟩
  have hxns : IsOneStepNonsingular Q x₂ :=
    (isOneStepNonsingular_iff_existsUnique_rightSupportLine hQc hQv hQne).mpr
      ⟨hx₂_out, hx₂_nc, p, hp_mem, fun w ⟨hwQ, hwℓ⟩ ↦ hp_uniq hwQ (hr_line.symm ▸ hwℓ)⟩
  have hφ : supportVisualAngle Q x₂ = 2 * Real.arctan (r / (2 - r)) := by
    have h := supportVisualAngle_axis_eq_arctan_add hQc hQv hQne hx₂_out hq_mem hp_mem
      (by simp [q]; linarith) (by simp [p]; linarith) (by simp [q]; linarith)
      (by simp [p]; linarith)
    simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      neg_neg] at h
    linarith
  have hp_rt : rightTouchPoint Q x₂ = p := (eq_rightTouchPoint_of_mem hQc hQv hQne hxns hp_mem).symm
  have hρ : auxRadius Q x₂ = dist x₂ p * (2 - r) / r := by
    rw [auxRadius_eq_div_tan_supportVisualAngle hQc hQv hQne hx₂_out hx₂_nc, hp_rt, hφ,
      mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan, div_div_eq_mul_div]
  exact ⟨hxns, hφ, hρ⟩

/-- `(2, 0)` is one-step non-singular for `d • unitDiamSquareBody` for all `d ∈ (0, 1]`. -/
theorem isOneStepNonsingular_smul_unitDiamSquareBody_two {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    IsOneStepNonsingular (d • (unitDiamSquareBody : Set Plane)) (WithLp.toLp 2 ![2, 0]) :=
  (square_at_two_props hd0 hd1).1

/-- Counterexample showing the literal unscaled condition $|r - 1| \le 1$ violates `lemma_phi` on
`unitDiamSquareBody` at $x = (2, 0)$. -/
theorem not_unscaled_lemma_phi :
    ¬ ∃ ε > 0, ∃ M ≥ 0, ∀ d ∈ Set.Ioc 0 ε, ∀ x : Plane, ∀ θ : ℝ,
      IsOneStepNonsingular (d • (unitDiamSquareBody : Set Plane)) x →
      |‖x‖ - 1| ≤ 1 → x = ‖x‖ • planarUnitVec θ →
      |supportVisualAngle (d • (unitDiamSquareBody : Set Plane)) x -
        planarWidth (d • unitDiamSquareBody) θ| ≤ M * d ^ 2 := by
  rintro ⟨ε, hε, M, hM, hbd⟩
  let d := min ε (min 1 (1 / (6 * (M + 1))))
  have hd0 : 0 < d := by positivity
  have hdε : d ≤ ε := min_le_left _ _
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hdM : d * (6 * (M + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  set x₂ : Plane := WithLp.toLp 2 ![2, 0]
  have hx₂_norm : ‖x₂‖ = 2 := by
    nlinarith [norm_nonneg x₂, show ‖x₂‖ ^ 2 = 4 by rw [norm_sq_fin2]; simp [x₂]; norm_num]
  have hx₂_vec : x₂ = ‖x₂‖ • planarUnitVec 0 := by rw [hx₂_norm]; ext i; fin_cases i <;> simp [x₂]
  obtain ⟨hxns, hφ, -⟩ := square_at_two_props hd0 hd1
  have hspec := hbd d ⟨hd0, hdε⟩ x₂ 0 hxns (by rw [hx₂_norm]; norm_num) hx₂_vec
  rw [hφ, planarWidth_smul _ hd0.le, planarWidth_unitDiamSquareBody_zero] at hspec
  set r := d * (√2 / 4)
  have hsqrt2_gt : 1 < √2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 / 2 := by dsimp [r]; nlinarith
  have hφ_hi : 2 * Real.arctan (r / (2 - r)) ≤ (4 / 3 : ℝ) * r := by
    have h1 := Real.arctan_le_self (x := r / (2 - r)) (div_nonneg hr_pos.le (by linarith))
    have h2 : r / (2 - r) ≤ (2 / 3 : ℝ) * r := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hgap : (√2 / 6) * d ≤ d * (√2 / 2) - 2 * Real.arctan (r / (2 - r)) := by
    dsimp [r] at hφ_hi; linarith
  have hle : (√2 / 6) * d ≤ M * d ^ 2 :=
    hgap.trans ((le_abs_self _).trans (by rwa [abs_sub_comm]))
  nlinarith

/-- Counterexample showing the literal unscaled condition $|r - 1| \le 1$ violates `lemma_radius`
on `unitDiamSquareBody` at $x = (2, 0)$. -/
theorem not_unscaled_lemma_radius :
    ¬ ∃ ε > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ d ∈ Set.Ioc 0 ε, ∀ x : Plane, ∀ θ : ℝ,
      IsOneStepNonsingular (d • (unitDiamSquareBody : Set Plane)) x →
      |‖x‖ - 1| ≤ 1 → x = ‖x‖ • planarUnitVec θ →
      |auxRadius (d • (unitDiamSquareBody : Set Plane)) x -
        2 / planarWidth (d • unitDiamSquareBody) θ| ≤ M := by
  rintro ⟨ε, hε, M, hM, hbd⟩
  let d : ℝ := min ε (min (1 : ℝ) ((1 : ℝ) / (M + 1)))
  have hd0 : 0 < d := by positivity
  have hdε : d ≤ ε := min_le_left _ _
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hdM : d * (M + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  set x₂ : Plane := WithLp.toLp 2 ![2, 0]
  have hx₂_norm : ‖x₂‖ = 2 := by
    nlinarith [norm_nonneg x₂, show ‖x₂‖ ^ 2 = 4 by rw [norm_sq_fin2]; simp [x₂]; norm_num]
  have hx₂_vec : x₂ = ‖x₂‖ • planarUnitVec 0 := by rw [hx₂_norm]; ext i; fin_cases i <;> simp [x₂]
  obtain ⟨hxns, -, hρ⟩ := square_at_two_props hd0 hd1
  have hspec := hbd d ⟨hd0, hdε⟩ x₂ 0 hxns (by rw [hx₂_norm]; norm_num) hx₂_vec
  rw [hρ, planarWidth_smul _ hd0.le, planarWidth_unitDiamSquareBody_zero] at hspec
  set r := d * (√2 / 4)
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 / 2 := by dsimp [r]; nlinarith
  have hr_hi : r ≤ d / 2 := by dsimp [r]; nlinarith
  have hdist_lo : 2 - r ≤ dist x₂ (WithLp.toLp 2 ![r, r]) := by
    refine (sq_le_sq₀ (by linarith) dist_nonneg).mp ?_
    rw [dist_eq_norm, norm_sq_fin2]; simp [x₂]; nlinarith
  have hw_eq : 2 / (d * (√2 / 2)) = 1 / r := by dsimp [r]; field_simp [hd0.ne']; ring
  rw [hw_eq] at hspec
  have hgap : 2 / d ≤ dist x₂ (WithLp.toLp 2 ![r, r]) * (2 - r) / r - 1 / r := by
    have h1 : ((2 - r) ^ 2 - 1) / r ≤ dist x₂ (WithLp.toLp 2 ![r, r]) * (2 - r) / r - 1 / r := by
      rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ hr_pos.le; nlinarith
    have h2 : 1 / r ≤ ((2 - r) ^ 2 - 1) / r := div_le_div_of_nonneg_right (by nlinarith) hr_pos.le
    have h3 : 2 / d ≤ 1 / r := by rw [div_le_div_iff₀ hd0 hr_pos]; linarith
    exact h3.trans (h2.trans h1)
  have hle : 2 / d ≤ M := hgap.trans ((le_abs_self _).trans hspec)
  rw [div_le_iff₀ hd0] at hle; nlinarith

end Papers.arxiv_2510_11869
