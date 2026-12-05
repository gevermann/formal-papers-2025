module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Greg Aloupis, Ahmad
   Biniaz, Prosenjit Bose, Jean-Lou De Carufel, Cyril Gavoille, John Iacono, Linda Kleist,
   Michiel Smid, Diane Souvaine, Leonidas Theocharous, "An Improved Bound for Plane Covering
   Paths", arXiv:2507.06477, https://arxiv.org/abs/2507.06477. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06477.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Orientation, Line Intersections, Segment Separation, and Slab Steps

Planar affine geometry helpers on `EuclideanSpace ℝ (Fin 2)` supporting the case analysis of
Akitaya et al. (`arXiv:2507.06477`, Section 2):

- Signed orientation `orient p q r = planarCross (q - p) (r - p)`, slopes `slope p q`, and vertical
  line evaluations `lineY p q x`.
- Explicit two-line intersection `lineInter a b c d` with exact location and segment-membership
  lemmas.
- Uniform segment non-crossing criteria (`segmentsNoncrossing_of_orient_strict_one`,
  `segmentsNoncrossing_of_x_lt`, `segmentsNoncrossing_of_lineY_lt`, segment splitting).
- The `SlabStep` bundle representing a verified intermediate step inside a vertical slab, together
  with horizontal/vertical reflection transformers (`SlabStep.reflectX`, `SlabStep.reflectY`) and
  an automatic constructor for strictly `x`-monotone steps.
-/

public section

namespace Papers.arxiv_2507_06477

open EuclideanGeometry

/-! ### Orientation, Slope, and Line Height -/

/-- Twice the signed area of triangle `(p, q, r)`: positive iff `r` lies strictly to the left of
the directed line `p → q` (strictly above `ℓ(p, q)` when `p 0 < q 0`). -/
def orient (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planarCross (q - p) (r - p)

/-- Explicit coordinate formula for `orient`. -/
theorem orient_eq (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient p q r = (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
  simp [orient, planarCross_def]

theorem orient_swap_left (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient q p r = -orient p q r := by
  simp only [orient_eq]; ring

theorem orient_swap_right (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient p r q = -orient p q r := by
  simp only [orient_eq]; ring

theorem orient_cycle (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient q r p = orient p q r := by
  simp only [orient_eq]; ring

@[simp]
theorem orient_self_left (p r : EuclideanSpace ℝ (Fin 2)) : orient p p r = 0 := by
  simp [orient_eq]

@[simp]
theorem orient_self_right (p q : EuclideanSpace ℝ (Fin 2)) : orient p q q = 0 := by
  simp only [orient_eq]; ring

@[simp]
theorem orient_self_mid (p q : EuclideanSpace ℝ (Fin 2)) : orient p q p = 0 := by
  simp [orient_eq]

/-- Swapping the first and third points negates `orient`. -/
theorem orient_swap_outer (p q r : EuclideanSpace ℝ (Fin 2)) : orient r q p = -orient p q r := by
  simp only [orient_eq]; ring

/-- `orient` reverses sign under horizontal reflection `reflectXEquiv`. -/
@[simp]
theorem orient_reflectX (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient (reflectXEquiv p) (reflectXEquiv q) (reflectXEquiv r) = -orient p q r := by
  simp only [orient_eq, reflectXEquiv_apply_zero, reflectXEquiv_apply_one]; ring

/-- `orient` reverses sign under vertical reflection `reflectYEquiv`. -/
@[simp]
theorem orient_reflectY (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient (reflectYEquiv p) (reflectYEquiv q) (reflectYEquiv r) = -orient p q r := by
  simp only [orient_eq, reflectYEquiv_apply_zero, reflectYEquiv_apply_one]; ring

/-- `orient` is affine in its third argument. -/
theorem orient_lineMap (p q a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    orient p q (AffineMap.lineMap a b t) = (1 - t) * orient p q a + t * orient p q b := by
  simp only [orient_eq, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- `orient` is affine in convex combinations. -/
theorem orient_comb (p q a b : EuclideanSpace ℝ (Fin 2)) {s t : ℝ} (hst : s + t = 1) :
    orient p q (s • a + t • b) = s * orient p q a + t * orient p q b := by
  have hs : s = 1 - t := by linarith
  subst hs
  simpa [AffineMap.lineMap_apply_module] using orient_lineMap p q a b t

/-- Slope `(q 1 - p 1) / (q 0 - p 0)` of the non-vertical line through `p` and `q`. -/
noncomputable def slope (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q 1 - p 1) / (q 0 - p 0)

/-- Coordinate formula for `slope`. -/
theorem slope_eq (p q : EuclideanSpace ℝ (Fin 2)) : slope p q = (q 1 - p 1) / (q 0 - p 0) := by rfl

theorem slope_symm (p q : EuclideanSpace ℝ (Fin 2)) : slope p q = slope q p := by
  simp only [slope]
  have h : (p 1 - q 1) / (p 0 - q 0) = (-(q 1 - p 1)) / (-(q 0 - p 0)) := by ring
  rw [h, neg_div_neg_eq]

/-- Height (`y`-coordinate) of the line `ℓ(p, q)` at horizontal coordinate `x`. -/
noncomputable def lineY (p q : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  p 1 + slope p q * (x - p 0)

/-- Point-slope formula for `lineY`. -/
theorem lineY_eq (p q : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    lineY p q x = p 1 + slope p q * (x - p 0) := by rfl

@[simp]
theorem lineY_left (p q : EuclideanSpace ℝ (Fin 2)) : lineY p q (p 0) = p 1 := by
  simp [lineY]

theorem lineY_right {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 ≠ q 0) :
    lineY p q (q 0) = q 1 := by
  have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
  simp only [lineY, slope]
  field_simp [hne]
  ring

theorem lineY_symm {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 ≠ q 0) (x : ℝ) :
    lineY p q x = lineY q p x := by
  have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
  simp only [lineY, slope]
  field_simp [hne, sub_ne_zero.mpr hpq]
  ring

/-- `orient p q r` factored via `lineY p q (r 0)`. -/
theorem orient_eq_mul_sub_lineY {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 ≠ q 0)
    (r : EuclideanSpace ℝ (Fin 2)) :
    orient p q r = (q 0 - p 0) * (r 1 - lineY p q (r 0)) := by
  have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
  simp only [orient_eq, lineY, slope]
  field_simp [hne]
  ring

/-- When `p 0 < q 0`, `orient p q r > 0` iff `r` lies strictly above `ℓ(p, q)`. -/
theorem orient_pos_iff_lineY_lt {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 < q 0) :
    0 < orient p q r ↔ lineY p q (r 0) < r 1 := by
  rw [orient_eq_mul_sub_lineY hpq.ne, mul_pos_iff_of_pos_left (sub_pos.mpr hpq), sub_pos]

/-- When `p 0 < q 0`, `orient p q r < 0` iff `r` lies strictly below `ℓ(p, q)`. -/
theorem orient_neg_iff_lt_lineY {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 < q 0) :
    orient p q r < 0 ↔ r 1 < lineY p q (r 0) := by
  rw [orient_eq_mul_sub_lineY hpq.ne]
  have hpos : 0 < q 0 - p 0 := sub_pos.mpr hpq
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)⟩

/-- When `p 0 ≠ q 0`, `orient p q r = 0` iff `r 1 = lineY p q (r 0)`. -/
theorem orient_zero_iff_eq_lineY {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 ≠ q 0) :
    orient p q r = 0 ↔ r 1 = lineY p q (r 0) := by
  rw [orient_eq_mul_sub_lineY hpq, mul_eq_zero]
  simp [sub_ne_zero.mpr hpq.symm, sub_eq_zero]

/-- Slope characterization of `orient p q r` when `p 0 ≠ q 0` and `p 0 ≠ r 0`. -/
theorem orient_eq_mul_slope_sub {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 ≠ q 0) (hpr : p 0 ≠ r 0) :
    orient p q r = (q 0 - p 0) * (r 0 - p 0) * (slope p r - slope p q) := by
  have h1 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
  have h2 : r 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpr.symm
  simp only [orient_eq, slope]
  field_simp [h1, h2]

theorem orient_pos_iff_slope_lt_right {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hpr : p 0 < r 0) :
    0 < orient p q r ↔ slope p q < slope p r := by
  rw [orient_eq_mul_slope_sub hpq.ne hpr.ne,
    mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hpr)), sub_pos]

theorem orient_neg_iff_slope_gt_right {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hpr : p 0 < r 0) :
    orient p q r < 0 ↔ slope p r < slope p q := by
  rw [orient_eq_mul_slope_sub hpq.ne hpr.ne]
  have hpos : 0 < (q 0 - p 0) * (r 0 - p 0) := mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hpr)
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)⟩

theorem orient_pos_iff_slope_lt_mid {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    0 < orient p q r ↔ slope p q < slope q r := by
  have h : orient p q r = (q 0 - p 0) * (r 0 - q 0) * (slope q r - slope p q) := by
    have h1 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.ne'
    have h2 : r 0 - q 0 ≠ 0 := sub_ne_zero.mpr hqr.ne'
    simp only [orient_eq, slope]
    field_simp [h1, h2]
    ring
  rw [h, mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hqr)), sub_pos]

theorem orient_neg_iff_slope_gt_mid {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    orient p q r < 0 ↔ slope q r < slope p q := by
  have h : orient p q r = (q 0 - p 0) * (r 0 - q 0) * (slope q r - slope p q) := by
    have h1 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.ne'
    have h2 : r 0 - q 0 ≠ 0 := sub_ne_zero.mpr hqr.ne'
    simp only [orient_eq, slope]
    field_simp [h1, h2]
    ring
  rw [h]
  have hpos : 0 < (q 0 - p 0) * (r 0 - q 0) := mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hqr)
  exact ⟨fun h' ↦ by nlinarith, fun h' ↦ mul_neg_of_pos_of_neg hpos (sub_neg.mpr h')⟩

theorem orient_pos_iff_slope_gt_left {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hrp : r 0 < p 0) :
    0 < orient p q r ↔ slope r p < slope p q := by
  have h : orient p q r = (q 0 - p 0) * (p 0 - r 0) * (slope p q - slope r p) := by
    have h1 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.ne'
    have h2 : p 0 - r 0 ≠ 0 := sub_ne_zero.mpr hrp.ne'
    simp only [orient_eq, slope]
    field_simp [h1, h2]
    ring
  rw [h, mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hrp)), sub_pos]

theorem orient_neg_iff_slope_lt_left {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hrp : r 0 < p 0) :
    orient p q r < 0 ↔ slope p q < slope r p := by
  have h : orient p q r = (q 0 - p 0) * (p 0 - r 0) * (slope p q - slope r p) := by
    have h1 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.ne'
    have h2 : p 0 - r 0 ≠ 0 := sub_ne_zero.mpr hrp.ne'
    simp only [orient_eq, slope]
    field_simp [h1, h2]
    ring
  rw [h]
  have hpos : 0 < (q 0 - p 0) * (p 0 - r 0) := mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hrp)
  exact ⟨fun h' ↦ by nlinarith, fun h' ↦ mul_neg_of_pos_of_neg hpos (sub_neg.mpr h')⟩

/-- `lineY` is strictly monotone in `x` differences via slopes: comparing two lines at `x`. -/
theorem lineY_sub_lineY (a b c d : EuclideanSpace ℝ (Fin 2)) (x₁ x₂ : ℝ) :
    (lineY c d x₂ - lineY a b x₂) - (lineY c d x₁ - lineY a b x₁) =
      (slope c d - slope a b) * (x₂ - x₁) := by
  simp only [lineY]; ring

/-- If `c` is collinear with `a, b` (`orient a b c = 0`) and `a 0 ≤ c 0 ≤ b 0` with `a 0 < b 0`,
then `c ∈ segment ℝ a b`. -/
theorem mem_segment_of_orient_zero {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 < b 0) (hcol : orient a b c = 0) (hac : a 0 ≤ c 0) (hcb : c 0 ≤ b 0) :
    c ∈ segment ℝ a b := by
  have hden : 0 < b 0 - a 0 := sub_pos.mpr hab
  refine ⟨(b 0 - c 0) / (b 0 - a 0), (c 0 - a 0) / (b 0 - a 0),
    div_nonneg (sub_nonneg.mpr hcb) hden.le,
    div_nonneg (sub_nonneg.mpr hac) hden.le, ?_, ?_⟩
  · field_simp [hden.ne']; ring
  · rw [point2_ext_iff]
    rw [orient_eq] at hcol
    constructor
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden.ne']; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden.ne']; linarith

/-- Symmetric version of `mem_segment_of_orient_zero` when `b 0 < a 0`. -/
theorem mem_segment_of_orient_zero_rev {a b c : EuclideanSpace ℝ (Fin 2)}
    (hba : b 0 < a 0) (hcol : orient a b c = 0) (hbc : b 0 ≤ c 0) (hca : c 0 ≤ a 0) :
    c ∈ segment ℝ a b := by
  rw [segment_symm]
  exact mem_segment_of_orient_zero hba (by rw [orient_swap_left, hcol, neg_zero]) hbc hca

/-- Vertical-coordinate formula for any point on a non-vertical segment. -/
theorem eq_lineY_of_mem_segment {a b p : EuclideanSpace ℝ (Fin 2)} (hab : a 0 ≠ b 0)
    (hp : p ∈ segment ℝ a b) :
    p 1 = lineY a b (p 0) := by
  rcases hp with ⟨s, t, _, _, hst, rfl⟩
  have hcol : orient a b (s • a + t • b) = 0 := by
    rw [orient_comb a b a b hst, orient_self_mid, orient_self_right, mul_zero, mul_zero, add_zero]
  exact (orient_zero_iff_eq_lineY hab).mp hcol

/-- If two points `c, d` (`c 0 ≠ d 0`) both lie on a non-vertical line `ℓ(a, b)`, then
`lineY c d x = lineY a b x` for every `x`. -/
theorem lineY_eq_of_orient_zero {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 ≠ b 0) (hcd : c 0 ≠ d 0)
    (hc : orient a b c = 0) (hd : orient a b d = 0) (x : ℝ) :
    lineY c d x = lineY a b x := by
  have hc1 : c 1 = lineY a b (c 0) := (orient_zero_iff_eq_lineY hab).mp hc
  have hd1 : d 1 = lineY a b (d 0) := (orient_zero_iff_eq_lineY hab).mp hd
  have d1 : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
  have d2 : d 0 - c 0 ≠ 0 := sub_ne_zero.mpr hcd.symm
  simp only [lineY, slope] at hc1 hd1 ⊢
  rw [hc1, hd1]
  field_simp [d1, d2]
  ring

/-- Collinearity transitivity: if `c, d` (`c 0 ≠ d 0`) both lie on non-vertical line `ℓ(a, b)`,
then any point `e` on `ℓ(c, d)` also lies on `ℓ(a, b)`. -/
theorem orient_zero_of_collinear {a b c d e : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 ≠ b 0) (hcd : c 0 ≠ d 0)
    (hc : orient a b c = 0) (hd : orient a b d = 0) (he : orient c d e = 0) :
    orient a b e = 0 := by
  rw [orient_zero_iff_eq_lineY hab, ← lineY_eq_of_orient_zero hab hcd hc hd]
  exact (orient_zero_iff_eq_lineY hcd).mp he

/-! ### Explicit Line-Line Intersection -/

/-- Intersection point of lines `ℓ(a, b)` and `ℓ(c, d)` (meaningful when the lines are not
parallel, i.e., `orient c d a ≠ orient c d b`). -/
noncomputable def lineInter (a b c d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  AffineMap.lineMap a b (orient c d a / (orient c d a - orient c d b))

/-- Parameterized `lineMap` formula for `lineInter`. -/
theorem lineInter_eq (a b c d : EuclideanSpace ℝ (Fin 2)) :
    lineInter a b c d = AffineMap.lineMap a b (orient c d a / (orient c d a - orient c d b)) := by
  rfl

theorem orient_lineInter_left (a b c d : EuclideanSpace ℝ (Fin 2)) :
    orient a b (lineInter a b c d) = 0 := by
  simp only [lineInter, orient_lineMap, orient_self_mid, orient_self_right, mul_zero, add_zero]

theorem orient_lineInter_right {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hne : orient c d a ≠ orient c d b) :
    orient c d (lineInter a b c d) = 0 := by
  have hsub : orient c d a - orient c d b ≠ 0 := sub_ne_zero.mpr hne
  simp only [lineInter, orient_lineMap]
  field_simp [hsub]
  ring

/-- Difference of orientations factored by slopes. -/
theorem orient_sub_orient_eq_slope {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 ≠ b 0) (hcd : c 0 ≠ d 0) :
    orient c d a - orient c d b = (b 0 - a 0) * (d 0 - c 0) * (slope c d - slope a b) := by
  have h1 : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
  have h2 : d 0 - c 0 ≠ 0 := sub_ne_zero.mpr hcd.symm
  simp only [orient_eq, slope]
  field_simp [h1, h2]
  ring

/-- Exact `x`-coordinate formula for `lineInter a b c d` in terms of `lineY` and `slope`. -/
theorem lineInter_x_of_lineY {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 ≠ b 0) (hcd : c 0 ≠ d 0) (hsl : slope a b ≠ slope c d) (x₀ : ℝ) :
    lineInter a b c d 0 - x₀ = (lineY a b x₀ - lineY c d x₀) / (slope c d - slope a b) := by
  have h1 : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
  have h2 : d 0 - c 0 ≠ 0 := sub_ne_zero.mpr hcd.symm
  have h3 : slope c d - slope a b ≠ 0 := sub_ne_zero.mpr hsl.symm
  have hne : orient c d a - orient c d b ≠ 0 := by
    rw [orient_sub_orient_eq_slope hab hcd]
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have ha : orient c d a = (d 0 - c 0) * (a 1 - lineY c d (a 0)) :=
    orient_eq_mul_sub_lineY hcd a
  have hx : lineInter a b c d 0 =
      a 0 + (orient c d a / (orient c d a - orient c d b)) * (b 0 - a 0) := by
    simp only [lineInter, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rw [hx, orient_sub_orient_eq_slope hab hcd, ha]
  simp only [lineY]
  field_simp [h1, h2, h3]
  ring

/-- Master location theorem for `lineInter`: if at `x₁ < x₂`, line `ℓ(a, b)` is strictly below
`ℓ(c, d)` at `x₁` and strictly above `ℓ(c, d)` at `x₂`, then `p = lineInter a b c d` satisfies
`x₁ < p 0 < x₂`, `orient a b p = 0`, and `orient c d p = 0`. -/
theorem lineInter_spec_of_cross_up {a b c d : EuclideanSpace ℝ (Fin 2)} {x₁ x₂ : ℝ}
    (hab : a 0 ≠ b 0) (hcd : c 0 ≠ d 0) (hx : x₁ < x₂)
    (h1 : lineY a b x₁ < lineY c d x₁) (h2 : lineY c d x₂ < lineY a b x₂) :
    let p := lineInter a b c d
    x₁ < p 0 ∧ p 0 < x₂ ∧ orient a b p = 0 ∧ orient c d p = 0 := by
  have hsl_lt : slope c d < slope a b := by
    have hdiff := lineY_sub_lineY a b c d x₁ x₂
    nlinarith
  have hsl : slope a b ≠ slope c d := hsl_lt.ne'
  have hne : orient c d a ≠ orient c d b := by
    intro heq
    have h0 : orient c d a - orient c d b = 0 := sub_eq_zero.mpr heq
    rw [orient_sub_orient_eq_slope hab hcd] at h0
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcd.symm))
      (sub_ne_zero.mpr hsl.symm) h0
  have hx1 : 0 < lineInter a b c d 0 - x₁ := by
    rw [lineInter_x_of_lineY hab hcd hsl x₁]
    exact div_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr hsl_lt)
  have hx2 : lineInter a b c d 0 - x₂ < 0 := by
    rw [lineInter_x_of_lineY hab hcd hsl x₂]
    exact div_neg_of_pos_of_neg (sub_pos.mpr h2) (sub_neg.mpr hsl_lt)
  exact ⟨by linarith, by linarith, orient_lineInter_left a b c d, orient_lineInter_right hne⟩

/-- Dual location theorem: if at `x₁ < x₂`, line `ℓ(a, b)` is strictly above `ℓ(c, d)` at `x₁` and
strictly below `ℓ(c, d)` at `x₂`, then `p = lineInter a b c d` satisfies `x₁ < p 0 < x₂`,
`orient a b p = 0`, and `orient c d p = 0`. -/
theorem lineInter_spec_of_cross_down {a b c d : EuclideanSpace ℝ (Fin 2)} {x₁ x₂ : ℝ}
    (hab : a 0 ≠ b 0) (hcd : c 0 ≠ d 0) (hx : x₁ < x₂)
    (h1 : lineY c d x₁ < lineY a b x₁) (h2 : lineY a b x₂ < lineY c d x₂) :
    let p := lineInter a b c d
    x₁ < p 0 ∧ p 0 < x₂ ∧ orient a b p = 0 ∧ orient c d p = 0 := by
  have hsl_lt : slope a b < slope c d := by
    have hdiff := lineY_sub_lineY a b c d x₁ x₂
    nlinarith
  have hsl : slope a b ≠ slope c d := hsl_lt.ne
  have hne : orient c d a ≠ orient c d b := by
    intro heq
    have h0 : orient c d a - orient c d b = 0 := sub_eq_zero.mpr heq
    rw [orient_sub_orient_eq_slope hab hcd] at h0
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcd.symm))
      (sub_ne_zero.mpr hsl.symm) h0
  have hx1 : 0 < lineInter a b c d 0 - x₁ := by
    rw [lineInter_x_of_lineY hab hcd hsl x₁]
    exact div_pos (sub_pos.mpr h1) (sub_pos.mpr hsl_lt)
  have hx2 : lineInter a b c d 0 - x₂ < 0 := by
    rw [lineInter_x_of_lineY hab hcd hsl x₂]
    exact div_neg_of_neg_of_pos (sub_neg.mpr h2) (sub_pos.mpr hsl_lt)
  exact ⟨by linarith, by linarith, orient_lineInter_left a b c d, orient_lineInter_right hne⟩

/-! ### Segment Non-Crossing Separation Lemmas -/

/-- Two segments strictly separated by their `x`-coordinates are non-crossing. -/
theorem segmentsNoncrossing_of_x_lt {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : max (a 0) (b 0) < min (c 0) (d 0)) :
    SegmentsNoncrossing a b c d :=
  (segmentsNoncrossing_of_linearFunctional_lt PolygonalPath.xCoordLin
    (by simpa [PolygonalPath.xCoordLin_apply] using h)).2

/-- Two segments sharing an endpoint `u` with `a 0 < u 0 < b 0` are non-crossing. -/
theorem segmentsNoncrossing_of_shared_x {a u b : EuclideanSpace ℝ (Fin 2)}
    (ha : a 0 < u 0) (hb : u 0 < b 0) :
    SegmentsNoncrossing a u u b :=
  ((segmentsNoncrossing_of_linearFunctional_lt_shared PolygonalPath.xCoordLin
    (by simpa [PolygonalPath.xCoordLin_apply] using ha)
    (by simpa [PolygonalPath.xCoordLin_apply] using hb)).2).swap_left

/-- Two segments sharing an endpoint `u` with `orient a u b ≠ 0` are non-crossing. -/
theorem segmentsNoncrossing_of_shared_orient {a u b : EuclideanSpace ℝ (Fin 2)}
    (h : orient a u b ≠ 0) :
    SegmentsNoncrossing a u u b := by
  have hcross : planarCross (a - u) (b - u) ≠ 0 := by
    intro hc
    apply h
    rw [orient_eq]
    rw [planarCross_def] at hc
    simp only [PiLp.sub_apply] at hc
    linarith
  exact ((segmentsNoncrossing_of_planarCross_shared hcross).2).swap_left

/-- Half-plane separation with one strict endpoint on each side: if `a, b` lie in
`{orient p q · ≥ 0}` with `orient p q b > 0` and `c, d` lie in `{orient p q · ≤ 0}` with
`orient p q d < 0`, then `SegmentsNoncrossing a b c d` (handling both disjoint segments and
segments sharing `a = c`). -/
theorem segmentsNoncrossing_of_orient_strict_one
    {p q a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 ≤ orient p q a) (hb : 0 < orient p q b)
    (hc : orient p q c ≤ 0) (hd : orient p q d < 0) :
    SegmentsNoncrossing a b c d := by
  rw [segmentsNoncrossing_iff]
  intro z ⟨hz1, hz2⟩
  rcases hz1 with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
  rcases hz2 with ⟨s₂, t₂, hs₂, ht₂, hst₂, hz_eq⟩
  have ho1 : orient p q (s₁ • a + t₁ • b) = s₁ * orient p q a + t₁ * orient p q b :=
    orient_comb p q a b hst₁
  have ho2 : orient p q (s₁ • a + t₁ • b) = s₂ * orient p q c + t₂ * orient p q d := by
    rw [← hz_eq, orient_comb p q c d hst₂]
  have ht1_zero : t₁ = 0 := by nlinarith
  have ht2_zero : t₂ = 0 := by nlinarith
  have hs1_one : s₁ = 1 := by linarith
  have hs2_one : s₂ = 1 := by linarith
  rw [hs1_one, ht1_zero, one_smul, zero_smul, add_zero] at hz_eq ⊢
  rw [hs2_one, ht2_zero, one_smul, zero_smul, add_zero] at hz_eq
  exact ⟨Set.mem_insert a _, hz_eq ▸ Set.mem_insert c _⟩

private theorem orient_pos_of_mem_segment {p q a b z : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < orient p q a) (hb : 0 < orient p q b) (hz : z ∈ segment ℝ a b) :
    0 < orient p q z := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  rw [orient_comb p q a b hst]
  by_cases hs0 : s = 0
  · have ht1 : t = 1 := by linarith
    rw [hs0, ht1]; linarith
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    nlinarith

private theorem orient_nonpos_of_mem_segment {p q a b z : EuclideanSpace ℝ (Fin 2)}
    (ha : orient p q a ≤ 0) (hb : orient p q b ≤ 0) (hz : z ∈ segment ℝ a b) :
    orient p q z ≤ 0 := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  rw [orient_comb p q a b hst]
  nlinarith

private theorem orient_nonneg_of_mem_segment {p q a b z : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 ≤ orient p q a) (hb : 0 ≤ orient p q b) (hz : z ∈ segment ℝ a b) :
    0 ≤ orient p q z := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  rw [orient_comb p q a b hst]
  nlinarith

private theorem orient_neg_of_mem_segment {p q a b z : EuclideanSpace ℝ (Fin 2)}
    (ha : orient p q a < 0) (hb : orient p q b < 0) (hz : z ∈ segment ℝ a b) :
    orient p q z < 0 := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  rw [orient_comb p q a b hst]
  by_cases hs0 : s = 0
  · have ht1 : t = 1 := by linarith
    rw [hs0, ht1]; linarith
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    nlinarith

/-- Half-plane disjointness: `a, b` strictly positive and `c, d` non-positive. -/
theorem segments_disjoint_of_orient_pos_nonpos
    {p q a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < orient p q a) (hb : 0 < orient p q b)
    (hc : orient p q c ≤ 0) (hd : orient p q d ≤ 0) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have h1 := orient_pos_of_mem_segment ha hb hz1
  have h2 := orient_nonpos_of_mem_segment hc hd hz2
  linarith

/-- Half-plane disjointness: `a, b` non-negative and `c, d` strictly negative. -/
theorem segments_disjoint_of_orient_nonneg_neg
    {p q a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 ≤ orient p q a) (hb : 0 ≤ orient p q b)
    (hc : orient p q c < 0) (hd : orient p q d < 0) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have h1 := orient_nonneg_of_mem_segment ha hb hz1
  have h2 := orient_neg_of_mem_segment hc hd hz2
  linarith

/-- Strict/weak half-plane separation: `a, b` strictly positive, `c, d` non-positive. -/
theorem segmentsNoncrossing_of_orient_pos_nonpos
    {p q a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < orient p q a) (hb : 0 < orient p q b)
    (hc : orient p q c ≤ 0) (hd : orient p q d ≤ 0) :
    SegmentsNoncrossing a b c d :=
  segmentsNoncrossing_of_disjoint (segments_disjoint_of_orient_pos_nonpos ha hb hc hd)

/-- Weak/strict half-plane separation: `a, b` non-negative, `c, d` strictly negative. -/
theorem segmentsNoncrossing_of_orient_nonneg_neg
    {p q a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 ≤ orient p q a) (hb : 0 ≤ orient p q b)
    (hc : orient p q c < 0) (hd : orient p q d < 0) :
    SegmentsNoncrossing a b c d :=
  segmentsNoncrossing_of_disjoint (segments_disjoint_of_orient_nonneg_neg ha hb hc hd)

/-- Overlap height separation: if two non-vertical segments `ab` (`a 0 < b 0`) and `cd`
(`c 0 < d 0`) satisfy `lineY a b < lineY c d` at both endpoints of
`[max (a 0) (c 0), min (b 0) (d 0)]` (whenever that interval is nonempty), then they are disjoint
and non-crossing. -/
theorem segmentsNoncrossing_of_lineY_lt
    {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 < b 0) (hcd : c 0 < d 0)
    (hL : lineY a b (max (a 0) (c 0)) < lineY c d (max (a 0) (c 0)))
    (hR : lineY a b (min (b 0) (d 0)) < lineY c d (min (b 0) (d 0))) :
    SegmentsNoncrossing a b c d := by
  apply segmentsNoncrossing_of_disjoint
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have hb1 := linearFunctional_mem_segment_bounds PolygonalPath.xCoordLin hp1
  have hb2 := linearFunctional_mem_segment_bounds PolygonalPath.xCoordLin hp2
  simp only [PolygonalPath.xCoordLin_apply, min_eq_left hab.le, max_eq_right hab.le,
    min_eq_left hcd.le, max_eq_right hcd.le] at hb1 hb2
  have hlo : max (a 0) (c 0) ≤ p 0 := max_le hb1.1 hb2.1
  have hhi : p 0 ≤ min (b 0) (d 0) := le_min hb1.2 hb2.2
  have hy1 : p 1 = lineY a b (p 0) := eq_lineY_of_mem_segment hab.ne hp1
  have hy2 : p 1 = lineY c d (p 0) := eq_lineY_of_mem_segment hcd.ne hp2
  have hlin1 := lineY_sub_lineY a b c d (max (a 0) (c 0)) (p 0)
  have hlin2 := lineY_sub_lineY a b c d (p 0) (min (b 0) (d 0))
  have hzero : lineY c d (p 0) - lineY a b (p 0) = 0 := by linarith
  have hA : 0 ≤ p 0 - max (a 0) (c 0) := sub_nonneg.mpr hlo
  have hB : 0 ≤ min (b 0) (d 0) - p 0 := sub_nonneg.mpr hhi
  by_cases hsl : slope c d ≤ slope a b
  · have hmul : (slope c d - slope a b) * (min (b 0) (d 0) - p 0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsl) hB
    linarith
  · have hmul : 0 ≤ (slope c d - slope a b) * (p 0 - max (a 0) (c 0)) :=
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge hsl)) hA
    linarith

/-- Splitting a segment `ab` at an intermediate point `m ∈ segment ℝ a b` to prove disjointness
from `cd`. -/
theorem segments_disjoint_split {a m b c d : EuclideanSpace ℝ (Fin 2)}
    (hm : m ∈ segment ℝ a b)
    (h1 : Disjoint (segment ℝ a m) (segment ℝ c d))
    (h2 : Disjoint (segment ℝ m b) (segment ℝ c d)) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left] at h1 h2 ⊢
  intro p hp1 hp2
  rcases hm with ⟨u, v, hu, hv, huv, rfl⟩
  rcases hp1 with ⟨s, t, hs, ht, hst, rfl⟩
  by_cases htv : t ≤ v
  · apply h1 _ hp2
    by_cases hv0 : v = 0
    · have ht0 : t = 0 := le_antisymm (htv.trans hv0.le) ht
      have hs1 : s = 1 := by linarith
      rw [hs1, ht0, one_smul, zero_smul, add_zero]
      exact left_mem_segment ℝ a _
    · have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      refine ⟨1 - t / v, t / v, by rw [sub_nonneg]; exact (div_le_one hvpos).mpr htv,
        div_nonneg ht hv, by ring, ?_⟩
      rw [point2_ext_iff]
      constructor <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hs' : s = 1 - t := by linarith
          have hu' : u = 1 - v := by linarith
          rw [hs', hu']
          field_simp [hv0]; ring
  · apply h2 _ hp2
    have hvt : v < t := not_le.mp htv
    have hupos : 0 < u := by linarith
    refine ⟨(1 - t) / u, (t - v) / u, div_nonneg (by linarith) hupos.le,
      div_nonneg (by linarith) hupos.le, ?_, ?_⟩
    · field_simp [hupos.ne']; linarith
    · rw [point2_ext_iff]
      constructor <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hs' : s = 1 - t := by linarith
          have hu' : u = 1 - v := by linarith
          rw [hs']
          field_simp [hupos.ne']
          rw [hu']; ring

/-- Splitting a segment `ab` at `m ∈ segment ℝ a b`: if both halves are disjoint from `cd`, then
`SegmentsNoncrossing a b c d`. -/
theorem segmentsNoncrossing_split {a m b c d : EuclideanSpace ℝ (Fin 2)}
    (hm : m ∈ segment ℝ a b)
    (h1 : Disjoint (segment ℝ a m) (segment ℝ c d))
    (h2 : Disjoint (segment ℝ m b) (segment ℝ c d)) :
    SegmentsNoncrossing a b c d :=
  segmentsNoncrossing_of_disjoint (segments_disjoint_split hm h1 h2)

/-- Half-plane disjointness when one endpoint of each segment may lie on the line, provided those
endpoints are distinct. -/
theorem segments_disjoint_of_orient_strict_one_ne
    {p q a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 ≤ orient p q a) (hb : 0 < orient p q b)
    (hc : orient p q c ≤ 0) (hd : orient p q d < 0) (hne : a ≠ c) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rcases hz1 with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
  rcases hz2 with ⟨s₂, t₂, hs₂, ht₂, hst₂, hz_eq⟩
  have ho1 := orient_comb p q a b hst₁
  have ho2 : orient p q (s₁ • a + t₁ • b) = s₂ * orient p q c + t₂ * orient p q d := by
    rw [← hz_eq, orient_comb p q c d hst₂]
  have ht1 : t₁ = 0 := by nlinarith
  have ht2 : t₂ = 0 := by nlinarith
  have hs1 : s₁ = 1 := by linarith
  have hs2 : s₂ = 1 := by linarith
  rw [hs1, ht1, hs2, ht2, one_smul, zero_smul, add_zero, one_smul, zero_smul, add_zero] at hz_eq
  exact hne hz_eq.symm

/-- Disjointness of two segments strictly separated in `x`. -/
theorem segments_disjoint_of_x_lt {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : max (a 0) (b 0) < min (c 0) (d 0)) :
    Disjoint (segment ℝ a b) (segment ℝ c d) :=
  (segmentsNoncrossing_of_linearFunctional_lt PolygonalPath.xCoordLin
    (by simpa [PolygonalPath.xCoordLin_apply] using h)).1

/-! ### SlabStep Bundle and Symmetry Transformers -/

/-- A verified non-crossing polygonal path of at most `maxSegs` segments inside the vertical slab
`[l' 0, endPt 0]` starting at `l'`, ending at `endPt`, covering a specified finite set of points
`pts`, with all intermediate vertices strictly inside `(l' 0, endPt 0)`. -/
structure SlabStep (maxSegs : ℕ) (l' endPt : EuclideanSpace ℝ (Fin 2))
    (pts : List (EuclideanSpace ℝ (Fin 2))) where
  /-- The underlying polygonal path. -/
  path : PolygonalPath
  /-- The path has at least one segment. -/
  numSegments_pos : 1 ≤ path.numSegments
  /-- The path uses at most `maxSegs` segments. -/
  numSegments_le : path.numSegments ≤ maxSegs
  /-- The path is non-crossing. -/
  isNoncrossing : path.IsNoncrossing
  /-- The path starts at `l'`. -/
  first_eq : path.firstVertex = l'
  /-- The path ends at `endPt`. -/
  last_eq : path.lastVertex = endPt
  /-- Every non-initial vertex lies strictly right of `l' 0`. -/
  gt_left : ∀ (i : ℕ), 0 < i → ∀ (hil : i < path.verts.length), l' 0 < (path.verts[i]'hil) 0
  /-- Every non-final vertex lies strictly left of `endPt 0`. -/
  lt_right : ∀ (i : ℕ) (hi : i < path.numSegments),
    (path.verts[i]'(by have := path.length_verts; omega)) 0 < endPt 0
  /-- Every point in `pts` lies on some segment of `path`. -/
  covers : ∀ p ∈ pts, p ∈ path.support

namespace SlabStep

/-- Vertical reflection transformer: turns a `SlabStep` for vertically reflected points back into
a `SlabStep` for the original points with identical segment count. -/
noncomputable def reflectY {maxSegs : ℕ} {l' endPt : EuclideanSpace ℝ (Fin 2)}
    {pts : List (EuclideanSpace ℝ (Fin 2))}
    (S : SlabStep maxSegs (reflectYEquiv l') (reflectYEquiv endPt) (pts.map reflectYEquiv)) :
    SlabStep maxSegs l' endPt pts where
  path := S.path.mapAffine reflectYEquiv
  numSegments_pos := by simpa using S.numSegments_pos
  numSegments_le := by simpa using S.numSegments_le
  isNoncrossing := PolygonalPath.isNoncrossing_mapAffine reflectYEquiv S.isNoncrossing
  first_eq := by simp [S.first_eq]
  last_eq := by simp [S.last_eq]
  gt_left i hi hil := by
    simp only [PolygonalPath.verts_mapAffine, List.getElem_map, reflectYEquiv_apply_zero]
    have h := S.gt_left i hi (by simpa using hil)
    simpa using h
  lt_right i hi := by
    simp only [PolygonalPath.verts_mapAffine, List.getElem_map, reflectYEquiv_apply_zero]
    have h := S.lt_right i (by simpa using hi)
    simpa using h
  covers p hp := by
    have hm : reflectYEquiv p ∈ pts.map reflectYEquiv := List.mem_map_of_mem hp
    have hsup := S.covers (reflectYEquiv p) hm
    simpa [reflectYEquiv_invol] using
      (PolygonalPath.mem_support_mapAffine_iff reflectYEquiv).mpr hsup

/-- Horizontal reflection + path reversal transformer: turns a `SlabStep` from `reflectXEquiv endPt`
to `reflectXEquiv l'` back into a `SlabStep` from `l'` to `endPt` with identical segment count. -/
noncomputable def reflectX {maxSegs : ℕ} {l' endPt : EuclideanSpace ℝ (Fin 2)}
    {pts : List (EuclideanSpace ℝ (Fin 2))}
    (S : SlabStep maxSegs (reflectXEquiv endPt) (reflectXEquiv l') (pts.map reflectXEquiv)) :
    SlabStep maxSegs l' endPt pts where
  path := S.path.reverse.mapAffine reflectXEquiv
  numSegments_pos := by simpa using S.numSegments_pos
  numSegments_le := by simpa using S.numSegments_le
  isNoncrossing := PolygonalPath.isNoncrossing_mapAffine reflectXEquiv
    (PolygonalPath.isNoncrossing_reverse S.isNoncrossing)
  first_eq := by simp [S.last_eq]
  last_eq := by simp [S.first_eq]
  gt_left i hi hil := by
    have hlen := S.path.length_verts
    simp only [PolygonalPath.verts_mapAffine, PolygonalPath.verts_reverse, List.length_map,
      List.length_reverse] at hil
    simp only [PolygonalPath.verts_mapAffine, PolygonalPath.verts_reverse, List.getElem_map,
      List.getElem_reverse, reflectXEquiv_apply_zero]
    have hlt := S.lt_right (S.path.verts.length - 1 - i) (by omega)
    simp only [reflectXEquiv_apply_zero] at hlt
    linarith
  lt_right i hi := by
    have hlen := S.path.length_verts
    simp only [PolygonalPath.numSegments_mapAffine, PolygonalPath.numSegments_reverse] at hi
    simp only [PolygonalPath.verts_mapAffine, PolygonalPath.verts_reverse, List.getElem_map,
      List.getElem_reverse, reflectXEquiv_apply_zero]
    have hgt := S.gt_left (S.path.verts.length - 1 - i) (by omega) (by omega)
    simp only [reflectXEquiv_apply_zero] at hgt
    linarith
  covers p hp := by
    have hm : reflectXEquiv p ∈ pts.map reflectXEquiv := List.mem_map_of_mem hp
    have hsup : reflectXEquiv p ∈ S.path.reverse.support := by
      rw [PolygonalPath.support_reverse]
      exact S.covers (reflectXEquiv p) hm
    simpa [reflectXEquiv_invol] using
      (PolygonalPath.mem_support_mapAffine_iff reflectXEquiv).mpr hsup

/-- `SlabStep.reflectY` preserves the number of segments. -/
@[simp]
theorem numSegments_reflectY {maxSegs : ℕ} {l' endPt : EuclideanSpace ℝ (Fin 2)}
    {pts : List (EuclideanSpace ℝ (Fin 2))}
    (S : SlabStep maxSegs (reflectYEquiv l') (reflectYEquiv endPt) (pts.map reflectYEquiv)) :
    (SlabStep.reflectY S).path.numSegments = S.path.numSegments := by
  simp [SlabStep.reflectY]

/-- `SlabStep.reflectX` preserves the number of segments. -/
@[simp]
theorem numSegments_reflectX {maxSegs : ℕ} {l' endPt : EuclideanSpace ℝ (Fin 2)}
    {pts : List (EuclideanSpace ℝ (Fin 2))}
    (S : SlabStep maxSegs (reflectXEquiv endPt) (reflectXEquiv l') (pts.map reflectXEquiv)) :
    (SlabStep.reflectX S).path.numSegments = S.path.numSegments := by
  simp [SlabStep.reflectX]

/-- The starting vertex `l'` of any `SlabStep` lies in its support. -/
theorem first_mem_support {maxSegs : ℕ} {l' endPt : EuclideanSpace ℝ (Fin 2)}
    {pts : List (EuclideanSpace ℝ (Fin 2))} (S : SlabStep maxSegs l' endPt pts) :
    l' ∈ S.path.support := by
  have h : S.path.firstVertex ∈ S.path.support := by
    rw [PolygonalPath.firstVertex_eq_getElem]
    exact PolygonalPath.vertex_mem_support S.numSegments_pos (List.getElem_mem _)
  rwa [S.first_eq] at h

/-- Horizontal reflection + reversal where `S` covers `pts` (plus its own start
`reflectXEquiv endPt`) and we want to cover `pts'` provided every `p ∈ pts'` is either `endPt` or
its reflection lies in `pts`. -/
noncomputable def reflectX_of {maxSegs : ℕ} {l' endPt : EuclideanSpace ℝ (Fin 2)}
    {pts pts' : List (EuclideanSpace ℝ (Fin 2))}
    (S : SlabStep maxSegs (reflectXEquiv endPt) (reflectXEquiv l') pts)
    (hcov : ∀ p ∈ pts', p = endPt ∨ reflectXEquiv p ∈ pts) :
    SlabStep maxSegs l' endPt pts' :=
  SlabStep.reflectX { S with
    covers := fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases hcov q hq with rfl | hmem
      · exact S.first_mem_support
      · exact S.covers _ hmem }

end SlabStep

/-! ### Explicit Builders for Strictly `x`-Monotone, 5-Segment, and 6-Segment Paths -/

/-- Any strictly `x`-monotone vertex list defines a non-crossing polygonal path. -/
theorem isNoncrossing_of_strictMono_x (γ : PolygonalPath)
    (hmono : ∀ (i j : ℕ) (hi : i < γ.verts.length) (hj : j < γ.verts.length),
      i < j → (γ.verts[i]'hi) 0 < (γ.verts[j]'hj) 0) :
    γ.IsNoncrossing := by
  have hlen := γ.length_verts
  rw [PolygonalPath.isNoncrossing_iff]
  refine ⟨?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    ext
    rcases lt_trichotomy i j with h | h | h
    · exact ((hmono i j hi hj h).ne (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij)).elim
    · exact h
    · exact ((hmono j i hj hi h).ne' (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij)).elim
  · have hlt : ∀ (i j : ℕ) (hi : i < γ.numSegments) (hj : j < γ.numSegments), i < j →
        SegmentsNoncrossing (γ.verts[i]'(by omega)) (γ.verts[i + 1]'(by omega))
          (γ.verts[j]'(by omega)) (γ.verts[j + 1]'(by omega)) := by
      intro i j hi hj hij
      by_cases hadj : i + 1 = j
      · subst hadj
        exact segmentsNoncrossing_of_shared_x
          (hmono i (i + 1) (by omega) (by omega) (by omega))
          (hmono (i + 1) (i + 1 + 1) (by omega) (by omega) (by omega))
      · have h1 := hmono i j (by omega) (by omega) hij
        have h2 := hmono (i + 1) j (by omega) (by omega) (by omega)
        have h3 := hmono j (j + 1) (by omega) (by omega) (by omega)
        exact segmentsNoncrossing_of_x_lt (by
          simp only [max_lt_iff, lt_min_iff]
          exact ⟨⟨h1, h2⟩, ⟨h1.trans h3, h2.trans h3⟩⟩)
    intro i j hi hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j hi hj h
    · exact (hlt j i hj hi h).symm

/-- Construct a `SlabStep` directly from a strictly `x`-monotone vertex list of length `≥ 2`. -/
def xMonotoneSlabStep (vs : List (EuclideanSpace ℝ (Fin 2))) (hlen : 2 ≤ vs.length)
    (hmono : ∀ (i j : ℕ) (hi : i < vs.length) (hj : j < vs.length),
      i < j → (vs[i]'hi) 0 < (vs[j]'hj) 0)
    {pts : List (EuclideanSpace ℝ (Fin 2))}
    (hcov : ∀ p ∈ pts, p ∈ (PolygonalPath.mk vs (List.ne_nil_of_length_pos (by omega))).support) :
    SlabStep (vs.length - 1) (vs[0]'(by omega)) (vs[vs.length - 1]'(by omega)) pts where
  path := ⟨vs, List.ne_nil_of_length_pos (by omega)⟩
  numSegments_pos := by simp only [PolygonalPath.numSegments_mk]; omega
  numSegments_le := by simp only [PolygonalPath.numSegments_mk, le_refl]
  isNoncrossing := isNoncrossing_of_strictMono_x _ hmono
  first_eq := by simp [List.head_eq_getElem]
  last_eq := by simp [List.getLast_eq_getElem]
  gt_left i hi hil := hmono 0 i (by omega) hil hi
  lt_right i hi := by
    simp only [PolygonalPath.numSegments_mk] at hi
    exact hmono i (vs.length - 1) (by omega) (by omega) hi
  covers := hcov

/-- Segment count of `xMonotoneSlabStep`. -/
@[simp]
theorem numSegments_xMonotoneSlabStep (vs : List (EuclideanSpace ℝ (Fin 2))) (hlen : 2 ≤ vs.length)
    (hmono : ∀ (i j : ℕ) (hi : i < vs.length) (hj : j < vs.length),
      i < j → (vs[i]'hi) 0 < (vs[j]'hj) 0)
    {pts : List (EuclideanSpace ℝ (Fin 2))}
    (hcov : ∀ p ∈ pts, p ∈ (PolygonalPath.mk vs (List.ne_nil_of_length_pos (by omega))).support) :
    (xMonotoneSlabStep vs hlen hmono hcov).path.numSegments = vs.length - 1 := by
  simp [xMonotoneSlabStep]

/-- Helper to check `IsNoncrossing` for a 5-segment path `[v₀, v₁, v₂, v₃, v₄, v₅]` from its 10
upper-triangular segment pairs and distinctness of its 6 vertices. -/
theorem isNoncrossing_path5 {v₀ v₁ v₂ v₃ v₄ v₅ : EuclideanSpace ℝ (Fin 2)}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (s01 : SegmentsNoncrossing v₀ v₁ v₁ v₂)
    (s02 : SegmentsNoncrossing v₀ v₁ v₂ v₃)
    (s03 : SegmentsNoncrossing v₀ v₁ v₃ v₄)
    (s04 : SegmentsNoncrossing v₀ v₁ v₄ v₅)
    (s12 : SegmentsNoncrossing v₁ v₂ v₂ v₃)
    (s13 : SegmentsNoncrossing v₁ v₂ v₃ v₄)
    (s14 : SegmentsNoncrossing v₁ v₂ v₄ v₅)
    (s23 : SegmentsNoncrossing v₂ v₃ v₃ v₄)
    (s24 : SegmentsNoncrossing v₂ v₃ v₄ v₅)
    (s34 : SegmentsNoncrossing v₃ v₄ v₄ v₅) :
    (PolygonalPath.mk [v₀, v₁, v₂, v₃, v₄, v₅] (List.cons_ne_nil _ _)).IsNoncrossing := by
  rw [PolygonalPath.isNoncrossing_iff]
  refine ⟨?_, ?_⟩
  · simp [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  · intro i j hi hj hij
    simp only [PolygonalPath.numSegments_mk, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> first
      | exact (hij rfl).elim
      | (simp only [List.getElem_cons_zero, zero_add, List.getElem_cons_succ, Nat.reduceAdd];
          first
          | exact s01 | exact s02 | exact s03 | exact s04
          | exact s01.symm | exact s12 | exact s13 | exact s14
          | exact s02.symm | exact s12.symm | exact s23 | exact s24
          | exact s03.symm | exact s13.symm | exact s23.symm | exact s34
          | exact s04.symm | exact s14.symm | exact s24.symm | exact s34.symm)

/-- Helper to check `IsNoncrossing` for a 6-segment path `[v₀, v₁, v₂, v₃, v₄, v₅, v₆]` from its
15 upper-triangular segment pairs and distinctness of its 7 vertices. -/
theorem isNoncrossing_path6 {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : EuclideanSpace ℝ (Fin 2)}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h56 : v₅ ≠ v₆)
    (s01 : SegmentsNoncrossing v₀ v₁ v₁ v₂)
    (s02 : SegmentsNoncrossing v₀ v₁ v₂ v₃)
    (s03 : SegmentsNoncrossing v₀ v₁ v₃ v₄)
    (s04 : SegmentsNoncrossing v₀ v₁ v₄ v₅)
    (s05 : SegmentsNoncrossing v₀ v₁ v₅ v₆)
    (s12 : SegmentsNoncrossing v₁ v₂ v₂ v₃)
    (s13 : SegmentsNoncrossing v₁ v₂ v₃ v₄)
    (s14 : SegmentsNoncrossing v₁ v₂ v₄ v₅)
    (s15 : SegmentsNoncrossing v₁ v₂ v₅ v₆)
    (s23 : SegmentsNoncrossing v₂ v₃ v₃ v₄)
    (s24 : SegmentsNoncrossing v₂ v₃ v₄ v₅)
    (s25 : SegmentsNoncrossing v₂ v₃ v₅ v₆)
    (s34 : SegmentsNoncrossing v₃ v₄ v₄ v₅)
    (s35 : SegmentsNoncrossing v₃ v₄ v₅ v₆)
    (s45 : SegmentsNoncrossing v₄ v₅ v₅ v₆) :
    (PolygonalPath.mk [v₀, v₁, v₂, v₃, v₄, v₅, v₆] (List.cons_ne_nil _ _)).IsNoncrossing := by
  rw [PolygonalPath.isNoncrossing_iff]
  refine ⟨?_, ?_⟩
  · simp [h01, h02, h03, h04, h05, h06, h12, h13, h14, h15, h16, h23, h24, h25, h26,
      h34, h35, h36, h45, h46, h56]
  · intro i j hi hj hij
    simp only [PolygonalPath.numSegments_mk, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> first
      | exact (hij rfl).elim
      | (simp only [List.getElem_cons_zero, zero_add, List.getElem_cons_succ, Nat.reduceAdd];
          first
          | exact s01 | exact s02 | exact s03 | exact s04 | exact s05
          | exact s01.symm | exact s12 | exact s13 | exact s14 | exact s15
          | exact s02.symm | exact s12.symm | exact s23 | exact s24 | exact s25
          | exact s03.symm | exact s13.symm | exact s23.symm | exact s34 | exact s35
          | exact s04.symm | exact s14.symm | exact s24.symm | exact s34.symm | exact s45
          | exact s05.symm | exact s15.symm | exact s25.symm | exact s35.symm | exact s45.symm)

/-- Construct a 5-segment `SlabStep` from vertices `[v₀, v₁, v₂, v₃, v₄, v₅]`. -/
def mkSlabStep5 {v₀ v₁ v₂ v₃ v₄ v₅ : EuclideanSpace ℝ (Fin 2)}
    {pts : List (EuclideanSpace ℝ (Fin 2))}
    (hnc : (PolygonalPath.mk [v₀, v₁, v₂, v₃, v₄, v₅] (List.cons_ne_nil _ _)).IsNoncrossing)
    (hl1 : v₀ 0 < v₁ 0) (hl2 : v₀ 0 < v₂ 0) (hl3 : v₀ 0 < v₃ 0)
    (hl4 : v₀ 0 < v₄ 0) (hl5 : v₀ 0 < v₅ 0)
    (hr1 : v₁ 0 < v₅ 0) (hr2 : v₂ 0 < v₅ 0)
    (hr3 : v₃ 0 < v₅ 0) (hr4 : v₄ 0 < v₅ 0)
    (hcov : ∀ p ∈ pts,
      p ∈ (PolygonalPath.mk [v₀, v₁, v₂, v₃, v₄, v₅] (List.cons_ne_nil _ _)).support) :
    SlabStep 5 v₀ v₅ pts where
  path := ⟨[v₀, v₁, v₂, v₃, v₄, v₅], List.cons_ne_nil _ _⟩
  numSegments_pos := by simp
  numSegments_le := by simp
  isNoncrossing := hnc
  first_eq := by simp
  last_eq := by simp
  gt_left i hi hil := by
    simp only [List.length_cons, List.length_nil] at hil
    interval_cases i <;> simpa using ‹_›
  lt_right i hi := by
    simp only [PolygonalPath.numSegments_mk, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simpa using ‹_›
  covers := hcov

/-- Segment count of `mkSlabStep5` is `5`. -/
@[simp]
theorem numSegments_mkSlabStep5 {v₀ v₁ v₂ v₃ v₄ v₅ : EuclideanSpace ℝ (Fin 2)}
    {pts : List (EuclideanSpace ℝ (Fin 2))}
    (hnc : (PolygonalPath.mk [v₀, v₁, v₂, v₃, v₄, v₅] (List.cons_ne_nil _ _)).IsNoncrossing)
    (hl1 : v₀ 0 < v₁ 0) (hl2 : v₀ 0 < v₂ 0) (hl3 : v₀ 0 < v₃ 0)
    (hl4 : v₀ 0 < v₄ 0) (hl5 : v₀ 0 < v₅ 0)
    (hr1 : v₁ 0 < v₅ 0) (hr2 : v₂ 0 < v₅ 0)
    (hr3 : v₃ 0 < v₅ 0) (hr4 : v₄ 0 < v₅ 0)
    (hcov : ∀ p ∈ pts,
      p ∈ (PolygonalPath.mk [v₀, v₁, v₂, v₃, v₄, v₅] (List.cons_ne_nil _ _)).support) :
    (mkSlabStep5 hnc hl1 hl2 hl3 hl4 hl5 hr1 hr2 hr3 hr4 hcov).path.numSegments = 5 := by
  simp [mkSlabStep5]

/-- Construct a 6-segment `SlabStep` from vertices `[v₀, v₁, v₂, v₃, v₄, v₅, v₆]`. -/
def mkSlabStep6 {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : EuclideanSpace ℝ (Fin 2)}
    {pts : List (EuclideanSpace ℝ (Fin 2))}
    (hnc : (PolygonalPath.mk [v₀, v₁, v₂, v₃, v₄, v₅, v₆] (List.cons_ne_nil _ _)).IsNoncrossing)
    (hl1 : v₀ 0 < v₁ 0) (hl2 : v₀ 0 < v₂ 0) (hl3 : v₀ 0 < v₃ 0)
    (hl4 : v₀ 0 < v₄ 0) (hl5 : v₀ 0 < v₅ 0) (hl6 : v₀ 0 < v₆ 0)
    (hr1 : v₁ 0 < v₆ 0) (hr2 : v₂ 0 < v₆ 0)
    (hr3 : v₃ 0 < v₆ 0) (hr4 : v₄ 0 < v₆ 0) (hr5 : v₅ 0 < v₆ 0)
    (hcov : ∀ p ∈ pts,
      p ∈ (PolygonalPath.mk [v₀, v₁, v₂, v₃, v₄, v₅, v₆] (List.cons_ne_nil _ _)).support) :
    SlabStep 6 v₀ v₆ pts where
  path := ⟨[v₀, v₁, v₂, v₃, v₄, v₅, v₆], List.cons_ne_nil _ _⟩
  numSegments_pos := by simp
  numSegments_le := by simp
  isNoncrossing := hnc
  first_eq := by simp
  last_eq := by simp
  gt_left i hi hil := by
    simp only [List.length_cons, List.length_nil] at hil
    interval_cases i <;> simpa using ‹_›
  lt_right i hi := by
    simp only [PolygonalPath.numSegments_mk, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simpa using ‹_›
  covers := hcov

/-- Segment count of `mkSlabStep6` is `6`. -/
@[simp]
theorem numSegments_mkSlabStep6 {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : EuclideanSpace ℝ (Fin 2)}
    {pts : List (EuclideanSpace ℝ (Fin 2))}
    (hnc : (PolygonalPath.mk [v₀, v₁, v₂, v₃, v₄, v₅, v₆] (List.cons_ne_nil _ _)).IsNoncrossing)
    (hl1 : v₀ 0 < v₁ 0) (hl2 : v₀ 0 < v₂ 0) (hl3 : v₀ 0 < v₃ 0)
    (hl4 : v₀ 0 < v₄ 0) (hl5 : v₀ 0 < v₅ 0) (hl6 : v₀ 0 < v₆ 0)
    (hr1 : v₁ 0 < v₆ 0) (hr2 : v₂ 0 < v₆ 0)
    (hr3 : v₃ 0 < v₆ 0) (hr4 : v₄ 0 < v₆ 0) (hr5 : v₅ 0 < v₆ 0)
    (hcov : ∀ p ∈ pts,
      p ∈ (PolygonalPath.mk [v₀, v₁, v₂, v₃, v₄, v₅, v₆] (List.cons_ne_nil _ _)).support) :
    (mkSlabStep6 hnc hl1 hl2 hl3 hl4 hl5 hl6 hr1 hr2 hr3 hr4 hr5 hcov).path.numSegments = 6 := by
  simp [mkSlabStep6]

/-- Helper to deduce `a ≠ b` from `a 0 < b 0`. -/
theorem ne_of_x_lt {a b : EuclideanSpace ℝ (Fin 2)} (h : a 0 < b 0) : a ≠ b :=
  fun heq ↦ h.ne (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq)

/-- Helper to deduce `a ≠ b` from `orient p q a ≠ orient p q b`. -/
theorem ne_of_orient_ne {p q a b : EuclideanSpace ℝ (Fin 2)}
    (h : orient p q a ≠ orient p q b) : a ≠ b :=
  fun heq ↦ h (congrArg (orient p q) heq)

end Papers.arxiv_2507_06477
