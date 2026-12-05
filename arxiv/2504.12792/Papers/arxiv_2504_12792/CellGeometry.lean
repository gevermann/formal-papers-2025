module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mahdi Shavarani, Bela Vizvari, Kovacs
   Gergely, "Open Loop Layout Optimization: Feasible Path Planning and Exact Door-to-Door
   Distance Calculation", arXiv:2504.12792 (v1), https://arxiv.org/abs/2504.12792v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Topology

/-!
# Cell Geometry, Critical Nodes, and Big-$M$ Non-Overlapping Constraints

This module formalizes the planar geometry of axis-aligned rotatable rectangular cells, their
five critical nodes (four corners and the door midpoint), intra-cell distances, and the Big-$M$
mixed-integer linear non-overlapping constraints for the Open Loop Layout Problem (OLLP) with
exact Euclidean door-to-door distances.

## Main declarations

* `Papers.arxiv_2504_12792.Plane` and `Papers.arxiv_2504_12792.pt`: the Euclidean plane
  $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) together with the $l_1$ (`l1Dist`) and $l_\infty$
  (`linfDist`) distance comparisons `linfDist_le_dist` and `dist_le_l1Dist`.
* `Papers.arxiv_2504_12792.IsBinaryVal`, `Papers.arxiv_2504_12792.IsCellOrientation`,
  `Papers.arxiv_2504_12792.orientVec`, and `Papers.arxiv_2504_12792.orientVertFlag`: binary
  orientation constraints and their unique classification into four $90^\circ$ rotations.
* `Papers.arxiv_2504_12792.PlacedCell`: pure real placement data `(s, t, a, b, z, lam)` with
  well-formedness predicate `PlacedCell.IsWellFormed`, closed and open rectangular regions
  `PlacedCell.closedRect` and `PlacedCell.openRect`, 2D Lebesgue volume formulas, critical node
  coordinates `PlacedCell.node`, convex-hull characterization
  `PlacedCell.IsWellFormed.convexHull_corners`, door midpoint theorems, and intra-cell edge/door
  distance formulas `PlacedCell.doorVertexFormula` and `PlacedCell.intraCellModelDist`.
* `Papers.arxiv_2504_12792.IsAbsSplit`, `Papers.arxiv_2504_12792.NonOverlapConstraints`,
  `Papers.arxiv_2504_12792.disjoint_openRect_iff_sep`,
  `Papers.arxiv_2504_12792.exists_nonOverlapConstraints_iff_disjoint_openRect`, and
  `Papers.arxiv_2504_12792.IsFeasibleLayout`: Big-$M$ absolute-value splitting, exact
  equivalence between the mixed-integer non-overlapping constraints and open-interior disjointness,
  and feasible multi-cell layouts.

## Source correspondence

* `main.tex`, `\label{problem_defenition}` and
  `Figs/Intersecting_boxes.tex`: problem geometry of rotatable
  axis-aligned rectangular cells with midpoint doors and non-overlapping interiors.
* `main.tex`, `\label{problem_formulation}` and
  `\label{Nomenclature}`: planar Euclidean, Manhattan ($l_1$), and Chebyshev ($l_\infty$) metrics,
  and index sets for cells, critical nodes, edges, and orientations.
* `Figs/rotation_box.tex` and
  `main.tex`, `\label{e31}`–`\label{e34}`,
  `\label{e09}`–`\label{e12}`, `\label{adj_dis1}`–`\label{pick4}`, `\label{e174}`: four-way cell
  orientation constraints, corner and door coordinates, and intra-cell distances.
* `main.tex`, `\label{nono1}`–`\label{nono8}`,
  `\label{e174}`: Big-$M$ non-overlapping constraints and absolute-difference splitting.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_12792

/-! ### Planar Carrier and Norm Comparisons -/

/-- The Euclidean plane $\mathbb{R}^2$ equipped with the standard $l_2$ metric. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructs a point $(x, y)$ in the Euclidean plane `Plane`. -/
noncomputable def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp, grind =]
theorem pt_x (x y : ℝ) : pt x y 0 = x := by rfl

@[simp, grind =]
theorem pt_y (x y : ℝ) : pt x y 1 = y := by rfl

/-- Two points in `Plane` are equal if their horizontal and vertical coordinates agree. -/
theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i <;> dsimp only
  · exact h0
  · exact h1

/-- Reconstructing a planar point from its two coordinates recovers the point. -/
theorem pt_eta (p : Plane) : pt (p 0) (p 1) = p :=
  plane_ext rfl rfl

@[simp]
theorem pt_add (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ + pt x₂ y₂ = pt (x₁ + x₂) (y₁ + y₂) :=
  plane_ext rfl rfl

@[simp]
theorem pt_sub (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ - pt x₂ y₂ = pt (x₁ - x₂) (y₁ - y₂) :=
  plane_ext rfl rfl

@[simp]
theorem pt_smul (c x y : ℝ) : c • pt x y = pt (c * x) (c * y) :=
  plane_ext rfl rfl

@[simp]
theorem pt_midpoint (x₁ y₁ x₂ y₂ : ℝ) :
    midpoint ℝ (pt x₁ y₁) (pt x₂ y₂) = pt ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) := by
  apply plane_ext
  · change ((⅟2 : ℝ) • (pt x₂ y₂ - pt x₁ y₁) + pt x₁ y₁) 0 = (x₁ + x₂) / 2
    simp only [pt_sub, pt_smul, pt_add, pt_x, invOf_eq_inv]
    ring
  · change ((⅟2 : ℝ) • (pt x₂ y₂ - pt x₁ y₁) + pt x₁ y₁) 1 = (y₁ + y₂) / 2
    simp only [pt_sub, pt_smul, pt_add, pt_y, invOf_eq_inv]
    ring

/-- The Euclidean distance in `Plane` equals the square root of the sum of squared coordinate
differences. -/
theorem dist_eq_sqrt (p q : Plane) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

@[simp]
theorem dist_pt_eq_sqrt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt x₁ y₁) (pt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_sqrt, pt_x, pt_x, pt_y, pt_y]

/-- The Manhattan ($l_1$) distance between two planar points. -/
def l1Dist (p q : Plane) : ℝ := |p 0 - q 0| + |p 1 - q 1|

theorem l1Dist_def (p q : Plane) : l1Dist p q = |p 0 - q 0| + |p 1 - q 1| := by rfl

@[simp]
theorem l1Dist_self (p : Plane) : l1Dist p p = 0 := by
  simp [l1Dist]

/-- Symmetry of the $l_1$ distance on `Plane`. -/
theorem l1Dist_comm (p q : Plane) : l1Dist p q = l1Dist q p := by
  simp only [l1Dist, abs_sub_comm]

/-- Nonnegativity of the $l_1$ distance on `Plane`. -/
theorem l1Dist_nonneg (p q : Plane) : 0 ≤ l1Dist p q :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Triangle inequality for the $l_1$ distance on `Plane`. -/
theorem l1Dist_triangle (p q r : Plane) : l1Dist p r ≤ l1Dist p q + l1Dist q r := by
  simp only [l1Dist]
  linarith [abs_sub_le (p 0) (q 0) (r 0), abs_sub_le (p 1) (q 1) (r 1)]

/-- The Chebyshev ($l_\infty$) distance between two planar points. -/
def linfDist (p q : Plane) : ℝ := max |p 0 - q 0| |p 1 - q 1|

theorem linfDist_def (p q : Plane) : linfDist p q = max |p 0 - q 0| |p 1 - q 1| := by rfl

@[simp]
theorem linfDist_self (p : Plane) : linfDist p p = 0 := by
  simp [linfDist]

/-- Symmetry of the $l_\infty$ distance on `Plane`. -/
theorem linfDist_comm (p q : Plane) : linfDist p q = linfDist q p := by
  simp only [linfDist, abs_sub_comm]

/-- Nonnegativity of the $l_\infty$ distance on `Plane`. -/
theorem linfDist_nonneg (p q : Plane) : 0 ≤ linfDist p q :=
  le_max_of_le_left (abs_nonneg _)

/-- Triangle inequality for the $l_\infty$ distance on `Plane`. -/
theorem linfDist_triangle (p q r : Plane) : linfDist p r ≤ linfDist p q + linfDist q r := by
  simp only [linfDist, max_le_iff]
  constructor
  · linarith [abs_sub_le (p 0) (q 0) (r 0), le_max_left |p 0 - q 0| |p 1 - q 1|,
      le_max_left |q 0 - r 0| |q 1 - r 1|]
  · linarith [abs_sub_le (p 1) (q 1) (r 1), le_max_right |p 0 - q 0| |p 1 - q 1|,
      le_max_right |q 0 - r 0| |q 1 - r 1|]

/-- The $l_\infty$ distance is bounded above by the Euclidean distance on `Plane`. -/
theorem linfDist_le_dist (p q : Plane) : linfDist p q ≤ dist p q := by
  rw [linfDist, dist_eq_sqrt, max_le_iff]
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p 1 - q 1)])
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p 0 - q 0)])

/-- The Euclidean distance is bounded above by the $l_1$ distance on `Plane`. -/
theorem dist_le_l1Dist (p q : Plane) : dist p q ≤ l1Dist p q := by
  rw [dist_eq_sqrt, l1Dist, Real.sqrt_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  have h0 : |p 0 - q 0| ^ 2 = (p 0 - q 0) ^ 2 := sq_abs _
  have h1 : |p 1 - q 1| ^ 2 = (p 1 - q 1) ^ 2 := sq_abs _
  have hprod : 0 ≤ |p 0 - q 0| * |p 1 - q 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith

/-! ### Index Constants and Binary Orientation Constraints -/

/-- Critical node index for the upper-left corner of a cell. -/
abbrev nodeUL : Fin 5 := 0

/-- Critical node index for the upper-right corner of a cell. -/
abbrev nodeUR : Fin 5 := 1

/-- Critical node index for the lower-right corner of a cell. -/
abbrev nodeLR : Fin 5 := 2

/-- Critical node index for the lower-left corner of a cell. -/
abbrev nodeLL : Fin 5 := 3

/-- Critical node index for the door (pick-up point) of a cell. -/
abbrev nodeDoor : Fin 5 := 4

/-- Orientation index placing the door at the midpoint of the bottom edge. -/
abbrev qBottom : Fin 4 := 0

/-- Orientation index placing the door at the midpoint of the right edge. -/
abbrev qRight : Fin 4 := 1

/-- Orientation index placing the door at the midpoint of the top edge. -/
abbrev qTop : Fin 4 := 2

/-- Orientation index placing the door at the midpoint of the left edge. -/
abbrev qLeft : Fin 4 := 3

/-- Boundary edge index for the right vertical edge connecting `nodeUR` and `nodeLR`. -/
abbrev edgeRight : Fin 4 := 0

/-- Boundary edge index for the bottom horizontal edge connecting `nodeLL` and `nodeLR`. -/
abbrev edgeBottom : Fin 4 := 1

/-- Boundary edge index for the left vertical edge connecting `nodeUL` and `nodeLL`. -/
abbrev edgeLeft : Fin 4 := 2

/-- Boundary edge index for the top horizontal edge connecting `nodeUL` and `nodeUR`. -/
abbrev edgeTop : Fin 4 := 3

/-- Predicate asserting that a real decision variable takes values in $\{0, 1\}$. -/
def IsBinaryVal (v : ℝ) : Prop := v = 0 ∨ v = 1

theorem isBinaryVal_def (v : ℝ) : IsBinaryVal v ↔ v = 0 ∨ v = 1 := Iff.rfl

@[simp, grind =]
theorem isBinaryVal_iff {v : ℝ} : IsBinaryVal v ↔ v = 0 ∨ v = 1 := Iff.rfl

@[simp high]
theorem isBinaryVal_zero : IsBinaryVal 0 := Or.inl rfl

@[simp high]
theorem isBinaryVal_one : IsBinaryVal 1 := Or.inr rfl

/-- A binary real value is nonnegative. -/
theorem IsBinaryVal.nonneg {v : ℝ} (h : IsBinaryVal v) : 0 ≤ v := by
  rcases h with rfl | rfl <;> norm_num

/-- A binary real value is at most `1`. -/
theorem IsBinaryVal.le_one {v : ℝ} (h : IsBinaryVal v) : v ≤ 1 := by
  rcases h with rfl | rfl <;> norm_num

/-- Complementing a binary real value in `1` preserves `IsBinaryVal`. -/
theorem IsBinaryVal.one_sub {v : ℝ} (h : IsBinaryVal v) : IsBinaryVal (1 - v) := by
  rcases h with rfl | rfl <;> norm_num [IsBinaryVal]

/-- Binary orientation constraints coupling the vertical-position flag `z` and the four-component
door-orientation indicator `lam`. -/
def IsCellOrientation (z : ℝ) (lam : Fin 4 → ℝ) : Prop :=
  IsBinaryVal z ∧ (∀ q, IsBinaryVal (lam q)) ∧
    z = lam qRight + lam qLeft ∧ 1 - z = lam qBottom + lam qTop

theorem isCellOrientation_def (z : ℝ) (lam : Fin 4 → ℝ) :
    IsCellOrientation z lam ↔
      IsBinaryVal z ∧ (∀ q, IsBinaryVal (lam q)) ∧
        z = lam qRight + lam qLeft ∧ 1 - z = lam qBottom + lam qTop :=
  Iff.rfl

@[simp, grind =]
theorem isCellOrientation_iff {z : ℝ} {lam : Fin 4 → ℝ} :
    IsCellOrientation z lam ↔
      IsBinaryVal z ∧ (∀ q, IsBinaryVal (lam q)) ∧
        z = lam qRight + lam qLeft ∧ 1 - z = lam qBottom + lam qTop :=
  Iff.rfl

/-- Canonical one-hot orientation vector for orientation index `q : Fin 4`. -/
def orientVec (q : Fin 4) : Fin 4 → ℝ := fun q' ↦ if q' = q then 1 else 0

/-- Vertical-orientation flag associated with orientation index `q : Fin 4`, equal to `1` when
the door lies on the right or left edge and `0` when it lies on the bottom or top edge. -/
def orientVertFlag (q : Fin 4) : ℝ := if q = qRight ∨ q = qLeft then 1 else 0

/-- Every canonical orientation `(orientVertFlag q, orientVec q)` satisfies `IsCellOrientation`. -/
theorem isCellOrientation_orientVec (q : Fin 4) :
    IsCellOrientation (orientVertFlag q) (orientVec q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases q <;> simp [orientVertFlag, qRight, qLeft]
  · intro q'
    by_cases h : q' = q <;> simp [orientVec, h]
  · fin_cases q <;> simp [orientVertFlag, orientVec, qRight, qLeft]
  · fin_cases q <;> simp [orientVertFlag, orientVec, qRight, qLeft, qBottom, qTop]

/-- Under `IsCellOrientation`, the four components of `lam` sum to `1`. -/
theorem IsCellOrientation.sum_lam_eq_one {z : ℝ} {lam : Fin 4 → ℝ}
    (h : IsCellOrientation z lam) : ∑ q : Fin 4, lam q = 1 := by
  rcases h with ⟨-, -, hz, h1z⟩
  rw [Fin.sum_univ_four]
  change lam qBottom + lam qRight + lam qTop + lam qLeft = 1
  linarith

private lemma orientVec_injective {q₁ q₂ : Fin 4} (h : orientVec q₁ = orientVec q₂) :
    q₁ = q₂ := by
  by_contra hne
  have hq := congr_fun h q₁
  simp [orientVec, hne] at hq

/-- Every valid cell orientation `(z, lam)` arises from a unique orientation index `q : Fin 4`. -/
theorem IsCellOrientation.existsUnique_orientVec {z : ℝ} {lam : Fin 4 → ℝ}
    (h : IsCellOrientation z lam) :
    ∃! q : Fin 4, lam = orientVec q ∧ z = orientVertFlag q := by
  have hsum : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
    simpa [Fin.sum_univ_four] using h.sum_lam_eq_one
  rcases h with ⟨-, hlam, hzv, -⟩
  have hex : ∃ q : Fin 4, lam = orientVec q ∧ z = orientVertFlag q := by
    have h0 : lam 0 = 0 ∨ lam 0 = 1 := hlam 0
    have h1 : lam 1 = 0 ∨ lam 1 = 1 := hlam 1
    have h2 : lam 2 = 0 ∨ lam 2 = 1 := hlam 2
    have h3 : lam 3 = 0 ∨ lam 3 = 1 := hlam 3
    change z = lam 1 + lam 3 at hzv
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    any_goals linarith
    · refine ⟨3, ?_, by simp [orientVertFlag, qRight, qLeft]; linarith⟩
      ext q'; fin_cases q' <;> simp [orientVec, h0, h1, h2, h3]
    · refine ⟨2, ?_, by simp [orientVertFlag, qRight, qLeft]; linarith⟩
      ext q'; fin_cases q' <;> simp [orientVec, h0, h1, h2, h3]
    · refine ⟨1, ?_, by simp [orientVertFlag, qRight, qLeft]; linarith⟩
      ext q'; fin_cases q' <;> simp [orientVec, h0, h1, h2, h3]
    · refine ⟨0, ?_, by simp [orientVertFlag, qRight, qLeft]; linarith⟩
      ext q'; fin_cases q' <;> simp [orientVec, h0, h1, h2, h3]
  obtain ⟨q, hq⟩ := hex
  exact ⟨q, hq, fun q' hq' ↦ orientVec_injective (hq'.1.symm.trans hq.1)⟩

/-- Under `IsCellOrientation`, `lam q = 1` characterizes the active orientation `(lam, z)`. -/
theorem IsCellOrientation.lam_eq_one_iff {z : ℝ} {lam : Fin 4 → ℝ}
    (h : IsCellOrientation z lam) (q : Fin 4) :
    lam q = 1 ↔ lam = orientVec q ∧ z = orientVertFlag q := by
  obtain ⟨q₀, ⟨rfl, rfl⟩, _⟩ := h.existsUnique_orientVec
  constructor
  · intro hq
    have hqq₀ : q = q₀ := by
      by_contra hne
      simp [orientVec, hne] at hq
    subst hqq₀
    exact ⟨rfl, rfl⟩
  · rintro ⟨hq, -⟩
    have hqq := congr_fun hq q
    simpa [orientVec] using hqq.symm

/-! ### Placed Rectangular Cell, Regions, and Lebesgue Volume -/

/-- Pure real placement data of a rotatable axis-aligned rectangular cell in the plane. -/
@[ext]
structure PlacedCell where
  /-- Length of the vertical edge in the default horizontal orientation. -/
  s : ℝ
  /-- Length of the horizontal edge in the default horizontal orientation. -/
  t : ℝ
  /-- Horizontal coordinate of the cell center. -/
  a : ℝ
  /-- Vertical coordinate of the cell center. -/
  b : ℝ
  /-- Binary indicator equal to `1` in vertical position and `0` in horizontal position. -/
  z : ℝ
  /-- Four-component binary vector selecting the edge midpoint carrying the cell door. -/
  lam : Fin 4 → ℝ

instance : Inhabited PlacedCell :=
  ⟨{ s := 1, t := 1, a := 0, b := 0, z := 0, lam := orientVec qBottom }⟩

/-- Well-formedness predicate requiring positive side lengths `s, t > 0` and valid binary
orientation constraints `(z, lam)`. -/
def PlacedCell.IsWellFormed (c : PlacedCell) : Prop :=
  0 < c.s ∧ 0 < c.t ∧ IsCellOrientation c.z c.lam

theorem PlacedCell.isWellFormed_def (c : PlacedCell) :
    c.IsWellFormed ↔ 0 < c.s ∧ 0 < c.t ∧ IsCellOrientation c.z c.lam :=
  Iff.rfl

@[simp, grind =]
theorem PlacedCell.isWellFormed_iff {c : PlacedCell} :
    c.IsWellFormed ↔ 0 < c.s ∧ 0 < c.t ∧ IsCellOrientation c.z c.lam :=
  Iff.rfl

/-- Center point `(a, b)` of a placed cell in `Plane`. -/
noncomputable def PlacedCell.center (c : PlacedCell) : Plane := pt c.a c.b

/-- Horizontal span of a placed cell, equal to `t` when `z = 0` and `s` when `z = 1`. -/
def PlacedCell.width (c : PlacedCell) : ℝ := (1 - c.z) * c.t + c.z * c.s

/-- Vertical span of a placed cell, equal to `s` when `z = 0` and `t` when `z = 1`. -/
def PlacedCell.height (c : PlacedCell) : ℝ := (1 - c.z) * c.s + c.z * c.t

/-- Left horizontal coordinate of a placed cell. -/
noncomputable def PlacedCell.xMin (c : PlacedCell) : ℝ := c.a - c.width / 2

/-- Right horizontal coordinate of a placed cell. -/
noncomputable def PlacedCell.xMax (c : PlacedCell) : ℝ := c.a + c.width / 2

/-- Bottom vertical coordinate of a placed cell. -/
noncomputable def PlacedCell.yMin (c : PlacedCell) : ℝ := c.b - c.height / 2

/-- Top vertical coordinate of a placed cell. -/
noncomputable def PlacedCell.yMax (c : PlacedCell) : ℝ := c.b + c.height / 2

/-- Closed axis-aligned rectangular region occupied by a placed cell. -/
def PlacedCell.closedRect (c : PlacedCell) : Set Plane :=
  {p : Plane | (c.xMin ≤ p 0 ∧ p 0 ≤ c.xMax) ∧ (c.yMin ≤ p 1 ∧ p 1 ≤ c.yMax)}

/-- Open axis-aligned rectangular interior of a placed cell. -/
def PlacedCell.openRect (c : PlacedCell) : Set Plane :=
  {p : Plane | (c.xMin < p 0 ∧ p 0 < c.xMax) ∧ (c.yMin < p 1 ∧ p 1 < c.yMax)}

@[simp, grind =]
theorem PlacedCell.mem_closedRect_iff {c : PlacedCell} {p : Plane} :
    p ∈ c.closedRect ↔ (c.xMin ≤ p 0 ∧ p 0 ≤ c.xMax) ∧ (c.yMin ≤ p 1 ∧ p 1 ≤ c.yMax) :=
  Iff.rfl

@[simp, grind =]
theorem PlacedCell.mem_openRect_iff {c : PlacedCell} {p : Plane} :
    p ∈ c.openRect ↔ (c.xMin < p 0 ∧ p 0 < c.xMax) ∧ (c.yMin < p 1 ∧ p 1 < c.yMax) :=
  Iff.rfl

/-- The open rectangle of any placed cell is contained in its closed rectangle. -/
theorem PlacedCell.openRect_subset_closedRect (c : PlacedCell) :
    c.openRect ⊆ c.closedRect := fun _ hp ↦
  ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩

/-- A well-formed cell has positive horizontal width. -/
theorem PlacedCell.IsWellFormed.width_pos {c : PlacedCell} (hc : c.IsWellFormed) :
    0 < c.width := by
  rcases hc with ⟨hs, ht, hzc, -⟩
  rcases hzc with hz | hz <;> simp [PlacedCell.width, hz, hs, ht]

/-- A well-formed cell has positive vertical height. -/
theorem PlacedCell.IsWellFormed.height_pos {c : PlacedCell} (hc : c.IsWellFormed) :
    0 < c.height := by
  rcases hc with ⟨hs, ht, hzc, -⟩
  rcases hzc with hz | hz <;> simp [PlacedCell.height, hz, hs, ht]

/-- For a well-formed cell, `xMin < xMax`. -/
theorem PlacedCell.IsWellFormed.xMin_lt_xMax {c : PlacedCell} (hc : c.IsWellFormed) :
    c.xMin < c.xMax := by
  have hw := hc.width_pos
  simp only [PlacedCell.xMin, PlacedCell.xMax]
  linarith

/-- For a well-formed cell, `yMin < yMax`. -/
theorem PlacedCell.IsWellFormed.yMin_lt_yMax {c : PlacedCell} (hc : c.IsWellFormed) :
    c.yMin < c.yMax := by
  have hh := hc.height_pos
  simp only [PlacedCell.yMin, PlacedCell.yMax]
  linarith

/-- Rotation preserves area: for a well-formed cell, `width * height = s * t`. -/
theorem PlacedCell.IsWellFormed.width_mul_height {c : PlacedCell} (hc : c.IsWellFormed) :
    c.width * c.height = c.s * c.t := by
  rcases hc.2.2.1 with hz | hz <;> simp [PlacedCell.width, PlacedCell.height, hz, mul_comm]

/-- The center of a well-formed cell lies in its open interior `openRect`. -/
theorem PlacedCell.IsWellFormed.center_mem_openRect {c : PlacedCell} (hc : c.IsWellFormed) :
    c.center ∈ c.openRect := by
  have hw := hc.width_pos
  have hh := hc.height_pos
  simp only [PlacedCell.mem_openRect_iff, PlacedCell.center, pt_x, pt_y,
    PlacedCell.xMin, PlacedCell.xMax, PlacedCell.yMin, PlacedCell.yMax]
  constructor <;> constructor <;> linarith

private lemma closedRect_eq_preimage_pi (c : PlacedCell) :
    c.closedRect = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
      Set.univ.pi ![Set.Icc c.xMin c.xMax, Set.Icc c.yMin c.yMax] := by
  ext p
  simp [PlacedCell.closedRect, Fin.forall_fin_two, Set.mem_Icc]

private lemma openRect_eq_preimage_pi (c : PlacedCell) :
    c.openRect = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
      Set.univ.pi ![Set.Ioo c.xMin c.xMax, Set.Ioo c.yMin c.yMax] := by
  ext p
  simp [PlacedCell.openRect, Fin.forall_fin_two, Set.mem_Ioo]

/-- The open rectangle of a placed cell is an open set in `Plane`. -/
theorem PlacedCell.isOpen_openRect (c : PlacedCell) : IsOpen c.openRect := by
  rw [openRect_eq_preimage_pi]
  refine (isOpen_set_pi Set.finite_univ ?_).preimage (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)
  intro i _
  fin_cases i <;> exact isOpen_Ioo

/-- The closed rectangle of a placed cell is a closed set in `Plane`. -/
theorem PlacedCell.isClosed_closedRect (c : PlacedCell) : IsClosed c.closedRect := by
  rw [closedRect_eq_preimage_pi]
  refine (isClosed_set_pi ?_).preimage (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)
  intro i _
  fin_cases i <;> exact isClosed_Icc

/-- The closed rectangle of a placed cell is convex. -/
theorem PlacedCell.convex_closedRect (c : PlacedCell) : Convex ℝ c.closedRect := by
  intro p hp q hq u v hu hv huv
  simp only [PlacedCell.mem_closedRect_iff] at hp hq ⊢
  have hx : (u • p + v • q) 0 = u * p 0 + v * q 0 := rfl
  have hy : (u • p + v • q) 1 = u * p 1 + v * q 1 := rfl
  rw [hx, hy]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc c.xMin = (u + v) * c.xMin := by rw [huv, one_mul]
      _ ≤ u * p 0 + v * q 0 := by nlinarith [hp.1.1, hq.1.1]
  · calc u * p 0 + v * q 0 ≤ (u + v) * c.xMax := by nlinarith [hp.1.2, hq.1.2]
      _ = c.xMax := by rw [huv, one_mul]
  · calc c.yMin = (u + v) * c.yMin := by rw [huv, one_mul]
      _ ≤ u * p 1 + v * q 1 := by nlinarith [hp.2.1, hq.2.1]
  · calc u * p 1 + v * q 1 ≤ (u + v) * c.yMax := by nlinarith [hp.2.2, hq.2.2]
      _ = c.yMax := by rw [huv, one_mul]

private lemma convex_combo_lt {lo hi px qx u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hp : lo < px ∧ px < hi) (hq : lo < qx ∧ qx < hi) :
    lo < u * px + v * qx ∧ u * px + v * qx < hi := by
  have hpos : 0 < u ∨ 0 < v := by
    by_contra h; push Not at h; linarith
  constructor
  · rcases hpos with hu' | hv' <;>
      calc lo = (u + v) * lo := by rw [huv, one_mul]
        _ < u * px + v * qx := by nlinarith [hp.1, hq.1]
  · rcases hpos with hu' | hv' <;>
      calc u * px + v * qx < (u + v) * hi := by nlinarith [hp.2, hq.2]
        _ = hi := by rw [huv, one_mul]

/-- The open rectangle of a placed cell is convex. -/
theorem PlacedCell.convex_openRect (c : PlacedCell) : Convex ℝ c.openRect := by
  intro p hp q hq u v hu hv huv
  simp only [PlacedCell.mem_openRect_iff] at hp hq ⊢
  have hx : (u • p + v • q) 0 = u * p 0 + v * q 0 := rfl
  have hy : (u • p + v • q) 1 = u * p 1 + v * q 1 := rfl
  rw [hx, hy]
  exact ⟨convex_combo_lt hu hv huv hp.1 hq.1, convex_combo_lt hu hv huv hp.2 hq.2⟩

/-- The closed rectangle of a placed cell is compact in `Plane`. -/
theorem PlacedCell.isCompact_closedRect (c : PlacedCell) : IsCompact c.closedRect := by
  have heq : c.closedRect = (@WithLp.toLp 2 (Fin 2 → ℝ)) ''
      Set.univ.pi ![Set.Icc c.xMin c.xMax, Set.Icc c.yMin c.yMax] := by
    ext p
    constructor
    · intro hp
      refine ⟨p.ofLp, ?_, rfl⟩
      simpa [closedRect_eq_preimage_pi] using hp
    · rintro ⟨f, hf, rfl⟩
      simpa [closedRect_eq_preimage_pi] using hf
  rw [heq]
  refine (isCompact_univ_pi ?_).image (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ)
  intro i
  fin_cases i <;> exact isCompact_Icc

/-- The closed rectangle of a placed cell is Lebesgue/Borel measurable. -/
theorem PlacedCell.measurableSet_closedRect (c : PlacedCell) : MeasurableSet c.closedRect :=
  c.isClosed_closedRect.measurableSet

/-- The open rectangle of a placed cell is Lebesgue/Borel measurable. -/
theorem PlacedCell.measurableSet_openRect (c : PlacedCell) : MeasurableSet c.openRect :=
  c.isOpen_openRect.measurableSet

private lemma abs_sub_clamp_le {lo hi δ u : ℝ} (hlo : lo ≤ u) (hhi : u ≤ hi) (hδ : 0 ≤ δ) :
    |u - max (lo + δ) (min (hi - δ) u)| ≤ δ := by
  rw [abs_le]
  rcases le_total (hi - δ) u with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (lo + δ) (hi - δ) with h2 | h2
    · rw [max_eq_right h2]; constructor <;> linarith
    · rw [max_eq_left h2]; constructor <;> linarith
  · rw [min_eq_right h1]
    rcases le_total (lo + δ) u with h2 | h2
    · rw [max_eq_right h2]; constructor <;> linarith
    · rw [max_eq_left h2]; constructor <;> linarith

/-- For a well-formed cell, the closure of `openRect` equals `closedRect`. -/
theorem PlacedCell.IsWellFormed.closure_openRect {c : PlacedCell} (hc : c.IsWellFormed) :
    closure c.openRect = c.closedRect := by
  apply Set.Subset.antisymm
  · exact closure_minimal c.openRect_subset_closedRect c.isClosed_closedRect
  · intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hxlt := hc.xMin_lt_xMax
    have hylt := hc.yMin_lt_yMax
    let δx := min ((c.xMax - c.xMin) / 4) (ε / 4)
    let δy := min ((c.yMax - c.yMin) / 4) (ε / 4)
    have hδx : 0 < δx := lt_min (by linarith) (by linarith)
    have hδy : 0 < δy := lt_min (by linarith) (by linarith)
    have hδx_span : δx ≤ (c.xMax - c.xMin) / 4 := min_le_left _ _
    have hδy_span : δy ≤ (c.yMax - c.yMin) / 4 := min_le_left _ _
    let qx := max (c.xMin + δx) (min (c.xMax - δx) (p 0))
    let qy := max (c.yMin + δy) (min (c.yMax - δy) (p 1))
    refine ⟨pt qx qy, ?_, ?_⟩
    · simp only [PlacedCell.mem_openRect_iff, pt_x, pt_y]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    · calc dist p (pt qx qy) ≤ l1Dist p (pt qx qy) := dist_le_l1Dist _ _
        _ = |p 0 - qx| + |p 1 - qy| := by simp [l1Dist]
        _ ≤ δx + δy := add_le_add (abs_sub_clamp_le hp.1.1 hp.1.2 hδx.le)
            (abs_sub_clamp_le hp.2.1 hp.2.2 hδy.le)
        _ < ε := by
          have : δx ≤ ε / 4 := min_le_right _ _
          have : δy ≤ ε / 4 := min_le_right _ _
          linarith

/-- For a well-formed cell, the topological interior of `closedRect` equals `openRect`. -/
theorem PlacedCell.IsWellFormed.interior_closedRect {c : PlacedCell} (hc : c.IsWellFormed) :
    interior c.closedRect = c.openRect := by
  rw [← hc.closure_openRect]
  have hne : (interior c.openRect).Nonempty := by
    rw [c.isOpen_openRect.interior_eq]
    exact ⟨c.center, hc.center_mem_openRect⟩
  rw [(c.convex_openRect).interior_closure_eq_interior_of_nonempty_interior hne,
    c.isOpen_openRect.interior_eq]

/-- The 2D Lebesgue volume of `closedRect` for a well-formed cell equals
`ENNReal.ofReal (s * t)`. -/
theorem PlacedCell.IsWellFormed.volume_closedRect {c : PlacedCell} (hc : c.IsWellFormed) :
    MeasureTheory.volume c.closedRect = ENNReal.ofReal (c.s * c.t) := by
  let S : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Icc c.xMin c.xMax, Set.Icc c.yMin c.yMax]
  have hS : MeasurableSet S :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
  rw [closedRect_eq_preimage_pi,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hS.nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.volume_Icc]
  have hw : c.xMax - c.xMin = c.width := by simp [PlacedCell.xMax, PlacedCell.xMin]
  have hh : c.yMax - c.yMin = c.height := by simp [PlacedCell.yMax, PlacedCell.yMin]
  rw [hw, hh, ← ENNReal.ofReal_mul hc.width_pos.le, hc.width_mul_height]

/-- The 2D Lebesgue volume of `openRect` for a well-formed cell equals
`ENNReal.ofReal (s * t)`. -/
theorem PlacedCell.IsWellFormed.volume_openRect {c : PlacedCell} (hc : c.IsWellFormed) :
    MeasureTheory.volume c.openRect = ENNReal.ofReal (c.s * c.t) := by
  let S : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ioo c.xMin c.xMax, Set.Ioo c.yMin c.yMax]
  have hS : MeasurableSet S :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo
  rw [openRect_eq_preimage_pi,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hS.nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.volume_Ioo]
  have hw : c.xMax - c.xMin = c.width := by simp [PlacedCell.xMax, PlacedCell.xMin]
  have hh : c.yMax - c.yMin = c.height := by simp [PlacedCell.yMax, PlacedCell.yMin]
  rw [hw, hh, ← ENNReal.ofReal_mul hc.width_pos.le, hc.width_mul_height]

/-- The real-valued 2D Lebesgue measure of `closedRect` for a well-formed cell equals `s * t`. -/
theorem PlacedCell.IsWellFormed.measureReal_closedRect {c : PlacedCell} (hc : c.IsWellFormed) :
    MeasureTheory.volume.real c.closedRect = c.s * c.t := by
  rw [MeasureTheory.Measure.real, hc.volume_closedRect,
    ENNReal.toReal_ofReal (mul_nonneg hc.1.le hc.2.1.le)]

/-- The boundary `closedRect \ openRect` of a well-formed cell has 2D Lebesgue measure zero. -/
theorem PlacedCell.IsWellFormed.volume_diff_openRect_eq_zero {c : PlacedCell}
    (hc : c.IsWellFormed) : MeasureTheory.volume (c.closedRect \ c.openRect) = 0 := by
  rw [MeasureTheory.measure_sdiff c.openRect_subset_closedRect
      c.measurableSet_openRect.nullMeasurableSet
      (by rw [hc.volume_openRect]; exact ENNReal.ofReal_ne_top),
    hc.volume_closedRect, hc.volume_openRect, tsub_self]

/-! ### Critical Nodes, Convex Hull, and Intra-Cell Distances -/

/-- Horizontal coordinate of critical node `k : Fin 5` of a placed cell. -/
noncomputable def PlacedCell.nodeX (c : PlacedCell) : Fin 5 → ℝ
  | 0 => c.a - (1 - c.z) / 2 * c.t - c.z / 2 * c.s
  | 1 => c.a + (1 - c.z) / 2 * c.t + c.z / 2 * c.s
  | 2 => c.a + (1 - c.z) / 2 * c.t + c.z / 2 * c.s
  | 3 => c.a - (1 - c.z) / 2 * c.t - c.z / 2 * c.s
  | 4 => c.a + (c.lam qRight - c.lam qLeft) * (c.s / 2)

/-- Vertical coordinate of critical node `k : Fin 5` of a placed cell. -/
noncomputable def PlacedCell.nodeY (c : PlacedCell) : Fin 5 → ℝ
  | 0 => c.b + (1 - c.z) / 2 * c.s + c.z / 2 * c.t
  | 1 => c.b + (1 - c.z) / 2 * c.s + c.z / 2 * c.t
  | 2 => c.b - (1 - c.z) / 2 * c.s - c.z / 2 * c.t
  | 3 => c.b - (1 - c.z) / 2 * c.s - c.z / 2 * c.t
  | 4 => c.b + (c.lam qTop - c.lam qBottom) * (c.s / 2)

/-- Critical node `k : Fin 5` of a placed cell as a point in `Plane`. -/
noncomputable def PlacedCell.node (c : PlacedCell) (k : Fin 5) : Plane :=
  pt (c.nodeX k) (c.nodeY k)

/-- Door (pick-up point) of a placed cell, corresponding to `nodeDoor = 4`. -/
noncomputable abbrev PlacedCell.door (c : PlacedCell) : Plane := c.node nodeDoor

private lemma node_zero_eq_pt (c : PlacedCell) : c.node nodeUL = pt c.xMin c.yMax := by
  apply plane_ext
  · simp [PlacedCell.node, PlacedCell.nodeX, PlacedCell.xMin, PlacedCell.width]; ring
  · simp [PlacedCell.node, PlacedCell.nodeY, PlacedCell.yMax, PlacedCell.height]; ring

private lemma node_one_eq_pt (c : PlacedCell) : c.node nodeUR = pt c.xMax c.yMax := by
  apply plane_ext
  · simp [PlacedCell.node, PlacedCell.nodeX, PlacedCell.xMax, PlacedCell.width]; ring
  · simp [PlacedCell.node, PlacedCell.nodeY, PlacedCell.yMax, PlacedCell.height]; ring

private lemma node_two_eq_pt (c : PlacedCell) : c.node nodeLR = pt c.xMax c.yMin := by
  apply plane_ext
  · simp [PlacedCell.node, PlacedCell.nodeX, PlacedCell.xMax, PlacedCell.width]; ring
  · simp [PlacedCell.node, PlacedCell.nodeY, PlacedCell.yMin, PlacedCell.height]; ring

private lemma node_three_eq_pt (c : PlacedCell) : c.node nodeLL = pt c.xMin c.yMin := by
  apply plane_ext
  · simp [PlacedCell.node, PlacedCell.nodeX, PlacedCell.xMin, PlacedCell.width]; ring
  · simp [PlacedCell.node, PlacedCell.nodeY, PlacedCell.yMin, PlacedCell.height]; ring

/-- Every critical node (corners and door) of a well-formed cell belongs to `closedRect`. -/
theorem PlacedCell.IsWellFormed.node_mem_closedRect {c : PlacedCell} (hc : c.IsWellFormed)
    (k : Fin 5) : c.node k ∈ c.closedRect := by
  have hx := hc.xMin_lt_xMax.le
  have hy := hc.yMin_lt_yMax.le
  fin_cases k
  · change c.node nodeUL ∈ c.closedRect; rw [node_zero_eq_pt]; simp [hx, hy]
  · change c.node nodeUR ∈ c.closedRect; rw [node_one_eq_pt]; simp [hx, hy]
  · change c.node nodeLR ∈ c.closedRect; rw [node_two_eq_pt]; simp [hx, hy]
  · change c.node nodeLL ∈ c.closedRect; rw [node_three_eq_pt]; simp [hx, hy]
  · obtain ⟨q, ⟨hlam, hz⟩, -⟩ := hc.2.2.existsUnique_orientVec
    rcases hc with ⟨hs, ht, -⟩
    change pt (c.nodeX nodeDoor) (c.nodeY nodeDoor) ∈ c.closedRect
    simp only [PlacedCell.mem_closedRect_iff, pt_x, pt_y, PlacedCell.nodeX, PlacedCell.nodeY,
      PlacedCell.xMin, PlacedCell.xMax, PlacedCell.yMin, PlacedCell.yMax, PlacedCell.width,
      PlacedCell.height, hlam, hz]
    fin_cases q <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [orientVec, orientVertFlag, qBottom, qRight, qTop, qLeft] <;>
      linarith

/-- No critical node of a well-formed cell lies in the open interior `openRect`. -/
theorem PlacedCell.IsWellFormed.node_notMem_openRect {c : PlacedCell} (hc : c.IsWellFormed)
    (k : Fin 5) : c.node k ∉ c.openRect := by
  fin_cases k
  · change c.node nodeUL ∉ c.openRect; rw [node_zero_eq_pt]; simp
  · change c.node nodeUR ∉ c.openRect; rw [node_one_eq_pt]; simp
  · change c.node nodeLR ∉ c.openRect; rw [node_two_eq_pt]; simp
  · change c.node nodeLL ∉ c.openRect; rw [node_three_eq_pt]; simp
  · obtain ⟨q, ⟨hlam, hz⟩, -⟩ := hc.2.2.existsUnique_orientVec
    change pt (c.nodeX nodeDoor) (c.nodeY nodeDoor) ∉ c.openRect
    simp only [PlacedCell.mem_openRect_iff, pt_x, pt_y, PlacedCell.nodeX, PlacedCell.nodeY,
      PlacedCell.xMin, PlacedCell.xMax, PlacedCell.yMin, PlacedCell.yMax, PlacedCell.width,
      PlacedCell.height, hlam, hz]
    fin_cases q <;> simp [orientVec, orientVertFlag, qBottom, qRight, qTop, qLeft]

/-- The convex hull of the four corner nodes of a well-formed cell equals `closedRect`. -/
theorem PlacedCell.IsWellFormed.convexHull_corners {c : PlacedCell} (hc : c.IsWellFormed) :
    convexHull ℝ (Set.range (fun q : Fin 4 ↦ c.node q.castSucc)) = c.closedRect := by
  let S : Set Plane := Set.range (fun q : Fin 4 ↦ c.node q.castSucc)
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ c.convex_closedRect
    rintro _ ⟨q, rfl⟩
    exact hc.node_mem_closedRect q.castSucc
  · intro p hp
    have hxpos : 0 < c.xMax - c.xMin := sub_pos.mpr hc.xMin_lt_xMax
    have hypos : 0 < c.yMax - c.yMin := sub_pos.mpr hc.yMin_lt_yMax
    let tx := (p 0 - c.xMin) / (c.xMax - c.xMin)
    let ty := (p 1 - c.yMin) / (c.yMax - c.yMin)
    have htx0 : 0 ≤ tx := div_nonneg (sub_nonneg.mpr hp.1.1) hxpos.le
    have htx1 : 0 ≤ 1 - tx := by
      have : tx ≤ 1 := (div_le_one hxpos).mpr (by linarith [hp.1.2])
      linarith
    have hty0 : 0 ≤ ty := div_nonneg (sub_nonneg.mpr hp.2.1) hypos.le
    have hty1 : 0 ≤ 1 - ty := by
      have : ty ≤ 1 := (div_le_one hypos).mpr (by linarith [hp.2.2])
      linarith
    have hUL : c.node nodeUL ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨0, rfl⟩
    have hUR : c.node nodeUR ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨1, rfl⟩
    have hLR : c.node nodeLR ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨2, rfl⟩
    have hLL : c.node nodeLL ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨3, rfl⟩
    have hTop : pt (p 0) c.yMax ∈ convexHull ℝ S := by
      have hcomb := (convex_convexHull ℝ S) hUL hUR htx1 htx0 (sub_add_cancel 1 tx)
      have heq : (1 - tx) • c.node nodeUL + tx • c.node nodeUR = pt (p 0) c.yMax := by
        rw [node_zero_eq_pt, node_one_eq_pt, pt_smul, pt_smul, pt_add]
        apply plane_ext <;> simp only [pt_x, pt_y, tx]
        · field_simp [hxpos.ne']; ring
        · ring
      rwa [heq] at hcomb
    have hBot : pt (p 0) c.yMin ∈ convexHull ℝ S := by
      have hcomb := (convex_convexHull ℝ S) hLL hLR htx1 htx0 (sub_add_cancel 1 tx)
      have heq : (1 - tx) • c.node nodeLL + tx • c.node nodeLR = pt (p 0) c.yMin := by
        rw [node_three_eq_pt, node_two_eq_pt, pt_smul, pt_smul, pt_add]
        apply plane_ext <;> simp only [pt_x, pt_y, tx]
        · field_simp [hxpos.ne']; ring
        · ring
      rwa [heq] at hcomb
    have hMid := (convex_convexHull ℝ S) hBot hTop hty1 hty0 (sub_add_cancel 1 ty)
    have heq : (1 - ty) • pt (p 0) c.yMin + ty • pt (p 0) c.yMax = p := by
      rw [pt_smul, pt_smul, pt_add]
      apply plane_ext <;> simp only [pt_x, pt_y, ty]
      · ring
      · field_simp [hypos.ne']; ring
    rwa [heq] at hMid

/-- When `c.lam qBottom = 1`, the door is the midpoint of `nodeLR` and `nodeLL`. -/
theorem PlacedCell.IsWellFormed.door_eq_midpoint_qBottom {c : PlacedCell} (hc : c.IsWellFormed)
    (hq : c.lam qBottom = 1) : c.door = midpoint ℝ (c.node nodeLR) (c.node nodeLL) := by
  obtain ⟨hlam, hz⟩ := (hc.2.2.lam_eq_one_iff qBottom).mp hq
  rw [node_two_eq_pt, node_three_eq_pt, pt_midpoint]
  apply plane_ext <;>
    simp [PlacedCell.door, PlacedCell.node, PlacedCell.nodeX, PlacedCell.nodeY,
      PlacedCell.xMin, PlacedCell.xMax, PlacedCell.yMin, PlacedCell.width, PlacedCell.height,
      hlam, hz, orientVec, orientVertFlag, qBottom, qRight, qTop, qLeft];
    ring

/-- When `c.lam qRight = 1`, the door is the midpoint of `nodeUR` and `nodeLR`. -/
theorem PlacedCell.IsWellFormed.door_eq_midpoint_qRight {c : PlacedCell} (hc : c.IsWellFormed)
    (hq : c.lam qRight = 1) : c.door = midpoint ℝ (c.node nodeUR) (c.node nodeLR) := by
  obtain ⟨hlam, hz⟩ := (hc.2.2.lam_eq_one_iff qRight).mp hq
  rw [node_one_eq_pt, node_two_eq_pt, pt_midpoint]
  apply plane_ext <;>
    simp [PlacedCell.door, PlacedCell.node, PlacedCell.nodeX, PlacedCell.nodeY,
      PlacedCell.xMax, PlacedCell.yMin, PlacedCell.yMax, PlacedCell.width, PlacedCell.height,
      hlam, hz, orientVec, orientVertFlag, qBottom, qRight, qTop, qLeft]

/-- When `c.lam qTop = 1`, the door is the midpoint of `nodeUL` and `nodeUR`. -/
theorem PlacedCell.IsWellFormed.door_eq_midpoint_qTop {c : PlacedCell} (hc : c.IsWellFormed)
    (hq : c.lam qTop = 1) : c.door = midpoint ℝ (c.node nodeUL) (c.node nodeUR) := by
  obtain ⟨hlam, hz⟩ := (hc.2.2.lam_eq_one_iff qTop).mp hq
  rw [node_zero_eq_pt, node_one_eq_pt, pt_midpoint]
  apply plane_ext <;>
    simp [PlacedCell.door, PlacedCell.node, PlacedCell.nodeX, PlacedCell.nodeY,
      PlacedCell.xMin, PlacedCell.xMax, PlacedCell.yMax, PlacedCell.width, PlacedCell.height,
      hlam, hz, orientVec, orientVertFlag, qBottom, qRight, qTop, qLeft]

/-- When `c.lam qLeft = 1`, the door is the midpoint of `nodeUL` and `nodeLL`. -/
theorem PlacedCell.IsWellFormed.door_eq_midpoint_qLeft {c : PlacedCell} (hc : c.IsWellFormed)
    (hq : c.lam qLeft = 1) : c.door = midpoint ℝ (c.node nodeUL) (c.node nodeLL) := by
  obtain ⟨hlam, hz⟩ := (hc.2.2.lam_eq_one_iff qLeft).mp hq
  rw [node_zero_eq_pt, node_three_eq_pt, pt_midpoint]
  apply plane_ext
  · simp [PlacedCell.door, PlacedCell.node, PlacedCell.nodeX, PlacedCell.xMin, PlacedCell.width,
      hlam, hz, orientVec, orientVertFlag, qRight, qLeft]; ring
  · simp [PlacedCell.door, PlacedCell.node, PlacedCell.nodeY, PlacedCell.yMin, PlacedCell.yMax,
      PlacedCell.height, hlam, hz, orientVec, orientVertFlag, qBottom, qTop, qLeft]

private lemma dist_pt_eq_of_sq {x₁ y₁ x₂ y₂ d : ℝ} (hd : 0 ≤ d)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2) :
    dist (pt x₁ y₁) (pt x₂ y₂) = d := by
  rw [dist_pt_eq_sqrt, hsq, Real.sqrt_sq hd]

/-- Euclidean length of the top horizontal edge connecting `nodeUL` and `nodeUR`. -/
theorem PlacedCell.IsWellFormed.dist_nodeUL_nodeUR {c : PlacedCell} (hc : c.IsWellFormed) :
    dist (c.node nodeUL) (c.node nodeUR) = c.z * c.s + (1 - c.z) * c.t := by
  rw [node_zero_eq_pt, node_one_eq_pt]
  have hw : c.width = c.z * c.s + (1 - c.z) * c.t := by simp [PlacedCell.width]; ring
  refine dist_pt_eq_of_sq (by linarith [hc.width_pos]) ?_
  simp [PlacedCell.xMin, PlacedCell.xMax, PlacedCell.width]; ring

/-- Euclidean length of the bottom horizontal edge connecting `nodeLR` and `nodeLL`. -/
theorem PlacedCell.IsWellFormed.dist_nodeLR_nodeLL {c : PlacedCell} (hc : c.IsWellFormed) :
    dist (c.node nodeLR) (c.node nodeLL) = c.z * c.s + (1 - c.z) * c.t := by
  rw [node_two_eq_pt, node_three_eq_pt]
  have hw : c.width = c.z * c.s + (1 - c.z) * c.t := by simp [PlacedCell.width]; ring
  refine dist_pt_eq_of_sq (by linarith [hc.width_pos]) ?_
  simp [PlacedCell.xMin, PlacedCell.xMax, PlacedCell.width]; ring

/-- Euclidean length of the right vertical edge connecting `nodeUR` and `nodeLR`. -/
theorem PlacedCell.IsWellFormed.dist_nodeUR_nodeLR {c : PlacedCell} (hc : c.IsWellFormed) :
    dist (c.node nodeUR) (c.node nodeLR) = c.z * c.t + (1 - c.z) * c.s := by
  rw [node_one_eq_pt, node_two_eq_pt]
  have hh : c.height = c.z * c.t + (1 - c.z) * c.s := by simp [PlacedCell.height]; ring
  refine dist_pt_eq_of_sq (by linarith [hc.height_pos]) ?_
  simp [PlacedCell.yMin, PlacedCell.yMax, PlacedCell.height]; ring

/-- Euclidean length of the left vertical edge connecting `nodeUL` and `nodeLL`. -/
theorem PlacedCell.IsWellFormed.dist_nodeUL_nodeLL {c : PlacedCell} (hc : c.IsWellFormed) :
    dist (c.node nodeUL) (c.node nodeLL) = c.z * c.t + (1 - c.z) * c.s := by
  rw [node_zero_eq_pt, node_three_eq_pt]
  have hh : c.height = c.z * c.t + (1 - c.z) * c.s := by simp [PlacedCell.height]; ring
  refine dist_pt_eq_of_sq (by linarith [hc.height_pos]) ?_
  simp [PlacedCell.yMin, PlacedCell.yMax, PlacedCell.height]; ring

/-- Helper: distance from a segment midpoint to either endpoint is half the segment length. -/
private lemma dist_midpoint_pair {p q : Plane} :
    dist (midpoint ℝ p q) p = dist p q / 2 ∧ dist (midpoint ℝ p q) q = dist p q / 2 := by
  have h1 : midpoint ℝ p q - p = (2⁻¹ : ℝ) • (q - p) := by simp [invOf_eq_inv]
  have h2 : midpoint ℝ p q - q = (2⁻¹ : ℝ) • (p - q) := by simp [invOf_eq_inv]
  constructor
  · rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by norm_num),
      ← dist_eq_norm, dist_comm, inv_mul_eq_div]
  · rw [dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg (by norm_num),
      ← dist_eq_norm, inv_mul_eq_div]

/-- When `c.lam qBottom = 1`, the door lies at distance `c.t / 2` from `nodeLR` and `nodeLL`. -/
theorem PlacedCell.IsWellFormed.dist_door_qBottom {c : PlacedCell} (hc : c.IsWellFormed)
    (hq : c.lam qBottom = 1) :
    dist c.door (c.node nodeLR) = c.t / 2 ∧ dist c.door (c.node nodeLL) = c.t / 2 := by
  obtain ⟨-, hz⟩ := (hc.2.2.lam_eq_one_iff qBottom).mp hq
  rw [hc.door_eq_midpoint_qBottom hq]
  have hedge : dist (c.node nodeLR) (c.node nodeLL) = c.t := by
    rw [hc.dist_nodeLR_nodeLL]; simp [hz, orientVertFlag, qBottom, qRight, qLeft]
  simpa [hedge] using dist_midpoint_pair (p := c.node nodeLR) (q := c.node nodeLL)

/-- When `c.lam qRight = 1`, the door lies at distance `c.t / 2` from `nodeUR` and `nodeLR`. -/
theorem PlacedCell.IsWellFormed.dist_door_qRight {c : PlacedCell} (hc : c.IsWellFormed)
    (hq : c.lam qRight = 1) :
    dist c.door (c.node nodeUR) = c.t / 2 ∧ dist c.door (c.node nodeLR) = c.t / 2 := by
  obtain ⟨-, hz⟩ := (hc.2.2.lam_eq_one_iff qRight).mp hq
  rw [hc.door_eq_midpoint_qRight hq]
  have hedge : dist (c.node nodeUR) (c.node nodeLR) = c.t := by
    rw [hc.dist_nodeUR_nodeLR]; simp [hz, orientVertFlag, qRight]
  simpa [hedge] using dist_midpoint_pair (p := c.node nodeUR) (q := c.node nodeLR)

/-- When `c.lam qTop = 1`, the door lies at distance `c.t / 2` from `nodeUL` and `nodeUR`. -/
theorem PlacedCell.IsWellFormed.dist_door_qTop {c : PlacedCell} (hc : c.IsWellFormed)
    (hq : c.lam qTop = 1) :
    dist c.door (c.node nodeUL) = c.t / 2 ∧ dist c.door (c.node nodeUR) = c.t / 2 := by
  obtain ⟨-, hz⟩ := (hc.2.2.lam_eq_one_iff qTop).mp hq
  rw [hc.door_eq_midpoint_qTop hq]
  have hedge : dist (c.node nodeUL) (c.node nodeUR) = c.t := by
    rw [hc.dist_nodeUL_nodeUR]; simp [hz, orientVertFlag, qTop, qRight, qLeft]
  simpa [hedge] using dist_midpoint_pair (p := c.node nodeUL) (q := c.node nodeUR)

/-- When `c.lam qLeft = 1`, the door lies at distance `c.t / 2` from `nodeUL` and `nodeLL`. -/
theorem PlacedCell.IsWellFormed.dist_door_qLeft {c : PlacedCell} (hc : c.IsWellFormed)
    (hq : c.lam qLeft = 1) :
    dist c.door (c.node nodeUL) = c.t / 2 ∧ dist c.door (c.node nodeLL) = c.t / 2 := by
  obtain ⟨-, hz⟩ := (hc.2.2.lam_eq_one_iff qLeft).mp hq
  rw [hc.door_eq_midpoint_qLeft hq]
  have hedge : dist (c.node nodeUL) (c.node nodeLL) = c.t := by
    rw [hc.dist_nodeUL_nodeLL]; simp [hz, orientVertFlag, qLeft]
  simpa [hedge] using dist_midpoint_pair (p := c.node nodeUL) (q := c.node nodeLL)

/-- Linear Big-$M$ formula assigning `t / 2` to the two corner endpoints of the active door edge
and `M` to the two opposite corners. -/
noncomputable def PlacedCell.doorVertexFormula (c : PlacedCell) (M : ℝ) : Fin 4 → ℝ
  | 0 => (c.lam qBottom + c.lam qRight) * M + (c.lam qTop + c.lam qLeft) * (c.t / 2)
  | 1 => (c.lam qBottom + c.lam qLeft) * M + (c.lam qRight + c.lam qTop) * (c.t / 2)
  | 2 => (c.lam qTop + c.lam qLeft) * M + (c.lam qBottom + c.lam qRight) * (c.t / 2)
  | 3 => (c.lam qRight + c.lam qTop) * M + (c.lam qBottom + c.lam qLeft) * (c.t / 2)

/-- Predicate identifying whether corner `v : Fin 4` is one of the two endpoints of the active
door edge selected by `c.lam`. -/
def PlacedCell.isActiveDoorCorner (c : PlacedCell) (v : Fin 4) : Prop :=
  match v with
  | 0 => c.lam qTop = 1 ∨ c.lam qLeft = 1
  | 1 => c.lam qRight = 1 ∨ c.lam qTop = 1
  | 2 => c.lam qBottom = 1 ∨ c.lam qRight = 1
  | 3 => c.lam qBottom = 1 ∨ c.lam qLeft = 1

/-- Intra-cell adjacency relation on the five critical nodes: adjacent corners on the same
boundary edge, or `nodeDoor` paired with the two endpoints of the active door edge. -/
def PlacedCell.intraCellAdj (c : PlacedCell) (k l : Fin 5) : Prop :=
  (k = nodeUL ∧ (l = nodeUR ∨ l = nodeLL)) ∨
  (k = nodeUR ∧ (l = nodeUL ∨ l = nodeLR)) ∨
  (k = nodeLR ∧ (l = nodeUR ∨ l = nodeLL)) ∨
  (k = nodeLL ∧ (l = nodeUL ∨ l = nodeLR)) ∨
  (k = nodeDoor ∧ ∃ v : Fin 4, l = v.castSucc ∧ c.isActiveDoorCorner v) ∨
  (l = nodeDoor ∧ ∃ v : Fin 4, k = v.castSucc ∧ c.isActiveDoorCorner v)

/-- Intra-cell adjacency is irreflexive. -/
theorem PlacedCell.intraCellAdj_irrefl (c : PlacedCell) (k : Fin 5) :
    ¬ c.intraCellAdj k k := by
  rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, v, hv, -⟩ | ⟨rfl, v, hv, -⟩)
  · rcases h with h | h <;> exact absurd h (by decide)
  · rcases h with h | h <;> exact absurd h (by decide)
  · rcases h with h | h <;> exact absurd h (by decide)
  · rcases h with h | h <;> exact absurd h (by decide)
  · fin_cases v <;> exact absurd hv (by decide)
  · fin_cases v <;> exact absurd hv (by decide)

/-- Intra-cell adjacency is symmetric. -/
theorem PlacedCell.intraCellAdj_symm {c : PlacedCell} {k l : Fin 5}
    (h : c.intraCellAdj k l) : c.intraCellAdj l k := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, v, rfl, hv⟩ | ⟨rfl, v, rfl, hv⟩
  · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
  · exact Or.inl ⟨rfl, Or.inr rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, v, rfl, hv⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v, rfl, hv⟩))))

/-- Symmetric intra-cell distance matrix combining boundary edge lengths, Big-$M$ penalties on
opposite corners, and `doorVertexFormula` between the door and each corner (`0` on the
diagonal). -/
noncomputable def PlacedCell.intraCellModelDist (c : PlacedCell) (M : ℝ) (k l : Fin 5) : ℝ :=
  if k = l then 0
  else
    match k, l with
    | 0, 1 | 1, 0 | 2, 3 | 3, 2 => c.z * c.s + (1 - c.z) * c.t
    | 1, 2 | 2, 1 | 0, 3 | 3, 0 => c.z * c.t + (1 - c.z) * c.s
    | 0, 2 | 2, 0 | 1, 3 | 3, 1 => M
    | 4, 0 | 0, 4 => c.doorVertexFormula M 0
    | 4, 1 | 1, 4 => c.doorVertexFormula M 1
    | 4, 2 | 2, 4 => c.doorVertexFormula M 2
    | 4, 3 | 3, 4 => c.doorVertexFormula M 3
    | _, _ => 0

@[simp]
theorem PlacedCell.intraCellModelDist_self (c : PlacedCell) (M : ℝ) (k : Fin 5) :
    c.intraCellModelDist M k k = 0 := by
  simp [PlacedCell.intraCellModelDist]

/-- Symmetry of `intraCellModelDist`. -/
theorem PlacedCell.intraCellModelDist_comm (c : PlacedCell) (M : ℝ) (k l : Fin 5) :
    c.intraCellModelDist M k l = c.intraCellModelDist M l k := by
  fin_cases k <;> fin_cases l <;> rfl

/-- On an endpoint `v` of the active door edge of a well-formed cell, `doorVertexFormula M v`
equals both `dist c.door (c.node v.castSucc)` and `c.t / 2`. -/
theorem PlacedCell.IsWellFormed.doorVertexFormula_eq_dist_of_active {c : PlacedCell}
    (hc : c.IsWellFormed) (M : ℝ) {v : Fin 4} (hv : c.isActiveDoorCorner v) :
    c.doorVertexFormula M v = dist c.door (c.node v.castSucc) ∧
      dist c.door (c.node v.castSucc) = c.t / 2 := by
  fin_cases v <;> dsimp only [PlacedCell.isActiveDoorCorner] at hv
  · change c.doorVertexFormula M 0 = dist c.door (c.node nodeUL) ∧
      dist c.door (c.node nodeUL) = c.t / 2
    rcases hv with hq | hq
    · obtain ⟨hlam, -⟩ := (hc.2.2.lam_eq_one_iff qTop).mp hq
      have hd := (hc.dist_door_qTop hq).1
      refine ⟨?_, hd⟩
      rw [hd]; simp [PlacedCell.doorVertexFormula, hlam, orientVec, qBottom, qRight, qTop, qLeft]
    · obtain ⟨hlam, -⟩ := (hc.2.2.lam_eq_one_iff qLeft).mp hq
      have hd := (hc.dist_door_qLeft hq).1
      refine ⟨?_, hd⟩
      rw [hd]; simp [PlacedCell.doorVertexFormula, hlam, orientVec, qBottom, qRight, qTop, qLeft]
  · change c.doorVertexFormula M 1 = dist c.door (c.node nodeUR) ∧
      dist c.door (c.node nodeUR) = c.t / 2
    rcases hv with hq | hq
    · obtain ⟨hlam, -⟩ := (hc.2.2.lam_eq_one_iff qRight).mp hq
      have hd := (hc.dist_door_qRight hq).1
      refine ⟨?_, hd⟩
      rw [hd]; simp [PlacedCell.doorVertexFormula, hlam, orientVec, qBottom, qRight, qTop, qLeft]
    · obtain ⟨hlam, -⟩ := (hc.2.2.lam_eq_one_iff qTop).mp hq
      have hd := (hc.dist_door_qTop hq).2
      refine ⟨?_, hd⟩
      rw [hd]; simp [PlacedCell.doorVertexFormula, hlam, orientVec, qBottom, qRight, qTop, qLeft]
  · change c.doorVertexFormula M 2 = dist c.door (c.node nodeLR) ∧
      dist c.door (c.node nodeLR) = c.t / 2
    rcases hv with hq | hq
    · obtain ⟨hlam, -⟩ := (hc.2.2.lam_eq_one_iff qBottom).mp hq
      have hd := (hc.dist_door_qBottom hq).1
      refine ⟨?_, hd⟩
      rw [hd]; simp [PlacedCell.doorVertexFormula, hlam, orientVec, qBottom, qRight, qTop, qLeft]
    · obtain ⟨hlam, -⟩ := (hc.2.2.lam_eq_one_iff qRight).mp hq
      have hd := (hc.dist_door_qRight hq).2
      refine ⟨?_, hd⟩
      rw [hd]; simp [PlacedCell.doorVertexFormula, hlam, orientVec, qBottom, qRight, qTop, qLeft]
  · change c.doorVertexFormula M 3 = dist c.door (c.node nodeLL) ∧
      dist c.door (c.node nodeLL) = c.t / 2
    rcases hv with hq | hq
    · obtain ⟨hlam, -⟩ := (hc.2.2.lam_eq_one_iff qBottom).mp hq
      have hd := (hc.dist_door_qBottom hq).2
      refine ⟨?_, hd⟩
      rw [hd]; simp [PlacedCell.doorVertexFormula, hlam, orientVec, qBottom, qRight, qTop, qLeft]
    · obtain ⟨hlam, -⟩ := (hc.2.2.lam_eq_one_iff qLeft).mp hq
      have hd := (hc.dist_door_qLeft hq).2
      refine ⟨?_, hd⟩
      rw [hd]; simp [PlacedCell.doorVertexFormula, hlam, orientVec, qBottom, qRight, qTop, qLeft]

/-- On a corner `v` opposite to the active door edge of a well-formed cell,
`doorVertexFormula M v` evaluates to the penalty `M`. -/
theorem PlacedCell.IsWellFormed.doorVertexFormula_eq_M_of_not_active {c : PlacedCell}
    (hc : c.IsWellFormed) (M : ℝ) {v : Fin 4} (hv : ¬ c.isActiveDoorCorner v) :
    c.doorVertexFormula M v = M := by
  obtain ⟨q, ⟨hlam, -⟩, -⟩ := hc.2.2.existsUnique_orientVec
  fin_cases v <;> fin_cases q <;>
    simp [PlacedCell.isActiveDoorCorner, PlacedCell.doorVertexFormula, hlam, orientVec,
      qBottom, qRight, qTop, qLeft] at hv ⊢

/-- For any intra-cell adjacent pair `(k, l)` of a well-formed cell, `intraCellModelDist M k l`
equals the exact Euclidean distance `dist (c.node k) (c.node l)`. -/
theorem PlacedCell.IsWellFormed.intraCellModelDist_eq_dist_of_adj {c : PlacedCell}
    (hc : c.IsWellFormed) (M : ℝ) {k l : Fin 5} (hadj : c.intraCellAdj k l) :
    c.intraCellModelDist M k l = dist (c.node k) (c.node l) := by
  rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, v, rfl, hv⟩ | ⟨rfl, v, rfl, hv⟩
  · exact hc.dist_nodeUL_nodeUR.symm
  · exact hc.dist_nodeUL_nodeLL.symm
  · rw [dist_comm]; exact hc.dist_nodeUL_nodeUR.symm
  · exact hc.dist_nodeUR_nodeLR.symm
  · rw [dist_comm]; exact hc.dist_nodeUR_nodeLR.symm
  · exact hc.dist_nodeLR_nodeLL.symm
  · rw [dist_comm]; exact hc.dist_nodeUL_nodeLL.symm
  · rw [dist_comm]; exact hc.dist_nodeLR_nodeLL.symm
  · have hd := (hc.doorVertexFormula_eq_dist_of_active M hv).1
    fin_cases v <;> exact hd
  · have hd := (hc.doorVertexFormula_eq_dist_of_active M hv).1
    rw [dist_comm]
    fin_cases v <;> exact hd

/-- For any distinct non-adjacent pair `(k, l)` of critical nodes of a well-formed cell,
`intraCellModelDist M k l` equals the Big-$M$ penalty `M`. -/
theorem PlacedCell.IsWellFormed.intraCellModelDist_eq_M_of_not_adj {c : PlacedCell}
    (hc : c.IsWellFormed) (M : ℝ) {k l : Fin 5} (hne : k ≠ l) (hnadj : ¬ c.intraCellAdj k l) :
    c.intraCellModelDist M k l = M := by
  fin_cases k <;> fin_cases l <;> dsimp only at hne hnadj ⊢
  any_goals contradiction
  any_goals rfl
  any_goals
    (exfalso; apply hnadj; simp [PlacedCell.intraCellAdj, nodeUL, nodeUR, nodeLR, nodeLL]; done)
  · change c.doorVertexFormula M 0 = M
    exact hc.doorVertexFormula_eq_M_of_not_active M fun hv ↦
      hnadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 0, rfl, hv⟩)))))
  · change c.doorVertexFormula M 1 = M
    exact hc.doorVertexFormula_eq_M_of_not_active M fun hv ↦
      hnadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 1, rfl, hv⟩)))))
  · change c.doorVertexFormula M 2 = M
    exact hc.doorVertexFormula_eq_M_of_not_active M fun hv ↦
      hnadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 2, rfl, hv⟩)))))
  · change c.doorVertexFormula M 3 = M
    exact hc.doorVertexFormula_eq_M_of_not_active M fun hv ↦
      hnadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 3, rfl, hv⟩)))))
  · change c.doorVertexFormula M 0 = M
    exact hc.doorVertexFormula_eq_M_of_not_active M fun hv ↦
      hnadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl, hv⟩)))))
  · change c.doorVertexFormula M 1 = M
    exact hc.doorVertexFormula_eq_M_of_not_active M fun hv ↦
      hnadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 1, rfl, hv⟩)))))
  · change c.doorVertexFormula M 2 = M
    exact hc.doorVertexFormula_eq_M_of_not_active M fun hv ↦
      hnadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 2, rfl, hv⟩)))))
  · change c.doorVertexFormula M 3 = M
    exact hc.doorVertexFormula_eq_M_of_not_active M fun hv ↦
      hnadj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 3, rfl, hv⟩)))))

/-! ### Big-$M$ Non-Overlapping Constraints and Layout Feasibility -/

/-- Mixed-integer Big-$M$ splitting of a signed difference `u - v` into nonnegative positive and
negative parts `posPart` and `negPart` governed by a binary variable `alpha`. -/
def IsAbsSplit (M u v posPart negPart alpha : ℝ) : Prop :=
  u - v = posPart - negPart ∧
    posPart ≤ M * alpha ∧
    negPart ≤ M * (1 - alpha) ∧
    0 ≤ posPart ∧
    0 ≤ negPart ∧
    IsBinaryVal alpha

theorem isAbsSplit_def (M u v posPart negPart alpha : ℝ) :
    IsAbsSplit M u v posPart negPart alpha ↔
      u - v = posPart - negPart ∧ posPart ≤ M * alpha ∧ negPart ≤ M * (1 - alpha) ∧
        0 ≤ posPart ∧ 0 ≤ negPart ∧ IsBinaryVal alpha :=
  Iff.rfl

@[simp, grind =]
theorem isAbsSplit_iff {M u v posPart negPart alpha : ℝ} :
    IsAbsSplit M u v posPart negPart alpha ↔
      u - v = posPart - negPart ∧ posPart ≤ M * alpha ∧ negPart ≤ M * (1 - alpha) ∧
        0 ≤ posPart ∧ 0 ≤ negPart ∧ IsBinaryVal alpha :=
  Iff.rfl

/-- Any solution to `IsAbsSplit M u v posPart negPart alpha` forces `posPart = max 0 (u - v)`,
`negPart = max 0 (v - u)`, and `posPart + negPart = |u - v|`. -/
theorem IsAbsSplit.eq_max_and_sum {M u v posPart negPart alpha : ℝ}
    (h : IsAbsSplit M u v posPart negPart alpha) :
    posPart = max 0 (u - v) ∧ negPart = max 0 (v - u) ∧ posPart + negPart = |u - v| := by
  rcases h with ⟨hdiff, hposM, hnegM, hpos0, hneg0, halpha⟩
  rcases halpha with rfl | rfl
  · have hpos : posPart = 0 := by linarith
    have hneg : negPart = v - u := by linarith
    have huv : u - v ≤ 0 := by linarith
    have hvu : 0 ≤ v - u := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [max_eq_left huv, hpos]
    · rw [max_eq_right hvu, hneg]
    · rw [hpos, hneg, zero_add, abs_of_nonpos huv, neg_sub]
  · have hneg : negPart = 0 := by linarith
    have hpos : posPart = u - v := by linarith
    have huv : 0 ≤ u - v := by linarith
    have hvu : v - u ≤ 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [max_eq_right huv, hpos]
    · rw [max_eq_left hvu, hneg]
    · rw [hpos, hneg, add_zero, abs_of_nonneg huv]

/-- Whenever `|u - v| ≤ M`, there exist nonnegative `e, f` and binary `alpha` satisfying
`IsAbsSplit M u v e f alpha`. -/
theorem exists_isAbsSplit_of_abs_le {M u v : ℝ} (hM : |u - v| ≤ M) :
    ∃ e f alpha, IsAbsSplit M u v e f alpha := by
  rcases le_or_gt 0 (u - v) with huv | huv
  · refine ⟨u - v, 0, 1, ?_, ?_, ?_, huv, le_rfl, isBinaryVal_one⟩
    · ring
    · rw [abs_of_nonneg huv] at hM; linarith
    · norm_num
  · refine ⟨0, v - u, 0, ?_, ?_, ?_, le_rfl, by linarith, isBinaryVal_zero⟩
    · ring
    · norm_num
    · rw [abs_of_neg huv, neg_sub] at hM; linarith

/-- Complete Big-$M$ mixed-integer linear non-overlapping constraint system between two placed
cells `ci` and `cj` with auxiliary variables `(e, f, g, h, alpha, beta, mu)`. -/
noncomputable def NonOverlapConstraints (M : ℝ) (ci cj : PlacedCell)
    (e f g h alpha beta mu : ℝ) : Prop :=
  -M * mu ≤ e + f - (1 - ci.z) / 2 * ci.t - ci.z / 2 * ci.s -
      (1 - cj.z) / 2 * cj.t - cj.z / 2 * cj.s ∧
  -M * (1 - mu) ≤ g + h - (1 - ci.z) / 2 * ci.s - ci.z / 2 * ci.t -
      (1 - cj.z) / 2 * cj.s - cj.z / 2 * cj.t ∧
  ci.a - cj.a = e - f ∧
  ci.b - cj.b = g - h ∧
  e ≤ M * alpha ∧
  f ≤ M * (1 - alpha) ∧
  g ≤ M * beta ∧
  h ≤ M * (1 - beta) ∧
  0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ h ∧
  IsBinaryVal mu ∧ IsBinaryVal alpha ∧ IsBinaryVal beta

theorem nonOverlapConstraints_def (M : ℝ) (ci cj : PlacedCell)
    (e f g h alpha beta mu : ℝ) :
    NonOverlapConstraints M ci cj e f g h alpha beta mu ↔
      -M * mu ≤ e + f - (1 - ci.z) / 2 * ci.t - ci.z / 2 * ci.s -
          (1 - cj.z) / 2 * cj.t - cj.z / 2 * cj.s ∧
      -M * (1 - mu) ≤ g + h - (1 - ci.z) / 2 * ci.s - ci.z / 2 * ci.t -
          (1 - cj.z) / 2 * cj.s - cj.z / 2 * cj.t ∧
      ci.a - cj.a = e - f ∧
      ci.b - cj.b = g - h ∧
      e ≤ M * alpha ∧ f ≤ M * (1 - alpha) ∧ g ≤ M * beta ∧ h ≤ M * (1 - beta) ∧
      0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ h ∧
      IsBinaryVal mu ∧ IsBinaryVal alpha ∧ IsBinaryVal beta :=
  Iff.rfl

@[simp, grind =]
theorem nonOverlapConstraints_iff {M : ℝ} {ci cj : PlacedCell}
    {e f g h alpha beta mu : ℝ} :
    NonOverlapConstraints M ci cj e f g h alpha beta mu ↔
      -M * mu ≤ e + f - (1 - ci.z) / 2 * ci.t - ci.z / 2 * ci.s -
          (1 - cj.z) / 2 * cj.t - cj.z / 2 * cj.s ∧
      -M * (1 - mu) ≤ g + h - (1 - ci.z) / 2 * ci.s - ci.z / 2 * ci.t -
          (1 - cj.z) / 2 * cj.s - cj.z / 2 * cj.t ∧
      ci.a - cj.a = e - f ∧
      ci.b - cj.b = g - h ∧
      e ≤ M * alpha ∧ f ≤ M * (1 - alpha) ∧ g ≤ M * beta ∧ h ≤ M * (1 - beta) ∧
      0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ h ∧
      IsBinaryVal mu ∧ IsBinaryVal alpha ∧ IsBinaryVal beta :=
  Iff.rfl

/-- Two well-formed cells have disjoint open interiors if and only if the horizontal or vertical
distance between their centers is at least the sum of the corresponding half-side lengths. -/
theorem disjoint_openRect_iff_sep {ci cj : PlacedCell}
    (hci : ci.IsWellFormed) (hcj : cj.IsWellFormed) :
    Disjoint ci.openRect cj.openRect ↔
      (ci.width + cj.width) / 2 ≤ |ci.a - cj.a| ∨
        (ci.height + cj.height) / 2 ≤ |ci.b - cj.b| := by
  constructor
  · intro hdisj
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hx, hy⟩
    rw [abs_lt] at hx hy
    have hwi := hci.width_pos
    have hwj := hcj.width_pos
    have hhi := hci.height_pos
    have hhj := hcj.height_pos
    let Lx := max ci.xMin cj.xMin
    let Rx := min ci.xMax cj.xMax
    let Ly := max ci.yMin cj.yMin
    let Ry := min ci.yMax cj.yMax
    have hLxRx : Lx < Rx := by
      simp only [Lx, Rx, max_lt_iff, lt_min_iff, PlacedCell.xMin, PlacedCell.xMax]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hLyRy : Ly < Ry := by
      simp only [Ly, Ry, max_lt_iff, lt_min_iff, PlacedCell.yMin, PlacedCell.yMax]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hmidX : Lx < (Lx + Rx) / 2 ∧ (Lx + Rx) / 2 < Rx := ⟨by linarith, by linarith⟩
    have hmidY : Ly < (Ly + Ry) / 2 ∧ (Ly + Ry) / 2 < Ry := ⟨by linarith, by linarith⟩
    let p := pt ((Lx + Rx) / 2) ((Ly + Ry) / 2)
    have hpi : p ∈ ci.openRect := by
      simp only [PlacedCell.mem_openRect_iff, p, pt_x, pt_y]
      exact ⟨⟨lt_of_le_of_lt (le_max_left ci.xMin cj.xMin) hmidX.1,
          lt_of_lt_of_le hmidX.2 (min_le_left ci.xMax cj.xMax)⟩,
        ⟨lt_of_le_of_lt (le_max_left ci.yMin cj.yMin) hmidY.1,
          lt_of_lt_of_le hmidY.2 (min_le_left ci.yMax cj.yMax)⟩⟩
    have hpj : p ∈ cj.openRect := by
      simp only [PlacedCell.mem_openRect_iff, p, pt_x, pt_y]
      exact ⟨⟨lt_of_le_of_lt (le_max_right ci.xMin cj.xMin) hmidX.1,
          lt_of_lt_of_le hmidX.2 (min_le_right ci.xMax cj.xMax)⟩,
        ⟨lt_of_le_of_lt (le_max_right ci.yMin cj.yMin) hmidY.1,
          lt_of_lt_of_le hmidY.2 (min_le_right ci.yMax cj.yMax)⟩⟩
    exact Set.disjoint_left.mp hdisj hpi hpj
  · intro hsep
    rw [Set.disjoint_left]
    intro p hpi hpj
    simp only [PlacedCell.mem_openRect_iff, PlacedCell.xMin, PlacedCell.xMax,
      PlacedCell.yMin, PlacedCell.yMax] at hpi hpj
    rcases hsep with hxsep | hysep
    · have h1 : |ci.a - p 0| < ci.width / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h2 : |p 0 - cj.a| < cj.width / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith [abs_sub_le ci.a (p 0) cj.a]
    · have h1 : |ci.b - p 1| < ci.height / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h2 : |p 1 - cj.b| < cj.height / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith [abs_sub_le ci.b (p 1) cj.b]

/-- Any solution of `NonOverlapConstraints` enforces horizontal or vertical center separation. -/
theorem NonOverlapConstraints.sep {M : ℝ} {ci cj : PlacedCell}
    {e f g h alpha beta mu : ℝ}
    (hc : NonOverlapConstraints M ci cj e f g h alpha beta mu) :
    (ci.width + cj.width) / 2 ≤ |ci.a - cj.a| ∨
      (ci.height + cj.height) / 2 ≤ |ci.b - cj.b| := by
  rcases hc with ⟨hnono1, hnono2, ha, hb, he, hf, hg, hh, he0, hf0, hg0, hh0, hmu, halpha, hbeta⟩
  have hef : e + f = |ci.a - cj.a| :=
    (IsAbsSplit.eq_max_and_sum ⟨ha, he, hf, he0, hf0, halpha⟩).2.2
  have hgh : g + h = |ci.b - cj.b| :=
    (IsAbsSplit.eq_max_and_sum ⟨hb, hg, hh, hg0, hh0, hbeta⟩).2.2
  have hw : (1 - ci.z) / 2 * ci.t + ci.z / 2 * ci.s +
      (1 - cj.z) / 2 * cj.t + cj.z / 2 * cj.s = (ci.width + cj.width) / 2 := by
    simp [PlacedCell.width]; ring
  have hh_eq : (1 - ci.z) / 2 * ci.s + ci.z / 2 * ci.t +
      (1 - cj.z) / 2 * cj.s + cj.z / 2 * cj.t = (ci.height + cj.height) / 2 := by
    simp [PlacedCell.height]; ring
  rcases hmu with rfl | rfl
  · left; linarith
  · right; linarith

/-- Under valid Big-$M$ bounds `|ci.a - cj.a| + (ci.width + cj.width) / 2 ≤ M` and
`|ci.b - cj.b| + (ci.height + cj.height) / 2 ≤ M`, the mixed-integer linear system
`NonOverlapConstraints` is satisfiable if and only if `ci.openRect` and `cj.openRect` are
disjoint. -/
theorem exists_nonOverlapConstraints_iff_disjoint_openRect {M : ℝ} {ci cj : PlacedCell}
    (hci : ci.IsWellFormed) (hcj : cj.IsWellFormed)
    (hMx : |ci.a - cj.a| + (ci.width + cj.width) / 2 ≤ M)
    (hMy : |ci.b - cj.b| + (ci.height + cj.height) / 2 ≤ M) :
    (∃ e f g h alpha beta mu, NonOverlapConstraints M ci cj e f g h alpha beta mu) ↔
      Disjoint ci.openRect cj.openRect := by
  rw [disjoint_openRect_iff_sep hci hcj]
  constructor
  · rintro ⟨e, f, g, h, alpha, beta, mu, hcon⟩
    exact hcon.sep
  · intro hsep
    have hwi := hci.width_pos
    have hwj := hcj.width_pos
    have hhi := hci.height_pos
    have hhj := hcj.height_pos
    obtain ⟨e, f, alpha, hsplitX⟩ :=
      exists_isAbsSplit_of_abs_le (u := ci.a) (v := cj.a) (M := M) (by linarith)
    obtain ⟨g, h, beta, hsplitY⟩ :=
      exists_isAbsSplit_of_abs_le (u := ci.b) (v := cj.b) (M := M) (by linarith)
    have hef : e + f = |ci.a - cj.a| := hsplitX.eq_max_and_sum.2.2
    have hgh : g + h = |ci.b - cj.b| := hsplitY.eq_max_and_sum.2.2
    rcases hsplitX with ⟨ha, he, hf, he0, hf0, halpha⟩
    rcases hsplitY with ⟨hb, hg, hh, hg0, hh0, hbeta⟩
    have hw : (1 - ci.z) / 2 * ci.t + ci.z / 2 * ci.s +
        (1 - cj.z) / 2 * cj.t + cj.z / 2 * cj.s = (ci.width + cj.width) / 2 := by
      simp [PlacedCell.width]; ring
    have hh_eq : (1 - ci.z) / 2 * ci.s + ci.z / 2 * ci.t +
        (1 - cj.z) / 2 * cj.s + cj.z / 2 * cj.t = (ci.height + cj.height) / 2 := by
      simp [PlacedCell.height]; ring
    rcases hsep with hxsep | hysep
    · refine ⟨e, f, g, h, alpha, beta, 0, ?_, ?_, ha, hb, he, hf, hg, hh,
        he0, hf0, hg0, hh0, isBinaryVal_zero, halpha, hbeta⟩
      · linarith
      · linarith [abs_nonneg (ci.b - cj.b)]
    · refine ⟨e, f, g, h, alpha, beta, 1, ?_, ?_, ha, hb, he, hf, hg, hh,
        he0, hf0, hg0, hh0, isBinaryVal_one, halpha, hbeta⟩
      · linarith [abs_nonneg (ci.a - cj.a)]
      · linarith

/-- A family of placed cells forms a feasible layout if every cell is well-formed and distinct
cells have pairwise disjoint open rectangular interiors. -/
def IsFeasibleLayout {ι : Type*} (L : ι → PlacedCell) : Prop :=
  (∀ i, (L i).IsWellFormed) ∧ Pairwise (fun i j ↦ Disjoint (L i).openRect (L j).openRect)

theorem isFeasibleLayout_def {ι : Type*} (L : ι → PlacedCell) :
    IsFeasibleLayout L ↔
      (∀ i, (L i).IsWellFormed) ∧ Pairwise (fun i j ↦ Disjoint (L i).openRect (L j).openRect) :=
  Iff.rfl

@[simp, grind =]
theorem isFeasibleLayout_iff {ι : Type*} {L : ι → PlacedCell} :
    IsFeasibleLayout L ↔
      (∀ i, (L i).IsWellFormed) ∧ Pairwise (fun i j ↦ Disjoint (L i).openRect (L j).openRect) :=
  Iff.rfl

/-- Distinct cells in a feasible layout intersect only in a set of 2D Lebesgue measure zero. -/
theorem IsFeasibleLayout.volume_inter_closedRect_eq_zero {ι : Type*} {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) {i j : ι} (hij : i ≠ j) :
    MeasureTheory.volume ((L i).closedRect ∩ (L j).closedRect) = 0 := by
  have hdisj := hL.2 hij
  have hsub : (L i).closedRect ∩ (L j).closedRect ⊆
      ((L i).closedRect \ (L i).openRect) ∪ ((L j).closedRect \ (L j).openRect) := by
    rintro p ⟨hpi, hpj⟩
    by_cases hoi : p ∈ (L i).openRect
    · exact Or.inr ⟨hpj, Set.disjoint_left.mp hdisj hoi⟩
    · exact Or.inl ⟨hpi, hoi⟩
  exact MeasureTheory.measure_mono_null hsub
    (MeasureTheory.measure_union_null
      (hL.1 i).volume_diff_openRect_eq_zero (hL.1 j).volume_diff_openRect_eq_zero)

private noncomputable def benchmarkLayout : Fin 2 → PlacedCell
  | 0 => { s := 2, t := 4, a := 0, b := 0, z := orientVertFlag qBottom, lam := orientVec qBottom }
  | 1 => { s := 3, t := 5, a := 7 / 2, b := 0, z := orientVertFlag qRight, lam := orientVec qRight }

/-- Concrete non-vacuity witness: there exists a two-cell layout of non-square cells in distinct
horizontal and vertical orientations whose closed rectangles share a boundary segment while
satisfying both `IsFeasibleLayout` and the Big-$M$ system `NonOverlapConstraints`. -/
theorem exists_twoCell_feasibleLayout_with_nonOverlapConstraints :
    ∃ L : Fin 2 → PlacedCell,
      IsFeasibleLayout L ∧
      ((L 0).closedRect ∩ (L 1).closedRect).Nonempty ∧
      ∃ e f g h alpha beta mu,
        NonOverlapConstraints 20 (L 0) (L 1) e f g h alpha beta mu := by
  have h0 : (benchmarkLayout 0).IsWellFormed :=
    ⟨by norm_num [benchmarkLayout], by norm_num [benchmarkLayout],
      isCellOrientation_orientVec qBottom⟩
  have h1 : (benchmarkLayout 1).IsWellFormed :=
    ⟨by norm_num [benchmarkLayout], by norm_num [benchmarkLayout],
      isCellOrientation_orientVec qRight⟩
  have hdisj01 : Disjoint (benchmarkLayout 0).openRect (benchmarkLayout 1).openRect := by
    rw [disjoint_openRect_iff_sep h0 h1]
    left
    simp [benchmarkLayout, PlacedCell.width, orientVertFlag, qBottom, qRight, qLeft]
    norm_num
  refine ⟨benchmarkLayout, ?_, ?_, ?_⟩
  · refine ⟨Fin.forall_fin_two.mpr ⟨h0, h1⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · exact Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ ↦ hdisj01⟩
    · exact Fin.forall_fin_two.mpr ⟨fun _ ↦ hdisj01.symm, fun h ↦ absurd rfl h⟩
  · refine ⟨pt 2 0, ?_, ?_⟩ <;>
      simp [benchmarkLayout, PlacedCell.xMin, PlacedCell.xMax, PlacedCell.yMin, PlacedCell.yMax,
        PlacedCell.width, PlacedCell.height, orientVertFlag, qBottom, qRight, qLeft] <;>
      norm_num
  · rw [exists_nonOverlapConstraints_iff_disjoint_openRect h0 h1]
    · exact hdisj01
    · simp [benchmarkLayout, PlacedCell.width, orientVertFlag, qBottom, qRight, qLeft]
      norm_num
    · simp [benchmarkLayout, PlacedCell.height, orientVertFlag, qBottom, qRight, qLeft]
      norm_num

end Papers.arxiv_2504_12792
