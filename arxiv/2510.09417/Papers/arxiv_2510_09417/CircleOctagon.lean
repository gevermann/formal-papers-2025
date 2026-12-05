module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Koopman, Jordy Aaldering, Bernard
   van Gastel, Sven-Bodo Scholz, "VQhull: a Fast Planar Quickhull", arXiv:2510.09417,
   https://arxiv.org/abs/2510.09417. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2510_09417.PlanarGeom

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circle Tangent Approximation and Akl–Toussaint Octagon Analysis (`arXiv:2510.09417`)

This module formalizes the geometric analyses from Section 5.2 (`main.tex:585-606`) and Section 6
(`main.tex:798-831`, Figure `\label{fig:akl}`) of Koopman, Aaldering, van Gastel, and Scholz,
*VQhull: a Fast Planar Quickhull* (`arXiv:2510.09417`), proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_09417.unitCirclePoint`: point `(cos θ, sin θ)` on the unit circle
  (`main.tex:586`).
* `Papers.arxiv_2510_09417.unitCircleTangent`: tangent line `cos θ · x + sin θ · y = 1` at
  `unitCirclePoint θ` (`main.tex:595`).
* `Papers.arxiv_2510_09417.aklOctagonVertex`: the eight clockwise vertices `p₁, …, p₈` of the
  inscribed regular octagon on the unit disk (`main.tex:801, 817-825`).
* `Papers.arxiv_2510_09417.aklOctagon`: the convex hull of `Set.range aklOctagonVertex`.

## Main results

* `Papers.arxiv_2510_09417.dist_unitCircleTangent_eq`: exact Euclidean point-to-tangent-line
  distance `Metric.infDist p (unitCircleTangent θ) = |cos θ · p 0 + sin θ · p 1 - 1|`.
* `Papers.arxiv_2510_09417.circle_tangent_infDist_eq`,
  `Papers.arxiv_2510_09417.circle_tangent_infDist_le`,
  `Papers.arxiv_2510_09417.circle_tangent_infDist_isBigO`: distance from
  `unitCirclePoint (θ + δ)` to `unitCircleTangent θ` equals `1 - cos δ ≤ δ² / 2 = O(δ²)`
  (`main.tex:597-602`).
* `Papers.arxiv_2510_09417.counterexample_source_circle_tangent_sign`: concrete witness
  (`δ = π / 2`) for the sign slip `cos δ - 1` (instead of `1 - cos δ`) in `main.tex:601`.
* `Papers.arxiv_2510_09417.akl_toussaint_discard_not_extreme`,
  `Papers.arxiv_2510_09417.akl_toussaint_convexHull_eq`: general Akl–Toussaint elimination
  theorem for any 8 extreme vertices in a finite point set (`main.tex:799-803, 827-829`).
* `Papers.arxiv_2510_09417.aklOctagonVertex_extrema`: the eight vertices uniquely maximize the
  eight Akl–Toussaint linear functionals `±x, ±y, ±x ± y` over the unit disk.
* `Papers.arxiv_2510_09417.mem_aklOctagon_iff_orient_nonpos`,
  `Papers.arxiv_2510_09417.disk_exterior_unique_orient_pos`: exact orientation characterization
  and unique exterior-sector partition on the unit disk (`main.tex:803-806`).
* `Papers.arxiv_2510_09417.volume_aklOctagon`, `Papers.arxiv_2510_09417.volume_unitDisk`,
  `Papers.arxiv_2510_09417.aklOctagon_area_ratio_bounds`: exact Lebesgue area `2√2` of the
  inscribed octagon, `π` of the unit disk, and `0.89 < 2√2 / π < 0.91` (`≈ 90%`,
  `main.tex:801-802`).
-/

public section

namespace Papers.arxiv_2510_09417

open Set MeasureTheory Filter

/-! ### Section 5.2: Circle Tangent-Line Distance (`main.tex:585-606`) -/

/-- The point `(cos θ, sin θ)` on the unit circle (`main.tex:586`). -/
noncomputable def unitCirclePoint (θ : ℝ) : Point :=
  mkPoint (Real.cos θ) (Real.sin θ)

/-- The tangent line `cos θ · x + sin θ · y = 1` to the unit circle at `(cos θ, sin θ)`
(`main.tex:595`). -/
def unitCircleTangent (θ : ℝ) : Set Point :=
  {p : Point | Real.cos θ * p 0 + Real.sin θ * p 1 = 1}

/-- `unitCirclePoint θ` lies on the unit sphere `Metric.sphere 0 1`. -/
theorem unitCirclePoint_mem_sphere (θ : ℝ) :
    unitCirclePoint θ ∈ Metric.sphere (0 : Point) 1 := by
  rw [Metric.mem_sphere, dist_eq_sqrt]
  simp only [unitCirclePoint, mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- `unitCirclePoint θ` lies in the closed unit disk `Metric.closedBall 0 1`. -/
theorem unitCirclePoint_mem_closedBall (θ : ℝ) :
    unitCirclePoint θ ∈ Metric.closedBall (0 : Point) 1 := by
  have h := unitCirclePoint_mem_sphere θ
  rw [Metric.mem_sphere] at h
  rw [Metric.mem_closedBall]
  exact h.le

/-- `unitCirclePoint θ` lies on its own tangent line `unitCircleTangent θ`. -/
theorem unitCirclePoint_mem_tangent (θ : ℝ) :
    unitCirclePoint θ ∈ unitCircleTangent θ := by
  change Real.cos θ * (unitCirclePoint θ) 0 + Real.sin θ * (unitCirclePoint θ) 1 = 1
  simp only [unitCirclePoint, mkPoint_zero, mkPoint_one]
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Exact Euclidean distance from any planar point `p` to the tangent line
`cos θ · x + sin θ · y = 1` (`main.tex:595-601`). -/
theorem dist_unitCircleTangent_eq (θ : ℝ) (p : Point) :
    Metric.infDist p (unitCircleTangent θ) =
      |Real.cos θ * p 0 + Real.sin θ * p 1 - 1| := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  apply le_antisymm
  · set s : ℝ := Real.cos θ * p 0 + Real.sin θ * p 1 - 1
    let q : Point := mkPoint (p 0 - s * Real.cos θ) (p 1 - s * Real.sin θ)
    have hq_mem : q ∈ unitCircleTangent θ := by
      change Real.cos θ * q 0 + Real.sin θ * q 1 = 1
      simp only [q, mkPoint_zero, mkPoint_one]
      have : Real.cos θ * (p 0 - s * Real.cos θ) + Real.sin θ * (p 1 - s * Real.sin θ) =
          (Real.cos θ * p 0 + Real.sin θ * p 1) - s * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      rw [this, hcs]
      dsimp only [s]
      ring
    have hdist : dist p q = |s| := by
      rw [dist_eq_sqrt]
      simp only [q, mkPoint_zero, mkPoint_one]
      have hsq : (p 0 - (p 0 - s * Real.cos θ)) ^ 2 + (p 1 - (p 1 - s * Real.sin θ)) ^ 2 =
          s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      rw [hsq, hcs, mul_one, Real.sqrt_sq_eq_abs]
    calc Metric.infDist p (unitCircleTangent θ)
        ≤ dist p q := Metric.infDist_le_dist_of_mem hq_mem
      _ = |s| := hdist
  · refine (Metric.le_infDist ⟨unitCirclePoint θ, unitCirclePoint_mem_tangent θ⟩).mpr fun q hq ↦ ?_
    change Real.cos θ * q 0 + Real.sin θ * q 1 = 1 at hq
    have hdiff : Real.cos θ * p 0 + Real.sin θ * p 1 - 1 =
        Real.cos θ * (p 0 - q 0) + Real.sin θ * (p 1 - q 1) := by linarith
    have hsq : (Real.cos θ * (p 0 - q 0) + Real.sin θ * (p 1 - q 1)) ^ 2 ≤ dist p q ^ 2 := by
      rw [dist_sq_eq]
      have hident :
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) -
            (Real.cos θ * (p 0 - q 0) + Real.sin θ * (p 1 - q 1)) ^ 2 =
          (Real.cos θ * (p 1 - q 1) - Real.sin θ * (p 0 - q 0)) ^ 2 := by ring
      have hnn : 0 ≤ (Real.cos θ * (p 1 - q 1) - Real.sin θ * (p 0 - q 0)) ^ 2 := sq_nonneg _
      rw [hcs, one_mul] at hident
      linarith
    rw [hdiff, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt hsq

/-- Exact distance from `(cos(θ + δ), sin(θ + δ))` to the tangent line at `(cos θ, sin θ)` equals
`1 - cos δ` (correcting the sign slip `cos δ - 1` in `main.tex:601`). -/
theorem circle_tangent_infDist_eq (θ δ : ℝ) :
    Metric.infDist (unitCirclePoint (θ + δ)) (unitCircleTangent θ) = 1 - Real.cos δ := by
  rw [dist_unitCircleTangent_eq]
  simp only [unitCirclePoint, mkPoint_zero, mkPoint_one]
  have htrig : Real.cos θ * Real.cos (θ + δ) + Real.sin θ * Real.sin (θ + δ) = Real.cos δ := by
    have h := Real.cos_sub (θ + δ) θ
    rw [add_sub_cancel_left] at h
    linarith
  rw [htrig]
  have hle : Real.cos δ ≤ 1 := Real.cos_le_one δ
  rw [abs_of_nonpos (by linarith)]
  ring

/-- Quadratic upper bound `1 - cos δ ≤ δ² / 2` for the circle-to-tangent distance
(`main.tex:601`). -/
theorem circle_tangent_infDist_le (θ δ : ℝ) :
    Metric.infDist (unitCirclePoint (θ + δ)) (unitCircleTangent θ) ≤ δ ^ 2 / 2 := by
  rw [circle_tangent_infDist_eq]
  have hhalf : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
    have h := Real.cos_two_mul (δ / 2)
    have h2 : 2 * (δ / 2) = δ := by ring
    rw [h2] at h
    have hcs := Real.cos_sq_add_sin_sq (δ / 2)
    linarith
  rw [hhalf]
  have hsin : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (δ / 2) ^ 2 ≤ (δ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (δ / 2)), ← sq_abs (δ / 2)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (δ / 2)), abs_nonneg (δ / 2)]) hsin
  nlinarith

/-- Asymptotic `O(δ²)` bound for the distance from `(cos(θ + δ), sin(θ + δ))` to the tangent line
at `(cos θ, sin θ)` (`main.tex:600-602`). -/
theorem circle_tangent_infDist_isBigO (θ : ℝ) :
    (fun δ : ℝ ↦ Metric.infDist (unitCirclePoint (θ + δ)) (unitCircleTangent θ)) =O[nhds 0]
      (fun δ : ℝ ↦ δ ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (1 / 2) (Filter.Eventually.of_forall fun δ ↦ ?_)
  have hnn : 0 ≤ Metric.infDist (unitCirclePoint (θ + δ)) (unitCircleTangent θ) :=
    Metric.infDist_nonneg
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg δ)]
  have h := circle_tangent_infDist_le θ δ
  linarith

/-- Concrete counterexample to the literal sign slip `= cos(δ) - 1` in `main.tex:600-601`:
at `θ = 0, δ = π / 2`, the distance is `1` while `cos(π / 2) - 1 = -1`. -/
theorem counterexample_source_circle_tangent_sign :
    let θ : ℝ := 0
    let δ : ℝ := Real.pi / 2
    |Real.cos θ * Real.cos (θ + δ) + Real.sin (θ + δ) * Real.sin θ - 1| = 1 ∧
    Real.cos δ - 1 = -1 ∧
    |Real.cos θ * Real.cos (θ + δ) + Real.sin (θ + δ) * Real.sin θ - 1| ≠ Real.cos δ - 1 := by
  simp [Real.cos_pi_div_two]
  norm_num

/-! ### Section 6: General Akl–Toussaint Elimination (`main.tex:798-831`) -/

/-- General Akl–Toussaint elimination theorem (`main.tex:799-803, 827-829`): for any finite set `P`
and any eight vertices `p : Fin 8 → Point` in `P`, every point in `convexHull ℝ (Set.range p)`
other than the vertices `p i` is not an extreme point of `convexHull ℝ P`. -/
theorem akl_toussaint_discard_not_extreme {P : Finset Point} {p : Fin 8 → Point}
    (hp : ∀ i : Fin 8, p i ∈ P) {u : Point}
    (hu_hull : u ∈ convexHull ℝ (Set.range p)) (hu_not : u ∉ Set.range p) :
    u ∉ (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
  have hsub : Set.range p ⊆ convexHull ℝ (P : Set Point) := by
    rintro _ ⟨i, rfl⟩
    exact subset_convexHull ℝ (P : Set Point) (hp i)
  exact not_mem_extremePoints_of_mem_convexHull_subset hsub hu_hull hu_not

/-- Eliminating all non-vertex points inside `convexHull ℝ (Set.range p)` preserves the convex hull
of `P` (`main.tex:802-803, 829`). -/
theorem akl_toussaint_convexHull_eq {P : Finset Point} {p : Fin 8 → Point}
    (hp : ∀ i : Fin 8, p i ∈ P) :
    convexHull ℝ ((P : Set Point) \ (convexHull ℝ (Set.range p) \ Set.range p)) =
      convexHull ℝ (P : Set Point) := by
  apply le_antisymm
  · exact convexHull_mono Set.sdiff_subset
  · refine convexHull_min (fun u hu ↦ ?_) (convex_convexHull ℝ _)
    by_cases hdisc : u ∈ convexHull ℝ (Set.range p) \ Set.range p
    · refine convexHull_mono ?_ hdisc.1
      rintro _ ⟨i, rfl⟩
      exact ⟨hp i, fun h ↦ h.2 ⟨i, rfl⟩⟩
    · exact subset_convexHull ℝ _ ⟨hu, hdisc⟩

/-! ### Section 6: Inscribed Regular Octagon on the Unit Disk (`fig:akl`) -/

/-- The eight clockwise vertices `p₁, …, p₈` of the regular octagon inscribed in the unit disk,
matching Figure `\label{fig:akl}` (`main.tex:817-825`):
`p₁ = (-1, 0), p₂ = (-√2/2, √2/2), p₃ = (0, 1), p₄ = (√2/2, √2/2),
 p₅ = (1, 0), p₆ = (√2/2, -√2/2), p₇ = (0, -1), p₈ = (-√2/2, -√2/2)`. -/
noncomputable def aklOctagonVertex (i : Fin 8) : Point :=
  match i.val with
  | 0 => mkPoint (-1) 0
  | 1 => mkPoint (-(Real.sqrt 2 / 2)) (Real.sqrt 2 / 2)
  | 2 => mkPoint 0 1
  | 3 => mkPoint (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)
  | 4 => mkPoint 1 0
  | 5 => mkPoint (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2))
  | 6 => mkPoint 0 (-1)
  | _ => mkPoint (-(Real.sqrt 2 / 2)) (-(Real.sqrt 2 / 2))

/-- The regular octagon inscribed in the unit disk (`main.tex:801-806`, `fig:akl`). -/
noncomputable def aklOctagon : Set Point :=
  convexHull ℝ (Set.range aklOctagonVertex)

private theorem aklV0 : aklOctagonVertex 0 = mkPoint (-1) 0 := rfl
private theorem aklV1 : aklOctagonVertex 1 = mkPoint (-(Real.sqrt 2 / 2)) (Real.sqrt 2 / 2) := rfl
private theorem aklV2 : aklOctagonVertex 2 = mkPoint 0 1 := rfl
private theorem aklV3 : aklOctagonVertex 3 = mkPoint (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := rfl
private theorem aklV4 : aklOctagonVertex 4 = mkPoint 1 0 := rfl
private theorem aklV5 : aklOctagonVertex 5 = mkPoint (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2)) := rfl
private theorem aklV6 : aklOctagonVertex 6 = mkPoint 0 (-1) := rfl
private theorem aklV7 :
    aklOctagonVertex 7 = mkPoint (-(Real.sqrt 2 / 2)) (-(Real.sqrt 2 / 2)) := rfl

/-- Every vertex of the inscribed regular octagon lies on the unit circle. -/
theorem aklOctagonVertex_mem_sphere (i : Fin 8) :
    aklOctagonVertex i ∈ Metric.sphere (0 : Point) 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (aklOctagonVertex i 0) ^ 2 + (aklOctagonVertex i 1) ^ 2 = 1 := by
    fin_cases i <;> simp [aklOctagonVertex] <;> nlinarith
  rw [Metric.mem_sphere, dist_eq_sqrt]
  simp only [PiLp.zero_apply, sub_zero, hsq, Real.sqrt_one]

/-- Every vertex of the inscribed regular octagon lies in the closed unit disk. -/
theorem aklOctagonVertex_mem_closedBall (i : Fin 8) :
    aklOctagonVertex i ∈ Metric.closedBall (0 : Point) 1 := by
  have h := aklOctagonVertex_mem_sphere i
  rw [Metric.mem_sphere] at h
  rw [Metric.mem_closedBall]
  exact h.le

/-- The inscribed regular octagon is contained in the closed unit disk. -/
theorem aklOctagon_subset_closedBall :
    aklOctagon ⊆ Metric.closedBall (0 : Point) 1 := by
  refine convexHull_min ?_ (convex_closedBall (0 : Point) 1)
  rintro _ ⟨i, rfl⟩
  exact aklOctagonVertex_mem_closedBall i

/-- The eight vertices `p₁, …, p₈` attain the exact extrema of `±x`, `±y`, `±x ± y` over the closed
unit disk (`main.tex:827-829`, `fig:akl`). -/
theorem aklOctagonVertex_extrema {u : Point} (hu : u ∈ Metric.closedBall (0 : Point) 1) :
    (-u 0 ≤ -(aklOctagonVertex 0) 0) ∧
    (-u 0 + u 1 ≤ -(aklOctagonVertex 1) 0 + (aklOctagonVertex 1) 1) ∧
    (u 1 ≤ (aklOctagonVertex 2) 1) ∧
    (u 0 + u 1 ≤ (aklOctagonVertex 3) 0 + (aklOctagonVertex 3) 1) ∧
    (u 0 ≤ (aklOctagonVertex 4) 0) ∧
    (u 0 - u 1 ≤ (aklOctagonVertex 5) 0 - (aklOctagonVertex 5) 1) ∧
    (-u 1 ≤ -(aklOctagonVertex 6) 1) ∧
    (-u 0 - u 1 ≤ -(aklOctagonVertex 7) 0 - (aklOctagonVertex 7) 1) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
    have h1 : ‖u‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg u]
    rw [norm_sq_eq] at h1
    linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [aklV0, aklV1, aklV2, aklV3, aklV4, aklV5, aklV6, aklV7, mkPoint_zero, mkPoint_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 0 - u 1)]

/-! ### Clockwise `π/4` Rotation Symmetry and Octant Triangulation -/

private noncomputable def rotCWLin : Point →ₗ[ℝ] Point where
  toFun u := mkPoint (Real.sqrt 2 / 2 * (u 0 + u 1)) (Real.sqrt 2 / 2 * (-u 0 + u 1))
  map_add' u v := by
    apply point_ext_iff.mpr
    simp only [mkPoint_zero, mkPoint_one, PiLp.add_apply]
    constructor <;> ring
  map_smul' c u := by
    apply point_ext_iff.mpr
    simp only [mkPoint_zero, mkPoint_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    constructor <;> ring

private theorem rotCWLin_zero (u : Point) :
    rotCWLin u 0 = Real.sqrt 2 / 2 * (u 0 + u 1) := by
  simp [rotCWLin]

private theorem rotCWLin_one (u : Point) :
    rotCWLin u 1 = Real.sqrt 2 / 2 * (-u 0 + u 1) := by
  simp [rotCWLin]

private theorem rotCWLin_vertex (i : Fin 8) :
    rotCWLin (aklOctagonVertex i) = aklOctagonVertex (i + 1) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    (apply point_ext_iff.mpr
     simp only [rotCWLin_zero, rotCWLin_one, aklOctagonVertex, Fin.val_add, Fin.val_one,
       mkPoint_zero, mkPoint_one]
     constructor <;> nlinarith)

private theorem rotCWLin_orient (p u q : Point) :
    orient (rotCWLin p) (rotCWLin u) (rotCWLin q) = orient p u q := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [orient_eq_cross, rotCWLin_zero, rotCWLin_one]
  calc
    (Real.sqrt 2 / 2 * (q 0 + q 1) - Real.sqrt 2 / 2 * (p 0 + p 1)) *
        (Real.sqrt 2 / 2 * (-u 0 + u 1) - Real.sqrt 2 / 2 * (-p 0 + p 1)) -
      (Real.sqrt 2 / 2 * (-q 0 + q 1) - Real.sqrt 2 / 2 * (-p 0 + p 1)) *
        (Real.sqrt 2 / 2 * (u 0 + u 1) - Real.sqrt 2 / 2 * (p 0 + p 1))
      = (Real.sqrt 2 ^ 2 / 2) *
          ((q 0 - p 0) * (u 1 - p 1) - (q 1 - p 1) * (u 0 - p 0)) := by ring
    _ = (q 0 - p 0) * (u 1 - p 1) - (q 1 - p 1) * (u 0 - p 0) := by rw [hs2]; ring

private theorem rotCWLin_norm_sq (u : Point) :
    (rotCWLin u 0) ^ 2 + (rotCWLin u 1) ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [rotCWLin_zero, rotCWLin_one]
  nlinarith

private theorem rotCWLin_det : LinearMap.det rotCWLin = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b rotCWLin 0 0 = Real.sqrt 2 / 2 := by
    simp [b, LinearMap.toMatrix_apply, rotCWLin_zero]
  have h01 : LinearMap.toMatrix b b rotCWLin 0 1 = Real.sqrt 2 / 2 := by
    simp [b, LinearMap.toMatrix_apply, rotCWLin_zero]
  have h10 : LinearMap.toMatrix b b rotCWLin 1 0 = -(Real.sqrt 2 / 2) := by
    simp [b, LinearMap.toMatrix_apply, rotCWLin_one]
  have h11 : LinearMap.toMatrix b b rotCWLin 1 1 = Real.sqrt 2 / 2 := by
    simp [b, LinearMap.toMatrix_apply, rotCWLin_one]
  rw [h00, h01, h10, h11]
  nlinarith

private theorem rotCWLin_pow_vertex (k : ℕ) (i : Fin 8) :
    (rotCWLin ^ k) (aklOctagonVertex i) = aklOctagonVertex (i + Fin.ofNat 8 k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, rotCWLin_vertex]
    congr 1
    apply Fin.ext
    simp [Fin.val_add]
    omega

private theorem orient_affine_mid (p q x y : Point) {a b : ℝ} (hab : a + b = 1) :
    orient p (a • x + b • y) q = a * orient p x q + b * orient p y q := by
  simp only [orient_eq_cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hp0 : p 0 = a * p 0 + b * p 0 := by rw [← add_mul, hab, one_mul]
  have hp1 : p 1 = a * p 1 + b * p 1 := by rw [← add_mul, hab, one_mul]
  calc (q 0 - p 0) * (a * x 1 + b * y 1 - p 1) - (q 1 - p 1) * (a * x 0 + b * y 0 - p 0)
      = (q 0 - p 0) * (a * x 1 + b * y 1 - (a * p 1 + b * p 1)) -
          (q 1 - p 1) * (a * x 0 + b * y 0 - (a * p 0 + b * p 0)) := by rw [← hp0, ← hp1]
    _ = a * ((q 0 - p 0) * (x 1 - p 1) - (q 1 - p 1) * (x 0 - p 0)) +
          b * ((q 0 - p 0) * (y 1 - p 1) - (q 1 - p 1) * (y 0 - p 0)) := by ring

private theorem orient_zero_vertex_succ (i : Fin 8) :
    orient 0 (aklOctagonVertex i) (aklOctagonVertex (i + 1)) = Real.sqrt 2 / 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    (simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one, PiLp.zero_apply]
     nlinarith)

private theorem mem_triangle_zero_iff (i : Fin 8) (u : Point) :
    u ∈ convexHull ℝ ({0, aklOctagonVertex i, aklOctagonVertex (i + 1)} : Set Point) ↔
      orient (aklOctagonVertex i) u (aklOctagonVertex (i + 1)) ≤ 0 ∧
      0 ≤ orient 0 u (aklOctagonVertex (i + 1)) ∧
      0 ≤ orient (aklOctagonVertex i) u 0 := by
  set p := aklOctagonVertex i
  set q := aklOctagonVertex (i + 1)
  have hdet : orient 0 p q = Real.sqrt 2 / 2 := orient_zero_vertex_succ i
  have hs_pos : 0 < Real.sqrt 2 / 2 := by positivity
  constructor
  · intro hu
    have hconv : Convex ℝ {v : Point |
        orient p v q ≤ 0 ∧ 0 ≤ orient 0 v q ∧ 0 ≤ orient p v 0} := by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · rw [orient_affine_mid p q x y hab]; nlinarith [hx.1, hy.1]
      · rw [orient_affine_mid 0 q x y hab]; nlinarith [hx.2.1, hy.2.1]
      · rw [orient_affine_mid p 0 x y hab]; nlinarith [hx.2.2, hy.2.2]
    refine convexHull_min ?_ hconv hu
    rintro v (rfl | rfl | rfl)
    · refine ⟨?_, by simp, by simp⟩
      rw [orient_swap_left]; linarith
    · refine ⟨by simp, ?_, by simp⟩
      linarith
    · refine ⟨by simp, by simp, ?_⟩
      rw [orient_cyclic, orient_cyclic]; linarith
  · rintro ⟨h1, h2, h3⟩
    let s := Real.sqrt 2 / 2
    let α := (-orient p u q) / s
    let β := orient 0 u q / s
    let γ := orient p u 0 / s
    have hα : 0 ≤ α := div_nonneg (by linarith) hs_pos.le
    have hβ : 0 ≤ β := div_nonneg h2 hs_pos.le
    have hγ : 0 ≤ γ := div_nonneg h3 hs_pos.le
    have hsum_num : -orient p u q + orient 0 u q + orient p u 0 = orient 0 p q := by
      simp only [orient_eq_cross, PiLp.zero_apply]; ring
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hsum : α + β + γ = 1 := by
      dsimp only [α, β, γ]
      rw [← add_div, ← add_div, hsum_num, hdet]
      exact div_self hs_ne
    have hcomb : α • (0 : Point) + β • p + γ • q = u := by
      apply point_ext_iff.mpr
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero, zero_add]
      have hx_id : orient 0 u q * p 0 + orient p u 0 * q 0 = orient 0 p q * u 0 := by
        simp only [orient_eq_cross, PiLp.zero_apply]; ring
      have hy_id : orient 0 u q * p 1 + orient p u 0 * q 1 = orient 0 p q * u 1 := by
        simp only [orient_eq_cross, PiLp.zero_apply]; ring
      constructor
      · dsimp only [β, γ]
        field_simp [hs_ne]
        rw [hx_id, hdet]
      · dsimp only [β, γ]
        field_simp [hs_ne]
        rw [hy_id, hdet]
    have hsum' : ∑ j ∈ (Finset.univ : Finset (Fin 3)), ![α, β, γ] j = 1 := by
      simp [Fin.sum_univ_three, hsum]
    have hmem : Finset.univ.centerMass (fun j : Fin 3 ↦ ![α, β, γ] j) ![0, p, q] ∈
        convexHull ℝ ({0, p, q} : Set Point) := by
      refine Finset.centerMass_mem_convexHull Finset.univ (fun j _ ↦ ?_) ?_ (fun j _ ↦ ?_)
      · fin_cases j <;> assumption
      · rw [hsum']; norm_num
      · fin_cases j <;> simp
    have hcm : Finset.univ.centerMass (fun j : Fin 3 ↦ ![α, β, γ] j) ![0, p, q] = u := by
      rw [Finset.centerMass_eq_of_sum_1 Finset.univ ![0, p, q] hsum']
      simpa [Fin.sum_univ_three, add_assoc] using hcomb
    exact hcm ▸ hmem

private theorem zero_mem_aklOctagon : (0 : Point) ∈ aklOctagon := by
  have hsub : ({aklOctagonVertex 0, aklOctagonVertex 4} : Set Point) ⊆
      Set.range aklOctagonVertex := by
    rintro _ (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
  refine convexHull_mono hsub ?_
  rw [convexHull_pair]
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  apply point_ext_iff.mpr
  simp [aklV0, aklV4, PiLp.add_apply, PiLp.smul_apply]

private theorem exists_octant (u : Point) :
    ∃ i : Fin 8, 0 ≤ orient 0 u (aklOctagonVertex (i + 1)) ∧
      0 ≤ orient (aklOctagonVertex i) u 0 := by
  have hs_pos : 0 < Real.sqrt 2 / 2 := by positivity
  by_cases hy : 0 ≤ u 1
  · by_cases hx : 0 ≤ u 0
    · by_cases hxy : u 0 ≤ u 1
      · refine ⟨2, ?_, ?_⟩
        · change 0 ≤ orient 0 u (aklOctagonVertex 3)
          simp only [orient_eq_cross, aklV3, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
        · simp only [orient_eq_cross, aklV2, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
      · refine ⟨3, ?_, ?_⟩
        · change 0 ≤ orient 0 u (aklOctagonVertex 4)
          simp only [orient_eq_cross, aklV4, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
        · simp only [orient_eq_cross, aklV3, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
    · by_cases hxy : u 0 + u 1 ≤ 0
      · refine ⟨0, ?_, ?_⟩
        · change 0 ≤ orient 0 u (aklOctagonVertex 1)
          simp only [orient_eq_cross, aklV1, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
        · simp only [orient_eq_cross, aklV0, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
      · refine ⟨1, ?_, ?_⟩
        · change 0 ≤ orient 0 u (aklOctagonVertex 2)
          simp only [orient_eq_cross, aklV2, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
        · simp only [orient_eq_cross, aklV1, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
  · by_cases hx : 0 ≤ u 0
    · by_cases hxy : 0 ≤ u 0 + u 1
      · refine ⟨4, ?_, ?_⟩
        · change 0 ≤ orient 0 u (aklOctagonVertex 5)
          simp only [orient_eq_cross, aklV5, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
        · simp only [orient_eq_cross, aklV4, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
      · refine ⟨5, ?_, ?_⟩
        · change 0 ≤ orient 0 u (aklOctagonVertex 6)
          simp only [orient_eq_cross, aklV6, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
        · simp only [orient_eq_cross, aklV5, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
    · by_cases hxy : u 1 ≤ u 0
      · refine ⟨6, ?_, ?_⟩
        · change 0 ≤ orient 0 u (aklOctagonVertex 7)
          simp only [orient_eq_cross, aklV7, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
        · simp only [orient_eq_cross, aklV6, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
      · refine ⟨7, ?_, ?_⟩
        · change 0 ≤ orient 0 u (aklOctagonVertex 0)
          simp only [orient_eq_cross, aklV0, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith
        · simp only [orient_eq_cross, aklV7, mkPoint_zero, mkPoint_one, PiLp.zero_apply]
          nlinarith

private theorem orient_vertex_le_zero_of_zero (j : Fin 8) :
    orient (aklOctagonVertex 0) (aklOctagonVertex j) (aklOctagonVertex 1) ≤ 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases j <;>
    (simp only [orient_eq_cross, aklOctagonVertex, Fin.val_zero, Fin.val_one,
      mkPoint_zero, mkPoint_one]; nlinarith)

private theorem orient_vertex_le_zero (i j : Fin 8) :
    orient (aklOctagonVertex i) (aklOctagonVertex j) (aklOctagonVertex (i + 1)) ≤ 0 := by
  have hrot_pres : ∀ (k : ℕ) (p u q : Point),
      orient ((rotCWLin ^ k) p) ((rotCWLin ^ k) u) ((rotCWLin ^ k) q) = orient p u q := by
    intro k
    induction k with
    | zero => intro p u q; rfl
    | succ k ih =>
      intro p u q
      rw [pow_succ' rotCWLin k, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
        rotCWLin_orient]
      exact ih p u q
  have h := orient_vertex_le_zero_of_zero (j - i)
  rw [← hrot_pres i.val] at h
  rw [rotCWLin_pow_vertex, rotCWLin_pow_vertex, rotCWLin_pow_vertex] at h
  have hof : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have h0 : (0 : Fin 8) + Fin.ofNat 8 i.val = i := by rw [hof, zero_add]
  have h1 : (1 : Fin 8) + Fin.ofNat 8 i.val = i + 1 := by rw [hof, add_comm]
  have hj : (j - i) + Fin.ofNat 8 i.val = j := by rw [hof, sub_add_cancel]
  rw [h0, h1, hj] at h
  exact h

/-- Half-plane characterization of the inscribed regular octagon (`main.tex:803-806`): a planar
point `u` lies in `aklOctagon` if and only if `orient p_i u p_{i+1 mod 8} ≤ 0` for all `i`. -/
theorem mem_aklOctagon_iff_orient_nonpos (u : Point) :
    u ∈ aklOctagon ↔
      ∀ i : Fin 8, orient (aklOctagonVertex i) u (aklOctagonVertex (i + 1)) ≤ 0 := by
  constructor
  · intro hu i
    have hconv : Convex ℝ {v : Point |
        orient (aklOctagonVertex i) v (aklOctagonVertex (i + 1)) ≤ 0} := by
      intro x hx y hy a b ha hb hab
      change orient (aklOctagonVertex i) x (aklOctagonVertex (i + 1)) ≤ 0 at hx
      change orient (aklOctagonVertex i) y (aklOctagonVertex (i + 1)) ≤ 0 at hy
      change orient (aklOctagonVertex i) (a • x + b • y) (aklOctagonVertex (i + 1)) ≤ 0
      rw [orient_affine_mid (aklOctagonVertex i) (aklOctagonVertex (i + 1)) x y hab]
      nlinarith
    refine convexHull_min ?_ hconv hu
    rintro _ ⟨j, rfl⟩
    exact orient_vertex_le_zero i j
  · intro hall
    rcases exists_octant u with ⟨i, h2, h3⟩
    have htri : u ∈ convexHull ℝ ({0, aklOctagonVertex i, aklOctagonVertex (i + 1)} : Set Point) :=
      (mem_triangle_zero_iff i u).mpr ⟨hall i, h2, h3⟩
    have hsub : ({0, aklOctagonVertex i, aklOctagonVertex (i + 1)} : Set Point) ⊆ aklOctagon := by
      rintro v (rfl | rfl | rfl)
      · exact zero_mem_aklOctagon
      · exact subset_convexHull ℝ _ ⟨i, rfl⟩
      · exact subset_convexHull ℝ _ ⟨i + 1, rfl⟩
    exact convexHull_min hsub (convex_convexHull ℝ _) htri

/-- Triangulation of the inscribed regular octagon into eight congruent radial triangles
`convexHull ℝ {0, p_i, p_{i+1 mod 8}}`. -/
theorem aklOctagon_eq_iUnion_triangles :
    aklOctagon =
      ⋃ i : Fin 8,
        convexHull ℝ ({0, aklOctagonVertex i, aklOctagonVertex (i + 1)} : Set Point) := by
  ext u
  simp only [Set.mem_iUnion]
  constructor
  · intro hu
    have hall := (mem_aklOctagon_iff_orient_nonpos u).mp hu
    rcases exists_octant u with ⟨i, h2, h3⟩
    exact ⟨i, (mem_triangle_zero_iff i u).mpr ⟨hall i, h2, h3⟩⟩
  · rintro ⟨i, hi⟩
    have hsub : ({0, aklOctagonVertex i, aklOctagonVertex (i + 1)} : Set Point) ⊆ aklOctagon := by
      rintro v (rfl | rfl | rfl)
      · exact zero_mem_aklOctagon
      · exact subset_convexHull ℝ _ ⟨i, rfl⟩
      · exact subset_convexHull ℝ _ ⟨i + 1, rfl⟩
    exact convexHull_min hsub (convex_convexHull ℝ _) hi

private theorem not_both_orient_pos_zero {u : Point} (hu : u 0 ^ 2 + u 1 ^ 2 ≤ 1)
    {j : Fin 8} (hj : j ≠ 0)
    (h0 : 0 < orient (aklOctagonVertex 0) u (aklOctagonVertex 1))
    (hj' : 0 < orient (aklOctagonVertex j) u (aklOctagonVertex (j + 1))) : False := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  simp only [orient_eq_cross, aklV0, aklV1, mkPoint_zero, mkPoint_one] at h0
  fin_cases j
  · exact hj rfl
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one] at hj'
    nlinarith [sq_nonneg (u 0 + Real.sqrt 2 / 2), sq_nonneg (u 1 - Real.sqrt 2 / 2)]
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one] at hj'
    set a := -(Real.sqrt 2 / 2) * u 0 + (1 - Real.sqrt 2 / 2) * u 1
    set b := (1 - Real.sqrt 2 / 2) * u 0 + (Real.sqrt 2 / 2) * u 1
    have ha : Real.sqrt 2 / 2 < a := by dsimp only [a]; linarith
    have hb : Real.sqrt 2 / 2 < b := by dsimp only [b]; linarith
    have hsum_sq : a ^ 2 + b ^ 2 = (2 - Real.sqrt 2) * (u 0 ^ 2 + u 1 ^ 2) := by
      dsimp only [a, b]; nlinarith
    have hgt : 1 < a ^ 2 + b ^ 2 := by nlinarith
    have hle : (2 - Real.sqrt 2) * (u 0 ^ 2 + u 1 ^ 2) ≤ 2 - Real.sqrt 2 := by nlinarith
    linarith
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one] at hj'
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 1)]
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one] at hj'
    nlinarith
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one] at hj'
    nlinarith [sq_nonneg (u 0 + 1), sq_nonneg (u 1)]
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one] at hj'
    set a := -(Real.sqrt 2 / 2) * u 0 + (1 - Real.sqrt 2 / 2) * u 1
    set b := -(1 - Real.sqrt 2 / 2) * u 0 - (Real.sqrt 2 / 2) * u 1
    have ha : Real.sqrt 2 / 2 < a := by dsimp only [a]; linarith
    have hb : Real.sqrt 2 / 2 < b := by dsimp only [b]; linarith
    have hsum_sq : a ^ 2 + b ^ 2 = (2 - Real.sqrt 2) * (u 0 ^ 2 + u 1 ^ 2) := by
      dsimp only [a, b]; nlinarith
    have hgt : 1 < a ^ 2 + b ^ 2 := by nlinarith
    have hle : (2 - Real.sqrt 2) * (u 0 ^ 2 + u 1 ^ 2) ≤ 2 - Real.sqrt 2 := by nlinarith
    linarith
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one] at hj'
    nlinarith [sq_nonneg (u 0 + 1), sq_nonneg (u 1)]

/-- Unique exterior-sector partition on the unit disk (`main.tex:803-806`): every point `u` in the
closed unit disk outside `aklOctagon` satisfies `orient p_i u p_{i+1 mod 8} > 0` for precisely one
index `i : Fin 8`. -/
theorem disk_exterior_unique_orient_pos {u : Point}
    (hu : u ∈ Metric.closedBall (0 : Point) 1) (hout : u ∉ aklOctagon) :
    ∃! i : Fin 8, 0 < orient (aklOctagonVertex i) u (aklOctagonVertex (i + 1)) := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have h1 : ‖u‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg u]
    rw [norm_sq_eq] at h1
    linarith
  have hex : ∃ i : Fin 8, 0 < orient (aklOctagonVertex i) u (aklOctagonVertex (i + 1)) := by
    by_contra hnot
    push Not at hnot
    exact hout ((mem_aklOctagon_iff_orient_nonpos u).mpr hnot)
  rcases hex with ⟨i, hi⟩
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  have hrot_pres : ∀ (k : ℕ) (p v q : Point),
      orient ((rotCWLin ^ k) p) ((rotCWLin ^ k) v) ((rotCWLin ^ k) q) = orient p v q := by
    intro k
    induction k with
    | zero => intro p v q; rfl
    | succ k ih =>
      intro p v q
      rw [pow_succ' rotCWLin k, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
        rotCWLin_orient]
      exact ih p v q
  have hrot_sq : ∀ (k : ℕ) (v : Point),
      ((rotCWLin ^ k) v 0) ^ 2 + ((rotCWLin ^ k) v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ' rotCWLin k, mul_apply_eq_comp, rotCWLin_norm_sq]
      exact ih v
  let k : ℕ := (8 - i.val) % 8
  let kf : Fin 8 := Fin.ofNat 8 k
  set v : Point := (rotCWLin ^ k) u
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
    dsimp only [v]
    rw [hrot_sq k u]
    exact hsq
  have hk_add : i + kf = 0 := by
    fin_cases i <;> decide
  have hi0 : 0 < orient (aklOctagonVertex 0) v (aklOctagonVertex 1) := by
    have h := hrot_pres k (aklOctagonVertex i) u (aklOctagonVertex (i + 1))
    rw [rotCWLin_pow_vertex, rotCWLin_pow_vertex] at h
    change orient (aklOctagonVertex (i + kf)) v (aklOctagonVertex (i + 1 + kf)) = _ at h
    have hk1 : i + 1 + kf = 1 := by
      calc i + 1 + kf = (i + kf) + 1 := by abel
        _ = 1 := by rw [hk_add, zero_add]
    rw [hk_add, hk1] at h
    linarith
  have hj0 : 0 < orient (aklOctagonVertex (j + kf)) v (aklOctagonVertex ((j + kf) + 1)) := by
    have h := hrot_pres k (aklOctagonVertex j) u (aklOctagonVertex (j + 1))
    rw [rotCWLin_pow_vertex, rotCWLin_pow_vertex] at h
    change orient (aklOctagonVertex (j + kf)) v (aklOctagonVertex (j + 1 + kf)) = _ at h
    have hjk : j + 1 + kf = (j + kf) + 1 := by abel
    rw [hjk] at h
    linarith
  have hjk_ne : j + kf ≠ 0 := by
    intro heq
    apply hne
    calc j = j + kf - kf := by abel
      _ = 0 - kf := by rw [heq]
      _ = i + kf - kf := by rw [hk_add]
      _ = i := by abel
  exact not_both_orient_pos_zero hv_sq hjk_ne hi0 hj0

/-! ### Section 6: Exact Lebesgue Area `2√2` and Unit-Disk Ratio (`main.tex:801-802`) -/

private def stdTriangle : Set Point :=
  convexHull ℝ ({0, mkPoint 1 0, mkPoint 0 1} : Set Point)

private theorem stdTriangle_eq :
    stdTriangle = {p : Point | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro p (rfl | rfl | rfl) <;> simp
    · intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.1, hy.1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.2.1, hy.2.1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.2.2, hy.2.2]
  · intro p ⟨h0, h1, hsum⟩
    have hsum' : ∑ j ∈ (Finset.univ : Finset (Fin 3)), ![1 - p 0 - p 1, p 0, p 1] j = 1 := by
      simp [Fin.sum_univ_three]
      ring
    have hmem : Finset.univ.centerMass (fun j : Fin 3 ↦ ![1 - p 0 - p 1, p 0, p 1] j)
        ![0, mkPoint 1 0, mkPoint 0 1] ∈ stdTriangle := by
      refine Finset.centerMass_mem_convexHull Finset.univ (fun j _ ↦ ?_) ?_ (fun j _ ↦ ?_)
      · fin_cases j <;> dsimp <;> linarith
      · rw [hsum']; norm_num
      · fin_cases j <;> simp
    have hcm : Finset.univ.centerMass (fun j : Fin 3 ↦ ![1 - p 0 - p 1, p 0, p 1] j)
        ![0, mkPoint 1 0, mkPoint 0 1] = p := by
      rw [Finset.centerMass_eq_of_sum_1 Finset.univ ![0, mkPoint 1 0, mkPoint 0 1] hsum']
      apply point_ext_iff.mpr
      simp [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply]
    exact hcm ▸ hmem

private theorem volume_line_ker_eq_zero (a b : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) :
    volume {p : Point | a * p 0 + b * p 1 = 0} = 0 := by
  let f : Point →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ a * p 0 + b * p 1
      map_add' := fun _ _ ↦ by simp [PiLp.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp [PiLp.smul_apply]; ring }
  have hset : {p : Point | a * p 0 + b * p 1 = 0} = (LinearMap.ker f : Set Point) := rfl
  rw [hset]
  refine Measure.addHaar_submodule volume (LinearMap.ker f) fun htop ↦ ?_
  rcases hne with ha | hb
  · have hmem : mkPoint 1 0 ∈ LinearMap.ker f := htop.symm ▸ trivial
    change a * (mkPoint 1 0) 0 + b * (mkPoint 1 0) 1 = 0 at hmem
    simp only [mkPoint_zero, mkPoint_one, mul_one, mul_zero, add_zero] at hmem
    exact ha hmem
  · have hmem : mkPoint 0 1 ∈ LinearMap.ker f := htop.symm ▸ trivial
    change a * (mkPoint 0 1) 0 + b * (mkPoint 0 1) 1 = 0 at hmem
    simp only [mkPoint_zero, mkPoint_one, mul_one, mul_zero, zero_add] at hmem
    exact hb hmem

private theorem volume_unitSquare :
    volume {p : Point | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let box : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
  have hmeas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpre : e ⁻¹' box = {p : Point | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1} := by
    ext p
    simp only [Set.mem_preimage, box, Set.mem_univ_pi, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · intro ⟨h0, h1⟩ i; fin_cases i <;> assumption
  rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]

private theorem volume_stdTriangle : volume stdTriangle = ENNReal.ofReal (1 / 2) := by
  let Q : Set Point := {p : Point | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}
  let g : Point →ᵃ[ℝ] Point := AffineMap.homothety (mkPoint (1 / 2) (1 / 2)) (-1 : ℝ)
  have hg_apply : ∀ p : Point, g p 0 = 1 - p 0 ∧ g p 1 = 1 - p 1 := by
    intro p
    simp only [g, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPoint_zero, mkPoint_one]
    constructor <;> ring
  have hg_img : g '' stdTriangle =
      {p : Point | p 0 ≤ 1 ∧ p 1 ≤ 1 ∧ 1 ≤ p 0 + p 1} := by
    ext p
    simp only [Set.mem_image, stdTriangle_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨h0, h1, hsum⟩, rfl⟩
      have ⟨hg0, hg1⟩ := hg_apply q
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, hsum⟩
      refine ⟨mkPoint (1 - p 0) (1 - p 1), ?_, ?_⟩
      · simp only [mkPoint_zero, mkPoint_one]
        exact ⟨by linarith, by linarith, by linarith⟩
      · apply point_ext_iff.mpr
        have ⟨hg0, hg1⟩ := hg_apply (mkPoint (1 - p 0) (1 - p 1))
        simp only [mkPoint_zero, mkPoint_one] at hg0 hg1
        exact ⟨by linarith, by linarith⟩
  have hunion : stdTriangle ∪ g '' stdTriangle = Q := by
    rw [hg_img, stdTriangle_eq]
    ext p
    simp only [Set.mem_union, Q, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro (⟨h0, h1, hsum⟩ | ⟨h0, h1, hsum⟩)
      · exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩
      · exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h1⟩⟩
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
      rcases le_total (p 0 + p 1) 1 with hle | hge
      · exact Or.inl ⟨h0, h2, hle⟩
      · exact Or.inr ⟨h1, h3, hge⟩
  have hinter_zero : volume (stdTriangle ∩ g '' stdTriangle) = 0 := by
    let haff : Point →ᵃ[ℝ] Point := AffineMap.homothety (mkPoint (1 / 2) 0) (-1 : ℝ)
    have hh_apply : ∀ p : Point, haff p 0 = 1 - p 0 ∧ haff p 1 = -p 1 := by
      intro p
      simp only [haff, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPoint_zero, mkPoint_one]
      constructor <;> ring
    have hsub : stdTriangle ∩ g '' stdTriangle ⊆
        haff '' {p : Point | 1 * p 0 + 1 * p 1 = 0} := by
      rintro p ⟨hp1, hp2⟩
      rw [stdTriangle_eq] at hp1
      rw [hg_img] at hp2
      refine ⟨mkPoint (1 - p 0) (-p 1), ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, mkPoint_zero, mkPoint_one]
        linarith [hp1.2.2, hp2.2.2]
      · apply point_ext_iff.mpr
        have ⟨h0, h1⟩ := hh_apply (mkPoint (1 - p 0) (-p 1))
        simp only [mkPoint_zero, mkPoint_one] at h0 h1
        exact ⟨by linarith, by linarith⟩
    refine measure_mono_null hsub ?_
    rw [Measure.addHaar_image_homothety, volume_line_ker_eq_zero 1 1 (Or.inl one_ne_zero), mul_zero]
  have hvol_g : volume (g '' stdTriangle) = volume stdTriangle := by
    rw [Measure.addHaar_image_homothety]
    simp
  have hcomp_std : IsCompact stdTriangle := by
    have hfin : ({0, mkPoint 1 0, mkPoint 0 1} : Set Point).Finite := by simp
    exact hfin.isCompact_convexHull (𝕜 := ℝ)
  have hg_cont : Continuous g := by
    have hfun : (g : Point → Point) = fun p ↦ (-1 : ℝ) • (p - mkPoint (1 / 2) (1 / 2)) +
        mkPoint (1 / 2) (1 / 2) := by
      funext p
      simp [g, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    rw [hfun]
    fun_prop
  have hmeas2 : MeasurableSet (g '' stdTriangle) := (hcomp_std.image hg_cont).measurableSet
  have hadd : volume Q = volume stdTriangle + volume (g '' stdTriangle) := by
    rw [← hunion, measure_union₀ hmeas2.nullMeasurableSet hinter_zero]
  rw [volume_unitSquare, hvol_g] at hadd
  have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h2 : (2 : ENNReal) * volume stdTriangle = (2 : ENNReal) * ENNReal.ofReal (1 / 2) := by
    rw [two_mul, two_mul, ← hadd, hhalf]
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2

private noncomputable def tri0Lin : Point →ₗ[ℝ] Point where
  toFun u := u 0 • aklOctagonVertex 0 + u 1 • aklOctagonVertex 1
  map_add' u v := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' c u := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

private theorem tri0Lin_det : LinearMap.det tri0Lin = -(Real.sqrt 2 / 2) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b tri0Lin 0 0 = -1 := by
    simp [b, LinearMap.toMatrix_apply, tri0Lin, aklOctagonVertex]
  have h01 : LinearMap.toMatrix b b tri0Lin 0 1 = -(Real.sqrt 2 / 2) := by
    simp [b, LinearMap.toMatrix_apply, tri0Lin, aklOctagonVertex]
  have h10 : LinearMap.toMatrix b b tri0Lin 1 0 = 0 := by
    simp [b, LinearMap.toMatrix_apply, tri0Lin, aklOctagonVertex]
  have h11 : LinearMap.toMatrix b b tri0Lin 1 1 = Real.sqrt 2 / 2 := by
    simp [b, LinearMap.toMatrix_apply, tri0Lin, aklOctagonVertex]
  rw [h00, h01, h10, h11]
  ring

private theorem volume_octant_triangle (i : Fin 8) :
    volume (convexHull ℝ ({0, aklOctagonVertex i, aklOctagonVertex (i + 1)} : Set Point)) =
      ENNReal.ofReal (Real.sqrt 2 / 4) := by
  let f : Point →ₗ[ℝ] Point := (rotCWLin ^ i.val).comp tri0Lin
  have himg : f '' stdTriangle =
      convexHull ℝ ({0, aklOctagonVertex i, aklOctagonVertex (i + 1)} : Set Point) := by
    unfold stdTriangle
    rw [LinearMap.image_convexHull]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hf0 : f 0 = 0 := map_zero f
    have hf1 : f (mkPoint 1 0) = aklOctagonVertex i := by
      dsimp only [f, LinearMap.comp_apply]
      have ht : tri0Lin (mkPoint 1 0) = aklOctagonVertex 0 := by
        simp [tri0Lin]
      rw [ht, rotCWLin_pow_vertex]
      congr 1
      rw [zero_add]
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hf2 : f (mkPoint 0 1) = aklOctagonVertex (i + 1) := by
      dsimp only [f, LinearMap.comp_apply]
      have ht : tri0Lin (mkPoint 0 1) = aklOctagonVertex 1 := by
        simp [tri0Lin]
      rw [ht, rotCWLin_pow_vertex]
      congr 1
      have hof : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [hof, add_comm]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · exact Or.inl hf0
      · exact Or.inr (Or.inl hf1)
      · exact Or.inr (Or.inr hf2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, hf0⟩
      · exact ⟨mkPoint 1 0, Or.inr (Or.inl rfl), hf1⟩
      · exact ⟨mkPoint 0 1, Or.inr (Or.inr rfl), hf2⟩
  have hdet : LinearMap.det f = -(Real.sqrt 2 / 2) := by
    dsimp only [f]
    rw [LinearMap.det_comp, map_pow, rotCWLin_det, one_pow, one_mul, tri0Lin_det]
  rw [← himg, Measure.addHaar_image_linearMap, hdet, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2 / 2), volume_stdTriangle,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private noncomputable def octantIdx (p : Point) : Fin 8 :=
  if 0 ≤ p 1 then
    if 0 ≤ p 0 then
      if p 0 ≤ p 1 then 2 else 3
    else
      if p 0 + p 1 ≤ 0 then 0 else 1
  else
    if 0 ≤ p 0 then
      if 0 ≤ p 0 + p 1 then 4 else 5
    else
      if p 1 ≤ p 0 then 6 else 7

private theorem octant_unique_off_lines {p : Point}
    (hx : p 0 ≠ 0) (hy : p 1 ≠ 0) (hxy : p 0 + p 1 ≠ 0) (hxmy : p 0 - p 1 ≠ 0)
    {i : Fin 8}
    (h2 : 0 ≤ orient 0 p (aklOctagonVertex (i + 1)))
    (h3 : 0 ≤ orient (aklOctagonVertex i) p 0) :
    i = octantIdx p := by
  have hs_pos : 0 < Real.sqrt 2 / 2 := by positivity
  unfold octantIdx
  fin_cases i
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one, PiLp.zero_apply] at h2 h3
    have hpy : 0 < p 1 := lt_of_le_of_ne (by linarith) hy.symm
    have hpxy : p 0 + p 1 < 0 := lt_of_le_of_ne (by nlinarith) hxy
    have hpx : p 0 < 0 := by linarith
    simp [hpy.le, not_le.mpr hpx, hpxy.le]
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one, PiLp.zero_apply] at h2 h3
    have hpx : p 0 < 0 := lt_of_le_of_ne (by linarith) hx
    have hpxy : 0 < p 0 + p 1 := lt_of_le_of_ne (by nlinarith) hxy.symm
    have hpy : 0 < p 1 := by linarith
    simp [hpy.le, not_le.mpr hpx, not_le.mpr hpxy]
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one, PiLp.zero_apply] at h2 h3
    have hpx : 0 < p 0 := lt_of_le_of_ne (by linarith) hx.symm
    have hpxmy : p 0 - p 1 < 0 := lt_of_le_of_ne (by nlinarith) hxmy
    have hpy : 0 < p 1 := by linarith
    simp [hpy.le, hpx.le, show p 0 ≤ p 1 by linarith]
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one, PiLp.zero_apply] at h2 h3
    have hpy : 0 < p 1 := lt_of_le_of_ne (by linarith) hy.symm
    have hpxmy : 0 < p 0 - p 1 := lt_of_le_of_ne (by nlinarith) hxmy.symm
    have hpx : 0 < p 0 := by linarith
    simp [hpy.le, hpx.le, not_le.mpr (show p 1 < p 0 by linarith)]
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one, PiLp.zero_apply] at h2 h3
    have hpy : p 1 < 0 := lt_of_le_of_ne (by linarith) hy
    have hpxy : 0 < p 0 + p 1 := lt_of_le_of_ne (by nlinarith) hxy.symm
    have hpx : 0 < p 0 := by linarith
    simp [not_le.mpr hpy, hpx.le, hpxy.le]
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one, PiLp.zero_apply] at h2 h3
    have hpx : 0 < p 0 := lt_of_le_of_ne (by linarith) hx.symm
    have hpxy : p 0 + p 1 < 0 := lt_of_le_of_ne (by nlinarith) hxy
    have hpy : p 1 < 0 := by linarith
    simp [not_le.mpr hpy, hpx.le, not_le.mpr hpxy]
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one, PiLp.zero_apply] at h2 h3
    have hpx : p 0 < 0 := lt_of_le_of_ne (by linarith) hx
    have hpxmy : 0 < p 0 - p 1 := lt_of_le_of_ne (by nlinarith) hxmy.symm
    have hpy : p 1 < 0 := by linarith
    simp [not_le.mpr hpy, not_le.mpr hpx, show p 1 ≤ p 0 by linarith]
  · simp only [orient_eq_cross, aklOctagonVertex, Fin.val_add, Fin.val_one,
      mkPoint_zero, mkPoint_one, PiLp.zero_apply] at h2 h3
    have hpy : p 1 < 0 := lt_of_le_of_ne (by linarith) hy
    have hpxmy : p 0 - p 1 < 0 := lt_of_le_of_ne (by nlinarith) hxmy
    have hpx : p 0 < 0 := by linarith
    simp [not_le.mpr hpy, not_le.mpr hpx, not_le.mpr (show p 0 < p 1 by linarith)]

private theorem octant_triangles_aeDisjoint {i j : Fin 8} (hne : i ≠ j) :
    AEDisjoint volume
      (convexHull ℝ ({0, aklOctagonVertex i, aklOctagonVertex (i + 1)} : Set Point))
      (convexHull ℝ ({0, aklOctagonVertex j, aklOctagonVertex (j + 1)} : Set Point)) := by
  let bad : Set Point :=
    {p : Point | 1 * p 0 + 0 * p 1 = 0} ∪
    {p : Point | 0 * p 0 + 1 * p 1 = 0} ∪
    {p : Point | 1 * p 0 + 1 * p 1 = 0} ∪
    {p : Point | 1 * p 0 + (-1) * p 1 = 0}
  have hbad_zero : volume bad = 0 := by
    have h1 := volume_line_ker_eq_zero 1 0 (Or.inl one_ne_zero)
    have h2 := volume_line_ker_eq_zero 0 1 (Or.inr one_ne_zero)
    have h3 := volume_line_ker_eq_zero 1 1 (Or.inl one_ne_zero)
    have h4 := volume_line_ker_eq_zero 1 (-1) (Or.inl one_ne_zero)
    exact measure_union_null (measure_union_null (measure_union_null h1 h2) h3) h4
  refine measure_mono_null ?_ hbad_zero
  intro p ⟨hpi, hpj⟩
  have ⟨_, hi2, hi3⟩ := (mem_triangle_zero_iff i p).mp hpi
  have ⟨_, hj2, hj3⟩ := (mem_triangle_zero_iff j p).mp hpj
  by_contra hnot
  simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
  rcases hnot with ⟨⟨⟨hx0, hy0⟩, hxy0⟩, hxmy0⟩
  have hx : p 0 ≠ 0 := by intro h; exact hx0 (by linarith)
  have hy : p 1 ≠ 0 := by intro h; exact hy0 (by linarith)
  have hxy : p 0 + p 1 ≠ 0 := by intro h; exact hxy0 (by linarith)
  have hxmy : p 0 - p 1 ≠ 0 := by intro h; exact hxmy0 (by linarith)
  have hi := octant_unique_off_lines hx hy hxy hxmy hi2 hi3
  have hj := octant_unique_off_lines hx hy hxy hxmy hj2 hj3
  exact hne (hi.trans hj.symm)

/-- Exact Lebesgue area of the inscribed regular octagon equals `2√2` (`main.tex:801-802`). -/
theorem volume_aklOctagon : volume aklOctagon = ENNReal.ofReal (2 * Real.sqrt 2) := by
  have hunion : aklOctagon =
      ⋃ i ∈ (Finset.univ : Finset (Fin 8)),
        convexHull ℝ ({0, aklOctagonVertex i, aklOctagonVertex (i + 1)} : Set Point) := by
    rw [aklOctagon_eq_iUnion_triangles]
    ext p
    simp
  rw [hunion, measure_biUnion_finset₀]
  · simp_rw [volume_octant_triangle]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h8 : ((8 : ℕ) : ENNReal) = ENNReal.ofReal 8 := by norm_num
    rw [h8, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · intro i _ j _ hne
    exact octant_triangles_aeDisjoint hne
  · intro i _
    have hfin : ({0, aklOctagonVertex i, aklOctagonVertex (i + 1)} : Set Point).Finite := by simp
    exact (hfin.isCompact_convexHull (𝕜 := ℝ)).measurableSet.nullMeasurableSet

/-- Exact Lebesgue area of the closed unit disk in `Point = EuclideanSpace ℝ (Fin 2)` equals `π`. -/
theorem volume_unitDisk :
    volume (Metric.closedBall (0 : Point) 1) = ENNReal.ofReal Real.pi := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  simp

/-- Numerical fraction of the unit disk covered by the inscribed regular octagon:
`89% < 2√2 / π < 91%` (`≈ 90%`, `main.tex:802`). -/
theorem aklOctagon_area_ratio_bounds :
    (89 : ℝ) / 100 < 2 * Real.sqrt 2 / Real.pi ∧
    2 * Real.sqrt 2 / Real.pi < (91 : ℝ) / 100 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hs_lo : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs_hi : Real.sqrt 2 < (1.415 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hpi_pos]
    nlinarith
  · rw [div_lt_div_iff₀ hpi_pos (by norm_num)]
    nlinarith

/-- Non-degenerate witness on the unit disk and inscribed regular octagon: the origin lies inside
`aklOctagon`, while `u = (19/20, 3/10)` lies inside the unit disk outside `aklOctagon`, with
`i = 3` (edge `p₄ → p₅`) as its unique positive-orientation exterior sector. -/
theorem aklOctagon_nonvacuity_witness :
    let u : Point := mkPoint (19 / 20) (3 / 10)
    (0 : Point) ∈ aklOctagon ∧
    u ∈ Metric.closedBall (0 : Point) 1 ∧
    u ∉ aklOctagon ∧
    (0 < orient (aklOctagonVertex 3) u (aklOctagonVertex 4) ∧
      ∀ j : Fin 8, 0 < orient (aklOctagonVertex j) u (aklOctagonVertex (j + 1)) → j = 3) := by
  intro u
  have hs_lo : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 2 < (1.42 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu_ball : u ∈ Metric.closedBall (0 : Point) 1 := by
    rw [Metric.mem_closedBall, dist_eq_sqrt]
    simp only [u, mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]
    rw [Real.sqrt_le_one]
    norm_num
  have hpos3 : 0 < orient (aklOctagonVertex 3) u (aklOctagonVertex 4) := by
    simp only [orient_eq_cross, aklV3, aklV4, u, mkPoint_zero, mkPoint_one]
    nlinarith
  have hu_out : u ∉ aklOctagon := fun h ↦ by
    have hle := (mem_aklOctagon_iff_orient_nonpos u).mp h 3
    exact not_lt.mpr hle hpos3
  have huniq := disk_exterior_unique_orient_pos hu_ball hu_out
  rcases huniq with ⟨i, _, hiu⟩
  have hi3 : i = 3 := (hiu 3 hpos3).symm
  refine ⟨zero_mem_aklOctagon, hu_ball, hu_out, hpos3, fun j hj ↦ ?_⟩
  exact (hiu j hj).trans hi3

end Papers.arxiv_2510_09417
