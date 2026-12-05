module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2505_04048.Stability0D

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Persistent Homology Transform (Section 4.1)

This module formalizes Section 4.1 of Munch–Wang–Wenk (`arXiv:2505.04048`):

- Planar geometric simplicial complexes `Geometry.SimplicialComplex ℝ Plane` (`Plane = ℝ²`),
  1-skeleton `oneSkeleton`, lower-star subcomplex `lowerStarSubcomplex`, and geometric sublevel
  set `geomSublevel`.
- Geometric-combinatorial `π₀` equivalence (`geomSublevelPi0Equiv`) showing that the geometric
  sublevel set `h_ω⁻¹(-∞, a]` and the lower-star sublevel graph have canonically isomorphic `π₀`
  sets naturally in `a` (`main.tex` L717–L726).
- **Definition 4.1 (`pht`)**: the 0-dimensional Persistent Homology Transform.
- **Definition 4.2 (`integratedBottleneckDist`, `integratedFullBottleneckDist`)**: the
  integrated bottleneck distance over `θ ∈ [0, 2π]`, together
  with Lipschitz continuity and `IntervalIntegrable` proofs.
- **Proposition 4.3 (`main.tex` L783–L789)** sharp repairs:
  - `pht_stability_l2` and `pht_full_stability_l2`: sharp Euclidean `L₂` bound `2π · max ‖f₁-f₂‖₂`.
  - `pht_stability_linf_sharp` and `pht_full_stability_linf_sharp`: sharp `L∞` bound
    `8 · max ‖f₁-f₂‖_∞`.
  (Counterexamples to the literal `2π · L∞` statement are proved in `PHTCounterexample.lean`.)
- Ellipse parameterization of persistence points `(h_ω(v_a), h_ω(v_b))` and their diagonal
  projections (`main.tex` L800–L814).
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Planar Geometry and Height Functions -/

/-- The Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in `Plane`. -/
def mkPlane (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

theorem mkPlane_apply_zero (x y : ℝ) : (mkPlane x y) 0 = x := by
  simp [mkPlane]

theorem mkPlane_apply_one (x y : ℝ) : (mkPlane x y) 1 = y := by
  simp [mkPlane]

/-- Unit direction vector `ω(θ) = (cos θ, sin θ) ∈ S¹ ⊂ ℝ²`. -/
noncomputable def unitVec (θ : ℝ) : Plane :=
  mkPlane (Real.cos θ) (Real.sin θ)

theorem unitVec_apply_zero (θ : ℝ) : (unitVec θ) 0 = Real.cos θ := by
  simp [unitVec, mkPlane_apply_zero]

theorem unitVec_apply_one (θ : ℝ) : (unitVec θ) 1 = Real.sin θ := by
  simp [unitVec, mkPlane_apply_one]

/-- Every `unitVec θ` has unit Euclidean norm. -/
theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, unitVec_apply_zero, unitVec_apply_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Height function `h_ω(x) = ⟪x, ω⟫` in direction `ω ∈ ℝ²` (`main.tex` L710–L715). -/
noncomputable def heightFn (ω x : Plane) : ℝ :=
  inner ℝ x ω

/-- Explicit coordinate formula `h_{ω(θ)}(x) = x₀ cos θ + x₁ sin θ`. -/
theorem heightFn_unitVec (θ : ℝ) (x : Plane) :
    heightFn (unitVec θ) x = x 0 * Real.cos θ + x 1 * Real.sin θ := by
  unfold heightFn
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial,
    unitVec_apply_zero, unitVec_apply_one]
  change Real.cos θ * x 0 + Real.sin θ * x 1 = _
  ring

/-- `heightFn ω` is additive in `x`. -/
theorem heightFn_add (ω x y : Plane) : heightFn ω (x + y) = heightFn ω x + heightFn ω y :=
  inner_add_left x y ω

/-- `heightFn ω` is linear in `x` under scalar multiplication. -/
theorem heightFn_smul (ω : Plane) (c : ℝ) (x : Plane) :
    heightFn ω (c • x) = c * heightFn ω x := by
  unfold heightFn
  rw [inner_smul_left]
  simp

/-- `heightFn ω` vanishes at `0`. -/
theorem heightFn_zero (ω : Plane) : heightFn ω 0 = 0 :=
  inner_zero_left ω

/-- `heightFn ω` is continuous in `x`. -/
theorem continuous_heightFn (ω : Plane) : Continuous (heightFn ω) :=
  continuous_id.inner continuous_const

/-- The coordinatewise `L∞` norm `max |x₀| |x₁|` on `ℝ²`. -/
def planeLinfNorm (x : Plane) : ℝ :=
  max |x 0| |x 1|

theorem planeLinfNorm_nonneg (x : Plane) : 0 ≤ planeLinfNorm x :=
  le_max_of_le_left (abs_nonneg _)

theorem planeLinfNorm_zero : planeLinfNorm 0 = 0 := by
  unfold planeLinfNorm
  simp

theorem planeLinfNorm_mkPlane (x y : ℝ) : planeLinfNorm (mkPlane x y) = max |x| |y| := by
  simp [planeLinfNorm, mkPlane_apply_zero, mkPlane_apply_one]

theorem planeLinfNorm_sub_mkPlane (x₁ y₁ x₂ y₂ : ℝ) :
    planeLinfNorm (mkPlane x₁ y₁ - mkPlane x₂ y₂) = max |x₁ - x₂| |y₁ - y₂| := by
  unfold planeLinfNorm
  simp [PiLp.sub_apply, mkPlane_apply_zero, mkPlane_apply_one]

/-- Cauchy–Schwarz bound for height differences in Euclidean `L₂` norm:
`|h_{ω(θ)}(x) - h_{ω(θ)}(y)| ≤ ‖x - y‖₂`. -/
theorem abs_heightFn_sub_le_norm (θ : ℝ) (x y : Plane) :
    |heightFn (unitVec θ) x - heightFn (unitVec θ) y| ≤ ‖x - y‖ := by
  unfold heightFn
  rw [← inner_sub_left]
  calc
    |inner ℝ (x - y) (unitVec θ)| ≤ ‖x - y‖ * ‖unitVec θ‖ := abs_real_inner_le_norm _ _
    _ = ‖x - y‖ := by rw [norm_unitVec, mul_one]

/-- Sharp pointwise `L∞` bound for height differences:
`|h_{ω(θ)}(x) - h_{ω(θ)}(y)| ≤ (|cos θ| + |sin θ|) · ‖x - y‖_∞`. -/
theorem abs_heightFn_sub_le_linf (θ : ℝ) (x y : Plane) :
    |heightFn (unitVec θ) x - heightFn (unitVec θ) y| ≤
      (|Real.cos θ| + |Real.sin θ|) * planeLinfNorm (x - y) := by
  rw [heightFn_unitVec, heightFn_unitVec]
  have heq : (x 0 * Real.cos θ + x 1 * Real.sin θ) - (y 0 * Real.cos θ + y 1 * Real.sin θ) =
      (x - y) 0 * Real.cos θ + (x - y) 1 * Real.sin θ := by
    simp [PiLp.sub_apply]; ring
  rw [heq]
  have h1 : |(x - y) 0| ≤ planeLinfNorm (x - y) := le_max_left _ _
  have h2 : |(x - y) 1| ≤ planeLinfNorm (x - y) := le_max_right _ _
  calc
    |(x - y) 0 * Real.cos θ + (x - y) 1 * Real.sin θ|
      ≤ |(x - y) 0 * Real.cos θ| + |(x - y) 1 * Real.sin θ| := abs_add_le _ _
    _ = |(x - y) 0| * |Real.cos θ| + |(x - y) 1| * |Real.sin θ| := by
      rw [abs_mul, abs_mul]
    _ ≤ planeLinfNorm (x - y) * |Real.cos θ| + planeLinfNorm (x - y) * |Real.sin θ| :=
      add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    _ = (|Real.cos θ| + |Real.sin θ|) * planeLinfNorm (x - y) := by ring

/-- Lipschitz bound in the direction angle `θ`:
`|h_{ω(θ₁)}(x) - h_{ω(θ₂)}(x)| ≤ (|x₀| + |x₁|) · |θ₁ - θ₂|`. -/
theorem abs_heightFn_unitVec_sub_le (θ₁ θ₂ : ℝ) (x : Plane) :
    |heightFn (unitVec θ₁) x - heightFn (unitVec θ₂) x| ≤ (|x 0| + |x 1|) * |θ₁ - θ₂| := by
  rw [heightFn_unitVec, heightFn_unitVec]
  have heq : (x 0 * Real.cos θ₁ + x 1 * Real.sin θ₁) - (x 0 * Real.cos θ₂ + x 1 * Real.sin θ₂) =
      x 0 * (Real.cos θ₁ - Real.cos θ₂) + x 1 * (Real.sin θ₁ - Real.sin θ₂) := by ring
  rw [heq]
  calc
    |x 0 * (Real.cos θ₁ - Real.cos θ₂) + x 1 * (Real.sin θ₁ - Real.sin θ₂)|
      ≤ |x 0 * (Real.cos θ₁ - Real.cos θ₂)| + |x 1 * (Real.sin θ₁ - Real.sin θ₂)| :=
      abs_add_le _ _
    _ = |x 0| * |Real.cos θ₁ - Real.cos θ₂| + |x 1| * |Real.sin θ₁ - Real.sin θ₂| := by
      rw [abs_mul, abs_mul]
    _ ≤ |x 0| * |θ₁ - θ₂| + |x 1| * |θ₁ - θ₂| :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le θ₁ θ₂) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le θ₁ θ₂) (abs_nonneg _))
    _ = (|x 0| + |x 1|) * |θ₁ - θ₂| := by ring

/-- Exact integral `∫₀^{2π} |cos θ| dθ = 4`. -/
theorem integral_abs_cos_two_pi : (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ|) = 4 := by
  have hcont : Continuous (fun θ : ℝ => |Real.cos θ|) := Real.continuous_cos.abs
  have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) = 1 := by
    have heq : Set.EqOn (fun θ => |Real.cos θ|) Real.cos (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_pi_div_two, Real.sin_zero]
    ring
  have h2 : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ|) = 2 := by
    have heq : Set.EqOn (fun θ => |Real.cos θ|) (fun θ => -Real.cos θ)
        (Set.uIcc (Real.pi / 2) (3 * Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, integral_cos]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin3, Real.sin_pi_div_two]
    ring
  have h3 : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) = 1 := by
    have heq : Set.EqOn (fun θ => |Real.cos θ|) Real.cos
        (Set.uIcc (3 * Real.pi / 2) (2 * Real.pi)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hnn : 0 ≤ Real.cos θ := by
        rw [← Real.cos_sub_two_pi θ]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
      exact abs_of_nonneg hnn
    rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_two_pi]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin3]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (3 * Real.pi / 2))
      (hcont.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2)),
    h1, h2, h3]
  norm_num

/-- Exact integral `∫₀^{2π} |sin θ| dθ = 4`. -/
theorem integral_abs_sin_two_pi : (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.sin θ|) = 4 := by
  have hcont : Continuous (fun θ : ℝ => |Real.sin θ|) := Real.continuous_sin.abs
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) = 2 := by
    have heq : Set.EqOn (fun θ => |Real.sin θ|) Real.sin (Set.uIcc 0 Real.pi) := by
      intro θ hθ
      rw [Set.uIcc_of_le (le_of_lt Real.pi_pos)] at hθ
      exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
    rw [intervalIntegral.integral_congr heq, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  have h2 : (∫ θ in Real.pi..(2 * Real.pi), |Real.sin θ|) = 2 := by
    have heq : Set.EqOn (fun θ => |Real.sin θ|) (fun θ => -Real.sin θ)
        (Set.uIcc Real.pi (2 * Real.pi)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hnp : Real.sin θ ≤ 0 := by
        have hsin : Real.sin θ = -Real.sin (θ - Real.pi) := by
          rw [Real.sin_sub_pi, neg_neg]
        rw [hsin]
        exact neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      exact abs_of_nonpos hnp
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, integral_sin,
      Real.cos_pi, Real.cos_two_pi]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 Real.pi) (hcont.intervalIntegrable Real.pi (2 * Real.pi)),
    h1, h2]
  norm_num

/-- Exact integral `∫₀^{2π} (|cos θ| + |sin θ|) dθ = 8`. -/
theorem integral_abs_cos_add_abs_sin :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.cos θ| + |Real.sin θ|)) = 8 := by
  rw [intervalIntegral.integral_add (Real.continuous_cos.abs.intervalIntegrable _ _)
      (Real.continuous_sin.abs.intervalIntegrable _ _),
    integral_abs_cos_two_pi, integral_abs_sin_two_pi]
  norm_num

/-! ## Geometric Simplicial Complexes, Lower-Star Filtration, and `π₀` Equivalence -/

/-- The 1-skeleton graph of a geometric simplicial complex `K` in `ℝ²`. -/
def oneSkeleton (K : Geometry.SimplicialComplex ℝ Plane) : SimpleGraph K.vertices where
  Adj u v := u ≠ v ∧ ({u.1, v.1} : Finset Plane) ∈ K.faces
  symm := ⟨fun _ _ ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [Finset.pair_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Two vertices are adjacent in `oneSkeleton K` iff they are distinct and span a 1-simplex. -/
theorem oneSkeleton_adj_iff (K : Geometry.SimplicialComplex ℝ Plane) (u v : K.vertices) :
    (oneSkeleton K).Adj u v ↔ u ≠ v ∧ ({u.1, v.1} : Finset Plane) ∈ K.faces := by exact Iff.rfl

/-- A geometric simplicial complex with finitely many faces has finitely many vertices. -/
theorem finite_vertices_of_finite_faces (K : Geometry.SimplicialComplex ℝ Plane)
    (hfin : K.faces.Finite) : K.vertices.Finite := by
  rw [K.vertices_eq]
  exact hfin.biUnion fun s _ => s.finite_toSet

/-- The lower-star subcomplex `K_a = {σ ∈ K | ∀ v ∈ σ, f v ≤ a}` (`main.tex` L718–L726). -/
def lowerStarSubcomplex (K : Geometry.SimplicialComplex ℝ Plane) (f : Plane → ℝ) (a : ℝ) :
    Geometry.SimplicialComplex ℝ Plane where
  faces := {s ∈ K.faces | ∀ v ∈ s, f v ≤ a}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, fun t hts htne => ?_⟩
    exact ⟨K.down_closed hs.1 hts htne, fun v hv => hs.2 v (hts hv)⟩
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

/-- The geometric sublevel set `|K|_a = {x ∈ |K| | f x ≤ a}` (`main.tex` L717). -/
def geomSublevel (K : Geometry.SimplicialComplex ℝ Plane) (f : Plane → ℝ) (a : ℝ) : Set Plane :=
  {x ∈ K.space | f x ≤ a}

theorem mem_geomSublevel_iff {K : Geometry.SimplicialComplex ℝ Plane} {f : Plane → ℝ}
    {a : ℝ} {x : Plane} : x ∈ geomSublevel K f a ↔ x ∈ K.space ∧ f x ≤ a := by
  rfl

/-- Helper: every point `x ∈ convexHull ℝ (s : Set Plane)` with `heightFn ω x ≤ a` belongs to a
simplex containing a vertex `v ∈ s` with `heightFn ω v ≤ a`. -/
private theorem exists_vertex_height_le_of_mem_convexHull {s : Finset Plane} {ω x : Plane} {a : ℝ}
    (hx : x ∈ convexHull ℝ (s : Set Plane)) (hxa : heightFn ω x ≤ a) :
    ∃ v ∈ s, heightFn ω v ≤ a := by
  rw [Finset.convexHull_eq] at hx
  rcases hx with ⟨w, hw0, hw1, rfl⟩
  by_contra hgt
  push Not at hgt
  have hsum : a < heightFn ω (s.centerMass w id) := by
    rw [s.centerMass_eq_of_sum_1 id hw1]
    have hlin : heightFn ω (∑ v ∈ s, w v • id v) = ∑ v ∈ s, w v * heightFn ω v := by
      unfold heightFn
      rw [sum_inner]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [inner_smul_left]
    rw [hlin]
    have hlt : ∑ v ∈ s, w v * a < ∑ v ∈ s, w v * heightFn ω v := by
      have hex : ∃ v ∈ s, 0 < w v := by
        by_contra hall
        push Not at hall
        have h0 : ∑ v ∈ s, w v = 0 :=
          Finset.sum_eq_zero fun v hv => le_antisymm (hall v hv) (hw0 v hv)
        linarith
      refine Finset.sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (le_of_lt (hgt v hv))
        (hw0 v hv)) ?_
      obtain ⟨v, hv, hwp⟩ := hex
      exact ⟨v, hv, mul_lt_mul_of_pos_left (hgt v hv) hwp⟩
    rw [← Finset.sum_mul, hw1, one_mul] at hlt
    exact hlt
  linarith

/-- Helper: straight-line segment between two points in a convex subset of `geomSublevel` yields
a `Path` in `geomSublevel`. -/
private theorem joined_geomSublevel_of_mem_convexHull {K : Geometry.SimplicialComplex ℝ Plane}
    {s : Finset Plane} (hs : s ∈ K.faces) {ω x y : Plane} {a : ℝ}
    (hx : x ∈ convexHull ℝ (s : Set Plane)) (hy : y ∈ convexHull ℝ (s : Set Plane))
    (hxa : heightFn ω x ≤ a) (hya : heightFn ω y ≤ a) :
    Joined (⟨x, K.convexHull_subset_space hs hx, hxa⟩ : geomSublevel K (heightFn ω) a)
      ⟨y, K.convexHull_subset_space hs hy, hya⟩ := by
  let γ : unitInterval → geomSublevel K (heightFn ω) a := fun t =>
    ⟨(1 - (t : ℝ)) • x + (t : ℝ) • y,
      K.convexHull_subset_space hs
        ((convex_convexHull ℝ (s : Set Plane)) hx hy
          (sub_nonneg.mpr t.2.2) t.2.1 (by ring)),
      by
        rw [heightFn_add, heightFn_smul, heightFn_smul]
        nlinarith [t.2.1, t.2.2]⟩
  have hcont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  refine ⟨⟨⟨γ, hcont⟩, ?_, ?_⟩⟩
  · ext; simp [γ]
  · ext; simp [γ]

/-- **Geometric-Combinatorial `π₀` Equivalence** (`main.tex` L717–L726): for every finite
geometric simplicial complex `K ⊂ ℝ²`, direction `ω`, and threshold `a`, the connected
components of the combinatorial sublevel graph `(oneSkeleton K)_a` are canonically bijective to
the path components `ZerothHomotopy (geomSublevel K (heightFn ω) a)` of the geometric sublevel
set `|K|_a`. -/
noncomputable def geomSublevelPi0Equiv (K : Geometry.SimplicialComplex ℝ Plane)
    (hfin : K.faces.Finite) (ω : Plane) (a : ℝ) :
    (sublevelGraph (oneSkeleton K) (fun v : K.vertices => heightFn ω v.1) a).ConnectedComponent ≃
      ZerothHomotopy (geomSublevel K (heightFn ω) a) := by
  let h : K.vertices → ℝ := fun v => heightFn ω v.1
  let G := sublevelGraph (oneSkeleton K) h a
  let toPt : {v : K.vertices // h v ≤ a} → geomSublevel K (heightFn ω) a :=
    fun u => ⟨u.1.1, K.vertices_subset_space u.1.2, u.2⟩
  let toFun : G.ConnectedComponent → ZerothHomotopy (geomSublevel K (heightFn ω) a) :=
    Quot.lift (fun u => ZerothHomotopy.mk (toPt u)) (by
      intro u v huv
      induction huv with
      | _ w =>
        induction w with
        | nil => rfl
        | @cons x y z hxy rest ih =>
          refine Eq.trans ?_ ih
          have hxy' : (oneSkeleton K).Adj x.1 y.1 :=
            (sublevelGraph_adj_iff (oneSkeleton K) h a x y).mp hxy
          have hface : ({x.1.1, y.1.1} : Finset Plane) ∈ K.faces := hxy'.2
          have hjoin := joined_geomSublevel_of_mem_convexHull hface
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) x.2 y.2
          exact ZerothHomotopy.sound hjoin.somePath)
  have hsurj : Function.Surjective toFun := by
    intro q
    induction q using ZerothHomotopy.rec with
    | mk x =>
      rcases K.mem_space_iff.mp x.2.1 with ⟨s, hs, hxs⟩
      obtain ⟨v, hvs, hva⟩ := exists_vertex_height_le_of_mem_convexHull hxs x.2.2
      have hv_vert : v ∈ K.vertices := K.mem_vertices.mpr (K.down_closed hs
        (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v))
      let u : {w : K.vertices // h w ≤ a} := ⟨⟨v, hv_vert⟩, hva⟩
      refine ⟨G.connectedComponentMk u, ?_⟩
      have hjoin := joined_geomSublevel_of_mem_convexHull hs
        (subset_convexHull ℝ _ (by exact hvs)) hxs hva x.2.2
      exact ZerothHomotopy.sound hjoin.somePath
  have hinj : Function.Injective toFun := by
    intro c₁ c₂ heq
    induction c₁ using SimpleGraph.ConnectedComponent.ind with
    | _ u₁ =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with
      | _ u₂ =>
        have hjoin : Joined (toPt u₁) (toPt u₂) := Quotient.exact heq
        let cell : G.ConnectedComponent → Set (geomSublevel K (heightFn ω) a) := fun c =>
          ⋃ (s ∈ K.faces)
            (_ : ∃ u : {v : K.vertices // h v ≤ a},
              u.1.1 ∈ s ∧ G.connectedComponentMk u = c),
            {x : geomSublevel K (heightFn ω) a | x.1 ∈ convexHull ℝ (s : Set Plane)}
        have hcell_closed : ∀ c, IsClosed (cell c) := by
          intro c
          refine hfin.isClosed_biUnion fun s _ => ?_
          refine isClosed_iUnion_of_finite fun _ => ?_
          have hcomp : IsClosed (convexHull ℝ (s : Set Plane)) :=
            (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
          exact hcomp.preimage continuous_subtype_val
        have hcell_disj : ∀ c₁' c₂', c₁' ≠ c₂' → Disjoint (cell c₁') (cell c₂') := by
          intro c₁' c₂' hne
          rw [Set.disjoint_left]
          intro x hx1 hx2
          simp only [cell, Set.mem_iUnion, Set.mem_ofPred_eq] at hx1 hx2
          rcases hx1 with ⟨s₁, hs₁, ⟨v₁, hv₁s, hv₁c⟩, hxs₁⟩
          rcases hx2 with ⟨s₂, hs₂, ⟨v₂, hv₂s, hv₂c⟩, hxs₂⟩
          have hxinter : x.1 ∈ convexHull ℝ ((s₁ ∩ s₂ : Finset Plane) : Set Plane) := by
            have := K.convexHull_inter_convexHull hs₁ hs₂
            rw [Finset.coe_inter]
            exact this ▸ ⟨hxs₁, hxs₂⟩
          obtain ⟨w, hws, hwa⟩ := exists_vertex_height_le_of_mem_convexHull hxinter x.2.2
          have hw1 : w ∈ s₁ := (Finset.mem_inter.mp hws).1
          have hw2 : w ∈ s₂ := (Finset.mem_inter.mp hws).2
          have hw_vert : w ∈ K.vertices := K.mem_vertices.mpr
            (K.down_closed hs₁ (Finset.singleton_subset_iff.mpr hw1) (Finset.singleton_nonempty w))
          let uw : {v : K.vertices // h v ≤ a} := ⟨⟨w, hw_vert⟩, hwa⟩
          have hr1 : G.Reachable v₁ uw := by
            by_cases hEq : v₁.1 = uw.1
            · rw [Subtype.ext hEq]
            · refine SimpleGraph.Adj.reachable ((sublevelGraph_adj_iff (oneSkeleton K) h a _ _).mpr
                ⟨hEq, K.down_closed hs₁ ?_ (by simp)⟩)
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
          have hr2 : G.Reachable uw v₂ := by
            by_cases hEq : uw.1 = v₂.1
            · rw [Subtype.ext hEq]
            · refine SimpleGraph.Adj.reachable ((sublevelGraph_adj_iff (oneSkeleton K) h a _ _).mpr
                ⟨hEq, K.down_closed hs₂ ?_ (by simp)⟩)
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
          exact hne (hv₁c.symm.trans ((SimpleGraph.ConnectedComponent.sound (hr1.trans hr2)).trans
            hv₂c))
        have hcell_cover : ∀ x : geomSublevel K (heightFn ω) a, ∃ c, x ∈ cell c := by
          intro x
          rcases K.mem_space_iff.mp x.2.1 with ⟨s, hs, hxs⟩
          obtain ⟨v, hvs, hva⟩ := exists_vertex_height_le_of_mem_convexHull hxs x.2.2
          have hv_vert : v ∈ K.vertices := K.mem_vertices.mpr
            (K.down_closed hs (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v))
          let u : {w : K.vertices // h w ≤ a} := ⟨⟨v, hv_vert⟩, hva⟩
          refine ⟨G.connectedComponentMk u, ?_⟩
          simp only [cell, Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨s, hs, ⟨u, hvs, rfl⟩, hxs⟩
        have hfin_vert : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
        have hfin_comp : Finite G.ConnectedComponent := by
          have : Finite {v : K.vertices // h v ≤ a} := Subtype.finite
          exact Finite.of_surjective G.connectedComponentMk fun c => by
            induction c using SimpleGraph.ConnectedComponent.ind with
            | _ u => exact ⟨u, rfl⟩
        let c₀ := G.connectedComponentMk u₁
        let rest : Set (geomSublevel K (heightFn ω) a) := ⋃ (c) (_ : c ≠ c₀), cell c
        have hrest_closed : IsClosed rest :=
          isClosed_iUnion_of_finite fun c => isClosed_iUnion_of_finite fun _ => hcell_closed c
        have hdisj0 : Disjoint (cell c₀) rest := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          simp only [rest, Set.mem_iUnion] at hx2
          rcases hx2 with ⟨c, hne, hxc⟩
          exact Set.disjoint_left.mp (hcell_disj c₀ c hne.symm) hx1 hxc
        have hunion : cell c₀ ∪ rest = Set.univ := by
          ext x
          simp only [Set.mem_union, Set.mem_univ, iff_true]
          obtain ⟨c, hxc⟩ := hcell_cover x
          by_cases hc : c = c₀
          · exact Or.inl (hc ▸ hxc)
          · exact Or.inr (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, hxc⟩⟩)
        have hopen0 : IsOpen (cell c₀) := by
          have : cell c₀ = restᶜ := by
            ext x
            simp only [Set.mem_compl_iff]
            constructor
            · exact fun hx hr => Set.disjoint_left.mp hdisj0 hx hr
            · intro hnr
              have := Set.ext_iff.mp hunion x |>.mpr trivial
              exact this.resolve_right hnr
          rw [this]
          exact hrest_closed.isOpen_compl
        have hopen_rest : IsOpen rest := by
          have : rest = (cell c₀)ᶜ := by
            ext x
            simp only [Set.mem_compl_iff]
            constructor
            · exact fun hr hx => Set.disjoint_left.mp hdisj0 hx hr
            · intro hnx
              have := Set.ext_iff.mp hunion x |>.mpr trivial
              exact this.resolve_left hnx
          rw [this]
          exact (hcell_closed c₀).isOpen_compl
        have hu1_mem : toPt u₁ ∈ cell c₀ := by
          simp only [cell, Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨{u₁.1.1}, K.mem_vertices.mp u₁.1.2, ⟨u₁, Finset.mem_singleton_self _, rfl⟩,
            subset_convexHull ℝ _ (by simp [toPt])⟩
        have hu2_mem : toPt u₂ ∈ cell (G.connectedComponentMk u₂) := by
          simp only [cell, Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨{u₂.1.1}, K.mem_vertices.mp u₂.1.2, ⟨u₂, Finset.mem_singleton_self _, rfl⟩,
            subset_convexHull ℝ _ (by simp [toPt])⟩
        have hpath_conn : IsPreconnected (Set.range hjoin.somePath) := by
          rw [← Set.image_univ]
          exact isPreconnected_univ.image hjoin.somePath
            hjoin.somePath.continuous.continuousOn
        have hsub0 : Set.range hjoin.somePath ⊆ cell c₀ :=
          hpath_conn.subset_left_of_subset_union hopen0 hopen_rest hdisj0
            (by rw [hunion]; exact Set.subset_univ _)
            ⟨toPt u₁, ⟨0, hjoin.somePath.source⟩, hu1_mem⟩
        have hu2_in_c0 : toPt u₂ ∈ cell c₀ := hsub0 ⟨1, hjoin.somePath.target⟩
        by_contra hne
        exact Set.disjoint_left.mp (hcell_disj c₀ (G.connectedComponentMk u₂) hne) hu2_in_c0 hu2_mem
  exact Equiv.ofBijective toFun ⟨hinj, hsurj⟩

/-- Monotonicity of geometric sublevel sets in the threshold `a`. -/
theorem mem_geomSublevel_mono {K : Geometry.SimplicialComplex ℝ Plane} {f : Plane → ℝ}
    {a b : ℝ} (hab : a ≤ b) {x : Plane} (hx : x ∈ geomSublevel K f a) :
    x ∈ geomSublevel K f b :=
  ⟨hx.1, hx.2.trans hab⟩

/-- Value of `geomSublevelPi0Equiv` on the connected component of a sublevel vertex `u`. -/
theorem geomSublevelPi0Equiv_mk (K : Geometry.SimplicialComplex ℝ Plane)
    (hfin : K.faces.Finite) (ω : Plane) (a : ℝ)
    (u : {v : K.vertices // heightFn ω v.1 ≤ a}) :
    geomSublevelPi0Equiv K hfin ω a
      ((sublevelGraph (oneSkeleton K) (fun v : K.vertices => heightFn ω v.1) a).connectedComponentMk
        u) =
      ZerothHomotopy.mk
        (⟨u.1.1, (mem_geomSublevel_iff).mpr ⟨K.vertices_subset_space u.1.2, u.2⟩⟩ :
          geomSublevel K (heightFn ω) a) := by
  rfl

/-- Naturality of `geomSublevelPi0Equiv` with respect to sublevel inclusions `a ≤ b`. -/
theorem geomSublevelPi0Equiv_natural (K : Geometry.SimplicialComplex ℝ Plane)
    (hfin : K.faces.Finite) (ω : Plane) {a b : ℝ} (hab : a ≤ b)
    (c : (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn ω v.1) a).ConnectedComponent) :
    geomSublevelPi0Equiv K hfin ω b
      (sublevelPi0Map (oneSkeleton K) (fun v : K.vertices => heightFn ω v.1) hab c) =
    ZerothHomotopy.lift
      (fun x : geomSublevel K (heightFn ω) a =>
        ZerothHomotopy.mk
          (⟨x.1, mem_geomSublevel_mono hab x.2⟩ : geomSublevel K (heightFn ω) b))
      (fun _ _ p => Quot.sound ⟨p.map (Continuous.subtype_mk continuous_subtype_val
        (fun z : geomSublevel K (heightFn ω) a => mem_geomSublevel_mono hab z.2))⟩)
      (geomSublevelPi0Equiv K hfin ω a c) := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ u =>
    rw [sublevelPi0Map_mk, geomSublevelPi0Equiv_mk, geomSublevelPi0Equiv_mk]
    rfl

/-! ## Definitions 4.1 & 4.2: Persistent Homology Transform & Integrated Bottleneck Distance -/

/-- **Definition 4.1 (`\label{def:pht}`, L744–L754)**: the 0-dimensional Persistent Homology
Transform `PHT(K) : ℝ → PersistenceDiagram` sending angle `θ` (direction `ω(θ) ∈ S¹`) to the
0-dimensional persistence diagram `Dgm_0^fin(h_{ω(θ)}^K)`. -/
noncomputable def pht (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (θ : ℝ) : PersistenceDiagram :=
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  dgm0PersistenceDiagram (oneSkeleton K) (fun v : K.vertices => heightFn (unitVec θ) v.1)

theorem pht_points (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite) (θ : ℝ) :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    (pht K hfin θ).points =
      dgm0Finite (oneSkeleton K) (fun v : K.vertices => heightFn (unitVec θ) v.1) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  exact dgm0PersistenceDiagram_points (oneSkeleton K)
    (fun v : K.vertices => heightFn (unitVec θ) v.1)

/-- The birth height `min_{v ∈ V} h_{ω(θ)}(v)` of the unique essential 0-dimensional feature
on a finite nonempty connected geometric simplicial complex `K`. -/
noncomputable def phtMinHeight (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (hne : K.vertices.Nonempty) (θ : ℝ) : ℝ :=
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let _ : Nonempty K.vertices := hne.to_subtype
  minHeight (fun v : K.vertices => heightFn (unitVec θ) v.1)

/-- Pointwise bottleneck distance between the finite diagrams `PHT(K₁)(θ)` and `PHT(K₂)(θ)`. -/
noncomputable def phtPointwiseDist
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) (θ : ℝ) : ℝ :=
  bottleneckDist (pht K₁ h₁ θ) (pht K₂ h₂ θ)

/-- Unfolding lemma for `phtPointwiseDist` across module boundaries. -/
theorem phtPointwiseDist_eq_bottleneckDist
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) (θ : ℝ) :
    phtPointwiseDist K₁ h₁ K₂ h₂ θ = bottleneckDist (pht K₁ h₁ θ) (pht K₂ h₂ θ) := by
  rfl

/-- Pointwise full bottleneck distance between `PHT(K₁)(θ)` and `PHT(K₂)(θ)` (including the
unique essential feature `(min h_θ, ∞)`). -/
noncomputable def phtPointwiseFullDist
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite) (hne₁ : K₁.vertices.Nonempty)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) (hne₂ : K₂.vertices.Nonempty)
    (θ : ℝ) : ℝ :=
  max (phtPointwiseDist K₁ h₁ K₂ h₂ θ) |phtMinHeight K₁ h₁ hne₁ θ - phtMinHeight K₂ h₂ hne₂ θ|

/-- `phtMinHeight` is bounded above by the height of every vertex. -/
theorem phtMinHeight_le (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (hne : K.vertices.Nonempty) (θ : ℝ) (v : K.vertices) :
    phtMinHeight K hfin hne θ ≤ heightFn (unitVec θ) v.1 := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let _ : Nonempty K.vertices := hne.to_subtype
  exact minHeight_le (fun w : K.vertices => heightFn (unitVec θ) w.1) v

/-- `phtMinHeight` is attained at some vertex of `K`. -/
theorem exists_phtMinHeight_eq (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (hne : K.vertices.Nonempty) (θ : ℝ) :
    ∃ v : K.vertices, heightFn (unitVec θ) v.1 = phtMinHeight K hfin hne θ := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let _ : Nonempty K.vertices := hne.to_subtype
  exact exists_minHeight_eq (fun w : K.vertices => heightFn (unitVec θ) w.1)

/-- The essential-feature birth-height gap is bounded by `phtPointwiseFullDist`. -/
theorem abs_phtMinHeight_sub_le_phtPointwiseFullDist
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite) (hne₁ : K₁.vertices.Nonempty)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) (hne₂ : K₂.vertices.Nonempty)
    (θ : ℝ) :
    |phtMinHeight K₁ h₁ hne₁ θ - phtMinHeight K₂ h₂ hne₂ θ| ≤
      phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂ θ :=
  le_max_right _ _

/-- `phtPointwiseDist` reduces to `listBottleneckDist` on `dgm0Finite`. -/
private theorem phtPointwiseDist_eq_list
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) (θ : ℝ) :
    let _ : Finite K₁.vertices := (finite_vertices_of_finite_faces K₁ h₁).to_subtype
    let _ : Finite K₂.vertices := (finite_vertices_of_finite_faces K₂ h₂).to_subtype
    phtPointwiseDist K₁ h₁ K₂ h₂ θ =
      listBottleneckDist
        (dgm0Finite (oneSkeleton K₁) (fun v : K₁.vertices => heightFn (unitVec θ) v.1))
        (dgm0Finite (oneSkeleton K₂) (fun v : K₂.vertices => heightFn (unitVec θ) v.1)) := by
  let _ : Finite K₁.vertices := (finite_vertices_of_finite_faces K₁ h₁).to_subtype
  let _ : Finite K₂.vertices := (finite_vertices_of_finite_faces K₂ h₂).to_subtype
  unfold phtPointwiseDist pht
  dsimp only
  rw [bottleneckDist_eq_listBottleneckDist, dgm0PersistenceDiagram_points,
    dgm0PersistenceDiagram_points]

/-- Pointwise full PHT bottleneck bound across isomorphic 1-skeletons. -/
private theorem phtPointwiseFullDist_le_iso
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite) (hne₁ : K₁.vertices.Nonempty)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) (hne₂ : K₂.vertices.Nonempty)
    (e : oneSkeleton K₁ ≃g oneSkeleton K₂) (θ : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hfg : ∀ v : K₁.vertices,
      |heightFn (unitVec θ) v.1 - heightFn (unitVec θ) (e v).1| ≤ M) :
    phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂ θ ≤ M := by
  let _ : Finite K₁.vertices := (finite_vertices_of_finite_faces K₁ h₁).to_subtype
  let _ : Finite K₂.vertices := (finite_vertices_of_finite_faces K₂ h₂).to_subtype
  let _ : Nonempty K₁.vertices := hne₁.to_subtype
  let _ : Nonempty K₂.vertices := hne₂.to_subtype
  unfold phtPointwiseFullDist phtMinHeight
  dsimp only
  refine max_le ?_ ?_
  · rw [phtPointwiseDist_eq_list K₁ h₁ K₂ h₂ θ]
    exact dgm0Finite_bottleneckDist_le_iso e hM hfg
  · rw [← minHeight_congr_equiv e.toEquiv (f₁ := fun v => heightFn (unitVec θ) (e v).1)
      (fun _ => rfl)]
    exact abs_minHeight_sub_le hfg

/-- Pointwise lower bound on `phtPointwiseDist`: if all vertices of `K₁` have height `≥ B`, and
`dgm0Finite K₂ θ` contains a point `q` with `r ≤ B - q.1` and `r ≤ (q.2 - q.1) / 2`, then
`r ≤ phtPointwiseDist K₁ K₂ θ`. -/
theorem phtPointwiseDist_ge_of_lower_birth
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) (θ : ℝ)
    {B r : ℝ} (hK1 : ∀ v : K₁.vertices, B ≤ heightFn (unitVec θ) v.1)
    {q : ℝ × ℝ}
    (hq : let _ : Finite K₂.vertices := (finite_vertices_of_finite_faces K₂ h₂).to_subtype
      q ∈ dgm0Finite (oneSkeleton K₂) (fun v : K₂.vertices => heightFn (unitVec θ) v.1))
    (hr1 : r ≤ B - q.1) (hr2 : r ≤ (q.2 - q.1) / 2) :
    r ≤ phtPointwiseDist K₁ h₁ K₂ h₂ θ := by
  let _ : Finite K₁.vertices := (finite_vertices_of_finite_faces K₁ h₁).to_subtype
  let _ : Finite K₂.vertices := (finite_vertices_of_finite_faces K₂ h₂).to_subtype
  rw [phtPointwiseDist_eq_list K₁ h₁ K₂ h₂ θ]
  set X₁ := dgm0Finite (oneSkeleton K₁) (fun v : K₁.vertices => heightFn (unitVec θ) v.1)
  set X₂ := dgm0Finite (oneSkeleton K₂) (fun v : K₂.vertices => heightFn (unitVec θ) v.1)
  obtain ⟨η, hη⟩ := exists_optimal_partialMatching
    (fun i : Fin X₁.length => X₁[i]) (fun j : Fin X₂.length => X₂[j])
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hq
  have hle_eq : listBottleneckDist X₁ X₂ =
      indexedBottleneckDist (fun i : Fin X₁.length => X₁[i])
        (fun j : Fin X₂.length => X₂[j]) := by
    refine le_antisymm ?_ ?_
    · exact listBottleneckDist_le_iff.mpr ⟨η, hη⟩
    · obtain ⟨η', hη'⟩ := listBottleneckDist_le_iff.mp (le_refl (listBottleneckDist X₁ X₂))
      exact indexedBottleneckDist_le_iff.mpr ⟨η', hη'⟩
  rw [hle_eq]
  by_cases hmatched : ∃ i : Fin X₁.length, η.toFun i = some j
  · obtain ⟨i, hi⟩ := hmatched
    have hle := PartialMatching.hasCostLe_matched hη hi
    have hbi : B ≤ (X₁[i]).1 :=
      dgm0Finite_birth_ge (oneSkeleton K₁) _ hK1 (List.getElem_mem i.2)
    have hlinf := (linfDist_le_iff.mp hle).1
    have hq_eq : X₂[j] = q := hj
    rw [hq_eq] at hlinf
    have hsub := (abs_le.mp hlinf).2
    linarith
  · push Not at hmatched
    have hle := PartialMatching.hasCostLe_unmatched_right hη hmatched
    have hq_eq : X₂[j] = q := hj
    rw [hq_eq, diagDist_of_le (le_of_lt (dgm0Finite_lt _ _ hq))] at hle
    linarith

/-- Helper: uniform Lipschitz constant `max_{v ∈ K.vertices} (|v₀| + |v₁|)` for the height
functions of a finite simplicial complex `K`. -/
private noncomputable def maxL1Radius (K : Geometry.SimplicialComplex ℝ Plane)
    (hfin : K.faces.Finite) : ℝ :=
  let _ := hfin
  let _ := Classical.decEq ℝ
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let _ := Fintype.ofFinite K.vertices
  if hne : (Finset.univ : Finset K.vertices).Nonempty then
    ((Finset.univ : Finset K.vertices).image fun v => |v.1 0| + |v.1 1|).max' (hne.image _)
  else 0

private theorem maxL1Radius_nonneg (K : Geometry.SimplicialComplex ℝ Plane)
    (hfin : K.faces.Finite) : 0 ≤ maxL1Radius K hfin := by
  let _ := Classical.decEq ℝ
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let _ := Fintype.ofFinite K.vertices
  unfold maxL1Radius
  dsimp only
  split_ifs with hne
  · have ⟨v, hv⟩ := hne
    have hle : |v.1 0| + |v.1 1| ≤
        ((Finset.univ : Finset K.vertices).image fun v => |v.1 0| + |v.1 1|).max' (hne.image _) :=
      Finset.le_max' _ _
        (Finset.mem_image_of_mem (f := fun w : K.vertices => |w.1 0| + |w.1 1|) hv)
    have hnn : 0 ≤ |v.1 0| + |v.1 1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    exact hnn.trans hle
  · exact le_rfl

private theorem l1_le_maxL1Radius (K : Geometry.SimplicialComplex ℝ Plane)
    (hfin : K.faces.Finite) (v : K.vertices) :
    |v.1 0| + |v.1 1| ≤ maxL1Radius K hfin := by
  let _ := Classical.decEq ℝ
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let _ := Fintype.ofFinite K.vertices
  unfold maxL1Radius
  dsimp only
  have hne : (Finset.univ : Finset K.vertices).Nonempty := ⟨v, Finset.mem_univ v⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (f := fun w : K.vertices => |w.1 0| + |w.1 1|) (Finset.mem_univ v))

/-- Pointwise finite PHT bottleneck distance is Lipschitz continuous in `θ`. -/
theorem continuous_phtPointwiseDist
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) :
    Continuous (phtPointwiseDist K₁ h₁ K₂ h₂) := by
  let _ : Finite K₁.vertices := (finite_vertices_of_finite_faces K₁ h₁).to_subtype
  let _ : Finite K₂.vertices := (finite_vertices_of_finite_faces K₂ h₂).to_subtype
  let R := maxL1Radius K₁ h₁ + maxL1Radius K₂ h₂
  have hR_nn : 0 ≤ R := add_nonneg (maxL1Radius_nonneg K₁ h₁) (maxL1Radius_nonneg K₂ h₂)
  rw [Metric.continuous_iff]
  intro θ ε hε
  refine ⟨ε / (R + 1), div_pos hε (by linarith), fun θ' hθ' => ?_⟩
  rw [Real.dist_eq] at hθ' ⊢
  have hstep : ∀ (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite),
      let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      listBottleneckDist
        (dgm0Finite (oneSkeleton K) (fun v : K.vertices => heightFn (unitVec θ') v.1))
        (dgm0Finite (oneSkeleton K) (fun v : K.vertices => heightFn (unitVec θ) v.1)) ≤
        maxL1Radius K hfin * |θ' - θ| := by
    intro K hfin
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    refine dgm0Finite_bottleneckDist_le (oneSkeleton K)
      (mul_nonneg (maxL1Radius_nonneg K hfin) (abs_nonneg _)) fun v => ?_
    exact (abs_heightFn_unitVec_sub_le θ' θ v.1).trans
      (mul_le_mul_of_nonneg_right (l1_le_maxL1Radius K hfin v) (abs_nonneg _))
  have h1s := hstep K₁ h₁
  have h2s := hstep K₂ h₂
  have hd1 : phtPointwiseDist K₁ h₁ K₂ h₂ θ' - phtPointwiseDist K₁ h₁ K₂ h₂ θ ≤
      R * |θ' - θ| := by
    rw [phtPointwiseDist_eq_list K₁ h₁ K₂ h₂ θ', phtPointwiseDist_eq_list K₁ h₁ K₂ h₂ θ]
    have ht1 := listBottleneckDist_triangle
      (dgm0Finite (oneSkeleton K₁) (fun v : K₁.vertices => heightFn (unitVec θ') v.1))
      (dgm0Finite (oneSkeleton K₁) (fun v : K₁.vertices => heightFn (unitVec θ) v.1))
      (dgm0Finite (oneSkeleton K₂) (fun v : K₂.vertices => heightFn (unitVec θ') v.1))
    have ht2 := listBottleneckDist_triangle
      (dgm0Finite (oneSkeleton K₁) (fun v : K₁.vertices => heightFn (unitVec θ) v.1))
      (dgm0Finite (oneSkeleton K₂) (fun v : K₂.vertices => heightFn (unitVec θ) v.1))
      (dgm0Finite (oneSkeleton K₂) (fun v : K₂.vertices => heightFn (unitVec θ') v.1))
    rw [listBottleneckDist_symm (dgm0Finite (oneSkeleton K₂) (fun v => heightFn (unitVec θ) v.1))]
      at ht2
    linarith
  have hd2 : phtPointwiseDist K₁ h₁ K₂ h₂ θ - phtPointwiseDist K₁ h₁ K₂ h₂ θ' ≤
      R * |θ' - θ| := by
    rw [phtPointwiseDist_eq_list K₁ h₁ K₂ h₂ θ, phtPointwiseDist_eq_list K₁ h₁ K₂ h₂ θ']
    have ht1 := listBottleneckDist_triangle
      (dgm0Finite (oneSkeleton K₁) (fun v : K₁.vertices => heightFn (unitVec θ) v.1))
      (dgm0Finite (oneSkeleton K₁) (fun v : K₁.vertices => heightFn (unitVec θ') v.1))
      (dgm0Finite (oneSkeleton K₂) (fun v : K₂.vertices => heightFn (unitVec θ) v.1))
    have ht2 := listBottleneckDist_triangle
      (dgm0Finite (oneSkeleton K₁) (fun v : K₁.vertices => heightFn (unitVec θ') v.1))
      (dgm0Finite (oneSkeleton K₂) (fun v : K₂.vertices => heightFn (unitVec θ') v.1))
      (dgm0Finite (oneSkeleton K₂) (fun v : K₂.vertices => heightFn (unitVec θ) v.1))
    rw [listBottleneckDist_symm
      (dgm0Finite (oneSkeleton K₁) (fun v => heightFn (unitVec θ) v.1))
      (dgm0Finite (oneSkeleton K₁) (fun v => heightFn (unitVec θ') v.1))] at ht1
    linarith
  have habs : |phtPointwiseDist K₁ h₁ K₂ h₂ θ' - phtPointwiseDist K₁ h₁ K₂ h₂ θ| ≤
      R * |θ' - θ| := abs_le.mpr ⟨by linarith, hd1⟩
  have hlt : R * |θ' - θ| < ε := by
    have hmul : (R + 1) * |θ' - θ| < ε := (lt_div_iff₀' (by linarith)).mp hθ'
    nlinarith [abs_nonneg (θ' - θ)]
  exact lt_of_le_of_lt habs hlt

/-- Essential-feature birth height `phtMinHeight K θ` is Lipschitz continuous in `θ`. -/
theorem continuous_phtMinHeight (K : Geometry.SimplicialComplex ℝ Plane)
    (hfin : K.faces.Finite) (hne : K.vertices.Nonempty) :
    Continuous (phtMinHeight K hfin hne) := by
  have _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have _ : Nonempty K.vertices := hne.to_subtype
  let R := maxL1Radius K hfin
  have hR_nn : 0 ≤ R := maxL1Radius_nonneg K hfin
  rw [Metric.continuous_iff]
  intro θ ε hε
  refine ⟨ε / (R + 1), div_pos hε (by linarith), fun θ' hθ' => ?_⟩
  rw [Real.dist_eq] at hθ' ⊢
  have hstep : |phtMinHeight K hfin hne θ' - phtMinHeight K hfin hne θ| ≤ R * |θ' - θ| := by
    unfold phtMinHeight
    dsimp only
    refine abs_minHeight_sub_le fun v => ?_
    exact (abs_heightFn_unitVec_sub_le θ' θ v.1).trans
      (mul_le_mul_of_nonneg_right (l1_le_maxL1Radius K hfin v) (abs_nonneg _))
  have hmul : (R + 1) * |θ' - θ| < ε := (lt_div_iff₀' (by linarith)).mp hθ'
  nlinarith [abs_nonneg (θ' - θ)]

/-- Pointwise full PHT bottleneck distance is continuous in `θ`. -/
theorem continuous_phtPointwiseFullDist
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite) (hne₁ : K₁.vertices.Nonempty)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) (hne₂ : K₂.vertices.Nonempty) :
    Continuous (phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂) :=
  (continuous_phtPointwiseDist K₁ h₁ K₂ h₂).max
    ((continuous_phtMinHeight K₁ h₁ hne₁).sub (continuous_phtMinHeight K₂ h₂ hne₂)).abs

/-- **Definition 4.2 (`\label{def:phtBottleneck}`, L761–L767)** (finite diagrams):
`d_B(PHT(K₁), PHT(K₂)) = ∫₀^{2π} d_B(Dgm_0^fin(h_θ^{K₁}), Dgm_0^fin(h_θ^{K₂})) dθ`. -/
noncomputable def integratedBottleneckDist
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), phtPointwiseDist K₁ h₁ K₂ h₂ θ

/-- **Definition 4.2 (`\label{def:phtBottleneck}`, L761–L767)** (full diagrams including the
essential 0-dimensional feature `(min h_θ, ∞)`). -/
noncomputable def integratedFullBottleneckDist
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite) (hne₁ : K₁.vertices.Nonempty)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) (hne₂ : K₂.vertices.Nonempty) :
    ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂ θ

/-- The pointwise PHT bottleneck distance is interval-integrable on `[0, 2π]`. -/
theorem intervalIntegrable_phtPointwiseDist
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) :
    IntervalIntegrable (phtPointwiseDist K₁ h₁ K₂ h₂) MeasureTheory.volume 0 (2 * Real.pi) :=
  (continuous_phtPointwiseDist K₁ h₁ K₂ h₂).intervalIntegrable 0 (2 * Real.pi)

/-- The pointwise full PHT bottleneck distance is interval-integrable on `[0, 2π]`. -/
theorem intervalIntegrable_phtPointwiseFullDist
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite) (hne₁ : K₁.vertices.Nonempty)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) (hne₂ : K₂.vertices.Nonempty) :
    IntervalIntegrable (phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂)
      MeasureTheory.volume 0 (2 * Real.pi) :=
  (continuous_phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂).intervalIntegrable 0 (2 * Real.pi)

/-- Monotonicity lower bound for `integratedBottleneckDist`. -/
theorem integratedBottleneckDist_ge_of_le
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi))
    (hle : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g θ ≤ phtPointwiseDist K₁ h₁ K₂ h₂ θ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) ≤ integratedBottleneckDist K₁ h₁ K₂ h₂ :=
  intervalIntegral.integral_mono_on (by positivity) hg
    (intervalIntegrable_phtPointwiseDist K₁ h₁ K₂ h₂) hle

/-- Monotonicity lower bound for `integratedFullBottleneckDist`. -/
theorem integratedFullBottleneckDist_ge_of_le
    (K₁ : Geometry.SimplicialComplex ℝ Plane) (h₁ : K₁.faces.Finite) (hne₁ : K₁.vertices.Nonempty)
    (K₂ : Geometry.SimplicialComplex ℝ Plane) (h₂ : K₂.faces.Finite) (hne₂ : K₂.vertices.Nonempty)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi))
    (hle : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      g θ ≤ phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂ θ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) ≤
      integratedFullBottleneckDist K₁ h₁ hne₁ K₂ h₂ hne₂ :=
  intervalIntegral.integral_mono_on (by positivity) hg
    (intervalIntegrable_phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂) hle

/-! ## Proposition 4.3: PHT Stability (Sharp `L₂` & `L∞` Repairs) -/

/-- Two geometric simplicial complexes `K₁, K₂ ⊂ ℝ²` share the same underlying abstract simplicial
complex via a vertex bijection `toEquiv : K₁.vertices ≃ K₂.vertices` preserving all faces. -/
structure SameAbstractComplex (K₁ K₂ : Geometry.SimplicialComplex ℝ Plane) where
  /-- Vertex bijection `f₂ ∘ f₁⁻¹` between `K₁.vertices` and `K₂.vertices`. -/
  toEquiv : K₁.vertices ≃ K₂.vertices
  /-- Face preservation: a finite subset `s` of `K₁.vertices` spans a face of `K₁` iff its image
  under `toEquiv` spans a face of `K₂`. -/
  map_faces_iff : ∀ (s : Finset K₁.vertices),
    (s.image Subtype.val) ∈ K₁.faces ↔ (s.image (fun v => (toEquiv v).1)) ∈ K₂.faces

/-- A `SameAbstractComplex` equivalence induces a graph isomorphism between the 1-skeletons. -/
def SameAbstractComplex.oneSkeletonIso {K₁ K₂ : Geometry.SimplicialComplex ℝ Plane}
    (e : SameAbstractComplex K₁ K₂) : oneSkeleton K₁ ≃g oneSkeleton K₂ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change (e.toEquiv u ≠ e.toEquiv v ∧ ({(e.toEquiv u).1, (e.toEquiv v).1} : Finset Plane) ∈
      K₂.faces) ↔ (u ≠ v ∧ ({u.1, v.1} : Finset Plane) ∈ K₁.faces)
    have hface := e.map_faces_iff {u, v}
    simp only [Finset.image_insert, Finset.image_singleton] at hface
    rw [e.toEquiv.injective.ne_iff, hface]

/-- **Proposition 4.3 (Repaired with Euclidean `L₂` norm, finite diagrams)**: for two finite
geometric simplicial complexes `K₁, K₂` with the same underlying abstract complex,
`d_B(PHT(K₁), PHT(K₂)) ≤ 2π · max_v ‖f₁(v) - f₂(v)‖₂`. -/
theorem pht_stability_l2
    {K₁ K₂ : Geometry.SimplicialComplex ℝ Plane} (h₁ : K₁.faces.Finite) (h₂ : K₂.faces.Finite)
    (e : SameAbstractComplex K₁ K₂) {M : ℝ} (hM : 0 ≤ M)
    (hdist : ∀ v : K₁.vertices, ‖v.1 - (e.toEquiv v).1‖ ≤ M) :
    integratedBottleneckDist K₁ h₁ K₂ h₂ ≤ 2 * Real.pi * M := by
  let _ : Finite K₁.vertices := (finite_vertices_of_finite_faces K₁ h₁).to_subtype
  let _ : Finite K₂.vertices := (finite_vertices_of_finite_faces K₂ h₂).to_subtype
  have hpt : ∀ θ : ℝ, phtPointwiseDist K₁ h₁ K₂ h₂ θ ≤ M := fun θ => by
    rw [phtPointwiseDist_eq_list K₁ h₁ K₂ h₂ θ]
    refine dgm0Finite_bottleneckDist_le_iso e.oneSkeletonIso hM fun v => ?_
    exact (abs_heightFn_sub_le_norm θ v.1 (e.toEquiv v).1).trans (hdist v)
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 2 * Real.pi)
    (by positivity) (intervalIntegrable_phtPointwiseDist K₁ h₁ K₂ h₂)
    (continuous_const.intervalIntegrable 0 (2 * Real.pi)) (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact hmono

/-- **Proposition 4.3 (Repaired with Euclidean `L₂` norm, full diagrams)**: including the
essential 0-dimensional feature `(min h_θ, ∞)`,
`d_B^{full}(PHT(K₁), PHT(K₂)) ≤ 2π · max_v ‖f₁(v) - f₂(v)‖₂`. -/
theorem pht_full_stability_l2
    {K₁ K₂ : Geometry.SimplicialComplex ℝ Plane}
    (h₁ : K₁.faces.Finite) (hne₁ : K₁.vertices.Nonempty)
    (h₂ : K₂.faces.Finite) (hne₂ : K₂.vertices.Nonempty)
    (e : SameAbstractComplex K₁ K₂) {M : ℝ} (hM : 0 ≤ M)
    (hdist : ∀ v : K₁.vertices, ‖v.1 - (e.toEquiv v).1‖ ≤ M) :
    integratedFullBottleneckDist K₁ h₁ hne₁ K₂ h₂ hne₂ ≤ 2 * Real.pi * M := by
  let _ : Finite K₁.vertices := (finite_vertices_of_finite_faces K₁ h₁).to_subtype
  let _ : Finite K₂.vertices := (finite_vertices_of_finite_faces K₂ h₂).to_subtype
  let _ : Nonempty K₁.vertices := hne₁.to_subtype
  let _ : Nonempty K₂.vertices := hne₂.to_subtype
  have hpt : ∀ θ : ℝ, phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂ θ ≤ M := fun θ =>
    phtPointwiseFullDist_le_iso K₁ h₁ hne₁ K₂ h₂ hne₂ e.oneSkeletonIso θ hM fun v =>
      (abs_heightFn_sub_le_norm θ v.1 (e.toEquiv v).1).trans (hdist v)
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 2 * Real.pi)
    (by positivity) (intervalIntegrable_phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂)
    (continuous_const.intervalIntegrable 0 (2 * Real.pi)) (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact hmono

/-- **Proposition 4.3 (Sharp `L∞` repair, finite diagrams)**: in terms of the planar `L∞` norm
`planeLinfNorm`, the sharp integrated bottleneck stability constant is `8` (not `2π`):
`d_B(PHT(K₁), PHT(K₂)) ≤ 8 · max_v ‖f₁(v) - f₂(v)‖_∞`. -/
theorem pht_stability_linf_sharp
    {K₁ K₂ : Geometry.SimplicialComplex ℝ Plane} (h₁ : K₁.faces.Finite) (h₂ : K₂.faces.Finite)
    (e : SameAbstractComplex K₁ K₂) {M : ℝ} (hM : 0 ≤ M)
    (hdist : ∀ v : K₁.vertices, planeLinfNorm (v.1 - (e.toEquiv v).1) ≤ M) :
    integratedBottleneckDist K₁ h₁ K₂ h₂ ≤ 8 * M := by
  let _ : Finite K₁.vertices := (finite_vertices_of_finite_faces K₁ h₁).to_subtype
  let _ : Finite K₂.vertices := (finite_vertices_of_finite_faces K₂ h₂).to_subtype
  have hpt : ∀ θ : ℝ,
      phtPointwiseDist K₁ h₁ K₂ h₂ θ ≤ (|Real.cos θ| + |Real.sin θ|) * M := fun θ => by
    rw [phtPointwiseDist_eq_list K₁ h₁ K₂ h₂ θ]
    have hnn : 0 ≤ (|Real.cos θ| + |Real.sin θ|) * M :=
      mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hM
    refine dgm0Finite_bottleneckDist_le_iso e.oneSkeletonIso hnn fun v => ?_
    exact (abs_heightFn_sub_le_linf θ v.1 (e.toEquiv v).1).trans
      (mul_le_mul_of_nonneg_left (hdist v) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hrhs_int : IntervalIntegrable (fun θ => (|Real.cos θ| + |Real.sin θ|) * M)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.abs.add Real.continuous_sin.abs).mul continuous_const).intervalIntegrable
      0 (2 * Real.pi)
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 2 * Real.pi)
    (by positivity) (intervalIntegrable_phtPointwiseDist K₁ h₁ K₂ h₂) hrhs_int (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_mul_const, integral_abs_cos_add_abs_sin] at hmono
  exact hmono

/-- **Proposition 4.3 (Sharp `L∞` repair, full diagrams)**: including the essential feature,
`d_B^{full}(PHT(K₁), PHT(K₂)) ≤ 8 · max_v ‖f₁(v) - f₂(v)‖_∞`. -/
theorem pht_full_stability_linf_sharp
    {K₁ K₂ : Geometry.SimplicialComplex ℝ Plane}
    (h₁ : K₁.faces.Finite) (hne₁ : K₁.vertices.Nonempty)
    (h₂ : K₂.faces.Finite) (hne₂ : K₂.vertices.Nonempty)
    (e : SameAbstractComplex K₁ K₂) {M : ℝ} (hM : 0 ≤ M)
    (hdist : ∀ v : K₁.vertices, planeLinfNorm (v.1 - (e.toEquiv v).1) ≤ M) :
    integratedFullBottleneckDist K₁ h₁ hne₁ K₂ h₂ hne₂ ≤ 8 * M := by
  let _ : Finite K₁.vertices := (finite_vertices_of_finite_faces K₁ h₁).to_subtype
  let _ : Finite K₂.vertices := (finite_vertices_of_finite_faces K₂ h₂).to_subtype
  let _ : Nonempty K₁.vertices := hne₁.to_subtype
  let _ : Nonempty K₂.vertices := hne₂.to_subtype
  have hpt : ∀ θ : ℝ,
      phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂ θ ≤
        (|Real.cos θ| + |Real.sin θ|) * M := fun θ => by
    have hnn : 0 ≤ (|Real.cos θ| + |Real.sin θ|) * M :=
      mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hM
    exact phtPointwiseFullDist_le_iso K₁ h₁ hne₁ K₂ h₂ hne₂ e.oneSkeletonIso θ hnn fun v =>
      (abs_heightFn_sub_le_linf θ v.1 (e.toEquiv v).1).trans
        (mul_le_mul_of_nonneg_left (hdist v) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hrhs_int : IntervalIntegrable (fun θ => (|Real.cos θ| + |Real.sin θ|) * M)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.abs.add Real.continuous_sin.abs).mul continuous_const).intervalIntegrable
      0 (2 * Real.pi)
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 2 * Real.pi)
    (by positivity) (intervalIntegrable_phtPointwiseFullDist K₁ h₁ hne₁ K₂ h₂ hne₂) hrhs_int
    (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_mul_const, integral_abs_cos_add_abs_sin] at hmono
  exact hmono

/-! ## Ellipse Parameterization of Persistence Points and Diagonal Projections (L800–L814) -/

/-- The persistence diagram trajectory `x(θ) = (h_{ω(θ)}(v_a), h_{ω(θ)}(v_b))` traced by a fixed
birth-death vertex pair `(v_a, v_b)` as `θ` varies (`main.tex` L800–L804). -/
noncomputable def vertexPairCurve (v_a v_b : Plane) (θ : ℝ) : ℝ × ℝ :=
  (heightFn (unitVec θ) v_a, heightFn (unitVec θ) v_b)

/-- Coordinate formula for `vertexPairCurve` (`main.tex` L803). -/
theorem vertexPairCurve_eq (v_a v_b : Plane) (θ : ℝ) :
    vertexPairCurve v_a v_b θ =
      (v_a 0 * Real.cos θ + v_a 1 * Real.sin θ,
       v_b 0 * Real.cos θ + v_b 1 * Real.sin θ) := by
  unfold vertexPairCurve
  rw [heightFn_unitVec, heightFn_unitVec]

/-- The trajectory `vertexPairCurve v_a v_b` is continuous and `2π`-periodic. -/
theorem continuous_vertexPairCurve (v_a v_b : Plane) : Continuous (vertexPairCurve v_a v_b) := by
  have h1 : Continuous (fun θ => v_a 0 * Real.cos θ + v_a 1 * Real.sin θ) :=
    (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
  have h2 : Continuous (fun θ => v_b 0 * Real.cos θ + v_b 1 * Real.sin θ) :=
    (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
  convert h1.prodMk h2 using 1
  funext θ
  exact vertexPairCurve_eq v_a v_b θ

theorem vertexPairCurve_periodic (v_a v_b : Plane) (θ : ℝ) :
    vertexPairCurve v_a v_b (θ + 2 * Real.pi) = vertexPairCurve v_a v_b θ := by
  simp [vertexPairCurve_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Explicit ellipse equation for `vertexPairCurve v_a v_b`: the image lies on the quadratic
ellipse `(b₁ x - a₁ y)² + (b₀ x - a₀ y)² = (a₀ b₁ - a₁ b₀)²` (`main.tex` L806). -/
theorem vertexPairCurve_ellipse_eq (v_a v_b : Plane) (θ : ℝ) :
    let p := vertexPairCurve v_a v_b θ
    (v_b 1 * p.1 - v_a 1 * p.2) ^ 2 + (v_a 0 * p.2 - v_b 0 * p.1) ^ 2 =
      (v_a 0 * v_b 1 - v_a 1 * v_b 0) ^ 2 := by
  dsimp only
  rw [vertexPairCurve_eq]
  have h1 : v_b 1 * (v_a 0 * Real.cos θ + v_a 1 * Real.sin θ) -
      v_a 1 * (v_b 0 * Real.cos θ + v_b 1 * Real.sin θ) =
      (v_a 0 * v_b 1 - v_a 1 * v_b 0) * Real.cos θ := by ring
  have h2 : v_a 0 * (v_b 0 * Real.cos θ + v_b 1 * Real.sin θ) -
      v_b 0 * (v_a 0 * Real.cos θ + v_a 1 * Real.sin θ) =
      (v_a 0 * v_b 1 - v_a 1 * v_b 0) * Real.sin θ := by ring
  rw [h1, h2]
  have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    ((v_a 0 * v_b 1 - v_a 1 * v_b 0) * Real.cos θ) ^ 2 +
        ((v_a 0 * v_b 1 - v_a 1 * v_b 0) * Real.sin θ) ^ 2
      = (v_a 0 * v_b 1 - v_a 1 * v_b 0) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = (v_a 0 * v_b 1 - v_a 1 * v_b 0) ^ 2 := by rw [hsq, mul_one]

/-- Exact formula for the diagonal projection `x'(θ) = diagProj (x(θ))` (`main.tex` L808–L814):
`((a₀ + b₀)/2 · cos θ + (a₁ + b₁)/2 · sin θ, (a₀ + b₀)/2 · cos θ + (a₁ + b₁)/2 · sin θ)`. -/
theorem diagProj_vertexPairCurve (v_a v_b : Plane) (θ : ℝ) :
    diagProj (vertexPairCurve v_a v_b θ) =
      ((v_a 0 + v_b 0) / 2 * Real.cos θ + (v_a 1 + v_b 1) / 2 * Real.sin θ,
       (v_a 0 + v_b 0) / 2 * Real.cos θ + (v_a 1 + v_b 1) / 2 * Real.sin θ) := by
  rw [diagProj_eq, vertexPairCurve_eq]
  ext <;> dsimp only <;> ring

end Papers.arxiv_2505_04048
