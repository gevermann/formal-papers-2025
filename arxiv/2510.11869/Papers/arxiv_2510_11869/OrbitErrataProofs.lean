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

public import Papers.arxiv_2510_11869.OrbitErrataCounterexamples
public import Papers.arxiv_2510_11869.OnceAroundOrbit
public import Papers.arxiv_2510_11869.SingularityMeasureZero

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Genuine-Carrier Counterexamples to Literal Orbit Claims

This module deduces genuine-polygon counterexamples (`stdSquare` and `smallTri`, on forward
non-singular points `x ∈ nonsingularDomain (Q.hull ℝ)`) from the verified open-box certificates in
`Papers/arxiv-2510.11869/OrbitErrataCounterexamples.lean`, refuting the literal printed versions of
the following statements in Lael Edwards-Costa, *Outer length billiards on polygons*
(`arXiv:2510.11869v1`), under standard Lean axioms:

* **Lemma 3.6 (`lem:crossings`, `fourth_polygons.tex:530-534`)**: `stdSquare` near `(-100, -4)` has
  `8 * diam ≤ ‖x‖` and `IsSteady`, yet `segment ℝ x (T (T x))` meets a clockwise side extension.
* **Corollary 3.7 (`cor:unsteady_count`, `fourth_polygons.tex:560-564`)**: `stdSquare` near
  `(-24, -3/2)` has `10 > 2 * 4 + 1` distinct unsteady points in `onceAroundOrbit`, and `smallTri`
  near `(18, 1/5)` has `7 > 2 * 3` maximal steady runs, both with `8 * diam ≤ ‖y‖` throughout.
* **Theorem 2 proof jump sums (`fourth_polygons.tex:780-786`)**: on the same `stdSquare` orbit,
  `2 * ∑_{i unst.} |l_i r_{i+1}| ≥ 40 > 4 * p = 32` and `40 + 3 * d > (4 * π + 3) * d`.
* **Lemma 3.11 (`lem:unsteady`, `fourth_polygons.tex:696-701`)**: `smallTri` near `(-17, -10)` has
  `6 * diam ≤ ‖x‖` and `IsSteady`, so `2 * |l_0 r_1| = 0`, yet `d_H(E_0, E_1) ≥ 1 / 20`.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry MeasureTheory Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Section 1: Open-Box Non-Singularity and `smallTri` Geometry -/

section BoxAndSmallTri

/-- Every `openBox a₀ b₀ a₁ b₁` is open in `Plane`. -/
theorem isOpen_openBox {a₀ b₀ a₁ b₁ : ℝ} : IsOpen (openBox a₀ b₀ a₁ b₁) := by
  let f₀ : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f₁ : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hc₀ : Continuous fun x : Plane ↦ x 0 := f₀.continuous_of_finiteDimensional
  have hc₁ : Continuous fun x : Plane ↦ x 1 := f₁.continuous_of_finiteDimensional
  have hset : openBox a₀ b₀ a₁ b₁ =
      {x : Plane | a₀ < x 0} ∩ ({x : Plane | x 0 < b₀} ∩
        ({x : Plane | a₁ < x 1} ∩ {x : Plane | x 1 < b₁})) := by
    ext x; simp only [mem_openBox_iff, mem_inter_iff, mem_ofPred_eq]
  rw [hset]
  exact (isOpen_lt continuous_const hc₀).inter
    ((isOpen_lt hc₀ continuous_const).inter
      ((isOpen_lt continuous_const hc₁).inter (isOpen_lt hc₁ continuous_const)))

/-- `openBox a₀ b₀ a₁ b₁` is nonempty whenever `a₀ < b₀` and `a₁ < b₁`. -/
theorem nonempty_openBox {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    (openBox a₀ b₀ a₁ b₁).Nonempty := by
  refine ⟨!₂[(a₀ + b₀) / 2, (a₁ + b₁) / 2], ?_⟩
  rw [mem_openBox_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Any nonempty `openBox` disjoint from `Q.hull ℝ` contains a forward non-singular point
`x ∈ nonsingularDomain (Q.hull ℝ)`. -/
theorem exists_mem_openBox_nonsingularDomain {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁)
    (hdisj : Disjoint (openBox a₀ b₀ a₁ b₁) (Q.hull ℝ)) :
    ∃ x ∈ openBox a₀ b₀ a₁ b₁, x ∈ nonsingularDomain (Q.hull ℝ) := by
  by_contra hnone
  push Not at hnone
  have hsub : openBox a₀ b₀ a₁ b₁ ⊆ (Q.hull ℝ)ᶜ \ nonsingularDomain (Q.hull ℝ) :=
    fun x hx ↦ ⟨Set.disjoint_left.mp hdisj hx, hnone x hx⟩
  have hpos : 0 < volume (openBox a₀ b₀ a₁ b₁) :=
    isOpen_openBox.measure_pos volume (nonempty_openBox h₀ h₁)
  have hzero : volume (openBox a₀ b₀ a₁ b₁) = 0 :=
    measure_mono_null hsub (volume_compl_sdiff_nonsingularDomain_eq_zero hQ)
  exact hpos.ne' hzero

/-- The origin `(0 : Plane)` lies in the interior of `smallTri.hull ℝ`. -/
theorem zero_mem_interior_smallTri_hull : (0 : Plane) ∈ interior (smallTri.hull ℝ) := by
  refine mem_interior.mpr ⟨Metric.ball 0 (1 / 4), fun z hz ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz₀ : |z 0| < 1 / 4 := (Real.norm_eq_abs (z 0) ▸ PiLp.norm_apply_le z 0).trans_lt hz
  have hz₁ : |z 1| < 1 / 4 := (Real.norm_eq_abs (z 1) ▸ PiLp.norm_apply_le z 1).trans_lt hz
  obtain ⟨h0l, h0u⟩ := abs_lt.mp hz₀
  obtain ⟨h1l, h1u⟩ := abs_lt.mp hz₁
  let w₀ : ℝ := (1 + z 0) / 2
  let w₁ : ℝ := (1 - z 0 + 2 * z 1) / 4
  let w₂ : ℝ := (1 - z 0 - 2 * z 1) / 4
  have hw₀ : 0 ≤ w₀ := by dsimp [w₀]; linarith
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; linarith
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; linarith
  have hpos12 : 0 < w₁ + w₂ := by dsimp [w₁, w₂]; linarith
  have hcombo : (w₁ / (w₁ + w₂)) • smallTri 1 + (w₂ / (w₁ + w₂)) • smallTri 2 ∈
      smallTri.hull ℝ :=
    (smallTri.convex_hull ℝ) (smallTri.apply_mem_hull ℝ 1) (smallTri.apply_mem_hull ℝ 2)
      (div_nonneg hw₁ hpos12.le) (div_nonneg hw₂ hpos12.le)
      (by rw [← add_div, div_self hpos12.ne'])
  convert (smallTri.convex_hull ℝ) (smallTri.apply_mem_hull ℝ 0) hcombo hw₀ hpos12.le
    (by dsimp [w₀, w₁, w₂]; ring) using 1
  ext i; fin_cases i
  · change z 0 = w₀ * (smallTri 0) 0 + (w₁ + w₂) *
        (w₁ / (w₁ + w₂) * (smallTri 1) 0 + w₂ / (w₁ + w₂) * (smallTri 2) 0)
    rw [smallTri_zero, smallTri_one, smallTri_two]
    have hs0 : (!₂[(1 : ℝ), 0] : Plane) 0 = 1 := rfl
    have hs1 : (!₂[(-1 : ℝ), 1] : Plane) 0 = -1 := rfl
    have hs2 : (!₂[(-1 : ℝ), -1] : Plane) 0 = -1 := rfl
    rw [hs0, hs1, hs2]
    field_simp [hpos12.ne']; dsimp [w₀, w₁, w₂]; ring
  · change z 1 = w₀ * (smallTri 0) 1 + (w₁ + w₂) *
        (w₁ / (w₁ + w₂) * (smallTri 1) 1 + w₂ / (w₁ + w₂) * (smallTri 2) 1)
    rw [smallTri_zero, smallTri_one, smallTri_two]
    have hs0 : (!₂[(1 : ℝ), 0] : Plane) 1 = 0 := rfl
    have hs1 : (!₂[(-1 : ℝ), 1] : Plane) 1 = 1 := rfl
    have hs2 : (!₂[(-1 : ℝ), -1] : Plane) 1 = -1 := rfl
    rw [hs0, hs1, hs2]
    field_simp [hpos12.ne']; dsimp [w₀, w₁, w₂]; ring

/-- The origin `(0 : Plane)` lies in `smallTri.hull ℝ`. -/
theorem zero_mem_smallTri_hull : (0 : Plane) ∈ smallTri.hull ℝ :=
  interior_subset zero_mem_interior_smallTri_hull

/-- Every point of `smallTri.hull ℝ` has coordinates in `[-1, 1]`. -/
theorem hull_smallTri_subset {z : Plane} (hz : z ∈ smallTri.hull ℝ) :
    -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ -1 ≤ z 1 ∧ z 1 ≤ 1 := by
  have hsub : smallTri.hull ℝ ⊆ {w : Plane | -1 ≤ w 0 ∧ w 0 ≤ 1 ∧ -1 ≤ w 1 ∧ w 1 ≤ 1} := by
    rw [Polygon.hull_def]
    refine convexHull_min (by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp only [mem_ofPred_eq] <;> norm_num) ?_
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
      by nlinarith [hx.2.2.1, hy.2.2.1], by nlinarith [hx.2.2.2, hy.2.2.2]⟩
  exact hsub hz

private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma dist_smallTri_le (i j : Fin 3) : dist (smallTri i) (smallTri j) ≤ √5 := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply]
  refine Real.sqrt_le_sqrt ?_
  fin_cases i <;> fin_cases j <;> norm_num

/-- The diameter of `smallTri.hull ℝ` equals `√5`. -/
theorem diam_smallTri_hull : Metric.diam (smallTri.hull ℝ) = √5 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy ↦ ?_) ?_
  · have hv : ∀ i : Fin 3, smallTri.hull ℝ ⊆ Metric.closedBall (smallTri i) √5 := fun i ↦ by
      rw [Polygon.hull_def]
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ ⟨j, rfl⟩
      rw [Metric.mem_closedBall, dist_comm]
      exact dist_smallTri_le i j
    have hy_ball : smallTri.hull ℝ ⊆ Metric.closedBall y √5 := by
      rw [Polygon.hull_def]
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ ⟨i, rfl⟩
      rw [Metric.mem_closedBall, dist_comm]
      exact hv i hy
    exact Metric.mem_closedBall.mp (hy_ball hx)
  · have hd : dist (smallTri 0) (smallTri 1) = √5 :=
      (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp (by
        rw [dist_eq_norm, norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply, Real.sq_sqrt (by norm_num),
          smallTri_zero, smallTri_one]
        change (1 - (-1 : ℝ)) ^ 2 + (0 - (1 : ℝ)) ^ 2 = 5
        norm_num)
    exact hd ▸ Metric.dist_le_diam_of_mem smallTri.isBounded_hull
      (smallTri.apply_mem_hull ℝ 0) (smallTri.apply_mem_hull ℝ 1)

private lemma disjoint_openBox_stdSquare {a₀ b₀ a₁ b₁ : ℝ} (hb₀ : b₀ < -1) :
    Disjoint (openBox a₀ b₀ a₁ b₁) (stdSquare.hull ℝ) := by
  rw [Set.disjoint_left]
  intro z hzB hzK
  rw [mem_openBox_iff] at hzB
  rw [mem_hull_stdSquare_iff] at hzK
  linarith [(abs_le.mp hzK.1).1]

end BoxAndSmallTri

/-! ### Section 2: Counterexample to Literal Lemma 3.6 (`lem:crossings`) -/

section CrossingsErratum

/-- **Counterexample to literal `lem:crossings` (`fourth_polygons.tex:530-534`)**: on `stdSquare`
near `(-100, -4)`, there exists `x ∈ nonsingularDomain (stdSquare.hull ℝ)` with
`8 * diam ≤ ‖x‖` that is steady (`¬ IsUnsteady stdSquare x`), yet `segment ℝ x (T (T x))`
intersects `allSideExtensions stdSquare` along the clockwise bottom side ray. -/
theorem exists_counterexample_lem_crossings :
    ∃ x ∈ nonsingularDomain (stdSquare.hull ℝ),
      8 * Metric.diam (stdSquare.hull ℝ) ≤ ‖x‖ ∧
      ¬ IsUnsteady stdSquare x ∧
      (segment ℝ x (outerLengthBilliard (stdSquare.hull ℝ)
        (outerLengthBilliard (stdSquare.hull ℝ) x)) ∩ allSideExtensions stdSquare).Nonempty := by
  have hdisj := disjoint_openBox_stdSquare (a₀ := -100 - 1 / (2 ^ 10 : ℝ))
    (b₀ := -100 + 1 / (2 ^ 10 : ℝ)) (a₁ := -4 - 1 / (2 ^ 10 : ℝ))
    (b₁ := -4 + 1 / (2 ^ 10 : ℝ)) (by norm_num)
  obtain ⟨x, hxB, hx_dom⟩ := exists_mem_openBox_nonsingularDomain isStrictlyPosConvex_stdSquare
    (by norm_num) (by norm_num) hdisj
  obtain ⟨-, -, hst, hx2_0, hx2_1⟩ := stdSquare_cross_cert hxB
  rw [mem_openBox_iff] at hxB
  have hnorm : 8 * Metric.diam (stdSquare.hull ℝ) ≤ ‖x‖ := by
    rw [diam_stdSquare_hull]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [norm_sq_fin2, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have hx0_bd : x 0 < -99 := by linarith
    have hx0_sq : 9801 < x 0 ^ 2 := by nlinarith
    linarith [sq_nonneg (x 1)]
  let x₂ := outerLengthBilliard (stdSquare.hull ℝ) (outerLengthBilliard (stdSquare.hull ℝ) x)
  have hx1_lt : x 1 < -1 := by linarith
  have hx0_lt : x 0 < -1 := by linarith
  have hden : 0 < x₂ 1 - x 1 := by linarith
  let t : ℝ := (-1 - x 1) / (x₂ 1 - x 1)
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  let w : Plane := AffineMap.lineMap x x₂ t
  have hw_seg : w ∈ segment ℝ x x₂ := mem_segment_iff_wbtw.mpr ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
  have hw0 : w 0 < -1 := by
    dsimp [w]
    rw [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    nlinarith
  have hw1 : w 1 = -1 := by
    dsimp [w, t]
    rw [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    field_simp [hden.ne']; ring
  have hw_cw : w ∈ clockwiseSideRay stdSquare 2 := by
    rw [mem_clockwiseSideRay_iff, show finRotate 4 2 = (3 : Fin 4) by rfl,
      stdSquare_three, stdSquare_two]
    let θ : ℝ := 2 / (1 - w 0)
    have h1w : 2 < 1 - w 0 := by linarith
    have hline : AffineMap.lineMap !₂[(1 : ℝ), -1] w θ = !₂[-1, -1] := by
      ext i; fin_cases i
      · rw [AffineMap.lineMap_apply_module']
        change θ * (w 0 - 1) + 1 = -1
        dsimp [θ]; field_simp [(by linarith : 1 - w 0 ≠ 0)]; ring
      · rw [AffineMap.lineMap_apply_module']
        change θ * (w 1 - -1) + -1 = -1
        rw [hw1]; ring
    have hne : (!₂[(1 : ℝ), -1] : Plane) ≠ w := fun heq ↦ by
      have h0 := congrArg (fun p : Plane ↦ p 0) heq
      have hl : (!₂[(1 : ℝ), -1] : Plane) 0 = 1 := rfl
      rw [hl] at h0
      linarith
    exact hline ▸ sbtw_lineMap_iff.mpr ⟨hne, div_pos zero_lt_two (by linarith),
      (div_lt_one (by linarith)).mpr h1w⟩
  exact ⟨x, hx_dom, hnorm, not_isUnsteady_iff_isSteady.mpr hst,
    ⟨w, hw_seg, mem_allSideExtensions_iff.mpr ⟨2, Or.inl hw_cw⟩⟩⟩

/-- Refutation of the literal printed version of Lemma 3.6 (`lem:crossings`). -/
theorem not_lem_crossings_literal :
    ¬ ∀ (n : ℕ) [NeZero n] (Q : Polygon Plane n),
      Q.IsStrictlyPosConvex stdPlaneOrientation → (0 : Plane) ∈ interior (Q.hull ℝ) →
      ∀ x ∈ nonsingularDomain (Q.hull ℝ), 8 * Metric.diam (Q.hull ℝ) ≤ ‖x‖ →
        (IsUnsteady Q x ↔ (segment ℝ x (outerLengthBilliard (Q.hull ℝ)
          (outerLengthBilliard (Q.hull ℝ) x)) ∩ allSideExtensions Q).Nonempty) := by
  intro hall
  obtain ⟨x, hx_dom, hnorm, hnst, hinter⟩ := exists_counterexample_lem_crossings
  exact hnst ((hall 4 stdSquare isStrictlyPosConvex_stdSquare
    zero_mem_interior_stdSquare_hull x hx_dom hnorm).mpr hinter)

end CrossingsErratum

/-! ### Section 3: Counterexamples to Literal `cor:unsteady_count` and `L780-786` Jump Sums -/

section UnsteadyCountAndJumpErrata

private lemma stdSquare_wrap_at_31 {x : Plane}
    (hx : x ∈ openBox (-24 - 1 / (2 ^ 160 : ℝ)) (-24 + 1 / (2 ^ 160 : ℝ))
      (-3 / 2 - 1 / (2 ^ 160 : ℝ)) (-3 / 2 + 1 / (2 ^ 160 : ℝ))) :
    let T := outerLengthBilliard (stdSquare.hull ℝ)
    WrapsAroundAt (stdSquare.hull ℝ) x 31 ∧
    (∀ m < 31, ¬ WrapsAroundAt (stdSquare.hull ℝ) x m) ∧
    onceAroundOrbit (stdSquare.hull ℝ) x = (fun k ↦ T^[k] x) '' Iic 62 := by
  intro T
  obtain ⟨-, -, hneg1, hpos2, hneg3, -, -⟩ := stdSquare_unsteady_count_cert hx
  have hw31 : WrapsAroundAt (stdSquare.hull ℝ) x 31 := by
    rw [wrapsAroundAt_iff, relPolarArg_pos_iff, relPolarArg_nonpos_iff]
    refine ⟨by norm_num, ?_, ?_⟩
    · have h60 := hpos2 30 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
      simpa using h60
    · exact hneg3.le
  have hno_lt : ∀ m < 31, ¬ WrapsAroundAt (stdSquare.hull ℝ) x m := by
    intro m hm hwm
    rw [wrapsAroundAt_iff, relPolarArg_pos_iff, relPolarArg_nonpos_iff] at hwm
    rcases hwm with ⟨hm_pos, hm_prev, hm_cur⟩
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have hm1 : m = 1 := by omega
      subst hm1
      simp only [Nat.sub_self, mul_zero, Function.iterate_zero, id_eq,
        Orientation.areaForm_apply_self, lt_self_iff_false] at hm_prev
    · rcases le_or_gt m 16 with hm16 | hm17
      · have hmem : m - 1 ∈ Finset.Icc 1 15 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hlt := hneg1 (m - 1) hmem
        linarith
      · have hmem : m ∈ Finset.Icc 16 30 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hgt := hpos2 m hmem
        linarith
  have hex : ∃ N : ℕ, WrapsAroundAt (stdSquare.hull ℝ) x N := ⟨31, hw31⟩
  have hfind : @Nat.find _ (Classical.decPred _) hex = 31 :=
    le_antisymm (@Nat.find_min' _ (Classical.decPred _) hex 31 hw31)
      (not_lt.mp fun hlt ↦ hno_lt _ hlt (@Nat.find_spec _ (Classical.decPred _) hex))
  refine ⟨hw31, hno_lt, ?_⟩
  rw [onceAroundOrbit_of_exists hex, hfind]

/-- **Counterexample to literal `cor:unsteady_count` (unsteady count,
`fourth_polygons.tex:560-564`)**: on `stdSquare` near `(-24, -3/2)`, there exists
`x ∈ nonsingularDomain (stdSquare.hull ℝ)` whose entire once-around orbit satisfies
`8 * diam ≤ ‖y‖`, yet `onceAroundOrbit (stdSquare.hull ℝ) x` contains `10 > 2 * 4 + 1`
distinct unsteady points. -/
theorem exists_counterexample_cor_unsteady_count :
    ∃ x ∈ nonsingularDomain (stdSquare.hull ℝ),
      (∀ y ∈ onceAroundOrbit (stdSquare.hull ℝ) x, 8 * Metric.diam (stdSquare.hull ℝ) ≤ ‖y‖) ∧
      2 * 4 + 1 < {y ∈ onceAroundOrbit (stdSquare.hull ℝ) x | IsUnsteady stdSquare y}.ncard := by
  have hdisj := disjoint_openBox_stdSquare (a₀ := -24 - 1 / (2 ^ 160 : ℝ))
    (b₀ := -24 + 1 / (2 ^ 160 : ℝ)) (a₁ := -3 / 2 - 1 / (2 ^ 160 : ℝ))
    (b₁ := -3 / 2 + 1 / (2 ^ 160 : ℝ)) (by norm_num)
  obtain ⟨x, hxB, hx_dom⟩ := exists_mem_openBox_nonsingularDomain isStrictlyPosConvex_stdSquare
    (by norm_num) (by norm_num) hdisj
  obtain ⟨-, hnormSq, -, -, -, hunsteady, hinj⟩ := stdSquare_unsteady_count_cert hxB
  obtain ⟨-, -, horb⟩ := stdSquare_wrap_at_31 hxB
  let T := outerLengthBilliard (stdSquare.hull ℝ)
  have hnorm_all : ∀ y ∈ onceAroundOrbit (stdSquare.hull ℝ) x,
      8 * Metric.diam (stdSquare.hull ℝ) ≤ ‖y‖ := by
    intro y hy
    rw [horb] at hy
    rcases hy with ⟨k, hk62, rfl⟩
    rw [diam_stdSquare_hull]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [hnormSq k hk62]
  let S : Finset ℕ := {0, 1, 15, 16, 30, 31, 45, 46, 60, 61}
  let U : Finset Plane := S.image (fun i ↦ T^[i] x)
  have hU_sub : (U : Set Plane) ⊆
      {y ∈ onceAroundOrbit (stdSquare.hull ℝ) x | IsUnsteady stdSquare y} := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, hiS, rfl⟩
    have hi62 : i ≤ 62 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, S] at hiS
      rcases hiS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    refine ⟨?_, hunsteady i hiS⟩
    rw [horb]
    exact ⟨i, hi62, rfl⟩
  have hfin : {y ∈ onceAroundOrbit (stdSquare.hull ℝ) x | IsUnsteady stdSquare y}.Finite := by
    have horb_fin : (onceAroundOrbit (stdSquare.hull ℝ) x).Finite := by
      rw [horb]
      exact (Set.finite_Iic 62).image _
    exact horb_fin.subset fun _ hy ↦ hy.1
  have hU_card : U.card = 10 := by
    rw [Finset.card_image_of_injOn hinj]
    decide
  have hncard : 10 ≤ {y ∈ onceAroundOrbit (stdSquare.hull ℝ) x | IsUnsteady stdSquare y}.ncard := by
    calc 10 = U.card := hU_card.symm
      _ = (U : Set Plane).ncard := (Set.ncard_coe_finset U).symm
      _ ≤ _ := Set.ncard_le_ncard hU_sub hfin
  exact ⟨x, hx_dom, hnorm_all, by omega⟩

/-- Refutation of the literal unsteady-count bound in Corollary 3.7 (`cor:unsteady_count`). -/
theorem not_cor_unsteady_count_literal :
    ¬ ∀ (n : ℕ) [NeZero n] (Q : Polygon Plane n),
      Q.IsStrictlyPosConvex stdPlaneOrientation → (0 : Plane) ∈ interior (Q.hull ℝ) →
      ∀ x ∈ nonsingularDomain (Q.hull ℝ),
        (∀ y ∈ onceAroundOrbit (Q.hull ℝ) x, 8 * Metric.diam (Q.hull ℝ) ≤ ‖y‖) →
        {y ∈ onceAroundOrbit (Q.hull ℝ) x | IsUnsteady Q y}.ncard ≤ 2 * n + 1 := by
  intro hall
  obtain ⟨x, hx_dom, hnorm, hgt⟩ := exists_counterexample_cor_unsteady_count
  have hle := hall 4 stdSquare isStrictlyPosConvex_stdSquare
    zero_mem_interior_stdSquare_hull x hx_dom hnorm
  omega

private lemma smallTri_wrap_at_30 {x : Plane}
    (hx : x ∈ openBox (18 - 1 / (2 ^ 160 : ℝ)) (18 + 1 / (2 ^ 160 : ℝ))
      (1 / 5 - 1 / (2 ^ 161 : ℝ)) (1 / 5 + 1 / (2 ^ 161 : ℝ))) :
    let T := outerLengthBilliard (smallTri.hull ℝ)
    WrapsAroundAt (smallTri.hull ℝ) x 30 ∧
    (∀ m < 30, ¬ WrapsAroundAt (smallTri.hull ℝ) x m) ∧
    onceAroundOrbit (smallTri.hull ℝ) x = (fun k ↦ T^[k] x) '' Iic 60 := by
  intro T
  obtain ⟨-, -, hneg1, hpos2, hneg3, -, -⟩ := smallTri_steady_runs_cert hx
  have hw30 : WrapsAroundAt (smallTri.hull ℝ) x 30 := by
    rw [wrapsAroundAt_iff, relPolarArg_pos_iff, relPolarArg_nonpos_iff]
    refine ⟨by norm_num, ?_, ?_⟩
    · have h58 := hpos2 29 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
      simpa using h58
    · exact hneg3.le
  have hno_lt : ∀ m < 30, ¬ WrapsAroundAt (smallTri.hull ℝ) x m := by
    intro m hm hwm
    rw [wrapsAroundAt_iff, relPolarArg_pos_iff, relPolarArg_nonpos_iff] at hwm
    rcases hwm with ⟨hm_pos, hm_prev, hm_cur⟩
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have hm1 : m = 1 := by omega
      subst hm1
      simp only [Nat.sub_self, mul_zero, Function.iterate_zero, id_eq,
        Orientation.areaForm_apply_self, lt_self_iff_false] at hm_prev
    · rcases le_or_gt m 15 with hm15 | hm16
      · have hmem : m - 1 ∈ Finset.Icc 1 14 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hlt := hneg1 (m - 1) hmem
        linarith
      · have hmem : m ∈ Finset.Icc 15 29 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hgt := hpos2 m hmem
        linarith
  have hex : ∃ N : ℕ, WrapsAroundAt (smallTri.hull ℝ) x N := ⟨30, hw30⟩
  have hfind : @Nat.find _ (Classical.decPred _) hex = 30 :=
    le_antisymm (@Nat.find_min' _ (Classical.decPred _) hex 30 hw30)
      (not_lt.mp fun hlt ↦ hno_lt _ hlt (@Nat.find_spec _ (Classical.decPred _) hex))
  refine ⟨hw30, hno_lt, ?_⟩
  rw [onceAroundOrbit_of_exists hex, hfind]

/-- **Counterexample to literal `cor:unsteady_count` (steady runs,
`fourth_polygons.tex:560-564`)**: on `smallTri` near `(18, 1/5)`, there exists
`x ∈ nonsingularDomain (smallTri.hull ℝ)` with minimal wrap `N = 30` (`2N = 60`),
`8 * diam ≤ ‖T^[k] x‖` for all `k ≤ 2N`, and `7 > 2 * 3` maximal contiguous steady runs. -/
theorem exists_counterexample_cor_unsteady_runs :
    ∃ x ∈ nonsingularDomain (smallTri.hull ℝ), ∃ N : ℕ,
      WrapsAroundAt (smallTri.hull ℝ) x N ∧
      (∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt (smallTri.hull ℝ) x m) ∧
      (∀ k ≤ 2 * N, 8 * Metric.diam (smallTri.hull ℝ) ≤
        ‖(outerLengthBilliard (smallTri.hull ℝ))^[k] x‖) ∧
      ∃ R : Finset (ℕ × ℕ),
        (∀ r ∈ R, IsMaximalSteadyRun smallTri x (2 * N) r.1 r.2) ∧ 2 * 3 < R.card := by
  let B := openBox (18 - 1 / (2 ^ 160 : ℝ)) (18 + 1 / (2 ^ 160 : ℝ))
    (1 / 5 - 1 / (2 ^ 161 : ℝ)) (1 / 5 + 1 / (2 ^ 161 : ℝ))
  have hdisj : Disjoint B (smallTri.hull ℝ) := by
    rw [Set.disjoint_left]
    intro z hzB hzK
    rw [mem_openBox_iff] at hzB
    have hsub := hull_smallTri_subset hzK
    have hpow : (1 / (2 ^ 160 : ℝ)) < 1 := by norm_num
    linarith
  obtain ⟨x, hxB, hx_dom⟩ := exists_mem_openBox_nonsingularDomain isStrictlyPosConvex_smallTri
    (by norm_num) (by norm_num) hdisj
  obtain ⟨-, hnormSq, -, -, -, hunst, hst⟩ := smallTri_steady_runs_cert hxB
  obtain ⟨hw30, hno30, -⟩ := smallTri_wrap_at_30 hxB
  have hnorm_all : ∀ k ≤ 2 * 30, 8 * Metric.diam (smallTri.hull ℝ) ≤
      ‖(outerLengthBilliard (smallTri.hull ℝ))^[k] x‖ := by
    intro k hk
    rw [diam_smallTri_hull]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [hnormSq k hk]
  let U : Finset ℕ := {5, 14, 25, 34, 45, 54}
  let R : Finset (ℕ × ℕ) := {(0, 5), (6, 14), (15, 25), (26, 34), (35, 45), (46, 54), (55, 60)}
  have hrun : ∀ a b : ℕ, a < b → b ≤ 60 → (∀ i ∈ Finset.Ico a b, i ∉ U) →
      (a = 0 ∨ a - 1 ∈ U) → (b = 60 ∨ b ∈ U) → IsMaximalSteadyRun smallTri x 60 a b := by
    intro a b hab hb60 hIco ha hb
    refine isMaximalSteadyRun_iff.mpr ⟨hab, hb60, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [mem_Ico] at hi
      exact hst i (lt_of_lt_of_le hi.2 hb60) (hIco i (Finset.mem_Ico.mpr hi))
    · rcases ha with rfl | haU
      · exact Or.inl rfl
      · exact Or.inr (hunst _ haU)
    · rcases hb with rfl | hbU
      · exact Or.inl rfl
      · exact Or.inr (hunst _ hbU)
  have hR_spec : ∀ r ∈ R, IsMaximalSteadyRun smallTri x (2 * 30) r.1 r.2 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, R] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hrun _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hR_card : R.card = 7 := by decide
  exact ⟨x, hx_dom, 30, hw30, fun m _ hm ↦ hno30 m hm, hnorm_all, R, hR_spec, by omega⟩

/-- Refutation of the literal `2n` steady-phase bound in Corollary 3.7 (`cor:unsteady_count`). -/
theorem not_cor_unsteady_runs_literal :
    ¬ ∀ (n : ℕ) [NeZero n] (Q : Polygon Plane n),
      Q.IsStrictlyPosConvex stdPlaneOrientation → (0 : Plane) ∈ interior (Q.hull ℝ) →
      ∀ x ∈ nonsingularDomain (Q.hull ℝ), ∀ N : ℕ,
        WrapsAroundAt (Q.hull ℝ) x N →
        (∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt (Q.hull ℝ) x m) →
        (∀ k ≤ 2 * N, 8 * Metric.diam (Q.hull ℝ) ≤ ‖(outerLengthBilliard (Q.hull ℝ))^[k] x‖) →
        ∀ R : Finset (ℕ × ℕ),
          (∀ r ∈ R, IsMaximalSteadyRun Q x (2 * N) r.1 r.2) → R.card ≤ 2 * n := by
  intro hall
  obtain ⟨x, hx_dom, N, hW, hmin, hnorm, R, hR, hgt⟩ := exists_counterexample_cor_unsteady_runs
  have hle := hall 3 smallTri isStrictlyPosConvex_smallTri zero_mem_interior_smallTri_hull
    x hx_dom N hW hmin hnorm R hR
  omega

private lemma two_le_dist_stdSquare {a b : Fin 4} (hab : a ≠ b) :
    2 ≤ dist (stdSquare a) (stdSquare b) := by
  refine (sq_le_sq₀ (by norm_num) dist_nonneg).mp ?_
  rw [dist_eq_norm, norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num

private lemma perimeter_stdSquare : stdSquare.perimeter = 8 := by
  rw [Polygon.perimeter_def, Fin.sum_univ_four]
  have hlen (i : Fin 4) : stdSquare.edgeLength i = 2 := by
    rw [Polygon.edgeLength_def]
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
    rw [dist_eq_norm, norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply]
    fin_cases i <;> norm_num
  rw [hlen 0, hlen 1, hlen 2, hlen 3]; norm_num

/-- **Counterexamples to literal `L780-786` jump sums (`fourth_polygons.tex:780-786`)**: on the
`(-24, -3/2)` orbit of `stdSquare` (`N = 31`), `2 * ∑_{i unst.} |l_i r_{i+1}| ≥ 40 > 4 * p = 32`
and `2 * ∑_{i unst.} |l_i r_{i+1}| + 3 * d > (4 * π + 3) * d`. -/
theorem exists_counterexample_L780_jump_sum :
    ∃ x ∈ nonsingularDomain (stdSquare.hull ℝ), ∃ N : ℕ,
      WrapsAroundAt (stdSquare.hull ℝ) x N ∧
      (∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt (stdSquare.hull ℝ) x m) ∧
      (∀ y ∈ onceAroundOrbit (stdSquare.hull ℝ) x, 8 * Metric.diam (stdSquare.hull ℝ) ≤ ‖y‖) ∧
      let T := outerLengthBilliard (stdSquare.hull ℝ)
      let jumpSum := ∑ i ∈ @Finset.filter _ (fun i ↦ IsUnsteady stdSquare (T^[i] x))
          (Classical.decPred _) (Finset.range (2 * N)),
        dist (stdSquare (leftVertex stdSquare (T^[i] x)))
          (stdSquare (rightVertex stdSquare (T^[i + 1] x)))
      40 ≤ 2 * jumpSum ∧ 4 * stdSquare.perimeter < 2 * jumpSum ∧
        (4 * Real.pi + 3) * Metric.diam (stdSquare.hull ℝ) <
          2 * jumpSum + 3 * Metric.diam (stdSquare.hull ℝ) := by
  have hdisj := disjoint_openBox_stdSquare (a₀ := -24 - 1 / (2 ^ 160 : ℝ))
    (b₀ := -24 + 1 / (2 ^ 160 : ℝ)) (a₁ := -3 / 2 - 1 / (2 ^ 160 : ℝ))
    (b₁ := -3 / 2 + 1 / (2 ^ 160 : ℝ)) (by norm_num)
  obtain ⟨x, hxB, hx_dom⟩ := exists_mem_openBox_nonsingularDomain isStrictlyPosConvex_stdSquare
    (by norm_num) (by norm_num) hdisj
  obtain ⟨-, hnormSq, -, -, -, hunsteady, -⟩ := stdSquare_unsteady_count_cert hxB
  obtain ⟨hw31, hno31, horb⟩ := stdSquare_wrap_at_31 hxB
  let T := outerLengthBilliard (stdSquare.hull ℝ)
  have hnorm_all : ∀ y ∈ onceAroundOrbit (stdSquare.hull ℝ) x,
      8 * Metric.diam (stdSquare.hull ℝ) ≤ ‖y‖ := by
    intro y hy
    rw [horb] at hy
    rcases hy with ⟨k, hk62, rfl⟩
    rw [diam_stdSquare_hull]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [hnormSq k hk62]
  let S : Finset ℕ := {0, 1, 15, 16, 30, 31, 45, 46, 60, 61}
  let F : Finset ℕ := @Finset.filter _ (fun i ↦ IsUnsteady stdSquare (T^[i] x))
    (Classical.decPred _) (Finset.range (2 * 31))
  have hSF : S ⊆ F := fun i hi ↦ by
    classical
    have hi62 : i < 2 * 31 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, S] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi62, hunsteady i hi⟩
  have hS_term : ∀ i ∈ S, (2 : ℝ) ≤ dist (stdSquare (leftVertex stdSquare (T^[i] x)))
      (stdSquare (rightVertex stdSquare (T^[i + 1] x))) := fun i hi ↦ by
    have hu := hunsteady i hi
    rw [isUnsteady_iff] at hu
    change leftVertex stdSquare (T^[i] x) ≠ rightVertex stdSquare (T (T^[i] x)) at hu
    rw [← Function.iterate_succ_apply' T i x] at hu
    exact two_le_dist_stdSquare hu
  have hS_sum : (20 : ℝ) ≤ ∑ i ∈ S, dist (stdSquare (leftVertex stdSquare (T^[i] x)))
      (stdSquare (rightVertex stdSquare (T^[i + 1] x))) := by
    calc (20 : ℝ) = ∑ _i ∈ S, (2 : ℝ) := by
          have hcard : S.card = 10 := by decide
          simp [hcard]; norm_num
      _ ≤ _ := Finset.sum_le_sum hS_term
  have hF_sum : (20 : ℝ) ≤ ∑ i ∈ F, dist (stdSquare (leftVertex stdSquare (T^[i] x)))
      (stdSquare (rightVertex stdSquare (T^[i + 1] x))) :=
    hS_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ ↦ dist_nonneg)
  have h40 : 40 ≤ 2 * ∑ i ∈ F, dist (stdSquare (leftVertex stdSquare (T^[i] x)))
      (stdSquare (rightVertex stdSquare (T^[i + 1] x))) := by linarith
  have hsqrt2 : √2 < 3 / 2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by
    rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h4pi3 : (4 * Real.pi + 3) * Metric.diam (stdSquare.hull ℝ) <
      40 + 3 * Metric.diam (stdSquare.hull ℝ) := by
    rw [diam_stdSquare_hull]
    nlinarith [Real.pi_pos, Real.sqrt_nonneg 2]
  exact ⟨x, hx_dom, 31, hw31, fun m _ hm ↦ hno31 m hm, hnorm_all, h40,
    by rw [perimeter_stdSquare]; linarith, by linarith⟩

/-- Refutation of the literal jump-sum inequality `2 * ∑_{i unst.} |r_{i+1} l_i| ≤ 4 * Q.perimeter`
from `fourth_polygons.tex:780-782`. -/
theorem not_L780_jump_sum_literal :
    ¬ ∀ (n : ℕ) [NeZero n] (Q : Polygon Plane n),
      Q.IsStrictlyPosConvex stdPlaneOrientation → (0 : Plane) ∈ interior (Q.hull ℝ) →
      ∀ x ∈ nonsingularDomain (Q.hull ℝ), ∀ N : ℕ,
        WrapsAroundAt (Q.hull ℝ) x N →
        (∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt (Q.hull ℝ) x m) →
        (∀ y ∈ onceAroundOrbit (Q.hull ℝ) x, 8 * Metric.diam (Q.hull ℝ) ≤ ‖y‖) →
        let T := outerLengthBilliard (Q.hull ℝ)
        2 * ∑ i ∈ @Finset.filter _ (fun i ↦ IsUnsteady Q (T^[i] x))
            (Classical.decPred _) (Finset.range (2 * N)),
          dist (Q (leftVertex Q (T^[i] x))) (Q (rightVertex Q (T^[i + 1] x))) ≤
            4 * Q.perimeter := by
  intro hall
  obtain ⟨x, hx_dom, N, hW, hmin, hnorm, -, hgt, -⟩ := exists_counterexample_L780_jump_sum
  have hle := hall 4 stdSquare isStrictlyPosConvex_stdSquare zero_mem_interior_stdSquare_hull
    x hx_dom N hW hmin hnorm
  dsimp only at hle hgt
  linarith

end UnsteadyCountAndJumpErrata

/-! ### Section 4: Counterexample to Literal Lemma 3.11 (`lem:unsteady`) -/

section UnsteadyHausdorffErratum

/-- **Counterexample to literal `lem:unsteady` (`fourth_polygons.tex:696-701`)**: on `smallTri`
near `(-17, -10)`, there exists `x ∈ nonsingularDomain (smallTri.hull ℝ)` with
`6 * diam ≤ ‖x‖` and `IsSteady smallTri x` (so `2 * |l_0 r_1| = 0`), yet
`Metric.hausdorffDist (virtualEllipse smallTri x) (virtualEllipse smallTri (T x)) ≥ 1 / 20`. -/
theorem exists_counterexample_lem_unsteady :
    ∃ x ∈ nonsingularDomain (smallTri.hull ℝ),
      6 * Metric.diam (smallTri.hull ℝ) ≤ ‖x‖ ∧
      IsSteady smallTri x ∧
      (1 / 20 : ℝ) ≤ Metric.hausdorffDist (virtualEllipse smallTri x)
        (virtualEllipse smallTri (outerLengthBilliard (smallTri.hull ℝ) x)) ∧
      2 * dist (smallTri (leftVertex smallTri x))
        (smallTri (rightVertex smallTri (outerLengthBilliard (smallTri.hull ℝ) x))) = 0 := by
  let B := openBox (-17 - 1 / (2 ^ 10 : ℝ)) (-17 + 1 / (2 ^ 10 : ℝ))
    (-10 - 1 / (2 ^ 10 : ℝ)) (-10 + 1 / (2 ^ 10 : ℝ))
  have hdisj : Disjoint B (smallTri.hull ℝ) := by
    rw [Set.disjoint_left]
    intro z hzB hzK
    rw [mem_openBox_iff] at hzB
    have hsub := hull_smallTri_subset hzK
    linarith
  obtain ⟨x, hxB, hx_dom⟩ := exists_mem_openBox_nonsingularDomain isStrictlyPosConvex_smallTri
    (by norm_num) (by norm_num) hdisj
  obtain ⟨-, -, hst, hl0, hr0, hx1_0lo, hx1_0hi, hx1_1lo, hx1_1hi, hx2_0⟩ :=
    smallTri_unsteady_cert hxB
  rw [mem_openBox_iff] at hxB
  let T := outerLengthBilliard (smallTri.hull ℝ)
  have hnorm6 : 6 * Metric.diam (smallTri.hull ℝ) ≤ ‖x‖ := by
    rw [diam_smallTri_hull]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [norm_sq_fin2, mul_pow, Real.sq_sqrt (by norm_num)]
    have hx0_lt : x 0 < -16 := by linarith
    have hx1_lt : x 1 < -9 := by linarith
    nlinarith
  have hd1 : dist !₂[(-1 : ℝ), 1] (T x) < 207 / 10 := by
    refine (sq_lt_sq₀ dist_nonneg (by norm_num)).mp ?_
    rw [dist_comm, dist_eq_norm, norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : (T x 0 - -1) ^ 2 < (189 / 10 : ℝ) ^ 2 := by nlinarith
    have h1 : (T x 1 - 1) ^ 2 < (42 / 5 : ℝ) ^ 2 := by nlinarith
    linarith [show (189 / 10 : ℝ) ^ 2 + (42 / 5) ^ 2 < (207 / 10) ^ 2 by norm_num]
  have hd2 : dist !₂[(1 : ℝ), 0] (T x) < 194 / 10 := by
    refine (sq_lt_sq₀ dist_nonneg (by norm_num)).mp ?_
    rw [dist_comm, dist_eq_norm, norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : (T x 0 - 1) ^ 2 < (169 / 10 : ℝ) ^ 2 := by nlinarith
    have h1 : (T x 1 - 0) ^ 2 < (47 / 5 : ℝ) ^ 2 := by nlinarith
    linarith [show (169 / 10 : ℝ) ^ 2 + (47 / 5) ^ 2 < (194 / 10) ^ 2 by norm_num]
  have hP_lo : ∀ P ∈ virtualEllipse smallTri x, -401 / 20 < P 0 := fun P hP ↦ by
    rw [mem_virtualEllipse_iff, virtualEndpoint_of_isSteady hst, hl0, hr0, smallTri_one,
      smallTri_zero] at hP
    have hsum : dist !₂[(-1 : ℝ), 1] P + dist !₂[(1 : ℝ), 0] P < 401 / 10 := by linarith
    have hle1 : -1 - P 0 ≤ dist !₂[(-1 : ℝ), 1] P := by
      have h := Real.norm_eq_abs (!₂[(-1 : ℝ), 1] 0 - P 0) ▸
        PiLp.norm_apply_le (!₂[(-1 : ℝ), 1] - P) 0
      rw [← dist_eq_norm] at h
      simp only [Matrix.cons_val_zero] at h
      linarith [(abs_le.mp h).2]
    have hle2 : 1 - P 0 ≤ dist !₂[(1 : ℝ), 0] P := by
      have h := Real.norm_eq_abs (!₂[(1 : ℝ), 0] 0 - P 0) ▸
        PiLp.norm_apply_le (!₂[(1 : ℝ), 0] - P) 0
      rw [← dist_eq_norm] at h
      simp only [Matrix.cons_val_zero] at h
      linarith [(abs_le.mp h).2]
    linarith
  have hx2_mem : T (T x) ∈ virtualEllipse smallTri (T x) :=
    outerLengthBilliard_mem_virtualEllipse smallTri (T x)
  have hE₀_ne : (virtualEllipse smallTri x).Nonempty :=
    ⟨T x, outerLengthBilliard_mem_virtualEllipse smallTri x⟩
  have hE₀_cpt : IsCompact (virtualEllipse smallTri x) := by
    rw [virtualEllipse_def, focalEllipseThrough_def]
    exact isCompact_focalEllipse _ _ _
  have hE₁_ne : (virtualEllipse smallTri (T x)).Nonempty := ⟨T (T x), hx2_mem⟩
  have hE₁_cpt : IsCompact (virtualEllipse smallTri (T x)) := by
    rw [virtualEllipse_def, focalEllipseThrough_def]
    exact isCompact_focalEllipse _ _ _
  obtain ⟨P, hP_mem, hP_eq⟩ := hE₀_cpt.exists_infDist_eq_dist hE₀_ne (T (T x))
  have hdist_P : (1 / 20 : ℝ) ≤ dist (T (T x)) P := by
    have hP0 := hP_lo P hP_mem
    have hle : P 0 - T (T x) 0 ≤ dist (T (T x)) P := by
      have h := Real.norm_eq_abs (T (T x) 0 - P 0) ▸ PiLp.norm_apply_le (T (T x) - P) 0
      rw [← dist_eq_norm] at h
      linarith [(abs_le.mp h).1]
    linarith
  have hfin : Metric.hausdorffEDist (virtualEllipse smallTri (T x))
      (virtualEllipse smallTri x) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hE₁_ne hE₀_ne hE₁_cpt.isBounded
      hE₀_cpt.isBounded
  have hinf_le : Metric.infDist (T (T x)) (virtualEllipse smallTri x) ≤
      Metric.hausdorffDist (virtualEllipse smallTri x) (virtualEllipse smallTri (T x)) := by
    rw [Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hx2_mem hfin
  have hdh : (1 / 20 : ℝ) ≤
      Metric.hausdorffDist (virtualEllipse smallTri x) (virtualEllipse smallTri (T x)) := by
    linarith [hP_eq]
  have hzero : 2 * dist (smallTri (leftVertex smallTri x))
      (smallTri (rightVertex smallTri (T x))) = 0 := by
    rw [← isSteady_iff.mp hst, dist_self, mul_zero]
  exact ⟨x, hx_dom, hnorm6, hst, hdh, hzero⟩

/-- Refutation of the literal Hausdorff bound `d_H(E_i, E_{i+1}) ≤ 2 * |l_i r_{i+1}|` in
Lemma 3.11 (`lem:unsteady`). -/
theorem not_lem_unsteady_literal :
    ¬ ∀ (n : ℕ) [NeZero n] (Q : Polygon Plane n),
      Q.IsStrictlyPosConvex stdPlaneOrientation → (0 : Plane) ∈ interior (Q.hull ℝ) →
      ∀ x ∈ nonsingularDomain (Q.hull ℝ), 6 * Metric.diam (Q.hull ℝ) ≤ ‖x‖ →
        Metric.hausdorffDist (virtualEllipse Q x)
          (virtualEllipse Q (outerLengthBilliard (Q.hull ℝ) x)) ≤
          2 * dist (Q (leftVertex Q x))
            (Q (rightVertex Q (outerLengthBilliard (Q.hull ℝ) x))) := by
  intro hall
  obtain ⟨x, hx_dom, hnorm6, -, hdh, hzero⟩ := exists_counterexample_lem_unsteady
  have hle := hall 3 smallTri isStrictlyPosConvex_smallTri zero_mem_interior_smallTri_hull
    x hx_dom hnorm6
  linarith

end UnsteadyHausdorffErratum

end Papers.arxiv_2510_11869
