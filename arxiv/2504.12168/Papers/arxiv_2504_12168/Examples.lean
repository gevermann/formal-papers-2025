module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Dempe, Joydeep Dutta, Tanushree
   Pandit, K. S. Mallikarjuna Rao, "A simple algorithm for the simple bilevel programming (SBP)
   problem", arXiv:2504.12168, https://arxiv.org/abs/2504.12168. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Bilevel.SimpleBilevel
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytical Examples and Distance Reformulation for Simple Bilevel Programming

Formalization of the analytical examples, failure of sublevel approximation, non-Lipschitz
gradient construction, and minimum-distance simple bilevel reformulation from Sections 1, 2, and 5
of Dempe, Dutta, Pandit, and Mallikarjuna Rao (`arXiv:2504.12168`).

## Main declarations

- **Example 1.1**: `ex1Fun`, `ex1Deriv`, `convexOn_ex1Fun`, `hasDerivAt_ex1Fun`,
  `continuous_ex1Deriv`, `not_lipschitzOnWith_ex1Deriv` (in `Papers.«arxiv-2504.12168»`).
- **Example 2.1**: `ex2Set`, `ex2Upper`, `ex2Lower`, `ex2Lower_argminSet`, `ex2Sbp_solSet`,
  `ex2Perturbed_sublevelMinSet` (in `Papers.«arxiv-2504.12168»`).
- **Subsection 5.1**: `ex51Set`, `ex51Upper`, `ex51Lower`, `ex51LowerGrad`, `ex51Star`,
  `ex51Set_nonempty`, `isCompact_ex51Set`, `convex_ex51Set`, `convexOn_ex51Upper`,
  `convexOn_ex51Lower`, `hasGradientAt_ex51Lower`, `lipschitzWith_ex51LowerGrad`,
  `ex51Lower_argminSet`, `ex51Sbp_solSet` (in `Papers.«arxiv-2504.12168»`).
- **Subsection 5.2(i)**: `ex52Upper`, `ex52Lower`, `ex52Star`, `ex52Lower_argminSet`,
  `ex52Sbp_solSet`, `ex52Star_mem_sbpSolSet` (in `Papers.«arxiv-2504.12168»`).
- **Subsection 5.3**: `mem_simpleBilevelSolSet_half_norm_sq_iff`,
  `metricProj_mem_simpleBilevelSolSet_half_norm_sq`, `ex53Set`, `ex53Obj`, `convexOn_ex53Obj`,
  `ex53Obj_argminSet`, `ex53_dist_case1`, `ex53_dist_case2`, `ex53_dist_case3`
  (in `Papers.«arxiv-2504.12168»`).

## Source correspondence

Corresponds to `DempeJNSAO.tex` (`arXiv:2504.12168`):
- **Example 1.1**: `ex1Fun`, `ex1Deriv`, differentiability, convexity, continuity, and failure
  of Lipschitz continuity on `[-1, 1]`.
- **Example 2.1 (`\label{op,g,sp}`)**: `ex2Set`, `ex2Upper`, `ex2Lower`, lower-level argmin,
  SBP solution `{0}`, and `ε`-sublevel minimizer `{1}` for `0 < δ ≤ ε`.
- **Subsection 5.1 (`\label{example1}`)**: `ex51Set`, `ex51Upper`, `ex51Lower`,
  `ex51LowerGrad`, `ex51Star`, convexity/compactness, `4`-Lipschitz gradient, and SBP solution.
- **Subsection 5.2(i) (`\eqref{ex2}`)**: `ex52Upper`, `ex52Lower`, `ex52Star`, affine solution
  set of `Ax = b`, and minimum `ℓ₁`-norm SBP solution set.
- **Subsection 5.3 (`\label{example3}`, `\eqref{ex3}`)**: minimum-distance SBP equivalence,
  metric projection membership, and closest points in `ex53Set` for `(0, -3)`, `(2, 3)`, `(0, 3)`.

-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2504_12168

/-! ### Example 1.1: Differentiable convex function without Lipschitz gradient -/

section Example1

/-- The univariate convex `C¹` function `g(x) = x^(3/2)` for `x ≥ 0` and `0` for `x < 0`. -/
noncomputable def ex1Fun (x : ℝ) : ℝ := if 0 ≤ x then x ^ ((3 : ℝ) / 2) else 0

/-- The derivative `g'(x) = (3/2) x^(1/2)` for `x ≥ 0` and `0` for `x < 0`. -/
noncomputable def ex1Deriv (x : ℝ) : ℝ := if 0 ≤ x then (3 / 2 : ℝ) * x ^ ((1 : ℝ) / 2) else 0

/-- Everywhere differentiability of `ex1Fun` with derivative `ex1Deriv`. -/
theorem hasDerivAt_ex1Fun (x : ℝ) : HasDerivAt ex1Fun (ex1Deriv x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : ex1Fun =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht; simp [ex1Fun, not_le.mpr ht]
    simpa [ex1Deriv, not_le.mpr hx] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : ex1Fun 0 = 0 := by simp [ex1Fun]
    have hd0 : ex1Deriv 0 = 0 := by simp [ex1Deriv]
    rw [h0, hd0, tendsto_zero_iff_norm_tendsto_zero]
    have hc : Continuous fun t : ℝ ↦ ‖t ^ ((1 : ℝ) / 2)‖ :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)).norm
    have hlim : Tendsto (fun t : ℝ ↦ ‖t ^ ((1 : ℝ) / 2)‖) (𝓝[≠] 0) (𝓝 0) :=
      (by simpa using hc.tendsto (0 : ℝ) :
        Tendsto (fun t : ℝ ↦ ‖t ^ ((1 : ℝ) / 2)‖) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [zero_add]
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · simp [ex1Fun, not_le.mpr hlt]
    · simp only [ex1Fun, hgt.le, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      have hpow : t⁻¹ * t ^ ((3 : ℝ) / 2) = t ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add hgt]; norm_num
      rw [hpow]
  · have hev : ex1Fun =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ ((3 : ℝ) / 2) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht; simp [ex1Fun, ht.le]
    have hd := (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq hev
    simpa [ex1Deriv, hx.le, show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num] using hd

/-- Global convexity of `ex1Fun` on `ℝ`. -/
theorem convexOn_ex1Fun : ConvexOn ℝ Set.univ ex1Fun := by
  rw [← strongConvexOn_zero,
    PaperLib.Optimization.FirstOrder.strongConvexOn_iff_monotoneOn_deriv_sub
      convex_univ (fun x _ ↦ hasDerivAt_ex1Fun x)]
  intro x _ y _ hxy; simp only [zero_mul, sub_zero, ex1Deriv]
  split_ifs with hx hy hy
  · gcongr
  · linarith
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hy _)
  · exact le_rfl

/-- Continuity of `ex1Deriv` on `ℝ`. -/
theorem continuous_ex1Deriv : Continuous ex1Deriv := by
  change Continuous fun x : ℝ ↦ if 0 ≤ x then (3 / 2 : ℝ) * x ^ ((1 : ℝ) / 2) else 0
  exact Continuous.if_le (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
    continuous_const continuous_const continuous_id (fun x hx ↦ by rw [← hx]; norm_num)

/-- The derivative `ex1Deriv` fails to be Lipschitz continuous on `[-1, 1]`. -/
theorem not_lipschitzOnWith_ex1Deriv :
    ∀ K : ℝ≥0, ¬ LipschitzOnWith K ex1Deriv (Set.Icc (-1 : ℝ) 1) := by
  intro K hK
  let c : ℝ := (K : ℝ) + 1
  have hc : 1 ≤ c := by dsimp [c]; linarith [K.coe_nonneg]
  have hc_pos : 0 < c := by linarith
  let x : ℝ := (c⁻¹) ^ 2
  have hx_nonneg : 0 ≤ x := sq_nonneg _
  have hx_le_one : x ≤ 1 := by
    have := inv_le_one_of_one_le₀ hc; nlinarith [inv_nonneg.mpr hc_pos.le]
  have hdist := hK.dist_le_mul x ⟨by linarith, hx_le_one⟩ 0 ⟨by norm_num, by norm_num⟩
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdist
  have hsqrt : x ^ ((1 : ℝ) / 2) = c⁻¹ := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_sq (inv_nonneg.mpr hc_pos.le)
  have hd0 : ex1Deriv 0 = 0 := by simp [ex1Deriv]
  have hdx : ex1Deriv x = (3 / 2 : ℝ) * c⁻¹ := by rw [ex1Deriv, ite_eq_left hx_nonneg, hsqrt]
  rw [hdx, hd0, sub_zero, abs_of_nonneg (by positivity), abs_of_nonneg hx_nonneg] at hdist
  have hmul := mul_le_mul_of_nonneg_left hdist (sq_nonneg c)
  have h1 : c ^ 2 * ((3 / 2 : ℝ) * c⁻¹) = (3 / 2 : ℝ) * c := by field_simp [hc_pos.ne']
  have h2 : c ^ 2 * ((K : ℝ) * x) = (K : ℝ) := by dsimp [x]; field_simp [hc_pos.ne']
  linarith

end Example1

/-! ### Example 2.1: Failure of `ε`-sublevel approximation -/

section Example2

/-- Constraint interval `[-2, 2]` in Example 2.1. -/
def ex2Set : Set ℝ := Set.Icc (-2 : ℝ) 2

/-- Upper-level objective `f(x) = (x - 1)^2` in Example 2.1. -/
def ex2Upper (x : ℝ) : ℝ := (x - 1) ^ 2

/-- Lower-level objective `g(x) = 0` for `x ≤ 0` and `δ x^2` for `x > 0`. -/
noncomputable def ex2Lower (δ x : ℝ) : ℝ := if x ≤ 0 then 0 else δ * x ^ 2

private lemma ex2Lower_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ ex2Lower δ x := by
  dsimp [ex2Lower]; split_ifs
  · exact le_rfl
  · positivity

/-- For `0 < δ`, the lower-level optimal set over `[-2, 2]` is `[-2, 0]`. -/
theorem ex2Lower_argminSet {δ : ℝ} (hδ : 0 < δ) :
    Optimization.lowerLevelArgminSet ex2Set (ex2Lower δ) = Set.Icc (-2 : ℝ) 0 := by
  ext x; simp only [Optimization.mem_lowerLevelArgminSet_iff, ex2Set, Set.mem_Icc, IsMinOn,
    IsMinFilter, Filter.eventually_principal]
  refine ⟨fun ⟨⟨hx1, _⟩, hmin⟩ ↦ ⟨hx1, ?_⟩, fun ⟨hx1, hx0⟩ ↦ ⟨⟨hx1, by linarith⟩, fun y _ ↦ ?_⟩⟩
  · by_contra hgt; push Not at hgt
    have h0 := hmin 0 ⟨by norm_num, by norm_num⟩
    simp [ex2Lower, not_le.mpr hgt] at h0; nlinarith [sq_pos_of_pos hgt]
  · simp only [ex2Lower, hx0, ↓reduceIte]; exact ex2Lower_nonneg hδ y

/-- For `0 < δ`, the unique simple bilevel optimal solution of Example 2.1 is `0`. -/
theorem ex2Sbp_solSet {δ : ℝ} (hδ : 0 < δ) :
    Optimization.simpleBilevelSolSet ex2Set ex2Upper (ex2Lower δ) = {0} := by
  ext x; simp only [Optimization.mem_simpleBilevelSolSet_iff, ex2Lower_argminSet hδ, Set.mem_Icc,
    IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_singleton_iff, ex2Upper]
  refine ⟨fun ⟨⟨_, hx0⟩, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := hmin 0 ⟨by norm_num, le_rfl⟩; nlinarith
  · subst h; refine ⟨⟨by norm_num, le_rfl⟩, fun y ⟨_, hy0⟩ ↦ ?_⟩; nlinarith

/-- Whenever `0 < δ ≤ ε`, the `ε`-sublevel problem has unique solution `1`, away from `0`. -/
theorem ex2Perturbed_sublevelMinSet {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    Optimization.sublevelMinSet ex2Set ex2Upper (ex2Lower δ) ε = {1} := by
  ext x; simp only [Optimization.mem_sublevelMinSet_iff, ex2Set, Set.mem_Icc,
    Set.mem_singleton_iff, ex2Upper]
  have hε_pos : 0 < ε := lt_of_lt_of_le hδ hδε
  have h1_low : ex2Lower δ 1 ≤ ε := by
    rw [ex2Lower, ite_eq_right (not_le.mpr zero_lt_one)]; linarith [hε_pos]
  refine ⟨fun ⟨_, _, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h1 := hmin 1 ⟨by norm_num, by norm_num⟩ h1_low; nlinarith [sq_nonneg (x - 1)]
  · subst h
    refine ⟨⟨by norm_num, by norm_num⟩, h1_low, fun y _ _ ↦ ?_⟩
    nlinarith [sq_nonneg (y - 1)]

end Example2

/-! ### Subsection 5.1: 2D affine-quadratic SBP with Lipschitz gradient -/

section Subsection51

/-- Constraint set `C = {y ∈ ℝ² | ‖y‖² ≤ 2, -3 ≤ y₀, y₁ ≤ 1/2}` in Subsection 5.1. -/
def ex51Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ‖y‖ ^ 2 ≤ 2 ∧ -3 ≤ y 0 ∧ y 0 ≤ 1 / 2 ∧ -3 ≤ y 1 ∧ y 1 ≤ 1 / 2}

/-- Affine upper-level objective `f(y) = y₀ + y₁ - 1` in Subsection 5.1. -/
def ex51Upper (y : EuclideanSpace ℝ (Fin 2)) : ℝ := y 0 + y 1 - 1

/-- Lower-level objective `g(y) = (‖y‖ - 1)²` for `‖y‖ ≥ 1` and `0` otherwise. -/
noncomputable def ex51Lower (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 1 ≤ ‖y‖ then (‖y‖ - 1) ^ 2 else 0

/-- Exact gradient `∇g(y) = 2(y - P_B(y))` where `B` is the closed unit ball in `ℝ²`. -/
noncomputable def ex51LowerGrad (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • (y - Optimization.metricProj (Metric.closedBall 0 1) y)

/-- Unique simple bilevel solution `x* = (-1/√2, -1/√2)` in Subsection 5.1. -/
noncomputable def ex51Star : EuclideanSpace ℝ (Fin 2) := !₂[-(1 / Real.sqrt 2), -(1 / Real.sqrt 2)]

@[simp] theorem ex51Star_zero : ex51Star 0 = -(1 / Real.sqrt 2) := by dsimp [ex51Star]
@[simp] theorem ex51Star_one : ex51Star 1 = -(1 / Real.sqrt 2) := by dsimp [ex51Star]

private lemma norm_sq_fin2 (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma unitBall_nonempty : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

private lemma mem_unitBall_proj (y : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj (Metric.closedBall 0 1) y ∈ Metric.closedBall 0 1 :=
  Optimization.metricProj_mem unitBall_nonempty Metric.isClosed_closedBall (convex_closedBall 0 1) y

private lemma unitBall_proj_vi (x : EuclideanSpace ℝ (Fin 2)) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.closedBall 0 1) :
    ⟪x - Optimization.metricProj (Metric.closedBall 0 1) x,
      z - Optimization.metricProj (Metric.closedBall 0 1) x⟫_ℝ ≤ 0 :=
  Optimization.inner_sub_metricProj_le_zero unitBall_nonempty Metric.isClosed_closedBall
    (convex_closedBall 0 1) x hz

private lemma metricProj_unitBall_of_one_le {y : EuclideanSpace ℝ (Fin 2)} (hy : 1 ≤ ‖y‖) :
    Optimization.metricProj (Metric.closedBall 0 1) y = (‖y‖⁻¹) • y := by
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy
  symm
  rw [Optimization.eq_metricProj_iff unitBall_nonempty Metric.isClosed_closedBall
    (convex_closedBall 0 1)]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hy_pos.ne']
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [show y - (‖y‖⁻¹) • y = (1 - ‖y‖⁻¹) • y by module, real_inner_smul_left]
    refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (inv_le_one_of_one_le₀ hy)) ?_
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ hy_pos.ne', one_mul]
    nlinarith [real_inner_le_norm y z]

private lemma ex51Lower_eq_norm_sub_proj_sq (y : EuclideanSpace ℝ (Fin 2)) :
    ex51Lower y = ‖y - Optimization.metricProj (Metric.closedBall 0 1) y‖ ^ 2 := by
  by_cases hy : 1 ≤ ‖y‖
  · rw [ex51Lower, ite_eq_left hy, metricProj_unitBall_of_one_le hy]
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy
    rw [show y - (‖y‖⁻¹) • y = (1 - ‖y‖⁻¹) • y by module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hy))]
    rw [show (1 - ‖y‖⁻¹) * ‖y‖ = ‖y‖ - 1 by field_simp [hy_pos.ne']]
  · have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (not_le.mp hy).le
    simp [ex51Lower, ite_eq_right hy, Optimization.metricProj_eq_self hmem]

/-- The constraint set `ex51Set` is nonempty (`0 ∈ ex51Set`). -/
theorem ex51Set_nonempty : ex51Set.Nonempty := ⟨0, by simp [ex51Set]⟩

/-- The constraint set `ex51Set` is compact. -/
theorem isCompact_ex51Set : IsCompact ex51Set := by
  have heq : ex51Set = Metric.closedBall 0 (Real.sqrt 2) ∩
      ({y | -3 ≤ y 0} ∩ {y | y 0 ≤ 1 / 2} ∩ {y | -3 ≤ y 1} ∩ {y | y 1 ≤ 1 / 2}) := by
    ext y; simp only [ex51Set, Metric.mem_closedBall, dist_zero_right, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    have hsq : ‖y‖ ≤ Real.sqrt 2 ↔ ‖y‖ ^ 2 ≤ 2 := Real.le_sqrt (norm_nonneg y) zero_le_two
    tauto
  rw [heq]
  refine (isCompact_closedBall 0 (Real.sqrt 2)).inter_right ?_
  have hc : ∀ i : Fin 2, Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y i :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
  exact (((isClosed_le continuous_const (hc 0)).inter (isClosed_le (hc 0) continuous_const)).inter
    (isClosed_le continuous_const (hc 1))).inter (isClosed_le (hc 1) continuous_const)

/-- The constraint set `ex51Set` is convex. -/
theorem convex_ex51Set : Convex ℝ ex51Set := by
  intro x hx y hy a b ha hb hab
  simp only [ex51Set, Set.mem_ofPred_eq] at hx hy ⊢
  have hnorm : ‖a • x + b • y‖ ≤ Real.sqrt 2 := by
    have hx' : ‖x‖ ≤ Real.sqrt 2 := (Real.le_sqrt (norm_nonneg x) zero_le_two).mpr hx.1
    have hy' : ‖y‖ ≤ Real.sqrt 2 := (Real.le_sqrt (norm_nonneg y) zero_le_two).mpr hy.1
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * Real.sqrt 2 + b * Real.sqrt 2 := by gcongr
      _ = Real.sqrt 2 := by linear_combination Real.sqrt 2 * hab
  refine ⟨(Real.le_sqrt (norm_nonneg _) zero_le_two).mp hnorm, ?_, ?_, ?_, ?_⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith [hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2,
      hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]

/-- Convexity of the affine upper-level objective `ex51Upper`. -/
theorem convexOn_ex51Upper : ConvexOn ℝ Set.univ ex51Upper := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [ex51Upper, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith [show a * (x 0 + x 1 - 1) + b * (y 0 + y 1 - 1) =
    a * x 0 + b * y 0 + (a * x 1 + b * y 1) - (a + b) by ring, hab]

/-- Fréchet gradient of `ex51Lower` at every point `y : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGradientAt_ex51Lower (y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ex51Lower (ex51LowerGrad y) y := by
  rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL,
    hasFDerivAt_iff_isLittleO_nhds_zero]
  set p := Optimization.metricProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) y
  have hbound : ∀ h : EuclideanSpace ℝ (Fin 2),
      ‖ex51Lower (y + h) - ex51Lower y - innerSL ℝ (ex51LowerGrad y) h‖ ≤ ‖h‖ * ‖h‖ := by
    intro h
    set q := Optimization.metricProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (y + h)
    have hvi_y : ⟪y - p, q - p⟫_ℝ ≤ 0 := unitBall_proj_vi y (mem_unitBall_proj (y + h))
    have hvi_yh : ⟪(y + h) - q, p - q⟫_ℝ ≤ 0 := unitBall_proj_vi (y + h) (mem_unitBall_proj y)
    have hid : ‖(y + h) - p‖ ^ 2 =
        ‖(y + h) - q‖ ^ 2 - 2 * ⟪(y + h) - q, p - q⟫_ℝ + ‖p - q‖ ^ 2 := by
      rw [show (y + h) - p = ((y + h) - q) - (p - q) by abel, norm_sub_sq_real]
    have hexpand_p : ‖(y + h) - p‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * ⟪y - p, h⟫_ℝ + ‖h‖ ^ 2 := by
      rw [show (y + h) - p = (y - p) + h by abel, norm_add_sq_real]
    have hqp : ‖(y + h) - q‖ ^ 2 =
        ‖y - p‖ ^ 2 + 2 * ⟪y - p, h⟫_ℝ - 2 * ⟪y - p, q - p⟫_ℝ + ‖h - (q - p)‖ ^ 2 := by
      rw [show (y + h) - q = (y - p) + (h - (q - p)) by abel, norm_add_sq_real, inner_sub_right]
      ring
    have hlin : innerSL ℝ (ex51LowerGrad y) h = 2 * ⟪y - p, h⟫_ℝ := by
      rw [innerSL_apply_apply]; simp [ex51LowerGrad, p, real_inner_smul_left]
    rw [ex51Lower_eq_norm_sub_proj_sq (y + h), ex51Lower_eq_norm_sub_proj_sq y, hlin,
      Real.norm_eq_abs, abs_le, ← sq]
    change -‖h‖ ^ 2 ≤ ‖(y + h) - q‖ ^ 2 - ‖y - p‖ ^ 2 - 2 * ⟪y - p, h⟫_ℝ ∧
      ‖(y + h) - q‖ ^ 2 - ‖y - p‖ ^ 2 - 2 * ⟪y - p, h⟫_ℝ ≤ ‖h‖ ^ 2
    exact ⟨by linarith [sq_nonneg ‖h - (q - p)‖, sq_nonneg ‖h‖], by linarith [sq_nonneg ‖p - q‖]⟩
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  exact (hbound h).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))

/-- Global convexity of `ex51Lower` on `ℝ²`. -/
theorem convexOn_ex51Lower : ConvexOn ℝ Set.univ ex51Lower := by
  rw [PaperLib.Optimization.FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt
    convex_univ (fun y _ ↦ hasGradientAt_ex51Lower y)]
  intro x _ y _
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hcs := real_inner_le_norm (y - x) (Optimization.metricProj B y - Optimization.metricProj B x)
  have hlip : ‖Optimization.metricProj B y - Optimization.metricProj B x‖ ≤ ‖y - x‖ := by
    simpa [dist_eq_norm] using (Optimization.lipschitzWith_one_metricProj B).dist_le_mul y x
  have hinner : ⟪Optimization.metricProj B y - Optimization.metricProj B x, y - x⟫_ℝ ≤
      ‖y - x‖ ^ 2 := by
    rw [real_inner_comm]; nlinarith [norm_nonneg (y - x),
      norm_nonneg (Optimization.metricProj B y - Optimization.metricProj B x)]
  have hdiff : ex51LowerGrad y - ex51LowerGrad x =
      (2 : ℝ) • ((y - x) - (Optimization.metricProj B y - Optimization.metricProj B x)) := by
    simp only [ex51LowerGrad, B]; module
  rw [hdiff, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]; linarith

/-- The gradient `ex51LowerGrad` is globally `4`-Lipschitz continuous. -/
theorem lipschitzWith_ex51LowerGrad : LipschitzWith 4 ex51LowerGrad := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hdiff : ex51LowerGrad x - ex51LowerGrad y =
      (2 : ℝ) • ((x - y) - (Optimization.metricProj B x - Optimization.metricProj B y)) := by
    simp only [ex51LowerGrad, B]; module
  have hlip : ‖Optimization.metricProj B x - Optimization.metricProj B y‖ ≤ ‖x - y‖ := by
    simpa [dist_eq_norm] using (Optimization.lipschitzWith_one_metricProj B).dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have htri := norm_sub_le (x - y) (Optimization.metricProj B x - Optimization.metricProj B y)
  norm_num; linarith

/-- The lower-level optimal solution set in Subsection 5.1 is `{y ∈ ex51Set | ‖y‖ ≤ 1}`. -/
theorem ex51Lower_argminSet :
    Optimization.lowerLevelArgminSet ex51Set ex51Lower = {y ∈ ex51Set | ‖y‖ ≤ 1} := by
  ext y
  simp only [Optimization.mem_lowerLevelArgminSet_iff, Set.mem_ofPred_eq, IsMinOn, IsMinFilter,
    Filter.eventually_principal]
  refine ⟨fun ⟨hyC, hmin⟩ ↦ ⟨hyC, ?_⟩, fun ⟨hyC, hy1⟩ ↦ ⟨hyC, fun z _ ↦ ?_⟩⟩
  · have h0 := hmin (0 : EuclideanSpace ℝ (Fin 2)) (by simp [ex51Set])
    rw [ex51Lower_eq_norm_sub_proj_sq, ex51Lower_eq_norm_sub_proj_sq] at h0
    have hzero : ‖y - Optimization.metricProj (Metric.closedBall 0 1) y‖ = 0 := by
      have hb0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 :=
        Metric.mem_closedBall_self (zero_le_one : (0 : ℝ) ≤ 1)
      rw [Optimization.metricProj_eq_self hb0, sub_self, norm_zero] at h0
      nlinarith [sq_nonneg ‖y - Optimization.metricProj (Metric.closedBall 0 1) y‖]
    have hfix : Optimization.metricProj (Metric.closedBall 0 1) y = y :=
      (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
    have hmem := hfix ▸ mem_unitBall_proj y
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  · have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hy1
    simp [ex51Lower_eq_norm_sub_proj_sq, Optimization.metricProj_eq_self hmem]

private lemma ex51Star_mem_argmin : ex51Star ∈ {y ∈ ex51Set | ‖y‖ ≤ 1} := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_ge_one : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hnorm_sq : ‖ex51Star‖ ^ 2 = 1 := by
    rw [norm_sq_fin2, ex51Star_zero, ex51Star_one]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two; field_simp [hs2_pos.ne']; linarith
  have hinv_le : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs2_ge_one
  have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hs2_pos
  refine ⟨⟨by linarith, by simp; linarith, by simp; linarith, by simp; linarith,
    by simp; linarith⟩, by nlinarith [norm_nonneg ex51Star]⟩

/-- The unique simple bilevel optimal solution in Subsection 5.1 is `(-1/√2, -1/√2)`. -/
theorem ex51Sbp_solSet :
    Optimization.simpleBilevelSolSet ex51Set ex51Upper ex51Lower = {ex51Star} := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hstar_val : ex51Upper ex51Star = -Real.sqrt 2 - 1 := by
    simp only [ex51Upper, ex51Star_zero, ex51Star_one]; field_simp [hs2_pos.ne']; linarith
  ext y; simp only [Optimization.mem_simpleBilevelSolSet_iff, ex51Lower_argminSet,
    Set.mem_ofPred_eq, IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨_, hy1⟩, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hstar_le := hmin ex51Star ex51Star_mem_argmin; rw [hstar_val, ex51Upper] at hstar_le
    have hnorm : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by rw [← norm_sq_fin2]; nlinarith [norm_nonneg y]
    have hid : (y 0 + y 1 + Real.sqrt 2) ^ 2 + (y 0 - y 1) ^ 2 =
        2 * (y 0 ^ 2 + y 1 ^ 2) + 2 * Real.sqrt 2 * (y 0 + y 1) + Real.sqrt 2 ^ 2 := by ring
    have ha := sq_nonneg (y 0 + y 1 + Real.sqrt 2); have hb := sq_nonneg (y 0 - y 1)
    have h1 : y 0 + y 1 + Real.sqrt 2 = 0 := by nlinarith
    have h2 : y 0 - y 1 = 0 := by nlinarith
    have hcoord : ∀ z : ℝ, 2 * z = -Real.sqrt 2 → z = -(1 / Real.sqrt 2) := fun z hz ↦ by
      rw [eq_neg_iff_add_eq_zero]; field_simp [hs2_pos.ne']
      calc z * Real.sqrt 2 + 1 = ((2 * z) * Real.sqrt 2 + 2) / 2 := by ring
        _ = ((-Real.sqrt 2) * Real.sqrt 2 + Real.sqrt 2 ^ 2) / 2 := by rw [hz, hsq2]
        _ = Real.sqrt 2 * 0 := by ring
    ext i; fin_cases i
    · exact (ex51Star_zero.symm ▸ hcoord (y 0) (by linarith))
    · exact (ex51Star_one.symm ▸ hcoord (y 1) (by linarith))
  · subst h; refine ⟨ex51Star_mem_argmin, fun z ⟨_, hz1⟩ ↦ ?_⟩; rw [hstar_val, ex51Upper]
    have hnorm : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by rw [← norm_sq_fin2]; nlinarith [norm_nonneg z]
    have hid : (z 0 + z 1 + Real.sqrt 2) ^ 2 + (z 0 - z 1) ^ 2 =
        2 * (z 0 ^ 2 + z 1 ^ 2) + 2 * Real.sqrt 2 * (z 0 + z 1) + Real.sqrt 2 ^ 2 := by ring
    nlinarith [sq_nonneg (z 0 + z 1 + Real.sqrt 2), sq_nonneg (z 0 - z 1)]

end Subsection51

/-! ### Subsection 5.2(i): Minimum `ℓ₁`-norm solution of a linear system -/

section Subsection52

/-- Upper-level `ℓ₁`-norm objective `‖x‖₁ = |x₀| + |x₁| + |x₂| + |x₃|` on `ℝ⁴`. -/
def ex52Upper (x : EuclideanSpace ℝ (Fin 4)) : ℝ := |x 0| + |x 1| + |x 2| + |x 3|

/-- Lower-level squared residual `‖Ax - b‖²` for the `3 × 4` linear system in Subsection 5.2(i). -/
def ex52Lower (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x 0 + 2 * x 1 - 3 * x 2 + x 3 + 2) ^ 2 + (3 * x 0 - x 1 - 2 * x 2 - 4 * x 3 - 1) ^ 2 +
  (2 * x 0 + 3 * x 1 - 5 * x 2 + x 3 + 3) ^ 2

/-- Minimum `ℓ₁`-norm solution `(0, -1, 0, 0)` of the linear system in Subsection 5.2(i). -/
def ex52Star : EuclideanSpace ℝ (Fin 4) := !₂[0, -1, 0, 0]

@[simp] theorem ex52Star_zero : ex52Star 0 = 0 := by dsimp [ex52Star]
@[simp] theorem ex52Star_one : ex52Star 1 = -1 := by dsimp [ex52Star]
@[simp] theorem ex52Star_two : ex52Star 2 = 0 := by dsimp [ex52Star]
@[simp] theorem ex52Star_three : ex52Star 3 = 0 := by dsimp [ex52Star]

/-- The lower-level optimal set in Subsection 5.2(i) is the two-parameter affine family
`(s + t, s - t - 1, s, t)`. -/
theorem ex52Lower_argminSet :
    Optimization.lowerLevelArgminSet Set.univ ex52Lower =
      {x | ∃ s t : ℝ, x 0 = s + t ∧ x 1 = s - t - 1 ∧ x 2 = s ∧ x 3 = t} := by
  ext x; simp only [Optimization.mem_lowerLevelArgminSet_iff, Set.mem_univ, true_and, IsMinOn,
    IsMinFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  refine ⟨fun hmin ↦ ?_, fun ⟨s, t, hx0, hx1, hx2, hx3⟩ y _ ↦ ?_⟩
  · have hstar := hmin ex52Star (Set.mem_univ ex52Star)
    simp only [ex52Lower, ex52Star_zero, ex52Star_one, ex52Star_two, ex52Star_three] at hstar
    have hs1 := sq_nonneg (x 0 + 2 * x 1 - 3 * x 2 + x 3 + 2)
    have hs2 := sq_nonneg (3 * x 0 - x 1 - 2 * x 2 - 4 * x 3 - 1)
    have hs3 := sq_nonneg (2 * x 0 + 3 * x 1 - 5 * x 2 + x 3 + 3)
    have e1 : x 0 + 2 * x 1 - 3 * x 2 + x 3 + 2 = 0 := by nlinarith
    have e2 : 3 * x 0 - x 1 - 2 * x 2 - 4 * x 3 - 1 = 0 := by nlinarith
    exact ⟨x 2, x 3, by linarith, by linarith, rfl, rfl⟩
  · have hx_zero : ex52Lower x = 0 := by simp only [ex52Lower, hx0, hx1, hx2, hx3]; ring
    rw [hx_zero]; dsimp [ex52Lower]; positivity

private lemma one_le_abs_l1_param (s t : ℝ) : 1 ≤ |s - t - 1| + |s| + |t| := by
  have habs : (1 : ℝ) = |(s + -(s - t - 1)) + (-t)| := by
    rw [show (s + -(s - t - 1)) + (-t) = 1 by ring, abs_one]
  have htri1 := abs_add_le (s + -(s - t - 1)) (-t)
  have htri2 := abs_add_le s (-(s - t - 1))
  rw [abs_neg] at htri1 htri2; linarith

/-- The complete minimum `ℓ₁`-norm solution set in Subsection 5.2(i) is the segment
`{(0, 2s - 1, s, -s) | 0 ≤ s ≤ 1/2}` of optimal value `1`, containing `(0, -1, 0, 0)`. -/
theorem ex52Sbp_solSet :
    Optimization.simpleBilevelSolSet Set.univ ex52Upper ex52Lower =
      {x | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 2 ∧
        x 0 = 0 ∧ x 1 = 2 * s - 1 ∧ x 2 = s ∧ x 3 = -s} := by
  ext x; simp only [Optimization.mem_simpleBilevelSolSet_iff, ex52Lower_argminSet,
    Set.mem_ofPred_eq, IsMinOn, IsMinFilter, Filter.eventually_principal]
  have hstar_mem : ∃ s t : ℝ, ex52Star 0 = s + t ∧ ex52Star 1 = s - t - 1 ∧
      ex52Star 2 = s ∧ ex52Star 3 = t := ⟨0, 0, by simp, by simp, by simp, by simp⟩
  refine ⟨fun ⟨⟨s, t, hx0, hx1, hx2, hx3⟩, hmin⟩ ↦ ?_, fun ⟨s, hs0, hs1, hx0, hx1, hx2, hx3⟩ ↦ ?_⟩
  · have hle := hmin ex52Star hstar_mem
    simp only [ex52Upper, hx0, hx1, hx2, hx3, ex52Star_zero, ex52Star_one, ex52Star_two,
      ex52Star_three] at hle; norm_num at hle
    have h1 := one_le_abs_l1_param s t
    have hst : s + t = 0 :=
      abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (s + t)]) (abs_nonneg (s + t)))
    have ht : t = -s := by linarith
    subst ht
    have h2s : 2 * |s| + |2 * s - 1| ≤ 1 := by
      rw [abs_neg, show s - -s - 1 = 2 * s - 1 by ring] at hle; linarith [abs_nonneg (s + -s)]
    have hs_ge : 0 ≤ s := by
      by_contra hlt; push Not at hlt
      rw [abs_of_neg hlt, abs_of_neg (by linarith : 2 * s - 1 < 0)] at h2s; linarith
    have hs_le : s ≤ 1 / 2 := by
      by_contra hgt; push Not at hgt
      rw [abs_of_nonneg hs_ge, abs_of_pos (by linarith : 0 < 2 * s - 1)] at h2s; linarith
    exact ⟨s, hs_ge, hs_le, by linarith [hx0, hst], by linarith [hx1], hx2, hx3⟩
  · refine ⟨⟨s, -s, by linarith, by linarith, hx2, hx3⟩, fun y ⟨s', t', hy0, hy1, hy2, hy3⟩ ↦ ?_⟩
    simp only [ex52Upper, hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3, abs_zero, zero_add,
      abs_of_nonneg hs0, abs_neg, abs_of_nonpos (by linarith : 2 * s - 1 ≤ 0)]
    linarith [one_le_abs_l1_param s' t', abs_nonneg (s' + t')]

/-- The reported numerical solution `ex52Star = (0, -1, 0, 0)` belongs to the simple bilevel
solution set in Subsection 5.2(i). -/
theorem ex52Star_mem_sbpSolSet :
    ex52Star ∈ Optimization.simpleBilevelSolSet Set.univ ex52Upper ex52Lower := by
  rw [ex52Sbp_solSet]; exact ⟨0, le_rfl, by norm_num, by simp, by simp, by simp, by simp⟩

end Subsection52

/-! ### Subsection 5.3: Minimum distance to a lower-level solution set -/

section Subsection53

/-- Minimizing `(1/2) ‖x - x₀‖²` over `lowerLevelArgminSet C g` characterizes closest points
to `x₀` in `lowerLevelArgminSet C g`. -/
theorem mem_simpleBilevelSolSet_half_norm_sq_iff {H : Type*} [NormedAddCommGroup H]
    {C : Set H} {g : H → ℝ} {x₀ xBar : H} :
    xBar ∈ Optimization.simpleBilevelSolSet C (fun x ↦ (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2) g ↔
      xBar ∈ Optimization.lowerLevelArgminSet C g ∧
        ∀ y ∈ Optimization.lowerLevelArgminSet C g, ‖xBar - x₀‖ ≤ ‖y - x₀‖ := by
  simp only [Optimization.mem_simpleBilevelSolSet_iff, IsMinOn, IsMinFilter,
    Filter.eventually_principal]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have h1 := sq_nonneg ‖xBar - x₀‖; have h2 := sq_nonneg ‖y - x₀‖
  refine ⟨fun hle ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith), fun hle ↦ ?_⟩
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle; linarith

/-- When `C` is nonempty, compact, and convex and `g` is continuous and convex on `C`, the
metric projection `Optimization.metricProj (Optimization.lowerLevelArgminSet C g) x₀` belongs to
`Optimization.simpleBilevelSolSet C (fun x ↦ (1/2) ‖x - x₀‖²) g`. -/
theorem metricProj_mem_simpleBilevelSolSet_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} {g : H → ℝ}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    (hg_cont : ContinuousOn g C) (hg_conv : ConvexOn ℝ C g) (x₀ : H) :
    Optimization.metricProj (Optimization.lowerLevelArgminSet C g) x₀ ∈
      Optimization.simpleBilevelSolSet C (fun x ↦ (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2) g := by
  rw [mem_simpleBilevelSolSet_half_norm_sq_iff]
  set S := Optimization.lowerLevelArgminSet C g
  have hS_ne := Optimization.nonempty_lowerLevelArgminSet_of_isCompact hC_comp hC_ne hg_cont
  have hS_closed := Optimization.isClosed_lowerLevelArgminSet hC_comp.isClosed hg_cont
  have hS_conv := Optimization.convex_lowerLevelArgminSet hg_conv
  set p := Optimization.metricProj S x₀
  refine ⟨Optimization.metricProj_mem hS_ne hS_closed hS_conv x₀, fun y hy ↦ ?_⟩
  have hvi := Optimization.inner_sub_metricProj_le_zero hS_ne hS_closed hS_conv x₀ hy
  have hid : ‖y - x₀‖ ^ 2 = ‖y - p‖ ^ 2 - 2 * ⟪x₀ - p, y - p⟫_ℝ + ‖p - x₀‖ ^ 2 := by
    rw [show y - x₀ = (y - p) - (x₀ - p) by abel, norm_sub_sq_real, real_inner_comm (y - p),
      norm_sub_rev x₀ p]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖y - p‖])

/-- Constraint set `C = {x ∈ ℝ² | x₀ + x₁ ≤ 5 ∧ ‖x‖² ≤ 25}` in Subsection 5.3. -/
def ex53Set : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 + x 1 ≤ 5 ∧ ‖x‖ ^ 2 ≤ 25}

/-- Lower-level objective `f(x) = max {x₀ - 2, 0, x₁ - 2}` in Subsection 5.3. -/
def ex53Obj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := max (x 0 - 2) (max 0 (x 1 - 2))

/-- Global convexity of `ex53Obj` on `ℝ²`. -/
theorem convexOn_ex53Obj : ConvexOn ℝ Set.univ ex53Obj := by
  have hc : ∀ i : Fin 2, ConvexOn ℝ Set.univ fun x : EuclideanSpace ℝ (Fin 2) ↦ x i - 2 :=
    fun i ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [show a * (x i - 2) + b * (y i - 2) = a * x i + b * y i - 2 * (a + b) by ring, hab]⟩
  exact (hc 0).sup ((convexOn_const (0 : ℝ) convex_univ).sup (hc 1))

/-- The lower-level solution set `S` of Subsection 5.3 is `{x ∈ ex53Set | x 0 ≤ 2 ∧ x 1 ≤ 2}`. -/
theorem ex53Obj_argminSet :
    Optimization.lowerLevelArgminSet ex53Set ex53Obj = {x ∈ ex53Set | x 0 ≤ 2 ∧ x 1 ≤ 2} := by
  ext x; simp only [Optimization.mem_lowerLevelArgminSet_iff, Set.mem_ofPred_eq, IsMinOn,
    IsMinFilter, Filter.eventually_principal]
  have hnonneg : ∀ z : EuclideanSpace ℝ (Fin 2), 0 ≤ ex53Obj z :=
    fun z ↦ le_max_of_le_right (le_max_left 0 _)
  refine ⟨fun ⟨hxC, hmin⟩ ↦ ⟨hxC, ?_⟩, fun ⟨hxC, hx0, hx1⟩ ↦ ⟨hxC, fun z _ ↦ ?_⟩⟩
  · have h0 := hmin (0 : EuclideanSpace ℝ (Fin 2)) (by simp [ex53Set])
    rw [show ex53Obj 0 = 0 by norm_num [ex53Obj], ex53Obj, max_le_iff, max_le_iff] at h0
    exact ⟨by linarith [h0.1], by linarith [h0.2.2]⟩
  · have hobjx : ex53Obj x = 0 :=
      le_antisymm (by rw [ex53Obj]; exact max_le (by linarith) (max_le le_rfl (by linarith)))
        (hnonneg x)
    rw [hobjx]; exact hnonneg z

private lemma norm_sub_sq_fin2 (x a : EuclideanSpace ℝ (Fin 2)) :
    ‖x - a‖ ^ 2 = (x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2 := by rw [norm_sq_fin2]; simp

private lemma ex53_dist_top_edge {x₀ : ℝ} (hp : !₂[x₀, 2] ∈ {z ∈ ex53Set | z 0 ≤ 2 ∧ z 1 ≤ 2}) :
    Optimization.simpleBilevelSolSet ex53Set
      (fun x ↦ (1 / 2 : ℝ) * ‖x - !₂[x₀, 3]‖ ^ 2) ex53Obj = {!₂[x₀, 2]} := by
  ext x; rw [mem_simpleBilevelSolSet_half_norm_sq_iff, ex53Obj_argminSet, Set.mem_singleton_iff]
  have hp_norm : ‖(!₂[x₀, 2] : EuclideanSpace ℝ (Fin 2)) - !₂[x₀, 3]‖ = 1 := by
    have hsq : ‖(!₂[x₀, 2] : EuclideanSpace ℝ (Fin 2)) - !₂[x₀, 3]‖ ^ 2 = 1 := by
      rw [norm_sub_sq_fin2]; simp; norm_num
    nlinarith [norm_nonneg ((!₂[x₀, 2] : EuclideanSpace ℝ (Fin 2)) - !₂[x₀, 3])]
  refine ⟨fun ⟨⟨_, _, hx1⟩, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle := hmin !₂[x₀, 2] hp; rw [hp_norm] at hle
    have hnsq : ‖x - !₂[x₀, 3]‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - !₂[x₀, 3])]
    rw [norm_sub_sq_fin2] at hnsq; simp at hnsq
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0 - x₀)]
  · subst h; refine ⟨hp, fun y ⟨_, _, hy1⟩ ↦ ?_⟩; rw [hp_norm]
    have hsq : 1 ≤ ‖y - !₂[x₀, 3]‖ ^ 2 := by
      rw [norm_sub_sq_fin2]; simp; nlinarith [sq_nonneg (y 0 - x₀)]
    nlinarith [norm_nonneg (y - !₂[x₀, 3])]

/-- Distance case 1: for `a = (0, -3) ∈ S`, the closest point in `S` is `(0, -3)`. -/
theorem ex53_dist_case1 :
    Optimization.simpleBilevelSolSet ex53Set
      (fun x ↦ (1 / 2 : ℝ) * ‖x - !₂[(0 : ℝ), -3]‖ ^ 2) ex53Obj = {!₂[(0 : ℝ), -3]} := by
  ext x; rw [mem_simpleBilevelSolSet_half_norm_sq_iff, ex53Obj_argminSet, Set.mem_singleton_iff]
  have ha : !₂[(0 : ℝ), -3] ∈ {z ∈ ex53Set | z 0 ≤ 2 ∧ z 1 ≤ 2} :=
    ⟨⟨by norm_num, by rw [norm_sq_fin2]; norm_num⟩, by norm_num, by norm_num⟩
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle := hmin !₂[(0 : ℝ), -3] ha; rw [sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  · subst h; refine ⟨ha, fun y _ ↦ ?_⟩; rw [sub_self, norm_zero]; exact norm_nonneg _

/-- Distance case 2: for `a = (2, 3)`, the unique closest point in `S` is `(2, 2)`. -/
theorem ex53_dist_case2 :
    Optimization.simpleBilevelSolSet ex53Set
      (fun x ↦ (1 / 2 : ℝ) * ‖x - !₂[(2 : ℝ), 3]‖ ^ 2) ex53Obj = {!₂[(2 : ℝ), 2]} :=
  ex53_dist_top_edge ⟨⟨by norm_num, by rw [norm_sq_fin2]; norm_num⟩, by norm_num, by norm_num⟩

/-- Distance case 3: for `a = (0, 3)`, the unique closest point in `S` is `(0, 2)`. -/
theorem ex53_dist_case3 :
    Optimization.simpleBilevelSolSet ex53Set
      (fun x ↦ (1 / 2 : ℝ) * ‖x - !₂[(0 : ℝ), 3]‖ ^ 2) ex53Obj = {!₂[(0 : ℝ), 2]} :=
  ex53_dist_top_edge ⟨⟨by norm_num, by rw [norm_sq_fin2]; norm_num⟩, by norm_num, by norm_num⟩

end Subsection53
end Papers.arxiv_2504_12168
