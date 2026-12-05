module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rami Luisto, "A short survey on almost orthogonal vectors in a few specific large dimensions",
arXiv:2510.23609 (v1), https://arxiv.org/abs/2510.23609v1. Original paper copyright (c) 2025 Rami
Luisto, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Geometry.Sphere.CapVolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2510_23609.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Volumes and Diameters of High-Dimensional Cubes and Balls

This module formalizes the high-dimensional Euclidean geometry of cubes and closed balls from
Sections 3.2 and 3.3 of Rami Luisto, *A short survey on almost orthogonal vectors in a few
specific large dimensions* (`arXiv:2510.23609v1`), proved under standard Lean axioms:

1. **Axis-aligned and centered cubes**: `scaledUnitCube` (`[0, a]^n`) and `centeredScaledCube`
   (`[-a / 2, a / 2]^n`) in `EuclideanSpace ℝ (Fin n)`, their exact Lebesgue volume `a ^ n` and
   Euclidean diameter `a * √n` (including `√768 ∈ (27.7, 27.8)`), containment of face centers
   `(0, …, 1 / 2, …, 0)` inside both the centered unit cube and the closed unit ball, and the
   exact orthant fraction `(1 / 2) ^ n` of a closed ball centered at a cube vertex that lies
   inside the cube (with `(1 / 2) ^ 768 < 10 ^ (-200)` in dimension `768`).
2. **Closed ball volumes, inverse radii, and high-dimensional concentration**:
   `euclideanBallVolume` (`V_n(r) = (π ^ (n / 2) / Γ(n / 2 + 1)) * r ^ n`), equality with the
   Lebesgue volume of `Metric.closedBall 0 r`, the inverse radius `ballRadiusOfVolume` (`R_n(V)`)
   and two-sided inverse identities, rigorous two-sided Stirling bounds on `unitBallVolume` and
   `ballRadiusOfVolume`, super-exponential decay `V_n(1) → 0`, unique maximization of `V_n(1)` at
   dimension `n = 5`, numerical bounds `V_{768}(1) < 10 ^ (-300)` and `R_{768}(1) ∈ (6.7, 6.8)`,
   and boundary volume concentration `(r₁ / r₂) ^ n → 0` for `0 ≤ r₁ < r₂`.

## Main declarations

* `Papers.arxiv_2510_23609.scaledUnitCube`,
  `Papers.arxiv_2510_23609.volume_real_scaledUnitCube`,
  `Papers.arxiv_2510_23609.diam_scaledUnitCube`,
  `Papers.arxiv_2510_23609.diam_scaledUnitCube_768_one_mem_Ioo`
* `Papers.arxiv_2510_23609.centeredScaledCube`,
  `Papers.arxiv_2510_23609.volume_real_centeredScaledCube`,
  `Papers.arxiv_2510_23609.diam_centeredScaledCube`,
  `Papers.arxiv_2510_23609.half_single_mem_centeredScaledCube_and_closedBall`
* `Papers.arxiv_2510_23609.volume_real_closedBall_inter_scaledUnitCube`,
  `Papers.arxiv_2510_23609.volume_real_closedBall_inter_scaledUnitCube_div`,
  `Papers.arxiv_2510_23609.pow_half_768_lt_ten_rpow_neg_200`
* `Papers.arxiv_2510_23609.euclideanBallVolume`,
  `Papers.arxiv_2510_23609.euclideanBallVolume_eq_pi_rpow_div_Gamma`,
  `Papers.arxiv_2510_23609.volume_real_closedBall_euclideanSpace_eq`,
  `Papers.arxiv_2510_23609.ballRadiusOfVolume`,
  `Papers.arxiv_2510_23609.euclideanBallVolume_ballRadiusOfVolume`,
  `Papers.arxiv_2510_23609.ballRadiusOfVolume_euclideanBallVolume`
* `Papers.arxiv_2510_23609.unitBallVolume_lt_stirling_approx`,
  `Papers.arxiv_2510_23609.stirling_approx_mul_exp_neg_lt_unitBallVolume`,
  `Papers.arxiv_2510_23609.stirling_approx_lt_ballRadiusOfVolume`,
  `Papers.arxiv_2510_23609.ballRadiusOfVolume_lt_stirling_approx_mul_exp`,
  `Papers.arxiv_2510_23609.tendsto_unitBallVolume_zero`
* `Papers.arxiv_2510_23609.unitBallVolume_le_unitBallVolume_five`,
  `Papers.arxiv_2510_23609.unitBallVolume_lt_unitBallVolume_five`,
  `Papers.arxiv_2510_23609.unitBallVolume_768_lt_ten_rpow_neg_300`,
  `Papers.arxiv_2510_23609.ballRadiusOfVolume_768_one_mem_Ioo`
* `Papers.arxiv_2510_23609.volume_real_closedBall_ratio_eq_pow`,
  `Papers.arxiv_2510_23609.tendsto_volume_real_closedBall_ratio_zero`

## Source correspondence

* `main.tex` (`arXiv:2510.23609v1`):
  - Section 3.2 (`\label{sec:volumes_and_areas_of_spheres_and_balls}`, lines 460–530,
    `\label{fig:volumeComparisons}` and `\label{fig:cube_edge_ambient_illustration}`): unit and
    centered cubes, cube volume `a ^ n` and diameter `a * √n`, ball volume `V_n(r)`, inverse
    radius `R_n(V)`, Stirling approximations, decay `V_n(1) → 0`, maximum of `V_n(1)` at `n = 5`,
    dimension-`768` estimates (`V_{768}(1) < 10 ^ (-300)`, `R_{768}(1) ≈ 6.7`, cube diameter
    `≈ 27.7`), face centers `(0, …, 1 / 2, …, 0)`, and vertex ambient-space fraction `(1 / 2) ^ n`
    (`< 10 ^ (-200)` at `n = 768`).
  - Section 3.3 (`\label{sec:highandlow}`, lines 570–573): boundary concentration of ball volume
    via `(r₁ / r₂) ^ n → 0` for `0 ≤ r₁ < r₂` (such as `r₁ = 0.99`, `r₂ = 1`).

## Formalization notes

* Section 3.2 (line 480) prints `V_n(r) := (π^(n/2) / Γ(n/2 + 1)) f^n`, a typographical slip for
  `r^n` (corrected on line 487; see `euclideanBallVolume_eq_pi_rpow_div_Gamma`).
* Section 3.2 (lines 488–500) writes `Γ(n/2 + 1) ≈ √(2π(n/2 + 1)) ((n/2 + 1)/e)^(n/2 + 1)` in an
  intermediate step before simplifying to `(1 / √(nπ)) (2πe / n)^(n/2) r^n`, and writes `=` rather
  than `≈` in the displayed Stirling approximation for `V_n(1)` on lines 499–500; we prove exact
  two-sided Stirling inequalities in `unitBallVolume_lt_stirling_approx` and
  `stirling_approx_mul_exp_neg_lt_unitBallVolume`.
-/

public section

namespace Papers.arxiv_2510_23609

open MeasureTheory Metric Set Real Filter
open scoped ENNReal Topology

noncomputable section

/-- The scaled axis-aligned cube `[0, a]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def scaledUnitCube (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) a}

/-- Definitional unfolding of `scaledUnitCube`. -/
theorem scaledUnitCube_def (n : ℕ) (a : ℝ) :
    scaledUnitCube n a = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) a} := by
  rfl

/-- Membership characterization for `scaledUnitCube`. -/
@[simp, grind =]
theorem mem_scaledUnitCube {n : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ scaledUnitCube n a ↔ ∀ i : Fin n, x i ∈ Icc (0 : ℝ) a := by rfl

/-- The Lebesgue volume of the scaled cube `[0, a]^n` in `EuclideanSpace ℝ (Fin n)` is `a ^ n`
for `a ≥ 0`. -/
theorem volume_real_scaledUnitCube (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    volume.real (scaledUnitCube n a) = a ^ n := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  have hpre : scaledUnitCube n a =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin n ↦ Icc (0 : ℝ) a) := by
    ext x; simp only [scaledUnitCube_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
  rw [hpre, Measure.real_def, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi, Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow ha, ENNReal.toReal_ofReal (pow_nonneg ha n)]

/-- The Euclidean diameter of the scaled cube `[0, a]^n` in `EuclideanSpace ℝ (Fin n)` is
`a * √n` for `a ≥ 0`. -/
theorem diam_scaledUnitCube (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Metric.diam (scaledUnitCube n a) = a * Real.sqrt (n : ℝ) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ scaledUnitCube n a :=
    mem_scaledUnitCube.mpr fun _ ↦ ⟨le_rfl, ha⟩
  have hcorner : (WithLp.toLp 2 fun _ : Fin n ↦ a) ∈ scaledUnitCube n a :=
    mem_scaledUnitCube.mpr fun _ ↦ ⟨ha, le_rfl⟩
  have hdist_le : ∀ x ∈ scaledUnitCube n a, ∀ y ∈ scaledUnitCube n a,
      dist x y ≤ a * Real.sqrt (n : ℝ) := fun x hx y hy ↦ by
    rw [mem_scaledUnitCube] at hx hy
    have hsq : dist x y ^ 2 ≤ (a * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hterm : ∀ i : Fin n, ‖(x - y) i‖ ^ 2 ≤ a ^ 2 := fun i ↦ by
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
      calc ∑ i : Fin n, ‖(x - y) i‖ ^ 2
          ≤ ∑ _i : Fin n, a ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = a ^ 2 * (n : ℝ) := by simp [mul_comm]
    nlinarith [dist_nonneg (x := x) (y := y), mul_nonneg ha (Real.sqrt_nonneg (n : ℝ))]
  have hle : Metric.diam (scaledUnitCube n a) ≤ a * Real.sqrt (n : ℝ) :=
    Metric.diam_le_of_forall_dist_le (by positivity) hdist_le
  have hge : a * Real.sqrt (n : ℝ) ≤ Metric.diam (scaledUnitCube n a) := by
    have hbd : Bornology.IsBounded (scaledUnitCube n a) :=
      Metric.isBounded_iff.mpr ⟨a * Real.sqrt (n : ℝ), hdist_le⟩
    have hdist : dist (WithLp.toLp 2 fun _ : Fin n ↦ a) (0 : EuclideanSpace ℝ (Fin n)) =
        a * Real.sqrt (n : ℝ) := by
      rw [dist_zero_right, EuclideanSpace.norm_eq]
      simp [Real.norm_of_nonneg ha, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq ha, mul_comm]
    exact hdist ▸ Metric.dist_le_diam_of_mem hbd hcorner h0
  exact le_antisymm hle hge

/-- In dimension `768`, the unit cube `[0, 1]^768` has Euclidean diameter strictly between
`27.7` and `27.8`. -/
theorem diam_scaledUnitCube_768_one_mem_Ioo :
    Metric.diam (scaledUnitCube 768 1) ∈ Ioo (27.7 : ℝ) 27.8 := by
  rw [diam_scaledUnitCube 768 zero_le_one, one_mul, mem_Ioo]
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 27.7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 27.8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The origin-centered scaled cube `[-a / 2, a / 2]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def centeredScaledCube (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Icc (-a / 2) (a / 2)}

/-- Definitional unfolding of `centeredScaledCube`. -/
theorem centeredScaledCube_def (n : ℕ) (a : ℝ) :
    centeredScaledCube n a =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (-a / 2) (a / 2)} := by rfl

/-- Membership characterization for `centeredScaledCube`. -/
@[simp, grind =]
theorem mem_centeredScaledCube {n : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ centeredScaledCube n a ↔ ∀ i : Fin n, x i ∈ Icc (-a / 2) (a / 2) := by rfl

private lemma centeredScaledCube_eq_image_add_left (n : ℕ) (a : ℝ) :
    centeredScaledCube n a =
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (WithLp.toLp 2 fun _ : Fin n ↦ -a / 2) + x) '' scaledUnitCube n a := by
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ -a / 2
  ext y; rw [mem_centeredScaledCube, Set.mem_image]
  refine ⟨fun hy ↦ ⟨y - c, mem_scaledUnitCube.mpr fun i ↦ ?_, add_sub_cancel c y⟩, ?_⟩
  · simp only [PiLp.sub_apply, c]; exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  · rintro ⟨x, hx, rfl⟩ i; rw [mem_scaledUnitCube] at hx; simp only [PiLp.add_apply]
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- The Lebesgue volume of the centered scaled cube `[-a / 2, a / 2]^n` in
`EuclideanSpace ℝ (Fin n)` is `a ^ n` for `a ≥ 0`. -/
theorem volume_real_centeredScaledCube (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    volume.real (centeredScaledCube n a) = a ^ n := by
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ -a / 2
  have hpre : centeredScaledCube n a = (fun x ↦ -c + x) ⁻¹' scaledUnitCube n a := by
    ext y
    simp only [mem_centeredScaledCube, Set.mem_preimage, mem_scaledUnitCube, PiLp.add_apply,
      PiLp.neg_apply, c]
    exact ⟨fun hy i ↦ ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩,
      fun hy i ↦ ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩⟩
  rw [hpre, Measure.real_def, MeasureTheory.measure_preimage_add volume (-c) (scaledUnitCube n a),
    ← Measure.real_def, volume_real_scaledUnitCube n ha]

/-- The Euclidean diameter of the centered scaled cube `[-a / 2, a / 2]^n` in
`EuclideanSpace ℝ (Fin n)` is `a * √n` for `a ≥ 0`. -/
theorem diam_centeredScaledCube (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Metric.diam (centeredScaledCube n a) = a * Real.sqrt (n : ℝ) := by
  rw [centeredScaledCube_eq_image_add_left,
    (isometry_add_left (WithLp.toLp 2 fun _ : Fin n ↦ -a / 2)).diam_image,
    diam_scaledUnitCube n ha]

/-- Every coordinate face center `(0, …, 1 / 2, …, 0)` belongs both to the origin-centered unit
cube `[-1 / 2, 1 / 2]^n` and to the closed unit ball `closedBall 0 1`. -/
theorem half_single_mem_centeredScaledCube_and_closedBall {n : ℕ} (i : Fin n) :
    EuclideanSpace.single i (1 / 2 : ℝ) ∈ centeredScaledCube n 1 ∧
      EuclideanSpace.single i (1 / 2 : ℝ) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  refine ⟨mem_centeredScaledCube.mpr fun j ↦ ?_, ?_⟩
  · rw [EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> constructor <;> norm_num
  · rw [mem_closedBall_zero_iff, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    norm_num

private def signFlipLinearMap {n : ℕ} (σ : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ if σ i then x i else -x i
  map_add' x y := by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring

private lemma signFlipLinearMap_involutive {n : ℕ} (σ : Fin n → Bool) :
    Function.Involutive (signFlipLinearMap σ) := fun x ↦ by
  ext i
  change (if σ i then if σ i then x i else -x i else -(if σ i then x i else -x i)) = x i
  cases σ i <;> simp

private def signFlipEquiv {n : ℕ} (σ : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    { signFlipLinearMap σ with
      invFun := signFlipLinearMap σ
      left_inv := signFlipLinearMap_involutive σ
      right_inv := signFlipLinearMap_involutive σ }
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖if σ i then x i else -x i‖ ^ 2 = ‖x i‖ ^ 2; cases σ i <;> simp

private lemma signFlipEquiv_apply {n : ℕ} (σ : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : signFlipEquiv σ x i = if σ i then x i else -x i := rfl

private lemma volume_coordHyperplane_eq_zero {n : ℕ} (i : Fin n) :
    volume {x : EuclideanSpace ℝ (Fin n) | x i = 0} = 0 := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  let S : Set (Fin n → ℝ) := Set.univ.pi fun j : Fin n ↦ if j = i then ({0} : Set ℝ) else Set.univ
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun j ↦ by
    split_ifs
    · exact measurableSet_singleton 0
    · exact MeasurableSet.univ
  have hpre : {x : EuclideanSpace ℝ (Fin n) | x i = 0} = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' S := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Set.mem_univ_pi]
    exact ⟨fun hx j ↦ by split_ifs with hji <;> simp [hji, hx], fun hx ↦ by simpa using hx i⟩
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- For any ball radius `r ≤ a`, the volume of `closedBall 0 r ∩ scaledUnitCube n a` around the
origin vertex of `[0, a]^n` equals `(1 / 2) ^ n` times the volume of `closedBall 0 r`. -/
theorem volume_real_closedBall_inter_scaledUnitCube (n : ℕ) {r a : ℝ} (hra : r ≤ a) :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ scaledUnitCube n a) =
      (1 / 2 : ℝ) ^ n * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 r
  let H : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : Fin n, {x | x i = 0}
  let O : (Fin n → Bool) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun σ ↦ {x ∈ B | ∀ i : Fin n, if σ i then 0 < x i else x i < 0}
  let σ₀ : Fin n → Bool := fun _ ↦ true
  have hH_null : volume H = 0 := measure_iUnion_null volume_coordHyperplane_eq_zero
  have hO_meas : ∀ σ : Fin n → Bool, MeasurableSet (O σ) := fun σ ↦ by
    have hcoord : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, if σ i then 0 < x i else x i < 0} := by
      have h_eq : {x : EuclideanSpace ℝ (Fin n) |
          ∀ i : Fin n, if σ i then 0 < x i else x i < 0} =
          ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | if σ i then 0 < x i else x i < 0} := by
        ext x; simp
      rw [h_eq]; refine MeasurableSet.iInter fun i ↦ ?_
      have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x i := PiLp.continuous_apply 2 _ i
      cases σ i
      · simpa using (isOpen_lt hcont continuous_const).measurableSet
      · simpa using (isOpen_lt continuous_const hcont).measurableSet
    exact measurableSet_closedBall.inter hcoord
  have hO_disj : Pairwise fun σ₁ σ₂ ↦ Disjoint (O σ₁) (O σ₂) := fun σ₁ σ₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro x hx₁ hx₂
    have ⟨i, hi⟩ : ∃ i : Fin n, σ₁ i ≠ σ₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have h1 := hx₁.2 i; have h2 := hx₂.2 i
    cases hσ₁ : σ₁ i <;> cases hσ₂ : σ₂ i
    · exact hi (hσ₁.trans hσ₂.symm)
    · simp [hσ₁] at h1; simp [hσ₂] at h2; linarith
    · simp [hσ₁] at h1; simp [hσ₂] at h2; linarith
    · exact hi (hσ₁.trans hσ₂.symm)
  have hO_vol : ∀ σ : Fin n → Bool, volume (O σ) = volume (O σ₀) := fun σ ↦ by
    have hpre : signFlipEquiv σ ⁻¹' O σ = O σ₀ := by
      ext x
      simp only [Set.mem_preimage, O, σ₀, Set.mem_ofPred_eq, B, mem_closedBall_zero_iff,
        (signFlipEquiv σ).norm_map, signFlipEquiv_apply]
      exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by cases σ i <;> simp
    rw [← ((signFlipEquiv σ).measurePreserving).measure_preimage (hO_meas σ).nullMeasurableSet,
      hpre]
  have hB_union : B \ H = ⋃ σ : Fin n → Bool, O σ := by
    ext x; simp only [Set.mem_sdiff, H, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, O]
    refine ⟨fun ⟨hxB, hxH⟩ ↦ ⟨fun i ↦ decide (0 < x i), hxB, fun i ↦ ?_⟩,
      fun ⟨σ, hxB, hxσ⟩ ↦ ⟨hxB, fun i hxi ↦ ?_⟩⟩
    · by_cases hpos : 0 < x i
      · simp [hpos]
      · simp only [decide_eq_true_eq, hpos, ↓reduceIte]
        exact lt_of_le_of_ne (le_of_not_gt hpos) (hxH i)
    · have hi := hxσ i; cases σ i <;> simp [hxi] at hi
  have hinter_diff : (B ∩ scaledUnitCube n a) \ H = O σ₀ := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_scaledUnitCube, mem_Icc, H, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_exists, O, σ₀, ↓reduceIte]
    refine ⟨fun ⟨⟨hxB, hxcube⟩, hxH⟩ ↦
        ⟨hxB, fun i ↦ lt_of_le_of_ne (hxcube i).1 (Ne.symm (hxH i))⟩, fun ⟨hxB, hxpos⟩ ↦ ?_⟩
    refine ⟨⟨hxB, fun i ↦ ⟨(hxpos i).le, ?_⟩⟩, fun i ↦ (hxpos i).ne'⟩
    have hnorm : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at hnorm
    exact (le_abs_self (x i)).trans (hnorm.trans ((mem_closedBall_zero_iff.mp hxB).trans hra))
  have hvol_inter : volume (B ∩ scaledUnitCube n a) = volume (O σ₀) := by
    rw [← measure_sdiff_null hH_null, hinter_diff]
  have hvol_B : volume B = (2 ^ n : ℝ≥0∞) * volume (O σ₀) := by
    rw [← measure_sdiff_null hH_null, hB_union, measure_iUnion hO_disj hO_meas, tsum_fintype]
    simp [hO_vol, Fintype.card_pi, Fintype.card_fin]
  have hreal_B : volume.real B = (2 : ℝ) ^ n * volume.real (B ∩ scaledUnitCube n a) := by
    rw [Measure.real_def, Measure.real_def, hvol_B, hvol_inter,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [hreal_B, ← mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul]

/-- In dimension `768`, the vertex ambient-space fraction `(1 / 2) ^ (768 : ℝ)` is strictly less
than `10 ^ (-200)`. -/
theorem pow_half_768_lt_ten_rpow_neg_200 :
    (1 / 2 : ℝ) ^ (768 : ℝ) < (10 : ℝ) ^ (-200 : ℝ) := by
  rw [show (768 : ℝ) = ((768 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : (1 / 2 : ℝ) ^ 768 ≤ (1 / 2 : ℝ) ^ 760 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (1 / 2 : ℝ) ^ 760 < ((1 / 10 : ℝ) ^ 3) ^ 76 := by
    rw [show 760 = 10 * 76 by norm_num, pow_mul]
    exact pow_lt_pow_left₀ (by norm_num : (1 / 2 : ℝ) ^ 10 < (1 / 10 : ℝ) ^ 3) (by positivity)
      (by omega)
  have h3 : ((1 / 10 : ℝ) ^ 3) ^ 76 ≤ (10 : ℝ) ^ (-200 : ℝ) := by
    rw [← pow_mul, show 3 * 76 = 228 by norm_num,
      show (-200 : ℝ) = -((200 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, ← one_div]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

/-- The volume `V_n(r) = (π ^ (n / 2) / Γ(n / 2 + 1)) * r ^ n` of a ball of radius `r` in `ℝ^n`. -/
def euclideanBallVolume (n : ℕ) (r : ℝ) : ℝ :=
  unitBallVolume n * r ^ n

/-- Definitional unfolding of `euclideanBallVolume`. -/
theorem euclideanBallVolume_def (n : ℕ) (r : ℝ) :
    euclideanBallVolume n r = unitBallVolume n * r ^ n := by rfl

/-- Explicit Gamma-function formula for `euclideanBallVolume`. -/
theorem euclideanBallVolume_eq_pi_rpow_div_Gamma (n : ℕ) (r : ℝ) :
    euclideanBallVolume n r =
      Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) * r ^ n := by
  rw [euclideanBallVolume_def, unitBallVolume_def]

/-- For `r = 1`, `euclideanBallVolume n 1 = unitBallVolume n`. -/
@[simp, grind =]
theorem euclideanBallVolume_one (n : ℕ) :
    euclideanBallVolume n 1 = unitBallVolume n := by
  rw [euclideanBallVolume_def, one_pow, mul_one]

/-- The real Lebesgue volume of `closedBall 0 r` in `EuclideanSpace ℝ (Fin n)` equals
`euclideanBallVolume n r` for every `n : ℕ` and `r ≥ 0`. -/
theorem volume_real_closedBall_euclideanSpace_eq (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) = euclideanBallVolume n r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hclosed : closedBall (0 : EuclideanSpace ℝ (Fin 0)) r = Set.univ := by
      ext x; simp [Subsingleton.elim x 0, hr]
    have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 0 → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 0)
    have hpre : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) =
        (@WithLp.ofLp 2 (Fin 0 → ℝ)) ⁻¹' Set.univ := rfl
    have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 ↦ Set.univ) := by
      ext; simp
    have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [hpre, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet, hpi, volume_pi_pi]
      exact Fintype.prod_empty _
    rw [hclosed, Measure.real_def, hvol, ENNReal.toReal_one, euclideanBallVolume_def,
      unitBallVolume_zero, pow_zero, mul_one]
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rw [Measure.real_def, EuclideanSpace.volume_closedBall, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal (by positivity), euclideanBallVolume_eq_pi_rpow_div_Gamma,
      Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le]
    ring_nf

/-- For `0 < r ≤ a`, the ratio of the volume of `closedBall 0 r ∩ scaledUnitCube n a` to the
full volume of `closedBall 0 r` is `(1 / 2) ^ n`. -/
theorem volume_real_closedBall_inter_scaledUnitCube_div (n : ℕ) {r a : ℝ} (hr : 0 < r)
    (hra : r ≤ a) :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ scaledUnitCube n a) /
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) = (1 / 2 : ℝ) ^ n := by
  have hpos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
    rw [volume_real_closedBall_euclideanSpace_eq n hr.le, euclideanBallVolume_def]
    exact mul_pos (unitBallVolume_pos n) (pow_pos hr n)
  rw [volume_real_closedBall_inter_scaledUnitCube n hra, mul_div_cancel_right₀ _ hpos.ne']

/-- For `0 ≤ r₁` and `0 < r₂`, the volume ratio of `closedBall 0 r₁` to `closedBall 0 r₂` in
`EuclideanSpace ℝ (Fin n)` equals `(r₁ / r₂) ^ n`. -/
theorem volume_real_closedBall_ratio_eq_pow (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁) /
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂) = (r₁ / r₂) ^ n := by
  rw [volume_real_closedBall_euclideanSpace_eq n hr₁,
    volume_real_closedBall_euclideanSpace_eq n hr₂.le,
    euclideanBallVolume_def, euclideanBallVolume_def,
    mul_div_mul_left _ _ (unitBallVolume_ne_zero n), div_pow]

/-- As `n → ∞`, the volume ratio of `closedBall 0 r₁` to `closedBall 0 r₂` tends to `0` whenever
`0 ≤ r₁ < r₂`, concentrating the ball's volume near its boundary sphere. -/
theorem tendsto_volume_real_closedBall_ratio_zero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    Tendsto (fun n : ℕ ↦
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁) /
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂)) atTop (𝓝 0) := by
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr
  simp_rw [volume_real_closedBall_ratio_eq_pow _ hr₁ hr₂]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr₁ hr₂.le) ((div_lt_one hr₂).mpr hr)

/-- The radius `R_n(V) = (V / V_n(1)) ^ (1 / n)` of a ball of volume `V` in `ℝ^n`. -/
def ballRadiusOfVolume (n : ℕ) (V : ℝ) : ℝ :=
  (V / unitBallVolume n) ^ ((n : ℝ)⁻¹)

/-- Definitional unfolding of `ballRadiusOfVolume`. -/
theorem ballRadiusOfVolume_def (n : ℕ) (V : ℝ) :
    ballRadiusOfVolume n V = (V / unitBallVolume n) ^ ((n : ℝ)⁻¹) := by rfl

/-- For `n ≥ 1` and `V ≥ 0`, a ball of radius `R_n(V)` in `ℝ^n` has exact volume `V`. -/
theorem euclideanBallVolume_ballRadiusOfVolume {n : ℕ} (hn : 1 ≤ n) {V : ℝ} (hV : 0 ≤ V) :
    euclideanBallVolume n (ballRadiusOfVolume n V) = V := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnonneg : 0 ≤ V / unitBallVolume n := div_nonneg hV (unitBallVolume_pos n).le
  rw [euclideanBallVolume_def, ballRadiusOfVolume_def, ← Real.rpow_natCast,
    ← Real.rpow_mul hnonneg, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
    mul_div_cancel₀ _ (unitBallVolume_ne_zero n)]

/-- For `n ≥ 1` and `r ≥ 0`, `ballRadiusOfVolume n` recovers `r` from `euclideanBallVolume n r`. -/
theorem ballRadiusOfVolume_euclideanBallVolume {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    ballRadiusOfVolume n (euclideanBallVolume n r) = r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [ballRadiusOfVolume_def, euclideanBallVolume_def,
    mul_div_cancel_left₀ _ (unitBallVolume_ne_zero n), ← Real.rpow_natCast,
    ← Real.rpow_mul hr, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

/-- Upper Stirling bound for the `n`-dimensional unit ball volume (`n ≥ 1`):
`V_n(1) < (1 / √(n * π)) * (2 * π * e / n) ^ (n / 2)`. -/
theorem unitBallVolume_lt_stirling_approx {n : ℕ} (hn : 1 ≤ n) :
    unitBallVolume n <
      (1 / Real.sqrt ((n : ℝ) * Real.pi)) *
        (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hst := (stirling_Gamma_add_one_bounds hx_pos).1
  rw [unitBallVolume_def]
  refine lt_of_lt_of_eq (div_lt_div_of_pos_left (Real.rpow_pos_of_pos Real.pi_pos _)
    (by positivity) hst) ?_
  have hsqrt : Real.sqrt (2 * Real.pi * ((n : ℝ) / 2)) = Real.sqrt ((n : ℝ) * Real.pi) := by
    congr 1; ring
  have hbase : Real.pi / (((n : ℝ) / 2) / Real.exp 1) = 2 * Real.pi * Real.exp 1 / (n : ℝ) := by
    field_simp
  rw [hsqrt, mul_comm (Real.sqrt _), ← div_div, ← Real.div_rpow Real.pi_pos.le (by positivity),
    hbase]
  ring

/-- Lower Stirling bound for the `n`-dimensional unit ball volume (`n ≥ 1`):
`(1 / √(n * π)) * (2 * π * e / n) ^ (n / 2) * exp (-1 / (6 * n)) < V_n(1)`. -/
theorem stirling_approx_mul_exp_neg_lt_unitBallVolume {n : ℕ} (hn : 1 ≤ n) :
    (1 / Real.sqrt ((n : ℝ) * Real.pi)) *
        (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2) *
        Real.exp (-1 / (6 * (n : ℝ))) <
      unitBallVolume n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  rw [unitBallVolume_def]
  refine lt_of_eq_of_lt ?_ (div_lt_div_of_pos_left (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by positivity)) (stirling_Gamma_add_one_bounds hx_pos).2)
  have hsqrt : Real.sqrt (2 * Real.pi * ((n : ℝ) / 2)) = Real.sqrt ((n : ℝ) * Real.pi) := by
    congr 1; ring
  have hdiv : Real.pi ^ ((n : ℝ) / 2) / (((n : ℝ) / 2) / Real.exp 1) ^ ((n : ℝ) / 2) =
      (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2) := by
    rw [← Real.div_rpow Real.pi_pos.le (by positivity),
      show Real.pi / (((n : ℝ) / 2) / Real.exp 1) = 2 * Real.pi * Real.exp 1 / (n : ℝ) by
        field_simp]
  have hexp : (Real.exp (1 / (12 * ((n : ℝ) / 2))))⁻¹ = Real.exp (-1 / (6 * (n : ℝ))) := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [← hdiv, ← hexp, hsqrt]; field_simp

private lemma stirling_ballRadius_base_eq {n : ℕ} (hn : 1 ≤ n) {V : ℝ} (hV : 0 < V) :
    (V / ((1 / Real.sqrt ((n : ℝ) * Real.pi)) *
        (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2))) ^ (n : ℝ)⁻¹ =
      (Real.pi * (n : ℝ)) ^ (1 / (2 * (n : ℝ))) *
        Real.sqrt ((n : ℝ) / (2 * Real.pi * Real.exp 1)) * V ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrewrite :
      V / ((1 / Real.sqrt ((n : ℝ) * Real.pi)) *
          (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2)) =
        (Real.pi * (n : ℝ)) ^ (1 / 2 : ℝ) *
          ((n : ℝ) / (2 * Real.pi * Real.exp 1)) ^ ((n : ℝ) / 2) * V := by
    rw [div_eq_mul_inv, mul_inv, one_div, inv_inv, ← Real.inv_rpow (by positivity), inv_div,
      mul_comm (n : ℝ) Real.pi, Real.sqrt_eq_rpow]
    ring
  rw [hrewrite, Real.mul_rpow (by positivity) hV.le, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (n : ℝ)⁻¹ = 1 / (2 * (n : ℝ)) by ring,
    show ((n : ℝ) / 2) * (n : ℝ)⁻¹ = 1 / 2 by field_simp [hn_pos.ne'],
    ← Real.sqrt_eq_rpow, ← one_div]

/-- Lower Stirling bound for `ballRadiusOfVolume` (`n ≥ 1`, `V > 0`):
`(π * n) ^ (1 / (2 * n)) * √(n / (2 * π * e)) * V ^ (1 / n) < R_n(V)`. -/
theorem stirling_approx_lt_ballRadiusOfVolume {n : ℕ} (hn : 1 ≤ n) {V : ℝ} (hV : 0 < V) :
    (Real.pi * (n : ℝ)) ^ (1 / (2 * (n : ℝ))) *
        Real.sqrt ((n : ℝ) / (2 * Real.pi * Real.exp 1)) * V ^ (1 / (n : ℝ)) <
      ballRadiusOfVolume n V := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv := div_lt_div_of_pos_left hV (unitBallVolume_pos n)
    (unitBallVolume_lt_stirling_approx hn)
  have hlt := Real.rpow_lt_rpow (by positivity) hdiv (inv_pos.mpr hn_pos)
  rwa [stirling_ballRadius_base_eq hn hV, ← ballRadiusOfVolume_def] at hlt

/-- Upper Stirling bound for `ballRadiusOfVolume` (`n ≥ 1`, `V > 0`):
`R_n(V) < (π * n) ^ (1 / (2 * n)) * √(n / (2 * π * e)) * V ^ (1 / n) * exp (1 / (6 * n ^ 2))`. -/
theorem ballRadiusOfVolume_lt_stirling_approx_mul_exp {n : ℕ} (hn : 1 ≤ n) {V : ℝ}
    (hV : 0 < V) :
    ballRadiusOfVolume n V <
      (Real.pi * (n : ℝ)) ^ (1 / (2 * (n : ℝ))) *
        Real.sqrt ((n : ℝ) / (2 * Real.pi * Real.exp 1)) * V ^ (1 / (n : ℝ)) *
        Real.exp (1 / (6 * (n : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv := div_lt_div_of_pos_left hV (by positivity)
    (stirling_approx_mul_exp_neg_lt_unitBallVolume hn)
  have hlt := Real.rpow_lt_rpow (div_nonneg hV.le (unitBallVolume_pos n).le) hdiv
    (inv_pos.mpr hn_pos)
  have hrhs_eq :
      V / ((1 / Real.sqrt ((n : ℝ) * Real.pi)) *
          (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2) *
          Real.exp (-1 / (6 * (n : ℝ)))) =
        (V / ((1 / Real.sqrt ((n : ℝ) * Real.pi)) *
            (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2))) *
          Real.exp (1 / (6 * (n : ℝ))) := by
    have hexp : 1 / Real.exp (-1 / (6 * (n : ℝ))) = Real.exp (1 / (6 * (n : ℝ))) := by
      rw [one_div, ← Real.exp_neg]; congr 1; ring
    rw [div_mul_eq_div_mul_one_div, hexp]
  have hexp_pow :
      (Real.exp (1 / (6 * (n : ℝ)))) ^ (n : ℝ)⁻¹ = Real.exp (1 / (6 * (n : ℝ) ^ 2)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hn_pos.ne']
  rw [hrhs_eq, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    stirling_ballRadius_base_eq hn hV, hexp_pow, ← ballRadiusOfVolume_def] at hlt
  exact hlt

/-- High-dimensional unit-ball volume decay: `V_n(1) → 0` as `n → ∞`. -/
theorem tendsto_unitBallVolume_zero :
    Tendsto unitBallVolume atTop (𝓝 0) := by
  have hle : ∀ᶠ n : ℕ in atTop, unitBallVolume n ≤ ((1 / 2 : ℝ)) ^ (n / 2) := by
    filter_upwards [eventually_ge_atTop 50] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_real : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1div : 1 / Real.sqrt ((n : ℝ) * Real.pi) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
      simpa using Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three] : (1 : ℝ) ≤ (n : ℝ) * Real.pi)
    have hratio : 2 * Real.pi * Real.exp 1 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_four, Real.exp_one_lt_three, Real.pi_pos, Real.exp_pos 1]
    have hrpow : (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (n / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hratio (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
      have h2 : (1 / 2 : ℝ) ^ ((n : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ ((n / 2 : ℕ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
        have hnat' : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
        linarith
      simpa [Real.rpow_natCast] using h1.trans h2
    exact (unitBallVolume_lt_stirling_approx hn1).le.trans
      ((mul_le_mul h1div hrpow (by positivity) zero_le_one).trans_eq (one_mul _))
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ (unitBallVolume_pos n).le) hle ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (Filter.tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨2 * b, fun n hn ↦ by omega⟩)

private lemma unitBallVolume_add_two (n : ℕ) :
    unitBallVolume (n + 2) = (2 * Real.pi / ((n : ℝ) + 2)) * unitBallVolume n := by
  rw [unitBallVolume_def, unitBallVolume_def]
  have hexp : ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 := by push_cast; ring
  have hpos : (0 : ℝ) < (n : ℝ) / 2 + 1 := by positivity
  rw [hexp, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.Gamma_add_one hpos.ne',
    show (n : ℝ) / 2 + 1 = ((n : ℝ) + 2) / 2 by ring]
  field_simp

private lemma unitBallVolume_add_two_lt_of_ge_five {m : ℕ} (hm : 5 ≤ m) :
    unitBallVolume (m + 2) < unitBallVolume m := by
  rw [unitBallVolume_add_two]
  have hm_real : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiv : 2 * Real.pi / ((m : ℝ) + 2) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith [Real.pi_lt_d2])
  simpa using mul_lt_mul_of_pos_right hdiv (unitBallVolume_pos m)

/-- The `5`-dimensional unit ball strictly exceeds the `n`-dimensional unit ball in volume for
every dimension `n ≠ 5`. -/
theorem unitBallVolume_lt_unitBallVolume_five {n : ℕ} (hn : n ≠ 5) :
    unitBallVolume n < unitBallVolume 5 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hv3 : unitBallVolume 3 = 4 * Real.pi / 3 := by
      have h := unitBallVolume_add_two 1; rw [unitBallVolume_one] at h; linarith
    have hv4 : unitBallVolume 4 = Real.pi ^ 2 / 2 := by
      have h := unitBallVolume_add_two 2; rw [unitBallVolume_two] at h; nlinarith
    have hv5 : unitBallVolume 5 = 8 * Real.pi ^ 2 / 15 := by
      have h := unitBallVolume_add_two 3; rw [hv3] at h; nlinarith
    have hv6 : unitBallVolume 6 = Real.pi ^ 3 / 6 := by
      have h := unitBallVolume_add_two 4; rw [hv4] at h; nlinarith
    by_cases h7 : n < 7
    · interval_cases n
      · rw [unitBallVolume_zero, hv5]; nlinarith [Real.pi_gt_d2]
      · rw [unitBallVolume_one, hv5]; nlinarith [Real.pi_gt_d2]
      · rw [unitBallVolume_two, hv5]; nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]
      · rw [hv3, hv5]; nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]
      · rw [hv4, hv5]; nlinarith [Real.pi_gt_d2]
      · exact absurd rfl hn
      · rw [hv6, hv5]; nlinarith [Real.pi_gt_d2, Real.pi_lt_d2, sq_pos_of_pos Real.pi_pos]
    · have hm5 : 5 ≤ n - 2 := by omega
      have hstep : unitBallVolume n < unitBallVolume (n - 2) := by
        simpa [show (n - 2) + 2 = n by omega] using unitBallVolume_add_two_lt_of_ge_five hm5
      by_cases hm_eq : n - 2 = 5
      · rwa [hm_eq] at hstep
      · exact hstep.trans (ih (n - 2) (by omega) hm_eq)

/-- The volume `unitBallVolume n` of the Euclidean unit ball attains its global maximum across all
dimensions `n : ℕ` at `n = 5`. -/
theorem unitBallVolume_le_unitBallVolume_five (n : ℕ) :
    unitBallVolume n ≤ unitBallVolume 5 := by
  by_cases hn : n = 5
  · subst hn; exact le_rfl
  · exact (unitBallVolume_lt_unitBallVolume_five hn).le

/-- In dimension `768`, the unit ball has volume strictly below `10 ^ (-300)`. -/
theorem unitBallVolume_768_lt_ten_rpow_neg_300 :
    unitBallVolume 768 < (10 : ℝ) ^ (-300 : ℝ) := by
  have hst := unitBallVolume_lt_stirling_approx (n := 768) (by norm_num)
  have h1div : 1 / Real.sqrt ((768 : ℝ) * Real.pi) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
    simpa using Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three] : (1 : ℝ) ≤ (768 : ℝ) * Real.pi)
  have hbase_lt : 2 * Real.pi * Real.exp 1 / (768 : ℝ) < 1 / 32 := by
    nlinarith [Real.pi_lt_four, Real.exp_one_lt_three, Real.pi_pos, Real.exp_pos 1]
  have hrpow :
      (2 * Real.pi * Real.exp 1 / (768 : ℝ)) ^ ((768 : ℝ) / 2) < (1 / 32 : ℝ) ^ 384 := by
    rw [show ((768 : ℝ) / 2) = ((384 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
  have ha : (1 / 32 : ℝ) ^ 384 ≤ ((1 / 10 : ℝ) ^ 3) ^ 192 := by
    rw [show 384 = 2 * 192 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num : (1 / 32 : ℝ) ^ 2 ≤ (1 / 10 : ℝ) ^ 3) 192
  have hb : ((1 / 10 : ℝ) ^ 3) ^ 192 ≤ (10 : ℝ) ^ (-300 : ℝ) := by
    rw [← pow_mul, show 3 * 192 = 576 by norm_num,
      show (-300 : ℝ) = -((300 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, ← one_div]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc unitBallVolume 768
      < (1 / Real.sqrt ((768 : ℝ) * Real.pi)) *
          (2 * Real.pi * Real.exp 1 / (768 : ℝ)) ^ ((768 : ℝ) / 2) := hst
    _ ≤ 1 * (2 * Real.pi * Real.exp 1 / (768 : ℝ)) ^ ((768 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h1div (by positivity)
    _ < (1 / 32 : ℝ) ^ 384 := by simpa using hrpow
    _ ≤ (10 : ℝ) ^ (-300 : ℝ) := ha.trans hb

/-- In dimension `768`, the radius `R_{768}(1)` of a Euclidean ball of unit volume lies strictly
between `6.7` and `6.8`. -/
theorem ballRadiusOfVolume_768_one_mem_Ioo :
    ballRadiusOfVolume 768 1 ∈ Ioo (6.7 : ℝ) 6.8 := by
  rw [mem_Ioo]
  constructor
  · have hlow := stirling_approx_lt_ballRadiusOfVolume (n := 768) (by norm_num) (V := 1)
      zero_lt_one
    rw [Real.one_rpow, mul_one] at hlow
    have hpow_ge : 1 ≤ (Real.pi * (768 : ℝ)) ^ (1 / (2 * (768 : ℝ))) :=
      Real.one_le_rpow (by nlinarith [Real.pi_gt_three]) (by norm_num)
    have hsqrt_gt : (6.7 : ℝ) < Real.sqrt ((768 : ℝ) / (2 * Real.pi * Real.exp 1)) := by
      have hdiv_gt : (6.7 : ℝ) ^ 2 < (768 : ℝ) / (2 * Real.pi * Real.exp 1) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith [Real.pi_lt_d4, Real.exp_one_lt_d9, Real.pi_pos, Real.exp_pos 1]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.7)]
      exact Real.sqrt_lt_sqrt (by norm_num) hdiv_gt
    exact lt_of_lt_of_le (by linarith : (6.7 : ℝ) < 1 * Real.sqrt (768 / (2 * Real.pi * exp 1)))
      ((mul_le_mul_of_nonneg_right hpow_ge (Real.sqrt_nonneg _)).trans hlow.le)
  · have hup := ballRadiusOfVolume_lt_stirling_approx_mul_exp (n := 768) (by norm_num) (V := 1)
      zero_lt_one
    rw [Real.one_rpow, mul_one] at hup
    have hpow_lt : (Real.pi * (768 : ℝ)) ^ (1 / (2 * (768 : ℝ))) < 1.008 := by
      have hber : (2 : ℝ) < (1.008 : ℝ) ^ 128 := by
        linarith [one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 0.008) 128]
      have h3072 : Real.pi * (768 : ℝ) < (1.008 : ℝ) ^ (1536 : ℕ) := by
        have hpow12 : (2 : ℝ) ^ 12 < ((1.008 : ℝ) ^ 128) ^ 12 :=
          pow_lt_pow_left₀ hber (by norm_num) (by omega)
        rw [← pow_mul] at hpow12
        exact (by linarith [Real.pi_lt_four] : Real.pi * 768 < 3072).trans
          ((by norm_num : (3072 : ℝ) < 2 ^ 12).trans hpow12)
      have hrp := Real.rpow_lt_rpow (by positivity) h3072
        (by norm_num : (0 : ℝ) < 1 / (2 * (768 : ℝ)))
      have hexp_eq : ((1536 : ℕ) : ℝ) * (1 / (2 * (768 : ℝ))) = 1 := by norm_num
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hexp_eq, Real.rpow_one] at hrp
    have hsqrt_lt : Real.sqrt ((768 : ℝ) / (2 * Real.pi * Real.exp 1)) < 6.73 := by
      have hdiv_lt : (768 : ℝ) / (2 * Real.pi * Real.exp 1) < (6.73 : ℝ) ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_d2, Real.exp_one_gt_d9, Real.pi_pos, Real.exp_pos 1]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.73)]
      exact Real.sqrt_lt_sqrt (by positivity) hdiv_lt
    have hexp_lt : Real.exp (1 / (6 * (768 : ℝ) ^ 2)) < 1.001 := by
      have h1 : 1 - 1 / (6 * (768 : ℝ) ^ 2) ≤ (Real.exp (1 / (6 * (768 : ℝ) ^ 2)))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / (6 * (768 : ℝ) ^ 2)))]
      have hinv : Real.exp (1 / (6 * (768 : ℝ) ^ 2)) ≤ (1 - 1 / (6 * (768 : ℝ) ^ 2))⁻¹ := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 1 / (6 * (768 : ℝ) ^ 2)) h1
      exact lt_of_le_of_lt hinv (by norm_num)
    have hprod_lt := mul_lt_mul''
      (mul_lt_mul'' hpow_lt hsqrt_lt (by positivity) (by positivity))
      hexp_lt (by positivity) (by positivity)
    linarith

end

end Papers.arxiv_2510_23609
