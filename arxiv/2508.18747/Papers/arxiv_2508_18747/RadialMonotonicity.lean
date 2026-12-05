module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Babenko, V. Kolesnyk, O. Kovalenko,
   "Some optimal recovery problems for operators on classes of L-space valued functions",
   arXiv:2508.18747 (v1), https://arxiv.org/abs/2508.18747v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18747.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Radial Monotonicity of Euclidean Ball Averages

Norm-invariance and radial monotonicity of ball integrals and ball averages of moduli of
continuity $\omega$ over closed Euclidean balls in `EuclideanSpace ℝ (Fin d)`
(`arXiv:2508.18747v1`, Section 4.4).

## Main declarations
* `exists_linearIsometryEquiv_map_eq`: orthogonal reflection mapping any vector `v₁` to `v₂` of
  equal norm in a real inner product space.
* `ballIntegral`, `ballAvg`, `volume_closedBall_ne_top`, `volume_real_closedBall_pos`,
  `ball_shift_integral_eq`, `integrableOn_omega_norm_sub`.
* `ballIntegral_eq_of_norm_eq`, `ballAvg_eq_of_norm_eq`.
* `integral_Icc_abs_sub_le_of_le`: 1D interval monotonicity under shifting away from `0`.
* `ballIntegral_mono_of_norm_le`, `ballAvg_mono_of_norm_le`,
  `setIntegral_closedBall_omega_mono_of_dist_le`: radial monotonicity via coordinate splitting and
  Fubini's theorem.

## Source correspondence
* Section 4.4 (Theorem 6 construction of radial test functions on Euclidean balls):
  `ballIntegral_eq_of_norm_eq`, `ballAvg_eq_of_norm_eq`, `ballIntegral_mono_of_norm_le`,
  `ballAvg_mono_of_norm_le`, `setIntegral_closedBall_omega_mono_of_dist_le`.

## Formalization Notes
None.
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_18747

/-! ### 1. Orthogonal Reflection Equivalence -/

section Reflection

/-- In any real inner product space, two vectors of equal norm are mapped to each other by a
linear isometry equivalence (reflection across `(ℝ ∙ (v₁ - v₂))ᗮ`). -/
theorem exists_linearIsometryEquiv_map_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v₁ v₂ : E} (h : ‖v₁‖ = ‖v₂‖) :
    ∃ L : E ≃ₗᵢ[ℝ] E, L v₁ = v₂ :=
  ⟨(ℝ ∙ (v₁ - v₂))ᗮ.reflection, Submodule.reflection_sub h⟩

/-- Every vector `v` in `EuclideanSpace ℝ (Fin (m + 1))` can be rotated/reflected onto
`EuclideanSpace.single 0 ‖v‖` by a linear isometry equivalence. -/
theorem exists_linearIsometryEquiv_eq_single_zero {m : ℕ}
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ L : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      L v = EuclideanSpace.single (0 : Fin (m + 1)) ‖v‖ := by
  refine exists_linearIsometryEquiv_map_eq ?_
  rw [PiLp.norm_single, Real.norm_of_nonneg (norm_nonneg v)]

end Reflection

/-! ### 2. Ball Integrals, Ball Averages, Volumes, and Translation -/

section BallIntegralDefs

variable {d : ℕ}

/-- Integral `∫ u in closedBall 0 ε, ω ‖v - u‖` over the centered Euclidean closed ball. -/
noncomputable def ballIntegral (ω : ModulusOfContinuity) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε, ω ‖v - u‖

theorem ballIntegral_def (ω : ModulusOfContinuity) (ε : ℝ) :
    ballIntegral ω ε = fun (v : EuclideanSpace ℝ (Fin d)) ↦
      ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε, ω ‖v - u‖ := by
  rfl

@[simp, grind =]
theorem ballIntegral_apply (ω : ModulusOfContinuity) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ballIntegral ω ε v =
      ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε, ω ‖v - u‖ := by
  rfl

/-- Average `(volume.real (closedBall 0 ε))⁻¹ * ballIntegral ω ε v` over a centered ball. -/
noncomputable def ballAvg (ω : ModulusOfContinuity) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε))⁻¹ * ballIntegral ω ε v

theorem ballAvg_def (ω : ModulusOfContinuity) (ε : ℝ) :
    ballAvg ω ε = fun (v : EuclideanSpace ℝ (Fin d)) ↦
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε))⁻¹ *
        ballIntegral ω ε v := by
  rfl

theorem ballAvg_eq_mul_ballIntegral (ω : ModulusOfContinuity) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ballAvg ω ε v =
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε))⁻¹ *
        ballIntegral ω ε v := by
  rfl

@[simp, grind =]
theorem ballAvg_apply (ω : ModulusOfContinuity) (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ballAvg ω ε v =
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε))⁻¹ *
        ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε, ω ‖v - u‖ := by
  rfl

end BallIntegralDefs

section BallVolumeAndShift

variable {d : ℕ}

/-- Every closed ball in `EuclideanSpace ℝ (Fin d)` has finite Lebesgue volume. -/
theorem volume_closedBall_ne_top (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    volume (Metric.closedBall x ε) ≠ ⊤ :=
  (isCompact_closedBall x ε).measure_lt_top.ne

/-- Every closed ball of positive radius in `EuclideanSpace ℝ (Fin d)` has positive real
volume. -/
theorem volume_real_closedBall_pos (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    0 < volume.real (Metric.closedBall x ε) :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x hε).ne'
    (volume_closedBall_ne_top x ε)

/-- Every closed ball of positive radius in `EuclideanSpace ℝ (Fin d)` has nonzero real volume. -/
theorem volume_real_closedBall_ne_zero (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    volume.real (Metric.closedBall x ε) ≠ 0 :=
  (volume_real_closedBall_pos x hε).ne'

/-- Continuity of `u ↦ ω ‖v - u‖` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_omega_norm_sub (ω : ModulusOfContinuity) (v : EuclideanSpace ℝ (Fin d)) :
    Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ ω ‖v - u‖ :=
  ω.continuousOn.comp_continuous (continuous_const.sub continuous_id).norm
    fun _ ↦ norm_nonneg _

/-- Continuity of `s ↦ ω (dist t s)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_omega_dist (ω : ModulusOfContinuity) (t : EuclideanSpace ℝ (Fin d)) :
    Continuous fun s : EuclideanSpace ℝ (Fin d) ↦ ω (dist t s) :=
  ω.continuousOn.comp_continuous (continuous_const.dist continuous_id)
    fun _ ↦ dist_nonneg

/-- `u ↦ ω ‖v - u‖` is integrable on every closed Euclidean ball. -/
theorem integrableOn_omega_norm_sub (ω : ModulusOfContinuity) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun u ↦ ω ‖v - u‖)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε) volume :=
  (continuous_omega_norm_sub ω v).continuousOn.integrableOn_compact (isCompact_closedBall 0 ε)

/-- `s ↦ ω (dist t s)` is integrable on every closed Euclidean ball. -/
theorem integrableOn_omega_dist_closedBall (ω : ModulusOfContinuity)
    (t x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IntegrableOn (fun s ↦ ω (dist t s)) (Metric.closedBall x ε) volume :=
  (continuous_omega_dist ω t).continuousOn.integrableOn_compact (isCompact_closedBall x ε)

/-- Shifting a ball integral from `closedBall x ε` to `closedBall 0 ε` via `u ↦ x + u`. -/
theorem ball_shift_integral_eq (ω : ModulusOfContinuity) (x t : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) :
    ∫ s in Metric.closedBall x ε, ω (dist t s) = ballIntegral ω ε (t - x) := by
  have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) ↦ x + u) volume volume :=
    measurePreserving_add_left volume x
  have hemb : MeasurableEmbedding (fun u : EuclideanSpace ℝ (Fin d) ↦ x + u) :=
    (Homeomorph.addLeft x).measurableEmbedding
  have hpre : (fun u : EuclideanSpace ℝ (Fin d) ↦ x + u) ⁻¹' Metric.closedBall x ε =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
    ext u
    simp [Metric.mem_closedBall, dist_eq_norm]
  rw [← hmp.setIntegral_preimage_emb hemb (fun s ↦ ω (dist t s)) (Metric.closedBall x ε), hpre]
  refine setIntegral_congr_fun measurableSet_closedBall fun u _ ↦ ?_
  rw [dist_eq_norm, sub_add_eq_sub_sub]

/-- Ball average on `closedBall x ε` expressed in terms of `ballAvg`. -/
theorem ball_shift_avg_eq (ω : ModulusOfContinuity) (x t : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) :
    (volume.real (Metric.closedBall x ε))⁻¹ * ∫ s in Metric.closedBall x ε, ω (dist t s) =
      ballAvg ω ε (t - x) := by
  rw [ball_shift_integral_eq, Measure.real, Measure.addHaar_closedBall_center volume x ε,
    ← Measure.real, ballAvg_eq_mul_ballIntegral]

/-- Set average `⨍ s in closedBall x ε, ω (dist t s)` equals `ballAvg ω ε (t - x)`. -/
theorem setAverage_closedBall_omega_eq_ballAvg (ω : ModulusOfContinuity)
    (x t : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    ⨍ s in Metric.closedBall x ε, ω (dist t s) = ballAvg ω ε (t - x) := by
  rw [setAverage_eq, smul_eq_mul, ball_shift_avg_eq]

theorem ballIntegral_nonneg (ω : ModulusOfContinuity) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ ballIntegral ω ε v :=
  setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ ω.apply_nonneg (norm_nonneg _)

theorem ballAvg_nonneg (ω : ModulusOfContinuity) (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ballAvg ω ε v :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (ballIntegral_nonneg ω ε v)

theorem ballIntegral_eq_zero_of_neg (ω : ModulusOfContinuity) {ε : ℝ} (hε : ε < 0)
    (v : EuclideanSpace ℝ (Fin d)) : ballIntegral ω ε v = 0 := by
  simp [ballIntegral_apply, Metric.closedBall_eq_empty.mpr hε]

theorem ballAvg_eq_zero_of_neg (ω : ModulusOfContinuity) {ε : ℝ} (hε : ε < 0)
    (v : EuclideanSpace ℝ (Fin d)) : ballAvg ω ε v = 0 := by
  rw [ballAvg_eq_mul_ballIntegral, ballIntegral_eq_zero_of_neg ω hε v, mul_zero]

end BallVolumeAndShift

/-! ### 3. Norm-Invariance of Ball Integrals and Averages -/

section NormInvariance

variable {d : ℕ}

/-- `ballIntegral ω ε v` depends on `v` only through `‖v‖`. -/
theorem ballIntegral_eq_of_norm_eq (ω : ModulusOfContinuity) (ε : ℝ)
    {v₁ v₂ : EuclideanSpace ℝ (Fin d)} (h : ‖v₁‖ = ‖v₂‖) :
    ballIntegral ω ε v₁ = ballIntegral ω ε v₂ := by
  rcases exists_linearIsometryEquiv_map_eq h with ⟨L, rfl⟩
  have hmp : MeasurePreserving L volume volume := L.measurePreserving
  have hemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hpre : L ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
    ext u
    simp [Metric.mem_closedBall, dist_eq_norm]
  rw [ballIntegral_apply, ballIntegral_apply,
    ← hmp.setIntegral_preimage_emb hemb (fun u ↦ ω ‖L v₁ - u‖) (Metric.closedBall 0 ε), hpre]
  refine setIntegral_congr_fun measurableSet_closedBall fun u _ ↦ ?_
  rw [← L.map_sub, L.norm_map]

/-- `ballAvg ω ε v` depends on `v` only through `‖v‖`. -/
theorem ballAvg_eq_of_norm_eq (ω : ModulusOfContinuity) (ε : ℝ)
    {v₁ v₂ : EuclideanSpace ℝ (Fin d)} (h : ‖v₁‖ = ‖v₂‖) :
    ballAvg ω ε v₁ = ballAvg ω ε v₂ := by
  rw [ballAvg_eq_mul_ballIntegral, ballAvg_eq_mul_ballIntegral,
    ballIntegral_eq_of_norm_eq ω ε h]

/-- Ball integrals of `ω (dist t s)` agree whenever `dist t₁ x₁ = dist t₂ x₂`. -/
theorem setIntegral_closedBall_omega_eq_of_dist_eq (ω : ModulusOfContinuity) (ε : ℝ)
    {t₁ x₁ t₂ x₂ : EuclideanSpace ℝ (Fin d)} (h : dist t₁ x₁ = dist t₂ x₂) :
    ∫ s in Metric.closedBall x₁ ε, ω (dist t₁ s) =
      ∫ s in Metric.closedBall x₂ ε, ω (dist t₂ s) := by
  rw [ball_shift_integral_eq, ball_shift_integral_eq]
  exact ballIntegral_eq_of_norm_eq ω ε (by simpa [dist_eq_norm] using h)

end NormInvariance

/-! ### 4. One-Dimensional Interval Monotonicity -/

section OneDimInterval

private lemma continuous_omega_sqrt_sq_add (ω : ModulusOfContinuity) (S : ℝ) :
    Continuous fun s : ℝ ↦ ω (Real.sqrt (s ^ 2 + S)) :=
  ω.continuousOn.comp_continuous ((continuous_pow 2).add continuous_const).sqrt
    fun _ ↦ Real.sqrt_nonneg _

private lemma omega_sqrt_sq_add_le_of_abs_le (ω : ModulusOfContinuity) {S : ℝ} (hS : 0 ≤ S)
    {s₁ s₂ : ℝ} (hs : |s₁| ≤ |s₂|) :
    ω (Real.sqrt (s₁ ^ 2 + S)) ≤ ω (Real.sqrt (s₂ ^ 2 + S)) := by
  refine ω.mono (Real.sqrt_nonneg _)
    ((Real.sqrt_le_sqrt_iff (add_nonneg (sq_nonneg _) hS)).mpr ?_)
  have hsq : s₁ ^ 2 ≤ s₂ ^ 2 := sq_le_sq.mpr hs
  linarith

private lemma setIntegral_Icc_eq_intervalIntegral_sub (g : ℝ → ℝ) {a r : ℝ} (ha : 0 ≤ a) :
    (∫ t in Set.Icc (-a) a, g (t - r)) = ∫ s in (-a - r)..(a - r), g s := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right g r]

/-- Elementary 1D interval shift inequality: for `0 ≤ a`, `0 ≤ S`, and `0 ≤ r₁ ≤ r₂`,
`∫ t in Icc (-a) a, ω √((t - r₁)^2 + S) ≤ ∫ t in Icc (-a) a, ω √((t - r₂)^2 + S)`. -/
theorem integral_Icc_abs_sub_le_of_le (ω : ModulusOfContinuity) {a S r₁ r₂ : ℝ}
    (ha : 0 ≤ a) (hS : 0 ≤ S) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    (∫ t in Set.Icc (-a) a, ω (Real.sqrt ((t - r₁) ^ 2 + S))) ≤
      ∫ t in Set.Icc (-a) a, ω (Real.sqrt ((t - r₂) ^ 2 + S)) := by
  let g : ℝ → ℝ := fun s ↦ ω (Real.sqrt (s ^ 2 + S))
  have hg_cont : Continuous g := continuous_omega_sqrt_sq_add ω S
  have hg_mono : ∀ {s₁ s₂ : ℝ}, |s₁| ≤ |s₂| → g s₁ ≤ g s₂ :=
    fun hs ↦ omega_sqrt_sq_add_le_of_abs_le ω hS hs
  change (∫ t in Set.Icc (-a) a, g (t - r₁)) ≤ ∫ t in Set.Icc (-a) a, g (t - r₂)
  rcases le_or_gt (2 * a) (r₂ - r₁) with hfar | hnear
  · refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun t ht ↦ hg_mono ?_
    · exact (hg_cont.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
        isCompact_Icc
    · exact (hg_cont.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
        isCompact_Icc
    · rcases ht with ⟨ht1, ht2⟩
      have hle : |t - r₁| ≤ r₂ - t := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (hle.trans_eq (by ring)).trans (neg_le_abs (t - r₂))
  · rw [setIntegral_Icc_eq_intervalIntegral_sub g ha,
      setIntegral_Icc_eq_intervalIntegral_sub g ha]
    have hsplit₁ : (∫ s in (-a - r₁)..(a - r₁), g s) =
        (∫ s in (-a - r₁)..(a - r₂), g s) + ∫ s in (a - r₂)..(a - r₁), g s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have hsplit₂ : (∫ s in (-a - r₂)..(a - r₂), g s) =
        (∫ s in (-a - r₂)..(-a - r₁), g s) + ∫ s in (-a - r₁)..(a - r₂), g s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    rw [hsplit₁, hsplit₂, add_comm (∫ s in (-a - r₂)..(-a - r₁), g s)]
    refine add_le_add_right ?_ _
    have hL : (∫ s in (a - r₂)..(a - r₁), g s) =
        ∫ z in (0 : ℝ)..(r₂ - r₁), g (z + (a - r₂)) := by
      rw [intervalIntegral.integral_comp_add_right g (a - r₂), zero_add,
        show r₂ - r₁ + (a - r₂) = a - r₁ by ring]
    have hR : (∫ s in (-a - r₂)..(-a - r₁), g s) =
        ∫ z in (0 : ℝ)..(r₂ - r₁), g ((-a - r₁) - z) := by
      rw [intervalIntegral.integral_comp_sub_left g (-a - r₁), sub_zero,
        show (-a - r₁) - (r₂ - r₁) = -a - r₂ by ring]
    rw [hL, hR]
    refine intervalIntegral.integral_mono_on (sub_nonneg.mpr hr₁₂)
      ((hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      ((hg_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      fun z hz ↦ hg_mono ?_
    rcases hz with ⟨hz1, hz2⟩
    have hle : |z + (a - r₂)| ≤ a + r₁ + z := abs_le.mpr ⟨by linarith, by linarith⟩
    have hneg : a + r₁ + z = -((-a - r₁) - z) := by ring
    exact hle.trans (hneg ▸ neg_le_abs ((-a - r₁) - z))

end OneDimInterval

/-! ### 5. Radial Monotonicity in `EuclideanSpace ℝ (Fin d)` -/

section RadialMonotonicity

private noncomputable def splitCoordEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0)

private lemma measurePreserving_splitCoordEquiv_symm (m : ℕ) :
    MeasurePreserving (splitCoordEquiv m).symm (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
  exact h2.comp h1

private lemma splitCoordEquiv_symm_apply_zero (m : ℕ) (t : ℝ) (u' : Fin m → ℝ) :
    ((splitCoordEquiv m).symm (t, u')) 0 = t := by
  simp [splitCoordEquiv]

private lemma splitCoordEquiv_symm_apply_succ (m : ℕ) (t : ℝ) (u' : Fin m → ℝ) (j : Fin m) :
    ((splitCoordEquiv m).symm (t, u')) (Fin.succ j) = u' j := by
  simp [splitCoordEquiv]

private lemma norm_sq_splitCoordEquiv_symm (m : ℕ) (t : ℝ) (u' : Fin m → ℝ) :
    ‖(splitCoordEquiv m).symm (t, u')‖ ^ 2 = t ^ 2 + ∑ j : Fin m, (u' j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_succ]
  simp [splitCoordEquiv_symm_apply_zero, splitCoordEquiv_symm_apply_succ]

private lemma norm_single_zero_sub_splitCoordEquiv_symm (m : ℕ) (r t : ℝ) (u' : Fin m → ℝ) :
    ‖EuclideanSpace.single (0 : Fin (m + 1)) r - (splitCoordEquiv m).symm (t, u')‖ =
      Real.sqrt ((t - r) ^ 2 + ∑ j : Fin m, (u' j) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply,
    splitCoordEquiv_symm_apply_zero, splitCoordEquiv_symm_apply_succ, Real.norm_eq_abs, sq_abs]
  have h0 : r - t = -(t - r) := by ring
  have hrest :
      (∑ j : Fin m, ((if (Fin.succ j : Fin (m + 1)) = 0 then r else 0) - u' j) ^ 2) =
        ∑ j : Fin m, (u' j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.succ_ne_zero]
  simp only [ite_true, h0, neg_sq, hrest]

private noncomputable def fiberSliceIntegral (m : ℕ) (ω : ModulusOfContinuity) (ε r : ℝ)
    (u' : Fin m → ℝ) : ℝ :=
  if ∑ j : Fin m, (u' j) ^ 2 ≤ ε ^ 2 then
    ∫ t in Set.Icc (-Real.sqrt (max 0 (ε ^ 2 - ∑ j : Fin m, (u' j) ^ 2)))
        (Real.sqrt (max 0 (ε ^ 2 - ∑ j : Fin m, (u' j) ^ 2))),
      ω (Real.sqrt ((t - r) ^ 2 + ∑ j : Fin m, (u' j) ^ 2))
  else 0

private lemma ballIntegral_single_zero_eq_and_integrable {m : ℕ} (ω : ModulusOfContinuity)
    {ε : ℝ} (hε : 0 ≤ ε) (r : ℝ) :
    ballIntegral ω ε (EuclideanSpace.single (0 : Fin (m + 1)) r) =
        ∫ u' : Fin m → ℝ, fiberSliceIntegral m ω ε r u' ∧
      Integrable (fiberSliceIntegral m ω ε r) volume := by
  let e := (splitCoordEquiv m).symm
  let B : Set (EuclideanSpace ℝ (Fin (m + 1))) := Metric.closedBall 0 ε
  let K : Set (ℝ × (Fin m → ℝ)) := e ⁻¹' B
  let F : ℝ × (Fin m → ℝ) → ℝ :=
    fun p ↦ ω (Real.sqrt ((p.1 - r) ^ 2 + ∑ j : Fin m, (p.2 j) ^ 2))
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    measurePreserving_splitCoordEquiv_symm m
  have hemb : MeasurableEmbedding e := e.measurableEmbedding
  have hKmeas : MeasurableSet K := e.measurable measurableSet_closedBall
  have hintB : IntegrableOn (fun x ↦ ω ‖EuclideanSpace.single (0 : Fin (m + 1)) r - x‖)
      B volume :=
    integrableOn_omega_norm_sub ω ε (EuclideanSpace.single 0 r)
  have hintK : IntegrableOn F K (volume.prod volume) := by
    have hcomp : IntegrableOn ((fun x ↦ ω ‖EuclideanSpace.single (0 : Fin (m + 1)) r - x‖) ∘ e)
        K (volume.prod volume) :=
      (hmp.integrableOn_comp_preimage hemb).mpr hintB
    refine hcomp.congr_fun (fun ⟨t, u'⟩ _ ↦ ?_) hKmeas
    dsimp only [Function.comp_def, e, F]
    rw [norm_single_zero_sub_splitCoordEquiv_symm]
  have hint_ind : Integrable (K.indicator F) (volume.prod volume) :=
    (integrable_indicator_iff hKmeas).mpr hintK
  have hball : ballIntegral ω ε (EuclideanSpace.single (0 : Fin (m + 1)) r) =
      ∫ p, K.indicator F p ∂(volume.prod volume) := by
    rw [ballIntegral_apply, ← hmp.setIntegral_preimage_emb hemb
      (fun x ↦ ω ‖EuclideanSpace.single (0 : Fin (m + 1)) r - x‖) B]
    rw [← integral_indicator hKmeas]
    refine integral_congr_ae (Eventually.of_forall fun ⟨t, u'⟩ ↦ ?_)
    by_cases hp : (t, u') ∈ K
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      dsimp only [e, F]
      rw [norm_single_zero_sub_splitCoordEquiv_symm]
    · simp [hp]
  have hfiber : ∀ u' : Fin m → ℝ,
      (∫ t : ℝ, K.indicator F (t, u')) = fiberSliceIntegral m ω ε r u' := by
    intro u'
    let S : ℝ := ∑ j : Fin m, (u' j) ^ 2
    let a : ℝ := Real.sqrt (max 0 (ε ^ 2 - S))
    have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
    have hmem : ∀ t : ℝ, (t, u') ∈ K ↔ S ≤ ε ^ 2 ∧ t ∈ Set.Icc (-a) a := by
      intro t
      change e (t, u') ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ε ↔ _
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq_iff : ‖e (t, u')‖ ≤ ε ↔ ‖e (t, u')‖ ^ 2 ≤ ε ^ 2 :=
        ⟨fun ht ↦ pow_le_pow_left₀ (norm_nonneg _) ht 2, fun ht ↦ le_of_sq_le_sq ht hε⟩
      rw [hsq_iff, norm_sq_splitCoordEquiv_symm]
      change t ^ 2 + S ≤ ε ^ 2 ↔ S ≤ ε ^ 2 ∧ t ∈ Set.Icc (-a) a
      constructor
      · intro hts
        have hSε : S ≤ ε ^ 2 := by linarith [sq_nonneg t]
        have ha2 : a ^ 2 = ε ^ 2 - S := by
          simp [a, max_eq_right (sub_nonneg.mpr hSε), Real.sq_sqrt (sub_nonneg.mpr hSε)]
        have hta : |t| ≤ a := by
          rw [← abs_of_nonneg ha_nonneg, ← sq_le_sq, ha2]
          linarith
        exact ⟨hSε, abs_le.mp hta⟩
      · rintro ⟨hSε, htI⟩
        have ha2 : a ^ 2 = ε ^ 2 - S := by
          simp [a, max_eq_right (sub_nonneg.mpr hSε), Real.sq_sqrt (sub_nonneg.mpr hSε)]
        have hta : |t| ≤ a := abs_le.mpr htI
        have ht2 : t ^ 2 ≤ a ^ 2 := by
          rw [← sq_abs t]
          exact pow_le_pow_left₀ (abs_nonneg t) hta 2
        linarith
    dsimp only [fiberSliceIntegral]
    by_cases hSε : S ≤ ε ^ 2
    · have hSε' : ∑ j : Fin m, (u' j) ^ 2 ≤ ε ^ 2 := hSε
      simp only [hSε', ↓reduceIte, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      have hiff : (t, u') ∈ K ↔ t ∈ Set.Icc (-a) a := by simp [hmem t, hSε]
      change K.indicator F (t, u') = (Set.Icc (-a) a).indicator (fun t ↦ F (t, u')) t
      by_cases ht : t ∈ Set.Icc (-a) a
      · rw [Set.indicator_of_mem (hiff.mpr ht), Set.indicator_of_mem ht]
      · have hnot : (t, u') ∉ K := fun hk ↦ ht (hiff.mp hk)
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht]
    · have hSε' : ¬ ∑ j : Fin m, (u' j) ^ 2 ≤ ε ^ 2 := hSε
      simp only [hSε', ↓reduceIte]
      have hzero : ∀ t : ℝ, K.indicator F (t, u') = 0 := fun t ↦ by
        have hnot : (t, u') ∉ K := fun hk ↦ hSε (hmem t |>.mp hk).1
        simp [hnot]
      simp [hzero]
  refine ⟨?_, ?_⟩
  · rw [hball, integral_prod_symm _ hint_ind]
    exact integral_congr_ae (Eventually.of_forall hfiber)
  · exact hint_ind.integral_prod_right.congr (Eventually.of_forall hfiber)

private lemma ballIntegral_single_zero_mono {m : ℕ} (ω : ModulusOfContinuity) (ε : ℝ)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    ballIntegral ω ε (EuclideanSpace.single (0 : Fin (m + 1)) r₁) ≤
      ballIntegral ω ε (EuclideanSpace.single (0 : Fin (m + 1)) r₂) := by
  by_cases hε : 0 ≤ ε
  · obtain ⟨heq₁, hint₁⟩ := ballIntegral_single_zero_eq_and_integrable (m := m) ω hε r₁
    obtain ⟨heq₂, hint₂⟩ := ballIntegral_single_zero_eq_and_integrable (m := m) ω hε r₂
    rw [heq₁, heq₂]
    refine integral_mono hint₁ hint₂ fun u' ↦ ?_
    dsimp only [fiberSliceIntegral]
    by_cases hSε : ∑ j : Fin m, (u' j) ^ 2 ≤ ε ^ 2
    · simp only [hSε, ↓reduceIte]
      exact integral_Icc_abs_sub_le_of_le ω (Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hr₁ hr₁₂
    · simp [hSε]
  · have hε_lt : ε < 0 := lt_of_not_ge hε
    rw [ballIntegral_eq_zero_of_neg ω hε_lt, ballIntegral_eq_zero_of_neg ω hε_lt]

/-- Radial monotonicity of `ballIntegral ω ε`: `‖v₁‖ ≤ ‖v₂‖` implies
`ballIntegral ω ε v₁ ≤ ballIntegral ω ε v₂` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem ballIntegral_mono_of_norm_le {d : ℕ} [NeZero d] (ω : ModulusOfContinuity) (ε : ℝ)
    {v₁ v₂ : EuclideanSpace ℝ (Fin d)} (hv : ‖v₁‖ ≤ ‖v₂‖) :
    ballIntegral ω ε v₁ ≤ ballIntegral ω ε v₂ := by
  have hd : d ≠ 0 := NeZero.ne d
  clear ‹NeZero d›
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hn1 : ‖v₁‖ = ‖EuclideanSpace.single (0 : Fin (m + 1)) ‖v₁‖‖ := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (norm_nonneg v₁)]
  have hn2 : ‖v₂‖ = ‖EuclideanSpace.single (0 : Fin (m + 1)) ‖v₂‖‖ := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (norm_nonneg v₂)]
  rw [ballIntegral_eq_of_norm_eq ω ε hn1, ballIntegral_eq_of_norm_eq ω ε hn2]
  exact ballIntegral_single_zero_mono ω ε (norm_nonneg v₁) hv

/-- Radial monotonicity of `ballAvg ω ε`: `‖v₁‖ ≤ ‖v₂‖` implies
`ballAvg ω ε v₁ ≤ ballAvg ω ε v₂` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem ballAvg_mono_of_norm_le {d : ℕ} [NeZero d] (ω : ModulusOfContinuity) (ε : ℝ)
    {v₁ v₂ : EuclideanSpace ℝ (Fin d)} (hv : ‖v₁‖ ≤ ‖v₂‖) :
    ballAvg ω ε v₁ ≤ ballAvg ω ε v₂ := by
  rw [ballAvg_eq_mul_ballIntegral, ballAvg_eq_mul_ballIntegral]
  exact mul_le_mul_of_nonneg_left (ballIntegral_mono_of_norm_le ω ε hv)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- Monotonicity of ball integrals `∫ s in closedBall x ε, ω (dist t s)` with respect to
the distance `dist t x` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem setIntegral_closedBall_omega_mono_of_dist_le {d : ℕ} [NeZero d]
    (ω : ModulusOfContinuity) (ε : ℝ) {t₁ x₁ t₂ x₂ : EuclideanSpace ℝ (Fin d)}
    (h : dist t₁ x₁ ≤ dist t₂ x₂) :
    ∫ s in Metric.closedBall x₁ ε, ω (dist t₁ s) ≤
      ∫ s in Metric.closedBall x₂ ε, ω (dist t₂ s) := by
  rw [ball_shift_integral_eq, ball_shift_integral_eq]
  exact ballIntegral_mono_of_norm_le ω ε (by simpa [dist_eq_norm] using h)

/-- Monotonicity of ball averages `⨍ s in closedBall x ε, ω (dist t s)` with respect to
the distance `dist t x` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem setAverage_closedBall_omega_mono_of_dist_le {d : ℕ} [NeZero d]
    (ω : ModulusOfContinuity) (ε : ℝ) {t₁ x₁ t₂ x₂ : EuclideanSpace ℝ (Fin d)}
    (h : dist t₁ x₁ ≤ dist t₂ x₂) :
    ⨍ s in Metric.closedBall x₁ ε, ω (dist t₁ s) ≤
      ⨍ s in Metric.closedBall x₂ ε, ω (dist t₂ s) := by
  rw [setAverage_closedBall_omega_eq_ballAvg, setAverage_closedBall_omega_eq_ballAvg]
  exact ballAvg_mono_of_norm_le ω ε (by simpa [dist_eq_norm] using h)

end RadialMonotonicity

end Papers.arxiv_2508_18747
