module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilmos Totik, "The mean value property
   (corrected version)", arXiv:2502.17471 (v1), https://arxiv.org/abs/2502.17471. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.17471/README.md.
-/

public import Papers.arxiv_2502_17471.ContinuousHarmonic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Disk-Average Smoothing, Iterated Circle Kernel, and Harnack Estimates

This module formalizes the smoothing and Harnack-bound ingredients of Section 10
(`\label{sectsol4}`, lines 812–856) of Vilmos Totik's "The mean value property (corrected
version)" (`arXiv:2502.17471v1`), using standard Lean axioms:

- **Disk-average smoothing (`diskAverage`, eq. `\ref{av1}`)**: continuity, preservation of
  `HasUnitCircleMeanValue`, positivity, symmetries, and convergence `f_δ(z) → f(z)` as `δ → 0⁺`.
- **Iterated unit-circle convolution kernel (`iteratedCircleKernel`, eq. `\ref{jj}`)**: exact
  integral representation over the open disk of radius `2` via polar coordinates and `r = 2 cos α`,
  together with a uniform positive lower bound on the annulus `1 / 2 ≤ ‖w‖ ≤ 3 / 2`.
- **Uniform Harnack and Lipschitz bounds (`harnack_diskAverage`,
  `lipschitz_diskAverage_on_closedBall`)**: unit-shift inequality and radial induction
  establishing `a_R f_δ(z) ≤ f_δ(z + w) ≤ A_R f_δ(z)` for `‖w‖ ≤ R` and `0 < δ ≤ 1 / 4`, plus
  uniform Lipschitz regularity on closed disks.
-/

public section

namespace Papers.arxiv_2502_17471

open Complex Metric Set Filter MeasureTheory Topology

/-! ### Section 10: Disk-Average Smoothing (`\label{av1}`) -/

/-- The area average `f_δ(z) = (π δ²)⁻¹ ∫_{B_δ(z)} f(u) du` over the open disk of radius `δ`
centered at `z` (`meanvalue_c.tex` eq. `\ref{av1}`). -/
@[expose] noncomputable def diskAverage (f : ℂ → ℝ) (δ : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball z δ, f w

/-- Definitional unfolding of `diskAverage`. -/
theorem diskAverage_def : diskAverage =
    fun (f : ℂ → ℝ) (δ : ℝ) (z : ℂ) ↦ (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball z δ, f w := rfl

@[simp] theorem diskAverage_apply (f : ℂ → ℝ) (δ : ℝ) (z : ℂ) :
    diskAverage f δ z = (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball z δ, f w := rfl

/-- The Lebesgue volume of a complex open disk `Metric.ball c r` (`0 ≤ r`) is `π r²`. -/
theorem volume_real_ball_eq (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball c r) = Real.pi * r ^ 2 := by
  simp only [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]; exact mul_comm _ _

/-- Every complex open disk `Metric.ball c r` has finite Lebesgue measure. -/
theorem ball_volume_ne_top (c : ℂ) (r : ℝ) : volume (Metric.ball c r) ≠ ⊤ := by
  rw [Complex.volume_ball]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top

private theorem continuous_integrableOn_ball_loc {f : ℂ → ℝ} (hf : Continuous f)
    (c : ℂ) (R : ℝ) : IntegrableOn f (Metric.ball c R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
    Metric.ball_subset_closedBall

/-- Translation form of `diskAverage`: shifting the domain disk `B_δ(z)` to `B_δ(0)`. -/
theorem diskAverage_eq_integral_ball_zero (f : ℂ → ℝ) (δ : ℝ) (z : ℂ) :
    diskAverage f δ z = (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball (0 : ℂ) δ, f (z + w) := by
  rw [diskAverage_apply]; congr 1
  have h := MeasureTheory.integral_add_left_eq_self (μ := volume)
    (fun w : ℂ ↦ (Metric.ball z δ).indicator f w) z
  have hind : (fun w : ℂ ↦ (Metric.ball z δ).indicator f (z + w)) =
      (Metric.ball (0 : ℂ) δ).indicator (fun w ↦ f (z + w)) := by
    ext w; by_cases hw : w ∈ Metric.ball (0 : ℂ) δ
    · have hwz : z + w ∈ Metric.ball z δ := by simpa [Metric.mem_ball] using hw
      simp [Set.indicator_of_mem hw, Set.indicator_of_mem hwz]
    · have hwz : z + w ∉ Metric.ball z δ := by simpa [Metric.mem_ball] using hw
      simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hwz]
  rw [← integral_indicator measurableSet_ball, ← h, hind, integral_indicator measurableSet_ball]

/-- For a continuous function `f : ℂ → ℝ` and `δ > 0`, the disk average `diskAverage f δ` is
continuous on `ℂ`. -/
theorem continuous_diskAverage {f : ℂ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (diskAverage f δ) := by
  rw [show diskAverage f δ = fun z ↦ (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball (0 : ℂ) δ, f (z + w)
    from funext (diskAverage_eq_integral_ball_zero f δ)]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun z₀ ↦ ?_)
  obtain ⟨wmax, _, hwmax⟩ := (isCompact_closedBall z₀ (1 + δ)).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (by linarith)) hf.continuousOn.norm
  refine MeasureTheory.continuousAt_of_dominated (μ := volume.restrict (Metric.ball (0 : ℂ) δ))
    (F := fun z w ↦ f (z + w)) (bound := fun _ ↦ max 0 ‖f wmax‖) (x₀ := z₀)
    (Eventually.of_forall fun _ ↦
      (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    ?_ (integrableOn_const (hs := ball_volume_ne_top 0 δ))
    (Eventually.of_forall fun _ ↦ (hf.comp (continuous_id.add continuous_const)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  rw [Metric.mem_ball, dist_eq_norm] at hz hw
  have hmem : z + w ∈ Metric.closedBall z₀ (1 + δ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖z + w - z₀‖ ≤ ‖z - z₀‖ + ‖w‖ := by
      simpa [add_sub_right_comm] using norm_add_le (z - z₀) w
    linarith [sub_zero w ▸ hw]
  exact (hwmax hmem).trans (le_max_right 0 _)

/-- Disk averaging preserves the unit-circle mean value property (`HasUnitCircleMeanValue`). -/
theorem HasUnitCircleMeanValue.diskAverage {f : ℂ → ℝ} (hf : HasUnitCircleMeanValue f)
    {δ : ℝ} (hδ : 0 < δ) :
    HasUnitCircleMeanValue (Papers.arxiv_2502_17471.diskAverage f δ) := by
  rw [hasUnitCircleMeanValue_iff]; refine ⟨continuous_diskAverage hf.continuous hδ, fun z ↦ ?_⟩
  rw [Real.circleAverage_def, smul_eq_mul, diskAverage_eq_integral_ball_zero f δ z]
  have hcongr :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Papers.arxiv_2502_17471.diskAverage f δ (circleMap z 1 θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball (0 : ℂ) δ, f (circleMap z 1 θ + w) :=
    intervalIntegral.integral_congr fun θ _ ↦
      diskAverage_eq_integral_ball_zero f δ (circleMap z 1 θ)
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hint_prod :
      Integrable (Function.uncurry (fun θ (w : ℂ) ↦ f (circleMap z 1 θ + w)))
        ((volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Metric.ball (0 : ℂ) δ))) := by
    rw [Set.uIoc_of_le (by positivity), Measure.prod_restrict, ← IntegrableOn,
      ← Measure.volume_eq_prod]
    exact ((hf.continuous.comp (((continuous_circleMap z 1).comp continuous_fst).add
      continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) δ))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Metric.ball_subset_closedBall)
  rw [MeasureTheory.intervalIntegral_integral_swap hint_prod]
  have hinner : ∀ w : ℂ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z 1 θ + w)) = 2 * Real.pi * f (z + w) := by
    intro w
    simp_rw [show ∀ θ : ℝ, circleMap z 1 θ + w = circleMap (z + w) 1 θ from
      fun θ ↦ by simp [circleMap]; ring]
    have havg := hf.circleAverage_eq (z + w); rw [Real.circleAverage_def, smul_eq_mul] at havg
    rw [← havg, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_mul]
  simp_rw [hinner, MeasureTheory.integral_const_mul]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc (2 * Real.pi)⁻¹ *
        ((Real.pi * δ ^ 2)⁻¹ * (2 * Real.pi * ∫ w in Metric.ball (0 : ℂ) δ, f (z + w))) =
        ((2 * Real.pi)⁻¹ * (2 * Real.pi)) *
          ((Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball (0 : ℂ) δ, f (z + w)) := by ring
    _ = (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball (0 : ℂ) δ, f (z + w) := by
        rw [inv_mul_cancel₀ h2pi, one_mul]

/-- Disk averaging preserves nonnegativity for `0 ≤ δ`. -/
theorem diskAverage_nonneg {f : ℂ → ℝ} (hnonneg : ∀ z : ℂ, 0 ≤ f z) {δ : ℝ} (_hδ : 0 ≤ δ)
    (z : ℂ) : 0 ≤ diskAverage f δ z :=
  mul_nonneg (inv_nonneg.mpr (by positivity))
    (setIntegral_nonneg measurableSet_ball fun w _ ↦ hnonneg w)

/-- Disk averaging preserves strict positivity for continuous positive functions and `0 < δ`. -/
theorem diskAverage_pos {f : ℂ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ z : ℂ, 0 < f z) (z : ℂ) : 0 < diskAverage f δ z := by
  rw [diskAverage_apply]; refine mul_pos (inv_pos.mpr (by positivity)) ?_
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun w ↦ (hpos w).le) (continuous_integrableOn_ball_loc hf z δ)]
  have hsupp : Function.support f ∩ Metric.ball z δ = Metric.ball z δ := by
    ext w; simp [(hpos w).ne']
  rw [hsupp, Complex.volume_ball]
  exact ENNReal.mul_pos (ENNReal.pow_ne_zero (ENNReal.ofReal_pos.mpr hδ).ne' 2)
    (ENNReal.coe_ne_zero.mpr (ne_of_gt NNReal.pi_pos))

/-- The disk average of a constant function equals that constant for `0 < δ`. -/
theorem diskAverage_const (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    diskAverage (fun _ : ℂ ↦ c) δ z = c := by
  rw [diskAverage_apply, setIntegral_const, smul_eq_mul, volume_real_ball_eq z hδ.le]
  field_simp [Real.pi_ne_zero, hδ.ne']

/-- Oscillation bound on `diskAverage ϕ δ z` from a ball bound `|ϕ w - c| ≤ B` on `B_δ(z)`. -/
theorem abs_diskAverage_sub_le_of_ball {ϕ : ℂ → ℝ} (hϕ : Continuous ϕ)
    {z : ℂ} {δ c B : ℝ} (hδ0 : 0 < δ) (hbound : ∀ w ∈ Metric.ball z δ, |ϕ w - c| ≤ B) :
    |diskAverage ϕ δ z - c| ≤ B := by
  have hvol : volume.real (Metric.ball z δ) = Real.pi * δ ^ 2 := volume_real_ball_eq z hδ0.le
  rw [diskAverage_apply]; conv_lhs => rhs; rw [← diskAverage_const c hδ0 z, diskAverage_apply]
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity)),
    ← integral_sub (continuous_integrableOn_ball_loc hϕ z δ)
      (integrableOn_const (hs := ball_volume_ne_top z δ))]
  calc (Real.pi * δ ^ 2)⁻¹ * |(∫ w in Metric.ball z δ, (ϕ w - c))| ≤
        (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball z δ, |ϕ w - c| :=
      mul_le_mul_of_nonneg_left (by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w ↦ ϕ w - c))
        (inv_nonneg.mpr (by positivity))
    _ ≤ (Real.pi * δ ^ 2)⁻¹ * ∫ _ in Metric.ball z δ, B :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_on
        ((continuous_integrableOn_ball_loc (hϕ.sub continuous_const) z δ).norm)
        (integrableOn_const (hs := ball_volume_ne_top z δ)) measurableSet_ball hbound)
        (inv_nonneg.mpr (by positivity))
    _ = B := by rw [setIntegral_const, smul_eq_mul, hvol]; field_simp [Real.pi_ne_zero, hδ0.ne']

/-- Pointwise convergence `f_δ(z) → f(z)` as `δ → 0⁺` for any continuous `f : ℂ → ℝ`. -/
theorem tendsto_diskAverage_nhdsWithin_zero {f : ℂ → ℝ} (hf : Continuous f) (z : ℂ) :
    Filter.Tendsto (fun δ ↦ diskAverage f δ z) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f z)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) (ε / 2)
    (half_pos hε)
  refine ⟨η, hη, fun {δ} hδ_pos hδ_dist ↦ ?_⟩
  have hδ_lt : δ < η := by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_dist
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_diskAverage_sub_le_of_ball hf hδ_pos fun w hw ↦ ?_) (half_lt_self hε)
  rw [Metric.mem_ball] at hw
  exact le_of_lt (by simpa [Real.dist_eq] using hcont (hw.trans hδ_lt))

/-- Disk averaging commutes with complex conjugation. -/
theorem diskAverage_comp_conj (f : ℂ → ℝ) (δ : ℝ) (z : ℂ) :
    diskAverage (fun w ↦ f (starRingEnd ℂ w)) δ z = diskAverage f δ (starRingEnd ℂ z) := by
  rw [diskAverage_apply, diskAverage_apply]; congr 1
  have hpre : (Complex.conjLIE : ℂ → ℂ) ⁻¹' Metric.ball (starRingEnd ℂ z) δ = Metric.ball z δ := by
    ext w; simp [Metric.mem_ball, dist_eq_norm]
  have h := Complex.conjLIE.measurePreserving.setIntegral_preimage_emb
    Complex.conjLIE.toHomeomorph.measurableEmbedding f (Metric.ball (starRingEnd ℂ z) δ)
  rwa [hpre] at h

/-- Disk averaging commutes with multiplication by a unit complex number. -/
theorem diskAverage_comp_mul_unit (f : ℂ → ℝ) (δ : ℝ) (z : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    diskAverage (fun w ↦ f (u * w)) δ z = diskAverage f δ (u * z) := by
  rw [diskAverage_apply, diskAverage_apply]; congr 1
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun w ↦ u * w, map_add' := mul_add u,
          map_smul' := fun r w ↦ by simp [Algebra.smul_def]; ring,
          invFun := fun w ↦ u⁻¹ * w,
          left_inv := fun w ↦ by simp [inv_mul_cancel_left₀ hu_ne],
          right_inv := fun w ↦ by simp [mul_inv_cancel_left₀ hu_ne] },
      norm_map' := fun w ↦ by simp [hu] }
  have hpre : (e : ℂ → ℂ) ⁻¹' Metric.ball (u * z) δ = Metric.ball z δ := by
    ext w; simp [e, Metric.mem_ball, dist_eq_norm, ← mul_sub, hu]
  have h := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding f
    (Metric.ball (u * z) δ)
  rwa [hpre] at h

/-- Disk averaging commutes with scalar multiplication and right translation. -/
theorem diskAverage_const_mul_comp_add_right (c : ℝ) (f : ℂ → ℝ) (δ : ℝ) (z₀ z : ℂ) :
    diskAverage (fun w ↦ c * f (w + z₀)) δ z = c * diskAverage f δ (z + z₀) := by
  rw [diskAverage_eq_integral_ball_zero, diskAverage_eq_integral_ball_zero,
    MeasureTheory.integral_const_mul]
  simp_rw [show ∀ w : ℂ, f (z + w + z₀) = f (z + z₀ + w) from fun w ↦ by ring_nf]; ring

/-- Double disk averaging commutes with scalar multiplication and right translation. -/
theorem doubleDiskAverage_const_mul_comp_add_right
    (c : ℝ) (f : ℂ → ℝ) (δ : ℝ) (z₀ z : ℂ) :
    diskAverage (diskAverage (fun w ↦ c * f (w + z₀)) δ) δ z =
      c * diskAverage (diskAverage f δ) δ (z + z₀) := by
  rw [show diskAverage (fun w ↦ c * f (w + z₀)) δ = fun w ↦ c * diskAverage f δ (w + z₀) from
    funext (diskAverage_const_mul_comp_add_right c f δ z₀), diskAverage_const_mul_comp_add_right]

/-! ### Section 10: Iterated Unit-Circle Convolution Kernel (`\label{jj}`) -/

/-- The convolution kernel `A(w) = (π² ‖w‖ √(4 - ‖w‖²))⁻¹` on `0 < ‖w‖ < 2` representing the
iterated unit-circle average over `B_2(0)` (`meanvalue_c.tex` eq. `\ref{jj}`). -/
@[expose] noncomputable def iteratedCircleKernel (w : ℂ) : ℝ :=
  if 0 < ‖w‖ ∧ ‖w‖ < 2 then (Real.pi ^ 2 * ‖w‖ * Real.sqrt (4 - ‖w‖ ^ 2))⁻¹ else 0

/-- Definitional unfolding of `iteratedCircleKernel`. -/
theorem iteratedCircleKernel_def : iteratedCircleKernel = fun w : ℂ ↦
    if 0 < ‖w‖ ∧ ‖w‖ < 2 then (Real.pi ^ 2 * ‖w‖ * Real.sqrt (4 - ‖w‖ ^ 2))⁻¹ else 0 := rfl

@[simp] theorem iteratedCircleKernel_apply (w : ℂ) : iteratedCircleKernel w =
    if 0 < ‖w‖ ∧ ‖w‖ < 2 then (Real.pi ^ 2 * ‖w‖ * Real.sqrt (4 - ‖w‖ ^ 2))⁻¹ else 0 := rfl

theorem iteratedCircleKernel_apply_of_mem {w : ℂ} (h0 : 0 < ‖w‖) (h2 : ‖w‖ < 2) :
    iteratedCircleKernel w = (Real.pi ^ 2 * ‖w‖ * Real.sqrt (4 - ‖w‖ ^ 2))⁻¹ :=
  ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨h0, h2⟩)

theorem iteratedCircleKernel_nonneg (w : ℂ) : 0 ≤ iteratedCircleKernel w := by
  rw [iteratedCircleKernel_apply]; split_ifs
  · exact inv_nonneg.mpr (by positivity)
  · exact le_rfl

theorem iteratedCircleKernel_pos {w : ℂ} (h0 : 0 < ‖w‖) (h2 : ‖w‖ < 2) :
    0 < iteratedCircleKernel w := by
  rw [iteratedCircleKernel_apply_of_mem h0 h2]
  exact inv_pos.mpr (mul_pos (mul_pos (sq_pos_of_pos Real.pi_pos) h0)
    (Real.sqrt_pos.mpr (by nlinarith)))

private theorem two_cos_image_Ioo :
    (fun α : ℝ ↦ 2 * Real.cos α) '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo (0 : ℝ) 2 := by
  ext r; simp only [Set.mem_image, Set.mem_Ioo]; constructor
  · rintro ⟨α, ⟨hα0, hα2⟩, rfl⟩
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2⟩
    have hcos_lt : Real.cos α < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hα0
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hr0, hr2⟩
    exact ⟨Real.arccos (r / 2), ⟨Real.arccos_pos.mpr (by linarith),
      Real.arccos_lt_pi_div_two.mpr (by linarith)⟩,
      by rw [Real.cos_arccos (by linarith) (by linarith)]; ring⟩

private theorem two_cos_injOn_Ioo :
    Set.InjOn (fun α : ℝ ↦ 2 * Real.cos α) (Set.Ioo (0 : ℝ) (Real.pi / 2)) := fun α₁ h₁ α₂ h₂ heq ↦
  Real.injOn_cos ⟨h₁.1.le, (h₁.2.trans (half_lt_self Real.pi_pos)).le⟩
    ⟨h₂.1.le, (h₂.2.trans (half_lt_self Real.pi_pos)).le⟩ (by linarith)

private theorem two_cos_hasDerivWithinAt {α : ℝ} :
    HasDerivWithinAt (fun t : ℝ ↦ 2 * Real.cos t) (-2 * Real.sin α)
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) α := by
  convert ((Real.hasDerivAt_cos α).const_mul 2).hasDerivWithinAt using 1; ring

private theorem sqrt_four_sub_two_cos_sq {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    Real.sqrt (4 - (2 * Real.cos α) ^ 2) = 2 * Real.sin α := by
  have hsin : 0 ≤ Real.sin α :=
    (Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (half_lt_self Real.pi_pos))).le
  have hid : 4 - (2 * Real.cos α) ^ 2 = (2 * Real.sin α) ^ 2 := by
    linear_combination -4 * Real.sin_sq_add_cos_sq α
  rw [hid, Real.sqrt_sq (by positivity)]

private theorem lintegral_inv_sqrt_four_sub_sq_lt_top :
    (∫⁻ r in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal (Real.sqrt (4 - r ^ 2))⁻¹) < ⊤ := by
  rw [← two_cos_image_Ioo, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo (fun _ _ ↦ two_cos_hasDerivWithinAt) two_cos_injOn_Ioo]
  have hcongr : (∫⁻ α in Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal |-2 * Real.sin α| * ENNReal.ofReal (Real.sqrt (4 - (2 * Real.cos α) ^ 2))⁻¹) =
      ∫⁻ _ in Set.Ioo (0 : ℝ) (Real.pi / 2), (1 : ENNReal) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (half_lt_self Real.pi_pos))
    have habs : |-2 * Real.sin α| = 2 * Real.sin α := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs, sqrt_four_sub_two_cos_sq hα, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [hcongr, setLIntegral_const, one_mul, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top

private theorem integrableOn_inv_sqrt_four_sub_sq :
    IntegrableOn (fun r : ℝ ↦ (Real.sqrt (4 - r ^ 2))⁻¹) (Set.Ioo (0 : ℝ) 2) := by
  refine ⟨((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).measurable.inv
      ).aestronglyMeasurable, ?_⟩
  change (∫⁻ r in Set.Ioo (0 : ℝ) 2, ‖(Real.sqrt (4 - r ^ 2))⁻¹‖ₑ) < ⊤
  rw [setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]]
  exact lintegral_inv_sqrt_four_sub_sq_lt_top

private theorem polarCoord_symm_eq_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]

private theorem norm_circleMap_zero_of_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖circleMap (0 : ℂ) r θ‖ = r := by simp [norm_circleMap_zero, abs_of_pos hr]

private theorem circleMap_bound_of_continuous {f : ℂ → ℝ} (hf : Continuous f) (z : ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r θ : ℝ, 0 < r → r < 2 → |f (z + circleMap 0 r θ)| ≤ M := by
  obtain ⟨wmax, _, hwmax⟩ := (isCompact_closedBall z 2).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_two) hf.continuousOn.norm
  refine ⟨max 0 ‖f wmax‖, le_max_left _ _, fun r θ hr0 hr2 ↦ ?_⟩
  have hn := norm_circleMap_zero_of_pos hr0 θ; rw [← Real.norm_eq_abs]
  exact (hwmax (by simp [Metric.mem_closedBall, hn, hr2.le])).trans (le_max_right 0 _)

/-- Integrability of `w ↦ f(z + w) A(w)` on `B_2(0)` for continuous `f`. -/
theorem integrableOn_ball_two_mul_iteratedCircleKernel {f : ℂ → ℝ}
    (hf : Continuous f) (z : ℂ) :
    IntegrableOn (fun w : ℂ ↦ f (z + w) * iteratedCircleKernel w) (Metric.ball (0 : ℂ) 2) := by
  have hmeas_kern : Measurable iteratedCircleKernel :=
    Measurable.ite ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet)
      (((continuous_const.mul continuous_norm).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2)))).measurable.inv)
      measurable_const
  refine ⟨((hf.comp (continuous_const.add continuous_id)).measurable.mul hmeas_kern
    ).aestronglyMeasurable, ?_⟩
  change (∫⁻ w in Metric.ball (0 : ℂ) 2, ‖f (z + w) * iteratedCircleKernel w‖ₑ) < ⊤
  obtain ⟨M, _, hM⟩ := circleMap_bound_of_continuous hf z
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target]
  have hle_fn : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * (Metric.ball (0 : ℂ) 2).indicator
        (fun w ↦ ‖f (z + w) * iteratedCircleKernel w‖ₑ) (Complex.polarCoord.symm p) ≤
      (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal (M / Real.pi ^ 2) *
          ENNReal.ofReal (Real.sqrt (4 - q.1 ^ 2))⁻¹) p := by
    rintro ⟨r, θ⟩ ⟨hr0, hθ⟩; rw [polarCoord_symm_eq_circleMap]
    by_cases hr2 : r < 2
    · have hn := norm_circleMap_zero_of_pos hr0 θ
      have hm1 : circleMap (0 : ℂ) r θ ∈ Metric.ball (0 : ℂ) 2 := by simp [Metric.mem_ball, hn, hr2]
      have hm2 : (r, θ) ∈ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hr0, hr2⟩, hθ⟩
      rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (iteratedCircleKernel_nonneg _),
        iteratedCircleKernel_apply_of_mem (hn ▸ hr0) (hn ▸ hr2), hn,
        ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4pos : 0 < 4 - r ^ 2 := by nlinarith [hr0.le]
      calc r * (|f (z + circleMap 0 r θ)| * (Real.pi ^ 2 * r * Real.sqrt (4 - r ^ 2))⁻¹) =
            (|f (z + circleMap 0 r θ)| / Real.pi ^ 2) * (Real.sqrt (4 - r ^ 2))⁻¹ := by
              field_simp [hr0.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr h4pos).ne']
        _ ≤ (M / Real.pi ^ 2) * (Real.sqrt (4 - r ^ 2))⁻¹ := by
              have := hM r θ hr0 hr2; gcongr
    · have hn := norm_circleMap_zero_of_pos hr0 θ
      simp [Set.indicator_of_notMem (by simp [Metric.mem_ball, hn, hr2] :
        circleMap (0 : ℂ) r θ ∉ Metric.ball (0 : ℂ) 2),
        Set.indicator_of_notMem (by simp [hr2] :
        (r, θ) ∉ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi)]
  calc (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * (Metric.ball (0 : ℂ) 2).indicator
          (fun w ↦ ‖f (z + w) * iteratedCircleKernel w‖ₑ) (Complex.polarCoord.symm p)) ≤
        ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
            (fun q : ℝ × ℝ ↦ ENNReal.ofReal (M / Real.pi ^ 2) *
              ENNReal.ofReal (Real.sqrt (4 - q.1 ^ 2))⁻¹) p :=
      setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) hle_fn
    _ = (∫⁻ r in Set.Ioo (0 : ℝ) 2,
          ENNReal.ofReal (M / Real.pi ^ 2) * ENNReal.ofReal (Real.sqrt (4 - r ^ 2))⁻¹) *
        volume (Set.Ioo (-Real.pi) Real.pi) := by
      rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
        Set.inter_eq_left.mpr (Set.prod_mono Set.Ioo_subset_Ioi_self subset_rfl),
        Measure.volume_eq_prod, setLIntegral_prod]
      · simp only [setLIntegral_const]
        rw [lintegral_mul_const' _ _ (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
      · exact (measurable_const.mul (ENNReal.measurable_ofReal.comp ((Real.continuous_sqrt.comp
          (continuous_const.sub (continuous_pow 2))).measurable.inv.comp measurable_fst))
          ).aemeasurable
    _ < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Real.volume_Ioo]
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_inv_sqrt_four_sub_sq_lt_top)
        ENNReal.ofReal_lt_top

private theorem circleMap_two_cos_eq_add_exp (α θ : ℝ) :
    circleMap (0 : ℂ) (2 * Real.cos α) θ =
      Complex.exp (↑(θ + α) * Complex.I) + Complex.exp (↑(θ - α) * Complex.I) := by
  have h2cos : (↑(2 * Real.cos α) : ℂ) =
      Complex.exp (↑α * Complex.I) + Complex.exp (↑(-α) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
  simp only [circleMap, zero_add, h2cos, Complex.ofReal_add, Complex.ofReal_sub]
  rw [add_mul, sub_mul, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, sub_eq_add_neg,
    ← Complex.exp_add]; ring_nf

private theorem iterated_circle_double_integral_eq {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) (z : ℂ) :
    (∫ α in Set.Ioo (0 : ℝ) (Real.pi / 2),
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        f (z + Complex.exp (↑(θ + α) * Complex.I) + Complex.exp (↑(θ - α) * Complex.I))) =
      Real.pi ^ 2 * f z := by
  let F : ℝ → ℝ → ℝ :=
    fun t u ↦ f (z + Complex.exp (↑t * Complex.I) + Complex.exp (↑u * Complex.I))
  have hF_cont : Continuous (Function.uncurry F) :=
    hf.continuous.comp ((continuous_const.add (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))).add
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
  have hexp_2pi :
      ∀ x : ℝ, Complex.exp (↑(x + 2 * Real.pi) * Complex.I) = Complex.exp (↑x * Complex.I) := by
    intro x; rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (↑(2 * Real.pi) * Complex.I) = 1 := by
      convert Complex.exp_two_pi_mul_I using 2; push_cast; ring
    rw [h2pi, mul_one]
  have hper_t : ∀ t u : ℝ, F (t + 2 * Real.pi) u = F t u := fun t u ↦ by dsimp [F]; rw [hexp_2pi]
  have hper_u : ∀ t u : ℝ, F t (u + 2 * Real.pi) = F t u := fun t u ↦ by dsimp [F]; rw [hexp_2pi]
  let J : ℝ → ℝ := fun α ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F (θ + α) (θ - α)
  have hJ_cont : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun α θ ↦ F (θ + α) (θ - α)) (hF_cont.comp
        ((continuous_snd.add continuous_fst).prodMk (continuous_snd.sub continuous_fst)))
      0 (2 * Real.pi)
  have hper_θ : ∀ α : ℝ, Function.Periodic (fun θ ↦ F (θ + α) (θ - α)) (2 * Real.pi) := fun α θ ↦ by
    dsimp only; rw [show θ + 2 * Real.pi + α = (θ + α) + 2 * Real.pi by ring,
      show θ + 2 * Real.pi - α = (θ - α) + 2 * Real.pi by ring, hper_t, hper_u]
  have hinner_eq_J :
      ∀ α : ℝ, (∫ θ in Set.Ioo (-Real.pi) Real.pi, F (θ + α) (θ - α)) = J α := fun α ↦ by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    convert (hper_θ α).intervalIntegral_add_eq (-Real.pi) 0 using 2 <;> ring
  have hJ_neg : ∀ α : ℝ, J (-α) = J α := fun α ↦ intervalIntegral.integral_congr fun θ _ ↦ by
    dsimp [F]; congr 1; rw [(sub_eq_add_neg θ α).symm, sub_neg_eq_add θ α]; ring
  have hJ_add_pi : ∀ α : ℝ, J (α + Real.pi) = J α := fun α ↦ by
    dsimp [J]
    rw [intervalIntegral.integral_congr (g := fun θ ↦ F ((θ - Real.pi) + α) ((θ - Real.pi) - α))
      fun θ _ ↦ by dsimp only; rw [show θ + (α + Real.pi) = ((θ - Real.pi) + α) + 2 * Real.pi by
        ring, show θ - (α + Real.pi) = (θ - Real.pi) - α by ring, hper_t],
      intervalIntegral.integral_comp_sub_right (fun θ ↦ F (θ + α) (θ - α)) Real.pi]
    convert (hper_θ α).intervalIntegral_add_eq (-Real.pi) 0 using 2 <;> ring
  have hJ_per : Function.Periodic J (2 * Real.pi) := fun α ↦ by
    rw [show α + 2 * Real.pi = (α + Real.pi) + Real.pi by ring, hJ_add_pi, hJ_add_pi]
  have h4J : 4 * ∫ α in (0 : ℝ)..(Real.pi / 2), J α = ∫ α in (0 : ℝ)..(2 * Real.pi), J α := by
    have hneg_int : (∫ α in (-Real.pi / 2)..0, J α) = ∫ α in (0 : ℝ)..(Real.pi / 2), J α := by
      have h1 := intervalIntegral.integral_comp_neg J (a := (-Real.pi / 2)) (b := 0)
      simp only [neg_zero, hJ_neg] at h1; convert h1 using 2; ring
    have hhalf_int : (∫ α in (-Real.pi / 2)..(Real.pi / 2), J α) =
        2 * ∫ α in (0 : ℝ)..(Real.pi / 2), J α := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hJ_cont.intervalIntegrable _ _) (hJ_cont.intervalIntegrable _ _), hneg_int]; ring
    have hshift_int : (∫ α in (Real.pi / 2)..(3 * Real.pi / 2), J α) =
        ∫ α in (-Real.pi / 2)..(Real.pi / 2), J α := by
      have h1 : (∫ α in (-Real.pi / 2)..(Real.pi / 2), J (α + Real.pi)) =
          ∫ α in (-Real.pi / 2 + Real.pi)..(Real.pi / 2 + Real.pi), J α :=
        intervalIntegral.integral_comp_add_right J Real.pi
      simp_rw [hJ_add_pi] at h1; convert h1.symm using 2 <;> ring
    have hfull_int : (∫ α in (-Real.pi / 2)..(3 * Real.pi / 2), J α) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), J α := by
      convert hJ_per.intervalIntegral_add_eq (-Real.pi / 2) 0 using 2 <;> ring
    rw [← hfull_int, ← intervalIntegral.integral_add_adjacent_intervals
      (hJ_cont.intervalIntegrable (-Real.pi / 2) (Real.pi / 2))
      (hJ_cont.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2)), hshift_int, hhalf_int]; ring
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h_int_J : (∫ α in (0 : ℝ)..(2 * Real.pi), J α) = 4 * Real.pi ^ 2 * f z := by
    have hint_prod : ∀ {G : ℝ → ℝ → ℝ}, Continuous (Function.uncurry G) →
        Integrable (Function.uncurry G) ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := fun hG ↦ by
      rw [Measure.prod_restrict, ← IntegrableOn, ← Measure.volume_eq_prod]
      exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    dsimp [J]; simp_rw [intervalIntegral.integral_of_le h2pi_nonneg]
    rw [MeasureTheory.integral_integral_swap (f := fun α θ ↦ F (θ + α) (θ - α))
      (hint_prod (hF_cont.comp
        ((continuous_snd.add continuous_fst).prodMk (continuous_snd.sub continuous_fst))))]
    simp_rw [← intervalIntegral.integral_of_le h2pi_nonneg]
    have hsub_u : ∀ θ : ℝ, (∫ α in (0 : ℝ)..(2 * Real.pi), F (θ + α) (θ - α)) =
        ∫ u in (0 : ℝ)..(2 * Real.pi), F (2 * θ - u) u := fun θ ↦ by
      rw [intervalIntegral.integral_congr (g := fun α ↦ F (2 * θ - (θ - α)) (θ - α))
        fun α _ ↦ by dsimp only; rw [show 2 * θ - (θ - α) = θ + α by ring],
        intervalIntegral.integral_comp_sub_left (fun u ↦ F (2 * θ - u) u) θ]
      have hper : Function.Periodic (fun u ↦ F (2 * θ - u) u) (2 * Real.pi) := fun u ↦ by
        dsimp only; rw [← show 2 * θ - (u + 2 * Real.pi) + 2 * Real.pi = 2 * θ - u by ring,
          ← hper_t, hper_u]
      convert hper.intervalIntegral_add_eq (θ - 2 * Real.pi) 0 using 2 <;> ring
    simp_rw [hsub_u, intervalIntegral.integral_of_le h2pi_nonneg]
    rw [MeasureTheory.integral_integral_swap (f := fun θ u ↦ F (2 * θ - u) u) (hint_prod
      (hF_cont.comp (((continuous_const (y := (2 : ℝ))).mul continuous_fst).sub
        continuous_snd |>.prodMk continuous_snd)))]
    simp_rw [← intervalIntegral.integral_of_le h2pi_nonneg]
    have hcirc : ∀ w : ℂ, (∫ t in (0 : ℝ)..(2 * Real.pi), f (w + Complex.exp (↑t * Complex.I))) =
        2 * Real.pi * f w := fun w ↦ by
      have havg := hf.circleAverage_eq w; rw [Real.circleAverage_def, smul_eq_mul] at havg
      simp_rw [show ∀ t : ℝ, f (w + Complex.exp (↑t * Complex.I)) = f (circleMap w 1 t) from
        fun t ↦ by simp [circleMap]]
      rw [← havg, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_mul]
    have hinner_u : ∀ u : ℝ, (∫ θ in (0 : ℝ)..(2 * Real.pi), F (2 * θ - u) u) =
        2 * Real.pi * f (z + Complex.exp (↑u * Complex.I)) := fun u ↦ by
      have hg_cont : Continuous (fun θ ↦ F (2 * θ - u) u) := hF_cont.comp
        (((continuous_const.mul continuous_id).sub continuous_const).prodMk continuous_const)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 Real.pi) (hg_cont.intervalIntegrable Real.pi (2 * Real.pi))]
      have hsecond : (∫ θ in Real.pi..(2 * Real.pi), F (2 * θ - u) u) =
          ∫ θ in (0 : ℝ)..Real.pi, F (2 * θ - u) u := by
        have h1 := intervalIntegral.integral_comp_add_right (fun θ ↦ F (2 * θ - u) u) Real.pi
          (a := 0) (b := Real.pi)
        simp_rw [show ∀ θ : ℝ, F (2 * (θ + Real.pi) - u) u = F (2 * θ - u) u from fun θ ↦ by
          rw [show 2 * (θ + Real.pi) - u = (2 * θ - u) + 2 * Real.pi by ring, hper_t]] at h1
        convert h1.symm using 2 <;> ring
      have hscale : (∫ t in (0 : ℝ)..(2 * Real.pi), F (t - u) u) =
          2 * ∫ θ in (0 : ℝ)..Real.pi, F (2 * θ - u) u := by
        have h1 := intervalIntegral.integral_comp_mul_left (fun t ↦ F (t - u) u)
          (two_ne_zero : (2 : ℝ) ≠ 0) (a := 0) (b := Real.pi)
        simp only [mul_zero, smul_eq_mul] at h1; linarith
      have hshift_t : (∫ t in (0 : ℝ)..(2 * Real.pi), F (t - u) u) =
          ∫ t in (0 : ℝ)..(2 * Real.pi), F t u := by
        have hper : Function.Periodic (fun t ↦ F t u) (2 * Real.pi) := fun t ↦ hper_t t u
        rw [intervalIntegral.integral_comp_sub_right (fun t ↦ F t u) u (a := 0) (b := 2 * Real.pi)]
        convert hper.intervalIntegral_add_eq (-u) 0 using 2 <;> ring
      have hcirc_t : (∫ t in (0 : ℝ)..(2 * Real.pi), F t u) =
          2 * Real.pi * f (z + Complex.exp (↑u * Complex.I)) := by
        simpa [F, add_right_comm] using hcirc (z + Complex.exp (↑u * Complex.I))
      linarith
    simp_rw [hinner_u, intervalIntegral.integral_const_mul, hcirc z]; ring
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_congr fun α _ ↦ hinner_eq_J α]
  linarith

/-- **Iterated unit-circle integral representation** (`meanvalue_c.tex` eq. `\ref{jj}`):
for any `f : ℂ → ℝ` with the unit-circle mean value property and any `z : ℂ`,
`f(z) = ∫_{B_2(0)} f(z + w) A(w) d|w|`. -/
theorem eq_integral_ball_two_mul_iteratedCircleKernel {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) (z : ℂ) :
    f z = ∫ w in Metric.ball (0 : ℂ) 2, f (z + w) * iteratedCircleKernel w := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  have hind : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • (Metric.ball (0 : ℂ) 2).indicator (fun w ↦ f (z + w) * iteratedCircleKernel w)
        (Complex.polarCoord.symm p) =
      (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun q : ℝ × ℝ ↦
        (Real.pi ^ 2 * Real.sqrt (4 - q.1 ^ 2))⁻¹ * f (z + circleMap 0 q.1 q.2)) p := by
    rintro ⟨r, θ⟩ ⟨hr0, hθ⟩; rw [polarCoord_symm_eq_circleMap]
    by_cases hr2 : r < 2
    · have hn := norm_circleMap_zero_of_pos hr0 θ
      have hm1 : circleMap (0 : ℂ) r θ ∈ Metric.ball (0 : ℂ) 2 := by simp [Metric.mem_ball, hn, hr2]
      have hm2 : (r, θ) ∈ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hr0, hr2⟩, hθ⟩
      rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, smul_eq_mul,
        iteratedCircleKernel_apply_of_mem (hn ▸ hr0) (hn ▸ hr2), hn]
      have h4pos : 0 < 4 - r ^ 2 := by nlinarith [hr0.le]
      field_simp [hr0.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr h4pos).ne']
    · have hn := norm_circleMap_zero_of_pos hr0 θ
      simp [Set.indicator_of_notMem (by simp [Metric.mem_ball, hn, hr2] :
        circleMap (0 : ℂ) r θ ∉ Metric.ball (0 : ℂ) 2), Set.indicator_of_notMem (by simp [hr2] :
        (r, θ) ∉ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi)]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hind,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_right.mpr (Set.prod_mono Set.Ioo_subset_Ioi_self subset_rfl)]
  have hint_prod : IntegrableOn (fun q : ℝ × ℝ ↦
      (Real.pi ^ 2 * Real.sqrt (4 - q.1 ^ 2))⁻¹ * f (z + circleMap 0 q.1 q.2))
      (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    obtain ⟨M, _, hM⟩ := circleMap_bound_of_continuous hf.continuous z
    have hdom : IntegrableOn (fun q : ℝ × ℝ ↦ (M / Real.pi ^ 2) * (Real.sqrt (4 - q.1 ^ 2))⁻¹)
        (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa [mul_one] using (integrableOn_inv_sqrt_four_sub_sq.const_mul (M / Real.pi ^ 2)).mul_prod
        (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) :
          IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi))
    have hcm_cont : Continuous (fun q : ℝ × ℝ ↦ circleMap (0 : ℂ) q.1 q.2) := by
      rw [show (fun q : ℝ × ℝ ↦ circleMap (0 : ℂ) q.1 q.2) =
        fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (↑q.2 * Complex.I) by ext q; simp [circleMap]]
      exact (Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    refine hdom.mono' (((continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_fst.pow 2)))).measurable.inv).mul
      (hf.continuous.comp (continuous_const.add hcm_cont)).measurable).aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine Eventually.of_forall fun ⟨r, θ⟩ ⟨⟨hr0, hr2⟩, _⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity)),
      show (Real.pi ^ 2 * Real.sqrt (4 - r ^ 2))⁻¹ * |f (z + circleMap 0 r θ)| =
        (|f (z + circleMap 0 r θ)| / Real.pi ^ 2) * (Real.sqrt (4 - r ^ 2))⁻¹ by
        rw [mul_inv, div_eq_mul_inv]; ring]
    have := hM r θ hr0 hr2; gcongr
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]; dsimp only
  rw [setIntegral_congr_fun measurableSet_Ioo (fun r _ ↦ MeasureTheory.integral_const_mul _ _),
    ← two_cos_image_Ioo, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo (fun _ _ ↦ two_cos_hasDerivWithinAt) two_cos_injOn_Ioo]
  have hcongr_α : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      |-2 * Real.sin α| • ((Real.pi ^ 2 * Real.sqrt (4 - (2 * Real.cos α) ^ 2))⁻¹ *
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, f (z + circleMap 0 (2 * Real.cos α) θ)) =
      (Real.pi ^ 2)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        f (z + Complex.exp (↑(θ + α) * Complex.I) + Complex.exp (↑(θ - α) * Complex.I)) := by
    intro α hα
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (half_lt_self Real.pi_pos))
    have habs : |-2 * Real.sin α| = 2 * Real.sin α := by rw [abs_of_nonpos (by linarith)]; ring
    have hinner_α : (∫ θ in Set.Ioo (-Real.pi) Real.pi, f (z + circleMap 0 (2 * Real.cos α) θ)) =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          f (z + Complex.exp (↑(θ + α) * Complex.I) + Complex.exp (↑(θ - α) * Complex.I)) :=
      setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
        rw [circleMap_two_cos_eq_add_exp, add_assoc]
    rw [smul_eq_mul, habs, sqrt_four_sub_two_cos_sq hα, hinner_α, ← mul_assoc, mul_inv,
      mul_comm (Real.pi ^ 2)⁻¹ _, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr_α, MeasureTheory.integral_const_mul,
    iterated_circle_double_integral_eq hf z]
  field_simp [Real.pi_ne_zero]

private theorem inv_two_pi_sq_le_iteratedCircleKernel {w : ℂ}
    (hw1 : 1 / 2 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 3 / 2) :
    (2 * Real.pi ^ 2)⁻¹ ≤ iteratedCircleKernel w := by
  have h0 : 0 < ‖w‖ := by linarith
  rw [iteratedCircleKernel_apply_of_mem h0 (by linarith)]
  have hden_pos : 0 < Real.pi ^ 2 * ‖w‖ * Real.sqrt (4 - ‖w‖ ^ 2) :=
    mul_pos (mul_pos (sq_pos_of_pos Real.pi_pos) h0) (Real.sqrt_pos.mpr (by nlinarith))
  have hsq : (‖w‖ * Real.sqrt (4 - ‖w‖ ^ 2)) ^ 2 ≤ 2 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith)]; nlinarith [sq_nonneg (‖w‖ ^ 2 - 2)]
  have hprod_le : ‖w‖ * Real.sqrt (4 - ‖w‖ ^ 2) ≤ 2 := by
    nlinarith [mul_nonneg h0.le (Real.sqrt_nonneg (4 - ‖w‖ ^ 2))]
  exact (inv_le_inv₀ (by positivity) hden_pos).mpr (by nlinarith [sq_nonneg Real.pi])

/-- Uniform positive lower bound on `iteratedCircleKernel` over the closed annulus
`1 / 2 ≤ ‖w‖ ≤ 3 / 2` (`meanvalue_c.tex` lines 842–844). -/
theorem exists_pos_le_iteratedCircleKernel_annulus :
    ∃ a : ℝ, 0 < a ∧ ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 3 / 2 → a ≤ iteratedCircleKernel w :=
  ⟨(2 * Real.pi ^ 2)⁻¹, inv_pos.mpr (by positivity), fun _ hw1 hw2 ↦
    inv_two_pi_sq_le_iteratedCircleKernel hw1 hw2⟩

/-! ### Section 10: Harnack and Lipschitz Bounds on `diskAverage` (lines 842–872) -/

/-- Unit-shift Harnack bound on `diskAverage f δ` for `0 < δ ≤ 1 / 4` (`meanvalue_c.tex` lines
845–849): `f_δ(z + θ) ≤ ((2 π²)⁻¹ π δ²)⁻¹ f_δ(z)` whenever `‖θ‖ = 1`. -/
theorem diskAverage_shift_unit_le {f : ℂ → ℝ} (hf : HasUnitCircleMeanValue f)
    (hpos : ∀ z : ℂ, 0 < f z) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (z θ : ℂ) (hθ : ‖θ‖ = 1) :
    diskAverage f δ (z + θ) ≤ ((2 * Real.pi ^ 2)⁻¹ * Real.pi * δ ^ 2)⁻¹ * diskAverage f δ z := by
  let a : ℝ := (2 * Real.pi ^ 2)⁻¹
  have hpt : ∀ z' ∈ Metric.ball z δ, a * ∫ u in Metric.ball (z + θ) δ, f u ≤ f z' := by
    intro z' hz'; rw [Metric.mem_ball, dist_eq_norm] at hz'
    have hzz' : ‖z - z'‖ < δ := by rwa [norm_sub_rev]
    have hsub_ball : Metric.ball (z + θ - z') δ ⊆ Metric.ball (0 : ℂ) 2 := fun w hw ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hw; rw [Metric.mem_ball, dist_zero_right]
      have := norm_add_le (w - (z + θ - z') + θ) (z - z')
      have := norm_add_le (w - (z + θ - z')) θ
      rw [show w - (z + θ - z') + θ + (z - z') = w by ring] at *; linarith
    have hmp : MeasurePreserving (fun u : ℂ ↦ u + -z') volume volume :=
      measurePreserving_add_right volume (-z')
    have hemp : MeasurableEmbedding (fun u : ℂ ↦ u + -z') := measurableEmbedding_addRight (-z')
    have hpre : (fun u : ℂ ↦ u + -z') ⁻¹' Metric.ball (z + θ - z') δ = Metric.ball (z + θ) δ := by
      ext u; simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
    have hint_u : IntegrableOn (fun u : ℂ ↦ f u * iteratedCircleKernel (u - z'))
        (Metric.ball (z + θ) δ) := by
      have h := (hmp.integrableOn_comp_preimage hemp).mpr
        ((integrableOn_ball_two_mul_iteratedCircleKernel hf.continuous z').mono_set hsub_ball)
      rw [hpre] at h; simpa [Function.comp_def, add_add_sub_cancel, sub_eq_add_neg] using h
    have hshift_int : (∫ u in Metric.ball (z + θ) δ, f u * iteratedCircleKernel (u - z')) =
        ∫ w in Metric.ball (z + θ - z') δ, f (z' + w) * iteratedCircleKernel w := by
      have h := hmp.setIntegral_preimage_emb hemp
        (fun w : ℂ ↦ f (z' + w) * iteratedCircleKernel w) (Metric.ball (z + θ - z') δ)
      rw [hpre] at h; simpa [add_add_sub_cancel, sub_eq_add_neg] using h
    calc a * ∫ u in Metric.ball (z + θ) δ, f u = ∫ u in Metric.ball (z + θ) δ, a * f u :=
          (MeasureTheory.integral_const_mul a _).symm
      _ ≤ ∫ u in Metric.ball (z + θ) δ, f u * iteratedCircleKernel (u - z') := by
          refine setIntegral_mono_on
            ((continuous_integrableOn_ball_loc hf.continuous (z + θ) δ).const_mul a)
            hint_u measurableSet_ball fun u hu ↦ ?_
          rw [Metric.mem_ball, dist_eq_norm] at hu
          have hup : ‖u - z'‖ ≤ 3 / 2 := by
            have := norm_add_le (u - (z + θ) + θ) (z - z')
            have := norm_add_le (u - (z + θ)) θ
            rw [show u - (z + θ) + θ + (z - z') = u - z' by ring] at *; linarith
          have hlow : 1 / 2 ≤ ‖u - z'‖ := by
            have := norm_sub_le (u - z' - (u - (z + θ))) (z - z')
            have := norm_sub_le (u - z') (u - (z + θ))
            rw [show u - z' - (u - (z + θ)) - (z - z') = θ by ring] at *; linarith
          nlinarith [inv_two_pi_sq_le_iteratedCircleKernel hlow hup, hpos u]
      _ = ∫ w in Metric.ball (z + θ - z') δ, f (z' + w) * iteratedCircleKernel w := hshift_int
      _ ≤ ∫ w in Metric.ball (0 : ℂ) 2, f (z' + w) * iteratedCircleKernel w :=
          MeasureTheory.setIntegral_mono_set
            (integrableOn_ball_two_mul_iteratedCircleKernel hf.continuous z')
            (Eventually.of_forall fun w ↦ mul_nonneg (hpos _).le (iteratedCircleKernel_nonneg w))
            (Eventually.of_forall hsub_ball)
      _ = f z' := (eq_integral_ball_two_mul_iteratedCircleKernel hf z').symm
  have hint_avg : (Real.pi * δ ^ 2) * (a * ∫ u in Metric.ball (z + θ) δ, f u) ≤
      ∫ z' in Metric.ball z δ, f z' := by
    rw [← show (∫ _ in Metric.ball z δ, a * ∫ u in Metric.ball (z + θ) δ, f u) =
      (Real.pi * δ ^ 2) * (a * ∫ u in Metric.ball (z + θ) δ, f u) by
      rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq z hδ0.le]]
    exact setIntegral_mono_on (integrableOn_const (hs := ball_volume_ne_top z δ))
      (continuous_integrableOn_ball_loc hf.continuous z δ) measurableSet_ball hpt
  rw [diskAverage_apply, diskAverage_apply]
  have hden_pos : 0 < a * Real.pi * δ ^ 2 := by positivity
  rw [← mul_le_mul_iff_of_pos_left hden_pos]
  calc (a * Real.pi * δ ^ 2) * ((Real.pi * δ ^ 2)⁻¹ * ∫ u in Metric.ball (z + θ) δ, f u) =
        (Real.pi * δ ^ 2)⁻¹ * ((Real.pi * δ ^ 2) * (a * ∫ u in Metric.ball (z + θ) δ, f u)) := by
          ring
    _ ≤ (Real.pi * δ ^ 2)⁻¹ * ∫ z' in Metric.ball z δ, f z' :=
          mul_le_mul_of_nonneg_left hint_avg (inv_nonneg.mpr (by positivity))
    _ = (a * Real.pi * δ ^ 2) *
          (((2 * Real.pi ^ 2)⁻¹ * Real.pi * δ ^ 2)⁻¹ *
            ((Real.pi * δ ^ 2)⁻¹ * ∫ z' in Metric.ball z δ, f z')) := by
          dsimp [a]; rw [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul]

private theorem norm_cos_add_sin_I_eq_one (α : ℝ) :
    ‖(↑(Real.cos α) + ↑(Real.sin α) * Complex.I : ℂ)‖ = 1 := by
  rw [show (↑(Real.cos α) + ↑(Real.sin α) * Complex.I : ℂ) = Complex.exp (↑α * Complex.I) by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin], Complex.norm_exp_ofReal_mul_I]

/-- Every complex number `w` with `‖w‖ ≤ 2` is the sum of two unit complex numbers. -/
theorem exists_unit_vectors_add_eq_of_norm_le_two {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ∃ u₁ u₂ : ℂ, ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ u₁ + u₂ = w := by
  set d := ‖w‖
  by_cases hd0 : d = 0
  · refine ⟨1, -1, by simp, by simp, ?_⟩; simp [norm_eq_zero.mp hd0]
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    let u : ℂ := w / (d : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, div_self hd_pos.ne']
    let α : ℝ := Real.arccos (d / 2)
    have hcos : Real.cos α = d / 2 := Real.cos_arccos (by linarith) (by linarith)
    let e₁ : ℂ := ↑(Real.cos α) + ↑(Real.sin α) * Complex.I
    let e₂ : ℂ := ↑(Real.cos α) - ↑(Real.sin α) * Complex.I
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [show e₂ = ↑(Real.cos (-α)) + ↑(Real.sin (-α)) * Complex.I by
        simp [e₂, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]]
      exact norm_cos_add_sin_I_eq_one (-α)
    refine ⟨u * e₁, u * e₂, by simp [e₁, hu_norm], by simp [hu_norm, he₂_norm], ?_⟩
    have h2cos : e₁ + e₂ = (d : ℂ) := by
      calc e₁ + e₂ = (2 : ℂ) * ↑(Real.cos α) := by dsimp [e₁, e₂]; ring
        _ = (d : ℂ) := by rw [hcos, Complex.ofReal_div]; push_cast; field_simp
    calc u * e₁ + u * e₂ = u * (e₁ + e₂) := by ring
      _ = w := by rw [h2cos]; exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd_pos.ne')

/-- Radial induction by steps of norm at most `2`. -/
theorem radial_induction_step_two {P : ℕ → ℂ → Prop}
    (h0 : ∀ z : ℂ, ‖z‖ = 0 → P 0 z) (hmono : ∀ n : ℕ, ∀ z : ℂ, P n z → P (n + 1) z)
    (hstep : ∀ n : ℕ, ∀ w₁ w₂ : ℂ, P n w₁ → ‖w₂‖ ≤ 2 → P (n + 1) (w₁ + w₂)) :
    ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ 2 * (n : ℝ) → P n w := by
  intro n; induction n with
  | zero =>
    intro z hz; simp only [Nat.cast_zero, mul_zero] at hz
    exact h0 z (le_antisymm hz (norm_nonneg _))
  | succ n ih =>
    intro z hz
    by_cases hle2 : ‖z‖ ≤ 2 * (n : ℝ)
    · exact hmono n z (ih z hle2)
    · push Not at hle2; have hpos_z : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hle2
      let t : ℝ := (2 * (n : ℝ)) / ‖z‖
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := (div_le_one hpos_z).mpr hle2.le
      let w₁ : ℂ := (t : ℂ) * z
      let w₂ : ℂ := ((1 - t : ℝ) : ℂ) * z
      have hw₁_norm : ‖w₁‖ = 2 * (n : ℝ) := by
        dsimp [w₁]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
          div_mul_cancel₀ _ hpos_z.ne']
      have hw₂_norm : ‖w₂‖ ≤ 2 := by
        dsimp [w₂]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
          sub_mul, one_mul, div_mul_cancel₀ _ hpos_z.ne']; push_cast at hz; linarith
      rw [show z = w₁ + w₂ by dsimp [w₁, w₂]; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring]
      exact hstep n w₁ w₂ (ih w₁ hw₁_norm.le) hw₂_norm

/-- Unindexed radial induction by steps of norm at most `2`. -/
theorem radial_induction_step_two_const {P : ℂ → Prop} (h0 : P 0)
    (hstep : ∀ w₁ w₂ : ℂ, P w₁ → ‖w₂‖ ≤ 2 → P (w₁ + w₂)) (w : ℂ) : P w :=
  radial_induction_step_two (P := fun _ z ↦ P z)
    (fun z hz ↦ by rwa [norm_eq_zero.mp hz]) (fun _ _ h ↦ h) (fun _ ↦ hstep)
    ⌈‖w‖ / 2⌉₊ w (by have := Nat.le_ceil (‖w‖ / 2); linarith)

/-- Upper Harnack constant `A_R` on disks of radius `R` for `diskAverage f δ`. -/
@[expose] noncomputable def harnackUpperBound (δ R : ℝ) : ℝ :=
  ((((2 * Real.pi ^ 2)⁻¹ * Real.pi * δ ^ 2)⁻¹) ^ 2) ^ ⌈max R 0 / 2⌉₊

/-- Lower Harnack constant `a_R = A_R⁻¹` on disks of radius `R` for `diskAverage f δ`. -/
@[expose] noncomputable def harnackLowerBound (δ R : ℝ) : ℝ := (harnackUpperBound δ R)⁻¹

/-- Definitional unfolding of `harnackUpperBound`. -/
theorem harnackUpperBound_def : harnackUpperBound =
    fun δ R : ℝ ↦ ((((2 * Real.pi ^ 2)⁻¹ * Real.pi * δ ^ 2)⁻¹) ^ 2) ^ ⌈max R 0 / 2⌉₊ := rfl

/-- Definitional unfolding of `harnackLowerBound`. -/
theorem harnackLowerBound_def :
    harnackLowerBound = fun δ R : ℝ ↦ (harnackUpperBound δ R)⁻¹ := rfl

/-- Base factor inequality `1 ≤ C₁²` for the Harnack constant when `0 < δ ≤ 1 / 4`. -/
theorem one_le_harnack_base {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    1 ≤ (((2 * Real.pi ^ 2)⁻¹ * Real.pi * δ ^ 2)⁻¹) ^ 2 := by
  have hden_pos : 0 < (2 * Real.pi ^ 2)⁻¹ * Real.pi * δ ^ 2 := by positivity
  have hden_le : (2 * Real.pi ^ 2)⁻¹ * Real.pi * δ ^ 2 ≤ 1 := by
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi; have hd2 : δ ^ 2 ≤ 1 := by nlinarith
    have hinv_le : (2 * Real.pi ^ 2)⁻¹ * Real.pi ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_one (by positivity)]; nlinarith
    nlinarith
  exact one_le_pow₀ ((one_le_inv₀ hden_pos).mpr hden_le)

/-- **Uniform Harnack bounds on `ℱ_δ`** (`meanvalue_c.tex` lines 851–856): for `0 < δ ≤ 1 / 4` and
`0 ≤ R`, there exist constants `0 < a_R ≤ A_R` depending only on `δ` and `R` such that
`a_R * f_δ(z) ≤ f_δ(z + w) ≤ A_R * f_δ(z)` whenever `‖w‖ ≤ R`. -/
theorem harnack_diskAverage {δ R : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (_hR : 0 ≤ R) :
    0 < harnackLowerBound δ R ∧
      harnackLowerBound δ R ≤ harnackUpperBound δ R ∧
      ∀ {f : ℂ → ℝ}, HasUnitCircleMeanValue f → (∀ z : ℂ, 0 < f z) →
        ∀ z w : ℂ, ‖w‖ ≤ R →
          harnackLowerBound δ R * diskAverage f δ z ≤ diskAverage f δ (z + w) ∧
            diskAverage f δ (z + w) ≤ harnackUpperBound δ R * diskAverage f δ z := by
  let C₁ : ℝ := ((2 * Real.pi ^ 2)⁻¹ * Real.pi * δ ^ 2)⁻¹
  have hbase : 1 ≤ C₁ ^ 2 := one_le_harnack_base hδ0 hδ4
  have hU_ge_one : 1 ≤ harnackUpperBound δ R := one_le_pow₀ hbase
  have hU_pos : 0 < harnackUpperBound δ R := lt_of_lt_of_le zero_lt_one hU_ge_one
  have hL_pos : 0 < harnackLowerBound δ R := inv_pos.mpr hU_pos
  refine ⟨hL_pos, (inv_le_one_of_one_le₀ hU_ge_one).trans hU_ge_one, fun {f} hf hpos ↦ ?_⟩
  have hstep2 : ∀ z w : ℂ, ‖w‖ ≤ 2 → diskAverage f δ (z + w) ≤ C₁ ^ 2 * diskAverage f δ z := by
    intro z w hw; obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ := exists_unit_vectors_add_eq_of_norm_le_two hw
    rw [← add_assoc]
    calc diskAverage f δ (z + u₁ + u₂) ≤ C₁ * diskAverage f δ (z + u₁) :=
          diskAverage_shift_unit_le hf hpos hδ0 hδ4 (z + u₁) u₂ hu₂
      _ ≤ C₁ * (C₁ * diskAverage f δ z) :=
          mul_le_mul_of_nonneg_left (diskAverage_shift_unit_le hf hpos hδ0 hδ4 z u₁ hu₁)
            (by positivity)
      _ = C₁ ^ 2 * diskAverage f δ z := by ring
  have hupper : ∀ z w : ℂ, ‖w‖ ≤ R →
      diskAverage f δ (z + w) ≤ harnackUpperBound δ R * diskAverage f δ z := fun z w hw ↦
    radial_induction_step_two
      (P := fun n u ↦ diskAverage f δ (z + u) ≤ (C₁ ^ 2) ^ n * diskAverage f δ z)
      (fun u hu ↦ by simp [norm_eq_zero.mp hu])
      (fun n u ih ↦ ih.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hbase (Nat.le_succ n)) (diskAverage_pos hf.continuous hδ0 hpos z).le))
      (fun n w₁ w₂ ih hw₂ ↦ by
        rw [← add_assoc]
        calc diskAverage f δ (z + w₁ + w₂) ≤ C₁ ^ 2 * diskAverage f δ (z + w₁) :=
              hstep2 (z + w₁) w₂ hw₂
          _ ≤ C₁ ^ 2 * ((C₁ ^ 2) ^ n * diskAverage f δ z) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (C₁ ^ 2) ^ (n + 1) * diskAverage f δ z := by ring)
      ⌈max R 0 / 2⌉₊ w (by have := Nat.le_ceil (max R 0 / 2); have := le_max_left R 0; linarith)
  refine fun z w hw ↦ ⟨?_, hupper z w hw⟩
  have hback := hupper (z + w) (-w) (by simpa [norm_neg] using hw)
  rw [add_neg_cancel_right] at hback
  calc harnackLowerBound δ R * diskAverage f δ z ≤
        harnackLowerBound δ R * (harnackUpperBound δ R * diskAverage f δ (z + w)) :=
      mul_le_mul_of_nonneg_left hback hL_pos.le
    _ = diskAverage f δ (z + w) := by
      dsimp [harnackLowerBound]; rw [← mul_assoc, inv_mul_cancel₀ hU_pos.ne', one_mul]

private theorem volume_ball_diff_le_local {P Q : ℂ} {r : ℝ} (hr : ‖P - Q‖ < r) :
    volume.real (Metric.ball P r \ Metric.ball Q r) ≤ 2 * Real.pi * r * ‖P - Q‖ := by
  set d := ‖P - Q‖; have hd0 : 0 ≤ d := norm_nonneg _
  have hsub : Metric.ball P r \ Metric.ball Q r ⊆ Metric.ball P r \ Metric.ball P (r - d) := by
    rintro z ⟨hzP, hzQ⟩; refine ⟨hzP, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hzP hzQ ⊢; push Not at hzQ ⊢
    linarith [show ‖z - Q‖ ≤ ‖z - P‖ + ‖P - Q‖ by
      simpa [sub_add_sub_cancel] using norm_add_le (z - P) (P - Q)]
  have hsub_fin : volume (Metric.ball P r \ Metric.ball P (r - d)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ball_volume_ne_top P r) (measure_mono Set.sdiff_subset)
  calc volume.real (Metric.ball P r \ Metric.ball Q r) ≤
        volume.real (Metric.ball P r \ Metric.ball P (r - d)) := measureReal_mono hsub hsub_fin
    _ = volume.real (Metric.ball P r) - volume.real (Metric.ball P (r - d)) :=
      measureReal_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball
        (ball_volume_ne_top P r)
    _ = Real.pi * (2 * r * d - d ^ 2) := by
      rw [volume_real_ball_eq P (by linarith), volume_real_ball_eq P (by linarith)]; ring
    _ ≤ 2 * Real.pi * r * d := by nlinarith [Real.pi_pos, sq_nonneg d]

/-- Uniform Lipschitz bound on `diskAverage g δ` over `Metric.closedBall 0 R` when `0 ≤ g` is
continuous and bounded by `M` on `Metric.closedBall 0 (R + δ)`. -/
theorem lipschitz_diskAverage_on_closedBall {g : ℂ → ℝ} (hg : Continuous g)
    (hnonneg : ∀ w : ℂ, 0 ≤ g w) {δ R M : ℝ} (hδ : 0 < δ) (_hR : 0 ≤ R) (hM : 0 ≤ M)
    (hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (R + δ), g w ≤ M)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) R) :
    |diskAverage g δ z₁ - diskAverage g δ z₂| ≤ (4 * M / δ) * ‖z₁ - z₂‖ := by
  have hmem_cb : ∀ {C w : ℂ}, C ∈ Metric.closedBall (0 : ℂ) R → w ∈ Metric.ball C δ →
      w ∈ Metric.closedBall (0 : ℂ) (R + δ) := fun {C w} hC hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hC ⊢; rw [Metric.mem_ball, dist_eq_norm] at hw
    linarith [show ‖w‖ ≤ ‖w - C‖ + ‖C‖ by simpa [sub_add_cancel] using norm_add_le (w - C) C]
  have hle_M : ∀ z ∈ Metric.closedBall (0 : ℂ) R, diskAverage g δ z ≤ M := fun z hz ↦ by
    rw [diskAverage_apply]
    have hint : (∫ w in Metric.ball z δ, g w) ≤ M * (Real.pi * δ ^ 2) := by
      calc (∫ w in Metric.ball z δ, g w) ≤ ∫ _ in Metric.ball z δ, M :=
            setIntegral_mono_on (continuous_integrableOn_ball_loc hg z δ)
              (integrableOn_const (hs := ball_volume_ne_top z δ)) measurableSet_ball
              fun w hw ↦ hbound w (hmem_cb hz hw)
        _ = M * (Real.pi * δ ^ 2) := by
            rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq z hδ.le, mul_comm]
    calc (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball z δ, g w ≤
          (Real.pi * δ ^ 2)⁻¹ * (M * (Real.pi * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (by positivity))
      _ = M := by field_simp [Real.pi_ne_zero, hδ.ne']
  by_cases hdist : δ ≤ ‖z₁ - z₂‖
  · have habs : |diskAverage g δ z₁ - diskAverage g δ z₂| ≤ 2 * M := by
      rw [abs_le]; constructor <;>
        linarith [diskAverage_nonneg hnonneg hδ.le z₁, diskAverage_nonneg hnonneg hδ.le z₂,
          hle_M z₁ hz₁, hle_M z₂ hz₂]
    exact habs.trans (by rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith)
  · push Not at hdist
    rw [diskAverage_apply, diskAverage_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hsplit : ∀ C₁ C₂ : ℂ, (∫ w in Metric.ball C₁ δ, g w) =
        (∫ w in Metric.ball C₁ δ ∩ Metric.ball C₂ δ, g w) +
          ∫ w in Metric.ball C₁ δ \ Metric.ball C₂ δ, g w := fun C₁ C₂ ↦ by
      rw [← setIntegral_union disjoint_inf_sdiff (measurableSet_ball.diff measurableSet_ball)
        ((continuous_integrableOn_ball_loc hg C₁ δ).mono_set Set.inter_subset_left)
        ((continuous_integrableOn_ball_loc hg C₁ δ).mono_set Set.sdiff_subset),
        Set.inter_union_sdiff]
    have hsdiff : ∀ C₁ C₂ : ℂ, C₁ ∈ Metric.closedBall (0 : ℂ) R → ‖C₁ - C₂‖ < δ →
        |(∫ w in Metric.ball C₁ δ \ Metric.ball C₂ δ, g w)| ≤
          2 * Real.pi * δ * M * ‖C₁ - C₂‖ := fun C₁ C₂ hC₁ hlt ↦ by
      have hfin : volume (Metric.ball C₁ δ \ Metric.ball C₂ δ) ≠ ⊤ :=
        ne_top_of_le_ne_top (ball_volume_ne_top C₁ δ) (measure_mono Set.sdiff_subset)
      have hint_le : (∫ w in Metric.ball C₁ δ \ Metric.ball C₂ δ, |g w|) ≤
          ∫ _ in Metric.ball C₁ δ \ Metric.ball C₂ δ, M :=
        setIntegral_mono_on
          ((continuous_integrableOn_ball_loc hg.norm C₁ δ).mono_set Set.sdiff_subset)
          (integrableOn_const (hs := hfin)) (measurableSet_ball.diff measurableSet_ball)
          fun w hw ↦ by rw [abs_of_nonneg (hnonneg w)]; exact hbound w (hmem_cb hC₁ hw.1)
      calc |(∫ w in Metric.ball C₁ δ \ Metric.ball C₂ δ, g w)| ≤
            ∫ w in Metric.ball C₁ δ \ Metric.ball C₂ δ, |g w| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
        _ ≤ ∫ _ in Metric.ball C₁ δ \ Metric.ball C₂ δ, M := hint_le
        _ = M * volume.real (Metric.ball C₁ δ \ Metric.ball C₂ δ) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ M * (2 * Real.pi * δ * ‖C₁ - C₂‖) :=
              mul_le_mul_of_nonneg_left (volume_ball_diff_le_local hlt) hM
        _ = 2 * Real.pi * δ * M * ‖C₁ - C₂‖ := by ring
    have hdiff : (∫ w in Metric.ball z₁ δ, g w) - (∫ w in Metric.ball z₂ δ, g w) =
        (∫ w in Metric.ball z₁ δ \ Metric.ball z₂ δ, g w) -
          ∫ w in Metric.ball z₂ δ \ Metric.ball z₁ δ, g w := by
      rw [hsplit z₁ z₂, hsplit z₂ z₁, Set.inter_comm (Metric.ball z₂ δ)]; ring
    have habs_sub : |(∫ w in Metric.ball z₁ δ, g w) - (∫ w in Metric.ball z₂ δ, g w)| ≤
        4 * Real.pi * δ * M * ‖z₁ - z₂‖ := by
      rw [hdiff]
      have h2 : |(∫ w in Metric.ball z₂ δ \ Metric.ball z₁ δ, g w)| ≤
          2 * Real.pi * δ * M * ‖z₁ - z₂‖ := by
        simpa [norm_sub_rev] using hsdiff z₂ z₁ hz₂ (by rwa [norm_sub_rev])
      linarith [hsdiff z₁ z₂ hz₁ hdist, abs_sub (∫ w in Metric.ball z₁ δ \ Metric.ball z₂ δ, g w)
        (∫ w in Metric.ball z₂ δ \ Metric.ball z₁ δ, g w)]
    calc (Real.pi * δ ^ 2)⁻¹ * |(∫ w in Metric.ball z₁ δ, g w) - (∫ w in Metric.ball z₂ δ, g w)| ≤
          (Real.pi * δ ^ 2)⁻¹ * (4 * Real.pi * δ * M * ‖z₁ - z₂‖) :=
        mul_le_mul_of_nonneg_left habs_sub (inv_nonneg.mpr (by positivity))
      _ = (4 * M / δ) * ‖z₁ - z₂‖ := by field_simp [Real.pi_ne_zero, hδ.ne']

end Papers.arxiv_2502_17471
