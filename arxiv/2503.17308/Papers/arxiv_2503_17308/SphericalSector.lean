module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Sun, Mathieu Roget, Giuseppe Di
   Molfetta, Hachem Kadri, "On Quantum Perceptron Learning via Quantum Search",
   arXiv:2503.17308, https://arxiv.org/abs/2503.17308, DOI:
   https://doi.org/10.1007/s42484-026-00406-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2503_17308.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Hyperspherical Sector Measure and Lemma 2

Gaussian cone-measure isotropy and the exact regularized incomplete beta probability for
hyperspherical sectors (`main.tex:118-130`) in *On Quantum Perceptron
Learning via Quantum Search* (`arXiv:2503.17308`).

## Main results

* `Papers.arxiv_2503_17308.angle_le_angle_add_angle`: spherical triangle inequality for
  unoriented angles in a real inner product space.
* `Papers.arxiv_2503_17308.stdGaussian_cone_eq_volume_ratio`: exact equality between the
  standard Gaussian probability of a measurable positive cone and its unit-ball volume ratio
  (`main.tex:123, 167`).
* `Papers.arxiv_2503_17308.lemma_2`, `Papers.arxiv_2503_17308.lemma_2_volume`,
  `Papers.arxiv_2503_17308.lemma_2_zero`, and `Papers.arxiv_2503_17308.lemma_2_one`: Lemma 2
  and its boundary validations (`main.tex:118-130`).
-/

public section

namespace Papers.arxiv_2503_17308

open scoped RealInnerProductSpace ENNReal
open MeasureTheory ProbabilityTheory

/-! ### Spherical triangle inequality -/

/-- The spherical triangle inequality for unoriented angles in a real inner product space:
for any nonzero `u`, `∡(w, v) ≤ ∡(w, u) + ∡(u, v)`. -/
theorem angle_le_angle_add_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) {u : E} (hu : u ≠ 0) (v : E) :
    InnerProductGeometry.angle w v ≤
      InnerProductGeometry.angle w u + InnerProductGeometry.angle u v := by
  by_cases hw : w = 0
  · subst hw
    rw [InnerProductGeometry.angle_zero_left, InnerProductGeometry.angle_zero_left]
    linarith [InnerProductGeometry.angle_nonneg u v]
  by_cases hv : v = 0
  · subst hv
    rw [InnerProductGeometry.angle_zero_right, InnerProductGeometry.angle_zero_right]
    linarith [InnerProductGeometry.angle_nonneg w u]
  set α := InnerProductGeometry.angle w u
  set β := InnerProductGeometry.angle u v
  by_cases hpi : Real.pi ≤ α + β
  · exact (InnerProductGeometry.angle_le_pi w v).trans hpi
  push Not at hpi
  have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg w u
  have hβ0 : 0 ≤ β := InnerProductGeometry.angle_nonneg u v
  have hαβ_mem : α + β ∈ Set.Icc 0 Real.pi := ⟨add_nonneg hα0 hβ0, hpi.le⟩
  have hwv_mem : InnerProductGeometry.angle w v ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg w v, InnerProductGeometry.angle_le_pi w v⟩
  rw [← Real.strictAntiOn_cos.le_iff_ge hαβ_mem hwv_mem]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w' : E := ‖w‖⁻¹ • w
  let u' : E := ‖u‖⁻¹ • u
  let v' : E := ‖v‖⁻¹ • v
  have hw'_norm : ‖w'‖ = 1 := by
    simp only [w', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
      inv_mul_cancel₀ hw_pos.ne']
  have hu'_norm : ‖u'‖ = 1 := by
    simp only [u', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
      inv_mul_cancel₀ hu_pos.ne']
  have hv'_norm : ‖v'‖ = 1 := by
    simp only [v', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_cancel₀ hv_pos.ne']
  have hcos_wv : Real.cos (InnerProductGeometry.angle w v) = ⟪w', v'⟫ := by
    rw [InnerProductGeometry.cos_angle, real_inner_smul_left, real_inner_smul_right]
    field_simp [hw_pos.ne', hv_pos.ne']
  have hcos_α : Real.cos α = ⟪w', u'⟫ := by
    rw [InnerProductGeometry.cos_angle, real_inner_smul_left, real_inner_smul_right]
    field_simp [hw_pos.ne', hu_pos.ne']
  have hcos_β : Real.cos β = ⟪u', v'⟫ := by
    rw [InnerProductGeometry.cos_angle, real_inner_smul_left, real_inner_smul_right]
    field_simp [hu_pos.ne', hv_pos.ne']
  let wPerp : E := w' - Real.cos α • u'
  let vPerp : E := v' - Real.cos β • u'
  have hu'_inner : ⟪u', u'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu'_norm, one_pow]
  have hwPerp_norm_sq : ‖wPerp‖ ^ 2 = Real.sin α ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [wPerp, inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_smul_left]
    rw [real_inner_self_eq_norm_sq, hw'_norm, one_pow, hu'_inner, real_inner_comm w' u', ← hcos_α]
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith
  have hvPerp_norm_sq : ‖vPerp‖ ^ 2 = Real.sin β ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [vPerp, inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_smul_left]
    rw [real_inner_self_eq_norm_sq, hv'_norm, one_pow, hu'_inner, real_inner_comm u' v', ← hcos_β]
    have hsc := Real.sin_sq_add_cos_sq β
    nlinarith
  have hwPerp_norm : ‖wPerp‖ = Real.sin α := by
    have h1 := InnerProductGeometry.sin_angle_nonneg w u
    nlinarith [norm_nonneg wPerp, hwPerp_norm_sq]
  have hvPerp_norm : ‖vPerp‖ = Real.sin β := by
    have h1 := InnerProductGeometry.sin_angle_nonneg u v
    nlinarith [norm_nonneg vPerp, hvPerp_norm_sq]
  have hinner_decomp : ⟪w', v'⟫ = ⟪wPerp, vPerp⟫ + Real.cos α * Real.cos β := by
    have hsub : ⟪wPerp, vPerp⟫ = ⟪w', v'⟫ - Real.cos α * Real.cos β := by
      simp only [wPerp, vPerp, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hu'_inner, ← hcos_α, ← hcos_β]
      ring
    linarith
  have hcs : -(‖wPerp‖ * ‖vPerp‖) ≤ ⟪wPerp, vPerp⟫ := by
    have h := abs_real_inner_le_norm wPerp vPerp
    linarith [(abs_le.mp h).1]
  rw [Real.cos_add, hcos_wv, hinner_decomp, ← hwPerp_norm, ← hvPerp_norm]
  linarith

/-! ### Gaussian-to-unit-ball cone isotropy (`main.tex:123, 167`) -/

private lemma stdGaussian_eq_withDensity_exp (D : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin D)) =
      volume.withDensity fun x : EuclideanSpace ℝ (Fin D) ↦
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ D * Real.exp (-‖x‖ ^ 2 / 2)) := by
  have hsf : ∀ _ : Fin D, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    intro _
    rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    infer_instance
  have hpi :
      Measure.pi (fun _ : Fin D ↦ gaussianReal 0 1) =
        (volume : Measure (Fin D → ℝ)).withDensity fun y ↦
          ∏ i : Fin D, gaussianPDF 0 1 (y i) := by
    have h1 : (fun _ : Fin D ↦ gaussianReal 0 1) =
        fun _ : Fin D ↦ (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
      funext fun _ ↦ gaussianReal_of_var_ne_zero 0 one_ne_zero
    rw [h1]
    exact @TauCeti.pi_withDensity (Fin D) _ (fun _ ↦ ℝ) _ (fun _ ↦ volume) _ _
      (fun _ ↦ measurable_gaussianPDF 0 1) hsf
  rw [← map_pi_eq_stdGaussian, hpi]
  have hmp := PiLp.volume_preserving_toLp (Fin D)
  have hmeas_f : Measurable (fun x : EuclideanSpace ℝ (Fin D) ↦
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ D * Real.exp (-‖x‖ ^ 2 / 2))) := by
    fun_prop
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, withDensity_apply _ hs,
    withDensity_apply _ (hs.preimage (by fun_prop))]
  have hvol_map :
      (volume : Measure (EuclideanSpace ℝ (Fin D))) =
        Measure.map (WithLp.toLp 2) (volume : Measure (Fin D → ℝ)) :=
    hmp.map_eq.symm
  rw [hvol_map, setLIntegral_map hs hmeas_f (by fun_prop)]
  refine setLIntegral_congr_fun (hs.preimage (by fun_prop)) fun y _ ↦ ?_
  simp only [gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity)]
  congr 1
  simp only [NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, neg_div, Finset.sum_neg_distrib, Finset.sum_div]

private lemma ofReal_exp_neg_eq_lintegral (a : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal (Real.exp (-a)) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        Set.indicator (Set.Ioi a) (fun t ↦ ENNReal.ofReal (Real.exp (-t))) t := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi a) volume := by
    simpa using integrableOn_exp_neg_Ioi a
  have h1 : ∫⁻ t in Set.Ioi a, ENNReal.ofReal (Real.exp (-t)) =
      ENNReal.ofReal (Real.exp (-a)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    congr 1
    simpa using integral_exp_neg_Ioi a
  rw [← h1, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_left ha]

private lemma lintegral_exp_neg_norm_sq_cone {D : ℕ} {C : Set (EuclideanSpace ℝ (Fin D))}
    (hC_meas : MeasurableSet C) (hC_cone : IsPositiveCone C) :
    ∫⁻ x in C, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) =
      volume (C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * (Real.sqrt (2 * t)) ^ D) := by
  let g : EuclideanSpace ℝ (Fin D) → ℝ → ℝ≥0∞ := fun x t ↦
    Set.indicator {p : EuclideanSpace ℝ (Fin D) × ℝ | ‖p.1‖ ^ 2 / 2 < p.2}
      (fun p ↦ ENNReal.ofReal (Real.exp (-p.2))) (x, t)
  have hstep1 :
      ∫⁻ x in C, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) =
        ∫⁻ x in C, ∫⁻ t in Set.Ioi (0 : ℝ), g x t := by
    refine setLIntegral_congr_fun hC_meas fun x _ ↦ ?_
    rw [show -‖x‖ ^ 2 / 2 = -(‖x‖ ^ 2 / 2) by ring,
      ofReal_exp_neg_eq_lintegral (‖x‖ ^ 2 / 2) (by positivity)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [g, Set.indicator, Set.mem_Ioi]
  rw [hstep1]
  have hmeas_set : MeasurableSet {p : EuclideanSpace ℝ (Fin D) × ℝ | ‖p.1‖ ^ 2 / 2 < p.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hmeas_fn : Measurable (Function.uncurry g) :=
    Measurable.indicator (by fun_prop) hmeas_set
  rw [lintegral_lintegral_swap hmeas_fn.aemeasurable]
  have hinner : ∀ t : ℝ, 0 < t →
      (∫⁻ x in C, g x t) =
      volume (C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) *
        ENNReal.ofReal (Real.exp (-t) * (Real.sqrt (2 * t)) ^ D) := by
    intro t ht
    set r := Real.sqrt (2 * t)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
    have hslice :
        {x : EuclideanSpace ℝ (Fin D) | ‖x‖ ^ 2 / 2 < t} = Metric.ball 0 r := by
      ext x
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      constructor
      · intro hx
        have hlt : ‖x‖ ^ 2 < r ^ 2 := by linarith
        nlinarith [norm_nonneg x, hr_pos]
      · intro hx
        have hlt : ‖x‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg x]
        linarith
    have hconst :
        (∫⁻ x in C, g x t) = ENNReal.ofReal (Real.exp (-t)) * volume (C ∩ Metric.ball 0 r) := by
      have hcongr :
          ∀ x : EuclideanSpace ℝ (Fin D),
            g x t = Set.indicator (Metric.ball 0 r) (fun _ ↦ ENNReal.ofReal (Real.exp (-t))) x := by
        intro x
        rw [← hslice]
        simp [g, Set.indicator]
      simp_rw [hcongr]
      rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
        setLIntegral_const, Set.inter_comm]
    rw [hconst]
    open scoped Pointwise in
    have hsmul : C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) r =
        r • (C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) := by
      ext x
      constructor
      · rintro ⟨hxC, hxB⟩
        refine ⟨r⁻¹ • x, ⟨hC_cone.smul_mem (inv_pos.mpr hr_pos) hxC, ?_⟩, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_pos.mpr hr_pos).le, ← div_eq_inv_mul, div_lt_one hr_pos]
          simpa [Metric.mem_ball, dist_zero_right] using hxB
        · dsimp only; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      · rintro ⟨y, ⟨hyC, hyB⟩, rfl⟩
        refine ⟨hC_cone.smul_mem hr_pos hyC, ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le]
        have hyB' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hyB
        nlinarith
    rw [hsmul, Measure.addHaar_smul_of_nonneg volume hr_pos.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_const_mul _ (by fun_prop)]

/-- **Cone-measure isotropy** (`main.tex:123, 167`): for any dimension `D ≥ 1` and any Borel
measurable positive cone `C ⊆ ℝ^D`, the probability of sampling `w ∈ C` from `𝒩(0, I_D)` equals
the volume ratio `vol(C ∩ B_1) / vol(B_1)`. -/
theorem stdGaussian_cone_eq_volume_ratio {D : ℕ} (hD : 1 ≤ D)
    {C : Set (EuclideanSpace ℝ (Fin D))} (hC_meas : MeasurableSet C) (hC_cone : IsPositiveCone C) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).real C =
      volume.real (C ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := by
    refine ⟨⟨0, EuclideanSpace.single (⟨0, hD⟩ : Fin D) 1, ?_⟩⟩
    intro h
    have h1 : ‖EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ)‖ = 1 := by simp
    rw [← h, norm_zero] at h1
    norm_num at h1
  set cD : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ D)
  set K : ℝ≥0∞ :=
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * (Real.sqrt (2 * t)) ^ D)
  have hgauss_cone : ∀ {S : Set (EuclideanSpace ℝ (Fin D))},
      MeasurableSet S → IsPositiveCone S →
      (stdGaussian (EuclideanSpace ℝ (Fin D))) S =
        volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) * (cD * K) := by
    intro S hSm hSc
    rw [stdGaussian_eq_withDensity_exp, withDensity_apply _ hSm]
    have hsplit : ∀ x : EuclideanSpace ℝ (Fin D),
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ D * Real.exp (-‖x‖ ^ 2 / 2)) =
          cD * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) := fun x ↦
      ENNReal.ofReal_mul (by positivity)
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_norm_sq_cone hSm hSc]
    ring
  have huniv_cone : IsPositiveCone (Set.univ : Set (EuclideanSpace ℝ (Fin D))) :=
    isPositiveCone_univ
  have h1 : (1 : ℝ≥0∞) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) * (cD * K) := by
    have h := hgauss_cone MeasurableSet.univ huniv_cone
    rw [Set.univ_inter, IsProbabilityMeasure.measure_univ] at h
    exact h
  have hball_eq_closed :
      ∀ {S : Set (EuclideanSpace ℝ (Fin D))},
        volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) =
          volume (S ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    intro S
    apply le_antisymm
    · exact measure_mono (Set.inter_subset_inter_right S Metric.ball_subset_closedBall)
    · have hsub : S ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1 ⊆
          (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) ∪
            Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 := by
        intro x ⟨hxS, hxCB⟩
        rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hxCB) with hlt | heq
        · exact Or.inl ⟨hxS, Metric.mem_ball.mpr hlt⟩
        · exact Or.inr (Metric.mem_sphere.mpr heq)
      calc volume (S ∩ Metric.closedBall 0 1)
          ≤ volume ((S ∩ Metric.ball 0 1) ∪ Metric.sphere 0 1) := measure_mono hsub
        _ ≤ volume (S ∩ Metric.ball 0 1) + volume (Metric.sphere 0 1) := measure_union_le _ _
        _ = volume (S ∩ Metric.ball 0 1) := by rw [Measure.addHaar_sphere, add_zero]
  have hvolB_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hvolB_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) < ⊤ :=
    measure_ball_lt_top
  have hratio_enn :
      (stdGaussian (EuclideanSpace ℝ (Fin D))) C *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) =
      volume (C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    rw [hgauss_cone hC_meas hC_cone]
    calc volume (C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) * (cD * K) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1)
        = volume (C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) *
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) * (cD * K)) := by ring
      _ = volume (C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) * 1 := by rw [← h1]
      _ = volume (C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) := mul_one _
  have hvolCB_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    simpa using hball_eq_closed (S := Set.univ)
  rw [hvolCB_eq, hball_eq_closed (S := C)] at hratio_enn
  have hreal := congrArg ENNReal.toReal hratio_enn
  rw [ENNReal.toReal_mul] at hreal
  have hvolCB_real_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    rw [measureReal_def, ← hvolCB_eq]
    exact ENNReal.toReal_pos hvolB_pos.ne' hvolB_lt_top.ne
  rw [eq_div_iff hvolCB_real_pos.ne']
  simpa [measureReal_def] using hreal

/-! ### Lemma 2: Exact regularized incomplete beta probability (`main.tex:118-130`) -/

/-- Orthogonal invariance of `stdGaussian` on `angularCone`: for any nonzero `u`, `angularCone u γ`
has the same standard Gaussian measure as `angularCone e_0 γ`. -/
private lemma stdGaussian_angularCone_eq_single {D : ℕ} (hD : 1 ≤ D)
    {u : EuclideanSpace ℝ (Fin D)} (hu : u ≠ 0) (γ : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).real (angularCone u γ) =
      (stdGaussian (EuclideanSpace ℝ (Fin D))).real
        (angularCone (EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ)) γ) := by
  let u' : EuclideanSpace ℝ (Fin D) := ‖u‖⁻¹ • u
  have hu'_norm : ‖u'‖ = 1 := by
    simp only [u', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hcone_eq : angularCone u γ = angularCone u' γ := by
    ext w
    rw [mem_angularCone_iff, mem_angularCone_iff]
    simp only [u']
    rw [InnerProductGeometry.angle_smul_right_of_pos w u (inv_pos.mpr (norm_pos_iff.mpr hu))]
  rw [hcone_eq]
  let i0 : Fin D := ⟨0, hD⟩
  have horth : Orthonormal ℝ (({i0} : Set (Fin D)).domRestrict fun _ ↦ u') := by
    refine ⟨fun _ ↦ hu'_norm, fun i j hij ↦ ?_⟩
    exfalso
    have hi : i.1 = i0 := i.2
    have hj : j.1 = i0 := j.2
    exact hij (Subtype.ext (hi.trans hj.symm))
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hb0 : b i0 = u' := hb i0 rfl
  let f : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) := b.repr
  have hf_u' : f u' = EuclideanSpace.single i0 1 := by
    rw [← hb0]
    ext j
    simp only [f, OrthonormalBasis.repr_apply_apply, EuclideanSpace.single]
    rw [orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : j = i0 <;> simp [h]
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin D))).map f =
      stdGaussian (EuclideanSpace ℝ (Fin D)) :=
    stdGaussian_map f
  have hpre : f ⁻¹' angularCone (EuclideanSpace.single i0 1) γ = angularCone u' γ := by
    ext w
    have hang : InnerProductGeometry.angle (f w) (f u') = InnerProductGeometry.angle w u' :=
      f.toLinearIsometry.angle_map w u'
    simp only [Set.mem_preimage, mem_angularCone_iff, ← hf_u', hang]
  have he0_ne : EuclideanSpace.single i0 (1 : ℝ) ≠ 0 := by
    intro h
    have h1 : ‖EuclideanSpace.single i0 (1 : ℝ)‖ = 1 := by simp
    rw [h, norm_zero] at h1
    norm_num at h1
  have hmeas_e0 : MeasurableSet (angularCone (EuclideanSpace.single i0 (1 : ℝ)) γ) :=
    measurableSet_angularCone he0_ne γ
  rw [measureReal_def, measureReal_def, ← hpre,
    ← Measure.map_apply f.continuous.measurable hmeas_e0,
    hmap]

/-- Exact real volume of the closed unit ball in `ℝ^n` (`n ≥ 1`). -/
private lemma volume_real_closedBall_unit {n : ℕ} (hn : 1 ≤ n) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [measureReal_def, EuclideanSpace.volume_closedBall]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  exact ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
    (Real.Gamma_pos_of_pos (by positivity)).le)

/-- Exact real volume of a ball of radius `r ≥ 0` in `ℝ^n` (`n ≥ 1`). -/
private lemma volume_real_ball_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      r ^ n * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [measureReal_def, EuclideanSpace.volume_ball, volume_real_closedBall_unit hn]
  simp only [Fintype.card_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_pos_of_pos (by positivity)).le)]

/-- Exact real volume of a closed ball of radius `r ≥ 0` in `ℝ^n` (`n ≥ 1`). -/
private lemma volume_real_closedBall_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) =
      r ^ n * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [measureReal_def, EuclideanSpace.volume_closedBall, volume_real_closedBall_unit hn]
  simp only [Fintype.card_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_pos_of_pos (by positivity)).le)]

private lemma hasDerivAt_sqrt_one_sub {t : ℝ} (ht : 0 < 1 - t) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s))
      (-(1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
  have hrpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (1 / 2 : ℝ))
      ((-1 : ℝ) * (1 / 2 : ℝ) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) t :=
    hsub.rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.ne')
  convert hrpow using 1
  · ext s; exact Real.sqrt_eq_rpow (1 - s)
  · rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]; ring

/-- Li's (2011) integral identity for the hyperspherical sector slice: for `D ≥ 2` and `γ ∈ (0, 1)`
with `a = √(1 - γ²)`,
`γ^(D - 1) * a / D + ∫ z in Ioo a 1, (1 - z²)^((D - 1) / 2) =
  ((D - 1) / (2 * D)) * ∫ t in 0..(γ²), t^((D - 1) / 2 - 1) * (1 - t)^(-1 / 2)`. -/
private lemma sector_slice_integral_eq {D : ℕ} (hD : 2 ≤ D) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    γ ^ (D - 1) * Real.sqrt (1 - γ ^ 2) / (D : ℝ) +
        ∫ z in Set.Ioo (Real.sqrt (1 - γ ^ 2)) 1, (1 - z ^ 2) ^ (((D : ℝ) - 1) / 2) =
      (((D : ℝ) - 1) / (2 * (D : ℝ))) *
        ∫ t in (0 : ℝ)..(γ ^ 2), t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) := by
  set a : ℝ := Real.sqrt (1 - γ ^ 2)
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hDm1_pos : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith)
  have ha_sq : a ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha_lt_one : a < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (1 - t)
  let φ' : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))
  have hφ_image : φ '' Set.Ioo 0 (γ ^ 2) = Set.Ioo a 1 := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨Real.sqrt_lt_sqrt (by nlinarith) (by linarith),
        (Real.sqrt_lt' one_pos).mpr (by linarith)⟩
    · rintro ⟨hz1, hz2⟩
      refine ⟨1 - z ^ 2, ⟨by nlinarith, by nlinarith [ha_sq]⟩, ?_⟩
      simp only [φ, sub_sub_cancel]
      exact Real.sqrt_sq (by linarith)
  have hφ_inj : Set.InjOn φ (Set.Ioo 0 (γ ^ 2)) := by
    intro t1 ht1 t2 ht2 h
    have hsq := congrArg (fun x ↦ x ^ 2) h
    simp only [φ] at hsq
    rw [Real.sq_sqrt (by nlinarith [ht1.2]), Real.sq_sqrt (by nlinarith [ht2.2])] at hsq
    linarith
  have hφ_deriv : ∀ t ∈ Set.Ioo 0 (γ ^ 2), HasDerivWithinAt φ (φ' t) (Set.Ioo 0 (γ ^ 2)) t :=
    fun t ht ↦ (hasDerivAt_sqrt_one_sub (by nlinarith [ht.2])).hasDerivWithinAt
  have hpoint : ∀ t ∈ Set.Ioo 0 (γ ^ 2),
      |φ' t| • (1 - (φ t) ^ 2) ^ (((D : ℝ) - 3) / 2) =
        (1 / 2 : ℝ) * (t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) := by
    intro t ht
    have h1mt : 0 < 1 - t := by nlinarith [ht.2]
    have hφ_sq : 1 - (φ t) ^ 2 = t := by simp only [φ, Real.sq_sqrt h1mt.le, sub_sub_cancel]
    have habs : |φ' t| = (1 / 2 : ℝ) * (1 - t) ^ ((1 / 2 : ℝ) - 1) := by
      simp only [φ', show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.rpow_pos_of_pos h1mt _)]
    rw [smul_eq_mul, hφ_sq, habs, show ((D : ℝ) - 3) / 2 = ((D : ℝ) - 1) / 2 - 1 by ring]
    ring
  have hsub_change :
      ∫ z in Set.Ioo a 1, (1 - z ^ 2) ^ (((D : ℝ) - 3) / 2) =
        (1 / 2 : ℝ) *
          ∫ t in (0 : ℝ)..(γ ^ 2), t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) := by
    rw [← hφ_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj]
    rw [intervalIntegral.integral_of_le (sq_nonneg γ), ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo hpoint
  have hint_beta :
      IntegrableOn (fun t : ℝ ↦ t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1))
        (Set.Ioo 0 (γ ^ 2)) volume := by
    have h := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
      (by linarith : 0 < ((D : ℝ) - 1) / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) ⟨le_rfl, zero_le_one⟩ ⟨sq_nonneg γ, by nlinarith⟩).1
    exact h.mono_set Set.Ioo_subset_Ioc_self
  have hint_m3 : IntegrableOn (fun z : ℝ ↦ (1 - z ^ 2) ^ (((D : ℝ) - 3) / 2))
      (Set.Ioo a 1) volume := by
    rw [← hφ_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hφ_deriv hφ_inj]
    have hhalf : IntegrableOn (fun t : ℝ ↦
        (1 / 2 : ℝ) * (t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)))
        (Set.Ioo 0 (γ ^ 2)) volume :=
      hint_beta.const_mul (1 / 2 : ℝ)
    exact hhalf.congr_fun (fun t ht ↦ (hpoint t ht).symm) measurableSet_Ioo
  have hint_m1 : IntegrableOn (fun z : ℝ ↦ (1 - z ^ 2) ^ (((D : ℝ) - 1) / 2))
      (Set.Ioo a 1) volume := by
    have hcont : ContinuousOn (fun z : ℝ ↦ (1 - z ^ 2) ^ (((D : ℝ) - 1) / 2)) (Set.Icc a 1) := by
      intro z _
      exact (ContinuousAt.rpow_const (continuousAt_const.sub (continuousAt_id.pow 2))
        (Or.inr (by linarith))).continuousWithinAt
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  let F : ℝ → ℝ := fun z ↦ (1 / (D : ℝ)) * (z * (1 - z ^ 2) ^ (((D : ℝ) - 1) / 2))
  let F' : ℝ → ℝ := fun z ↦
    (1 - z ^ 2) ^ (((D : ℝ) - 1) / 2) -
      (((D : ℝ) - 1) / (D : ℝ)) * (1 - z ^ 2) ^ (((D : ℝ) - 3) / 2)
  have hF_deriv : ∀ z ∈ Set.Ioo a 1, HasDerivAt F (F' z) z := by
    intro z hz
    have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hg : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * z) z := by
      have h1 := (hasDerivAt_pow 2 z).const_sub (1 : ℝ)
      convert h1 using 1
      ring
    have hrpow : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ (((D : ℝ) - 1) / 2))
        (-2 * z * (((D : ℝ) - 1) / 2) * (1 - z ^ 2) ^ (((D : ℝ) - 1) / 2 - 1)) z :=
      hg.rpow_const (p := ((D : ℝ) - 1) / 2) (Or.inl h1mz2.ne')
    have hmul := (hasDerivAt_id z).mul hrpow
    have hF := hmul.const_mul (1 / (D : ℝ))
    convert hF using 1
    · ext s; rfl
    · have hsplit : (1 - z ^ 2) ^ (((D : ℝ) - 1) / 2) =
          (1 - z ^ 2) * (1 - z ^ 2) ^ (((D : ℝ) - 3) / 2) := by
        rw [← Real.rpow_one_add' h1mz2.le (by linarith)]
        congr 1; ring
      dsimp only [F']
      rw [show ((D : ℝ) - 1) / 2 - 1 = ((D : ℝ) - 3) / 2 by ring, hsplit]
      simp only [id_eq]
      field_simp [hD_pos.ne']
      ring
  have hF_cont : ContinuousOn F (Set.Icc a 1) := by
    intro z _
    have h1 : ContinuousAt (fun s : ℝ ↦ (1 - s ^ 2) ^ (((D : ℝ) - 1) / 2)) z :=
      ContinuousAt.rpow_const (continuousAt_const.sub (continuousAt_id.pow 2))
        (Or.inr (by linarith))
    exact (continuousAt_const.mul (continuousAt_id.mul h1)).continuousWithinAt
  have hF'_int : IntegrableOn F' (Set.Ioo a 1) volume :=
    hint_m1.sub (hint_m3.const_mul (((D : ℝ) - 1) / (D : ℝ)))
  have hftc : ∫ z in Set.Ioo a 1, F' z = F 1 - F a := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha_lt_one.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_lt_one.le hF_cont hF_deriv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha_lt_one.le).mpr hF'_int)
  have hF1 : F 1 = 0 := by
    simp only [F, one_pow, sub_self, Real.zero_rpow (by linarith : ((D : ℝ) - 1) / 2 ≠ 0),
      mul_zero]
  have hFa : F a = γ ^ (D - 1) * a / (D : ℝ) := by
    simp only [F, ha_sq, sub_sub_cancel]
    have hpow : (γ ^ 2) ^ (((D : ℝ) - 1) / 2) = γ ^ (D - 1) := by
      rw [← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ0.le]
      simp only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * (((D : ℝ) - 1) / 2) = ((D - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
      exact Real.rpow_natCast γ (D - 1)
    rw [hpow]; ring
  have hsub_int :
      ∫ z in Set.Ioo a 1, F' z =
        (∫ z in Set.Ioo a 1, (1 - z ^ 2) ^ (((D : ℝ) - 1) / 2)) -
          (((D : ℝ) - 1) / (D : ℝ)) * ∫ z in Set.Ioo a 1, (1 - z ^ 2) ^ (((D : ℝ) - 3) / 2) := by
    rw [integral_sub hint_m1 (hint_m3.const_mul _), integral_const_mul]
  rw [hsub_int, hF1, hFa, zero_sub, hsub_change] at hftc
  have hmul_eq : (((D : ℝ) - 1) / (D : ℝ)) * ((1 / 2 : ℝ) *
      ∫ t in (0 : ℝ)..(γ ^ 2), t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) =
      (((D : ℝ) - 1) / (2 * (D : ℝ))) *
      ∫ t in (0 : ℝ)..(γ ^ 2), t ^ (((D : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) := by
    ring
  linarith

/-- Exact Gamma/Beta volume ratio constant:
`vol(B_1^{D-1}) * ((D - 1) / (2 * D)) * B((D - 1)/2, 1/2) = (1 / 2) * vol(B_1^D)`. -/
private lemma unitBall_pred_mul_beta_eq_half_unitBall {D : ℕ} (hD : 2 ≤ D) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (D - 1))) 1) *
        (((D : ℝ) - 1) / (2 * (D : ℝ))) * ProbabilityTheory.beta (((D : ℝ) - 1) / 2) (1 / 2) =
      (1 / 2 : ℝ) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
  rw [volume_real_closedBall_unit (by omega : 1 ≤ D - 1),
    volume_real_closedBall_unit (by omega : 1 ≤ D), ProbabilityTheory.beta,
    Real.Gamma_one_half_eq]
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hDm1_pos : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast, show ((D : ℝ) - 1) / 2 + 1 / 2 = (D : ℝ) / 2 by ring,
    Real.Gamma_add_one (by linarith : ((D : ℝ) - 1) / 2 ≠ 0),
    Real.Gamma_add_one (by linarith : (D : ℝ) / 2 ≠ 0)]
  have hG1 : Real.Gamma (((D : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((D : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpow : Real.sqrt Real.pi ^ (D - 1) * Real.sqrt Real.pi = Real.sqrt Real.pi ^ D := by
    have hD_eq : D = (D - 1) + 1 := by omega
    conv_rhs => rw [hD_eq, pow_succ]
  field_simp [hD_pos.ne', hDm1_pos.ne', hG1, hG2]
  nlinarith [hpow]

private noncomputable def splitFirstCoord (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin n) :=
  ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph.toMeasurableEquiv).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.toMeasurableEquiv))

private lemma measurePreserving_splitFirstCoord (n : ℕ) :
    MeasurePreserving (splitFirstCoord n) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ)
      volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have h3 : MeasurePreserving
      (Prod.map id (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin n))
  exact h3.comp (h2.comp h1)

private lemma splitFirstCoord_preimage_sector {n : ℕ} {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1) :
    let a : ℝ := Real.sqrt (1 - γ ^ 2)
    let c : ℝ := γ / a
    let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
      {p | 0 < p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1 ∧ ‖p.2‖ < c * p.1}
    splitFirstCoord n ⁻¹' S =
      hypersphericalSector (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) γ := by
  intro a c S
  set e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith)
  have ha_sq : a ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc_pos : 0 < c := div_pos hγ_pos ha_pos
  have hc_sq : c ^ 2 = γ ^ 2 / (1 - γ ^ 2) := by rw [show c = γ / a from rfl, div_pow, ha_sq]
  have h1m : 0 < 1 - γ ^ 2 := by nlinarith
  have heSplit_fst : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      (splitFirstCoord n w).1 = w.ofLp 0 := fun _ ↦ rfl
  have heSplit_snd : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n),
      (splitFirstCoord n w).2.ofLp j = w.ofLp j.succ := fun _ _ ↦ rfl
  ext w
  have hnorm_sq : ‖w‖ ^ 2 = (splitFirstCoord n w).1 ^ 2 + ‖(splitFirstCoord n w).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [Real.norm_eq_abs, sq_abs, heSplit_fst, heSplit_snd]
  have hinner : ⟪w, e0⟫ = (splitFirstCoord n w).1 := by
    rw [heSplit_fst]
    simp [e0, EuclideanSpace.inner_single_right]
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hang_mem : InnerProductGeometry.angle w e0 ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have harcsin_mem : Real.arcsin γ ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arcsin_nonneg.mpr hγ_pos.le, by linarith [Real.arcsin_le_pi_div_two γ, Real.pi_pos]⟩
  simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, mem_hypersphericalSector_iff]
  constructor
  · rintro ⟨hz_pos, hball, hcone⟩
    have hw_norm_le : ‖w‖ ≤ 1 := by nlinarith [hnorm_sq, norm_nonneg w]
    have hw_pos : 0 < ‖w‖ := by nlinarith [hnorm_sq, norm_nonneg w]
    have hcos_gt : a < Real.cos (InnerProductGeometry.angle w e0) := by
      rw [InnerProductGeometry.cos_angle, hinner, he0_norm, mul_one, lt_div_iff₀ hw_pos]
      have hsq : (a * ‖w‖) ^ 2 < (splitFirstCoord n w).1 ^ 2 := by
        rw [mul_pow, ha_sq, hnorm_sq]
        have hcone_sq : ‖(splitFirstCoord n w).2‖ ^ 2 < (c * (splitFirstCoord n w).1) ^ 2 :=
          sq_lt_sq' (by nlinarith [norm_nonneg (splitFirstCoord n w).2, mul_pos hc_pos hz_pos])
            hcone
        rw [mul_pow, hc_sq] at hcone_sq
        have hmul := (lt_div_iff₀ h1m).mp (by rwa [div_mul_eq_mul_div] at hcone_sq)
        nlinarith
      nlinarith [mul_pos ha_pos hw_pos]
    refine ⟨?_, hw_norm_le⟩
    exact (Real.strictAntiOn_cos.lt_iff_gt harcsin_mem hang_mem).mp
      (by rw [Real.cos_arcsin]; exact hcos_gt)
  · rintro ⟨hang, hnorm_le⟩
    have hw0 : w ≠ 0 := ne_zero_of_mem_angularCone (mem_angularCone_iff.mpr hang)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hcos_gt : a < Real.cos (InnerProductGeometry.angle w e0) := by
      rw [show a = Real.sqrt (1 - γ ^ 2) from rfl, ← Real.cos_arcsin]
      exact Real.strictAntiOn_cos hang_mem harcsin_mem hang
    rw [InnerProductGeometry.cos_angle, hinner, he0_norm, mul_one, lt_div_iff₀ hw_pos] at hcos_gt
    have hz_pos : 0 < (splitFirstCoord n w).1 := by nlinarith [mul_pos ha_pos hw_pos]
    have hball : (splitFirstCoord n w).1 ^ 2 + ‖(splitFirstCoord n w).2‖ ^ 2 ≤ 1 := by
      rw [← hnorm_sq]; nlinarith [norm_nonneg w]
    have hcone : ‖(splitFirstCoord n w).2‖ < c * (splitFirstCoord n w).1 := by
      have hsq : (a * ‖w‖) ^ 2 < (splitFirstCoord n w).1 ^ 2 :=
        sq_lt_sq' (by nlinarith [mul_pos ha_pos hw_pos]) hcos_gt
      rw [mul_pow, ha_sq, hnorm_sq] at hsq
      have hcone_sq : ‖(splitFirstCoord n w).2‖ ^ 2 < (c * (splitFirstCoord n w).1) ^ 2 := by
        rw [mul_pow, hc_sq, div_mul_eq_mul_div, lt_div_iff₀ h1m]
        nlinarith
      nlinarith [norm_nonneg (splitFirstCoord n w).2, mul_pos hc_pos hz_pos]
    exact ⟨hz_pos, hball, hcone⟩

private lemma slice_measure_sector {n : ℕ} (hn1 : 1 ≤ n) {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    {z : ℝ} (hz1 : z ≠ 1) (hza : z ≠ Real.sqrt (1 - γ ^ 2)) :
    let a : ℝ := Real.sqrt (1 - γ ^ 2)
    let c : ℝ := γ / a
    let ωn : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
      {p | 0 < p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1 ∧ ‖p.2‖ < c * p.1}
    volume (Prod.mk z ⁻¹' S) =
      if z ∈ Set.Ioo 0 a then ENNReal.ofReal (ωn * (c * z) ^ n)
      else if z ∈ Set.Ioo a 1 then ENNReal.ofReal (ωn * (1 - z ^ 2) ^ ((n : ℝ) / 2))
      else 0 := by
  intro a c ωn S
  have h1m : 0 < 1 - γ ^ 2 := by nlinarith
  have ha_pos : 0 < a := Real.sqrt_pos.mpr h1m
  have ha_sq : a ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt h1m.le
  have hc_pos : 0 < c := div_pos hγ_pos ha_pos
  have hc_sq : c ^ 2 = γ ^ 2 / (1 - γ ^ 2) := by rw [show c = γ / a from rfl, div_pow, ha_sq]
  by_cases h1 : z ∈ Set.Ioo 0 a
  · simp only [h1, ↓reduceIte]
    have hset : Prod.mk z ⁻¹' S = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (c * z) := by
      ext y
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      constructor
      · intro hy; exact hy.2.2
      · intro hy
        refine ⟨h1.1, ?_, hy⟩
        have hy_sq : ‖y‖ ^ 2 < (c * z) ^ 2 :=
          sq_lt_sq' (by nlinarith [norm_nonneg y, mul_pos hc_pos h1.1]) hy
        have hbound : z ^ 2 + (c * z) ^ 2 = z ^ 2 / a ^ 2 := by
          rw [mul_pow, hc_sq, ha_sq]; field_simp [h1m.ne']; ring
        have hz_le : z ^ 2 ≤ a ^ 2 := by nlinarith [h1.1, h1.2]
        have hdiv_le : z ^ 2 / a ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hz_le
        linarith
    rw [hset]
    have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (c * z)) ≠ ⊤ :=
      measure_ball_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def,
      volume_real_ball_eq hn1 (mul_pos hc_pos h1.1).le, mul_comm ωn]
  · by_cases h2 : z ∈ Set.Ioo a 1
    · simp only [h1, h2, ↓reduceIte]
      have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [h2.1, h2.2]
      have hset : Prod.mk z ⁻¹' S =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (1 - z ^ 2)) := by
        ext y
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
        constructor
        · intro hy; exact Real.le_sqrt_of_sq_le (by linarith [hy.2.1])
        · intro hy
          have hy_sq : ‖y‖ ^ 2 ≤ 1 - z ^ 2 := by
            have := sq_le_sq' (by nlinarith [norm_nonneg y, Real.sqrt_nonneg (1 - z ^ 2)]) hy
            rwa [Real.sq_sqrt h1mz2.le] at this
          refine ⟨lt_trans ha_pos h2.1, by linarith, ?_⟩
          have hlt : 1 - z ^ 2 < (c * z) ^ 2 := by
            rw [mul_pow, hc_sq, div_mul_eq_mul_div, lt_div_iff₀ h1m]
            have hz_gt : a ^ 2 < z ^ 2 := by nlinarith [ha_pos, h2.1]
            nlinarith [ha_sq]
          nlinarith [norm_nonneg y, mul_pos hc_pos (lt_trans ha_pos h2.1)]
      rw [hset]
      have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (1 - z ^ 2)))
          ≠ ⊤ := measure_closedBall_lt_top.ne
      rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def,
        volume_real_closedBall_eq hn1 (Real.sqrt_nonneg _), mul_comm ωn]
      congr 2
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1mz2.le]
      congr 1; ring
    · simp only [h1, h2, ↓reduceIte]
      have hempty : Prod.mk z ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hz_pos, hball, _⟩
        have hz_le1 : z ≤ 1 := by nlinarith [sq_nonneg ‖y‖]
        have hz_lt1 : z < 1 := lt_of_le_of_ne hz_le1 hz1
        rcases lt_trichotomy z a with hlt | heq | hgt
        · exact h1 ⟨hz_pos, hlt⟩
        · exact hza heq
        · exact h2 ⟨hgt, hz_lt1⟩
      rw [hempty, measure_empty]

private lemma lemma_2_aux_pos_lt_one {n : ℕ} (hn1 : 1 ≤ n) {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1) :
    volume.real (hypersphericalSector (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) γ) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
      (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta ((n : ℝ) / 2) (1 / 2) (γ ^ 2) := by
  set e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  set a : ℝ := Real.sqrt (1 - γ ^ 2) with ha_def
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith)
  set c : ℝ := γ / a with hc_def
  have hc_pos : 0 < c := div_pos hγ_pos ha_pos
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    {p | 0 < p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1 ∧ ‖p.2‖ < c * p.1}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin n) | 0 < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin n) | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1} :=
      measurableSet_le (by fun_prop) measurable_const
    have h3 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin n) | ‖p.2‖ < c * p.1} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter h3)
  have hvol_S : volume (hypersphericalSector e0 γ) = (volume.prod volume) S := by
    rw [← splitFirstCoord_preimage_sector hγ_pos hγ_lt,
      (measurePreserving_splitFirstCoord n).measure_preimage hS_meas.nullMeasurableSet]
  rw [measureReal_def, hvol_S, Measure.prod_apply hS_meas]
  set ωn : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) with hωn_def
  have hωn_pos : 0 < ωn := by
    change 0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  have hae_slice :
      (fun z : ℝ ↦ volume (Prod.mk z ⁻¹' S)) =ᵐ[volume]
        fun z ↦
          (Set.Ioo 0 a).indicator (fun z ↦ ENNReal.ofReal (ωn * (c * z) ^ n)) z +
          (Set.Ioo a 1).indicator
            (fun z ↦ ENNReal.ofReal (ωn * (1 - z ^ 2) ^ ((n : ℝ) / 2))) z := by
    have hne : ∀ᵐ z : ℝ ∂volume, z ≠ 1 ∧ z ≠ a := by
      have h1 : ∀ᵐ z : ℝ ∂volume, z ≠ 1 := by simp [ae_iff]
      have h2 : ∀ᵐ z : ℝ ∂volume, z ≠ a := by simp [ae_iff]
      exact h1.and h2
    filter_upwards [hne] with z ⟨hz1, hza⟩
    have hsm := slice_measure_sector hn1 hγ_pos hγ_lt hz1 (by rwa [← ha_def])
    dsimp only at hsm
    rw [← ha_def, ← hc_def, ← hωn_def] at hsm
    rw [hsm]
    by_cases h1 : z ∈ Set.Ioo 0 a
    · have hnot2 : z ∉ Set.Ioo a 1 := fun h ↦ absurd (h.1.trans h1.2) (lt_irrefl _)
      simp only [h1, ↓reduceIte, Set.indicator_of_mem h1, Set.indicator_of_notMem hnot2, add_zero]
    · by_cases h2 : z ∈ Set.Ioo a 1
      · simp only [h1, h2, ↓reduceIte, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          zero_add]
      · simp only [h1, h2, ↓reduceIte, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          add_zero]
  rw [lintegral_congr_ae hae_slice,
    lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioo),
    lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo]
  have hint1 : IntegrableOn (fun z : ℝ ↦ ωn * (c * z) ^ n) (Set.Ioo 0 a) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint2 :
      IntegrableOn (fun z : ℝ ↦ ωn * (1 - z ^ 2) ^ ((n : ℝ) / 2)) (Set.Ioo a 1) volume := by
    have hcont : ContinuousOn (fun z : ℝ ↦ ωn * (1 - z ^ 2) ^ ((n : ℝ) / 2)) (Set.Icc a 1) := by
      intro z _
      exact (continuousAt_const.mul (ContinuousAt.rpow_const
        (continuousAt_const.sub (continuousAt_id.pow 2))
        (Or.inr (by positivity)))).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn1 : ∀ z ∈ Set.Ioo (0 : ℝ) a, 0 ≤ ωn * (c * z) ^ n := fun z hz ↦
    mul_nonneg hωn_pos.le (pow_nonneg (mul_nonneg hc_pos.le hz.1.le) n)
  have hnn2 : ∀ z ∈ Set.Ioo a 1, 0 ≤ ωn * (1 - z ^ 2) ^ ((n : ℝ) / 2) := fun z hz ↦
    mul_nonneg hωn_pos.le (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint1
        (ae_restrict_of_forall_mem measurableSet_Ioo hnn1),
      ← ofReal_integral_eq_lintegral_ofReal hint2
        (ae_restrict_of_forall_mem measurableSet_Ioo hnn2),
      ← ENNReal.ofReal_add (setIntegral_nonneg measurableSet_Ioo hnn1)
        (setIntegral_nonneg measurableSet_Ioo hnn2),
      ENNReal.toReal_ofReal (add_nonneg (setIntegral_nonneg measurableSet_Ioo hnn1)
        (setIntegral_nonneg measurableSet_Ioo hnn2))]
  rw [integral_const_mul, integral_const_mul, ← mul_add]
  have hcone_int : ∫ z in Set.Ioo 0 a, (c * z) ^ n = γ ^ n * a / ((n : ℝ) + 1) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha_pos.le]
    have hpow : (fun z : ℝ ↦ (c * z) ^ n) = fun z ↦ c ^ n * z ^ n := by ext z; ring
    rw [hpow, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, hc_def, div_pow, pow_succ]
    have ha_pow : a ^ n ≠ 0 := pow_ne_zero n ha_pos.ne'
    field_simp [ha_pow]
  rw [hcone_int]
  have hslice := sector_slice_integral_eq (D := n + 1) (by omega) hγ_pos hγ_lt
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.add_sub_cancel,
    ← ha_def] at hslice
  rw [hslice]
  have hvol_ratio := unitBall_pred_mul_beta_eq_half_unitBall (D := n + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hvol_ratio
  have hβ_pos : 0 < ProbabilityTheory.beta ((n : ℝ) / 2) (1 / 2) :=
    ProbabilityTheory.beta_pos (by positivity) (by norm_num)
  have hωD_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc (by positivity) (by norm_num)
    ⟨sq_nonneg γ, by nlinarith⟩]
  have hrew :
      ωn * (((n : ℝ) / (2 * ((n : ℝ) + 1))) *
        ∫ t in (0 : ℝ)..(γ ^ 2), t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) =
      (1 / 2 : ℝ) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
        ((∫ t in (0 : ℝ)..(γ ^ 2), t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) /
          ProbabilityTheory.beta ((n : ℝ) / 2) (1 / 2)) := by
    have hcoeff : ωn * ((n : ℝ) / (2 * ((n : ℝ) + 1))) =
        (1 / 2 : ℝ) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) /
          ProbabilityTheory.beta ((n : ℝ) / 2) (1 / 2) := by
      rw [eq_div_iff hβ_pos.ne']
      exact hvol_ratio
    rw [← mul_assoc, hcoeff]
    ring
  rw [hrew]
  field_simp [hωD_pos.ne', hβ_pos.ne']

/-- **Lemma 2** (`main.tex:118-129`): for dimension `D ≥ 2`, nonzero `u ∈ ℝ^D`,
and `γ ∈ [0, 1]`, the probability that `w ~ 𝒩(0, I_D)` satisfies `∡(w, u) < arcsin γ` is
`(1 / 2) * I_{γ²}((D - 1) / 2, 1 / 2)`. -/
theorem lemma_2 {D : ℕ} (hD : 2 ≤ D) {u : EuclideanSpace ℝ (Fin D)} (hu : u ≠ 0) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).real (angularCone u γ) =
      (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((D : ℝ) - 1) / 2) (1 / 2) (γ ^ 2) := by
  have hD1 : 1 ≤ D := by omega
  have hDm1_pos : 0 < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have ha_pos : 0 < ((D : ℝ) - 1) / 2 := by linarith
  -- Boundary case `γ = 0`: angular cone is empty and `I_0 = 0`.
  rcases hγ0.eq_or_lt with rfl | hγ_pos
  · have hempty : angularCone u 0 = ∅ := by
      ext w
      simp only [mem_angularCone_iff, Real.arcsin_zero, Set.mem_empty_iff_false, iff_false, not_lt]
      exact InnerProductGeometry.angle_nonneg w u
    rw [hempty, measureReal_empty, zero_pow two_ne_zero,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha_pos.ne' (1 / 2) le_rfl, mul_zero]
  -- Reduce to `u = e_0` via orthogonal invariance.
  rw [stdGaussian_angularCone_eq_single hD1 hu γ]
  let i0 : Fin D := ⟨0, hD1⟩
  let e0 : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single i0 1
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h1 : ‖e0‖ = 1 := by simp [e0]
    rw [h] at h1
    simp at h1
  -- Boundary case `γ = 1`: `∡(w, e_0) < π / 2 ↔ w 0 > 0`, probability `1 / 2`.
  rcases hγ1.eq_or_lt with rfl | hγ_lt
  · let P : Measure (Fin D → ℝ) := Measure.pi (fun _ : Fin D ↦ gaussianReal 0 1)
    have : IsProbabilityMeasure P := inferInstance
    have hpull :
        (stdGaussian (EuclideanSpace ℝ (Fin D))).real (angularCone e0 1) =
          P.real {ω : Fin D → ℝ | WithLp.toLp 2 ω ∈ angularCone e0 1} := by
      rw [measureReal_def, measureReal_def, ← map_pi_eq_stdGaussian,
        Measure.map_apply (by fun_prop) (measurableSet_angularCone he0_ne 1)]
      rfl
    rw [hpull]
    have hset : {ω : Fin D → ℝ | WithLp.toLp 2 ω ∈ angularCone e0 1} =
        {ω : Fin D → ℝ | 0 < ω i0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_angularCone_iff, Real.arcsin_one]
      have h1 : ⟪WithLp.toLp 2 ω, e0⟫ = ω i0 := by
        simp [e0, EuclideanSpace.inner_single_right]
      rw [← h1]
      constructor
      · intro hlt
        have hw0 : WithLp.toLp 2 ω ≠ 0 := by
          intro h0; rw [h0, InnerProductGeometry.angle_zero_left] at hlt; exact lt_irrefl _ hlt
        have hcos : 0 < Real.cos (InnerProductGeometry.angle (WithLp.toLp 2 ω) e0) :=
          Real.cos_pos_of_mem_Ioo
            ⟨by linarith [InnerProductGeometry.angle_nonneg (WithLp.toLp 2 ω) e0, Real.pi_pos], hlt⟩
        have he0_norm : ‖e0‖ = 1 := by simp [e0]
        rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, he0_norm, mul_one]
        exact mul_pos hcos (norm_pos_iff.mpr hw0)
      · intro hpos
        by_contra hge
        push Not at hge
        have hle := (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle
          (x := WithLp.toLp 2 ω) (y := e0)).mpr hge
        linarith
    rw [hset, one_pow, TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha_pos.le (by positivity)
      le_rfl, mul_one]
    have hmp0 : MeasurePreserving (fun ω : Fin D → ℝ ↦ ω i0) P (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin D ↦ gaussianReal 0 1) i0
    have hhalf : P.real {ω : Fin D → ℝ | 0 < ω i0} = (gaussianReal 0 1).real (Set.Ioi 0) := by
      rw [measureReal_def, measureReal_def,
        ← hmp0.measure_preimage measurableSet_Ioi.nullMeasurableSet]
      rfl
    rw [hhalf]
    have hsym : (gaussianReal 0 1).real (Set.Ioi 0) = (gaussianReal 0 1).real (Set.Iio 0) := by
      have hneg := gaussianReal_map_neg (μ := 0) (v := 1)
      rw [neg_zero] at hneg
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by
        ext x; simp [Set.mem_Ioi]
      rw [measureReal_def, measureReal_def, ← hpre,
        ← Measure.map_apply measurable_neg measurableSet_Iio, hneg]
    have hzero : (gaussianReal 0 1) {0} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton 0),
        Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
    have hsum : (gaussianReal 0 1).real (Set.Ioi 0) + (gaussianReal 0 1).real (Set.Iio 0) = 1 := by
      have hunion : (Set.Ioi (0 : ℝ) ∪ Set.Iio 0) = ({0} : Set ℝ)ᶜ := by
        ext x
        simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        exact ⟨fun h ↦ by rcases h with h | h <;> linarith,
          fun h ↦ (lt_or_gt_of_ne h).symm⟩
      have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
      rw [← measureReal_union hdisj measurableSet_Iio, hunion,
        measureReal_compl (measurableSet_singleton 0)]
      have h1 : (gaussianReal 0 1).real Set.univ = 1 := by
        rw [measureReal_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
      have h0 : (gaussianReal 0 1).real {0} = 0 := by
        rw [measureReal_def, hzero, ENNReal.toReal_zero]
      linarith
    linarith
  -- Main case: `0 < γ < 1`, via cone isotropy + Fubini slicing of the hyperspherical sector.
  rw [stdGaussian_cone_eq_volume_ratio hD1 (measurableSet_angularCone he0_ne γ)
    (isPositiveCone_angularCone e0 γ)]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, D = n + 1 := ⟨D - 1, by omega⟩
  rw [← hypersphericalSector_eq]
  have h := lemma_2_aux_pos_lt_one (n := n) (by omega) hγ_pos hγ_lt
  simpa [e0, i0, Nat.cast_add, Nat.cast_one] using h

/-- Volume-ratio form of Lemma 2 (`main.tex:126`):
`vol(hypersphericalSector u γ) / vol(B_1) = (1 / 2) * I_{γ²}((D - 1) / 2, 1 / 2)`. -/
theorem lemma_2_volume {D : ℕ} (hD : 2 ≤ D) {u : EuclideanSpace ℝ (Fin D)} (hu : u ≠ 0) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    volume.real (hypersphericalSector u γ) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) =
      (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((D : ℝ) - 1) / 2) (1 / 2) (γ ^ 2) := by
  rw [← lemma_2 hD hu hγ0 hγ1, hypersphericalSector_eq]
  exact (stdGaussian_cone_eq_volume_ratio (by omega) (measurableSet_angularCone hu γ)
    (isPositiveCone_angularCone u γ)).symm

/-- Boundary validation of Lemma 2 at `γ = 0` (`main.tex:130`): probability is `0`. -/
theorem lemma_2_zero {D : ℕ} (hD : 2 ≤ D) {u : EuclideanSpace ℝ (Fin D)} (hu : u ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).real (angularCone u 0) = 0 := by
  rw [lemma_2 hD hu le_rfl zero_le_one, zero_pow two_ne_zero]
  have ha : ((D : ℝ) - 1) / 2 ≠ 0 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha (1 / 2) le_rfl, mul_zero]

/-- Boundary validation of Lemma 2 at `γ = 1` (`main.tex:130`): probability is `1 / 2`. -/
theorem lemma_2_one {D : ℕ} (hD : 2 ≤ D) {u : EuclideanSpace ℝ (Fin D)} (hu : u ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).real (angularCone u 1) = 1 / 2 := by
  rw [lemma_2 hD hu zero_le_one le_rfl, one_pow]
  have ha : 0 ≤ ((D : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  rw [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha (by positivity) le_rfl, mul_one]

end Papers.arxiv_2503_17308
