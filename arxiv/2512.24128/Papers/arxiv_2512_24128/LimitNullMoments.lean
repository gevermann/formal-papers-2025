module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24128.LimitNullCovariance
public import TauCeti.Probability.Distributions.Zipf.Basic

/-!
# Continuity and Uniform Moment Bounds for the Limit Null Summand

Establishes parameter continuity at `s₀ > 1` and uniform second- and third-moment bounds on
compact parameter intervals `[r₀, s₀ + 1] ⊂ (1, ∞)` for the limit-null summand process
`limitNullSummandLp w hw_int s x ∈ L^2_w([0, 1])` (`main.tex`,
lines 432–495), supplying the moment and covariance convergence inputs for Theorem 2.2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_24128

open RiemannZeta

section ContinuityAndMoments

private lemma norm_toLp_le_of_bound_limitNull {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {f : ℝ → ℝ}
    (hf : MemLp f 2 (unitIntervalWeightMeasure w)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ C) :
    ‖hf.toLp f‖ ≤ √((unitIntervalWeightMeasure w).real Set.univ) * C := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  have hle : eLpNorm f 2 (unitIntervalWeightMeasure w) ≤
      ENNReal.ofReal C * (unitIntervalWeightMeasure w Set.univ) ^ ((2 : ℝ)⁻¹) := by
    have hbound : ∀ᵐ t ∂unitIntervalWeightMeasure w, ‖f t‖ ≤ C := by
      filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
      simpa only [Real.norm_eq_abs] using hb t ht
    exact (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable hbound).trans_eq (by simp [mul_comm])
  rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (measure_ne_top (unitIntervalWeightMeasure w) Set.univ))) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow, ← Measure.real,
    ← one_div, ← Real.sqrt_eq_rpow, mul_comm] at hreal
  exact hreal

/-- Continuity of `s ↦ steinKernelLp w hw_int s x` in `L^2_w([0, 1])` at every `s₀ : ℝ`. -/
theorem continuousAt_steinKernelLp {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (s₀ : ℝ) (x : ℕ) :
    ContinuousAt (fun s ↦ steinKernelLp w hw_int s x) s₀ := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := √((unitIntervalWeightMeasure w).real Set.univ) *
    (Real.log 2 * 2 ^ max (s₀ + 1) 0) + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun {s} hs ↦ ?_⟩
  rw [lt_min_iff, Real.dist_eq] at hs
  rw [dist_eq_norm]
  have hmem : MemLp (fun t ↦ steinKernel s x t - steinKernel s₀ x t) 2
      (unitIntervalWeightMeasure w) :=
    (memLp_steinKernel w hw_int s x).sub (memLp_steinKernel w hw_int s₀ x)
  have htoLp : steinKernelLp w hw_int s x - steinKernelLp w hw_int s₀ x =
      hmem.toLp (fun t ↦ steinKernel s x t - steinKernel s₀ x t) := by
    ext1
    filter_upwards [Lp.coeFn_sub (steinKernelLp w hw_int s x) (steinKernelLp w hw_int s₀ x),
      coeFn_steinKernelLp w hw_int s x, coeFn_steinKernelLp w hw_int s₀ x,
      hmem.coeFn_toLp] with t hsub h1 h2 h3
    rw [hsub, Pi.sub_apply, h1, h2, h3]
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |steinKernel s x t - steinKernel s₀ x t| ≤
        (Real.log 2 * 2 ^ max (s₀ + 1) 0) * |s - s₀| := by
    have hmvt := (convex_Icc (s₀ - 1) (s₀ + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ steinKernel r x t) (f' := fun r ↦ steinKernelDeriv r x t)
      (C := Real.log 2 * 2 ^ max (s₀ + 1) 0)
      (x := s₀) (y := s)
      (fun r _ ↦ (hasDerivAt_steinKernel r x t).hasDerivWithinAt)
      (fun r hr ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_steinKernelDeriv_le r x ht).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le one_le_two (max_le_max_right 0 hr.2))
            (Real.log_pos one_lt_two).le))
      ⟨by linarith, by linarith⟩
      ⟨by linarith [(abs_lt.mp hs.1).1], by linarith [(abs_lt.mp hs.1).2]⟩
    simpa only [Real.norm_eq_abs] using hmvt
  rw [htoLp]
  calc ‖hmem.toLp (fun t ↦ steinKernel s x t - steinKernel s₀ x t)‖
      ≤ √((unitIntervalWeightMeasure w).real Set.univ) *
          ((Real.log 2 * 2 ^ max (s₀ + 1) 0) * |s - s₀|) :=
        norm_toLp_le_of_bound_limitNull hw_int hmem (by positivity) hpt
    _ ≤ M * |s - s₀| := by
        dsimp [M]; nlinarith [abs_nonneg (s - s₀)]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hs.2 hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Continuity of `s ↦ expectedSteinDerivLp w hw_int s` in `L^2_w([0, 1])` at every `s₀ > 1`. -/
theorem continuousAt_expectedSteinDerivLp {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {s₀ : ℝ} (hs₀ : 1 < s₀) :
    ContinuousAt (fun s ↦ expectedSteinDerivLp w hw_int s) s₀ := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  let r₀ : ℝ := (1 + s₀) / 2
  have hr₀_gt : 1 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < s₀ := by dsimp [r₀]; linarith
  let B₀ : ℝ := (Real.log 2) ^ 2 * 2 ^ max (s₀ + 1) 0
  have hsum1 : Summable fun k : ℕ ↦
      if k = 0 then 0 else Real.log (k : ℝ) * (k : ℝ) ^ (-r₀) :=
    (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal hr₀_gt 1).summable.congr fun k ↦ by
      split_ifs <;> simp
  have hsum0 : Summable fun k : ℕ ↦
      if k = 0 then 0 else (k : ℝ) ^ (-r₀) :=
    (hasSum_nat_rpow_neg_riemannZetaReal hr₀_gt).summable.congr fun k ↦ by
      split_ifs with hk
      · subst hk; simp [Real.zero_rpow (by linarith : -r₀ ≠ 0)]
      · rfl
  let L_num : ℝ := ∑' k : ℕ,
    (if k = 0 then 0 else (Real.log (k : ℝ) * (Real.log 2 * 2 ^ max (s₀ + 1) 0) + B₀) *
      (k : ℝ) ^ (-r₀))
  have hL_sum : Summable fun k : ℕ ↦
      if k = 0 then 0 else (Real.log (k : ℝ) * (Real.log 2 * 2 ^ max (s₀ + 1) 0) + B₀) *
        (k : ℝ) ^ (-r₀) := by
    refine ((hsum1.mul_left (Real.log 2 * 2 ^ max (s₀ + 1) 0)).add (hsum0.mul_left B₀)).congr
      fun k ↦ ?_
    split_ifs <;> ring
  have hL_nn : 0 ≤ L_num := tsum_nonneg fun k ↦ by
    split_ifs with hk
    · exact le_rfl
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have := Real.log_natCast_nonneg k
      positivity
  have hlip_num : ∀ s ∈ Set.Icc r₀ (s₀ + 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(∑' k : ℕ, (k : ℝ) ^ (-s) * steinKernelDeriv s k t) -
        (∑' k : ℕ, (k : ℝ) ^ (-s₀) * steinKernelDeriv s₀ k t)| ≤ L_num * |s - s₀| := by
    intro s hsI t ht
    have hs1 : 1 < s := hr₀_gt.trans_le hsI.1
    have hsumm (r : ℝ) (hr : r₀ ≤ r) :
        Summable fun k : ℕ ↦ (k : ℝ) ^ (-r) * steinKernelDeriv r k t := by
      refine Summable.of_norm_bounded
        ((hasSum_nat_rpow_neg_riemannZetaReal hr₀_gt).summable.mul_left
          (Real.log 2 * 2 ^ max r 0)) fun k ↦ ?_
      by_cases hk : k = 0
      · subst hk; simp [Real.zero_rpow (by linarith : -r ≠ 0),
          Real.zero_rpow (by linarith : -r₀ ≠ 0)]
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk_pos _), mul_comm]
        exact mul_le_mul (abs_steinKernelDeriv_le r k ht)
          (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk))
            (by linarith))
          (Real.rpow_nonneg hk_pos.le _) (by positivity)
    rw [← (hsumm s hsI.1).tsum_sub (hsumm s₀ hr₀_lt.le)]
    refine (norm_tsum_le_tsum_norm ((hsumm s hsI.1).sub (hsumm s₀ hr₀_lt.le)).norm).trans ?_
    rw [← tsum_mul_right]
    refine ((hsumm s hsI.1).sub (hsumm s₀ hr₀_lt.le)).norm.tsum_le_tsum
      (fun k ↦ ?_) (hL_sum.mul_right _)
    by_cases hk : k = 0
    · subst hk; simp [Real.zero_rpow (by linarith : -s ≠ 0), Real.zero_rpow (by linarith : -s₀ ≠ 0)]
    · simp only [hk, ↓reduceIte, Real.norm_eq_abs]
      have hk_ge : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmvt := (convex_Icc r₀ (s₀ + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r ↦ (k : ℝ) ^ (-r) * steinKernelDeriv r k t)
        (f' := fun r ↦ (k : ℝ) ^ (-r) *
          (-Real.log (k : ℝ) * steinKernelDeriv r k t + steinKernelSecondDeriv r k t))
        (C := (Real.log (k : ℝ) * (Real.log 2 * 2 ^ max (s₀ + 1) 0) + B₀) * (k : ℝ) ^ (-r₀))
        (x := s₀) (y := s)
        (fun r _ ↦ by
          have hd1 : HasDerivAt (fun y : ℝ ↦ (k : ℝ) ^ (-y))
              ((k : ℝ) ^ (-r) * (-Real.log (k : ℝ))) r :=
            ((hasDerivAt_id r).neg.const_rpow hk_pos).congr_deriv (by dsimp [id]; ring)
          exact ((hd1.mul (hasDerivAt_steinKernelDeriv r k t)).congr_deriv
            (by ring)).hasDerivWithinAt)
        (fun r hr ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk_pos _)]
          have hpow : (k : ℝ) ^ (-r) ≤ (k : ℝ) ^ (-r₀) :=
            Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk_ge) (by linarith [hr.1])
          have h2 : (2 : ℝ) ^ max r 0 ≤ (2 : ℝ) ^ max (s₀ + 1) 0 :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (max_le_max_right 0 hr.2)
          have hd1 : |steinKernelDeriv r k t| ≤ Real.log 2 * 2 ^ max (s₀ + 1) 0 :=
            (abs_steinKernelDeriv_le r k ht).trans
              (mul_le_mul_of_nonneg_left h2 (Real.log_pos one_lt_two).le)
          have hd2 : |steinKernelSecondDeriv r k t| ≤ B₀ := by
            dsimp [B₀]
            exact (abs_steinKernelSecondDeriv_le r k ht).trans
              (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
          have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
          have habs : |-Real.log (k : ℝ) * steinKernelDeriv r k t + steinKernelSecondDeriv r k t| ≤
              Real.log (k : ℝ) * (Real.log 2 * 2 ^ max (s₀ + 1) 0) + B₀ := by
            calc |-Real.log (k : ℝ) * steinKernelDeriv r k t + steinKernelSecondDeriv r k t|
                ≤ |-Real.log (k : ℝ) * steinKernelDeriv r k t| + |steinKernelSecondDeriv r k t| :=
                  abs_add_le _ _
              _ = Real.log (k : ℝ) * |steinKernelDeriv r k t| + |steinKernelSecondDeriv r k t| := by
                  rw [abs_mul, abs_neg, abs_of_nonneg hlog_nn]
              _ ≤ Real.log (k : ℝ) * (Real.log 2 * 2 ^ max (s₀ + 1) 0) + B₀ := by gcongr
          calc (k : ℝ) ^ (-r) * |-Real.log (k : ℝ) * steinKernelDeriv r k t +
                  steinKernelSecondDeriv r k t|
              ≤ (k : ℝ) ^ (-r₀) * (Real.log (k : ℝ) * (Real.log 2 * 2 ^ max (s₀ + 1) 0) + B₀) :=
                mul_le_mul hpow habs (abs_nonneg _) (Real.rpow_nonneg hk_pos.le _)
            _ = (Real.log (k : ℝ) * (Real.log 2 * 2 ^ max (s₀ + 1) 0) + B₀) * (k : ℝ) ^ (-r₀) := by
                ring)
        ⟨hr₀_lt.le, by linarith⟩ hsI
      simpa only [Real.norm_eq_abs] using hmvt
  have hexp_eq (r : ℝ) (hr : 1 < r) (t : ℝ) :
      expectedSteinDeriv r t =
        (riemannZetaReal r)⁻¹ * ∑' k : ℕ, (k : ℝ) ^ (-r) * steinKernelDeriv r k t := by
    rw [expectedSteinDeriv_def, zipfMeasure_eq_sum_dirac hr,
      integral_sum_dirac (zipfWeight_ne_top r)]
    simp_rw [smul_eq_mul, zipfWeight_toReal hr, zipfWeightReal_def, ← riemannZetaReal_def]
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ by ring
  have hzeta_cont : ContinuousAt (fun r ↦ (riemannZetaReal r)⁻¹) s₀ :=
    (hasDerivAt_riemannZetaReal hs₀).continuousAt.inv₀ (riemannZetaReal_pos hs₀).ne'
  let M_num : ℝ := riemannZetaReal r₀ * (Real.log 2 * 2 ^ max (s₀ + 1) 0) + 1
  have hMn : 0 < M_num := by
    have := riemannZetaReal_pos hr₀_gt
    positivity
  have hnum_bdd : ∀ s ∈ Set.Icc r₀ (s₀ + 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∑' k : ℕ, (k : ℝ) ^ (-s) * steinKernelDeriv s k t| ≤ M_num := by
    intro s hsI t ht
    have hs1 : 1 < s := hr₀_gt.trans_le hsI.1
    have h1 := abs_expectedSteinDeriv_le hs1 ht
    rw [hexp_eq s hs1 t, abs_mul, abs_of_pos (inv_pos.mpr (riemannZetaReal_pos hs1))] at h1
    have h2 : |∑' k : ℕ, (k : ℝ) ^ (-s) * steinKernelDeriv s k t| ≤
        riemannZetaReal s * (Real.log 2 * 2 ^ max s 0) :=
      (inv_mul_le_iff₀ (riemannZetaReal_pos hs1)).mp h1
    have hzeta_le : riemannZetaReal s ≤ riemannZetaReal r₀ := by
      rcases eq_or_lt_of_le hsI.1 with rfl | hlt
      · exact le_rfl
      · exact (strictAntiOn_riemannZetaReal (Set.mem_Ioi.mpr hr₀_gt)
          (Set.mem_Ioi.mpr hs1) hlt).le
    have hpow_le : (2 : ℝ) ^ max s 0 ≤ (2 : ℝ) ^ max (s₀ + 1) 0 :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (max_le_max_right 0 hsI.2)
    have hzr₀_nn : 0 ≤ riemannZetaReal r₀ := (riemannZetaReal_pos hr₀_gt).le
    calc |∑' k : ℕ, (k : ℝ) ^ (-s) * steinKernelDeriv s k t|
        ≤ riemannZetaReal s * (Real.log 2 * 2 ^ max s 0) := h2
      _ ≤ riemannZetaReal r₀ * (Real.log 2 * 2 ^ max (s₀ + 1) 0) := by gcongr
      _ ≤ M_num := by dsimp [M_num]; linarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M_scale : ℝ := √((unitIntervalWeightMeasure w).real Set.univ) + 1
  have hMs : 0 < M_scale := by positivity
  let η : ℝ := ε / M_scale
  have hη : 0 < η := div_pos hε hMs
  let L_tot : ℝ := (riemannZetaReal s₀)⁻¹ * L_num + 1
  have hLt : 0 < L_tot := by
    have := riemannZetaReal_pos hs₀
    positivity
  obtain ⟨δ_z, hδ_z, hzeta_close⟩ := Metric.continuousAt_iff.mp hzeta_cont (η / (2 * M_num))
    (by positivity)
  refine ⟨min (min (s₀ - r₀) 1) (min δ_z (η / (2 * L_tot))),
    lt_min (lt_min (sub_pos.mpr hr₀_lt) zero_lt_one) (lt_min hδ_z (by positivity)), fun {s} hs ↦ ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff, Real.dist_eq] at hs
  have hsI : s ∈ Set.Icc r₀ (s₀ + 1) :=
    ⟨by linarith [(abs_lt.mp hs.1.1).1], by linarith [(abs_lt.mp hs.1.2).2]⟩
  have hs1 : 1 < s := hr₀_gt.trans_le hsI.1
  rw [dist_eq_norm]
  have hmem : MemLp (fun t ↦ expectedSteinDeriv s t - expectedSteinDeriv s₀ t) 2
      (unitIntervalWeightMeasure w) :=
    (memLp_expectedSteinDeriv w hw_int s).sub (memLp_expectedSteinDeriv w hw_int s₀)
  have htoLp : expectedSteinDerivLp w hw_int s - expectedSteinDerivLp w hw_int s₀ =
      hmem.toLp (fun t ↦ expectedSteinDeriv s t - expectedSteinDeriv s₀ t) := by
    ext1
    filter_upwards
      [Lp.coeFn_sub (expectedSteinDerivLp w hw_int s) (expectedSteinDerivLp w hw_int s₀),
       coeFn_expectedSteinDerivLp w hw_int s, coeFn_expectedSteinDerivLp w hw_int s₀,
       hmem.coeFn_toLp] with t hsub h1 h2 h3
    rw [hsub, Pi.sub_apply, h1, h2, h3]
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |expectedSteinDeriv s t - expectedSteinDeriv s₀ t| ≤ η := by
    rw [hexp_eq s hs1 t, hexp_eq s₀ hs₀ t]
    set S₁ := ∑' k : ℕ, (k : ℝ) ^ (-s) * steinKernelDeriv s k t
    set S₀ := ∑' k : ℕ, (k : ℝ) ^ (-s₀) * steinKernelDeriv s₀ k t
    have hdecomp : (riemannZetaReal s)⁻¹ * S₁ - (riemannZetaReal s₀)⁻¹ * S₀ =
        (riemannZetaReal s₀)⁻¹ * (S₁ - S₀) +
          ((riemannZetaReal s)⁻¹ - (riemannZetaReal s₀)⁻¹) * S₁ := by
      ring
    rw [hdecomp]
    have ht1 : |(riemannZetaReal s₀)⁻¹ * (S₁ - S₀)| ≤ η / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (riemannZetaReal_pos hs₀))]
      calc (riemannZetaReal s₀)⁻¹ * |S₁ - S₀|
          ≤ (riemannZetaReal s₀)⁻¹ * (L_num * |s - s₀|) :=
            mul_le_mul_of_nonneg_left (hlip_num s hsI t ht)
              (inv_nonneg.mpr (riemannZetaReal_pos hs₀).le)
        _ ≤ L_tot * |s - s₀| := by
            dsimp [L_tot]; nlinarith [abs_nonneg (s - s₀), hL_nn]
        _ ≤ L_tot * (η / (2 * L_tot)) :=
            mul_le_mul_of_nonneg_left hs.2.2.le hLt.le
        _ = η / 2 := by field_simp [hLt.ne']
    have ht2 : |((riemannZetaReal s)⁻¹ - (riemannZetaReal s₀)⁻¹) * S₁| ≤ η / 2 := by
      have hz := hzeta_close (by simpa [Real.dist_eq] using hs.2.1)
      rw [Real.dist_eq] at hz
      rw [abs_mul]
      calc |(riemannZetaReal s)⁻¹ - (riemannZetaReal s₀)⁻¹| * |S₁|
          ≤ (η / (2 * M_num)) * M_num :=
            mul_le_mul hz.le (hnum_bdd s hsI t ht) (abs_nonneg _) (by positivity)
        _ = η / 2 := by field_simp [hMn.ne']
    linarith [abs_add_le ((riemannZetaReal s₀)⁻¹ * (S₁ - S₀))
      (((riemannZetaReal s)⁻¹ - (riemannZetaReal s₀)⁻¹) * S₁)]
  rw [htoLp]
  calc ‖hmem.toLp (fun t ↦ expectedSteinDeriv s t - expectedSteinDeriv s₀ t)‖
      ≤ √((unitIntervalWeightMeasure w).real Set.univ) * η :=
        norm_toLp_le_of_bound_limitNull hw_int hmem hη.le hpt
    _ < M_scale * η := mul_lt_mul_of_pos_right (by dsimp [M_scale]; linarith) hη
    _ = ε := by dsimp [η]; field_simp [hMs.ne']

/-- Continuity of `s ↦ limitNullSummandLp w hw_int s x` in `L^2_w([0, 1])` at every `s₀ > 1`. -/
theorem continuousAt_limitNullSummandLp {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {s₀ : ℝ} (hs₀ : 1 < s₀) (x : ℕ) :
    ContinuousAt (fun s ↦ limitNullSummandLp w hw_int s x) s₀ := by
  simp_rw [limitNullSummandLp_def]
  refine (continuousAt_steinKernelLp hw_int s₀ x).add ?_
  have hI : ContinuousAt (fun s ↦ (zetaFisherInfo s)⁻¹) s₀ :=
    (hasDerivAt_zetaFisherInfo hs₀).continuousAt.inv₀ (zetaFisherInfo_pos hs₀).ne'
  have hu : ContinuousAt (fun s ↦ zetaScore s x) s₀ :=
    continuousAt_const.add (hasDerivAt_negLogDerivZeta hs₀).continuousAt
  exact (hI.mul hu).smul (continuousAt_expectedSteinDerivLp hw_int hs₀)

/-- Uniform second- and third-moment domination for `limitNullSummandLp` across compact
parameter intervals `[r₀, s₀ + 1] ⊂ (1, ∞)` (`main.tex:432–442`). -/
theorem exists_uniform_bounds_limitNullSummandLp {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {s₀ : ℝ} (hs₀ : 1 < s₀) :
    ∃ (r₀ M₂ M₃ : ℝ) (g : ℕ → ℝ),
      1 < r₀ ∧ r₀ < s₀ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ Summable g ∧
      (∀ s ∈ Set.Icc r₀ (s₀ + 1), ∀ x : ℕ,
        zipfWeightReal s x * ‖limitNullSummandLp w hw_int s x‖ ^ 2 ≤ g x) ∧
      (∀ s ∈ Set.Icc r₀ (s₀ + 1),
        ∫ x : ℕ, ‖limitNullSummandLp w hw_int s x‖ ^ 2 ∂zipfMeasure s ≤ M₂) ∧
      (∀ s ∈ Set.Icc r₀ (s₀ + 1),
        Integrable (fun x : ℕ ↦ ‖limitNullSummandLp w hw_int s x‖ ^ 3) (zipfMeasure s)) ∧
      (∀ s ∈ Set.Icc r₀ (s₀ + 1),
        ∫ x : ℕ, ‖limitNullSummandLp w hw_int s x‖ ^ 3 ∂zipfMeasure s ≤ M₃) := by
  let r₀ : ℝ := (1 + s₀) / 2
  have hr₀_gt : 1 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < s₀ := by dsimp [r₀]; linarith
  have hcont_I : ContinuousOn zetaFisherInfo (Set.Icc r₀ (s₀ + 1)) :=
    fun s hs ↦ (hasDerivAt_zetaFisherInfo (hr₀_gt.trans_le hs.1)).continuousAt.continuousWithinAt
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨r₀, ⟨le_rfl, by linarith⟩⟩ hcont_I
  have hI_min_pos : 0 < zetaFisherInfo s_min :=
    zetaFisherInfo_pos (hr₀_gt.trans_le hs_min_mem.1)
  have hneg_r₀_pos : 0 < negLogDerivZeta r₀ := negLogDerivZeta_pos hr₀_gt
  have hzeta_s₁_pos : 0 < riemannZetaReal (s₀ + 1) := riemannZetaReal_pos (by linarith)
  let A₁ : ℝ := √((unitIntervalWeightMeasure w).real Set.univ) * (2 : ℝ) ^ max (s₀ + 1) 0
  let A₂ : ℝ := √((unitIntervalWeightMeasure w).real Set.univ) *
    (Real.log 2 * 2 ^ max (s₀ + 1) 0) * (zetaFisherInfo s_min)⁻¹
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hnorm_le : ∀ s ∈ Set.Icc r₀ (s₀ + 1), ∀ x : ℕ,
      ‖limitNullSummandLp w hw_int s x‖ ≤ A₁ + A₂ * (Real.log (x : ℝ) + negLogDerivZeta r₀) := by
    intro s hsI x
    have hs1 : 1 < s := hr₀_gt.trans_le hsI.1
    have h2 : (2 : ℝ) ^ max s 0 ≤ (2 : ℝ) ^ max (s₀ + 1) 0 :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (max_le_max_right 0 hsI.2)
    have hI_le : (zetaFisherInfo s)⁻¹ ≤ (zetaFisherInfo s_min)⁻¹ :=
      inv_anti₀ hI_min_pos (hs_min hsI)
    have hneg_le : negLogDerivZeta s ≤ negLogDerivZeta r₀ := by
      rcases eq_or_lt_of_le hsI.1 with rfl | hlt
      · exact le_rfl
      · exact (strictAntiOn_negLogDerivZeta (Set.mem_Ioi.mpr hr₀_gt)
          (Set.mem_Ioi.mpr hs1) hlt).le
    have hsc : |zetaScore s x| ≤ Real.log (x : ℝ) + negLogDerivZeta r₀ := by
      rw [zetaScore_def]
      calc |-Real.log (x : ℝ) + negLogDerivZeta s|
          ≤ |-Real.log (x : ℝ)| + |negLogDerivZeta s| := abs_add_le _ _
        _ = Real.log (x : ℝ) + negLogDerivZeta s := by
            rw [abs_neg, abs_of_nonneg (Real.log_natCast_nonneg x),
              abs_of_pos (negLogDerivZeta_pos hs1)]
        _ ≤ Real.log (x : ℝ) + negLogDerivZeta r₀ := by linarith
    have hsc_nn : 0 ≤ (zetaFisherInfo s)⁻¹ * |zetaScore s x| :=
      mul_nonneg (inv_nonneg.mpr (zetaFisherInfo_pos hs1).le) (abs_nonneg _)
    calc ‖limitNullSummandLp w hw_int s x‖
        ≤ √((unitIntervalWeightMeasure w).real Set.univ) *
            ((2 : ℝ) ^ max s 0 +
              (Real.log 2 * 2 ^ max s 0) * ((zetaFisherInfo s)⁻¹ * |zetaScore s x|)) :=
          norm_limitNullSummandLp_le w hw_int hs1 x
      _ ≤ √((unitIntervalWeightMeasure w).real Set.univ) *
            ((2 : ℝ) ^ max (s₀ + 1) 0 +
              (Real.log 2 * 2 ^ max (s₀ + 1) 0) *
                ((zetaFisherInfo s_min)⁻¹ * (Real.log (x : ℝ) + negLogDerivZeta r₀))) := by
          gcongr
      _ = A₁ + A₂ * (Real.log (x : ℝ) + negLogDerivZeta r₀) := by dsimp [A₁, A₂]; ring
  let g : ℕ → ℝ := fun x ↦
    if x = 0 then 0
    else ((A₁ + A₂ * (Real.log (x : ℝ) + negLogDerivZeta r₀)) ^ 2 /
      riemannZetaReal (s₀ + 1)) * (x : ℝ) ^ (-r₀)
  let g3 : ℕ → ℝ := fun x ↦
    if x = 0 then 0
    else ((A₁ + A₂ * (Real.log (x : ℝ) + negLogDerivZeta r₀)) ^ 3 /
      riemannZetaReal (s₀ + 1)) * (x : ℝ) ^ (-r₀)
  have hs_pow (m : ℕ) : Summable fun x : ℕ ↦
      if x = 0 then 0 else Real.log (x : ℝ) ^ m * (x : ℝ) ^ (-r₀) :=
    (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal hr₀_gt m).summable.congr fun x ↦ by
      split_ifs <;> simp
  have hg_sum : Summable g := by
    let B₀ := A₁ + A₂ * negLogDerivZeta r₀
    refine ((((hs_pow 0).mul_left (B₀ ^ 2)).add
      (((hs_pow 1).mul_left (2 * B₀ * A₂)).add
        ((hs_pow 2).mul_left (A₂ ^ 2)))).div_const (riemannZetaReal (s₀ + 1))).congr fun x ↦ ?_
    dsimp [g, B₀]; split_ifs <;> simp; ring
  have hg3_sum : Summable g3 := by
    let B₀ := A₁ + A₂ * negLogDerivZeta r₀
    refine (((((hs_pow 0).mul_left (B₀ ^ 3)).add
      ((hs_pow 1).mul_left (3 * B₀ ^ 2 * A₂))).add
      (((hs_pow 2).mul_left (3 * B₀ * A₂ ^ 2)).add
        ((hs_pow 3).mul_left (A₂ ^ 3)))).div_const (riemannZetaReal (s₀ + 1))).congr fun x ↦ ?_
    dsimp [g3, B₀]; split_ifs <;> simp; ring
  have hw_le (s : ℝ) (hsI : s ∈ Set.Icc r₀ (s₀ + 1)) (x : ℕ) :
      zipfWeightReal s x ≤ if x = 0 then 0 else (x : ℝ) ^ (-r₀) / riemannZetaReal (s₀ + 1) := by
    have hs1 : 1 < s := hr₀_gt.trans_le hsI.1
    rcases eq_or_ne x 0 with rfl | hx
    · simp [zipfWeightReal_zero (by linarith : s ≠ 0)]
    · simp only [hx, ↓reduceIte, zipfWeightReal_def, ← riemannZetaReal_def]
      have hx_ge : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx
      have hpow : (x : ℝ) ^ (-s) ≤ (x : ℝ) ^ (-r₀) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx_ge) (by linarith [hsI.1])
      have hzeta_ge : riemannZetaReal (s₀ + 1) ≤ riemannZetaReal s := by
        rcases eq_or_lt_of_le hsI.2 with rfl | hlt
        · exact le_rfl
        · exact (strictAntiOn_riemannZetaReal (Set.mem_Ioi.mpr hs1)
            (Set.mem_Ioi.mpr (by linarith)) hlt).le
      exact div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg x) _) hpow hzeta_s₁_pos hzeta_ge
  have hg_dom : ∀ s ∈ Set.Icc r₀ (s₀ + 1), ∀ x : ℕ,
      zipfWeightReal s x * ‖limitNullSummandLp w hw_int s x‖ ^ 2 ≤ g x := by
    intro s hsI x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [g, zipfWeightReal_zero (by linarith [hr₀_gt.trans_le hsI.1] : s ≠ 0)]
    · dsimp [g]; simp only [hx, ↓reduceIte]
      have h1 := hw_le s hsI x; simp only [hx, ↓reduceIte] at h1
      have h2 : ‖limitNullSummandLp w hw_int s x‖ ^ 2 ≤
          (A₁ + A₂ * (Real.log (x : ℝ) + negLogDerivZeta r₀)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hnorm_le s hsI x) 2
      calc zipfWeightReal s x * ‖limitNullSummandLp w hw_int s x‖ ^ 2
          ≤ ((x : ℝ) ^ (-r₀) / riemannZetaReal (s₀ + 1)) *
              (A₁ + A₂ * (Real.log (x : ℝ) + negLogDerivZeta r₀)) ^ 2 :=
            mul_le_mul h1 h2 (sq_nonneg _) (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _)
              hzeta_s₁_pos.le)
        _ = ((A₁ + A₂ * (Real.log (x : ℝ) + negLogDerivZeta r₀)) ^ 2 /
              riemannZetaReal (s₀ + 1)) * (x : ℝ) ^ (-r₀) := by ring
  have hg3_dom : ∀ s ∈ Set.Icc r₀ (s₀ + 1), ∀ x : ℕ,
      zipfWeightReal s x * ‖limitNullSummandLp w hw_int s x‖ ^ 3 ≤ g3 x := by
    intro s hsI x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [g3, zipfWeightReal_zero (by linarith [hr₀_gt.trans_le hsI.1] : s ≠ 0)]
    · dsimp [g3]; simp only [hx, ↓reduceIte]
      have h1 := hw_le s hsI x; simp only [hx, ↓reduceIte] at h1
      have h2 : ‖limitNullSummandLp w hw_int s x‖ ^ 3 ≤
          (A₁ + A₂ * (Real.log (x : ℝ) + negLogDerivZeta r₀)) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) (hnorm_le s hsI x) 3
      calc zipfWeightReal s x * ‖limitNullSummandLp w hw_int s x‖ ^ 3
          ≤ ((x : ℝ) ^ (-r₀) / riemannZetaReal (s₀ + 1)) *
              (A₁ + A₂ * (Real.log (x : ℝ) + negLogDerivZeta r₀)) ^ 3 :=
            mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) 3)
              (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _) hzeta_s₁_pos.le)
        _ = ((A₁ + A₂ * (Real.log (x : ℝ) + negLogDerivZeta r₀)) ^ 3 /
              riemannZetaReal (s₀ + 1)) * (x : ℝ) ^ (-r₀) := by ring
  have hint3_zipf : ∀ s ∈ Set.Icc r₀ (s₀ + 1),
      Integrable (fun x : ℕ ↦ ‖limitNullSummandLp w hw_int s x‖ ^ 3) (zipfMeasure s) := by
    intro s hsI
    have hs1 : 1 < s := hr₀_gt.trans_le hsI.1
    rw [zipfMeasure_eq_sum_dirac hs1, integrable_sum_dirac_iff (zipfWeight_ne_top s)]
    simp_rw [zipfWeight_toReal hs1, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    exact Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (zipfWeightReal_nonneg hs1 _) (pow_nonneg (norm_nonneg _) 3))
      (hg3_dom s hsI) hg3_sum
  refine ⟨r₀, ∑' x : ℕ, g x, ∑' x : ℕ, g3 x, g, hr₀_gt, hr₀_lt,
    tsum_nonneg fun x ↦ by dsimp [g]; split_ifs <;> positivity,
    tsum_nonneg fun x ↦ by dsimp [g3]; split_ifs <;> positivity,
    hg_sum, hg_dom, ?_, hint3_zipf, ?_⟩
  · intro s hsI
    have hs1 : 1 < s := hr₀_gt.trans_le hsI.1
    rw [zipfMeasure_eq_sum_dirac hs1, integral_sum_dirac (zipfWeight_ne_top s)]
    simp_rw [smul_eq_mul, zipfWeight_toReal hs1]
    exact (Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (zipfWeightReal_nonneg hs1 _) (sq_nonneg _))
      (hg_dom s hsI) hg_sum).tsum_le_tsum (hg_dom s hsI) hg_sum
  · intro s hsI
    have hs1 : 1 < s := hr₀_gt.trans_le hsI.1
    rw [zipfMeasure_eq_sum_dirac hs1, integral_sum_dirac (zipfWeight_ne_top s)]
    simp_rw [smul_eq_mul, zipfWeight_toReal hs1]
    exact (Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (zipfWeightReal_nonneg hs1 _) (pow_nonneg (norm_nonneg _) 3))
      (hg3_dom s hsI) hg3_sum).tsum_le_tsum (hg3_dom s hsI) hg3_sum

end ContinuityAndMoments

end Papers.arxiv_2512_24128
