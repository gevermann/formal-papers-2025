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

public import Papers.arxiv_2512_24128.ZetaScoreAndKernels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.StrongLaw

/-!
# Omnibus Consistency of the Zeta Goodness-of-Fit Test (Theorem 2.3 and Remark 2.4)

Formalizes Section 2.2 (`main.tex`, lines 587–614) of Bruno Ebner
and Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution with unknown parameter*
(`arXiv:2512.24128`):

1. **Asymptotic consistency limit `Λ_{s₀, w}`**: definition `consistencyLimit`, nonnegativity,
   vanishing under `zipfMeasure s₀`, continuity of `t ↦ E_P[h_{s₀}(X, t)]` on `[0, 1]`, and strict
   positivity `0 < Λ_{s₀, w}` whenever `P ≠ zipfMeasure s₀` and `w > 0` a.e. on `[0, 1]`.
2. **Omnibus consistency**: first-order perturbation bounds for
   `steinKernel` in `s` and `t`, uniform-in-`t` strong law of large numbers for empirical Stein
   means over `[0, 1]`, and Fatou's lemma yielding `liminf_{n → ∞} T_n / n ≥ Λ_{s₀, w}` a.s.
3. **Remark 2.4 (Kullback–Leibler / expected log-likelihood and fixed-alternative MLE limit)**:
   definition `expectedZetaLogLik`, unique maximizer `s₀ > 1` solving `-ζ'(s₀)/ζ(s₀) = E_P[log X]`,
   and almost-sure convergence `s_hat_n → s₀` under fixed alternatives.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_24128

/-! ### 1. Asymptotic Consistency Limit `Λ_{s₀, w}` -/

section ConsistencyLimit

/-- The asymptotic consistency limit `Λ_{s₀, w} = ∫_[0, 1] (E_P[h_{s₀}(X, t)])^2 w(t) dt`
appearing in Theorem 2.3. -/
def consistencyLimit (w : ℝ → ℝ) (s₀ : ℝ) (P : Measure ℕ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, (∫ x : ℕ, steinKernel s₀ x t ∂P) ^ 2 * w t

/-- Definitional formula for `consistencyLimit`. -/
theorem consistencyLimit_def (w : ℝ → ℝ) (s₀ : ℝ) (P : Measure ℕ) :
    consistencyLimit w s₀ P =
      ∫ t in Set.Icc (0 : ℝ) 1, (∫ x : ℕ, steinKernel s₀ x t ∂P) ^ 2 * w t := rfl

/-- For any weight `w ≥ 0` on `[0, 1]`, the consistency limit `Λ_{s₀, w}` is nonnegative. -/
theorem consistencyLimit_nonneg {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (s₀ : ℝ) (P : Measure ℕ) : 0 ≤ consistencyLimit w s₀ P := by
  rw [consistencyLimit_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact mul_nonneg (sq_nonneg _) (hw_nonneg t ht)

/-- Under the null distribution `P = zipfMeasure s₀` (`s₀ > 1`), `Λ_{s₀, w} = 0`. -/
theorem consistencyLimit_zipfMeasure (w : ℝ → ℝ) {s₀ : ℝ} (hs₀ : 1 < s₀) :
    consistencyLimit w s₀ (zipfMeasure s₀) = 0 := by
  have := isProbabilityMeasure_zipfMeasure hs₀
  rw [consistencyLimit_def]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
    have hker := (forall_integral_steinKernel_eq_zero_iff
      (zipfMeasure_singleton_zero s₀) hs₀).mpr rfl t ht
    simp [hker]

/-- For any finite measure `P : Measure ℕ`, `t ↦ E_P[h_{s₀}(X, t)]` is continuous on `[0, 1]`. -/
theorem continuousOn_integral_steinKernel {P : Measure ℕ} [IsFiniteMeasure P] (s₀ : ℝ) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℕ, steinKernel s₀ x t ∂P) (Set.Icc (0 : ℝ) 1) := by
  intro t₀ _
  refine continuousWithinAt_of_dominated (bound := fun _ : ℕ ↦ (2 : ℝ) ^ max s₀ 0)
    (Eventually.of_forall fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) ?_
    (integrable_const _)
    (Eventually.of_forall fun x ↦ (continuous_steinKernel s₀ x).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_steinKernel_le s₀ x ht

private lemma integrableOn_mul_of_continuousOn {g w : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hw : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) :
    IntegrableOn (fun t ↦ g t * w t) (Set.Icc (0 : ℝ) 1) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact hw.bdd_mul (hg.aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-- **Strict positivity under alternatives (`0 < Λ_{s₀, w}`).** If `P` is a probability measure on
`ℕ` with `P {0} = 0`, `s₀ > 1`, `P ≠ zipfMeasure s₀`, and `w` is integrable, nonnegative, and
almost everywhere strictly positive on `[0, 1]`, then `0 < consistencyLimit w s₀ P`. -/
theorem consistencyLimit_pos_of_ne_zipfMeasure {P : Measure ℕ} [IsProbabilityMeasure P]
    (hP0 : P {0} = 0) {s₀ : ℝ} (hs₀ : 1 < s₀) (hP_ne : P ≠ zipfMeasure s₀)
    {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t) :
    0 < consistencyLimit w s₀ P := by
  have hnot_all : ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ x : ℕ, steinKernel s₀ x t ∂P = 0 := by
    rwa [forall_integral_steinKernel_eq_zero_iff hP0 hs₀]
  push Not at hnot_all
  obtain ⟨t₀, ht₀, hne⟩ := hnot_all
  let g : ℝ → ℝ := fun t ↦ (∫ x : ℕ, steinKernel s₀ x t ∂P) ^ 2
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_integral_steinKernel s₀).pow 2
  obtain ⟨δ, _, hball⟩ := Metric.continuousWithinAt_iff.mp (hg_cont t₀ ht₀) (g t₀)
    (sq_pos_of_ne_zero hne)
  rw [consistencyLimit_def, integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Icc
      fun t ht ↦ mul_nonneg (sq_nonneg _) (hw_nonneg t ht))
    (integrableOn_mul_of_continuousOn hg_cont hw_int)]
  set I : Set ℝ := Set.Ioo (max 0 (t₀ - δ / 2)) (min 1 (t₀ + δ / 2))
  have hI_lt : max 0 (t₀ - δ / 2) < min 1 (t₀ + δ / 2) := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hI_sub_Icc : I ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨(le_max_left 0 _).trans ht.1.le, ht.2.le.trans (min_le_left 1 _)⟩
  have hI_sub_ball : I ⊆ Metric.ball t₀ δ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hlo := (le_max_right 0 (t₀ - δ / 2)).trans_lt ht.1
    have hhi := ht.2.trans_le (min_le_right 1 (t₀ + δ / 2))
    exact ⟨by linarith, by linarith⟩
  have hae_sub : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      t ∈ I → t ∈ Function.support (fun u ↦ g u * w u) := by
    filter_upwards [hw_pos] with t hwt htI
    have hdist := hball (hI_sub_Icc htI) (hI_sub_ball htI)
    rw [Real.dist_eq, abs_lt] at hdist; exact (mul_pos (by linarith) hwt).ne'
  calc 0 < volume I := Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hI_lt)
    _ = (volume.restrict (Set.Icc (0 : ℝ) 1)) I := by
          rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hI_sub_Icc]
    _ ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)) (Function.support (fun u ↦ g u * w u)) :=
          measure_mono_ae hae_sub

end ConsistencyLimit

/-! ### 2. Perturbation Bounds and Omnibus Consistency -/

section OmnibusConsistency

/-- First-order parameter Lipschitz bound for `steinKernel`: for `t ∈ [0, 1]`,
`|h_{s₁}(x, t) - h_{s₀}(x, t)| ≤ (log 2 · 2 ^ max(max(s₀, s₁), 0)) |s₁ - s₀|`. -/
theorem abs_steinKernel_sub_le (s₀ s₁ : ℝ) (x : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |steinKernel s₁ x t - steinKernel s₀ x t| ≤
      (Real.log 2 * 2 ^ max (max s₀ s₁) 0) * |s₁ - s₀| := by
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hbound : ∀ u ∈ segment ℝ s₀ s₁,
      ‖steinKernelDeriv u x t‖ ≤ Real.log 2 * 2 ^ max (max s₀ s₁) 0 := fun u hu ↦ by
    rw [Real.norm_eq_abs]
    have hu_le : u ≤ max s₀ s₁ :=
      (Set.mem_uIcc.mp (segment_subset_uIcc s₀ s₁ hu)).elim
        (fun h ↦ h.2.trans (le_max_right s₀ s₁)) (fun h ↦ h.2.trans (le_max_left s₀ s₁))
    exact (abs_steinKernelDeriv_le u x ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two (max_le_max_right 0 hu_le)) hlog2)
  have hmv := (convex_segment s₀ s₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hasDerivAt_steinKernel u x t).hasDerivWithinAt) hbound
    (left_mem_segment ℝ s₀ s₁) (right_mem_segment ℝ s₀ s₁)
  simpa only [Real.norm_eq_abs] using hmv

private lemma abs_deriv_one_sub_mul_pow_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |-t ^ k + (1 - t) * ((k : ℝ) * t ^ (k - 1))| ≤ (k : ℝ) + 1 := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h1t1 : 1 - t ≤ 1 := sub_le_self 1 ht0
  calc _ ≤ |-t ^ k| + |(1 - t) * ((k : ℝ) * t ^ (k - 1))| := abs_add_le _ _
    _ = t ^ k + (1 - t) * ((k : ℝ) * t ^ (k - 1)) := by
        rw [abs_neg, abs_of_nonneg (pow_nonneg ht0 k),
          abs_of_nonneg (mul_nonneg h1t0 (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg ht0 _)))]
    _ ≤ 1 + 1 * ((k : ℝ) * 1) := by gcongr <;> exact pow_le_one₀ ht0 ht1
    _ = (k : ℝ) + 1 := by ring

/-- Argument Lipschitz bound in `t ∈ [0, 1]` for `steinKernel`:
`|h_{s₀}(x, t₁) - h_{s₀}(x, t₂)| ≤ (2 ^ max(s₀, 0) + 2) · x · |t₁ - t₂|`. -/
theorem abs_steinKernel_sub_apply_le (s₀ : ℝ) (x : ℕ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    |steinKernel s₀ x t₁ - steinKernel s₀ x t₂| ≤
      (2 ^ max s₀ 0 + 2) * (x : ℝ) * |t₁ - t₂| := by
  have h2nn : (0 : ℝ) ≤ 2 ^ max s₀ 0 := Real.rpow_nonneg zero_le_two _
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  rcases eq_or_ne x 1 with rfl | hx1
  · simp only [steinKernel_one, Nat.cast_one, mul_one]
    have habs : |t₁ + t₂ - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ht₁.1, ht₂.1], by linarith [ht₁.2, ht₂.2]⟩
    rw [show (-t₁ * (1 - t₁)) - (-t₂ * (1 - t₂)) = (t₁ - t₂) * (t₁ + t₂ - 1) by ring, abs_mul]
    calc _ ≤ |t₁ - t₂| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ ≤ (2 ^ max s₀ 0 + 2) * |t₁ - t₂| := by nlinarith [abs_nonneg (t₁ - t₂)]
  · have hx2 : 2 ≤ x := by omega
    let m : ℕ := x - 1
    let r : ℝ := ((x : ℝ) / ((x : ℝ) - 1)) ^ s₀
    have hr0 : 0 ≤ r := Real.rpow_nonneg (zero_lt_one.trans (ratio_bounds_of_two_le hx2).1).le s₀
    have hr_le : r ≤ 2 ^ max s₀ 0 := ratio_rpow_le_two_rpow_max s₀ hx2
    let g : ℝ → ℝ := fun t ↦ r * ((1 - t) * t ^ m) - (1 - t) * t ^ (m + 1)
    have hg_eq : ∀ t : ℝ, g t = steinKernel s₀ x t := fun t ↦ by
      rw [steinKernel_of_two_le s₀ hx2 t]; dsimp [g, m, r]; rw [pow_succ]; ring
    have hg_deriv : ∀ t : ℝ, HasDerivAt g
        (r * (-t ^ m + (1 - t) * ((m : ℝ) * t ^ (m - 1))) -
          (-t ^ (m + 1) + (1 - t) * (((m + 1 : ℕ) : ℝ) * t ^ ((m + 1) - 1)))) t := fun t ↦ by
      have hd1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul (hasDerivAt_pow m t)
      have hd2 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul
        (hasDerivAt_pow (m + 1) t)
      exact (((hd1.const_mul r).sub hd2).congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hbound : ∀ t ∈ segment ℝ t₁ t₂,
        ‖r * (-t ^ m + (1 - t) * ((m : ℝ) * t ^ (m - 1))) -
          (-t ^ (m + 1) + (1 - t) * (((m + 1 : ℕ) : ℝ) * t ^ ((m + 1) - 1)))‖ ≤
          (2 ^ max s₀ 0 + 2) * (x : ℝ) := fun t ht_seg ↦ by
      have ht_icc := (convex_Icc (0 : ℝ) 1).segment_subset ht₁ ht₂ ht_seg
      rw [Real.norm_eq_abs]
      have hm1 : (m : ℝ) + 1 = (x : ℝ) := by
        dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ x)]; push_cast; ring
      have hm2 : ((m + 1 : ℕ) : ℝ) + 1 ≤ 2 * (x : ℝ) := by
        push_cast; linarith [show (2 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx2]
      calc _ ≤ |r * (-t ^ m + (1 - t) * ((m : ℝ) * t ^ (m - 1)))| +
              |-t ^ (m + 1) + (1 - t) * (((m + 1 : ℕ) : ℝ) * t ^ ((m + 1) - 1))| := abs_sub _ _
        _ ≤ r * ((m : ℝ) + 1) + (((m + 1 : ℕ) : ℝ) + 1) := by
            rw [abs_mul, abs_of_nonneg hr0]
            exact add_le_add (mul_le_mul_of_nonneg_left (abs_deriv_one_sub_mul_pow_le ht_icc m) hr0)
              (abs_deriv_one_sub_mul_pow_le ht_icc (m + 1))
        _ ≤ (2 ^ max s₀ 0) * (x : ℝ) + 2 * (x : ℝ) := by
            rw [hm1]; exact add_le_add (mul_le_mul_of_nonneg_right hr_le (Nat.cast_nonneg x)) hm2
        _ = (2 ^ max s₀ 0 + 2) * (x : ℝ) := by ring
    have hmv := (convex_segment t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) hbound
      (left_mem_segment ℝ t₁ t₂) (right_mem_segment ℝ t₁ t₂)
    simpa only [hg_eq, Real.norm_eq_abs, abs_sub_comm] using hmv

private lemma strong_law_ae_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Measure ℕ} {X : ℕ → Ω → ℕ} (hindep : iIndepFun X μ) (hX_law : ∀ j, HasLaw (X j) P μ)
    {f : ℕ → ℝ} (hf_int : Integrable f P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f (X j.1 ω)) atTop
      (𝓝 (∫ x : ℕ, f x ∂P)) := by
  have hf_meas : Measurable f := Measurable.of_discrete
  have hint0 : Integrable (fun ω ↦ f (X 0 ω)) μ := (hX_law 0).integrable_comp hf_int
  have hindep' : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) fun j ω ↦ f (X j ω)) := fun i j hij ↦
    (hindep.indepFun hij).comp hf_meas hf_meas
  have hident : ∀ j, IdentDistrib (fun ω ↦ f (X j ω)) (fun ω ↦ f (X 0 ω)) μ μ := fun j ↦
    ((hX_law j).identDistrib (hX_law 0)).comp hf_meas
  have hmean : ∫ ω, f (X 0 ω) ∂μ = ∫ x : ℕ, f x ∂P :=
    (hX_law 0).integral_comp hf_int.aestronglyMeasurable
  filter_upwards [ProbabilityTheory.strong_law_ae_real (fun j ω ↦ f (X j ω))
    hint0 hindep' hident] with ω hω
  rw [hmean] at hω
  exact hω.congr fun n ↦ by rw [div_eq_inv_mul, ← Fin.sum_univ_eq_sum_range]

private lemma testStatistic_div_eq_integral (w : ℝ → ℝ) (n : ℕ) (s : ℝ) (Y : Fin n → ℕ) :
    testStatistic w n s Y / (n : ℝ) =
      ∫ t in Set.Icc (0 : ℝ) 1, ((n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel s (Y j) t) ^ 2 * w t := by
  rw [testStatistic_def, div_eq_inv_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [empiricalSteinProcess_def, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_pow]; ring

private lemma exists_rat_mem_Icc_abs_sub_lt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ |(q : ℝ) - t| < δ := by
  have hlt : max 0 (t - δ / 2) < min 1 (t + δ / 2) := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  refine ⟨q, ⟨(le_max_left 0 _).trans hq1.le, hq2.le.trans (min_le_left 1 _)⟩, abs_lt.mpr ?_⟩
  have h1 := (le_max_right 0 (t - δ / 2)).trans_lt hq1
  have h2 := hq2.trans_le (min_le_right 1 (t + δ / 2))
  exact ⟨by linarith, by linarith⟩

private lemma abs_empiricalMean_sub_s_le {n : ℕ} {s₀ s₁ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hs : |s₁ - s₀| < 1) (Y : Fin n → ℕ) :
    |(n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel s₁ (Y j) t -
      (n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel s₀ (Y j) t| ≤
      (Real.log 2 * 2 ^ max (s₀ + 1) 0 + 1) * |s₁ - s₀| := by
  set C : ℝ := Real.log 2 * 2 ^ max (s₀ + 1) 0 + 1
  have hexp : max (max s₀ s₁) 0 ≤ max (s₀ + 1) 0 :=
    max_le_max_right 0 (max_le (by linarith) (by linarith [(abs_lt.mp hs).2]))
  have hpow : (2 : ℝ) ^ max (max s₀ s₁) 0 ≤ (2 : ℝ) ^ max (s₀ + 1) 0 :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, |steinKernel s₁ (Y j) t - steinKernel s₀ (Y j) t| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, C * |s₁ - s₀| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        have hle := (abs_steinKernel_sub_le s₀ s₁ (Y j) ht).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (Real.log_pos one_lt_two).le) (abs_nonneg _))
        exact hle.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _))
    _ ≤ C * |s₁ - s₀| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        rcases eq_or_ne n 0 with rfl | hn0
        · simp only [CharP.cast_eq_zero, inv_zero, zero_mul]; positivity
        · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), one_mul]

private lemma abs_empiricalMean_sub_t_le {n : ℕ} {s₀ t q : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (Y : Fin n → ℕ) :
    |(n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel s₀ (Y j) t -
      (n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel s₀ (Y j) q| ≤
      ((2 ^ max s₀ 0 + 2) * ((n : ℝ)⁻¹ * ∑ j : Fin n, (Y j : ℝ))) * |q - t| := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, |steinKernel s₀ (Y j) t - steinKernel s₀ (Y j) q| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, (2 ^ max s₀ 0 + 2) * (Y j : ℝ) * |t - q| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          abs_steinKernel_sub_apply_le s₀ (Y j) ht hq) (by positivity)
    _ = ((2 ^ max s₀ 0 + 2) * ((n : ℝ)⁻¹ * ∑ j : Fin n, (Y j : ℝ))) * |q - t| := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, abs_sub_comm]; ring

/-- **Theorem 2.3 (`\label{thm:consistency}`, `ENNReal`-valued `liminf`).** For an i.i.d. sequence
`(X_n)` with law `P` on `ℕ` having finite first moment `E_P[X] < ∞`, a weight `w ≥ 0` integrable on
`[0, 1]`, and an estimator sequence `s_hat_n → s₀` almost surely,
`liminf_{n → ∞} T_n / n ≥ Λ_{s₀, w}` almost surely. -/
theorem liminf_testStatistic_div_atTop_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Measure ℕ} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X μ) (hX_law : ∀ j, HasLaw (X j) P μ)
    (hX_int : Integrable (fun x : ℕ ↦ (x : ℝ)) P)
    {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {s_hat : ℕ → Ω → ℝ} {s₀ : ℝ} (hs_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ s_hat n ω) atTop (𝓝 s₀)) :
    ∀ᵐ ω ∂μ, ENNReal.ofReal (consistencyLimit w s₀ P) ≤
      Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal (testStatistic w n (s_hat n ω) (fun j : Fin n ↦ X j.1 ω) / (n : ℝ)))
        atTop := by
  have hker_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (fun x : ℕ ↦ steinKernel s₀ x t) P :=
    fun t ht ↦ Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (2 ^ max s₀ 0)
      (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using abs_steinKernel_le s₀ x ht)
  have h_rat : ∀ᵐ ω ∂μ, ∀ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel s₀ (X j.1 ω) (q : ℝ)) atTop
        (𝓝 (∫ x : ℕ, steinKernel s₀ x (q : ℝ) ∂P)) := by
    rw [ae_all_iff]; intro q
    by_cases hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1
    · filter_upwards [strong_law_ae_of_hasLaw hindep hX_law (hker_int (q : ℝ) hq)] with ω hω _
      exact hω
    · exact Eventually.of_forall fun _ hq' ↦ absurd hq' hq
  filter_upwards [h_rat, strong_law_ae_of_hasLaw hindep hX_law hX_int, hs_ae] with
    ω hω_rat hω_X1 hω_s
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hω_X1).subset_ball 0
  have hX_mean_nn : 0 ≤ ∫ x : ℕ, (x : ℝ) ∂P := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  let L : ℝ := (2 ^ max s₀ 0 + 2) * max B (∫ x : ℕ, (x : ℝ) ∂P) + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ (2 ^ max s₀ 0 + 2) * max B (∫ x : ℕ, (x : ℝ) ∂P) :=
      mul_nonneg (by positivity) (hX_mean_nn.trans (le_max_right _ _))
    linarith
  let C_s : ℝ := Real.log 2 * 2 ^ max (s₀ + 1) 0 + 1
  have hCs_pos : 0 < C_s := by positivity
  have h_ptwise : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel (s_hat n ω) (X j.1 ω) t) atTop
        (𝓝 (∫ x : ℕ, steinKernel s₀ x t ∂P)) := by
    intro t ht; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨q, hq_icc, hq_dist⟩ := exists_rat_mem_Icc_abs_sub_lt ht (div_pos hε (by positivity :
      (0 : ℝ) < 4 * L))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hω_rat q hq_icc) (ε / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hω_s (min 1 (ε / (4 * C_s)))
      (lt_min zero_lt_one (div_pos hε (by positivity)))
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp_rw [Real.dist_eq] at hN₁ hN₂ ⊢
    have hn1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
    have hn2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
    have hBn : (n : ℝ)⁻¹ * ∑ j : Fin n, (X j.1 ω : ℝ) ≤ B := by
      have := hB (Set.mem_range_self n)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this.le
    have hterm1 : |(n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel (s_hat n ω) (X j.1 ω) t -
        (n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel s₀ (X j.1 ω) t| < ε / 4 :=
      (abs_empiricalMean_sub_s_le ht (hn2.trans_le (min_le_left _ _)) _).trans_lt
        ((mul_lt_mul_of_pos_left (hn2.trans_le (min_le_right _ _)) hCs_pos).trans_eq
          (by field_simp [hCs_pos.ne']))
    have hterm2 : |(n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel s₀ (X j.1 ω) t -
        (n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel s₀ (X j.1 ω) (q : ℝ)| < ε / 4 := by
      have h1 : (2 ^ max s₀ 0 + 2) * ((n : ℝ)⁻¹ * ∑ j : Fin n, (X j.1 ω : ℝ)) ≤ L := by
        have h2 := mul_le_mul_of_nonneg_left
          (hBn.trans (le_max_left B (∫ x : ℕ, (x : ℝ) ∂P)))
          (by positivity : (0 : ℝ) ≤ 2 ^ max s₀ 0 + 2)
        dsimp [L]; linarith
      exact ((abs_empiricalMean_sub_t_le ht hq_icc _).trans
        (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))).trans_lt
        ((mul_lt_mul_of_pos_left hq_dist hL_pos).trans_eq (by field_simp [hL_pos.ne']))
    have hterm4 : |∫ x : ℕ, steinKernel s₀ x (q : ℝ) ∂P -
        ∫ x : ℕ, steinKernel s₀ x t ∂P| < ε / 4 := by
      rw [← integral_sub (hker_int (q : ℝ) hq_icc) (hker_int t ht)]
      have h1 : |∫ x : ℕ, (steinKernel s₀ x (q : ℝ) - steinKernel s₀ x t) ∂P| ≤
          L * |(q : ℝ) - t| :=
        abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ abs_nonneg _) ((hX_int.const_mul _).mul_const _)
          (Eventually.of_forall fun x ↦ abs_steinKernel_sub_apply_le s₀ x hq_icc ht)).trans (by
            rw [integral_mul_const, integral_const_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have h2 := mul_le_mul_of_nonneg_left (le_max_right B (∫ x : ℕ, (x : ℝ) ∂P))
              (by positivity : (0 : ℝ) ≤ 2 ^ max s₀ 0 + 2)
            dsimp [L]; linarith))
      exact h1.trans_lt ((mul_lt_mul_of_pos_left hq_dist hL_pos).trans_eq
        (by field_simp [hL_pos.ne']))
    let a₁ := (n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel (s_hat n ω) (X j.1 ω) t
    let a₂ := (n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel s₀ (X j.1 ω) t
    let a₃ := (n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel s₀ (X j.1 ω) (q : ℝ)
    let a₄ := ∫ x : ℕ, steinKernel s₀ x (q : ℝ) ∂P
    let a₅ := ∫ x : ℕ, steinKernel s₀ x t ∂P
    have heq : a₁ - a₅ = (a₁ - a₂) + ((a₂ - a₃) + ((a₃ - a₄) + (a₄ - a₅))) := by ring
    change |a₁ - a₅| < ε
    rw [heq]
    linarith [abs_add_le (a₁ - a₂) ((a₂ - a₃) + ((a₃ - a₄) + (a₄ - a₅))),
      abs_add_le (a₂ - a₃) ((a₃ - a₄) + (a₄ - a₅)), abs_add_le (a₃ - a₄) (a₄ - a₅),
      show |a₁ - a₂| < ε / 4 from hterm1, show |a₂ - a₃| < ε / 4 from hterm2,
      show |a₃ - a₄| < ε / 4 from hn1, show |a₄ - a₅| < ε / 4 from hterm4]
  let μ_w : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let f : ℕ → ℝ → ℝ≥0∞ := fun n t ↦
    ENNReal.ofReal (((n : ℝ)⁻¹ * ∑ j : Fin n, steinKernel (s_hat n ω) (X j.1 ω) t) ^ 2 * w t)
  have hf_meas : ∀ n : ℕ, AEMeasurable (f n) μ_w := fun n ↦
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hw_int.aestronglyMeasurable
      ).aemeasurable.ennreal_ofReal
  have hf_lim : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Filter.liminf (fun n ↦ f n t) atTop =
        ENNReal.ofReal ((∫ x : ℕ, steinKernel s₀ x t ∂P) ^ 2 * w t) := fun t ht ↦
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((h_ptwise t ht).pow 2).mul_const (w t))).liminf_eq
  have h_nn : ∀ g : ℝ → ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) →
      0 ≤ᶠ[ae μ_w] fun t : ℝ ↦ g t * w t := fun g hg ↦
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ mul_nonneg (hg t ht) (hw_nonneg t ht)
  have hint_lim : IntegrableOn (fun t : ℝ ↦ (∫ x : ℕ, steinKernel s₀ x t ∂P) ^ 2 * w t)
      (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_mul_of_continuousOn ((continuousOn_integral_steinKernel (P := P) s₀).pow 2) hw_int
  rw [consistencyLimit_def,
    ofReal_integral_eq_lintegral_ofReal hint_lim (h_nn _ fun _ _ ↦ sq_nonneg _),
    lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ (hf_lim t ht).symm)]
  refine (lintegral_liminf_le' hf_meas).trans_eq
    (Filter.liminf_congr (Eventually.of_forall fun n ↦ ?_))
  rw [testStatistic_div_eq_integral,
    ofReal_integral_eq_lintegral_ofReal
      (integrableOn_mul_of_continuousOn (Continuous.continuousOn (by fun_prop)) hw_int)
      (h_nn _ fun _ _ ↦ sq_nonneg _)]

/-- **Theorem 2.3 under finite second moment `E_P[X^2] < ∞` (`main.tex:588`).** -/
theorem liminf_testStatistic_div_atTop_ge_of_sq_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Measure ℕ} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X μ) (hX_law : ∀ j, HasLaw (X j) P μ)
    (hX_sq : Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) P)
    {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {s_hat : ℕ → Ω → ℝ} {s₀ : ℝ} (hs_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ s_hat n ω) atTop (𝓝 s₀)) :
    ∀ᵐ ω ∂μ, ENNReal.ofReal (consistencyLimit w s₀ P) ≤
      Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal (testStatistic w n (s_hat n ω) (fun j : Fin n ↦ X j.1 ω) / (n : ℝ)))
        atTop := by
  have hX_int : Integrable (fun x : ℕ ↦ (x : ℝ)) P := by
    refine hX_sq.mono' Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg x), sq]
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [Nat.cast_zero, mul_zero, le_refl]
    · exact le_mul_of_one_le_left (Nat.cast_nonneg x) (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hx))
  exact liminf_testStatistic_div_atTop_ge hindep hX_law hX_int hw_nonneg hw_int hs_ae

/-- **`ℝ`-valued `liminf` form of Theorem 2.3** for sample paths where `T_n / n` is bounded above.
-/
theorem liminf_real_testStatistic_div_atTop_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Measure ℕ} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X μ) (hX_law : ∀ j, HasLaw (X j) P μ)
    (hX_int : Integrable (fun x : ℕ ↦ (x : ℝ)) P)
    {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {s_hat : ℕ → Ω → ℝ} {s₀ : ℝ} (hs_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ s_hat n ω) atTop (𝓝 s₀)) :
    ∀ᵐ ω ∂μ, Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ testStatistic w n (s_hat n ω) (fun j : Fin n ↦ X j.1 ω) / (n : ℝ)) →
      consistencyLimit w s₀ P ≤ Filter.liminf (fun n : ℕ ↦
        testStatistic w n (s_hat n ω) (fun j : Fin n ↦ X j.1 ω) / (n : ℝ)) atTop := by
  filter_upwards [liminf_testStatistic_div_atTop_ge hindep hX_law hX_int hw_nonneg hw_int hs_ae]
    with ω hω hbdd
  let a : ℕ → ℝ := fun n ↦ testStatistic w n (s_hat n ω) (fun j : Fin n ↦ X j.1 ω) / (n : ℝ)
  have hnonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    dsimp [a]; rw [testStatistic_div_eq_integral]
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Icc
      fun t ht ↦ mul_nonneg (sq_nonneg _) (hw_nonneg t ht))
  obtain ⟨M, hM⟩ := hbdd
  have hM' : ∀ᶠ n in atTop, a n ≤ M := Filter.eventually_map.mp hM
  have hbound_imp : ∀ b : ℝ, (∀ᶠ n in atTop, b ≤ a n) → b ≤ M := fun b hb ↦ by
    obtain ⟨n, hn⟩ := (hb.and hM').exists; exact le_trans hn.1 hn.2
  have hlim_nn : 0 ≤ Filter.liminf a atTop :=
    Filter.le_liminf_of_le (f := atTop) ⟨M, hbound_imp⟩ (Eventually.of_forall (α := ℕ) hnonneg)
  have h_enn_le : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (a n)) atTop ≤
      ENNReal.ofReal (Filter.liminf a atTop) := by
    rw [Filter.liminf_eq]; refine sSup_le fun y hy ↦ ?_
    rcases eq_top_or_lt_top y with rfl | hy_top
    · obtain ⟨n, hn⟩ := (hy.and (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).exists
      exact absurd hn.1 (not_le_of_gt hn.2)
    · have hy_le : y.toReal ≤ Filter.liminf a atTop := by
        rw [Filter.liminf_eq]
        refine le_csSup ⟨M, hbound_imp⟩ ?_
        filter_upwards [hy] with n hn
        exact (ENNReal.le_ofReal_iff_toReal_le hy_top.ne (hnonneg n)).mp hn
      simpa [ENNReal.ofReal_toReal hy_top.ne] using ENNReal.ofReal_le_ofReal hy_le
  exact (ENNReal.ofReal_le_ofReal_iff hlim_nn).mp (hω.trans h_enn_le)

end OmnibusConsistency

/-! ### 3. Remark 2.4: Expected Zeta Log-Likelihood and Fixed-Alternative MLE Limit -/

section Remark23

/-- Expected Zeta log-likelihood `E_P[-s log X - log ζ(s)]` under distribution `P` (Remark 2.4). -/
def expectedZetaLogLik (P : Measure ℕ) (s : ℝ) : ℝ :=
  ∫ x : ℕ, (-s * Real.log (x : ℝ) - Real.log (RiemannZeta.riemannZetaReal s)) ∂P

/-- Definitional formula for `expectedZetaLogLik`. -/
theorem expectedZetaLogLik_def (P : Measure ℕ) (s : ℝ) :
    expectedZetaLogLik P s =
      ∫ x : ℕ, (-s * Real.log (x : ℝ) - Real.log (RiemannZeta.riemannZetaReal s)) ∂P := rfl

/-- Closed form `E_P[-s log X - log ζ(s)] = -s E_P[log X] - log ζ(s)` for any probability
measure `P` with `E_P[|log X|] < ∞`. -/
theorem expectedZetaLogLik_eq {P : Measure ℕ} [IsProbabilityMeasure P]
    (hlog_int : Integrable (fun x : ℕ ↦ Real.log (x : ℝ)) P) (s : ℝ) :
    expectedZetaLogLik P s =
      -s * (∫ x : ℕ, Real.log (x : ℝ) ∂P) - Real.log (RiemannZeta.riemannZetaReal s) := by
  rw [expectedZetaLogLik_def, integral_sub (hlog_int.const_mul (-s)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- For any probability measure `P` on `ℕ` with `P {0} = 0`, `P {1} < 1`, and
`E_P[|log X|] < ∞`, the expected logarithm `E_P[log X]` is strictly positive. -/
theorem integral_log_pos_of_singleton_one_lt_one {P : Measure ℕ} [IsProbabilityMeasure P]
    (hP0 : P {0} = 0) (hP1 : P {1} < 1)
    (hlog_int : Integrable (fun x : ℕ ↦ Real.log (x : ℝ)) P) :
    0 < ∫ x : ℕ, Real.log (x : ℝ) ∂P := by
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall Real.log_natCast_nonneg) hlog_int]
  have hunion : ({0, 1} : Set ℕ) = {0} ∪ {1} := by ext; simp [or_comm]
  have h01 : P ({0, 1} : Set ℕ) < 1 :=
    (hunion ▸ measure_union_le ({0} : Set ℕ) {1}).trans_lt (by rw [hP0, zero_add]; exact hP1)
  have hcompl_pos : 0 < P (({0, 1} : Set ℕ)ᶜ) := by
    rw [prob_compl_eq_one_sub (by measurability)]; exact tsub_pos_of_lt h01
  exact hcompl_pos.trans_le (measure_mono fun x hx ↦ by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
    exact (Real.log_pos (by exact_mod_cast (by omega : 1 < x) : (1 : ℝ) < (x : ℝ))).ne')

/-- **Remark 2.4 (unique maximizer of expected Zeta log-likelihood).** For any probability measure
`P` on `ℕ` with `P {0} = 0`, `P {1} < 1`, and `E_P[|log X|] < ∞`, the unique maximizer
`s₀ = invNegLogDerivZeta (E_P[log X])` satisfies `1 < s₀` and
`expectedZetaLogLik P s < expectedZetaLogLik P s₀` for all `s > 1` with `s ≠ s₀`. -/
theorem expectedZetaLogLik_lt_of_ne {P : Measure ℕ} [IsProbabilityMeasure P]
    (hP0 : P {0} = 0) (hP1 : P {1} < 1)
    (hlog_int : Integrable (fun x : ℕ ↦ Real.log (x : ℝ)) P) {s : ℝ} (hs : 1 < s)
    (hne : s ≠ RiemannZeta.invNegLogDerivZeta (∫ x : ℕ, Real.log (x : ℝ) ∂P)) :
    expectedZetaLogLik P s <
      expectedZetaLogLik P (RiemannZeta.invNegLogDerivZeta (∫ x : ℕ, Real.log (x : ℝ) ∂P)) := by
  let m : ℝ := ∫ x : ℕ, Real.log (x : ℝ) ∂P
  have hm : 0 < m := integral_log_pos_of_singleton_one_lt_one hP0 hP1 hlog_int
  let s₀ : ℝ := RiemannZeta.invNegLogDerivZeta m
  obtain ⟨hs₀, hs₀_eq⟩ := RiemannZeta.invNegLogDerivZeta_spec hm
  let ℓ : ℝ → ℝ := fun u ↦ -u * m - Real.log (RiemannZeta.riemannZetaReal u)
  have hℓ_deriv : ∀ u ∈ Set.Ioi (1 : ℝ),
      HasDerivAt ℓ (RiemannZeta.negLogDerivZeta u - m) u := fun u hu ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -t * m) (-m) u := by
      simpa using (hasDerivAt_id u).neg.mul_const m
    have hd2 := (RiemannZeta.analyticOnNhd_riemannZetaReal u hu).differentiableAt.hasDerivAt.log
      (RiemannZeta.riemannZetaReal_ne_zero hu)
    exact (hd1.sub hd2).congr_deriv (by rw [RiemannZeta.negLogDerivZeta_def]; ring)
  have hℓ_cont : ContinuousOn ℓ (Set.Ioi 1) := fun u hu ↦
    (hℓ_deriv u hu).continuousAt.continuousWithinAt
  rw [expectedZetaLogLik_eq hlog_int s, expectedZetaLogLik_eq hlog_int s₀]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine strictMonoOn_of_deriv_pos (convex_Icc s s₀)
      (hℓ_cont.mono fun u hu ↦ hs.trans_le hu.1) (fun u hu ↦ ?_)
      (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
    rw [interior_Icc] at hu; rw [(hℓ_deriv u (hs.trans hu.1)).deriv]
    linarith [RiemannZeta.strictAntiOn_negLogDerivZeta (hs.trans hu.1) hs₀ hu.2, hs₀_eq]
  · refine strictAntiOn_of_deriv_neg (convex_Icc s₀ s)
      (hℓ_cont.mono fun u hu ↦ hs₀.trans_le hu.1) (fun u hu ↦ ?_)
      (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt
    rw [interior_Icc] at hu; rw [(hℓ_deriv u (hs₀.trans hu.1)).deriv]
    linarith [RiemannZeta.strictAntiOn_negLogDerivZeta hs₀ (hs₀.trans hu.1) hu.1, hs₀_eq]

/-- **Remark 2.4 (almost-sure convergence of the MLE under a fixed alternative).** For an i.i.d.
sequence `(X_n)` with law `P` on `ℕ` satisfying `P {0} = 0`, `P {1} < 1`, and
`E_P[|log X|] < ∞`, the MLE `s_hat_n` converges almost surely to the unique log-likelihood
maximizer `s₀ = invNegLogDerivZeta (E_P[log X]) > 1`. -/
theorem ae_tendsto_zetaMLE_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Measure ℕ} [IsProbabilityMeasure P]
    (hP0 : P {0} = 0) (hP1 : P {1} < 1)
    (hlog_int : Integrable (fun x : ℕ ↦ Real.log (x : ℝ)) P)
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X μ) (hX_law : ∀ j, HasLaw (X j) P μ) :
    1 < RiemannZeta.invNegLogDerivZeta (∫ x : ℕ, Real.log (x : ℝ) ∂P) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ zetaMLE n (fun j : Fin n ↦ X j.1 ω)) atTop
        (𝓝 (RiemannZeta.invNegLogDerivZeta (∫ x : ℕ, Real.log (x : ℝ) ∂P))) := by
  have hm := integral_log_pos_of_singleton_one_lt_one hP0 hP1 hlog_int
  refine ⟨(RiemannZeta.invNegLogDerivZeta_spec hm).1, ?_⟩
  have hcont := RiemannZeta.continuousOn_invNegLogDerivZeta.continuousAt (Ioi_mem_nhds hm)
  filter_upwards [strong_law_ae_of_hasLaw hindep hX_law hlog_int] with ω hω
  exact hcont.tendsto.comp hω

end Remark23

end Papers.arxiv_2512_24128
