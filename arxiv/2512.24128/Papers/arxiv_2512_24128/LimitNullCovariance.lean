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

public import PaperLib.Probability.CentralLimitTheorem.HilbertLindeberg.NormSqCdf
public import Papers.arxiv_2512_24128.ZetaScoreAndKernels

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Limit Null Covariance Kernel and Trace-Class Covariance Operator

Formalizes the limiting Gaussian covariance kernel `C(s, t)` (`\label{thm:limitnull}`,
`main.tex`, lines 410–413), the differentiated Stein identity
`Cov(u(X_1; s_0), h_{s_0}(X_1, t)) = -a(t)` (`main.tex:558–566`), the explicit series expansion
`E_{s_0}[W_{s_0}(s) W_{s_0}(t)] = C(s, t)` (`main.tex:540–576`), and the trace-class positive
non-degenerate covariance operator `C : L^2_w →L[ℝ] L^2_w` (`main.tex:527–532`) under standard Lean
axioms.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_24128

open RiemannZeta

/-! ### 1. Limiting Covariance Kernel `C(s, t)` and Differentiated Stein Identity -/

section CovarianceKernel

/-- The limiting Gaussian covariance kernel `C(s, t)` (`\label{thm:limitnull}`, `main.tex:410–413`).
-/
def limitNullCovKernel (s₀ s t : ℝ) : ℝ :=
  s * t * (1 - s) * (1 - t) / riemannZetaReal s₀ -
    expectedSteinDeriv s₀ s * expectedSteinDeriv s₀ t / zetaFisherInfo s₀ +
    ((1 - s) * (1 - t) / riemannZetaReal s₀) * ∑' k : ℕ,
      if k < 2 then 0
      else (k : ℝ) ^ (-s₀) * (s * t) ^ (k - 1) *
        (((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - s) * (((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - t)

/-- Definitional formula for `limitNullCovKernel`. -/
theorem limitNullCovKernel_def (s₀ s t : ℝ) :
    limitNullCovKernel s₀ s t =
      s * t * (1 - s) * (1 - t) / riemannZetaReal s₀ -
        expectedSteinDeriv s₀ s * expectedSteinDeriv s₀ t / zetaFisherInfo s₀ +
        ((1 - s) * (1 - t) / riemannZetaReal s₀) * ∑' k : ℕ,
          if k < 2 then 0
          else (k : ℝ) ^ (-s₀) * (s * t) ^ (k - 1) *
            (((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - s) * (((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - t) := rfl

/-- Symmetry of the limiting covariance kernel: `C(s, t) = C(t, s)`. -/
theorem limitNullCovKernel_symm (s₀ s t : ℝ) :
    limitNullCovKernel s₀ s t = limitNullCovKernel s₀ t s := by
  simp only [limitNullCovKernel_def]
  congr 1
  · congr 1 <;> ring
  · congr 1
    · ring
    · refine tsum_congr fun k ↦ ?_
      split_ifs with hk
      · rfl
      · ring

private lemma integrable_steinKernel_zipfMeasure {s : ℝ} (hs : 1 < s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : ℕ ↦ steinKernel s x t) (zipfMeasure s) := by
  have _ := isProbabilityMeasure_zipfMeasure hs
  exact Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ((2 : ℝ) ^ max s 0)
    (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_steinKernel_le s x ht)

private lemma integrable_steinKernelDeriv_zipfMeasure {s : ℝ} (hs : 1 < s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : ℕ ↦ steinKernelDeriv s x t) (zipfMeasure s) := by
  have _ := isProbabilityMeasure_zipfMeasure hs
  exact Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    (Real.log 2 * 2 ^ max s 0) (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_steinKernelDeriv_le s x ht)

/-- **Differentiated Stein identity (`main.tex:558–566`)**: for `1 < s₀` and `t ∈ [0, 1]`,
`E_{Zeta(s₀)}[h_{s₀}(X, t) u(X; s₀)] = -a_{s₀}(t)`. -/
theorem integral_steinKernel_mul_zetaScore_zipfMeasure {s₀ : ℝ} (hs₀ : 1 < s₀)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : ℕ, steinKernel s₀ x t * zetaScore s₀ x ∂zipfMeasure s₀ = -expectedSteinDeriv s₀ t := by
  have _ := isProbabilityMeasure_zipfMeasure hs₀
  let r₀ : ℝ := (1 + s₀) / 2
  have hr₀_gt : 1 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < s₀ := by dsimp [r₀]; linarith
  let U : Set ℝ := Set.Ioo r₀ (s₀ + 1)
  have hs₀_mem : s₀ ∈ U := ⟨hr₀_lt, by linarith⟩
  let g : ℕ → ℝ → ℝ := fun x s ↦
    if x = 0 then 0 else (x : ℝ) ^ (-s) * steinKernel s x t
  let g' : ℕ → ℝ → ℝ := fun x s ↦
    if x = 0 then 0
    else (x : ℝ) ^ (-s) * (-Real.log (x : ℝ) * steinKernel s x t + steinKernelDeriv s x t)
  let B : ℝ := (2 : ℝ) ^ max (s₀ + 1) 0 + Real.log 2 * (2 : ℝ) ^ max (s₀ + 1) 0
  let u : ℕ → ℝ := fun x ↦
    if x = 0 then 0 else B * ((Real.log (x : ℝ) + 1) * (x : ℝ) ^ (-r₀))
  have hu_summable : Summable u := by
    have hs1 : Summable (fun x : ℕ ↦ if x = 0 then 0 else Real.log (x : ℝ) * (x : ℝ) ^ (-r₀)) :=
      (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal hr₀_gt 1).summable.congr fun x ↦ by
        split_ifs with hx
        · subst hx; simp
        · simp
    have hs2 : Summable (fun x : ℕ ↦ if x = 0 then 0 else (x : ℝ) ^ (-r₀)) :=
      (hasSum_nat_rpow_neg_riemannZetaReal hr₀_gt).summable.congr fun x ↦ by
        split_ifs with hx
        · subst hx; simp [Real.zero_rpow (by linarith : -r₀ ≠ 0)]
        · rfl
    refine ((hs1.add hs2).mul_left B).congr fun x ↦ ?_
    dsimp [u]; split_ifs <;> ring
  have hg_deriv : ∀ x s, s ∈ U → HasDerivAt (g x) (g' x s) s := by
    intro x s _
    dsimp [g, g']
    split_ifs with hx
    · exact hasDerivAt_const s (0 : ℝ)
    · have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
      have hd1 : HasDerivAt (fun y : ℝ ↦ (x : ℝ) ^ (-y))
          ((x : ℝ) ^ (-s) * (-Real.log (x : ℝ))) s :=
        ((hasDerivAt_id s).neg.const_rpow hx_pos).congr_deriv (by dsimp [id]; ring)
      exact (hd1.mul (hasDerivAt_steinKernel s x t)).congr_deriv (by ring)
  have hg'_bound : ∀ x s, s ∈ U → ‖g' x s‖ ≤ u x := by
    intro x s hsU
    dsimp [g', u]
    split_ifs with hx
    · simp
    · have hx_ge : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx
      have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_le : (x : ℝ) ^ (-s) ≤ (x : ℝ) ^ (-r₀) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx_ge) (by linarith [hsU.1])
      have h2_le : (2 : ℝ) ^ max s 0 ≤ (2 : ℝ) ^ max (s₀ + 1) 0 :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (max_le_max_right 0 hsU.2.le)
      have hker_le : |steinKernel s x t| ≤ (2 : ℝ) ^ max (s₀ + 1) 0 :=
        (abs_steinKernel_le s x ht).trans h2_le
      have hder_le : |steinKernelDeriv s x t| ≤ Real.log 2 * (2 : ℝ) ^ max (s₀ + 1) 0 :=
        (abs_steinKernelDeriv_le s x ht).trans
          (mul_le_mul_of_nonneg_left h2_le (Real.log_pos one_lt_two).le)
      have hlog_nn : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
      have hprod_nn : 0 ≤ Real.log (x : ℝ) * Real.log 2 :=
        mul_nonneg hlog_nn (Real.log_pos one_lt_two).le
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      have habs_in : |-Real.log (x : ℝ) * steinKernel s x t + steinKernelDeriv s x t| ≤
          B * (Real.log (x : ℝ) + 1) := by
        calc |-Real.log (x : ℝ) * steinKernel s x t + steinKernelDeriv s x t|
            ≤ |-Real.log (x : ℝ) * steinKernel s x t| + |steinKernelDeriv s x t| := abs_add_le _ _
          _ = Real.log (x : ℝ) * |steinKernel s x t| + |steinKernelDeriv s x t| := by
              rw [abs_mul, abs_neg, abs_of_nonneg hlog_nn]
          _ ≤ Real.log (x : ℝ) * (2 : ℝ) ^ max (s₀ + 1) 0 +
                Real.log 2 * (2 : ℝ) ^ max (s₀ + 1) 0 := by gcongr
          _ ≤ B * Real.log (x : ℝ) + B * 1 := by
              dsimp [B]
              nlinarith [Real.rpow_nonneg zero_le_two (max (s₀ + 1) 0),
                Real.log_pos one_lt_two, hlog_nn, hprod_nn]
          _ = B * (Real.log (x : ℝ) + 1) := by ring
      calc (x : ℝ) ^ (-s) * |-Real.log (x : ℝ) * steinKernel s x t + steinKernelDeriv s x t|
          ≤ (x : ℝ) ^ (-r₀) * (B * (Real.log (x : ℝ) + 1)) :=
            mul_le_mul hpow_le habs_in (abs_nonneg _) (Real.rpow_nonneg hx_pos.le _)
        _ = B * ((Real.log (x : ℝ) + 1) * (x : ℝ) ^ (-r₀)) := by ring
  have hg_sum0 : Summable fun x ↦ g x s₀ := by
    refine Summable.of_norm_bounded
      (g := fun x : ℕ ↦ (2 : ℝ) ^ max s₀ 0 * (if x = 0 then 0 else (x : ℝ) ^ (-s₀)))
      (((hasSum_nat_rpow_neg_riemannZetaReal hs₀).summable.congr fun x ↦ by
        split_ifs with hx
        · subst hx; simp [Real.zero_rpow (by linarith : -s₀ ≠ 0)]
        · rfl).mul_left ((2 : ℝ) ^ max s₀ 0)) fun x ↦ ?_
    dsimp [g]; split_ifs with hx
    · simp
    · have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_steinKernel_le s₀ x ht)
        (Real.rpow_nonneg hx_pos.le _)
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_summable isOpen_Ioo
    isPreconnected_Ioo hg_deriv hg'_bound hs₀_mem hg_sum0 hs₀_mem
  have hzero_ev : (fun z : ℝ ↦ ∑' x : ℕ, g x z) =ᶠ[𝓝 s₀] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs₀_mem] with s hsU
    have hs1 : 1 < s := hr₀_gt.trans hsU.1
    have _ := isProbabilityMeasure_zipfMeasure hs1
    have hmul : (∑' x : ℕ, g x s) = riemannZetaReal s *
        ∫ x : ℕ, steinKernel s x t ∂zipfMeasure s := by
      rw [zipfMeasure_eq_sum_dirac hs1, integral_sum_dirac (zipfWeight_ne_top s)]
      simp_rw [smul_eq_mul, zipfWeight_toReal hs1, zipfWeightReal_def, ← riemannZetaReal_def]
      rw [← tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      dsimp [g]; split_ifs with hx
      · simp [hx]
      · field_simp [(riemannZetaReal_pos hs1).ne']
    rw [hmul, (forall_integral_steinKernel_eq_zero_iff (zipfMeasure_singleton_zero s) hs1).mpr
      rfl t ht, mul_zero]
  have hderiv_zero : ∑' x : ℕ, g' x s₀ = 0 :=
    (((hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq hzero_ev).unique htsum_deriv).symm
  have hint_prod : Integrable (fun x : ℕ ↦ steinKernel s₀ x t * zetaScore s₀ x)
      (zipfMeasure s₀) := by
    refine ((integrable_zetaScore_zipfMeasure hs₀).norm.mul_const
      ((2 : ℝ) ^ max s₀ 0)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_steinKernel_le s₀ x ht) (abs_nonneg (zetaScore s₀ x))
  have hker_zero : ∫ x : ℕ, steinKernel s₀ x t ∂zipfMeasure s₀ = 0 :=
    (forall_integral_steinKernel_eq_zero_iff (zipfMeasure_singleton_zero s₀) hs₀).mpr rfl t ht
  have hzero_tot :
      ∫ x : ℕ, (steinKernel s₀ x t * (-Real.log (x : ℝ)) + steinKernelDeriv s₀ x t)
        ∂zipfMeasure s₀ = 0 := by
    rw [zipfMeasure_eq_sum_dirac hs₀, integral_sum_dirac (zipfWeight_ne_top s₀)]
    simp_rw [smul_eq_mul, zipfWeight_toReal hs₀, zipfWeightReal_def, ← riemannZetaReal_def]
    have hterm : (∑' x : ℕ, ((x : ℝ) ^ (-s₀) / riemannZetaReal s₀) *
        (steinKernel s₀ x t * (-Real.log (x : ℝ)) + steinKernelDeriv s₀ x t)) =
        (riemannZetaReal s₀)⁻¹ * ∑' x : ℕ, g' x s₀ := by
      rw [← tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      dsimp [g']; split_ifs with hx
      · subst hx; simp [Real.zero_rpow (by linarith : -s₀ ≠ 0)]
      · ring
    rw [hterm, hderiv_zero, mul_zero]
  have hdecomp :
      ∫ x : ℕ, (steinKernel s₀ x t * (-Real.log (x : ℝ)) + steinKernelDeriv s₀ x t)
        ∂zipfMeasure s₀ =
        (∫ x : ℕ, steinKernel s₀ x t * zetaScore s₀ x ∂zipfMeasure s₀) + expectedSteinDeriv s₀ t -
          negLogDerivZeta s₀ * ∫ x : ℕ, steinKernel s₀ x t ∂zipfMeasure s₀ := by
    calc ∫ x : ℕ, (steinKernel s₀ x t * (-Real.log (x : ℝ)) + steinKernelDeriv s₀ x t)
          ∂zipfMeasure s₀
        = ∫ x : ℕ, ((steinKernel s₀ x t * zetaScore s₀ x + steinKernelDeriv s₀ x t) -
            negLogDerivZeta s₀ * steinKernel s₀ x t) ∂zipfMeasure s₀ := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp [zetaScore_def]; ring
      _ = (∫ x : ℕ, (steinKernel s₀ x t * zetaScore s₀ x + steinKernelDeriv s₀ x t)
            ∂zipfMeasure s₀) -
          ∫ x : ℕ, negLogDerivZeta s₀ * steinKernel s₀ x t ∂zipfMeasure s₀ :=
          integral_sub (hint_prod.add (integrable_steinKernelDeriv_zipfMeasure hs₀ ht))
            ((integrable_steinKernel_zipfMeasure hs₀ ht).const_mul _)
      _ = (∫ x : ℕ, steinKernel s₀ x t * zetaScore s₀ x ∂zipfMeasure s₀) +
            expectedSteinDeriv s₀ t -
            negLogDerivZeta s₀ * ∫ x : ℕ, steinKernel s₀ x t ∂zipfMeasure s₀ := by
          rw [integral_add hint_prod (integrable_steinKernelDeriv_zipfMeasure hs₀ ht),
            integral_const_mul, expectedSteinDeriv_def]
  rw [hker_zero] at hdecomp
  linarith

end CovarianceKernel

/-! ### 2. Limit Null Summand Process `W_s`, Covariance Identity, and Operator `C` -/

section CovarianceOperator

private lemma norm_toLp_le_of_bound_aux {w : ℝ → ℝ}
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

/-- Pointwise limit-null summand `W_s(x, t) = h_s(x, t) + a_s(t) I(s)⁻¹ u(x; s)` (`main.tex:457`).
-/
def limitNullSummand (s : ℝ) (x : ℕ) (t : ℝ) : ℝ :=
  steinKernel s x t + expectedSteinDeriv s t * ((zetaFisherInfo s)⁻¹ * zetaScore s x)

/-- Definitional formula for `limitNullSummand`. -/
theorem limitNullSummand_def (s : ℝ) (x : ℕ) (t : ℝ) :
    limitNullSummand s x t =
      steinKernel s x t + expectedSteinDeriv s t * ((zetaFisherInfo s)⁻¹ * zetaScore s x) := rfl

/-- Hilbert-space limit-null summand `W_s(x, ·) ∈ L^2_w([0, 1])`. -/
def limitNullSummandLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x : ℕ) : Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  steinKernelLp w hw_int s x +
    ((zetaFisherInfo s)⁻¹ * zetaScore s x) • expectedSteinDerivLp w hw_int s

/-- Definitional formula for `limitNullSummandLp`. -/
theorem limitNullSummandLp_def (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x : ℕ) :
    limitNullSummandLp w hw_int s x =
      steinKernelLp w hw_int s x +
        ((zetaFisherInfo s)⁻¹ * zetaScore s x) • expectedSteinDerivLp w hw_int s := rfl

/-- Almost-everywhere pointwise representative of `limitNullSummandLp`. -/
theorem coeFn_limitNullSummandLp (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (s : ℝ) (x : ℕ) :
    (limitNullSummandLp w hw_int s x : ℝ → ℝ) =ᵐ[unitIntervalWeightMeasure w]
      limitNullSummand s x := by
  filter_upwards [Lp.coeFn_add (steinKernelLp w hw_int s x)
      (((zetaFisherInfo s)⁻¹ * zetaScore s x) • expectedSteinDerivLp w hw_int s),
    coeFn_steinKernelLp w hw_int s x,
    Lp.coeFn_smul ((zetaFisherInfo s)⁻¹ * zetaScore s x) (expectedSteinDerivLp w hw_int s),
    coeFn_expectedSteinDerivLp w hw_int s] with t hadd h1 hsmul h2
  rw [limitNullSummandLp_def, hadd, Pi.add_apply, h1, hsmul, Pi.smul_apply, smul_eq_mul, h2,
    limitNullSummand_def, mul_comm (expectedSteinDeriv s t)]

/-- Pointwise norm bound on `limitNullSummandLp` for `1 < s`. -/
theorem norm_limitNullSummandLp_le (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {s : ℝ} (hs : 1 < s) (x : ℕ) :
    ‖limitNullSummandLp w hw_int s x‖ ≤
      √((unitIntervalWeightMeasure w).real Set.univ) *
        ((2 : ℝ) ^ max s 0 +
          (Real.log 2 * 2 ^ max s 0) * ((zetaFisherInfo s)⁻¹ * |zetaScore s x|)) := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  have h1 : ‖steinKernelLp w hw_int s x‖ ≤
      √((unitIntervalWeightMeasure w).real Set.univ) * (2 : ℝ) ^ max s 0 :=
    norm_toLp_le_of_bound_aux hw_int (memLp_steinKernel w hw_int s x)
      (Real.rpow_nonneg zero_le_two _) (fun _ ht ↦ abs_steinKernel_le s x ht)
  have h2 : ‖expectedSteinDerivLp w hw_int s‖ ≤
      √((unitIntervalWeightMeasure w).real Set.univ) * (Real.log 2 * 2 ^ max s 0) :=
    norm_toLp_le_of_bound_aux hw_int (memLp_expectedSteinDeriv w hw_int s)
      (mul_nonneg (Real.log_pos one_lt_two).le (Real.rpow_nonneg zero_le_two _))
      (fun _ ht ↦ abs_expectedSteinDeriv_le hs ht)
  have hsc_nn : 0 ≤ (zetaFisherInfo s)⁻¹ * |zetaScore s x| :=
    mul_nonneg (inv_nonneg.mpr (zetaFisherInfo_pos hs).le) (abs_nonneg _)
  rw [limitNullSummandLp_def]
  calc ‖steinKernelLp w hw_int s x +
          ((zetaFisherInfo s)⁻¹ * zetaScore s x) • expectedSteinDerivLp w hw_int s‖
      ≤ ‖steinKernelLp w hw_int s x‖ +
          ‖((zetaFisherInfo s)⁻¹ * zetaScore s x) • expectedSteinDerivLp w hw_int s‖ :=
        norm_add_le _ _
    _ = ‖steinKernelLp w hw_int s x‖ +
          |(zetaFisherInfo s)⁻¹ * zetaScore s x| * ‖expectedSteinDerivLp w hw_int s‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ √((unitIntervalWeightMeasure w).real Set.univ) * (2 : ℝ) ^ max s 0 +
          ((zetaFisherInfo s)⁻¹ * |zetaScore s x|) *
            (√((unitIntervalWeightMeasure w).real Set.univ) * (Real.log 2 * 2 ^ max s 0)) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (zetaFisherInfo_pos hs))]
        gcongr
    _ = √((unitIntervalWeightMeasure w).real Set.univ) *
          ((2 : ℝ) ^ max s 0 +
            (Real.log 2 * 2 ^ max s 0) * ((zetaFisherInfo s)⁻¹ * |zetaScore s x|)) := by ring

/-- `limitNullSummandLp w hw_int s` belongs to `L²(zipfMeasure s; L^2_w)` for `1 < s`. -/
theorem memLp_limitNullSummandLp (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {s : ℝ} (hs : 1 < s) :
    MemLp (limitNullSummandLp w hw_int s) 2 (zipfMeasure s) := by
  have _ := isProbabilityMeasure_zipfMeasure hs
  let C₁ : ℝ := √((unitIntervalWeightMeasure w).real Set.univ) * (2 : ℝ) ^ max s 0
  let C₂ : ℝ := √((unitIntervalWeightMeasure w).real Set.univ) *
    (Real.log 2 * 2 ^ max s 0) * (zetaFisherInfo s)⁻¹
  have hdom : MemLp (fun x : ℕ ↦ C₁ + C₂ * |zetaScore s x|) 2 (zipfMeasure s) :=
    (memLp_const C₁).add ((memLp_zetaScore_zipfMeasure hs).norm.const_mul C₂)
  refine hdom.mono' continuous_of_discreteTopology.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  exact (norm_limitNullSummandLp_le w hw_int hs x).trans_eq (by dsimp [C₁, C₂]; ring)

/-- **Explicit covariance series identity (`main.tex:540–576`)**: for `1 < s₀` and `s, t ∈ [0, 1]`,
`E_{Zeta(s₀)}[W_{s₀}(X, s) W_{s₀}(X, t)] = limitNullCovKernel s₀ s t`. -/
theorem integral_limitNullSummand_mul_zipfMeasure {s₀ : ℝ} (hs₀ : 1 < s₀)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : ℕ, limitNullSummand s₀ x s * limitNullSummand s₀ x t ∂zipfMeasure s₀ =
      limitNullCovKernel s₀ s t := by
  have _ := isProbabilityMeasure_zipfMeasure hs₀
  have hI_pos : 0 < zetaFisherInfo s₀ := zetaFisherInfo_pos hs₀
  have hint_hh : Integrable (fun x : ℕ ↦ steinKernel s₀ x s * steinKernel s₀ x t)
      (zipfMeasure s₀) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (((2 : ℝ) ^ max s₀ 0) ^ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (abs_steinKernel_le s₀ x hs) (abs_steinKernel_le s₀ x ht)
          (abs_nonneg _) (Real.rpow_nonneg zero_le_two _))
  have hint_hu : Integrable (fun x : ℕ ↦ steinKernel s₀ x s * zetaScore s₀ x)
      (zipfMeasure s₀) := by
    refine ((integrable_zetaScore_zipfMeasure hs₀).norm.mul_const
      ((2 : ℝ) ^ max s₀ 0)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_steinKernel_le s₀ x hs) (abs_nonneg (zetaScore s₀ x))
  have hint_uh : Integrable (fun x : ℕ ↦ steinKernel s₀ x t * zetaScore s₀ x)
      (zipfMeasure s₀) := by
    refine ((integrable_zetaScore_zipfMeasure hs₀).norm.mul_const
      ((2 : ℝ) ^ max s₀ 0)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_steinKernel_le s₀ x ht) (abs_nonneg (zetaScore s₀ x))
  have hint_uu : Integrable (fun x : ℕ ↦ zetaScore s₀ x ^ 2) (zipfMeasure s₀) :=
    ((memLp_zetaScore_zipfMeasure hs₀).integrable_norm_pow (by norm_num)).congr
      (Eventually.of_forall fun x ↦ by simp)
  have hexpand :
      ∫ x : ℕ, limitNullSummand s₀ x s * limitNullSummand s₀ x t ∂zipfMeasure s₀ =
        (∫ x : ℕ, steinKernel s₀ x s * steinKernel s₀ x t ∂zipfMeasure s₀) +
          (expectedSteinDeriv s₀ t * (zetaFisherInfo s₀)⁻¹) *
            (∫ x : ℕ, steinKernel s₀ x s * zetaScore s₀ x ∂zipfMeasure s₀) +
          (expectedSteinDeriv s₀ s * (zetaFisherInfo s₀)⁻¹) *
            (∫ x : ℕ, steinKernel s₀ x t * zetaScore s₀ x ∂zipfMeasure s₀) +
          (expectedSteinDeriv s₀ s * expectedSteinDeriv s₀ t *
            ((zetaFisherInfo s₀)⁻¹) ^ 2) *
            ∫ x : ℕ, zetaScore s₀ x ^ 2 ∂zipfMeasure s₀ := by
    have hpt :
        ∫ x : ℕ, limitNullSummand s₀ x s * limitNullSummand s₀ x t ∂zipfMeasure s₀ =
          ∫ x : ℕ,
            (steinKernel s₀ x s * steinKernel s₀ x t +
              (expectedSteinDeriv s₀ t * (zetaFisherInfo s₀)⁻¹) *
                (steinKernel s₀ x s * zetaScore s₀ x)) +
              ((expectedSteinDeriv s₀ s * (zetaFisherInfo s₀)⁻¹) *
                (steinKernel s₀ x t * zetaScore s₀ x) +
              (expectedSteinDeriv s₀ s * expectedSteinDeriv s₀ t *
                ((zetaFisherInfo s₀)⁻¹) ^ 2) * zetaScore s₀ x ^ 2) ∂zipfMeasure s₀ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [limitNullSummand_def]; ring
    rw [hpt,
      integral_add (f := fun x ↦ steinKernel s₀ x s * steinKernel s₀ x t +
          (expectedSteinDeriv s₀ t * (zetaFisherInfo s₀)⁻¹) *
            (steinKernel s₀ x s * zetaScore s₀ x))
        (g := fun x ↦ (expectedSteinDeriv s₀ s * (zetaFisherInfo s₀)⁻¹) *
            (steinKernel s₀ x t * zetaScore s₀ x) +
          (expectedSteinDeriv s₀ s * expectedSteinDeriv s₀ t *
            ((zetaFisherInfo s₀)⁻¹) ^ 2) * zetaScore s₀ x ^ 2)
        (hint_hh.add (hint_hu.const_mul _))
        ((hint_uh.const_mul _).add (hint_uu.const_mul _)),
      integral_add (f := fun x ↦ steinKernel s₀ x s * steinKernel s₀ x t)
        (g := fun x ↦ (expectedSteinDeriv s₀ t * (zetaFisherInfo s₀)⁻¹) *
          (steinKernel s₀ x s * zetaScore s₀ x))
        hint_hh (hint_hu.const_mul _),
      integral_add (f := fun x ↦ (expectedSteinDeriv s₀ s * (zetaFisherInfo s₀)⁻¹) *
          (steinKernel s₀ x t * zetaScore s₀ x))
        (g := fun x ↦ (expectedSteinDeriv s₀ s * expectedSteinDeriv s₀ t *
          ((zetaFisherInfo s₀)⁻¹) ^ 2) * zetaScore s₀ x ^ 2)
        (hint_uh.const_mul _) (hint_uu.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  rw [hexpand,
    integral_steinKernel_mul_zetaScore_zipfMeasure hs₀ hs,
    integral_steinKernel_mul_zetaScore_zipfMeasure hs₀ ht,
    integral_zetaScore_sq_zipfMeasure hs₀]
  have hhh_series :
      ∫ x : ℕ, steinKernel s₀ x s * steinKernel s₀ x t ∂zipfMeasure s₀ =
        s * t * (1 - s) * (1 - t) / riemannZetaReal s₀ +
          ((1 - s) * (1 - t) / riemannZetaReal s₀) * ∑' k : ℕ,
            if k < 2 then 0
            else (k : ℝ) ^ (-s₀) * (s * t) ^ (k - 1) *
              (((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - s) * (((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - t) := by
    rw [zipfMeasure_eq_sum_dirac hs₀, integral_sum_dirac (zipfWeight_ne_top s₀)]
    simp_rw [smul_eq_mul, zipfWeight_toReal hs₀, zipfWeightReal_def, ← riemannZetaReal_def]
    have hsumm : Summable fun k : ℕ ↦
        ((k : ℝ) ^ (-s₀) / riemannZetaReal s₀) *
          (steinKernel s₀ k s * steinKernel s₀ k t) := by
      refine Summable.of_norm_bounded
        ((hasSum_nat_rpow_neg_riemannZetaReal hs₀).summable.mul_left
          (((2 : ℝ) ^ max s₀ 0) ^ 2 / riemannZetaReal s₀)) fun k ↦ ?_
      by_cases hk : k = 0
      · subst hk; simp [Real.zero_rpow (by linarith : -s₀ ≠ 0)]
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        rw [Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hk_pos _), abs_of_pos (riemannZetaReal_pos hs₀),
          abs_mul, sq]
        calc (k : ℝ) ^ (-s₀) / riemannZetaReal s₀ * (|steinKernel s₀ k s| * |steinKernel s₀ k t|)
            ≤ (k : ℝ) ^ (-s₀) / riemannZetaReal s₀ *
                ((2 : ℝ) ^ max s₀ 0 * (2 : ℝ) ^ max s₀ 0) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (abs_steinKernel_le s₀ k hs) (abs_steinKernel_le s₀ k ht)
                  (abs_nonneg _) (Real.rpow_nonneg zero_le_two _))
                (div_nonneg (Real.rpow_nonneg hk_pos.le _) (riemannZetaReal_pos hs₀).le)
          _ = ((2 : ℝ) ^ max s₀ 0 * (2 : ℝ) ^ max s₀ 0) / riemannZetaReal s₀ * (k : ℝ) ^ (-s₀) := by
              ring
    have hsplit1 := (hsumm.comp_injective (add_right_injective 1)).tsum_eq_zero_add
    simp only [Function.comp_apply, Nat.add_comm 1] at hsplit1
    rw [hsumm.tsum_eq_zero_add, hsplit1]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow, one_div, steinKernel_zero,
      mul_zero, steinKernel_one]
    have htail :
        (∑' b : ℕ,
          (((b + 1 + 1 : ℕ) : ℝ) ^ (-s₀) / riemannZetaReal s₀) *
            (steinKernel s₀ (b + 1 + 1) s * steinKernel s₀ (b + 1 + 1) t)) =
          ((1 - s) * (1 - t) / riemannZetaReal s₀) * ∑' k : ℕ,
            if k < 2 then 0
            else (k : ℝ) ^ (-s₀) * (s * t) ^ (k - 1) *
              (((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - s) * (((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - t) := by
      let f : ℕ → ℝ := fun k ↦
        if k < 2 then 0
        else (k : ℝ) ^ (-s₀) * (s * t) ^ (k - 1) *
          (((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - s) * (((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - t)
      have hfsumm : Summable f := by
        refine Summable.of_norm_bounded
          ((hasSum_nat_rpow_neg_riemannZetaReal hs₀).summable.mul_left
            (((2 : ℝ) ^ max s₀ 0 + 1) ^ 2)) fun k ↦ ?_
        dsimp [f]; split_ifs with hk2
        · rw [abs_zero]; positivity
        · have hk_ge : 2 ≤ k := by omega
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
          have hrat_pos : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos hk_pos (by linarith)
          have hst_le : |s * t| ≤ 1 := by
            rw [abs_of_nonneg (mul_nonneg hs.1 ht.1)]
            nlinarith [hs.1, hs.2, ht.1, ht.2]
          have hfac_s : |((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - s| ≤ (2 : ℝ) ^ max s₀ 0 + 1 := by
            calc |((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - s|
                ≤ |((k : ℝ) / ((k : ℝ) - 1)) ^ s₀| + |s| := abs_sub _ _
              _ ≤ (2 : ℝ) ^ max s₀ 0 + 1 := by
                  rw [abs_of_pos (Real.rpow_pos_of_pos hrat_pos _), abs_of_nonneg hs.1]
                  linarith [ratio_rpow_le_two_rpow_max s₀ hk_ge, hs.2]
          have hfac_t : |((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - t| ≤ (2 : ℝ) ^ max s₀ 0 + 1 := by
            calc |((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - t|
                ≤ |((k : ℝ) / ((k : ℝ) - 1)) ^ s₀| + |t| := abs_sub _ _
              _ ≤ (2 : ℝ) ^ max s₀ 0 + 1 := by
                  rw [abs_of_pos (Real.rpow_pos_of_pos hrat_pos _), abs_of_nonneg ht.1]
                  linarith [ratio_rpow_le_two_rpow_max s₀ hk_ge, ht.2]
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hk_pos _), abs_pow]
          calc (k : ℝ) ^ (-s₀) * |s * t| ^ (k - 1) *
                |((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - s| * |((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ - t|
              ≤ (k : ℝ) ^ (-s₀) * 1 ^ (k - 1) *
                  ((2 : ℝ) ^ max s₀ 0 + 1) * ((2 : ℝ) ^ max s₀ 0 + 1) := by
                gcongr
            _ = ((2 : ℝ) ^ max s₀ 0 + 1) ^ 2 * (k : ℝ) ^ (-s₀) := by ring
      have hf0 : f 0 = 0 := by simp [f]
      have hf1 : f 1 = 0 := by simp [f]
      have hsplit2 := (hfsumm.comp_injective (add_right_injective 1)).tsum_eq_zero_add
      simp only [Function.comp_apply, Nat.add_comm 1] at hsplit2
      rw [hfsumm.tsum_eq_zero_add, hsplit2, zero_add, hf0, hf1, zero_add, zero_add,
        ← tsum_mul_left]
      refine tsum_congr fun b ↦ ?_
      have hb_ge : 2 ≤ b + 1 + 1 := by omega
      simp only [steinKernel_of_two_le s₀ hb_ge, f, show ¬ (b + 1 + 1 < 2) by omega, ite_false]
      rw [mul_pow]
      ring
    rw [htail]
    ring
  rw [hhh_series, limitNullCovKernel_def]
  field_simp [hI_pos.ne']
  ring

/-- The limiting Gaussian covariance operator `C : L^2_w →L[ℝ] L^2_w` (`main.tex:527–532`). -/
def limitNullCovOperator (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (s₀ : ℝ) : Lp ℝ 2 (unitIntervalWeightMeasure w) →L[ℝ]
      Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  centeredCovarianceOperator ((zipfMeasure s₀).map (limitNullSummandLp w hw_int s₀))

/-- Positivity of `limitNullCovOperator`. -/
theorem isPositive_limitNullCovOperator (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))] (s₀ : ℝ) :
    (limitNullCovOperator w hw_int s₀).IsPositive := by
  unfold limitNullCovOperator
  exact isPositive_centeredCovarianceOperator _

private lemma memLp_id_map_limitNullSummandLp (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))] {s₀ : ℝ} (hs₀ : 1 < s₀) :
    SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w)) ∧
      IsProbabilityMeasure (zipfMeasure s₀) ∧
      MemLp (id : Lp ℝ 2 (unitIntervalWeightMeasure w) → _) 2
        ((zipfMeasure s₀).map (limitNullSummandLp w hw_int s₀)) := by
  have _ := separableSpace_lp_unitIntervalWeightMeasure hw_int
  have hsc : SecondCountableTopology (Lp ℝ 2 (unitIntervalWeightMeasure w)) :=
    UniformSpace.secondCountable_of_separable _
  have hp : IsProbabilityMeasure (zipfMeasure s₀) := isProbabilityMeasure_zipfMeasure hs₀
  have hlp := memLp_limitNullSummandLp w hw_int hs₀
  exact ⟨hsc, hp, (memLp_map_measure_iff aestronglyMeasurable_id hlp.aemeasurable).mpr hlp⟩

/-- `limitNullCovOperator` belongs to the trace-class ideal on `L^2_w([0, 1])`. -/
theorem limitNullCovOperator_mem_traceClass (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))] {s₀ : ℝ} (hs₀ : 1 < s₀) :
    limitNullCovOperator w hw_int s₀ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 (unitIntervalWeightMeasure w))
        (Lp ℝ 2 (unitIntervalWeightMeasure w))).finiteSubmodule := by
  obtain ⟨_, _, hid⟩ := memLp_id_map_limitNullSummandLp w hw_int hs₀
  unfold limitNullCovOperator
  exact centeredCovarianceOperator_mem_traceClass hid

/-- Centered mean `∫ x, limitNullSummandLp w hw_int s₀ x ∂zipfMeasure s₀ = 0` for `1 < s₀`. -/
theorem integral_limitNullSummandLp (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {s₀ : ℝ} (hs₀ : 1 < s₀) :
    ∫ x : ℕ, limitNullSummandLp w hw_int s₀ x ∂zipfMeasure s₀ = 0 := by
  have _ := isProbabilityMeasure_zipfMeasure hs₀
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  have h1 : Integrable (fun x : ℕ ↦ steinKernelLp w hw_int s₀ x) (zipfMeasure s₀) :=
    Integrable.of_bound continuous_of_discreteTopology.aestronglyMeasurable
      (√((unitIntervalWeightMeasure w).real Set.univ) * (2 : ℝ) ^ max s₀ 0)
      (Eventually.of_forall fun x ↦ norm_toLp_le_of_bound_aux hw_int
        (memLp_steinKernel w hw_int s₀ x) (Real.rpow_nonneg zero_le_two _)
        (fun _ ht ↦ abs_steinKernel_le s₀ x ht))
  have h2 : Integrable (fun x : ℕ ↦
      ((zetaFisherInfo s₀)⁻¹ * zetaScore s₀ x) • expectedSteinDerivLp w hw_int s₀)
      (zipfMeasure s₀) :=
    ((integrable_zetaScore_zipfMeasure hs₀).const_mul (zetaFisherInfo s₀)⁻¹).smul_const _
  simp_rw [limitNullSummandLp_def]
  rw [integral_add h1 h2, integral_smul_const, integral_const_mul,
    integral_zetaScore_zipfMeasure hs₀, mul_zero, zero_smul, add_zero]
  have hinner : ∀ φ : Lp ℝ 2 (unitIntervalWeightMeasure w),
      ⟪φ, ∫ x : ℕ, steinKernelLp w hw_int s₀ x ∂zipfMeasure s₀⟫ = 0 := by
    intro φ
    change (innerSL ℝ φ) (∫ x : ℕ, steinKernelLp w hw_int s₀ x ∂zipfMeasure s₀) = 0
    rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ φ) h1]
    have hpt (x : ℕ) :
        (innerSL ℝ φ) (steinKernelLp w hw_int s₀ x) =
          ∫ t, φ t * steinKernel s₀ x t ∂unitIntervalWeightMeasure w := by
      rw [innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_steinKernelLp w hw_int s₀ x] with t ht
      simp only [RCLike.inner_apply, conj_trivial, ht, mul_comm]
    simp_rw [hpt]
    have hprod : Integrable (Function.uncurry fun x : ℕ ↦ fun t : ℝ ↦ φ t * steinKernel s₀ x t)
        ((zipfMeasure s₀).prod (unitIntervalWeightMeasure w)) := by
      refine ⟨?_, ?_⟩
      · have hm2 : Measurable (fun p : ℕ × ℝ ↦ steinKernel s₀ p.1 p.2) :=
          measurable_from_prod_countable_right fun x ↦ (continuous_steinKernel s₀ x).measurable
        exact ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul hm2.aestronglyMeasurable
      · have hdom : Integrable (fun p : ℕ × ℝ ↦ ‖φ p.2‖ * (2 : ℝ) ^ max s₀ 0)
            ((zipfMeasure s₀).prod (unitIntervalWeightMeasure w)) :=
          (((Lp.memLp φ).integrable one_le_two).norm.mul_const
            ((2 : ℝ) ^ max s₀ 0)).comp_snd (μ := zipfMeasure s₀)
        refine hdom.hasFiniteIntegral.mono' ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae
          (ae_mem_Icc_unitIntervalWeightMeasure w)] with p hp
        dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_steinKernel_le s₀ p.1 hp) (abs_nonneg _)
    rw [integral_integral_swap hprod]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
    rw [Pi.zero_apply, integral_const_mul,
      (forall_integral_steinKernel_eq_zero_iff (zipfMeasure_singleton_zero s₀) hs₀).mpr
        rfl t ht, mul_zero]
  have hself := hinner (∫ x : ℕ, steinKernelLp w hw_int s₀ x ∂zipfMeasure s₀)
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
  exact hself

/-- Inner product representation `⟪C u, v⟫ = E_{s₀}[⟪W_{s₀}(X), u⟫ ⟪W_{s₀}(X), v⟫]`. -/
theorem inner_limitNullCovOperator_eq_integral (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))] {s₀ : ℝ} (hs₀ : 1 < s₀)
    (u v : Lp ℝ 2 (unitIntervalWeightMeasure w)) :
    ⟪limitNullCovOperator w hw_int s₀ u, v⟫ =
      ∫ x : ℕ, ⟪limitNullSummandLp w hw_int s₀ x, u⟫ *
        ⟪limitNullSummandLp w hw_int s₀ x, v⟫ ∂zipfMeasure s₀ := by
  obtain ⟨_, _, hid⟩ := memLp_id_map_limitNullSummandLp w hw_int hs₀
  have hlp := memLp_limitNullSummandLp w hw_int hs₀
  let μ : Measure (Lp ℝ 2 (unitIntervalWeightMeasure w)) :=
    (zipfMeasure s₀).map (limitNullSummandLp w hw_int s₀)
  have hmean : μ[id] = 0 := by
    rw [integral_map hlp.aemeasurable aestronglyMeasurable_id]
    simpa using integral_limitNullSummandLp w hw_int hs₀
  rw [limitNullCovOperator, inner_centeredCovarianceOperator_eq_integral hid u v, hmean]
  simp only [sub_zero]
  rw [integral_map hlp.aemeasurable
    (((continuous_id.inner continuous_const).mul
      (continuous_id.inner continuous_const)).aestronglyMeasurable)]

/-- Operator trace `C.operatorTrace = E_{s₀}[‖W_{s₀}(X)‖^2]`. -/
theorem operatorTrace_limitNullCovOperator (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))] {s₀ : ℝ} (hs₀ : 1 < s₀) :
    (limitNullCovOperator w hw_int s₀).operatorTrace =
      ∫ x : ℕ, ‖limitNullSummandLp w hw_int s₀ x‖ ^ 2 ∂zipfMeasure s₀ := by
  obtain ⟨_, _, hid⟩ := memLp_id_map_limitNullSummandLp w hw_int hs₀
  have hlp := memLp_limitNullSummandLp w hw_int hs₀
  let μ : Measure (Lp ℝ 2 (unitIntervalWeightMeasure w)) :=
    (zipfMeasure s₀).map (limitNullSummandLp w hw_int s₀)
  have hmean : μ[id] = 0 := by
    rw [integral_map hlp.aemeasurable aestronglyMeasurable_id]
    simpa using integral_limitNullSummandLp w hw_int hs₀
  rw [limitNullCovOperator, operatorTrace_centeredCovarianceOperator hid, hmean]
  simp only [sub_zero]
  exact integral_map hlp.aemeasurable (by fun_prop : Continuous fun z :
    Lp ℝ 2 (unitIntervalWeightMeasure w) ↦ ‖z‖ ^ 2).aestronglyMeasurable

/-- **Non-degeneracy (`C ≠ 0`)**: whenever `1 < s₀` and `w` is a.e. positive on `[0, 1]`,
`limitNullCovOperator w hw_int s₀ ≠ 0`. -/
theorem limitNullCovOperator_ne_zero {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {s₀ : ℝ} (hs₀ : 1 < s₀) :
    limitNullCovOperator w hw_int s₀ ≠ 0 := by
  have _ := isProbabilityMeasure_zipfMeasure hs₀
  intro hzero
  have hvanish (u : Lp ℝ 2 (unitIntervalWeightMeasure w)) :
      ∀ᵐ x : ℕ ∂zipfMeasure s₀, ⟪limitNullSummandLp w hw_int s₀ x, u⟫ ^ 2 = 0 := by
    have h0 : ∫ x : ℕ, ⟪limitNullSummandLp w hw_int s₀ x, u⟫ ^ 2 ∂zipfMeasure s₀ = 0 := by
      have hcov := inner_limitNullCovOperator_eq_integral w hw_int hs₀ u u
      rw [hzero, zero_apply, inner_zero_left] at hcov
      simpa only [sq] using hcov.symm
    refine (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) ?_).mp h0
    refine (((memLp_limitNullSummandLp w hw_int hs₀).integrable_norm_pow (by norm_num)).mul_const
      (‖u‖ ^ 2)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ u) 2
  have hx1 : limitNullSummandLp w hw_int s₀ 1 = 0 := by
    have h1 := ae_iff.mp (hvanish (limitNullSummandLp w hw_int s₀ 1))
    by_contra hne1
    have hpos1 : (0 : ℝ≥0∞) < zipfMeasure s₀ {1} := by
      rw [zipfMeasure_singleton hs₀ 1, zipfWeight_def, zipfWeightReal_def, ← riemannZetaReal_def]
      exact ENNReal.ofReal_pos.mpr (div_pos (by simp) (riemannZetaReal_pos hs₀))
    have hsub1 : ({1} : Set ℕ) ⊆
        {x : ℕ | ¬ ⟪limitNullSummandLp w hw_int s₀ x, limitNullSummandLp w hw_int s₀ 1⟫ ^ 2 = 0} :=
      Set.singleton_subset_iff.mpr fun h0 ↦ by
        rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero] at h0
        exact hne1 h0
    exact hpos1.ne' (measure_mono_null hsub1 h1)
  have hx2 : limitNullSummandLp w hw_int s₀ 2 = 0 := by
    have h1 := ae_iff.mp (hvanish (limitNullSummandLp w hw_int s₀ 2))
    by_contra hne2
    have hpos2 : (0 : ℝ≥0∞) < zipfMeasure s₀ {2} := by
      rw [zipfMeasure_singleton hs₀ 2, zipfWeight_def, zipfWeightReal_def, ← riemannZetaReal_def]
      exact ENNReal.ofReal_pos.mpr
        (div_pos (Real.rpow_pos_of_pos two_pos _) (riemannZetaReal_pos hs₀))
    have hsub2 : ({2} : Set ℕ) ⊆
        {x : ℕ | ¬ ⟪limitNullSummandLp w hw_int s₀ x, limitNullSummandLp w hw_int s₀ 2⟫ ^ 2 = 0} :=
      Set.singleton_subset_iff.mpr fun h0 ↦ by
        rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero] at h0
        exact hne2 h0
    exact hpos2.ne' (measure_mono_null hsub2 h1)
  have hae1 : ∀ᵐ t ∂unitIntervalWeightMeasure w, limitNullSummand s₀ 1 t = 0 := by
    filter_upwards [coeFn_limitNullSummandLp w hw_int s₀ 1,
      hx1 ▸ Lp.coeFn_zero ℝ 2 (unitIntervalWeightMeasure w)] with t ht1 ht0
    exact ht1.symm.trans ht0
  have hae2 : ∀ᵐ t ∂unitIntervalWeightMeasure w, limitNullSummand s₀ 2 t = 0 := by
    filter_upwards [coeFn_limitNullSummandLp w hw_int s₀ 2,
      hx2 ▸ Lp.coeFn_zero ℝ 2 (unitIntervalWeightMeasure w)] with t ht2 ht0
    exact ht2.symm.trans ht0
  have hae_vol := (ae_unitIntervalWeightMeasure_iff hw_int.aestronglyMeasurable.aemeasurable
    hw_pos).mp (hae1.and hae2)
  let c₀ : ℝ := (zetaFisherInfo s₀)⁻¹ * negLogDerivZeta s₀
  let c₂ : ℝ := (zetaFisherInfo s₀)⁻¹ * (-Real.log 2 + negLogDerivZeta s₀)
  have hc₀ : 0 < c₀ :=
    mul_pos (inv_pos.mpr (zetaFisherInfo_pos hs₀)) (negLogDerivZeta_pos hs₀)
  have hpoly_ae : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      t * (1 - t) * (-c₂ - c₀ * ((2 : ℝ) ^ s₀ - t)) = 0 := by
    filter_upwards [hae_vol] with t ⟨ht1, ht2⟩
    have h1' : -t * (1 - t) + c₀ * expectedSteinDeriv s₀ t = 0 := by
      have h1_raw := ht1
      rw [limitNullSummand_def, steinKernel_one, zetaScore_def, Nat.cast_one, Real.log_one,
        neg_zero, zero_add] at h1_raw
      dsimp [c₀]; linarith
    have h2' : (1 - t) * t * ((2 : ℝ) ^ s₀ - t) + c₂ * expectedSteinDeriv s₀ t = 0 := by
      have hk2 := steinKernel_of_two_le s₀ (le_rfl : 2 ≤ 2) t
      norm_num at hk2
      have h2_raw := ht2
      rw [limitNullSummand_def, hk2, zetaScore_def, Nat.cast_ofNat] at h2_raw
      dsimp [c₂]; linarith
    linear_combination c₂ * h1' - c₀ * h2'
  have hzero_set : {t : ℝ | t * (1 - t) * (-c₂ - c₀ * ((2 : ℝ) ^ s₀ - t)) = 0} ⊆
      {0, 1, (2 : ℝ) ^ s₀ + c₂ / c₀} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, mul_eq_zero, sub_eq_zero] at ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases ht with (rfl | h1) | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h1.symm)
    · right; right
      have : c₀ * t = c₀ * (2 : ℝ) ^ s₀ + c₂ := by linarith
      exact mul_left_cancel₀ hc₀.ne' (by linarith [mul_div_cancel₀ c₂ hc₀.ne'])
  have hnull_compl : (volume.restrict (Set.Icc (0 : ℝ) 1))
      {t : ℝ | ¬ t * (1 - t) * (-c₂ - c₀ * ((2 : ℝ) ^ s₀ - t)) = 0} = 0 :=
    ae_iff.mp hpoly_ae
  have hnull_zero : (volume.restrict (Set.Icc (0 : ℝ) 1))
      {t : ℝ | t * (1 - t) * (-c₂ - c₀ * ((2 : ℝ) ^ s₀ - t)) = 0} = 0 :=
    measure_mono_null hzero_set
      (((Set.finite_singleton _).insert _).insert _ |>.measure_zero _)
  have huniv_zero : (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 0 := by
    have hunion : (Set.univ : Set ℝ) =
        {t : ℝ | t * (1 - t) * (-c₂ - c₀ * ((2 : ℝ) ^ s₀ - t)) = 0} ∪
          {t : ℝ | ¬ t * (1 - t) * (-c₂ - c₀ * ((2 : ℝ) ^ s₀ - t)) = 0} := by
      ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]; tauto
    rw [hunion]
    exact measure_union_null hnull_zero hnull_compl
  have hpos_vol : (0 : ℝ≥0∞) < (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    simp
  exact hpos_vol.ne' huniv_zero

end CovarianceOperator

end Papers.arxiv_2512_24128
