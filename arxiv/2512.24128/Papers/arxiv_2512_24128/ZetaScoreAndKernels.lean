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

public import PaperLib.NumberTheory.LSeries.RealZeta.Basic
public import PaperLib.NumberTheory.LSeries.RealZeta.LogDeriv
public import PaperLib.NumberTheory.LSeries.RealZeta.Inverse
public import Papers.arxiv_2512_24128.TestStatistic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Variance

/-!
# Zeta Score Function, Maximum-Likelihood Estimator, and Derivative Kernels (`arXiv:2512.24128v1`)

Formalizes the Zeta score function `u(x; s) = -log x - ζ'(s)/ζ(s)`, the maximum-likelihood
estimator `s_hat_n` via `RiemannZeta.invNegLogDerivZeta`, score integrability and variance equal
to the Zipf Fisher information `RiemannZeta.zetaFisherInfo s`, the `L^2_w([0, 1])` derivative
kernels `g_s(x, ·)` and `a_s(·) = E_{Zeta(s)}[g_s(X, ·)]`, and the helping processes
`\widetilde{Z}_n` and `\widehat{Z}_n` from Section 2.1 of Bruno Ebner and Daniel Hlubinka,
*A goodness-of-fit test for the Zeta distribution with unknown parameter* (`arXiv:2512.24128v1`),
under standard Lean axioms.

## Main declarations

* **Score function, MLE, and moments**: `Papers.arxiv_2512_24128.zetaScore`,
  `Papers.arxiv_2512_24128.zetaScore_def`, `Papers.arxiv_2512_24128.zetaMLE`,
  `Papers.arxiv_2512_24128.zetaMLE_def`,
  `Papers.arxiv_2512_24128.one_lt_zetaMLE_of_exists`,
  `Papers.arxiv_2512_24128.zetaMLE_eq_iff`,
  `Papers.arxiv_2512_24128.integrable_log_pow_zipfMeasure`,
  `Papers.arxiv_2512_24128.memLp_log_zipfMeasure`,
  `Papers.arxiv_2512_24128.integral_log_zipfMeasure`,
  `Papers.arxiv_2512_24128.integrable_zetaScore_zipfMeasure`,
  `Papers.arxiv_2512_24128.memLp_zetaScore_zipfMeasure`,
  `Papers.arxiv_2512_24128.integral_zetaScore_zipfMeasure`,
  `Papers.arxiv_2512_24128.integral_zetaScore_sq_zipfMeasure`,
  `Papers.arxiv_2512_24128.variance_zetaScore_zipfMeasure`.
* **`L^2_w` derivative kernels & helping processes**:
  `Papers.arxiv_2512_24128.memLp_steinKernelDeriv`,
  `Papers.arxiv_2512_24128.steinKernelDerivLp`,
  `Papers.arxiv_2512_24128.steinKernelDerivLp_def`,
  `Papers.arxiv_2512_24128.coeFn_steinKernelDerivLp`,
  `Papers.arxiv_2512_24128.expectedSteinDeriv`,
  `Papers.arxiv_2512_24128.expectedSteinDeriv_def`,
  `Papers.arxiv_2512_24128.expectedSteinDeriv_eq_tsum`,
  `Papers.arxiv_2512_24128.abs_expectedSteinDeriv_le`,
  `Papers.arxiv_2512_24128.continuousOn_expectedSteinDeriv`,
  `Papers.arxiv_2512_24128.memLp_expectedSteinDeriv`,
  `Papers.arxiv_2512_24128.expectedSteinDerivLp`,
  `Papers.arxiv_2512_24128.expectedSteinDerivLp_def`,
  `Papers.arxiv_2512_24128.coeFn_expectedSteinDerivLp`,
  `Papers.arxiv_2512_24128.tildeSteinLp`,
  `Papers.arxiv_2512_24128.tildeSteinLp_def`,
  `Papers.arxiv_2512_24128.hatSteinLp`,
  `Papers.arxiv_2512_24128.hatSteinLp_def`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_24128

open RiemannZeta

/-! ### 1. Zeta Score Function, Maximum Likelihood Estimator, and Score Moments -/

section ScoreAndMLE

/-- The Zeta score function `u(x; s) = -log x - ζ'(s) / ζ(s) = -log x + negLogDerivZeta s`. -/
def zetaScore (s : ℝ) (x : ℕ) : ℝ :=
  -Real.log (x : ℝ) + negLogDerivZeta s

/-- Definitional formula for `zetaScore`. -/
theorem zetaScore_def (s : ℝ) (x : ℕ) :
    zetaScore s x = -Real.log (x : ℝ) + negLogDerivZeta s := rfl

/-- The Zeta maximum-likelihood estimator `s_hat_n = invNegLogDerivZeta (n⁻¹ ∑ i, log X_i)`. -/
def zetaMLE (n : ℕ) (X : Fin n → ℕ) : ℝ :=
  invNegLogDerivZeta ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (X i : ℝ))

/-- Definitional formula for `zetaMLE`. -/
theorem zetaMLE_def (n : ℕ) (X : Fin n → ℕ) :
    zetaMLE n X = invNegLogDerivZeta ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (X i : ℝ)) := rfl

private lemma log_avg_pos_of_exists {n : ℕ} (hn : 0 < n) {X : Fin n → ℕ}
    (hgt : ∃ i, 2 ≤ X i) :
    0 < (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (X i : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := hgt
  have hsum : 0 < ∑ i : Fin n, Real.log (X i : ℝ) := by
    refine Finset.sum_pos' (fun i _ ↦ Real.log_natCast_nonneg (X i)) ⟨i₀, Finset.mem_univ _, ?_⟩
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < X i₀))
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) hsum

/-- Whenever `0 < n` and at least one observation satisfies `X i ≥ 2`, `zetaMLE n X > 1` and
solves `-ζ'(s_hat)/ζ(s_hat) = n⁻¹ ∑ log X_i`. -/
theorem one_lt_zetaMLE_of_exists {n : ℕ} (hn : 0 < n) {X : Fin n → ℕ}
    (hgt : ∃ i, 2 ≤ X i) :
    1 < zetaMLE n X ∧
      negLogDerivZeta (zetaMLE n X) = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (X i : ℝ) := by
  rw [zetaMLE_def]
  exact invNegLogDerivZeta_spec (log_avg_pos_of_exists hn hgt)

/-- Uniqueness characterization of the MLE equation on `(1, ∞)` when `∃ i, 2 ≤ X i`. -/
theorem zetaMLE_eq_iff {n : ℕ} (hn : 0 < n) {X : Fin n → ℕ}
    (hgt : ∃ i, 2 ≤ X i) {s : ℝ} (hs : 1 < s) :
    zetaMLE n X = s ↔ negLogDerivZeta s = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (X i : ℝ) := by
  rw [zetaMLE_def]
  exact invNegLogDerivZeta_eq_iff (log_avg_pos_of_exists hn hgt) hs

private lemma sum_dirac_zipfMeasure_integrable_iff {s : ℝ} (hs : 1 < s) (f : ℕ → ℝ) :
    Integrable f (zipfMeasure s) ↔
      Summable (fun x : ℕ ↦ zipfWeightReal s x * |f x|) := by
  rw [zipfMeasure_eq_sum_dirac hs, integrable_sum_dirac_iff (zipfWeight_ne_top s)]
  simp_rw [zipfWeight_toReal hs, Real.norm_eq_abs]

private lemma summable_log_pow_mul_rpow_neg {s : ℝ} (hs : 1 < s) (m : ℕ) :
    Summable fun n : ℕ ↦
      if n = 0 then 0 else Real.log (n : ℝ) ^ m * (n : ℝ) ^ (-s) :=
  (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal hs m).summable

/-- Every power `(log x) ^ m` is integrable under `zipfMeasure s` for `s > 1`. -/
theorem integrable_log_pow_zipfMeasure {s : ℝ} (hs : 1 < s) (m : ℕ) :
    Integrable (fun x : ℕ ↦ Real.log (x : ℝ) ^ m) (zipfMeasure s) := by
  rw [sum_dirac_zipfMeasure_integrable_iff hs]
  refine ((summable_log_pow_mul_rpow_neg hs m).mul_left (riemannZeta s).re⁻¹).congr fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zipfWeightReal_zero (by linarith : s ≠ 0)]
  · simp only [hx, ↓reduceIte]
    rw [zipfWeightReal_def, abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg x) m),
      div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg x)]
    ring

/-- For `s > 1`, `x ↦ Real.log (x : ℝ)` belongs to `L^2(zipfMeasure s)`. -/
theorem memLp_log_zipfMeasure {s : ℝ} (hs : 1 < s) :
    MemLp (fun x : ℕ ↦ Real.log (x : ℝ)) 2 (zipfMeasure s) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_log_pow_zipfMeasure hs 2)

/-- Expectation of `log X` under `zipfMeasure s` equals `negLogDerivZeta s = -ζ'(s)/ζ(s)`. -/
theorem integral_log_zipfMeasure {s : ℝ} (hs : 1 < s) :
    ∫ x : ℕ, Real.log (x : ℝ) ∂zipfMeasure s = negLogDerivZeta s := by
  rw [zipfMeasure_eq_sum_dirac hs, integral_sum_dirac (zipfWeight_ne_top s)]
  simp_rw [smul_eq_mul, zipfWeight_toReal hs, zipfWeightReal_def, ← riemannZetaReal_def]
  have hhas := hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal hs 1
  simp only [pow_one, neg_mul, one_mul, iteratedDeriv_one] at hhas
  have htsum : (∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-s) / riemannZetaReal s) =
      (∑' n : ℕ, if n = 0 then 0 else Real.log (n : ℝ) * (n : ℝ) ^ (-s)) /
        riemannZetaReal s := by
    rw [tsum_div_const]
    congr 1
    exact tsum_congr fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
  rw [show (∑' a : ℕ, ((a : ℝ) ^ (-s) / riemannZetaReal s) * Real.log (a : ℝ)) =
      ∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-s) / riemannZetaReal s from
    tsum_congr fun n ↦ by ring, htsum, hhas.tsum_eq, negLogDerivZeta_def, neg_div]

/-- For `s > 1`, `zetaScore s` is integrable under `zipfMeasure s`. -/
theorem integrable_zetaScore_zipfMeasure {s : ℝ} (hs : 1 < s) :
    Integrable (zetaScore s) (zipfMeasure s) := by
  have hprob := isProbabilityMeasure_zipfMeasure hs
  have hint1 : Integrable (fun x : ℕ ↦ Real.log (x : ℝ)) (zipfMeasure s) := by
    simpa only [pow_one] using integrable_log_pow_zipfMeasure hs 1
  exact hint1.neg.add (integrable_const _)

/-- For `s > 1`, `zetaScore s` belongs to `L^2(zipfMeasure s)`. -/
theorem memLp_zetaScore_zipfMeasure {s : ℝ} (hs : 1 < s) :
    MemLp (zetaScore s) 2 (zipfMeasure s) := by
  have hprob := isProbabilityMeasure_zipfMeasure hs
  exact (memLp_log_zipfMeasure hs).neg.add (memLp_const _)

/-- For `s > 1`, the score function has zero mean under `zipfMeasure s`. -/
theorem integral_zetaScore_zipfMeasure {s : ℝ} (hs : 1 < s) :
    ∫ x : ℕ, zetaScore s x ∂zipfMeasure s = 0 := by
  have hprob := isProbabilityMeasure_zipfMeasure hs
  have hint_neg : Integrable (fun x : ℕ ↦ -Real.log (x : ℝ)) (zipfMeasure s) := by
    simpa only [pow_one, neg_one_mul] using (integrable_log_pow_zipfMeasure hs 1).const_mul (-1)
  simp_rw [zetaScore_def]
  rw [integral_add hint_neg (integrable_const _), integral_neg, integral_log_zipfMeasure hs,
    integral_const, probReal_univ, smul_eq_mul, one_mul, neg_add_cancel]

/-- For `s > 1`, the second moment of `zetaScore s` under `zipfMeasure s` equals
`zetaFisherInfo s`. -/
theorem integral_zetaScore_sq_zipfMeasure {s : ℝ} (hs : 1 < s) :
    ∫ x : ℕ, zetaScore s x ^ 2 ∂zipfMeasure s = zetaFisherInfo s := by
  rw [zipfMeasure_eq_sum_dirac hs, integral_sum_dirac (zipfWeight_ne_top s)]
  simp_rw [smul_eq_mul, zipfWeight_toReal hs, zipfWeightReal_def, zetaScore_def,
    ← riemannZetaReal_def]
  have hrew : (fun a : ℕ ↦ ((a : ℝ) ^ (-s) / riemannZetaReal s) *
        (-Real.log (a : ℝ) + negLogDerivZeta s) ^ 2) =
      fun a : ℕ ↦ (if a = 0 then 0 else
        (Real.log (a : ℝ) - negLogDerivZeta s) ^ 2 * (a : ℝ) ^ (-s)) /
          riemannZetaReal s := by
    ext a
    rcases eq_or_ne a 0 with rfl | ha
    · simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    · simp only [ha, ↓reduceIte]; ring
  rw [hrew, tsum_div_const, ← zetaFisherInfo_eq_tsum hs]

/-- For `s > 1`, the variance of `zetaScore s` under `zipfMeasure s` equals
`zetaFisherInfo s`. -/
theorem variance_zetaScore_zipfMeasure {s : ℝ} (hs : 1 < s) :
    variance (zetaScore s) (zipfMeasure s) = zetaFisherInfo s := by
  rw [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable
      (integral_zetaScore_zipfMeasure hs),
    integral_zetaScore_sq_zipfMeasure hs]

end ScoreAndMLE

/-! ### 2. Derivative Kernels in `L^2_w` and Helping Processes -/

section HelpingProcesses

/-- For an integrable weight `w` on `[0, 1]`, `steinKernelDeriv s x` belongs to `L^2_w([0, 1])`. -/
theorem memLp_steinKernelDeriv (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x : ℕ) : MemLp (steinKernelDeriv s x) 2 (unitIntervalWeightMeasure w) := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  refine MemLp.of_bound (continuous_steinKernelDeriv s x).aestronglyMeasurable
    (Real.log 2 * 2 ^ max s 0) ?_
  filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
  simpa only [Real.norm_eq_abs] using abs_steinKernelDeriv_le s x ht

/-- The parameter-derivative Stein kernel `t ↦ g_s(x, t)` as an element of
`Lp ℝ 2 (unitIntervalWeightMeasure w)`. -/
def steinKernelDerivLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x : ℕ) : Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  (memLp_steinKernelDeriv w hw_int s x).toLp (steinKernelDeriv s x)

/-- Definitional formula for `steinKernelDerivLp`. -/
theorem steinKernelDerivLp_def (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x : ℕ) :
    steinKernelDerivLp w hw_int s x =
      (memLp_steinKernelDeriv w hw_int s x).toLp (steinKernelDeriv s x) := rfl

/-- The `Lp` element `steinKernelDerivLp w hw_int s x` agrees a.e. with `steinKernelDeriv s x`. -/
theorem coeFn_steinKernelDerivLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) (x : ℕ) :
    (steinKernelDerivLp w hw_int s x : ℝ → ℝ) =ᵐ[unitIntervalWeightMeasure w]
      steinKernelDeriv s x :=
  (memLp_steinKernelDeriv w hw_int s x).coeFn_toLp

/-- Expected derivative kernel `a_s(t) = E_{Zeta(s)}[g_s(X, t)]`. -/
def expectedSteinDeriv (s : ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℕ, steinKernelDeriv s x t ∂zipfMeasure s

/-- Definitional formula for `expectedSteinDeriv`. -/
theorem expectedSteinDeriv_def (s t : ℝ) :
    expectedSteinDeriv s t = ∫ x : ℕ, steinKernelDeriv s x t ∂zipfMeasure s := rfl

/-- For `1 < s` and `t : ℝ`, `expectedSteinDeriv s t` admits the explicit series formula
`((1 - t) / ζ(s)) * ∑' k, if k < 2 then 0 else t^(k-1) * (k/(k-1))^s * k^(-s) * log(k/(k-1))`.
-/
theorem expectedSteinDeriv_eq_tsum {s : ℝ} (hs : 1 < s) (t : ℝ) :
    expectedSteinDeriv s t =
      ((1 - t) / riemannZetaReal s) * ∑' k : ℕ,
        if k < 2 then 0
        else t ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ s * (k : ℝ) ^ (-s) *
          Real.log ((k : ℝ) / ((k : ℝ) - 1)) := by
  rw [expectedSteinDeriv_def, zipfMeasure_eq_sum_dirac hs,
    integral_sum_dirac (zipfWeight_ne_top s)]
  simp_rw [smul_eq_mul, zipfWeight_toReal hs, zipfWeightReal_def, ← riemannZetaReal_def]
  have hterm (k : ℕ) : ((k : ℝ) ^ (-s) / riemannZetaReal s) * steinKernelDeriv s k t =
      ((1 - t) / riemannZetaReal s) *
        (if k < 2 then 0 else t ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ s * (k : ℝ) ^ (-s) *
          Real.log ((k : ℝ) / ((k : ℝ) - 1))) := by
    by_cases hk : k < 2
    · simp only [hk, ↓reduceIte, mul_zero, steinKernelDeriv_def, show ¬ (2 ≤ k) by omega]
    · simp only [hk, ↓reduceIte]; rw [steinKernelDeriv_of_two_le s (by omega : 2 ≤ k) t]
      ring
  simp_rw [hterm, tsum_mul_left]

/-- Uniform bound on `|expectedSteinDeriv s t|` over `t ∈ [0, 1]` when `1 < s`. -/
theorem abs_expectedSteinDeriv_le {s : ℝ} (hs : 1 < s) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |expectedSteinDeriv s t| ≤ Real.log 2 * 2 ^ max s 0 := by
  have _ := isProbabilityMeasure_zipfMeasure hs
  rw [expectedSteinDeriv_def]
  refine (norm_integral_le_integral_norm (fun x : ℕ ↦ steinKernelDeriv s x t)).trans ?_
  calc ∫ x : ℕ, ‖steinKernelDeriv s x t‖ ∂zipfMeasure s
      ≤ ∫ _ : ℕ, Real.log 2 * 2 ^ max s 0 ∂zipfMeasure s := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
        simpa only [Real.norm_eq_abs] using abs_steinKernelDeriv_le s x ht
    _ = Real.log 2 * 2 ^ max s 0 := by simp

/-- Continuity of `expectedSteinDeriv s` on `[0, 1]` for `1 < s`. -/
theorem continuousOn_expectedSteinDeriv {s : ℝ} (hs : 1 < s) :
    ContinuousOn (expectedSteinDeriv s) (Set.Icc (0 : ℝ) 1) := by
  have _ := isProbabilityMeasure_zipfMeasure hs
  refine continuousOn_of_dominated (F := fun t x ↦ steinKernelDeriv s x t)
    (bound := fun _ ↦ Real.log 2 * 2 ^ max s 0)
    (fun _ _ ↦ Measurable.of_discrete.aestronglyMeasurable)
    (fun _ ht ↦ Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_steinKernelDeriv_le s x ht)
    (integrable_const _)
    (Eventually.of_forall fun x ↦ (continuous_steinKernelDeriv s x).continuousOn)

/-- `expectedSteinDeriv s` belongs to `L^2_w([0, 1])` for all `s`. -/
theorem memLp_expectedSteinDeriv (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (s : ℝ) :
    MemLp (expectedSteinDeriv s) 2 (unitIntervalWeightMeasure w) := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  by_cases hs : 1 < s
  · refine MemLp.of_bound ?_ (Real.log 2 * 2 ^ max s 0) ?_
    · have hrestrict : (unitIntervalWeightMeasure w).restrict (Set.Icc (0 : ℝ) 1) =
          unitIntervalWeightMeasure w :=
        Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_unitIntervalWeightMeasure w)
      rw [← hrestrict]
      exact (continuousOn_expectedSteinDeriv hs).aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
      simpa only [Real.norm_eq_abs] using abs_expectedSteinDeriv_le hs ht
  · have hzero : expectedSteinDeriv s = 0 := by
      ext t; simp [expectedSteinDeriv_def, zipfMeasure_of_le_one (not_lt.mp hs)]
    rw [hzero]; exact MemLp.zero

/-- The expected derivative kernel `a_s(·) = E_{Zeta(s)}[g_s(X, ·)]` in `L^2_w([0, 1])`. -/
def expectedSteinDerivLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) : Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  (memLp_expectedSteinDeriv w hw_int s).toLp (expectedSteinDeriv s)

/-- Definitional formula for `expectedSteinDerivLp`. -/
theorem expectedSteinDerivLp_def (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (s : ℝ) :
    expectedSteinDerivLp w hw_int s =
      (memLp_expectedSteinDeriv w hw_int s).toLp (expectedSteinDeriv s) := rfl

/-- The `Lp` element `expectedSteinDerivLp w hw_int s` agrees a.e. with `expectedSteinDeriv s`. -/
theorem coeFn_expectedSteinDerivLp (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (s : ℝ) :
    (expectedSteinDerivLp w hw_int s : ℝ → ℝ) =ᵐ[unitIntervalWeightMeasure w]
      expectedSteinDeriv s :=
  (memLp_expectedSteinDeriv w hw_int s).coeFn_toLp

/-- Helping process `\widetilde{Z}_n(·; s_c)` in `L^2_w([0, 1])`. -/
def tildeSteinLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (n : ℕ)
    (s₀ s_hat : ℝ) (X : Fin n → ℕ) : Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  (√(n : ℝ))⁻¹ • ∑ j : Fin n,
    (steinKernelLp w hw_int s₀ (X j) + (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j))

/-- Definitional formula for `tildeSteinLp`. -/
theorem tildeSteinLp_def (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (n : ℕ)
    (s₀ s_hat : ℝ) (X : Fin n → ℕ) :
    tildeSteinLp w hw_int n s₀ s_hat X =
      (√(n : ℝ))⁻¹ • ∑ j : Fin n,
        (steinKernelLp w hw_int s₀ (X j) +
          (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j)) := rfl

/-- Helping process `\widehat{Z}_n(·; s_c)` in `L^2_w([0, 1])`. -/
def hatSteinLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (n : ℕ)
    (s₀ : ℝ) (X : Fin n → ℕ) : Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  (√(n : ℝ))⁻¹ • ∑ j : Fin n,
    (steinKernelLp w hw_int s₀ (X j) +
      ((zetaFisherInfo s₀)⁻¹ * zetaScore s₀ (X j)) • expectedSteinDerivLp w hw_int s₀)

/-- Definitional formula for `hatSteinLp`. -/
theorem hatSteinLp_def (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (n : ℕ)
    (s₀ : ℝ) (X : Fin n → ℕ) :
    hatSteinLp w hw_int n s₀ X =
      (√(n : ℝ))⁻¹ • ∑ j : Fin n,
        (steinKernelLp w hw_int s₀ (X j) +
          ((zetaFisherInfo s₀)⁻¹ * zetaScore s₀ (X j)) •
            expectedSteinDerivLp w hw_int s₀) := rfl

end HelpingProcesses

end Papers.arxiv_2512_24128
