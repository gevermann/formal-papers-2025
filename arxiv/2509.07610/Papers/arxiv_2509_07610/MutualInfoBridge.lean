module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Mehmood, Ioannis Krikidis, Ghassan M.
   Kraidy, "Asymmetric Modulation Design for Fluid-Antenna SWIPT Systems", arXiv:2509.07610
   (v1), https://arxiv.org/abs/2509.07610v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07610.Defs
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Channel Mutual Information Bridge, Capacity Bounds & Data-Processing Monotonicity

Formalizes instantaneous discrete-input mutual information (`Eq. (3)`), complex quadratic
expansions, integrability under zero-mean complex noise, equivalence with
`InformationTheory.channelMutualInfo` over `InformationTheory.complexAWGNKernel`, AWGN Shannon
capacity bounds, and data-processing monotonicity in channel gain, power-splitting ratio $\rho$,
and noise variance.
-/

public section

namespace Papers.arxiv_2509_07610

open MeasureTheory Finset
open scoped ENNReal ProbabilityTheory ComplexOrder

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [integral_add (hf j (Finset.mem_insert_self j s))
      (integrable_sum_finset μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measure_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.sum_insert hj, add_apply, ih]

private lemma lintegral_sum_finset_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.sum_insert hj, lintegral_add_measure, ih]

private lemma lintegral_sum_finset_fun {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [lintegral_add_left (hf j (Finset.mem_insert_self j s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Instantaneous DIMI Properties -/

/-- Exact rescaling identity linking `dimiInstantaneous` (denominator $2\rho N_0$) to
`dimiInstantaneousUnscaled` with effective noise variance $\rho N_0$. -/
theorem dimiInstantaneous_eq_unscaled {M : ℕ} (ρ N₀ : ℝ) (h : ℂ) (x : Fin M → ℂ)
    (μN : Measure ℂ) :
    dimiInstantaneous ρ N₀ h x μN = dimiInstantaneousUnscaled ρ (ρ * N₀) h x μN := by
  rw [dimiInstantaneous_def, dimiInstantaneousUnscaled_def]
  refine congrArg (fun u ↦ Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) * u) ?_
  refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  refine congrArg (Real.logb 2) (Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp ?_)
  ring

/-- Unscaled instantaneous DIMI never exceeds $\log_2 M$. -/
theorem dimiInstantaneousUnscaled_le_logb_card {M : ℕ} (ρ N₀ : ℝ) (h : ℂ)
    (x : Fin M → ℂ) (μN : Measure ℂ) :
    dimiInstantaneousUnscaled ρ N₀ h x μN ≤ Real.logb 2 (M : ℝ) := by
  rw [dimiInstantaneousUnscaled_def]
  have hterm : ∀ k : Fin M, 0 ≤ ∫ η : ℂ,
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) ∂μN := by
    intro k
    refine integral_nonneg fun η ↦ Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ?_
    have h1 : (1 : ℝ) = Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η -
        (Real.sqrt ρ : ℂ) * h * x k‖ ^ 2 - ‖η‖ ^ 2) / (2 * N₀))) := by simp
    rw [h1]
    exact Finset.single_le_sum
      (f := fun i : Fin M ↦ Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η -
        (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 - ‖η‖ ^ 2) / (2 * N₀))))
      (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ k)
  have hsum_nonneg : 0 ≤ (1 / (M : ℝ)) * ∑ k : Fin M, ∫ η : ℂ,
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) ∂μN :=
    mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun k _ ↦ hterm k)
  linarith

/-- Instantaneous DIMI (`Eq. (3)`) never exceeds $\log_2 M$. -/
theorem dimiInstantaneous_le_logb_card {M : ℕ} (ρ N₀ : ℝ) (h : ℂ)
    (x : Fin M → ℂ) (μN : Measure ℂ) :
    dimiInstantaneous ρ N₀ h x μN ≤ Real.logb 2 (M : ℝ) := by
  rw [dimiInstantaneous_eq_unscaled]
  exact dimiInstantaneousUnscaled_le_logb_card ρ (ρ * N₀) h x μN

/-- Unscaled instantaneous DIMI vanishes on a degenerate constant constellation. -/
theorem dimiInstantaneousUnscaled_eq_zero_of_const {M : ℕ} (hM : 0 < M) (ρ N₀ : ℝ) (h : ℂ)
    (x₀ : ℂ) (μN : Measure ℂ) [IsProbabilityMeasure μN] :
    dimiInstantaneousUnscaled ρ N₀ h (fun _ : Fin M ↦ x₀) μN = 0 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [dimiInstantaneousUnscaled_def]
  simp only [add_sub_cancel_left, sub_self, zero_div, neg_zero, Real.exp_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul]
  field_simp; ring

/-- Instantaneous DIMI (`Eq. (3)`) vanishes on a degenerate constant constellation. -/
theorem dimiInstantaneous_eq_zero_of_const {M : ℕ} (hM : 0 < M) (ρ N₀ : ℝ) (h : ℂ)
    (x₀ : ℂ) (μN : Measure ℂ) [IsProbabilityMeasure μN] :
    dimiInstantaneous ρ N₀ h (fun _ : Fin M ↦ x₀) μN = 0 := by
  rw [dimiInstantaneous_eq_unscaled]
  exact dimiInstantaneousUnscaled_eq_zero_of_const hM ρ (ρ * N₀) h x₀ μN

/-- Unscaled instantaneous DIMI vanishes when the power-splitting ratio $\rho = 0$. -/
theorem dimiInstantaneousUnscaled_rho_zero {M : ℕ} (hM : 0 < M) (N₀ : ℝ) (h : ℂ)
    (x : Fin M → ℂ) (μN : Measure ℂ) [IsProbabilityMeasure μN] :
    dimiInstantaneousUnscaled 0 N₀ h x μN = 0 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [dimiInstantaneousUnscaled_def]
  simp only [Real.sqrt_zero, Complex.ofReal_zero, zero_mul, zero_add, sub_zero, sub_self,
    zero_div, neg_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, integral_const, probReal_univ, one_smul]
  field_simp; ring

/-- Instantaneous DIMI (`Eq. (3)`) vanishes when the power-splitting ratio $\rho = 0$. -/
theorem dimiInstantaneous_rho_zero {M : ℕ} (hM : 0 < M) (N₀ : ℝ) (h : ℂ)
    (x : Fin M → ℂ) (μN : Measure ℂ) [IsProbabilityMeasure μN] :
    dimiInstantaneous 0 N₀ h x μN = 0 := by
  rw [dimiInstantaneous_eq_unscaled]
  exact dimiInstantaneousUnscaled_rho_zero hM (0 * N₀) h x μN

/-! ### Algebraic Identity & Noise Integrability -/

/-- Exact complex quadratic expansion from `Appendix_A.tex:19-25`. -/
theorem normSq_signal_add_noise_sub {ρ : ℝ} (hρ : 0 ≤ ρ) (h xk xi η : ℂ) :
    ‖(Real.sqrt ρ : ℂ) * h * xk + η - (Real.sqrt ρ : ℂ) * h * xi‖ ^ 2 - ‖η‖ ^ 2 =
      ρ * ‖h‖ ^ 2 * ‖xk - xi‖ ^ 2 +
        2 * Real.sqrt ρ * (η * star (h * (xk - xi))).re := by
  have hrew : (Real.sqrt ρ : ℂ) * h * xk + η - (Real.sqrt ρ : ℂ) * h * xi =
      (Real.sqrt ρ : ℂ) * (h * (xk - xi)) + η := by ring
  rw [hrew, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  have hsq : Complex.normSq ((Real.sqrt ρ : ℂ) * (h * (xk - xi))) =
      ρ * ‖h‖ ^ 2 * ‖xk - xi‖ ^ 2 := by
    rw [map_mul, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hρ,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; ring
  have hre : 2 * ((Real.sqrt ρ : ℂ) * (h * (xk - xi)) * (starRingEnd ℂ) η).re =
      2 * Real.sqrt ρ * (η * star (h * (xk - xi))).re := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  linarith

/-- Canonical zero-mean circularly symmetric complex Gaussian noise
`InformationTheory.complexGaussian1D 0 v` ($\mathcal{CN}(0, v)$) satisfies
`IsZeroMeanComplexNoise`. -/
theorem isZeroMeanComplexNoise_complexGaussian1D (v : ℝ) :
    IsZeroMeanComplexNoise (InformationTheory.complexGaussian1D 0 v) where
  isProb := InformationTheory.isProbabilityMeasure_complexGaussian1D 0 v
  integrable_id :=
    (InformationTheory.memLp_id_complexGaussian1D 0 v 1 ENNReal.one_ne_top).integrable le_rfl
  integral_eq_zero := InformationTheory.integral_id_complexGaussian1D 0 v

/-- Pointwise nonnegativity and linear-norm growth bound for the DIMI noise integrand. -/
theorem dimiNoiseIntegrand_bounds {M : ℕ} (hM : 0 < M) {ρ N₀ : ℝ} (hρ : 0 ≤ ρ)
    (hN₀ : 0 < N₀) (h : ℂ) (x : Fin M → ℂ) (k : Fin M) (η : ℂ) :
    0 ≤ Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) ∧
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) ≤
        Real.logb 2 (M : ℝ) +
          (‖h‖ * Real.sqrt ρ * (∑ i : Fin M, ‖x k - x i‖) / (N₀ * Real.log 2)) * ‖η‖ := by
  set D : ℝ := ∑ i : Fin M, ‖x k - x i‖
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 : ℝ) ≤ ∑ i : Fin M,
      Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
        ‖η‖ ^ 2) / (2 * N₀))) := by
    have hk : (1 : ℝ) = Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η -
        (Real.sqrt ρ : ℂ) * h * x k‖ ^ 2 - ‖η‖ ^ 2) / (2 * N₀))) := by simp
    rw [hk]
    exact Finset.single_le_sum
      (f := fun i : Fin M ↦ Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η -
        (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 - ‖η‖ ^ 2) / (2 * N₀))))
      (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ k)
  refine ⟨Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1, ?_⟩
  have hterm : ∀ i : Fin M,
      Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
        ‖η‖ ^ 2) / (2 * N₀))) ≤
      Real.exp ((‖h‖ * Real.sqrt ρ * D / N₀) * ‖η‖) := by
    intro i
    apply Real.exp_le_exp.mpr
    rw [normSq_signal_add_noise_sub hρ h (x k) (x i) η]
    have hquad_nonneg : 0 ≤ (ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀) := by positivity
    have habs : |(η * star (h * (x k - x i))).re| ≤ ‖η‖ * (‖h‖ * ‖x k - x i‖) :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star, norm_mul])
    have hxi_le : ‖x k - x i‖ ≤ D :=
      Finset.single_le_sum (f := fun j : Fin M ↦ ‖x k - x j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have hneg_le : -(η * star (h * (x k - x i))).re ≤ ‖η‖ * (‖h‖ * D) := by
      have h1' := neg_le_abs (η * star (h * (x k - x i))).re
      have h2' : ‖η‖ * (‖h‖ * ‖x k - x i‖) ≤ ‖η‖ * (‖h‖ * D) := by gcongr
      linarith
    have hre_le : -(Real.sqrt ρ / N₀) * (η * star (h * (x k - x i))).re ≤
        (‖h‖ * Real.sqrt ρ * D / N₀) * ‖η‖ := by
      calc -(Real.sqrt ρ / N₀) * (η * star (h * (x k - x i))).re
          = (Real.sqrt ρ / N₀) * (-(η * star (h * (x k - x i))).re) := by ring
        _ ≤ (Real.sqrt ρ / N₀) * (‖η‖ * (‖h‖ * D)) :=
          mul_le_mul_of_nonneg_left hneg_le (by positivity)
        _ = (‖h‖ * Real.sqrt ρ * D / N₀) * ‖η‖ := by ring
    have hsplit : -((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2 +
          2 * Real.sqrt ρ * (η * star (h * (x k - x i))).re) / (2 * N₀)) =
        -((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀)) +
          -(Real.sqrt ρ / N₀) * (η * star (h * (x k - x i))).re := by ring
    rw [hsplit]; linarith
  have hsum_le : ∑ i : Fin M,
      Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
        ‖η‖ ^ 2) / (2 * N₀))) ≤
      (M : ℝ) * Real.exp ((‖h‖ * Real.sqrt ρ * D / N₀) * ‖η‖) :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [Real.logb, Real.logb]
  calc Real.log (∑ i : Fin M,
          Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
            ‖η‖ ^ 2) / (2 * N₀)))) / Real.log 2
      ≤ Real.log ((M : ℝ) * Real.exp ((‖h‖ * Real.sqrt ρ * D / N₀) * ‖η‖)) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hsum_le) hlog2_pos.le
    _ = (Real.log (M : ℝ) + (‖h‖ * Real.sqrt ρ * D / N₀) * ‖η‖) / Real.log 2 := by
        rw [Real.log_mul hM_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    _ = Real.log (M : ℝ) / Real.log 2 + ‖h‖ * Real.sqrt ρ * D / (N₀ * Real.log 2) * ‖η‖ := by
        field_simp [hlog2_pos.ne']

/-- Pointwise linear-norm growth implies Bochner integrability of the DIMI noise integrand under
any zero-mean complex noise distribution. -/
theorem integrable_dimiNoiseIntegrand {M : ℕ} (hM : 0 < M) {ρ N₀ : ℝ} (hρ : 0 ≤ ρ)
    (hN₀ : 0 < N₀) (h : ℂ) (x : Fin M → ℂ) (k : Fin M) (μN : Measure ℂ)
    (hnoise : IsZeroMeanComplexNoise μN) :
    Integrable (fun η : ℂ ↦ Real.logb 2 (∑ i : Fin M,
      Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
        ‖η‖ ^ 2) / (2 * N₀))))) μN := by
  have : IsProbabilityMeasure μN := hnoise.isProb
  set D : ℝ := ∑ i : Fin M, ‖x k - x i‖
  have hdom : Integrable (fun η : ℂ ↦ Real.logb 2 (M : ℝ) +
      (‖h‖ * Real.sqrt ρ * D / (N₀ * Real.log 2)) * ‖η‖) μN :=
    (integrable_const _).add (hnoise.integrable_id.norm.const_mul _)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun η ↦ ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.logb
      (continuous_sum_finset Finset.univ _ fun i _ ↦ Real.continuous_exp.comp (by fun_prop))
      fun _ ↦ ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))))
  · obtain ⟨h0, h1⟩ := dimiNoiseIntegrand_bounds hM hρ hN₀ h x k η
    rw [Real.norm_of_nonneg h0]; exact h1

/-! ### Canonical Channel Mutual Information Bridge & Data Processing Inequality -/

/-- Uniform discrete constellation input distribution $\mu_X = \frac{1}{M}\sum_{k=1}^M \delta_{x_k}$
on `ℂ`. -/
@[expose] noncomputable def uniformConstellationMeasure {M : ℕ} (x : Fin M → ℂ) : Measure ℂ :=
  ((M : ℝ≥0∞)⁻¹) • ∑ k : Fin M, Measure.dirac (x k)

lemma uniformConstellationMeasure_def {M : ℕ} (x : Fin M → ℂ) :
    uniformConstellationMeasure x = ((M : ℝ≥0∞)⁻¹) • ∑ k : Fin M, Measure.dirac (x k) := rfl

private lemma isProbabilityMeasure_uniformConstellationMeasure {M : ℕ} (hM : 0 < M)
    (x : Fin M → ℂ) :
    IsProbabilityMeasure (uniformConstellationMeasure x) where
  measure_univ := by
    rw [uniformConstellationMeasure_def, smul_apply, measure_sum_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)

private lemma lintegral_uniformConstellationMeasure {M : ℕ} (x : Fin M → ℂ) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂(uniformConstellationMeasure x) = (M : ℝ≥0∞)⁻¹ * ∑ k : Fin M, f (x k) := by
  rw [uniformConstellationMeasure_def, lintegral_smul_measure, lintegral_sum_finset_measure]
  simp [lintegral_dirac]

private lemma comp_uniformConstellationMeasure {M : ℕ} (κ : ProbabilityTheory.Kernel ℂ ℂ)
    (x : Fin M → ℂ) :
    κ ∘ₘ uniformConstellationMeasure x = ((M : ℝ≥0∞)⁻¹) • ∑ i : Fin M, κ (x i) := by
  ext s hs
  rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable κ),
    lintegral_uniformConstellationMeasure, smul_apply, measure_sum_apply, smul_eq_mul]

private lemma integrable_and_integral_norm_sq_uniformConstellationMeasure {M : ℕ} (hM : 0 < M)
    (x : Fin M → ℂ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (uniformConstellationMeasure x) ∧
      ∫ z : ℂ, ‖z‖ ^ 2 ∂(uniformConstellationMeasure x) = constellationAvgPower x := by
  have hsum : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (∑ k : Fin M, Measure.dirac (x k)) := by
    classical
    have haux : ∀ s : Finset (Fin M),
        Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (∑ k ∈ s, Measure.dirac (x k)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact integrable_zero_measure
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]; exact (integrable_dirac eNorm_lt_top).add_measure ih
    exact haux Finset.univ
  have hint : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (uniformConstellationMeasure x) :=
    hsum.smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hM.ne'))
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint.aestronglyMeasurable, lintegral_uniformConstellationMeasure,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    constellationAvgPower_def, inv_mul_eq_div]

private lemma posDef_unit_ofReal {v : ℝ} (hv : 0 < v) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosDef := by
  have hdiag : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) =
      Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) := by ext ⟨⟩ ⟨⟩; simp
  rw [hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨hv, rfl⟩

private noncomputable def gaussian1DPDFReal (m : ℂ) (v : ℝ) (y : ℂ) : ℝ :=
  Real.exp (-(‖y - m‖ ^ 2 / v)) / (Real.pi * v)

private lemma gaussian1DPDFReal_pos (m : ℂ) {v : ℝ} (hv : 0 < v) (y : ℂ) :
    0 < gaussian1DPDFReal m v y := by
  rw [gaussian1DPDFReal]; positivity

private lemma complexGaussian1D_eq_withDensity (m : ℂ) {v : ℝ} (hv : 0 < v) :
    InformationTheory.complexGaussian1D m v =
      volume.withDensity (fun y : ℂ ↦ ENNReal.ofReal (gaussian1DPDFReal m v y)) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (v : ℂ)
  have hC : C.PosDef := posDef_unit_ofReal hv
  have hC_diag : C = Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) := by ext ⟨⟩ ⟨⟩; simp [C]
  let e : (Unit → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique Unit ℂ
  rw [InformationTheory.complexGaussian1D_def,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity (fun _ : Unit ↦ m) hC]
  change ((volume : Measure (Unit → ℂ)).withDensity
      (TauCeti.Probability.properComplexGaussianPDF (fun _ : Unit ↦ m) C)).map e = _
  rw [MeasurableEquiv.map_withDensity e volume _,
    (MeasureTheory.volume_preserving_funUnique Unit ℂ).map_eq]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC, gaussian1DPDFReal]
  have hC_inv : C⁻¹ = Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hC_diag, Matrix.diagonal_mul_diagonal]
    ext ⟨⟩ ⟨⟩
    simp [hv.ne']
  have hdet : C.det.re = v := by simp [hC_diag]
  have hquad : (star (fun _ : Unit ↦ y - m) ⬝ᵥ C⁻¹.mulVec (fun _ : Unit ↦ y - m)).re =
      ‖y - m‖ ^ 2 / v := by
    simp only [hC_inv, Matrix.mulVec_diagonal, dotProduct,
      Fintype.sum_unique, Pi.star_apply, Complex.star_def]
    have hmul : starRingEnd ℂ (y - m) * (((v : ℂ))⁻¹ * (y - m)) =
        ((‖y - m‖ ^ 2 / v : ℝ) : ℂ) := by
      calc starRingEnd ℂ (y - m) * (((v : ℂ))⁻¹ * (y - m))
          = (y - m) * starRingEnd ℂ (y - m) * ((v : ℂ))⁻¹ := by ring
        _ = (Complex.normSq (y - m) : ℂ) * ((v : ℂ))⁻¹ := by rw [Complex.mul_conj]
        _ = ((‖y - m‖ ^ 2 / v : ℝ) : ℂ) := by
          rw [Complex.normSq_eq_norm_sq, Complex.ofReal_div, div_eq_mul_inv]
    rw [hmul, Complex.ofReal_re]
  change ENNReal.ofReal (Real.exp (-(star (fun _ : Unit ↦ y - m) ⬝ᵥ
      C⁻¹.mulVec (fun _ : Unit ↦ y - m)).re) / (Real.pi ^ Fintype.card Unit * C.det.re)) =
    ENNReal.ofReal (Real.exp (-(‖y - m‖ ^ 2 / v)) / (Real.pi * v))
  rw [hdet, hquad]
  simp

private lemma integrable_gaussian1DPDFReal (m : ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (gaussian1DPDFReal m v) volume ∧ ∫ y, gaussian1DPDFReal m v y ∂volume = 1 := by
  have : IsProbabilityMeasure (InformationTheory.complexGaussian1D m v) :=
    InformationTheory.isProbabilityMeasure_complexGaussian1D m v
  have hlint : ∫⁻ y, ENNReal.ofReal (gaussian1DPDFReal m v y) ∂volume = 1 := by
    have huniv : InformationTheory.complexGaussian1D m v Set.univ = 1 := measure_univ
    rwa [complexGaussian1D_eq_withDensity m hv, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at huniv
  have hmeas : Measurable (gaussian1DPDFReal m v) := by unfold gaussian1DPDFReal; fun_prop
  have h1 : ∫ y, gaussian1DPDFReal m v y ∂volume = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y ↦ (gaussian1DPDFReal_pos m hv y).le)
      hmeas.aestronglyMeasurable, hlint, ENNReal.toReal_one]
  exact ⟨Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero), h1⟩

private lemma klDiv_complexGaussian_mixture_eq {M : ℕ} (hM : 0 < M) {ρ N₀ : ℝ} (hρ : 0 ≤ ρ)
    (hN₀ : 0 < N₀) (h : ℂ) (x : Fin M → ℂ) (k : Fin M) :
    InformationTheory.klDiv
        (InformationTheory.complexGaussian1D ((Real.sqrt ρ : ℂ) * h * x k) (2 * N₀))
        (((M : ℝ≥0∞)⁻¹) • ∑ i : Fin M,
          InformationTheory.complexGaussian1D ((Real.sqrt ρ : ℂ) * h * x i) (2 * N₀)) =
      ENNReal.ofReal (Real.log (M : ℝ) - ∫ η : ℂ, Real.log (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) ∂(InformationTheory.complexGaussian1D 0 (2 * N₀))) ∧
      0 ≤ Real.log (M : ℝ) - ∫ η : ℂ, Real.log (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) ∂(InformationTheory.complexGaussian1D 0 (2 * N₀)) := by
  have hv : 0 < 2 * N₀ := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set g : ℂ := (Real.sqrt ρ : ℂ) * h
  set p : Fin M → ℂ → ℝ := fun i y ↦ gaussian1DPDFReal (g * x i) (2 * N₀) y
  set q : ℂ → ℝ := fun y ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, p i y
  have hp_pos : ∀ i y, 0 < p i y := fun i y ↦ gaussian1DPDFReal_pos _ hv y
  have hq_pos : ∀ y, 0 < q y := fun y ↦ mul_pos (inv_pos.mpr hM_pos)
    (Finset.sum_pos (fun i _ ↦ hp_pos i y)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)))
  have hp_meas : ∀ i, Measurable (p i) := fun i ↦ by unfold p gaussian1DPDFReal; fun_prop
  have hq_meas : Measurable q :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hp_meas i)
  have hPk_wd : InformationTheory.complexGaussian1D (g * x k) (2 * N₀) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (p k y)) :=
    complexGaussian1D_eq_withDensity (g * x k) hv
  have : IsFiniteMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (p k y))) :=
    hPk_wd ▸ inferInstance
  have hQ_wd : (((M : ℝ≥0∞)⁻¹) • ∑ i : Fin M,
      InformationTheory.complexGaussian1D (g * x i) (2 * N₀)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (q y)) := by
    ext s hs
    simp only [smul_apply, measure_sum_apply, complexGaussian1D_eq_withDensity _ hv,
      withDensity_apply _ hs, smul_eq_mul]
    rw [← lintegral_sum_finset_fun _ Finset.univ _ fun i _ ↦ (hp_meas i).ennreal_ofReal,
      ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ ↦
        (hp_meas i).ennreal_ofReal)]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    have hM_coe : (M : ℝ≥0∞)⁻¹ = ENNReal.ofReal (M : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hM_pos, ENNReal.ofReal_natCast]
    rw [hM_coe, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hp_pos i y).le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)]
  have : IsFiniteMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (q y))) := by
    refine ⟨?_⟩
    rw [← hQ_wd, smul_apply, measure_sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, smul_eq_mul]
    rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)]
    exact ENNReal.one_lt_top
  have hQ_ac_vol : volume.withDensity (fun y ↦ ENNReal.ofReal (q y)) ≪ volume :=
    withDensity_absolutelyContinuous _ _
  have hPk_ac_Q : volume.withDensity (fun y ↦ ENNReal.ofReal (p k y)) ≪
      volume.withDensity (fun y ↦ ENNReal.ofReal (q y)) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff hq_meas.ennreal_ofReal] at hQs
    have hfalse : ∀ᵐ y ∂(volume.restrict s), False := hQs.mono fun y hy ↦ by
      have : ENNReal.ofReal (q y) = 0 := hy
      rw [ENNReal.ofReal_eq_zero] at this
      linarith [hq_pos y]
    have hvol0 : volume s = 0 := by
      rw [← Measure.restrict_apply_univ s]; simpa using ae_iff.mp hfalse
    rw [withDensity_apply _ hs, Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure]
  have hrn_ae : ∀ᵐ y ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (q y))),
      ((volume.withDensity (fun y ↦ ENNReal.ofReal (p k y))).rnDeriv
        (volume.withDensity (fun y ↦ ENNReal.ofReal (q y))) y).toReal = p k y / q y := by
    refine hQ_ac_vol.ae_le ?_
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := volume) hPk_ac_Q,
      Measure.rnDeriv_withDensity volume (hp_meas k).ennreal_ofReal,
      Measure.rnDeriv_withDensity volume hq_meas.ennreal_ofReal] with y hc hp_eq hq_eq
    have hprod : ((volume.withDensity (fun y ↦ ENNReal.ofReal (p k y))).rnDeriv
          (volume.withDensity (fun y ↦ ENNReal.ofReal (q y))) y).toReal * q y = p k y := by
      have h1 := congrArg ENNReal.toReal hc
      rw [Pi.mul_apply, ENNReal.toReal_mul, hp_eq, hq_eq,
        ENNReal.toReal_ofReal (hp_pos k y).le, ENNReal.toReal_ofReal (hq_pos y).le] at h1
      exact h1
    exact (eq_div_iff (hq_pos y).ne').mpr hprod
  rw [hPk_wd, hQ_wd, InformationTheory.klDiv_eq_lintegral_klFun_of_ac hPk_ac_Q]
  have hcongr1 : (∫⁻ y, ENNReal.ofReal (InformationTheory.klFun
      ((volume.withDensity (fun y ↦ ENNReal.ofReal (p k y))).rnDeriv
        (volume.withDensity (fun y ↦ ENNReal.ofReal (q y))) y).toReal)
      ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (q y)))) =
      ∫⁻ y, ENNReal.ofReal (q y * InformationTheory.klFun (p k y / q y)) ∂volume := by
    rw [lintegral_congr_ae (hrn_ae.mono fun y hy ↦ by rw [hy]),
      lintegral_withDensity_eq_lintegral_mul volume hq_meas.ennreal_ofReal (by fun_prop)]
    refine lintegral_congr fun y ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hq_pos y).le]
  rw [hcongr1]
  set f_log : ℂ → ℝ := fun y ↦ Real.log (∑ i : Fin M,
    Real.exp (-((‖y - g * x i‖ ^ 2 - ‖y - g * x k‖ ^ 2) / (2 * N₀))))
  have hH_eq : ∀ y : ℂ, q y * InformationTheory.klFun (p k y / q y) =
      (p k y * Real.log (M : ℝ) + q y - p k y) - p k y * f_log y := by
    intro y
    have hq_ne : q y ≠ 0 := (hq_pos y).ne'
    have hpk_ne : p k y ≠ 0 := (hp_pos k y).ne'
    have hratio_i : ∀ i : Fin M, p i y / p k y =
        Real.exp (-((‖y - g * x i‖ ^ 2 - ‖y - g * x k‖ ^ 2) / (2 * N₀))) := by
      intro i; dsimp only [p, gaussian1DPDFReal]
      rw [div_div_div_cancel_right₀ (by positivity), ← Real.exp_sub]; congr 1; ring
    have hratio : p k y / q y = (M : ℝ) / ∑ i : Fin M,
        Real.exp (-((‖y - g * x i‖ ^ 2 - ‖y - g * x k‖ ^ 2) / (2 * N₀))) := by
      have hq_expand : q y = p k y * ((M : ℝ)⁻¹ * ∑ i : Fin M,
          Real.exp (-((‖y - g * x i‖ ^ 2 - ‖y - g * x k‖ ^ 2) / (2 * N₀)))) := by
        dsimp only [q]; simp_rw [← hratio_i, ← Finset.sum_div]; field_simp [hpk_ne]
      rw [hq_expand]; field_simp [hpk_ne, hM_pos.ne']
    have hsum_pos : 0 < ∑ i : Fin M,
        Real.exp (-((‖y - g * x i‖ ^ 2 - ‖y - g * x k‖ ^ 2) / (2 * N₀))) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
    rw [InformationTheory.klFun_apply, hratio, Real.log_div hM_pos.ne' hsum_pos.ne', ← hratio]
    calc q y * (p k y / q y * (Real.log (M : ℝ) - f_log y) + 1 - p k y / q y)
        = (q y * (p k y / q y)) * (Real.log (M : ℝ) - f_log y) + q y - q y * (p k y / q y) := by
          ring
      _ = p k y * (Real.log (M : ℝ) - f_log y) + q y - p k y := by rw [mul_div_cancel₀ _ hq_ne]
      _ = (p k y * Real.log (M : ℝ) + q y - p k y) - p k y * f_log y := by ring
  have hshift : (InformationTheory.complexGaussian1D 0 (2 * N₀)).map (fun η : ℂ ↦ g * x k + η) =
      InformationTheory.complexGaussian1D (g * x k) (2 * N₀) := by
    have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : Unit → ℂ) (posDef_unit_ofReal hv).posSemidef (1 : Matrix Unit Unit ℂ)
      (fun _ : Unit ↦ g * x k)
    simp only [Matrix.mulVec_zero, zero_add, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one] at haff
    have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
    rw [InformationTheory.complexGaussian1D_def, InformationTheory.complexGaussian1D_def,
      Measure.map_map (by fun_prop) hm]
    have hcomp : (fun η : ℂ ↦ g * x k + η) ∘ (fun z : Unit → ℂ ↦ z ()) =
        (fun z : Unit → ℂ ↦ z ()) ∘ (fun z : Unit → ℂ ↦ (1 : Matrix Unit Unit ℂ).mulVec z +
          fun _ : Unit ↦ g * x k) := by funext z; simp [add_comm]
    rw [hcomp, ← Measure.map_map hm (by fun_prop)]
    exact congrArg (Measure.map fun z ↦ z ()) haff
  have hf_meas : Measurable f_log :=
    Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      Real.continuous_exp.measurable.comp (by fun_prop))
  have hf_noise_int : Integrable (fun η : ℂ ↦ f_log (g * x k + η))
      (InformationTheory.complexGaussian1D 0 (2 * N₀)) := by
    have h1 := integrable_dimiNoiseIntegrand hM hρ hN₀ h x k
      (InformationTheory.complexGaussian1D 0 (2 * N₀))
      (isZeroMeanComplexNoise_complexGaussian1D (2 * N₀))
    refine (h1.const_mul (Real.log 2)).congr (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only [f_log, g]
    rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp ?_
    simp [add_sub_cancel_left]
  have hf_Pk_int : Integrable f_log (InformationTheory.complexGaussian1D (g * x k) (2 * N₀)) := by
    rw [← hshift]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable (by fun_prop)).mpr hf_noise_int
  have hpf_int : Integrable (fun y ↦ p k y * f_log y) volume := by
    have h1 := (integrable_withDensity_iff (hp_meas k).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp (hPk_wd ▸ hf_Pk_int)
    refine h1.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [ENNReal.toReal_ofReal (hp_pos k y).le, mul_comm]
  have hpk_int : Integrable (p k) volume := (integrable_gaussian1DPDFReal (g * x k) hv).1
  have hpk_val : ∫ y, p k y ∂volume = 1 := (integrable_gaussian1DPDFReal (g * x k) hv).2
  have hq_int : Integrable q volume :=
    (integrable_sum_finset volume Finset.univ _ fun i _ ↦
      (integrable_gaussian1DPDFReal (g * x i) hv).1).const_mul _
  have hq_val : ∫ y, q y ∂volume = 1 := by
    dsimp only [q]
    rw [integral_const_mul, integral_sum_finset volume Finset.univ _ fun i _ ↦
      (integrable_gaussian1DPDFReal (g * x i) hv).1]
    simp only [(integrable_gaussian1DPDFReal _ hv).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hM_pos.ne'
  have hlin_int : Integrable (fun y ↦ p k y * Real.log (M : ℝ) + q y - p k y) volume :=
    ((hpk_int.mul_const _).add hq_int).sub hpk_int
  have hH_int : Integrable (fun y ↦ q y * InformationTheory.klFun (p k y / q y)) volume := by
    simp_rw [hH_eq]; exact hlin_int.sub hpf_int
  have hH_nn : ∀ y, 0 ≤ q y * InformationTheory.klFun (p k y / q y) := fun y ↦
    mul_nonneg (hq_pos y).le
      (InformationTheory.klFun_nonneg (div_nonneg (hp_pos k y).le (hq_pos y).le))
  have hH_val : ∫ y, q y * InformationTheory.klFun (p k y / q y) ∂volume =
      Real.log (M : ℝ) - ∫ η : ℂ, Real.log (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) ∂(InformationTheory.complexGaussian1D 0 (2 * N₀)) := by
    simp_rw [hH_eq]
    rw [integral_sub hlin_int hpf_int,
      integral_sub (f := fun y ↦ p k y * Real.log (M : ℝ) + q y) (g := p k)
        ((hpk_int.mul_const _).add hq_int) hpk_int,
      integral_add (f := fun y ↦ p k y * Real.log (M : ℝ)) (g := q)
        (hpk_int.mul_const _) hq_int,
      integral_mul_const, hpk_val, hq_val, one_mul]
    have hpf_val : ∫ y, p k y * f_log y ∂volume = ∫ η : ℂ, f_log (g * x k + η)
        ∂(InformationTheory.complexGaussian1D 0 (2 * N₀)) := by
      have h1 : ∫ y, f_log y ∂(InformationTheory.complexGaussian1D (g * x k) (2 * N₀)) =
          ∫ y, p k y * f_log y ∂volume := by
        rw [hPk_wd, integral_withDensity_eq_integral_toReal_smul (hp_meas k).ennreal_ofReal
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp [ENNReal.toReal_ofReal (hp_pos k y).le, smul_eq_mul]
      rw [← h1, ← hshift, integral_map (by fun_prop) hf_meas.aestronglyMeasurable]
    rw [hpf_val]
    have hnoise_eq : (∫ η : ℂ, f_log (g * x k + η)
          ∂(InformationTheory.complexGaussian1D 0 (2 * N₀))) =
        ∫ η : ℂ, Real.log (∑ i : Fin M,
          Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
            ‖η‖ ^ 2) / (2 * N₀)))) ∂(InformationTheory.complexGaussian1D 0 (2 * N₀)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only [f_log, g]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp ?_
      simp [add_sub_cancel_left]
    rw [hnoise_eq]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hH_int (Filter.Eventually.of_forall hH_nn), hH_val]
  exact ⟨rfl, hH_val ▸ integral_nonneg hH_nn⟩

/-- **Channel mutual information bridge (`Eq. (3)` $\leftrightarrow$ `channelMutualInfo`)**. -/
theorem toReal_channelMutualInfo_complexAWGNKernel_eq_dimiInstantaneousUnscaled
    {M : ℕ} (hM : 0 < M) {ρ N₀ : ℝ} (hρ : 0 ≤ ρ) (hN₀ : 0 < N₀) (h : ℂ) (x : Fin M → ℂ) :
    (InformationTheory.channelMutualInfo (uniformConstellationMeasure x)
        (InformationTheory.complexAWGNKernel ((Real.sqrt ρ : ℂ) * h) (2 * N₀))).toReal /
      Real.log 2 =
      dimiInstantaneousUnscaled ρ N₀ h x (InformationTheory.complexGaussian1D 0 (2 * N₀)) := by
  have : IsProbabilityMeasure (uniformConstellationMeasure x) :=
    isProbabilityMeasure_uniformConstellationMeasure hM x
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [InformationTheory.channelMutualInfo_eq_lintegral_klDiv,
    lintegral_uniformConstellationMeasure, comp_uniformConstellationMeasure]
  simp only [InformationTheory.complexAWGNKernel_apply,
    fun k ↦ (klDiv_complexGaussian_mixture_eq hM hρ hN₀ h x k).1]
  have hterm_nn : ∀ k : Fin M, 0 ≤ Real.log (M : ℝ) - ∫ η : ℂ, Real.log (∑ i : Fin M,
      Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
        ‖η‖ ^ 2) / (2 * N₀)))) ∂(InformationTheory.complexGaussian1D 0 (2 * N₀)) :=
    fun k ↦ (klDiv_complexGaussian_mixture_eq hM hρ hN₀ h x k).2
  have hM_coe : (M : ℝ≥0∞)⁻¹ = ENNReal.ofReal (M : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hM_pos, ENNReal.ofReal_natCast]
  rw [hM_coe, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hterm_nn k),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hM_pos.le)
      (Finset.sum_nonneg fun k _ ↦ hterm_nn k)),
    dimiInstantaneousUnscaled_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [Real.logb]
  have hint_div : (∑ k : Fin M, ∫ η : ℂ, Real.log (∑ i : Fin M,
      Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
        ‖η‖ ^ 2) / (2 * N₀)))) / Real.log 2 ∂(InformationTheory.complexGaussian1D 0 (2 * N₀))) =
      (∑ k : Fin M, ∫ η : ℂ, Real.log (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀))))
        ∂(InformationTheory.complexGaussian1D 0 (2 * N₀))) / Real.log 2 := by
    simp_rw [integral_div]
    rw [← Finset.sum_div]
  rw [hint_div]
  field_simp [hM_pos.ne', hlog2.ne']

/-- **Channel mutual information bridge in Eq. `(3)` normalization** (`2 * ρ * N₀`). -/
theorem toReal_channelMutualInfo_complexAWGNKernel_eq_dimiInstantaneous
    {M : ℕ} (hM : 0 < M) {ρ N₀ : ℝ} (hρ : 0 < ρ) (hN₀ : 0 < N₀) (h : ℂ) (x : Fin M → ℂ) :
    (InformationTheory.channelMutualInfo (uniformConstellationMeasure x)
        (InformationTheory.complexAWGNKernel ((Real.sqrt ρ : ℂ) * h) (2 * ρ * N₀))).toReal /
      Real.log 2 =
      dimiInstantaneous ρ N₀ h x (InformationTheory.complexGaussian1D 0 (2 * ρ * N₀)) := by
  have h2 : 2 * ρ * N₀ = 2 * (ρ * N₀) := by ring
  rw [h2, dimiInstantaneous_eq_unscaled]
  exact toReal_channelMutualInfo_complexAWGNKernel_eq_dimiInstantaneousUnscaled
    hM hρ.le (mul_pos hρ hN₀) h x

/-- Nonnegativity of unscaled instantaneous DIMI under complex Gaussian noise. -/
theorem dimiInstantaneousUnscaled_nonneg_complexGaussian {M : ℕ} {ρ N₀ : ℝ}
    (hρ : 0 ≤ ρ) (hN₀ : 0 < N₀) (h : ℂ) (x : Fin M → ℂ) :
    0 ≤ dimiInstantaneousUnscaled ρ N₀ h x (InformationTheory.complexGaussian1D 0 (2 * N₀)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [dimiInstantaneousUnscaled_def]
  · rw [← toReal_channelMutualInfo_complexAWGNKernel_eq_dimiInstantaneousUnscaled hM hρ hN₀ h x]
    exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le

/-- Nonnegativity of instantaneous DIMI (`Eq. (3)`) under complex Gaussian noise. -/
theorem dimiInstantaneous_nonneg_complexGaussian {M : ℕ} {ρ N₀ : ℝ}
    (hρ : 0 < ρ) (hN₀ : 0 < N₀) (h : ℂ) (x : Fin M → ℂ) :
    0 ≤ dimiInstantaneous ρ N₀ h x (InformationTheory.complexGaussian1D 0 (2 * ρ * N₀)) := by
  rw [dimiInstantaneous_eq_unscaled]
  have h2 : 2 * ρ * N₀ = 2 * (ρ * N₀) := by ring
  rw [h2]
  exact dimiInstantaneousUnscaled_nonneg_complexGaussian hρ.le (mul_pos hρ hN₀) h x

/-- **AWGN Shannon capacity bound for discrete constellations**. -/
theorem dimiInstantaneous_le_complexAWGNCapacityBits {M : ℕ} (hM : 0 < M) {ρ N₀ P : ℝ}
    (hρ : 0 < ρ) (hN₀ : 0 < N₀) (h : ℂ) {x : Fin M → ℂ} (hpow : constellationAvgPower x ≤ P) :
    dimiInstantaneous ρ N₀ h x (InformationTheory.complexGaussian1D 0 (2 * ρ * N₀)) ≤
      InformationTheory.complexAWGNCapacityBits ((Real.sqrt ρ : ℂ) * h) P (2 * ρ * N₀) := by
  have : IsProbabilityMeasure (uniformConstellationMeasure x) :=
    isProbabilityMeasure_uniformConstellationMeasure hM x
  obtain ⟨hint_sq, hpow_eq⟩ := integrable_and_integral_norm_sq_uniformConstellationMeasure hM x
  have havg_nn : 0 ≤ constellationAvgPower x :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  rw [← toReal_channelMutualInfo_complexAWGNKernel_eq_dimiInstantaneous hM hρ hN₀ h x]
  exact InformationTheory.toReal_channelMutualInfo_complexAWGNKernel_div_log_two_le
    (uniformConstellationMeasure x) hint_sq ((Real.sqrt ρ : ℂ) * h)
    (le_trans havg_nn hpow) (by positivity) (hpow_eq ▸ hpow)

private lemma channelMutualInfo_le_of_eq_comp {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace.CountableOrCountablyGenerated α β]
    [MeasurableSpace.CountableOrCountablyGenerated α γ] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ₁ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ₁]
    (κ' : ProbabilityTheory.Kernel α γ) [ProbabilityTheory.IsMarkovKernel κ']
    (κ₂ : ProbabilityTheory.Kernel β γ) [ProbabilityTheory.IsMarkovKernel κ₂]
    (hcomp : ∀ a : α, κ' a = κ₂ ∘ₘ κ₁ a) :
    InformationTheory.channelMutualInfo μ κ' ≤ InformationTheory.channelMutualInfo μ κ₁ := by
  have hmarg : κ' ∘ₘ μ = κ₂ ∘ₘ (κ₁ ∘ₘ μ) := by
    ext s hs
    rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable κ'),
      Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable κ₂),
      Measure.lintegral_bind (ProbabilityTheory.Kernel.aemeasurable κ₁)
        (ProbabilityTheory.Kernel.measurable_coe κ₂ hs).aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    rw [hcomp a, Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable κ₂)]
  rw [InformationTheory.channelMutualInfo_eq_lintegral_klDiv,
    InformationTheory.channelMutualInfo_eq_lintegral_klDiv]
  refine lintegral_mono fun a ↦ ?_
  rw [hcomp a, hmarg]
  exact InformationTheory.klDiv_comp_right_le (κ₁ a) (κ₁ ∘ₘ μ) κ₂

private lemma channelMutualInfo_awgn_ne_top {M : ℕ} (hM : 0 < M) (g : ℂ) {v : ℝ} (hv : 0 < v)
    (x : Fin M → ℂ) :
    InformationTheory.channelMutualInfo (uniformConstellationMeasure x)
      (InformationTheory.complexAWGNKernel g v) ≠ ⊤ := by
  have : IsProbabilityMeasure (uniformConstellationMeasure x) :=
    isProbabilityMeasure_uniformConstellationMeasure hM x
  obtain ⟨hint_sq, hpow_eq⟩ := integrable_and_integral_norm_sq_uniformConstellationMeasure hM x
  have hpow_le : ∫ z : ℂ, ‖z‖ ^ 2 ∂(uniformConstellationMeasure x) ≤ ∑ k : Fin M, ‖x k‖ ^ 2 := by
    rw [hpow_eq, constellationAvgPower_def]
    exact div_le_self (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.one_le_cast.mpr hM)
  have hcap := InformationTheory.channelMutualInfo_complexAWGNKernel_le
    (uniformConstellationMeasure x) hint_sq g (P := ∑ k : Fin M, ‖x k‖ ^ 2)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hv hpow_le
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcap

private lemma toReal_channelMutualInfo_awgn_mono_gain {M : ℕ} (hM : 0 < M) {g₁ g₂ : ℂ}
    (hg : ‖g₁‖ ≤ ‖g₂‖) {v : ℝ} (hv : 0 < v) (x : Fin M → ℂ) :
    (InformationTheory.channelMutualInfo (uniformConstellationMeasure x)
        (InformationTheory.complexAWGNKernel g₁ v)).toReal / Real.log 2 ≤
      (InformationTheory.channelMutualInfo (uniformConstellationMeasure x)
        (InformationTheory.complexAWGNKernel g₂ v)).toReal / Real.log 2 := by
  have : IsProbabilityMeasure (uniformConstellationMeasure x) :=
    isProbabilityMeasure_uniformConstellationMeasure hM x
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  rcases eq_or_ne g₂ 0 with rfl | hg₂
  · have hg₁ : g₁ = 0 := norm_le_zero_iff.mp (by simpa using hg)
    subst hg₁; exact le_rfl
  · let α : ℂ := g₁ / g₂
    have hα_norm : ‖α‖ ≤ 1 := by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hg₂)).mpr hg
    have hα_sq : ‖α‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg α]
    let σSq : ℝ := v * (1 - ‖α‖ ^ 2)
    have hσ : 0 ≤ σSq := mul_nonneg hv.le (sub_nonneg.mpr hα_sq)
    have hle := channelMutualInfo_le_of_eq_comp (uniformConstellationMeasure x)
      (InformationTheory.complexAWGNKernel g₂ v)
      (InformationTheory.complexAWGNKernel g₁ v)
      (InformationTheory.complexAWGNKernel α σSq) fun z ↦ by
        rw [InformationTheory.complexAWGNKernel_apply, InformationTheory.complexAWGNKernel_apply,
          InformationTheory.comp_complexAWGNKernel_complexGaussian1D α (g₂ * z) hv.le hσ]
        congr 1
        · dsimp only [α]; field_simp [hg₂]
        · dsimp only [σSq]; ring
    exact ENNReal.toReal_mono (channelMutualInfo_awgn_ne_top hM g₂ hv x) hle

/-- **Data-processing monotonicity in channel gain** (unscaled denominator). -/
theorem dimiInstantaneousUnscaled_mono_channelNorm_complexGaussian {M : ℕ} (hM : 0 < M)
    {ρ N₀ : ℝ} (hρ : 0 ≤ ρ) (hN₀ : 0 < N₀) {h₁ h₂ : ℂ} (hh : ‖h₁‖ ≤ ‖h₂‖) (x : Fin M → ℂ) :
    dimiInstantaneousUnscaled ρ N₀ h₁ x (InformationTheory.complexGaussian1D 0 (2 * N₀)) ≤
      dimiInstantaneousUnscaled ρ N₀ h₂ x (InformationTheory.complexGaussian1D 0 (2 * N₀)) := by
  rw [← toReal_channelMutualInfo_complexAWGNKernel_eq_dimiInstantaneousUnscaled hM hρ hN₀ h₁ x,
    ← toReal_channelMutualInfo_complexAWGNKernel_eq_dimiInstantaneousUnscaled hM hρ hN₀ h₂ x]
  refine toReal_channelMutualInfo_awgn_mono_gain hM ?_ (by positivity) x
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

/-- **Data-processing monotonicity in channel gain (`Eq. (3)`)**. -/
theorem dimiInstantaneous_mono_channelNorm_complexGaussian {M : ℕ} (hM : 0 < M)
    {ρ N₀ : ℝ} (hρ : 0 < ρ) (hN₀ : 0 < N₀) {h₁ h₂ : ℂ} (hh : ‖h₁‖ ≤ ‖h₂‖) (x : Fin M → ℂ) :
    dimiInstantaneous ρ N₀ h₁ x (InformationTheory.complexGaussian1D 0 (2 * ρ * N₀)) ≤
      dimiInstantaneous ρ N₀ h₂ x (InformationTheory.complexGaussian1D 0 (2 * ρ * N₀)) := by
  rw [dimiInstantaneous_eq_unscaled, dimiInstantaneous_eq_unscaled]
  have h2 : 2 * ρ * N₀ = 2 * (ρ * N₀) := by ring
  rw [h2]
  exact dimiInstantaneousUnscaled_mono_channelNorm_complexGaussian
    hM hρ.le (mul_pos hρ hN₀) hh x

/-- **Data-processing monotonicity in power-splitting ratio $\rho$** (unscaled denominator). -/
theorem dimiInstantaneousUnscaled_mono_rho_complexGaussian {M : ℕ} {ρ₁ ρ₂ N₀ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hN₀ : 0 < N₀) (h : ℂ) (x : Fin M → ℂ) :
    dimiInstantaneousUnscaled ρ₁ N₀ h x (InformationTheory.complexGaussian1D 0 (2 * N₀)) ≤
      dimiInstantaneousUnscaled ρ₂ N₀ h x (InformationTheory.complexGaussian1D 0 (2 * N₀)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [dimiInstantaneousUnscaled_def]
  · rw [← toReal_channelMutualInfo_complexAWGNKernel_eq_dimiInstantaneousUnscaled hM hρ₁ hN₀ h x,
      ← toReal_channelMutualInfo_complexAWGNKernel_eq_dimiInstantaneousUnscaled
        hM (hρ₁.trans hρ) hN₀ h x]
    refine toReal_channelMutualInfo_awgn_mono_gain hM ?_ (by positivity) x
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hρ) (norm_nonneg h)

/-- **Data-processing antitonicity in noise variance** (unscaled denominator). -/
theorem dimiInstantaneousUnscaled_anti_noise_complexGaussian {M : ℕ} (hM : 0 < M)
    {ρ N₀₁ N₀₂ : ℝ} (hρ : 0 ≤ ρ) (hN₀₁ : 0 < N₀₁) (hN₀ : N₀₁ ≤ N₀₂) (h : ℂ) (x : Fin M → ℂ) :
    dimiInstantaneousUnscaled ρ N₀₂ h x (InformationTheory.complexGaussian1D 0 (2 * N₀₂)) ≤
      dimiInstantaneousUnscaled ρ N₀₁ h x (InformationTheory.complexGaussian1D 0 (2 * N₀₁)) := by
  have hN₀₂ : 0 < N₀₂ := hN₀₁.trans_le hN₀
  have hv₁ : 0 < 2 * N₀₁ := by positivity
  have : IsProbabilityMeasure (uniformConstellationMeasure x) :=
    isProbabilityMeasure_uniformConstellationMeasure hM x
  rw [← toReal_channelMutualInfo_complexAWGNKernel_eq_dimiInstantaneousUnscaled hM hρ hN₀₂ h x,
    ← toReal_channelMutualInfo_complexAWGNKernel_eq_dimiInstantaneousUnscaled hM hρ hN₀₁ h x]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  have hle := channelMutualInfo_le_of_eq_comp (uniformConstellationMeasure x)
    (InformationTheory.complexAWGNKernel ((Real.sqrt ρ : ℂ) * h) (2 * N₀₁))
    (InformationTheory.complexAWGNKernel ((Real.sqrt ρ : ℂ) * h) (2 * N₀₂))
    (InformationTheory.complexAWGNKernel 1 (2 * N₀₂ - 2 * N₀₁)) fun z ↦ by
      rw [InformationTheory.complexAWGNKernel_apply, InformationTheory.complexAWGNKernel_apply,
        InformationTheory.comp_complexAWGNKernel_complexGaussian1D 1
          (((Real.sqrt ρ : ℂ) * h) * z) hv₁.le (by linarith)]
      simp
  exact ENNReal.toReal_mono
    (channelMutualInfo_awgn_ne_top hM ((Real.sqrt ρ : ℂ) * h) hv₁ x) hle

/-- **Data-processing antitonicity in noise variance (`Eq. (3)`)**. -/
theorem dimiInstantaneous_anti_noise_complexGaussian {M : ℕ} (hM : 0 < M)
    {ρ N₀₁ N₀₂ : ℝ} (hρ : 0 < ρ) (hN₀₁ : 0 < N₀₁) (hN₀ : N₀₁ ≤ N₀₂) (h : ℂ) (x : Fin M → ℂ) :
    dimiInstantaneous ρ N₀₂ h x (InformationTheory.complexGaussian1D 0 (2 * ρ * N₀₂)) ≤
      dimiInstantaneous ρ N₀₁ h x (InformationTheory.complexGaussian1D 0 (2 * ρ * N₀₁)) := by
  rw [dimiInstantaneous_eq_unscaled, dimiInstantaneous_eq_unscaled]
  have h2a : 2 * ρ * N₀₂ = 2 * (ρ * N₀₂) := by ring
  have h2b : 2 * ρ * N₀₁ = 2 * (ρ * N₀₁) := by ring
  rw [h2a, h2b]
  exact dimiInstantaneousUnscaled_anti_noise_complexGaussian
    hM hρ.le (mul_pos hρ hN₀₁) (mul_le_mul_of_nonneg_left hN₀ hρ.le) h x

end Papers.arxiv_2509_07610
