module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Ruizhi Zhang, "Sequential Change
   Detection With Differential Privacy", arXiv:2509.02768, https://arxiv.org/abs/2509.02768,
   DOI: https://doi.org/10.1109/tit.2025.3644744. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2509_02768.ArlBounds
public import Papers.arxiv_2509_02768.PrivacyGuarantees
public import Papers.arxiv_2509_02768.WaddReduction
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.Laplace.Basic

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Domain Calculations, Monotonicity, and Non-Vacuity Witnesses (`arXiv:2509.02768`)

Domain calculations, monotonicity analysis, and concrete non-vacuity witnesses for Liyan Xie and
Ruizhi Zhang, *Sequential Change Detection with Differential Privacy*
(`TIT_final.tex`, `arXiv:2509.02768`):

- **Example 1**: Gaussian mean shift $N(0, 1) \to N(\mu, 1)$,
  log-likelihood ratio $\ell(x) = \mu x - \mu^2 / 2$, KL divergence $I_0 = \mu^2 / 2$,
  sub-Gaussianity under both laws, tail quantile upper bound $A_\delta \le 2|\mu| z_{\delta/4} +
  \mu^2$, and characterization of the asymptotic-optimality boundary $h(\epsilon, A_\delta) = 1$.
- **Remark 2**: Monotonicity of $2|\mu| z_{\delta/4} + \mu^2$ and $h(\epsilon, \cdot)$ in
  $\epsilon$, $\delta$, and $|\mu|$.
- **Section 5.1**: Laplace shift $\mathrm{Lap}(0, 1) \to \mathrm{Lap}(\mu, 1)$,
  LLR $\ell(x) = |x| - |x - \mu|$, exact global sensitivity $\Delta = 2|\mu|$, exact KL divergence
  $|\mu| + e^{-|\mu|} - 1$, and joint DP/ARL/WADD witnesses including $\mu = 1/2$, $\epsilon = 2$.
- **Section 5.2**: Gaussian $\delta$-DP-CUSUM domain witnesses including
  the calibrated optimality witness at $\mu = 1/10$, $\delta = 1/10$, $\epsilon = 3/2$.

## Main declarations

- **Gaussian LLR, KL divergence, sub-Gaussianity, and tail quantile**:
  `Papers.arxiv_2509_02768.gaussianLlr`,
  `Papers.arxiv_2509_02768.stdNormUpperQuantile`,
  `Papers.arxiv_2509_02768.gaussianAdelta`,
  `Papers.arxiv_2509_02768.gaussianLlr_eq_log_pdf_div`,
  `Papers.arxiv_2509_02768.integral_gaussianLlr_mu`,
  `Papers.arxiv_2509_02768.hasSubgaussianMGF_gaussianLlr_zero`,
  `Papers.arxiv_2509_02768.hasSubgaussianMGF_gaussianLlr_mu`,
  `Papers.arxiv_2509_02768.tailQuantileLevel_gaussian_le`,
  `Papers.arxiv_2509_02768.privacyFactor_gaussianAdelta_eq_one_iff`.
- **Remark 2 monotonicity**:
  `Papers.arxiv_2509_02768.privacyFactor_mono_left`,
  `Papers.arxiv_2509_02768.privacyFactor_anti_right`,
  `Papers.arxiv_2509_02768.gaussianAdelta_mono_abs`,
  `Papers.arxiv_2509_02768.gaussianAdelta_anti_delta`,
  `Papers.arxiv_2509_02768.privacyFactor_gaussianAdelta_mono_delta`,
  `Papers.arxiv_2509_02768.privacyFactor_gaussianAdelta_anti_abs`.
- **Laplace shift and Gaussian witnesses**:
  `Papers.arxiv_2509_02768.laplaceLlr`,
  `Papers.arxiv_2509_02768.llrSensitivity_laplaceLlr`,
  `Papers.arxiv_2509_02768.integral_laplaceLlr_mu`,
  `Papers.arxiv_2509_02768.laplace_dpCusum_witness`,
  `Papers.arxiv_2509_02768.laplace_dpCusum_half_two_witness`,
  `Papers.arxiv_2509_02768.gaussian_deltaDpCusum_witness`,
  `Papers.arxiv_2509_02768.gaussian_deltaDpCusum_tenth_witness`.

## Source correspondence

From `TIT_final.tex`:

- Example 1 (`\label{fig:heatmap_h}`, L420–432):
  `Papers.arxiv_2509_02768.gaussianLlr_eq_log_pdf_div`,
  `Papers.arxiv_2509_02768.tailQuantileLevel_gaussian_le`,
  `Papers.arxiv_2509_02768.privacyFactor_gaussianAdelta_eq_one_iff`.
- Remark 2 (L435–436):
  `Papers.arxiv_2509_02768.gaussianAdelta_mono_abs`,
  `Papers.arxiv_2509_02768.gaussianAdelta_anti_delta`,
  `Papers.arxiv_2509_02768.privacyFactor_gaussianAdelta_mono_delta`,
  `Papers.arxiv_2509_02768.privacyFactor_gaussianAdelta_anti_abs`.
- Section 5.1 (`\label{num:lap}`, L444–452):
  `Papers.arxiv_2509_02768.laplaceLlr_eq_log_pdf_div`,
  `Papers.arxiv_2509_02768.llrSensitivity_laplaceLlr`,
  `Papers.arxiv_2509_02768.laplace_dpCusum_witness`,
  `Papers.arxiv_2509_02768.laplace_dpCusum_half_two_witness`.
- Section 5.2 (`\label{num:normal}`, L481–489):
  `Papers.arxiv_2509_02768.hasSubgaussianMGF_gaussianLlr_zero`,
  `Papers.arxiv_2509_02768.hasSubgaussianMGF_gaussianLlr_mu`,
  `Papers.arxiv_2509_02768.gaussian_deltaDpCusum_witness`,
  `Papers.arxiv_2509_02768.gaussian_deltaDpCusum_tenth_witness`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_02768

/-! ### Example 1: Gaussian mean shift $N(0, 1) \to N(\mu, 1)$ -/

section GaussianExample

/-- Log-likelihood ratio $\ell(x) = \mu x - \mu^2 / 2$ between $N(\mu, 1)$ and $N(0, 1)$. -/
noncomputable def gaussianLlr (μ x : ℝ) : ℝ :=
  μ * x - μ ^ 2 / 2

/-- Definitional expansion of `gaussianLlr`. -/
lemma gaussianLlr_def (μ x : ℝ) : gaussianLlr μ x = μ * x - μ ^ 2 / 2 := by
  rw [gaussianLlr]

/-- `gaussianLlr μ` is continuous on `ℝ`. -/
@[fun_prop]
lemma continuous_gaussianLlr (μ : ℝ) : Continuous (gaussianLlr μ) := by
  unfold gaussianLlr; fun_prop

/-- `gaussianLlr μ` is Borel-measurable on `ℝ`. -/
@[fun_prop]
lemma measurable_gaussianLlr (μ : ℝ) : Measurable (gaussianLlr μ) :=
  (continuous_gaussianLlr μ).measurable

/-- Closed-form Gaussian density log-ratio (Example 1):
$\log(f_1(x)/f_0(x)) = \mu x - \mu^2/2$ for $f_0 = N(0,1)$ and $f_1 = N(\mu,1)$. -/
theorem gaussianLlr_eq_log_pdf_div (μ x : ℝ) :
    Real.log (gaussianPDFReal μ 1 x / gaussianPDFReal 0 1 x) = gaussianLlr μ x := by
  have hnorm : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_div_mul_left _ _ (inv_ne_zero hnorm), ← Real.exp_sub, Real.log_exp, gaussianLlr_def]
  ring

/-- `gaussianLlr μ` is integrable under `gaussianReal 0 1`. -/
lemma integrable_gaussianLlr_zero (μ : ℝ) : Integrable (gaussianLlr μ) (gaussianReal 0 1) := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  rw [show gaussianLlr μ = fun x ↦ μ * x - μ ^ 2 / 2 from funext (gaussianLlr_def μ)]
  exact (hid.const_mul μ).sub (integrable_const (μ ^ 2 / 2))

/-- `gaussianLlr μ` is integrable under `gaussianReal μ 1`. -/
lemma integrable_gaussianLlr_mu (μ : ℝ) : Integrable (gaussianLlr μ) (gaussianReal μ 1) := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal μ 1) :=
    (memLp_id_gaussianReal (μ := μ) (v := 1) 1).integrable le_rfl
  rw [show gaussianLlr μ = fun x ↦ μ * x - μ ^ 2 / 2 from funext (gaussianLlr_def μ)]
  exact (hid.const_mul μ).sub (integrable_const (μ ^ 2 / 2))

/-- Pre-change mean of the Gaussian LLR: $\mathbf{E}_{N(0,1)}[\ell(X)] = -\mu^2 / 2$. -/
theorem integral_gaussianLlr_zero (μ : ℝ) :
    ∫ x, gaussianLlr μ x ∂(gaussianReal 0 1) = -(μ ^ 2 / 2) := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  simp only [gaussianLlr_def]
  rw [integral_sub (hid.const_mul μ) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal, integral_const]
  simp

/-- Post-change mean (KL divergence) of the Gaussian LLR:
$I_0 = \mathbf{E}_{N(\mu,1)}[\ell(X)] = \mu^2 / 2$. -/
theorem integral_gaussianLlr_mu (μ : ℝ) :
    ∫ x, gaussianLlr μ x ∂(gaussianReal μ 1) = μ ^ 2 / 2 := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal μ 1) :=
    (memLp_id_gaussianReal (μ := μ) (v := 1) 1).integrable le_rfl
  simp only [gaussianLlr_def]
  rw [integral_sub (hid.const_mul μ) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal, integral_const]
  simp [sq]; ring

/-- For $\mu \ne 0$, the Gaussian KL divergence $I_0 = \mathbf{E}_{N(\mu,1)}[\ell(X)]$ is strictly
positive. -/
theorem integral_gaussianLlr_mu_pos {μ : ℝ} (hμ : μ ≠ 0) :
    0 < ∫ x, gaussianLlr μ x ∂(gaussianReal μ 1) := by
  rw [integral_gaussianLlr_mu]
  positivity

/-- KL divergence between $N(\mu, 1)$ and $N(0, 1)$ equals $\mu^2 / 2$. -/
theorem klDiv_gaussianReal_toReal (μ : ℝ) :
    (InformationTheory.klDiv (gaussianReal μ 1) (gaussianReal 0 1)).toReal = μ ^ 2 / 2 := by
  rw [← integral_gaussianLlr_mu μ, gaussianReal_of_var_ne_zero μ one_ne_zero,
    gaussianReal_of_var_ne_zero 0 one_ne_zero]
  simp_rw [gaussianPDF_def]
  exact (integral_llr_eq_toReal_klDiv_of_pdf volume (measurable_gaussianPDFReal 0 1)
    (measurable_gaussianPDFReal μ 1) (gaussianPDFReal_nonneg 0 1) (gaussianPDFReal_nonneg μ 1)
    (fun x h ↦ absurd h (gaussianPDFReal_pos 0 1 x one_ne_zero).ne')
    (lintegral_gaussianPDFReal_eq_one 0 one_ne_zero)
    (lintegral_gaussianPDFReal_eq_one μ one_ne_zero)
    fun x ↦ (gaussianLlr_eq_log_pdf_div μ x).symm).symm

/-- `exp (gaussianLlr μ x)` is integrable under `gaussianReal 0 1`. -/
lemma integrable_exp_gaussianLlr_zero (μ : ℝ) :
    Integrable (fun x ↦ Real.exp (gaussianLlr μ x)) (gaussianReal 0 1) := by
  have heq : (fun x ↦ Real.exp (gaussianLlr μ x)) =
      fun x ↦ Real.exp (-(μ ^ 2 / 2)) * Real.exp (μ * x) := by
    ext x; rw [gaussianLlr_def, sub_eq_add_neg, add_comm, Real.exp_add]
  rw [heq]
  exact (integrable_exp_mul_gaussianReal μ).const_mul _

/-- Pre-change likelihood-ratio normalization: $\mathbf{E}_{N(0,1)}[\exp(\ell(X))] = 1$. -/
theorem integral_exp_gaussianLlr_zero (μ : ℝ) :
    ∫ x, Real.exp (gaussianLlr μ x) ∂(gaussianReal 0 1) = 1 := by
  have heq : (fun x ↦ Real.exp (gaussianLlr μ x)) =
      fun x ↦ Real.exp (-(μ ^ 2 / 2)) * Real.exp (μ * x) := by
    ext x; rw [gaussianLlr_def, sub_eq_add_neg, add_comm, Real.exp_add]
  rw [heq, integral_const_mul]
  change Real.exp (-(μ ^ 2 / 2)) * mgf id (gaussianReal 0 1) μ = 1
  simp only [mgf_id_gaussianReal, zero_mul, zero_add, NNReal.coe_one, one_mul, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero]

/-- Centered Gaussian LLR $\ell(X) - \mathbf{E}_{N(0,1)}[\ell(X)]$ is $\mu^2$-sub-Gaussian under
the pre-change distribution $N(0, 1)$. -/
theorem hasSubgaussianMGF_gaussianLlr_zero (μ : ℝ) :
    HasSubgaussianMGF (fun x ↦ gaussianLlr μ x - ∫ y, gaussianLlr μ y ∂(gaussianReal 0 1))
      ⟨μ ^ 2, sq_nonneg μ⟩ (gaussianReal 0 1) := by
  have hfun : (fun x ↦ gaussianLlr μ x - ∫ y, gaussianLlr μ y ∂(gaussianReal 0 1)) =
      fun x ↦ μ * x := by
    ext x; rw [integral_gaussianLlr_zero, gaussianLlr_def]; ring
  rw [hfun]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa only [← mul_assoc] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * μ)
  · rw [mgf_const_mul, mgf_fun_id_gaussianReal]
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
    exact le_of_eq (congrArg Real.exp (by
      change (μ * t) ^ 2 / 2 = μ ^ 2 * t ^ 2 / 2
      ring))

/-- Centered Gaussian LLR $\ell(X) - \mathbf{E}_{N(\mu,1)}[\ell(X)]$ is $\mu^2$-sub-Gaussian under
the post-change distribution $N(\mu, 1)$. -/
theorem hasSubgaussianMGF_gaussianLlr_mu (μ : ℝ) :
    HasSubgaussianMGF (fun x ↦ gaussianLlr μ x - ∫ y, gaussianLlr μ y ∂(gaussianReal μ 1))
      ⟨μ ^ 2, sq_nonneg μ⟩ (gaussianReal μ 1) := by
  have hfun : (fun x ↦ gaussianLlr μ x - ∫ y, gaussianLlr μ y ∂(gaussianReal μ 1)) =
      fun x ↦ -(μ ^ 2) + μ * x := by
    ext x; rw [integral_gaussianLlr_mu, gaussianLlr_def]; ring
  rw [hfun]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hmul : (fun x ↦ Real.exp (t * (-(μ ^ 2) + μ * x))) =
        fun x ↦ Real.exp (-(t * μ ^ 2)) * Real.exp ((t * μ) * x) := by
      ext x; rw [mul_add, mul_neg, ← mul_assoc, Real.exp_add]
    rw [hmul]
    exact (integrable_exp_mul_gaussianReal (μ := μ) (v := 1) (t * μ)).const_mul _
  · rw [mgf_const_add, mgf_const_mul, mgf_fun_id_gaussianReal]
    simp only [NNReal.coe_one, one_mul, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by
      change t * -μ ^ 2 + (μ * (μ * t) + (μ * t) ^ 2 / 2) = μ ^ 2 * t ^ 2 / 2
      ring))

/-- Standard Gaussian upper $\alpha$-quantile $z_\alpha := \Phi^{-1}(1 - \alpha)$. -/
noncomputable def stdNormUpperQuantile (α : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (1 - α)

/-- Definitional expansion of `stdNormUpperQuantile`. -/
lemma stdNormUpperQuantile_def (α : ℝ) :
    stdNormUpperQuantile α = (gaussianReal 0 1).quantile (1 - α) := by
  rw [stdNormUpperQuantile]

/-- Closed form for `stdNormUpperQuantile α` via `Real.erfInv` when `α ∈ Set.Ioo 0 1`. -/
lemma stdNormUpperQuantile_eq {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    stdNormUpperQuantile α = Real.sqrt 2 * Real.erfInv (1 - 2 * α) := by
  have h1 : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [stdNormUpperQuantile_def, TauCeti.Probability.quantile_gaussianReal_zero_one h1]
  congr 2; ring

/-- `stdNormUpperQuantile α` is strictly positive for `α ∈ Set.Ioo 0 (1 / 2)`. -/
lemma stdNormUpperQuantile_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 (1 / 2)) :
    0 < stdNormUpperQuantile α := by
  rw [stdNormUpperQuantile_eq ⟨hα.1, hα.2.trans (by norm_num)⟩]
  refine mul_pos (Real.sqrt_pos.mpr two_pos) ?_
  exact Real.erfInv_pos_iff.mpr ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- The standard Gaussian CDF evaluates to `1 - α` at `stdNormUpperQuantile α` for `α ∈ (0, 1)`. -/
lemma cdf_stdNormUpperQuantile {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    cdf (gaussianReal 0 1) (stdNormUpperQuantile α) = 1 - α := by
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [stdNormUpperQuantile_def]
  exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)

/-- Explicit Gaussian tail-quantile upper bound $A_\delta = 2|\mu| z_{\delta/4} + \mu^2$ from
Example 1. -/
noncomputable def gaussianAdelta (μ δ : ℝ) : ℝ :=
  2 * |μ| * stdNormUpperQuantile (δ / 4) + μ ^ 2

/-- Definitional expansion of `gaussianAdelta`. -/
lemma gaussianAdelta_def (μ δ : ℝ) :
    gaussianAdelta μ δ = 2 * |μ| * stdNormUpperQuantile (δ / 4) + μ ^ 2 := by
  rw [gaussianAdelta]

/-- `gaussianAdelta μ δ` is nonnegative for `δ ∈ Set.Ioo 0 1`. -/
lemma gaussianAdelta_nonneg (μ : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    0 ≤ gaussianAdelta μ δ := by
  have hz : 0 < stdNormUpperQuantile (δ / 4) :=
    stdNormUpperQuantile_pos ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  rw [gaussianAdelta_def]
  positivity

/-- `gaussianAdelta μ δ` is strictly positive for `μ ≠ 0` and `δ ∈ Set.Ioo 0 1`. -/
lemma gaussianAdelta_pos {μ : ℝ} (hμ : μ ≠ 0) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    0 < gaussianAdelta μ δ := by
  have hz : 0 < stdNormUpperQuantile (δ / 4) :=
    stdNormUpperQuantile_pos ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  rw [gaussianAdelta_def]
  positivity

private lemma gaussianReal_zero_one_abs_ge_le {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (gaussianReal 0 1) {x | stdNormUpperQuantile (δ / 4) ≤ |x|} ≤ ENNReal.ofReal (δ / 2) := by
  set z : ℝ := stdNormUpperQuantile (δ / 4)
  have hα : δ / 4 ∈ Set.Ioo 0 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hcdf : cdf (gaussianReal 0 1) z = 1 - δ / 4 := cdf_stdNormUpperQuantile hα
  have hsub : {x : ℝ | z ≤ |x|} ⊆ Iic (-z) ∪ Ici z := fun x hx ↦ by
    change z ≤ |x| at hx
    rcases le_abs'.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hleft : (gaussianReal 0 1) (Iic (-z)) = ENNReal.ofReal (δ / 4) := by
    rw [← ofReal_cdf, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hcdf]
    ring_nf
  have hright : (gaussianReal 0 1) (Ici z) = ENNReal.ofReal (δ / 4) := by
    have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hae : Ici z =ᵐ[gaussianReal 0 1] Ioi z := Ioi_ae_eq_Ici.symm
    rw [measure_congr hae, ← ofReal_measureReal, Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf]
    ring_nf
  calc (gaussianReal 0 1) {x | z ≤ |x|}
      ≤ (gaussianReal 0 1) (Iic (-z) ∪ Ici z) := measure_mono hsub
    _ ≤ (gaussianReal 0 1) (Iic (-z)) + (gaussianReal 0 1) (Ici z) := measure_union_le _ _
    _ = ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) := by rw [hleft, hright]
    _ = ENNReal.ofReal (δ / 2) := by
        rw [← ENNReal.ofReal_add (by linarith [hδ.1]) (by linarith [hδ.1])]
        ring_nf

/-- Under $N(0,1)$, the event $2|\ell(X)| \ge 2|\mu| z_{\delta/4} + \mu^2$ has probability at
most $\delta / 2$ whenever $\mu \ne 0$ and $\delta \in (0, 1)$. -/
theorem measure_two_mul_abs_gaussianLlr_ge_gaussianAdelta_zero {μ : ℝ} (hμ : μ ≠ 0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (gaussianReal 0 1) {x | gaussianAdelta μ δ ≤ 2 * |gaussianLlr μ x|} ≤
      ENNReal.ofReal (δ / 2) := by
  have hsub : {x | gaussianAdelta μ δ ≤ 2 * |gaussianLlr μ x|} ⊆
      {x | stdNormUpperQuantile (δ / 4) ≤ |x|} := fun x hx ↦ by
    change gaussianAdelta μ δ ≤ 2 * |gaussianLlr μ x| at hx
    rw [gaussianAdelta_def, gaussianLlr_def] at hx
    have htri : 2 * |μ * x - μ ^ 2 / 2| ≤ 2 * |μ| * |x| + μ ^ 2 := by
      calc 2 * |μ * x - μ ^ 2 / 2|
          = |2 * μ * x - μ ^ 2| := by
            rw [show (2 : ℝ) * |μ * x - μ ^ 2 / 2| = |(2 : ℝ)| * |μ * x - μ ^ 2 / 2| by norm_num,
              ← abs_mul]; congr 1; ring
        _ ≤ |2 * μ * x| + |μ ^ 2| := abs_sub _ _
        _ = 2 * |μ| * |x| + μ ^ 2 := by
            rw [abs_mul, abs_mul, abs_sq, show |(2 : ℝ)| = 2 by norm_num]
    have hmul : 2 * |μ| * stdNormUpperQuantile (δ / 4) ≤ 2 * |μ| * |x| := by linarith
    exact le_of_mul_le_mul_left hmul (mul_pos two_pos (abs_pos.mpr hμ))
  exact (measure_mono hsub).trans (gaussianReal_zero_one_abs_ge_le hδ)

/-- Under $N(\mu,1)$, the event $2|\ell(X)| \ge 2|\mu| z_{\delta/4} + \mu^2$ has probability at
most $\delta / 2$ whenever $\mu \ne 0$ and $\delta \in (0, 1)$. -/
theorem measure_two_mul_abs_gaussianLlr_ge_gaussianAdelta_mu {μ : ℝ} (hμ : μ ≠ 0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (gaussianReal μ 1) {x | gaussianAdelta μ δ ≤ 2 * |gaussianLlr μ x|} ≤
      ENNReal.ofReal (δ / 2) := by
  have hsub : {x | gaussianAdelta μ δ ≤ 2 * |gaussianLlr μ x|} ⊆
      (fun x : ℝ ↦ x - μ) ⁻¹' {y | stdNormUpperQuantile (δ / 4) ≤ |y|} := fun x hx ↦ by
    change gaussianAdelta μ δ ≤ 2 * |gaussianLlr μ x| at hx
    rw [gaussianAdelta_def, gaussianLlr_def] at hx
    have htri : 2 * |μ * x - μ ^ 2 / 2| ≤ 2 * |μ| * |x - μ| + μ ^ 2 := by
      calc 2 * |μ * x - μ ^ 2 / 2|
          = |2 * μ * (x - μ) + μ ^ 2| := by
            rw [show (2 : ℝ) * |μ * x - μ ^ 2 / 2| = |(2 : ℝ)| * |μ * x - μ ^ 2 / 2| by norm_num,
              ← abs_mul]; congr 1; ring
        _ ≤ |2 * μ * (x - μ)| + |μ ^ 2| := abs_add_le _ _
        _ = 2 * |μ| * |x - μ| + μ ^ 2 := by
            rw [abs_mul, abs_mul, abs_sq, show |(2 : ℝ)| = 2 by norm_num]
    have hmul : 2 * |μ| * stdNormUpperQuantile (δ / 4) ≤ 2 * |μ| * |x - μ| := by linarith
    exact le_of_mul_le_mul_left hmul (mul_pos two_pos (abs_pos.mpr hμ))
  have hmset : MeasurableSet {y : ℝ | stdNormUpperQuantile (δ / 4) ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  calc (gaussianReal μ 1) {x | gaussianAdelta μ δ ≤ 2 * |gaussianLlr μ x|}
      ≤ (gaussianReal μ 1) ((fun x : ℝ ↦ x - μ) ⁻¹' {y | stdNormUpperQuantile (δ / 4) ≤ |y|}) :=
        measure_mono hsub
    _ = ((gaussianReal μ 1).map (· - μ)) {y | stdNormUpperQuantile (δ / 4) ≤ |y|} :=
        (Measure.map_apply (measurable_id.sub_const μ) hmset).symm
    _ = (gaussianReal 0 1) {y | stdNormUpperQuantile (δ / 4) ≤ |y|} := by
        rw [gaussianReal_map_sub_const, sub_self]
    _ ≤ ENNReal.ofReal (δ / 2) := gaussianReal_zero_one_abs_ge_le hδ

/-- Example 1 tail-quantile bound: for $\mu \ne 0$ and $\delta \in (0, 1)$,
`tailQuantileLevel (gaussianReal 0 1) (gaussianReal μ 1) (gaussianLlr μ) δ ≤ gaussianAdelta μ δ`. -/
theorem tailQuantileLevel_gaussian_le {μ : ℝ} (hμ : μ ≠ 0) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    tailQuantileLevel (gaussianReal 0 1) (gaussianReal μ 1) (gaussianLlr μ) δ ≤
      gaussianAdelta μ δ :=
  tailQuantileLevel_le_of_mem (gaussianAdelta_nonneg μ hδ)
    (measure_two_mul_abs_gaussianLlr_ge_gaussianAdelta_zero hμ hδ)
    (measure_two_mul_abs_gaussianLlr_ge_gaussianAdelta_mu hμ hδ)

end GaussianExample

/-! ### Remark 2: Monotonicity of $A_\delta$ and $h(\epsilon, A_\delta)$ -/

section Remark2Monotonicity

/-- `privacyFactor ε Δ` is monotone in `ε` for every `Δ : ℝ`. -/
theorem privacyFactor_mono_left {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (Δ : ℝ) :
    privacyFactor ε₁ Δ ≤ privacyFactor ε₂ Δ := by
  by_cases hΔ : 0 < Δ
  · rw [privacyFactor_of_pos ε₁ hΔ, privacyFactor_of_pos ε₂ hΔ]
    exact min_le_min (div_le_div_of_nonneg_right hε (mul_pos two_pos hΔ).le) le_rfl
  · rw [privacyFactor_of_nonpos ε₁ (not_lt.mp hΔ), privacyFactor_of_nonpos ε₂ (not_lt.mp hΔ)]

/-- For `0 ≤ ε`, `privacyFactor ε Δ` is antitone in `Δ : ℝ`. -/
theorem privacyFactor_anti_right {ε : ℝ} (hε : 0 ≤ ε) {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) :
    privacyFactor ε Δ₂ ≤ privacyFactor ε Δ₁ := by
  by_cases h₂ : 0 < Δ₂
  · by_cases h₁ : 0 < Δ₁
    · rw [privacyFactor_of_pos ε h₂, privacyFactor_of_pos ε h₁]
      exact min_le_min (div_le_div_of_nonneg_left hε (mul_pos two_pos h₁)
        (mul_le_mul_of_nonneg_left hΔ two_pos.le)) le_rfl
    · rw [privacyFactor_of_nonpos ε (not_lt.mp h₁)]
      exact privacyFactor_le_one ε Δ₂
  · rw [privacyFactor_of_nonpos ε (not_lt.mp h₂),
      privacyFactor_of_nonpos ε ((hΔ.trans (not_lt.mp h₂)))]

/-- For `0 ≤ ε` and `0 ≤ Δ`, `privacyFactor ε Δ = 1 ↔ 2 * Δ ≤ ε` (the optimality boundary). -/
theorem privacyFactor_eq_one_iff {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ) :
    privacyFactor ε Δ = 1 ↔ 2 * Δ ≤ ε := by
  rcases hΔ.eq_or_lt with rfl | hpos
  · simp [hε]
  · rw [privacyFactor_of_pos ε hpos, min_eq_right_iff, one_le_div (mul_pos two_pos hpos)]

/-- Optimality-boundary characterization for Example 1:
$h(\epsilon, A_\delta) = 1 \iff \epsilon \ge 2 A_\delta$. -/
theorem privacyFactor_gaussianAdelta_eq_one_iff {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    privacyFactor ε (gaussianAdelta μ δ) = 1 ↔ 2 * gaussianAdelta μ δ ≤ ε :=
  privacyFactor_eq_one_iff hε (gaussianAdelta_nonneg μ hδ)

/-- Above the red dashed curve $\epsilon \ge 2(2|\mu| z_{\delta/4} + \mu^2)$, the exact Gaussian
tail quantile threshold achieves `privacyFactor ε (tailQuantileLevel ...) = 1`. -/
theorem privacyFactor_tailQuantileLevel_gaussian_eq_one {ε μ δ : ℝ} (hε : 0 ≤ ε) (hμ : μ ≠ 0)
    (hδ : δ ∈ Set.Ioo 0 1) (hopt : 2 * gaussianAdelta μ δ ≤ ε) :
    privacyFactor ε (tailQuantileLevel (gaussianReal 0 1) (gaussianReal μ 1)
      (gaussianLlr μ) δ) = 1 := by
  refine le_antisymm (privacyFactor_le_one _ _) ?_
  calc (1 : ℝ) = privacyFactor ε (gaussianAdelta μ δ) :=
        ((privacyFactor_gaussianAdelta_eq_one_iff hε μ hδ).mpr hopt).symm
    _ ≤ privacyFactor ε (tailQuantileLevel (gaussianReal 0 1) (gaussianReal μ 1)
          (gaussianLlr μ) δ) :=
        privacyFactor_anti_right hε (tailQuantileLevel_gaussian_le hμ hδ)

/-- `stdNormUpperQuantile` is strictly antitone on `(0, 1)`. -/
theorem stdNormUpperQuantile_strictAntiOn : StrictAntiOn stdNormUpperQuantile (Set.Ioo 0 1) := by
  intro α₁ h₁ α₂ h₂ hlt
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hm := Measure.strictMonoOn_quantile_of_noAtoms (gaussianReal 0 1)
  exact hm ⟨sub_pos.mpr h₂.2, sub_lt_self 1 h₂.1⟩ ⟨sub_pos.mpr h₁.2, sub_lt_self 1 h₁.1⟩
    (sub_lt_sub_left hlt 1)

/-- Remark 2: `gaussianAdelta μ δ` is monotone in `|μ|` for fixed `δ ∈ (0, 1)`. -/
theorem gaussianAdelta_mono_abs {μ₁ μ₂ : ℝ} (hμ : |μ₁| ≤ |μ₂|) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    gaussianAdelta μ₁ δ ≤ gaussianAdelta μ₂ δ := by
  have hz : 0 < stdNormUpperQuantile (δ / 4) :=
    stdNormUpperQuantile_pos ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hsq : μ₁ ^ 2 ≤ μ₂ ^ 2 := by rw [← sq_abs μ₁, ← sq_abs μ₂]; nlinarith [abs_nonneg μ₁]
  rw [gaussianAdelta_def, gaussianAdelta_def]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ two_pos.le) hz.le) hsq

/-- Remark 2: `gaussianAdelta μ δ` is strictly increasing in `|μ|` for fixed `δ ∈ (0, 1)`. -/
theorem gaussianAdelta_strictMono_abs {μ₁ μ₂ : ℝ} (hμ : |μ₁| < |μ₂|)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    gaussianAdelta μ₁ δ < gaussianAdelta μ₂ δ := by
  have hz : 0 < stdNormUpperQuantile (δ / 4) :=
    stdNormUpperQuantile_pos ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hsq : μ₁ ^ 2 < μ₂ ^ 2 := by rw [← sq_abs μ₁, ← sq_abs μ₂]; nlinarith [abs_nonneg μ₁]
  rw [gaussianAdelta_def, gaussianAdelta_def]
  exact add_lt_add (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hμ two_pos) hz) hsq

/-- Remark 2: `gaussianAdelta μ δ` is monotone in `μ` on `[0, ∞)` for fixed `δ ∈ (0, 1)`. -/
theorem gaussianAdelta_mono_nonneg {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    gaussianAdelta μ₁ δ ≤ gaussianAdelta μ₂ δ :=
  gaussianAdelta_mono_abs (by rwa [abs_of_nonneg hμ₁, abs_of_nonneg (hμ₁.trans hμ)]) hδ

/-- Remark 2: `gaussianAdelta μ δ` is antitone in `δ ∈ (0, 1)` for fixed `μ : ℝ`. -/
theorem gaussianAdelta_anti_delta (μ : ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Set.Ioo 0 1)
    (hδ₂ : δ₂ ∈ Set.Ioo 0 1) (hδ : δ₁ ≤ δ₂) :
    gaussianAdelta μ δ₂ ≤ gaussianAdelta μ δ₁ := by
  have hz : stdNormUpperQuantile (δ₂ / 4) ≤ stdNormUpperQuantile (δ₁ / 4) :=
    stdNormUpperQuantile_strictAntiOn.antitoneOn
      ⟨by linarith [hδ₁.1], by linarith [hδ₁.2]⟩ ⟨by linarith [hδ₂.1], by linarith [hδ₂.2]⟩
      (by linarith)
  rw [gaussianAdelta_def, gaussianAdelta_def]
  gcongr

/-- Remark 2: for `μ ≠ 0`, `gaussianAdelta μ δ` is strictly decreasing in `δ ∈ (0, 1)`. -/
theorem gaussianAdelta_strictAnti_delta {μ : ℝ} (hμ : μ ≠ 0) {δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁ ∈ Set.Ioo 0 1) (hδ₂ : δ₂ ∈ Set.Ioo 0 1) (hδ : δ₁ < δ₂) :
    gaussianAdelta μ δ₂ < gaussianAdelta μ δ₁ := by
  have hz : stdNormUpperQuantile (δ₂ / 4) < stdNormUpperQuantile (δ₁ / 4) :=
    stdNormUpperQuantile_strictAntiOn
      ⟨by linarith [hδ₁.1], by linarith [hδ₁.2]⟩ ⟨by linarith [hδ₂.1], by linarith [hδ₂.2]⟩
      (by linarith)
  rw [gaussianAdelta_def, gaussianAdelta_def]
  have hpos : 0 < 2 * |μ| := mul_pos two_pos (abs_pos.mpr hμ)
  gcongr

/-- Remark 2: `privacyFactor ε (gaussianAdelta μ δ)` is monotone in `ε`. -/
theorem privacyFactor_gaussianAdelta_mono_eps {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (μ δ : ℝ) :
    privacyFactor ε₁ (gaussianAdelta μ δ) ≤ privacyFactor ε₂ (gaussianAdelta μ δ) :=
  privacyFactor_mono_left hε (gaussianAdelta μ δ)

/-- Remark 2: for `0 ≤ ε`, `privacyFactor ε (gaussianAdelta μ δ)` is monotone in `δ ∈ (0, 1)`. -/
theorem privacyFactor_gaussianAdelta_mono_delta {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Set.Ioo 0 1) (hδ₂ : δ₂ ∈ Set.Ioo 0 1) (hδ : δ₁ ≤ δ₂) :
    privacyFactor ε (gaussianAdelta μ δ₁) ≤ privacyFactor ε (gaussianAdelta μ δ₂) :=
  privacyFactor_anti_right hε (gaussianAdelta_anti_delta μ hδ₁ hδ₂ hδ)

/-- Remark 2: for `0 ≤ ε` and `δ ∈ (0, 1)`, `privacyFactor ε (gaussianAdelta μ δ)` is antitone in
`|μ|`. -/
theorem privacyFactor_gaussianAdelta_anti_abs {ε : ℝ} (hε : 0 ≤ ε) {μ₁ μ₂ : ℝ}
    (hμ : |μ₁| ≤ |μ₂|) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    privacyFactor ε (gaussianAdelta μ₂ δ) ≤ privacyFactor ε (gaussianAdelta μ₁ δ) :=
  privacyFactor_anti_right hε (gaussianAdelta_mono_abs hμ hδ)

/-- Remark 2: for `0 ≤ ε` and `δ ∈ (0, 1)`, `privacyFactor ε (gaussianAdelta μ δ)` is antitone in
`μ` on `[0, ∞)`. -/
theorem privacyFactor_gaussianAdelta_anti_nonneg {ε : ℝ} (hε : 0 ≤ ε) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    privacyFactor ε (gaussianAdelta μ₂ δ) ≤ privacyFactor ε (gaussianAdelta μ₁ δ) :=
  privacyFactor_anti_right hε (gaussianAdelta_mono_nonneg hμ₁ hμ hδ)

end Remark2Monotonicity

/-! ### Section 5.1: Laplace mean shift $\mathrm{Lap}(0, 1) \to \mathrm{Lap}(\mu, 1)$ -/

section LaplaceSection

/-- Log-likelihood ratio $\ell(x) = |x| - |x - \mu|$ between $\mathrm{Lap}(\mu, 1)$ and
$\mathrm{Lap}(0, 1)$. -/
def laplaceLlr (μ x : ℝ) : ℝ :=
  |x| - |x - μ|

/-- Definitional expansion of `laplaceLlr`. -/
lemma laplaceLlr_def (μ x : ℝ) : laplaceLlr μ x = |x| - |x - μ| := by
  rw [laplaceLlr]

/-- `laplaceLlr μ` is continuous on `ℝ`. -/
@[fun_prop]
lemma continuous_laplaceLlr (μ : ℝ) : Continuous (laplaceLlr μ) := by
  unfold laplaceLlr; fun_prop

/-- `laplaceLlr μ` is Borel-measurable on `ℝ`. -/
@[fun_prop]
lemma measurable_laplaceLlr (μ : ℝ) : Measurable (laplaceLlr μ) :=
  (continuous_laplaceLlr μ).measurable

/-- Closed-form Laplace density log-ratio (§5.1):
$\log(f(x \mid \mu) / f(x \mid 0)) = |x| - |x - \mu|$. -/
theorem laplaceLlr_eq_log_pdf_div (μ x : ℝ) :
    Real.log (TauCeti.Probability.laplacePDFReal μ 1 x /
      TauCeti.Probability.laplacePDFReal 0 1 x) = laplaceLlr μ x := by
  simp only [TauCeti.Probability.laplacePDFReal_of_pos one_pos, mul_one, sub_zero, div_one]
  rw [mul_div_mul_left _ _ (inv_ne_zero two_ne_zero), ← Real.exp_sub, Real.log_exp, laplaceLlr_def]
  ring

/-- Uniform bound on the Laplace LLR: `|laplaceLlr μ x| ≤ |μ|`. -/
lemma abs_laplaceLlr_le (μ x : ℝ) : |laplaceLlr μ x| ≤ |μ| := by
  rw [laplaceLlr_def]
  simpa only [sub_sub_cancel] using abs_abs_sub_abs_le_abs_sub x (x - μ)

/-- Pairwise difference bound for the Laplace LLR: `|laplaceLlr μ x - laplaceLlr μ y| ≤ 2 * |μ|`. -/
lemma abs_laplaceLlr_sub_le (μ x y : ℝ) : |laplaceLlr μ x - laplaceLlr μ y| ≤ 2 * |μ| := by
  calc |laplaceLlr μ x - laplaceLlr μ y|
      ≤ |laplaceLlr μ x| + |laplaceLlr μ y| := abs_sub _ _
    _ ≤ |μ| + |μ| := add_le_add (abs_laplaceLlr_le μ x) (abs_laplaceLlr_le μ y)
    _ = 2 * |μ| := (two_mul _).symm

/-- Pairwise differences of `laplaceLlr μ` are bounded above. -/
lemma bddAbove_laplaceLlr_diff (μ : ℝ) :
    BddAbove (Set.range fun p : ℝ × ℝ ↦ |laplaceLlr μ p.1 - laplaceLlr μ p.2|) :=
  ⟨2 * |μ|, by rintro _ ⟨⟨x, y⟩, rfl⟩; exact abs_laplaceLlr_sub_le μ x y⟩

/-- Exact global sensitivity of the Laplace LLR (§5.1):
$\Delta(\ell) = 2|\mu|$. -/
theorem llrSensitivity_laplaceLlr (μ : ℝ) : llrSensitivity (laplaceLlr μ) = 2 * |μ| := by
  refine le_antisymm (llrSensitivity_le (abs_laplaceLlr_sub_le μ)) ?_
  have hval : |laplaceLlr μ μ - laplaceLlr μ 0| = 2 * |μ| := by
    rw [laplaceLlr_def, laplaceLlr_def, sub_self, abs_zero, sub_zero, zero_sub, zero_sub,
      abs_neg, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
  exact hval ▸ abs_sub_le_llrSensitivity (bddAbove_laplaceLlr_diff μ) μ 0

/-- `exp (laplaceLlr μ x)` is integrable under `laplaceMeasure 0 1`. -/
lemma integrable_exp_laplaceLlr_zero (μ : ℝ) :
    Integrable (fun x ↦ Real.exp (laplaceLlr μ x)) (TauCeti.Probability.laplaceMeasure 0 1) := by
  rw [TauCeti.Probability.integrable_laplaceMeasure_iff]
  have heq : (fun x ↦ TauCeti.Probability.laplacePDFReal 0 1 x • Real.exp (laplaceLlr μ x)) =
      TauCeti.Probability.laplacePDFReal μ 1 := by
    ext x
    rw [smul_eq_mul, TauCeti.Probability.laplacePDFReal_of_pos one_pos,
      TauCeti.Probability.laplacePDFReal_of_pos one_pos, laplaceLlr_def, mul_assoc, ← Real.exp_add]
    simp only [sub_zero, div_one]; ring_nf
  rw [heq]
  exact TauCeti.Probability.integrable_laplacePDFReal μ

/-- Pre-change likelihood-ratio normalization:
$\mathbf{E}_{\mathrm{Lap}(0,1)}[\exp(|X| - |X - \mu|)] = 1$. -/
theorem integral_exp_laplaceLlr_zero (μ : ℝ) :
    ∫ x, Real.exp (laplaceLlr μ x) ∂(TauCeti.Probability.laplaceMeasure 0 1) = 1 := by
  rw [TauCeti.Probability.integral_laplaceMeasure_eq]
  have heq : (fun x ↦ TauCeti.Probability.laplacePDFReal 0 1 x • Real.exp (laplaceLlr μ x)) =
      TauCeti.Probability.laplacePDFReal μ 1 := by
    ext x
    rw [smul_eq_mul, TauCeti.Probability.laplacePDFReal_of_pos one_pos,
      TauCeti.Probability.laplacePDFReal_of_pos one_pos, laplaceLlr_def, mul_assoc, ← Real.exp_add]
    simp only [sub_zero, div_one]; ring_nf
  rw [heq]
  exact TauCeti.Probability.integral_laplacePDFReal one_pos μ

private lemma integral_neg_id_mul_exp_Iic_zero :
    ∫ x in Iic (0 : ℝ), (-x) * Real.exp x = 1 := by
  have hint : IntegrableOn (fun x : ℝ ↦ (-x) * Real.exp x) (Iic 0) := by
    have hlap : Integrable (fun x : ℝ ↦ |x| - x) (TauCeti.Probability.laplaceMeasure 0 1) :=
      (TauCeti.Probability.integrable_id_laplaceMeasure (b := 1) 0).abs.sub
        (TauCeti.Probability.integrable_id_laplaceMeasure (b := 1) 0)
    rw [TauCeti.Probability.integrable_laplaceMeasure_iff] at hlap
    have heq : EqOn (fun x : ℝ ↦ TauCeti.Probability.laplacePDFReal 0 1 x • (|x| - x))
        (fun x : ℝ ↦ (-x) * Real.exp x) (Iic 0) := by
      intro x hx
      dsimp only
      rw [smul_eq_mul, TauCeti.Probability.laplacePDFReal_of_pos one_pos]
      simp only [sub_zero, div_one, abs_of_nonpos (Set.mem_Iic.mp hx), neg_neg]
      ring
    exact hlap.integrableOn.congr_fun heq measurableSet_Iic
  have hderiv : ∀ x ∈ Iic (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.exp t) ((-x) * Real.exp x) x := fun x _ ↦
    HasDerivAt.congr_deriv
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul (Real.hasDerivAt_exp x))
      (by change (0 - 1) * Real.exp x + (1 - x) * Real.exp x = -x * Real.exp x; ring)
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * Real.exp t) atBot (𝓝 0) := by
    have hsplit : (fun t : ℝ ↦ (1 - t) * Real.exp t) =
        fun t ↦ Real.exp t + (-t) * Real.exp (-(-t)) := by ext t; rw [neg_neg]; ring
    rw [hsplit, show (0 : ℝ) = 0 + 0 by ring]
    have h2 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    exact Real.tendsto_exp_atBot.add (h2.comp tendsto_neg_atBot_atTop)
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa using hftc

private lemma integral_laplaceLlr_mu_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) :
    ∫ x, laplaceLlr μ x ∂(TauCeti.Probability.laplaceMeasure μ 1) =
      μ + Real.exp (-μ) - 1 := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos μ
  have hid : Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.laplaceMeasure μ 1) :=
    TauCeti.Probability.integrable_id_laplaceMeasure (b := 1) μ
  have habs_sub : Integrable (fun x : ℝ ↦ |x - μ|) (TauCeti.Probability.laplaceMeasure μ 1) := by
    simpa only [pow_one] using
      TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) μ 1
  have hsub_int : Integrable (fun x : ℝ ↦ |x| - x) (TauCeti.Probability.laplaceMeasure μ 1) :=
    hid.abs.sub hid
  have hvol_int : Integrable (fun x : ℝ ↦ TauCeti.Probability.laplacePDFReal μ 1 x * (|x| - x)) :=
    (TauCeti.Probability.integrable_laplaceMeasure_iff (b := 1) μ).mp hsub_int
  have hexp_int : ∫ x, (|x| - x) ∂(TauCeti.Probability.laplaceMeasure μ 1) = Real.exp (-μ) := by
    rw [TauCeti.Probability.integral_laplaceMeasure_eq]
    simp_rw [smul_eq_mul]
    rw [← integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hvol_int, compl_Iic]
    have hIoi : ∫ x in Ioi (0 : ℝ), TauCeti.Probability.laplacePDFReal μ 1 x * (|x| - x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [abs_of_pos (Set.mem_Ioi.mp hx), sub_self, mul_zero]
    have hIic : ∫ x in Iic (0 : ℝ), TauCeti.Probability.laplacePDFReal μ 1 x * (|x| - x) =
        Real.exp (-μ) := by
      have hcongr : EqOn (fun x ↦ TauCeti.Probability.laplacePDFReal μ 1 x * (|x| - x))
          (fun x ↦ Real.exp (-μ) * ((-x) * Real.exp x)) (Iic 0) := fun x hx ↦ by
        have hx0 : x ≤ 0 := Set.mem_Iic.mp hx
        dsimp only
        rw [TauCeti.Probability.laplacePDFReal_of_pos one_pos, abs_of_nonpos hx0,
          abs_of_nonpos (sub_nonpos.mpr (hx0.trans hμ)), neg_neg, div_one,
          show x - μ = -μ + x by ring, Real.exp_add]
        ring
      rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
        integral_neg_id_mul_exp_Iic_zero, mul_one]
    rw [hIic, hIoi, add_zero]
  have habs_int : ∫ x, |x| ∂(TauCeti.Probability.laplaceMeasure μ 1) = μ + Real.exp (-μ) := by
    have hadd : ∫ x, |x| ∂(TauCeti.Probability.laplaceMeasure μ 1) =
        ∫ x, ((|x| - x) + x) ∂(TauCeti.Probability.laplaceMeasure μ 1) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hadd, integral_add hsub_int hid, hexp_int,
      TauCeti.Probability.integral_id_laplaceMeasure one_pos μ, add_comm]
  have hsub_val : ∫ x, |x - μ| ∂(TauCeti.Probability.laplaceMeasure μ 1) = 1 := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] using
      TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure one_pos μ 1
  simp only [laplaceLlr_def]
  rw [integral_sub hid.abs habs_sub, habs_int, hsub_val]

/-- Exact Laplace KL divergence (§5.1):
$\mathbf{E}_{\mathrm{Lap}(\mu,1)}[|X| - |X - \mu|] = |\mu| + e^{-|\mu|} - 1$. -/
theorem integral_laplaceLlr_mu (μ : ℝ) :
    ∫ x, laplaceLlr μ x ∂(TauCeti.Probability.laplaceMeasure μ 1) =
      |μ| + Real.exp (-|μ|) - 1 := by
  rcases le_total 0 μ with hμ | hμ
  · rw [abs_of_nonneg hμ]; exact integral_laplaceLlr_mu_of_nonneg hμ
  · have hpos : 0 ≤ -μ := neg_nonneg.mpr hμ
    rw [abs_of_nonpos hμ, ← integral_laplaceLlr_mu_of_nonneg hpos,
      TauCeti.Probability.integral_laplaceMeasure_eq,
      TauCeti.Probability.integral_laplaceMeasure_eq]
    simp_rw [smul_eq_mul]
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.laplacePDFReal_of_pos one_pos,
      TauCeti.Probability.laplacePDFReal_of_pos one_pos, laplaceLlr_def, laplaceLlr_def,
      show -x - μ = -(x - -μ) by ring, abs_neg, abs_neg]

/-- For $\mu \ne 0$, the Laplace KL divergence $I_0 = |\mu| + e^{-|\mu|} - 1$ is strictly
positive. -/
theorem integral_laplaceLlr_mu_pos {μ : ℝ} (hμ : μ ≠ 0) :
    0 < ∫ x, laplaceLlr μ x ∂(TauCeti.Probability.laplaceMeasure μ 1) := by
  rw [integral_laplaceLlr_mu]
  have hlt := Real.add_one_lt_exp (neg_ne_zero.mpr (abs_ne_zero.mpr hμ))
  linarith

/-- KL divergence between $\mathrm{Lap}(\mu, 1)$ and $\mathrm{Lap}(0, 1)$ equals
$|\mu| + e^{-|\mu|} - 1$. -/
theorem klDiv_laplaceMeasure_toReal (μ : ℝ) :
    (InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure μ 1)
      (TauCeti.Probability.laplaceMeasure 0 1)).toReal = |μ| + Real.exp (-|μ|) - 1 := by
  have hpdf : ∀ m : ℝ, TauCeti.Probability.laplacePDF m 1 =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.laplacePDFReal m 1 x) :=
    fun m ↦ funext (TauCeti.Probability.laplacePDF_eq_ofReal m 1)
  rw [← integral_laplaceLlr_mu μ, TauCeti.Probability.laplaceMeasure_eq_withDensity,
    TauCeti.Probability.laplaceMeasure_eq_withDensity, hpdf μ, hpdf 0]
  exact (integral_llr_eq_toReal_klDiv_of_pdf volume
    (TauCeti.Probability.measurable_laplacePDFReal 0 1)
    (TauCeti.Probability.measurable_laplacePDFReal μ 1)
    (TauCeti.Probability.laplacePDFReal_nonneg 0 1)
    (TauCeti.Probability.laplacePDFReal_nonneg μ 1)
    (fun x h ↦ absurd h (TauCeti.Probability.laplacePDFReal_pos one_pos 0 x).ne')
    (by simpa only [TauCeti.Probability.laplacePDF_eq_ofReal] using
      TauCeti.Probability.lintegral_laplacePDF_eq_one one_pos 0)
    (by simpa only [TauCeti.Probability.laplacePDF_eq_ofReal] using
      TauCeti.Probability.lintegral_laplacePDF_eq_one one_pos μ)
    fun x ↦ (laplaceLlr_eq_log_pdf_div μ x).symm).symm

/-- Non-vacuity domain witness for §5.1 Laplace shift: for any `μ ≠ 0`,
`ε > 0`, `b > 2`, and `γ > 1`, `dpCusumStop (laplaceLlr μ)` satisfies pure sequential `ε`-DP,
both uncalibrated and calibrated pre-change ARL lower bounds, positive post-change KL drift, and
the WADD identity under `(laplaceMeasure 0 1, laplaceMeasure μ 1)`. -/
theorem laplace_dpCusum_witness {μ ε b γ : ℝ} (hμ : μ ≠ 0) (hε : 0 < ε) (hb : 2 < b)
    (hγ : 1 < γ) :
    llrSensitivity (laplaceLlr μ) = 2 * |μ| ∧
      0 < ∫ x, laplaceLlr μ x ∂(TauCeti.Probability.laplaceMeasure μ 1) ∧
      IsSeqPureDP (dpNoiseLaw (4 * |μ| / ε))
        (fun x ωₙ ↦ dpCusumStop (laplaceLlr μ) b (x, ωₙ)) ε ∧
      IsSeqPureDP (dpNoiseLaw (4 * |μ| / ε))
        (fun x ωₙ ↦ dpCusumStop (laplaceLlr μ)
          (calibratedThreshold (privacyFactor ε (2 * |μ|)) γ) (x, ωₙ)) ε ∧
      ENNReal.ofReal (Real.exp (privacyFactor ε (2 * |μ|) * b - 2) / (4 * (b + 1) ^ 2)) ≤
        arl (TauCeti.Probability.laplaceMeasure 0 1) (dpNoiseLaw (4 * |μ| / ε))
          (fun x ωₙ ↦ dpCusumStop (laplaceLlr μ) b (x, ωₙ)) ∧
      ENNReal.ofReal γ ≤
        arl (TauCeti.Probability.laplaceMeasure 0 1) (dpNoiseLaw (4 * |μ| / ε))
          (fun x ωₙ ↦ dpCusumStop (laplaceLlr μ)
            (calibratedThreshold (privacyFactor ε (2 * |μ|)) γ) (x, ωₙ)) ∧
      wadd (TauCeti.Probability.laplaceMeasure 0 1) (TauCeti.Probability.laplaceMeasure μ 1)
          (dpNoiseLaw (4 * |μ| / ε)) (fun x ωₙ ↦ dpCusumStop (laplaceLlr μ) b (x, ωₙ)) =
        arl (TauCeti.Probability.laplaceMeasure μ 1) (dpNoiseLaw (4 * |μ| / ε))
          (fun x ωₙ ↦ dpCusumStop (laplaceLlr μ) b (x, ωₙ)) := by
  have hprob₀ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hprob₁ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos μ
  have hsens : llrSensitivity (laplaceLlr μ) = 2 * |μ| := llrSensitivity_laplaceLlr μ
  have hscale : 2 * llrSensitivity (laplaceLlr μ) / ε = 4 * |μ| / ε := by rw [hsens]; ring
  have hscale' : 2 * (2 * |μ|) / ε = 4 * |μ| / ε := by ring
  have hdp_b := dpCusumStop_isSeqPureDP (bddAbove_laplaceLlr_diff μ) hε b
  have hdp_cal := dpCusumStop_isSeqPureDP (bddAbove_laplaceLlr_diff μ) hε
    (calibratedThreshold (privacyFactor ε (2 * |μ|)) γ)
  have harl_b := dpCusum_arl_ge (measurable_laplaceLlr μ) (integrable_exp_laplaceLlr_zero μ)
    (integral_exp_laplaceLlr_zero μ).le hε hb
  have harl_cal := dpCusum_arl_calibrated_ge (measurable_laplaceLlr μ)
    (integrable_exp_laplaceLlr_zero μ) (integral_exp_laplaceLlr_zero μ).le hε hγ
  rw [hscale] at hdp_b hdp_cal
  rw [hsens, hscale'] at harl_b harl_cal
  exact ⟨hsens, integral_laplaceLlr_mu_pos hμ, hdp_b, hdp_cal, harl_b, harl_cal,
    wadd_dpCusumStop_eq (TauCeti.Probability.laplaceMeasure 0 1)
      (TauCeti.Probability.laplaceMeasure μ 1) (measurable_laplaceLlr μ) b (4 * |μ| / ε)⟩

/-- Concrete numerical non-vacuity witness for §5.1 Laplace shift (`\label{num:lap}`, L452):
at $\mu = 1/2$, $\epsilon = 2$, and target ARL $\gamma = 10$, we have $\Delta = 1$,
$h(2, 1) = 1$, noise scale $1$, pure $2$-DP, $\mathbf{E}_\infty[\tilde T(b_{10})] \ge 10$, and
positive KL divergence. -/
theorem laplace_dpCusum_half_two_witness :
    llrSensitivity (laplaceLlr (1 / 2)) = 1 ∧
      privacyFactor 2 (llrSensitivity (laplaceLlr (1 / 2))) = 1 ∧
      0 < ∫ x, laplaceLlr (1 / 2) x ∂(TauCeti.Probability.laplaceMeasure (1 / 2) 1) ∧
      IsSeqPureDP (dpNoiseLaw 1)
        (fun x ωₙ ↦ dpCusumStop (laplaceLlr (1 / 2)) (calibratedThreshold 1 10) (x, ωₙ)) 2 ∧
      ENNReal.ofReal 10 ≤
        arl (TauCeti.Probability.laplaceMeasure 0 1) (dpNoiseLaw 1)
          (fun x ωₙ ↦ dpCusumStop (laplaceLlr (1 / 2))
            (calibratedThreshold 1 10) (x, ωₙ)) ∧
      wadd (TauCeti.Probability.laplaceMeasure 0 1) (TauCeti.Probability.laplaceMeasure (1 / 2) 1)
          (dpNoiseLaw 1)
          (fun x ωₙ ↦ dpCusumStop (laplaceLlr (1 / 2)) (calibratedThreshold 1 10) (x, ωₙ)) =
        arl (TauCeti.Probability.laplaceMeasure (1 / 2) 1) (dpNoiseLaw 1)
          (fun x ωₙ ↦ dpCusumStop (laplaceLlr (1 / 2))
            (calibratedThreshold 1 10) (x, ωₙ)) := by
  have hwit := laplace_dpCusum_witness (μ := 1 / 2) (ε := 2) (b := calibratedThreshold 1 10)
    (γ := 10) (by norm_num) (by norm_num)
    (calibratedThreshold_gt_two zero_lt_one le_rfl (by norm_num)) (by norm_num)
  have h1 : 2 * |(1 / 2 : ℝ)| = 1 := by norm_num
  have h2 : 4 * |(1 / 2 : ℝ)| / 2 = 1 := by norm_num
  have h3 : privacyFactor 2 1 = 1 := by
    rw [privacyFactor_of_pos 2 one_pos]; norm_num
  rw [h1, h2, h3] at hwit
  exact ⟨hwit.1, by rw [hwit.1, h3], hwit.2.1, hwit.2.2.2.1, hwit.2.2.2.2.2.1,
    hwit.2.2.2.2.2.2⟩

end LaplaceSection

/-! ### Section 5.2: Gaussian $\delta$-DP-CUSUM domain witnesses -/

section GaussianWitnesses

/-- Joint domain witness for §5.2 Gaussian $\delta$-DP-CUSUM: for any
$\mu \ne 0$, $\delta \in (0, 1)$, $\epsilon > 0$, $b > 2$, and $\gamma > 1$, `(gaussianReal 0 1,
gaussianReal μ 1)` simultaneously satisfies the tail quantile upper bound, positive KL drift,
$\mu^2$-sub-Gaussianity under both laws, relaxed $(\epsilon, \delta)$-DP, ARL bounds, and the
WADD identity. -/
theorem gaussian_deltaDpCusum_witness {μ δ ε b γ : ℝ} (hμ : μ ≠ 0) (hδ : δ ∈ Set.Ioo 0 1)
    (hε : 0 < ε) (hb : 2 < b) (hγ : 1 < γ) :
    let A := tailQuantileLevel (gaussianReal 0 1) (gaussianReal μ 1) (gaussianLlr μ) δ
    A ≤ gaussianAdelta μ δ ∧
      0 < ∫ x, gaussianLlr μ x ∂(gaussianReal μ 1) ∧
      HasSubgaussianMGF (fun x ↦ gaussianLlr μ x - ∫ y, gaussianLlr μ y ∂(gaussianReal 0 1))
        ⟨μ ^ 2, sq_nonneg μ⟩ (gaussianReal 0 1) ∧
      HasSubgaussianMGF (fun x ↦ gaussianLlr μ x - ∫ y, gaussianLlr μ y ∂(gaussianReal μ 1))
        ⟨μ ^ 2, sq_nonneg μ⟩ (gaussianReal μ 1) ∧
      (∀ μ' μ'' : Measure ℝ, (μ' = gaussianReal 0 1 ∨ μ' = gaussianReal μ 1) →
        (μ'' = gaussianReal 0 1 ∨ μ'' = gaussianReal μ 1) →
        IsSeqApproxDP μ' μ'' (dpNoiseLaw (2 * A / ε))
          (fun x ωₙ ↦ dpCusumStop (gaussianLlr μ) b (x, ωₙ)) ε δ) ∧
      ENNReal.ofReal (Real.exp (privacyFactor ε A * b - 2) / (4 * (b + 1) ^ 2)) ≤
        arl (gaussianReal 0 1) (dpNoiseLaw (2 * A / ε))
          (fun x ωₙ ↦ dpCusumStop (gaussianLlr μ) b (x, ωₙ)) ∧
      ENNReal.ofReal γ ≤
        arl (gaussianReal 0 1) (dpNoiseLaw (2 * A / ε))
          (fun x ωₙ ↦ dpCusumStop (gaussianLlr μ)
            (calibratedThreshold (privacyFactor ε A) γ) (x, ωₙ)) ∧
      wadd (gaussianReal 0 1) (gaussianReal μ 1) (dpNoiseLaw (2 * A / ε))
          (fun x ωₙ ↦ dpCusumStop (gaussianLlr μ) b (x, ωₙ)) =
        arl (gaussianReal μ 1) (dpNoiseLaw (2 * A / ε))
          (fun x ωₙ ↦ dpCusumStop (gaussianLlr μ) b (x, ωₙ)) := by
  intro A
  exact ⟨tailQuantileLevel_gaussian_le hμ hδ, integral_gaussianLlr_mu_pos hμ,
    hasSubgaussianMGF_gaussianLlr_zero μ, hasSubgaussianMGF_gaussianLlr_mu μ,
    fun μ' μ'' hμ' hμ'' ↦ dpCusumStop_isSeqApproxDP (gaussianReal 0 1) (gaussianReal μ 1)
      (measurable_gaussianLlr μ) hε hδ.1 b hμ' hμ'',
    deltaDpCusum_arl_ge (gaussianReal μ 1) (measurable_gaussianLlr μ)
      (integrable_exp_gaussianLlr_zero μ) (integral_exp_gaussianLlr_zero μ).le hε hb,
    deltaDpCusum_arl_calibrated_ge (gaussianReal μ 1) (measurable_gaussianLlr μ)
      (integrable_exp_gaussianLlr_zero μ) (integral_exp_gaussianLlr_zero μ).le hε hγ,
    wadd_dpCusumStop_eq (gaussianReal 0 1) (gaussianReal μ 1)
      (measurable_gaussianLlr μ) b (2 * A / ε)⟩

/-- Chernoff tail bound for `stdNormUpperQuantile (1 / 40)` ($\delta = 0.1$):
$z_{0.025} \le 2.8$. -/
lemma stdNormUpperQuantile_quarter_tenth_le :
    stdNormUpperQuantile ((1 / 10 : ℝ) / 4) ≤ 14 / 5 := by
  have h1 : (0 : ℝ) < 1 - 1 / 40 := by norm_num
  have h2 : (1 - 1 / 40 : ℝ) < 1 := by norm_num
  rw [show ((1 / 10 : ℝ) / 4) = 1 / 40 by norm_num, stdNormUpperQuantile_def,
    Measure.quantile_le_iff _ h1 h2]
  have hsubg : HasSubgaussianMGF id 1 (gaussianReal 0 1) := by
    refine ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
    rw [mgf_id_gaussianReal]
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
    exact le_rfl
  have htail : (gaussianReal 0 1).real {x | (14 / 5 : ℝ) ≤ x} ≤ Real.exp (-(14 / 5) ^ 2 / 2) := by
    simpa only [NNReal.coe_one, mul_one, id_eq] using
      hsubg.measure_ge_le (ε := 14 / 5) (by norm_num)
  have hexp_ge : (40 : ℝ) ≤ Real.exp ((14 / 5 : ℝ) ^ 2 / 2) := by
    have hsum : (13 / 5 : ℝ) ≤ ∑ i ∈ Finset.range 4, (49 / 50 : ℝ) ^ i / (i ! : ℝ) := by
      simp [Finset.sum_range_succ]; norm_num
    have hexp1 : (13 / 5 : ℝ) ≤ Real.exp (49 / 50) :=
      hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    have hpow : (40 : ℝ) ≤ (Real.exp (49 / 50)) ^ (4 : ℕ) :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hexp1 4)
    rwa [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (49 / 50) = (14 / 5 : ℝ) ^ 2 / 2 by norm_num]
      at hpow
  have hexp_le : Real.exp (-(14 / 5 : ℝ) ^ 2 / 2) ≤ 1 / 40 := by
    rw [show -(14 / 5 : ℝ) ^ 2 / 2 = -((14 / 5 : ℝ) ^ 2 / 2) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by simpa only [one_div, inv_inv] using hexp_ge)
  have hIoi : (gaussianReal 0 1).real (Ioi (14 / 5)) ≤ 1 / 40 :=
    (measureReal_mono Ioi_subset_Ici_self).trans (htail.trans hexp_le)
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hIoi
  linarith

/-- Explicit numerical bound on `gaussianAdelta (1 / 10) (1 / 10)`: $A_{0.1} \le 0.57$. -/
theorem gaussianAdelta_tenth_tenth_le :
    gaussianAdelta (1 / 10) (1 / 10) ≤ 57 / 100 := by
  rw [gaussianAdelta_def, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  linarith [stdNormUpperQuantile_quarter_tenth_le]

/-- At the §5.2 benchmark parameters $\mu = 0.1$, $\delta = 0.1$, $\epsilon = 1.5$, both
`gaussianAdelta` and the exact `tailQuantileLevel` achieve
`privacyFactor = 1` (first-order asymptotic optimality). -/
theorem privacyFactor_gaussian_tenth_three_halves_eq_one :
    privacyFactor (3 / 2) (gaussianAdelta (1 / 10) (1 / 10)) = 1 ∧
      privacyFactor (3 / 2)
        (tailQuantileLevel (gaussianReal 0 1) (gaussianReal (1 / 10) 1)
          (gaussianLlr (1 / 10)) (1 / 10)) = 1 := by
  have hδ : (1 / 10 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hopt : 2 * gaussianAdelta (1 / 10) (1 / 10) ≤ 3 / 2 := by
    linarith [gaussianAdelta_tenth_tenth_le]
  exact ⟨(privacyFactor_gaussianAdelta_eq_one_iff (by norm_num) (1 / 10) hδ).mpr hopt,
    privacyFactor_tailQuantileLevel_gaussian_eq_one (by norm_num) (by norm_num) hδ hopt⟩

/-- Concrete numerical non-vacuity witness for §5.2 Gaussian $\delta$-DP-CUSUM
(`\label{num:normal}`, L485): at $\mu = 1/10$, $\delta = 1/10$, $\epsilon = 3/2$, and $\gamma = 10$,
the calibrated threshold satisfies `privacyFactor = 1`, relaxed $(3/2, 1/10)$-DP,
$\mathbf{E}_\infty[\tilde T] \ge 10$, $\mu^2$-sub-Gaussian LLR under both laws, and positive KL
divergence $1/200$. -/
theorem gaussian_deltaDpCusum_tenth_witness :
    let A := tailQuantileLevel (gaussianReal 0 1) (gaussianReal (1 / 10) 1)
      (gaussianLlr (1 / 10)) (1 / 10)
    A ≤ 57 / 100 ∧
      privacyFactor (3 / 2) A = 1 ∧
      ∫ x, gaussianLlr (1 / 10) x ∂(gaussianReal (1 / 10) 1) = 1 / 200 ∧
      HasSubgaussianMGF
        (fun x ↦ gaussianLlr (1 / 10) x -
          ∫ y, gaussianLlr (1 / 10) y ∂(gaussianReal 0 1))
        ⟨(1 / 10 : ℝ) ^ 2, sq_nonneg _⟩ (gaussianReal 0 1) ∧
      HasSubgaussianMGF
        (fun x ↦ gaussianLlr (1 / 10) x -
          ∫ y, gaussianLlr (1 / 10) y ∂(gaussianReal (1 / 10) 1))
        ⟨(1 / 10 : ℝ) ^ 2, sq_nonneg _⟩ (gaussianReal (1 / 10) 1) ∧
      IsSeqApproxDP (gaussianReal 0 1) (gaussianReal 0 1) (dpNoiseLaw (2 * A / (3 / 2)))
        (fun x ωₙ ↦ dpCusumStop (gaussianLlr (1 / 10)) (calibratedThreshold 1 10) (x, ωₙ))
        (3 / 2) (1 / 10) ∧
      ENNReal.ofReal 10 ≤
        arl (gaussianReal 0 1) (dpNoiseLaw (2 * A / (3 / 2)))
          (fun x ωₙ ↦ dpCusumStop (gaussianLlr (1 / 10))
            (calibratedThreshold 1 10) (x, ωₙ)) ∧
      wadd (gaussianReal 0 1) (gaussianReal (1 / 10) 1) (dpNoiseLaw (2 * A / (3 / 2)))
          (fun x ωₙ ↦
            dpCusumStop (gaussianLlr (1 / 10)) (calibratedThreshold 1 10) (x, ωₙ)) =
        arl (gaussianReal (1 / 10) 1) (dpNoiseLaw (2 * A / (3 / 2)))
          (fun x ωₙ ↦ dpCusumStop (gaussianLlr (1 / 10))
            (calibratedThreshold 1 10) (x, ωₙ)) := by
  intro A
  have hwit := gaussian_deltaDpCusum_witness (μ := 1 / 10) (δ := 1 / 10) (ε := 3 / 2)
    (b := calibratedThreshold 1 10) (γ := 10) (by norm_num) ⟨by norm_num, by norm_num⟩
    (by norm_num) (calibratedThreshold_gt_two zero_lt_one le_rfl (by norm_num)) (by norm_num)
  have hpf : privacyFactor (3 / 2) A = 1 :=
    privacyFactor_gaussian_tenth_three_halves_eq_one.2
  have hA : A ≤ 57 / 100 := hwit.1.trans gaussianAdelta_tenth_tenth_le
  have hI0 : ∫ x, gaussianLlr (1 / 10) x ∂(gaussianReal (1 / 10) 1) = 1 / 200 := by
    rw [integral_gaussianLlr_mu]; norm_num
  have harl := hwit.2.2.2.2.2.2.1
  rw [hpf] at harl
  exact ⟨hA, hpf, hI0, hwit.2.2.1, hwit.2.2.2.1,
    hwit.2.2.2.2.1 (gaussianReal 0 1) (gaussianReal 0 1) (Or.inl rfl) (Or.inl rfl),
    harl, hwit.2.2.2.2.2.2.2⟩

end GaussianWitnesses

end Papers.arxiv_2509_02768
