module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song, "A
   Framework for Covariate-Adjusted Bivariate Causal Discovery", arXiv:2502.10317 (v1),
   https://arxiv.org/abs/2502.10317. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2502_10317.Asymmetry

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Density

/-!
# Nonparametric Estimation and Split-and-Fit Conditional Entropy Consistency

Formalization under standard Lean axioms of nonparametric conditional density estimation,
split-and-fit conditional differential entropy and conditional asymmetry estimation, and asymptotic
consistency theory (including the von Mises expansion, an explicit joint-distribution
counterexample to the unweighted marginal sample-average claim under covariate dependence, the
repaired conditional-sample strong consistency theorem, and concrete probability-space non-vacuity
witnesses) for covariate-adjusted bivariate causal discovery. Grid evaluation and weighted LOESS
uncertainty quantification (Sections 5.3–5.4) live in `Papers.arxiv_2502_10317.GridLoess`.

## Main declarations

- `condKernelExpectation`, `condKernelExpectation_eq_integral_mul`,
  `abs_condKernelExpectation_sub_le_sq`, `abs_condKernelExpectation_sub_le_sq_of_hasDerivAt`,
  `localLogLinear`, `kcdeLoss`, `kcdeAtZero`, `kcdeLoss_intercept_sub_eq_sq`,
  `isMinOn_kcdeLoss_intercept_iff`, `kcdeAtZero_intercept_minimizer_eq_nadarayaWatson`:
  conditional kernel expectation, $O(b^2)$ second-order bias bound, local log-linear model,
  kernel-weighted regression loss, and Nadaraya–Watson solution in the local-constant slice.
- `splitCondEntropy1`, `splitCondEntropy2`, `crossFittedCondEntropy`,
  `crossFittedCondEntropy_eq_neg_inv_two_mul_sum`, `crossFittedCondAsymmetry`:
  two-fold split-and-fit conditional entropy and pointwise conditional asymmetry estimators.
- `IsSmoothCondDensityAt`, `IsSymmetricLipKernelPair`, `tentKernel`,
  `isSymmetricLipKernelPair_tentKernel`, `IsAdmissibleBandwidthPair`,
  `isAdmissibleBandwidthPair_inv_rpow_four`, `isAdmissibleBandwidthPair_inv_rpow_five`,
  `IsBoundedCondDensityOn`, `HasFiniteLogSqCondMoment`,
  `hasFiniteLogSqCondMoment_of_isBoundedCondDensityOn`:
  regularity predicates for conditional densities, kernels, and bandwidths with concrete witnesses.
- `crossFittedCondEntropy_sub_condDiffEntropy_eq_vonMises`, `abs_integral_mul_log_sub_le_div`,
  `abs_integral_mul_log_sub_le_of_sup`:
  von Mises expansion and quantitative Lipschitz plug-in remainder bounds on $[m_0, \infty)$.
- `errataCondDensity`, `isCondDensityOn_errataCondDensity`,
  `integral_errataCondDensity_marginal_eq_uniform`, `contDiffAt_uniformCondDensity_of_mem_Ioo`,
  `isSmoothCondDensityAt_errataCondDensity`, `isBoundedCondDensityOn_errataCondDensity`,
  `hasFiniteLogSqCondMoment_errataCondDensity`, `errataJointDensity`,
  `errataJointDensity_eq_mul_uniformCondDensity`, `integrable_errataJointDensity`,
  `integral_errataJointDensity_eq_one`, `map_fst_withDensity_errataJointDensity`,
  `map_snd_withDensity_errataJointDensity`, `errata_unweighted_limit_sub_condDiffEntropy_ge`,
  `errata_unweighted_limit_gt_condDiffEntropy`, `errata_unweighted_limit_ne_condDiffEntropy`,
  `errata_tendsto_crossFittedCondEntropy_marginal_ne`,
  `errata_tendsto_crossFittedCondEntropy_marginal_ne_of_unif`,
  `exists_joint_sample_errata_counterexample`:
  smooth joint probability density on $[0, 1]^2$ with uniform marginals satisfying all standing
  regularity assumptions at interior points $z \in (0, 1)$, together with an explicit i.i.d.
  joint-sample probability space on which the unweighted marginal sample average in Equation (7)
  converges almost surely at $z = 3 / 4$ to the marginal cross-entropy
  $-\int_0^1 \log f(x \mid 3 / 4)\,\mathrm{d}x \ne H(X \mid Z = 3 / 4)$ for every pair of
  uniformly consistent split conditional density estimators.
- `tendsto_crossFittedCondEntropy_true_ae`, `tendsto_crossFittedCondEntropy_ae`,
  `tendsto_crossFittedCondAsymmetry_ae`, `exists_conditional_sample_consistency_witness`:
  repaired strong consistency under conditional sampling $X_k \sim f_X(\cdot \mid \mathbf{z})$ and
  a concrete probability-space non-vacuity witness at the interior point $z = 3 / 4$.

## Source correspondence

- `01_manuscript.tex`, Section 5:
  Subsection 5.1 (`\label{subsec:kcde}`, lines 230–243);
  Subsection 5.2 (`\label{subsec:consistent_estim}`, lines 244–265).
- `01_manuscript.tex`, Appendix A (`\label{app:app2}`,
  `\label{assum2}`–`\label{assum6}`, lines 515–565).

## Formalization Notes

- In `01_manuscript.tex` (`arXiv:2502.10317v1`), Section 5.2,
  Equation (7) (`\label{eq:cef_estim}`, lines 248–258), Theorem 1
  (`\label{thm:cef_estim_consistency}`, lines 261–263), and Appendix A (lines 554–564), the
  split-and-fit estimator $\hat{H}(X \mid \mathbf{Z} = \mathbf{z})$ averages
  $-\ln \hat{f}_k(X_i \mid \mathbf{z})$ with uniform weights $1 / (n / 2)$ over all sample
  indices $i \in \mathcal{D}_1, \mathcal{D}_2$ drawn from the joint distribution of
  $(X, \mathbf{Z})$ (so $X_i \sim f_X$ marginally), without localizing or conditioning the
  evaluation sample on $\mathbf{Z}_i = \mathbf{z}$. Under marginal sampling $X_i \sim f_X$, the
  sample average converges almost surely to the marginal cross-entropy
  $-\int f_X(x) \log f(x \mid \mathbf{z})\,\mathrm{d}x$ rather than
  $H(X \mid \mathbf{z}) = -\int f(x \mid \mathbf{z}) \log f(x \mid \mathbf{z})\,\mathrm{d}x$
  whenever $X$ and $\mathbf{Z}$ are dependent (`errataCondDensity`, `errataJointDensity`,
  `errata_unweighted_limit_ne_condDiffEntropy`,
  `errata_tendsto_crossFittedCondEntropy_marginal_ne`,
  `errata_tendsto_crossFittedCondEntropy_marginal_ne_of_unif`,
  `exists_joint_sample_errata_counterexample`).
- Repaired strong consistency holds under conditional evaluation sampling
  $X_k \sim f(\cdot \mid \mathbf{z})$ (`tendsto_crossFittedCondEntropy_true_ae`,
  `tendsto_crossFittedCondEntropy_ae`, `exists_conditional_sample_consistency_witness`). Whereas
  this module isolates the functional plug-in step via explicit uniform consistency hypotheses,
  `Papers.arxiv_2502_10317.KcdeConsistency` and `Papers.arxiv_2502_10317.CrossFitBridge`
  derive end-to-end almost-sure strong consistency directly for the two-split Nadaraya–Watson
  kernel conditional density estimator `nwCondDensity`
  (`tendsto_crossFittedCondEntropy_nwCondDensity_ae`,
  `tendsto_crossFittedCondAsymmetry_nwCondDensity_ae`, `exists_end_to_end_nw_witness`) together
  with the end-to-end marginal-sampling counterexample
  `errata_tendsto_crossFittedCondEntropy_nwCondDensity_marginal_ne`.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace Papers.arxiv_2502_10317
/-! ### Kernel Estimation of Conditional Densities and Local Log-Linear Loss -/
/-- Population conditional expectation $\int_{\mathbb{R}} K_b(y - x) f(y \mid
\mathbf{z})\,\mathrm{d}y$ of $K_b(y - x)$ under $f(\cdot \mid \mathbf{z})$. -/
def condKernelExpectation {Z : Type*} (K : ℝ → ℝ) (b : ℝ) (f : ℝ → Z → ℝ) (x : ℝ) (z : Z) : ℝ :=
  ∫ y, scaledKernel K b (y - x) * f y z
theorem condKernelExpectation_def {Z : Type*} (K : ℝ → ℝ) (b : ℝ) (f : ℝ → Z → ℝ) (x : ℝ) (z : Z) :
    condKernelExpectation K b f x z = ∫ y, scaledKernel K b (y - x) * f y z := rfl
@[simp, grind =] theorem condKernelExpectation_apply {Z : Type*} (K : ℝ → ℝ) (b : ℝ) (f : ℝ → Z → ℝ)
    (x : ℝ) (z : Z) : condKernelExpectation K b f x z = ∫ y, scaledKernel K b (y - x) * f y z := rfl
/-- Change-of-variables representation of `condKernelExpectation` for symmetric $K$ and $b > 0$:
$\int K_b(y - x) f(y \mid \mathbf{z})\,\mathrm{d}y = \int K(u) f(x - b u \mid
\mathbf{z})\,\mathrm{d}u$. -/
theorem condKernelExpectation_eq_integral_mul {Z : Type*} {K : ℝ → ℝ} (hsym : ∀ u, K (-u) = K u) {b
    : ℝ} (hb : 0 < b) (f : ℝ → Z → ℝ) (x : ℝ) (z : Z) : condKernelExpectation K b f x z = ∫ u, K u *
    f (x - b * u) z := by
  rw [condKernelExpectation_def]
  have h1 : (fun y ↦ scaledKernel K b (y - x) * f y z) = fun y ↦ b⁻¹ * (K ((x - y) / b) * f y z) :=
      by
    ext y; rw [scaledKernel_apply, ← neg_sub x y, neg_div, hsym, mul_assoc]
  have h2 : ∫ y, K ((x - y) / b) * f y z = ∫ v, K (v / b) * f (x - v) z := by
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun y ↦ K ((x - y) / b) * f y z) volume x).symm
  have h3 : (fun v ↦ K (v / b) * f (x - v) z) = fun v ↦ (fun u ↦ K u * f (x - b * u) z) (v / b) :=
    funext fun v ↦ by dsimp only; rw [mul_div_cancel₀ _ hb.ne']
  rw [h1, integral_const_mul, h2, h3,
    Measure.integral_comp_div (fun u ↦ K u * f (x - b * u) z) b, abs_of_pos hb,
    smul_eq_mul, inv_mul_cancel_left₀ hb.ne']
/-- **Second-order kernel conditional expectation $O(b^2)$ bias bound**: for a symmetric
second-order kernel $K$ and a conditional density $f(\cdot \mid \mathbf{z})$ satisfying $|f(x - u
\mid \mathbf{z}) - f(x \mid \mathbf{z}) + u d| \le \frac{1}{2} M_2 u^2$, $\bigl|\int K_b(y - x) f(y
\mid \mathbf{z})\,\mathrm{d}y - f(x \mid \mathbf{z})\bigr| \le \frac{1}{2} M_2 b^2 \int u^2
|K(u)|\,\mathrm{d}u$ for every $b > 0$. -/
theorem abs_condKernelExpectation_sub_le_sq {Z : Type*} {K : ℝ → ℝ} (hK : IsSecondOrderKernel K)
    (hsym : ∀ u, K (-u) = K u) (hK2_abs : Integrable (fun u ↦ u ^ 2 * |K u|) volume) {f : ℝ → Z → ℝ}
    {x : ℝ} {z : Z} (hf_meas : Measurable (fun y ↦ f y z)) {d M₂ : ℝ} (htaylor : ∀ u, |f (x - u) z -
    f x z + u * d| ≤ (1 / 2 : ℝ) * M₂ * u ^ 2) {b : ℝ} (hb : 0 < b) : |condKernelExpectation K b f x
    z - f x z| ≤ (1 / 2 : ℝ) * M₂ * b ^ 2 * ∫ u, u ^ 2 * |K u| := by
  rw [condKernelExpectation_eq_integral_mul hsym hb f x z]
  have hpt : ∀ u : ℝ, ‖K u * (f (x - b * u) z - f x z + b * u * d)‖ ≤
      (1 / 2 : ℝ) * M₂ * b ^ 2 * (u ^ 2 * |K u|) := fun u ↦ by
    calc ‖K u * (f (x - b * u) z - f x z + b * u * d)‖
        = |K u| * |f (x - b * u) z - f x z + (b * u) * d| := by
          rw [Real.norm_eq_abs, abs_mul, mul_assoc]
      _ ≤ |K u| * ((1 / 2 : ℝ) * M₂ * (b * u) ^ 2) :=
          mul_le_mul_of_nonneg_left (htaylor (b * u)) (abs_nonneg _)
      _ = (1 / 2 : ℝ) * M₂ * b ^ 2 * (u ^ 2 * |K u|) := by ring
  have hrem_int : Integrable (fun u ↦ K u * (f (x - b * u) z - f x z + b * u * d)) volume :=
    (hK2_abs.const_mul ((1 / 2 : ℝ) * M₂ * b ^ 2)).mono' (hK.integrable.1.mul
        (((hf_meas.comp (measurable_const.sub (measurable_const.mul measurable_id))).sub
          measurable_const).add
            ((measurable_const.mul measurable_id).mul measurable_const)).aestronglyMeasurable)
      (ae_of_all _ hpt)
  have hfx_int : Integrable (fun u ↦ K u * f x z) volume := hK.integrable.mul_const (f x z)
  have hlin_int : Integrable (fun u ↦ b * d * (u * K u)) volume :=
    hK.integrable_id_mul.const_mul (b * d)
  have hprod_int : Integrable (fun u ↦ K u * f (x - b * u) z) volume := by
    have heq : (fun u ↦ K u * f (x - b * u) z) = fun u ↦
        (K u * (f (x - b * u) z - f x z + b * u * d) + K u * f x z) - b * d * (u * K u) :=
      funext fun u ↦ by ring
    exact heq ▸ (hrem_int.add hfx_int).sub hlin_int
  have hid : (∫ u, K u * f (x - b * u) z) - f x z = ∫ u, K u * (f (x - b * u) z - f x z + b * u * d)
      := by
    have heq : (fun u ↦ K u * (f (x - b * u) z - f x z + b * u * d)) =
        fun u ↦ (K u * f (x - b * u) z - K u * f x z) + b * d * (u * K u) :=
      funext fun u ↦ by ring
    have hsub_int : Integrable (fun u ↦ K u * f (x - b * u) z - K u * f x z) volume :=
      hprod_int.sub hfx_int
    rw [heq, integral_add hsub_int hlin_int, integral_sub hprod_int hfx_int,
      integral_mul_const, hK.integral_eq_one, one_mul, integral_const_mul,
      hK.integral_id_mul_eq_zero, mul_zero, add_zero]
  rw [hid, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono hrem_int.norm (hK2_abs.const_mul ((1 / 2 : ℝ) * M₂ * b ^ 2)) hpt).trans_eq
      (integral_const_mul _ _)
/-- **Differentiable Lipschitz-derivative $O(b^2)$ bias bound** for `condKernelExpectation`. -/
theorem abs_condKernelExpectation_sub_le_sq_of_hasDerivAt {Z : Type*} {K : ℝ → ℝ} (hK :
    IsSecondOrderKernel K) (hsym : ∀ u, K (-u) = K u) (hK2_abs : Integrable (fun u ↦ u ^ 2 * |K u|)
    volume) {f : ℝ → Z → ℝ} {f' : ℝ → ℝ} {x L : ℝ} {z : Z} (hf : ∀ y, HasDerivAt (fun t ↦ f t z) (f'
    y) y) (hf' : ∀ y, |f' y - f' x| ≤ L * |y - x|) {b : ℝ} (hb : 0 < b) : |condKernelExpectation K b
    f x z - f x z| ≤ L * b ^ 2 * ∫ u, u ^ 2 * |K u| := by
  rw [condKernelExpectation_eq_integral_mul hsym hb f x z]
  have h1 : ∀ y, |f' y - f' x| ≤ L * |y - x| ^ (1 : ℝ) := fun y ↦ by
    simpa only [Real.rpow_one] using hf' y
  have h2 : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
  have hrew : (fun u : ℝ ↦ |u| ^ ((1 : ℝ) + 1) * |K u|) = fun u ↦ u ^ 2 * |K u| := by
    ext u; rw [h2, Real.rpow_natCast, sq_abs]
  have hbound := abs_integral_mul_sub_le_of_hasDerivAt_holder hK hf zero_le_one h1
    (hrew.symm ▸ hK2_abs) hb
  have hb2 : b ^ ((1 : ℝ) + 1) = b ^ 2 := by rw [h2, Real.rpow_natCast]
  simpa only [hrew, hb2] using hbound
/-- Local log-linear regression model $A(\mathbf{u}, \theta) = \exp(\theta_0 + \langle \theta_1,
\mathbf{u} \rangle)$ with intercept $\theta_0 \in \mathbb{R}$ and slope vector $\theta_1 \in E$. -/
def localLogLinear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ₀ : ℝ) (θ₁ : E) (u :
    E) : ℝ := exp (θ₀ + ⟪θ₁, u⟫)
theorem localLogLinear_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ₀ : ℝ) (θ₁ :
    E) (u : E) : localLogLinear θ₀ θ₁ u = exp (θ₀ + ⟪θ₁, u⟫) := rfl
@[simp, grind =] theorem localLogLinear_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace
    ℝ E] (θ₀ : ℝ) (θ₁ : E) (u : E) : localLogLinear θ₀ θ₁ u = exp (θ₀ + ⟪θ₁, u⟫) := rfl
theorem localLogLinear_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ₀ : ℝ) (θ₁ :
    E) (u : E) : 0 < localLogLinear θ₀ θ₁ u := exp_pos _
theorem localLogLinear_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ₀ : ℝ) (θ₁
    : E) : localLogLinear θ₀ θ₁ 0 = exp θ₀ := by
  rw [localLogLinear_def, inner_zero_right, add_zero]
theorem localLogLinear_zero_slope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ₀ :
    ℝ) (u : E) : localLogLinear θ₀ (0 : E) u = exp θ₀ := by
  rw [localLogLinear_def, inner_zero_left, add_zero]
theorem log_localLogLinear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ₀ : ℝ) (θ₁ :
    E) (u : E) : log (localLogLinear θ₀ θ₁ u) = θ₀ + ⟪θ₁, u⟫ := log_exp _
/-- Kernel-weighted local log-linear regression loss function $R(\theta; \mathbf{z}, x; b, h) =
\sum_{i} \{K_b(X_i - x) - A(\mathbf{Z}_i - \mathbf{z}, \theta)\}^2 W_h(\mathbf{Z}_i - \mathbf{z})$
with $W_h(\mathbf{u}) = h^{-1} W(h^{-1} \mathbf{u})$. -/
def kcdeLoss {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : ℝ → ℝ) (W
    : E → ℝ) (b h : ℝ) (X : ι → ℝ) (Z : ι → E) (z : E) (x : ℝ) (θ₀ : ℝ) (θ₁ : E) : ℝ :=
  ∑ i : ι, (scaledKernel K b (X i - x) - localLogLinear θ₀ θ₁ (Z i - z)) ^ 2 *
    (h⁻¹ * W (h⁻¹ • (Z i - z)))
theorem kcdeLoss_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : ℝ
    → ℝ) (W : E → ℝ) (b h : ℝ) (X : ι → ℝ) (Z : ι → E) (z : E) (x : ℝ) (θ₀ : ℝ) (θ₁ : E) : kcdeLoss
    K W b h X Z z x θ₀ θ₁ = ∑ i : ι, (scaledKernel K b (X i - x) - localLogLinear θ₀ θ₁ (Z i - z)) ^
    2 * (h⁻¹ * W (h⁻¹ • (Z i - z))) := rfl
@[simp, grind =] theorem kcdeLoss_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ℝ → ℝ) (W : E → ℝ) (b h : ℝ) (X : ι → ℝ) (Z : ι → E) (z : E) (x :
    ℝ) (θ₀ : ℝ) (θ₁ : E) : kcdeLoss K W b h X Z z x θ₀ θ₁ = ∑ i : ι, (scaledKernel K b (X i - x) -
    localLogLinear θ₀ θ₁ (Z i - z)) ^ 2 * (h⁻¹ * W (h⁻¹ • (Z i - z))) := rfl
theorem kcdeLoss_nonneg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K
    : ℝ → ℝ) {W : E → ℝ} (hW : ∀ u, 0 ≤ W u) (b : ℝ) {h : ℝ} (hh : 0 < h) (X : ι → ℝ) (Z : ι → E) (z
    : E) (x : ℝ) (θ₀ : ℝ) (θ₁ : E) : 0 ≤ kcdeLoss K W b h X Z z x θ₀ θ₁ :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hh.le) (hW _))
/-- Kernel conditional density estimator $\hat{f}(x \mid \mathbf{z}) := A(0,
\hat{\theta}_{x\mathbf{z}}) = \exp(\hat{\theta}_0)$. -/
def kcdeAtZero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ₀ : ℝ) (θ₁ : E) : ℝ :=
    localLogLinear θ₀ θ₁ 0
theorem kcdeAtZero_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ₀ : ℝ) (θ₁ : E)
    : kcdeAtZero θ₀ θ₁ = localLogLinear θ₀ θ₁ 0 := rfl
@[simp, grind =] theorem kcdeAtZero_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ₀ : ℝ) (θ₁ : E) : kcdeAtZero θ₀ θ₁ = localLogLinear θ₀ θ₁ 0 := rfl
theorem kcdeAtZero_eq_exp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ₀ : ℝ) (θ₁ :
    E) : kcdeAtZero θ₀ θ₁ = exp θ₀ := localLogLinear_zero θ₀ θ₁
theorem kcdeAtZero_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ₀ : ℝ) (θ₁ : E)
    : 0 < kcdeAtZero θ₀ θ₁ := localLogLinear_pos θ₀ θ₁ 0
/-- Exact quadratic completion of the square for the local-constant slice ($\theta_1 = 0$) of
`kcdeLoss` around the Nadaraya–Watson kernel regression ratio. -/
theorem kcdeLoss_intercept_sub_eq_sq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ℝ → ℝ) (W : E → ℝ) (b h : ℝ) (X : ι → ℝ) (Z : ι → E) (z : E) (x :
    ℝ) (θ₀ θ_hat : ℝ) (hSW : ∑ i : ι, h⁻¹ * W (h⁻¹ • (Z i - z)) ≠ 0) (hNW : exp θ_hat = (∑ i : ι,
    scaledKernel K b (X i - x) * (h⁻¹ * W (h⁻¹ • (Z i - z)))) / (∑ i : ι, h⁻¹ * W (h⁻¹ • (Z i -
    z)))) : kcdeLoss K W b h X Z z x θ₀ (0 : E) - kcdeLoss K W b h X Z z x θ_hat (0 : E) = (∑ i : ι,
    h⁻¹ * W (h⁻¹ • (Z i - z))) * (exp θ₀ - exp θ_hat) ^ 2 := by
  simp only [kcdeLoss_def, localLogLinear_zero_slope]
  set w : ι → ℝ := fun i ↦ h⁻¹ * W (h⁻¹ • (Z i - z))
  set Y : ι → ℝ := fun i ↦ scaledKernel K b (X i - x)
  have hprod : ∑ i : ι, Y i * w i = exp θ_hat * ∑ i : ι, w i := by rw [hNW, div_mul_cancel₀ _ hSW]
  have hsum : (∑ i : ι, (Y i - exp θ₀) ^ 2 * w i) - (∑ i : ι, (Y i - exp θ_hat) ^ 2 * w i) = ((exp
      θ₀) ^ 2 - (exp θ_hat) ^ 2) * (∑ i : ι, w i) - 2 * (exp θ₀ - exp θ_hat) * (∑ i : ι, Y i * w i)
      := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, hprod]; ring
/-- In the local-constant slice ($\theta_1 = 0$) with positive total covariate weight and positive
weighted kernel response, an intercept $\hat{\theta}_0$ globally minimizes `kcdeLoss` if and only if
$\exp(\hat{\theta}_0)$ equals the Nadaraya–Watson kernel regression estimator. -/
theorem isMinOn_kcdeLoss_intercept_iff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ℝ → ℝ) (W : E → ℝ) (b h : ℝ) (X : ι → ℝ) (Z : ι → E) (z : E) (x :
    ℝ) (θ_hat : ℝ) (hSW : 0 < ∑ i : ι, h⁻¹ * W (h⁻¹ • (Z i - z))) (hSKW : 0 < ∑ i : ι, scaledKernel
    K b (X i - x) * (h⁻¹ * W (h⁻¹ • (Z i - z)))) : (∀ θ₀ : ℝ, kcdeLoss K W b h X Z z x θ_hat (0 : E)
    ≤ kcdeLoss K W b h X Z z x θ₀ (0 : E)) ↔ exp θ_hat = (∑ i : ι, scaledKernel K b (X i - x) * (h⁻¹
    * W (h⁻¹ • (Z i - z)))) / (∑ i : ι, h⁻¹ * W (h⁻¹ • (Z i - z))) := by
  set S_W : ℝ := ∑ i : ι, h⁻¹ * W (h⁻¹ • (Z i - z))
  set S_KW : ℝ := ∑ i : ι, scaledKernel K b (X i - x) * (h⁻¹ * W (h⁻¹ • (Z i - z)))
  set θ_star : ℝ := log (S_KW / S_W)
  have hstar : exp θ_star = S_KW / S_W := exp_log (div_pos hSKW hSW)
  constructor
  · intro hmin
    have hle := hmin θ_star
    have hdiff := kcdeLoss_intercept_sub_eq_sq K W b h X Z z x θ_hat θ_star hSW.ne' hstar
    have hsq_nonpos : S_W * (exp θ_hat - exp θ_star) ^ 2 ≤ 0 := by linarith
    have hsq_zero : (exp θ_hat - exp θ_star) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos hSW) (sq_nonneg _)
    rw [← hstar, sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)]
  · intro hNW θ₀
    have hdiff := kcdeLoss_intercept_sub_eq_sq K W b h X Z z x θ₀ θ_hat hSW.ne' hNW
    have hnn : 0 ≤ S_W * (exp θ₀ - exp θ_hat) ^ 2 := mul_nonneg hSW.le (sq_nonneg _); linarith
/-- Evaluating `kcdeAtZero` at the unique local-constant minimizer recovers the Nadaraya–Watson
conditional density ratio. -/
theorem kcdeAtZero_intercept_minimizer_eq_nadarayaWatson {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : ℝ → ℝ) (W : E → ℝ) (b h : ℝ) (X : ι → ℝ) (Z
    : ι → E) (z : E) (x : ℝ) (hSW : 0 < ∑ i : ι, h⁻¹ * W (h⁻¹ • (Z i - z))) (hSKW : 0 < ∑ i : ι,
    scaledKernel K b (X i - x) * (h⁻¹ * W (h⁻¹ • (Z i - z)))) : let θ_hat := log ((∑ i : ι,
    scaledKernel K b (X i - x) * (h⁻¹ * W (h⁻¹ • (Z i - z)))) / (∑ i : ι, h⁻¹ * W (h⁻¹ • (Z i -
    z)))); kcdeAtZero θ_hat (0 : E) = (∑ i : ι, scaledKernel K b (X i - x) * (h⁻¹ * W (h⁻¹ • (Z i -
    z)))) / (∑ i : ι, h⁻¹ * W (h⁻¹ • (Z i - z))) := by
  intro θ_hat; rw [kcdeAtZero_eq_exp, exp_log (div_pos hSKW hSW)]
/-! ### Split-and-Fit Estimation of the Conditional Entropy and Asymmetry Functions -/
/-- First split-and-fit conditional entropy estimator $\hat{H}_1(X \mid \mathbf{Z} = \mathbf{z}) =
-m^{-1} \sum_{i=0}^{m-1} \ln \hat{f}_2(X_i \mid \mathbf{z})$. -/
def splitCondEntropy1 {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₂ : ℝ → Z → ℝ) (z : Z) : ℝ :=
  -(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, log (f_hat₂ (X i) z)
theorem splitCondEntropy1_def {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₂ : ℝ → Z → ℝ) (z : Z) :
    splitCondEntropy1 m X f_hat₂ z = -(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, log (f_hat₂ (X i) z) := rfl
@[simp, grind =] theorem splitCondEntropy1_apply {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₂ : ℝ → Z →
    ℝ) (z : Z) : splitCondEntropy1 m X f_hat₂ z = -(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, log (f_hat₂ (X
    i) z) := rfl
/-- Second split-and-fit conditional entropy estimator $\hat{H}_2(X \mid \mathbf{Z} = \mathbf{z}) =
-m^{-1} \sum_{i=0}^{m-1} \ln \hat{f}_1(X_{m+i} \mid \mathbf{z})$. -/
def splitCondEntropy2 {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₁ : ℝ → Z → ℝ) (z : Z) : ℝ :=
  -(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, log (f_hat₁ (X (m + i)) z)
theorem splitCondEntropy2_def {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₁ : ℝ → Z → ℝ) (z : Z) :
    splitCondEntropy2 m X f_hat₁ z = -(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, log (f_hat₁ (X (m + i)) z)
    := rfl
@[simp, grind =] theorem splitCondEntropy2_apply {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₁ : ℝ → Z →
    ℝ) (z : Z) : splitCondEntropy2 m X f_hat₁ z = -(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, log (f_hat₁ (X
    (m + i)) z) := rfl
/-- Cross-fitted conditional differential entropy estimator $\hat{H}(X \mid \mathbf{Z} = \mathbf{z})
= \frac{1}{2}(\hat{H}_1(X \mid \mathbf{Z} = \mathbf{z}) + \hat{H}_2(X \mid \mathbf{Z} =
\mathbf{z}))$. -/
def crossFittedCondEntropy {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₁ f_hat₂ : ℝ → Z → ℝ) (z : Z) : ℝ
    :=
  2⁻¹ * (splitCondEntropy1 m X f_hat₂ z + splitCondEntropy2 m X f_hat₁ z)
theorem crossFittedCondEntropy_def {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₁ f_hat₂ : ℝ → Z → ℝ) (z :
    Z) : crossFittedCondEntropy m X f_hat₁ f_hat₂ z = 2⁻¹ * (splitCondEntropy1 m X f_hat₂ z +
    splitCondEntropy2 m X f_hat₁ z) := rfl
@[simp, grind =] theorem crossFittedCondEntropy_apply {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₁ f_hat₂
    : ℝ → Z → ℝ) (z : Z) : crossFittedCondEntropy m X f_hat₁ f_hat₂ z = 2⁻¹ * (splitCondEntropy1 m X
    f_hat₂ z + splitCondEntropy2 m X f_hat₁ z) := rfl
/-- Combined sample-sum representation of `crossFittedCondEntropy` for sample size $n = 2m$. -/
theorem crossFittedCondEntropy_eq_neg_inv_two_mul_sum {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₁ f_hat₂
    : ℝ → Z → ℝ) (z : Z) : crossFittedCondEntropy m X f_hat₁ f_hat₂ z = -((2 * (m : ℝ))⁻¹) * ((∑ i ∈
    Finset.range m, log (f_hat₂ (X i) z)) + ∑ i ∈ Finset.range m, log (f_hat₁ (X (m + i)) z)) := by
  rw [crossFittedCondEntropy_def, splitCondEntropy1_def, splitCondEntropy2_def, mul_inv]; ring
/-- Full-sample sum representation of `crossFittedCondEntropy` when $\hat{f}_1 = \hat{f}_2 = f$. -/
theorem crossFittedCondEntropy_same_eq_sum_range_two_mul {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f : ℝ → Z
    → ℝ) (z : Z) : crossFittedCondEntropy m X f f z = -((2 * (m : ℝ))⁻¹) * ∑ i ∈ Finset.range (2 *
    m), log (f (X i) z) := by
  rw [crossFittedCondEntropy_eq_neg_inv_two_mul_sum, two_mul m,
    Finset.sum_range_add (fun i ↦ log (f (X i) z)) m m]
/-- Cross-fitted pointwise conditional entropy asymmetry estimator $\hat{C}_{X \rightarrow Y \mid
\mathbf{Z} = \mathbf{z}} = \hat{H}(X \mid \mathbf{Z} = \mathbf{z}) - \hat{H}(Y \mid \mathbf{Z} =
\mathbf{z})$. -/
def crossFittedCondAsymmetry {Z : Type*} (m : ℕ) (X Y : ℕ → ℝ) (f_X₁ f_X₂ f_Y₁ f_Y₂ : ℝ → Z → ℝ) (z
    : Z) : ℝ :=
  crossFittedCondEntropy m X f_X₁ f_X₂ z - crossFittedCondEntropy m Y f_Y₁ f_Y₂ z
theorem crossFittedCondAsymmetry_def {Z : Type*} (m : ℕ) (X Y : ℕ → ℝ) (f_X₁ f_X₂ f_Y₁ f_Y₂ : ℝ → Z
    → ℝ) (z : Z) : crossFittedCondAsymmetry m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z = crossFittedCondEntropy m X
    f_X₁ f_X₂ z - crossFittedCondEntropy m Y f_Y₁ f_Y₂ z := rfl
@[simp, grind =] theorem crossFittedCondAsymmetry_apply {Z : Type*} (m : ℕ) (X Y : ℕ → ℝ) (f_X₁ f_X₂
    f_Y₁ f_Y₂ : ℝ → Z → ℝ) (z : Z) : crossFittedCondAsymmetry m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z =
    crossFittedCondEntropy m X f_X₁ f_X₂ z - crossFittedCondEntropy m Y f_Y₁ f_Y₂ z := rfl
/-! ### Asymptotic Regularity Assumptions and Concrete Non-Vacuity Witnesses -/
/-- Joint covariate-smoothness predicate for the marginal density $f_{\mathbf{Z}}$ and conditional
densities $f_X(x \mid \mathbf{z}), f_Y(y \mid \mathbf{z})$ at $\mathbf{z} \in E$. -/
def IsSmoothCondDensityAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f_Z : E → ℝ) (f_X
    f_Y : ℝ → E → ℝ) (X_supp Y_supp : E → Set ℝ) (z : E) : Prop :=
  0 < f_Z z ∧ (∀ x ∈ X_supp z, 0 < f_X x z ∧ ContDiffAt ℝ 2 (fun w ↦ f_X x w) z) ∧
    (∀ y ∈ Y_supp z, 0 < f_Y y z ∧ ContDiffAt ℝ 2 (fun w ↦ f_Y y w) z)
theorem isSmoothCondDensityAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f_Z : E → ℝ)
    (f_X f_Y : ℝ → E → ℝ) (X_supp Y_supp : E → Set ℝ) (z : E) : IsSmoothCondDensityAt f_Z f_X f_Y
    X_supp Y_supp z ↔ 0 < f_Z z ∧ (∀ x ∈ X_supp z, 0 < f_X x z ∧ ContDiffAt ℝ 2 (fun w ↦ f_X x w) z)
    ∧ (∀ y ∈ Y_supp z, 0 < f_Y y z ∧ ContDiffAt ℝ 2 (fun w ↦ f_Y y w) z) := Iff.rfl
@[simp, grind =] theorem isSmoothCondDensityAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ
    E] {f_Z : E → ℝ} {f_X f_Y : ℝ → E → ℝ} {X_supp Y_supp : E → Set ℝ} {z : E} :
    IsSmoothCondDensityAt f_Z f_X f_Y X_supp Y_supp z ↔ 0 < f_Z z ∧ (∀ x ∈ X_supp z, 0 < f_X x z ∧
    ContDiffAt ℝ 2 (fun w ↦ f_X x w) z) ∧ (∀ y ∈ Y_supp z, 0 < f_Y y z ∧ ContDiffAt ℝ 2 (fun w ↦ f_Y
    y w) z) := Iff.rfl
theorem IsSmoothCondDensityAt.continuousAt_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f_Z : E → ℝ} {f_X f_Y : ℝ → E → ℝ} {X_supp Y_supp : E → Set ℝ} {z : E} (h :
    IsSmoothCondDensityAt f_Z f_X f_Y X_supp Y_supp z) {x : ℝ} (hx : x ∈ X_supp z) : ContinuousAt
    (fun w ↦ f_X x w) z := (h.2.1 x hx).2.continuousAt
/-- Regularity predicate for the kernel pair $(K, W)$: $K : \mathbb{R} \to \mathbb{R}$ and $W : E
\to \mathbb{R}$ are symmetric, compactly supported probability density functions, and $W$ is
globally Lipschitz on $E$ with some positive constant $C > 0$. -/
def IsSymmetricLipKernelPair {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] (K : ℝ → ℝ) (W : E
    → ℝ) : Prop :=
  IsDensityKernel K ∧ (∀ u, K (-u) = K u) ∧ HasCompactSupport K ∧
    Integrable W volume ∧ (∀ z, 0 ≤ W z) ∧ (∫ z, W z = 1) ∧
    (∀ z, W (-z) = W z) ∧ HasCompactSupport W ∧ ∃ C > 0, ∀ z₁ z₂, |W z₁ - W z₂| ≤ C * ‖z₁ - z₂‖
theorem isSymmetricLipKernelPair_def {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] (K : ℝ → ℝ)
    (W : E → ℝ) : IsSymmetricLipKernelPair K W ↔ IsDensityKernel K ∧ (∀ u, K (-u) = K u) ∧
    HasCompactSupport K ∧ Integrable W volume ∧ (∀ z, 0 ≤ W z) ∧ (∫ z, W z = 1) ∧ (∀ z, W (-z) = W
    z) ∧ HasCompactSupport W ∧ ∃ C > 0, ∀ z₁ z₂, |W z₁ - W z₂| ≤ C * ‖z₁ - z₂‖ := Iff.rfl
@[simp, grind =] theorem isSymmetricLipKernelPair_iff {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] {K : ℝ → ℝ} {W : E → ℝ} : IsSymmetricLipKernelPair K W ↔ IsDensityKernel K ∧ (∀
    u, K (-u) = K u) ∧ HasCompactSupport K ∧ Integrable W volume ∧ (∀ z, 0 ≤ W z) ∧ (∫ z, W z = 1) ∧
    (∀ z, W (-z) = W z) ∧ HasCompactSupport W ∧ ∃ C > 0, ∀ z₁ z₂, |W z₁ - W z₂| ≤ C * ‖z₁ - z₂‖ :=
    Iff.rfl
/-- The symmetric triangular (tent) smoothing kernel $K_{\mathrm{tent}}(u) = \max(0, 1 - |u|)$
supported on $[-1, 1]$. -/
def tentKernel (u : ℝ) : ℝ := max 0 (1 - |u|)
theorem tentKernel_def (u : ℝ) : tentKernel u = max 0 (1 - |u|) := rfl
@[simp, grind =] theorem tentKernel_apply (u : ℝ) : tentKernel u = max 0 (1 - |u|) := rfl
theorem tentKernel_nonneg (u : ℝ) : 0 ≤ tentKernel u := le_max_left 0 _
theorem tentKernel_neg (u : ℝ) : tentKernel (-u) = tentKernel u := by
  rw [tentKernel_def, tentKernel_def, abs_neg]
theorem tentKernel_eq_zero_of_notMem {u : ℝ} (hu : u ∉ Set.Icc (-1 : ℝ) 1) : tentKernel u = 0 := by
  rw [tentKernel_def, max_eq_left_iff]
  have h1 : 1 < |u| := by by_contra hle; push Not at hle; exact hu (abs_le.mp hle)
  linarith
theorem hasCompactSupport_tentKernel : HasCompactSupport tentKernel :=
  HasCompactSupport.intro isCompact_Icc fun _ hu ↦ tentKernel_eq_zero_of_notMem hu
theorem abs_tentKernel_sub_le (u v : ℝ) : |tentKernel u - tentKernel v| ≤ 1 * ‖u - v‖ := by
  rw [tentKernel_def, tentKernel_def, max_comm 0, max_comm 0, one_mul, Real.norm_eq_abs]
  have h1 : |(1 - |u|) - (1 - |v|)| = |(|u| - |v|)| := by rw [← abs_neg]; congr 1; ring
  exact (abs_max_sub_max_le_abs (1 - |u|) (1 - |v|) 0).trans
    (h1.le.trans (abs_abs_sub_abs_le_abs_sub u v))
theorem isDensityKernel_tentKernel : IsDensityKernel tentKernel := by
  have hcont : Continuous tentKernel := continuous_const.sup (continuous_const.sub continuous_abs)
  have hind : tentKernel = (Set.Icc (-1 : ℝ) 1).indicator tentKernel := by
    ext u; by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
    · rw [tentKernel_eq_zero_of_notMem hu, Set.indicator_of_notMem hu]
  have hint : Integrable tentKernel volume := by
    rw [hind, integrable_indicator_iff measurableSet_Icc]; exact hcont.integrableOn_Icc
  have hint_iv : ∀ a b : ℝ, IntervalIntegrable tentKernel volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  refine ⟨hint, tentKernel_nonneg, ?_⟩
  rw [hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_iv (-1) 0) (hint_iv 0 1)]
  have hleft : ∫ u in (-1 : ℝ)..0, tentKernel u = 1 / 2 := by
    have hcongr : EqOn tentKernel (fun u ↦ 1 + u) (Set.uIcc (-1 : ℝ) 0) := by
      intro u hu; rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
      rw [tentKernel_def, abs_of_nonpos hu.2, sub_neg_eq_add, max_eq_right (by linarith [hu.1])]
    rw [intervalIntegral.integral_congr hcongr]; have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2) (1 + x) x := fun x _ ↦ by
      convert (hasDerivAt_id' x).add ((hasDerivAt_pow 2 x).div_const 2) using 1
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.add continuous_id).intervalIntegrable (-1) 0)]; norm_num
  have hright : ∫ u in (0 : ℝ)..1, tentKernel u = 1 / 2 := by
    have hcongr : EqOn tentKernel (fun u ↦ 1 - u) (Set.uIcc (0 : ℝ) 1) := by
      intro u hu; rw [Set.uIcc_of_le zero_le_one] at hu
      rw [tentKernel_def, abs_of_nonneg hu.1, max_eq_right (by linarith [hu.2])]
    rw [intervalIntegral.integral_congr hcongr]; have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - x) x := fun x _ ↦ by
      convert (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2) using 1
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]; norm_num
  linarith
/-- Non-vacuity witness: `(tentKernel, tentKernel)` satisfies `IsSymmetricLipKernelPair`. -/
theorem isSymmetricLipKernelPair_tentKernel : IsSymmetricLipKernelPair tentKernel tentKernel :=
  ⟨isDensityKernel_tentKernel, tentKernel_neg, hasCompactSupport_tentKernel,
    isDensityKernel_tentKernel.integrable, tentKernel_nonneg,
    isDensityKernel_tentKernel.integral_eq_one, tentKernel_neg,
    hasCompactSupport_tentKernel, ⟨1, zero_lt_one, abs_tentKernel_sub_le⟩⟩
/-- Admissible bandwidth sequence pair $(b_n, h_n)$ for conditional density estimation: $b_n > 0$
and $h_n > 0$ for all $n$, and as $n \to \infty$, $h_n \to 0$, $b_n \to 0$, $n b_n h_n \to \infty$,
and $n h_n^4$ is eventually bounded below by some positive constant $c > 0$. -/
def IsAdmissibleBandwidthPair (b h : ℕ → ℝ) : Prop :=
  (∀ n, 0 < b n) ∧ (∀ n, 0 < h n) ∧
  Tendsto h atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * b n * h n) atTop atTop ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) * (h n) ^ 4
theorem isAdmissibleBandwidthPair_def (b h : ℕ → ℝ) : IsAdmissibleBandwidthPair b h ↔
    (∀ n, 0 < b n) ∧ (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * b n * h n) atTop atTop ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) * (h n) ^ 4 := Iff.rfl
@[simp, grind =] theorem isAdmissibleBandwidthPair_iff {b h : ℕ → ℝ} :
    IsAdmissibleBandwidthPair b h ↔ (∀ n, 0 < b n) ∧ (∀ n, 0 < h n) ∧
    Tendsto h atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * b n * h n) atTop atTop ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) * (h n) ^ 4 := Iff.rfl
/-- Concrete bandwidth non-vacuity witness: $b_n = h_n = (n + 1)^{-1/4}$ satisfies
`IsAdmissibleBandwidthPair`. -/
theorem isAdmissibleBandwidthPair_inv_rpow_four : IsAdmissibleBandwidthPair (fun n : ℕ ↦ ((n : ℝ) +
    1) ^ (-(1 / 4 : ℝ))) (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) := by
  set h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))
  have h_pos : ∀ n : ℕ, 0 < h n := fun n ↦
    Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) _
  have h_pow4 : ∀ n : ℕ, (h n) ^ 4 = ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ) * (4 : ℕ)) :=
          (Real.rpow_mul_natCast hx.le (-(1 / 4 : ℝ)) 4).symm
      _ = ((n : ℝ) + 1) ^ (-1 : ℝ) := by congr 1; push_cast; ring
      _ = ((n : ℝ) + 1)⁻¹ := Real.rpow_neg_one ((n : ℝ) + 1)
  have h_add_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h_zero : Tendsto h atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h_add_top
  have h_nh4_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) * (h n) ^ 4) atTop (𝓝 1) := by
    have hrew : (fun n : ℕ ↦ (n : ℝ) * (h n) ^ 4) = fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹ := by
      ext n; rw [h_pow4 n]; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hrew]; simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp h_add_top)
  have h_nbh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n * h n) atTop atTop := by
    have hsq_zero : Tendsto (fun n : ℕ ↦ (h n) ^ 2) atTop (𝓝 0) := by
      simpa only [sq, zero_mul] using h_zero.mul h_zero
    have hsq_inv_top : Tendsto (fun n : ℕ ↦ ((h n) ^ 2)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
        ⟨hsq_zero, Eventually.of_forall fun n ↦ sq_pos_of_pos (h_pos n)⟩)
    refine (Tendsto.pos_mul_atTop zero_lt_one h_nh4_tendsto hsq_inv_top).congr fun n ↦ ?_
    have hne : h n ≠ 0 := (h_pos n).ne'; field_simp [hne]
  refine ⟨h_pos, h_pos, h_zero, h_zero, h_nbh_top, 1 / 2, by norm_num, ?_⟩
  exact h_nh4_tendsto.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
/-- MSE-optimal KDE bandwidth witness: $b_n = h_n = (n + 1)^{-1/5}$ (for which $n h_n^4 \to \infty$)
satisfies `IsAdmissibleBandwidthPair`. -/
theorem isAdmissibleBandwidthPair_inv_rpow_five : IsAdmissibleBandwidthPair (fun n : ℕ ↦ ((n : ℝ) +
    1) ^ (-(1 / 5 : ℝ))) (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ))) := by
  set h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ))
  have h_pos : ∀ n : ℕ, 0 < h n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have h_add_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h_zero : Tendsto h atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp h_add_top
  have h_ratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hrew : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹ := by
      ext n; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hrew]; simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp h_add_top)
  have h_nbh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n * h n) atTop atTop := by
    refine (Tendsto.pos_mul_atTop zero_lt_one h_ratio
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp h_add_top)).congr fun n ↦ ?_
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul : ((n : ℝ) + 1) * (h n * h n) = ((n : ℝ) + 1) ^ (3 / 5 : ℝ) := by
      dsimp only [h]; rw [← Real.rpow_add hx]; nth_rw 1 [← Real.rpow_one ((n : ℝ) + 1)]
      rw [← Real.rpow_add hx]; congr 1; norm_num
    dsimp only [Function.comp_apply]
    rw [← hmul]; field_simp [hx.ne']
  have h_nh4_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * (h n) ^ 4) atTop atTop := by
    refine (Tendsto.pos_mul_atTop zero_lt_one h_ratio
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp h_add_top)).congr fun n ↦ ?_
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul : ((n : ℝ) + 1) * (h n) ^ 4 = ((n : ℝ) + 1) ^ (1 / 5 : ℝ) := by
      dsimp only [h]; rw [← Real.rpow_mul_natCast hx.le]; nth_rw 1 [← Real.rpow_one ((n : ℝ) + 1)]
      rw [← Real.rpow_add hx]; congr 1; push_cast; norm_num
    dsimp only [Function.comp_apply]
    rw [← hmul]; field_simp [hx.ne']
  exact ⟨h_pos, h_pos, h_zero, h_zero, h_nbh_top, 1, zero_lt_one, h_nh4_top.eventually_ge_atTop 1⟩
/-- Uniform positive lower and upper bounds $0 < m_0 \le f(x \mid \mathbf{z}) \le M_0$ on the
conditional density $f(\cdot \mid \mathbf{z})$ across its support $\mathcal{X}_{\mathbf{z}}$. -/
def IsBoundedCondDensityOn {Z : Type*} (f : ℝ → Z → ℝ) (X_supp : Z → Set ℝ) (z : Z) (m₀ M₀ : ℝ) :
    Prop :=
  0 < m₀ ∧ m₀ ≤ M₀ ∧ ∀ x ∈ X_supp z, m₀ ≤ f x z ∧ f x z ≤ M₀
theorem isBoundedCondDensityOn_def {Z : Type*} (f : ℝ → Z → ℝ) (X_supp : Z → Set ℝ) (z : Z) (m₀ M₀ :
    ℝ) : IsBoundedCondDensityOn f X_supp z m₀ M₀ ↔ 0 < m₀ ∧ m₀ ≤ M₀ ∧ ∀ x ∈ X_supp z, m₀ ≤ f x z ∧ f
    x z ≤ M₀ := Iff.rfl
@[simp, grind =] theorem isBoundedCondDensityOn_iff {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ}
    {z : Z} {m₀ M₀ : ℝ} : IsBoundedCondDensityOn f X_supp z m₀ M₀ ↔ 0 < m₀ ∧ m₀ ≤ M₀ ∧ ∀ x ∈ X_supp
    z, m₀ ≤ f x z ∧ f x z ≤ M₀ := Iff.rfl
theorem IsBoundedCondDensityOn.m₀_pos {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z} {m₀
    M₀ : ℝ} (h : IsBoundedCondDensityOn f X_supp z m₀ M₀) : 0 < m₀ := h.1
theorem IsBoundedCondDensityOn.le_of_mem {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z}
    {m₀ M₀ : ℝ} (h : IsBoundedCondDensityOn f X_supp z m₀ M₀) {x : ℝ} (hx : x ∈ X_supp z) : m₀ ≤ f x
    z := (h.2.2 x hx).1
theorem IsBoundedCondDensityOn.ge_of_mem {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z}
    {m₀ M₀ : ℝ} (h : IsBoundedCondDensityOn f X_supp z m₀ M₀) {x : ℝ} (hx : x ∈ X_supp z) : f x z ≤
    M₀ := (h.2.2 x hx).2
/-- Finite conditional log-squared moment predicate $\int_{\mathcal{X}_{\mathbf{z}}} \{\log f(x \mid
\mathbf{z})\}^2 f(x \mid \mathbf{z})\,\mathrm{d}x < \infty$. -/
def HasFiniteLogSqCondMoment {Z : Type*} (f : ℝ → Z → ℝ) (X_supp : Z → Set ℝ) (z : Z) : Prop :=
  IntegrableOn (fun x ↦ (log (f x z)) ^ 2 * f x z) (X_supp z) volume
theorem hasFiniteLogSqCondMoment_def {Z : Type*} (f : ℝ → Z → ℝ) (X_supp : Z → Set ℝ) (z : Z) :
    HasFiniteLogSqCondMoment f X_supp z ↔ IntegrableOn (fun x ↦ (log (f x z)) ^ 2 * f x z) (X_supp
    z) volume := Iff.rfl
@[simp, grind =] theorem hasFiniteLogSqCondMoment_iff {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set
    ℝ} {z : Z} : HasFiniteLogSqCondMoment f X_supp z ↔ IntegrableOn (fun x ↦ (log (f x z)) ^ 2 * f x
    z) (X_supp z) volume := Iff.rfl
private lemma abs_log_le_max_of_mem_Icc {m₀ M₀ y : ℝ} (hm₀ : 0 < m₀) (hlo : m₀ ≤ y) (hhi : y ≤ M₀) :
    |log y| ≤ max |log m₀| |log M₀| := by
  have hy : 0 < y := hm₀.trans_le hlo; have h1 : log m₀ ≤ log y := log_le_log hm₀ hlo
  have h2 : log y ≤ log M₀ := log_le_log hy hhi; rw [abs_le]
  exact ⟨by linarith [neg_abs_le (log m₀), le_max_left |log m₀| |log M₀|],
    h2.trans ((le_abs_self (log M₀)).trans (le_max_right |log m₀| |log M₀|))⟩
/-- Every conditional probability density (`IsCondDensityOn`) satisfying `IsBoundedCondDensityOn`
has an integrable log-density $f(x \mid \mathbf{z}) \log f(x \mid \mathbf{z})$ on
$\mathcal{X}_{\mathbf{z}}$. -/
theorem integrableOn_mul_log_of_isBoundedCondDensityOn {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set
    ℝ} {z : Z} {m₀ M₀ : ℝ} (hf : IsCondDensityOn f X_supp z) (hbdd : IsBoundedCondDensityOn f X_supp
    z m₀ M₀) : IntegrableOn (fun x ↦ f x z * log (f x z)) (X_supp z) volume := by
  set B : ℝ := max |log m₀| |log M₀|
  have hmeas : AEStronglyMeasurable (fun x ↦ f x z * log (f x z)) (volume.restrict (X_supp z)) :=
    hf.integrableOn.aestronglyMeasurable.mul (Real.measurable_log.comp_aemeasurable
        hf.integrableOn.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine (hf.integrableOn.const_mul B).mono' hmeas
    ((ae_restrict_iff' hf.measurableSet).mpr (ae_of_all _ fun x hx ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (abs_log_le_max_of_mem_Icc hbdd.m₀_pos (hbdd.le_of_mem hx) (hbdd.ge_of_mem hx)) (hf.nonneg x)
/-- Every conditional probability density (`IsCondDensityOn`) satisfying `IsBoundedCondDensityOn`
automatically satisfies `HasFiniteLogSqCondMoment`. -/
theorem hasFiniteLogSqCondMoment_of_isBoundedCondDensityOn {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z →
    Set ℝ} {z : Z} {m₀ M₀ : ℝ} (hf : IsCondDensityOn f X_supp z) (hbdd : IsBoundedCondDensityOn f
    X_supp z m₀ M₀) : HasFiniteLogSqCondMoment f X_supp z := by
  rw [hasFiniteLogSqCondMoment_def]; set B : ℝ := max |log m₀| |log M₀|
  have hmeas : AEStronglyMeasurable (fun x ↦ (log (f x z)) ^ 2 * f x z)
      (volume.restrict (X_supp z)) :=
    ((Real.measurable_log.comp_aemeasurable
      hf.integrableOn.aestronglyMeasurable.aemeasurable).pow_const 2).aestronglyMeasurable.mul
        hf.integrableOn.aestronglyMeasurable
  refine (hf.integrableOn.const_mul (B ^ 2)).mono' hmeas
    ((ae_restrict_iff' hf.measurableSet).mpr (ae_of_all _ fun x hx ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hf.nonneg x)]
  have hlog : |log (f x z)| ≤ B :=
    abs_log_le_max_of_mem_Icc hbdd.m₀_pos (hbdd.le_of_mem hx) (hbdd.ge_of_mem hx)
  have hsq : (log (f x z)) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (log (f x z))]; exact pow_le_pow_left₀ (abs_nonneg _) hlog 2
  exact mul_le_mul_of_nonneg_right hsq (hf.nonneg x)
/-! ### Von Mises Functional Expansion and Quantitative Plug-In Remainder Bounds -/
/-- **Von Mises expansion identity** for the split-and-fit conditional entropy estimator: $\hat{H}(X
\mid \mathbf{z}) - H(X \mid \mathbf{z})$ decomposes into the average of two centered empirical
plug-in averages plus the average of the two plug-in log-density integral remainders. -/
theorem crossFittedCondEntropy_sub_condDiffEntropy_eq_vonMises {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_X
    f_hat₁ f_hat₂ : ℝ → Z → ℝ) (X_supp : Z → Set ℝ) (z : Z) (hf : IntegrableOn (fun x ↦ f_X x z *
    log (f_X x z)) (X_supp z) volume) (hf₁ : IntegrableOn (fun x ↦ f_X x z * log (f_hat₁ x z))
    (X_supp z) volume) (hf₂ : IntegrableOn (fun x ↦ f_X x z * log (f_hat₂ x z)) (X_supp z) volume) :
    crossFittedCondEntropy m X f_hat₁ f_hat₂ z - condDiffEntropy f_X X_supp z = 2⁻¹ *
    (splitCondEntropy1 m X f_hat₂ z + ∫ x in X_supp z, f_X x z * log (f_hat₂ x z)) + 2⁻¹ *
    (splitCondEntropy2 m X f_hat₁ z + ∫ x in X_supp z, f_X x z * log (f_hat₁ x z)) + 2⁻¹ * (∫ x in
    X_supp z, f_X x z * (log (f_X x z) - log (f_hat₂ x z))) + 2⁻¹ * (∫ x in X_supp z, f_X x z * (log
    (f_X x z) - log (f_hat₁ x z))) := by
  have hsub₁ : ∫ x in X_supp z, f_X x z * (log (f_X x z) - log (f_hat₁ x z)) = (∫ x in X_supp z, f_X
      x z * log (f_X x z)) - ∫ x in X_supp z, f_X x z * log (f_hat₁ x z) := by
    simp_rw [mul_sub]; exact integral_sub hf hf₁
  have hsub₂ : ∫ x in X_supp z, f_X x z * (log (f_X x z) - log (f_hat₂ x z)) = (∫ x in X_supp z, f_X
      x z * log (f_X x z)) - ∫ x in X_supp z, f_X x z * log (f_hat₂ x z) := by
    simp_rw [mul_sub]; exact integral_sub hf hf₂
  rw [crossFittedCondEntropy_def, condDiffEntropy_eq_neg_setIntegral, hsub₁, hsub₂]; ring
private lemma abs_log_sub_log_le_div {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |log x - log y| ≤ |x - y| / m := by
  have hx0 : 0 < x := hm.trans_le hx
  have hy0 : 0 < y := hm.trans_le hy
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx hy0 hx0 (le_of_not_ge hxy)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (log_le_log hx0 hxy)),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), ← log_div hy0.ne' hx0.ne']
  calc log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    _ = (y - x) / x := by field_simp [hx0.ne']
    _ ≤ (y - x) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hm hx
/-- **Quantitative Lipschitz plug-in remainder bound**: when both $f_X(\cdot \mid \mathbf{z})$ and
$\hat{f}(\cdot \mid \mathbf{z})$ are bounded below by $m_0 > 0$ on $\mathcal{X}_{\mathbf{z}}$,
$\bigl|\int_{\mathcal{X}_{\mathbf{z}}} f_X(x \mid \mathbf{z}) (\log f_X(x \mid \mathbf{z}) - \log
\hat{f}(x \mid \mathbf{z}))\,\mathrm{d}x\bigr| \le m_0^{-1} \int_{\mathcal{X}_{\mathbf{z}}} f_X(x
\mid \mathbf{z}) |f_X(x \mid \mathbf{z}) - \hat{f}(x \mid \mathbf{z})|\,\mathrm{d}x$. -/
theorem abs_integral_mul_log_sub_le_div {Z : Type*} {f_X f_hat : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z
    : Z} {m₀ : ℝ} (hmeas : MeasurableSet (X_supp z)) (hm₀ : 0 < m₀) (hf_lb : ∀ x ∈ X_supp z, m₀ ≤
    f_X x z) (hhat_lb : ∀ x ∈ X_supp z, m₀ ≤ f_hat x z) (hlog_int : IntegrableOn (fun x ↦ f_X x z *
    (log (f_X x z) - log (f_hat x z))) (X_supp z) volume) (hdiff_int : IntegrableOn (fun x ↦ f_X x z
    * |f_X x z - f_hat x z|) (X_supp z) volume) : |∫ x in X_supp z, f_X x z * (log (f_X x z) - log
    (f_hat x z))| ≤ m₀⁻¹ * ∫ x in X_supp z, f_X x z * |f_X x z - f_hat x z| := by
  have hpt : ∀ x ∈ X_supp z, |f_X x z * (log (f_X x z) - log (f_hat x z))| ≤
      m₀⁻¹ * (f_X x z * |f_X x z - f_hat x z|) := fun x hx ↦ by
    have hfx_pos : 0 ≤ f_X x z := (hm₀.trans_le (hf_lb x hx)).le
    rw [abs_mul, abs_of_nonneg hfx_pos, ← mul_left_comm (f_X x z)]
    refine mul_le_mul_of_nonneg_left ?_ hfx_pos
    rw [← div_eq_inv_mul]; exact abs_log_sub_log_le_div hm₀ (hf_lb x hx) (hhat_lb x hx)
  calc |∫ x in X_supp z, f_X x z * (log (f_X x z) - log (f_hat x z))|
      ≤ ∫ x in X_supp z, |f_X x z * (log (f_X x z) - log (f_hat x z))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in X_supp z, m₀⁻¹ * (f_X x z * |f_X x z - f_hat x z|) :=
        setIntegral_mono_on hlog_int.abs (hdiff_int.const_mul m₀⁻¹) hmeas hpt
    _ = m₀⁻¹ * ∫ x in X_supp z, f_X x z * |f_X x z - f_hat x z| := integral_const_mul _ _
/-- **Uniform-error plug-in remainder bound**: under `IsCondDensityOn f_X X_supp z` and lower bound
$m_0 > 0$, a uniform density estimation bound $|f_X(x \mid \mathbf{z}) - \hat{f}(x \mid \mathbf{z})|
\le \varepsilon$ on $\mathcal{X}_{\mathbf{z}}$ implies $\bigl|\int_{\mathcal{X}_{\mathbf{z}}} f_X(x
\mid \mathbf{z}) (\log f_X(x \mid \mathbf{z}) - \log \hat{f}(x \mid \mathbf{z}))\,\mathrm{d}x\bigr|
\le m_0^{-1} \varepsilon$. -/
theorem abs_integral_mul_log_sub_le_of_sup {Z : Type*} {f_X f_hat : ℝ → Z → ℝ} {X_supp : Z → Set ℝ}
    {z : Z} {m₀ ε : ℝ} (hf : IsCondDensityOn f_X X_supp z) (hm₀ : 0 < m₀) (hf_lb : ∀ x ∈ X_supp z,
    m₀ ≤ f_X x z) (hhat_lb : ∀ x ∈ X_supp z, m₀ ≤ f_hat x z) (hsup : ∀ x ∈ X_supp z, |f_X x z -
    f_hat x z| ≤ ε) (hlog_int : IntegrableOn (fun x ↦ f_X x z * (log (f_X x z) - log (f_hat x z)))
    (X_supp z) volume) : |∫ x in X_supp z, f_X x z * (log (f_X x z) - log (f_hat x z))| ≤ m₀⁻¹ * ε
    := by
  have hpt : ∀ x ∈ X_supp z,
      |f_X x z * (log (f_X x z) - log (f_hat x z))| ≤ m₀⁻¹ * ε * f_X x z := fun x hx ↦ by
    have hfx_nn : 0 ≤ f_X x z := hf.nonneg x
    rw [abs_mul, abs_of_nonneg hfx_nn, mul_comm (m₀⁻¹ * ε)]
    refine mul_le_mul_of_nonneg_left ?_ hfx_nn
    calc |log (f_X x z) - log (f_hat x z)| ≤ |f_X x z - f_hat x z| / m₀ :=
          abs_log_sub_log_le_div hm₀ (hf_lb x hx) (hhat_lb x hx)
      _ = m₀⁻¹ * |f_X x z - f_hat x z| := div_eq_inv_mul _ _
      _ ≤ m₀⁻¹ * ε := mul_le_mul_of_nonneg_left (hsup x hx) (inv_nonneg.mpr hm₀.le)
  calc |∫ x in X_supp z, f_X x z * (log (f_X x z) - log (f_hat x z))|
      ≤ ∫ x in X_supp z, |f_X x z * (log (f_X x z) - log (f_hat x z))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in X_supp z, m₀⁻¹ * ε * f_X x z :=
        setIntegral_mono_on hlog_int.abs (hf.integrableOn.const_mul (m₀⁻¹ * ε)) hf.measurableSet hpt
    _ = m₀⁻¹ * ε := by rw [integral_const_mul, hf.setIntegral_eq_one, mul_one]
/-! ### Source Erratum Counterexample for Unweighted Marginal Sample Averaging -/
/-- Smooth bilinear conditional density $f(x \mid z) = (1 + (z - \frac{1}{2})(x - \frac{1}{2}))
\mathbf{1}_{[0, 1]}(x)$ on $[0, 1]^2$, whose marginal distributions under $Z \sim \mathcal{U}(0, 1)$
are $X \sim \mathcal{U}(0, 1)$ and $Z \sim \mathcal{U}(0, 1)$ while $X$ and $Z$ are dependent. -/
def errataCondDensity (x z : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then 1 + (z - 2⁻¹) * (x - 2⁻¹) else 0
theorem errataCondDensity_def (x z : ℝ) : errataCondDensity x z = if x ∈ Set.Icc (0 : ℝ) 1 then 1 +
    (z - 2⁻¹) * (x - 2⁻¹) else 0 := rfl
@[simp, grind =] theorem errataCondDensity_apply (x z : ℝ) : errataCondDensity x z = if x ∈ Set.Icc
    (0 : ℝ) 1 then 1 + (z - 2⁻¹) * (x - 2⁻¹) else 0 := rfl
theorem errataCondDensity_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) : errataCondDensity x
    z = 1 + (z - 2⁻¹) * (x - 2⁻¹) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h
theorem errataCondDensity_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) (z : ℝ) : errataCondDensity
    x z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx
/-- On $[0, 1]^2$, `errataCondDensity x z` is uniformly bounded between $3 / 4$ and $5 / 4$. -/
theorem errataCondDensity_bounds {x z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    : (3 / 4 : ℝ) ≤ errataCondDensity x z ∧ errataCondDensity x z ≤ 5 / 4 := by
  rw [errataCondDensity_of_mem hx]
  have habs_x : |x - 2⁻¹| ≤ 2⁻¹ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have habs_z : |z - 2⁻¹| ≤ 2⁻¹ := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hprod : |(z - 2⁻¹) * (x - 2⁻¹)| ≤ 1 / 4 := by
    rw [abs_mul]
    calc |z - 2⁻¹| * |x - 2⁻¹| ≤ 2⁻¹ * 2⁻¹ := mul_le_mul habs_z habs_x (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hbounds := abs_le.mp hprod
  constructor <;> linarith
private lemma setIntegral_affine_Icc_zero_one (c : ℝ) : ∫ t in Set.Icc (0 : ℝ) 1, (1 + c * (t -
    2⁻¹)) = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun u : ℝ ↦ (1 - c * 2⁻¹) * u + c * (u ^ 2 / 2)) (1 + c * (t - 2⁻¹)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (1 - c * 2⁻¹) * u) (1 - c * 2⁻¹) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - c * 2⁻¹)
    have h2 : HasDerivAt (fun u : ℝ ↦ c * (u ^ 2 / 2)) (c * t) t := by
      convert ((hasDerivAt_pow 2 t).div_const 2).const_mul c using 1
      push_cast; ring
    convert h1.add h2 using 1; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 + c * (t - 2⁻¹)) volume 0 1 :=
    (continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
/-- For every $z \in [0, 1]$, `errataCondDensity` is a valid conditional probability density
(`IsCondDensityOn`) on $[0, 1]$. -/
theorem isCondDensityOn_errataCondDensity {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : IsCondDensityOn
    errataCondDensity (fun _ ↦ Set.Icc 0 1) z := by
  rw [isCondDensityOn_def]
  have hind : (fun x ↦ errataCondDensity x z) = (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ 1 + (z - 2⁻¹)
      * (x - 2⁻¹)) := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [errataCondDensity_of_mem hx, Set.indicator_of_mem hx]
    · rw [errataCondDensity_of_notMem hx, Set.indicator_of_notMem hx]
  refine ⟨measurableSet_Icc, fun x ↦ ?_, fun x hx ↦ errataCondDensity_of_notMem hx z, ?_, ?_⟩
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · linarith [(errataCondDensity_bounds hx hz).1]
    · rw [errataCondDensity_of_notMem hx]
  · rw [hind, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const))).integrableOn_Icc
  · rw [setIntegral_congr_fun measurableSet_Icc (fun x hx ↦ errataCondDensity_of_mem hx z),
      setIntegral_affine_Icc_zero_one (z - 2⁻¹)]
/-- Integrating `errataCondDensity x z` over $z \in [0, 1]$ with uniform covariate density $f_Z(z) =
1$ yields the standard uniform marginal density $f_X = \mathcal{U}(0, 1)$ on $[0, 1]$. -/
theorem integral_errataCondDensity_marginal_eq_uniform (x : ℝ) : ∫ z in Set.Icc (0 : ℝ) 1,
    errataCondDensity x z = uniformCondDensity 0 1 x := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [uniformCondDensity_of_mem zero_lt_one hx, sub_zero, inv_one]
    have hcongr : EqOn (fun z ↦ errataCondDensity x z)
        (fun z ↦ 1 + (x - 2⁻¹) * (z - 2⁻¹)) (Set.Icc (0 : ℝ) 1) := fun z _ ↦ by
      dsimp only; rw [errataCondDensity_of_mem hx z]; ring
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_affine_Icc_zero_one (x - 2⁻¹)]
  · rw [uniformCondDensity_of_notMem hx,
      setIntegral_congr_fun measurableSet_Icc (fun z _ ↦ errataCondDensity_of_notMem hx z),
      integral_zero]
/-- The standard uniform density `uniformCondDensity 0 1` is $C^2$ at every interior point
$z \in (0, 1)$, since it agrees with the constant function $1$ on the open neighborhood $(0, 1)$. -/
theorem contDiffAt_uniformCondDensity_of_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (uniformCondDensity 0 1) z := by
  have heq : uniformCondDensity 0 1 =ᶠ[𝓝 z] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    rw [uniformCondDensity_of_mem zero_lt_one ⟨hw.1.le, hw.2.le⟩, sub_zero, inv_one]
  exact contDiffAt_const.congr_of_eventuallyEq heq
/-- For every interior point $z \in (0, 1)$, `errataCondDensity` with the uniform marginal density
`uniformCondDensity 0 1` satisfies `IsSmoothCondDensityAt`. -/
theorem isSmoothCondDensityAt_errataCondDensity {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    IsSmoothCondDensityAt (uniformCondDensity 0 1) errataCondDensity errataCondDensity
      (fun _ ↦ Set.Icc 0 1) (fun _ ↦ Set.Icc 0 1) z := by
  rw [isSmoothCondDensityAt_def]
  have hz_icc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
  have hfz : 0 < uniformCondDensity 0 1 z := by
    rw [uniformCondDensity_of_mem zero_lt_one hz_icc, sub_zero, inv_one]; exact zero_lt_one
  have hpart : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < errataCondDensity x z ∧ ContDiffAt ℝ 2 (fun w ↦
      errataCondDensity x w) z := by
    intro x hx
    refine ⟨lt_of_lt_of_le (by norm_num) (errataCondDensity_bounds hx hz_icc).1, ?_⟩
    have hfn : (fun w ↦ errataCondDensity x w) = fun w ↦ 1 + (w - 2⁻¹) * (x - 2⁻¹) :=
      funext fun w ↦ errataCondDensity_of_mem hx w
    rw [hfn]
    exact (contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const)).contDiffAt
  exact ⟨hfz, hpart, hpart⟩
/-- For every $z \in [0, 1]$, `errataCondDensity` satisfies `IsBoundedCondDensityOn` with $m_0 = 3 /
4$ and $M_0 = 5 / 4$. -/
theorem isBoundedCondDensityOn_errataCondDensity {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    IsBoundedCondDensityOn errataCondDensity (fun _ ↦ Set.Icc 0 1) z (3 / 4) (5 / 4) :=
  ⟨by norm_num, by norm_num, fun _ hx ↦ errataCondDensity_bounds hx hz⟩
/-- For every $z \in [0, 1]$, `errataCondDensity` satisfies `HasFiniteLogSqCondMoment`. -/
theorem hasFiniteLogSqCondMoment_errataCondDensity {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasFiniteLogSqCondMoment errataCondDensity (fun _ ↦ Set.Icc 0 1) z :=
  hasFiniteLogSqCondMoment_of_isBoundedCondDensityOn
    (isCondDensityOn_errataCondDensity hz) (isBoundedCondDensityOn_errataCondDensity hz)
private lemma mul_log_one_add_ge_four_fifths_sq {u : ℝ} (hu : u ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    (4 / 5 : ℝ) * u ^ 2 ≤ u * log (1 + u) := by
  have h1u_pos : 0 < 1 + u := by linarith [hu.1]
  have h1u_le : 1 + u ≤ 5 / 4 := by linarith [hu.2]
  rcases le_total 0 u with hnn | hnp
  · have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    rw [log_inv] at hlog_inv
    have hlog_ge : u / (1 + u) ≤ log (1 + u) := by
      have hrew : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [h1u_pos.ne']; ring
      linarith
    calc (4 / 5 : ℝ) * u ^ 2 = u * (u / (5 / 4 : ℝ)) := by ring
      _ ≤ u * (u / (1 + u)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnn h1u_pos h1u_le) hnn
      _ ≤ u * log (1 + u) := mul_le_mul_of_nonneg_left hlog_ge hnn
  · have hlog_le : log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
    calc (4 / 5 : ℝ) * u ^ 2 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
      _ = u * u := sq u
      _ ≤ u * log (1 + u) := mul_le_mul_of_nonpos_left hlog_le hnp
/-- For every $z \in [0, 1]$, the unweighted marginal expectation
$-\int_0^1 \log f(x \mid z)\,\mathrm{d}x$ exceeds the true conditional differential entropy
$H(X \mid Z = z)$ of `errataCondDensity` by at least $\frac{1}{15}(z - \frac{1}{2})^2$. -/
theorem errata_unweighted_limit_sub_condDiffEntropy_ge {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 15 : ℝ) * (z - 2⁻¹) ^ 2 ≤
      (-∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z)) -
      condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) z := by
  have hfz := isCondDensityOn_errataCondDensity hz
  have hbddz := isBoundedCondDensityOn_errataCondDensity hz
  have hint_flog : IntegrableOn (fun x ↦ errataCondDensity x z * log (errataCondDensity x z))
      (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_mul_log_of_isBoundedCondDensityOn hfz hbddz
  have hint_neg_log : IntegrableOn (fun x ↦ -log (errataCondDensity x z)) (Set.Icc (0 : ℝ) 1) volume
      := by
    have hcont : ContinuousOn (fun x : ℝ ↦ -log (1 + (z - 2⁻¹) * (x - 2⁻¹))) (Set.Icc 0 1) :=
      (ContinuousOn.log (continuous_const.add
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
        fun x hx ↦ by
          have hlo := (errataCondDensity_bounds hx hz).1; rw [errataCondDensity_of_mem hx z] at hlo
          exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hlo)).neg
    exact hcont.integrableOn_Icc.congr_fun
      (fun x hx ↦ by dsimp only; rw [errataCondDensity_of_mem hx z]) measurableSet_Icc
  rw [condDiffEntropy_eq_neg_setIntegral, sub_neg_eq_add, ← integral_neg,
    ← integral_add hint_neg_log hint_flog]
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (4 / 5 : ℝ) * (z - 2⁻¹) ^ 2 * (x - 2⁻¹) ^ 2 ≤
      -log (errataCondDensity x z) + errataCondDensity x z * log (errataCondDensity x z) := by
    intro x hx
    have hlo := (errataCondDensity_bounds hx hz).1
    have hhi := (errataCondDensity_bounds hx hz).2
    rw [errataCondDensity_of_mem hx z] at hlo hhi
    have hu : (z - 2⁻¹) * (x - 2⁻¹) ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) :=
      ⟨by linarith, by linarith⟩
    have hfx : errataCondDensity x z = 1 + (z - 2⁻¹) * (x - 2⁻¹) := errataCondDensity_of_mem hx z
    calc (4 / 5 : ℝ) * (z - 2⁻¹) ^ 2 * (x - 2⁻¹) ^ 2
        = (4 / 5 : ℝ) * ((z - 2⁻¹) * (x - 2⁻¹)) ^ 2 := by ring
      _ ≤ ((z - 2⁻¹) * (x - 2⁻¹)) * log (1 + (z - 2⁻¹) * (x - 2⁻¹)) :=
          mul_log_one_add_ge_four_fifths_sq hu
      _ = -log (errataCondDensity x z) + errataCondDensity x z * log (errataCondDensity x z) := by
          rw [hfx]; ring
  have hint_quad : IntegrableOn (fun x : ℝ ↦ (4 / 5 : ℝ) * (z - 2⁻¹) ^ 2 * (x - 2⁻¹) ^ 2)
      (Set.Icc (0 : ℝ) 1) volume :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).integrableOn_Icc
  have hsq_val : ∫ x in Set.Icc (0 : ℝ) 1, (x - 2⁻¹) ^ 2 = 1 / 12 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * (t - 2⁻¹) ^ 3) ((x - 2⁻¹) ^ 2) x := fun x _ ↦
      ((((hasDerivAt_id' x).sub_const (2⁻¹ : ℝ)).fun_pow 3).const_mul (1 / 3 : ℝ)).congr_deriv
        (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 1)]; norm_num
  have hquad_val : ∫ x in Set.Icc (0 : ℝ) 1, (4 / 5 : ℝ) * (z - 2⁻¹) ^ 2 * (x - 2⁻¹) ^ 2 =
      (1 / 15 : ℝ) * (z - 2⁻¹) ^ 2 := by
    rw [integral_const_mul, hsq_val]; ring
  rw [← hquad_val]
  exact setIntegral_mono_on hint_quad (hint_neg_log.add hint_flog) measurableSet_Icc hpt
/-- For every $z \in [0, 1]$ with $z \ne \frac{1}{2}$, the unweighted marginal sample-average limit
is strictly greater than the true conditional differential entropy $H(X \mid Z = z)$ of
`errataCondDensity`. -/
theorem errata_unweighted_limit_gt_condDiffEntropy {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hz_ne : z ≠ 2⁻¹) :
    condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) z <
      -∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z) := by
  have hsq : 0 < (z - 2⁻¹) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz_ne)
  linarith [errata_unweighted_limit_sub_condDiffEntropy_ge hz]
/-- For every $z \in [0, 1]$ with $z \ne \frac{1}{2}$, the unweighted marginal sample-average limit
does not equal the true conditional differential entropy $H(X \mid Z = z)$ of `errataCondDensity`.
-/
theorem errata_unweighted_limit_ne_condDiffEntropy {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hz_ne : z ≠ 2⁻¹) :
    -∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z) ≠
      condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) z :=
  ne_of_gt (errata_unweighted_limit_gt_condDiffEntropy hz hz_ne)
/-! ### Strong Consistency of Split-and-Fit Conditional Entropy and Asymmetry Estimators -/
private lemma measurable_errataCondDensity_left (z : ℝ) : Measurable (fun x ↦ errataCondDensity x z)
    :=
  (measurable_const.add (measurable_const.mul
    (measurable_id.sub measurable_const))).ite measurableSet_Icc measurable_const
private lemma tendsto_second_half_sum_of_tendsto_avg {Y : ℕ → ℝ} {L : ℝ} (havg : Tendsto (fun n : ℕ
    ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i) atTop (𝓝 L)) : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i ∈
    Finset.range m, Y (m + i)) atTop (𝓝 L) := by
  have h2m_top : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have h2m : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), Y i)
      atTop (𝓝 L) := havg.comp h2m_top
  have hcomb : Tendsto (fun m : ℕ ↦ 2 * (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), Y i) -
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, Y i)
      atTop (𝓝 (2 * L - L)) := (h2m.const_mul 2).sub havg
  rw [two_mul, add_sub_cancel_left] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv, two_mul m, Finset.sum_range_add Y m m]
  field_simp [hm_ne]; ring
private lemma ae_forall_mem_support_of_withDensity {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f_X X_supp z) {X : ℕ → Ω →
    ℝ} (hX_meas : ∀ k, Measurable (X k)) (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦
    ENNReal.ofReal (f_X x z))) : ∀ᵐ ω ∂μ, ∀ k : ℕ, X k ω ∈ X_supp z := by
  rw [ae_all_iff]; intro k; rw [ae_iff]; change μ ((X k) ⁻¹' (X_supp z)ᶜ) = 0
  rw [← Measure.map_apply (hX_meas k) hf.measurableSet.compl, hX_law k,
    withDensity_apply _ hf.measurableSet.compl]
  have hzero : ∀ x ∈ (X_supp z)ᶜ, ENNReal.ofReal (f_X x z) = 0 := fun x hx ↦ by
    rw [hf.eq_zero_of_notMem hx, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun hf.measurableSet.compl hzero, lintegral_zero]
private lemma integral_neg_log_withDensity_eq_setIntegral {Ω Z : Type*} [MeasurableSpace Ω] {μ :
    Measure Ω} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f X_supp z) {g : ℝ
    → ℝ} (hg_meas : Measurable g) {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : μ.map X₀ =
    volume.withDensity (fun x ↦ ENNReal.ofReal (f x z))) : ∫ ω, -log (g (X₀ ω)) ∂μ = ∫ x in X_supp
    z, -log (g x) * f x z := by
  have hlog_meas : Measurable (fun x ↦ -log (g x)) := (Real.measurable_log.comp hg_meas).neg
  change ∫ ω, ((fun x ↦ -log (g x)) ∘ X₀) ω ∂μ = _
  rw [Function.comp_def, ← integral_map hX₀_meas.aemeasurable hlog_meas.aestronglyMeasurable,
    hX₀_law, integral_withDensity_ofReal hf.integrable.aemeasurable (ae_of_all _ hf.nonneg),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hf.eq_zero_of_notMem hx, zero_smul]]
  exact setIntegral_congr_fun hf.measurableSet fun x _ ↦ by rw [smul_eq_mul, mul_comm]
private lemma integrable_neg_log_withDensity {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f :
    ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f X_supp z) {g : ℝ → ℝ} (hg_meas :
    Measurable g) {m₀ M₀ : ℝ} (hm₀ : 0 < m₀) (hlo : ∀ x ∈ X_supp z, m₀ ≤ g x) (hhi : ∀ x ∈ X_supp z,
    g x ≤ M₀) {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_law : μ.map X₀ = volume.withDensity (fun
    x ↦ ENNReal.ofReal (f x z))) : Integrable (fun ω ↦ -log (g (X₀ ω))) μ := by
  have hlog_meas : Measurable (fun x ↦ -log (g x)) := (Real.measurable_log.comp hg_meas).neg
  change Integrable ((fun x ↦ -log (g x)) ∘ X₀) μ
  rw [← integrable_map_measure hlog_meas.aestronglyMeasurable hX₀_meas.aemeasurable,
    hX₀_law, integrable_withDensity_ofReal_iff hf.integrable.aemeasurable (ae_of_all _ hf.nonneg)]
  set B : ℝ := max |log m₀| |log M₀|
  refine (hf.integrable.const_mul B).mono'
    (hf.integrable.aestronglyMeasurable.smul hlog_meas.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hf.nonneg x), mul_comm]
  by_cases hx : x ∈ X_supp z
  · exact mul_le_mul_of_nonneg_right
      (abs_log_le_max_of_mem_Icc hm₀ (hlo x hx) (hhi x hx)) (hf.nonneg x)
  · rw [hf.eq_zero_of_notMem hx, mul_zero, mul_zero]
private lemma tendsto_split_and_crossFitted_const_ae {Ω Z : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z} {m₀ M₀ : ℝ}
    (hf : IsCondDensityOn f X_supp z) (hbdd : IsBoundedCondDensityOn g X_supp z m₀ M₀)
    (hg_meas : Measurable (fun x ↦ g x z)) {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x z))) :
    let L := ∫ x in X_supp z, -log (g x z) * f x z
    ∀ᵐ ω ∂μ, Tendsto (fun m ↦ splitCondEntropy1 m (fun k ↦ X k ω) g z) atTop (𝓝 L) ∧
      Tendsto (fun m ↦ splitCondEntropy2 m (fun k ↦ X k ω) g z) atTop (𝓝 L) ∧
      Tendsto (fun m ↦ crossFittedCondEntropy m (fun k ↦ X k ω) g g z) atTop (𝓝 L) := by
  intro L
  have hmeas_log : Measurable (fun x ↦ -log (g x z)) := (Real.measurable_log.comp hg_meas).neg
  have hint : Integrable (fun ω ↦ -log (g (X 0 ω) z)) μ :=
    integrable_neg_log_withDensity hf hg_meas hbdd.m₀_pos
      (fun x hx ↦ hbdd.le_of_mem hx) (fun x hx ↦ hbdd.ge_of_mem hx) (hX_meas 0) (hX_law 0)
  have hident : ∀ k, IdentDistrib (X k) (X 0) μ μ := fun k ↦
    ⟨(hX_meas k).aemeasurable, (hX_meas 0).aemeasurable, by rw [hX_law k, hX_law 0]⟩
  have hslln := ProbabilityTheory.strong_law_ae_real (fun k ω ↦ -log (g (X k ω) z)) hint
    (fun i j hij ↦ (hindep hij).comp hmeas_log hmeas_log) (fun k ↦ (hident k).comp hmeas_log)
  have hexp : ∫ ω, -log (g (X 0 ω) z) ∂μ = L :=
    integral_neg_log_withDensity_eq_setIntegral hf hg_meas (hX_meas 0) (hX_law 0)
  filter_upwards [hslln] with ω hω; rw [hexp] at hω
  have havg : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (-log (g (X i ω) z)))
      atTop (𝓝 L) := by simpa only [div_eq_inv_mul] using hω
  have h1 : Tendsto (fun m : ℕ ↦ splitCondEntropy1 m (fun k ↦ X k ω) g z) atTop (𝓝 L) :=
    havg.congr fun m ↦ by rw [splitCondEntropy1_def, Finset.sum_neg_distrib, mul_neg, neg_mul]
  have h2 : Tendsto (fun m : ℕ ↦ splitCondEntropy2 m (fun k ↦ X k ω) g z) atTop (𝓝 L) :=
    (tendsto_second_half_sum_of_tendsto_avg havg).congr fun m ↦ by
      rw [splitCondEntropy2_def, Finset.sum_neg_distrib, mul_neg, neg_mul]
  have h3 : Tendsto (fun m : ℕ ↦ crossFittedCondEntropy m (fun k ↦ X k ω) g g z) atTop (𝓝 L) := by
    have hhalf := (h1.add h2).const_mul (2⁻¹ : ℝ)
    simpa only [crossFittedCondEntropy_def, ← two_mul,
      inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using hhalf
  exact ⟨h1, h2, h3⟩
private lemma abs_inv_mul_sum_log_sub_lt {m : ℕ} (hm : 1 ≤ m) {m₀ δ : ℝ} (hm₀ : 0 < m₀) {s : Set ℝ}
    {Y : ℕ → ℝ} (hY : ∀ i, Y i ∈ s) {g f : ℝ → ℝ} (hg_lb : ∀ x ∈ s, m₀ ≤ g x)
    (hf_lb : ∀ x ∈ s, m₀ ≤ f x) (hunif : ∀ x ∈ s, |g x - f x| < m₀ * δ) :
    (m : ℝ)⁻¹ * |∑ i ∈ Finset.range m, (log (g (Y i)) - log (f (Y i)))| < δ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hlt : ∀ i ∈ Finset.range m, |log (g (Y i)) - log (f (Y i))| < δ := fun i _ ↦
    calc |log (g (Y i)) - log (f (Y i))|
        ≤ |g (Y i) - f (Y i)| / m₀ :=
          abs_log_sub_log_le_div hm₀ (hg_lb _ (hY i)) (hf_lb _ (hY i))
      _ < (m₀ * δ) / m₀ := div_lt_div_of_pos_right (hunif _ (hY i)) hm₀
      _ = δ := mul_div_cancel_left₀ δ hm₀.ne'
  have hsum : |∑ i ∈ Finset.range m, (log (g (Y i)) - log (f (Y i)))| < (m : ℝ) * δ :=
    (Finset.abs_sum_le_sum_abs _ _).trans_lt <| by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty hne hlt
  calc (m : ℝ)⁻¹ * |∑ i ∈ Finset.range m, (log (g (Y i)) - log (f (Y i)))|
      < (m : ℝ)⁻¹ * ((m : ℝ) * δ) := mul_lt_mul_of_pos_left hsum (inv_pos.mpr hm_pos)
    _ = δ := inv_mul_cancel_left₀ hm_pos.ne' δ
private lemma eventually_half_le_of_unif {S : Set ℝ} {f : ℝ → ℝ} {f_hat : ℕ → ℝ → ℝ}
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hf_lb : ∀ x ∈ S, m₀ ≤ f x)
    (hunif : ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ S, |f_hat m x - f x| < ε) :
    ∀ᶠ m in atTop, ∀ x ∈ S, m₀ / 2 ≤ f_hat m x := by
  filter_upwards [hunif (m₀ / 2) (half_pos hm₀)] with m hm x hx
  have h1 := (abs_sub_lt_iff.mp (hm x hx)).2
  linarith [hf_lb x hx]
private lemma tendsto_crossFittedCondEntropy_sub_oracle_zero {Z : Type*} {s : Set ℝ} {z : Z}
    {m₀ : ℝ} (hm₀ : 0 < m₀) {X : ℕ → ℝ} (hX : ∀ k, X k ∈ s) {f : ℝ → Z → ℝ}
    (hf_lb : ∀ x ∈ s, m₀ ≤ f x z) {f_hat₁ f_hat₂ : ℕ → ℝ → Z → ℝ}
    (hu₁ : ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ s, |f_hat₁ m x z - f x z| < ε)
    (hu₂ : ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ s, |f_hat₂ m x z - f x z| < ε) :
    Tendsto (fun m : ℕ ↦ crossFittedCondEntropy m X (f_hat₁ m) (f_hat₂ m) z -
      crossFittedCondEntropy m X f f z) atTop (𝓝 0) := by
  have hm₀' : 0 < m₀ / 2 := half_pos hm₀
  have hf_lb' : ∀ x ∈ s, m₀ / 2 ≤ f x z := fun x hx ↦ by linarith [hf_lb x hx]
  have hlb₁ : ∀ᶠ m in atTop, ∀ x ∈ s, m₀ / 2 ≤ f_hat₁ m x z :=
    eventually_half_le_of_unif hm₀ hf_lb hu₁
  have hlb₂ : ∀ᶠ m in atTop, ∀ x ∈ s, m₀ / 2 ≤ f_hat₂ m x z :=
    eventually_half_le_of_unif hm₀ hf_lb hu₂
  rw [Metric.tendsto_atTop]; intro ε hε
  have hev : ∀ᶠ m : ℕ in atTop, |crossFittedCondEntropy m X (f_hat₁ m) (f_hat₂ m) z -
      crossFittedCondEntropy m X f f z| < ε := by
    filter_upwards [Filter.eventually_ge_atTop 1, hlb₁, hlb₂,
      hu₁ ((m₀ / 2) * (ε / 2)) (by positivity), hu₂ ((m₀ / 2) * (ε / 2)) (by positivity)] with
      m hm h₁ h₂ hu₁' hu₂'
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht₁ : |splitCondEntropy1 m X (f_hat₂ m) z - splitCondEntropy1 m X f z| < ε / 2 := by
      rw [splitCondEntropy1_def, splitCondEntropy1_def, ← mul_sub, ← Finset.sum_sub_distrib,
        abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hm_pos)]
      exact abs_inv_mul_sum_log_sub_lt hm hm₀' hX h₂ hf_lb' hu₂'
    have ht₂ : |splitCondEntropy2 m X (f_hat₁ m) z - splitCondEntropy2 m X f z| < ε / 2 := by
      rw [splitCondEntropy2_def, splitCondEntropy2_def, ← mul_sub, ← Finset.sum_sub_distrib,
        abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hm_pos)]
      exact abs_inv_mul_sum_log_sub_lt hm hm₀' (fun i ↦ hX (m + i)) h₁ hf_lb' hu₁'
    rw [crossFittedCondEntropy_def, crossFittedCondEntropy_def]
    have hrew : 2⁻¹ * (splitCondEntropy1 m X (f_hat₂ m) z + splitCondEntropy2 m X (f_hat₁ m) z) -
        2⁻¹ * (splitCondEntropy1 m X f z + splitCondEntropy2 m X f z) =
        2⁻¹ * ((splitCondEntropy1 m X (f_hat₂ m) z - splitCondEntropy1 m X f z) +
          (splitCondEntropy2 m X (f_hat₁ m) z - splitCondEntropy2 m X f z)) := by ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith [abs_add_le (splitCondEntropy1 m X (f_hat₂ m) z - splitCondEntropy1 m X f z)
      (splitCondEntropy2 m X (f_hat₁ m) z - splitCondEntropy2 m X f z)]
  exact Filter.eventually_atTop.mp (hev.mono fun _ hm ↦ by simpa only [Real.dist_eq, sub_zero])
/-- **Erratum convergence theorem**: under pairwise-independent observations $X_k \sim
\mathcal{U}(0, 1)$ drawn from the marginal distribution of `errataCondDensity`, even with the exact
oracle conditional density $\hat{f}_1 = \hat{f}_2 = \mathrm{errataCondDensity}$, for every
$z \in [0, 1]$ with $z \ne \frac{1}{2}$ the unweighted split-and-fit estimator converges almost
surely to $-\int_0^1 \log(\mathrm{errataCondDensity}(x, z))\,\mathrm{d}x \ne H(X \mid Z = z)$. -/
theorem errata_tendsto_crossFittedCondEntropy_marginal_ne {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hz_ne : z ≠ 2⁻¹)
    (hX_meas : ∀ k, Measurable (X k)) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦
      ENNReal.ofReal (uniformCondDensity 0 1 x))) :
    (∀ᵐ ω ∂μ, Tendsto (fun m ↦
      crossFittedCondEntropy m (fun k ↦ X k ω) errataCondDensity errataCondDensity z) atTop
      (𝓝 (-∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z)))) ∧
    (∀ᵐ ω ∂μ, ¬ Tendsto (fun m ↦
      crossFittedCondEntropy m (fun k ↦ X k ω) errataCondDensity errataCondDensity z) atTop
      (𝓝 (condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) z))) := by
  have hunif : IsCondDensityOn (fun x (_ : ℝ) ↦ uniformCondDensity 0 1 x)
      (fun _ ↦ Set.Icc 0 1) z := isCondDensityOn_uniform_Icc_zero_one z
  have hlim := tendsto_split_and_crossFitted_const_ae hunif
    (isBoundedCondDensityOn_errataCondDensity hz) (measurable_errataCondDensity_left z)
    hX_meas hindep hX_law
  have hL : (∫ x in Set.Icc (0 : ℝ) 1, -log (errataCondDensity x z) * uniformCondDensity 0 1 x) =
      -∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [uniformCondDensity_of_mem zero_lt_one hx, sub_zero, inv_one, mul_one]
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ crossFittedCondEntropy m (fun k ↦ X k ω)
      errataCondDensity errataCondDensity z) atTop
      (𝓝 (-∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z))) := by
    filter_upwards [hlim] with ω hω; exact hL ▸ hω.2.2
  refine ⟨hae_lim, ?_⟩
  filter_upwards [hae_lim] with ω hω hcontra
  exact errata_unweighted_limit_ne_condDiffEntropy hz hz_ne (tendsto_nhds_unique hω hcontra)
/-- **General erratum convergence theorem for arbitrary uniformly consistent estimators**: under
pairwise-independent marginal observations $X_k \sim \mathcal{U}(0, 1)$, for every $z \in [0, 1]$
with $z \ne \frac{1}{2}$ and any split conditional density estimators $\hat{f}_1, \hat{f}_2$ that
converge uniformly on $[0, 1]$ to `errataCondDensity · z` a.s., the unweighted split-and-fit
estimator still converges almost surely to
$-\int_0^1 \log(\mathrm{errataCondDensity}(x, z))\,\mathrm{d}x \ne H(X \mid Z = z)$. -/
theorem errata_tendsto_crossFittedCondEntropy_marginal_ne_of_unif {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hz_ne : z ≠ 2⁻¹)
    (hX_meas : ∀ k, Measurable (X k)) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦
      ENNReal.ofReal (uniformCondDensity 0 1 x)))
    {f_hat₁ f_hat₂ : ℕ → Ω → ℝ → ℝ → ℝ}
    (hhat₁_unif : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |f_hat₁ m ω x z - errataCondDensity x z| < ε)
    (hhat₂_unif : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |f_hat₂ m ω x z - errataCondDensity x z| < ε) :
    (∀ᵐ ω ∂μ, Tendsto (fun m ↦
      crossFittedCondEntropy m (fun k ↦ X k ω) (f_hat₁ m ω) (f_hat₂ m ω) z) atTop
      (𝓝 (-∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z)))) ∧
    (∀ᵐ ω ∂μ, ¬ Tendsto (fun m ↦
      crossFittedCondEntropy m (fun k ↦ X k ω) (f_hat₁ m ω) (f_hat₂ m ω) z) atTop
      (𝓝 (condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) z))) := by
  have horacle :=
    (errata_tendsto_crossFittedCondEntropy_marginal_ne hz hz_ne hX_meas hindep hX_law).1
  have hmem := ae_forall_mem_support_of_withDensity (isCondDensityOn_uniform_Icc_zero_one z)
    hX_meas hX_law
  have hf_lb : ∀ x ∈ Set.Icc (0 : ℝ) 1, (3 / 4 : ℝ) ≤ errataCondDensity x z := fun x hx ↦
    (errataCondDensity_bounds hx hz).1
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ crossFittedCondEntropy m (fun k ↦ X k ω) (f_hat₁ m ω)
      (f_hat₂ m ω) z) atTop (𝓝 (-∫ x in Set.Icc (0 : ℝ) 1, log (errataCondDensity x z))) := by
    filter_upwards [horacle, hmem, hhat₁_unif, hhat₂_unif] with ω hω_or hω_mem hu₁ hu₂
    have hdiff := tendsto_crossFittedCondEntropy_sub_oracle_zero (by norm_num : (0 : ℝ) < 3 / 4)
      hω_mem hf_lb hu₁ hu₂
    simpa only [sub_add_cancel, zero_add] using hdiff.add hω_or
  refine ⟨hae_lim, ?_⟩
  filter_upwards [hae_lim] with ω hω hcontra
  exact errata_unweighted_limit_ne_condDiffEntropy hz hz_ne (tendsto_nhds_unique hω hcontra)
/-- Joint probability density $f_{X, Z}(x, z) = \mathbf{1}_{[0, 1]}(z)\, f(x \mid z)$ on
$\mathbb{R} \times \mathbb{R}$ associated with `errataCondDensity` and uniform $Z \sim
\mathcal{U}(0, 1)$. -/
def errataJointDensity (p : ℝ × ℝ) : ℝ :=
  if p.2 ∈ Set.Icc (0 : ℝ) 1 then errataCondDensity p.1 p.2 else 0
theorem errataJointDensity_def (p : ℝ × ℝ) : errataJointDensity p =
    if p.2 ∈ Set.Icc (0 : ℝ) 1 then errataCondDensity p.1 p.2 else 0 := rfl
@[simp, grind =] theorem errataJointDensity_apply (p : ℝ × ℝ) : errataJointDensity p =
    if p.2 ∈ Set.Icc (0 : ℝ) 1 then errataCondDensity p.1 p.2 else 0 := rfl
theorem errataJointDensity_nonneg (p : ℝ × ℝ) : 0 ≤ errataJointDensity p := by
  rw [errataJointDensity_def]; split_ifs with hp2
  · exact (isCondDensityOn_errataCondDensity hp2).nonneg p.1
  · exact le_rfl
/-- Conditional factorization of `errataJointDensity`: $f_{X, Z}(x, w) = f(x \mid w)\, f_Z(w)$
with marginal density $f_Z = \mathrm{uniformCondDensity}\ 0\ 1$ for all $x, w \in \mathbb{R}$. -/
theorem errataJointDensity_eq_mul_uniformCondDensity (x w : ℝ) :
    errataJointDensity (x, w) = errataCondDensity x w * uniformCondDensity 0 1 w := by
  rw [errataJointDensity_def]
  by_cases hw : w ∈ Set.Icc (0 : ℝ) 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h),
      uniformCondDensity_of_mem zero_lt_one hw, sub_zero, inv_one, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw),
      uniformCondDensity_of_notMem hw, mul_zero]
private lemma errataJointDensity_eq_indicator : errataJointDensity =
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
      (fun p : ℝ × ℝ ↦ 1 + (p.2 - 2⁻¹) * (p.1 - 2⁻¹)) := by
  ext ⟨x, z⟩; by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [errataJointDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h),
        errataCondDensity_of_mem hx z, Set.indicator_of_mem (Set.mem_prod.mpr ⟨hx, hz⟩)]
    · rw [errataJointDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h),
        errataCondDensity_of_notMem hx z,
        Set.indicator_of_notMem (fun h ↦ hx (Set.mem_prod.mp h).1)]
  · rw [errataJointDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
      Set.indicator_of_notMem (fun h ↦ hz (Set.mem_prod.mp h).2)]
private lemma errataJointDensity_swap (p : ℝ × ℝ) :
    errataJointDensity p.swap = errataJointDensity p := by
  rcases p with ⟨x, z⟩; rw [errataJointDensity_eq_indicator]; dsimp only [Prod.swap]
  by_cases h : x ∈ Set.Icc (0 : ℝ) 1 ∧ z ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨h.2, h.1⟩),
      Set.indicator_of_mem (Set.mem_prod.mpr h)]; ring
  · rw [Set.indicator_of_notMem (fun h' ↦ h ⟨(Set.mem_prod.mp h').2, (Set.mem_prod.mp h').1⟩),
      Set.indicator_of_notMem (fun h' ↦ h (Set.mem_prod.mp h'))]
private lemma measurable_errataJointDensity : Measurable errataJointDensity := by
  rw [errataJointDensity_eq_indicator]
  exact (continuous_const.add ((continuous_snd.sub continuous_const).mul
    (continuous_fst.sub continuous_const))).measurable.indicator
      (measurableSet_Icc.prod measurableSet_Icc)
/-- `errataJointDensity` is integrable with respect to Lebesgue measure on $\mathbb{R} \times
\mathbb{R}$. -/
theorem integrable_errataJointDensity : Integrable errataJointDensity (volume.prod volume) := by
  rw [errataJointDensity_eq_indicator,
    integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
  exact (continuous_const.add ((continuous_snd.sub continuous_const).mul
    (continuous_fst.sub continuous_const))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
private lemma integral_eq_one_of_isCondDensityOn {Z : Type*} {f : ℝ → Z → ℝ} {s : Z → Set ℝ}
    {z : Z} (hf : IsCondDensityOn f s z) : ∫ x, f x z = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx ↦ hf.eq_zero_of_notMem hx),
    hf.setIntegral_eq_one]
private lemma integrable_errataJointDensity_fst (z : ℝ) :
    Integrable (fun x ↦ errataJointDensity (x, z)) volume := by
  simp_rw [errataJointDensity_eq_mul_uniformCondDensity]
  by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
  · exact (isCondDensityOn_errataCondDensity hz).integrable.mul_const _
  · simp_rw [uniformCondDensity_of_notMem hz, mul_zero]; exact integrable_zero _ _ _
private lemma integral_errataJointDensity_fst (z : ℝ) :
    ∫ x, errataJointDensity (x, z) = uniformCondDensity 0 1 z := by
  simp_rw [errataJointDensity_eq_mul_uniformCondDensity, integral_mul_const]
  by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
  · rw [integral_eq_one_of_isCondDensityOn (isCondDensityOn_errataCondDensity hz), one_mul]
  · rw [uniformCondDensity_of_notMem hz, mul_zero]
/-- `errataJointDensity` integrates to $1$ over $\mathbb{R} \times \mathbb{R}$. -/
theorem integral_errataJointDensity_eq_one :
    ∫ p, errataJointDensity p ∂(volume.prod volume) = 1 := by
  rw [MeasureTheory.integral_prod_symm _ integrable_errataJointDensity]
  simp_rw [integral_errataJointDensity_fst]
  exact integral_eq_one_of_isCondDensityOn (f := fun x (_ : ℝ) ↦ uniformCondDensity 0 1 x)
    (isCondDensityOn_uniform_Icc_zero_one (1 : ℝ))
/-- The probability measure with density `errataJointDensity` on $\mathbb{R} \times \mathbb{R}$ is
a probability measure. -/
theorem isProbabilityMeasure_withDensity_errataJointDensity :
    IsProbabilityMeasure ((volume.prod volume).withDensity
      (fun p ↦ ENNReal.ofReal (errataJointDensity p))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_errataJointDensity
      (ae_of_all _ errataJointDensity_nonneg), integral_errataJointDensity_eq_one,
    ENNReal.ofReal_one]⟩
/-- Projecting the joint law of `errataJointDensity` onto the second coordinate yields the standard
uniform distribution $\mathcal{U}(0, 1)$. -/
theorem map_snd_withDensity_errataJointDensity :
    ((volume.prod volume).withDensity
      (fun p ↦ ENNReal.ofReal (errataJointDensity p))).map Prod.snd =
    volume.withDensity (fun z ↦ ENNReal.ofReal (uniformCondDensity 0 1 z)) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (hs.preimage measurable_snd),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage measurable_snd),
    ← lintegral_indicator hs,
    lintegral_prod_symm _ ((measurable_errataJointDensity.ennreal_ofReal.indicator
      (hs.preimage measurable_snd)).aemeasurable)]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ s
  · have hind : (fun x ↦ (Prod.snd ⁻¹' s).indicator
        (fun p ↦ ENNReal.ofReal (errataJointDensity p)) (x, z)) =
        fun x ↦ ENNReal.ofReal (errataJointDensity (x, z)) :=
      funext fun x ↦ Set.indicator_of_mem (show (x, z) ∈ Prod.snd ⁻¹' s from hz) _
    rw [hind, Set.indicator_of_mem hz,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_errataJointDensity_fst z)
        (ae_of_all _ fun x ↦ errataJointDensity_nonneg (x, z)), integral_errataJointDensity_fst]
  · have hind : (fun x ↦ (Prod.snd ⁻¹' s).indicator
        (fun p ↦ ENNReal.ofReal (errataJointDensity p)) (x, z)) = fun _ ↦ 0 :=
      funext fun x ↦ Set.indicator_of_notMem (show (x, z) ∉ Prod.snd ⁻¹' s from hz) _
    rw [hind, lintegral_zero, Set.indicator_of_notMem hz]
/-- Projecting the joint law of `errataJointDensity` onto the first coordinate yields the standard
uniform distribution $\mathcal{U}(0, 1)$. -/
theorem map_fst_withDensity_errataJointDensity :
    ((volume.prod volume).withDensity
      (fun p ↦ ENNReal.ofReal (errataJointDensity p))).map Prod.fst =
    volume.withDensity (fun x ↦ ENNReal.ofReal (uniformCondDensity 0 1 x)) := by
  set ν := (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (errataJointDensity p))
  have hswap : ν.map Prod.swap = ν := by
    ext s hs
    rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (hs.preimage measurable_swap),
      withDensity_apply _ hs, ← lintegral_indicator (hs.preimage measurable_swap),
      ← lintegral_indicator hs]
    conv_rhs =>
      rw [← Measure.prod_swap (μ := (volume : Measure ℝ)) (ν := volume),
        lintegral_map (measurable_errataJointDensity.ennreal_ofReal.indicator hs) measurable_swap]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p.swap ∈ s
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ Prod.swap ⁻¹' s from hp),
        errataJointDensity_swap]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ Prod.swap ⁻¹' s from hp)]
  calc ν.map Prod.fst = (ν.map Prod.swap).map Prod.snd := by
        rw [Measure.map_map measurable_snd measurable_swap]; rfl
    _ = ν.map Prod.snd := by rw [hswap]
    _ = volume.withDensity (fun x ↦ ENNReal.ofReal (uniformCondDensity 0 1 x)) :=
        map_snd_withDensity_errataJointDensity
/-- **Full joint-sample probability-space erratum counterexample**: on the canonical i.i.d. product
probability space `(ℕ → ℝ × ℝ, μ)` generated by `errataJointDensity`, the pairs `(X k, Z k)` are
i.i.d. with joint density `errataJointDensity` (factoring as `errataCondDensity x w *
uniformCondDensity 0 1 w`) and uniform marginals $X_k \sim \mathcal{U}(0, 1)$, $Z_k \sim
\mathcal{U}(0, 1)$, all standing regularity assumptions hold at the interior point
$z = 3 / 4 \in (0, 1)$ with the true marginal density `uniformCondDensity 0 1`, and yet for every
pair of uniformly consistent split conditional density estimators $\hat{f}_1, \hat{f}_2$ (and in
particular the oracle `errataCondDensity`), the unweighted cross-fitted estimator in Equation (7)
almost surely fails to converge to `condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1)
(3 / 4)`. -/
theorem exists_joint_sample_errata_counterexample :
    ∃ (μ : Measure (ℕ → ℝ × ℝ)) (X Z : ℕ → (ℕ → ℝ × ℝ) → ℝ),
      IsProbabilityMeasure μ ∧ (∀ k, Measurable (X k)) ∧ (∀ k, Measurable (Z k)) ∧
      (Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Z i ω)) (fun ω ↦ (X j ω, Z j ω)) μ) ∧
      (∀ k, μ.map (fun ω ↦ (X k ω, Z k ω)) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (errataJointDensity p))) ∧
      (∀ x w, errataJointDensity (x, w) = errataCondDensity x w * uniformCondDensity 0 1 w) ∧
      (Pairwise fun i j ↦ IndepFun (X i) (X j) μ) ∧
      (∀ k, μ.map (X k) = volume.withDensity (fun x ↦ ENNReal.ofReal (uniformCondDensity 0 1 x))) ∧
      (∀ k, μ.map (Z k) = volume.withDensity (fun z ↦ ENNReal.ofReal (uniformCondDensity 0 1 z))) ∧
      IsCondDensityOn errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4) ∧
      IsSmoothCondDensityAt (uniformCondDensity 0 1) errataCondDensity errataCondDensity
        (fun _ ↦ Set.Icc 0 1) (fun _ ↦ Set.Icc 0 1) (3 / 4) ∧
      ContDiffAt ℝ 2 (uniformCondDensity 0 1) (3 / 4) ∧
      IsBoundedCondDensityOn errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4) (3 / 4) (5 / 4) ∧
      HasFiniteLogSqCondMoment errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4) ∧
      (∀ (f_hat₁ f_hat₂ : ℕ → (ℕ → ℝ × ℝ) → ℝ → ℝ → ℝ),
        (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |f_hat₁ m ω x (3 / 4) - errataCondDensity x (3 / 4)| < ε) →
        (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |f_hat₂ m ω x (3 / 4) - errataCondDensity x (3 / 4)| < ε) →
        ∀ᵐ ω ∂μ, ¬ Tendsto (fun m ↦
          crossFittedCondEntropy m (fun k ↦ X k ω) (f_hat₁ m ω) (f_hat₂ m ω) (3 / 4)) atTop
          (𝓝 (condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4)))) ∧
      (∀ᵐ ω ∂μ, ¬ Tendsto (fun m ↦
        crossFittedCondEntropy m (fun k ↦ X k ω) errataCondDensity errataCondDensity (3 / 4)) atTop
        (𝓝 (condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4)))) := by
  let P_joint : Measure (ℝ × ℝ) :=
    (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (errataJointDensity p))
  have hP : IsProbabilityMeasure P_joint := isProbabilityMeasure_withDensity_errataJointDensity
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ P_joint)
  let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ (ω k).1
  let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ (ω k).2
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hindep_pair : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Z i ω)) (fun ω ↦ (X j ω, Z j ω)) μ := fun _ _ hij ↦
    (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ P_joint)
      (X := fun _ (p : ℝ × ℝ) ↦ p) (fun _ ↦ measurable_id)).indepFun hij
  have hpair_law : ∀ k, μ.map (fun ω ↦ (X k ω, Z k ω)) = P_joint := fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P_joint) k).map_eq
  have hindep_X : Pairwise fun i j ↦ IndepFun (X i) (X j) μ :=
    fun _ _ hij ↦ (hindep_pair hij).comp measurable_fst measurable_fst
  have hX_law : ∀ k, μ.map (X k) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (uniformCondDensity 0 1 x)) := fun k ↦ by
    change μ.map (Prod.fst ∘ Function.eval k) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply k), hpair_law k]
    exact map_fst_withDensity_errataJointDensity
  have hZ_law : ∀ k, μ.map (Z k) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (uniformCondDensity 0 1 z)) := fun k ↦ by
    change μ.map (Prod.snd ∘ Function.eval k) = _
    rw [← Measure.map_map measurable_snd (measurable_pi_apply k), hpair_law k]
    exact map_snd_withDensity_errataJointDensity
  have hz_ioo : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hz_icc : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hz_ne : (3 / 4 : ℝ) ≠ 2⁻¹ := by norm_num
  refine ⟨μ, X, Z, inferInstance, hX_meas, hZ_meas, hindep_pair, hpair_law,
    errataJointDensity_eq_mul_uniformCondDensity, hindep_X, hX_law, hZ_law,
    isCondDensityOn_errataCondDensity hz_icc, isSmoothCondDensityAt_errataCondDensity hz_ioo,
    contDiffAt_uniformCondDensity_of_mem_Ioo hz_ioo,
    isBoundedCondDensityOn_errataCondDensity hz_icc,
    hasFiniteLogSqCondMoment_errataCondDensity hz_icc,
    fun f_hat₁ f_hat₂ hu₁ hu₂ ↦ (errata_tendsto_crossFittedCondEntropy_marginal_ne_of_unif hz_icc
      hz_ne hX_meas hindep_X hX_law hu₁ hu₂).2,
    (errata_tendsto_crossFittedCondEntropy_marginal_ne hz_icc hz_ne hX_meas hindep_X hX_law).2⟩
/-- **Repaired strong consistency of the oracle split-and-fit conditional entropy estimator**: under
pairwise-independent observations $X_k$ drawn from the conditional distribution $f_X(\cdot \mid
\mathbf{z})$ satisfying `IsCondDensityOn` and `IsBoundedCondDensityOn`, `splitCondEntropy1`,
`splitCondEntropy2`, and `crossFittedCondEntropy` converge almost surely to `condDiffEntropy f_X
X_supp z` as $m \to \infty$. -/
theorem tendsto_crossFittedCondEntropy_true_ae {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z} {m₀ M₀ : ℝ}
    (hf : IsCondDensityOn f_X X_supp z) (hbdd : IsBoundedCondDensityOn f_X X_supp z m₀ M₀)
    (hf_meas : Measurable (fun x ↦ f_X x z)) {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦ ENNReal.ofReal (f_X x z))) :
    ∀ᵐ ω ∂μ, Tendsto (fun m ↦ splitCondEntropy1 m (fun k ↦ X k ω) f_X z) atTop
      (𝓝 (condDiffEntropy f_X X_supp z)) ∧
    Tendsto (fun m ↦ splitCondEntropy2 m (fun k ↦ X k ω) f_X z) atTop
      (𝓝 (condDiffEntropy f_X X_supp z)) ∧
    Tendsto (fun m ↦ crossFittedCondEntropy m (fun k ↦ X k ω) f_X f_X z) atTop
      (𝓝 (condDiffEntropy f_X X_supp z)) := by
  simpa only [← condDiffEntropy_def] using
    tendsto_split_and_crossFitted_const_ae hf hbdd hf_meas hX_meas hindep hX_law
/-- **Repaired strong consistency of the split-and-fit conditional entropy estimator**: under
pairwise-independent observations $X_k \sim f_X(\cdot \mid \mathbf{z})$ satisfying `IsCondDensityOn`
and `IsBoundedCondDensityOn`, if the split conditional density estimators converge uniformly on
$\mathcal{X}_{\mathbf{z}}$ to $f_X(\cdot \mid \mathbf{z})$ almost surely, then
`crossFittedCondEntropy` converges almost surely to `condDiffEntropy f_X X_supp z`. -/
theorem tendsto_crossFittedCondEntropy_ae {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z} {m₀ M₀ : ℝ} (hf :
    IsCondDensityOn f_X X_supp z) (hbdd : IsBoundedCondDensityOn f_X X_supp z m₀ M₀) (hf_meas :
    Measurable (fun x ↦ f_X x z)) {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep :
    Pairwise fun i j ↦ IndepFun (X i) (X j) μ) (hX_law : ∀ k, μ.map (X k) = volume.withDensity (fun
    x ↦ ENNReal.ofReal (f_X x z))) {f_hat₁ f_hat₂ : ℕ → Ω → ℝ → Z → ℝ} (hhat₁_unif : ∀ᵐ ω ∂μ, ∀ ε >
    0, ∀ᶠ m in atTop, ∀ x ∈ X_supp z, |f_hat₁ m ω x z - f_X x z| < ε) (hhat₂_unif : ∀ᵐ ω ∂μ, ∀ ε >
    0, ∀ᶠ m in atTop, ∀ x ∈ X_supp z, |f_hat₂ m ω x z - f_X x z| < ε) : ∀ᵐ ω ∂μ, Tendsto (fun m ↦
    crossFittedCondEntropy m (fun k ↦ X k ω) (f_hat₁ m ω) (f_hat₂ m ω) z) atTop (𝓝 (condDiffEntropy
    f_X X_supp z)) := by
  have horacle := tendsto_crossFittedCondEntropy_true_ae hf hbdd hf_meas hX_meas hindep hX_law
  have hmem_ae := ae_forall_mem_support_of_withDensity hf hX_meas hX_law
  filter_upwards [horacle, hmem_ae, hhat₁_unif, hhat₂_unif] with ω hω_or hω_mem hω_u₁ hω_u₂
  have hdiff := tendsto_crossFittedCondEntropy_sub_oracle_zero hbdd.m₀_pos hω_mem
    (fun _ hx ↦ hbdd.le_of_mem hx) hω_u₁ hω_u₂
  simpa only [sub_add_cancel, zero_add] using hdiff.add hω_or.2.2
/-- **Strong consistency of the cross-fitted pointwise conditional asymmetry estimator**: under
conditional sampling $X_k \sim f_X(\cdot \mid \mathbf{z})$ and $Y_k \sim f_Y(\cdot \mid \mathbf{z})$
and almost-sure uniform consistency of the split conditional density estimators, $\hat{C}_{X
\rightarrow Y \mid \mathbf{Z} = \mathbf{z}}$ converges almost surely to `pointwiseCondAsymmetry f_X
X_supp f_Y Y_supp z`. -/
theorem tendsto_crossFittedCondAsymmetry_ae {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f_X f_Y : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z} {m₀ M₀ : ℝ}
    (hf_X : IsCondDensityOn f_X X_supp z) (hbdd_X : IsBoundedCondDensityOn f_X X_supp z m₀ M₀)
    (hf_X_meas : Measurable (fun x ↦ f_X x z)) (hf_Y : IsCondDensityOn f_Y Y_supp z) (hbdd_Y :
    IsBoundedCondDensityOn f_Y Y_supp z m₀ M₀) (hf_Y_meas : Measurable (fun y ↦ f_Y y z)) {X Y : ℕ →
    Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k)) (hindep_X : Pairwise
    fun i j ↦ IndepFun (X i) (X j) μ) (hindep_Y : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ) (hX_law
    : ∀ k, μ.map (X k) = volume.withDensity (fun x ↦ ENNReal.ofReal (f_X x z))) (hY_law : ∀ k, μ.map
    (Y k) = volume.withDensity (fun y ↦ ENNReal.ofReal (f_Y y z))) {f_X₁ f_X₂ f_Y₁ f_Y₂ : ℕ → Ω → ℝ
    → Z → ℝ} (hX₁_unif : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ X_supp z, |f_X₁ m ω x z - f_X x z| <
    ε) (hX₂_unif : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ X_supp z, |f_X₂ m ω x z - f_X x z| < ε)
    (hY₁_unif : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ y ∈ Y_supp z, |f_Y₁ m ω y z - f_Y y z| < ε)
    (hY₂_unif : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ y ∈ Y_supp z, |f_Y₂ m ω y z - f_Y y z| < ε) : ∀ᵐ
    ω ∂μ, Tendsto (fun m ↦ crossFittedCondAsymmetry m (fun k ↦ X k ω) (fun k ↦ Y k ω) (f_X₁ m ω)
    (f_X₂ m ω) (f_Y₁ m ω) (f_Y₂ m ω) z) atTop (𝓝 (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z))
    := by
  have hX := tendsto_crossFittedCondEntropy_ae hf_X hbdd_X hf_X_meas hX_meas hindep_X hX_law
    hX₁_unif hX₂_unif
  have hY := tendsto_crossFittedCondEntropy_ae hf_Y hbdd_Y hf_Y_meas hY_meas hindep_Y hY_law
    hY₁_unif hY₂_unif
  filter_upwards [hX, hY] with ω hωX hωY; rw [pointwiseCondAsymmetry_def]; exact hωX.sub hωY
/-- **Joint non-vacuity witness for repaired conditional-sample strong consistency**: on the
canonical i.i.d. product probability space `(ℕ → ℝ, μ)` generated by the conditional law
`volume.withDensity (fun x ↦ ENNReal.ofReal (errataCondDensity x (3 / 4)))`, all hypotheses of
`tendsto_crossFittedCondEntropy_ae` hold simultaneously at the interior point $z = 3 / 4$ and
`crossFittedCondEntropy` converges almost surely to `condDiffEntropy errataCondDensity (fun _ ↦
Set.Icc 0 1) (3 / 4)`. -/
theorem exists_conditional_sample_consistency_witness :
    ∃ (μ : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure μ ∧ (∀ k, Measurable (X k)) ∧ (Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
      ∧ (∀ k, μ.map (X k) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (errataCondDensity x (3 / 4)))) ∧
      IsCondDensityOn errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4) ∧
      IsBoundedCondDensityOn errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4) (3 / 4) (5 / 4) ∧
      Measurable (fun x ↦ errataCondDensity x (3 / 4)) ∧
      (∀ (f_hat₁ f_hat₂ : ℕ → (ℕ → ℝ) → ℝ → ℝ → ℝ),
        (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |f_hat₁ m ω x (3 / 4) - errataCondDensity x (3 / 4)| < ε) →
        (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |f_hat₂ m ω x (3 / 4) - errataCondDensity x (3 / 4)| < ε) →
        ∀ᵐ ω ∂μ, Tendsto (fun m ↦
          crossFittedCondEntropy m (fun k ↦ X k ω) (f_hat₁ m ω) (f_hat₂ m ω) (3 / 4)) atTop
          (𝓝 (condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4)))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun m ↦
        crossFittedCondEntropy m (fun k ↦ X k ω) errataCondDensity errataCondDensity (3 / 4)) atTop
        (𝓝 (condDiffEntropy errataCondDensity (fun _ ↦ Set.Icc 0 1) (3 / 4)))) := by
  have hz_icc : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf := isCondDensityOn_errataCondDensity hz_icc
  have hbdd := isBoundedCondDensityOn_errataCondDensity hz_icc
  have hf_meas := measurable_errataCondDensity_left (3 / 4)
  let P_cond : Measure ℝ :=
    volume.withDensity (fun x ↦ ENNReal.ofReal (errataCondDensity x (3 / 4)))
  have hP : IsProbabilityMeasure P_cond := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
      integral_eq_one_of_isCondDensityOn hf, ENNReal.ofReal_one]⟩
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ P_cond)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ :=
    fun _ _ hij ↦ (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ P_cond)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).indepFun hij
  have hX_law : ∀ k, μ.map (X k) = P_cond := fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P_cond) k).map_eq
  refine ⟨μ, X, inferInstance, hX_meas, hindep, hX_law, hf, hbdd, hf_meas,
    fun _ _ hu₁ hu₂ ↦ tendsto_crossFittedCondEntropy_ae hf hbdd hf_meas hX_meas hindep hX_law
      hu₁ hu₂, ?_⟩
  exact (tendsto_crossFittedCondEntropy_true_ae hf hbdd hf_meas hX_meas hindep hX_law).mono
    fun _ hω ↦ hω.2.2
end Papers.arxiv_2502_10317
end
