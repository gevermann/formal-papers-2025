module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balint Negyesi, Cornelis W. Oosterlee, "A
   numerical Fourier cosine expansion method with higher order Taylor schemes for fully coupled
   FBSDEs", arXiv:2501.10988, https://arxiv.org/abs/2501.10988. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.WeightedWienerIncrement.Moments
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2501_10988.Discretization

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Gaussian Integration by Parts for Time-Weighted Wiener Increments and Scheme Inclusion

Formalizes the stochastic integration-by-parts identities for time-weighted Brownian increments and
the inclusion of the Crisan–Manolarakis backward discretization in the generalized Zhao–Li–Zhang
$\theta$-scheme from Section 3 of Balint Negyesi and Cornelis W. Oosterlee, *"A numerical Fourier
cosine expansion method with higher order Taylor schemes for fully coupled FBSDEs"*
(`arXiv:2501.10988v1`):

1. **Centered and uncentered weighted increments**: `uncenteredWeightedWienerIncrement`
   ($\int_{t_0}^{t_1} s\,\mathrm{d}W_s = \Delta B_n + t_0\,\Delta W_n$), its Paley–Wiener–Zygmund
   pathwise formula, and its $L^2$ Wiener integral representation on `(0, t₁]`.
2. **Moments, joint Gaussian law, covariance matrix, and orthogonal residual**: variances and
   cross-covariance of $(\Delta B_n, \Delta W_n)$, joint Gaussianity, `crisanJointCovMatrix`
   ($\det \Sigma = (\Delta t)^4 / 12$, positive definiteness), independence of
   `weightedWienerResidual` ($\Delta B_n - \frac{\Delta t_n}{2}\Delta W_n$, variance
   $(\Delta t_n)^3 / 12$) from $\Delta W_n$, and joint independence from $\mathcal{F}_{t_0}$.
3. **Unconditional and conditional Gaussian integration by parts**: for all measurable
   $g \in L^2(\mathcal{N}(0, t_1 - t_0))$ (without radial-decay assumptions), centered prefactor
   $(t_1 - t_0) / 2 = \mathrm{Cov}[\Delta B_n, \Delta W_n] / \mathrm{Var}[\Delta W_n]$, uncentered
   prefactor $(t_1 - t_0) / 2 + t_0$, and $\mathcal{F}_{t_0}$-conditional forms for
   `secondOrderTaylorStep`.
4. **Sharpness counterexample and scheme inclusion**: smooth radially decaying witness
   $v(y) = y \exp(-y^2 / 2)$ at $t_n = 1 / 2 > 0$ refuting omission of $+ t_n$, and exact inclusion
   of `crisanManolarakisZStep` in `zhaoThetaZStep` for $\theta_1 = 1/2$, $\theta_3 = 1 - \theta_2$,
   $\theta_4 = 0$.

## Main declarations

* `Papers.arxiv_2501_10988.uncenteredWeightedWienerIncrement`,
  `Papers.arxiv_2501_10988.uncenteredWeightedWienerIncrement_eq_sub_integral`,
  `Papers.arxiv_2501_10988.uncenteredWeightedWienerIncrement_ae_eq_wienerIntegralL2`.
* `Papers.arxiv_2501_10988.variance_wienerIncrement`,
  `Papers.arxiv_2501_10988.variance_weightedWienerIncrement`,
  `Papers.arxiv_2501_10988.covariance_weightedWienerIncrement_wienerIncrement`,
  `Papers.arxiv_2501_10988.hasGaussianLaw_weightedWienerIncrement_prod_wienerIncrement`.
* `Papers.arxiv_2501_10988.crisanJointCovMatrix`,
  `Papers.arxiv_2501_10988.isSymm_crisanJointCovMatrix`,
  `Papers.arxiv_2501_10988.det_crisanJointCovMatrix`,
  `Papers.arxiv_2501_10988.posDef_crisanJointCovMatrix`,
  `Papers.arxiv_2501_10988.crisanJointCovMatrix_eq_covariance`.
* `Papers.arxiv_2501_10988.weightedWienerResidual`,
  `Papers.arxiv_2501_10988.integral_weightedWienerResidual_eq_zero`,
  `Papers.arxiv_2501_10988.variance_weightedWienerResidual`,
  `Papers.arxiv_2501_10988.indepFun_weightedWienerResidual_wienerIncrement`,
  `Papers.arxiv_2501_10988.stronglyMeasurable_iSup_comap_weightedWienerIncrement_prod`,
  `Papers.arxiv_2501_10988.indep_weightedWienerIncrement_prod_wienerIncrement`.
* `Papers.arxiv_2501_10988.integral_weightedWienerIncrement_mul_comp_wienerIncrement`,
  `Papers.arxiv_2501_10988.covariance_div_variance_wienerIncrement`,
  `Papers.arxiv_2501_10988.integral_weightedWienerIncrement_mul_eq_cov_div_var`,
  `Papers.arxiv_2501_10988.integral_uncenteredWeightedWienerIncrement_mul_comp_wienerIncrement`,
  `Papers.arxiv_2501_10988.integral_uncenteredWeightedWienerIncrement_zero_mul_comp`,
  `Papers.arxiv_2501_10988.condExp_weightedWienerIncrement_mul_secondOrderTaylor_ae_eq`,
  `Papers.arxiv_2501_10988.condExp_weightedWienerIncrement_mul_secondOrderTaylor_gaussianReal`,
  `Papers.arxiv_2501_10988.condExp_uncenteredWeightedWienerIncrement_mul_secondOrderTaylor_ae_eq`
  (and `_gaussianReal`).
* `Papers.arxiv_2501_10988.exists_crisan_uncentered_ibp_counterexample`,
  `Papers.arxiv_2501_10988.isZhaoThetaParam_crisanInclusion`,
  `Papers.arxiv_2501_10988.crisanManolarakis_yStep_eq_zhaoThetaYRhs`,
  `Papers.arxiv_2501_10988.crisanManolarakis_in_zhaoTheta_gaussianReal`,
  `Papers.arxiv_2501_10988.crisanManolarakis_in_zhaoTheta_ae_eq`.

## Source correspondence

Corresponds to Section 3 (lines 358–409) and Section 2.2 (lines 186–219) of
`main.tex` (`arXiv:2501.10988v1`):
* `\label{eq:crisan_scheme}` and `\label{eq:crisan:conditional_expectation}`:
  `uncenteredWeightedWienerIncrement`, `uncenteredWeightedWienerIncrement_eq_sub_integral`,
  `uncenteredWeightedWienerIncrement_ae_eq_wienerIntegralL2`.
* `\label{eq:crisan:moments}` (lines 375–383): `variance_weightedWienerIncrement`,
  `covariance_weightedWienerIncrement_wienerIncrement`,
  `hasGaussianLaw_weightedWienerIncrement_prod_wienerIncrement`,
  `crisanJointCovMatrix`, `det_crisanJointCovMatrix`, `posDef_crisanJointCovMatrix`,
  `crisanJointCovMatrix_eq_covariance`, `weightedWienerResidual`,
  `indepFun_weightedWienerResidual_wienerIncrement`,
  `indep_weightedWienerIncrement_prod_wienerIncrement`.
* `\label{prop:crisan_in_zhao}`, and
  `\label{eq:crisan:integration-by-parts}` (lines 363–406):
  `integral_weightedWienerIncrement_mul_comp_wienerIncrement`,
  `integral_weightedWienerIncrement_mul_eq_cov_div_var`,
  `integral_uncenteredWeightedWienerIncrement_mul_comp_wienerIncrement`,
  `condExp_weightedWienerIncrement_mul_secondOrderTaylor_ae_eq`,
  `condExp_uncenteredWeightedWienerIncrement_mul_secondOrderTaylor_ae_eq`,
  `crisanManolarakis_in_zhaoTheta_gaussianReal`, `crisanManolarakis_in_zhaoTheta_ae_eq`.

## Formalization Notes

In `arXiv:2501.10988v1` (Section 3, lines 363–406):
* **Centered vs. uncentered stochastic integral at $t_n > 0$**:
  `\label{eq:crisan:integration-by-parts:result}` (`main.tex`, line 366) writes the uncentered
  integral $\int_{t_n}^{t_{n+1}} s\,\mathrm{d}W_s$ on the left-hand side with factor
  $\frac{\Delta t_n}{2}$ on the right-hand side, which is the factor proved in
  `\label{eq:crisan:integration-by-parts}` (line 373) for $\Delta B_n = \int_{t_n}^{t_{n+1}}
  (s - t_n)\,\mathrm{d}W_s$. Since $\int_{t_n}^{t_{n+1}} s\,\mathrm{d}W_s = \Delta B_n +
  t_n\,\Delta W_n$, factor $\frac{\Delta t_n}{2}$ holds for $\Delta B_n$ at all $t_n \ge 0$ and for
  the uncentered integral at $t_n = 0$, whereas at $t_n > 0$ the uncentered integral has factor
  $\frac{\Delta t_n}{2} + t_n$ (`exists_crisan_uncentered_ibp_counterexample`), which cancels
  $+ 6 t_n$ in `\label{eq:crisan_scheme}` (line 208) to establish the scheme inclusion of
  `\label{prop:crisan_in_zhao}` for all $t_n \ge 0$.
* **Bivariate Gaussian density display**: in `\label{eq:appendix:integration-by-parts:step1}` and
  lines 389–399 (`main.tex`), the quadratic form omits division by $(\Delta t_n)^4 / 12$, the
  normalizer writes $2\pi (\Delta t_n)^4 / 12$ for $2\pi \sqrt{(\Delta t_n)^4 / 12}$, and lines
  389–397 write $\Delta t_n \xi^2$ for $\Delta t_n \eta^2$; orthogonal projection via
  `weightedWienerResidual` proves `\label{eq:crisan:integration-by-parts}` directly on $L^2$.
-/

@[expose] public section

namespace Papers.arxiv_2501_10988

open MeasureTheory Filter Set Finset ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

/-! ### 1. Centered and uncentered time-weighted Wiener increments -/

section PathwiseIncrements

variable {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)

/-- Uncentered first-order time-weighted Wiener increment
$\int_{t_0}^{t_1} s\,\mathrm{d}W_s = \Delta B_n + t_0\,\Delta W_n$ over $[t_0, t_1]$. -/
noncomputable def uncenteredWeightedWienerIncrement (t₀ t₁ : ℝ≥0) (ω : Ω) : ℝ :=
  weightedWienerIncrement W t₀ t₁ ω + (t₀ : ℝ) * wienerIncrement W t₀ t₁ ω
lemma uncenteredWeightedWienerIncrement_def (t₀ t₁ : ℝ≥0) :
    uncenteredWeightedWienerIncrement W t₀ t₁ =
      fun ω ↦ weightedWienerIncrement W t₀ t₁ ω + (t₀ : ℝ) * wienerIncrement W t₀ t₁ ω := rfl
@[simp, grind =]
theorem uncenteredWeightedWienerIncrement_apply (t₀ t₁ : ℝ≥0) (ω : Ω) :
    uncenteredWeightedWienerIncrement W t₀ t₁ ω =
      weightedWienerIncrement W t₀ t₁ ω + (t₀ : ℝ) * wienerIncrement W t₀ t₁ ω := rfl
/-- Zero-increment identity for `uncenteredWeightedWienerIncrement`. -/
theorem uncenteredWeightedWienerIncrement_self (t₀ : ℝ≥0) (ω : Ω) :
    uncenteredWeightedWienerIncrement W t₀ t₀ ω = 0 := by
  rw [uncenteredWeightedWienerIncrement_apply, weightedWienerIncrement_self, wienerIncrement_self,
    mul_zero, add_zero]
/-- Reduction of `uncenteredWeightedWienerIncrement` to `weightedWienerIncrement` at $t_0 = 0$. -/
theorem uncenteredWeightedWienerIncrement_zero_left (t₁ : ℝ≥0) (ω : Ω) :
    uncenteredWeightedWienerIncrement W 0 t₁ ω = weightedWienerIncrement W 0 t₁ ω := by
  rw [uncenteredWeightedWienerIncrement_apply, NNReal.coe_zero, zero_mul, add_zero]

/-- Pathwise Paley–Wiener–Zygmund formula
$\int_{t_0}^{t_1} s\,\mathrm{d}W_s(\omega) = t_1 W_{t_1}(\omega) - t_0 W_{t_0}(\omega) -
\int_{t_0}^{t_1} W_r(\omega)\,\mathrm{d}r$. -/
theorem uncenteredWeightedWienerIncrement_eq_sub_integral (t₀ t₁ : ℝ≥0) (ω : Ω) :
    uncenteredWeightedWienerIncrement W t₀ t₁ ω =
      (t₁ : ℝ) * W t₁ ω - (t₀ : ℝ) * W t₀ ω - ∫ r in (t₀ : ℝ)..(t₁ : ℝ), W r.toNNReal ω := by
  rw [uncenteredWeightedWienerIncrement_apply, weightedWienerIncrement_apply,
    wienerIncrement_apply, smul_eq_mul]; ring

/-- Orthogonal Gaussian regression residual $\Delta B_n - \frac{t_1 - t_0}{2}\,\Delta W_n$. -/
noncomputable def weightedWienerResidual (t₀ t₁ : ℝ≥0) (ω : Ω) : ℝ :=
  weightedWienerIncrement W t₀ t₁ ω - (((t₁ : ℝ) - t₀) / 2) * wienerIncrement W t₀ t₁ ω
lemma weightedWienerResidual_def (t₀ t₁ : ℝ≥0) : weightedWienerResidual W t₀ t₁ = fun ω ↦
    weightedWienerIncrement W t₀ t₁ ω - (((t₁ : ℝ) - t₀) / 2) * wienerIncrement W t₀ t₁ ω := rfl
@[simp, grind =]
theorem weightedWienerResidual_apply (t₀ t₁ : ℝ≥0) (ω : Ω) : weightedWienerResidual W t₀ t₁ ω =
    weightedWienerIncrement W t₀ t₁ ω - (((t₁ : ℝ) - t₀) / 2) * wienerIncrement W t₀ t₁ ω := rfl
/-- Zero-increment identity for `weightedWienerResidual`. -/
theorem weightedWienerResidual_self (t₀ : ℝ≥0) (ω : Ω) :
    weightedWienerResidual W t₀ t₀ ω = 0 := by
  rw [weightedWienerResidual_apply, weightedWienerIncrement_self, wienerIncrement_self,
    mul_zero, sub_zero]

/-- Orthogonal regression decomposition of `weightedWienerIncrement`. -/
theorem weightedWienerIncrement_eq_residual_add (t₀ t₁ : ℝ≥0) (ω : Ω) :
    weightedWienerIncrement W t₀ t₁ ω =
      weightedWienerResidual W t₀ t₁ ω + (((t₁ : ℝ) - t₀) / 2) * wienerIncrement W t₀ t₁ ω := by
  rw [weightedWienerResidual_apply]; ring

end PathwiseIncrements

/-! ### 2. Moments, joint bivariate Gaussian law, covariance matrix, and orthogonal residual -/

section MomentsAndResidual

private noncomputable def centeredKernelLp (t₀ t₁ : ℝ≥0) : Lp ℝ 2 (timeMeasure t₁) :=
  (MemLp.indicator (s := Set.Ioc t₀ t₁) measurableSet_Ioc.nullMeasurableSet
    (IsPreBrownianReal.memLp_continuous_timeMeasure t₁
      (by fun_prop : Continuous fun u : ℝ≥0 ↦ (u : ℝ) - t₀))).toLp
    ((Set.Ioc t₀ t₁).indicator fun u : ℝ≥0 ↦ (u : ℝ) - t₀)
private lemma coeFn_centeredKernelLp (t₀ t₁ : ℝ≥0) : ⇑(centeredKernelLp t₀ t₁) =ᵐ[timeMeasure t₁]
    fun r : ℝ≥0 ↦ (Set.Ioc t₀ t₁).indicator (fun u : ℝ≥0 ↦ (u : ℝ) - t₀) r := MemLp.coeFn_toLp _
private noncomputable def unitIncrementLp (t₀ t₁ : ℝ≥0) : Lp ℝ 2 (timeMeasure t₁) :=
  indicatorConstLp 2 (s := Set.Ioc t₀ t₁) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
private noncomputable def residualKernelLp (t₀ t₁ : ℝ≥0) : Lp ℝ 2 (timeMeasure t₁) :=
  centeredKernelLp t₀ t₁ - (((t₁ : ℝ) - t₀) / 2) • unitIncrementLp t₀ t₁

private lemma wienerIncrement_ae_eq_wienerIntegralL2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W P) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    wienerIncrement W t₀ t₁ =ᵐ[P] ⇑(hB.wienerIntegralL2 t₁ (unitIncrementLp t₀ t₁)) := by
  rw [show hB.wienerIntegralL2 t₁ (unitIncrementLp t₀ t₁) = hB.toL2 t₁ - hB.toL2 t₀ by
    simpa [unitIncrementLp, min_eq_left ht] using
      hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le t₁ ht 1]
  filter_upwards [Lp.coeFn_sub (hB.toL2 t₁) (hB.toL2 t₀), hB.coeFn_toL2 t₁, hB.coeFn_toL2 t₀]
    with ω hsub h₁ h₀ using by rw [wienerIncrement_apply, hsub, Pi.sub_apply, h₁, h₀]

private lemma weightedWienerResidual_ae_eq_wienerIntegralL2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω)) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    weightedWienerResidual W t₀ t₁ =ᵐ[P] ⇑(hB.wienerIntegralL2 t₁ (residualKernelLp t₀ t₁)) := by
  rw [show hB.wienerIntegralL2 t₁ (residualKernelLp t₀ t₁) =
      hB.wienerIntegralL2 t₁ (centeredKernelLp t₀ t₁) -
        (((t₁ : ℝ) - t₀) / 2) • hB.wienerIntegralL2 t₁ (unitIncrementLp t₀ t₁) by
    rw [residualKernelLp, map_sub, map_smul]]
  filter_upwards [
    hB.weightedWienerIncrement_ae_eq_wienerIntegralL2 hc ht (coeFn_centeredKernelLp t₀ t₁),
    wienerIncrement_ae_eq_wienerIntegralL2 hB ht,
    Lp.coeFn_sub (hB.wienerIntegralL2 t₁ (centeredKernelLp t₀ t₁))
      ((((t₁ : ℝ) - t₀) / 2) • hB.wienerIntegralL2 t₁ (unitIncrementLp t₀ t₁)),
    Lp.coeFn_smul (((t₁ : ℝ) - t₀) / 2) (hB.wienerIntegralL2 t₁ (unitIncrementLp t₀ t₁))]
    with ω hw hinc hsub hsm
  rw [weightedWienerResidual_apply, hw, hinc, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]

private lemma memLp_wienerIncrement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W P) (t₀ t₁ : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (wienerIncrement W t₀ t₁) p P := by
  rw [wienerIncrement_def]; exact (hB.memLp_eval t₁ hp).sub (hB.memLp_eval t₀ hp)
private lemma memLp_weightedWienerResidual_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω))
    {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) : MemLp (weightedWienerResidual W t₀ t₁) 2 P := by
  rw [weightedWienerResidual_def]
  exact (hB.memLp_weightedWienerIncrement hc ht (by simp)).sub
    ((memLp_wienerIncrement hB t₀ t₁ (by simp)).const_mul _)
private lemma integrable_fun_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun ω ↦ f ω * g ω) P :=
  hf.integrable_mul hg
private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (hX : X₁ =ᵐ[P] X₂) (hY : Y₁ =ᵐ[P] Y₂) :
    cov[X₁, Y₁; P] = cov[X₂, Y₂; P] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  exact integral_congr_ae (by filter_upwards [hX, hY] with ω hx hy; rw [hx, hy])
private lemma variance_eq_integral_sq_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (h0 : ∫ ω, X ω ∂P = 0) :
    Var[X; P] = ∫ ω, X ω ^ 2 ∂P := by
  rw [← covariance_self hX.aemeasurable, covariance_eq_sub hX hX, h0, mul_zero, sub_zero]
  exact integral_congr_ae (.of_forall fun _ ↦ (sq _).symm)

section PreBrownianMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Paley–Wiener–Zygmund $L^2$ identification of `uncenteredWeightedWienerIncrement` with the
deterministic Wiener integral of $r \mapsto r \cdot \mathbf{1}_{(t_0, t_1]}(r)$ on `(0, t₁]`. -/
theorem uncenteredWeightedWienerIncrement_ae_eq_wienerIntegralL2
    (hB : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω))
    {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) {uLp : Lp ℝ 2 (timeMeasure t₁)}
    (huLp : ⇑uLp =ᵐ[timeMeasure t₁]
      fun r : ℝ≥0 ↦ (Set.Ioc t₀ t₁).indicator (fun u : ℝ≥0 ↦ (u : ℝ)) r) :
    uncenteredWeightedWienerIncrement W t₀ t₁ =ᵐ[P] ⇑(hB.wienerIntegralL2 t₁ uLp) := by
  have hu_decomp : uLp = centeredKernelLp t₀ t₁ + (t₀ : ℝ) • unitIncrementLp t₀ t₁ := by
    apply Lp.ext
    filter_upwards [huLp,
      Lp.coeFn_add (centeredKernelLp t₀ t₁) ((t₀ : ℝ) • unitIncrementLp t₀ t₁),
      coeFn_centeredKernelLp t₀ t₁, Lp.coeFn_smul (t₀ : ℝ) (unitIncrementLp t₀ t₁),
      indicatorConstLp_coeFn (μ := timeMeasure t₁) (p := 2) (s := Set.Ioc t₀ t₁)
        (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
      with r hu hadd hc_ker hsm hind
    rw [hu, hadd, Pi.add_apply, hc_ker, hsm, Pi.smul_apply, smul_eq_mul]
    dsimp only [unitIncrementLp]; rw [hind]; by_cases hr : r ∈ Set.Ioc t₀ t₁ <;> simp [hr]
  rw [show hB.wienerIntegralL2 t₁ uLp = hB.wienerIntegralL2 t₁ (centeredKernelLp t₀ t₁) +
      (t₀ : ℝ) • hB.wienerIntegralL2 t₁ (unitIncrementLp t₀ t₁) by
    rw [hu_decomp, map_add, map_smul]]
  filter_upwards [
    hB.weightedWienerIncrement_ae_eq_wienerIntegralL2 hc ht (coeFn_centeredKernelLp t₀ t₁),
    wienerIncrement_ae_eq_wienerIntegralL2 hB ht,
    Lp.coeFn_add (hB.wienerIntegralL2 t₁ (centeredKernelLp t₀ t₁))
      ((t₀ : ℝ) • hB.wienerIntegralL2 t₁ (unitIncrementLp t₀ t₁)),
    Lp.coeFn_smul (t₀ : ℝ) (hB.wienerIntegralL2 t₁ (unitIncrementLp t₀ t₁))]
    with ω hw hinc hadd hsm
  rw [uncenteredWeightedWienerIncrement_apply, hw, hinc, hadd, Pi.add_apply, hsm, Pi.smul_apply,
    smul_eq_mul]

/-- Variance of `wienerIncrement W t₀ t₁` for $t_0 \le t_1$ equals $(t_1 : \mathbb{R}) - t_0$. -/
theorem variance_wienerIncrement (hB : IsPreBrownianReal W P) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    Var[wienerIncrement W t₀ t₁; P] = (t₁ : ℝ) - t₀ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [variance_eq_integral_sq_of_mean_zero (memLp_wienerIncrement hB t₀ t₁
    (p := 2) (by simp)) (hB.integral_wienerIncrement_eq_zero t₀ t₁)]
  exact PaperLib.ProbabilityTheory.IsPreBrownianReal.integral_sq_wienerIncrement hB ht

/-- Variance of `weightedWienerIncrement W t₀ t₁` for $t_0 \le t_1$ equals $(t_1 - t_0)^3 / 3$. -/
theorem variance_weightedWienerIncrement (hB : IsPreBrownianReal W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω)) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    Var[weightedWienerIncrement W t₀ t₁; P] = ((t₁ : ℝ) - t₀) ^ 3 / 3 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [variance_eq_integral_sq_of_mean_zero (hB.memLp_weightedWienerIncrement hc ht
    (p := 2) (by simp)) (hB.integral_weightedWienerIncrement_eq_zero hc ht)]
  exact PaperLib.ProbabilityTheory.IsPreBrownianReal.integral_sq_weightedWienerIncrement hB hc ht

/-- Covariance between `weightedWienerIncrement W t₀ t₁` and `wienerIncrement W t₀ t₁` for
$t_0 \le t_1$ equals $(t_1 - t_0)^2 / 2$. -/
theorem covariance_weightedWienerIncrement_wienerIncrement (hB : IsPreBrownianReal W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω)) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    cov[weightedWienerIncrement W t₀ t₁, wienerIncrement W t₀ t₁; P] =
      ((t₁ : ℝ) - t₀) ^ 2 / 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [covariance_eq_sub (hB.memLp_weightedWienerIncrement hc ht (p := 2) (by simp))
      (memLp_wienerIncrement hB t₀ t₁ (p := 2) (by simp)),
    hB.integral_weightedWienerIncrement_eq_zero hc ht, zero_mul, sub_zero]
  simp_rw [Pi.mul_apply, mul_comm (weightedWienerIncrement W t₀ t₁ _) (wienerIncrement W t₀ t₁ _)]
  exact hB.integral_wienerIncrement_mul_weightedWienerIncrement hc ht

/-- Joint bivariate Gaussian law of `(weightedWienerIncrement W t₀ t₁, wienerIncrement W t₀ t₁)`
on $\mathbb{R} \times \mathbb{R}$ for $t_0 \le t_1$. -/
theorem hasGaussianLaw_weightedWienerIncrement_prod_wienerIncrement (hB : IsPreBrownianReal W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω)) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    HasGaussianLaw (fun ω ↦ (weightedWienerIncrement W t₀ t₁ ω, wienerIncrement W t₀ t₁ ω)) P := by
  refine (hB.hasGaussianLaw_prod_wienerIntegralL2 t₁ (centeredKernelLp t₀ t₁)
    (unitIncrementLp t₀ t₁)).congr ?_
  filter_upwards [
    hB.weightedWienerIncrement_ae_eq_wienerIntegralL2 hc ht (coeFn_centeredKernelLp t₀ t₁),
    wienerIncrement_ae_eq_wienerIntegralL2 hB ht] with ω hw hinc using by rw [hw, hinc]

/-- `weightedWienerResidual W t₀ t₁` has mean zero ($t_0 \le t_1$). -/
theorem integral_weightedWienerResidual_eq_zero (hB : IsPreBrownianReal W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω)) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    ∫ ω, weightedWienerResidual W t₀ t₁ ω ∂P = 0 := by
  rw [integral_congr_ae (weightedWienerResidual_ae_eq_wienerIntegralL2 hB hc ht)]
  exact hB.integral_wienerIntegralL2_eq_zero t₁ _

/-- Exact residual variance $\mathrm{Var}[\Delta B_n - \frac{t_1 - t_0}{2}\Delta W_n] =
(t_1 - t_0)^3 / 12$ for $t_0 \le t_1$. -/
theorem variance_weightedWienerResidual (hB : IsPreBrownianReal W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω)) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    Var[weightedWienerResidual W t₀ t₁; P] = ((t₁ : ℝ) - t₀) ^ 3 / 12 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hw := hB.memLp_weightedWienerIncrement hc ht (p := 2) (by simp)
  have hinc := memLp_wienerIncrement hB t₀ t₁ (p := 2) (by simp)
  let c : ℝ := ((t₁ : ℝ) - t₀) / 2
  have hcross := integrable_fun_mul hinc hw
  have hsub_int : Integrable (fun ω ↦ (weightedWienerIncrement W t₀ t₁ ω) ^ 2 -
      (2 * c) * (wienerIncrement W t₀ t₁ ω * weightedWienerIncrement W t₀ t₁ ω)) P :=
    hw.integrable_sq.sub (hcross.const_mul (2 * c))
  rw [variance_eq_integral_sq_of_mean_zero (memLp_weightedWienerResidual_two hB hc ht)
      (integral_weightedWienerResidual_eq_zero hB hc ht),
    show (fun ω ↦ (weightedWienerResidual W t₀ t₁ ω) ^ 2) = fun ω ↦
        ((weightedWienerIncrement W t₀ t₁ ω) ^ 2 -
          (2 * c) * (wienerIncrement W t₀ t₁ ω * weightedWienerIncrement W t₀ t₁ ω)) +
          c ^ 2 * (wienerIncrement W t₀ t₁ ω) ^ 2 by
      ext ω; rw [weightedWienerResidual_apply]; ring,
    integral_add hsub_int (hinc.integrable_sq.const_mul (c ^ 2)),
    integral_sub hw.integrable_sq (hcross.const_mul (2 * c)),
    integral_const_mul, integral_const_mul,
    PaperLib.ProbabilityTheory.IsPreBrownianReal.integral_sq_weightedWienerIncrement hB hc ht,
    hB.integral_wienerIncrement_mul_weightedWienerIncrement hc ht,
    PaperLib.ProbabilityTheory.IsPreBrownianReal.integral_sq_wienerIncrement hB ht]
  dsimp only [c]; ring

/-- Stochastic independence of `weightedWienerResidual W t₀ t₁` and `wienerIncrement W t₀ t₁` for
$t_0 \le t_1$. -/
theorem indepFun_weightedWienerResidual_wienerIncrement (hB : IsPreBrownianReal W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω)) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    IndepFun (weightedWienerResidual W t₀ t₁) (wienerIncrement W t₀ t₁) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hcov_ker : ⟪centeredKernelLp t₀ t₁, unitIncrementLp t₀ t₁⟫_ℝ = ((t₁ : ℝ) - t₀) ^ 2 / 2 := by
    rw [← hB.covariance_wienerIntegralL2 t₁, covariance_congr_ae
      (hB.weightedWienerIncrement_ae_eq_wienerIntegralL2 hc ht (coeFn_centeredKernelLp t₀ t₁)).symm
      (wienerIncrement_ae_eq_wienerIntegralL2 hB ht).symm]
    exact covariance_weightedWienerIncrement_wienerIncrement hB hc ht
  have hvar_unit : ⟪unitIncrementLp t₀ t₁, unitIncrementLp t₀ t₁⟫_ℝ = (t₁ : ℝ) - t₀ := by
    rw [← hB.covariance_wienerIntegralL2 t₁, covariance_congr_ae
      (wienerIncrement_ae_eq_wienerIntegralL2 hB ht).symm
      (wienerIncrement_ae_eq_wienerIntegralL2 hB ht).symm,
      covariance_self (memLp_wienerIncrement hB t₀ t₁
        (p := 2) (by simp)).aemeasurable]
    exact variance_wienerIncrement hB ht
  have horth : ⟪residualKernelLp t₀ t₁, unitIncrementLp t₀ t₁⟫_ℝ = 0 := by
    rw [residualKernelLp, inner_sub_left, real_inner_smul_left, hcov_ker, hvar_unit]; ring
  exact ((hB.indepFun_wienerIntegralL2_iff t₁ _ _).mpr horth).congr
    (weightedWienerResidual_ae_eq_wienerIntegralL2 hB hc ht).symm
    (wienerIncrement_ae_eq_wienerIntegralL2 hB ht).symm

end PreBrownianMoments

/-- Joint $2 \times 2$ covariance matrix
$\Sigma(\Delta t) =
\begin{pmatrix} (\Delta t)^3 / 3 & (\Delta t)^2 / 2 \\ (\Delta t)^2 / 2 & \Delta t \end{pmatrix}$
of the centered weighted increment $\Delta B_n$ and raw Wiener increment $\Delta W_n$. -/
noncomputable def crisanJointCovMatrix (dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![dt ^ 3 / 3, dt ^ 2 / 2], ![dt ^ 2 / 2, dt]]
lemma crisanJointCovMatrix_def :
    crisanJointCovMatrix = fun dt ↦ Matrix.of ![![dt ^ 3 / 3, dt ^ 2 / 2], ![dt ^ 2 / 2, dt]] :=
  rfl
theorem crisanJointCovMatrix_apply (dt : ℝ) (i j : Fin 2) : crisanJointCovMatrix dt i j =
    (![![dt ^ 3 / 3, dt ^ 2 / 2], ![dt ^ 2 / 2, dt]] : Fin 2 → Fin 2 → ℝ) i j := rfl
@[simp, grind =] theorem crisanJointCovMatrix_zero_zero (dt : ℝ) :
    crisanJointCovMatrix dt 0 0 = dt ^ 3 / 3 := rfl
@[simp, grind =] theorem crisanJointCovMatrix_zero_one (dt : ℝ) :
    crisanJointCovMatrix dt 0 1 = dt ^ 2 / 2 := rfl
@[simp, grind =] theorem crisanJointCovMatrix_one_zero (dt : ℝ) :
    crisanJointCovMatrix dt 1 0 = dt ^ 2 / 2 := rfl
@[simp, grind =] theorem crisanJointCovMatrix_one_one (dt : ℝ) :
    crisanJointCovMatrix dt 1 1 = dt := rfl

/-- Symmetry of the joint covariance matrix `crisanJointCovMatrix`. -/
theorem isSymm_crisanJointCovMatrix (dt : ℝ) : (crisanJointCovMatrix dt).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact determinant $\det \Sigma(\Delta t) = (\Delta t)^4 / 12$ of `crisanJointCovMatrix`. -/
theorem det_crisanJointCovMatrix (dt : ℝ) : (crisanJointCovMatrix dt).det = dt ^ 4 / 12 := by
  rw [Matrix.det_fin_two, crisanJointCovMatrix_zero_zero, crisanJointCovMatrix_zero_one,
    crisanJointCovMatrix_one_zero, crisanJointCovMatrix_one_one]; ring

/-- For any positive step size $0 < \Delta t$, `crisanJointCovMatrix dt` is positive definite. -/
theorem posDef_crisanJointCovMatrix {dt : ℝ} (hdt : 0 < dt) :
    (crisanJointCovMatrix dt).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_crisanJointCovMatrix dt)) fun x hx ↦ ?_
  rw [show star x ⬝ᵥ (crisanJointCovMatrix dt *ᵥ x) =
      (dt ^ 3 / 12) * (x 0) ^ 2 + dt * (x 1 + (dt / 2) * x 0) ^ 2 by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, star_trivial,
      crisanJointCovMatrix_zero_zero, crisanJointCovMatrix_zero_one,
      crisanJointCovMatrix_one_zero, crisanJointCovMatrix_one_one]; ring]
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx (by ext i; fin_cases i <;> assumption)
    simp only [hx0, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add]
    exact mul_pos hdt (sq_pos_of_ne_zero hx1)
  · have hx0_pos : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
    linarith [show 0 < (dt ^ 3 / 12) * (x 0) ^ 2 by positivity,
      show 0 ≤ dt * (x 1 + (dt / 2) * x 0) ^ 2 by positivity]

/-- Entrywise identification of `crisanJointCovMatrix ((t₁ : ℝ) - t₀)` with the joint covariance
matrix of `![weightedWienerIncrement W t₀ t₁, wienerIncrement W t₀ t₁]` under `P`. -/
theorem crisanJointCovMatrix_eq_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω)) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) (i j : Fin 2) :
    crisanJointCovMatrix ((t₁ : ℝ) - t₀) i j =
      cov[![weightedWienerIncrement W t₀ t₁, wienerIncrement W t₀ t₁] i,
        ![weightedWienerIncrement W t₀ t₁, wienerIncrement W t₀ t₁] j; P] := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hw := hB.memLp_weightedWienerIncrement hc ht (p := 2) (by simp)
  have hinc := memLp_wienerIncrement hB t₀ t₁ (p := 2) (by simp)
  fin_cases i <;> fin_cases j
  · simp [covariance_self hw.aemeasurable, variance_weightedWienerIncrement hB hc ht]
  · simp [covariance_weightedWienerIncrement_wienerIncrement hB hc ht]
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, crisanJointCovMatrix_one_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [covariance_comm, covariance_weightedWienerIncrement_wienerIncrement hB hc ht]
  · simp [covariance_self hinc.aemeasurable, variance_wienerIncrement hB ht]

/-- Along continuous sample paths and $t_0 \le t_1$, the joint pair
`ω ↦ (weightedWienerIncrement W t₀ t₁ ω, wienerIncrement W t₀ t₁ ω)` is strongly measurable with
respect to $\bigvee_{u \in [t_0, t_1]} \sigma(W_u - W_{t_0})$. -/
theorem stronglyMeasurable_iSup_comap_weightedWienerIncrement_prod {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous (fun r ↦ W r ω)) {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    StronglyMeasurable[⨆ u ∈ Set.Icc t₀ t₁,
        MeasurableSpace.comap (fun ω ↦ W u ω - W t₀ ω) inferInstance]
      (fun ω ↦ (weightedWienerIncrement W t₀ t₁ ω, wienerIncrement W t₀ t₁ ω)) := by
  let ℐ := ⨆ u ∈ Set.Icc t₀ t₁, MeasurableSpace.comap (fun ω ↦ W u ω - W t₀ ω) inferInstance
  let ℐu := ⨆ u ∈ Set.Icc t₀ t₁,
    MeasurableSpace.comap (fun ω (_ : Unit) ↦ W u ω - W t₀ ω) inferInstance
  have hle : ℐu ≤ ℐ := iSup₂_le fun u hu ↦ le_iSup₂_of_le u hu <| by
    rw [show (fun ω (_ : Unit) ↦ W u ω - W t₀ ω) =
        (fun x : ℝ ↦ fun (_ : Unit) ↦ x) ∘ fun ω ↦ W u ω - W t₀ ω from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun _ ↦ measurable_id).comap_le
  have hw : StronglyMeasurable[ℐ] (weightedWienerIncrement W t₀ t₁) :=
    (stronglyMeasurable_of_tendsto atTop
      (fun n ↦ stronglyMeasurable_iSup_comap_approxWeightedWienerIncrement
        (fun _ : Unit ↦ W) ht (Nat.succ_ne_zero n) ())
      (tendsto_pi_nhds.mpr fun ω ↦ tendsto_approxWeightedWienerIncrement ht (hc ω))).mono hle
  rw [wienerIncrement_def]
  exact hw.prodMk ((comap_measurable (fun ω ↦ W t₁ ω - W t₀ ω)).stronglyMeasurable.mono
    (le_iSup₂_of_le t₁ ⟨ht, le_rfl⟩ le_rfl))

/-- For a filtered real pre-Brownian motion `(ℱ, W, P)` with continuous sample paths and
$t_0 \le t_1$, `(weightedWienerIncrement W t₀ t₁, wienerIncrement W t₀ t₁)` is independent of
`ℱ t₀`. -/
theorem indep_weightedWienerIncrement_prod_wienerIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun r ↦ W r ω))
    {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) :
    Indep (MeasurableSpace.comap
        (fun ω ↦ (weightedWienerIncrement W t₀ t₁ ω, wienerIncrement W t₀ t₁ ω)) inferInstance)
      (ℱ t₀) P :=
  indep_of_indep_of_le_left (hW.indep_iSup_comap_sub t₀ t₁)
    (stronglyMeasurable_iSup_comap_weightedWienerIncrement_prod W hc ht).measurable.comap_le

end MomentsAndResidual

/-! ### 3. Unconditional and filtered conditional Gaussian integration by parts -/

section UnconditionalIBP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Unconditional centered Gaussian integration by parts**: for $t_0 \le t_1$ and measurable
$g \in L^2(\mathcal{N}(0, t_1 - t_0))$,
$\mathbb{E}[\Delta B_n\,g(\Delta W_n)] =
\frac{t_1 - t_0}{2}\,\mathbb{E}[\Delta W_n\,g(\Delta W_n)]$. -/
theorem integral_weightedWienerIncrement_mul_comp_wienerIncrement
    (hB : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω))
    {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_lp : MemLp g 2 (gaussianReal 0 (t₁ - t₀))) :
    ∫ ω, weightedWienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) ∂P =
      (((t₁ : ℝ) - t₀) / 2) *
        ∫ ω, wienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) ∂P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hR_lp := memLp_weightedWienerResidual_two hB hc ht
  have hW_lp := memLp_wienerIncrement hB t₀ t₁ (p := 2) (by simp)
  have hgW_lp := (hB.hasLaw_wienerIncrement ht).memLp_fun_comp hg_lp
  have hind_g := (indepFun_weightedWienerResidual_wienerIncrement hB hc ht).comp
    measurable_id hg_meas
  have hR_zero :
      ∫ ω, weightedWienerResidual W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) ∂P = 0 := by
    simpa only [Function.comp_apply, id_eq, integral_weightedWienerResidual_eq_zero hB hc ht,
      zero_mul] using
      hind_g.integral_fun_mul_eq_mul_integral hR_lp.aestronglyMeasurable hgW_lp.aestronglyMeasurable
  rw [show (fun ω ↦ weightedWienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω)) =
        fun ω ↦ weightedWienerResidual W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) +
          (((t₁ : ℝ) - t₀) / 2) *
            (wienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω)) by
      ext ω; rw [weightedWienerIncrement_eq_residual_add]; ring,
    integral_add (integrable_fun_mul hR_lp hgW_lp) ((integrable_fun_mul hW_lp hgW_lp).const_mul _),
    hR_zero, zero_add, integral_const_mul]

private lemma integral_weightedWienerIncrement_mul_comp_gaussianReal
    (hB : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω))
    {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_lp : MemLp g 2 (gaussianReal 0 (t₁ - t₀))) :
    ∫ ω, weightedWienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) ∂P =
      (((t₁ : ℝ) - t₀) / 2) * ∫ ξ, ξ * g ξ ∂gaussianReal 0 (t₁ - t₀) := by
  rw [integral_weightedWienerIncrement_mul_comp_wienerIncrement hB hc ht hg_meas hg_lp]
  exact congrArg _ <| (hB.hasLaw_wienerIncrement ht).integral_comp (f := fun ξ ↦ ξ * g ξ)
    (measurable_id.mul hg_meas).aestronglyMeasurable

/-- Regression slope identity $\mathrm{Cov}[\Delta B_n, \Delta W_n] / \mathrm{Var}[\Delta W_n] =
(t_1 - t_0) / 2$ for strictly positive step sizes $t_0 < t_1$. -/
theorem covariance_div_variance_wienerIncrement
    (hB : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω))
    {t₀ t₁ : ℝ≥0} (ht : t₀ < t₁) :
    cov[weightedWienerIncrement W t₀ t₁, wienerIncrement W t₀ t₁; P] /
        Var[wienerIncrement W t₀ t₁; P] = ((t₁ : ℝ) - t₀) / 2 := by
  have hdt : (t₁ : ℝ) - t₀ ≠ 0 := (sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)).ne'
  rw [covariance_weightedWienerIncrement_wienerIncrement hB hc ht.le,
    variance_wienerIncrement hB ht.le]; field_simp [hdt]

/-- Covariance-ratio form of centered Gaussian integration by parts for $t_0 < t_1$. -/
theorem integral_weightedWienerIncrement_mul_eq_cov_div_var
    (hB : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω))
    {t₀ t₁ : ℝ≥0} (ht : t₀ < t₁) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_lp : MemLp g 2 (gaussianReal 0 (t₁ - t₀))) :
    ∫ ω, weightedWienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) ∂P =
      (cov[weightedWienerIncrement W t₀ t₁, wienerIncrement W t₀ t₁; P] /
          Var[wienerIncrement W t₀ t₁; P]) *
        ∫ ω, wienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) ∂P := by
  rw [covariance_div_variance_wienerIncrement hB hc ht]
  exact integral_weightedWienerIncrement_mul_comp_wienerIncrement hB hc ht.le hg_meas hg_lp

/-- **Unconditional uncentered Gaussian integration by parts**: for $t_0 \le t_1$ and measurable
$g \in L^2(\mathcal{N}(0, t_1 - t_0))$,
$\mathbb{E}[(\int_{t_0}^{t_1} s\,\mathrm{d}W_s)\,g(\Delta W_n)] =
(\frac{t_1 - t_0}{2} + t_0)\,\mathbb{E}[\Delta W_n\,g(\Delta W_n)]$. -/
theorem integral_uncenteredWeightedWienerIncrement_mul_comp_wienerIncrement
    (hB : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω))
    {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_lp : MemLp g 2 (gaussianReal 0 (t₁ - t₀))) :
    ∫ ω, uncenteredWeightedWienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) ∂P =
      (((t₁ : ℝ) - t₀) / 2 + t₀) *
        ∫ ω, wienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) ∂P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hw_lp := hB.memLp_weightedWienerIncrement hc ht (p := 2) (by simp)
  have hinc_lp := memLp_wienerIncrement hB t₀ t₁ (p := 2) (by simp)
  have hgW_lp := (hB.hasLaw_wienerIncrement ht).memLp_fun_comp hg_lp
  rw [show (fun ω ↦ uncenteredWeightedWienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω)) =
        fun ω ↦ weightedWienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) +
          (t₀ : ℝ) * (wienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω)) by
      ext ω; rw [uncenteredWeightedWienerIncrement_apply]; ring,
    integral_add (integrable_fun_mul hw_lp hgW_lp)
      ((integrable_fun_mul hinc_lp hgW_lp).const_mul (t₀ : ℝ)),
    integral_weightedWienerIncrement_mul_comp_wienerIncrement hB hc ht hg_meas hg_lp,
    integral_const_mul]; ring

private lemma integral_uncenteredWeightedWienerIncrement_mul_comp_gaussianReal
    (hB : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω))
    {t₀ t₁ : ℝ≥0} (ht : t₀ ≤ t₁) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_lp : MemLp g 2 (gaussianReal 0 (t₁ - t₀))) :
    ∫ ω, uncenteredWeightedWienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) ∂P =
      (((t₁ : ℝ) - t₀) / 2 + t₀) * ∫ ξ, ξ * g ξ ∂gaussianReal 0 (t₁ - t₀) := by
  rw [integral_uncenteredWeightedWienerIncrement_mul_comp_wienerIncrement hB hc ht hg_meas hg_lp]
  exact congrArg _ <| (hB.hasLaw_wienerIncrement ht).integral_comp (f := fun ξ ↦ ξ * g ξ)
    (measurable_id.mul hg_meas).aestronglyMeasurable

/-- At the initial grid point $t_0 = 0$, the uncentered expectation identity recovers $t_1 / 2$. -/
theorem integral_uncenteredWeightedWienerIncrement_zero_mul_comp
    (hB : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω))
    (t₁ : ℝ≥0) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_lp : MemLp g 2 (gaussianReal 0 t₁)) :
    ∫ ω, uncenteredWeightedWienerIncrement W 0 t₁ ω * g (wienerIncrement W 0 t₁ ω) ∂P =
      ((t₁ : ℝ) / 2) * ∫ ω, wienerIncrement W 0 t₁ ω * g (wienerIncrement W 0 t₁ ω) ∂P := by
  simpa only [NNReal.coe_zero, sub_zero, add_zero] using
    integral_uncenteredWeightedWienerIncrement_mul_comp_wienerIncrement hB hc
      (zero_le : (0 : ℝ≥0) ≤ t₁) hg_meas (by simpa only [tsub_zero] using hg_lp)

end UnconditionalIBP

private lemma measurable_secondOrderTaylor_comp {v : ℝ → ℝ} (hv : Measurable v)
    (m s κ x dt : ℝ) : Measurable (fun ξ ↦ v (secondOrderTaylorStep m s κ x dt ξ)) := by
  simp_rw [secondOrderTaylorStep_apply]; exact hv.comp (by fun_prop)

section FilteredIBP

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {t₀ t₁ : ℝ≥0}

private lemma condExp_pair_comp_eq_integral
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun r ↦ W r ω))
    (ht : t₀ ≤ t₁) {Φ : ℝ × ℝ → ℝ} (hΦ : Measurable Φ) :
    P[fun ω ↦ Φ (weightedWienerIncrement W t₀ t₁ ω, wienerIncrement W t₀ t₁ ω) | ℱ t₀] =ᵐ[P]
      fun _ ↦ ∫ ω, Φ (weightedWienerIncrement W t₀ t₁ ω, wienerIncrement W t₀ t₁ ω) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Z : Ω → ℝ × ℝ := fun ω ↦ (weightedWienerIncrement W t₀ t₁ ω, wienerIncrement W t₀ t₁ ω)
  have hZ_meas : Measurable Z :=
    ((hW.stronglyMeasurable_weightedWienerIncrement hc ht).mono (ℱ.le t₁)).measurable.prodMk
      ((hW.stronglyMeasurable_wienerIncrement ht).mono (ℱ.le t₁)).measurable
  exact condExp_indep_eq hZ_meas.comap_le (ℱ.le t₀)
    (hΦ.stronglyMeasurable.comp_measurable (comap_measurable Z))
    (indep_weightedWienerIncrement_prod_wienerIncrement hW hc ht)

private lemma condExp_wienerIncrement_mul_comp_ae_eq_integral
    (hW : IsFilteredPreBrownianReal ℱ W P) (ht : t₀ ≤ t₁) {g : ℝ → ℝ} (hg : Measurable g) :
    P[fun ω ↦ wienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω) | ℱ t₀] =ᵐ[P]
      fun _ ↦ ∫ ξ, ξ * g ξ ∂gaussianReal 0 (t₁ - t₀) := by
  let f : ℝ → ℝ := fun ξ ↦ ξ * g ξ
  have hf : StronglyMeasurable f := (measurable_id.mul hg).stronglyMeasurable
  rw [show (fun ω ↦ wienerIncrement W t₀ t₁ ω * g (wienerIncrement W t₀ t₁ ω)) =
      fun ω ↦ f (W t₁ ω - W t₀ ω) by ext ω; simp [f, wienerIncrement_apply]]
  simpa only [show ∫ ω, f (W t₁ ω - W t₀ ω) ∂P = ∫ ξ, ξ * g ξ ∂gaussianReal 0 (t₁ - t₀) by
    simpa only [f, Function.comp_apply, Pi.sub_apply] using
      (hW.hasLaw_sub_of_le ht).integral_comp (f := f) hf.aestronglyMeasurable] using
    hW.condExp_comp_sub_eq_integral ht hf

/-- **Filtered conditional centered integration by parts (Gaussian-integral form)**. -/
theorem condExp_weightedWienerIncrement_mul_secondOrderTaylor_gaussianReal
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun r ↦ W r ω)) (ht : t₀ ≤ t₁)
    (m s κ x : ℝ) {v : ℝ → ℝ} (hv_meas : Measurable v)
    (hv_lp : MemLp (fun ξ ↦ v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) ξ)) 2
      (gaussianReal 0 (t₁ - t₀))) :
    P[fun ω ↦ weightedWienerIncrement W t₀ t₁ ω *
        v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) (wienerIncrement W t₀ t₁ ω)) | ℱ t₀] =ᵐ[P]
      fun _ ↦ (((t₁ : ℝ) - t₀) / 2) * ∫ ξ, ξ *
        v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) ξ) ∂gaussianReal 0 (t₁ - t₀) := by
  let g : ℝ → ℝ := fun ξ ↦ v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) ξ)
  have hg_meas := measurable_secondOrderTaylor_comp hv_meas m s κ x ((t₁ : ℝ) - t₀)
  have hΦ : Measurable (fun p : ℝ × ℝ ↦ p.1 * g p.2) :=
    measurable_fst.mul (hg_meas.comp measurable_snd)
  simpa only [g, integral_weightedWienerIncrement_mul_comp_gaussianReal hW.toIsPreBrownianReal
    (.of_forall hc) ht hg_meas hv_lp] using condExp_pair_comp_eq_integral hW hc ht hΦ

/-- **Filtered conditional centered integration by parts (conditional-expectation form)**. -/
theorem condExp_weightedWienerIncrement_mul_secondOrderTaylor_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun r ↦ W r ω)) (ht : t₀ ≤ t₁)
    (m s κ x : ℝ) {v : ℝ → ℝ} (hv_meas : Measurable v)
    (hv_lp : MemLp (fun ξ ↦ v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) ξ)) 2
      (gaussianReal 0 (t₁ - t₀))) :
    P[fun ω ↦ weightedWienerIncrement W t₀ t₁ ω *
        v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) (wienerIncrement W t₀ t₁ ω)) | ℱ t₀] =ᵐ[P]
      (((t₁ : ℝ) - t₀) / 2) • P[fun ω ↦ wienerIncrement W t₀ t₁ ω *
        v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) (wienerIncrement W t₀ t₁ ω)) | ℱ t₀] := by
  filter_upwards [condExp_weightedWienerIncrement_mul_secondOrderTaylor_gaussianReal hW hc ht m s κ
      x hv_meas hv_lp, condExp_wienerIncrement_mul_comp_ae_eq_integral hW ht
      (measurable_secondOrderTaylor_comp hv_meas m s κ x ((t₁ : ℝ) - t₀))] with ω h₁ h₂
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]

/-- **Filtered conditional uncentered integration by parts (Gaussian-integral form)**. -/
theorem condExp_uncenteredWeightedWienerIncrement_mul_secondOrderTaylor_gaussianReal
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun r ↦ W r ω)) (ht : t₀ ≤ t₁)
    (m s κ x : ℝ) {v : ℝ → ℝ} (hv_meas : Measurable v)
    (hv_lp : MemLp (fun ξ ↦ v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) ξ)) 2
      (gaussianReal 0 (t₁ - t₀))) :
    P[fun ω ↦ uncenteredWeightedWienerIncrement W t₀ t₁ ω *
        v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) (wienerIncrement W t₀ t₁ ω)) | ℱ t₀] =ᵐ[P]
      fun _ ↦ (((t₁ : ℝ) - t₀) / 2 + t₀) * ∫ ξ, ξ *
        v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) ξ) ∂gaussianReal 0 (t₁ - t₀) := by
  let g : ℝ → ℝ := fun ξ ↦ v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) ξ)
  have hg_meas := measurable_secondOrderTaylor_comp hv_meas m s κ x ((t₁ : ℝ) - t₀)
  have hΦ : Measurable (fun p : ℝ × ℝ ↦ (p.1 + (t₀ : ℝ) * p.2) * g p.2) :=
    (measurable_fst.add (measurable_const.mul measurable_snd)).mul (hg_meas.comp measurable_snd)
  have hint : ∫ ω, (weightedWienerIncrement W t₀ t₁ ω + (t₀ : ℝ) * wienerIncrement W t₀ t₁ ω) *
        g (wienerIncrement W t₀ t₁ ω) ∂P =
      (((t₁ : ℝ) - t₀) / 2 + t₀) * ∫ ξ, ξ * g ξ ∂gaussianReal 0 (t₁ - t₀) := by
    simpa only [uncenteredWeightedWienerIncrement_apply] using
      integral_uncenteredWeightedWienerIncrement_mul_comp_gaussianReal hW.toIsPreBrownianReal
        (.of_forall hc) ht hg_meas hv_lp
  simpa only [g, uncenteredWeightedWienerIncrement_apply, hint] using
    condExp_pair_comp_eq_integral hW hc ht hΦ

/-- **Filtered conditional uncentered integration by parts (conditional-expectation form)**. -/
theorem condExp_uncenteredWeightedWienerIncrement_mul_secondOrderTaylor_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun r ↦ W r ω)) (ht : t₀ ≤ t₁)
    (m s κ x : ℝ) {v : ℝ → ℝ} (hv_meas : Measurable v)
    (hv_lp : MemLp (fun ξ ↦ v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) ξ)) 2
      (gaussianReal 0 (t₁ - t₀))) :
    P[fun ω ↦ uncenteredWeightedWienerIncrement W t₀ t₁ ω *
        v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) (wienerIncrement W t₀ t₁ ω)) | ℱ t₀] =ᵐ[P]
      (((t₁ : ℝ) - t₀) / 2 + t₀) • P[fun ω ↦ wienerIncrement W t₀ t₁ ω *
        v (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) (wienerIncrement W t₀ t₁ ω)) | ℱ t₀] := by
  filter_upwards [condExp_uncenteredWeightedWienerIncrement_mul_secondOrderTaylor_gaussianReal hW hc
      ht m s κ x hv_meas hv_lp, condExp_wienerIncrement_mul_comp_ae_eq_integral hW ht
      (measurable_secondOrderTaylor_comp hv_meas m s κ x ((t₁ : ℝ) - t₀))] with ω h₁ h₂
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]

end FilteredIBP

/-! ### 4. Standing-assumption counterexample to omitting `+ t_n` at `t_n > 0` -/

section Counterexample

private lemma abs_mul_exp_neg_sq_div_two_le_one (y : ℝ) :
    |y * Real.exp (-(y ^ 2) / 2)| ≤ 1 := by
  have hy_le : |y| ≤ Real.exp (y ^ 2 / 2) := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y, Real.add_one_le_exp (y ^ 2 / 2)]
  rw [abs_mul, abs_of_pos (Real.exp_pos _), show -(y ^ 2) / 2 = -(y ^ 2 / 2) by ring, Real.exp_neg]
  exact (mul_le_mul_of_nonneg_right hy_le (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq
    (mul_inv_cancel₀ (Real.exp_pos _).ne')

private lemma tendsto_mul_exp_neg_sq_div_two_cocompact :
    Tendsto (fun y : ℝ ↦ y * Real.exp (-(y ^ 2) / 2)) (cocompact ℝ) (𝓝 0) := by
  have htend_inv : Tendsto (fun y : ℝ ↦ 2 * ‖y‖⁻¹) (cocompact ℝ) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop).const_mul (2 : ℝ)
  refine squeeze_zero_norm' ?_ htend_inv
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with y hy
  have hy0 : y ≠ 0 := Set.notMem_singleton_iff.mp hy
  have hy_pos : 0 < |y| := abs_pos.mpr hy0
  have hinv : (Real.exp (y ^ 2 / 2))⁻¹ ≤ (y ^ 2 / 2)⁻¹ :=
    inv_anti₀ (div_pos (sq_pos_of_ne_zero hy0) two_pos)
      (by linarith [Real.add_one_le_exp (y ^ 2 / 2)])
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    show -(y ^ 2) / 2 = -(y ^ 2 / 2) by ring, Real.exp_neg]
  exact (mul_le_mul_of_nonneg_left hinv hy_pos.le).trans_eq <| by
    rw [Real.norm_eq_abs, ← sq_abs]; field_simp [hy_pos.ne']

private lemma integral_sq_mul_exp_neg_sq_div_two_pos :
    0 < ∫ ξ : ℝ, ξ ^ 2 * Real.exp (-(ξ ^ 2) / 2) ∂gaussianReal 0 (1 / 2) := by
  let f : ℝ → ℝ := fun ξ ↦ ξ ^ 2 * Real.exp (-(ξ ^ 2) / 2)
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hid_int : Integrable (fun ξ : ℝ ↦ ξ) (gaussianReal 0 (1 / 2)) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp))
  have hf_int : Integrable f (gaussianReal 0 (1 / 2)) := by
    refine hid_int.norm.mono' hf_cont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    have hf_abs : |f ξ| = |ξ| * |ξ * Real.exp (-(ξ ^ 2) / 2)| := by
      dsimp only [f]; rw [sq, mul_assoc, abs_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hf_abs]
    exact (mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sq_div_two_le_one ξ) (abs_nonneg ξ)).trans_eq
      (mul_one _)
  rw [integral_pos_iff_support_of_nonneg_ae
    (.of_forall fun ξ ↦ mul_nonneg (sq_nonneg ξ) (Real.exp_pos _).le) hf_int]
  have hsupp : Function.support f = ({0} : Set ℝ)ᶜ := by ext ξ; simp [f, (Real.exp_pos _).ne']
  have := nullSingletonClass_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0)) (by norm_num)
  rw [hsupp, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
    measure_singleton, tsub_zero]
  exact zero_lt_one

private lemma integral_uncenteredWeightedWienerIncrement_gluedWienerProcess_ne :
    let v : ℝ → ℝ := fun y ↦ y * Real.exp (-(y ^ 2) / 2)
    ∫ ω, uncenteredWeightedWienerIncrement gluedWienerProcess (1 / 2) 1 ω *
        v (gluedWienerProcess 1 ω - gluedWienerProcess (1 / 2) ω) ∂stdWienerInfinitePi ≠
      (((1 : ℝ) - (1 / 2 : ℝ)) / 2) *
        ∫ ω, (gluedWienerProcess 1 ω - gluedWienerProcess (1 / 2) ω) *
          v (gluedWienerProcess 1 ω - gluedWienerProcess (1 / 2) ω) ∂stdWienerInfinitePi := by
  intro v
  have hB := isPreBrownianReal_gluedWienerProcess
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun r ↦ gluedWienerProcess r ω) :=
    .of_forall continuous_gluedWienerProcess
  have ht : (1 / 2 : ℝ≥0) ≤ (1 : ℝ≥0) := by norm_num
  have hv_meas : Measurable v := by unfold v; fun_prop
  have hv_lp : MemLp v 2 (gaussianReal 0 ((1 : ℝ≥0) - (1 / 2 : ℝ≥0))) :=
    MemLp.of_bound hv_meas.aestronglyMeasurable 1
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact abs_mul_exp_neg_sq_div_two_le_one y)
  have hlhs := integral_uncenteredWeightedWienerIncrement_mul_comp_gaussianReal hB hc ht
    hv_meas hv_lp
  have hrhs : ∫ ω, wienerIncrement gluedWienerProcess (1 / 2) 1 ω *
      v (wienerIncrement gluedWienerProcess (1 / 2) 1 ω) ∂stdWienerInfinitePi =
      ∫ ξ, ξ * v ξ ∂gaussianReal 0 ((1 : ℝ≥0) - (1 / 2 : ℝ≥0)) :=
    (hB.hasLaw_wienerIncrement ht).integral_comp (f := fun ξ ↦ ξ * v ξ)
      (measurable_id.mul hv_meas).aestronglyMeasurable
  simp only [wienerIncrement_apply] at hlhs hrhs
  have hdt_nn : (1 : ℝ≥0) - (1 / 2 : ℝ≥0) = (1 / 2 : ℝ≥0) := NNReal.eq (by simp; norm_num)
  have hI_eq : (∫ ξ, ξ * v ξ ∂gaussianReal 0 (1 / 2)) =
      ∫ ξ, ξ ^ 2 * Real.exp (-(ξ ^ 2) / 2) ∂gaussianReal 0 (1 / 2) :=
    integral_congr_ae (.of_forall fun ξ ↦ by dsimp only [v]; ring)
  have hI_pos := integral_sq_mul_exp_neg_sq_div_two_pos
  rw [hdt_nn, hI_eq] at hlhs hrhs
  intro heq; rw [hlhs, hrhs] at heq; push_cast at heq; linarith

/-- **Standing-assumption counterexample at $t_n = 1 / 2 > 0$**: on `(stdWienerInfinitePi,
gluedWienerProcess)` with natural filtration `ℱ`, Brownian step
`secondOrderTaylorStep 0 1 0 0 (1 / 2) ξ = ξ`, and bounded $C^\infty$, radially decaying observable
$v(y) = y \exp(-y^2 / 2)$, omitting $+ t_n$ from the uncentered factor fails both in expectation
and in $\mathcal{F}_{1/2}$-conditional expectation. -/
theorem exists_crisan_uncentered_ibp_counterexample :
    let ℱ := Filtration.natural gluedWienerProcess
      (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
    ∃ v : ℝ → ℝ,
      IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi ∧
      (∀ ω, Continuous (fun r ↦ gluedWienerProcess r ω)) ∧
      ContDiff ℝ ⊤ v ∧ Tendsto v (cocompact ℝ) (𝓝 0) ∧ (∀ y, |v y| ≤ 1) ∧
      (∀ ξ, secondOrderTaylorStep 0 1 0 0 ((1 : ℝ) - (1 / 2 : ℝ)) ξ = ξ) ∧
      (∫ ω, uncenteredWeightedWienerIncrement gluedWienerProcess (1 / 2) 1 ω *
          v (gluedWienerProcess 1 ω - gluedWienerProcess (1 / 2) ω) ∂stdWienerInfinitePi ≠
        (((1 : ℝ) - (1 / 2 : ℝ)) / 2) *
          ∫ ω, (gluedWienerProcess 1 ω - gluedWienerProcess (1 / 2) ω) *
            v (gluedWienerProcess 1 ω - gluedWienerProcess (1 / 2) ω) ∂stdWienerInfinitePi) ∧
      ¬ (stdWienerInfinitePi[fun ω ↦
            uncenteredWeightedWienerIncrement gluedWienerProcess (1 / 2) 1 ω *
              v (secondOrderTaylorStep 0 1 0 0 ((1 : ℝ) - (1 / 2 : ℝ))
                (wienerIncrement gluedWienerProcess (1 / 2) 1 ω)) |
            ℱ (1 / 2)] =ᵐ[stdWienerInfinitePi]
          (((1 : ℝ) - (1 / 2 : ℝ)) / 2) • stdWienerInfinitePi[fun ω ↦
            wienerIncrement gluedWienerProcess (1 / 2) 1 ω *
              v (secondOrderTaylorStep 0 1 0 0 ((1 : ℝ) - (1 / 2 : ℝ))
                (wienerIncrement gluedWienerProcess (1 / 2) 1 ω)) | ℱ (1 / 2)]) := by
  intro ℱ
  let v : ℝ → ℝ := fun y ↦ y * Real.exp (-(y ^ 2) / 2)
  have hstep : ∀ ξ : ℝ, secondOrderTaylorStep 0 1 0 0 ((1 : ℝ) - (1 / 2 : ℝ)) ξ = ξ :=
    fun ξ ↦ by rw [secondOrderTaylorStep_apply]; ring
  refine ⟨v, isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable,
    continuous_gluedWienerProcess, contDiff_id.mul (((contDiff_id.pow 2).neg.div_const 2).exp),
    tendsto_mul_exp_neg_sq_div_two_cocompact, abs_mul_exp_neg_sq_div_two_le_one, hstep,
    integral_uncenteredWeightedWienerIncrement_gluedWienerProcess_ne, fun hae ↦ ?_⟩
  have hint_eq := integral_congr_ae hae
  rw [integral_condExp (ℱ.le (1 / 2))] at hint_eq
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul,
    integral_condExp (ℱ.le (1 / 2)), hstep, wienerIncrement_apply] at hint_eq
  exact integral_uncenteredWeightedWienerIncrement_gluedWienerProcess_ne hint_eq

end Counterexample

/-! ### 5. Stochastic-process inclusion of Crisan–Manolarakis in Zhao's $\theta$-scheme -/

section SchemeInclusion

/-- Any $\theta_2 \in [0, 1)$ defines an admissible parameter tuple
$(1 / 2, \theta_2, 1 - \theta_2, 0)$ for `IsZhaoThetaParam`. -/
theorem isZhaoThetaParam_crisanInclusion {θ₂ : ℝ} (hθ₂_nonneg : 0 ≤ θ₂) (hθ₂_lt : θ₂ < 1) :
    IsZhaoThetaParam (1 / 2) θ₂ (1 - θ₂) 0 := by
  rw [isZhaoThetaParam_iff]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨hθ₂_nonneg, hθ₂_lt.le⟩,
    ⟨sub_pos.mpr hθ₂_lt, by linarith⟩, by rw [abs_zero]; linarith⟩

/-- At $\theta_1 = 1 / 2$, the Crank–Nicolson implicit value update in `\eqref{eq:crisan_scheme}`
coincides identically with `zhaoThetaYRhs (1 / 2) dt expY expF_next f_curr`. -/
theorem crisanManolarakis_yStep_eq_zhaoThetaYRhs (dt expY expF_next f_curr : ℝ) :
    expY + (dt / 2) * expF_next + (dt / 2) * f_curr =
      zhaoThetaYRhs (1 / 2) dt expY expF_next f_curr := by
  rw [zhaoThetaYRhs_apply]; ring

/-- **Gaussian-law inclusion of `crisanManolarakisZStep` in `zhaoThetaZStep`** at step `n : Fin N`
of any `π : TimePartition N` for $0 < 1 - \theta_2$ and $\theta_4 = 0$. -/
theorem crisanManolarakis_in_zhaoTheta_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ W r ω))
    {N : ℕ} (π : TimePartition N) (n : Fin N) {θ₂ : ℝ} (hθ₂ : 0 < 1 - θ₂)
    (m s κ x expZ : ℝ) {yNext fNext : ℝ → ℝ}
    (hy_meas : Measurable yNext) (hf_meas : Measurable fNext)
    (hy_lp : MemLp (fun ξ ↦ yNext (secondOrderTaylorStep m s κ x (π.dt n) ξ)) 2
      (gaussianReal 0 (π.toNNRealDt n)))
    (hf_lp : MemLp (fun ξ ↦ fNext (secondOrderTaylorStep m s κ x (π.dt n) ξ)) 2
      (gaussianReal 0 (π.toNNRealDt n))) :
    let t₀ := π.pts n.castSucc; let t₁ := π.pts n.succ
    let Xnext : Ω → ℝ := fun ω ↦ secondOrderTaylorStep m s κ x (π.dt n) (wienerIncrement W t₀ t₁ ω)
    let Vnext : ℝ → ℝ := fun y ↦ yNext y + π.dt n * fNext y
    crisanManolarakisZStep (t₀ : ℝ) (π.dt n)
        (∫ ω, Vnext (Xnext ω) * wienerIncrement W t₀ t₁ ω ∂P)
        (∫ ω, uncenteredWeightedWienerIncrement W t₀ t₁ ω * Vnext (Xnext ω) ∂P) =
      zhaoThetaZStep θ₂ (1 - θ₂) 0 (π.dt n) expZ
        (∫ ξ, yNext (secondOrderTaylorStep m s κ x (π.dt n) ξ) * ξ
          ∂gaussianReal 0 (π.toNNRealDt n))
        (∫ ξ, fNext (secondOrderTaylorStep m s κ x (π.dt n) ξ) * ξ
          ∂gaussianReal 0 (π.toNNRealDt n)) := by
  intro t₀ t₁ Xnext Vnext
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have ht : t₀ ≤ t₁ := π.strictMono.monotone (Fin.castSucc_le_succ n)
  have hdt_nn : t₁ - t₀ = π.toNNRealDt n := (π.toNNRealDt_apply n).symm
  let gy : ℝ → ℝ := fun ξ ↦ yNext (secondOrderTaylorStep m s κ x (π.dt n) ξ)
  let gf : ℝ → ℝ := fun ξ ↦ fNext (secondOrderTaylorStep m s κ x (π.dt n) ξ)
  let gv : ℝ → ℝ := fun ξ ↦ gy ξ + π.dt n * gf ξ
  have hgy_meas := measurable_secondOrderTaylor_comp hy_meas m s κ x (π.dt n)
  have hgf_meas := measurable_secondOrderTaylor_comp hf_meas m s κ x (π.dt n)
  have hgv_meas : Measurable gv := hgy_meas.add (measurable_const.mul hgf_meas)
  have hgy_lp' : MemLp gy 2 (gaussianReal 0 (t₁ - t₀)) := hdt_nn.symm ▸ hy_lp
  have hgf_lp' : MemLp gf 2 (gaussianReal 0 (t₁ - t₀)) := hdt_nn.symm ▸ hf_lp
  have hinc_lp := memLp_wienerIncrement hB t₀ t₁ (p := 2) (by simp)
  have hy_eq : ∫ ω, gy (wienerIncrement W t₀ t₁ ω) * wienerIncrement W t₀ t₁ ω ∂P =
      ∫ ξ, gy ξ * ξ ∂gaussianReal 0 (π.toNNRealDt n) :=
    hdt_nn ▸ (hB.hasLaw_wienerIncrement ht).integral_comp (f := fun ξ ↦ gy ξ * ξ)
      (hgy_meas.mul measurable_id).aestronglyMeasurable
  have hf_eq : ∫ ω, gf (wienerIncrement W t₀ t₁ ω) * wienerIncrement W t₀ t₁ ω ∂P =
      ∫ ξ, gf ξ * ξ ∂gaussianReal 0 (π.toNNRealDt n) :=
    hdt_nn ▸ (hB.hasLaw_wienerIncrement ht).integral_comp (f := fun ξ ↦ gf ξ * ξ)
      (hgf_meas.mul measurable_id).aestronglyMeasurable
  have hV_lin : ∫ ω, Vnext (Xnext ω) * wienerIncrement W t₀ t₁ ω ∂P =
      (∫ ξ, gy ξ * ξ ∂gaussianReal 0 (π.toNNRealDt n)) +
        π.dt n * ∫ ξ, gf ξ * ξ ∂gaussianReal 0 (π.toNNRealDt n) := by
    rw [show (fun ω ↦ Vnext (Xnext ω) * wienerIncrement W t₀ t₁ ω) =
        fun ω ↦ gy (wienerIncrement W t₀ t₁ ω) * wienerIncrement W t₀ t₁ ω +
          π.dt n * (gf (wienerIncrement W t₀ t₁ ω) * wienerIncrement W t₀ t₁ ω) by
      ext ω; dsimp only [Vnext, Xnext, gy, gf]; ring,
      integral_add (integrable_fun_mul ((hB.hasLaw_wienerIncrement ht).memLp_fun_comp hgy_lp')
        hinc_lp) ((integrable_fun_mul ((hB.hasLaw_wienerIncrement ht).memLp_fun_comp hgf_lp')
          hinc_lp).const_mul (π.dt n)),
      integral_const_mul, hy_eq, hf_eq]
  have hibp : ∫ ω, uncenteredWeightedWienerIncrement W t₀ t₁ ω * Vnext (Xnext ω) ∂P =
      (π.dt n / 2 + (t₀ : ℝ)) * ∫ ω, Vnext (Xnext ω) * wienerIncrement W t₀ t₁ ω ∂P := by
    have h := integral_uncenteredWeightedWienerIncrement_mul_comp_wienerIncrement hB hc ht
      hgv_meas (hgy_lp'.add (hgf_lp'.const_mul (π.dt n)))
    have hcomm : (∫ ω, wienerIncrement W t₀ t₁ ω * gv (wienerIncrement W t₀ t₁ ω) ∂P) =
        ∫ ω, Vnext (Xnext ω) * wienerIncrement W t₀ t₁ ω ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only [gv, gy, gf, Vnext, Xnext]; ring)
    change (∫ ω, uncenteredWeightedWienerIncrement W t₀ t₁ ω * gv (wienerIncrement W t₀ t₁ ω) ∂P) =
      _
    rw [h, hcomm, π.dt_apply n]
  exact crisanManolarakisZStep_eq_zhaoThetaZStep hθ₂ (π.dt_pos n) hV_lin hibp

/-- **Filtered conditional-expectation inclusion of `\eqref{eq:crisan_scheme}` in
`\eqref{eq:zhao_scheme}`** at step `n : Fin N` of `π : TimePartition N` ($0 < 1 - \theta_2$). -/
theorem crisanManolarakis_in_zhaoTheta_ae_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun r ↦ W r ω))
    {N : ℕ} (π : TimePartition N) (n : Fin N) {θ₂ : ℝ} (hθ₂ : 0 < 1 - θ₂)
    (m s κ x : ℝ) (zNext : ℝ → ℝ) {yNext fNext : ℝ → ℝ}
    (hy_meas : Measurable yNext) (hf_meas : Measurable fNext)
    (hy_lp : MemLp (fun ξ ↦ yNext (secondOrderTaylorStep m s κ x (π.dt n) ξ)) 2
      (gaussianReal 0 (π.toNNRealDt n)))
    (hf_lp : MemLp (fun ξ ↦ fNext (secondOrderTaylorStep m s κ x (π.dt n) ξ)) 2
      (gaussianReal 0 (π.toNNRealDt n))) :
    let t₀ := π.pts n.castSucc; let t₁ := π.pts n.succ
    let Xnext : Ω → ℝ := fun ω ↦ secondOrderTaylorStep m s κ x (π.dt n) (wienerIncrement W t₀ t₁ ω)
    let Vnext : ℝ → ℝ := fun y ↦ yNext y + π.dt n * fNext y
    (fun ω ↦ crisanManolarakisZStep (t₀ : ℝ) (π.dt n)
        (P[fun ω' ↦ Vnext (Xnext ω') * wienerIncrement W t₀ t₁ ω' | ℱ t₀] ω)
        (P[fun ω' ↦ uncenteredWeightedWienerIncrement W t₀ t₁ ω' * Vnext (Xnext ω') | ℱ t₀] ω))
      =ᵐ[P]
      fun ω ↦ zhaoThetaZStep θ₂ (1 - θ₂) 0 (π.dt n)
        (P[fun ω' ↦ zNext (Xnext ω') | ℱ t₀] ω)
        (P[fun ω' ↦ yNext (Xnext ω') * wienerIncrement W t₀ t₁ ω' | ℱ t₀] ω)
        (P[fun ω' ↦ fNext (Xnext ω') * wienerIncrement W t₀ t₁ ω' | ℱ t₀] ω) := by
  intro t₀ t₁ Xnext Vnext
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ht : t₀ ≤ t₁ := π.strictMono.monotone (Fin.castSucc_le_succ n)
  have hdt_nn : t₁ - t₀ = π.toNNRealDt n := (π.toNNRealDt_apply n).symm
  have hdt_eq : (t₁ : ℝ) - t₀ = π.dt n := (π.dt_apply n).symm
  have hy_lp' : MemLp (fun ξ ↦ yNext (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) ξ)) 2
      (gaussianReal 0 (t₁ - t₀)) := by simpa only [hdt_eq, hdt_nn] using hy_lp
  have hf_lp' : MemLp (fun ξ ↦ fNext (secondOrderTaylorStep m s κ x ((t₁ : ℝ) - t₀) ξ)) 2
      (gaussianReal 0 (t₁ - t₀)) := by simpa only [hdt_eq, hdt_nn] using hf_lp
  have hinc_lp := memLp_wienerIncrement hW.toIsPreBrownianReal t₀ t₁ (p := 2) (by simp)
  have hy_int : Integrable (fun ω' ↦ yNext (Xnext ω') * wienerIncrement W t₀ t₁ ω') P := by
    simpa only [Xnext, hdt_eq] using integrable_fun_mul
      ((hW.toIsPreBrownianReal.hasLaw_wienerIncrement ht).memLp_fun_comp hy_lp') hinc_lp
  have hf_int : Integrable (fun ω' ↦ fNext (Xnext ω') * wienerIncrement W t₀ t₁ ω') P := by
    simpa only [Xnext, hdt_eq] using integrable_fun_mul
      ((hW.toIsPreBrownianReal.hasLaw_wienerIncrement ht).memLp_fun_comp hf_lp') hinc_lp
  have hpt : (fun ω' ↦ Vnext (Xnext ω') * wienerIncrement W t₀ t₁ ω') =
      (fun ω' ↦ yNext (Xnext ω') * wienerIncrement W t₀ t₁ ω') +
        (π.dt n) • (fun ω' ↦ fNext (Xnext ω') * wienerIncrement W t₀ t₁ ω') := by
    ext ω'; simp only [Vnext, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hibp := condExp_uncenteredWeightedWienerIncrement_mul_secondOrderTaylor_ae_eq hW hc ht
    m s κ x (hy_meas.add (measurable_const.mul hf_meas)) (hy_lp'.add (hf_lp'.const_mul (π.dt n)))
  simp only [hdt_eq] at hibp
  change (P[fun ω' ↦ uncenteredWeightedWienerIncrement W t₀ t₁ ω' * Vnext (Xnext ω') | ℱ t₀] =ᵐ[P]
    (π.dt n / 2 + (t₀ : ℝ)) • P[fun ω' ↦ wienerIncrement W t₀ t₁ ω' * Vnext (Xnext ω') | ℱ t₀])
    at hibp
  rw [show (fun ω' ↦ wienerIncrement W t₀ t₁ ω' * Vnext (Xnext ω')) =
      fun ω' ↦ Vnext (Xnext ω') * wienerIncrement W t₀ t₁ ω' by ext ω'; ring] at hibp
  filter_upwards [condExp_add (m := ℱ t₀) hy_int (hf_int.smul (π.dt n)),
    condExp_smul (μ := P) (π.dt n) (fun ω' ↦ fNext (Xnext ω') * wienerIncrement W t₀ t₁ ω') (ℱ t₀),
    hibp] with ω hadd hsm hibp_ω
  refine crisanManolarakisZStep_eq_zhaoThetaZStep hθ₂ (π.dt_pos n) ?_ ?_
  · rw [hpt, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
  · rw [hibp_ω, Pi.smul_apply, smul_eq_mul]

end SchemeInclusion

end Papers.arxiv_2501_10988
