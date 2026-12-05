module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jaenada, Juan Manuel Millán, Leandro
   Pardo, "Robust Estimation in Step-Stress Experiments under Exponential Lifetime
   Distributions", arXiv:2506.04445 (v1), https://arxiv.org/abs/2506.04445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.DeltaMethod
public import Papers.arxiv_2506_04445.JointAsymptotic

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Papers.arxiv_2506_04445.EmpiricalMinimizer

/-!
# Lifetime Characteristics Estimation, Transformed Confidence Intervals, and SSALT Non-Vacuity

Formalizes Section 4 (`\label{sec:CI}`: Theorems 8, 9, and 10, direct and transformed confidence
intervals) and the Section 5 intended-domain verification of Jaenada,
Millán, and Pardo,
*Robust Estimation in Step-Stress Experiments under Exponential Lifetime Distributions*
(`arXiv:2506.04445v1`), under standard Lean axioms:

1. **Lifetime characteristics under normal operating stress $x_0$**:
   - Mean time to failure (MTTF) $E_T = \lambda_0 = \exp(a_0 + a_1 x_0)$ (`ssaltOperatingMTTF`,
     equation `\eqref{eq:MTTF}`).
   - Operating reliability at mission time $t$,
     $R_0(t) = \exp(-t / \lambda_0) = \exp(-t \exp(-a_0 - a_1 x_0))$
     (`ssaltOperatingReliability`, equation (22)).
   - Operating $(1-\alpha)$-quantile $Q_{1-\alpha} = R_0^{-1}(1-\alpha) = -\log(1-\alpha)\lambda_0$
     (`ssaltOperatingQuantile`, equation `\eqref{eq:Q1-alpha}`, and exact inverse relation
     `ssaltOperatingReliability_quantile`).
2. **Fréchet derivatives and Multivariate Delta Method asymptotic normality (Theorems 8, 9, 10)**:
   - Exact Fréchet derivatives `hasFDerivAt_ssaltOperatingReliability`,
     `hasFDerivAt_ssaltOperatingQuantile`, and `hasFDerivAt_ssaltOperatingMTTF` on
     `EuclideanSpace ℝ (Fin 2)`.
   - Positive-semidefiniteness of the Huber sandwich matrix `posSemidef_ssaltSandwichMatrix`
     derived directly from `posSemidef_KMatrix`, and nonnegativity of the three asymptotic
     variances (`sigmaSqReliability_nonneg`, `sigmaSqQuantile_nonneg`, `sigmaSqMTTF_nonneg`).
   - Sign invariance of the reliability variance quadratic form
     `sigmaSqReliability_eq_paper_grad` relating the true gradient
     $\nabla h_R(a_0, a_1) = \left(R_0(t)\frac{t}{\lambda_0}, R_0(t)\frac{t x_0}{\lambda_0}\right)$
     of $R_0(t) = \exp(-t \exp(-a_0 - a_1 x_0))$ to the negatively signed vector printed in
     Theorem 8 (`\label{teo:theo_7}`, line 869), plus Section 5 disproof witnesses for the
     Theorem 8 prose formula/gradient sign and Theorem 9 line 904 prose quantile sign
     (`operatingReliabilityPaperFormula_ne_ssaltOperatingReliability`,
     `gradOperatingReliabilityPaper_ne_gradOperatingReliability`,
     `not_hasFDerivAt_ssaltOperatingReliability_paperGrad`,
     `quantilePaperProse_ne_ssaltOperatingQuantile`).
   - Multivariate Delta Method bridge lemmas (`tendstoInDistribution_operatingReliability_of_joint`,
     `tendstoInDistribution_operatingQuantile_of_joint`,
     `tendstoInDistribution_operatingMTTF_of_joint`) and end-to-end i.i.d. SSALT MDPDE theorems:
     - Theorem 8: `tendstoInDistribution_operatingReliability`.
     - Theorem 9: `tendstoInDistribution_operatingQuantile`.
     - Theorem 10: `tendstoInDistribution_operatingMTTF`.
3. **Direct, logit-transformed, and log-transformed confidence intervals**:
   - Direct asymptotic CIs (`directCI`).
   - Logit transform $\phi(R) = \log(R / (1 - R))$ (`ssaltLogit`), its derivative
     $\phi'(R) = \frac{1}{R(1 - R)}$ (`hasDerivAt_ssaltLogit`), exact algebraic inversion of the
     logit CI into
     $\left[\frac{\hat{R}}{\hat{R} + (1 - \hat{R}) S},
       \frac{\hat{R}}{\hat{R} + (1 - \hat{R}) / S}\right] \subset (0, 1)$
     (`logitReliabilityCI_subset_Ioo`, `ssaltLogit_logitReliabilityCILower`,
     `ssaltLogit_logitReliabilityCIUpper`), and discrepancy analysis for the typographical `$+$` vs
     `$\cdot$` in the denominator of $S$ on line 962 (`logitReliabilityDenominatorPaper_eq_one`,
     `logitReliabilityDenominatorPaper_ne_mul`).
   - Log-transformed CIs for $Q_{1-\alpha}$ and $E_T$ and their strict positivity without
     truncation (`logTransformedCI`, `logTransformedCI_subset_Ioi`).
4. **Intended-domain non-vacuity on the Section 5 simulation design**:
   - Concrete verification of the paper's Section 5 experimental design ($a_0 = 3.5, a_1 = -1,
     x_1 = 1, x_2 = 2, \tau_1 = 10, \tau_2 = 33, x_0 = 0.5, t = 5, \alpha = 0.1$) constructing, for
     every $\beta \ge 0$, a genuine i.i.d. product probability space with compact neighborhoods and
     measurable empirical MDPDE/MLE minimizers satisfying all hypotheses and all six CLT
     conclusions of Theorems 2, 4, 6 (Corollaries 3, 5, 7 at $\beta = 0$), 8, 9, and 10
     simultaneously (`exists_ssalt_section5_simulation_witness`).

## Main declarations

- `Papers.arxiv_2506_04445.ssaltOperatingMTTF`,
  `Papers.arxiv_2506_04445.ssaltOperatingReliability`,
  `Papers.arxiv_2506_04445.ssaltOperatingQuantile`,
  `Papers.arxiv_2506_04445.ssaltOperatingReliability_quantile`
- `Papers.arxiv_2506_04445.hasFDerivAt_ssaltOperatingReliability`,
  `Papers.arxiv_2506_04445.hasFDerivAt_ssaltOperatingQuantile`,
  `Papers.arxiv_2506_04445.hasFDerivAt_ssaltOperatingMTTF`
- `Papers.arxiv_2506_04445.ssaltSandwichMatrix`,
  `Papers.arxiv_2506_04445.posSemidef_ssaltSandwichMatrix`,
  `Papers.arxiv_2506_04445.sigmaSqReliability`,
  `Papers.arxiv_2506_04445.sigmaSqQuantile`,
  `Papers.arxiv_2506_04445.sigmaSqMTTF`
- `Papers.arxiv_2506_04445.operatingReliabilityPaperFormula_ne_ssaltOperatingReliability`,
  `Papers.arxiv_2506_04445.gradOperatingReliabilityPaper_ne_gradOperatingReliability`,
  `Papers.arxiv_2506_04445.not_hasFDerivAt_ssaltOperatingReliability_paperGrad`,
  `Papers.arxiv_2506_04445.quantilePaperProse_ne_ssaltOperatingQuantile`
- `Papers.arxiv_2506_04445.tendstoInDistribution_operatingReliability_of_joint`,
  `Papers.arxiv_2506_04445.tendstoInDistribution_operatingQuantile_of_joint`,
  `Papers.arxiv_2506_04445.tendstoInDistribution_operatingMTTF_of_joint`
- `Papers.arxiv_2506_04445.tendstoInDistribution_operatingReliability`,
  `Papers.arxiv_2506_04445.tendstoInDistribution_operatingQuantile`,
  `Papers.arxiv_2506_04445.tendstoInDistribution_operatingMTTF`
- `Papers.arxiv_2506_04445.ssaltLogit`, `Papers.arxiv_2506_04445.hasDerivAt_ssaltLogit`,
  `Papers.arxiv_2506_04445.logitReliabilityCI`,
  `Papers.arxiv_2506_04445.logitReliabilityCI_subset_Ioo`,
  `Papers.arxiv_2506_04445.logTransformedCI`,
  `Papers.arxiv_2506_04445.logTransformedCI_subset_Ioi`
- `Papers.arxiv_2506_04445.exists_ssalt_section5_simulation_witness`

## Source correspondence

- Section 4:
  - Equations (22)–(23) and Theorem 8: `ssaltOperatingReliability`,
    `gradOperatingReliability`, `gradOperatingReliabilityPaper`,
    `hasFDerivAt_ssaltOperatingReliability`, `sigmaSqReliability`,
    `sigmaSqReliability_eq_paper_grad`, `tendstoInDistribution_operatingReliability_of_joint`,
    `tendstoInDistribution_operatingReliability`.
  - Equations (24)–(25) and Theorem 9:
    `ssaltOperatingQuantile`, `ssaltOperatingReliability_quantile`, `gradOperatingQuantile`,
    `hasFDerivAt_ssaltOperatingQuantile`, `sigmaSqQuantile`,
    `tendstoInDistribution_operatingQuantile_of_joint`, `tendstoInDistribution_operatingQuantile`.
  - Equation (26) and Theorem 10:
    `ssaltOperatingMTTF`, `gradOperatingMTTF`, `hasFDerivAt_ssaltOperatingMTTF`, `sigmaSqMTTF`,
    `tendstoInDistribution_operatingMTTF_of_joint`, `tendstoInDistribution_operatingMTTF`.
  - Confidence intervals (Equation (27) and lines 940–982): `directCI`, `ssaltLogit`,
    `hasDerivAt_ssaltLogit`, `logitReliabilityScaleFactor`, `logitReliabilityCI`,
    `logitReliabilityCI_subset_Ioo`, `logTransformedCI`, `logTransformedCI_subset_Ioi`.
- Section 5: `exists_ssalt_section5_simulation_witness`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Real Set WithLp
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2506_04445

/-! ### 1. Lifetime Characteristics under Normal Operating Stress $x_0$ -/

/-- Normal operating scale parameter and mean time to failure (MTTF)
$$E_T = \mathbb{E}[T] = \lambda_0 = \exp(a_0 + a_1 x_0)$$
at normal operating stress level $x_0$ for parameter vector $\theta = (a_0, a_1)^\top \in
\mathbb{R}^2$ (Section 4, Equation `\eqref{eq:MTTF}`). -/
@[expose] noncomputable def ssaltOperatingMTTF (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (θ 0 + θ 1 * x₀)

@[simp]
theorem ssaltOperatingMTTF_eq_ssaltScale (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltOperatingMTTF x₀ θ = ssaltScale (θ 0) (θ 1) x₀ := rfl

theorem ssaltOperatingMTTF_pos (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    0 < ssaltOperatingMTTF x₀ θ :=
  Real.exp_pos _

theorem ssaltOperatingMTTF_ne_zero (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltOperatingMTTF x₀ θ ≠ 0 :=
  (ssaltOperatingMTTF_pos x₀ θ).ne'

/-- Normal operating reliability at mission time $t$ and operating stress $x_0$:
$$R_0(t) = \exp\left(-\frac{t}{\lambda_0}\right)$$
(Section 4, Equation (22)). -/
@[expose] noncomputable def ssaltOperatingReliability (x₀ t : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-t / ssaltOperatingMTTF x₀ θ)

/-- Equivalent double-exponential representation of $R_0(t)$ from Equation (22):
$$R_0(t) = \exp\left(-t \exp(-a_0 - a_1 x_0)\right).$$ -/
theorem ssaltOperatingReliability_eq_exp_neg_mul_exp
    (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltOperatingReliability x₀ t θ = Real.exp (-t * Real.exp (-θ 0 - θ 1 * x₀)) := by
  unfold ssaltOperatingReliability ssaltOperatingMTTF
  congr 1
  have hneg : -θ 0 - θ 1 * x₀ = -(θ 0 + θ 1 * x₀) := by ring
  rw [hneg, Real.exp_neg, div_eq_mul_inv]

theorem ssaltOperatingReliability_pos (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    0 < ssaltOperatingReliability x₀ t θ :=
  Real.exp_pos _

theorem ssaltOperatingReliability_lt_one (x₀ : ℝ) {t : ℝ} (ht : 0 < t)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltOperatingReliability x₀ t θ < 1 := by
  unfold ssaltOperatingReliability
  rw [Real.exp_lt_one_iff, div_lt_iff₀ (ssaltOperatingMTTF_pos x₀ θ), zero_mul, neg_lt_zero]
  exact ht

/-- Normal operating $(1-\alpha)$-quantile
$$Q_{1-\alpha} = R_0^{-1}(1-\alpha) = -\log(1-\alpha)\lambda_0$$
at operating stress level $x_0$ (Section 4, Equations (24)–(25) `\eqref{eq:Q1-alpha}`). -/
@[expose] noncomputable def ssaltOperatingQuantile (x₀ α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.log (1 - α) * ssaltOperatingMTTF x₀ θ

theorem ssaltOperatingQuantile_eq_neg_log_mul_mttf
    (x₀ α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltOperatingQuantile x₀ α θ = -Real.log (1 - α) * ssaltOperatingMTTF x₀ θ := rfl

theorem ssaltOperatingQuantile_pos (x₀ : ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    0 < ssaltOperatingQuantile x₀ α θ := by
  unfold ssaltOperatingQuantile
  refine mul_pos ?_ (ssaltOperatingMTTF_pos x₀ θ)
  rw [neg_pos]
  exact Real.log_neg (sub_pos.mpr hα₁) (by linarith)

/-- Exact inverse relationship $R_0(Q_{1-\alpha}) = 1 - \alpha$ confirming Equation (24)
$Q_{1-\alpha} = R_0^{-1}(1-\alpha)$ for $\alpha < 1$. -/
@[simp]
theorem ssaltOperatingReliability_quantile (x₀ : ℝ) {α : ℝ} (hα₁ : α < 1)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltOperatingReliability x₀ (ssaltOperatingQuantile x₀ α θ) θ = 1 - α := by
  unfold ssaltOperatingReliability ssaltOperatingQuantile
  have hmttf := ssaltOperatingMTTF_ne_zero x₀ θ
  have hdiv : -(-Real.log (1 - α) * ssaltOperatingMTTF x₀ θ) / ssaltOperatingMTTF x₀ θ =
      Real.log (1 - α) := by
    field_simp [hmttf]
  rw [hdiv, Real.exp_log (sub_pos.mpr hα₁)]

/-! ### 2. Gradients and Fréchet Derivatives on `EuclideanSpace ℝ (Fin 2)` -/

/-- Gradient vector $\nabla h_E(a_0, a_1)^\top = (E_T, E_T x_0)$ of the MTTF functional
$h_E(a_0, a_1) = \exp(a_0 + a_1 x_0)$ from Theorem 10. -/
@[expose] noncomputable def gradOperatingMTTF (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![ssaltOperatingMTTF x₀ θ, ssaltOperatingMTTF x₀ θ * x₀]

/-- Fréchet derivative of `ssaltOperatingMTTF x₀` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_ssaltOperatingMTTF (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ssaltOperatingMTTF x₀) (innerSL ℝ (gradOperatingMTTF x₀ θ)) θ := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ p0 x + p1 x * x₀)
      (p0 + p1.smulRight x₀) θ :=
    p0.hasFDerivAt.add (p1.hasFDerivAt.smul_const x₀)
  have hexp : HasFDerivAt (ssaltOperatingMTTF x₀)
      (Real.exp (p0 θ + p1 θ * x₀) • (p0 + p1.smulRight x₀)) θ := by
    change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (p0 x + p1 x * x₀)) _ θ
    exact (Real.hasDerivAt_exp (p0 θ + p1 θ * x₀)).comp_hasFDerivAt θ hlin
  refine hexp.congr_fderiv ?_
  ext h
  have hp0 (v : EuclideanSpace ℝ (Fin 2)) : p0 v = v 0 := rfl
  have hp1 (v : EuclideanSpace ℝ (Fin 2)) : p1 v = v 1 := rfl
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    hp0, hp1, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two, gradOperatingMTTF, Matrix.cons_val_zero, Matrix.cons_val_one,
    ssaltOperatingMTTF]
  ring

/-- True gradient vector
$$\nabla h_R(a_0, a_1)^\top =
\left(R_0(t)\frac{t}{\lambda_0},\; R_0(t)\frac{t x_0}{\lambda_0}\right)$$
of the normal operating reliability $R_0(t) = \exp(-t / \lambda_0) =
\exp(-t \exp(-a_0 - a_1 x_0))$. -/
@[expose] noncomputable def gradOperatingReliability (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![ssaltOperatingReliability x₀ t θ * (t / ssaltOperatingMTTF x₀ θ),
    ssaltOperatingReliability x₀ t θ * (t * x₀ / ssaltOperatingMTTF x₀ θ)]

/-- The negatively signed gradient vector
$$\left(-R_0(t)\frac{t}{\lambda_0},\; -R_0(t)\frac{t x_0}{\lambda_0}\right)$$
printed in the prose of Theorem 8 (`\label{teo:theo_7}`, `Main_Exponential_MPDE.tex` line 869,
where the prose writes $\exp(-t \exp(a_0 + a_1 x_0))$ without the inner minus signs of
Equation (22)). -/
@[expose] noncomputable def gradOperatingReliabilityPaper (x₀ t : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -gradOperatingReliability x₀ t θ

/-- Fréchet derivative of `ssaltOperatingReliability x₀ t` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_ssaltOperatingReliability (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ssaltOperatingReliability x₀ t)
      (innerSL ℝ (gradOperatingReliability x₀ t θ)) θ := by
  have hmttf := hasFDerivAt_ssaltOperatingMTTF x₀ θ
  have hne := ssaltOperatingMTTF_ne_zero x₀ θ
  have hquot : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -t / ssaltOperatingMTTF x₀ x)
      (((t / ssaltOperatingMTTF x₀ θ ^ 2) : ℝ) • innerSL ℝ (gradOperatingMTTF x₀ θ)) θ := by
    have hinv : HasDerivAt (fun y : ℝ ↦ -t / y) (t / ssaltOperatingMTTF x₀ θ ^ 2)
        (ssaltOperatingMTTF x₀ θ) := by
      have h1 := (hasDerivAt_inv hne).const_mul (-t)
      convert h1 using 1
      · ext y; rw [div_eq_mul_inv]
      · ring
    exact hinv.comp_hasFDerivAt θ hmttf
  have hexp : HasFDerivAt (ssaltOperatingReliability x₀ t)
      (Real.exp (-t / ssaltOperatingMTTF x₀ θ) •
        (((t / ssaltOperatingMTTF x₀ θ ^ 2) : ℝ) • innerSL ℝ (gradOperatingMTTF x₀ θ))) θ :=
    (Real.hasDerivAt_exp (-t / ssaltOperatingMTTF x₀ θ)).comp_hasFDerivAt θ hquot
  refine hexp.congr_fderiv ?_
  ext h
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, gradOperatingMTTF,
    gradOperatingReliability, Matrix.cons_val_zero, Matrix.cons_val_one,
    ssaltOperatingReliability]
  field_simp [hne]

/-- Gradient vector $\nabla h_Q(a_0, a_1)^\top = (Q_{1-\alpha}, Q_{1-\alpha} x_0)$ of the
$(1-\alpha)$-quantile functional $h_Q(a_0, a_1) = -\log(1-\alpha)\exp(a_0 + a_1 x_0)$ from
Theorem 9. -/
@[expose] noncomputable def gradOperatingQuantile (x₀ α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![ssaltOperatingQuantile x₀ α θ, ssaltOperatingQuantile x₀ α θ * x₀]

/-- Fréchet derivative of `ssaltOperatingQuantile x₀ α` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_ssaltOperatingQuantile (x₀ α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ssaltOperatingQuantile x₀ α)
      (innerSL ℝ (gradOperatingQuantile x₀ α θ)) θ := by
  have hmttf := (hasFDerivAt_ssaltOperatingMTTF x₀ θ).const_mul (-Real.log (1 - α))
  refine hmttf.congr_fderiv ?_
  ext h
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, gradOperatingMTTF, gradOperatingQuantile,
    Matrix.cons_val_zero, Matrix.cons_val_one, ssaltOperatingQuantile]
  ring

/-! ### 3. Asymptotic Variances and Theorems 8, 9, and 10 via the Multivariate Delta Method -/

/-- The $2 \times 2$ Huber sandwich asymptotic covariance matrix
$$\Sigma_\beta(a_0, a_1) =
\boldsymbol{J}_\beta(a_0, a_1)^{-1} \boldsymbol{K}_\beta(a_0, a_1)
\boldsymbol{J}_\beta(a_0, a_1)^{-1}$$
from Theorems 6, 8, 9, and 10. -/
@[expose] noncomputable def ssaltSandwichMatrix (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ * KMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂ *
    (JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹

/-- For $\beta + 1 \ne 0$, $2\beta + 1 \ne 0$, $0 < \tau_1 < \tau_2$, and $x_1 \ne x_2$, the Huber
sandwich covariance matrix $\Sigma_\beta(a_0, a_1)$ is positive semidefinite. -/
theorem posSemidef_ssaltSandwichMatrix {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ}
    (hβ : β + 1 ≠ 0) (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂) :
    (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).PosSemidef := by
  unfold ssaltSandwichMatrix
  have hJ := posDef_JMatrix (a₀ := a₀) (a₁ := a₁) hβ hτ₁ hτ hx
  have hK : (KMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).PosSemidef :=
    posSemidef_KMatrix hβ h2β hτ₁ hτ
  have hpos := hK.mul_mul_conjTranspose_same (JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹
  rwa [hJ.inv.isHermitian.eq] at hpos

/-- Asymptotic variance $\sigma_\beta(R_0(t))^2 =
\nabla h_R(a_0, a_1)^\top \Sigma_\beta(a_0, a_1) \nabla h_R(a_0, a_1)$ of the estimated
reliability $\hat{R}_0^\beta(t)$ from Theorem 8. -/
@[expose] noncomputable def sigmaSqReliability (β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ t : ℝ) : ℝ :=
  (gradOperatingReliability x₀ t (toLp 2 ![a₀, a₁])).ofLp ⬝ᵥ
    (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).mulVec
      (gradOperatingReliability x₀ t (toLp 2 ![a₀, a₁])).ofLp

/-- Because $\sigma_\beta(R_0(t))^2$ is a quadratic form in $\nabla h_R$, evaluating it with the
negatively signed vector `gradOperatingReliabilityPaper` printed in Theorem 8 line 869 yields the
exact same asymptotic variance `sigmaSqReliability`. -/
theorem sigmaSqReliability_eq_paper_grad (β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ t : ℝ) :
    (gradOperatingReliabilityPaper x₀ t (toLp 2 ![a₀, a₁])).ofLp ⬝ᵥ
        (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).mulVec
          (gradOperatingReliabilityPaper x₀ t (toLp 2 ![a₀, a₁])).ofLp =
      sigmaSqReliability β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ t := by
  unfold gradOperatingReliabilityPaper sigmaSqReliability
  simp [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]

/-- Discrepancy witness for Theorem 8 (`\label{teo:theo_7}`, `Main_Exponential_MPDE.tex`
line 869) on the Section 5 parameters ($a_0 = 3.5, a_1 = -1, x_0 = 0.5, t = 5$): the prose
formula $\exp(-t \exp(a_0 + a_1 x_0))$ missing the inner minus signs disagrees strictly with
`ssaltOperatingReliability`. -/
theorem operatingReliabilityPaperFormula_ne_ssaltOperatingReliability :
    Real.exp (-5 * Real.exp (3.5 + (-1 : ℝ) * 0.5)) ≠
      ssaltOperatingReliability 0.5 5 !₂[3.5, -1] := by
  rw [ssaltOperatingReliability_eq_exp_neg_mul_exp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  intro h
  have hinj := Real.exp_injective h
  have hexp : Real.exp (3 : ℝ) = Real.exp (-3 : ℝ) := by linarith
  have hlt : Real.exp (-3 : ℝ) < Real.exp (3 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Discrepancy witness for Theorem 8 (`\label{teo:theo_7}`, line 869) on the Section 5
parameters: the negatively signed vector `gradOperatingReliabilityPaper` printed in the prose
disagrees strictly with the true gradient `gradOperatingReliability`. -/
theorem gradOperatingReliabilityPaper_ne_gradOperatingReliability :
    gradOperatingReliabilityPaper 0.5 5 !₂[3.5, -1] ≠
      gradOperatingReliability 0.5 5 !₂[3.5, -1] := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp only [gradOperatingReliabilityPaper, PiLp.neg_apply] at h0
  have hpos : 0 < gradOperatingReliability 0.5 5 !₂[3.5, -1] 0 := by
    simp only [gradOperatingReliability, Matrix.cons_val_zero]
    exact mul_pos (ssaltOperatingReliability_pos _ _ _)
      (div_pos (by norm_num) (ssaltOperatingMTTF_pos _ _))
  linarith

/-- Discrepancy witness showing that `innerSL ℝ (gradOperatingReliabilityPaper ...)` is not the
Fréchet derivative of `ssaltOperatingReliability` at the Section 5 design parameters. -/
theorem not_hasFDerivAt_ssaltOperatingReliability_paperGrad :
    ¬ HasFDerivAt (ssaltOperatingReliability 0.5 5)
        (innerSL ℝ (gradOperatingReliabilityPaper 0.5 5 !₂[3.5, -1])) !₂[3.5, -1] := by
  intro h
  set g := gradOperatingReliability 0.5 5 !₂[3.5, -1]
  have heq := (hasFDerivAt_ssaltOperatingReliability 0.5 5 !₂[3.5, -1]).unique h
  have hv : inner ℝ g g = -inner ℝ g g := by
    simpa [g, innerSL_apply_apply, gradOperatingReliabilityPaper, inner_neg_left] using
      congrArg (fun f ↦ f g) heq
  have hself : inner ℝ g g = 0 := by linarith
  have hzero : g = 0 := inner_self_eq_zero.mp hself
  exact gradOperatingReliabilityPaper_ne_gradOperatingReliability
    (by change -g = g; rw [hzero, neg_zero])

/-- Discrepancy witness for Theorem 9 (`\label{teo:theo_8}`, `Main_Exponential_MPDE.tex`
line 904) on the Section 5 parameters ($a_0 = 3.5, a_1 = -1, x_0 = 0.5, \alpha = 0.1$): the
prose formula $\log(1-\alpha)\lambda_0$ missing the leading minus sign disagrees strictly with
`ssaltOperatingQuantile`. -/
theorem quantilePaperProse_ne_ssaltOperatingQuantile :
    Real.log (1 - 0.1) * ssaltOperatingMTTF 0.5 !₂[3.5, -1] ≠
      ssaltOperatingQuantile 0.5 0.1 !₂[3.5, -1] := by
  have hpos : 0 < ssaltOperatingQuantile 0.5 0.1 !₂[3.5, -1] :=
    ssaltOperatingQuantile_pos 0.5 (by norm_num) (by norm_num) !₂[3.5, -1]
  have hneg : Real.log (1 - 0.1) * ssaltOperatingMTTF 0.5 !₂[3.5, -1] < 0 := by
    rw [ssaltOperatingQuantile_eq_neg_log_mul_mttf, neg_mul] at hpos
    linarith
  exact ne_of_lt (lt_trans hneg hpos)

theorem sigmaSqReliability_nonneg {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ}
    (hβ : β + 1 ≠ 0) (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂)
    (x₀ t : ℝ) :
    0 ≤ sigmaSqReliability β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ t :=
  (posSemidef_ssaltSandwichMatrix hβ h2β hτ₁ hτ hx).dotProduct_mulVec_nonneg _

/-- Asymptotic variance $\sigma_\beta(Q_{1-\alpha})^2 =
\nabla h_Q(a_0, a_1)^\top \Sigma_\beta(a_0, a_1) \nabla h_Q(a_0, a_1)$ of the estimated
$(1-\alpha)$-quantile $\hat{Q}_{1-\alpha}^\beta$ from Theorem 9. -/
@[expose] noncomputable def sigmaSqQuantile (β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ α : ℝ) : ℝ :=
  (gradOperatingQuantile x₀ α (toLp 2 ![a₀, a₁])).ofLp ⬝ᵥ
    (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).mulVec
      (gradOperatingQuantile x₀ α (toLp 2 ![a₀, a₁])).ofLp

theorem sigmaSqQuantile_nonneg {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ}
    (hβ : β + 1 ≠ 0) (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂)
    (x₀ α : ℝ) :
    0 ≤ sigmaSqQuantile β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ α :=
  (posSemidef_ssaltSandwichMatrix hβ h2β hτ₁ hτ hx).dotProduct_mulVec_nonneg _

/-- Asymptotic variance $\sigma_\beta(E_T)^2 =
\nabla h_E(a_0, a_1)^\top \Sigma_\beta(a_0, a_1) \nabla h_E(a_0, a_1)$ of the estimated MTTF
$\hat{E}_T^\beta$ from Theorem 10. -/
@[expose] noncomputable def sigmaSqMTTF (β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ : ℝ) : ℝ :=
  (gradOperatingMTTF x₀ (toLp 2 ![a₀, a₁])).ofLp ⬝ᵥ
    (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).mulVec
      (gradOperatingMTTF x₀ (toLp 2 ![a₀, a₁])).ofLp

theorem sigmaSqMTTF_nonneg {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ}
    (hβ : β + 1 ≠ 0) (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂)
    (x₀ : ℝ) :
    0 ≤ sigmaSqMTTF β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ :=
  (posSemidef_ssaltSandwichMatrix hβ h2β hτ₁ hτ hx).dotProduct_mulVec_nonneg _

/-- Exact scaling relation between the quantile and MTTF asymptotic variances:
$$\sigma_\beta(Q_{1-\alpha})^2 = (-\log(1-\alpha))^2 \sigma_\beta(E_T)^2.$$ -/
theorem sigmaSqQuantile_eq_sq_log_mul_sigmaSqMTTF (β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ α : ℝ) :
    sigmaSqQuantile β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ α =
      (-Real.log (1 - α)) ^ 2 * sigmaSqMTTF β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ := by
  unfold sigmaSqQuantile sigmaSqMTTF gradOperatingQuantile gradOperatingMTTF
    ssaltOperatingQuantile
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max b 0 ^ 2)
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have h1 : max b 0 ^ 2 ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
  have h2 : max b 0 ≤ √(N : ℝ) := by
    rw [← Real.sqrt_sq (le_max_right b 0)]
    exact Real.sqrt_le_sqrt h1
  exact (le_max_left b 0).trans h2

private lemma tendstoInDistribution_operating_of_joint
    {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ}
    {θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ (Fin 2)}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {grad : EuclideanSpace ℝ (Fin 2)}
    (hβ : β + 1 ≠ 0) (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂)
    (hr : Tendsto r l atTop)
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hφ_meas : Measurable φ) (hφ : HasFDerivAt φ (innerSL ℝ grad) !₂[a₀, a₁])
    (hXZ : TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - !₂[a₀, a₁])) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)) P')
    (hW : HasLaw W
      (gaussianReal 0
        (Real.toNNReal (grad.ofLp ⬝ᵥ (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).mulVec grad.ofLp)))
      P'') :
    TendstoInDistribution (fun i ω ↦ r i * (φ (θ_hat i ω) - φ !₂[a₀, a₁])) l W P P'' := by
  have hJ := posDef_JMatrix (a₀ := a₀) (a₁ := a₁) hβ hτ₁ hτ hx
  have hS : (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).PosSemidef := by
    have hpos := (posSemidef_KMatrix (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) (x₂ := x₂)
      hβ h2β hτ₁ hτ).mul_mul_conjTranspose_same (JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹
    rwa [hJ.inv.isHermitian.eq] at hpos
  have hnn : Real.toNNReal (grad.ofLp ⬝ᵥ
        (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).mulVec grad.ofLp) =
      ⟨grad.ofLp ⬝ᵥ (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).mulVec grad.ofLp,
        hS.dotProduct_mulVec_nonneg _⟩ :=
    NNReal.coe_injective (Real.coe_toNNReal _ (hS.dotProduct_mulVec_nonneg _))
  rw [hnn] at hW
  exact tendstoInDistribution_smul_fderiv_gaussianReal hS hr hθ_meas hφ_meas hφ hXZ hZ hW

/-- Multivariate Delta Method bridge for Theorem 8: derives asymptotic
normality of the estimated normal operating reliability $\hat{R}_0^\beta(t)$ at mission time
$t > 0$ from joint asymptotic normality of $\hat{\theta}_i$ around $(a_0, a_1)^\top$. -/
theorem tendstoInDistribution_operatingReliability_of_joint
    {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ t : ℝ}
    {θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ (Fin 2)}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hβ : β + 1 ≠ 0) (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂)
    (ht : 0 < t) (hr : Tendsto r l atTop)
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hXZ : TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - !₂[a₀, a₁])) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)) P')
    (hW : HasLaw W
      (gaussianReal 0 (Real.toNNReal (sigmaSqReliability β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ t))) P'') :
    0 < ssaltOperatingReliability x₀ t !₂[a₀, a₁] ∧
      ssaltOperatingReliability x₀ t !₂[a₀, a₁] < 1 ∧
      TendstoInDistribution
        (fun i ω ↦ r i *
          (ssaltOperatingReliability x₀ t (θ_hat i ω) -
            ssaltOperatingReliability x₀ t !₂[a₀, a₁]))
        l W P P'' :=
  ⟨ssaltOperatingReliability_pos x₀ t !₂[a₀, a₁],
    ssaltOperatingReliability_lt_one x₀ ht !₂[a₀, a₁],
    tendstoInDistribution_operating_of_joint hβ h2β hτ₁ hτ hx hr hθ_meas
      (continuous_iff_continuousAt.mpr fun θ ↦
        (hasFDerivAt_ssaltOperatingReliability x₀ t θ).continuousAt).measurable
      (hasFDerivAt_ssaltOperatingReliability x₀ t !₂[a₀, a₁]) hXZ hZ hW⟩

/-- Multivariate Delta Method bridge for Theorem 9: derives asymptotic
normality of the estimated normal operating $(1-\alpha)$-quantile $\hat{Q}_{1-\alpha}^\beta$
for $\alpha \in (0, 1)$ from joint asymptotic normality of $\hat{\theta}_i$ around
$(a_0, a_1)^\top$. -/
theorem tendstoInDistribution_operatingQuantile_of_joint
    {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ α : ℝ}
    {θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ (Fin 2)}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hβ : β + 1 ≠ 0) (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hr : Tendsto r l atTop)
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hXZ : TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - !₂[a₀, a₁])) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)) P')
    (hW : HasLaw W
      (gaussianReal 0 (Real.toNNReal (sigmaSqQuantile β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ α))) P'') :
    0 < ssaltOperatingQuantile x₀ α !₂[a₀, a₁] ∧
      ssaltOperatingReliability x₀ (ssaltOperatingQuantile x₀ α !₂[a₀, a₁]) !₂[a₀, a₁] = 1 - α ∧
      TendstoInDistribution
        (fun i ω ↦ r i *
          (ssaltOperatingQuantile x₀ α (θ_hat i ω) -
            ssaltOperatingQuantile x₀ α !₂[a₀, a₁]))
        l W P P'' :=
  ⟨ssaltOperatingQuantile_pos x₀ hα₀ hα₁ !₂[a₀, a₁],
    ssaltOperatingReliability_quantile x₀ hα₁ !₂[a₀, a₁],
    tendstoInDistribution_operating_of_joint hβ h2β hτ₁ hτ hx hr hθ_meas
      (continuous_iff_continuousAt.mpr fun θ ↦
        (hasFDerivAt_ssaltOperatingQuantile x₀ α θ).continuousAt).measurable
      (hasFDerivAt_ssaltOperatingQuantile x₀ α !₂[a₀, a₁]) hXZ hZ hW⟩

/-- Multivariate Delta Method bridge for Theorem 10: derives asymptotic
normality of the estimated normal operating MTTF $\hat{E}_T^\beta$ from joint asymptotic normality
of $\hat{\theta}_i$ around $(a_0, a_1)^\top$. -/
theorem tendstoInDistribution_operatingMTTF_of_joint
    {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ : ℝ}
    {θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ (Fin 2)}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hβ : β + 1 ≠ 0) (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂)
    (hr : Tendsto r l atTop)
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hXZ : TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - !₂[a₀, a₁])) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)) P')
    (hW : HasLaw W
      (gaussianReal 0 (Real.toNNReal (sigmaSqMTTF β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀))) P'') :
    TendstoInDistribution
      (fun i ω ↦ r i *
        (ssaltOperatingMTTF x₀ (θ_hat i ω) -
          ssaltOperatingMTTF x₀ !₂[a₀, a₁]))
      l W P P'' :=
  tendstoInDistribution_operating_of_joint hβ h2β hτ₁ hτ hx hr hθ_meas
    (continuous_iff_continuousAt.mpr fun θ ↦
      (hasFDerivAt_ssaltOperatingMTTF x₀ θ).continuousAt).measurable
    (hasFDerivAt_ssaltOperatingMTTF x₀ !₂[a₀, a₁]) hXZ hZ hW

/-- **Theorem 8 (`\label{teo:theo_7}`, Section 4)**: asymptotic distribution of the estimated
normal operating reliability $\hat{R}_0^\beta(t) = R_0(t; \hat{a}_0^\beta, \hat{a}_1^\beta)$ at
mission time $t > 0$ for the empirical SSALT MDPDE ($\beta \ge 0$, $0 < \tau_1 < \tau_2$,
$x_1 \ne x_2$):
$$\sqrt{N}\left(\hat{R}_0^\beta(t) - R_0(t)\right) \xrightarrow[N \to \infty]{\mathscr{L}}
\mathcal{N}\left(0, \sigma_\beta(R_0(t))^2\right).$$ -/
theorem tendstoInDistribution_operatingReliability
    {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ t : ℝ} {D₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {T : ℕ → Ω → ℝ} {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hβ : 0 ≤ β) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂) (ht : 0 < t)
    (hD₀ : IsCompact D₀) (hθ₀_int : !₂[a₀, a₁] ∈ interior D₀)
    (hindep : iIndepFun T P)
    (hlaw : ∀ k, HasLaw (T k)
      (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P)
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) P)
    (hθ_in : ∀ N ω, θ_hat N ω ∈ D₀)
    (hθ_min : ∀ (N : ℕ) ω, IsMinOn (fun θ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (T k ω) θ) D₀ (θ_hat N ω))
    (hW : HasLaw W
      (gaussianReal 0 (Real.toNNReal (sigmaSqReliability β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ t))) P'') :
    0 < ssaltOperatingReliability x₀ t !₂[a₀, a₁] ∧
      ssaltOperatingReliability x₀ t !₂[a₀, a₁] < 1 ∧
      TendstoInDistribution
        (fun (N : ℕ) ω ↦ √(N : ℝ) *
          (ssaltOperatingReliability x₀ t (θ_hat N ω) -
            ssaltOperatingReliability x₀ t !₂[a₀, a₁]))
        atTop W (fun _ ↦ P) P'' :=
  tendstoInDistribution_operatingReliability_of_joint (by linarith) (by linarith) hτ₁ hτ hx ht
    tendsto_sqrt_natCast_atTop hθ_meas
    (tendstoInDistribution_mdpde_joint hβ hτ₁ hτ hx hD₀ hθ₀_int hindep hlaw
      hθ_meas hθ_in hθ_min HasLaw.id)
    HasLaw.id hW

/-- **Theorem 9 (`\label{teo:theo_8}`, Section 4)**: well-posedness and asymptotic distribution
of the estimated normal operating $(1-\alpha)$-quantile
$\hat{Q}_{1-\alpha}^\beta = Q_{1-\alpha}(\hat{a}_0^\beta, \hat{a}_1^\beta)$ for
$\alpha \in (0, 1)$ and the empirical SSALT MDPDE ($\beta \ge 0$, $0 < \tau_1 < \tau_2$,
$x_1 \ne x_2$): $Q_{1-\alpha} > 0$, $R_0(Q_{1-\alpha}) = 1 - \alpha$, and
$$\sqrt{N}\left(\hat{Q}_{1-\alpha}^\beta - Q_{1-\alpha}\right)
\xrightarrow[N \to \infty]{\mathscr{L}}
\mathcal{N}\left(0, \sigma_\beta(Q_{1-\alpha})^2\right).$$ -/
theorem tendstoInDistribution_operatingQuantile
    {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ α : ℝ} {D₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {T : ℕ → Ω → ℝ} {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hβ : 0 ≤ β) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hD₀ : IsCompact D₀) (hθ₀_int : !₂[a₀, a₁] ∈ interior D₀)
    (hindep : iIndepFun T P)
    (hlaw : ∀ k, HasLaw (T k)
      (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P)
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) P)
    (hθ_in : ∀ N ω, θ_hat N ω ∈ D₀)
    (hθ_min : ∀ (N : ℕ) ω, IsMinOn (fun θ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (T k ω) θ) D₀ (θ_hat N ω))
    (hW : HasLaw W
      (gaussianReal 0 (Real.toNNReal (sigmaSqQuantile β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ α))) P'') :
    0 < ssaltOperatingQuantile x₀ α !₂[a₀, a₁] ∧
      ssaltOperatingReliability x₀ (ssaltOperatingQuantile x₀ α !₂[a₀, a₁]) !₂[a₀, a₁] = 1 - α ∧
      TendstoInDistribution
        (fun (N : ℕ) ω ↦ √(N : ℝ) *
          (ssaltOperatingQuantile x₀ α (θ_hat N ω) -
            ssaltOperatingQuantile x₀ α !₂[a₀, a₁]))
        atTop W (fun _ ↦ P) P'' :=
  tendstoInDistribution_operatingQuantile_of_joint (by linarith) (by linarith) hτ₁ hτ hx
    hα₀ hα₁ tendsto_sqrt_natCast_atTop hθ_meas
    (tendstoInDistribution_mdpde_joint hβ hτ₁ hτ hx hD₀ hθ₀_int hindep hlaw
      hθ_meas hθ_in hθ_min HasLaw.id)
    HasLaw.id hW

/-- **Theorem 10 (`\label{teo:theo_9}`, Section 4)**: asymptotic distribution of the estimated
normal operating MTTF $\hat{E}_T^\beta = E_T(\hat{a}_0^\beta, \hat{a}_1^\beta)$ for the
empirical SSALT MDPDE ($\beta \ge 0$, $0 < \tau_1 < \tau_2$, $x_1 \ne x_2$):
$$\sqrt{N}\left(\hat{E}_T^\beta - E_T\right) \xrightarrow[N \to \infty]{\mathscr{L}}
\mathcal{N}\left(0, \sigma_\beta(E_T)^2\right).$$ -/
theorem tendstoInDistribution_operatingMTTF
    {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ : ℝ} {D₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {T : ℕ → Ω → ℝ} {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hβ : 0 ≤ β) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ x₂)
    (hD₀ : IsCompact D₀) (hθ₀_int : !₂[a₀, a₁] ∈ interior D₀)
    (hindep : iIndepFun T P)
    (hlaw : ∀ k, HasLaw (T k)
      (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P)
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) P)
    (hθ_in : ∀ N ω, θ_hat N ω ∈ D₀)
    (hθ_min : ∀ (N : ℕ) ω, IsMinOn (fun θ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (T k ω) θ) D₀ (θ_hat N ω))
    (hW : HasLaw W
      (gaussianReal 0 (Real.toNNReal (sigmaSqMTTF β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀))) P'') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) *
        (ssaltOperatingMTTF x₀ (θ_hat N ω) -
          ssaltOperatingMTTF x₀ !₂[a₀, a₁]))
      atTop W (fun _ ↦ P) P'' :=
  tendstoInDistribution_operatingMTTF_of_joint (by linarith) (by linarith) hτ₁ hτ hx
    tendsto_sqrt_natCast_atTop hθ_meas
    (tendstoInDistribution_mdpde_joint hβ hτ₁ hτ hx hD₀ hθ₀_int hindep hlaw
      hθ_meas hθ_in hθ_min HasLaw.id)
    HasLaw.id hW

/-! ### 4. Direct, Logit-Transformed, and Log-Transformed Confidence Intervals -/

/-- Direct two-sided asymptotic confidence interval
$$\left[\hat{\theta} - z_{\alpha/2} \frac{\sigma}{\sqrt{N}},\;
\hat{\theta} + z_{\alpha/2} \frac{\sigma}{\sqrt{N}}\right]$$
from Section 4 (`Main_Exponential_MPDE.tex` line 941). -/
@[expose] noncomputable def directCI (est sigma z N : ℝ) : Set ℝ :=
  Set.Icc (est - z * (sigma / Real.sqrt N)) (est + z * (sigma / Real.sqrt N))

theorem mem_directCI_self {est sigma z : ℝ} (hsigma : 0 ≤ sigma) (hz : 0 ≤ z) (N : ℝ) :
    est ∈ directCI est sigma z N := by
  unfold directCI
  have hrad : 0 ≤ z * (sigma / Real.sqrt N) :=
    mul_nonneg hz (div_nonneg hsigma (Real.sqrt_nonneg N))
  exact ⟨by linarith, by linarith⟩

/-- Logit transformation $\phi(R) = \mathrm{logit}(R) = \log\left(\frac{R}{1 - R}\right)$ on
$(0, 1)$ (Section 4, Equation (27), line 951). -/
@[expose] noncomputable def ssaltLogit (R : ℝ) : ℝ :=
  Real.log (R / (1 - R))

/-- For $R \in (0, 1)$, the derivative of $\mathrm{logit}(R) = \log(R / (1 - R))$ is
$\phi'(R) = \frac{1}{R(1 - R)}$. -/
theorem hasDerivAt_ssaltLogit {R : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1) :
    HasDerivAt ssaltLogit (1 / (R * (1 - R))) R := by
  have h1R : 0 < 1 - R := sub_pos.mpr hR₁
  have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 R := hasDerivAt_id R
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) R :=
    (hasDerivAt_const R (1 : ℝ)).sub (hasDerivAt_id R)
  have hquot : HasDerivAt (fun x : ℝ ↦ x / (1 - x)) (1 / (1 - R) ^ 2) R := by
    refine (h1.div h2 h1R.ne').congr_deriv ?_
    ring
  have hlog := hquot.log (div_pos hR₀ h1R).ne'
  refine hlog.congr_deriv ?_
  field_simp [hR₀.ne', h1R.ne']

/-- Scale factor $S = \exp\left(\frac{z_{\alpha/2}}{\sqrt{N}}
\frac{\sigma_\beta(R_0(t))}{\hat{R}_{\beta, 0}(t)(1 - \hat{R}_{\beta, 0}(t))}\right)$ for the
logit-transformed reliability confidence interval (Viveros & Balakrishnan 1993; Section 4,
lines 960–962). -/
@[expose] noncomputable def logitReliabilityScaleFactor (R_hat sigma z N : ℝ) : ℝ :=
  Real.exp ((z / Real.sqrt N) * (sigma / (R_hat * (1 - R_hat))))

/-- In `Main_Exponential_MPDE.tex` line 962, the denominator of the exponent of $S$ is printed
with a `$+$` sign as $\hat{R}_{\beta, 0}(t) + (1 - \hat{R}_{\beta, 0}(t))$ (which simplifies
identically to $1$) instead of the logit-derivative product
$\hat{R}_{\beta, 0}(t)(1 - \hat{R}_{\beta, 0}(t))$. -/
theorem logitReliabilityDenominatorPaper_eq_one (R_hat : ℝ) :
    R_hat + (1 - R_hat) = 1 := by
  ring

theorem logitReliabilityDenominatorPaper_ne_mul {R_hat : ℝ}
    (hR₀ : 0 < R_hat) (hR₁ : R_hat < 1) :
    R_hat + (1 - R_hat) ≠ R_hat * (1 - R_hat) := by
  rw [logitReliabilityDenominatorPaper_eq_one]
  have hpos : 0 < R_hat ^ 2 + (1 - R_hat) ^ 2 :=
    add_pos (sq_pos_of_pos hR₀) (sq_pos_of_pos (sub_pos.mpr hR₁))
  have hid : 1 - R_hat * (1 - R_hat) = R_hat ^ 2 + (1 - R_hat) ^ 2 + R_hat * (1 - R_hat) := by
    ring
  have hprod : 0 < R_hat * (1 - R_hat) := mul_pos hR₀ (sub_pos.mpr hR₁)
  linarith

/-- Lower endpoint $\frac{\hat{R}}{\hat{R} + (1 - \hat{R}) S}$ of the logit-transformed
reliability confidence interval (Section 4, line 960). -/
@[expose] noncomputable def logitReliabilityCILower (R_hat S : ℝ) : ℝ :=
  R_hat / (R_hat + (1 - R_hat) * S)

/-- Upper endpoint $\frac{\hat{R}}{\hat{R} + (1 - \hat{R}) / S}$ of the logit-transformed
reliability confidence interval (Section 4, line 960). -/
@[expose] noncomputable def logitReliabilityCIUpper (R_hat S : ℝ) : ℝ :=
  R_hat / (R_hat + (1 - R_hat) / S)

/-- Logit-transformed confidence interval
$$\left[\frac{\hat{R}}{\hat{R} + (1 - \hat{R}) S},\;
\frac{\hat{R}}{\hat{R} + (1 - \hat{R}) / S}\right]$$
for the normal operating reliability $R_0(t)$ (Section 4, line 960). -/
@[expose] noncomputable def logitReliabilityCI (R_hat S : ℝ) : Set ℝ :=
  Set.Icc (logitReliabilityCILower R_hat S) (logitReliabilityCIUpper R_hat S)

/-- Exact logit inversion at the lower endpoint:
$\mathrm{logit}\left(\frac{\hat{R}}{\hat{R} + (1 - \hat{R}) S}\right) =
\mathrm{logit}(\hat{R}) - \log S$. -/
theorem ssaltLogit_logitReliabilityCILower {R_hat S : ℝ}
    (hR₀ : 0 < R_hat) (hR₁ : R_hat < 1) (hS : 0 < S) :
    ssaltLogit (logitReliabilityCILower R_hat S) = ssaltLogit R_hat - Real.log S := by
  unfold ssaltLogit logitReliabilityCILower
  have h1R : 0 < 1 - R_hat := sub_pos.mpr hR₁
  have hden : 0 < R_hat + (1 - R_hat) * S := add_pos hR₀ (mul_pos h1R hS)
  have hratio : R_hat / (R_hat + (1 - R_hat) * S) /
      (1 - R_hat / (R_hat + (1 - R_hat) * S)) = (R_hat / (1 - R_hat)) / S := by
    field_simp [hden.ne', h1R.ne', hS.ne']
    ring
  rw [hratio, Real.log_div (div_pos hR₀ h1R).ne' hS.ne']

/-- Exact logit inversion at the upper endpoint:
$\mathrm{logit}\left(\frac{\hat{R}}{\hat{R} + (1 - \hat{R}) / S}\right) =
\mathrm{logit}(\hat{R}) + \log S$. -/
theorem ssaltLogit_logitReliabilityCIUpper {R_hat S : ℝ}
    (hR₀ : 0 < R_hat) (hR₁ : R_hat < 1) (hS : 0 < S) :
    ssaltLogit (logitReliabilityCIUpper R_hat S) = ssaltLogit R_hat + Real.log S := by
  unfold ssaltLogit logitReliabilityCIUpper
  have h1R : 0 < 1 - R_hat := sub_pos.mpr hR₁
  have hden : 0 < R_hat + (1 - R_hat) / S := add_pos hR₀ (div_pos h1R hS)
  have hratio : R_hat / (R_hat + (1 - R_hat) / S) /
      (1 - R_hat / (R_hat + (1 - R_hat) / S)) = (R_hat / (1 - R_hat)) * S := by
    field_simp [hden.ne', h1R.ne', hS.ne']
    ring
  rw [hratio, Real.log_mul (div_pos hR₀ h1R).ne' hS.ne']

/-- For $\hat{R} \in (0, 1)$ and $S \ge 1$, the logit-transformed reliability confidence interval
is non-empty and lies strictly inside $(0, 1)$ without requiring truncation (Section 4,
line 954). -/
theorem logitReliabilityCILower_le_upper {R_hat S : ℝ}
    (hR₀ : 0 < R_hat) (hR₁ : R_hat < 1) (hS : 1 ≤ S) :
    logitReliabilityCILower R_hat S ≤ logitReliabilityCIUpper R_hat S := by
  unfold logitReliabilityCILower logitReliabilityCIUpper
  have h1R : 0 < 1 - R_hat := sub_pos.mpr hR₁
  have hS_pos : 0 < S := zero_lt_one.trans_le hS
  have hden1 : 0 < R_hat + (1 - R_hat) / S := add_pos hR₀ (div_pos h1R hS_pos)
  have hdiv_le : (1 - R_hat) / S ≤ (1 - R_hat) * S := by
    rw [div_le_iff₀ hS_pos]
    have h1 : 1 ≤ S * S := by nlinarith
    nlinarith
  exact div_le_div_of_nonneg_left hR₀.le hden1 (by linarith)

theorem logitReliabilityCI_subset_Ioo {R_hat S : ℝ}
    (hR₀ : 0 < R_hat) (hR₁ : R_hat < 1) (hS : 1 ≤ S) :
    logitReliabilityCI R_hat S ⊆ Set.Ioo 0 1 := by
  intro x ⟨hlo, hhi⟩
  have h1R : 0 < 1 - R_hat := sub_pos.mpr hR₁
  have hS_pos : 0 < S := zero_lt_one.trans_le hS
  have hden_lo : 0 < R_hat + (1 - R_hat) * S := add_pos hR₀ (mul_pos h1R hS_pos)
  have hden_hi : 0 < R_hat + (1 - R_hat) / S := add_pos hR₀ (div_pos h1R hS_pos)
  have hlo_pos : 0 < logitReliabilityCILower R_hat S := div_pos hR₀ hden_lo
  have hhi_lt : logitReliabilityCIUpper R_hat S < 1 := by
    unfold logitReliabilityCIUpper
    rw [div_lt_one hden_hi]
    linarith [div_pos h1R hS_pos]
  exact ⟨hlo_pos.trans_le hlo, hhi.trans_lt hhi_lt⟩

/-- Lower endpoint $\hat{\theta} \exp\left(-\frac{z_{\alpha/2}}{\sqrt{N}}
\frac{\sigma}{\hat{\theta}}\right)$ of the log-transformed confidence interval for $Q_{1-\alpha}$
or $E_T$ (Section 4, lines 971–979). -/
@[expose] noncomputable def logTransformedCILower (est sigma z N : ℝ) : ℝ :=
  est * Real.exp (-(z / Real.sqrt N) * (sigma / est))

/-- Upper endpoint $\hat{\theta} \exp\left(\frac{z_{\alpha/2}}{\sqrt{N}}
\frac{\sigma}{\hat{\theta}}\right)$ of the log-transformed confidence interval for $Q_{1-\alpha}$
or $E_T$ (Section 4, lines 971–979). -/
@[expose] noncomputable def logTransformedCIUpper (est sigma z N : ℝ) : ℝ :=
  est * Real.exp ((z / Real.sqrt N) * (sigma / est))

/-- Log-transformed confidence interval
$$\left[\hat{\theta} \exp\left(-\frac{z_{\alpha/2}}{\sqrt{N}}\frac{\sigma}{\hat{\theta}}\right),\;
\hat{\theta} \exp\left(\frac{z_{\alpha/2}}{\sqrt{N}}\frac{\sigma}{\hat{\theta}}\right)\right]$$
for strictly positive lifetime characteristics $Q_{1-\alpha}$ and $E_T$ (Section 4,
lines 971–979). -/
@[expose] noncomputable def logTransformedCI (est sigma z N : ℝ) : Set ℝ :=
  Set.Icc (logTransformedCILower est sigma z N) (logTransformedCIUpper est sigma z N)

theorem logTransformedCILower_le_upper {est sigma z : ℝ}
    (hest : 0 < est) (hsigma : 0 ≤ sigma) (hz : 0 ≤ z) (N : ℝ) :
    logTransformedCILower est sigma z N ≤ logTransformedCIUpper est sigma z N := by
  unfold logTransformedCILower logTransformedCIUpper
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hest.le
  have hnn : 0 ≤ (z / Real.sqrt N) * (sigma / est) :=
    mul_nonneg (div_nonneg hz (Real.sqrt_nonneg N)) (div_nonneg hsigma hest.le)
  linarith

/-- For any positive point estimate $\hat{\theta} > 0$, the log-transformed confidence interval lies
strictly in $(0, \infty)$ without requiring truncation (Section 4, line 964). -/
theorem logTransformedCI_subset_Ioi {est sigma z N : ℝ} (hest : 0 < est) :
    logTransformedCI est sigma z N ⊆ Set.Ioi 0 := by
  intro x ⟨hlo, _⟩
  have hpos : 0 < logTransformedCILower est sigma z N :=
    mul_pos hest (Real.exp_pos _)
  exact hpos.trans_le hlo

/-! ### 5. Section 5 Simulation Design and Joint Intended-Domain Non-Vacuity Witness -/

/-- **Intended-domain verification on the Section 5 simulation study design**
(`Main_Exponential_MPDE.tex` lines 987–991): for the step-stress setup
$a_0 = 3.5, a_1 = -1, x_1 = 1, x_2 = 2, \tau_1 = 10, \tau_2 = 33$ with normal operating stress
$x_0 = 0.5$, mission time $t = 5$, and quantile level $\alpha = 0.1$:
1. Elevated stress accelerates failure ($\lambda_2 = \exp(1.5) < \lambda_1 = \exp(2.5) <
   \lambda_0 = \exp(3)$).
2. The Type-I censored step-stress measure `ssaltMixedMeasure` is a genuine probability measure on
   $\mathbb{R}$.
3. The sensitivity matrix $\boldsymbol{J}_\beta(a_0, a_1)$ is strictly positive definite for every
   $\beta + 1 \ne 0$, the variability matrix $\boldsymbol{K}_\beta(a_0, a_1)$ is positive
   semidefinite for every $\beta + 1 \ne 0$ and $2\beta + 1 \ne 0$, and the Fisher information
   matrix $\boldsymbol{J}_0(a_0, a_1)$ has strictly positive determinant.
4. For every tuning parameter $\beta \ge 0$ (including $\beta \in \{0, 0.2, 0.4, 0.6, 0.8, 1\}$
   from Section 5), there exist a genuine i.i.d. product probability space `(ℕ → ℝ, P)`, compact
   parameter neighborhoods `D₂`, `D₀`, `D₁`, and genuine measurable empirical MDPDE/MLE minimizers
   `θ_hat`, `a0_hat`, `a1_hat` of `ssaltDPDCriterionSingle β` satisfying all hypotheses and all
   six CLT conclusions of Theorems 2, 4, 6 (Corollaries 3, 5, 7 at $\beta = 0$), 8, 9, and 10
   simultaneously. -/
theorem exists_ssalt_section5_simulation_witness :
    let a₀ : ℝ := 3.5
    let a₁ : ℝ := -1
    let x₁ : ℝ := 1
    let x₂ : ℝ := 2
    let τ₁ : ℝ := 10
    let τ₂ : ℝ := 33
    let x₀ : ℝ := 0.5
    let t : ℝ := 5
    let α : ℝ := 0.1
    let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[a₀, a₁]
    ssaltScale a₀ a₁ x₂ < ssaltScale a₀ a₁ x₁ ∧
      ssaltScale a₀ a₁ x₁ < ssaltOperatingMTTF x₀ θ₀ ∧
      IsProbabilityMeasure
        (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) ∧
      (∀ β : ℝ, β + 1 ≠ 0 → (JMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).PosDef) ∧
      (∀ β : ℝ, β + 1 ≠ 0 → 2 * β + 1 ≠ 0 → (KMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂).PosSemidef) ∧
      0 < (JMatrix_zero a₀ a₁ x₁ x₂ τ₁ τ₂).det ∧
      0 < ssaltOperatingReliability x₀ t θ₀ ∧
      ssaltOperatingReliability x₀ t θ₀ < 1 ∧
      0 < ssaltOperatingQuantile x₀ α θ₀ ∧
      ssaltOperatingReliability x₀ (ssaltOperatingQuantile x₀ α θ₀) θ₀ = 1 - α ∧
      (∀ β : ℝ, 0 ≤ β →
        ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
          (D₂ : Set (EuclideanSpace ℝ (Fin 2))) (D₀ D₁ : Set ℝ)
          (θ_hat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2))
          (a0_hat a1_hat : ℕ → (ℕ → ℝ) → ℝ),
          IsCompact D₂ ∧ θ₀ ∈ interior D₂ ∧
          IsCompact D₀ ∧ a₀ ∈ interior D₀ ∧
          IsCompact D₁ ∧ a₁ ∈ interior D₁ ∧
          iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) P ∧
          (∀ k, HasLaw (fun (ω : ℕ → ℝ) ↦ ω k)
            (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P) ∧
          (∀ N, AEMeasurable (θ_hat N) P) ∧
          (∀ N ω, θ_hat N ω ∈ D₂) ∧
          (∀ (N : ℕ) ω, IsMinOn
            (fun θ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
              ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω k) θ)
            D₂ (θ_hat N ω)) ∧
          (∀ N, AEMeasurable (a0_hat N) P) ∧
          (∀ N ω, a0_hat N ω ∈ D₀) ∧
          (∀ (N : ℕ) ω, IsMinOn
            (fun b₀ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
              ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω k) !₂[b₀, a₁])
            D₀ (a0_hat N ω)) ∧
          (∀ N, AEMeasurable (a1_hat N) P) ∧
          (∀ N ω, a1_hat N ω ∈ D₁) ∧
          (∀ (N : ℕ) ω, IsMinOn
            (fun b₁ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
              ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω k) !₂[a₀, b₁])
            D₁ (a1_hat N ω)) ∧
          TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (a0_hat N ω - a₀)) atTop
            (id : ℝ → ℝ) (fun _ ↦ P)
            (gaussianReal 0 (Real.toNNReal ((J_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ *
              K_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ * (J_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹))) ∧
          TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (a1_hat N ω - a₁)) atTop
            (id : ℝ → ℝ) (fun _ ↦ P)
            (gaussianReal 0 (Real.toNNReal ((J_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ *
              K_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ * (J_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹))) ∧
          TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop
            (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
            (multivariateGaussian 0 (ssaltSandwichMatrix β a₀ a₁ x₁ x₂ τ₁ τ₂)) ∧
          TendstoInDistribution
            (fun (N : ℕ) ω ↦ √(N : ℝ) *
              (ssaltOperatingReliability x₀ t (θ_hat N ω) -
                ssaltOperatingReliability x₀ t θ₀))
            atTop (id : ℝ → ℝ) (fun _ ↦ P)
            (gaussianReal 0 (Real.toNNReal (sigmaSqReliability β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ t))) ∧
          TendstoInDistribution
            (fun (N : ℕ) ω ↦ √(N : ℝ) *
              (ssaltOperatingQuantile x₀ α (θ_hat N ω) -
                ssaltOperatingQuantile x₀ α θ₀))
            atTop (id : ℝ → ℝ) (fun _ ↦ P)
            (gaussianReal 0 (Real.toNNReal (sigmaSqQuantile β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀ α))) ∧
          TendstoInDistribution
            (fun (N : ℕ) ω ↦ √(N : ℝ) *
              (ssaltOperatingMTTF x₀ (θ_hat N ω) - ssaltOperatingMTTF x₀ θ₀))
            atTop (id : ℝ → ℝ) (fun _ ↦ P)
            (gaussianReal 0 (Real.toNNReal (sigmaSqMTTF β a₀ a₁ x₁ x₂ τ₁ τ₂ x₀)))) ∧
      ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
        (D₂ : Set (EuclideanSpace ℝ (Fin 2))) (D₀ D₁ : Set ℝ)
        (θ_hat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2))
        (a0_hat a1_hat : ℕ → (ℕ → ℝ) → ℝ),
        IsCompact D₂ ∧ θ₀ ∈ interior D₂ ∧
        IsCompact D₀ ∧ a₀ ∈ interior D₀ ∧
        IsCompact D₁ ∧ a₁ ∈ interior D₁ ∧
        iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) P ∧
        (∀ k, HasLaw (fun (ω : ℕ → ℝ) ↦ ω k)
          (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P) ∧
        (∀ N, AEMeasurable (θ_hat N) P) ∧
        (∀ N ω, θ_hat N ω ∈ D₂) ∧
        (∀ (N : ℕ) ω, IsMinOn
          (fun θ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ (ω k) θ)
          D₂ (θ_hat N ω)) ∧
        (∀ N, AEMeasurable (a0_hat N) P) ∧
        (∀ N ω, a0_hat N ω ∈ D₀) ∧
        (∀ (N : ℕ) ω, IsMinOn
          (fun b₀ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ (ω k) !₂[b₀, a₁])
          D₀ (a0_hat N ω)) ∧
        (∀ N, AEMeasurable (a1_hat N) P) ∧
        (∀ N ω, a1_hat N ω ∈ D₁) ∧
        (∀ (N : ℕ) ω, IsMinOn
          (fun b₁ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ (ω k) !₂[a₀, b₁])
          D₁ (a1_hat N ω)) ∧
        TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (a0_hat N ω - a₀)) atTop
          (id : ℝ → ℝ) (fun _ ↦ P)
          (gaussianReal 0 (Real.toNNReal (J_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹)) ∧
        TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (a1_hat N ω - a₁)) atTop
          (id : ℝ → ℝ) (fun _ ↦ P)
          (gaussianReal 0 (Real.toNNReal (J_zero_a1 a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹)) ∧
        TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop
          (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
          (multivariateGaussian 0 (JMatrix_zero a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹) := by
  dsimp only
  have hτ₁ : (0 : ℝ) < 10 := by norm_num
  have hτ : (10 : ℝ) < 33 := by norm_num
  have hx : (1 : ℝ) ≠ 2 := by norm_num
  have hx01 : (1 : ℝ) ≠ 0 ∨ (2 : ℝ) ≠ 0 := Or.inl (by norm_num)
  have hscale1 : ssaltScale 3.5 (-1) 2 < ssaltScale 3.5 (-1) 1 := by
    rw [ssaltScale_def, ssaltScale_def, Real.exp_lt_exp]
    norm_num
  have hscale2 : ssaltScale 3.5 (-1) 1 < ssaltOperatingMTTF 0.5 !₂[3.5, -1] := by
    rw [ssaltScale_def]
    unfold ssaltOperatingMTTF
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.exp_lt_exp]
    norm_num
  have hprob : IsProbabilityMeasure
      (ssaltMixedMeasure (ssaltScale 3.5 (-1) 1) (ssaltScale 3.5 (-1) 2) 10 33) :=
    isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos _ _ _) (ssaltScale_pos _ _ _)
      hτ₁ hτ
  have hJ_posDef : ∀ β : ℝ, β + 1 ≠ 0 → (JMatrix β 3.5 (-1) 1 2 10 33).PosDef :=
    fun _ hβ ↦ posDef_JMatrix hβ hτ₁ hτ hx
  have hK_posSemidef : ∀ β : ℝ, β + 1 ≠ 0 → 2 * β + 1 ≠ 0 →
      (KMatrix β 3.5 (-1) 1 2 10 33).PosSemidef :=
    fun _ hβ h2β ↦ posSemidef_KMatrix hβ h2β hτ₁ hτ
  have hdet_pos : 0 < (JMatrix_zero 3.5 (-1) 1 2 10 33).det :=
    det_JMatrix_zero_pos hτ₁ hτ hx
  refine ⟨hscale1, hscale2, hprob, hJ_posDef, hK_posSemidef, hdet_pos,
    ssaltOperatingReliability_pos 0.5 5 !₂[3.5, -1],
    ssaltOperatingReliability_lt_one 0.5 (by norm_num) !₂[3.5, -1],
    ssaltOperatingQuantile_pos 0.5 (by norm_num) (by norm_num) !₂[3.5, -1],
    ssaltOperatingReliability_quantile 0.5 (by norm_num) !₂[3.5, -1], ?_, ?_⟩
  · intro β hβ
    obtain ⟨P, hP, D₂, D₀, D₁, θ_hat, a0_hat, a1_hat,
      hD₂, hθ₀_int, hD₀, ha₀_int, hD₁, ha₁_int,
      hindep, hlaw, hθ_meas, hθ_in, hθ_min,
      ha0_meas, ha0_in, ha0_min, ha1_meas, ha1_in, ha1_min⟩ :=
      exists_ssalt_iid_mdpde_witness β 3.5 (-1) 1 2 10 33 hτ₁ hτ
    exact ⟨P, hP, D₂, D₀, D₁, θ_hat, a0_hat, a1_hat,
      hD₂, hθ₀_int, hD₀, ha₀_int, hD₁, ha₁_int,
      hindep, hlaw, hθ_meas, hθ_in, hθ_min,
      ha0_meas, ha0_in, ha0_min, ha1_meas, ha1_in, ha1_min,
      tendstoInDistribution_mdpde_a0 hβ hτ₁ hτ hD₀ ha₀_int hindep hlaw
        ha0_meas ha0_in ha0_min HasLaw.id,
      tendstoInDistribution_mdpde_a1 hβ hτ₁ hτ hx01 hD₁ ha₁_int hindep hlaw
        ha1_meas ha1_in ha1_min HasLaw.id,
      tendstoInDistribution_mdpde_joint hβ hτ₁ hτ hx hD₂ hθ₀_int hindep hlaw
        hθ_meas hθ_in hθ_min HasLaw.id,
      (tendstoInDistribution_operatingReliability hβ hτ₁ hτ hx (by norm_num : (0 : ℝ) < 5)
        hD₂ hθ₀_int hindep hlaw hθ_meas hθ_in hθ_min HasLaw.id).2.2,
      (tendstoInDistribution_operatingQuantile hβ hτ₁ hτ hx (by norm_num) (by norm_num) hD₂
        hθ₀_int hindep hlaw hθ_meas hθ_in hθ_min HasLaw.id).2.2,
      tendstoInDistribution_operatingMTTF hβ hτ₁ hτ hx hD₂ hθ₀_int hindep hlaw
        hθ_meas hθ_in hθ_min HasLaw.id⟩
  · obtain ⟨P, hP, D₂, D₀, D₁, θ_hat, a0_hat, a1_hat,
      hD₂, hθ₀_int, hD₀, ha₀_int, hD₁, ha₁_int,
      hindep, hlaw, hθ_meas, hθ_in, hθ_min,
      ha0_meas, ha0_in, ha0_min, ha1_meas, ha1_in, ha1_min⟩ :=
      exists_ssalt_iid_mdpde_witness 0 3.5 (-1) 1 2 10 33 hτ₁ hτ
    exact ⟨P, hP, D₂, D₀, D₁, θ_hat, a0_hat, a1_hat,
      hD₂, hθ₀_int, hD₀, ha₀_int, hD₁, ha₁_int,
      hindep, hlaw, hθ_meas, hθ_in, hθ_min,
      ha0_meas, ha0_in, ha0_min, ha1_meas, ha1_in, ha1_min,
      tendstoInDistribution_mle_a0 hτ₁ hτ hD₀ ha₀_int hindep hlaw
        ha0_meas ha0_in ha0_min HasLaw.id,
      tendstoInDistribution_mle_a1 hτ₁ hτ hx01 hD₁ ha₁_int hindep hlaw
        ha1_meas ha1_in ha1_min HasLaw.id,
      tendstoInDistribution_mle_joint hτ₁ hτ hx hD₂ hθ₀_int hindep hlaw
        hθ_meas hθ_in hθ_min HasLaw.id⟩

end Papers.arxiv_2506_04445

end
