module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison Katz, "Centered-Innovation MA for
   Bayesian Dirichlet ARMA: Theoretical Equivalence and an Application to Bank-Asset Shares",
   arXiv:2510.18903 (v1), https://arxiv.org/abs/2510.18903, DOI:
   https://doi.org/10.1002/for.70205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2510_18903.DirichletALR
public import TauCeti.Probability.Independence.CondExp
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# B-DARMA Observation-Driven Recursion, Mean-Zero Innovations, and Forecast Recursion

This module formalizes the observation-driven Bayesian Dirichlet ARMA (B-DARMA) recursion of
Section 2.1, the filtered conditional ALR mean of Section 2.2, Proposition 2 and Proposition 3
of Section 2.3 together with the one-step forecast remark, and the
Section 3.3--3.4 realized-volatility precision design and one-lag ($P = 1, Q = 1$) B-DARMA
specifications from Harrison Katz, *"Centered-Innovation MA for Bayesian Dirichlet ARMA:
Theoretical Equivalence and an Application to Bank-Asset Shares"* (`arXiv:2510.18903v1`).

## Main declarations

* `Papers.arxiv_2510_18903.arMeanTerm`: the $\mathcal{F}_{t-1}$-measurable AR-plus-covariate
  forcing term $\mathbf{C}_t = \boldsymbol{\beta}\mathbf{x}_t + \sum_{p=1}^P \mathbf{A}_p
  \{\mathrm{alr}(\mathbf{y}_{t-p}) - \boldsymbol{\beta}\mathbf{x}_{t-p}\}$.
* `Papers.arxiv_2510_18903.bdarmaEta`, `Papers.arxiv_2510_18903.bdarmaLogPrecision`, and
  `Papers.arxiv_2510_18903.bdarmaPrecision`: the observation-driven ALR linear-predictor and
  log-precision recursions.
* `Papers.arxiv_2510_18903.alrIncrement`, `Papers.arxiv_2510_18903.realizedALRVolRMS`,
  `Papers.arxiv_2510_18903.trailingFourWeekVol`, `Papers.arxiv_2510_18903.laggedTrailingVol`,
  `Papers.arxiv_2510_18903.standardizeTrainCovariate`,
  `Papers.arxiv_2510_18903.rawBDARMAOneLagEta`,
  `Papers.arxiv_2510_18903.centeredBDARMAOneLagEta`,
  `Papers.arxiv_2510_18903.dirichletDensity`,
  `Papers.arxiv_2510_18903.mixtureLogPredictiveDensity`, and
  `Papers.arxiv_2510_18903.expectedLogPredictiveDensity`: the Section 3.3--3.4 realized-volatility
  precision covariate, one-lag predictors, and mixture log predictive density scoring.
* `Papers.arxiv_2510_18903.integral_centeredInnovation_dirichletMeasure` and
  `Papers.arxiv_2510_18903.integral_rawInnovation_dirichletMeasure`: unconditional Dirichlet mean
  of the centered innovation ($0$) vs. raw residual ($\mathbf{b}_t = \mathbf{g}(\mu_t, \phi_t) -
  \eta_t$).
* `Papers.arxiv_2510_18903.condExp_alr_of_indep_dirichletMeasure`: filtered conditional
  expectation identity $\mathbb{E}[\mathrm{alr}(\mathbf{Y}_t) \mid \mathcal{F}_{t-1}] =
  \mathbf{g}(\boldsymbol{\mu}_t, \phi_t)$.
* `condExp_centeredInnovation_ae_eq_zero`: **Proposition 2**, proving
  $\mathbb{E}[\boldsymbol{\epsilon}_t^\circ \mid \mathcal{F}_{t-1}] =
  \mathbf{0}$.
* `Papers.arxiv_2510_18903.condExp_rawInnovation_ae_eq_bias`: conditional expectation of the raw
  MA residual $\mathbb{E}[\boldsymbol{\epsilon}_t^{\mathrm{raw}} \mid \mathcal{F}_{t-1}] =
  \mathbf{b}_t$.
* `Papers.arxiv_2510_18903.forecast_recursion_centered` and
  `forecast_recursion_raw`: **Proposition 3(i)--(ii)**, proving the multi-step conditional mean
  forecast recursion under
  centered innovations and raw residuals.
* `Papers.arxiv_2510_18903.forecast_recursion_centered_one_step` and
  `Papers.arxiv_2510_18903.forecast_recursion_raw_one_step`: the $h = 1$ one-step forecast
  specialization Remark.

## Source correspondence

* Section 2.1, equation (1)
* Section 2.2, Proposition 1
* Section 2.3, Proposition 2
* Section 2.3, Proposition 3 and Remark (`[One-step case]`)
* Section 3.3 and Section 3.4

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18903

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 2.1 Observation-driven B-DARMA recursion -/

section ModelRecursion

variable {ι ρ ρϕ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
  [Fintype ρϕ]

/-- The autoregressive and mean-covariate term
$\mathbf{C}_t = \boldsymbol{\beta}\mathbf{x}_t + \sum_{p=1}^P \mathbf{A}_p
\{\mathrm{alr}(\mathbf{y}_{t-p}) - \boldsymbol{\beta}\mathbf{x}_{t-p}\} \in \mathbb{R}^K$
from equation (1) and Proposition 3. -/
def arMeanTerm (jStar : ι) (P : ℕ)
    (A : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (β : Matrix (NonRefIdx jStar) ρ ℝ)
    (x : ℤ → EuclideanSpace ℝ ρ)
    (y : ℤ → EuclideanSpace ℝ ι) (t : ℤ) :
    EuclideanSpace ℝ (NonRefIdx jStar) :=
  β.toEuclideanLin (x t) +
    ∑ p ∈ Finset.Icc 1 P,
      (A p).toEuclideanLin (alr jStar (y (t - (p : ℤ))) - β.toEuclideanLin (x (t - (p : ℤ))))

/-- The observation-driven B-DARMA linear-predictor recursion
$\boldsymbol{\eta}_t = \mathbf{C}_t + \sum_{q=1}^Q \mathbf{B}_q \boldsymbol{\epsilon}_{t-q}$
(`main.tex`, equation (1) `\label{eq:eta}` and Proposition 3
`\label{prop:forecast}`). -/
def bdarmaEta (jStar : ι) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    (ε : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) :
    EuclideanSpace ℝ (NonRefIdx jStar) :=
  C t + ∑ q ∈ Finset.Icc 1 Q, (B q).toEuclideanLin (ε (t - (q : ℤ)))

@[simp]
theorem bdarmaEta_def (jStar : ι) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    (ε : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) :
    bdarmaEta jStar Q B C ε t =
      C t + ∑ q ∈ Finset.Icc 1 Q, (B q).toEuclideanLin (ε (t - (q : ℤ))) := by
  simp [bdarmaEta]

/-- The full observation-driven B-DARMA linear predictor expanding $\mathbf{C}_t$ explicitly as in
equation (1). -/
theorem bdarmaEta_eq_sum_ar_add_sum_ma (jStar : ι) (P Q : ℕ)
    (A B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (β : Matrix (NonRefIdx jStar) ρ ℝ)
    (x : ℤ → EuclideanSpace ℝ ρ)
    (y : ℤ → EuclideanSpace ℝ ι)
    (ε : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) :
    bdarmaEta jStar Q B (arMeanTerm jStar P A β x y) ε t =
      (∑ p ∈ Finset.Icc 1 P,
        (A p).toEuclideanLin
          (alr jStar (y (t - (p : ℤ))) - β.toEuclideanLin (x (t - (p : ℤ))))) +
      (∑ q ∈ Finset.Icc 1 Q, (B q).toEuclideanLin (ε (t - (q : ℤ)))) +
      β.toEuclideanLin (x t) := by
  simp only [bdarmaEta, arMeanTerm]
  abel

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
/-- Scalar log-precision $\log \phi_t = \mathbf{z}_t^\top \boldsymbol{\gamma}$
(`main.tex`, equation (1)). -/
def bdarmaLogPrecision (γ : EuclideanSpace ℝ ρϕ) (z : ℤ → EuclideanSpace ℝ ρϕ) (t : ℤ) : ℝ :=
  ⟪z t, γ⟫

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
/-- Conditional Dirichlet precision $\phi_t = \exp(\mathbf{z}_t^\top \boldsymbol{\gamma}) > 0$
(`main.tex`, equation (1)). -/
def bdarmaPrecision (γ : EuclideanSpace ℝ ρϕ) (z : ℤ → EuclideanSpace ℝ ρϕ) (t : ℤ) : ℝ :=
  Real.exp (bdarmaLogPrecision γ z t)

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
/-- The conditional Dirichlet precision $\phi_t = \exp(\mathbf{z}_t^\top \boldsymbol{\gamma})$ is
strictly positive at every time $t$. -/
theorem bdarmaPrecision_pos (γ : EuclideanSpace ℝ ρϕ) (z : ℤ → EuclideanSpace ℝ ρϕ) (t : ℤ) :
    0 < bdarmaPrecision γ z t :=
  Real.exp_pos _

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
/-- Taking the logarithm of `bdarmaPrecision` recovers the linear predictor
$\log \phi_t = \mathbf{z}_t^\top \boldsymbol{\gamma}$. -/
@[simp]
theorem log_bdarmaPrecision (γ : EuclideanSpace ℝ ρϕ) (z : ℤ → EuclideanSpace ℝ ρϕ) (t : ℤ) :
    Real.log (bdarmaPrecision γ z t) = bdarmaLogPrecision γ z t :=
  Real.log_exp _

/-! ### Section 3.3--3.4 Realized ALR volatility regressor and one-lag specifications -/

omit [Fintype ρ] [DecidableEq ρ] [Fintype ρϕ] in
/-- One-step ALR increment $\Delta \boldsymbol{\eta}_t = \boldsymbol{\eta}_t -
\boldsymbol{\eta}_{t-1}$ (`main.tex`, Section 3.3). -/
def alrIncrement (jStar : ι) (η : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) :
    EuclideanSpace ℝ (NonRefIdx jStar) :=
  η t - η (t - 1)

omit [Fintype ρ] [DecidableEq ρ] [Fintype ρϕ] in
/-- Root-mean-square realized ALR step size
$r_t = \sqrt{(1 / K) \sum_{k=1}^K (\Delta \eta_{t,k})^2}$
(`main.tex`, Section 3.3). -/
def realizedALRVolRMS (jStar : ι) (η : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) : ℝ :=
  Real.sqrt
    ((1 / (Fintype.card (NonRefIdx jStar) : ℝ)) *
      ∑ k : NonRefIdx jStar, (alrIncrement jStar η t k) ^ 2)

omit [Fintype ρ] [DecidableEq ρ] [Fintype ρϕ] in
/-- One-sided four-week trailing mean $\bar r_t^{(4)} = \frac{1}{4} \sum_{h=0}^3 r_{t-h}$ of
realized ALR volatility (`main.tex`, Section 3.3). -/
def trailingFourWeekVol (r : ℤ → ℝ) (t : ℤ) : ℝ :=
  (1 / 4 : ℝ) * ∑ h ∈ Finset.range 4, r (t - (h : ℤ))

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρϕ] in
/-- Lagged four-week trailing ALR volatility $z_t^{\mathrm{vol}} = \bar r_{t-1}^{(4)}$ for
$t \ge 2$ and $z_1^{\mathrm{vol}} = \bar r_1^{(4)}$ (`main.tex`,
Section 3.3). -/
def laggedTrailingVol (rBar : ℤ → ℝ) (t : ℤ) : ℝ :=
  if 2 ≤ t then rBar (t - 1) else rBar 1

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρϕ] in
/-- Training-window standardization
$z_t = (z_t^{\mathrm{vol}} - \bar z_{\mathrm{train}}) / s_{\mathrm{train}}$ with fallback scale
$1$ when $s_{\mathrm{train}} \le 0$ (`main.tex`, Section 3.3). -/
def standardizeTrainCovariate (zMean zStd zVol : ℝ) : ℝ :=
  (zVol - zMean) / if 0 < zStd then zStd else 1

omit [Fintype ρϕ] in
/-- One-lag ($P = 1, Q = 1$) Raw-MA B-DARMA linear-predictor step
$\boldsymbol{\eta}_t = \boldsymbol{\beta}\mathbf{x}_t + \mathbf{A}_1\{\mathrm{alr}(\mathbf{y}_{t-1})
- \boldsymbol{\beta}\mathbf{x}_{t-1}\} + \mathbf{B}_1\{\mathrm{alr}(\mathbf{y}_{t-1}) -
\boldsymbol{\eta}_{t-1}\}$ (`main.tex`, Section 3.4). -/
def rawBDARMAOneLagEta (jStar : ι)
    (A₁ B₁ : Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (β : Matrix (NonRefIdx jStar) ρ ℝ)
    (x : ℤ → EuclideanSpace ℝ ρ)
    (y : ℤ → EuclideanSpace ℝ ι)
    (ηPrev : EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) :
    EuclideanSpace ℝ (NonRefIdx jStar) :=
  β.toEuclideanLin (x t) +
    A₁.toEuclideanLin (alr jStar (y (t - 1)) - β.toEuclideanLin (x (t - 1))) +
    B₁.toEuclideanLin (rawInnovation jStar (y (t - 1)) ηPrev)

omit [Fintype ρϕ] in
/-- One-lag ($P = 1, Q = 1$) Centered-MA B-DARMA linear-predictor step
$\boldsymbol{\eta}_t = \boldsymbol{\beta}\mathbf{x}_t + \mathbf{A}_1\{\mathrm{alr}(\mathbf{y}_{t-1})
- \boldsymbol{\beta}\mathbf{x}_{t-1}\} + \mathbf{B}_1 \boldsymbol{\epsilon}_{t-1}^\circ$
(`main.tex`, Section 3.4). -/
def centeredBDARMAOneLagEta (jStar : ι)
    (A₁ B₁ : Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (β : Matrix (NonRefIdx jStar) ρ ℝ)
    (x : ℤ → EuclideanSpace ℝ ρ)
    (y : ℤ → EuclideanSpace ℝ ι)
    (μPrev : EuclideanSpace ℝ ι) (ϕPrev : ℝ) (t : ℤ) :
    EuclideanSpace ℝ (NonRefIdx jStar) :=
  β.toEuclideanLin (x t) +
    A₁.toEuclideanLin (alr jStar (y (t - 1)) - β.toEuclideanLin (x (t - 1))) +
    B₁.toEuclideanLin (centeredInnovation jStar (y (t - 1)) μPrev ϕPrev)

omit [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρϕ] in
/-- Dirichlet probability density
$f_{\mathrm{Dir}}(y \mid \alpha) = B(\alpha)^{-1} \prod_{j=1}^J y_j^{\alpha_j - 1}$ on
$\mathring{\Delta}^{J-1}$ (`main.tex`, Section 2.1 and Section 3.4). -/
def dirichletDensity (α : ι → ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-logMultivariateBeta α) * ∏ j, y j ^ (α j - 1)

omit [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρϕ] in
/-- Mixture-of-parameters log predictive density
$\mathrm{lpd}_t = \log\left[\frac{1}{S}\sum_{s=1}^S f_{\mathrm{Dir}}(y_t \mid
\phi_t^{(s)} \mu_t^{(s)})\right]$ (`main.tex`, Section 3.4). -/
def mixtureLogPredictiveDensity {S : Type*} [Fintype S]
    (ϕDraw : S → ℝ) (μDraw : S → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) : ℝ :=
  Real.log
    ((1 / (Fintype.card S : ℝ)) *
      ∑ s : S, dirichletDensity (fun j ↦ ϕDraw s * μDraw s j) y)

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρϕ] in
/-- Expected log predictive density $\mathrm{ELPD} = \sum_{t \in \mathcal{T}} \mathrm{lpd}_t$
(`main.tex`, Section 3.4). -/
def expectedLogPredictiveDensity {TIdx : Type*} (𝒯 : Finset TIdx) (lpd : TIdx → ℝ) : ℝ :=
  ∑ t ∈ 𝒯, lpd t

end ModelRecursion

/-! ### Section 2.2--2.3 Mean-zero centered innovations vs. biased raw residuals -/

section InnovationMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under $\mathrm{Dir}(\phi \mu)$ with $\phi > 0$ and $\mu_k > 0$, the centered innovation
$\epsilon^\circ(Y) = \mathrm{alr}(Y) - \mathbf{g}(\mu, \phi)$ is Bochner integrable. -/
theorem integrable_centeredInnovation_dirichletMeasure (jStar : ι) {μ : EuclideanSpace ℝ ι}
    (hμ : ∀ k, 0 < μ k) {ϕ : ℝ} (hϕ : 0 < ϕ) :
    Integrable (fun y ↦ centeredInnovation jStar y μ ϕ)
      (dirichletMeasure (fun k ↦ ϕ * μ k)) := by
  let _ : Nonempty ι := ⟨jStar⟩
  have _ : IsProbabilityMeasure (dirichletMeasure (fun k ↦ ϕ * μ k)) :=
    isProbabilityMeasure_dirichletMeasure fun k ↦ mul_pos hϕ (hμ k)
  simp_rw [centeredInnovation_def]
  exact (integrable_alr_dirichletMeasure jStar hμ hϕ).sub (integrable_const _)

/-- Under $\mathrm{Dir}(\phi \mu)$ with $\phi > 0$ and $\mu_k > 0$, the centered innovation
has expectation zero (`main.tex`, Proposition 2):
$\mathbb{E}[\epsilon^\circ \mid \mu, \phi] = \mathbf{0}$. -/
@[simp]
theorem integral_centeredInnovation_dirichletMeasure (jStar : ι) {μ : EuclideanSpace ℝ ι}
    (hμ : ∀ k, 0 < μ k) {ϕ : ℝ} (hϕ : 0 < ϕ) :
    ∫ y, centeredInnovation jStar y μ ϕ ∂dirichletMeasure (fun k ↦ ϕ * μ k) = 0 := by
  let _ : Nonempty ι := ⟨jStar⟩
  have _ : IsProbabilityMeasure (dirichletMeasure (fun k ↦ ϕ * μ k)) :=
    isProbabilityMeasure_dirichletMeasure fun k ↦ mul_pos hϕ (hμ k)
  simp_rw [centeredInnovation_def]
  rw [integral_sub (integrable_alr_dirichletMeasure jStar hμ hϕ) (integrable_const _),
    integral_alr_dirichletMeasure jStar hμ hϕ, integral_const]
  simp

/-- Under $\mathrm{Dir}(\phi \mu)$ with $\phi > 0$ and $\mu_k > 0$, the raw residual
$\epsilon^{\mathrm{raw}}(Y) = \mathrm{alr}(Y) - \eta$ has nonzero expectation equal to the
finite-precision bias $\mathbf{b} = \mathbf{g}(\mu, \phi) - \eta$
(`main.tex`, Section 1 and Proposition 3(ii)). -/
@[simp]
theorem integral_rawInnovation_dirichletMeasure (jStar : ι) {μ : EuclideanSpace ℝ ι}
    (hμ : ∀ k, 0 < μ k) {ϕ : ℝ} (hϕ : 0 < ϕ)
    (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    ∫ y, rawInnovation jStar y η ∂dirichletMeasure (fun k ↦ ϕ * μ k) =
      rawInnovationBias jStar μ ϕ η := by
  let _ : Nonempty ι := ⟨jStar⟩
  have _ : IsProbabilityMeasure (dirichletMeasure (fun k ↦ ϕ * μ k)) :=
    isProbabilityMeasure_dirichletMeasure fun k ↦ mul_pos hϕ (hμ k)
  simp_rw [rawInnovation_def, rawInnovationBias_def]
  rw [integral_sub (integrable_alr_dirichletMeasure jStar hμ hϕ) (integrable_const _),
    integral_alr_dirichletMeasure jStar hμ hϕ, integral_const]
  simp

end InnovationMoments

/-! ### Filtered conditional expectations and Proposition 2 & Proposition 3 -/

section FilteredForecast

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Continuous linear maps commute almost everywhere with filtered conditional expectation
`P[· | ℱ t]`. -/
theorem condExp_comp_continuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ℱ : Filtration ℤ mΩ) (t : ℤ) (L : E →L[ℝ] F) {f : Ω → E}
    (hf : Integrable f P) :
    P[fun ω ↦ L (f ω) | ℱ t] =ᵐ[P] fun ω ↦ L (P[f | ℱ t] ω) := by
  have _ : SigmaFinite (P.trim (ℱ.le t)) := isFiniteMeasure_trim (ℱ.le t) |>.toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) (L.integrable_comp hf)
    (fun s _ _ ↦ (L.integrable_comp integrable_condExp).integrableOn) (fun s hs _ ↦ ?_)
    (L.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable).symm
  calc
    ∫ ω in s, L (P[f | ℱ t] ω) ∂P = L (∫ ω in s, P[f | ℱ t] ω ∂P) :=
      L.integral_comp_comm integrable_condExp.integrableOn
    _ = L (∫ ω in s, f ω ∂P) := by
      rw [setIntegral_condExp (ℱ.le t) hf hs]
    _ = ∫ ω in s, L (f ω) ∂P :=
      (L.integral_comp_comm hf.integrableOn).symm

omit [IsProbabilityMeasure P] in
/-- Matrix multiplication via `toEuclideanLin` preserves Bochner integrability. -/
theorem integrable_toEuclideanLin (jStar : ι)
    (M : Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    {f : Ω → EuclideanSpace ℝ (NonRefIdx jStar)} (hf : Integrable f P) :
    Integrable (fun ω ↦ M.toEuclideanLin (f ω)) P :=
  M.toEuclideanLin.toContinuousLinearMap.integrable_comp hf

/-- Matrix multiplication via `toEuclideanLin` commutes almost everywhere with filtered conditional
expectation `P[· | ℱ t]`. -/
theorem condExp_toEuclideanLin (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (t : ℤ)
    (M : Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    {f : Ω → EuclideanSpace ℝ (NonRefIdx jStar)} (hf : Integrable f P) :
    P[fun ω ↦ M.toEuclideanLin (f ω) | ℱ t] =ᵐ[P] fun ω ↦ M.toEuclideanLin (P[f | ℱ t] ω) :=
  condExp_comp_continuousLinearMap ℱ t M.toEuclideanLin.toContinuousLinearMap hf

/-- Conditional expectation commutes with a finite sum of matrix-weighted random vectors. -/
theorem condExp_finset_sum_toEuclideanLin (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (t : ℤ) (s : Finset ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (ε : ℕ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (hε : ∀ q ∈ s, Integrable (ε q) P) :
    P[fun ω ↦ ∑ q ∈ s, (B q).toEuclideanLin (ε q ω) | ℱ t] =ᵐ[P]
      fun ω ↦ ∑ q ∈ s, (B q).toEuclideanLin (P[ε q | ℱ t] ω) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Filter.EventuallyEq.of_eq condExp_zero
  | insert q s hq ih =>
    have hq_int : Integrable (ε q) P := hε q (Finset.mem_insert_self q s)
    have hs_int : ∀ r ∈ s, Integrable (ε r) P :=
      fun r hr ↦ hε r (Finset.mem_insert_of_mem hr)
    have hterm_int : Integrable (fun ω ↦ (B q).toEuclideanLin (ε q ω)) P :=
      integrable_toEuclideanLin jStar (B q) hq_int
    have hrest_int :
        Integrable (fun ω ↦ ∑ r ∈ s, (B r).toEuclideanLin (ε r ω)) P := by
      clear hq hq_int hterm_int ih hε
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s hr ihs =>
        simp_rw [Finset.sum_insert hr]
        exact (integrable_toEuclideanLin jStar (B r)
          (hs_int r (Finset.mem_insert_self r s))).add
          (ihs fun u hu ↦ hs_int u (Finset.mem_insert_of_mem hu))
    have hsum_eq :
        (fun ω ↦ ∑ r ∈ insert q s, (B r).toEuclideanLin (ε r ω)) =
          (fun ω ↦ (B q).toEuclideanLin (ε q ω)) +
            fun ω ↦ ∑ r ∈ s, (B r).toEuclideanLin (ε r ω) := by
      funext ω
      simp [Finset.sum_insert hq]
    have hadd := condExp_add hterm_int hrest_int (ℱ t)
    have hcomp := condExp_toEuclideanLin jStar ℱ t (B q) hq_int
    have hih := ih hs_int
    rw [hsum_eq]
    filter_upwards [hadd, hcomp, hih] with ω h1 h2 h3
    simp only [Finset.sum_insert hq]
    exact h1.trans (by rw [Pi.add_apply, h2, h3])

/-- **Proposition 1 (filtered conditional expectation form)**
(`main.tex`):
When an observation $Y_t$ is drawn from $\mathrm{Dir}(\phi_t \mu_t)$ independently of
$\mathcal{F}_{t-1}$, $\mathbb{E}[\mathrm{alr}(Y_t) \mid \mathcal{F}_{t-1}] =
\mathbf{g}(\mu_t, \phi_t)$ almost surely. -/
theorem condExp_alr_of_indep_dirichletMeasure (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (t : ℤ)
    {Y : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} (hμ : ∀ k, 0 < μ k)
    {ϕ : ℝ} (hϕ : 0 < ϕ) (hY_meas : Measurable Y)
    (hY_law : HasLaw Y (dirichletMeasure (fun k ↦ ϕ * μ k)) P)
    (hindep : Indep (MeasurableSpace.comap Y inferInstance) (ℱ (t - 1)) P) :
    P[fun ω ↦ alr jStar (Y ω) | ℱ (t - 1)] =ᵐ[P] fun _ ↦ condALRMean jStar μ ϕ := by
  have hX : Measurable[ℱ (t - 1)] (fun _ : Ω ↦ ()) := measurable_const
  have hf : StronglyMeasurable (fun p : Unit × EuclideanSpace ℝ ι ↦ alr jStar p.2) :=
    ((measurable_alr jStar).comp measurable_snd).stronglyMeasurable
  have hint : Integrable (fun ω ↦ alr jStar (Y ω)) P := by
    have hmap : Integrable (alr jStar) (P.map Y) :=
      hY_law.map_eq.symm ▸ integrable_alr_dirichletMeasure jStar hμ hϕ
    exact (integrable_map_measure (measurable_alr jStar).aestronglyMeasurable
      hY_law.aemeasurable).mp hmap
  have hcond :=
    TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ.le (t - 1)) hX hY_meas hindep hf hint
  filter_upwards [hcond] with ω hω
  simpa [hY_law.map_eq, integral_alr_dirichletMeasure jStar hμ hϕ] using hω

/-- **Proposition 2: Mean-zero MA innovations**
(`main.tex`).
If $\mathbb{E}[\mathrm{alr}(\mathbf{Y}_t) \mid \mathcal{F}_{t-1}] =
\mathbf{g}(\boldsymbol{\mu}_t, \phi_t)$ and $(\boldsymbol{\mu}_t, \phi_t)$ are
$\mathcal{F}_{t-1}$-measurable, then the centered innovation
$\boldsymbol{\epsilon}_t^\circ = \mathrm{alr}(\mathbf{Y}_t) - \mathbf{g}(\boldsymbol{\mu}_t,
\phi_t)$ satisfies $\mathbb{E}[\boldsymbol{\epsilon}_t^\circ \mid \mathcal{F}_{t-1}] = \mathbf{0}$
almost surely. -/
theorem condExp_centeredInnovation_ae_eq_zero (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (t : ℤ)
    (Y : Ω → EuclideanSpace ℝ ι)
    (μ : Ω → EuclideanSpace ℝ ι) (ϕ : Ω → ℝ)
    (hY_int : Integrable (fun ω ↦ alr jStar (Y ω)) P)
    (hg_int : Integrable (fun ω ↦ condALRMean jStar (μ ω) (ϕ ω)) P)
    (hg_meas : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ condALRMean jStar (μ ω) (ϕ ω)))
    (hcond : P[fun ω ↦ alr jStar (Y ω) | ℱ (t - 1)] =ᵐ[P]
      fun ω ↦ condALRMean jStar (μ ω) (ϕ ω)) :
    P[fun ω ↦ centeredInnovation jStar (Y ω) (μ ω) (ϕ ω) | ℱ (t - 1)] =ᵐ[P] 0 := by
  have _ : SigmaFinite (P.trim (ℱ.le (t - 1))) :=
    isFiniteMeasure_trim (ℱ.le (t - 1)) |>.toSigmaFinite
  have hsub := condExp_sub hY_int hg_int (ℱ (t - 1))
  have hpull := condExp_of_stronglyMeasurable (ℱ.le (t - 1)) hg_meas hg_int
  have hfun :
      (fun ω ↦ centeredInnovation jStar (Y ω) (μ ω) (ϕ ω)) =
        (fun ω ↦ alr jStar (Y ω)) - fun ω ↦ condALRMean jStar (μ ω) (ϕ ω) := by
    funext ω
    exact centeredInnovation_def jStar (Y ω) (μ ω) (ϕ ω)
  rw [hfun]
  filter_upwards [hsub, hcond] with ω h1 h2
  rw [h1, Pi.sub_apply, h2, hpull, Pi.zero_apply, sub_self]

/-- Under the same conditional ALR mean property, the raw MA residual
$\boldsymbol{\epsilon}_t^{\mathrm{raw}} = \mathrm{alr}(\mathbf{Y}_t) - \boldsymbol{\eta}_t$ has
conditional expectation equal to the finite-precision bias
$\mathbf{b}_t = \mathbf{g}(\boldsymbol{\mu}_t, \phi_t) - \boldsymbol{\eta}_t$
(`main.tex`, proof of Proposition 3(ii)). -/
theorem condExp_rawInnovation_ae_eq_bias (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (t : ℤ)
    (Y : Ω → EuclideanSpace ℝ ι)
    (μ : Ω → EuclideanSpace ℝ ι) (ϕ : Ω → ℝ)
    (η : Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (hY_int : Integrable (fun ω ↦ alr jStar (Y ω)) P)
    (hη_int : Integrable η P)
    (hη_meas : StronglyMeasurable[ℱ (t - 1)] η)
    (hcond : P[fun ω ↦ alr jStar (Y ω) | ℱ (t - 1)] =ᵐ[P]
      fun ω ↦ condALRMean jStar (μ ω) (ϕ ω)) :
    P[fun ω ↦ rawInnovation jStar (Y ω) (η ω) | ℱ (t - 1)] =ᵐ[P]
      fun ω ↦ rawInnovationBias jStar (μ ω) (ϕ ω) (η ω) := by
  have _ : SigmaFinite (P.trim (ℱ.le (t - 1))) :=
    isFiniteMeasure_trim (ℱ.le (t - 1)) |>.toSigmaFinite
  have hsub := condExp_sub hY_int hη_int (ℱ (t - 1))
  have hpull := condExp_of_stronglyMeasurable (ℱ.le (t - 1)) hη_meas hη_int
  have hfun :
      (fun ω ↦ rawInnovation jStar (Y ω) (η ω)) =
        (fun ω ↦ alr jStar (Y ω)) - η := by
    funext ω
    exact rawInnovation_def jStar (Y ω) (η ω)
  rw [hfun]
  filter_upwards [hsub, hcond] with ω h1 h2
  rw [h1, Pi.sub_apply, h2, hpull, rawInnovationBias_def]

/-- The MA lag sum at forecast horizon $h \ge 1$ splits into already-realized lags
$q \in \{h, \dots, Q\}$ (time indices $\le T$) and future lags
$q \in \{1, \dots, \min(Q, h - 1)\}$ (time indices $> T$)
(`main.tex`, proof of Proposition 3). -/
theorem sum_ma_split_at_horizon {M : Type*} [AddCommMonoid M]
    (Q h : ℕ) (hh : 1 ≤ h) (f : ℕ → M) :
    ∑ q ∈ Finset.Icc 1 Q, f q =
      (∑ q ∈ Finset.Icc h Q, f q) + ∑ q ∈ Finset.Icc 1 (min Q (h - 1)), f q := by
  have hunion :
      Finset.Icc 1 Q = Finset.Icc h Q ∪ Finset.Icc 1 (min Q (h - 1)) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc h Q) (Finset.Icc 1 (min Q (h - 1))) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_Icc] at hq1 hq2
    omega
  rw [hunion, Finset.sum_union hdisj]

/-- By the tower property of conditional expectation (`condExp_condExp_of_le`), a
martingale-difference innovation sequence satisfying
$\mathbb{E}[\boldsymbol{\epsilon}_t \mid \mathcal{F}_{t-1}] = \mathbf{0}$ for $t > T$ has
$\mathbb{E}[\boldsymbol{\epsilon}_{T+h-q} \mid \mathcal{F}_T] = \mathbf{0}$ for every future lag
$1 \le q \le h - 1$ (`main.tex`, proof of Proposition 3(i)). -/
theorem condExp_future_shock_eq_zero_of_mds (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (T : ℤ) (h q : ℕ) (hq : q ≤ h - 1) (hh : 1 ≤ h)
    (ε : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (hmds : ∀ t > T, P[ε t | ℱ (t - 1)] =ᵐ[P] 0) :
    P[ε (T + (h : ℤ) - (q : ℤ)) | ℱ T] =ᵐ[P] 0 := by
  set t : ℤ := T + (h : ℤ) - (q : ℤ)
  have ht : T < t := by omega
  have hle : T ≤ t - 1 := by omega
  have _ : SigmaFinite (P.trim (ℱ.le (t - 1))) :=
    isFiniteMeasure_trim (ℱ.le (t - 1)) |>.toSigmaFinite
  calc
    P[ε t | ℱ T] =ᵐ[P] P[P[ε t | ℱ (t - 1)] | ℱ T] :=
      (condExp_condExp_of_le (ℱ.mono hle) (ℱ.le (t - 1))).symm
    _ =ᵐ[P] P[(0 : Ω → EuclideanSpace ℝ (NonRefIdx jStar)) | ℱ T] :=
      condExp_congr_ae (hmds t ht)
    _ = 0 := condExp_zero

/-- By the tower property of conditional expectation, a raw residual sequence satisfying
$\mathbb{E}[\boldsymbol{\epsilon}_t^{\mathrm{raw}} \mid \mathcal{F}_{t-1}] = \mathbf{b}_t$ for
$t > T$ has $\mathbb{E}[\boldsymbol{\epsilon}_{T+h-q}^{\mathrm{raw}} \mid \mathcal{F}_T] =
\mathbb{E}[\mathbf{b}_{T+h-q} \mid \mathcal{F}_T]$ for every future lag $1 \le q \le h - 1$
(`main.tex`, proof of Proposition 3(ii)). -/
theorem condExp_future_raw_shock_eq_condExp_bias (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (T : ℤ) (h q : ℕ) (hq : q ≤ h - 1) (hh : 1 ≤ h)
    (ε b : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (hbias : ∀ t > T, P[ε t | ℱ (t - 1)] =ᵐ[P] b t) :
    P[ε (T + (h : ℤ) - (q : ℤ)) | ℱ T] =ᵐ[P] P[b (T + (h : ℤ) - (q : ℤ)) | ℱ T] := by
  set t : ℤ := T + (h : ℤ) - (q : ℤ)
  have ht : T < t := by omega
  have hle : T ≤ t - 1 := by omega
  have _ : SigmaFinite (P.trim (ℱ.le (t - 1))) :=
    isFiniteMeasure_trim (ℱ.le (t - 1)) |>.toSigmaFinite
  calc
    P[ε t | ℱ T] =ᵐ[P] P[P[ε t | ℱ (t - 1)] | ℱ T] :=
      (condExp_condExp_of_le (ℱ.mono hle) (ℱ.le (t - 1))).symm
    _ =ᵐ[P] P[b t | ℱ T] :=
      condExp_congr_ae (hbias t ht)

omit [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] in
private lemma eventually_finset_ball {s : Finset ℕ} {p : ℕ → Ω → Prop}
    (hp : ∀ q ∈ s, ∀ᵐ ω ∂P, p q ω) :
    ∀ᵐ ω ∂P, ∀ q ∈ s, p q ω := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards with _ q hq
    exact False.elim (Finset.notMem_empty q hq)
  | insert q s hq ih =>
    filter_upwards [hp q (Finset.mem_insert_self q s),
      ih fun r hr ↦ hp r (Finset.mem_insert_of_mem hr)] with ω h1 h2 r hr
    rcases Finset.mem_insert.mp hr with rfl | hrs
    · exact h1
    · exact h2 r hrs

/-- **Proposition 3(i): Forecast recursion under centered innovations**
(`main.tex`).
For any forecast horizon $h \ge 1$, if $\boldsymbol{\epsilon}_t^\circ$ is $\mathcal{F}_t$-adapted
and satisfies $\mathbb{E}[\boldsymbol{\epsilon}_t^\circ \mid \mathcal{F}_{t-1}] = \mathbf{0}$ for
$t > T$, then the $h$-step-ahead conditional mean of
$\boldsymbol{\eta}_{T+h} = \mathbf{C}_{T+h} + \sum_{q=1}^Q \mathbf{B}_q
\boldsymbol{\epsilon}_{T+h-q}^\circ$ given $\mathcal{F}_T$ is
$\widehat{\boldsymbol{\eta}}_{T+h \mid T} = \mathbb{E}[\mathbf{C}_{T+h} \mid \mathcal{F}_T] +
\sum_{q=h}^Q \mathbf{B}_q \boldsymbol{\epsilon}_{T+h-q}^\circ$. -/
theorem forecast_recursion_centered (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (ε : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (T : ℤ) (h : ℕ) (hh : 1 ≤ h)
    (hC_int : Integrable (C (T + (h : ℤ))) P)
    (hε_int : ∀ q ∈ Finset.Icc 1 Q, Integrable (ε (T + (h : ℤ) - (q : ℤ))) P)
    (hε_meas : ∀ q ∈ Finset.Icc h Q,
      StronglyMeasurable[ℱ (T + (h : ℤ) - (q : ℤ))] (ε (T + (h : ℤ) - (q : ℤ))))
    (hmds : ∀ t > T, P[ε t | ℱ (t - 1)] =ᵐ[P] 0) :
    P[fun ω ↦ bdarmaEta jStar Q B (fun t ↦ C t ω) (fun t ↦ ε t ω) (T + (h : ℤ)) | ℱ T] =ᵐ[P]
      fun ω ↦
        P[C (T + (h : ℤ)) | ℱ T] ω +
          ∑ q ∈ Finset.Icc h Q, (B q).toEuclideanLin (ε (T + (h : ℤ) - (q : ℤ)) ω) := by
  have _ : SigmaFinite (P.trim (ℱ.le T)) :=
    isFiniteMeasure_trim (ℱ.le T) |>.toSigmaFinite
  have hma_int :
      Integrable
        (fun ω ↦ ∑ q ∈ Finset.Icc 1 Q, (B q).toEuclideanLin (ε (T + (h : ℤ) - (q : ℤ)) ω)) P := by
    have hsub :
        ∀ s ⊆ Finset.Icc 1 Q,
          Integrable
            (fun ω ↦ ∑ q ∈ s, (B q).toEuclideanLin (ε (T + (h : ℤ) - (q : ℤ)) ω)) P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert q s hq ih =>
        intro hs
        simp_rw [Finset.sum_insert hq]
        exact (integrable_toEuclideanLin jStar (B q)
          (hε_int q (hs (Finset.mem_insert_self q s)))).add
          (ih fun r hr ↦ hs (Finset.mem_insert_of_mem hr))
    exact hsub (Finset.Icc 1 Q) Subset.rfl
  have hbd :
      (fun ω ↦ bdarmaEta jStar Q B (fun t ↦ C t ω) (fun t ↦ ε t ω) (T + (h : ℤ))) =
        C (T + (h : ℤ)) +
          fun ω ↦ ∑ q ∈ Finset.Icc 1 Q, (B q).toEuclideanLin (ε (T + (h : ℤ) - (q : ℤ)) ω) := by
    funext ω
    simp [bdarmaEta_def]
  have hadd := condExp_add hC_int hma_int (ℱ T)
  have hsum :=
    condExp_finset_sum_toEuclideanLin jStar ℱ T (Finset.Icc 1 Q) B
      (fun q ↦ ε (T + (h : ℤ) - (q : ℤ))) hε_int
  have hpast :
      ∀ q ∈ Finset.Icc h Q,
        P[ε (T + (h : ℤ) - (q : ℤ)) | ℱ T] = ε (T + (h : ℤ) - (q : ℤ)) := by
    intro q hq
    have hq_le : T + (h : ℤ) - (q : ℤ) ≤ T := by
      simp only [Finset.mem_Icc] at hq
      omega
    have hq_mem : q ∈ Finset.Icc 1 Q := by
      simp only [Finset.mem_Icc] at hq ⊢
      omega
    exact condExp_of_stronglyMeasurable (ℱ.le T)
      ((hε_meas q hq).mono (ℱ.mono hq_le)) (hε_int q hq_mem)
  have hfut_ae :
      ∀ᵐ ω ∂P, ∀ q ∈ Finset.Icc 1 (min Q (h - 1)),
        P[ε (T + (h : ℤ) - (q : ℤ)) | ℱ T] ω = 0 := by
    refine eventually_finset_ball fun q hq ↦ ?_
    simp only [Finset.mem_Icc] at hq
    exact condExp_future_shock_eq_zero_of_mds jStar ℱ T h q (by omega) hh ε hmds
  rw [hbd]
  filter_upwards [hadd, hsum, hfut_ae] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2,
    sum_ma_split_at_horizon Q h hh
      (fun q ↦ (B q).toEuclideanLin (P[ε (T + (h : ℤ) - (q : ℤ)) | ℱ T] ω))]
  have hpast_sum :
      (∑ q ∈ Finset.Icc h Q, (B q).toEuclideanLin (P[ε (T + (h : ℤ) - (q : ℤ)) | ℱ T] ω)) =
        ∑ q ∈ Finset.Icc h Q, (B q).toEuclideanLin (ε (T + (h : ℤ) - (q : ℤ)) ω) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [hpast q hq]
  have hfut_sum :
      (∑ q ∈ Finset.Icc 1 (min Q (h - 1)),
        (B q).toEuclideanLin (P[ε (T + (h : ℤ) - (q : ℤ)) | ℱ T] ω)) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [h3 q hq, map_zero]
  rw [hpast_sum, hfut_sum, add_zero]

/-- In **Proposition 3(i)**, when the forecast horizon exceeds the MA
order ($h > Q$), the MA contribution vanishes and
$\widehat{\boldsymbol{\eta}}_{T+h \mid T} = \mathbb{E}[\mathbf{C}_{T+h} \mid \mathcal{F}_T]$. -/
theorem forecast_recursion_centered_of_gt (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (ε : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (T : ℤ) (h : ℕ) (hh : 1 ≤ h) (hgt : Q < h)
    (hC_int : Integrable (C (T + (h : ℤ))) P)
    (hε_int : ∀ q ∈ Finset.Icc 1 Q, Integrable (ε (T + (h : ℤ) - (q : ℤ))) P)
    (hmds : ∀ t > T, P[ε t | ℱ (t - 1)] =ᵐ[P] 0) :
    P[fun ω ↦ bdarmaEta jStar Q B (fun t ↦ C t ω) (fun t ↦ ε t ω) (T + (h : ℤ)) | ℱ T] =ᵐ[P]
      P[C (T + (h : ℤ)) | ℱ T] := by
  have hempty : Finset.Icc h Q = ∅ := Finset.Icc_eq_empty (by omega)
  have hε_meas :
      ∀ q ∈ Finset.Icc h Q,
        StronglyMeasurable[ℱ (T + (h : ℤ) - (q : ℤ))] (ε (T + (h : ℤ) - (q : ℤ))) := by
    intro q hq
    rw [hempty] at hq
    exact False.elim (Finset.notMem_empty q hq)
  filter_upwards [forecast_recursion_centered jStar ℱ Q B C ε T h hh hC_int hε_int hε_meas hmds]
    with ω hω
  simpa [hempty] using hω

/-- **Proposition 3(ii): Forecast recursion under raw residuals**
(`main.tex`).
For any forecast horizon $h \ge 1$, if the raw residuals satisfy
$\mathbb{E}[\boldsymbol{\epsilon}_t^{\mathrm{raw}} \mid \mathcal{F}_{t-1}] = \mathbf{b}_t$ for
$t > T$, then
$\widehat{\boldsymbol{\eta}}_{T+h \mid T} = \mathbb{E}[\mathbf{C}_{T+h} \mid \mathcal{F}_T] +
\sum_{q=h}^Q \mathbf{B}_q \boldsymbol{\epsilon}_{T+h-q}^{\mathrm{raw}} +
\sum_{q=1}^{\min(Q, h-1)} \mathbf{B}_q \mathbb{E}[\mathbf{b}_{T+h-q} \mid \mathcal{F}_T]$. -/
theorem forecast_recursion_raw (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (εRaw b : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (T : ℤ) (h : ℕ) (hh : 1 ≤ h)
    (hC_int : Integrable (C (T + (h : ℤ))) P)
    (hε_int : ∀ q ∈ Finset.Icc 1 Q, Integrable (εRaw (T + (h : ℤ) - (q : ℤ))) P)
    (hε_meas : ∀ q ∈ Finset.Icc h Q,
      StronglyMeasurable[ℱ (T + (h : ℤ) - (q : ℤ))] (εRaw (T + (h : ℤ) - (q : ℤ))))
    (hbias : ∀ t > T, P[εRaw t | ℱ (t - 1)] =ᵐ[P] b t) :
    P[fun ω ↦ bdarmaEta jStar Q B (fun t ↦ C t ω) (fun t ↦ εRaw t ω) (T + (h : ℤ)) | ℱ T] =ᵐ[P]
      fun ω ↦
        P[C (T + (h : ℤ)) | ℱ T] ω +
          (∑ q ∈ Finset.Icc h Q,
            (B q).toEuclideanLin (εRaw (T + (h : ℤ) - (q : ℤ)) ω)) +
          (∑ q ∈ Finset.Icc 1 (min Q (h - 1)),
            (B q).toEuclideanLin (P[b (T + (h : ℤ) - (q : ℤ)) | ℱ T] ω)) := by
  have _ : SigmaFinite (P.trim (ℱ.le T)) :=
    isFiniteMeasure_trim (ℱ.le T) |>.toSigmaFinite
  have hma_int :
      Integrable
        (fun ω ↦
          ∑ q ∈ Finset.Icc 1 Q, (B q).toEuclideanLin (εRaw (T + (h : ℤ) - (q : ℤ)) ω)) P := by
    have hsub :
        ∀ s ⊆ Finset.Icc 1 Q,
          Integrable
            (fun ω ↦ ∑ q ∈ s, (B q).toEuclideanLin (εRaw (T + (h : ℤ) - (q : ℤ)) ω)) P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert q s hq ih =>
        intro hs
        simp_rw [Finset.sum_insert hq]
        exact (integrable_toEuclideanLin jStar (B q)
          (hε_int q (hs (Finset.mem_insert_self q s)))).add
          (ih fun r hr ↦ hs (Finset.mem_insert_of_mem hr))
    exact hsub (Finset.Icc 1 Q) Subset.rfl
  have hbd :
      (fun ω ↦ bdarmaEta jStar Q B (fun t ↦ C t ω) (fun t ↦ εRaw t ω) (T + (h : ℤ))) =
        C (T + (h : ℤ)) +
          fun ω ↦ ∑ q ∈ Finset.Icc 1 Q, (B q).toEuclideanLin (εRaw (T + (h : ℤ) - (q : ℤ)) ω) := by
    funext ω
    simp [bdarmaEta_def]
  have hadd := condExp_add hC_int hma_int (ℱ T)
  have hsum :=
    condExp_finset_sum_toEuclideanLin jStar ℱ T (Finset.Icc 1 Q) B
      (fun q ↦ εRaw (T + (h : ℤ) - (q : ℤ))) hε_int
  have hpast :
      ∀ q ∈ Finset.Icc h Q,
        P[εRaw (T + (h : ℤ) - (q : ℤ)) | ℱ T] = εRaw (T + (h : ℤ) - (q : ℤ)) := by
    intro q hq
    have hq_le : T + (h : ℤ) - (q : ℤ) ≤ T := by
      simp only [Finset.mem_Icc] at hq
      omega
    have hq_mem : q ∈ Finset.Icc 1 Q := by
      simp only [Finset.mem_Icc] at hq ⊢
      omega
    exact condExp_of_stronglyMeasurable (ℱ.le T)
      ((hε_meas q hq).mono (ℱ.mono hq_le)) (hε_int q hq_mem)
  have hfut_ae :
      ∀ᵐ ω ∂P, ∀ q ∈ Finset.Icc 1 (min Q (h - 1)),
        P[εRaw (T + (h : ℤ) - (q : ℤ)) | ℱ T] ω =
          P[b (T + (h : ℤ) - (q : ℤ)) | ℱ T] ω := by
    refine eventually_finset_ball fun q hq ↦ ?_
    simp only [Finset.mem_Icc] at hq
    exact condExp_future_raw_shock_eq_condExp_bias jStar ℱ T h q (by omega) hh εRaw b hbias
  rw [hbd]
  filter_upwards [hadd, hsum, hfut_ae] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2,
    sum_ma_split_at_horizon Q h hh
      (fun q ↦ (B q).toEuclideanLin (P[εRaw (T + (h : ℤ) - (q : ℤ)) | ℱ T] ω)),
    ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [hpast q hq]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [h3 q hq]

/-- **One-step forecast remark ($h = 1$, centered innovations)**
(`main.tex`, Section 2.3, Remark `[One-step case]`):
At $h = 1$, all $Q$ past shocks $\{\boldsymbol{\epsilon}_T^\circ, \dots,
\boldsymbol{\epsilon}_{T+1-Q}^\circ\}$ enter the one-step forecast and none are dropped:
$\widehat{\boldsymbol{\eta}}_{T+1 \mid T} = \mathbb{E}[\mathbf{C}_{T+1} \mid \mathcal{F}_T] +
\sum_{q=1}^Q \mathbf{B}_q \boldsymbol{\epsilon}_{T+1-q}^\circ$. -/
theorem forecast_recursion_centered_one_step (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (ε : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (T : ℤ)
    (hC_int : Integrable (C (T + 1)) P)
    (hε_int : ∀ q ∈ Finset.Icc 1 Q, Integrable (ε (T + 1 - (q : ℤ))) P)
    (hε_meas : ∀ q ∈ Finset.Icc 1 Q,
      StronglyMeasurable[ℱ (T + 1 - (q : ℤ))] (ε (T + 1 - (q : ℤ))))
    (hmds : ∀ t > T, P[ε t | ℱ (t - 1)] =ᵐ[P] 0) :
    P[fun ω ↦ bdarmaEta jStar Q B (fun t ↦ C t ω) (fun t ↦ ε t ω) (T + 1) | ℱ T] =ᵐ[P]
      fun ω ↦
        P[C (T + 1) | ℱ T] ω +
          ∑ q ∈ Finset.Icc 1 Q, (B q).toEuclideanLin (ε (T + 1 - (q : ℤ)) ω) := by
  simpa using forecast_recursion_centered jStar ℱ Q B C ε T 1 le_rfl
    (by simpa using hC_int) (by simpa using hε_int) (by simpa using hε_meas) hmds

/-- **One-step forecast remark ($h = 1$, raw residuals)**
(`main.tex`, Section 2.3, Remark `[One-step case]`):
In the raw case, the future bias correction sum $\sum_{q=1}^{\min(Q, h-1)}$ is empty at one step
($h = 1$). -/
theorem forecast_recursion_raw_one_step (jStar : ι)
    (ℱ : Filtration ℤ mΩ) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (εRaw b : ℤ → Ω → EuclideanSpace ℝ (NonRefIdx jStar))
    (T : ℤ)
    (hC_int : Integrable (C (T + 1)) P)
    (hε_int : ∀ q ∈ Finset.Icc 1 Q, Integrable (εRaw (T + 1 - (q : ℤ))) P)
    (hε_meas : ∀ q ∈ Finset.Icc 1 Q,
      StronglyMeasurable[ℱ (T + 1 - (q : ℤ))] (εRaw (T + 1 - (q : ℤ))))
    (hbias : ∀ t > T, P[εRaw t | ℱ (t - 1)] =ᵐ[P] b t) :
    P[fun ω ↦ bdarmaEta jStar Q B (fun t ↦ C t ω) (fun t ↦ εRaw t ω) (T + 1) | ℱ T] =ᵐ[P]
      fun ω ↦
        P[C (T + 1) | ℱ T] ω +
          ∑ q ∈ Finset.Icc 1 Q, (B q).toEuclideanLin (εRaw (T + 1 - (q : ℤ)) ω) := by
  filter_upwards [forecast_recursion_raw jStar ℱ Q B C εRaw b T 1 le_rfl
    (by simpa using hC_int) (by simpa using hε_int) (by simpa using hε_meas) hbias] with ω hω
  simpa using hω

end FilteredForecast

end Papers.arxiv_2510_18903
