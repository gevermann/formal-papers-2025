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

public import PaperLib.Statistics.Estimation.DensityPowerDivergence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_04445.Model

/-!
# Mixed Density Power Divergence and Empirical SSALT DPD Loss

Formalizes the Density Power Divergence (DPD) constructions of Section 2
and Appendix A of Jaenada, Millán, and Pardo,
*Robust Estimation in Step-Stress Experiments under Exponential Lifetime Distributions*
(`arXiv:2506.04445v1`):

1. **Pointwise and mixed Density Power Divergence**: pointwise DPD via
   `InformationTheory.scalarDPD` (`dpdPointwise`, `dpdPointwise_eq_zero_iff`,
   `dpdPointwise_pos_of_ne`), mixed Density Power Divergence (`ssaltMixedDPD`, Eq. (17)), and its
   nonnegativity (`ssaltMixedDPD_nonneg`).
2. **Empirical DPD loss and Proposition 1**: empirical DPD loss criterion
   (`ssaltDPDLossIntegral`, Eq. (19) `\eqref{eq:dpd_min}` and Eq. (20) `\eqref{eq:Hn}`),
   closed-form evaluation `ssaltDPDLossIntegral_eq_ssaltH1_add_ssaltH2` (Proposition 1 and
   Appendix A), empirical DPD decomposition (`ssaltDPDLossIntegral_eq_empirical_dpd`), and
   comparison against the verbatim printed formulas (`ssaltH1PaperBody`,
   `ssaltDPDLossIntegralPaper`, `ssaltH2Paper`).

## Main declarations

- `Papers.arxiv_2506_04445.dpdPointwise`, `Papers.arxiv_2506_04445.dpdPointwise_of_pos`,
  `Papers.arxiv_2506_04445.dpdPointwise_eq_zero_iff`,
  `Papers.arxiv_2506_04445.dpdPointwise_pos_of_ne`
- `Papers.arxiv_2506_04445.ssaltMixedDPD`, `Papers.arxiv_2506_04445.ssaltMixedDPD_nonneg`
- `Papers.arxiv_2506_04445.ssaltDPDLossIntegral`, `Papers.arxiv_2506_04445.ssaltH1`,
  `Papers.arxiv_2506_04445.ssaltH2`,
  `Papers.arxiv_2506_04445.ssaltDPDLossIntegral_eq_ssaltH1_add_ssaltH2`,
  `Papers.arxiv_2506_04445.ssaltDPDLossIntegral_eq_empirical_dpd`
- `Papers.arxiv_2506_04445.ssaltDPDLossIntegralPaper`, `Papers.arxiv_2506_04445.ssaltH2Paper`,
  `Papers.arxiv_2506_04445.ssaltH1PaperBody`,
  `Papers.arxiv_2506_04445.ssaltDPDLossIntegralPaper_not_minimized`,
  `Papers.arxiv_2506_04445.ssaltH1_paperBody_ne_integral`

## Source correspondence

- Section 2 (`\label{sec:MDPDE}`, DPD part): Eq. (17) (`ssaltMixedDPD`), Eq. (18) (empirical
  DPD), Eq. (19), Eq. (20) (`\label{eq:Hn}`, `ssaltDPDLossIntegral`),
  Proposition 1 (`\label{thm:Hn}`: `ssaltDPDLossIntegral_eq_ssaltH1_add_ssaltH2`), and
  Appendix A.
  - Note on Proposition 1 (`\label{thm:Hn}`, `Main_Exponential_MPDE.tex` line 449 vs. Appendix A
    line 1695): the body display `ssaltH1PaperBody` prints a duplicated $\lambda_1^{-\beta}$
    factor in the middle term (`ssaltH1_paperBody_ne_integral`), while Appendix A derives the exact
    integral `ssaltH1`.
  - Note on empirical DPD cross-term sign (lines 409, 428, 453, 1701 vs. Eq. (17) line 395):
    the empirical DPD (Eq. (18)), `H_N^\beta` (Eq. (20)), and `h_2` displays print a `+` sign
    before `(\beta+1)/(\beta N) * {...}` (`ssaltDPDLossIntegralPaper`, `ssaltH2Paper`), whereas
    Eq. (17) and Basu et al. (1998) yield the `-` sign (`ssaltDPDLossIntegral`, `ssaltH2`,
    `ssaltDPDLossIntegral_eq_empirical_dpd`, `ssaltDPDLossIntegralPaper_not_minimized`).
-/

public section

open Filter MeasureTheory PaperLib Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_04445

/-! ### 1. Pointwise and Mixed Density Power Divergence -/

/-- Pointwise Density Power Divergence integrand via `InformationTheory.scalarDPD`:
$d_\beta(v, u) = u^{\beta+1} - \left(1 + \frac{1}{\beta}\right) u^\beta v + \frac{1}{\beta}
v^{\beta+1}$ ($\beta > 0$) between model density value $u$ and true density value $v$. -/
@[expose] noncomputable def dpdPointwise (β u v : ℝ) : ℝ :=
  InformationTheory.scalarDPD β v u

/-- Closed-form expression for `dpdPointwise` when $\beta > 0$. -/
theorem dpdPointwise_of_pos {β : ℝ} (hβ : 0 < β) (u v : ℝ) :
    dpdPointwise β u v = u ^ (β + 1) - (1 + 1 / β) * u ^ β * v + (1 / β) * v ^ (β + 1) := by
  rw [dpdPointwise, InformationTheory.scalarDPD_of_pos hβ]
  have h1 : 1 + β = β + 1 := add_comm 1 β
  rw [h1]
  ring

/-- At $\beta = 0$, `dpdPointwise 0 u v` equals the KL Bregman divergence
`scalarBregmanDivReal klGen v u`. -/
@[simp]
theorem dpdPointwise_zero (u v : ℝ) :
    dpdPointwise 0 u v = InformationTheory.scalarBregmanDivReal InformationTheory.klGen v u :=
  InformationTheory.scalarDPD_zero v u

/-- At $\beta = 0$, for $u > 0$ and $v \ge 0$, `dpdPointwise 0 u v` equals
$v \log(v / u) - v + u$. -/
theorem dpdPointwise_zero_of_pos {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    dpdPointwise 0 u v = v * Real.log (v / u) - v + u :=
  InformationTheory.scalarDPD_zero_of_pos hv hu

@[simp]
theorem dpdPointwise_self {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) :
    dpdPointwise β u u = 0 :=
  InformationTheory.scalarDPD_self hβ hu

/-- By Bregman's inequality on $[0, \infty)^2$, `dpdPointwise β u v` is nonnegative for all
$\beta > 0$ and $u, v \ge 0$. -/
theorem dpdPointwise_nonneg {β u v : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ dpdPointwise β u v :=
  InformationTheory.scalarDPD_nonneg_of_pos hβ hv hu

/-- For $\beta \ge 0$, $u > 0$, and $v \ge 0$, `dpdPointwise β u v` is nonnegative. -/
theorem dpdPointwise_nonneg_of_nonneg {β u v : ℝ} (hβ : 0 ≤ β) (hu : 0 < u) (hv : 0 ≤ v) :
    0 ≤ dpdPointwise β u v :=
  InformationTheory.scalarDPD_nonneg hβ hv hu

/-- Zero characterization of `dpdPointwise` for $\beta \ge 0$, model density $u > 0$, and true
density $v \ge 0$. -/
theorem dpdPointwise_eq_zero_iff {β u v : ℝ} (hβ : 0 ≤ β) (hu : 0 < u) (hv : 0 ≤ v) :
    dpdPointwise β u v = 0 ↔ u = v := by
  rw [dpdPointwise, InformationTheory.scalarDPD_eq_zero_iff hβ hv hu, eq_comm]

/-- Zero characterization of `dpdPointwise` for $\beta > 0$ and $u, v \ge 0$. -/
theorem dpdPointwise_eq_zero_iff_of_pos {β u v : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    dpdPointwise β u v = 0 ↔ u = v := by
  rw [dpdPointwise, InformationTheory.scalarDPD_eq_zero_iff_of_pos hβ hv hu, eq_comm]

/-- For $\beta \ge 0$, $u > 0$, $v \ge 0$, and $u \ne v$, the pointwise Density Power
Divergence `dpdPointwise β u v` is strictly positive. -/
theorem dpdPointwise_pos_of_ne {β u v : ℝ} (hβ : 0 ≤ β) (hu : 0 < u) (hv : 0 ≤ v)
    (huv : u ≠ v) : 0 < dpdPointwise β u v :=
  InformationTheory.scalarDPD_pos_of_ne hβ hv hu huv.symm

/-- Population Density Power Divergence $d_\beta(G_T, F_T(\cdot|\boldsymbol{\lambda}))$ between a
mixed distribution $(g_1, g_2, p_{\mathrm{surv}})$ and the exponential step-stress mixed
distribution $F_T(\cdot|\boldsymbol{\lambda})$ (Equation (17)). -/
@[expose] noncomputable def ssaltMixedDPD (β : ℝ) (g₁ g₂ : ℝ → ℝ) (pSurv lam₁ lam₂ τ₁ τ₂ : ℝ) : ℝ :=
  let h := ceShift lam₁ lam₂ τ₁
  (∫ t in (0 : ℝ)..τ₁, dpdPointwise β (expBranchPdf lam₁ t) (g₁ t)) +
    (∫ t in τ₁..τ₂, dpdPointwise β (expBranchPdf lam₂ (t + h)) (g₂ t)) +
    dpdPointwise β (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) pSurv

/-- Definitional expansion of `ssaltMixedDPD`. -/
theorem ssaltMixedDPD_def (β : ℝ) (g₁ g₂ : ℝ → ℝ) (pSurv lam₁ lam₂ τ₁ τ₂ : ℝ) :
    ssaltMixedDPD β g₁ g₂ pSurv lam₁ lam₂ τ₁ τ₂ =
      (∫ t in (0 : ℝ)..τ₁, dpdPointwise β (expBranchPdf lam₁ t) (g₁ t)) +
        (∫ t in τ₁..τ₂, dpdPointwise β (expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁)) (g₂ t)) +
        dpdPointwise β (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) pSurv := rfl

theorem ssaltMixedDPD_self {β lam₁ lam₂ τ₁ τ₂ : ℝ} (hβ : 0 ≤ β) (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) :
    ssaltMixedDPD β (expBranchPdf lam₁) (fun t ↦ expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))
      (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) lam₁ lam₂ τ₁ τ₂ = 0 := by
  unfold ssaltMixedDPD
  have h1 (t : ℝ) : dpdPointwise β (expBranchPdf lam₁ t) (expBranchPdf lam₁ t) = 0 :=
    dpdPointwise_self hβ (expBranchPdf_pos hlam₁ t).le
  have h2 (t : ℝ) : dpdPointwise β (expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))
      (expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁)) = 0 :=
    dpdPointwise_self hβ (expBranchPdf_pos hlam₂ _).le
  have h3 : dpdPointwise β (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂)
      (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) = 0 :=
    dpdPointwise_self hβ (ssaltSurvivalMass_pos lam₁ lam₂ τ₁ τ₂).le
  simp_rw [h1, h2, h3, intervalIntegral.integral_zero, add_zero]

/-- For $\beta > 0$, $\lambda_1, \lambda_2 > 0$, $0 \le \tau_1 \le \tau_2$, and nonnegative
densities $g_1, g_2 \ge 0$ and survival mass $p_{\mathrm{surv}} \ge 0$, the mixed Density Power
Divergence $d_\beta(G_T, F_T(\cdot|\boldsymbol{\lambda}))$ is nonnegative. -/
theorem ssaltMixedDPD_nonneg {β : ℝ} {g₁ g₂ : ℝ → ℝ} {pSurv lam₁ lam₂ τ₁ τ₂ : ℝ}
    (hβ : 0 < β) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hτ₁ : 0 ≤ τ₁) (hτ₂ : τ₁ ≤ τ₂)
    (hg₁ : ∀ t ∈ Set.Icc (0 : ℝ) τ₁, 0 ≤ g₁ t)
    (hg₂ : ∀ t ∈ Set.Icc τ₁ τ₂, 0 ≤ g₂ t) (hpSurv : 0 ≤ pSurv) :
    0 ≤ ssaltMixedDPD β g₁ g₂ pSurv lam₁ lam₂ τ₁ τ₂ := by
  unfold ssaltMixedDPD
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..τ₁, dpdPointwise β (expBranchPdf lam₁ t) (g₁ t) :=
    intervalIntegral.integral_nonneg hτ₁ fun t ht ↦
      dpdPointwise_nonneg hβ (expBranchPdf_pos hlam₁ t).le (hg₁ t ht)
  have h2 : 0 ≤ ∫ t in τ₁..τ₂, dpdPointwise β (expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))
      (g₂ t) :=
    intervalIntegral.integral_nonneg hτ₂ fun t ht ↦
      dpdPointwise_nonneg hβ (expBranchPdf_pos hlam₂ _).le (hg₂ t ht)
  have h3 : 0 ≤ dpdPointwise β (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) pSurv :=
    dpdPointwise_nonneg hβ (ssaltSurvivalMass_pos lam₁ lam₂ τ₁ τ₂).le hpSurv
  linarith

/-! ### 2. Empirical DPD Loss and Proposition 1 -/

/-- Integral form of the genuine DPD loss $H_N^\beta(a_0, a_1)$ matching Equation (17),
Equation (19) (`\eqref{eq:dpd_min}`), Equation (20) (`\eqref{eq:Hn}`), and Basu et al. (1998)
with the negative empirical cross-term sign:
$$\begin{aligned}
H_N^\beta(a_0, a_1) &= \int_0^{\tau_1} f_1(t|\lambda_1)^{\beta+1}\,dt
  + \int_{\tau_1}^{\tau_2} f_2(t+h|\boldsymbol{\lambda})^{\beta+1}\,dt
  + (1 - F_2(\tau_2+h|\boldsymbol{\lambda}))^{\beta+1} \\
&\quad - \frac{\beta+1}{\beta N}\left\{\sum_{i=1}^{n_1} f_1(t_{1,i}|\lambda_1)^\beta
  + \sum_{j=1}^{n_2} f_2(t_{2,j}+h|\boldsymbol{\lambda})^\beta
  + (N - n_1 - n_2)(1 - F_2(\tau_2+h|\boldsymbol{\lambda}))^\beta\right\}.
\end{aligned}$$ -/
@[expose] noncomputable def ssaltDPDLossIntegral (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  (∫ t in (0 : ℝ)..τ₁, expBranchPdf lam₁ t ^ (β + 1)) +
    (∫ t in τ₁..τ₂, expBranchPdf lam₂ (t + h) ^ (β + 1)) +
    ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ ^ (β + 1) -
    ((β + 1) / (β * (N : ℝ))) *
      ((∑ i : Fin n₁, expBranchPdf lam₁ (t₁ i) ^ β) +
        (∑ j : Fin n₂, expBranchPdf lam₂ (t₂ j + h) ^ β) +
        ((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) * ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ ^ β)

/-- Definitional expansion of `ssaltDPDLossIntegral`. -/
theorem ssaltDPDLossIntegral_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) :
    ssaltDPDLossIntegral β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ =
      (∫ t in (0 : ℝ)..τ₁, expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) +
        (∫ t in τ₁..τ₂, expBranchPdf (ssaltScale a₀ a₁ x₂)
            (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) +
        ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) -
        ((β + 1) / (β * (N : ℝ))) *
          ((∑ i : Fin n₁, expBranchPdf (ssaltScale a₀ a₁ x₁) (t₁ i) ^ β) +
            (∑ j : Fin n₂, expBranchPdf (ssaltScale a₀ a₁ x₂)
                (t₂ j + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ β) +
            ((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) *
              ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ β) := rfl

/-- Closed-form population $L^{\beta+1}$ term $h_1(a_0, a_1)$ of the DPD-based loss function
(Proposition 1 / Appendix A):
$$h_1(a_0, a_1) = \frac{1}{\lambda_1^\beta(\beta+1)}
- \frac{1}{\beta+1}\left(\frac{1}{\lambda_1^\beta} - \frac{1}{\lambda_2^\beta}\right)
  \exp\left(-\frac{\tau_1}{\lambda_1}(\beta+1)\right)
+ \exp\left(-\frac{\tau_2+h}{\lambda_2}(\beta+1)\right)
  \left(1 - \frac{1}{\lambda_2^\beta(\beta+1)}\right).$$ -/
@[expose] noncomputable def ssaltH1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  1 / (lam₁ ^ β * (β + 1)) -
    (1 / (β + 1)) * (1 / lam₁ ^ β - 1 / lam₂ ^ β) * Real.exp (-(τ₁ / lam₁) * (β + 1)) +
    Real.exp (-((τ₂ + h) / lam₂) * (β + 1)) * (1 - 1 / (lam₂ ^ β * (β + 1)))

/-- Definitional expansion of `ssaltH1`. -/
theorem ssaltH1_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    ssaltH1 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      1 / (ssaltScale a₀ a₁ x₁ ^ β * (β + 1)) -
        (1 / (β + 1)) * (1 / ssaltScale a₀ a₁ x₁ ^ β - 1 / ssaltScale a₀ a₁ x₂ ^ β) *
          Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1)) +
        Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
            ssaltScale a₀ a₁ x₂) * (β + 1)) *
          (1 - 1 / (ssaltScale a₀ a₁ x₂ ^ β * (β + 1))) := rfl

/-- Closed-form empirical sample term $h_2(a_0, a_1)$ of the genuine DPD-based loss function
(Proposition 1 / Appendix A with negative cross-term sign):
$$h_2(a_0, a_1) = -\frac{\beta+1}{\beta N}\left\{
  \frac{1}{\lambda_1^\beta}\sum_{i=1}^{n_1}\exp\left(-\frac{t_{1,i}}{\lambda_1}\beta\right)
  + \frac{1}{\lambda_2^\beta}\sum_{j=1}^{n_2}\exp\left(-\frac{t_{2,j}+h}{\lambda_2}\beta\right)
  + (N - n_1 - n_2)\exp\left(-\frac{\tau_2+h}{\lambda_2}\beta\right)\right\}.$$ -/
@[expose] noncomputable def ssaltH2 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  (-((β + 1) / (β * (N : ℝ)))) *
    ((1 / lam₁ ^ β) * (∑ i : Fin n₁, Real.exp (-(t₁ i / lam₁) * β)) +
      (1 / lam₂ ^ β) * (∑ j : Fin n₂, Real.exp (-((t₂ j + h) / lam₂) * β)) +
      ((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) * Real.exp (-((τ₂ + h) / lam₂) * β))

/-- Definitional expansion of `ssaltH2`. -/
theorem ssaltH2_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) :
    ssaltH2 β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ =
      -((β + 1) / (β * (N : ℝ))) *
        ((1 / ssaltScale a₀ a₁ x₁ ^ β) *
            (∑ i : Fin n₁, Real.exp (-(t₁ i / ssaltScale a₀ a₁ x₁) * β)) +
          (1 / ssaltScale a₀ a₁ x₂ ^ β) *
            (∑ j : Fin n₂, Real.exp (-((t₂ j +
              ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
              ssaltScale a₀ a₁ x₂) * β)) +
          ((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) *
            Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
              ssaltScale a₀ a₁ x₂) * β)) := rfl

/-- Verbatim printed DPD loss function $H_N^\beta(a_0, a_1)$ from Equation (20) (`\eqref{eq:Hn}`,
`Main_Exponential_MPDE.tex` lines 422–435; cf. Eq. (18) lines 405–413), carrying a `+` sign
before the sample term. -/
@[expose] noncomputable def ssaltDPDLossIntegralPaper (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  (∫ t in (0 : ℝ)..τ₁, expBranchPdf lam₁ t ^ (β + 1)) +
    (∫ t in τ₁..τ₂, expBranchPdf lam₂ (t + h) ^ (β + 1)) +
    ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ ^ (β + 1) +
    ((β + 1) / (β * (N : ℝ))) *
      ((∑ i : Fin n₁, expBranchPdf lam₁ (t₁ i) ^ β) +
        (∑ j : Fin n₂, expBranchPdf lam₂ (t₂ j + h) ^ β) +
        ((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) * ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ ^ β)

/-- Verbatim printed sample term $h_2(a_0, a_1)$ from Proposition 1 and Appendix A
(`Main_Exponential_MPDE.tex` lines 453 and 1701), carrying a `+` sign. -/
@[expose] noncomputable def ssaltH2Paper (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  ((β + 1) / (β * (N : ℝ))) *
    ((1 / lam₁ ^ β) * (∑ i : Fin n₁, Real.exp (-(t₁ i / lam₁) * β)) +
      (1 / lam₂ ^ β) * (∑ j : Fin n₂, Real.exp (-((t₂ j + h) / lam₂) * β)) +
      ((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) * Real.exp (-((τ₂ + h) / lam₂) * β))

private lemma expBranchPdf_rpow {lam : ℝ} (hlam : 0 < lam) (u p : ℝ) :
    expBranchPdf lam u ^ p = (1 / lam ^ p) * Real.exp (-(u / lam) * p) := by
  rw [expBranchPdf_def, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    one_div, Real.inv_rpow hlam.le, ← one_div, ← Real.exp_mul, neg_div]

private lemma ssaltSurvivalMass_rpow (lam₁ lam₂ τ₁ τ₂ p : ℝ) :
    ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ ^ p =
      Real.exp (-((τ₂ + ceShift lam₁ lam₂ τ₁) / lam₂) * p) := by
  rw [ssaltSurvivalMass_eq_exp, ← Real.exp_mul, neg_div]

/-- First integral bullet in Appendix A (Proof of Proposition 1):
$$\int_0^{\tau_1} f_1(t|\lambda_1)^{\beta+1}\,dt =
\frac{1}{\lambda_1^\beta(\beta+1)}
\left(1 - \exp\left(-\frac{\tau_1}{\lambda_1}(\beta+1)\right)\right).$$ -/
theorem intervalIntegral_expBranchPdf_rpow_zero_tau1 {lam₁ β : ℝ} (hlam₁ : 0 < lam₁)
    (hβ : β + 1 ≠ 0) (τ₁ : ℝ) :
    (∫ t in (0 : ℝ)..τ₁, expBranchPdf lam₁ t ^ (β + 1)) =
      (1 / (lam₁ ^ β * (β + 1))) * (1 - Real.exp (-(τ₁ / lam₁) * (β + 1))) := by
  have hcongr : (fun t : ℝ ↦ expBranchPdf lam₁ t ^ (β + 1)) =
      fun t : ℝ ↦ (1 / lam₁ ^ (β + 1)) * Real.exp (-((β + 1) / lam₁) * t) := by
    ext t; rw [expBranchPdf_rpow hlam₁ t (β + 1)]; congr 2; ring
  have hc : (β + 1) / lam₁ ≠ 0 := div_ne_zero hβ hlam₁.ne'
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_mul hc 0 τ₁,
    show -((β + 1) / lam₁) * 0 = 0 by ring, Real.exp_zero,
    show -((β + 1) / lam₁) * τ₁ = -(τ₁ / lam₁) * (β + 1) by ring, Real.rpow_add_one hlam₁.ne' β]
  have hpow : lam₁ ^ β ≠ 0 := (Real.rpow_pos_of_pos hlam₁ β).ne'
  field_simp [hpow, hlam₁.ne', hβ]

/-- Second integral bullet in Appendix A (Proof of Proposition 1):
$$\int_{\tau_1}^{\tau_2} f_2(t+h|\boldsymbol{\lambda})^{\beta+1}\,dt =
\frac{1}{\lambda_2^\beta(\beta+1)}\left(\exp\left(-\frac{\tau_1}{\lambda_1}(\beta+1)\right)
- \exp\left(-\frac{\tau_2+h}{\lambda_2}(\beta+1)\right)\right).$$ -/
theorem intervalIntegral_expBranchPdf_rpow_tau1_tau2 {lam₁ lam₂ β : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hβ : β + 1 ≠ 0) (τ₁ τ₂ : ℝ) :
    (∫ t in τ₁..τ₂, expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁) ^ (β + 1)) =
      (1 / (lam₂ ^ β * (β + 1))) *
        (Real.exp (-(τ₁ / lam₁) * (β + 1)) -
          Real.exp (-((τ₂ + ceShift lam₁ lam₂ τ₁) / lam₂) * (β + 1))) := by
  let h := ceShift lam₁ lam₂ τ₁
  have hcongr : (fun t : ℝ ↦ expBranchPdf lam₂ (t + h) ^ (β + 1)) =
      fun t : ℝ ↦ ((1 / lam₂ ^ (β + 1)) * Real.exp (-(h / lam₂) * (β + 1))) *
        Real.exp (-((β + 1) / lam₂) * t) := by
    ext t; rw [expBranchPdf_rpow hlam₂ (t + h) (β + 1)]
    rw [show Real.exp (-((t + h) / lam₂) * (β + 1)) =
      Real.exp (-(h / lam₂) * (β + 1)) * Real.exp (-((β + 1) / lam₂) * t) by
        rw [← Real.exp_add]; congr 1; ring]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral_exp_neg_mul (div_ne_zero hβ hlam₂.ne') τ₁ τ₂]
  have he1 : Real.exp (-(h / lam₂) * (β + 1)) * Real.exp (-((β + 1) / lam₂) * τ₁) =
      Real.exp (-(τ₁ / lam₁) * (β + 1)) := by
    rw [← Real.exp_add]; congr 1
    have hdiv := add_ceShift_div_eq hlam₁.ne' hlam₂.ne' τ₁
    have halg : -(h / lam₂) * (β + 1) + -((β + 1) / lam₂) * τ₁ =
        -((τ₁ + ceShift lam₁ lam₂ τ₁) / lam₂) * (β + 1) := by dsimp only [h]; ring
    rw [halg, hdiv]
  have he2 : Real.exp (-(h / lam₂) * (β + 1)) * Real.exp (-((β + 1) / lam₂) * τ₂) =
      Real.exp (-((τ₂ + h) / lam₂) * (β + 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : ((1 / lam₂ ^ (β + 1)) * Real.exp (-(h / lam₂) * (β + 1))) *
      (1 / ((β + 1) / lam₂) *
        (Real.exp (-((β + 1) / lam₂) * τ₁) - Real.exp (-((β + 1) / lam₂) * τ₂))) =
      ((1 / lam₂ ^ (β + 1)) * (1 / ((β + 1) / lam₂))) *
        (Real.exp (-(h / lam₂) * (β + 1)) * Real.exp (-((β + 1) / lam₂) * τ₁) -
          Real.exp (-(h / lam₂) * (β + 1)) * Real.exp (-((β + 1) / lam₂) * τ₂)) := by ring
  rw [hmul, he1, he2, Real.rpow_add_one hlam₂.ne' β]
  have hpow : lam₂ ^ β ≠ 0 := (Real.rpow_pos_of_pos hlam₂ β).ne'
  dsimp only [h]
  field_simp [hpow, hlam₂.ne', hβ]

/-- Population integral sum identity (Appendix A, Proof of Proposition 1):
$$\int_0^{\tau_1} f_1(t|\lambda_1)^{\beta+1}\,dt +
\int_{\tau_1}^{\tau_2} f_2(t+h|\boldsymbol{\lambda})^{\beta+1}\,dt +
(1 - F_2(\tau_2+h|\boldsymbol{\lambda}))^{\beta+1} = h_1(a_0, a_1).$$ -/
theorem ssaltH1_eq_integral_add (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in (0 : ℝ)..τ₁, expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) +
      (∫ t in τ₁..τ₂, expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) +
      ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) =
      ssaltH1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  have hlam₁ := ssaltScale_pos a₀ a₁ x₁
  have hlam₂ := ssaltScale_pos a₀ a₁ x₂
  rw [intervalIntegral_expBranchPdf_rpow_zero_tau1 hlam₁ hβ τ₁,
    intervalIntegral_expBranchPdf_rpow_tau1_tau2 hlam₁ hlam₂ hβ τ₁ τ₂,
    ssaltSurvivalMass_rpow, ssaltH1_def]
  have hpow₁ : ssaltScale a₀ a₁ x₁ ^ β ≠ 0 := (Real.rpow_pos_of_pos hlam₁ β).ne'
  have hpow₂ : ssaltScale a₀ a₁ x₂ ^ β ≠ 0 := (Real.rpow_pos_of_pos hlam₂ β).ne'
  field_simp [hpow₁, hpow₂, hβ]
  ring

/-- Proposition 1 (`\label{thm:Hn}` and Appendix A, corrected cross-term sign): the genuine
DPD-based loss function `ssaltDPDLossIntegral` equals `ssaltH1 + ssaltH2`. -/
theorem ssaltDPDLossIntegral_eq_ssaltH1_add_ssaltH2 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ)
    (N n₁ n₂ : ℕ) (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) (hβ : 0 < β) (hN : 0 < N) :
    ssaltDPDLossIntegral β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ =
      ssaltH1 β a₀ a₁ x₁ x₂ τ₁ τ₂ + ssaltH2 β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ := by
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [ssaltDPDLossIntegral_def, ssaltH1_eq_integral_add β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ1, ssaltH2_def]
  simp_rw [expBranchPdf_rpow (ssaltScale_pos a₀ a₁ x₁),
    expBranchPdf_rpow (ssaltScale_pos a₀ a₁ x₂), ssaltSurvivalMass_rpow, ← Finset.mul_sum]
  field_simp [hβ.ne', hN0]
  ring

/-- Literal printed identity of Proposition 1 (`\label{thm:Hn}`, lines 428 and 453 / App. A
line 1701) for the `+`-signed loss `ssaltDPDLossIntegralPaper`. -/
theorem ssaltDPDLossIntegralPaper_eq_ssaltH1_add_ssaltH2Paper (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ)
    (N n₁ n₂ : ℕ) (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) (hβ : 0 < β) (hN : 0 < N) :
    ssaltDPDLossIntegralPaper β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ =
      ssaltH1 β a₀ a₁ x₁ x₂ τ₁ τ₂ + ssaltH2Paper β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ := by
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold ssaltDPDLossIntegralPaper ssaltH2Paper; dsimp only
  rw [ssaltH1_eq_integral_add β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ1]
  congr 1
  rw [mul_right_inj' (div_ne_zero hβ1 (mul_ne_zero hβ.ne' hN0))]
  simp_rw [expBranchPdf_rpow (ssaltScale_pos a₀ a₁ x₁),
    expBranchPdf_rpow (ssaltScale_pos a₀ a₁ x₂), ssaltSurvivalMass_rpow, ← Finset.mul_sum]

/-- Exact difference between the printed `+`-signed loss `ssaltDPDLossIntegralPaper` and the
genuine `-`-signed DPD loss `ssaltDPDLossIntegral`. -/
theorem ssaltDPDLossIntegralPaper_sub_ssaltDPDLossIntegral (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ)
    (N n₁ n₂ : ℕ) (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) (hβ : 0 < β) (hN : 0 < N) :
    ssaltDPDLossIntegralPaper β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ -
      ssaltDPDLossIntegral β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ =
      2 * ssaltH2Paper β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ := by
  rw [ssaltDPDLossIntegralPaper_eq_ssaltH1_add_ssaltH2Paper β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂
      hβ hN,
    ssaltDPDLossIntegral_eq_ssaltH1_add_ssaltH2 β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ hβ hN]
  unfold ssaltH2 ssaltH2Paper; ring

/-- Counterexample witness on the Section 5 parameters showing `ssaltDPDLossIntegralPaper`
strictly differs from `ssaltDPDLossIntegral`. -/
theorem ssaltDPDLossIntegralPaper_ne_ssaltDPDLossIntegral :
    ssaltDPDLossIntegralPaper 1 (7 / 2) (-1) 1 2 10 33 2 1 1 ![5] ![15] ≠
      ssaltDPDLossIntegral 1 (7 / 2) (-1) 1 2 10 33 2 1 1 ![5] ![15] := by
  intro heq
  have hsub := ssaltDPDLossIntegralPaper_sub_ssaltDPDLossIntegral
    1 (7 / 2) (-1) 1 2 10 33 2 1 1 ![5] ![15] one_pos (by norm_num)
  rw [heq, sub_self] at hsub
  have hpos : 0 < ssaltH2Paper 1 (7 / 2) (-1) 1 2 10 33 2 1 1 ![5] ![15] := by
    unfold ssaltH2Paper; dsimp only
    have hlam₁ := ssaltScale_pos (7 / 2) (-1) 1
    have hlam₂ := ssaltScale_pos (7 / 2) (-1) 2
    have hs1 : 0 < ∑ i : Fin 1, Real.exp (-((![5] : Fin 1 → ℝ) i /
        ssaltScale (7 / 2) (-1) 1) * 1) := by simp [Real.exp_pos]
    have hs2 : 0 < ∑ j : Fin 1, Real.exp (-((![15] : Fin 1 → ℝ) j +
        ceShift (ssaltScale (7 / 2) (-1) 1) (ssaltScale (7 / 2) (-1) 2) 10) /
        ssaltScale (7 / 2) (-1) 2 * 1) := by simp [Real.exp_pos]
    rw [show ((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = 0 by norm_num, zero_mul, add_zero]
    positivity
  linarith

/-- Non-minimization witness for the printed `+`-signed loss `ssaltDPDLossIntegralPaper`:
on $(\beta = 1, x_1 = 1, x_2 = 2, \tau_1 = 10, \tau_2 = 33, N = 1, n_1 = 1, n_2 = 0, t_1 = ![1])$,
moving $(a_0, a_1)$ from $(0, -1)$ to $(10, -1)$ strictly decreases `ssaltDPDLossIntegralPaper`. -/
theorem ssaltDPDLossIntegralPaper_not_minimized :
    ssaltDPDLossIntegralPaper 1 10 (-1) 1 2 10 33 1 1 0 ![1] ![] <
      ssaltDPDLossIntegralPaper 1 0 (-1) 1 2 10 33 1 1 0 ![1] ![] := by
  have he : (5 : ℝ) / 2 ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs; exact hs
  have hexp8 : (120 : ℝ) ≤ Real.exp 8 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs; linarith
  have hexp9 : (170 : ℝ) ≤ Real.exp 9 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs; linarith
  have h10 : ssaltDPDLossIntegralPaper 1 10 (-1) 1 2 10 33 1 1 0 ![1] ![] < 11 / 10 := by
    unfold ssaltDPDLossIntegralPaper; dsimp only; simp only [Nat.cast_one]
    have hlam₁_eq : ssaltScale 10 (-1) 1 = Real.exp 9 := by rw [ssaltScale_def]; ring_nf
    have hlam₂_eq : ssaltScale 10 (-1) 2 = Real.exp 8 := by rw [ssaltScale_def]; ring_nf
    have hlam₁ := ssaltScale_pos 10 (-1) 1; have hlam₂ := ssaltScale_pos 10 (-1) 2
    have hi1 : (∫ t in (0 : ℝ)..10, expBranchPdf (ssaltScale 10 (-1) 1) t ^ ((1 : ℝ) + 1)) ≤
        1 / (2 * Real.exp 9) := by
      rw [intervalIntegral_expBranchPdf_rpow_zero_tau1 hlam₁ (by norm_num) 10, hlam₁_eq,
        Real.rpow_one]
      have hle : 1 - Real.exp (-(10 / Real.exp 9) * (1 + 1)) ≤ 1 := by
        linarith [Real.exp_pos (-(10 / Real.exp 9) * (1 + 1))]
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤
        1 / (Real.exp 9 * (1 + 1)))
      linarith [show 1 / (Real.exp 9 * (1 + 1)) * 1 = 1 / (2 * Real.exp 9) by ring]
    have hi2 : (∫ t in (10 : ℝ)..33, expBranchPdf (ssaltScale 10 (-1) 2)
        (t + ceShift (ssaltScale 10 (-1) 1) (ssaltScale 10 (-1) 2) 10) ^ ((1 : ℝ) + 1)) ≤
        1 / (2 * Real.exp 8) := by
      rw [intervalIntegral_expBranchPdf_rpow_tau1_tau2 hlam₁ hlam₂ (by norm_num) 10 33, hlam₂_eq,
        Real.rpow_one]
      have he1 : Real.exp (-(10 / ssaltScale 10 (-1) 1) * (1 + 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_nonneg (by norm_num) hlam₁.le)) (by norm_num))
      have hle : Real.exp (-(10 / ssaltScale 10 (-1) 1) * (1 + 1)) - Real.exp (-((33 +
          ceShift (ssaltScale 10 (-1) 1) (Real.exp 8) 10) / Real.exp 8) * (1 + 1)) ≤ 1 := by
        linarith [Real.exp_pos (-((33 + ceShift (ssaltScale 10 (-1) 1) (Real.exp 8) 10) /
          Real.exp 8) * (1 + 1))]
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤
        1 / (Real.exp 8 * (1 + 1)))
      linarith [show 1 / (Real.exp 8 * (1 + 1)) * 1 = 1 / (2 * Real.exp 8) by ring]
    have hsurv : ssaltSurvivalMass (ssaltScale 10 (-1) 1) (ssaltScale 10 (-1) 2) 10 33 ^
        ((1 : ℝ) + 1) ≤ 1 := by
      rw [ssaltSurvivalMass_rpow]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (div_nonneg (tau2_add_ceShift_pos hlam₁ hlam₂ (by norm_num) (by norm_num)).le hlam₂.le))
        (by norm_num))
    have hsum1 : ((1 : ℝ) + 1) / (1 * (1 : ℝ)) *
        ((∑ i : Fin 1, expBranchPdf (ssaltScale 10 (-1) 1) ((![1] : Fin 1 → ℝ) i) ^ (1 : ℝ)) +
          (∑ j : Fin 0, expBranchPdf (ssaltScale 10 (-1) 2) ((![] : Fin 0 → ℝ) j +
            ceShift (ssaltScale 10 (-1) 1) (ssaltScale 10 (-1) 2) 10) ^ (1 : ℝ)) +
          ((1 : ℝ) - (1 : ℝ) - ((0 : ℕ) : ℝ)) *
            ssaltSurvivalMass (ssaltScale 10 (-1) 1) (ssaltScale 10 (-1) 2) 10 33 ^ (1 : ℝ)) ≤
        2 / Real.exp 9 := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_zero,
        Finset.sum_singleton, Real.rpow_one, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.cast_zero, sub_self, zero_mul, add_zero]
      rw [hlam₁_eq, expBranchPdf_def]
      have hexp_le : Real.exp (-1 / Real.exp 9) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos 9).le)
      have hb : 1 / Real.exp 9 * Real.exp (-1 / Real.exp 9) ≤ 1 / Real.exp 9 := by
        simpa using mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 1 / Real.exp 9)
      rw [show ((1 : ℝ) + 1) / (1 * (1 : ℝ)) = 2 by norm_num]
      linarith [show 2 * (1 / Real.exp 9) = 2 / Real.exp 9 by ring]
    have hb1 : 1 / (2 * Real.exp 9) ≤ 1 / 340 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hb2 : 1 / (2 * Real.exp 8) ≤ 1 / 240 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hb3 : 2 / Real.exp 9 ≤ 2 / 170 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp9
    exact lt_of_le_of_lt (add_le_add (add_le_add (add_le_add hi1 hi2) hsurv) hsum1)
      (by linarith [hb1, hb2, hb3])
  have h0 : 11 / 10 < ssaltDPDLossIntegralPaper 1 0 (-1) 1 2 10 33 1 1 0 ![1] ![] := by
    unfold ssaltDPDLossIntegralPaper; dsimp only; simp only [Nat.cast_one]
    have hlam₁ := ssaltScale_pos 0 (-1) 1; have hlam₂ := ssaltScale_pos 0 (-1) 2
    have hlam₁_eq : 1 / ssaltScale 0 (-1) 1 = Real.exp 1 := by
      rw [ssaltScale_def, zero_add, neg_one_mul, one_div, Real.exp_neg, inv_inv]
    have hi1 : 11 / 10 <
        ∫ t in (0 : ℝ)..10, expBranchPdf (ssaltScale 0 (-1) 1) t ^ ((1 : ℝ) + 1) := by
      rw [intervalIntegral_expBranchPdf_rpow_zero_tau1 hlam₁ (by norm_num) 10, Real.rpow_one,
        show 1 / (ssaltScale 0 (-1) 1 * (1 + 1)) = Real.exp 1 / 2 by rw [← hlam₁_eq]; ring,
        show -(10 / ssaltScale 0 (-1) 1) * (1 + 1) = -(20 * Real.exp 1) by
          have : 10 / ssaltScale 0 (-1) 1 = 10 * Real.exp 1 := by rw [← hlam₁_eq]; ring
          linarith]
      have hinv : Real.exp (-(20 * Real.exp 1)) < 1 / 51 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_lt_one_div_of_lt (by norm_num)
          (by linarith [Real.add_one_lt_exp (by linarith : 20 * Real.exp 1 ≠ 0)])
      nlinarith [show (5 / 2 : ℝ) / 2 * (1 - 1 / 51) <
        (Real.exp 1 / 2) * (1 - Real.exp (-(20 * Real.exp 1))) by nlinarith]
    have hi2 : 0 ≤ ∫ t in (10 : ℝ)..33, expBranchPdf (ssaltScale 0 (-1) 2)
        (t + ceShift (ssaltScale 0 (-1) 1) (ssaltScale 0 (-1) 2) 10) ^ ((1 : ℝ) + 1) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
        Real.rpow_nonneg (expBranchPdf_pos hlam₂ _).le _
    have hsurv : 0 ≤ ssaltSurvivalMass (ssaltScale 0 (-1) 1) (ssaltScale 0 (-1) 2) 10 33 ^
        ((1 : ℝ) + 1) := Real.rpow_nonneg (ssaltSurvivalMass_pos _ _ _ _).le _
    have hpos : 0 ≤ ((1 : ℝ) + 1) / (1 * (1 : ℝ)) *
        ((∑ i : Fin 1, expBranchPdf (ssaltScale 0 (-1) 1) ((![1] : Fin 1 → ℝ) i) ^ (1 : ℝ)) +
          (∑ j : Fin 0, expBranchPdf (ssaltScale 0 (-1) 2) ((![] : Fin 0 → ℝ) j +
            ceShift (ssaltScale 0 (-1) 1) (ssaltScale 0 (-1) 2) 10) ^ (1 : ℝ)) +
          ((1 : ℝ) - (1 : ℝ) - ((0 : ℕ) : ℝ)) *
            ssaltSurvivalMass (ssaltScale 0 (-1) 1) (ssaltScale 0 (-1) 2) 10 33 ^ (1 : ℝ)) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_zero,
        Finset.sum_singleton, Real.rpow_one, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.cast_zero, sub_self, zero_mul, add_zero]
      exact mul_nonneg (by norm_num) (expBranchPdf_pos hlam₁ _).le
    exact lt_of_lt_of_le hi1 (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl hi2) hsurv) hpos)
  exact lt_trans h10 h0

/-- Empirical DPD decomposition justifying the minus sign in `ssaltDPDLossIntegral`:
for any $\beta > 0$ and $N > 0$, `ssaltDPDLossIntegral` equals the population $L^{\beta+1}$
integral of `dpdPointwise β f 0` plus the empirical cross-term average of
`dpdPointwise β f 1 - dpdPointwise β f 0`, up to the parameter-independent constant $1/\beta$. -/
theorem ssaltDPDLossIntegral_eq_empirical_dpd {β : ℝ} (hβ : 0 < β) (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ)
    {N : ℕ} (hN : 0 < N) (n₁ n₂ : ℕ) (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) :
    ssaltDPDLossIntegral β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ =
      let lam₁ := ssaltScale a₀ a₁ x₁
      let lam₂ := ssaltScale a₀ a₁ x₂
      let h := ceShift lam₁ lam₂ τ₁
      (∫ t in (0 : ℝ)..τ₁, dpdPointwise β (expBranchPdf lam₁ t) 0) +
        (∫ t in τ₁..τ₂, dpdPointwise β (expBranchPdf lam₂ (t + h)) 0) +
        dpdPointwise β (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) 0 +
        (1 / (N : ℝ)) *
          ((∑ i : Fin n₁, (dpdPointwise β (expBranchPdf lam₁ (t₁ i)) 1 -
              dpdPointwise β (expBranchPdf lam₁ (t₁ i)) 0)) +
            (∑ j : Fin n₂, (dpdPointwise β (expBranchPdf lam₂ (t₂ j + h)) 1 -
              dpdPointwise β (expBranchPdf lam₂ (t₂ j + h)) 0)) +
            ((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) *
              (dpdPointwise β (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) 1 -
                dpdPointwise β (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) 0)) - 1 / β := by
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hzero (u : ℝ) : dpdPointwise β u 0 = u ^ (β + 1) := by
    rw [dpdPointwise_of_pos hβ, Real.zero_rpow hβ1]; ring
  have hdiff (u : ℝ) : dpdPointwise β u 1 - dpdPointwise β u 0 =
      -((β + 1) / β) * u ^ β + 1 / β := by
    rw [dpdPointwise_of_pos hβ, dpdPointwise_of_pos hβ, Real.zero_rpow hβ1, Real.one_rpow]
    field_simp [hβ.ne']; ring
  dsimp only
  simp_rw [hdiff, hzero, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [ssaltDPDLossIntegral_def]
  field_simp [hβ.ne', hN']; ring

/-- The verbatim formula printed in the body of Proposition 1 (`Main_Exponential_MPDE.tex`
line 449), which carries an extra factor $\lambda_1^{-\beta}$ in the middle term compared to the
Appendix A derivation (`Main_Exponential_MPDE.tex` line 1695). -/
@[expose] noncomputable def ssaltH1PaperBody (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  1 / (lam₁ ^ β * (β + 1)) -
    (1 / (lam₁ ^ β * (β + 1))) * Real.exp (-(τ₁ / lam₁) * (β + 1)) * (1 / lam₁ ^ β - 1 / lam₂ ^ β) +
    Real.exp (-((τ₂ + h) / lam₂) * (β + 1)) * (1 - 1 / (lam₂ ^ β * (β + 1)))

/-- Definitional expansion of `ssaltH1PaperBody`. -/
theorem ssaltH1PaperBody_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    ssaltH1PaperBody β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      1 / (ssaltScale a₀ a₁ x₁ ^ β * (β + 1)) -
        (1 / (ssaltScale a₀ a₁ x₁ ^ β * (β + 1))) *
          Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1)) *
          (1 / ssaltScale a₀ a₁ x₁ ^ β - 1 / ssaltScale a₀ a₁ x₂ ^ β) +
        Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
            ssaltScale a₀ a₁ x₂) * (β + 1)) *
          (1 - 1 / (ssaltScale a₀ a₁ x₂ ^ β * (β + 1))) := rfl

/-- Exact difference between `ssaltH1` and the body display `ssaltH1PaperBody`. -/
theorem ssaltH1_sub_ssaltH1PaperBody (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (hβ : β + 1 ≠ 0) :
    ssaltH1 β a₀ a₁ x₁ x₂ τ₁ τ₂ - ssaltH1PaperBody β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      -(1 / (β + 1)) * (1 - 1 / ssaltScale a₀ a₁ x₁ ^ β) *
        (1 / ssaltScale a₀ a₁ x₁ ^ β - 1 / ssaltScale a₀ a₁ x₂ ^ β) *
        Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1)) := by
  unfold ssaltH1 ssaltH1PaperBody; dsimp only
  have hpow₁ : ssaltScale a₀ a₁ x₁ ^ β ≠ 0 :=
    (Real.rpow_pos_of_pos (ssaltScale_pos a₀ a₁ x₁) β).ne'
  field_simp [hpow₁, hβ]; ring

/-- Counterexample witness on the Section 5 simulation design showing `ssaltH1PaperBody`
strictly disagrees with the true integral value `ssaltH1`. -/
theorem ssaltH1_paperBody_ne_integral :
    ssaltH1PaperBody 1 (7 / 2) (-1) 1 2 10 33 ≠
      (∫ t in (0 : ℝ)..10, expBranchPdf (ssaltScale (7 / 2) (-1) 1) t ^ ((1 : ℝ) + 1)) +
        (∫ t in (10 : ℝ)..33, expBranchPdf (ssaltScale (7 / 2) (-1) 2)
            (t + ceShift (ssaltScale (7 / 2) (-1) 1) (ssaltScale (7 / 2) (-1) 2) 10) ^
              ((1 : ℝ) + 1)) +
        ssaltSurvivalMass (ssaltScale (7 / 2) (-1) 1) (ssaltScale (7 / 2) (-1) 2) 10 33 ^
          ((1 : ℝ) + 1) := by
  rw [ssaltH1_eq_integral_add 1 (7 / 2) (-1) 1 2 10 33 (by norm_num)]
  intro heq
  have hsub : ssaltH1 1 (7 / 2) (-1) 1 2 10 33 - ssaltH1PaperBody 1 (7 / 2) (-1) 1 2 10 33 = 0 :=
    sub_eq_zero.mpr heq.symm
  rw [ssaltH1_sub_ssaltH1PaperBody 1 (7 / 2) (-1) 1 2 10 33 (by norm_num)] at hsub
  have hlam₁_gt : 1 < ssaltScale (7 / 2) (-1) 1 ^ (1 : ℝ) := by
    rw [Real.rpow_one, ssaltScale_def]; exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hlam₂_lt : ssaltScale (7 / 2) (-1) 2 ^ (1 : ℝ) < ssaltScale (7 / 2) (-1) 1 ^ (1 : ℝ) := by
    rw [Real.rpow_one, Real.rpow_one]
    exact ssaltScale_lt_ssaltScale_of_lt (by norm_num) (by norm_num)
  have h1 : 1 - 1 / ssaltScale (7 / 2) (-1) 1 ^ (1 : ℝ) ≠ 0 := by
    linarith [(div_lt_one (lt_trans zero_lt_one hlam₁_gt)).mpr hlam₁_gt]
  have h2 : 1 / ssaltScale (7 / 2) (-1) 1 ^ (1 : ℝ) -
      1 / ssaltScale (7 / 2) (-1) 2 ^ (1 : ℝ) ≠ 0 := by
    linarith [one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (ssaltScale_pos _ _ _) 1) hlam₂_lt]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) (Real.exp_ne_zero _) hsub

end Papers.arxiv_2506_04445

end
