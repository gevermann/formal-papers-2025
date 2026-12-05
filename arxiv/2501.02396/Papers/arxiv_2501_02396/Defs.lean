module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions for the Exponential Ornstein–Uhlenbeck Entropy-Minimal Martingale Measure

This module provides the foundational definitions and `@[simp]` / definitional API for the
formalization of Yuri Kabanov and Mikhail A. Sonin, *"On the entropy-minimal martingale measure in
the exponential Ornstein--Uhlenbeck stochastic volatility model"* (`arXiv:2501.02396v1`):

1. **Entropy function and convex density families** (`entropyPhi`, `entropyPsi`,
   `IsProbDensitySet`, `equivDensitySet`, `finiteEntropyDensitySet`, `minEntropyOverAll`,
   `minEntropyOverEquiv`, `entropyNormalCone`): the convex generator $\varphi(x) = x \ln x$
   (with $\varphi(0) = 0$, realized by `x * Real.log x`), its inverse derivative
   $\psi(y) = e^{y - 1}$, the strictly positive subset $\mathcal{Z}^e$, the finite-entropy subset
   $\mathcal{Z}_\varphi$, the infima $\widehat{J}^o$ and $J^o$, and the polar/normal cone
   $\mathcal{C}$.
2. **Martingale measures and relative entropy** (`relativeEntropy`,
   `IsAbsContMartingaleMeasure`, `IsEquivMartingaleMeasure`, `IsEntropyMinimalEMM`):
   continuous-time martingale measures $\mathcal{M}$ and equivalent martingale measures
   $\mathcal{M}^e$ on $[0, T]$, Kullback–Leibler relative entropy $I(Q, P)$, and the
   entropy-minimal equivalent martingale measure $Q^o$.
3. **Exponential Ornstein–Uhlenbeck model parameters and coefficients** (`ExpOUParams`,
   `ExpOUParams.barRho`, `expOUDrift`, `expOUVol`, `expOUMarketPriceOfRisk`,
   `expOUVolProcessDrift`, `expOUVolProcessVol`, `expOUValueFn`, `expOUMinimalEntropy`):
   model parameters $(\mu, \kappa, \theta, v, \rho, \sigma, \alpha, \beta)$, correlated Brownian
   coefficient $\bar{\rho} = \sqrt{1 - \rho^2}$, drift/volatility coefficients of $(S_t, V_t)$
   and $Y_t = \sigma e^{V_t}$, and the explicit solution $f(t)$ of the reduced Hobson ODE.

## Main declarations

* `Papers.«arxiv-2501.02396».entropyPhi`
* `Papers.«arxiv-2501.02396».entropyPsi`
* `Papers.«arxiv-2501.02396».IsProbDensitySet`
* `Papers.«arxiv-2501.02396».equivDensitySet`
* `Papers.«arxiv-2501.02396».finiteEntropyDensitySet`
* `Papers.«arxiv-2501.02396».minEntropyOverAll`
* `Papers.«arxiv-2501.02396».minEntropyOverEquiv`
* `Papers.«arxiv-2501.02396».entropyNormalCone`
* `Papers.«arxiv-2501.02396».relativeEntropy`
* `Papers.«arxiv-2501.02396».IsAbsContMartingaleMeasure`
* `Papers.«arxiv-2501.02396».IsEquivMartingaleMeasure`
* `Papers.«arxiv-2501.02396».IsEntropyMinimalEMM`
* `Papers.«arxiv-2501.02396».ExpOUParams`
* `Papers.«arxiv-2501.02396».expOUValueFn`
* `Papers.«arxiv-2501.02396».expOUMinimalEntropy`

## Source correspondence

* Section 2 (`\label{1}`, `\label{2}`, `\label{3}`) in `Sonin_03.01.2025.tex`:
  `ExpOUParams`, `ExpOUParams.barRho`, `expOUDrift`, `expOUVol`.
* Section 3 in `Sonin_03.01.2025.tex`: `relativeEntropy`, `IsAbsContMartingaleMeasure`,
  `IsEquivMartingaleMeasure`, `IsEntropyMinimalEMM`.
* Section 4 in `Sonin_03.01.2025.tex`: `entropyPhi`, `entropyPsi`, `IsProbDensitySet`,
  `equivDensitySet`, `finiteEntropyDensitySet`, `minEntropyOverAll`, `minEntropyOverEquiv`,
  `entropyNormalCone`.
* Section 7 (`\label{PDE1}`) in `Sonin_03.01.2025.tex`: `expOUMarketPriceOfRisk`,
  `expOUVolProcessDrift`, `expOUVolProcessVol`, `expOUValueFn`, `expOUMinimalEntropy`.

## Formalization Notes

* In Section 2 (Eq. `(2.3)`, line 237 of `Sonin_03.01.2025.tex`), the drift parameter is printed
  as $k$ in $(\mu + kt)e^{V_t}$ while line 239 and Section 7 denote the same parameter by
  $\kappa$; `ExpOUParams.κ` unifies both.
* In Section 7 (line 478 of `Sonin_03.01.2025.tex`), the antiderivative solving
  $\dot{f}(t) + \frac{1}{2}\lambda(t)^2 = 0$, $f(T) = 0$ is printed as
  $\frac{(\mu + \kappa(T-t))^3 - \mu^3}{6\sigma^2\kappa}$, whose derivative in $t$ is
  $-\frac{(\mu + \kappa(T-t))^2}{2\sigma^2}$ rather than $-\frac{(\mu + \kappa t)^2}{2\sigma^2}$
  and which divides by $\kappa$ when $\kappa = 0$. `expOUValueFn` defines
  $f(t) = \int_t^T \frac{(\mu + \kappa s)^2}{2\sigma^2}\,ds$, which equals
  $\frac{(\mu + \kappa T)^3 - (\mu + \kappa t)^3}{6\sigma^2\kappa}$ for $\kappa \ne 0$ and
  $\frac{\mu^2(T - t)}{2\sigma^2}$ for $\kappa = 0$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2501_02396

/-! ### 1. Entropy Generator and Convex Density Families (Section 4) -/

/-- The relative-entropy integrand $\varphi(x) = x \ln x$ for $x > 0$ with $\varphi(0) = 0$.
Because `Real.log 0 = 0` in Mathlib, `x * Real.log x` agrees with the piecewise definition at
`0`. -/
noncomputable def entropyPhi (x : ℝ) : ℝ :=
  x * Real.log x

/-- Definitional unfolding of `entropyPhi`. -/
theorem entropyPhi_def : entropyPhi = fun x : ℝ ↦ x * Real.log x := rfl

/-- Pointwise evaluation of `entropyPhi`. -/
@[simp, grind =]
theorem entropyPhi_apply (x : ℝ) : entropyPhi x = x * Real.log x := rfl

/-- At `x = 0`, `entropyPhi 0 = 0`. -/
theorem entropyPhi_zero : entropyPhi 0 = 0 := by simp [entropyPhi_apply]

/-- At `x = 1`, `entropyPhi 1 = 0`. -/
theorem entropyPhi_one : entropyPhi 1 = 0 := by simp [entropyPhi_apply]

/-- The inverse of $\varphi'(x) = \ln x + 1$, given by $\psi(y) = \exp(y - 1)$. -/
noncomputable def entropyPsi (y : ℝ) : ℝ :=
  Real.exp (y - 1)

/-- Definitional unfolding of `entropyPsi`. -/
theorem entropyPsi_def : entropyPsi = fun y : ℝ ↦ Real.exp (y - 1) := rfl

/-- Pointwise evaluation of `entropyPsi`. -/
@[simp, grind =]
theorem entropyPsi_apply (y : ℝ) : entropyPsi y = Real.exp (y - 1) := rfl

/-- A set $\mathcal{Z}$ of random variables on $(\Omega, \mathcal{F}, P)$ is a valid probability
density set if it is nonempty, convex, and every $Z \in \mathcal{Z}$ is `P`-a.e. strongly
measurable, `P`-a.e. nonnegative, and integrates to `1` under `P`. -/
def IsProbDensitySet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Zset : Set (Ω → ℝ)) : Prop :=
  Zset.Nonempty ∧ Convex ℝ Zset ∧
    ∀ Z ∈ Zset, AEStronglyMeasurable Z P ∧ (∀ᵐ ω ∂P, 0 ≤ Z ω) ∧ ∫ ω, Z ω ∂P = 1

@[simp, grind =]
theorem isProbDensitySet_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zset : Set (Ω → ℝ)} :
    IsProbDensitySet P Zset ↔
      Zset.Nonempty ∧ Convex ℝ Zset ∧
        ∀ Z ∈ Zset, AEStronglyMeasurable Z P ∧ (∀ᵐ ω ∂P, 0 ≤ Z ω) ∧ ∫ ω, Z ω ∂P = 1 :=
  Iff.rfl

/-- The subset $\mathcal{Z}^e = \{Z \in \mathcal{Z} : Z > 0 \text{ a.s.}\}$ of strictly positive
densities (corresponding to equivalent probability measures). -/
def equivDensitySet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Zset : Set (Ω → ℝ)) :
    Set (Ω → ℝ) :=
  {Z ∈ Zset | ∀ᵐ ω ∂P, 0 < Z ω}

@[simp, grind =]
theorem mem_equivDensitySet_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zset : Set (Ω → ℝ)} {Z : Ω → ℝ} :
    Z ∈ equivDensitySet P Zset ↔ Z ∈ Zset ∧ ∀ᵐ ω ∂P, 0 < Z ω :=
  Iff.rfl

/-- The finite-entropy subset $\mathcal{Z}_\varphi = \{Z \in \mathcal{Z} : \mathbb{E}[\varphi(Z)]
< \infty\}$ of integrable-entropy densities. -/
def finiteEntropyDensitySet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Zset : Set (Ω → ℝ)) : Set (Ω → ℝ) :=
  {Z ∈ Zset | Integrable (fun ω ↦ entropyPhi (Z ω)) P}

@[simp, grind =]
theorem mem_finiteEntropyDensitySet_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zset : Set (Ω → ℝ)} {Z : Ω → ℝ} :
    Z ∈ finiteEntropyDensitySet P Zset ↔ Z ∈ Zset ∧ Integrable (fun ω ↦ entropyPhi (Z ω)) P :=
  Iff.rfl

/-- The infimum $\widehat{J}^o := \inf_{Z \in \mathcal{Z}_\varphi} \mathbb{E}[\varphi(Z)]$ of
expected entropy over all finite-entropy densities in $\mathcal{Z}$. -/
noncomputable def minEntropyOverAll {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Zset : Set (Ω → ℝ)) : ℝ :=
  sInf ((fun Z ↦ ∫ ω, entropyPhi (Z ω) ∂P) '' finiteEntropyDensitySet P Zset)

/-- The infimum $J^o := \inf_{Z \in \mathcal{Z}^e \cap \mathcal{Z}_\varphi}
\mathbb{E}[\varphi(Z)]$ of expected entropy over strictly positive finite-entropy densities. -/
noncomputable def minEntropyOverEquiv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Zset : Set (Ω → ℝ)) : ℝ :=
  sInf ((fun Z ↦ ∫ ω, entropyPhi (Z ω) ∂P) ''
    (equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset))

/-- The polar/normal cone $\mathcal{C} := \{\eta : \forall Z \in \mathcal{Z}_\varphi,\,
\mathbb{E}[|\eta| Z] < \infty \text{ and } \mathbb{E}[\eta Z] \le 0\}$ of $\mathcal{Z}_\varphi$. -/
def entropyNormalCone {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Zset : Set (Ω → ℝ)) :
    Set (Ω → ℝ) :=
  {η | ∀ Z ∈ finiteEntropyDensitySet P Zset,
    Integrable (fun ω ↦ η ω * Z ω) P ∧ ∫ ω, η ω * Z ω ∂P ≤ 0}

@[simp, grind =]
theorem mem_entropyNormalCone_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zset : Set (Ω → ℝ)} {η : Ω → ℝ} :
    η ∈ entropyNormalCone P Zset ↔
      ∀ Z ∈ finiteEntropyDensitySet P Zset,
        Integrable (fun ω ↦ η ω * Z ω) P ∧ ∫ ω, η ω * Z ω ∂P ≤ 0 :=
  Iff.rfl

/-! ### 2. Martingale Measures and Relative Entropy (Section 3) -/

/-- Relative entropy $I(Q, P)$ realized via Mathlib's Kullback–Leibler divergence
`(InformationTheory.klDiv Q P).toReal`. -/
noncomputable def relativeEntropy {Ω : Type*} [MeasurableSpace Ω] (Q P : Measure Ω) : ℝ :=
  (InformationTheory.klDiv Q P).toReal

/-- Definitional unfolding of `relativeEntropy`. -/
theorem relativeEntropy_def {Ω : Type*} [MeasurableSpace Ω] (Q P : Measure Ω) :
    relativeEntropy Q P = (InformationTheory.klDiv Q P).toReal := rfl

/-- The set $\mathcal{M}$ of absolutely continuous martingale measures on $[0, T]$: probability
measures $Q \ll P$ under which each clamped process $t \mapsto X_{t \wedge T}$ ($X \in \mathcal{X}$)
is an $(\mathcal{F}, Q)$-martingale. -/
def IsAbsContMartingaleMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (𝒳 : Set (ℝ≥0 → Ω → ℝ))
    (Q : Measure Ω) : Prop :=
  IsProbabilityMeasure Q ∧ Q ≪ P ∧
    ∀ X ∈ 𝒳, Martingale (fun t ω ↦ X (min t T) ω) ℱ Q

@[simp, grind =]
theorem isAbsContMartingaleMeasure_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {𝒳 : Set (ℝ≥0 → Ω → ℝ)}
    {Q : Measure Ω} :
    IsAbsContMartingaleMeasure ℱ P T 𝒳 Q ↔
      IsProbabilityMeasure Q ∧ Q ≪ P ∧
        ∀ X ∈ 𝒳, Martingale (fun t ω ↦ X (min t T) ω) ℱ Q :=
  Iff.rfl

/-- The set $\mathcal{M}^e$ of equivalent martingale measures on $[0, T]$: measures
$Q \in \mathcal{M}$ such that $P \ll Q$ as well. -/
def IsEquivMartingaleMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (𝒳 : Set (ℝ≥0 → Ω → ℝ))
    (Q : Measure Ω) : Prop :=
  IsAbsContMartingaleMeasure ℱ P T 𝒳 Q ∧ P ≪ Q

@[simp, grind =]
theorem isEquivMartingaleMeasure_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {𝒳 : Set (ℝ≥0 → Ω → ℝ)}
    {Q : Measure Ω} :
    IsEquivMartingaleMeasure ℱ P T 𝒳 Q ↔
      IsAbsContMartingaleMeasure ℱ P T 𝒳 Q ∧ P ≪ Q :=
  Iff.rfl

/-- An equivalent martingale measure $Q^o \in \mathcal{M}^e$ is entropy-minimal if
$I(Q^o, P) < \infty$ and $D_{\mathrm{KL}}(Q^o \| P) \le D_{\mathrm{KL}}(Q \| P)$ for every
equivalent martingale measure $Q \in \mathcal{M}^e$. -/
def IsEntropyMinimalEMM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (𝒳 : Set (ℝ≥0 → Ω → ℝ))
    (Q₀ : Measure Ω) : Prop :=
  IsEquivMartingaleMeasure ℱ P T 𝒳 Q₀ ∧
    InformationTheory.klDiv Q₀ P ≠ ⊤ ∧
    ∀ Q, IsEquivMartingaleMeasure ℱ P T 𝒳 Q →
      InformationTheory.klDiv Q₀ P ≤ InformationTheory.klDiv Q P

@[simp, grind =]
theorem isEntropyMinimalEMM_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {𝒳 : Set (ℝ≥0 → Ω → ℝ)}
    {Q₀ : Measure Ω} :
    IsEntropyMinimalEMM ℱ P T 𝒳 Q₀ ↔
      IsEquivMartingaleMeasure ℱ P T 𝒳 Q₀ ∧
        InformationTheory.klDiv Q₀ P ≠ ⊤ ∧
        ∀ Q, IsEquivMartingaleMeasure ℱ P T 𝒳 Q →
          InformationTheory.klDiv Q₀ P ≤ InformationTheory.klDiv Q P :=
  Iff.rfl

/-! ### 3. Exponential Ornstein–Uhlenbeck Model Parameters and Coefficients (Sections 2 & 7) -/

/-- Parameter bundle for the exponential Ornstein–Uhlenbeck stochastic volatility model:
$$dS_t = S_t(\mu + \kappa t)e^{V_t}\,dt + S_t \sigma e^{V_t}\,dB_t, \qquad
  dV_t = (\theta - \alpha V_t)\,dt + \beta\,dW_t, \quad V_0 = v,$$
with $\mu, \kappa, \theta, v \in \mathbb{R}$, $\sigma, \alpha, \beta > 0$, and correlation
$\rho \in [-1, 1]$. -/
@[ext]
structure ExpOUParams where
  /-- Constant drift parameter $\mu \in \mathbb{R}$ of the asset return. -/
  μ : ℝ
  /-- Linear time-slope parameter $\kappa \in \mathbb{R}$ of the asset drift. -/
  κ : ℝ
  /-- Long-run mean-reversion level parameter $\theta \in \mathbb{R}$ of $V_t$. -/
  θ : ℝ
  /-- Initial log-volatility $v = V_0 \in \mathbb{R}$. -/
  v : ℝ
  /-- Correlation parameter $\rho \in [-1, 1]$ between $B$ and $W$. -/
  ρ : ℝ
  /-- Volatility scale parameter $\sigma > 0$. -/
  σ : ℝ
  /-- Mean-reversion speed parameter $\alpha > 0$. -/
  α : ℝ
  /-- Volatility-of-volatility parameter $\beta > 0$. -/
  β : ℝ
  /-- Positivity of $\sigma$. -/
  hσ : 0 < σ
  /-- Positivity of $\alpha$. -/
  hα : 0 < α
  /-- Positivity of $\beta$. -/
  hβ : 0 < β
  /-- Correlation bound $\rho \in [-1, 1]$. -/
  hρ : ρ ∈ Icc (-1) 1

namespace ExpOUParams

/-- The complementary correlation coefficient $\bar{\rho} := \sqrt{1 - \rho^2}$. -/
noncomputable def barRho (p : ExpOUParams) : ℝ :=
  Real.sqrt (1 - p.ρ ^ 2)

/-- Definitional unfolding of `ExpOUParams.barRho`. -/
theorem barRho_def (p : ExpOUParams) : p.barRho = Real.sqrt (1 - p.ρ ^ 2) := rfl

/-- Nonnegativity of `1 - p.ρ ^ 2` for $\rho \in [-1, 1]$. -/
theorem one_sub_sq_rho_nonneg (p : ExpOUParams) : 0 ≤ 1 - p.ρ ^ 2 := by
  have h1 : p.ρ ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    exact p.hρ
  linarith

/-- Nonnegativity of $\bar{\rho} = \sqrt{1 - \rho^2}$. -/
theorem barRho_nonneg (p : ExpOUParams) : 0 ≤ p.barRho :=
  Real.sqrt_nonneg _

/-- Fundamental correlation identity $\rho^2 + \bar{\rho}^2 = 1$. -/
@[simp]
theorem sq_rho_add_sq_barRho (p : ExpOUParams) : p.ρ ^ 2 + p.barRho ^ 2 = 1 := by
  rw [barRho_def, Real.sq_sqrt p.one_sub_sq_rho_nonneg]
  ring

/-- Non-vanishing of $\sigma$. -/
theorem sigma_ne_zero (p : ExpOUParams) : p.σ ≠ 0 := p.hσ.ne'

/-- Non-vanishing of $\alpha$. -/
theorem alpha_ne_zero (p : ExpOUParams) : p.α ≠ 0 := p.hα.ne'

/-- Non-vanishing of $\beta$. -/
theorem beta_ne_zero (p : ExpOUParams) : p.β ≠ 0 := p.hβ.ne'

end ExpOUParams

/-- Drift coefficient $\mu(t, y) = (\mu + \kappa t) e^y$ of the exponential OU model. -/
noncomputable def expOUDrift (p : ExpOUParams) (t y : ℝ) : ℝ :=
  (p.μ + p.κ * t) * Real.exp y

@[simp, grind =]
theorem expOUDrift_apply (p : ExpOUParams) (t y : ℝ) :
    expOUDrift p t y = (p.μ + p.κ * t) * Real.exp y := rfl

/-- Volatility coefficient $\sigma(y) = \sigma e^y$ of the exponential OU model. -/
noncomputable def expOUVol (p : ExpOUParams) (y : ℝ) : ℝ :=
  p.σ * Real.exp y

@[simp, grind =]
theorem expOUVol_apply (p : ExpOUParams) (y : ℝ) :
    expOUVol p y = p.σ * Real.exp y := rfl

/-- Market price of risk $\lambda(t) = \frac{\mu + \kappa t}{\sigma} = \frac{\mu(t, v)}{\sigma(v)}$
in the exponential OU model. -/
noncomputable def expOUMarketPriceOfRisk (p : ExpOUParams) (t : ℝ) : ℝ :=
  (p.μ + p.κ * t) / p.σ

@[simp, grind =]
theorem expOUMarketPriceOfRisk_apply (p : ExpOUParams) (t : ℝ) :
    expOUMarketPriceOfRisk p t = (p.μ + p.κ * t) / p.σ := rfl

/-- Drift coefficient $\alpha(y) = y\bigl(\theta + \frac{1}{2}\beta^2 + \alpha \ln \sigma -
\alpha \ln y\bigr)$ of the stochastic volatility process $Y_t = \sigma e^{V_t}$. -/
noncomputable def expOUVolProcessDrift (p : ExpOUParams) (y : ℝ) : ℝ :=
  y * (p.θ + (1 / 2 : ℝ) * p.β ^ 2 + p.α * Real.log p.σ - p.α * Real.log y)

@[simp, grind =]
theorem expOUVolProcessDrift_apply (p : ExpOUParams) (y : ℝ) :
    expOUVolProcessDrift p y =
      y * (p.θ + (1 / 2 : ℝ) * p.β ^ 2 + p.α * Real.log p.σ - p.α * Real.log y) := rfl

/-- Diffusion coefficient $\beta(y) = \beta y$ of the stochastic volatility process
$Y_t = \sigma e^{V_t}$. -/
noncomputable def expOUVolProcessVol (p : ExpOUParams) (y : ℝ) : ℝ :=
  p.β * y

@[simp, grind =]
theorem expOUVolProcessVol_apply (p : ExpOUParams) (y : ℝ) :
    expOUVolProcessVol p y = p.β * y := rfl

/-- Explicit solution $f(t) = \int_t^T \frac{1}{2}\lambda(s)^2\,ds$ of the terminal value ODE
$\dot{f}(t) + \frac{1}{2}\lambda(t)^2 = 0$, $f(T) = 0$. -/
noncomputable def expOUValueFn (p : ExpOUParams) (T t : ℝ) : ℝ :=
  ∫ s in t..T, (1 / 2 : ℝ) * expOUMarketPriceOfRisk p s ^ 2

/-- Definitional unfolding of `expOUValueFn`. -/
theorem expOUValueFn_def (p : ExpOUParams) (T t : ℝ) :
    expOUValueFn p T t = ∫ s in t..T, (1 / 2 : ℝ) * expOUMarketPriceOfRisk p s ^ 2 := rfl

/-- At terminal time $t = T$, `expOUValueFn p T T = 0`. -/
@[simp]
theorem expOUValueFn_self (p : ExpOUParams) (T : ℝ) :
    expOUValueFn p T T = 0 := by
  simp [expOUValueFn]

/-- Time derivative $\dot{f}(t) = -\frac{1}{2}\lambda(t)^2$ of `expOUValueFn p T`. -/
theorem hasDerivAt_expOUValueFn (p : ExpOUParams) (T t : ℝ) :
    HasDerivAt (expOUValueFn p T) (-((1 / 2 : ℝ) * expOUMarketPriceOfRisk p t ^ 2)) t := by
  have hcont : Continuous (fun s : ℝ ↦ (1 / 2 : ℝ) * expOUMarketPriceOfRisk p s ^ 2) := by
    unfold expOUMarketPriceOfRisk
    fun_prop
  have h := intervalIntegral.integral_hasDerivAt_left (a := t) (b := T)
    (hcont.intervalIntegrable t T) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  exact h

/-- Closed-form polynomial evaluation of `expOUValueFn p T t` when $\kappa \ne 0$:
$$f(t) = \frac{(\mu + \kappa T)^3 - (\mu + \kappa t)^3}{6 \sigma^2 \kappa}.$$ -/
theorem expOUValueFn_eq_of_kappa_ne_zero (p : ExpOUParams) (hκ : p.κ ≠ 0) (T t : ℝ) :
    expOUValueFn p T t =
      ((p.μ + p.κ * T) ^ 3 - (p.μ + p.κ * t) ^ 3) / (6 * p.σ ^ 2 * p.κ) := by
  let F : ℝ → ℝ := fun s ↦ (p.μ + p.κ * s) ^ 3 / (6 * p.σ ^ 2 * p.κ)
  have hF : ∀ s ∈ uIcc t T,
      HasDerivAt F ((1 / 2 : ℝ) * expOUMarketPriceOfRisk p s ^ 2) s := fun s _ ↦ by
    have hinner : HasDerivAt (fun x : ℝ ↦ p.μ + p.κ * x) p.κ s := by
      simpa using (hasDerivAt_id s |>.const_mul p.κ).const_add p.μ
    have hpow := (hinner.pow 3).div_const (6 * p.σ ^ 2 * p.κ)
    refine hpow.congr_deriv ?_
    dsimp [expOUMarketPriceOfRisk]
    have hσ : p.σ ≠ 0 := p.sigma_ne_zero
    field_simp
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * expOUMarketPriceOfRisk p s ^ 2)
      volume t T := by
    apply Continuous.intervalIntegrable
    unfold expOUMarketPriceOfRisk
    fun_prop
  rw [expOUValueFn, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp [F]
  ring

/-- Closed-form evaluation of `expOUValueFn p T t` when $\kappa = 0$:
$$f(t) = \frac{\mu^2 (T - t)}{2 \sigma^2}.$$ -/
theorem expOUValueFn_eq_of_kappa_eq_zero (p : ExpOUParams) (hκ : p.κ = 0) (T t : ℝ) :
    expOUValueFn p T t = p.μ ^ 2 * (T - t) / (2 * p.σ ^ 2) := by
  have heq : (fun s : ℝ ↦ (1 / 2 : ℝ) * expOUMarketPriceOfRisk p s ^ 2) =
      fun _ ↦ (1 / 2 : ℝ) * (p.μ / p.σ) ^ 2 := by
    ext s; simp [expOUMarketPriceOfRisk, hκ]
  rw [expOUValueFn, heq, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The minimal relative entropy $J^o = f(0) = \int_0^T \frac{(\mu + \kappa s)^2}{2\sigma^2}\,ds$
for the exponential Ornstein–Uhlenbeck model on $[0, T]$. -/
noncomputable def expOUMinimalEntropy (p : ExpOUParams) (T : ℝ) : ℝ :=
  expOUValueFn p T 0

theorem expOUMinimalEntropy_def (p : ExpOUParams) (T : ℝ) :
    expOUMinimalEntropy p T = expOUValueFn p T 0 := rfl

/-- Closed-form minimal entropy when $\kappa \ne 0$:
$J^o = \frac{(\mu + \kappa T)^3 - \mu^3}{6\sigma^2\kappa}$. -/
theorem expOUMinimalEntropy_eq_of_kappa_ne_zero (p : ExpOUParams) (hκ : p.κ ≠ 0) (T : ℝ) :
    expOUMinimalEntropy p T = ((p.μ + p.κ * T) ^ 3 - p.μ ^ 3) / (6 * p.σ ^ 2 * p.κ) := by
  rw [expOUMinimalEntropy_def, expOUValueFn_eq_of_kappa_ne_zero p hκ T 0]
  ring

/-- Closed-form minimal entropy when $\kappa = 0$:
$J^o = \frac{\mu^2 T}{2\sigma^2}$. -/
theorem expOUMinimalEntropy_eq_of_kappa_eq_zero (p : ExpOUParams) (hκ : p.κ = 0) (T : ℝ) :
    expOUMinimalEntropy p T = p.μ ^ 2 * T / (2 * p.σ ^ 2) := by
  rw [expOUMinimalEntropy_def, expOUValueFn_eq_of_kappa_eq_zero p hκ T 0]
  ring

end Papers.arxiv_2501_02396

end
