module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bracale, Moulinath Banerjee, Cong
   Shi, Yuekai Sun, "Online Price Competition under Generalized Linear Demands",
   arXiv:2511.10718 (v1), https://arxiv.org/abs/2511.10718. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Statistics.ExponentialFamily.Basic
public import PaperLib.Statistics.Sequential.EllipticalPotential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Problem Setting, Model Assumptions, and PML-GLUCB Algorithm Definitions

This module formalizes the problem formulation, structural assumptions, game-theoretic objects,
and the Penalized Maximum Likelihood Generalized Linear Upper Confidence Bound (`PML-GLUCB`)
algorithm of Bracale, Banerjee, Shi, and Sun (`arXiv:2511.10718v1`):

1. **Price and parameter spaces**: individual price intervals
   $\mathcal{P}_i = [\underline{p}_i, \bar{p}_i]$ with $0 \le \underline{p}_i < \bar{p}_i$, joint
   price box $\mathcal{P} = \prod_i \mathcal{P}_i$, Euclidean norm bound
   $B_p = (\sum_i \bar{p}_i^2)^{1/2}$, admissible parameter sets $\Theta_i \subset \mathbb{R}^N$
   with $\ell^2$ bound $B_{\theta_i}$ (Assumption 2.3), and single-index
   domain $\mathcal{U}_i = [u_i^{\min}, u_i^{\max}]$.
2. **Smoothness and canonical exponential family**: $C^2$ link function $\mu_i = b_i'$ satisfying
   $0 \le \mu_i(u) \le B_i$, $\mu_i'(u) \ge c_{\mu_i}$, and $|\mu_i''(u)| \le B_i''$ on
   $\mathcal{U}_i$ together with $0 \le \mu_i'(u) \le L_{\mu_i}$ on $\mathbb{R}$ (Assumption
   2.4), canonical exponential family conditional densities, and demand noise $\eta_i^{(t)} =
   y_i^{(t)} - \mu_i(\langle
   \boldsymbol{\theta}_{i,0}, \mathbf{p}^{(t)} \rangle)$.
3. **Revenue, best responses, Nash equilibrium, and regret**: per-round expected revenue
   $\mathrm{rev}_i(p_i \mid \mathbf{p}_{-i}) = p_i \mu_i(\langle \boldsymbol{\theta}_{i,0},
   (p_i, \mathbf{p}_{-i}) \rangle)$, constrained best-response maps $\Gamma_i$ and joint operator
   $\boldsymbol{\Gamma}$ via `GameTheory.IsBestResponseOn`, constrained Nash equilibrium via
   `GameTheory.IsNashEquilibriumOn`, uniform strong concavity and contraction
   assumptions (Assumption 2.7), and dynamic benchmark regret
   $\mathrm{Reg}_i(T)$.
4. **PML-GLUCB algorithm (Algorithm 1)**: design matrices $V_i^{(t)}$,
   surrogate maps $g_i^{(t-1)}$, penalized MLE $\widehat{\boldsymbol{\theta}}_i^{(t)}$, projected
   estimator $\widetilde{\boldsymbol{\theta}}_i^{(t)}$, plug-in revenue
   $\widehat{\mathrm{rev}}_i^{(t)}$, confidence widths $\sigma_i^{(s)}$ and $\rho_i^{(s)}$ (both
   the variance-proxy-scaled radius $\widetilde{c}_i^{(s)}(\delta)$ and the unscaled formula
   $c_i^{(s)}(\delta)$), UCB index $\mathrm{UCB}_i^{(t)}$, and optimistic best-response play
   $p_i^{(t)} = \widehat{\Gamma}_i^{(t)}(\mathbf{p}_{-i}^{(t-1)})$.

## Main declarations

- `Papers.arxiv_2511_10718.toEucl`, `Papers.arxiv_2511_10718.euclNorm`,
  `Papers.arxiv_2511_10718.innerVec`, `Papers.arxiv_2511_10718.invMatNorm`,
  `Papers.arxiv_2511_10718.matNorm`.
- `Papers.arxiv_2511_10718.priceSet`, `Papers.arxiv_2511_10718.jointPriceSet`,
  `Papers.arxiv_2511_10718.priceNormBound`, `Papers.arxiv_2511_10718.BoundedParamSpace`,
  `Papers.arxiv_2511_10718.indexMin`, `Papers.arxiv_2511_10718.indexMax`,
  `Papers.arxiv_2511_10718.indexInterval`.
- `Papers.arxiv_2511_10718.SmoothLink`, `Papers.arxiv_2511_10718.CanonicalExpFamilyModel`,
  `Papers.arxiv_2511_10718.demandNoise`.
- `Papers.arxiv_2511_10718.expectedRevenue`, `Papers.arxiv_2511_10718.unilateralRevenue`,
  `Papers.arxiv_2511_10718.IsBestResponseMap`, `Papers.arxiv_2511_10718.jointBestResponse`,
  `Papers.arxiv_2511_10718.StrongConcaveContractionGame`,
  `Papers.arxiv_2511_10718.instRegret`, `Papers.arxiv_2511_10718.cumulativeRegret`.
- `Papers.arxiv_2511_10718.designMatrix`, `Papers.arxiv_2511_10718.surrogateMap`,
  `Papers.arxiv_2511_10718.IsPenalizedMLE`, `Papers.arxiv_2511_10718.IsProjectedEstimator`,
  `Papers.arxiv_2511_10718.pluginRevenue`, `Papers.arxiv_2511_10718.confRadiusScaled`,
  `Papers.arxiv_2511_10718.confRadiusLiteral`, `Papers.arxiv_2511_10718.rhoScaled`,
  `Papers.arxiv_2511_10718.rhoLiteral`, `Papers.arxiv_2511_10718.ucbBonusScaled`,
  `Papers.arxiv_2511_10718.ucbBonusLiteral`, `Papers.arxiv_2511_10718.ucbIndexScaled`,
  `Papers.arxiv_2511_10718.ucbIndexLiteral`, `Papers.arxiv_2511_10718.IsPMLGLUCBTrajectory`.

## Source correspondence

- `main.tex` (`arXiv:2511.10718v1`):
  - Section 2, eqs. `\eqref{eq:SIM}`, `\eqref{eq:expon_model}`,
    `\eqref{eq:R}`, `\eqref{eq:NASH}`.
  - Assumption 2.3: `BoundedParamSpace`.
  - Assumption 2.4: `SmoothLink`.
  - Assumption 2.7: `StrongConcaveContractionGame`.
  - Section 3, eqs. `\eqref{eq_MLE_SW}`, `\eqref{eq_Design_matrix_SW}`,
    `\eqref{eq:theta_tilde_SW}`, `\eqref{def:UCB_conditioned}`, `\eqref{def:UCB}`,
    Algorithm 1: `designMatrix`, `surrogateMap`, `IsPenalizedMLE`,
    `IsProjectedEstimator`, `pluginRevenue`, `confRadiusScaled`, `ucbIndexScaled`,
    `IsPMLGLUCBTrajectory`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for the variance-proxy scaling note on
`confRadiusLiteral` (`c_i^{(s)}(\delta)`) when $0 < L_{\mu_i} < 1$.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2511_10718

/-! ### 1. Euclidean vectors and weighted matrix norms -/

section EuclideanHelpers

variable {N : ℕ}

/-- Embed a coordinate vector `v : Fin N → ℝ` into `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def toEucl (v : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm v

/-- Unfolding formula for `toEucl`. -/
lemma toEucl_def (v : Fin N → ℝ) :
    toEucl v = (EuclideanSpace.equiv (Fin N) ℝ).symm v := by
  rfl

/-- Coordinate evaluation of `toEucl v`. -/
@[simp, grind =]
lemma toEucl_apply (v : Fin N → ℝ) (i : Fin N) : (toEucl v).ofLp i = v i := by
  rfl

/-- Euclidean $\ell^2$ norm $\lVert v \rVert_2$ on `Fin N → ℝ`. -/
noncomputable def euclNorm (v : Fin N → ℝ) : ℝ :=
  ‖toEucl v‖

/-- Unfolding formula for `euclNorm`. -/
lemma euclNorm_def (v : Fin N → ℝ) : euclNorm v = ‖toEucl v‖ := by
  rfl

/-- Euclidean inner product $\langle u, v \rangle = \sum_i u_i v_i$ on `Fin N → ℝ`. -/
def innerVec (u v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, u i * v i

/-- Unfolding formula for `innerVec`. -/
lemma innerVec_def (u v : Fin N → ℝ) : innerVec u v = ∑ i : Fin N, u i * v i := by
  rfl

/-- Matrix-induced norm $\lVert v \rVert_{V^{-1}} = \sqrt{v^\top V^{-1} v}$ for a symmetric
positive definite matrix `V : Matrix (Fin N) (Fin N) ℝ`. -/
noncomputable def invMatNorm (V : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ (V⁻¹.mulVec v))

/-- Unfolding formula for `invMatNorm`. -/
lemma invMatNorm_def (V : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    invMatNorm V v = Real.sqrt (v ⬝ᵥ (V⁻¹.mulVec v)) := by
  rfl

/-- Weighted matrix norm $\lVert v \rVert_M = \sqrt{v^\top M v}$ for any matrix `M`. -/
noncomputable def matNorm (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ (M.mulVec v))

/-- Unfolding formula for `matNorm`. -/
lemma matNorm_def (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    matNorm M v = Real.sqrt (v ⬝ᵥ (M.mulVec v)) := by
  rfl

end EuclideanHelpers

/-! ### 2. Price intervals, parameter spaces, and link smoothness -/

section ProblemSetting

variable {N : ℕ}

/-- Individual feasible price interval $\mathcal{P}_i = [\underline{p}_i, \bar{p}_i]$. -/
def priceSet (pMin pMax : Fin N → ℝ) (i : Fin N) : Set ℝ :=
  Set.Icc (pMin i) (pMax i)

/-- Unfolding formula for `priceSet`. -/
lemma priceSet_def (pMin pMax : Fin N → ℝ) (i : Fin N) :
    priceSet pMin pMax i = Set.Icc (pMin i) (pMax i) := by
  rfl

/-- Membership characterization for `priceSet`. -/
@[simp, grind =]
lemma mem_priceSet_iff {pMin pMax : Fin N → ℝ} {i : Fin N} {x : ℝ} :
    x ∈ priceSet pMin pMax i ↔ pMin i ≤ x ∧ x ≤ pMax i :=
  Set.mem_Icc

/-- Joint price box $\mathcal{P} = \prod_{i \in [N]} \mathcal{P}_i$. -/
def jointPriceSet (pMin pMax : Fin N → ℝ) : Set (Fin N → ℝ) :=
  Set.pi Set.univ (priceSet pMin pMax)

/-- Unfolding formula for `jointPriceSet`. -/
lemma jointPriceSet_def (pMin pMax : Fin N → ℝ) :
    jointPriceSet pMin pMax = Set.pi Set.univ (priceSet pMin pMax) := by
  rfl

/-- Membership characterization for `jointPriceSet`. -/
@[simp, grind =]
lemma mem_jointPriceSet_iff {pMin pMax : Fin N → ℝ} {p : Fin N → ℝ} :
    p ∈ jointPriceSet pMin pMax ↔ ∀ i : Fin N, p i ∈ priceSet pMin pMax i := by
  simp [jointPriceSet_def]

/-- Global Euclidean price bound $B_p = (\sum_{i \in [N]} \bar{p}_i^2)^{1/2}$. -/
noncomputable def priceNormBound (pMax : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, pMax i ^ 2)

/-- Unfolding formula for `priceNormBound`. -/
lemma priceNormBound_def (pMax : Fin N → ℝ) :
    priceNormBound pMax = Real.sqrt (∑ i : Fin N, pMax i ^ 2) := by
  rfl

/-- Assumption 2.3: bounded, compact, convex parameter space
$\Theta_i \subset \mathbb{R}^N$ containing the true parameter $\boldsymbol{\theta}_{i,0}$ with
own-price sensitivity $-\boldsymbol{\theta}_{i,0,i} \in [\underline{\beta}_i, \bar{\beta}_i]$
($0 < \underline{\beta}_i \le \bar{\beta}_i$) and $\ell^2$ radius bound $B_{\theta_i} > 0$. -/
structure BoundedParamSpace (N : ℕ) where
  /-- Lower bound $\underline{\beta}_i > 0$ on seller $i$'s own-price sensitivity. -/
  betaMin : Fin N → ℝ
  /-- Upper bound $\bar{\beta}_i \ge \underline{\beta}_i$ on own-price sensitivity. -/
  betaMax : Fin N → ℝ
  /-- Admissible compact convex parameter set $\Theta_i \subset \mathbb{R}^N$. -/
  thetaSet : Fin N → Set (Fin N → ℝ)
  /-- True unknown parameter vector $\boldsymbol{\theta}_{i,0} \in \Theta_i$. -/
  thetaTrue : Fin N → (Fin N → ℝ)
  /-- Euclidean norm upper bound $B_{\theta_i} > 0$ on $\Theta_i$. -/
  thetaBound : Fin N → ℝ
  /-- Positivity of $\underline{\beta}_i$. -/
  betaMin_pos : ∀ i, 0 < betaMin i
  /-- Ordering $\underline{\beta}_i \le \bar{\beta}_i$. -/
  betaMin_le_betaMax : ∀ i, betaMin i ≤ betaMax i
  /-- Compactness of $\Theta_i$. -/
  thetaSet_compact : ∀ i, IsCompact (thetaSet i)
  /-- Convexity of $\Theta_i$. -/
  thetaSet_convex : ∀ i, Convex ℝ (thetaSet i)
  /-- Feasibility of the true parameter $\boldsymbol{\theta}_{i,0} \in \Theta_i$. -/
  thetaTrue_mem : ∀ i, thetaTrue i ∈ thetaSet i
  /-- Own-price sensitivity bounds $-\bar{\beta}_i \le \theta_{i,i} \le -\underline{\beta}_i$
  on $\Theta_i$. -/
  own_sensitivity_mem : ∀ i, ∀ θ ∈ thetaSet i,
    -betaMax i ≤ θ i ∧ θ i ≤ -betaMin i
  /-- Positivity of $B_{\theta_i}$. -/
  thetaBound_pos : ∀ i, 0 < thetaBound i
  /-- Uniform $\ell^2$ bound $\lVert \boldsymbol{\theta}_i \rVert_2 \le B_{\theta_i}$ on
  $\Theta_i$. -/
  thetaBound_spec : ∀ i, ∀ θ ∈ thetaSet i, euclNorm θ ≤ thetaBound i

/-- Lower endpoint $u_i^{\min} = \inf_{(\theta, p) \in \Theta_i \times \mathcal{P}} \langle \theta,
p \rangle$ of seller $i$'s single-index domain. -/
noncomputable def indexMin (Θ : Set (Fin N → ℝ)) (P : Set (Fin N → ℝ)) : ℝ :=
  sInf ((fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ innerVec x.1 x.2) '' (Θ ×ˢ P))

/-- Unfolding formula for `indexMin`. -/
lemma indexMin_def (Θ P : Set (Fin N → ℝ)) :
    indexMin Θ P =
      sInf ((fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ innerVec x.1 x.2) '' (Θ ×ˢ P)) := by
  rfl

/-- Upper endpoint $u_i^{\max} = \sup_{(\theta, p) \in \Theta_i \times \mathcal{P}} \langle \theta,
p \rangle$ of seller $i$'s single-index domain. -/
noncomputable def indexMax (Θ : Set (Fin N → ℝ)) (P : Set (Fin N → ℝ)) : ℝ :=
  sSup ((fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ innerVec x.1 x.2) '' (Θ ×ˢ P))

/-- Unfolding formula for `indexMax`. -/
lemma indexMax_def (Θ P : Set (Fin N → ℝ)) :
    indexMax Θ P =
      sSup ((fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ innerVec x.1 x.2) '' (Θ ×ˢ P)) := by
  rfl

/-- Single-index domain $\mathcal{U}_i = [u_i^{\min}, u_i^{\max}]$. -/
noncomputable def indexInterval (Θ : Set (Fin N → ℝ)) (P : Set (Fin N → ℝ)) : Set ℝ :=
  Set.Icc (indexMin Θ P) (indexMax Θ P)

/-- Unfolding formula for `indexInterval`. -/
lemma indexInterval_def (Θ P : Set (Fin N → ℝ)) :
    indexInterval Θ P = Set.Icc (indexMin Θ P) (indexMax Θ P) := by
  rfl

/-- Membership characterization for `indexInterval`. -/
@[simp, grind =]
lemma mem_indexInterval_iff {Θ P : Set (Fin N → ℝ)} {u : ℝ} :
    u ∈ indexInterval Θ P ↔ indexMin Θ P ≤ u ∧ u ≤ indexMax Θ P :=
  Set.mem_Icc

/-- Assumption 2.4: smooth canonical link $\mu_i = b_i'$ with
$0 \le \mu_i(u) \le B_i$, $\mu_i'(u) \ge c_{\mu_i}$, and $|\mu_i''(u)| \le B_i''$ on
$\mathcal{U}_i$, and $0 \le \mu_i'(u) \le L_{\mu_i}$ on all of $\mathbb{R}$. -/
structure SmoothLink (N : ℕ) (U : Fin N → Set ℝ) where
  /-- Cumulant function $b_i : \mathbb{R} \to \mathbb{R}$ of the canonical exponential family. -/
  cumulant : Fin N → ℝ → ℝ
  /-- Inverse link function $\mu_i = b_i'$. -/
  mu : Fin N → ℝ → ℝ
  /-- Demand upper bound $B_i > 0$ on $\mathcal{U}_i$. -/
  demandBound : Fin N → ℝ
  /-- Curvature lower bound $c_{\mu_i} > 0$ for $\mu_i'$ on $\mathcal{U}_i$. -/
  cMu : Fin N → ℝ
  /-- Global Lipschitz / derivative upper bound $L_{\mu_i} > 0$ for $\mu_i'$ on $\mathbb{R}$. -/
  lMu : Fin N → ℝ
  /-- Second-derivative upper bound $B_i'' > 0$ for $|\mu_i''|$ on $\mathcal{U}_i$. -/
  secondDerivBound : Fin N → ℝ
  /-- Twice continuous differentiability of $b_i$ globally on $\mathbb{R}$. -/
  cumulant_contDiff : ∀ i, ContDiff ℝ 2 (cumulant i)
  /-- Twice continuous differentiability of $\mu_i$ on $\mathcal{U}_i$. -/
  mu_contDiffOn : ∀ i, ContDiffOn ℝ 2 (mu i) (U i)
  /-- Inverse link identity $\mu_i = b_i'$. -/
  mu_eq_deriv : ∀ i u, mu i u = deriv (cumulant i) u
  /-- Positivity of $B_i$. -/
  demandBound_pos : ∀ i, 0 < demandBound i
  /-- Positivity of $c_{\mu_i}$. -/
  cMu_pos : ∀ i, 0 < cMu i
  /-- Positivity of $L_{\mu_i}$. -/
  lMu_pos : ∀ i, 0 < lMu i
  /-- Positivity of $B_i''$. -/
  secondDerivBound_pos : ∀ i, 0 < secondDerivBound i
  /-- Nonnegativity $0 \le \mu_i(u)$ on $\mathcal{U}_i$. -/
  mu_nonneg_on : ∀ i, ∀ u ∈ U i, 0 ≤ mu i u
  /-- Upper bound $\mu_i(u) \le B_i$ on $\mathcal{U}_i$. -/
  mu_le_on : ∀ i, ∀ u ∈ U i, mu i u ≤ demandBound i
  /-- Curvature lower bound $c_{\mu_i} \le \mu_i'(u)$ on $\mathcal{U}_i$. -/
  deriv_mu_ge_on : ∀ i, ∀ u ∈ U i, cMu i ≤ deriv (mu i) u
  /-- Second-derivative bound $|\mu_i''(u)| \le B_i''$ on $\mathcal{U}_i$. -/
  abs_second_deriv_le_on : ∀ i, ∀ u ∈ U i, |deriv (deriv (mu i)) u| ≤ secondDerivBound i
  /-- Global nonnegativity $0 \le \mu_i'(u)$ on $\mathbb{R}$ (convexity of $b_i$). -/
  deriv_mu_nonneg : ∀ i u, 0 ≤ deriv (mu i) u
  /-- Global derivative bound $\mu_i'(u) \le L_{\mu_i}$ on $\mathbb{R}$. -/
  deriv_mu_le : ∀ i u, deriv (mu i) u ≤ lMu i

/-- Demand noise $\eta_i^{(t)} = y_i^{(t)} - \mu_i(\langle \boldsymbol{\theta}_{i,0},
\mathbf{p}^{(t)} \rangle)$ at round $t$. -/
def demandNoise {Ω : Type*} (mu : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ))
    (p : ℕ → Ω → (Fin N → ℝ)) (y : ℕ → Fin N → Ω → ℝ)
    (t : ℕ) (i : Fin N) (ω : Ω) : ℝ :=
  y t i ω - mu i (innerVec (thetaTrue i) (p t ω))

/-- Unfolding formula for `demandNoise`. -/
lemma demandNoise_def {Ω : Type*} (mu : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ))
    (p : ℕ → Ω → (Fin N → ℝ)) (y : ℕ → Fin N → Ω → ℝ)
    (t : ℕ) (i : Fin N) (ω : Ω) :
    demandNoise mu thetaTrue p y t i ω =
      y t i ω - mu i (innerVec (thetaTrue i) (p t ω)) := by
  rfl

/-- Canonical exponential family sequential observation model:
given price process $\mathbf{p}^{(t)}$, demand observations $y_i^{(t)}$, seller histories
$\mathcal{H}_i^{(t)}$, and augmented $\sigma$-algebras
$\mathcal{F}_i^{(t-1)} = \sigma(\mathcal{H}_i^{(t-1)}, \mathbf{p}^{(t)})$, the conditional law
of $y_i^{(t)}$ given $\mathcal{F}_i^{(t-1)}$ equals `ProbabilityTheory.expFamilyMeasure` with
base measure $\nu_i$, carrier log-density $c_i$, and natural parameter
$w_i^{(t)} = \langle \boldsymbol{\theta}_{i,0}, \mathbf{p}^{(t)} \rangle$. -/
structure CanonicalExpFamilyModel (N : ℕ) {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (P : Measure Ω) (b : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ)) where
  /-- Seller-specific history filtration $\mathcal{H}_i^{(t)}$. -/
  histFilt : Fin N → Filtration ℕ mΩ
  /-- Augmented filtration $\mathcal{F}_i^{(t)} = \sigma(\mathcal{H}_i^{(t)}, \mathbf{p}^{(t+1)})$
  containing $\mathcal{H}_i^{(t)}$ and $\mathbf{p}^{(t+1)}$. -/
  augFilt : Fin N → Filtration ℕ mΩ
  /-- Sequential price process $\mathbf{p}^{(t)} : \Omega \to \mathbb{R}^N$. -/
  price : ℕ → Ω → (Fin N → ℝ)
  /-- Realized demand process $y_i^{(t)} : \Omega \to \mathbb{R}$. -/
  demand : ℕ → Fin N → Ω → ℝ
  /-- Reference measure $\nu_i$ on $\mathbb{R}$ for seller $i$. -/
  refMeas : Fin N → Measure ℝ
  /-- Base carrier log-density $c_i : \mathbb{R} \to \mathbb{R}$. -/
  carrierLogDensity : Fin N → ℝ → ℝ
  /-- Inclusion $\mathcal{H}_i^{(t)} \le \mathcal{F}_i^{(t)}$. -/
  hist_le_aug : ∀ i t, histFilt i t ≤ augFilt i t
  /-- Inclusion $\mathcal{F}_i^{(t)} \le \mathcal{H}_i^{(t+1)}$. -/
  aug_le_hist_succ : ∀ i t, augFilt i t ≤ histFilt i (t + 1)
  /-- Measurability of the initial posted price $\mathbf{p}^{(0)}$. -/
  price_zero_measurable : StronglyMeasurable[mΩ] (price 0)
  /-- Measurability of $\mathbf{p}^{(t+1)}$ w.r.t. $\mathcal{F}_i^{(t)}$. -/
  price_succ_measurable : ∀ i t, StronglyMeasurable[augFilt i t] (price (t + 1))
  /-- Measurability of $y_i^{(t+1)}$ w.r.t. $\mathcal{H}_i^{(t+1)}$. -/
  demand_succ_measurable : ∀ i t, StronglyMeasurable[histFilt i (t + 1)] (demand (t + 1) i)
  /-- $\sigma$-finiteness of the reference measure $\nu_i$. -/
  refMeas_sigmaFinite : ∀ i, SigmaFinite (refMeas i)
  /-- Measurability of the carrier log-density $c_i$. -/
  carrierLogDensity_measurable : ∀ i, Measurable (carrierLogDensity i)
  /-- Exponential-family density integrability w.r.t. $\nu_i$ for all $w \in \mathbb{R}$. -/
  expFamily_integrable : ∀ i (w : ℝ),
    Integrable (fun y ↦ Real.exp (y * w - b i w + carrierLogDensity i y)) (refMeas i)
  /-- Exponential family normalization $\int \exp(y w - b_i(w) + c_i(y)) \, d\nu_i(y) = 1$ for
  all $w \in \mathbb{R}$. -/
  expFamily_normalizing : ∀ i (w : ℝ),
    ∫ y : ℝ, Real.exp (y * w - b i w + carrierLogDensity i y) ∂(refMeas i) = 1
  /-- Conditional distribution identity: conditional on
  $\mathcal{F}_i^{(t)}$, $y_i^{(t+1)}$ is distributed according to the canonical exponential family
  measure `ProbabilityTheory.expFamilyMeasure` at natural parameter
  $\langle \boldsymbol{\theta}_{i,0}, \mathbf{p}^{(t+1)} \rangle$. -/
  condLaw_eq_expFamilyMeasure : ∀ i t (A : Set Ω), MeasurableSet[augFilt i t] A →
    ∀ (S : Set ℝ), MeasurableSet S →
      P (A ∩ demand (t + 1) i ⁻¹' S) =
        ∫⁻ ω in A, ProbabilityTheory.expFamilyMeasure (refMeas i)
          (fun y ↦ Real.exp (carrierLogDensity i y)) (fun y (_ : Fin 1) ↦ y)
          (fun _ ↦ innerVec (thetaTrue i) (price (t + 1) ω)) S ∂P

/-! ### 3. Expected revenue, best responses, Nash equilibrium, and regret -/

/-- Expected revenue $\mathrm{rev}_i(\mathbf{p}) = p_i \mu_i(\langle \boldsymbol{\theta}_{i,0},
\mathbf{p} \rangle)$ of seller $i$ under joint price vector $\mathbf{p}$. -/
def expectedRevenue (mu : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ))
    (i : Fin N) (p : Fin N → ℝ) : ℝ :=
  p i * mu i (innerVec (thetaTrue i) p)

/-- Unfolding formula for `expectedRevenue`. -/
lemma expectedRevenue_def (mu : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ))
    (i : Fin N) (p : Fin N → ℝ) :
    expectedRevenue mu thetaTrue i p = p i * mu i (innerVec (thetaTrue i) p) := by
  rfl

/-- Seller $i$'s unilateral revenue $\mathrm{rev}_i(x \mid \mathbf{p}_{-i})$ when deviating to
price $x \in \mathbb{R}$ while competitors play $\mathbf{p}_{-i}$. -/
def unilateralRevenue (mu : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ))
    (i : Fin N) (p : Fin N → ℝ) (x : ℝ) : ℝ :=
  expectedRevenue mu thetaTrue i (Function.update p i x)

/-- Unfolding formula for `unilateralRevenue`. -/
lemma unilateralRevenue_def (mu : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ))
    (i : Fin N) (p : Fin N → ℝ) (x : ℝ) :
    unilateralRevenue mu thetaTrue i p x =
      expectedRevenue mu thetaTrue i (Function.update p i x) := by
  rfl

/-- Predicate specifying that $\Gamma_i : (\mathrm{Fin}\,N \to \mathbb{R}) \to \mathbb{R}$ is a
constrained best-response map on $\mathcal{P}$ (`GameTheory.IsBestResponseOn`) depending only on
competitors' prices $\mathbf{p}_{-i}$. -/
def IsBestResponseMap (pMin pMax : Fin N → ℝ) (mu : Fin N → ℝ → ℝ)
    (thetaTrue : Fin N → (Fin N → ℝ))
    (gamma : Fin N → (Fin N → ℝ) → ℝ) : Prop :=
  ∀ i : Fin N, ∀ p ∈ jointPriceSet pMin pMax,
    GameTheory.IsBestResponseOn (priceSet pMin pMax)
      (expectedRevenue mu thetaTrue) i p (gamma i p)

/-- Logical characterization of `IsBestResponseMap`. -/
@[simp, grind =]
lemma isBestResponseMap_iff {pMin pMax : Fin N → ℝ} {mu : Fin N → ℝ → ℝ}
    {thetaTrue : Fin N → (Fin N → ℝ)} {gamma : Fin N → (Fin N → ℝ) → ℝ} :
    IsBestResponseMap pMin pMax mu thetaTrue gamma ↔
      ∀ i : Fin N, ∀ p ∈ jointPriceSet pMin pMax,
        GameTheory.IsBestResponseOn (priceSet pMin pMax)
          (expectedRevenue mu thetaTrue) i p (gamma i p) :=
  Iff.rfl

/-- Joint best-response operator $\boldsymbol{\Gamma}(\mathbf{p}) = (\Gamma_1(\mathbf{p}_{-1}),
\dots, \Gamma_N(\mathbf{p}_{-N}))$. -/
def jointBestResponse (gamma : Fin N → (Fin N → ℝ) → ℝ) (p : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ gamma i p

/-- Coordinate evaluation of `jointBestResponse`. -/
@[simp, grind =]
lemma jointBestResponse_apply (gamma : Fin N → (Fin N → ℝ) → ℝ) (p : Fin N → ℝ) (i : Fin N) :
    jointBestResponse gamma p i = gamma i p := by
  rfl

/-- Assumption 2.7: uniform $\xi_i$-strong concavity of
$\mathrm{rev}_i(\cdot \mid \mathbf{p}_{-i})$ on $\mathcal{P}_i$ and $L_{\boldsymbol{\Gamma}}$-
contraction of the joint best-response operator $\boldsymbol{\Gamma}$ on $\mathcal{P}$ with
$0 \le L_{\boldsymbol{\Gamma}} < 1$. -/
structure StrongConcaveContractionGame (N : ℕ) (pMin pMax : Fin N → ℝ)
    (mu : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ)) where
  /-- Strong concavity modulus $\xi_i > 0$ for seller $i$'s revenue. -/
  xi : Fin N → ℝ
  /-- Individual best-response map $\Gamma_i$. -/
  gamma : Fin N → (Fin N → ℝ) → ℝ
  /-- Contraction factor $L_{\boldsymbol{\Gamma}} \in [0, 1)$ of $\boldsymbol{\Gamma}$. -/
  contractionConst : ℝ
  /-- Positivity of $\xi_i$. -/
  xi_pos : ∀ i, 0 < xi i
  /-- Uniform strong concavity of $x \mapsto \mathrm{rev}_i(x \mid \mathbf{p}_{-i})$ on
  $\mathcal{P}_i$. -/
  rev_strongConcave : ∀ i : Fin N, ∀ p ∈ jointPriceSet pMin pMax,
    StrongConcaveOn (priceSet pMin pMax i) (xi i) (unilateralRevenue mu thetaTrue i p)
  /-- Best-response optimality of $\Gamma_i$ on $\mathcal{P}$. -/
  gamma_isBestResponse : IsBestResponseMap pMin pMax mu thetaTrue gamma
  /-- Nonnegativity of $L_{\boldsymbol{\Gamma}}$. -/
  contractionConst_nonneg : 0 ≤ contractionConst
  /-- Strict contractivity $L_{\boldsymbol{\Gamma}} < 1$. -/
  contractionConst_lt_one : contractionConst < 1
  /-- Lipschitz contraction inequality
  $\lVert \boldsymbol{\Gamma}(\mathbf{p}) - \boldsymbol{\Gamma}(\mathbf{p}') \rVert_2 \le
  L_{\boldsymbol{\Gamma}} \lVert \mathbf{p} - \mathbf{p}' \rVert_2$ on $\mathcal{P}$. -/
  gamma_contraction : ∀ p ∈ jointPriceSet pMin pMax, ∀ p' ∈ jointPriceSet pMin pMax,
    euclNorm (fun i ↦ jointBestResponse gamma p i - jointBestResponse gamma p' i) ≤
      contractionConst * euclNorm (fun i ↦ p i - p' i)

/-- Instantaneous dynamic benchmark regret
$R_i^{(t)} = \mathrm{rev}_i(\Gamma_i(\mathbf{p}_{-i}^{(t)}) \mid \mathbf{p}_{-i}^{(t)}) -
\mathrm{rev}_i(p_i^{(t)} \mid \mathbf{p}_{-i}^{(t)})$ at round $t$. -/
def instRegret (mu : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ))
    (gamma : Fin N → (Fin N → ℝ) → ℝ) (i : Fin N) (p : Fin N → ℝ) : ℝ :=
  unilateralRevenue mu thetaTrue i p (gamma i p) - expectedRevenue mu thetaTrue i p

/-- Unfolding formula for `instRegret`. -/
lemma instRegret_def (mu : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ))
    (gamma : Fin N → (Fin N → ℝ) → ℝ) (i : Fin N) (p : Fin N → ℝ) :
    instRegret mu thetaTrue gamma i p =
      unilateralRevenue mu thetaTrue i p (gamma i p) - expectedRevenue mu thetaTrue i p := by
  rfl

/-- Expected cumulative dynamic regret $\mathrm{Reg}_i(T) = \mathbb{E}[\sum_{t=1}^T R_i^{(t)}]$
over horizon $T$. -/
noncomputable def cumulativeRegret {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (mu : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ))
    (gamma : Fin N → (Fin N → ℝ) → ℝ) (p : ℕ → Ω → (Fin N → ℝ))
    (i : Fin N) (T : ℕ) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.Icc 1 T, instRegret mu thetaTrue gamma i (p t ω) ∂P

/-- Unfolding formula for `cumulativeRegret`. -/
lemma cumulativeRegret_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (mu : Fin N → ℝ → ℝ) (thetaTrue : Fin N → (Fin N → ℝ))
    (gamma : Fin N → (Fin N → ℝ) → ℝ) (p : ℕ → Ω → (Fin N → ℝ))
    (i : Fin N) (T : ℕ) :
    cumulativeRegret P mu thetaTrue gamma p i T =
      ∫ ω, ∑ t ∈ Finset.Icc 1 T, instRegret mu thetaTrue gamma i (p t ω) ∂P := by
  rfl

/-! ### 4. Penalized MLE and PML-GLUCB Algorithm (Section 3, Algorithm 1) -/

/-- Design matrix $V_i^{(t)} = \sum_{s=1}^t \mathbf{p}^{(s)} \mathbf{p}^{(s)\top} +
\frac{\lambda}{c_{\mu_i}} I_N$. -/
noncomputable def designMatrix (p : ℕ → (Fin N → ℝ)) (lam cMu : ℝ) (t : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (p s) (p s)) +
    (lam / cMu) • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Unfolding formula for `designMatrix`. -/
lemma designMatrix_def (p : ℕ → (Fin N → ℝ)) (lam cMu : ℝ) (t : ℕ) :
    designMatrix p lam cMu t =
      (∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (p s) (p s)) +
        (lam / cMu) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rfl

/-- Surrogate score map $g_i^{(t)}(\boldsymbol{\theta}) = \sum_{s=1}^t \mu_i(\langle
\mathbf{p}^{(s)}, \boldsymbol{\theta} \rangle) \mathbf{p}^{(s)} + \lambda \boldsymbol{\theta}$. -/
def surrogateMap (mu : ℝ → ℝ) (p : ℕ → (Fin N → ℝ)) (lam : ℝ) (t : ℕ)
    (theta : Fin N → ℝ) : Fin N → ℝ :=
  fun k ↦ (∑ s ∈ Finset.Icc 1 t, mu (innerVec (p s) theta) * p s k) + lam * theta k

/-- Coordinate evaluation of `surrogateMap`. -/
@[simp, grind =]
lemma surrogateMap_apply (mu : ℝ → ℝ) (p : ℕ → (Fin N → ℝ)) (lam : ℝ) (t : ℕ)
    (theta : Fin N → ℝ) (k : Fin N) :
    surrogateMap mu p lam t theta k =
      (∑ s ∈ Finset.Icc 1 t, mu (innerVec (p s) theta) * p s k) + lam * theta k := by
  rfl

/-- Penalized MLE first-order optimality condition:
$g_i^{(t-1)}(\widehat{\boldsymbol{\theta}}_i^{(t)}) = \sum_{s=1}^{t-1} y_i^{(s)} \mathbf{p}^{(s)}$.
-/
def IsPenalizedMLE (mu : ℝ → ℝ) (p : ℕ → (Fin N → ℝ)) (y : ℕ → ℝ) (lam : ℝ)
    (t : ℕ) (thetaHat : Fin N → ℝ) : Prop :=
  surrogateMap mu p lam (t - 1) thetaHat =
    fun k ↦ ∑ s ∈ Finset.Icc 1 (t - 1), y s * p s k

/-- Logical characterization of `IsPenalizedMLE`. -/
lemma isPenalizedMLE_iff {mu : ℝ → ℝ} {p : ℕ → (Fin N → ℝ)} {y : ℕ → ℝ} {lam : ℝ}
    {t : ℕ} {thetaHat : Fin N → ℝ} :
    IsPenalizedMLE mu p y lam t thetaHat ↔
      surrogateMap mu p lam (t - 1) thetaHat =
        fun k ↦ ∑ s ∈ Finset.Icc 1 (t - 1), y s * p s k := by
  rfl

/-- Projected parameter estimator condition:
$\widetilde{\boldsymbol{\theta}}_i^{(t)}$ lies in the Euclidean ball of radius $B_{\theta_i}$ and
minimizes $\lVert g_i^{(t-1)}(\widehat{\boldsymbol{\theta}}_i^{(t)}) -
g_i^{(t-1)}(\boldsymbol{\theta}) \rVert_{V_i^{(t-1),-1}}$ over
$\lVert \boldsymbol{\theta} \rVert_2 \le B_{\theta_i}$. -/
def IsProjectedEstimator (mu : ℝ → ℝ) (p : ℕ → (Fin N → ℝ)) (lam cMu bTheta : ℝ)
    (t : ℕ) (thetaHat thetaTilde : Fin N → ℝ) : Prop :=
  euclNorm thetaTilde ≤ bTheta ∧
    ∀ theta : Fin N → ℝ, euclNorm theta ≤ bTheta →
      invMatNorm (designMatrix p lam cMu (t - 1))
          (fun k ↦ surrogateMap mu p lam (t - 1) thetaHat k -
            surrogateMap mu p lam (t - 1) thetaTilde k) ≤
        invMatNorm (designMatrix p lam cMu (t - 1))
          (fun k ↦ surrogateMap mu p lam (t - 1) thetaHat k -
            surrogateMap mu p lam (t - 1) theta k)

/-- Logical characterization of `IsProjectedEstimator`. -/
lemma isProjectedEstimator_iff {mu : ℝ → ℝ} {p : ℕ → (Fin N → ℝ)} {lam cMu bTheta : ℝ}
    {t : ℕ} {thetaHat thetaTilde : Fin N → ℝ} :
    IsProjectedEstimator mu p lam cMu bTheta t thetaHat thetaTilde ↔
      euclNorm thetaTilde ≤ bTheta ∧
        ∀ theta : Fin N → ℝ, euclNorm theta ≤ bTheta →
          invMatNorm (designMatrix p lam cMu (t - 1))
              (fun k ↦ surrogateMap mu p lam (t - 1) thetaHat k -
                surrogateMap mu p lam (t - 1) thetaTilde k) ≤
            invMatNorm (designMatrix p lam cMu (t - 1))
              (fun k ↦ surrogateMap mu p lam (t - 1) thetaHat k -
                surrogateMap mu p lam (t - 1) theta k) := by
  rfl

/-- Plug-in revenue estimator $\widehat{\mathrm{rev}}_i^{(t)}(p_i \mid \mathbf{p}_{-i}) =
p_i \mu_i(\langle (p_i, \mathbf{p}_{-i}), \widetilde{\boldsymbol{\theta}}_i^{(t)} \rangle)$. -/
def pluginRevenue (mu : ℝ → ℝ) (thetaTilde : Fin N → ℝ) (i : Fin N)
    (p : Fin N → ℝ) (x : ℝ) : ℝ :=
  x * mu (innerVec (Function.update p i x) thetaTilde)

/-- Unfolding formula for `pluginRevenue`. -/
lemma pluginRevenue_def (mu : ℝ → ℝ) (thetaTilde : Fin N → ℝ) (i : Fin N)
    (p : Fin N → ℝ) (x : ℝ) :
    pluginRevenue mu thetaTilde i p x =
      x * mu (innerVec (Function.update p i x) thetaTilde) := by
  rfl

/-- Variance-proxy-corrected concentration radius
$\widetilde{c}_i^{(s)}(\delta) = \sqrt{L_{\mu_i}} \sqrt{2 \log(T / \delta) +
N \log(1 + c_{\mu_i} B_p^2 s / (N \lambda))}$. -/
noncomputable def confRadiusScaled (N T s : ℕ) (lMu cMu bP lam delta : ℝ) : ℝ :=
  Real.sqrt lMu *
    Real.sqrt (2 * Real.log ((T : ℝ) / delta) +
      (N : ℝ) * Real.log (1 + cMu * bP ^ 2 * (s : ℝ) / ((N : ℝ) * lam)))

/-- Unfolding formula for `confRadiusScaled`. -/
lemma confRadiusScaled_def (N T s : ℕ) (lMu cMu bP lam delta : ℝ) :
    confRadiusScaled N T s lMu cMu bP lam delta =
      Real.sqrt lMu *
        Real.sqrt (2 * Real.log ((T : ℝ) / delta) +
          (N : ℝ) * Real.log (1 + cMu * bP ^ 2 * (s : ℝ) / ((N : ℝ) * lam))) := by
  rfl

/-- Unscaled concentration radius $c_i^{(s)}(\delta) = L_{\mu_i} \sqrt{2 \log(T / \delta) +
N \log(1 + B_p^2 s / (N \lambda))}$ written in eq. `\eqref{def:UCB}`. -/
noncomputable def confRadiusLiteral (N T s : ℕ) (lMu bP lam delta : ℝ) : ℝ :=
  lMu *
    Real.sqrt (2 * Real.log ((T : ℝ) / delta) +
      (N : ℝ) * Real.log (1 + bP ^ 2 * (s : ℝ) / ((N : ℝ) * lam)))

/-- Unfolding formula for `confRadiusLiteral`. -/
lemma confRadiusLiteral_def (N T s : ℕ) (lMu bP lam delta : ℝ) :
    confRadiusLiteral N T s lMu bP lam delta =
      lMu *
        Real.sqrt (2 * Real.log ((T : ℝ) / delta) +
          (N : ℝ) * Real.log (1 + bP ^ 2 * (s : ℝ) / ((N : ℝ) * lam))) := by
  rfl

/-- Scaled multiplier $\widetilde{\rho}_i^{(s)}(\delta) = \frac{2 L_{\mu_i}}{c_{\mu_i}}
(\widetilde{c}_i^{(s)}(\delta) + B_{\theta_i} \sqrt{c_{\mu_i} \lambda})$. -/
noncomputable def rhoScaled (N T s : ℕ) (lMu cMu bTheta bP lam delta : ℝ) : ℝ :=
  (2 * lMu / cMu) *
    (confRadiusScaled N T s lMu cMu bP lam delta + bTheta * Real.sqrt (cMu * lam))

/-- Unfolding formula for `rhoScaled`. -/
lemma rhoScaled_def (N T s : ℕ) (lMu cMu bTheta bP lam delta : ℝ) :
    rhoScaled N T s lMu cMu bTheta bP lam delta =
      (2 * lMu / cMu) *
        (confRadiusScaled N T s lMu cMu bP lam delta + bTheta * Real.sqrt (cMu * lam)) := by
  rfl

/-- Literal multiplier $\rho_i^{(s)}(\delta)$ from eq. `\eqref{def:UCB}`. -/
noncomputable def rhoLiteral (N T s : ℕ) (lMu cMu bTheta bP lam delta : ℝ) : ℝ :=
  (2 * lMu / cMu) *
    (confRadiusLiteral N T s lMu bP lam delta + bTheta * Real.sqrt (cMu * lam))

/-- Unfolding formula for `rhoLiteral`. -/
lemma rhoLiteral_def (N T s : ℕ) (lMu cMu bTheta bP lam delta : ℝ) :
    rhoLiteral N T s lMu cMu bTheta bP lam delta =
      (2 * lMu / cMu) *
        (confRadiusLiteral N T s lMu bP lam delta + bTheta * Real.sqrt (cMu * lam)) := by
  rfl

/-- Scaled UCB exploration bonus $\widetilde{\sigma}_i^{(s)}(p_i, \delta)$. -/
noncomputable def ucbBonusScaled (p : ℕ → (Fin N → ℝ)) (T s : ℕ)
    (lMu cMu bTheta bP lam delta : ℝ) (i : Fin N) (x : ℝ) : ℝ :=
  rhoScaled N T s lMu cMu bTheta bP lam delta * x *
    invMatNorm (designMatrix p lam cMu s) (Function.update (p s) i x)

/-- Unfolding formula for `ucbBonusScaled`. -/
lemma ucbBonusScaled_def (p : ℕ → (Fin N → ℝ)) (T s : ℕ)
    (lMu cMu bTheta bP lam delta : ℝ) (i : Fin N) (x : ℝ) :
    ucbBonusScaled p T s lMu cMu bTheta bP lam delta i x =
      rhoScaled N T s lMu cMu bTheta bP lam delta * x *
        invMatNorm (designMatrix p lam cMu s) (Function.update (p s) i x) := by
  rfl

/-- Literal UCB exploration bonus $\sigma_i^{(s)}(p_i, \delta)$ from eq. `\eqref{def:UCB}`. -/
noncomputable def ucbBonusLiteral (p : ℕ → (Fin N → ℝ)) (T s : ℕ)
    (lMu cMu bTheta bP lam delta : ℝ) (i : Fin N) (x : ℝ) : ℝ :=
  rhoLiteral N T s lMu cMu bTheta bP lam delta * x *
    invMatNorm (designMatrix p lam cMu s) (Function.update (p s) i x)

/-- Unfolding formula for `ucbBonusLiteral`. -/
lemma ucbBonusLiteral_def (p : ℕ → (Fin N → ℝ)) (T s : ℕ)
    (lMu cMu bTheta bP lam delta : ℝ) (i : Fin N) (x : ℝ) :
    ucbBonusLiteral p T s lMu cMu bTheta bP lam delta i x =
      rhoLiteral N T s lMu cMu bTheta bP lam delta * x *
        invMatNorm (designMatrix p lam cMu s) (Function.update (p s) i x) := by
  rfl

/-- Scaled upper confidence bound index $\mathrm{UCB}_i^{(t)}(p_i \mid \mathbf{p}_{-i}^{(t-1)})$. -/
noncomputable def ucbIndexScaled (mu : ℝ → ℝ) (thetaTilde : Fin N → ℝ)
    (p : ℕ → (Fin N → ℝ)) (T t : ℕ) (lMu cMu bTheta bP lam delta : ℝ)
    (i : Fin N) (x : ℝ) : ℝ :=
  pluginRevenue mu thetaTilde i (p (t - 1)) x +
    ucbBonusScaled p T (t - 1) lMu cMu bTheta bP lam delta i x

/-- Unfolding formula for `ucbIndexScaled`. -/
lemma ucbIndexScaled_def (mu : ℝ → ℝ) (thetaTilde : Fin N → ℝ)
    (p : ℕ → (Fin N → ℝ)) (T t : ℕ) (lMu cMu bTheta bP lam delta : ℝ)
    (i : Fin N) (x : ℝ) :
    ucbIndexScaled mu thetaTilde p T t lMu cMu bTheta bP lam delta i x =
      pluginRevenue mu thetaTilde i (p (t - 1)) x +
        ucbBonusScaled p T (t - 1) lMu cMu bTheta bP lam delta i x := by
  rfl

/-- Literal upper confidence bound index from eq. `\eqref{def:UCB_conditioned}`. -/
noncomputable def ucbIndexLiteral (mu : ℝ → ℝ) (thetaTilde : Fin N → ℝ)
    (p : ℕ → (Fin N → ℝ)) (T t : ℕ) (lMu cMu bTheta bP lam delta : ℝ)
    (i : Fin N) (x : ℝ) : ℝ :=
  pluginRevenue mu thetaTilde i (p (t - 1)) x +
    ucbBonusLiteral p T (t - 1) lMu cMu bTheta bP lam delta i x

/-- Unfolding formula for `ucbIndexLiteral`. -/
lemma ucbIndexLiteral_def (mu : ℝ → ℝ) (thetaTilde : Fin N → ℝ)
    (p : ℕ → (Fin N → ℝ)) (T t : ℕ) (lMu cMu bTheta bP lam delta : ℝ)
    (i : Fin N) (x : ℝ) :
    ucbIndexLiteral mu thetaTilde p T t lMu cMu bTheta bP lam delta i x =
      pluginRevenue mu thetaTilde i (p (t - 1)) x +
        ucbBonusLiteral p T (t - 1) lMu cMu bTheta bP lam delta i x := by
  rfl

/-- Predicate specifying that a price-estimator trajectory $(\mathbf{p}^{(t)},
\widehat{\boldsymbol{\theta}}_i^{(t)}, \widetilde{\boldsymbol{\theta}}_i^{(t)})$ executes
Algorithm 1 (`\label{alg:S-GLM}`, `PML-GLUCB`) over horizon $T$. -/
def IsPMLGLUCBTrajectory (pMin pMax : Fin N → ℝ) (mu : Fin N → ℝ → ℝ)
    (bTheta cMu lMu : Fin N → ℝ) (lam delta : ℝ) (T : ℕ)
    (p : ℕ → (Fin N → ℝ)) (y : ℕ → Fin N → ℝ)
    (thetaHat thetaTilde : ℕ → Fin N → (Fin N → ℝ)) : Prop :=
  (∀ t, p t ∈ jointPriceSet pMin pMax) ∧
  ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin N,
    IsPenalizedMLE (mu i) p (fun s ↦ y s i) lam t (thetaHat t i) ∧
    IsProjectedEstimator (mu i) p lam (cMu i) (bTheta i) t (thetaHat t i) (thetaTilde t i) ∧
    ∀ x ∈ priceSet pMin pMax i,
      ucbIndexScaled (mu i) (thetaTilde t i) p T t (lMu i) (cMu i) (bTheta i)
        (priceNormBound pMax) lam delta i x ≤
      ucbIndexScaled (mu i) (thetaTilde t i) p T t (lMu i) (cMu i) (bTheta i)
        (priceNormBound pMax) lam delta i (p t i)

/-- Logical characterization of `IsPMLGLUCBTrajectory`. -/
lemma isPMLGLUCBTrajectory_iff {pMin pMax : Fin N → ℝ} {mu : Fin N → ℝ → ℝ}
    {bTheta cMu lMu : Fin N → ℝ} {lam delta : ℝ} {T : ℕ}
    {p : ℕ → (Fin N → ℝ)} {y : ℕ → Fin N → ℝ}
    {thetaHat thetaTilde : ℕ → Fin N → (Fin N → ℝ)} :
    IsPMLGLUCBTrajectory pMin pMax mu bTheta cMu lMu lam delta T p y thetaHat thetaTilde ↔
      (∀ t, p t ∈ jointPriceSet pMin pMax) ∧
      ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin N,
        IsPenalizedMLE (mu i) p (fun s ↦ y s i) lam t (thetaHat t i) ∧
        IsProjectedEstimator (mu i) p lam (cMu i) (bTheta i) t (thetaHat t i) (thetaTilde t i) ∧
        ∀ x ∈ priceSet pMin pMax i,
          ucbIndexScaled (mu i) (thetaTilde t i) p T t (lMu i) (cMu i) (bTheta i)
            (priceNormBound pMax) lam delta i x ≤
          ucbIndexScaled (mu i) (thetaTilde t i) p T t (lMu i) (cMu i) (bTheta i)
            (priceNormBound pMax) lam delta i (p t i) := by
  rfl

end ProblemSetting

end Papers.arxiv_2511_10718
