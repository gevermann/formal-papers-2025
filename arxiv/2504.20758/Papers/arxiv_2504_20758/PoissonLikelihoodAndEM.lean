module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn, Martin Short,
   David J. B. Lloyd, "Influence network reconstruction from discrete time-series of count data
   modelled by multidimensional Hawkes processes", arXiv:2504.20758,
   https://arxiv.org/abs/2504.20758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

import PaperLib.Statistics.LinearModel.MultipleOLS
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson Count Likelihood, EM Minorization, LGCP Dynamics, and Appendix B Normal Equations

Formalizes Section 2 and Appendix B of Naratip Santitissadeekorn, Martin Short, and
David J. B. Lloyd, *Influence network reconstruction from discrete time-series of count data
modelled by multidimensional Hawkes processes* (`arXiv:2504.20758`,
`main_revised1_PhysD.tex`) under standard Lean axioms:

1. **Multivariate Poisson count likelihood and log-likelihood**: exact Poisson product likelihood
   over nodes and time steps, log-likelihood and parameter-independent constant, exponential
   reconstruction identity, and nodewise separability of the log-likelihood.
2. **Expectation-Maximization (EM) minorization and Markov decomposition**: marginal likelihood and
   surrogate objective $\mathcal{Q}(\theta; \theta_{\mathrm{cur}})$ on general measure spaces,
   Jensen minorization inequality via $\log u \le u - 1$, monotone marginal likelihood ascent at
   any M-step maximizer, and state-space Markov decomposition into initial, transition, and
   observation terms (both on path space and via pushforward smoothing marginals).
3. **Log-Gaussian Cox process (LGCP), logistic LGCP, and network LGCP**: deterministic excitation
   recursion and closed-form geometric convolution with nonnegativity, boundedness and strict
   monotonicity of the logistic link $A / (1 + B e^{-z})$, and decoupling of multivariate LGCP
   state transitions when diffusion coefficients vanish ($\eta^i = 0$).
4. **Appendix B normal equations and Gaussian noise-scale MLE**: two-column LGCP design matrix
   and target vector, double-sum least-squares identification, least-squares normal equations and
   unique inverse-Gram solution via `ProbabilityTheory.isMinOn_olsObjective_iff_normalEq`,
   parameter recovery for $(\omega_1, \mu)$, and global maximization of the Gaussian noise-scale
   objective.
5. **Non-vacuity witnesses**: concrete positive two-point discrete EM instantiation on `Bool`
   with counting measure, and an explicit $N_s = 1$, $K = 2$ trajectory with invertible Gram matrix
   and positive parameter recovery.

## Main declarations

- `Papers.«arxiv-2504.20758».poissonCountLikelihood`,
  `Papers.«arxiv-2504.20758».poissonCountLogLikelihood`,
  `Papers.«arxiv-2504.20758».poissonCountLogLikelihoodConst`,
  `Papers.«arxiv-2504.20758».nodePoissonLogLikelihood`,
  `Papers.«arxiv-2504.20758».exp_poissonCountLogLikelihood_add_const`,
  `Papers.«arxiv-2504.20758».poissonCountLogLikelihood_sum_nodes`,
  `Papers.«arxiv-2504.20758».isMaxOn_poissonCountLogLikelihood_of_nodewise`
- `Papers.«arxiv-2504.20758».marginalLik`,
  `Papers.«arxiv-2504.20758».emQFun`,
  `Papers.«arxiv-2504.20758».em_minorization_ineq`,
  `Papers.«arxiv-2504.20758».em_marginalLik_monotone`,
  `Papers.«arxiv-2504.20758».em_markov_decomposition_inhomog`,
  `Papers.«arxiv-2504.20758».em_markov_decomposition`,
  `Papers.«arxiv-2504.20758».em_markov_decomposition_marginal`
- `Papers.«arxiv-2504.20758».lgcpDeterministicG`,
  `Papers.«arxiv-2504.20758».lgcpDeterministicG_nonneg`,
  `Papers.«arxiv-2504.20758».lgcpDeterministicG_eq_closed_form`,
  `Papers.«arxiv-2504.20758».logisticLink`,
  `Papers.«arxiv-2504.20758».logisticLink_pos`,
  `Papers.«arxiv-2504.20758».logisticLink_lt`,
  `Papers.«arxiv-2504.20758».logisticLink_strictMono`,
  `Papers.«arxiv-2504.20758».logisticLgcpIntensity`,
  `Papers.«arxiv-2504.20758».multivariateLgcpDrift`,
  `Papers.«arxiv-2504.20758».multivariateLgcpState`,
  `Papers.«arxiv-2504.20758».multivariateLgcpState_eq_of_eta_zero`,
  `Papers.«arxiv-2504.20758».multivariateLgcpState_decoupled_of_eta_zero`
- `Papers.«arxiv-2504.20758».lgcpDesignMatrix`,
  `Papers.«arxiv-2504.20758».lgcpTargetVector`,
  `Papers.«arxiv-2504.20758».qx_sum_sq_eq_norm_sq`,
  `Papers.«arxiv-2504.20758».sq_norm_sub_mulVec_min_iff_normal_eq`,
  `Papers.«arxiv-2504.20758».sq_norm_sub_mulVec_min_iff_eq_inv_of_isUnit`,
  `Papers.«arxiv-2504.20758».lgcp_recover_params`,
  `Papers.«arxiv-2504.20758».lgcp_recover_params_pos`,
  `Papers.«arxiv-2504.20758».gaussian_noise_scale_sq_mle`,
  `Papers.«arxiv-2504.20758».gaussian_noise_scale_sq_mle_exists_unique`,
  `Papers.«arxiv-2504.20758».appendixB_half_log_mle`,
  `Papers.«arxiv-2504.20758».appendixB_eps_formula_counterexample`
- `Papers.«arxiv-2504.20758».em_two_point_witness`,
  `Papers.«arxiv-2504.20758».lgcp_ols_trajectory_witness`

## Source correspondence

From `main_revised1_PhysD.tex` (`arXiv:2504.20758`):

- `\eqref{eq:PoiLikelihood}`, `\eqref{eq:LL}` (Section 2): `poissonCountLikelihood`,
  `poissonCountLogLikelihood`, `poissonCountLogLikelihoodConst`,
  `exp_poissonCountLogLikelihood_add_const`, `poissonCountLogLikelihood_sum_nodes`.
- `\eqref{eq:marginalLH}`, `\eqref{eq:Qfun}`, `\eqref{eq:Qfunsplit}` (Section 2): `marginalLik`,
  `emQFun`, `em_minorization_ineq`, `em_marginalLik_monotone`, `em_markov_decomposition`.
- `\eqref{eq:LGCP1node}` (Section 2.1): `lgcpDeterministicG`, `lgcpDeterministicG_nonneg`,
  `lgcpDeterministicG_eq_closed_form`.
- `\eqref{eq:LCGP2}` (Section 2.2): `logisticLink`, `logisticLink_pos`, `logisticLink_lt`,
  `logisticLink_strictMono`, `logisticLgcpIntensity`.
- Section 2.3 (multivariate LGCP): `multivariateLgcpDrift`, `multivariateLgcpState`,
  `multivariateLgcpState_eq_of_eta_zero`, `multivariateLgcpState_decoupled_of_eta_zero`.
- Appendix B: `lgcpDesignMatrix`, `lgcpTargetVector`, `qx_sum_sq_eq_norm_sq`,
  `sq_norm_sub_mulVec_min_iff_normal_eq`, `sq_norm_sub_mulVec_min_iff_eq_inv_of_isUnit`,
  `lgcp_recover_params`, `gaussian_noise_scale_sq_mle`.
- Notes on `eq:Qeval_LGCP` (Section 2.1) and Appendix B of `main_revised1_PhysD.tex`:
  - For Gaussian transitions $x_k \mid x_{k-1} \sim N(\Psi_x(x_{k-1}), \epsilon^2 \delta t)$,
    $\log p(x_k \mid x_{k-1})$ contributes $-\frac{1}{2}\log(2\pi \delta t) - \log \epsilon$, so the
    unweighted sum over $k = 1, \dots, K$ has coefficient $-K \log \epsilon$ (i.e. $2K \log
    \epsilon$
    inside $-\frac{1}{2}[\cdots]$), whereas `eq:Qeval_LGCP` writes $K \log \epsilon$ inside
    $-\frac{1}{2N_s}\sum[\cdots]$ and Appendix B writes $-\frac{1}{2} K \log \epsilon$.
  - Appendix B states $\epsilon^{(\kappa+1)} = \frac{1}{N_s K} \sum_{\ell, k} (x_k^{s(\ell)} -
    \Psi_x(x_{k-1}^{s(\ell)}))^2$, omitting both the square on $\epsilon$ and $\delta t$ in the
    denominator. The true Gaussian log-likelihood objective $-S/(2 N_s \epsilon^2 \delta t) -
    K \log \epsilon$ is uniquely maximized on $(0, \infty)$ at $\epsilon^2 = S / (N_s K \delta t)$
    (`gaussian_noise_scale_sq_mle`), while the displayed Appendix B objective with $-\frac{1}{2} K
    \log \epsilon$ is uniquely maximized at $\epsilon^2 = 2 S / (N_s K \delta t)$
    (`appendixB_half_log_mle`, witnessed in `appendixB_eps_formula_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2504_20758

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Multivariate Poisson Count Likelihood and Log-Likelihood -/

section PoissonLikelihood

/-- Joint Poisson probability mass function for discrete count data `ΔN : Fin K → Fin m → ℕ`
over `K` uniform time intervals of length `dt` and `m` network nodes with conditional intensities
`lam : Fin K → Fin m → ℝ`. -/
noncomputable def poissonCountLikelihood {K m : ℕ} (ΔN : Fin K → Fin m → ℕ)
    (lam : Fin K → Fin m → ℝ) (dt : ℝ) : ℝ :=
  ∏ k : Fin K, ∏ i : Fin m,
    ((lam k i * dt) ^ (ΔN k i) / (Nat.factorial (ΔN k i) : ℝ)) * Real.exp (-lam k i * dt)

lemma poissonCountLikelihood_def {K m : ℕ} (ΔN : Fin K → Fin m → ℕ)
    (lam : Fin K → Fin m → ℝ) (dt : ℝ) :
    poissonCountLikelihood ΔN lam dt =
      ∏ k : Fin K, ∏ i : Fin m,
        ((lam k i * dt) ^ (ΔN k i) / (Nat.factorial (ΔN k i) : ℝ)) * Real.exp (-lam k i * dt) :=
  rfl

/-- Parameter-dependent part of the multivariate Poisson count log-likelihood:
$\sum_{k, i} (\Delta N_k^i \log(\lambda_k^i) - \delta t \lambda_k^i)$. -/
noncomputable def poissonCountLogLikelihood {K m : ℕ} (ΔN : Fin K → Fin m → ℕ)
    (lam : Fin K → Fin m → ℝ) (dt : ℝ) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin m, ((ΔN k i : ℝ) * Real.log (lam k i) - dt * lam k i)

lemma poissonCountLogLikelihood_def {K m : ℕ} (ΔN : Fin K → Fin m → ℕ)
    (lam : Fin K → Fin m → ℝ) (dt : ℝ) :
    poissonCountLogLikelihood ΔN lam dt =
      ∑ k : Fin K, ∑ i : Fin m, ((ΔN k i : ℝ) * Real.log (lam k i) - dt * lam k i) :=
  rfl

/-- Intensity-independent constant $\mathcal{C}$ in the Poisson count log-likelihood:
$\sum_{k, i} (\Delta N_k^i \log \delta t - \log(\Delta N_k^i !))$. -/
noncomputable def poissonCountLogLikelihoodConst {K m : ℕ} (ΔN : Fin K → Fin m → ℕ)
    (dt : ℝ) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin m,
    ((ΔN k i : ℝ) * Real.log dt - Real.log (Nat.factorial (ΔN k i) : ℝ))

lemma poissonCountLogLikelihoodConst_def {K m : ℕ} (ΔN : Fin K → Fin m → ℕ) (dt : ℝ) :
    poissonCountLogLikelihoodConst ΔN dt =
      ∑ k : Fin K, ∑ i : Fin m,
        ((ΔN k i : ℝ) * Real.log dt - Real.log (Nat.factorial (ΔN k i) : ℝ)) :=
  rfl

/-- Single-node Poisson count log-likelihood over `K` time steps. -/
noncomputable def nodePoissonLogLikelihood {K : ℕ} (ΔN : Fin K → ℕ)
    (lam : Fin K → ℝ) (dt : ℝ) : ℝ :=
  ∑ k : Fin K, ((ΔN k : ℝ) * Real.log (lam k) - dt * lam k)

lemma nodePoissonLogLikelihood_def {K : ℕ} (ΔN : Fin K → ℕ) (lam : Fin K → ℝ) (dt : ℝ) :
    nodePoissonLogLikelihood ΔN lam dt =
      ∑ k : Fin K, ((ΔN k : ℝ) * Real.log (lam k) - dt * lam k) :=
  rfl

/-- Exponentiating `poissonCountLogLikelihood ΔN lam dt + poissonCountLogLikelihoodConst ΔN dt`
recovers the exact joint Poisson likelihood `poissonCountLikelihood ΔN lam dt` whenever `0 < dt`
and every intensity `lam k i` is strictly positive. -/
theorem exp_poissonCountLogLikelihood_add_const {K m : ℕ} (ΔN : Fin K → Fin m → ℕ)
    {lam : Fin K → Fin m → ℝ} {dt : ℝ} (hdt : 0 < dt) (hlam : ∀ k i, 0 < lam k i) :
    Real.exp (poissonCountLogLikelihood ΔN lam dt + poissonCountLogLikelihoodConst ΔN dt) =
      poissonCountLikelihood ΔN lam dt := by
  rw [poissonCountLogLikelihood_def, poissonCountLogLikelihoodConst_def,
    poissonCountLikelihood_def, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfac : (0 : ℝ) < (Nat.factorial (ΔN k i) : ℝ) := by exact_mod_cast Nat.factorial_pos (ΔN k i)
  have hprod : 0 < lam k i * dt := mul_pos (hlam k i) hdt
  have hexpr :
      ((ΔN k i : ℝ) * Real.log (lam k i) - dt * lam k i) +
          ((ΔN k i : ℝ) * Real.log dt - Real.log (Nat.factorial (ΔN k i) : ℝ)) =
        ((ΔN k i : ℝ) * Real.log (lam k i * dt) - Real.log (Nat.factorial (ΔN k i) : ℝ)) +
          (-lam k i * dt) := by
    rw [Real.log_mul (hlam k i).ne' hdt.ne']
    ring
  rw [hexpr, Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hprod,
    Real.exp_log hfac]

/-- Nodewise separability: `poissonCountLogLikelihood` swaps the time and node summations into a
sum over nodes `i : Fin m`. -/
theorem poissonCountLogLikelihood_sum_nodes {K m : ℕ} (ΔN : Fin K → Fin m → ℕ)
    (lam : Fin K → Fin m → ℝ) (dt : ℝ) :
    poissonCountLogLikelihood ΔN lam dt =
      ∑ i : Fin m, ∑ k : Fin K, ((ΔN k i : ℝ) * Real.log (lam k i) - dt * lam k i) := by
  rw [poissonCountLogLikelihood_def, Finset.sum_comm]

/-- Expression of the joint Poisson log-likelihood as the sum of nodewise log-likelihoods. -/
theorem poissonCountLogLikelihood_eq_sum_node {K m : ℕ} (ΔN : Fin K → Fin m → ℕ)
    (lam : Fin K → Fin m → ℝ) (dt : ℝ) :
    poissonCountLogLikelihood ΔN lam dt =
      ∑ i : Fin m, nodePoissonLogLikelihood (fun k ↦ ΔN k i) (fun k ↦ lam k i) dt := by
  rw [poissonCountLogLikelihood_sum_nodes]
  rfl

/-- When the intensity at node `i` depends only on the node-specific parameter block `ψ i`,
nodewise maximizers assemble into a joint maximizer of `poissonCountLogLikelihood`. -/
theorem isMaxOn_poissonCountLogLikelihood_of_nodewise {K m : ℕ} {Θ : Type*}
    (ΔN : Fin K → Fin m → ℕ) (lamNode : Fin m → Θ → Fin K → ℝ) (dt : ℝ)
    (S : Fin m → Set Θ) (θHat : Fin m → Θ)
    (hmax : ∀ i : Fin m,
      IsMaxOn (fun θi ↦ nodePoissonLogLikelihood (fun k ↦ ΔN k i) (lamNode i θi) dt)
        (S i) (θHat i)) :
    IsMaxOn (fun ψ : Fin m → Θ ↦ poissonCountLogLikelihood ΔN (fun k i ↦ lamNode i (ψ i) k) dt)
      (Set.pi Set.univ S) θHat := by
  intro ψ hψ
  change poissonCountLogLikelihood ΔN (fun k i ↦ lamNode i (ψ i) k) dt ≤
    poissonCountLogLikelihood ΔN (fun k i ↦ lamNode i (θHat i) k) dt
  rw [poissonCountLogLikelihood_eq_sum_node, poissonCountLogLikelihood_eq_sum_node]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact hmax i (hψ i (Set.mem_univ i))

end PoissonLikelihood

/-! ### 2. EM Minorization and Markov Decomposition -/

section EMMinorization

variable {Θ Ω : Type*} [MeasurableSpace Ω]

/-- Marginal likelihood obtained by integrating the joint complete-data density `p θ` against the
reference measure `ν` over the latent path space `Ω`. -/
noncomputable def marginalLik (p : Θ → Ω → ℝ) (ν : Measure Ω) (θ : Θ) : ℝ :=
  ∫ x, p θ x ∂ν

lemma marginalLik_def (p : Θ → Ω → ℝ) (ν : Measure Ω) (θ : Θ) :
    marginalLik p ν θ = ∫ x, p θ x ∂ν := rfl

/-- Expectation-Maximization surrogate function $\mathcal{Q}(\theta; \theta_{\mathrm{cur}})$
integrating $\log p(\theta, x)$ with respect to the posterior density
$p(\theta_{\mathrm{cur}}, x) / \mathrm{marginalLik}\;p\;\nu\;\theta_{\mathrm{cur}}$. -/
noncomputable def emQFun (p : Θ → Ω → ℝ) (ν : Measure Ω) (θ θCur : Θ) : ℝ :=
  ∫ x, (p θCur x / marginalLik p ν θCur) * Real.log (p θ x) ∂ν

lemma emQFun_def (p : Θ → Ω → ℝ) (ν : Measure Ω) (θ θCur : Θ) :
    emQFun p ν θ θCur = ∫ x, (p θCur x / marginalLik p ν θCur) * Real.log (p θ x) ∂ν := rfl

/-- Fundamental EM minorization inequality: for positive densities with positive integrable
marginals and integrable weighted log-densities, the surrogate increment lower-bounds the
log-marginal-likelihood increment via $\log u \le u - 1$. -/
theorem em_minorization_ineq (p : Θ → Ω → ℝ) (ν : Measure Ω) {θ θCur : Θ}
    (hpθ : ∀ x, 0 < p θ x) (hpCur : ∀ x, 0 < p θCur x)
    (hZ : 0 < marginalLik p ν θ) (hZCur : 0 < marginalLik p ν θCur)
    (hiθ : Integrable (p θ) ν) (hiCur : Integrable (p θCur) ν)
    (hiQθ : Integrable (fun x ↦ (p θCur x / marginalLik p ν θCur) * Real.log (p θ x)) ν)
    (hiQCur : Integrable (fun x ↦ (p θCur x / marginalLik p ν θCur) * Real.log (p θCur x)) ν) :
    emQFun p ν θ θCur - emQFun p ν θCur θCur ≤
      Real.log (marginalLik p ν θ) - Real.log (marginalLik p ν θCur) := by
  let Z := marginalLik p ν θCur
  let Z' := marginalLik p ν θ
  have hpoint : ∀ x : Ω,
      (p θCur x / Z) * Real.log (p θ x) - (p θCur x / Z) * Real.log (p θCur x) ≤
        (p θCur x / Z) * (Real.log Z' - Real.log Z) + (p θ x / Z' - p θCur x / Z) := by
    intro x
    have ha := hpθ x
    have hb := hpCur x
    have hr : 0 < (p θ x * Z) / (p θCur x * Z') := by positivity
    have hlog := Real.log_le_sub_one_of_pos hr
    have hlog_eq :
        Real.log ((p θ x * Z) / (p θCur x * Z')) =
          (Real.log (p θ x) - Real.log (p θCur x)) - (Real.log Z' - Real.log Z) := by
      rw [Real.log_div (mul_pos ha hZCur).ne' (mul_pos hb hZ).ne',
        Real.log_mul ha.ne' hZCur.ne', Real.log_mul hb.ne' hZ.ne']
      ring
    rw [hlog_eq] at hlog
    have hw : 0 ≤ p θCur x / Z := (div_pos hb hZCur).le
    have hmul := mul_le_mul_of_nonneg_left hlog hw
    have hmul_rhs :
        (p θCur x / Z) * ((p θ x * Z) / (p θCur x * Z') - 1) =
          p θ x / Z' - p θCur x / Z := by
      have hZ_ne : Z ≠ 0 := hZCur.ne'
      have hZ'_ne : Z' ≠ 0 := hZ.ne'
      field_simp [hb.ne', hZ_ne, hZ'_ne]
    rw [hmul_rhs] at hmul
    linarith
  have hi_diff : Integrable
      (fun x ↦ (p θCur x / Z) * Real.log (p θ x) - (p θCur x / Z) * Real.log (p θCur x)) ν :=
    hiQθ.sub hiQCur
  have hi_rhs1 : Integrable (fun x ↦ (p θCur x / Z) * (Real.log Z' - Real.log Z)) ν :=
    (hiCur.div_const Z).mul_const (Real.log Z' - Real.log Z)
  have hi_rhs2 : Integrable (fun x ↦ p θ x / Z' - p θCur x / Z) ν :=
    (hiθ.div_const Z').sub (hiCur.div_const Z)
  have hmono := integral_mono hi_diff (hi_rhs1.add hi_rhs2) hpoint
  have hlhs :
      ∫ x, ((p θCur x / Z) * Real.log (p θ x) - (p θCur x / Z) * Real.log (p θCur x)) ∂ν =
        emQFun p ν θ θCur - emQFun p ν θCur θCur :=
    integral_sub hiQθ hiQCur
  have hrhs1 :
      ∫ x, (p θCur x / Z) * (Real.log Z' - Real.log Z) ∂ν = Real.log Z' - Real.log Z := by
    rw [integral_mul_const, integral_div]
    change (Z / Z) * (Real.log Z' - Real.log Z) = Real.log Z' - Real.log Z
    rw [div_self hZCur.ne', one_mul]
  have hrhs2 : ∫ x, (p θ x / Z' - p θCur x / Z) ∂ν = 0 := by
    rw [integral_sub (hiθ.div_const Z') (hiCur.div_const Z), integral_div, integral_div]
    change Z' / Z' - Z / Z = 0
    rw [div_self hZ.ne', div_self hZCur.ne', sub_self]
  simp only [Pi.add_apply] at hmono
  rw [hlhs, integral_add hi_rhs1 hi_rhs2, hrhs1, hrhs2, add_zero] at hmono
  exact hmono

/-- Monotone ascent of the marginal likelihood along any M-step maximizer `θNext` of `emQFun`
over a parameter set `S` containing `θCur`. -/
theorem em_marginalLik_monotone (p : Θ → Ω → ℝ) (ν : Measure Ω) {S : Set Θ} {θCur θNext : Θ}
    (hCurMem : θCur ∈ S) (hmax : IsMaxOn (fun θ ↦ emQFun p ν θ θCur) S θNext)
    (hpNext : ∀ x, 0 < p θNext x) (hpCur : ∀ x, 0 < p θCur x)
    (hZNext : 0 < marginalLik p ν θNext) (hZCur : 0 < marginalLik p ν θCur)
    (hiNext : Integrable (p θNext) ν) (hiCur : Integrable (p θCur) ν)
    (hiQNext : Integrable (fun x ↦ (p θCur x / marginalLik p ν θCur) * Real.log (p θNext x)) ν)
    (hiQCur : Integrable (fun x ↦ (p θCur x / marginalLik p ν θCur) * Real.log (p θCur x)) ν) :
    marginalLik p ν θCur ≤ marginalLik p ν θNext := by
  have hq : emQFun p ν θCur θCur ≤ emQFun p ν θNext θCur := hmax hCurMem
  have hineq := em_minorization_ineq p ν hpNext hpCur hZNext hZCur hiNext hiCur hiQNext hiQCur
  have hlog : Real.log (marginalLik p ν θCur) ≤ Real.log (marginalLik p ν θNext) := by linarith
  exact (Real.log_le_log_iff hZCur hZNext).mp hlog

end EMMinorization

section MarkovDecomposition

variable {Θ X : Type*} {K : ℕ} [MeasurableSpace X]

/-- Time-inhomogeneous Markov decomposition of `emQFun` on latent path space `Fin (K + 1) → X`:
when `p θ x` factors into positive initial, transition, and observation factors, `emQFun` splits
into initial, transition, and observation expectations. -/
theorem em_markov_decomposition_inhomog
    (p : Θ → (Fin (K + 1) → X) → ℝ) (ν : Measure (Fin (K + 1) → X))
    (p₀ : Θ → X → ℝ) (pTrans : Θ → Fin K → X → X → ℝ) (pObs : Θ → Fin K → X → ℝ)
    (θ θCur : Θ)
    (hp_eq : ∀ x : Fin (K + 1) → X,
      p θ x = p₀ θ (x 0) * (∏ k : Fin K, pTrans θ k (x k.succ) (x k.castSucc)) *
        (∏ k : Fin K, pObs θ k (x k.succ)))
    (hp₀ : ∀ x₀, 0 < p₀ θ x₀)
    (hpTrans : ∀ k x₁ x₀, 0 < pTrans θ k x₁ x₀)
    (hpObs : ∀ k xk, 0 < pObs θ k xk)
    (hi₀ : Integrable (fun x ↦ (p θCur x / marginalLik p ν θCur) * Real.log (p₀ θ (x 0))) ν)
    (hiTrans : ∀ k : Fin K, Integrable
      (fun x ↦ (p θCur x / marginalLik p ν θCur) *
        Real.log (pTrans θ k (x k.succ) (x k.castSucc))) ν)
    (hiObs : ∀ k : Fin K, Integrable
      (fun x ↦ (p θCur x / marginalLik p ν θCur) * Real.log (pObs θ k (x k.succ))) ν) :
    emQFun p ν θ θCur =
      (∫ x, (p θCur x / marginalLik p ν θCur) * Real.log (p₀ θ (x 0)) ∂ν) +
        (∑ k : Fin K, ∫ x, (p θCur x / marginalLik p ν θCur) *
          Real.log (pTrans θ k (x k.succ) (x k.castSucc)) ∂ν) +
        (∑ k : Fin K, ∫ x, (p θCur x / marginalLik p ν θCur) *
          Real.log (pObs θ k (x k.succ)) ∂ν) := by
  let w : (Fin (K + 1) → X) → ℝ := fun x ↦ p θCur x / marginalLik p ν θCur
  have hpoint : ∀ x : Fin (K + 1) → X,
      w x * Real.log (p θ x) =
        w x * Real.log (p₀ θ (x 0)) +
          (∑ k : Fin K, w x * Real.log (pTrans θ k (x k.succ) (x k.castSucc))) +
          (∑ k : Fin K, w x * Real.log (pObs θ k (x k.succ))) := by
    intro x
    have h0pos : 0 < p₀ θ (x 0) := hp₀ (x 0)
    have hTpos : 0 < ∏ k : Fin K, pTrans θ k (x k.succ) (x k.castSucc) :=
      Finset.prod_pos fun k _ ↦ hpTrans k (x k.succ) (x k.castSucc)
    have hOpos : 0 < ∏ k : Fin K, pObs θ k (x k.succ) :=
      Finset.prod_pos fun k _ ↦ hpObs k (x k.succ)
    have hTne : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        pTrans θ k (x k.succ) (x k.castSucc) ≠ 0 :=
      fun k _ ↦ (hpTrans k (x k.succ) (x k.castSucc)).ne'
    have hOne : ∀ k ∈ (Finset.univ : Finset (Fin K)), pObs θ k (x k.succ) ≠ 0 :=
      fun k _ ↦ (hpObs k (x k.succ)).ne'
    rw [hp_eq x, Real.log_mul (mul_pos h0pos hTpos).ne' hOpos.ne',
      Real.log_mul h0pos.ne' hTpos.ne', Real.log_prod hTne, Real.log_prod hOne,
      mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hiTsum : Integrable
      (fun x ↦ ∑ k : Fin K, w x * Real.log (pTrans θ k (x k.succ) (x k.castSucc))) ν :=
    integrable_finsetSum Finset.univ fun k _ ↦ hiTrans k
  have hiOsum : Integrable
      (fun x ↦ ∑ k : Fin K, w x * Real.log (pObs θ k (x k.succ))) ν :=
    integrable_finsetSum Finset.univ fun k _ ↦ hiObs k
  rw [emQFun_def]
  change ∫ x, w x * Real.log (p θ x) ∂ν = _
  simp_rw [hpoint]
  have hsum :
      ∫ x, (w x * Real.log (p₀ θ (x 0)) +
          ∑ k : Fin K, w x * Real.log (pTrans θ k (x k.succ) (x k.castSucc)) +
          ∑ k : Fin K, w x * Real.log (pObs θ k (x k.succ))) ∂ν =
        (∫ x, w x * Real.log (p₀ θ (x 0)) ∂ν) +
          (∫ x, ∑ k : Fin K, w x * Real.log (pTrans θ k (x k.succ) (x k.castSucc)) ∂ν) +
          (∫ x, ∑ k : Fin K, w x * Real.log (pObs θ k (x k.succ)) ∂ν) := by
    rw [integral_add (f := fun x ↦ w x * Real.log (p₀ θ (x 0)) +
          ∑ k : Fin K, w x * Real.log (pTrans θ k (x k.succ) (x k.castSucc)))
        (g := fun x ↦ ∑ k : Fin K, w x * Real.log (pObs θ k (x k.succ)))
        (hi₀.add hiTsum) hiOsum,
      integral_add (f := fun x ↦ w x * Real.log (p₀ θ (x 0)))
        (g := fun x ↦ ∑ k : Fin K, w x * Real.log (pTrans θ k (x k.succ) (x k.castSucc)))
        hi₀ hiTsum]
  rw [hsum, integral_finsetSum Finset.univ (fun k _ ↦ hiTrans k),
    integral_finsetSum Finset.univ (fun k _ ↦ hiObs k)]

/-- First-order Markov decomposition of `emQFun` on latent path space `Fin (K + 1) → X`:
`emQFun p ν θ θCur = Q₀ + Q_x + Q_obs`. -/
theorem em_markov_decomposition
    (p : Θ → (Fin (K + 1) → X) → ℝ) (ν : Measure (Fin (K + 1) → X))
    (p₀ : Θ → X → ℝ) (pTrans : Θ → X → X → ℝ) (pObs : Θ → X → ℝ) (θ θCur : Θ)
    (hp_eq : ∀ x : Fin (K + 1) → X,
      p θ x = p₀ θ (x 0) * (∏ k : Fin K, pTrans θ (x k.succ) (x k.castSucc)) *
        (∏ k : Fin K, pObs θ (x k.succ)))
    (hp₀ : ∀ x₀, 0 < p₀ θ x₀)
    (hpTrans : ∀ x₁ x₀, 0 < pTrans θ x₁ x₀)
    (hpObs : ∀ xk, 0 < pObs θ xk)
    (hi₀ : Integrable (fun x ↦ (p θCur x / marginalLik p ν θCur) * Real.log (p₀ θ (x 0))) ν)
    (hiTrans : ∀ k : Fin K, Integrable
      (fun x ↦ (p θCur x / marginalLik p ν θCur) *
        Real.log (pTrans θ (x k.succ) (x k.castSucc))) ν)
    (hiObs : ∀ k : Fin K, Integrable
      (fun x ↦ (p θCur x / marginalLik p ν θCur) * Real.log (pObs θ (x k.succ))) ν) :
    emQFun p ν θ θCur =
      (∫ x, (p θCur x / marginalLik p ν θCur) * Real.log (p₀ θ (x 0)) ∂ν) +
        (∑ k : Fin K, ∫ x, (p θCur x / marginalLik p ν θCur) *
          Real.log (pTrans θ (x k.succ) (x k.castSucc)) ∂ν) +
        (∑ k : Fin K, ∫ x, (p θCur x / marginalLik p ν θCur) *
          Real.log (pObs θ (x k.succ)) ∂ν) :=
  em_markov_decomposition_inhomog p ν p₀ (fun t _ x₁ x₀ ↦ pTrans t x₁ x₀)
    (fun t _ xk ↦ pObs t xk) θ θCur hp_eq hp₀ (fun _ ↦ hpTrans) (fun _ ↦ hpObs)
    hi₀ hiTrans hiObs

/-- Marginal-distribution form of `em_markov_decomposition`: letting `μSmooth` be the posterior
smoothing measure with density `p θCur x / marginalLik p ν θCur` relative to `ν`, `emQFun`
equals the sum of expectations under the initial, pairwise consecutive, and single-time pushforward
marginals of `μSmooth`. -/
theorem em_markov_decomposition_marginal
    (p : Θ → (Fin (K + 1) → X) → ℝ) (ν : Measure (Fin (K + 1) → X))
    (p₀ : Θ → X → ℝ) (pTrans : Θ → X → X → ℝ) (pObs : Θ → X → ℝ) (θ θCur : Θ)
    (hp_eq : ∀ x : Fin (K + 1) → X,
      p θ x = p₀ θ (x 0) * (∏ k : Fin K, pTrans θ (x k.succ) (x k.castSucc)) *
        (∏ k : Fin K, pObs θ (x k.succ)))
    (hp₀ : ∀ x₀, 0 < p₀ θ x₀)
    (hpTrans : ∀ x₁ x₀, 0 < pTrans θ x₁ x₀)
    (hpObs : ∀ xk, 0 < pObs θ xk)
    (hpCur_nonneg : ∀ x, 0 ≤ p θCur x)
    (hZCur : 0 < marginalLik p ν θCur)
    (hw_meas : AEMeasurable (fun x ↦ p θCur x / marginalLik p ν θCur) ν)
    (hm₀ : AEStronglyMeasurable (fun x₀ ↦ Real.log (p₀ θ x₀))
      ((ν.withDensity (fun x ↦ ENNReal.ofReal (p θCur x / marginalLik p ν θCur))).map
        (fun x ↦ x 0)))
    (hmTrans : ∀ k : Fin K, AEStronglyMeasurable (fun q : X × X ↦ Real.log (pTrans θ q.1 q.2))
      ((ν.withDensity (fun x ↦ ENNReal.ofReal (p θCur x / marginalLik p ν θCur))).map
        (fun x ↦ (x k.succ, x k.castSucc))))
    (hmObs : ∀ k : Fin K, AEStronglyMeasurable (fun xk ↦ Real.log (pObs θ xk))
      ((ν.withDensity (fun x ↦ ENNReal.ofReal (p θCur x / marginalLik p ν θCur))).map
        (fun x ↦ x k.succ)))
    (hi₀ : Integrable (fun x ↦ (p θCur x / marginalLik p ν θCur) * Real.log (p₀ θ (x 0))) ν)
    (hiTrans : ∀ k : Fin K, Integrable
      (fun x ↦ (p θCur x / marginalLik p ν θCur) *
        Real.log (pTrans θ (x k.succ) (x k.castSucc))) ν)
    (hiObs : ∀ k : Fin K, Integrable
      (fun x ↦ (p θCur x / marginalLik p ν θCur) * Real.log (pObs θ (x k.succ))) ν) :
    let μSmooth := ν.withDensity (fun x ↦ ENNReal.ofReal (p θCur x / marginalLik p ν θCur))
    emQFun p ν θ θCur =
      (∫ x₀, Real.log (p₀ θ x₀) ∂(μSmooth.map fun x ↦ x 0)) +
        (∑ k : Fin K,
          ∫ q : X × X, Real.log (pTrans θ q.1 q.2)
            ∂(μSmooth.map fun x ↦ (x k.succ, x k.castSucc))) +
        (∑ k : Fin K, ∫ xk, Real.log (pObs θ xk) ∂(μSmooth.map fun x ↦ x k.succ)) := by
  intro μSmooth
  let w : (Fin (K + 1) → X) → ℝ := fun x ↦ p θCur x / marginalLik p ν θCur
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ div_nonneg (hpCur_nonneg x) hZCur.le
  have hof_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (w x)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hw_meas
  have hof_top : ∀ᵐ x ∂ν, ENNReal.ofReal (w x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hwd : ∀ f : (Fin (K + 1) → X) → ℝ,
      ∫ x, f x ∂μSmooth = ∫ x, w x * f x ∂ν := fun f ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hof_meas hof_top]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hw_nonneg x), smul_eq_mul]
  have hmap₀ : ∫ x₀, Real.log (p₀ θ x₀) ∂(μSmooth.map fun x ↦ x 0) =
      ∫ x, w x * Real.log (p₀ θ (x 0)) ∂ν := by
    rw [integral_map (measurable_pi_apply 0).aemeasurable hm₀, hwd]
  have hmapT : ∀ k : Fin K,
      ∫ q : X × X, Real.log (pTrans θ q.1 q.2)
          ∂(μSmooth.map fun x ↦ (x k.succ, x k.castSucc)) =
        ∫ x, w x * Real.log (pTrans θ (x k.succ) (x k.castSucc)) ∂ν := fun k ↦ by
    have hmp : Measurable (fun x : Fin (K + 1) → X ↦ (x k.succ, x k.castSucc)) :=
      (measurable_pi_apply k.succ).prodMk (measurable_pi_apply k.castSucc)
    rw [integral_map hmp.aemeasurable (hmTrans k), hwd]
  have hmapO : ∀ k : Fin K,
      ∫ xk, Real.log (pObs θ xk) ∂(μSmooth.map fun x ↦ x k.succ) =
        ∫ x, w x * Real.log (pObs θ (x k.succ)) ∂ν := fun k ↦ by
    rw [integral_map (measurable_pi_apply k.succ).aemeasurable (hmObs k), hwd]
  rw [hmap₀]
  simp_rw [hmapT, hmapO]
  exact em_markov_decomposition p ν p₀ pTrans pObs θ θCur hp_eq hp₀ hpTrans hpObs
    hi₀ hiTrans hiObs

end MarkovDecomposition

/-! ### 3. LGCP, Logistic LGCP, and Multivariate LGCP -/

section LGCPModels

/-- Deterministic excitation component $g_k$ of the univariate LGCP model, satisfying
$g_{k+1} = (1 - \omega_2 \delta t) g_k + \alpha \Delta N_k$. -/
def lgcpDeterministicG (g₀ ω₂ α dt : ℝ) (ΔN : ℕ → ℕ) : ℕ → ℝ
  | 0 => g₀
  | k + 1 => (1 - ω₂ * dt) * lgcpDeterministicG g₀ ω₂ α dt ΔN k + α * (ΔN k : ℝ)

@[simp, grind =]
lemma lgcpDeterministicG_zero (g₀ ω₂ α dt : ℝ) (ΔN : ℕ → ℕ) :
    lgcpDeterministicG g₀ ω₂ α dt ΔN 0 = g₀ := rfl

@[simp, grind =]
lemma lgcpDeterministicG_succ (g₀ ω₂ α dt : ℝ) (ΔN : ℕ → ℕ) (k : ℕ) :
    lgcpDeterministicG g₀ ω₂ α dt ΔN (k + 1) =
      (1 - ω₂ * dt) * lgcpDeterministicG g₀ ω₂ α dt ΔN k + α * (ΔN k : ℝ) := rfl

/-- Nonnegativity of `lgcpDeterministicG` when `0 ≤ 1 - ω₂ * dt`, `0 ≤ α`, and `0 ≤ g₀`. -/
theorem lgcpDeterministicG_nonneg {g₀ ω₂ α dt : ℝ} {ΔN : ℕ → ℕ}
    (hr : 0 ≤ 1 - ω₂ * dt) (hα : 0 ≤ α) (hg₀ : 0 ≤ g₀) (k : ℕ) :
    0 ≤ lgcpDeterministicG g₀ ω₂ α dt ΔN k := by
  induction k with
  | zero => exact hg₀
  | succ k ih =>
    rw [lgcpDeterministicG_succ]
    exact add_nonneg (mul_nonneg hr ih) (mul_nonneg hα (Nat.cast_nonneg (ΔN k)))

/-- Closed-form geometric convolution formula for `lgcpDeterministicG`. -/
theorem lgcpDeterministicG_eq_closed_form (g₀ ω₂ α dt : ℝ) (ΔN : ℕ → ℕ) (k : ℕ) :
    lgcpDeterministicG g₀ ω₂ α dt ΔN k =
      (1 - ω₂ * dt) ^ k * g₀ +
        ∑ j ∈ Finset.range k, (1 - ω₂ * dt) ^ (k - 1 - j) * (α * (ΔN j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lgcpDeterministicG_succ, ih, Finset.sum_range_succ]
    have hsum :
        (1 - ω₂ * dt) *
            ∑ j ∈ Finset.range k, (1 - ω₂ * dt) ^ (k - 1 - j) * (α * (ΔN j : ℝ)) =
          ∑ j ∈ Finset.range k, (1 - ω₂ * dt) ^ (k - j) * (α * (ΔN j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      have hexp : k - 1 - j + 1 = k - j := by omega
      rw [← mul_assoc, ← pow_succ', hexp]
    have hlast : (1 - ω₂ * dt) ^ (k - k) * (α * (ΔN k : ℝ)) = α * (ΔN k : ℝ) := by simp
    simp only [Nat.add_sub_cancel]
    rw [mul_add, ← mul_assoc, ← pow_succ', hsum, hlast]
    ring

/-- Logistic link function $h(z) = A / (1 + B e^{-z})$ used in the logistic LGCP model to bound
conditional intensities above by $A$. -/
noncomputable def logisticLink (A B z : ℝ) : ℝ :=
  A / (1 + B * Real.exp (-z))

lemma logisticLink_def (A B z : ℝ) :
    logisticLink A B z = A / (1 + B * Real.exp (-z)) := rfl

/-- Positivity of `logisticLink A B z` whenever `0 < A` and `0 < B`. -/
theorem logisticLink_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (z : ℝ) :
    0 < logisticLink A B z := by
  rw [logisticLink_def]
  have hden : 0 < 1 + B * Real.exp (-z) := by positivity
  exact div_pos hA hden

/-- Strict upper bound `logisticLink A B z < A` whenever `0 < A` and `0 < B`. -/
theorem logisticLink_lt {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (z : ℝ) :
    logisticLink A B z < A := by
  rw [logisticLink_def]
  have hgt : 1 < 1 + B * Real.exp (-z) := by
    linarith [mul_pos hB (Real.exp_pos (-z))]
  exact div_lt_self hA hgt

/-- Strict monotonicity of `logisticLink A B` in `z` whenever `0 < A` and `0 < B`. -/
theorem logisticLink_strictMono {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictMono (logisticLink A B) := by
  intro z₁ z₂ hz
  rw [logisticLink_def, logisticLink_def]
  have hexp : Real.exp (-z₂) < Real.exp (-z₁) := Real.exp_lt_exp.mpr (neg_lt_neg hz)
  have hden_pos : 0 < 1 + B * Real.exp (-z₂) := by positivity
  have hden_lt : 1 + B * Real.exp (-z₂) < 1 + B * Real.exp (-z₁) := by
    linarith [mul_lt_mul_of_pos_left hexp hB]
  exact div_lt_div_of_pos_left hA hden_pos hden_lt

/-- Logistic LGCP conditional intensity $\lambda = h(\exp(x) + g)$. -/
noncomputable def logisticLgcpIntensity (A B x g : ℝ) : ℝ :=
  logisticLink A B (Real.exp x + g)

lemma logisticLgcpIntensity_def (A B x g : ℝ) :
    logisticLgcpIntensity A B x g = logisticLink A B (Real.exp x + g) := rfl

/-- Bounds $0 < \lambda < A$ for the logistic LGCP intensity when $A > 0$ and $B > 0$. -/
theorem logisticLgcpIntensity_bounds {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (x g : ℝ) :
    0 < logisticLgcpIntensity A B x g ∧ logisticLgcpIntensity A B x g < A :=
  ⟨logisticLink_pos hA hB (Real.exp x + g), logisticLink_lt hA hB (Real.exp x + g)⟩

/-- Deterministic drift $\Psi_x^i(x)$ of node `i` in the multivariate network LGCP with
diffusion strengths `η`, decay rates `ω₁`, baseline means `μ`, and step size `dt`. -/
def multivariateLgcpDrift {m : ℕ} (η ω₁ μ : Fin m → ℝ) (dt : ℝ)
    (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ((1 - η i) * x i + η i * ∑ j ∈ Finset.univ.erase i, x j) * (1 - ω₁ i * dt) +
    ω₁ i * μ i * dt

lemma multivariateLgcpDrift_def {m : ℕ} (η ω₁ μ : Fin m → ℝ) (dt : ℝ)
    (x : Fin m → ℝ) (i : Fin m) :
    multivariateLgcpDrift η ω₁ μ dt x i =
      ((1 - η i) * x i + η i * ∑ j ∈ Finset.univ.erase i, x j) * (1 - ω₁ i * dt) +
        ω₁ i * μ i * dt := rfl

/-- One-step state transition $x_{k+1}^i$ of the multivariate network LGCP with noise scales
`eps` and standard-normal innovations `ζ`. -/
noncomputable def multivariateLgcpState {m : ℕ} (η ω₁ μ eps : Fin m → ℝ) (dt : ℝ)
    (x ζ : Fin m → ℝ) (i : Fin m) : ℝ :=
  multivariateLgcpDrift η ω₁ μ dt x i + eps i * Real.sqrt dt * ζ i

lemma multivariateLgcpState_def {m : ℕ} (η ω₁ μ eps : Fin m → ℝ) (dt : ℝ)
    (x ζ : Fin m → ℝ) (i : Fin m) :
    multivariateLgcpState η ω₁ μ eps dt x ζ i =
      multivariateLgcpDrift η ω₁ μ dt x i + eps i * Real.sqrt dt * ζ i := rfl

/-- When `η i = 0` for all `i`, node `i`'s next state depends on the state vector `x` solely
through its own component `x i`. -/
theorem multivariateLgcpState_eq_of_eta_zero {m : ℕ} {η ω₁ μ eps : Fin m → ℝ} {dt : ℝ}
    (hη : ∀ i, η i = 0) {x y ζ : Fin m → ℝ} (i : Fin m) (hxy : x i = y i) :
    multivariateLgcpState η ω₁ μ eps dt x ζ i = multivariateLgcpState η ω₁ μ eps dt y ζ i := by
  simp only [multivariateLgcpState_def, multivariateLgcpDrift_def, hη i, sub_zero, one_mul,
    zero_mul, add_zero, hxy]

/-- Explicit decoupled univariate LGCP transition formula at node `i` when `η i = 0`. -/
theorem multivariateLgcpState_decoupled_of_eta_zero {m : ℕ} {η ω₁ μ eps : Fin m → ℝ}
    {dt : ℝ} (hη : ∀ i, η i = 0) (x ζ : Fin m → ℝ) (i : Fin m) :
    multivariateLgcpState η ω₁ μ eps dt x ζ i =
      (1 - ω₁ i * dt) * x i + ω₁ i * μ i * dt + eps i * Real.sqrt dt * ζ i := by
  simp only [multivariateLgcpState_def, multivariateLgcpDrift_def, hη i, sub_zero, one_mul,
    zero_mul, add_zero]
  ring

end LGCPModels

/-! ### 4. Appendix B Normal Equations and Gaussian Noise-Scale MLE -/

section AppendixB

/-- Two-column design matrix $\mathbf{A} \in \mathbb{R}^{(N_s K) \times 2}$ assembling
`(ℓ, k) ↦ [x ℓ k.castSucc, dt]` from smoothed LGCP state paths. -/
def lgcpDesignMatrix {Ns K : ℕ} (x : Fin Ns → Fin (K + 1) → ℝ) (dt : ℝ) :
    Matrix (Fin Ns × Fin K) (Fin 2) ℝ :=
  Matrix.of fun r ↦ ![x r.1 r.2.castSucc, dt]

lemma lgcpDesignMatrix_def {Ns K : ℕ} (x : Fin Ns → Fin (K + 1) → ℝ) (dt : ℝ) :
    lgcpDesignMatrix x dt = Matrix.of fun r ↦ ![x r.1 r.2.castSucc, dt] := rfl

@[simp, grind =]
lemma lgcpDesignMatrix_apply_zero {Ns K : ℕ} (x : Fin Ns → Fin (K + 1) → ℝ) (dt : ℝ)
    (r : Fin Ns × Fin K) :
    lgcpDesignMatrix x dt r 0 = x r.1 r.2.castSucc := rfl

@[simp, grind =]
lemma lgcpDesignMatrix_apply_one {Ns K : ℕ} (x : Fin Ns → Fin (K + 1) → ℝ) (dt : ℝ)
    (r : Fin Ns × Fin K) :
    lgcpDesignMatrix x dt r 1 = dt := rfl

@[simp, grind =]
lemma lgcpDesignMatrix_mulVec {Ns K : ℕ} (x : Fin Ns → Fin (K + 1) → ℝ) (dt : ℝ)
    (v : Fin 2 → ℝ) (r : Fin Ns × Fin K) :
    (lgcpDesignMatrix x dt *ᵥ v) r = v 0 * x r.1 r.2.castSucc + v 1 * dt := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lgcpDesignMatrix_apply_zero,
    lgcpDesignMatrix_apply_one]
  ring

/-- Response vector $\mathbf{y} \in \mathbb{R}^{N_s K}$ collecting forward states
`(ℓ, k) ↦ x ℓ k.succ`. -/
def lgcpTargetVector {Ns K : ℕ} (x : Fin Ns → Fin (K + 1) → ℝ) : Fin Ns × Fin K → ℝ :=
  fun r ↦ x r.1 r.2.succ

lemma lgcpTargetVector_def {Ns K : ℕ} (x : Fin Ns → Fin (K + 1) → ℝ) :
    lgcpTargetVector x = fun r ↦ x r.1 r.2.succ := rfl

@[simp, grind =]
lemma lgcpTargetVector_apply {Ns K : ℕ} (x : Fin Ns → Fin (K + 1) → ℝ) (r : Fin Ns × Fin K) :
    lgcpTargetVector x r = x r.1 r.2.succ := rfl

/-- Identification of the LGCP quadratic state-transition sum of squares with
$\|\mathbf{y} - \mathbf{A} \mathbf{z}\|^2$ for $\mathbf{z} = [1 - \omega_1 \delta t,
\omega_1 \mu]^{\mathsf{T}}$. -/
theorem qx_sum_sq_eq_norm_sq {Ns K : ℕ} (x : Fin Ns → Fin (K + 1) → ℝ) (ω₁ μ dt : ℝ) :
    ∑ ℓ : Fin Ns, ∑ k : Fin K,
        (x ℓ k.succ - ((1 - ω₁ * dt) * x ℓ k.castSucc + (ω₁ * μ) * dt)) ^ 2 =
      ∑ r : Fin Ns × Fin K,
        (lgcpTargetVector x r -
          (lgcpDesignMatrix x dt *ᵥ ![1 - ω₁ * dt, ω₁ * μ]) r) ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Unconditional normal-equation characterization of global least-squares minimizers:
`z` minimizes `w ↦ ∑ r, (y r - (A *ᵥ w) r) ^ 2` over `Set.univ` if and only if
`(Aᵀ * A) *ᵥ z = Aᵀ *ᵥ y`. -/
theorem sq_norm_sub_mulVec_min_iff_normal_eq {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℝ) (y : R → ℝ) (z : C → ℝ) :
    IsMinOn (fun w ↦ ∑ r : R, (y r - (A *ᵥ w) r) ^ 2) Set.univ z ↔
      (Aᵀ * A) *ᵥ z = Aᵀ *ᵥ y := by
  have hobj : (fun w ↦ ∑ r : R, (y r - (A *ᵥ w) r) ^ 2) = ProbabilityTheory.olsObjective A y :=
    funext fun w ↦ (ProbabilityTheory.olsObjective_def A y w).symm
  rw [hobj, ← ProbabilityTheory.gramMatrix_def A]
  exact ProbabilityTheory.isMinOn_olsObjective_iff_normalEq A y z

/-- Unique closed-form least-squares minimizer `(Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)` whenever `Aᵀ * A`
is invertible (`IsUnit (Aᵀ * A)`). -/
theorem sq_norm_sub_mulVec_min_iff_eq_inv_of_isUnit
    {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    {A : Matrix R C ℝ} (hA : IsUnit (Aᵀ * A)) (y : R → ℝ) (z : C → ℝ) :
    IsMinOn (fun w ↦ ∑ r : R, (y r - (A *ᵥ w) r) ^ 2) Set.univ z ↔
      z = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) := by
  have hobj : (fun w ↦ ∑ r : R, (y r - (A *ᵥ w) r) ^ 2) = ProbabilityTheory.olsObjective A y :=
    funext fun w ↦ (ProbabilityTheory.olsObjective_def A y w).symm
  have hdet : IsUnit (ProbabilityTheory.gramMatrix A).det := by
    rw [ProbabilityTheory.gramMatrix_def, ← Matrix.isUnit_iff_isUnit_det]
    exact hA
  rw [hobj, ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hdet y z,
    ProbabilityTheory.multipleOlsEstimate_def, ProbabilityTheory.gramMatrix_def]

/-- Exact recovery of `(ω₁, μ)` from regression coefficients `(β, γ) = (1 - ω₁ * dt, ω₁ * μ)`
whenever `dt ≠ 0` and `β ≠ 1`. -/
theorem lgcp_recover_params {ω₁ μ dt β γ : ℝ} (hdt : dt ≠ 0) (hβ : β ≠ 1) :
    (β = 1 - ω₁ * dt ∧ γ = ω₁ * μ) ↔
      (ω₁ = (1 - β) / dt ∧ μ = γ * dt / (1 - β)) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  constructor
  · rintro ⟨rfl, rfl⟩
    have hω₁_dt : ω₁ * dt ≠ 0 := by
      have : 1 - (1 - ω₁ * dt) = ω₁ * dt := by ring
      rwa [← this]
    have hω₁ : ω₁ ≠ 0 := left_ne_zero_of_mul hω₁_dt
    refine ⟨?_, ?_⟩
    · field_simp [hdt]
      ring
    · field_simp [hω₁, hdt]
      ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · field_simp [hdt]
      ring
    · field_simp [hdt, h1β]

/-- Positivity of the recovered parameters `(ω₁, μ)` when `0 < dt`, `β < 1`, and `0 < γ`. -/
theorem lgcp_recover_params_pos {dt β γ : ℝ} (hdt : 0 < dt) (hβ : β < 1) (hγ : 0 < γ) :
    0 < (1 - β) / dt ∧ 0 < γ * dt / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  exact ⟨div_pos h1β hdt, div_pos (mul_pos hγ hdt) h1β⟩

private lemma gaussian_noise_scale_obj_identity {S N dt : ℝ} {K : ℕ}
    (hS : 0 < S) (hN : 0 < N) (hdt : 0 < dt) (hK : 0 < K)
    {e eps₀ : ℝ} (he : 0 < e) (heps₀ : eps₀ ^ 2 = S / (N * K * dt)) :
    (-(S / (2 * N * e ^ 2 * dt)) - (K : ℝ) * Real.log e) -
        (-(S / (2 * N * eps₀ ^ 2 * dt)) - (K : ℝ) * Real.log eps₀) =
      ((K : ℝ) / 2) * (Real.log (eps₀ ^ 2 / e ^ 2) - (eps₀ ^ 2 / e ^ 2 - 1)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have heps₀_pos : 0 < eps₀ ^ 2 := by
    rw [heps₀]
    positivity
  have heps₀_ne : eps₀ ≠ 0 := fun h ↦ by simp [h] at heps₀_pos
  have hS_eq : S = (K : ℝ) * eps₀ ^ 2 * N * dt := by
    rw [heps₀]
    field_simp [hN.ne', hKpos.ne', hdt.ne']
  have hlog : Real.log (eps₀ ^ 2 / e ^ 2) = 2 * (Real.log eps₀ - Real.log e) := by
    rw [Real.log_div heps₀_pos.ne' (sq_pos_of_pos he).ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog, hS_eq]
  field_simp [hN.ne', hKpos.ne', hdt.ne', he.ne', heps₀_ne]
  ring

/-- Global maximization of the Gaussian state-noise log-likelihood objective
`e ↦ -(S / (2 * N * e ^ 2 * dt)) - K * Real.log e` on `Set.Ioi 0`: an `eps > 0` is a global
maximizer if and only if `eps ^ 2 = S / (N * K * dt)`. -/
theorem gaussian_noise_scale_sq_mle {S N dt : ℝ} {K : ℕ}
    (hS : 0 < S) (hN : 0 < N) (hdt : 0 < dt) (hK : 0 < K)
    {eps : ℝ} (heps : eps ∈ Set.Ioi 0) :
    IsMaxOn (fun e ↦ -(S / (2 * N * e ^ 2 * dt)) - (K : ℝ) * Real.log e) (Set.Ioi 0) eps ↔
      eps ^ 2 = S / (N * K * dt) := by
  let f : ℝ → ℝ := fun e ↦ -(S / (2 * N * e ^ 2 * dt)) - (K : ℝ) * Real.log e
  let eps₀ : ℝ := Real.sqrt (S / (N * K * dt))
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have htarget_pos : 0 < S / (N * K * dt) := by positivity
  have heps₀_pos : 0 < eps₀ := Real.sqrt_pos.mpr htarget_pos
  have heps₀_sq : eps₀ ^ 2 = S / (N * K * dt) := Real.sq_sqrt htarget_pos.le
  have hle : ∀ e ∈ Set.Ioi 0, f e ≤ f eps₀ := fun e he ↦ by
    have he_pos : 0 < e := he
    have hu : 0 < eps₀ ^ 2 / e ^ 2 := by positivity
    have hdiff := gaussian_noise_scale_obj_identity hS hN hdt hK he_pos heps₀_sq
    have hlog := Real.log_le_sub_one_of_pos hu
    have hle_zero : ((K : ℝ) / 2) * (Real.log (eps₀ ^ 2 / e ^ 2) - (eps₀ ^ 2 / e ^ 2 - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hlog)
    change f e - f eps₀ = _ at hdiff
    linarith
  constructor
  · intro hmax
    have hge : f eps₀ ≤ f eps := hmax heps₀_pos
    have hdiff := gaussian_noise_scale_obj_identity hS hN hdt hK heps heps₀_sq
    have hzero : Real.log (eps₀ ^ 2 / eps ^ 2) - (eps₀ ^ 2 / eps ^ 2 - 1) = 0 := by
      have hK2 : (0 : ℝ) < (K : ℝ) / 2 := by positivity
      have hmul0 : ((K : ℝ) / 2) *
          (Real.log (eps₀ ^ 2 / eps ^ 2) - (eps₀ ^ 2 / eps ^ 2 - 1)) = 0 := by
        change f eps - f eps₀ = _ at hdiff
        have hle_eps : f eps ≤ f eps₀ := hle eps heps
        linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hK2.ne'
    have hu_one : eps₀ ^ 2 / eps ^ 2 = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos (sq_pos_of_pos heps₀_pos)
        (sq_pos_of_pos heps)) hne
      linarith
    have hsq : eps ^ 2 = eps₀ ^ 2 := by
      have := (div_eq_one_iff_eq (sq_pos_of_pos heps).ne').mp hu_one
      exact this.symm
    exact hsq.trans heps₀_sq
  · intro hsq e he
    have heps_eq : eps = eps₀ := by
      have hsq_eq : eps ^ 2 = eps₀ ^ 2 := hsq.trans heps₀_sq.symm
      exact (sq_eq_sq₀ (Set.mem_Ioi.mp heps).le heps₀_pos.le).mp hsq_eq
    change f e ≤ f eps
    rw [heps_eq]
    exact hle e he

/-- Existence and uniqueness of the global maximizer of the Gaussian noise-scale objective on
`Set.Ioi 0`. -/
theorem gaussian_noise_scale_sq_mle_exists_unique {S N dt : ℝ} {K : ℕ}
    (hS : 0 < S) (hN : 0 < N) (hdt : 0 < dt) (hK : 0 < K) :
    ∃! eps ∈ Set.Ioi 0,
      IsMaxOn (fun e ↦ -(S / (2 * N * e ^ 2 * dt)) - (K : ℝ) * Real.log e) (Set.Ioi 0) eps := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have htarget_pos : 0 < S / (N * K * dt) := by positivity
  refine ⟨Real.sqrt (S / (N * K * dt)), ?_, ?_⟩
  · refine ⟨Real.sqrt_pos.mpr htarget_pos, ?_⟩
    exact (gaussian_noise_scale_sq_mle hS hN hdt hK (Real.sqrt_pos.mpr htarget_pos)).mpr
      (Real.sq_sqrt htarget_pos.le)
  · rintro eps ⟨heps_pos, hmax⟩
    have hsq := (gaussian_noise_scale_sq_mle hS hN hdt hK heps_pos).mp hmax
    have hsq0 : Real.sqrt (S / (N * K * dt)) ^ 2 = S / (N * K * dt) :=
      Real.sq_sqrt htarget_pos.le
    exact (sq_eq_sq₀ (Set.mem_Ioi.mp heps_pos).le (Real.sqrt_pos.mpr htarget_pos).le).mp
      (hsq.trans hsq0.symm)

/-- Exact characterization of the global maximizer on `Set.Ioi 0` for the literal Appendix B
surrogate with coefficient `K / 2` on `Real.log e`: the maximizer satisfies
`eps ^ 2 = 2 * S / (N * K * dt)`. -/
theorem appendixB_half_log_mle {S N dt : ℝ} {K : ℕ}
    (hS : 0 < S) (hN : 0 < N) (hdt : 0 < dt) (hK : 0 < K)
    {eps : ℝ} (heps : eps ∈ Set.Ioi 0) :
    IsMaxOn (fun e ↦ -(S / (2 * N * e ^ 2 * dt)) - ((K : ℝ) / 2) * Real.log e)
        (Set.Ioi 0) eps ↔
      eps ^ 2 = 2 * S / (N * K * dt) := by
  have heq :
      (fun e ↦ -(S / (2 * N * e ^ 2 * dt)) - ((K : ℝ) / 2) * Real.log e) =
        fun e ↦ (1 / 2 : ℝ) * (-((2 * S) / (2 * N * e ^ 2 * dt)) - (K : ℝ) * Real.log e) := by
    ext e
    ring
  rw [heq]
  have hpos2S : 0 < 2 * S := by linarith
  have hiff := gaussian_noise_scale_sq_mle hpos2S hN hdt hK heps
  constructor
  · intro hmax
    refine hiff.mp fun e he ↦ ?_
    have hle : (1 / 2 : ℝ) * (-((2 * S) / (2 * N * e ^ 2 * dt)) - (K : ℝ) * Real.log e) ≤
        (1 / 2 : ℝ) * (-((2 * S) / (2 * N * eps ^ 2 * dt)) - (K : ℝ) * Real.log eps) :=
      hmax he
    change -((2 * S) / (2 * N * e ^ 2 * dt)) - (K : ℝ) * Real.log e ≤
        -((2 * S) / (2 * N * eps ^ 2 * dt)) - (K : ℝ) * Real.log eps
    linarith
  · intro hsq e he
    have hle : -((2 * S) / (2 * N * e ^ 2 * dt)) - (K : ℝ) * Real.log e ≤
        -((2 * S) / (2 * N * eps ^ 2 * dt)) - (K : ℝ) * Real.log eps :=
      hiff.mpr (by rw [hsq]) he
    change (1 / 2 : ℝ) * (-((2 * S) / (2 * N * e ^ 2 * dt)) - (K : ℝ) * Real.log e) ≤
        (1 / 2 : ℝ) * (-((2 * S) / (2 * N * eps ^ 2 * dt)) - (K : ℝ) * Real.log eps)
    linarith

/-- Concrete counterexample showing that the displayed Appendix B formula `eps = S / (N * K)`
fails to maximize either the true Gaussian log-likelihood objective or the literal Appendix B
half-log objective when `S = 1, N = 1, K = 1, dt = 1 / 10`. -/
theorem appendixB_eps_formula_counterexample :
    let S : ℝ := 1
    let N : ℝ := 1
    let K : ℕ := 1
    let dt : ℝ := 1 / 10
    let epsAppB : ℝ := S / (N * K)
    epsAppB ∈ Set.Ioi 0 ∧
      ¬ IsMaxOn (fun e ↦ -(S / (2 * N * e ^ 2 * dt)) - (K : ℝ) * Real.log e)
          (Set.Ioi 0) epsAppB ∧
      ¬ IsMaxOn (fun e ↦ -(S / (2 * N * e ^ 2 * dt)) - ((K : ℝ) / 2) * Real.log e)
          (Set.Ioi 0) epsAppB := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [gaussian_noise_scale_sq_mle (by norm_num) (by norm_num) (by norm_num) (by omega)
      (by norm_num)]
    norm_num
  · rw [appendixB_half_log_mle (by norm_num) (by norm_num) (by norm_num) (by omega)
      (by norm_num)]
    norm_num

end AppendixB

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `em_minorization_ineq` and `em_marginalLik_monotone` on a concrete
strictly positive two-point discrete density over `Ω = Bool` with counting measure. -/
theorem em_two_point_witness :
    let p : Bool → Bool → ℝ := fun θ x ↦
      match θ, x with
      | false, false => 1 / 4
      | false, true => 1 / 4
      | true, false => 3 / 4
      | true, true => 1 / 4
    let ν : Measure Bool := Measure.count
    emQFun p ν true false - emQFun p ν false false ≤
      Real.log (marginalLik p ν true) - Real.log (marginalLik p ν false) ∧
      marginalLik p ν false ≤ marginalLik p ν true := by
  intro p ν
  have hp_pos : ∀ θ x, 0 < p θ x := by
    intro θ x
    cases θ <;> cases x <;> norm_num [p]
  have hm_false : marginalLik p ν false = 1 / 2 := by
    rw [marginalLik_def, integral_count]
    norm_num [p]
  have hm_true : marginalLik p ν true = 1 := by
    rw [marginalLik_def, integral_count]
    norm_num [p]
  have hZ_false : 0 < marginalLik p ν false := by rw [hm_false]; norm_num
  have hZ_true : 0 < marginalLik p ν true := by rw [hm_true]; norm_num
  have hi_true : Integrable (p true) ν := Integrable.of_finite
  have hi_false : Integrable (p false) ν := Integrable.of_finite
  have hiQ_true : Integrable
      (fun x ↦ (p false x / marginalLik p ν false) * Real.log (p true x)) ν :=
    Integrable.of_finite
  have hiQ_false : Integrable
      (fun x ↦ (p false x / marginalLik p ν false) * Real.log (p false x)) ν :=
    Integrable.of_finite
  refine ⟨em_minorization_ineq p ν (hp_pos true) (hp_pos false) hZ_true hZ_false
    hi_true hi_false hiQ_true hiQ_false, ?_⟩
  have hmax : IsMaxOn (fun θ ↦ emQFun p ν θ false) Set.univ true := by
    intro θ _
    change emQFun p ν θ false ≤ emQFun p ν true false
    cases θ
    · have hq_false : emQFun p ν false false = Real.log (1 / 4) := by
        rw [emQFun_def, integral_count, hm_false]
        simp only [Fintype.sum_bool, p]
        ring
      have hq_true : emQFun p ν true false =
          (1 / 2 : ℝ) * Real.log (3 / 4) + (1 / 2 : ℝ) * Real.log (1 / 4) := by
        rw [emQFun_def, integral_count, hm_false]
        simp only [Fintype.sum_bool, p]
        ring
      rw [hq_false, hq_true]
      have hlog : Real.log (1 / 4 : ℝ) ≤ Real.log (3 / 4) :=
        Real.log_le_log (by norm_num) (by norm_num)
      linarith
    · exact le_rfl
  exact em_marginalLik_monotone p ν (Set.mem_univ false) hmax (hp_pos true) (hp_pos false)
    hZ_true hZ_false hi_true hi_false hiQ_true hiQ_false

/-- Non-vacuity witness for the Appendix B LGCP normal equations on an explicit `Ns = 1, K = 2`
trajectory `x 0 = ![1, 2, 5 / 2]` with `dt = 1`, establishing invertibility of `Aᵀ * A`, unique
least-squares optimality at `z = ![1 / 2, 3 / 2]`, and recovery `(ω₁, μ) = (1 / 2, 3)`. -/
theorem lgcp_ols_trajectory_witness :
    let x : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![1, 2, 5 / 2]
    let dt : ℝ := 1
    let A := lgcpDesignMatrix x dt
    let y := lgcpTargetVector x
    let z : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    IsUnit (Aᵀ * A) ∧
      IsMinOn (fun w ↦ ∑ r : Fin 1 × Fin 2, (y r - (A *ᵥ w) r) ^ 2) Set.univ z ∧
      z = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) ∧
      (∑ ℓ : Fin 1, ∑ k : Fin 2,
        (x ℓ k.succ - ((1 - (1 / 2) * dt) * x ℓ k.castSucc + ((1 / 2) * 3) * dt)) ^ 2) = 0 ∧
      ((1 / 2 : ℝ) = (1 - z 0) / dt ∧ (3 : ℝ) = z 1 * dt / (1 - z 0)) := by
  intro x dt A y z
  have hgram : Aᵀ * A = !![(5 : ℝ), 3; 3, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, x, dt] <;> norm_num
  have hdet : (Aᵀ * A).det = 1 := by
    rw [hgram, Matrix.det_fin_two]
    norm_num
  have hA : IsUnit (Aᵀ * A) := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
  have hnorm : (Aᵀ * A) *ᵥ z = Aᵀ *ᵥ y := by
    rw [hgram]
    ext i
    fin_cases i <;>
      simp [A, y, z, x, dt, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two] <;> norm_num
  have hmin : IsMinOn (fun w ↦ ∑ r : Fin 1 × Fin 2, (y r - (A *ᵥ w) r) ^ 2) Set.univ z :=
    (sq_norm_sub_mulVec_min_iff_normal_eq A y z).mpr hnorm
  have hz_inv : z = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) :=
    (sq_norm_sub_mulVec_min_iff_eq_inv_of_isUnit hA y z).mp hmin
  have hqx :
      (∑ ℓ : Fin 1, ∑ k : Fin 2,
        (x ℓ k.succ - ((1 - (1 / 2) * dt) * x ℓ k.castSucc + ((1 / 2) * 3) * dt)) ^ 2) = 0 := by
    rw [qx_sum_sq_eq_norm_sq x (1 / 2) 3 dt]
    simp [Fin.sum_univ_two, Fintype.sum_prod_type, x, dt]
    norm_num
  have hrec : (1 / 2 : ℝ) = (1 - z 0) / dt ∧ (3 : ℝ) = z 1 * dt / (1 - z 0) :=
    (lgcp_recover_params (ω₁ := 1 / 2) (μ := 3) (dt := dt) (β := z 0) (γ := z 1)
      (by norm_num [dt]) (by norm_num [z])).mp ⟨by norm_num [z, dt], by norm_num [z]⟩
  exact ⟨hA, hmin, hz_inv, hqx, hrec⟩

end Witnesses

end Papers.arxiv_2504_20758
