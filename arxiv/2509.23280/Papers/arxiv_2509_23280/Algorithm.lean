module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, "Continuous-Time Reinforcement
   Learning for Asset-Liability Management", arXiv:2509.23280 (v2),
   https://arxiv.org/abs/2509.23280, DOI: https://doi.org/10.1145/3768292.3770337. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2509_23280.Problem

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Continuous-Time ALM-RL Algorithm, Score Identities, Projections, and Discretization

Formalizes Section 3 and Section 5.1–5.3 of Yilie Huang, *"Continuous-Time Reinforcement Learning
for Asset–Liability Management"* (`arXiv:2509.23280v2`):

1. **Function parameterization & exact score/entropy derivatives**: quadratic value ansatz
   `J(t, x; θ) = -(1 / 2) k_1(t; θ) x^2 + k_3(t; θ)`, Gaussian policy `𝓝(ϕ₁ x, ϕ₂)`,
   log-density derivative `∂_{ϕ₁} log π = (u - ϕ₁ x) x / ϕ₂`, inverse-variance score
   `∂_{ϕ₂^{-1}} log π = (1 / 2)(ϕ₂ - (u - ϕ₁ x)^2)`, and differential entropy derivative
   `∂_{ϕ₂^{-1}} p = -(1 / 2) ϕ₂`.
2. **Itô TD drift & expected policy-gradient drift identities**: exact Gaussian expectation of
the Itô TD
   integrand weighted by the actor mean and inverse-variance scores, yielding
   `h_1(ϕ₁, ϕ₂; θ) = -l(ϕ₁, ϕ₂; θ)(ϕ₁ - ϕ_1^*)` with
   `l(ϕ₁, ϕ₂; θ) = D^2 ϕ₂ ∫_0^T k_1(t; θ) 𝔼[x(t)^2] dt` and
   `h_2(ϕ₁, ϕ₂; θ, γ) = (1 / 2) ϕ₂ (D^2 ϕ₂ ∫_0^T k_1(t; θ) dt - γ T)`.
3. **Scheduled critic exploration, convex projections, Euler updates, and baselines**:
temperature schedule `γ_n = c_γ / b_n → 0`, convex projections
   `Π_{K_θ}` (`projClosedBall`) and `Π_{K_1}`, `Π_{K_2}` (`projInterval`), discretized critic
   and actor episode updates (`discreteThetaUpdate`, `discretePhi1Update`,
   `discretePhi2Update`), coupled Algorithm 1 episode recursion (`almRLEpisodeStep`, `almRLRun`),
   Dynamic CPPI and Adaptive Contingent comparative policies, and discrete episode reward.

## Main declarations

* `Papers.arxiv_2509_23280.paramValue`, `Papers.arxiv_2509_23280.gradParamValue`,
  `Papers.arxiv_2509_23280.logGaussianPolicyPDF`,
  `Papers.arxiv_2509_23280.hasDerivAt_logGaussianPolicyPDF_mean`,
  `Papers.arxiv_2509_23280.hasDerivAt_logGaussianPolicyPDF_invVar`,
  `Papers.arxiv_2509_23280.hasDerivAt_gaussianEntropy_invVar`.
* `Papers.arxiv_2509_23280.itoTDDrift`,
  `Papers.arxiv_2509_23280.integral_actorMeanScore_mul_itoTDDrift`,
  `Papers.arxiv_2509_23280.integral_actorVarScore_mul_itoTDDrift`,
  `Papers.arxiv_2509_23280.actorMeanCoercivity`, `Papers.arxiv_2509_23280.actorMeanDrift`,
  `Papers.arxiv_2509_23280.actorVarDrift`.
* `Papers.arxiv_2509_23280.criticTempSchedule`,
  `Papers.arxiv_2509_23280.tendsto_criticTempSchedule_zero`,
  `Papers.arxiv_2509_23280.projClosedBall`,
  `Papers.arxiv_2509_23280.projInterval`, `Papers.arxiv_2509_23280.abs_projInterval_sub_le`,
  `Papers.arxiv_2509_23280.discreteThetaUpdate`,
  `Papers.arxiv_2509_23280.discretePhi1Update`,
  `Papers.arxiv_2509_23280.discretePhi2Update`,
  `Papers.arxiv_2509_23280.almRLEpisodeStep`,
  `Papers.arxiv_2509_23280.almRLRun`,
  `Papers.arxiv_2509_23280.almRLRun_mem_constraints`,
  `Papers.arxiv_2509_23280.dcppiPolicy`, `Papers.arxiv_2509_23280.acsPolicy`,
  `Papers.arxiv_2509_23280.discreteEpisodeReward`.

## Source correspondence

* `\label{value_parametrization}`, `\label{policy_parametrization}`: `paramValue`,
  `gradParamValue`, `logGaussianPolicyPDF`, `log_gaussianPolicyPDF_eq`.
* `\label{eq_phi_updates_without_projections}`, `\label{lq2_eq_z2_def1}`:
  `hasDerivAt_logGaussianPolicyPDF_mean`, `hasDerivAt_logGaussianPolicyPDF_invVar`,
  `hasDerivAt_gaussianEntropy_invVar`.
* `\label{eq_dz1_app}`, `\label{eq_l_definition}`: `itoTDDrift`,
  `integral_actorMeanScore_mul_itoTDDrift`, `integral_actorVarScore_mul_itoTDDrift`,
  `actorMeanCoercivity`, `actorMeanDrift`, `actorVarDrift`.
* `\label{lq2_eq_gamma_definition}`–`\label{algo_alm_rl}`: `criticTempSchedule`,
  `tendsto_criticTempSchedule_zero`, `projClosedBall`, `projInterval`, `abs_projInterval_sub_le`,
  `eulerTDResidual`, `discreteThetaUpdate`, `discretePhi1Update`, `discretePhi2Update`,
  `almRLEpisodeStep`, `almRLRun`, `almRLRun_mem_constraints`.
* Section 5.1–5.3 (`\label{eq_u_zero}`–`\label{eq_u_bound}`): `dcppiPolicy`,
  `dcppiMultiplierUpdate`, `acsPolicy`, `discreteEpisodeReward`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_23280

/-! ### Function Parameterization and Exact Score / Entropy Derivatives -/

section ScoreIdentities

/-- Quadratic value function parameterization `J(t, x; θ) = -(1 / 2) k_1(t; θ) x^2 + k_3(t; θ)`
over an arbitrary parameter space `Θ`. -/
@[expose] noncomputable def paramValue {Θ : Type*} (k₁ k₃ : ℝ → Θ → ℝ) (t x : ℝ) (θ : Θ) : ℝ :=
  -(1 / 2 : ℝ) * k₁ t θ * x ^ 2 + k₃ t θ

/-- Log-density `log π(u | x; ϕ₁, ϕ₂) = -(1 / 2) log(2 π ϕ₂) - (u - ϕ₁ x)^2 / (2 ϕ₂)` of the
Gaussian feedback policy `𝓝(ϕ₁ x, ϕ₂)`. -/
@[expose] noncomputable def logGaussianPolicyPDF (ϕ₁ ϕ₂ x u : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (2 * Real.pi * ϕ₂) - (u - ϕ₁ * x) ^ 2 / (2 * ϕ₂)

/-- For `0 < ϕ₂`, `Real.log (gaussianPolicyPDF ϕ₁ ϕ₂ x u)` equals
`logGaussianPolicyPDF ϕ₁ ϕ₂ x u`. -/
theorem log_gaussianPolicyPDF_eq {ϕ₁ ϕ₂ x u : ℝ} (hϕ₂ : 0 < ϕ₂) :
    Real.log (gaussianPolicyPDF ϕ₁ ϕ₂ x u) = logGaussianPolicyPDF ϕ₁ ϕ₂ x u := by
  have hv_val : (Real.toNNReal ϕ₂ : ℝ) = ϕ₂ := Real.coe_toNNReal ϕ₂ hϕ₂.le
  have h2pi_pos : 0 < 2 * Real.pi * ϕ₂ := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * ϕ₂) := Real.sqrt_pos.mpr h2pi_pos
  rw [gaussianPolicyPDF_def, ProbabilityTheory.gaussianPDFReal_def, hv_val,
    Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt h2pi_pos.le, Real.log_exp, logGaussianPolicyPDF]
  ring

/-- Policy-mean score derivative
`∂_{ϕ₁} log π(u | x; ϕ₁, ϕ₂) = (u - ϕ₁ x) x / ϕ₂` for `0 < ϕ₂`. -/
theorem hasDerivAt_logGaussianPolicyPDF_mean {ϕ₁ ϕ₂ x u : ℝ} (hϕ₂ : 0 < ϕ₂) :
    HasDerivAt (fun ψ₁ ↦ logGaussianPolicyPDF ψ₁ ϕ₂ x u)
      ((u - ϕ₁ * x) * x / ϕ₂) ϕ₁ := by
  have hlin : HasDerivAt (fun ψ₁ ↦ u - ψ₁ * x) (-x) ϕ₁ := by
    simpa using ((hasDerivAt_id ϕ₁).mul_const x).const_sub u
  have hsq : HasDerivAt (fun ψ₁ ↦ (u - ψ₁ * x) ^ 2)
      ((-x) * (u - ϕ₁ * x) + (u - ϕ₁ * x) * (-x)) ϕ₁ := by
    convert hlin.mul hlin using 1
    ext ψ₁
    simp only [Pi.mul_apply]
    ring
  have hdiv : HasDerivAt (fun ψ₁ ↦ (u - ψ₁ * x) ^ 2 / (2 * ϕ₂))
      (((-x) * (u - ϕ₁ * x) + (u - ϕ₁ * x) * (-x)) / (2 * ϕ₂)) ϕ₁ :=
    hsq.div_const (2 * ϕ₂)
  have hfull : HasDerivAt
      (fun ψ₁ ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * ϕ₂) - (u - ψ₁ * x) ^ 2 / (2 * ϕ₂))
      (-(((-x) * (u - ϕ₁ * x) + (u - ϕ₁ * x) * (-x)) / (2 * ϕ₂))) ϕ₁ :=
    hdiv.const_sub _
  have heq : -(((-x) * (u - ϕ₁ * x) + (u - ϕ₁ * x) * (-x)) / (2 * ϕ₂)) =
      (u - ϕ₁ * x) * x / ϕ₂ := by
    field_simp [hϕ₂.ne']
    ring
  rw [heq] at hfull
  exact hfull

/-- Inverse-variance score derivative
`∂_{η} log π(u | x; ϕ₁, η⁻¹) = (1 / 2)(η⁻¹ - (u - ϕ₁ x)^2)` for `0 < η`. -/
theorem hasDerivAt_logGaussianPolicyPDF_invVar {ϕ₁ η x u : ℝ} (hη : 0 < η) :
    HasDerivAt (fun r ↦ logGaussianPolicyPDF ϕ₁ r⁻¹ x u)
      ((1 / 2 : ℝ) * (η⁻¹ - (u - ϕ₁ * x) ^ 2)) η := by
  have h2pi_pos : 0 < 2 * Real.pi * η⁻¹ := by positivity
  have harg : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r⁻¹) (2 * Real.pi * (-η ^ 2)⁻¹) η := by
    simpa using (hasDerivAt_inv hη.ne').const_mul (2 * Real.pi)
  have hlog : HasDerivAt (fun r : ℝ ↦ Real.log (2 * Real.pi * r⁻¹))
      ((2 * Real.pi * (-η ^ 2)⁻¹) / (2 * Real.pi * η⁻¹)) η :=
    harg.log h2pi_pos.ne'
  have hquad : HasDerivAt (fun r : ℝ ↦ (u - ϕ₁ * x) ^ 2 / (2 * r⁻¹))
      ((u - ϕ₁ * x) ^ 2 * (1 / 2 : ℝ)) η := by
    have hlin : HasDerivAt (fun r : ℝ ↦ ((u - ϕ₁ * x) ^ 2 / 2) * r)
        ((u - ϕ₁ * x) ^ 2 / 2) η := by
      simpa using (hasDerivAt_id η).const_mul ((u - ϕ₁ * x) ^ 2 / 2)
    convert hlin.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun r ↦ ?_)) using 1
    · ring
    · rw [div_mul_eq_div_div, div_inv_eq_mul]
  have hsub := (hlog.const_mul (-(1 / 2 : ℝ))).sub hquad
  have heq : -(1 / 2 : ℝ) * ((2 * Real.pi * (-η ^ 2)⁻¹) / (2 * Real.pi * η⁻¹)) -
      (u - ϕ₁ * x) ^ 2 * (1 / 2 : ℝ) =
      (1 / 2 : ℝ) * (η⁻¹ - (u - ϕ₁ * x) ^ 2) := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hη.ne', hpi]
  rw [heq] at hsub
  exact hsub

/-- Inverse-variance derivative of Gaussian differential entropy:
`∂_{η} p(η⁻¹) = -(1 / 2) η⁻¹` for `0 < η`. -/
theorem hasDerivAt_gaussianEntropy_invVar {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun r ↦ gaussianEntropy r⁻¹) (-(1 / 2 : ℝ) * η⁻¹) η := by
  have h2pie_pos : 0 < 2 * Real.pi * Real.exp 1 * η⁻¹ := by positivity
  have harg : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * Real.exp 1 * r⁻¹)
      (2 * Real.pi * Real.exp 1 * (-η ^ 2)⁻¹) η := by
    simpa using (hasDerivAt_inv hη.ne').const_mul (2 * Real.pi * Real.exp 1)
  have hlog : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * r⁻¹))
      ((1 / 2 : ℝ) * ((2 * Real.pi * Real.exp 1 * (-η ^ 2)⁻¹) /
        (2 * Real.pi * Real.exp 1 * η⁻¹))) η :=
    (harg.log h2pie_pos.ne').const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) * ((2 * Real.pi * Real.exp 1 * (-η ^ 2)⁻¹) /
      (2 * Real.pi * Real.exp 1 * η⁻¹)) = -(1 / 2 : ℝ) * η⁻¹ := by
    have hconst : 2 * Real.pi * Real.exp 1 ≠ 0 := by positivity
    field_simp [hη.ne', hconst]
  rw [heq] at hlog
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds η hη] with r hr
  have hr_pos : 0 < r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    linarith
  exact gaussianEntropy_eq_half_log (inv_pos.mpr hr_pos)

end ScoreIdentities

/-! ### Itô TD Drift and Expected Policy-Gradient Identities -/

section PolicyGradientDrifts

/-- Pointwise Itô temporal-difference drift integrand:
`-(1/2) k_1' x^2 + k_3' - (A x + B u) k_1 x - (1/2) Q x^2 - (1/2)(C x + D u)^2 k_1 +
(γ/2) log(2π e ϕ₂)`. -/
@[expose] noncomputable def itoTDDrift (A B C D Q γ k₁ dk₁ dk₃ ϕ₂ x u : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * dk₁ * x ^ 2 + dk₃ - (A * x + B * u) * k₁ * x -
    (1 / 2 : ℝ) * Q * x ^ 2 - (C * x + D * u) ^ 2 / 2 * k₁ +
    (γ / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ϕ₂)

/-- Helper: shifting `u = ϕ₁ x + z` expresses any weighted integral against `gaussianPolicyPDF`
as a centered integral against `gaussianPDFReal 0 (Real.toNNReal ϕ₂)`. -/
private lemma integral_gaussianPolicyPDF_mul_shift {ϕ₁ ϕ₂ x : ℝ} (f : ℝ → ℝ) :
    (∫ u, f u * gaussianPolicyPDF ϕ₁ ϕ₂ x u) =
      ∫ z, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * f (ϕ₁ * x + z) := by
  have heq : (fun u ↦ f u * gaussianPolicyPDF ϕ₁ ϕ₂ x u) =
      fun u ↦ ProbabilityTheory.gaussianPDFReal (ϕ₁ * x) (Real.toNNReal ϕ₂) u * f u := by
    ext u
    rw [gaussianPolicyPDF_def]
    ring
  rw [heq]
  have h1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun u ↦ ProbabilityTheory.gaussianPDFReal (ϕ₁ * x) (Real.toNNReal ϕ₂) u * f u) (ϕ₁ * x)
  rw [← h1]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hpdf : ProbabilityTheory.gaussianPDFReal (ϕ₁ * x) (Real.toNNReal ϕ₂) (z + ϕ₁ * x) =
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z := by
    rw [ProbabilityTheory.gaussianPDFReal_add, sub_self]
  rw [hpdf, add_comm z (ϕ₁ * x)]

/-- Integrability of centered Gaussian monomials `z ↦ gaussianPDFReal 0 v z * z ^ k`. -/
private lemma integrable_gaussianPDFReal_zero_mul_pow {ϕ₂ : ℝ} (hϕ₂ : 0 < ϕ₂) (k : ℕ) :
    Integrable (fun z : ℝ ↦
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ k) := by
  have hv_pos : 0 < (Real.toNNReal ϕ₂ : ℝ) := by
    rw [Real.coe_toNNReal ϕ₂ hϕ₂.le]
    exact hϕ₂
  have hb : 0 < (2 * (Real.toNNReal ϕ₂ : ℝ))⁻¹ := inv_pos.mpr (by positivity)
  let c0 : ℝ := (Real.sqrt (2 * Real.pi * (Real.toNNReal ϕ₂ : ℝ)))⁻¹
  have hk_nonneg : (-1 : ℝ) < (k : ℝ) := by
    linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ)) hk_nonneg).const_mul c0
  refine h.congr (ae_of_all _ fun z ↦ ?_)
  rw [ProbabilityTheory.gaussianPDFReal_def]
  dsimp only [c0]
  simp only [sub_zero, Real.rpow_natCast]
  rw [show -(2 * (Real.toNNReal ϕ₂ : ℝ))⁻¹ * z ^ 2 =
    -z ^ 2 / (2 * (Real.toNNReal ϕ₂ : ℝ)) by ring]
  ring

/-- **Pointwise Gaussian policy-gradient identity for the actor mean**:
for `D ≠ 0` and `0 < ϕ₂`, integrating the scaled score `(u - ϕ₁ x) x` times `itoTDDrift` against
`𝓝(ϕ₁ x, ϕ₂)` annihilates all `k₁', k₃', Q, γ` terms and yields
`-D^2 ϕ₂ k₁ x^2 (ϕ₁ - (-((B + C D) / D^2)))`. -/
theorem integral_actorMeanScore_mul_itoTDDrift
    {A B C D Q γ k₁ dk₁ dk₃ ϕ₁ ϕ₂ x : ℝ} (hD : D ≠ 0) (hϕ₂ : 0 < ϕ₂) :
    (∫ u, (u - ϕ₁ * x) * x * itoTDDrift A B C D Q γ k₁ dk₁ dk₃ ϕ₂ x u *
        gaussianPolicyPDF ϕ₁ ϕ₂ x u) =
      -D ^ 2 * ϕ₂ * k₁ * x ^ 2 * (ϕ₁ - (-((B + C * D) / D ^ 2))) := by
  have hv : Real.toNNReal ϕ₂ ≠ 0 := by
    intro h; have : ϕ₂ ≤ 0 := Real.toNNReal_eq_zero.mp h; linarith
  have hv_val : (Real.toNNReal ϕ₂ : ℝ) = ϕ₂ := Real.coe_toNNReal ϕ₂ hϕ₂.le
  rw [integral_gaussianPolicyPDF_mul_shift]
  set c₁ : ℝ := x * (-(1 / 2 : ℝ) * dk₁ * x ^ 2 + dk₃ - (A * x + B * (ϕ₁ * x)) * k₁ * x -
    (1 / 2 : ℝ) * Q * x ^ 2 - (C * x + D * (ϕ₁ * x)) ^ 2 / 2 * k₁ +
    (γ / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ϕ₂))
  set c₂ : ℝ := x * (-B * k₁ * x - D * (C * x + D * (ϕ₁ * x)) * k₁)
  set c₃ : ℝ := x * (-D ^ 2 / 2 * k₁)
  have hpoly : (fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z *
      ((ϕ₁ * x + z - ϕ₁ * x) * x *
        itoTDDrift A B C D Q γ k₁ dk₁ dk₃ ϕ₂ x (ϕ₁ * x + z))) =
      fun z ↦ c₁ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1) +
        c₂ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 2) +
        c₃ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 3) := by
    ext z
    rw [itoTDDrift]
    dsimp only [c₁, c₂, c₃]
    ring
  rw [hpoly]
  have hi1 := (integrable_gaussianPDFReal_zero_mul_pow hϕ₂ 1).const_mul c₁
  have hi2 := (integrable_gaussianPDFReal_zero_mul_pow hϕ₂ 2).const_mul c₂
  have hi3 := (integrable_gaussianPDFReal_zero_mul_pow hϕ₂ 3).const_mul c₃
  rw [MeasureTheory.integral_add
      (f := fun z ↦ c₁ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1) +
        c₂ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 2))
      (g := fun z ↦ c₃ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 3))
      (hi1.add hi2) hi3,
    MeasureTheory.integral_add
      (f := fun z ↦ c₁ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1))
      (g := fun z ↦ c₂ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 2))
      hi1 hi2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  have hm1 : (∫ z, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1) = 0 := by
    simpa using integral_gaussianPDFReal_zero_mul_odd_pow (Real.toNNReal ϕ₂) 0
  have hm3 : (∫ z, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 3) = 0 := by
    simpa using integral_gaussianPDFReal_zero_mul_odd_pow (Real.toNNReal ϕ₂) 1
  rw [hm1, hm3, integral_gaussianPDFReal_zero_mul_sq hv, hv_val]
  dsimp only [c₂]
  field_simp [hD]
  ring

/-- **Pointwise Gaussian policy-gradient identity for adaptive actor exploration**: for `0 <
ϕ₂`, integrating the inverse-variance score-weighted Itô
TD drift plus the entropy derivative against `𝓝(ϕ₁ x, ϕ₂)` yields
`(1 / 2) D^2 ϕ₂^2 k₁ - (1 / 2) γ ϕ₂`. -/
theorem integral_actorVarScore_mul_itoTDDrift
    {A B C D Q γ k₁ dk₁ dk₃ ϕ₁ ϕ₂ x : ℝ} (hϕ₂ : 0 < ϕ₂) :
    (∫ u, ((1 / 2 : ℝ) * (ϕ₂ - (u - ϕ₁ * x) ^ 2) *
          itoTDDrift A B C D Q γ k₁ dk₁ dk₃ ϕ₂ x u +
        γ * (-(1 / 2 : ℝ) * ϕ₂)) * gaussianPolicyPDF ϕ₁ ϕ₂ x u) =
      (1 / 2 : ℝ) * D ^ 2 * ϕ₂ ^ 2 * k₁ - (1 / 2 : ℝ) * γ * ϕ₂ := by
  have hv : Real.toNNReal ϕ₂ ≠ 0 := by
    intro h; have : ϕ₂ ≤ 0 := Real.toNNReal_eq_zero.mp h; linarith
  have hv_val : (Real.toNNReal ϕ₂ : ℝ) = ϕ₂ := Real.coe_toNNReal ϕ₂ hϕ₂.le
  rw [integral_gaussianPolicyPDF_mul_shift]
  set d₀ : ℝ := -(1 / 2 : ℝ) * dk₁ * x ^ 2 + dk₃ - (A * x + B * (ϕ₁ * x)) * k₁ * x -
    (1 / 2 : ℝ) * Q * x ^ 2 - (C * x + D * (ϕ₁ * x)) ^ 2 / 2 * k₁ +
    (γ / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ϕ₂)
  set d₁ : ℝ := -B * k₁ * x - D * (C * x + D * (ϕ₁ * x)) * k₁
  set d₂ : ℝ := -D ^ 2 / 2 * k₁
  set e₀ : ℝ := (1 / 2 : ℝ) * ϕ₂ * d₀ - (1 / 2 : ℝ) * γ * ϕ₂
  set e₁ : ℝ := (1 / 2 : ℝ) * ϕ₂ * d₁
  set e₂ : ℝ := (1 / 2 : ℝ) * ϕ₂ * d₂ - (1 / 2 : ℝ) * d₀
  set e₃ : ℝ := -(1 / 2 : ℝ) * d₁
  set e₄ : ℝ := -(1 / 2 : ℝ) * d₂
  have hpoly : (fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z *
      ((1 / 2 : ℝ) * (ϕ₂ - (ϕ₁ * x + z - ϕ₁ * x) ^ 2) *
        itoTDDrift A B C D Q γ k₁ dk₁ dk₃ ϕ₂ x (ϕ₁ * x + z) +
      γ * (-(1 / 2 : ℝ) * ϕ₂))) =
      fun z ↦ (e₀ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 0) +
        e₁ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1) +
        e₂ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 2)) +
        (e₃ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 3) +
        e₄ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 4)) := by
    ext z
    rw [itoTDDrift]
    dsimp only [e₀, e₁, e₂, e₃, e₄, d₀, d₁, d₂]
    ring
  rw [hpoly]
  have hi0 := (integrable_gaussianPDFReal_zero_mul_pow hϕ₂ 0).const_mul e₀
  have hi1 := (integrable_gaussianPDFReal_zero_mul_pow hϕ₂ 1).const_mul e₁
  have hi2 := (integrable_gaussianPDFReal_zero_mul_pow hϕ₂ 2).const_mul e₂
  have hi3 := (integrable_gaussianPDFReal_zero_mul_pow hϕ₂ 3).const_mul e₃
  have hi4 := (integrable_gaussianPDFReal_zero_mul_pow hϕ₂ 4).const_mul e₄
  rw [MeasureTheory.integral_add
      (f := fun z ↦ e₀ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 0) +
        e₁ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1) +
        e₂ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 2))
      (g := fun z ↦ e₃ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 3) +
        e₄ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 4))
      ((hi0.add hi1).add hi2) (hi3.add hi4),
    MeasureTheory.integral_add
      (f := fun z ↦ e₀ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 0) +
        e₁ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1))
      (g := fun z ↦ e₂ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 2))
      (hi0.add hi1) hi2,
    MeasureTheory.integral_add
      (f := fun z ↦ e₀ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 0))
      (g := fun z ↦ e₁ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1))
      hi0 hi1,
    MeasureTheory.integral_add
      (f := fun z ↦ e₃ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 3))
      (g := fun z ↦ e₄ * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 4))
      hi3 hi4,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  have hm0 : (∫ z, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 0) = 1 := by
    simpa using ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv
  have hm1 : (∫ z, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1) = 0 := by
    simpa using integral_gaussianPDFReal_zero_mul_odd_pow (Real.toNNReal ϕ₂) 0
  have hm3 : (∫ z, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 3) = 0 := by
    simpa using integral_gaussianPDFReal_zero_mul_odd_pow (Real.toNNReal ϕ₂) 1
  rw [hm0, hm1, hm3, integral_gaussianPDFReal_zero_mul_sq hv,
    integral_gaussianPDFReal_zero_mul_four hv, hv_val]
  dsimp only [e₀, e₂, e₄, d₂]
  ring

/-- Coercivity multiplier `l(ϕ₁, ϕ₂; θ) = D^2 ϕ₂ ∫_0^T k_1(t; θ) m_2(t) dt` where `m_2(t) =
𝔼[x_n(t)^2]` denotes the second moment trajectory of
the surplus deviation. -/
@[expose] noncomputable def actorMeanCoercivity {Θ : Type*}
    (D ϕ₂ : ℝ) (k₁ : ℝ → Θ → ℝ) (θ : Θ) (m₂ : ℝ → ℝ) (T : ℝ) : ℝ :=
  D ^ 2 * ϕ₂ * ∫ t in (0 : ℝ)..T, k₁ t θ * m₂ t

/-- Definitional unfolding of `actorMeanCoercivity`. -/
theorem actorMeanCoercivity_def {Θ : Type*}
    (D ϕ₂ : ℝ) (k₁ : ℝ → Θ → ℝ) (θ : Θ) (m₂ : ℝ → ℝ) (T : ℝ) :
    actorMeanCoercivity D ϕ₂ k₁ θ m₂ T =
      D ^ 2 * ϕ₂ * ∫ t in (0 : ℝ)..T, k₁ t θ * m₂ t := rfl

/-- Episode-level mean drift `h_1(ϕ₁, ϕ₂; θ) = -l(ϕ₁, ϕ₂; θ) (ϕ₁ - ϕ_1^*)`
for the policy-mean parameter `ϕ₁`. -/
@[expose] noncomputable def actorMeanDrift {Θ : Type*}
    (B C D ϕ₁ ϕ₂ : ℝ) (k₁ : ℝ → Θ → ℝ) (θ : Θ) (m₂ : ℝ → ℝ) (T : ℝ) : ℝ :=
  -actorMeanCoercivity D ϕ₂ k₁ θ m₂ T * (ϕ₁ - (-((B + C * D) / D ^ 2)))

/-- Definitional unfolding of `actorMeanDrift`. -/
theorem actorMeanDrift_def {Θ : Type*}
    (B C D ϕ₁ ϕ₂ : ℝ) (k₁ : ℝ → Θ → ℝ) (θ : Θ) (m₂ : ℝ → ℝ) (T : ℝ) :
    actorMeanDrift B C D ϕ₁ ϕ₂ k₁ θ m₂ T =
      -actorMeanCoercivity D ϕ₂ k₁ θ m₂ T * (ϕ₁ - (-((B + C * D) / D ^ 2))) := rfl

/-- Episode-level mean drift
`h_2(ϕ₁, ϕ₂; θ, γ) = (1 / 2) ϕ₂ (D^2 ϕ₂ ∫_0^T k_1(t; θ) dt - γ T)` for adaptive actor
exploration `ϕ₂`. -/
@[expose] noncomputable def actorVarDrift {Θ : Type*}
    (D ϕ₂ γ : ℝ) (k₁ : ℝ → Θ → ℝ) (θ : Θ) (T : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ϕ₂ * (D ^ 2 * ϕ₂ * (∫ t in (0 : ℝ)..T, k₁ t θ) - γ * T)

/-- Definitional unfolding of `actorVarDrift`. -/
theorem actorVarDrift_def {Θ : Type*}
    (D ϕ₂ γ : ℝ) (k₁ : ℝ → Θ → ℝ) (θ : Θ) (T : ℝ) :
    actorVarDrift D ϕ₂ γ k₁ θ T =
      (1 / 2 : ℝ) * ϕ₂ * (D ^ 2 * ϕ₂ * (∫ t in (0 : ℝ)..T, k₁ t θ) - γ * T) := rfl

end PolicyGradientDrifts

/-! ### Scheduled Exploration, Convex Interval Projections, and Discretized Updates -/

section DiscretizationAndProjections

/-- Scheduled critic temperature `γ_n = c_γ / b_n`. -/
@[expose] noncomputable def criticTempSchedule (cγ : ℝ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  cγ / b n

/-- Definitional unfolding of `criticTempSchedule`. -/
theorem criticTempSchedule_def (cγ : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    criticTempSchedule cγ b n = cγ / b n := rfl

/-- If `b_n → +∞`, then the scheduled critic temperature `γ_n = c_γ / b_n` converges to `0`. -/
theorem tendsto_criticTempSchedule_zero {cγ : ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) :
    Tendsto (criticTempSchedule cγ b) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop hb

/-- Orthogonal projection `Π_{[lo, hi]}(x) = argmin_{y ∈ [lo, hi]} |y - x|^2` onto a nonempty
compact real interval `[lo, hi]`, backed by Mathlib's `Set.projIcc`. -/
@[expose] noncomputable def projInterval (lo hi : ℝ) (h : lo ≤ hi) (x : ℝ) : ℝ :=
  (Set.projIcc lo hi h x : ℝ)

/-- Every projected point `projInterval lo hi h x` belongs to `Set.Icc lo hi`. -/
theorem projInterval_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    projInterval lo hi h x ∈ Set.Icc lo hi :=
  (Set.projIcc lo hi h x).2

/-- Points already in `Set.Icc lo hi` are fixed by `projInterval lo hi h`. -/
theorem projInterval_of_mem_Icc {lo hi x : ℝ} (h : lo ≤ hi) (hx : x ∈ Set.Icc lo hi) :
    projInterval lo hi h x = x :=
  congrArg Subtype.val (Set.projIcc_val h ⟨x, hx⟩)

/-- `projInterval lo hi h` is 1-Lipschitz (nonexpansive) on `ℝ`. -/
theorem abs_projInterval_sub_le {lo hi : ℝ} (h : lo ≤ hi) (x y : ℝ) :
    |projInterval lo hi h x - projInterval lo hi h y| ≤ |x - y| := by
  have hlip := (LipschitzWith.projIcc h).dist_le_mul x y
  simpa [projInterval, Real.dist_eq, Subtype.dist_eq] using hlip

/-- Nonexpansiveness relative to any target point `y ∈ Set.Icc lo hi`:
`|projInterval lo hi h x - y| ≤ |x - y|`. -/
theorem abs_projInterval_sub_of_mem_Icc {lo hi x y : ℝ} (h : lo ≤ hi) (hy : y ∈ Set.Icc lo hi) :
    |projInterval lo hi h x - y| ≤ |x - y| := by
  calc
    |projInterval lo hi h x - y|
      = |projInterval lo hi h x - projInterval lo hi h y| := by
        rw [projInterval_of_mem_Icc h hy]
    _ ≤ |x - y| := abs_projInterval_sub_le h x y

/-- Orthogonal projection `Π_{K_θ}(θ) = argmin_{y ∈ K_θ} ‖y - θ‖^2` onto the Euclidean closed
ball `K_θ = {θ ∈ ℝ^d : ‖θ‖ ≤ U_θ}` (`\label{sec:algorithm}`, Section 3.6). -/
@[expose] noncomputable def projClosedBall {d : ℕ} (Uθ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖θ‖ ≤ Uθ then θ else (Uθ / ‖θ‖) • θ

/-- When `0 ≤ U_θ`, every projected critic vector lies in the closed ball `‖Π_{K_θ}(θ)‖ ≤ U_θ`. -/
theorem norm_projClosedBall_le {d : ℕ} {Uθ : ℝ} (hUθ : 0 ≤ Uθ)
    (θ : EuclideanSpace ℝ (Fin d)) : ‖projClosedBall Uθ θ‖ ≤ Uθ := by
  unfold projClosedBall
  split_ifs with h
  · exact h
  · have hlt : Uθ < ‖θ‖ := not_le.mp h
    have hpos : 0 < ‖θ‖ := lt_of_le_of_lt hUθ hlt
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hUθ hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- Critic vectors already satisfying `‖θ‖ ≤ U_θ` are fixed by `projClosedBall Uθ`. -/
theorem projClosedBall_of_norm_le {d : ℕ} {Uθ : ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (h : ‖θ‖ ≤ Uθ) : projClosedBall Uθ θ = θ := by
  simp [projClosedBall, h]

/-- Parameter gradient `∂J/∂θ(t, x; θ) = -(1 / 2) x^2 ∇_θ k_1(t; θ) + ∇_θ k_3(t; θ)` of the
quadratic value parameterization. -/
@[expose] noncomputable def gradParamValue {d : ℕ}
    (grad_k₁ grad_k₃ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t x : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (-(1 / 2 : ℝ) * x ^ 2) • grad_k₁ t θ + grad_k₃ t θ

/-- Discretized temporal-difference residual at time step `k`:
`J(t_{k+1}, x_{k+1}; θ) - J(t_k, x_k; θ) - (1 / 2) Q x_k^2 Δt + γ p(ϕ₂) Δt`. -/
@[expose] noncomputable def eulerTDResidual {Θ : Type*}
    (k₁ k₃ : ℝ → Θ → ℝ) (Q γ ϕ₂ Δt t₀ t₁ x₀ x₁ : ℝ) (θ : Θ) : ℝ :=
  paramValue k₁ k₃ t₁ x₁ θ - paramValue k₁ k₃ t₀ x₀ θ -
    (1 / 2 : ℝ) * Q * x₀ ^ 2 * Δt + γ * gaussianEntropy ϕ₂ * Δt

/-- Discretized projected critic TD update (`\label{lq2_eq_theta_update_discrete}`, Eq. 16):
`θ_{n+1} = Π_{K_θ}(θ_n + a_n ∑_{k=0}^{M-1} δ_{k,n} ∂J/∂θ(t_k, x_n(t_k); θ_n))`. -/
@[expose] noncomputable def discreteThetaUpdate {d : ℕ}
    (k₁ k₃ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_k₁ grad_k₃ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q Uθ a γ ϕ₂ Δt : ℝ) (t x : ℕ → ℝ) (M : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  projClosedBall Uθ <|
    θ + a • ∑ k ∈ Finset.range M,
      eulerTDResidual k₁ k₃ Q γ ϕ₂ Δt (t k) (t (k + 1)) (x k) (x (k + 1)) θ •
        gradParamValue grad_k₁ grad_k₃ (t k) (x k) θ

/-- Discretized projected policy-mean update. -/
@[expose] noncomputable def discretePhi1Update {Θ : Type*}
    (k₁ k₃ : ℝ → Θ → ℝ) (Q U₁ a γ ϕ₁ ϕ₂ Δt : ℝ) (hU₁ : -U₁ ≤ U₁)
    (t x u : ℕ → ℝ) (M : ℕ) (θ : Θ) : ℝ :=
  projInterval (-U₁) U₁ hU₁ <|
    ϕ₁ + a * ϕ₂ * ∑ k ∈ Finset.range M,
      (((u k - ϕ₁ * x k) * x k / ϕ₂) *
        eulerTDResidual k₁ k₃ Q γ ϕ₂ Δt (t k) (t (k + 1)) (x k) (x (k + 1)) θ)

/-- Discretized projected adaptive exploration update. -/
@[expose] noncomputable def discretePhi2Update {Θ : Type*}
    (k₁ k₃ : ℝ → Θ → ℝ) (Q ε U₂ a γ ϕ₁ ϕ₂ Δt : ℝ) (hεU₂ : ε ≤ U₂)
    (t x u : ℕ → ℝ) (M : ℕ) (θ : Θ) : ℝ :=
  projInterval ε U₂ hεU₂ <|
    ϕ₂ - a * ∑ k ∈ Finset.range M,
      (((1 / 2 : ℝ) * (ϕ₂ - (u k - ϕ₁ * x k) ^ 2)) *
          eulerTDResidual k₁ k₃ Q γ ϕ₂ Δt (t k) (t (k + 1)) (x k) (x (k + 1)) θ +
        γ * (-(1 / 2 : ℝ) * ϕ₂) * Δt)

/-- Single-episode coupled critic-actor update of Algorithm 1: given
episode index `n`, current parameters `(θ_n, ϕ_{1,n}, ϕ_{2,n})`, and collected trajectory
`(t, x_n, u_n)` on `M` discretization steps of length `Δt`, updates `θ` via
`discreteThetaUpdate`, `ϕ₁` via `discretePhi1Update`, and `ϕ₂` via `discretePhi2Update` using
learning rate `a n` and scheduled critic temperature `γ_n = criticTempSchedule cγ b n`. -/
@[expose] noncomputable def almRLEpisodeStep {d : ℕ}
    (k₁ k₃ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_k₁ grad_k₃ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q Uθ U₁ ε U₂ cγ Δt : ℝ) (hU₁ : -U₁ ≤ U₁) (hεU₂ : ε ≤ U₂)
    (a b : ℕ → ℝ) (t x u : ℕ → ℝ) (M n : ℕ)
    (state : EuclideanSpace ℝ (Fin d) × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin d) × ℝ × ℝ :=
  let γ := criticTempSchedule cγ b n
  let θ' := discreteThetaUpdate k₁ k₃ grad_k₁ grad_k₃ Q Uθ (a n) γ state.2.2 Δt t x M state.1
  let ϕ₁' := discretePhi1Update k₁ k₃ Q U₁ (a n) γ state.2.1 state.2.2 Δt hU₁ t x u M state.1
  let ϕ₂' := discretePhi2Update k₁ k₃ Q ε U₂ (a n) γ state.2.1 state.2.2 Δt hεU₂ t x u M state.1
  (θ', ϕ₁', ϕ₂')

/-- Multi-episode recursion of Algorithm 1 across `N` episodes,
returning `(θ_N, ϕ_{1,N}, ϕ_{2,N})` from initial state `(θ_0, ϕ_{1,0}, ϕ_{2,0})`. -/
@[expose] noncomputable def almRLRun {d : ℕ}
    (k₁ k₃ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_k₁ grad_k₃ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q Uθ U₁ ε U₂ cγ Δt : ℝ) (hU₁ : -U₁ ≤ U₁) (hεU₂ : ε ≤ U₂)
    (a b : ℕ → ℝ) (t : ℕ → ℝ) (x u : ℕ → ℕ → ℝ) (M : ℕ)
    (state₀ : EuclideanSpace ℝ (Fin d) × ℝ × ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × ℝ × ℝ
  | 0 => state₀
  | n + 1 =>
      almRLEpisodeStep k₁ k₃ grad_k₁ grad_k₃ Q Uθ U₁ ε U₂ cγ Δt hU₁ hεU₂
        a b t (x n) (u n) M n
        (almRLRun k₁ k₃ grad_k₁ grad_k₃ Q Uθ U₁ ε U₂ cγ Δt hU₁ hεU₂ a b t x u M state₀ n)

/-- Parameter constraint invariance along Algorithm 1: if `0 ≤ U_θ`,
`-U_1 ≤ U_1`, `ε ≤ U_2`, and `(θ_0, ϕ_{1,0}, ϕ_{2,0}) ∈ K_θ × K_1 × K_2`, then every iterate
`(θ_n, ϕ_{1,n}, ϕ_{2,n})` of `almRLRun` remains in `K_θ × K_1 × K_2`. -/
theorem almRLRun_mem_constraints {d : ℕ}
    (k₁ k₃ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_k₁ grad_k₃ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q Uθ U₁ ε U₂ cγ Δt : ℝ) (hUθ : 0 ≤ Uθ) (hU₁ : -U₁ ≤ U₁) (hεU₂ : ε ≤ U₂)
    (a b : ℕ → ℝ) (t : ℕ → ℝ) (x u : ℕ → ℕ → ℝ) (M : ℕ)
    (state₀ : EuclideanSpace ℝ (Fin d) × ℝ × ℝ)
    (hinit : ‖state₀.1‖ ≤ Uθ ∧ state₀.2.1 ∈ Set.Icc (-U₁) U₁ ∧ state₀.2.2 ∈ Set.Icc ε U₂) :
    ∀ n : ℕ,
      let st := almRLRun k₁ k₃ grad_k₁ grad_k₃ Q Uθ U₁ ε U₂ cγ Δt hU₁ hεU₂ a b t x u M state₀ n
      ‖st.1‖ ≤ Uθ ∧ st.2.1 ∈ Set.Icc (-U₁) U₁ ∧ st.2.2 ∈ Set.Icc ε U₂ := by
  intro n
  induction n with
  | zero => exact hinit
  | succ n _ =>
      exact ⟨norm_projClosedBall_le hUθ _, projInterval_mem_Icc hU₁ _, projInterval_mem_Icc hεU₂ _⟩

/-- Dynamic Constant Proportion Portfolio Insurance (DCPPI) feedback rule
`u^{DCPPI}(x) = -m * x`. -/
def dcppiPolicy (m x : ℝ) : ℝ :=
  -m * x

/-- Real sign function `sgn(x) ∈ {-1, 0, 1}`. -/
private noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Adaptive multiplier update rule for DCPPI and ACS:
`m_{n+1} = m_n + a_n * sgn(∑_{i=0}^{l-1} sgn(x_i * x_{i+1}))`. -/
noncomputable def dcppiMultiplierUpdate (m a : ℝ) (x : ℕ → ℝ) (l : ℕ) : ℝ :=
  m + a * realSign (∑ i ∈ Finset.range l, realSign (x i * x (i + 1)))

/-- Adaptive Contingent Strategy (ACS) feedback rule
`u^{ACS}(x) = -m * sgn(x) * max(|x| - δ, 0)`. -/
noncomputable def acsPolicy (m δ x : ℝ) : ℝ :=
  -m * realSign x * max (|x| - δ) 0

/-- Discrete-time ALM episode evaluation reward (`\label{sec:setup}`, Eq. 26):
`∑_{k=0}^{M-1} -(1/2) Q x(t_k)^2 Δt - (1/2) H x(T)^2`. -/
noncomputable def discreteEpisodeReward (Q H Δt xT : ℝ) (x : ℕ → ℝ) (M : ℕ) : ℝ :=
  (∑ k ∈ Finset.range M, -(1 / 2 : ℝ) * Q * (x k) ^ 2 * Δt) - (1 / 2 : ℝ) * H * xT ^ 2

end DiscretizationAndProjections

end Papers.arxiv_2509_23280
