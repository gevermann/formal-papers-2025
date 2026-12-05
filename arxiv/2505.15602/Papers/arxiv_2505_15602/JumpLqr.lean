module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_15602.Verification

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Benchmark Application: Jump-Diffusion LQR with Controlled Jump Intensity

Formalization of the finite-horizon jump-diffusion Linear-Quadratic Regulator (LQR) with
controlled jump intensity from Section 5.1 and
Appendix C of Patrick Cheridito, Jean-Loup Dupret, and Donatien Hainaut,
*"Deep Learning for Continuous-Time Stochastic Control with Jumps"* (`arXiv:2505.15602v3`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In `GPI2.tex`, the diffusion matrix is denoted $B$ (here `Sigma`), the jump second moment
$\mathbb{E}[\|Z_1\|_2^2]$ is denoted $\upsilon$ (printed $v$ in `\label{gh}`, line 859; here `ζ`),
and the quadratic ansatz is $V(t,x) = g(t) + \frac{1}{2} h(t) \|x\|_2^2$ (here `f` denotes $g$).
The $\frac{1}{2}$ in `\label{solg}` cancels the $2$ in $h(t) = 2c_1 c_2/(c_1 + c_2(T-t))$
to give $g(t) = (\mathrm{Tr}[B B^\top] + \Lambda_1 \upsilon) c_1 \log(\frac{c_2}{c_1}(T - t) + 1)$.

## Main declarations

* Costs and controlled jump intensity: `jumpLqrRunningCost`, `jumpLqrRunningCost_zero_left`,
  `jumpLqrTerminalCost`, `jumpLqrIntensity`, `jumpLqrIntensity_nonneg`.
* Quadratic value Ansatz and differential/jump calculus: `jumpLqrValueAnsatz`,
  `jumpLqrValueAnsatz_terminal`, `hasDerivAt_jumpLqrValueAnsatz_time`,
  `deriv_jumpLqrValueAnsatz_time`, `gradient_jumpLqrValueAnsatz`,
  `hessianMatrix_jumpLqrValueAnsatz`, `trace_mul_hessianMatrix_jumpLqrValueAnsatz`,
  `jumpLqrValueAnsatz_jumpDiff`, `integral_jumpLqrValueAnsatz_jumpDiff`.
* Jump-LQR Hamiltonian, analytical optimal feedback control, completion of the square, and
  control damping: `jumpLqrHamiltonianAnsatz`, `jumpLqrHamiltonianAnsatz_eq_ansatz_eval`,
  `jumpLqrOptimalControl`, `jumpLqr_complete_square`,
  `jumpLqrHamiltonianAnsatz_eq_complete_square`, `jumpLqrHamiltonianAnsatz_optimalControl`,
  `jumpLqrOptimalControl_le`, `jumpLqrOptimalControl_unique`, `csInf_jumpLqrHamiltonianAnsatz`,
  `norm_jumpLqrOptimalControl`, `norm_jumpLqrOptimalControl_le_of_pos`,
  `norm_jumpLqrOptimalControl_strictAnti`.
* Riccati ODE reduction, integral offset representation, and closed-form `Λ₂ = 0` solution:
  `jumpLqr_hjb_lhs_eq`, `jumpLqr_hjb_satisfied_of_riccati`,
  `jumpLqr_hjb_satisfied_of_riccati_zero_b`, `jumpLqrIntegralF`, `jumpLqrIntegralF_terminal`,
  `hasDerivAt_jumpLqrIntegralF`, `deriv_jumpLqrIntegralF`, `jumpLqrClosedFormH`,
  `jumpLqrClosedFormF`, `jumpLqrClosedFormH_terminal`, `jumpLqrClosedFormF_terminal`,
  `hasDerivAt_jumpLqrClosedFormH`, `deriv_jumpLqrClosedFormH`, `hasDerivAt_jumpLqrClosedFormF`,
  `deriv_jumpLqrClosedFormF`, `jumpLqrIntegralF_closedFormH_eq`,
  `jumpLqr_closedForm_satisfies_hjb`, `jumpLqrOptimalControl_closedForm`.
* Verification Theorem bridge (`jumpCtrl_verification_theorem`): `jumpLqrNegValueAnsatz`,
  `isInJumpCtrlSpace_jumpLqrNegValueAnsatz`, `jumpCtrlHamiltonian_jumpLqrNegValueAnsatz`,
  `jumpLqrOptimalControl_maximizes_jumpCtrlHamiltonian`,
  `isJumpCtrlHJBSolution_jumpLqrNegValueAnsatz`, `jumpLqr_verification`,
  `jumpLqr_cost_verification`, `isInJumpCtrlSpace_jumpLqrClosedForm`,
  `isJumpCtrlHJBSolution_jumpLqrClosedForm`, `jumpLqr_closedForm_verification`,
  `jumpLqr_closedForm_cost_verification`.
* Literal `\label{vv2}` disproof (`∫_0^T` vs `∫_t^T`): `jumpLqrLiteralCost`, `jumpLqrTailCost`,
  `jumpLqrLiteralCost_eq_add_tail`, `jumpLqrTailCost_lt_literalCost`,
  `jumpLqrLiteralCost_vv2_counterexample`.

## Source correspondence

* `GPI2.tex`:
  * Section 5.1 (`\label{Sec:LQR}`, `\label{LQR}` line 591, `\label{Xa}` line 596; lines 587–606)
    & Appendix C (`\label{lqr2}`, `\label{vv2}` line 830, `\label{solg}` line 845,
    `\label{ODEh}` line 849, `\label{gh}` line 859; lines 826–861): `jumpLqr*`.
  * Section 2 Theorem 2.2 & Appendix C
    line 839 bridge: `jumpLqrNegValueAnsatz` through `jumpLqr_closedForm_cost_verification`.

## Formalization notes

* Appendix C (`\label{vv2}`, `GPI2.tex:830`, `arXiv:2505.15602v3`): prints `∫_0^T c₁ ‖α_s‖² ds`
  rather than `∫_t^T c₁ ‖α_s‖² ds`, contradicting `\label{vf}` (`GPI2.tex:175`) and
  `V(T, x) = c₂ ‖x‖²` (line 839). Disproved in `jumpLqrTailCost_lt_literalCost` and
  `jumpLqrLiteralCost_vv2_counterexample`; repaired with `∫ s in t..T` in
  `jumpLqr_cost_verification` and `jumpLqr_closedForm_cost_verification`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix RealInnerProductSpace

/-! ### Running cost, terminal cost, and controlled jump intensity -/

section CostsAndIntensity

variable {d : ℕ}

/-- Quadratic running cost `b ‖x‖² + c₁ ‖a‖²` for the jump-diffusion LQR problem
(specializing to `c₁ ‖a‖²` when `b = 0`). -/
def jumpLqrRunningCost (b c₁ : ℝ) (x a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  b * ‖x‖ ^ 2 + c₁ * ‖a‖ ^ 2

theorem jumpLqrRunningCost_def (b c₁ : ℝ) :
    jumpLqrRunningCost (d := d) b c₁ = fun x a ↦ b * ‖x‖ ^ 2 + c₁ * ‖a‖ ^ 2 := by
  ext x a; rw [jumpLqrRunningCost]

@[simp, grind =]
theorem jumpLqrRunningCost_apply (b c₁ : ℝ) (x a : EuclideanSpace ℝ (Fin d)) :
    jumpLqrRunningCost b c₁ x a = b * ‖x‖ ^ 2 + c₁ * ‖a‖ ^ 2 := by
  rw [jumpLqrRunningCost]

/-- Pure control running cost `c₁ ‖a‖²` obtained from `jumpLqrRunningCost` at `b = 0`. -/
theorem jumpLqrRunningCost_zero_left (c₁ : ℝ) (x a : EuclideanSpace ℝ (Fin d)) :
    jumpLqrRunningCost 0 c₁ x a = c₁ * ‖a‖ ^ 2 := by
  simp [jumpLqrRunningCost_apply]

/-- Quadratic terminal cost `c₂ ‖x‖²` for the jump-diffusion LQR problem. -/
def jumpLqrTerminalCost (c₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c₂ * ‖x‖ ^ 2

theorem jumpLqrTerminalCost_def (c₂ : ℝ) :
    jumpLqrTerminalCost (d := d) c₂ = fun x ↦ c₂ * ‖x‖ ^ 2 := by
  ext x; rw [jumpLqrTerminalCost]

@[simp, grind =]
theorem jumpLqrTerminalCost_apply (c₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    jumpLqrTerminalCost c₂ x = c₂ * ‖x‖ ^ 2 := by
  rw [jumpLqrTerminalCost]

/-- Controlled Poisson jump intensity `λ(a) = Λ₁ + Λ₂ ‖a‖²` for the jump-diffusion LQR dynamics.
-/
def jumpLqrIntensity (Λ₁ Λ₂ : ℝ) (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Λ₁ + Λ₂ * ‖a‖ ^ 2

theorem jumpLqrIntensity_def (Λ₁ Λ₂ : ℝ) :
    jumpLqrIntensity (d := d) Λ₁ Λ₂ = fun a ↦ Λ₁ + Λ₂ * ‖a‖ ^ 2 := by
  ext a; rw [jumpLqrIntensity]

@[simp, grind =]
theorem jumpLqrIntensity_apply (Λ₁ Λ₂ : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    jumpLqrIntensity Λ₁ Λ₂ a = Λ₁ + Λ₂ * ‖a‖ ^ 2 := by
  rw [jumpLqrIntensity]

/-- Nonnegativity of `jumpLqrIntensity` whenever `Λ₁ ≥ 0` and `Λ₂ ≥ 0`. -/
theorem jumpLqrIntensity_nonneg {Λ₁ Λ₂ : ℝ} (h₁ : 0 ≤ Λ₁) (h₂ : 0 ≤ Λ₂)
    (a : EuclideanSpace ℝ (Fin d)) : 0 ≤ jumpLqrIntensity Λ₁ Λ₂ a := by
  rw [jumpLqrIntensity_apply]
  positivity

end CostsAndIntensity

/-! ### Quadratic value Ansatz, derivatives, and expected jump increment -/

section ValueAnsatz

variable {d : ℕ}

/-- Quadratic value function Ansatz `V(t, x) = (1 / 2) h(t) ‖x‖² + f(t)` for the jump-diffusion
LQR problem. -/
def jumpLqrValueAnsatz (h f : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * h t * ‖x‖ ^ 2 + f t

theorem jumpLqrValueAnsatz_def (h f : ℝ → ℝ) :
    jumpLqrValueAnsatz (d := d) h f = fun t x ↦ (1 / 2 : ℝ) * h t * ‖x‖ ^ 2 + f t := by
  ext t x; rw [jumpLqrValueAnsatz]

@[simp, grind =]
theorem jumpLqrValueAnsatz_apply (h f : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    jumpLqrValueAnsatz h f t x = (1 / 2 : ℝ) * h t * ‖x‖ ^ 2 + f t := by
  rw [jumpLqrValueAnsatz]

/-- Terminal matching: when `h(T) = 2 c₂` and `f(T) = 0`, `jumpLqrValueAnsatz h f T x` equals
`jumpLqrTerminalCost c₂ x`. -/
theorem jumpLqrValueAnsatz_terminal {h f : ℝ → ℝ} {T c₂ : ℝ} (hh : h T = 2 * c₂) (hf : f T = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    jumpLqrValueAnsatz h f T x = jumpLqrTerminalCost c₂ x := by
  rw [jumpLqrValueAnsatz_apply, jumpLqrTerminalCost_apply, hh, hf]
  ring

/-- Time derivative `HasDerivAt` of `jumpLqrValueAnsatz`. -/
theorem hasDerivAt_jumpLqrValueAnsatz_time {h f : ℝ → ℝ} {t h' f' : ℝ}
    (hh : HasDerivAt h h' t) (hf : HasDerivAt f f' t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ jumpLqrValueAnsatz h f s x) ((1 / 2 : ℝ) * h' * ‖x‖ ^ 2 + f') t := by
  simp_rw [jumpLqrValueAnsatz_apply]
  exact ((hh.const_mul (1 / 2 : ℝ)).mul_const (‖x‖ ^ 2)).add hf

/-- Time derivative `∂_t V(t, x) = (1 / 2) h'(t) ‖x‖² + f'(t)` of `jumpLqrValueAnsatz`. -/
theorem deriv_jumpLqrValueAnsatz_time {h f : ℝ → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h t) (hf : DifferentiableAt ℝ f t)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ jumpLqrValueAnsatz h f s x) t =
      (1 / 2 : ℝ) * deriv h t * ‖x‖ ^ 2 + deriv f t :=
  (hasDerivAt_jumpLqrValueAnsatz_time hh.hasDerivAt hf.hasDerivAt x).deriv

/-- Spatial gradient `∇_x V(t, x) = h(t) • x` of `jumpLqrValueAnsatz`. -/
theorem gradient_jumpLqrValueAnsatz (h f : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ jumpLqrValueAnsatz h f t y) x = h t • x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ jumpLqrValueAnsatz h f t y) =
      fun y ↦ (h t / 2) * ‖y‖ ^ 2 + f t := by
    ext y; rw [jumpLqrValueAnsatz_apply]; ring
  rw [hfun, TauCeti.gradient_mul_norm_sq_add]

/-- Spatial coordinate Hessian `∇²_x V(t, x) = h(t) • 1` of `jumpLqrValueAnsatz`. -/
theorem hessianMatrix_jumpLqrValueAnsatz (h f : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun y ↦ jumpLqrValueAnsatz h f t y) x =
      h t • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hfgrad : fderiv ℝ (gradient (fun y ↦ jumpLqrValueAnsatz h f t y)) x =
      h t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [show gradient (fun y ↦ jumpLqrValueAnsatz h f t y) = fun y ↦ h t • y from
      funext (gradient_jumpLqrValueAnsatz h f t)]
    exact ((hasFDerivAt_id x).const_smul (h t)).fderiv
  ext i j
  rw [hessianMatrix_eq_inner_hessianOperator, ← TauCeti.fderiv_gradient, hfgrad]
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul, PiLp.single_apply]

/-- Diffusion trace `Tr(Σ Σᵀ ∇²_x V(t, x)) = h(t) Tr(Σ Σᵀ)` for `jumpLqrValueAnsatz`. -/
theorem trace_mul_hessianMatrix_jumpLqrValueAnsatz (h f : ℝ → ℝ) (t : ℝ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ((Sigma * Sigmaᵀ) * hessianMatrix (fun y ↦ jumpLqrValueAnsatz h f t y) x).trace =
      h t * (Sigma * Sigmaᵀ).trace := by
  rw [hessianMatrix_jumpLqrValueAnsatz, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul]

/-- Pointwise jump increment `V(t, x + z) - V(t, x) = h(t) ⟪x, z⟫ + (1 / 2) h(t) ‖z‖²` of
`jumpLqrValueAnsatz`. -/
theorem jumpLqrValueAnsatz_jumpDiff (h f : ℝ → ℝ) (t : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    jumpLqrValueAnsatz h f t (x + z) - jumpLqrValueAnsatz h f t x =
      h t * ⟪x, z⟫_ℝ + (1 / 2 : ℝ) * h t * ‖z‖ ^ 2 := by
  rw [jumpLqrValueAnsatz_apply, jumpLqrValueAnsatz_apply, norm_add_sq_real]
  ring

/-- Expected jump increment `𝔼^𝒵[V(t, x + Z₁) - V(t, x)] = (1 / 2) h(t) ζ` for any mean-zero
shock measure `μZ` with second moment `∫ z, ‖z‖² ∂μZ = ζ`. -/
theorem integral_jumpLqrValueAnsatz_jumpDiff (h f : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {μZ : Measure (EuclideanSpace ℝ (Fin d))} {ζ : ℝ}
    (hint_z : Integrable (fun z ↦ z) μZ) (hint_sq : Integrable (fun z ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ) :
    ∫ z, (jumpLqrValueAnsatz h f t (x + z) - jumpLqrValueAnsatz h f t x) ∂μZ =
      (1 / 2 : ℝ) * h t * ζ := by
  simp_rw [jumpLqrValueAnsatz_jumpDiff]
  have hint_inner : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪x, z⟫_ℝ) μZ :=
    (innerSL ℝ x).integrable_comp hint_z
  have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ h t * ⟪x, z⟫_ℝ) μZ :=
    hint_inner.const_mul (h t)
  have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * h t * ‖z‖ ^ 2) μZ :=
    hint_sq.const_mul ((1 / 2 : ℝ) * h t)
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, hvar]
  have hinner0 : ∫ z : EuclideanSpace ℝ (Fin d), ⟪x, z⟫_ℝ ∂μZ = 0 := by
    change ∫ z, (innerSL ℝ x) z ∂μZ = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hint_z, hmean, map_zero]
  rw [hinner0, mul_zero, zero_add]

end ValueAnsatz

/-! ### Jump-LQR Hamiltonian, completion of the square, optimal feedback, and control damping -/

section HamiltonianAndOptimalControl

variable {d : ℕ}

/-- Jump-LQR Hamiltonian evaluated on the quadratic value Ansatz:
`c₁ ‖a‖² + hVal ⟪a, x⟫ + (1 / 2) hVal Tr(Σ Σᵀ) + (Λ₁ + Λ₂ ‖a‖²) ((1 / 2) hVal ζ)`. -/
def jumpLqrHamiltonianAnsatz (c₁ Λ₁ Λ₂ ζ : ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ) (hVal : ℝ)
    (x a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c₁ * ‖a‖ ^ 2 + hVal * ⟪a, x⟫_ℝ +
    (1 / 2 : ℝ) * hVal * (Sigma * Sigmaᵀ).trace +
    (Λ₁ + Λ₂ * ‖a‖ ^ 2) * ((1 / 2 : ℝ) * hVal * ζ)

theorem jumpLqrHamiltonianAnsatz_def (c₁ Λ₁ Λ₂ ζ : ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hVal : ℝ) :
    jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma hVal = fun x a ↦
      c₁ * ‖a‖ ^ 2 + hVal * ⟪a, x⟫_ℝ +
        (1 / 2 : ℝ) * hVal * (Sigma * Sigmaᵀ).trace +
        (Λ₁ + Λ₂ * ‖a‖ ^ 2) * ((1 / 2 : ℝ) * hVal * ζ) := by
  ext x a; rw [jumpLqrHamiltonianAnsatz]

@[simp, grind =]
theorem jumpLqrHamiltonianAnsatz_apply (c₁ Λ₁ Λ₂ ζ : ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hVal : ℝ) (x a : EuclideanSpace ℝ (Fin d)) :
    jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma hVal x a =
      c₁ * ‖a‖ ^ 2 + hVal * ⟪a, x⟫_ℝ +
        (1 / 2 : ℝ) * hVal * (Sigma * Sigmaᵀ).trace +
        (Λ₁ + Λ₂ * ‖a‖ ^ 2) * ((1 / 2 : ℝ) * hVal * ζ) := by
  rw [jumpLqrHamiltonianAnsatz]

/-- Evaluating the spatial diffusion, gradient, and expected jump terms on
`jumpLqrValueAnsatz h f` produces `jumpLqrHamiltonianAnsatz`. -/
theorem jumpLqrHamiltonianAnsatz_eq_ansatz_eval (c₁ Λ₁ Λ₂ ζ : ℝ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (h f : ℝ → ℝ) (t : ℝ)
    (x a : EuclideanSpace ℝ (Fin d)) {μZ : Measure (EuclideanSpace ℝ (Fin d))}
    (hint_z : Integrable (fun z ↦ z) μZ) (hint_sq : Integrable (fun z ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ) :
    (1 / 2 : ℝ) * ((Sigma * Sigmaᵀ) *
        hessianMatrix (fun y ↦ jumpLqrValueAnsatz h f t y) x).trace +
      (c₁ * ‖a‖ ^ 2 +
        jumpLqrIntensity Λ₁ Λ₂ a *
          (∫ z, (jumpLqrValueAnsatz h f t (x + z) - jumpLqrValueAnsatz h f t x) ∂μZ) +
        ⟪a, gradient (fun y ↦ jumpLqrValueAnsatz h f t y) x⟫_ℝ) =
      jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x a := by
  rw [trace_mul_hessianMatrix_jumpLqrValueAnsatz,
    integral_jumpLqrValueAnsatz_jumpDiff h f t x hint_z hint_sq hmean hvar,
    gradient_jumpLqrValueAnsatz, real_inner_smul_right, jumpLqrIntensity_apply,
    jumpLqrHamiltonianAnsatz_apply]
  ring

/-- Analytical optimal feedback control `α*(t, x) = -(h(t) / (2 c₁ + h(t) ζ Λ₂)) • x` for the
jump-diffusion LQR problem with controlled intensity. -/
def jumpLqrOptimalControl (c₁ Λ₂ ζ : ℝ) (h : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (-(h t / (2 * c₁ + h t * ζ * Λ₂))) • x

theorem jumpLqrOptimalControl_def (c₁ Λ₂ ζ : ℝ) (h : ℝ → ℝ) :
    jumpLqrOptimalControl (d := d) c₁ Λ₂ ζ h =
      fun t x ↦ (-(h t / (2 * c₁ + h t * ζ * Λ₂))) • x := by
  ext t x : 2; rw [jumpLqrOptimalControl]

@[simp, grind =]
theorem jumpLqrOptimalControl_apply (c₁ Λ₂ ζ : ℝ) (h : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    jumpLqrOptimalControl c₁ Λ₂ ζ h t x = (-(h t / (2 * c₁ + h t * ζ * Λ₂))) • x := by
  rw [jumpLqrOptimalControl]

/-- Exact completion of the square for the control-dependent terms of the Jump-LQR Hamiltonian
around `jumpLqrOptimalControl` when `2 c₁ + h(t) ζ Λ₂ ≠ 0`. -/
theorem jumpLqr_complete_square {c₁ Λ₂ ζ : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hden : 2 * c₁ + h t * ζ * Λ₂ ≠ 0) (x a : EuclideanSpace ℝ (Fin d)) :
    c₁ * ‖a‖ ^ 2 + h t * ⟪a, x⟫_ℝ + (1 / 2 : ℝ) * Λ₂ * h t * ζ * ‖a‖ ^ 2 =
      (c₁ + (1 / 2 : ℝ) * h t * ζ * Λ₂) * ‖a - jumpLqrOptimalControl c₁ Λ₂ ζ h t x‖ ^ 2 -
        (h t ^ 2 / (2 * (2 * c₁ + h t * ζ * Λ₂))) * ‖x‖ ^ 2 := by
  set D : ℝ := 2 * c₁ + h t * ζ * Λ₂
  have hsub : a - jumpLqrOptimalControl c₁ Λ₂ ζ h t x = a + (h t / D) • x := by
    rw [jumpLqrOptimalControl_apply, neg_smul, sub_neg_eq_add]
  rw [hsub, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hD_coef : c₁ + (1 / 2 : ℝ) * h t * ζ * Λ₂ = D / 2 := by
    dsimp [D]; ring
  rw [hD_coef]
  field_simp [hden]
  ring

/-- Exact completion of the square for `jumpLqrHamiltonianAnsatz` around `jumpLqrOptimalControl`
when `2 c₁ + h(t) ζ Λ₂ ≠ 0`. -/
theorem jumpLqrHamiltonianAnsatz_eq_complete_square {c₁ Λ₁ Λ₂ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ) {h : ℝ → ℝ} {t : ℝ}
    (hden : 2 * c₁ + h t * ζ * Λ₂ ≠ 0) (x a : EuclideanSpace ℝ (Fin d)) :
    jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x a =
      (c₁ + (1 / 2 : ℝ) * h t * ζ * Λ₂) * ‖a - jumpLqrOptimalControl c₁ Λ₂ ζ h t x‖ ^ 2 -
        (h t ^ 2 / (2 * (2 * c₁ + h t * ζ * Λ₂))) * ‖x‖ ^ 2 +
        (1 / 2 : ℝ) * h t * ((Sigma * Sigmaᵀ).trace + Λ₁ * ζ) := by
  have hcs := jumpLqr_complete_square hden x a
  rw [jumpLqrHamiltonianAnsatz_apply]
  linarith

/-- Value of `jumpLqrHamiltonianAnsatz` at the optimal feedback control `jumpLqrOptimalControl`. -/
theorem jumpLqrHamiltonianAnsatz_optimalControl {c₁ Λ₁ Λ₂ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ) {h : ℝ → ℝ} {t : ℝ}
    (hden : 2 * c₁ + h t * ζ * Λ₂ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x (jumpLqrOptimalControl c₁ Λ₂ ζ h t x) =
      -(h t ^ 2 / (2 * (2 * c₁ + h t * ζ * Λ₂))) * ‖x‖ ^ 2 +
        (1 / 2 : ℝ) * h t * ((Sigma * Sigmaᵀ).trace + Λ₁ * ζ) := by
  rw [jumpLqrHamiltonianAnsatz_eq_complete_square Sigma hden x
    (jumpLqrOptimalControl c₁ Λ₂ ζ h t x), sub_self, norm_zero]
  ring

/-- Global optimality of `jumpLqrOptimalControl`: when `2 c₁ + h(t) ζ Λ₂ > 0`, `α*(t, x)`
globally minimizes `a ↦ jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x a` over `ℝ^d`. -/
theorem jumpLqrOptimalControl_le {c₁ Λ₁ Λ₂ ζ : ℝ} (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {h : ℝ → ℝ} {t : ℝ} (hpos : 0 < 2 * c₁ + h t * ζ * Λ₂)
    (x a : EuclideanSpace ℝ (Fin d)) :
    jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x (jumpLqrOptimalControl c₁ Λ₂ ζ h t x) ≤
      jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x a := by
  rw [jumpLqrHamiltonianAnsatz_optimalControl Sigma hpos.ne' x,
    jumpLqrHamiltonianAnsatz_eq_complete_square Sigma hpos.ne' x a]
  have hcoef : 0 ≤ c₁ + (1 / 2 : ℝ) * h t * ζ * Λ₂ := by linarith
  have hterm : 0 ≤ (c₁ + (1 / 2 : ℝ) * h t * ζ * Λ₂) *
      ‖a - jumpLqrOptimalControl c₁ Λ₂ ζ h t x‖ ^ 2 :=
    mul_nonneg hcoef (sq_nonneg _)
  linarith

/-- Strict uniqueness of `jumpLqrOptimalControl`: when `2 c₁ + h(t) ζ Λ₂ > 0`,
`jumpLqrHamiltonianAnsatz` attains its global minimum at `a` if and only if
`a = jumpLqrOptimalControl c₁ Λ₂ ζ h t x`. -/
theorem jumpLqrOptimalControl_unique {c₁ Λ₁ Λ₂ ζ : ℝ} (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {h : ℝ → ℝ} {t : ℝ} (hpos : 0 < 2 * c₁ + h t * ζ * Λ₂)
    (x a : EuclideanSpace ℝ (Fin d)) :
    jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x a =
      jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x
        (jumpLqrOptimalControl c₁ Λ₂ ζ h t x) ↔
      a = jumpLqrOptimalControl c₁ Λ₂ ζ h t x := by
  constructor
  · intro heq
    rw [jumpLqrHamiltonianAnsatz_eq_complete_square Sigma hpos.ne' x a,
      jumpLqrHamiltonianAnsatz_optimalControl Sigma hpos.ne' x] at heq
    have hmul : (c₁ + (1 / 2 : ℝ) * h t * ζ * Λ₂) *
        ‖a - jumpLqrOptimalControl c₁ Λ₂ ζ h t x‖ ^ 2 = 0 := by linarith
    have hcoef : c₁ + (1 / 2 : ℝ) * h t * ζ * Λ₂ ≠ 0 := by linarith
    have hsq : ‖a - jumpLqrOptimalControl c₁ Λ₂ ζ h t x‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hcoef
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl; rfl

/-- Exact infimum `inf_{a ∈ ℝ^d} jumpLqrHamiltonianAnsatz(a)` when `2 c₁ + h(t) ζ Λ₂ > 0`. -/
theorem csInf_jumpLqrHamiltonianAnsatz {c₁ Λ₁ Λ₂ ζ : ℝ} (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {h : ℝ → ℝ} {t : ℝ} (hpos : 0 < 2 * c₁ + h t * ζ * Λ₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    sInf (Set.range (jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x)) =
      -(h t ^ 2 / (2 * (2 * c₁ + h t * ζ * Λ₂))) * ‖x‖ ^ 2 +
        (1 / 2 : ℝ) * h t * ((Sigma * Sigmaᵀ).trace + Λ₁ * ζ) := by
  rw [← jumpLqrHamiltonianAnsatz_optimalControl Sigma hpos.ne' x]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x
      (jumpLqrOptimalControl c₁ Λ₂ ζ h t x),
      by rintro _ ⟨a, rfl⟩; exact jumpLqrOptimalControl_le Sigma hpos x a⟩
      (Set.mem_range_self (jumpLqrOptimalControl c₁ Λ₂ ζ h t x))
  · exact le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨a, rfl⟩; exact jumpLqrOptimalControl_le Sigma hpos x a)

/-- Explicit Euclidean norm of `jumpLqrOptimalControl`. -/
theorem norm_jumpLqrOptimalControl (c₁ Λ₂ ζ : ℝ) (h : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖jumpLqrOptimalControl c₁ Λ₂ ζ h t x‖ =
      |h t / (2 * c₁ + h t * ζ * Λ₂)| * ‖x‖ := by
  rw [jumpLqrOptimalControl_apply, norm_smul, Real.norm_eq_abs, abs_neg]

/-- Control magnitude damping under controlled jump intensity: when `c₁ > 0`, `h(t) ≥ 0`,
`ζ ≥ 0`, and `Λ₂ ≥ 0`, `‖α*_{Λ₂}(t, x)‖ ≤ ‖α*_0(t, x)‖`. -/
theorem norm_jumpLqrOptimalControl_le_of_pos {c₁ Λ₂ ζ : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hc₁ : 0 < c₁) (hh : 0 ≤ h t) (hζ : 0 ≤ ζ) (hΛ₂ : 0 ≤ Λ₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖jumpLqrOptimalControl c₁ Λ₂ ζ h t x‖ ≤ ‖jumpLqrOptimalControl c₁ 0 ζ h t x‖ := by
  rw [norm_jumpLqrOptimalControl, norm_jumpLqrOptimalControl, mul_zero, add_zero]
  have hden : 0 < 2 * c₁ + h t * ζ * Λ₂ := by positivity
  have hden0 : 0 < 2 * c₁ := by positivity
  rw [abs_of_nonneg (div_nonneg hh hden.le), abs_of_nonneg (div_nonneg hh hden0.le)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  refine div_le_div_of_nonneg_left hh hden0 ?_
  have hprod : 0 ≤ h t * ζ * Λ₂ := by positivity
  linarith

/-- Strict control magnitude damping: for `c₁ > 0`, `h(t) > 0`, `ζ > 0`, `x ≠ 0`, and
`0 ≤ Λ₂ < Λ₂'`, increasing the state-control jump intensity parameter strictly decreases
`‖α*(t, x)‖`. -/
theorem norm_jumpLqrOptimalControl_strictAnti {c₁ Λ₂ Λ₂' ζ : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hc₁ : 0 < c₁) (hh : 0 < h t) (hζ : 0 < ζ) (hΛ₂ : 0 ≤ Λ₂) (hΛ : Λ₂ < Λ₂')
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖jumpLqrOptimalControl c₁ Λ₂' ζ h t x‖ < ‖jumpLqrOptimalControl c₁ Λ₂ ζ h t x‖ := by
  rw [norm_jumpLqrOptimalControl, norm_jumpLqrOptimalControl]
  have hden : 0 < 2 * c₁ + h t * ζ * Λ₂ := by positivity
  have hden' : 0 < 2 * c₁ + h t * ζ * Λ₂' := by
    have hpos_Λ₂' : 0 < Λ₂' := lt_of_le_of_lt hΛ₂ hΛ
    positivity
  rw [abs_of_pos (div_pos hh hden'), abs_of_pos (div_pos hh hden)]
  refine mul_lt_mul_of_pos_right ?_ (norm_pos_iff.mpr hx)
  refine div_lt_div_of_pos_left hh hden ?_
  have hprod : 0 < h t * ζ := mul_pos hh hζ
  linarith [mul_lt_mul_of_pos_left hΛ hprod]

end HamiltonianAndOptimalControl

/-! ### Riccati ODE reduction, integral offset formula, and closed-form `Λ₂ = 0` solution -/

section RiccatiAndClosedForm

variable {d : ℕ}

/-- Algebraic decomposition of the Jump-LQR HJB expression with state running weight `b` on
`jumpLqrValueAnsatz h f`. -/
theorem jumpLqr_hjb_lhs_eq {b c₁ Λ₁ Λ₂ ζ : ℝ} (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {h f : ℝ → ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h t) (hf : DifferentiableAt ℝ f t)
    (hpos : 0 < 2 * c₁ + h t * ζ * Λ₂) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ jumpLqrValueAnsatz h f s x) t + b * ‖x‖ ^ 2 +
      sInf (Set.range (jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x)) =
      (1 / 2 : ℝ) * (deriv h t + 2 * b - h t ^ 2 / (2 * c₁ + h t * ζ * Λ₂)) * ‖x‖ ^ 2 +
        (deriv f t + (1 / 2 : ℝ) * h t * ((Sigma * Sigmaᵀ).trace + Λ₁ * ζ)) := by
  rw [deriv_jumpLqrValueAnsatz_time hh hf x, csInf_jumpLqrHamiltonianAnsatz Sigma hpos x]
  field_simp [hpos.ne']
  ring

/-- Reduction of the Jump-LQR HJB PDE with state running cost weight `b` to the Riccati ODE
`h'(t) + 2 b - h(t)² / (2 c₁ + h(t) ζ Λ₂) = 0` and scalar drift ODE
`f'(t) + (1 / 2) h(t) (Tr(Σ Σᵀ) + Λ₁ ζ) = 0`. -/
theorem jumpLqr_hjb_satisfied_of_riccati {b c₁ Λ₁ Λ₂ ζ : ℝ} (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {h f : ℝ → ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h t) (hf : DifferentiableAt ℝ f t)
    (hpos : 0 < 2 * c₁ + h t * ζ * Λ₂)
    (hriccati : deriv h t + 2 * b - h t ^ 2 / (2 * c₁ + h t * ζ * Λ₂) = 0)
    (hf_ode : deriv f t + (1 / 2 : ℝ) * h t * ((Sigma * Sigmaᵀ).trace + Λ₁ * ζ) = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ jumpLqrValueAnsatz h f s x) t + b * ‖x‖ ^ 2 +
      sInf (Set.range (jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x)) = 0 := by
  rw [jumpLqr_hjb_lhs_eq Sigma hh hf hpos x, hriccati, hf_ode]
  ring

/-- Specialization of `jumpLqr_hjb_satisfied_of_riccati` to `b = 0`. -/
theorem jumpLqr_hjb_satisfied_of_riccati_zero_b {c₁ Λ₁ Λ₂ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ) {h f : ℝ → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h t) (hf : DifferentiableAt ℝ f t)
    (hpos : 0 < 2 * c₁ + h t * ζ * Λ₂)
    (hriccati : deriv h t = h t ^ 2 / (2 * c₁ + h t * ζ * Λ₂))
    (hf_ode : deriv f t = -(1 / 2 : ℝ) * h t * ((Sigma * Sigmaᵀ).trace + Λ₁ * ζ))
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ jumpLqrValueAnsatz h f s x) t +
      sInf (Set.range (jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x)) = 0 := by
  have hres := jumpLqr_hjb_satisfied_of_riccati (b := 0) (Λ₁ := Λ₁) Sigma hh hf hpos
    (by rw [hriccati]; ring) (by rw [hf_ode]; ring) x
  simpa using hres

/-- Integral representation `f(t) = (1 / 2) (Tr(Σ Σᵀ) + Λ₁ ζ) ∫_t^T h(s) ds` for the state-free
value offset in the jump-LQR problem. -/
def jumpLqrIntegralF (Λ₁ ζ traceSigma T : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (traceSigma + Λ₁ * ζ) * ∫ s in t..T, h s

theorem jumpLqrIntegralF_def (Λ₁ ζ traceSigma T : ℝ) (h : ℝ → ℝ) :
    jumpLqrIntegralF Λ₁ ζ traceSigma T h =
      fun t ↦ (1 / 2 : ℝ) * (traceSigma + Λ₁ * ζ) * ∫ s in t..T, h s := by
  ext t; rw [jumpLqrIntegralF]

@[simp, grind =]
theorem jumpLqrIntegralF_apply (Λ₁ ζ traceSigma T : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    jumpLqrIntegralF Λ₁ ζ traceSigma T h t =
      (1 / 2 : ℝ) * (traceSigma + Λ₁ * ζ) * ∫ s in t..T, h s := by
  rw [jumpLqrIntegralF]

/-- Terminal condition `f(T) = 0` for `jumpLqrIntegralF`. -/
theorem jumpLqrIntegralF_terminal (Λ₁ ζ traceSigma T : ℝ) (h : ℝ → ℝ) :
    jumpLqrIntegralF Λ₁ ζ traceSigma T h T = 0 := by
  simp [jumpLqrIntegralF_apply]

/-- Fundamental Theorem of Calculus for `jumpLqrIntegralF`: when `h` is continuous, the
derivative of `t ↦ (1 / 2) (traceSigma + Λ₁ ζ) ∫_t^T h(s) ds` is
`-(1 / 2) h(t) (traceSigma + Λ₁ ζ)`. -/
theorem hasDerivAt_jumpLqrIntegralF (Λ₁ ζ traceSigma T : ℝ) {h : ℝ → ℝ} (hh : Continuous h)
    (t : ℝ) :
    HasDerivAt (jumpLqrIntegralF Λ₁ ζ traceSigma T h)
      (-(1 / 2 : ℝ) * h t * (traceSigma + Λ₁ * ζ)) t := by
  have hfun : jumpLqrIntegralF Λ₁ ζ traceSigma T h =
      fun s ↦ -((1 / 2 : ℝ) * (traceSigma + Λ₁ * ζ)) * ∫ u in T..s, h u := by
    ext s
    rw [jumpLqrIntegralF_apply, intervalIntegral.integral_symm]
    ring
  rw [hfun]
  have hint := intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable T t)
    (hh.stronglyMeasurableAtFilter volume (𝓝 t)) hh.continuousAt
  convert hint.const_mul (-((1 / 2 : ℝ) * (traceSigma + Λ₁ * ζ))) using 1
  ring

/-- Derivative of `jumpLqrIntegralF` via the Fundamental Theorem of Calculus. -/
theorem deriv_jumpLqrIntegralF (Λ₁ ζ traceSigma T : ℝ) {h : ℝ → ℝ} (hh : Continuous h) (t : ℝ) :
    deriv (jumpLqrIntegralF Λ₁ ζ traceSigma T h) t =
      -(1 / 2 : ℝ) * h t * (traceSigma + Λ₁ * ζ) :=
  (hasDerivAt_jumpLqrIntegralF Λ₁ ζ traceSigma T hh t).deriv

/-- Closed-form Riccati solution `h(t) = 2 c₁ c₂ / (c₁ + c₂ (T - t))` in the constant-intensity
regime `Λ₂ = 0`. -/
def jumpLqrClosedFormH (c₁ c₂ T t : ℝ) : ℝ :=
  (2 * c₁ * c₂) / (c₁ + c₂ * (T - t))

theorem jumpLqrClosedFormH_def (c₁ c₂ T : ℝ) :
    jumpLqrClosedFormH c₁ c₂ T = fun t ↦ (2 * c₁ * c₂) / (c₁ + c₂ * (T - t)) := by
  ext t; rw [jumpLqrClosedFormH]

@[simp, grind =]
theorem jumpLqrClosedFormH_apply (c₁ c₂ T t : ℝ) :
    jumpLqrClosedFormH c₁ c₂ T t = (2 * c₁ * c₂) / (c₁ + c₂ * (T - t)) := by
  rw [jumpLqrClosedFormH]

/-- Closed-form offset solution `(traceSigma + Λ₁ ζ) c₁ log((c₂ / c₁) (T - t) + 1)` in the
constant-intensity regime `Λ₂ = 0`. -/
def jumpLqrClosedFormF (c₁ c₂ Λ₁ ζ traceSigma T t : ℝ) : ℝ :=
  (traceSigma + Λ₁ * ζ) * c₁ * Real.log ((c₂ / c₁) * (T - t) + 1)

theorem jumpLqrClosedFormF_def (c₁ c₂ Λ₁ ζ traceSigma T : ℝ) :
    jumpLqrClosedFormF c₁ c₂ Λ₁ ζ traceSigma T =
      fun t ↦ (traceSigma + Λ₁ * ζ) * c₁ * Real.log ((c₂ / c₁) * (T - t) + 1) := by
  ext t; rw [jumpLqrClosedFormF]

@[simp, grind =]
theorem jumpLqrClosedFormF_apply (c₁ c₂ Λ₁ ζ traceSigma T t : ℝ) :
    jumpLqrClosedFormF c₁ c₂ Λ₁ ζ traceSigma T t =
      (traceSigma + Λ₁ * ζ) * c₁ * Real.log ((c₂ / c₁) * (T - t) + 1) := by
  rw [jumpLqrClosedFormF]

/-- Terminal boundary condition `jumpLqrClosedFormH c₁ c₂ T T = 2 c₂` when `c₁ ≠ 0`. -/
theorem jumpLqrClosedFormH_terminal {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ T : ℝ) :
    jumpLqrClosedFormH c₁ c₂ T T = 2 * c₂ := by
  rw [jumpLqrClosedFormH_apply, sub_self, mul_zero, add_zero]
  field_simp [hc₁]

/-- Terminal boundary condition `jumpLqrClosedFormF c₁ c₂ Λ₁ ζ traceSigma T T = 0`. -/
theorem jumpLqrClosedFormF_terminal (c₁ c₂ Λ₁ ζ traceSigma T : ℝ) :
    jumpLqrClosedFormF c₁ c₂ Λ₁ ζ traceSigma T T = 0 := by
  simp [jumpLqrClosedFormF_apply]

/-- Closed-form constant-intensity optimal feedback control
`α*(t, x) = -(c₂ / (c₁ + c₂ (T - t))) • x` for `Λ₂ = 0` when `c₁ ≠ 0`. -/
theorem jumpLqrOptimalControl_closedForm {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ ζ T t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    jumpLqrOptimalControl c₁ 0 ζ (jumpLqrClosedFormH c₁ c₂ T) t x =
      (-(c₂ / (c₁ + c₂ * (T - t)))) • x := by
  rw [jumpLqrOptimalControl_apply, jumpLqrClosedFormH_apply, mul_zero, add_zero]
  congr 2
  field_simp [hc₁]

/-- Exact derivative `HasDerivAt` of `jumpLqrClosedFormH`: satisfies the constant-intensity
Riccati ODE `h'(t) = h(t)² / (2 c₁)`. -/
theorem hasDerivAt_jumpLqrClosedFormH {c₁ c₂ T t : ℝ}
    (hden : c₁ + c₂ * (T - t) ≠ 0) :
    HasDerivAt (jumpLqrClosedFormH c₁ c₂ T)
      (jumpLqrClosedFormH c₁ c₂ T t ^ 2 / (2 * c₁)) t := by
  rw [jumpLqrClosedFormH_def]
  have hinner : HasDerivAt (fun s : ℝ ↦ c₁ + c₂ * (T - s)) (-c₂) t := by
    simpa using
      (((hasDerivAt_const t T).fun_sub (hasDerivAt_id' t)).const_mul c₂).const_add c₁
  by_cases hc₁ : c₁ = 0
  · subst hc₁
    have hzero : (fun s : ℝ ↦ (2 * 0 * c₂) / (0 + c₂ * (T - s))) = fun _ ↦ 0 := by
      ext s; simp
    rw [hzero]
    simpa using hasDerivAt_const t (0 : ℝ)
  · convert (hasDerivAt_const t (2 * c₁ * c₂)).div hinner hden using 1
    dsimp only
    field_simp [hc₁, hden]
    ring

/-- Derivative of `jumpLqrClosedFormH` in the constant-intensity regime (`Λ₂ = 0`). -/
theorem deriv_jumpLqrClosedFormH {c₁ c₂ T t : ℝ} (hden : c₁ + c₂ * (T - t) ≠ 0) :
    deriv (jumpLqrClosedFormH c₁ c₂ T) t =
      jumpLqrClosedFormH c₁ c₂ T t ^ 2 / (2 * c₁) :=
  (hasDerivAt_jumpLqrClosedFormH hden).deriv

/-- Exact derivative `HasDerivAt` of `jumpLqrClosedFormF`: satisfies
`f'(t) = -(1 / 2) h(t) (traceSigma + Λ₁ ζ)`. -/
theorem hasDerivAt_jumpLqrClosedFormF {c₁ c₂ Λ₁ ζ traceSigma T t : ℝ}
    (hc₁ : c₁ ≠ 0) (harg : (c₂ / c₁) * (T - t) + 1 ≠ 0) :
    HasDerivAt (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ traceSigma T)
      (-(1 / 2 : ℝ) * jumpLqrClosedFormH c₁ c₂ T t * (traceSigma + Λ₁ * ζ)) t := by
  rw [jumpLqrClosedFormF_def]
  have hlin : HasDerivAt (fun s : ℝ ↦ (c₂ / c₁) * (T - s) + 1) (-(c₂ / c₁)) t := by
    simpa using
      (((hasDerivAt_const t T).fun_sub (hasDerivAt_id' t)).const_mul (c₂ / c₁)).add_const 1
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log ((c₂ / c₁) * (T - s) + 1))
      (-(c₂ / c₁) / ((c₂ / c₁) * (T - t) + 1)) t := hlin.log harg
  have harg_eq : (c₂ / c₁) * (T - t) + 1 = (c₁ + c₂ * (T - t)) / c₁ := by
    field_simp [hc₁]
    ring
  have hden : c₁ + c₂ * (T - t) ≠ 0 := by
    intro hzero
    apply harg
    rw [harg_eq, hzero, zero_div]
  convert hlog.const_mul ((traceSigma + Λ₁ * ζ) * c₁) using 1
  rw [jumpLqrClosedFormH_apply, harg_eq]
  field_simp [hc₁, hden]

/-- Derivative of `jumpLqrClosedFormF` in the constant-intensity regime (`Λ₂ = 0`). -/
theorem deriv_jumpLqrClosedFormF {c₁ c₂ Λ₁ ζ traceSigma T t : ℝ}
    (hc₁ : c₁ ≠ 0) (harg : (c₂ / c₁) * (T - t) + 1 ≠ 0) :
    deriv (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ traceSigma T) t =
      -(1 / 2 : ℝ) * jumpLqrClosedFormH c₁ c₂ T t * (traceSigma + Λ₁ * ζ) :=
  (hasDerivAt_jumpLqrClosedFormF hc₁ harg).deriv

/-- Continuity of `jumpLqrClosedFormH` on `[0, T]` when `c₁ > 0` and `c₂ ≥ 0`. -/
theorem continuousOn_jumpLqrClosedFormH {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (T : ℝ) :
    ContinuousOn (jumpLqrClosedFormH c₁ c₂ T) (Set.Icc 0 T) := by
  rw [jumpLqrClosedFormH_def]
  refine ContinuousOn.div continuousOn_const
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
    fun s hs ↦ ?_
  have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
  exact ne_of_gt (by positivity)

/-- Continuity of `jumpLqrClosedFormF` on `[0, T]` when `c₁ > 0` and `c₂ ≥ 0`. -/
theorem continuousOn_jumpLqrClosedFormF {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (Λ₁ ζ traceSigma T : ℝ) :
    ContinuousOn (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ traceSigma T) (Set.Icc 0 T) := by
  rw [jumpLqrClosedFormF_def]
  refine continuousOn_const.mul (Real.continuousOn_log.comp
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add continuousOn_const)
    fun s hs ↦ ?_)
  have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
  exact ne_of_gt (by positivity)

/-- Continuity of `deriv (jumpLqrClosedFormH c₁ c₂ T)` on `[0, T)` when `c₁ > 0` and `c₂ ≥ 0`. -/
theorem continuousOn_deriv_jumpLqrClosedFormH {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (T : ℝ) :
    ContinuousOn (deriv (jumpLqrClosedFormH c₁ c₂ T)) (Set.Ico 0 T) := by
  refine ContinuousOn.congr
    (((continuousOn_jumpLqrClosedFormH hc₁ hc₂ T).mono Set.Ico_subset_Icc_self).pow 2 |>.div_const
      (2 * c₁))
    fun s hs ↦ ?_
  have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
  exact deriv_jumpLqrClosedFormH (ne_of_gt (by positivity))

/-- Continuity of `deriv (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ traceSigma T)` on `[0, T)` when
`c₁ > 0` and `c₂ ≥ 0`. -/
theorem continuousOn_deriv_jumpLqrClosedFormF {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (Λ₁ ζ traceSigma T : ℝ) :
    ContinuousOn (deriv (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ traceSigma T)) (Set.Ico 0 T) := by
  have hfn : ContinuousOn
      (fun s ↦ -(1 / 2 : ℝ) * jumpLqrClosedFormH c₁ c₂ T s * (traceSigma + Λ₁ * ζ))
      (Set.Ico 0 T) :=
    (continuousOn_const.mul
      ((continuousOn_jumpLqrClosedFormH hc₁ hc₂ T).mono Set.Ico_subset_Icc_self)).mul
      continuousOn_const
  refine hfn.congr fun s hs ↦ ?_
  have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
  exact deriv_jumpLqrClosedFormF hc₁.ne' (ne_of_gt (by positivity))

/-- Equivalence of `jumpLqrIntegralF` evaluated on `jumpLqrClosedFormH` with `jumpLqrClosedFormF`
for `c₁ > 0`, `c₂ ≥ 0`, and `t ≤ T` via the Fundamental Theorem of Calculus. -/
theorem jumpLqrIntegralF_closedFormH_eq {c₁ c₂ Λ₁ ζ traceSigma T t : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (ht : t ≤ T) :
    jumpLqrIntegralF Λ₁ ζ traceSigma T (jumpLqrClosedFormH c₁ c₂ T) t =
      jumpLqrClosedFormF c₁ c₂ Λ₁ ζ traceSigma T t := by
  rw [jumpLqrIntegralF_apply]
  have hcont : ContinuousOn (jumpLqrClosedFormH c₁ c₂ T) (Set.uIcc t T) := by
    rw [Set.uIcc_of_le ht, jumpLqrClosedFormH_def]
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
      fun s hs ↦ ?_
    have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
    exact ne_of_gt (by positivity)
  have hderiv : ∀ s ∈ Set.uIcc t T,
      HasDerivAt (fun u ↦ -jumpLqrClosedFormF c₁ c₂ Λ₁ ζ traceSigma T u)
        ((1 / 2 : ℝ) * (traceSigma + Λ₁ * ζ) * jumpLqrClosedFormH c₁ c₂ T s) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
    have harg : (c₂ / c₁) * (T - s) + 1 ≠ 0 := ne_of_gt (by positivity)
    convert (hasDerivAt_jumpLqrClosedFormF (Λ₁ := Λ₁) (ζ := ζ) (traceSigma := traceSigma)
      hc₁.ne' harg).neg using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_const.mul hcont).intervalIntegrable)
  rw [← intervalIntegral.integral_const_mul]
  rw [hftc, jumpLqrClosedFormF_terminal]
  ring

/-- The closed-form pair `(jumpLqrClosedFormH, jumpLqrClosedFormF)` satisfies the Jump-LQR HJB
equation and terminal condition at `t = T` in the constant-intensity regime `Λ₂ = 0` whenever
`c₁ > 0`, `c₂ ≥ 0`, and `t ≤ T`. -/
theorem jumpLqr_closedForm_satisfies_hjb {c₁ c₂ Λ₁ ζ T t : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (ht : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ jumpLqrValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
        (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) s x) t +
      sInf (Set.range (jumpLqrHamiltonianAnsatz c₁ Λ₁ 0 ζ Sigma
        (jumpLqrClosedFormH c₁ c₂ T t) x)) = 0 ∧
    jumpLqrValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
        (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) T x =
      jumpLqrTerminalCost c₂ x := by
  have hTt : 0 ≤ T - t := sub_nonneg.mpr ht
  have hden_pos : 0 < c₁ + c₂ * (T - t) := by positivity
  have harg_pos : 0 < (c₂ / c₁) * (T - t) + 1 := by positivity
  have hh_deriv := hasDerivAt_jumpLqrClosedFormH (T := T) (t := t) hden_pos.ne'
  have hf_deriv := hasDerivAt_jumpLqrClosedFormF (Λ₁ := Λ₁) (ζ := ζ)
    (traceSigma := (Sigma * Sigmaᵀ).trace) (T := T) (t := t) hc₁.ne' harg_pos.ne'
  refine ⟨?_, jumpLqrValueAnsatz_terminal (jumpLqrClosedFormH_terminal hc₁.ne' c₂ T)
    (jumpLqrClosedFormF_terminal c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) x⟩
  refine jumpLqr_hjb_satisfied_of_riccati_zero_b Sigma hh_deriv.differentiableAt
    hf_deriv.differentiableAt (by linarith) ?_ hf_deriv.deriv x
  rw [hh_deriv.deriv, mul_zero, add_zero]

end RiccatiAndClosedForm

/-! ### Bridge to the controlled jump-diffusion verification theorem -/

section VerificationBridge

variable {d : ℕ}

/-- Negated quadratic value function Ansatz `-V(t, x) = -((1 / 2) h(t) ‖x‖² + f(t))` casting
the Jump-LQR cost-minimization problem into the reward-maximization HJB setting. -/
def jumpLqrNegValueAnsatz (h f : ℝ → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  -jumpLqrValueAnsatz h f p.1 p.2

theorem jumpLqrNegValueAnsatz_def (h f : ℝ → ℝ) :
    jumpLqrNegValueAnsatz (d := d) h f = fun p ↦ -jumpLqrValueAnsatz h f p.1 p.2 := by
  ext p; rw [jumpLqrNegValueAnsatz]

@[simp, grind =]
theorem jumpLqrNegValueAnsatz_apply (h f : ℝ → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    jumpLqrNegValueAnsatz h f p = -jumpLqrValueAnsatz h f p.1 p.2 := by
  rw [jumpLqrNegValueAnsatz]

/-- Evaluation of `jumpLqrNegValueAnsatz` on a space-time pair `(t, x)`. -/
theorem jumpLqrNegValueAnsatz_pair (h f : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    jumpLqrNegValueAnsatz h f (t, x) = -jumpLqrValueAnsatz h f t x := by
  rw [jumpLqrNegValueAnsatz_apply]

/-- Terminal matching for `jumpLqrNegValueAnsatz`: when `h(T) = 2 c₂` and `f(T) = 0`,
`(-V)(T, x) = -c₂ ‖x‖²`. -/
theorem jumpLqrNegValueAnsatz_terminal {h f : ℝ → ℝ} {T c₂ : ℝ} (hh : h T = 2 * c₂)
    (hf : f T = 0) (x : EuclideanSpace ℝ (Fin d)) :
    jumpLqrNegValueAnsatz h f (T, x) = -jumpLqrTerminalCost c₂ x := by
  rw [jumpLqrNegValueAnsatz_pair, jumpLqrValueAnsatz_terminal hh hf]

/-- Time derivative `HasDerivAt` of `jumpLqrNegValueAnsatz`. -/
theorem hasDerivAt_jumpLqrNegValueAnsatz_time {h f : ℝ → ℝ} {t h' f' : ℝ}
    (hh : HasDerivAt h h' t) (hf : HasDerivAt f f' t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ jumpLqrNegValueAnsatz h f (s, x))
      (-((1 / 2 : ℝ) * h' * ‖x‖ ^ 2 + f')) t := by
  simp_rw [jumpLqrNegValueAnsatz_pair]
  exact (hasDerivAt_jumpLqrValueAnsatz_time hh hf x).neg

/-- Partial time derivative `jumpCtrlTimeDeriv` of `jumpLqrNegValueAnsatz`. -/
theorem jumpCtrlTimeDeriv_jumpLqrNegValueAnsatz {h f : ℝ → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h t) (hf : DifferentiableAt ℝ f t)
    (x : EuclideanSpace ℝ (Fin d)) :
    jumpCtrlTimeDeriv (jumpLqrNegValueAnsatz h f) t x =
      -((1 / 2 : ℝ) * deriv h t * ‖x‖ ^ 2 + deriv f t) := by
  rw [jumpCtrlTimeDeriv_apply]
  exact (hasDerivAt_jumpLqrNegValueAnsatz_time hh.hasDerivAt hf.hasDerivAt x).deriv

/-- Spatial gradient `jumpCtrlSpaceGrad` of `jumpLqrNegValueAnsatz`. -/
theorem jumpCtrlSpaceGrad_jumpLqrNegValueAnsatz (h f : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    jumpCtrlSpaceGrad (jumpLqrNegValueAnsatz h f) t x = -(h t • x) := by
  rw [jumpCtrlSpaceGrad_apply]
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ jumpLqrNegValueAnsatz h f (t, y)) =
      -(fun z ↦ jumpLqrValueAnsatz h f t z) := by
    ext y; rw [jumpLqrNegValueAnsatz_pair, Pi.neg_apply]
  rw [hfun, TauCeti.gradient_neg, gradient_jumpLqrValueAnsatz]

/-- Spatial coordinate Hessian `jumpCtrlSpaceHessian` of `jumpLqrNegValueAnsatz`. -/
theorem jumpCtrlSpaceHessian_jumpLqrNegValueAnsatz (h f : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    jumpCtrlSpaceHessian (jumpLqrNegValueAnsatz h f) t x =
      -(h t • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [jumpCtrlSpaceHessian_apply]
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ jumpLqrNegValueAnsatz h f (t, y)) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ (-h t) • y := by
    funext y
    rw [← jumpCtrlSpaceGrad_apply, jumpCtrlSpaceGrad_jumpLqrNegValueAnsatz, neg_smul]
  have hfgrad : fderiv ℝ (gradient (fun y ↦ jumpLqrNegValueAnsatz h f (t, y))) x =
      (-h t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hgrad]
    exact ((hasFDerivAt_id x).const_smul (-h t)).fderiv
  ext i j
  rw [hessianMatrix_eq_inner_hessianOperator, ← TauCeti.fderiv_gradient, hfgrad]
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul, PiLp.single_apply, neg_mul]

/-- Controlled diffusion operator `jumpCtrlDiffusionOp` evaluated on `jumpLqrNegValueAnsatz`. -/
theorem jumpCtrlDiffusionOp_jumpLqrNegValueAnsatz (h f : ℝ → ℝ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x a : EuclideanSpace ℝ (Fin d)) :
    jumpCtrlDiffusionOp (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (jumpLqrNegValueAnsatz h f) t x a =
      -h t * ⟪a, x⟫_ℝ - (1 / 2 : ℝ) * h t * (Sigma * Sigmaᵀ).trace := by
  rw [jumpCtrlDiffusionOp_apply, jumpCtrlSpaceGrad_jumpLqrNegValueAnsatz,
    jumpCtrlSpaceHessian_jumpLqrNegValueAnsatz, inner_neg_right, real_inner_smul_right,
    Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_neg, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- Pointwise jump difference `jumpCtrlJumpDiff` evaluated on `jumpLqrNegValueAnsatz`. -/
theorem jumpCtrlJumpDiff_jumpLqrNegValueAnsatz (h f : ℝ → ℝ) (t : ℝ)
    (x z a : EuclideanSpace ℝ (Fin d)) :
    jumpCtrlJumpDiff (fun _ _ z _ ↦ z) (jumpLqrNegValueAnsatz h f) t x z a =
      -(h t * ⟪x, z⟫_ℝ + (1 / 2 : ℝ) * h t * ‖z‖ ^ 2) := by
  rw [jumpCtrlJumpDiff_apply, jumpLqrNegValueAnsatz_pair, jumpLqrNegValueAnsatz_pair,
    sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, jumpLqrValueAnsatz_jumpDiff]

/-- `μZ`-integrability of the jump increment for `jumpLqrNegValueAnsatz` when `μZ` has finite
first and second moments. -/
theorem integrable_jumpCtrlJumpDiff_jumpLqrNegValueAnsatz (h f : ℝ → ℝ) (t : ℝ)
    (x a : EuclideanSpace ℝ (Fin d)) {μZ : Measure (EuclideanSpace ℝ (Fin d))}
    (hint_z : Integrable (fun z ↦ z) μZ) (hint_sq : Integrable (fun z ↦ ‖z‖ ^ 2) μZ) :
    Integrable (fun z ↦
      jumpCtrlJumpDiff (fun _ _ z _ ↦ z) (jumpLqrNegValueAnsatz h f) t x z a) μZ := by
  simp_rw [jumpCtrlJumpDiff_jumpLqrNegValueAnsatz]
  have hint_inner : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪x, z⟫_ℝ) μZ :=
    (innerSL ℝ x).integrable_comp hint_z
  exact ((hint_inner.const_mul (h t)).add (hint_sq.const_mul ((1 / 2 : ℝ) * h t))).neg

/-- Expected jump increment `jumpCtrlJumpIntegral` evaluated on `jumpLqrNegValueAnsatz`. -/
theorem jumpCtrlJumpIntegral_jumpLqrNegValueAnsatz (h f : ℝ → ℝ) (t : ℝ)
    (x a : EuclideanSpace ℝ (Fin d)) {μZ : Measure (EuclideanSpace ℝ (Fin d))} {ζ : ℝ}
    (hint_z : Integrable (fun z ↦ z) μZ) (hint_sq : Integrable (fun z ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ) :
    jumpCtrlJumpIntegral μZ (fun _ _ z _ ↦ z) (jumpLqrNegValueAnsatz h f) t x a =
      -((1 / 2 : ℝ) * h t * ζ) := by
  rw [jumpCtrlJumpIntegral_apply]
  have heq : (fun z ↦
      jumpCtrlJumpDiff (fun _ _ z _ ↦ z) (jumpLqrNegValueAnsatz h f) t x z a) =
      fun z ↦ -(jumpLqrValueAnsatz h f t (x + z) - jumpLqrValueAnsatz h f t x) := by
    ext z
    rw [jumpCtrlJumpDiff_apply, jumpLqrNegValueAnsatz_pair, jumpLqrNegValueAnsatz_pair]
    ring
  rw [heq, integral_neg,
    integral_jumpLqrValueAnsatz_jumpDiff h f t x hint_z hint_sq hmean hvar]

/-- Membership of `jumpLqrNegValueAnsatz h f` in `IsInJumpCtrlSpace` when `h, f` are continuous
on `[0, T]`, differentiable on `[0, T)` with continuous derivatives, and `μZ` has integrable first
and second moments. -/
theorem isInJumpCtrlSpace_jumpLqrNegValueAnsatz
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {T : ℝ} {h f : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc 0 T)) (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hdiff : ∀ s ∈ Set.Ico (0 : ℝ) T, DifferentiableAt ℝ h s ∧ DifferentiableAt ℝ f s)
    (hh_deriv_cont : ContinuousOn (deriv h) (Set.Ico 0 T))
    (hf_deriv_cont : ContinuousOn (deriv f) (Set.Ico 0 T))
    (hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μZ)
    (hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ) :
    IsInJumpCtrlSpace μZ T Set.univ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
      (fun _ _ z _ ↦ z) (jumpLqrNegValueAnsatz h f) := by
  rw [isInJumpCtrlSpace_iff, isInJumpCtrlClassV_iff, isJumpCtrlC12_iff]
  have hh_fst_Icc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ h p.1)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    hh_cont.comp continuousOn_fst (fun _ hp ↦ hp.1)
  have hf_fst_Icc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p.1)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    hf_cont.comp continuousOn_fst (fun _ hp ↦ hp.1)
  have hnorm_sq : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖p.2‖ ^ 2) :=
    continuous_snd.norm.pow 2
  have hcont_Icc : ContinuousOn (jumpLqrNegValueAnsatz (d := d) h f)
      (Set.Icc 0 T ×ˢ Set.univ) := by
    have heq : jumpLqrNegValueAnsatz (d := d) h f =
        fun p ↦ -((1 / 2 : ℝ) * h p.1 * ‖p.2‖ ^ 2 + f p.1) := by
      ext p; rw [jumpLqrNegValueAnsatz_apply, jumpLqrValueAnsatz_apply]
    rw [heq]
    exact (((continuousOn_const.mul hh_fst_Icc).mul hnorm_sq.continuousOn).add
      hf_fst_Icc).neg
  have hh_fst_Ico : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ h p.1)
      (Set.Ico 0 T ×ˢ Set.univ) :=
    hh_fst_Icc.mono (Set.prod_mono Set.Ico_subset_Icc_self subset_rfl)
  refine ⟨hcont_Icc, ⟨⟨hcont_Icc.mono (Set.prod_mono Set.Ico_subset_Icc_self subset_rfl),
    fun t ht x ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩, fun t _ x _ a _ ↦
      integrable_jumpCtrlJumpDiff_jumpLqrNegValueAnsatz h f t x a hint_z hint_sq⟩⟩
  · exact (hasDerivAt_jumpLqrNegValueAnsatz_time (hdiff t ht).1.hasDerivAt
      (hdiff t ht).2.hasDerivAt x).differentiableAt
  · have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ jumpLqrNegValueAnsatz h f (t, y)) =
        fun y ↦ -((1 / 2 : ℝ) * h t * ‖y‖ ^ 2 + f t) := by
      ext y; rw [jumpLqrNegValueAnsatz_pair, jumpLqrValueAnsatz_apply]
    rw [heq]
    have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦
        -((1 / 2 : ℝ) * h t * ‖y‖ ^ 2 + f t)) :=
      ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).add contDiff_const).neg
    exact hcd.contDiffAt
  · have hdh_fst : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv h p.1)
        (Set.Ico 0 T ×ˢ Set.univ) :=
      hh_deriv_cont.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hdf_fst : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv f p.1)
        (Set.Ico 0 T ×ˢ Set.univ) :=
      hf_deriv_cont.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have htd : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          -((1 / 2 : ℝ) * deriv h p.1 * ‖p.2‖ ^ 2 + deriv f p.1))
        (Set.Ico 0 T ×ˢ Set.univ) :=
      (((continuousOn_const.mul hdh_fst).mul hnorm_sq.continuousOn).add hdf_fst).neg
    refine htd.congr fun p hp ↦ ?_
    exact jumpCtrlTimeDeriv_jumpLqrNegValueAnsatz (hdiff p.1 hp.1).1 (hdiff p.1 hp.1).2 p.2
  · simp_rw [jumpCtrlSpaceGrad_jumpLqrNegValueAnsatz]
    exact (hh_fst_Ico.smul continuous_snd.continuousOn).neg
  · simp_rw [jumpCtrlSpaceHessian_jumpLqrNegValueAnsatz]
    exact (hh_fst_Ico.smul continuousOn_const).neg

/-- Exact identification between `jumpCtrlHamiltonian` on `jumpLqrNegValueAnsatz` with negated
LQR costs and `-jumpLqrHamiltonianAnsatz`. -/
theorem jumpCtrlHamiltonian_jumpLqrNegValueAnsatz
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {c₁ Λ₁ Λ₂ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (h f : ℝ → ℝ) (t : ℝ)
    (x a : EuclideanSpace ℝ (Fin d))
    (hint_z : Integrable (fun z ↦ z) μZ) (hint_sq : Integrable (fun z ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ) :
    jumpCtrlHamiltonian μZ (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun _ _ a ↦ a)
      (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
      (fun _ _ z _ ↦ z) (jumpLqrNegValueAnsatz h f) t x a =
      -jumpLqrHamiltonianAnsatz c₁ Λ₁ Λ₂ ζ Sigma (h t) x a := by
  rw [jumpCtrlHamiltonian_apply, jumpCtrlDiffusionOp_jumpLqrNegValueAnsatz,
    jumpCtrlJumpIntegral_jumpLqrNegValueAnsatz h f t x a hint_z hint_sq hmean hvar,
    jumpLqrIntensity_apply, jumpLqrHamiltonianAnsatz_apply]
  ring

/-- `jumpLqrOptimalControl` maximizes `jumpCtrlHamiltonian` on `jumpLqrNegValueAnsatz` whenever
`2 c₁ + h(t) ζ Λ₂ > 0`. -/
theorem jumpLqrOptimalControl_maximizes_jumpCtrlHamiltonian
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {c₁ Λ₁ Λ₂ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ) {h : ℝ → ℝ} (f : ℝ → ℝ) {t : ℝ}
    (hint_z : Integrable (fun z ↦ z) μZ) (hint_sq : Integrable (fun z ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ)
    (hpos : 0 < 2 * c₁ + h t * ζ * Λ₂) (x a : EuclideanSpace ℝ (Fin d)) :
    jumpCtrlHamiltonian μZ (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun _ _ a ↦ a)
      (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
      (fun _ _ z _ ↦ z) (jumpLqrNegValueAnsatz h f) t x a ≤
      jumpCtrlHamiltonian μZ (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun _ _ a ↦ a)
        (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
        (fun _ _ z _ ↦ z) (jumpLqrNegValueAnsatz h f) t x
        (jumpLqrOptimalControl c₁ Λ₂ ζ h t x) := by
  rw [jumpCtrlHamiltonian_jumpLqrNegValueAnsatz μZ Sigma h f t x a hint_z hint_sq hmean hvar,
    jumpCtrlHamiltonian_jumpLqrNegValueAnsatz μZ Sigma h f t x
      (jumpLqrOptimalControl c₁ Λ₂ ζ h t x) hint_z hint_sq hmean hvar]
  exact neg_le_neg (jumpLqrOptimalControl_le Sigma hpos x a)

/-- `jumpLqrNegValueAnsatz h f` solves the classical HJB equation `IsJumpCtrlHJBSolution` for
the negated Jump-LQR costs whenever `h` and `f` solve the Riccati and scalar offset ODEs on
`[0, T)` with terminal conditions `h(T) = 2 c₂`, `f(T) = 0`, and `2 c₁ + h(s) ζ Λ₂ > 0`. -/
theorem isJumpCtrlHJBSolution_jumpLqrNegValueAnsatz
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {T c₁ c₂ Λ₁ Λ₂ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ) {h f : ℝ → ℝ}
    (hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μZ)
    (hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ)
    (hdiff : ∀ s ∈ Set.Ico (0 : ℝ) T, DifferentiableAt ℝ h s ∧ DifferentiableAt ℝ f s)
    (hpos : ∀ s ∈ Set.Ico (0 : ℝ) T, 0 < 2 * c₁ + h s * ζ * Λ₂)
    (hriccati : ∀ s ∈ Set.Ico (0 : ℝ) T, deriv h s = h s ^ 2 / (2 * c₁ + h s * ζ * Λ₂))
    (hf_ode : ∀ s ∈ Set.Ico (0 : ℝ) T,
      deriv f s = -(1 / 2 : ℝ) * h s * ((Sigma * Sigmaᵀ).trace + Λ₁ * ζ))
    (hhT : h T = 2 * c₂) (hfT : f T = 0) :
    IsJumpCtrlHJBSolution μZ T Set.univ Set.univ (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2)
      (fun y ↦ -jumpLqrTerminalCost c₂ y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a) (fun _ _ z _ ↦ z)
      (jumpLqrNegValueAnsatz h f) := by
  rw [isJumpCtrlHJBSolution_iff]
  refine ⟨⟨0, trivial⟩, fun t ht x _ ↦ ?_, fun x _ ↦ jumpLqrNegValueAnsatz_terminal hhT hfT x⟩
  have hmax : ∀ a ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      jumpCtrlHamiltonian μZ (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun _ _ a ↦ a)
        (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
        (fun _ _ z _ ↦ z) (jumpLqrNegValueAnsatz h f) t x a ≤
        jumpCtrlHamiltonian μZ (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun _ _ a ↦ a)
          (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
          (fun _ _ z _ ↦ z) (jumpLqrNegValueAnsatz h f) t x
          (jumpLqrOptimalControl c₁ Λ₂ ζ h t x) :=
    fun a _ ↦ jumpLqrOptimalControl_maximizes_jumpCtrlHamiltonian μZ Sigma f hint_z hint_sq
      hmean hvar (hpos t ht) x a
  refine ⟨bddAbove_jumpCtrlHamiltonian_of_isMax _ _ _ _ _ _ _ t x hmax, ?_⟩
  rw [← jumpCtrlHamiltonian_eq_sSup_of_isMax _ _ _ _ _ _ _ t x trivial hmax,
    jumpCtrlTimeDeriv_jumpLqrNegValueAnsatz (hdiff t ht).1 (hdiff t ht).2 x,
    jumpCtrlHamiltonian_jumpLqrNegValueAnsatz μZ Sigma h f t x
      (jumpLqrOptimalControl c₁ Λ₂ ζ h t x) hint_z hint_sq hmean hvar,
    jumpLqrHamiltonianAnsatz_optimalControl Sigma (hpos t ht).ne' x,
    hriccati t ht, hf_ode t ht]
  field_simp [(hpos t ht).ne']
  ring

/-- Verification theorem for the Jump-LQR problem on `(h, f)` via `jumpCtrl_verification_theorem`:
establishes reward attainment for `jumpLqrOptimalControl`, global suboptimality of all admissible
controls `(X, α)`, and equality with `jumpCtrlValueFunction` on `-V(t, x)`. -/
theorem jumpLqr_verification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {T c₁ c₂ Λ₁ Λ₂ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)} {h f : ℝ → ℝ}
    (hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μZ)
    (hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ)
    (hh_cont : ContinuousOn h (Set.Icc 0 T)) (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hdiff : ∀ s ∈ Set.Ico (0 : ℝ) T, DifferentiableAt ℝ h s ∧ DifferentiableAt ℝ f s)
    (hh_deriv_cont : ContinuousOn (deriv h) (Set.Ico 0 T))
    (hf_deriv_cont : ContinuousOn (deriv f) (Set.Ico 0 T))
    (hpos : ∀ s ∈ Set.Ico (0 : ℝ) T, 0 < 2 * c₁ + h s * ζ * Λ₂)
    (hriccati : ∀ s ∈ Set.Ico (0 : ℝ) T, deriv h s = h s ^ 2 / (2 * c₁ + h s * ζ * Λ₂))
    (hf_ode : ∀ s ∈ Set.Ico (0 : ℝ) T,
      deriv f s = -(1 / 2 : ℝ) * h s * ((Sigma * Sigmaᵀ).trace + Λ₁ * ζ))
    (hhT : h T = 2 * c₂) (hfT : f T = 0) (hvD : jumpLqrNegValueAnsatz h f ∈ 𝒟)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin d)}
    {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hAdmHat : IsAdmissibleJumpControl P μZ T Set.univ Set.univ
      (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
      (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
      (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
      (fun _ _ z _ ↦ z) XHat (fun s ω ↦ jumpLqrOptimalControl c₁ Λ₂ ζ h s (XHat s ω)) t x) :
    jumpCtrlPolicyReward P T (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
      XHat (jumpLqrOptimalControl c₁ Λ₂ ζ h) t = jumpLqrNegValueAnsatz h f (t, x) ∧
    (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      IsAdmissibleJumpControl P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
        (fun _ _ z _ ↦ z) X α t x →
      jumpCtrlProcessReward P T (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2)
        (fun y ↦ -jumpLqrTerminalCost c₂ y) X α t ≤ jumpLqrNegValueAnsatz h f (t, x)) ∧
    jumpLqrNegValueAnsatz h f (t, x) =
      jumpCtrlValueFunction P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
        (fun _ _ z _ ↦ z) t x := by
  have hvSpace := isInJumpCtrlSpace_jumpLqrNegValueAnsatz μZ hh_cont hf_cont hdiff
    hh_deriv_cont hf_deriv_cont hint_z hint_sq
  have hhjb := isJumpCtrlHJBSolution_jumpLqrNegValueAnsatz μZ Sigma hint_z hint_sq hmean hvar
    hdiff hpos hriccati hf_ode hhT hfT
  exact jumpCtrl_verification_theorem hvSpace hvD hhjb (fun _ _ _ _ ↦ trivial)
    (fun s hs y _ a _ ↦ jumpLqrOptimalControl_maximizes_jumpCtrlHamiltonian μZ Sigma f
      hint_z hint_sq hmean hvar (hpos s hs) y a) ht hAdmHat

private lemma neg_integral_lqr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T c₁ c₂ : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (α : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    -(∫ ω, ((∫ s in t..T, -c₁ * ‖α s ω‖ ^ 2) + -jumpLqrTerminalCost c₂ (X T ω)) ∂P) =
      ∫ ω, ((∫ s in t..T, c₁ * ‖α s ω‖ ^ 2) + jumpLqrTerminalCost c₂ (X T ω)) ∂P := by
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [neg_add, ← intervalIntegral.integral_neg, neg_neg]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

/-- Cost-minimization form of `jumpLqr_verification`: the feedback control
`jumpLqrOptimalControl c₁ Λ₂ ζ h` attains `jumpLqrValueAnsatz h f t x`, every admissible pair
`(X, α)` incurs expected total cost at least `jumpLqrValueAnsatz h f t x`, and
`jumpLqrValueAnsatz h f t x` equals the negated optimal value function. -/
theorem jumpLqr_cost_verification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {T c₁ c₂ Λ₁ Λ₂ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)} {h f : ℝ → ℝ}
    (hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μZ)
    (hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ)
    (hh_cont : ContinuousOn h (Set.Icc 0 T)) (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hdiff : ∀ s ∈ Set.Ico (0 : ℝ) T, DifferentiableAt ℝ h s ∧ DifferentiableAt ℝ f s)
    (hh_deriv_cont : ContinuousOn (deriv h) (Set.Ico 0 T))
    (hf_deriv_cont : ContinuousOn (deriv f) (Set.Ico 0 T))
    (hpos : ∀ s ∈ Set.Ico (0 : ℝ) T, 0 < 2 * c₁ + h s * ζ * Λ₂)
    (hriccati : ∀ s ∈ Set.Ico (0 : ℝ) T, deriv h s = h s ^ 2 / (2 * c₁ + h s * ζ * Λ₂))
    (hf_ode : ∀ s ∈ Set.Ico (0 : ℝ) T,
      deriv f s = -(1 / 2 : ℝ) * h s * ((Sigma * Sigmaᵀ).trace + Λ₁ * ζ))
    (hhT : h T = 2 * c₂) (hfT : f T = 0) (hvD : jumpLqrNegValueAnsatz h f ∈ 𝒟)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin d)}
    {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hAdmHat : IsAdmissibleJumpControl P μZ T Set.univ Set.univ
      (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
      (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
      (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
      (fun _ _ z _ ↦ z) XHat (fun s ω ↦ jumpLqrOptimalControl c₁ Λ₂ ζ h s (XHat s ω)) t x) :
    (∫ ω, ((∫ s in t..T, c₁ * ‖jumpLqrOptimalControl c₁ Λ₂ ζ h s (XHat s ω)‖ ^ 2) +
        jumpLqrTerminalCost c₂ (XHat T ω)) ∂P) = jumpLqrValueAnsatz h f t x ∧
    (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      IsAdmissibleJumpControl P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
        (fun _ _ z _ ↦ z) X α t x →
      jumpLqrValueAnsatz h f t x ≤
        ∫ ω, ((∫ s in t..T, c₁ * ‖α s ω‖ ^ 2) + jumpLqrTerminalCost c₂ (X T ω)) ∂P) ∧
    jumpLqrValueAnsatz h f t x =
      -jumpCtrlValueFunction P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
        (fun _ _ z _ ↦ z) t x := by
  obtain ⟨hAtt, hOpt, hVal⟩ := jumpLqr_verification μZ Sigma hint_z hint_sq hmean hvar
    hh_cont hf_cont hdiff hh_deriv_cont hf_deriv_cont hpos hriccati hf_ode hhT hfT hvD ht hAdmHat
  refine ⟨?_, fun X α hAdm ↦ ?_, ?_⟩
  · have hAtt' := congrArg Neg.neg hAtt
    rw [jumpCtrlPolicyReward_apply, neg_integral_lqr, jumpLqrNegValueAnsatz_pair,
      neg_neg] at hAtt'
    exact hAtt'
  · have hOpt' := neg_le_neg (hOpt X α hAdm)
    rw [jumpCtrlProcessReward_apply, neg_integral_lqr, jumpLqrNegValueAnsatz_pair,
      neg_neg] at hOpt'
    exact hOpt'
  · rw [← hVal, jumpLqrNegValueAnsatz_pair, neg_neg]

/-- `IsInJumpCtrlSpace` membership for the closed-form constant-intensity (`Λ₂ = 0`) solution
`(jumpLqrClosedFormH, jumpLqrClosedFormF)` whenever `c₁ > 0`, `c₂ ≥ 0`, and `μZ` has integrable
first and second moments. -/
theorem isInJumpCtrlSpace_jumpLqrClosedForm
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {T c₁ c₂ Λ₁ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μZ)
    (hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ) :
    IsInJumpCtrlSpace μZ T Set.univ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
      (fun _ _ z _ ↦ z)
      (jumpLqrNegValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
        (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T)) := by
  refine isInJumpCtrlSpace_jumpLqrNegValueAnsatz μZ
    (continuousOn_jumpLqrClosedFormH hc₁ hc₂ T)
    (continuousOn_jumpLqrClosedFormF hc₁ hc₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T)
    (fun s hs ↦ ?_)
    (continuousOn_deriv_jumpLqrClosedFormH hc₁ hc₂ T)
    (continuousOn_deriv_jumpLqrClosedFormF hc₁ hc₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T)
    hint_z hint_sq
  have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
  exact ⟨(hasDerivAt_jumpLqrClosedFormH (ne_of_gt (by positivity))).differentiableAt,
    (hasDerivAt_jumpLqrClosedFormF hc₁.ne' (ne_of_gt (by positivity))).differentiableAt⟩

/-- `IsJumpCtrlHJBSolution` for the closed-form constant-intensity (`Λ₂ = 0`) solution
`(jumpLqrClosedFormH, jumpLqrClosedFormF)` whenever `c₁ > 0` and `c₂ ≥ 0`. -/
theorem isJumpCtrlHJBSolution_jumpLqrClosedForm
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {T c₁ c₂ Λ₁ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μZ)
    (hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ) :
    IsJumpCtrlHJBSolution μZ T Set.univ Set.univ (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2)
      (fun y ↦ -jumpLqrTerminalCost c₂ y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (fun _ _ a ↦ jumpLqrIntensity Λ₁ 0 a) (fun _ _ z _ ↦ z)
      (jumpLqrNegValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
        (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T)) := by
  refine isJumpCtrlHJBSolution_jumpLqrNegValueAnsatz μZ Sigma hint_z hint_sq hmean hvar
    (fun s hs ↦ ?_) (fun s _ ↦ by linarith) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    (jumpLqrClosedFormH_terminal hc₁.ne' c₂ T)
    (jumpLqrClosedFormF_terminal c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T)
  · have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
    exact ⟨(hasDerivAt_jumpLqrClosedFormH (ne_of_gt (by positivity))).differentiableAt,
      (hasDerivAt_jumpLqrClosedFormF hc₁.ne' (ne_of_gt (by positivity))).differentiableAt⟩
  · have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
    rw [deriv_jumpLqrClosedFormH (ne_of_gt (by positivity)), mul_zero, add_zero]
  · have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
    exact deriv_jumpLqrClosedFormF hc₁.ne' (ne_of_gt (by positivity))

/-- Specialization of `jumpLqr_verification` to the closed-form constant-intensity (`Λ₂ = 0`)
solution `(jumpLqrClosedFormH, jumpLqrClosedFormF)` via `jumpCtrl_verification_theorem`. -/
theorem jumpLqr_closedForm_verification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {T c₁ c₂ Λ₁ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μZ)
    (hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ)
    (hvD : jumpLqrNegValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
      (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) ∈ 𝒟)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin d)}
    {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hAdmHat : IsAdmissibleJumpControl P μZ T Set.univ Set.univ
      (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
      (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
      (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ 0 a)
      (fun _ _ z _ ↦ z) XHat
      (fun s ω ↦ jumpLqrOptimalControl c₁ 0 ζ (jumpLqrClosedFormH c₁ c₂ T) s (XHat s ω)) t x) :
    jumpCtrlPolicyReward P T (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
      XHat (jumpLqrOptimalControl c₁ 0 ζ (jumpLqrClosedFormH c₁ c₂ T)) t =
      jumpLqrNegValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
        (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) (t, x) ∧
    (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      IsAdmissibleJumpControl P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ 0 a)
        (fun _ _ z _ ↦ z) X α t x →
      jumpCtrlProcessReward P T (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2)
        (fun y ↦ -jumpLqrTerminalCost c₂ y) X α t ≤
        jumpLqrNegValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
          (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) (t, x)) ∧
    jumpLqrNegValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
        (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) (t, x) =
      jumpCtrlValueFunction P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ 0 a)
        (fun _ _ z _ ↦ z) t x := by
  refine jumpLqr_verification μZ Sigma hint_z hint_sq hmean hvar
    (continuousOn_jumpLqrClosedFormH hc₁ hc₂ T)
    (continuousOn_jumpLqrClosedFormF hc₁ hc₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T)
    (fun s hs ↦ ?_)
    (continuousOn_deriv_jumpLqrClosedFormH hc₁ hc₂ T)
    (continuousOn_deriv_jumpLqrClosedFormF hc₁ hc₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T)
    (fun _ _ ↦ by linarith) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    (jumpLqrClosedFormH_terminal hc₁.ne' c₂ T)
    (jumpLqrClosedFormF_terminal c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) hvD ht hAdmHat
  · have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
    exact ⟨(hasDerivAt_jumpLqrClosedFormH (ne_of_gt (by positivity))).differentiableAt,
      (hasDerivAt_jumpLqrClosedFormF hc₁.ne' (ne_of_gt (by positivity))).differentiableAt⟩
  · have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
    rw [deriv_jumpLqrClosedFormH (ne_of_gt (by positivity)), mul_zero, add_zero]
  · have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
    exact deriv_jumpLqrClosedFormF hc₁.ne' (ne_of_gt (by positivity))

/-- Cost-minimization form of `jumpLqr_closedForm_verification` in the constant-intensity
regime `Λ₂ = 0`. -/
theorem jumpLqr_closedForm_cost_verification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {T c₁ c₂ Λ₁ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μZ)
    (hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ)
    (hvD : jumpLqrNegValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
      (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) ∈ 𝒟)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin d)}
    {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hAdmHat : IsAdmissibleJumpControl P μZ T Set.univ Set.univ
      (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
      (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
      (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ 0 a)
      (fun _ _ z _ ↦ z) XHat
      (fun s ω ↦ jumpLqrOptimalControl c₁ 0 ζ (jumpLqrClosedFormH c₁ c₂ T) s (XHat s ω)) t x) :
    (∫ ω, ((∫ s in t..T, c₁ *
          ‖jumpLqrOptimalControl c₁ 0 ζ (jumpLqrClosedFormH c₁ c₂ T) s (XHat s ω)‖ ^ 2) +
        jumpLqrTerminalCost c₂ (XHat T ω)) ∂P) =
      jumpLqrValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
        (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) t x ∧
    (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      IsAdmissibleJumpControl P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ 0 a)
        (fun _ _ z _ ↦ z) X α t x →
      jumpLqrValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
          (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) t x ≤
        ∫ ω, ((∫ s in t..T, c₁ * ‖α s ω‖ ^ 2) + jumpLqrTerminalCost c₂ (X T ω)) ∂P) ∧
    jumpLqrValueAnsatz (jumpLqrClosedFormH c₁ c₂ T)
        (jumpLqrClosedFormF c₁ c₂ Λ₁ ζ (Sigma * Sigmaᵀ).trace T) t x =
      -jumpCtrlValueFunction P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ 0 a)
        (fun _ _ z _ ↦ z) t x := by
  obtain ⟨hAtt, hOpt, hVal⟩ := jumpLqr_closedForm_verification μZ Sigma hc₁ hc₂ hint_z hint_sq
    hmean hvar hvD ht hAdmHat
  refine ⟨?_, fun X α hAdm ↦ ?_, ?_⟩
  · have hAtt' := congrArg Neg.neg hAtt
    rw [jumpCtrlPolicyReward_apply, neg_integral_lqr, jumpLqrNegValueAnsatz_pair,
      neg_neg] at hAtt'
    exact hAtt'
  · have hOpt' := neg_le_neg (hOpt X α hAdm)
    rw [jumpCtrlProcessReward_apply, neg_integral_lqr, jumpLqrNegValueAnsatz_pair,
      neg_neg] at hOpt'
    exact hOpt'
  · rw [← hVal, jumpLqrNegValueAnsatz_pair, neg_neg]

end VerificationBridge

/-! ### Disproof of literal `\label{vv2}` lower integration bound `∫_0^T` vs `∫_t^T` -/

section LiteralVv2Erratum

variable {d : ℕ}
/-- Literal `\label{vv2}` objective using lower integration limit `0` instead of `t`. -/
def jumpLqrLiteralCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T c₁ c₂ : ℝ)
    (X α : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ((∫ s in (0 : ℝ)..T, c₁ * ‖α s ω‖ ^ 2) + jumpLqrTerminalCost c₂ (X T ω)) ∂P
@[simp, grind =] theorem jumpLqrLiteralCost_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T c₁ c₂ : ℝ) (X α : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : jumpLqrLiteralCost P T c₁ c₂ X α =
      ∫ ω, ((∫ s in (0 : ℝ)..T, c₁ * ‖α s ω‖ ^ 2) + jumpLqrTerminalCost c₂ (X T ω)) ∂P := by
  rw [jumpLqrLiteralCost]
/-- Time-`t` conditional LQR cost-to-go objective using the corrected integration range `∫_t^T`. -/
def jumpLqrTailCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (t T c₁ c₂ : ℝ)
    (X α : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ((∫ s in t..T, c₁ * ‖α s ω‖ ^ 2) + jumpLqrTerminalCost c₂ (X T ω)) ∂P
@[simp, grind =] theorem jumpLqrTailCost_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (t T c₁ c₂ : ℝ) (X α : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : jumpLqrTailCost P t T c₁ c₂ X α =
      ∫ ω, ((∫ s in t..T, c₁ * ‖α s ω‖ ^ 2) + jumpLqrTerminalCost c₂ (X T ω)) ∂P := by
  rw [jumpLqrTailCost]
/-- Splitting identity showing the `∫_0^T` expression adds pre-`t` control cost `∫_0^t` to the
time-`t` cost-to-go `∫_t^T`. -/
theorem jumpLqrLiteralCost_eq_add_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (t T c₁ c₂ : ℝ) (X α : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (hInt : ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ c₁ * ‖α s ω‖ ^ 2) volume 0 t ∧
      IntervalIntegrable (fun s ↦ c₁ * ‖α s ω‖ ^ 2) volume t T)
    (hHead : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t, c₁ * ‖α s ω‖ ^ 2) P)
    (hTail : Integrable (fun ω ↦ (∫ s in t..T, c₁ * ‖α s ω‖ ^ 2) +
      jumpLqrTerminalCost c₂ (X T ω)) P) : jumpLqrLiteralCost P T c₁ c₂ X α =
      (∫ ω, (∫ s in (0 : ℝ)..t, c₁ * ‖α s ω‖ ^ 2) ∂P) + jumpLqrTailCost P t T c₁ c₂ X α := by
  rw [jumpLqrLiteralCost, jumpLqrTailCost, ← integral_add hHead hTail]
  refine integral_congr_ae (hInt.mono fun ω ⟨h1, h2⟩ ↦ ?_)
  dsimp only; rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; ring
/-- Whenever `c₁ > 0`, `t > 0`, and a nonzero constant control `a₀ ≠ 0` is applied before `t`, the
literal `∫_0^T` objective strictly exceeds the time-`t` cost-to-go `∫_t^T` by `t * c₁ * ‖a₀‖²`. -/
theorem jumpLqrTailCost_lt_literalCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {t T c₁ c₂ : ℝ} (ht : 0 < t) (hc₁ : 0 < c₁)
    {a₀ : EuclideanSpace ℝ (Fin d)} (ha₀ : a₀ ≠ 0) (X α : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (hpre : ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ) t, α s ω = a₀)
    (hInt_tT : ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ c₁ * ‖α s ω‖ ^ 2) volume t T)
    (hTail : Integrable (fun ω ↦ (∫ s in t..T, c₁ * ‖α s ω‖ ^ 2) +
      jumpLqrTerminalCost c₂ (X T ω)) P) :
    jumpLqrTailCost P t T c₁ c₂ X α < jumpLqrLiteralCost P T c₁ c₂ X α := by
  have hhead_eq : ∀ ω, (∫ s in (0 : ℝ)..t, c₁ * ‖α s ω‖ ^ 2) = t * (c₁ * ‖a₀‖ ^ 2) := fun ω ↦ by
    have hcongr : Set.EqOn (fun s ↦ c₁ * ‖α s ω‖ ^ 2) (fun _ ↦ c₁ * ‖a₀‖ ^ 2) (Set.uIcc 0 t) :=
      fun s hs ↦ by rw [Set.uIcc_of_le ht.le] at hs; simp only [hpre ω s hs]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  have hInt0t : ∀ ω, IntervalIntegrable (fun s ↦ c₁ * ‖α s ω‖ ^ 2) volume 0 t := fun ω ↦
    (intervalIntegrable_const (c := c₁ * ‖a₀‖ ^ 2)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun s hs ↦ by
        rw [Set.uIoc_of_le ht.le] at hs; dsimp only; rw [hpre ω s ⟨hs.1.le, hs.2⟩]))
  have hHead : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t, c₁ * ‖α s ω‖ ^ 2) P := by
    simp_rw [hhead_eq]; exact integrable_const _
  rw [jumpLqrLiteralCost_eq_add_tail P t T c₁ c₂ X α
    (hInt_tT.mono fun ω h ↦ ⟨hInt0t ω, h⟩) hHead hTail]
  simp_rw [hhead_eq, integral_const, probReal_univ, one_smul]
  have hpos : 0 < t * (c₁ * ‖a₀‖ ^ 2) :=
    mul_pos ht (mul_pos hc₁ (sq_pos_of_pos (norm_pos_iff.mpr ha₀)))
  linarith

end LiteralVv2Erratum

/-- Concrete counterexample to the literal `\label{vv2}` (`GPI2.tex:830`, `arXiv:2505.15602v3`)
`∫_0^T` lower limit on `T = 1`, `c₁ = 1`, `c₂ = 1 / 4`, `d = 1`: at `(1 / 2, 0)`, optimal control
`0` on `[1 / 2, 1]` with `e₀` on `[0, 1 / 2)` gives `jumpLqrTailCost = jumpLqrValueAnsatz <
jumpLqrLiteralCost`; at `t = 1` and `X₁ 1 () = 0`, `jumpLqrLiteralCost = 1 ≠ c₂ ‖0‖²`. -/
theorem jumpLqrLiteralCost_vv2_counterexample :
    let e₀ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let P : Measure Unit := Measure.dirac ()
    let h := jumpLqrClosedFormH 1 (1 / 4) 1
    let f := jumpLqrClosedFormF 1 (1 / 4) 0 0 0 1
    let X : ℝ → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun s _ ↦ if s < 1 / 2 then (s - 1 / 2) • e₀ else 0
    let α : ℝ → Unit → EuclideanSpace ℝ (Fin 1) := fun s _ ↦ if s < 1 / 2 then e₀ else 0
    let X₁ : ℝ → Unit → EuclideanSpace ℝ (Fin 1) := fun s _ ↦ (s - 1) • e₀
    let α₁ : ℝ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e₀
    X (1 / 2) () = 0 ∧
    (∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
      α s () = jumpLqrOptimalControl 1 0 0 h s (0 : EuclideanSpace ℝ (Fin 1))) ∧
    jumpLqrTailCost P (1 / 2) 1 1 (1 / 4) X α =
      jumpLqrValueAnsatz h f (1 / 2) (0 : EuclideanSpace ℝ (Fin 1)) ∧
    jumpLqrValueAnsatz h f (1 / 2) (0 : EuclideanSpace ℝ (Fin 1)) <
      jumpLqrLiteralCost P 1 1 (1 / 4) X α ∧
    X₁ 1 () = 0 ∧
    jumpLqrLiteralCost P 1 1 (1 / 4) X₁ α₁ ≠
      jumpLqrTerminalCost (1 / 4) (0 : EuclideanSpace ℝ (Fin 1)) := by
  intro e₀ P h f X α X₁ α₁
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hf0 : f (1 / 2) = 0 := by dsimp only [f]; rw [jumpLqrClosedFormF_apply]; norm_num
  have hv0 : jumpLqrValueAnsatz h f (1 / 2) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    rw [jumpLqrValueAnsatz_apply, hf0, norm_zero]; norm_num
  have hαopt : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
      α s () = jumpLqrOptimalControl 1 0 0 h s (0 : EuclideanSpace ℝ (Fin 1)) := fun s hs ↦ by
    dsimp only [α]
    rw [ite_eq_right (fun hlt ↦ False.elim ((not_lt.mpr hs.1) hlt)),
      jumpLqrOptimalControl_apply, smul_zero]
  have hint_tT : IntervalIntegrable (fun s ↦ 1 * ‖α s ()‖ ^ 2) volume (1 / 2) 1 :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun s hs ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hs; dsimp only [α]
        rw [ite_eq_right (fun hlt ↦ False.elim ((not_lt.mpr hs.1.le) hlt)), norm_zero]; norm_num))
  have htail_eq : jumpLqrTailCost P (1 / 2) 1 1 (1 / 4) X α = 0 := by
    have heq0 : (∫ s in (1 / 2 : ℝ)..1, 1 * ‖α s ()‖ ^ 2) = 0 := by
      have h0 : Set.EqOn (fun s ↦ 1 * ‖α s ()‖ ^ 2) (fun _ ↦ 0) (Set.uIoc (1 / 2) 1) := by
        intro s hs; rw [Set.uIoc_of_le (by norm_num)] at hs; dsimp only [α]
        rw [ite_eq_right (fun hlt ↦ False.elim ((not_lt.mpr hs.1.le) hlt)), norm_zero]; norm_num
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ h0), intervalIntegral.integral_const,
        smul_eq_mul, mul_zero]
    rw [jumpLqrTailCost, integral_dirac, heq0]; dsimp only [X]
    rw [ite_eq_right (fun hlt ↦ by linarith), jumpLqrTerminalCost_apply, norm_zero]; norm_num
  have hpre_ae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) (1 / 2) → 1 * ‖α s ()‖ ^ 2 = 1 := by
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ s : ℝ ∂volume, s ≠ 1 / 2)] with s hsneq hs
    rw [Set.uIoc_of_le (by norm_num)] at hs
    dsimp only [α]
    split_ifs with hlt
    · rw [he₀, one_pow, mul_one]
    · exact absurd (lt_of_le_of_ne hs.2 hsneq) hlt
  have hInt0 : IntervalIntegrable (fun s ↦ 1 * ‖α s ()‖ ^ 2) volume 0 (1 / 2) :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (hpre_ae.mono fun _ h hs ↦ (h hs).symm))
  have hpre_int : (∫ s in (0 : ℝ)..1 / 2, 1 * ‖α s ()‖ ^ 2) = 1 / 2 := by
    rw [intervalIntegral.integral_congr_ae hpre_ae, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
  have hlit_tail : jumpLqrTailCost P (1 / 2) 1 1 (1 / 4) X α <
      jumpLqrLiteralCost P 1 1 (1 / 4) X α := by
    rw [jumpLqrTailCost, jumpLqrLiteralCost, integral_dirac, integral_dirac,
      ← intervalIntegral.integral_add_adjacent_intervals hInt0 hint_tT, hpre_int]
    linarith
  have hlit_term : jumpLqrLiteralCost P 1 1 (1 / 4) X₁ α₁ = 1 := by
    rw [jumpLqrLiteralCost, integral_dirac]; dsimp only [X₁, α₁]
    simp only [he₀, one_pow, mul_one, sub_self, zero_smul, jumpLqrTerminalCost_apply, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_zero, add_zero]
  refine ⟨by dsimp only [X]; rw [ite_eq_right (fun hlt ↦ absurd hlt (lt_irrefl _))], hαopt,
    htail_eq.trans hv0.symm, by linarith, by simp [X₁], ?_⟩
  rw [hlit_term, jumpLqrTerminalCost_apply, norm_zero]; norm_num

end Papers.arxiv_2505_15602
end
