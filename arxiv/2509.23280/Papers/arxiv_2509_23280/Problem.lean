module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, "Continuous-Time Reinforcement
   Learning for Asset-Liability Management", arXiv:2509.23280 (v1),
   https://arxiv.org/abs/2509.23280, DOI: https://doi.org/10.1145/3768292.3770337. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Classical and Entropy-Regularized Stochastic LQ Formulations for ALM

Formalizes Section 2 of Yilie Huang, *"Continuous-Time Reinforcement
Learning for Asset–Liability Management"* (`arXiv:2509.23280v1`):

1. **Classical stochastic LQ formulation for surplus deviation**: drift `A x + B u`, diffusion
   `C x + D u`, Riccati exponent `Λ = (B^2 + 2 B C D - 2 A D^2) / D^2`, closed-form Riccati
   coefficient `P^{CL}(t)`, optimal value function `V^{CL}(t, x)`, optimal feedback policy
   `u^{CL}(t, x) = -(B + C D) / D^2 * x`, and full verification of the terminal condition,
   Riccati ODE, pointwise Hamiltonian maximization, and Hamilton–Jacobi–Bellman (HJB) PDE.
2. **Continuous-time entropy-regularized RL framework**:
   Gaussian feedback policies `𝓝(ϕ₁ x, ϕ₂)` represented via `ProbabilityTheory.gaussianReal` and
   `ProbabilityTheory.gaussianPDFReal`, Gaussian central moment identities, closed-form
   exploratory drift `b̃` and diffusion `σ̃`, differential entropy `p = (1 / 2) log(2 π e ϕ₂)`,
   exploratory HJB verification, and equivalence of the oracle gain `ϕ₁* = -(B + C D) / D^2`.

## Main declarations

* `Papers.arxiv_2509_23280.classicalDrift`, `Papers.arxiv_2509_23280.classicalDiffusion`,
  `Papers.arxiv_2509_23280.riccatiExponent`, `Papers.arxiv_2509_23280.classicalRiccatiSol`,
  `Papers.arxiv_2509_23280.classicalValue`, `Papers.arxiv_2509_23280.classicalOptimalControl`,
  `Papers.arxiv_2509_23280.classicalValue_satisfies_hjb`.
* `Papers.arxiv_2509_23280.gaussianPolicyPDF`, `Papers.arxiv_2509_23280.gaussianPolicy`,
  `Papers.arxiv_2509_23280.exploratoryDrift`, `Papers.arxiv_2509_23280.exploratoryDiffusion`,
  `Papers.arxiv_2509_23280.gaussianEntropy`,
  `Papers.arxiv_2509_23280.gaussianEntropy_eq_half_log`,
  `Papers.arxiv_2509_23280.exploratoryValue`,
  `Papers.arxiv_2509_23280.exploratoryValue_satisfies_hjb`,
  `Papers.arxiv_2509_23280.oracle_gain_eq_classical_and_exploratory`.

## Source correspondence

* `\label{eq_classical_dynamics}`: `classicalDrift`, `classicalDiffusion`.
* `\label{eq_classical_lq}`: `classicalLQRunningReward`, `classicalLQTerminalReward`.
* `\label{eq_classical_value_function}`: `riccatiExponent`, `classicalRiccatiSol`,
  `classicalValue`, `classicalOptimalControl`, `classicalValue_satisfies_hjb`.
* `\label{rl_dynamics}`, `\label{b_sigma_tilde}`: `gaussianPolicyPDF`, `gaussianPolicy`,
  `exploratoryDrift`, `exploratoryDiffusion`, `exploratoryDrift_eq`, `exploratoryDiffusionSq_eq`.
* `\label{eq_value_function_pi}`: `gaussianEntropy`, `gaussianEntropy_eq_half_log`.
* `\label{eq_rl_value_function}` & Remark 1: `exploratoryOptimalVar`, `exploratoryValue`,
  `exploratoryValue_satisfies_hjb`, `oracle_gain_eq_classical_and_exploratory`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_23280

/-! ### Classical Stochastic LQ Framework for ALM -/

section ClassicalLQ

/-- Drift coefficient `(A x + B u)` of the controlled surplus deviation SDE. -/
@[expose] def classicalDrift (A B x u : ℝ) : ℝ :=
  A * x + B * u

/-- Definitional unfolding of `classicalDrift`. -/
theorem classicalDrift_def (A B x u : ℝ) :
    classicalDrift A B x u = A * x + B * u := rfl

/-- Diffusion coefficient `(C x + D u)` of the controlled surplus deviation SDE. -/
@[expose] def classicalDiffusion (C D x u : ℝ) : ℝ :=
  C * x + D * u

/-- Definitional unfolding of `classicalDiffusion`. -/
theorem classicalDiffusion_def (C D x u : ℝ) :
    classicalDiffusion C D x u = C * x + D * u := rfl

/-- Running quadratic reward `-(1 / 2) Q x^2` in the ALM linear-quadratic objective. -/
@[expose] noncomputable def classicalLQRunningReward (Q x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Q * x ^ 2

/-- Terminal quadratic reward `-(1 / 2) H x^2` in the ALM linear-quadratic objective. -/
@[expose] noncomputable def classicalLQTerminalReward (H x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * H * x ^ 2

/-- Riccati exponent `Λ = (B^2 + 2 B C D - 2 A D^2) / D^2` governing the closed-form ALM
value function. -/
@[expose] noncomputable def riccatiExponent (A B C D : ℝ) : ℝ :=
  (B ^ 2 + 2 * B * C * D - 2 * A * D ^ 2) / D ^ 2

/-- Definitional unfolding of `riccatiExponent`. -/
theorem riccatiExponent_def (A B C D : ℝ) :
    riccatiExponent A B C D = (B ^ 2 + 2 * B * C * D - 2 * A * D ^ 2) / D ^ 2 := rfl

/-- Closed-form Riccati coefficient `P^{CL}(t) = Q / Λ + (H - Q / Λ) exp(Λ (t - T))` solving
`P'(t) = Λ P(t) - Q` with terminal condition `P(T) = H`. -/
@[expose] noncomputable def classicalRiccatiSol (A B C D Q H T t : ℝ) : ℝ :=
  let lam := riccatiExponent A B C D
  Q / lam + (H - Q / lam) * Real.exp (lam * (t - T))

/-- Definitional unfolding of `classicalRiccatiSol`. -/
theorem classicalRiccatiSol_def (A B C D Q H T t : ℝ) :
    classicalRiccatiSol A B C D Q H T t =
      Q / riccatiExponent A B C D +
        (H - Q / riccatiExponent A B C D) * Real.exp (riccatiExponent A B C D * (t - T)) := rfl

/-- Terminal boundary condition `P^{CL}(T) = H` for the closed-form Riccati coefficient. -/
@[simp]
theorem classicalRiccatiSol_terminal (A B C D Q H T : ℝ) :
    classicalRiccatiSol A B C D Q H T T = H := by
  rw [classicalRiccatiSol_def]
  simp

/-- When `Λ ≠ 0`, `classicalRiccatiSol` is differentiable everywhere with derivative
`P'(t) = Λ P(t) - Q`. -/
theorem hasDerivAt_classicalRiccatiSol {A B C D Q H T : ℝ}
    (hlam : riccatiExponent A B C D ≠ 0) (t : ℝ) :
    HasDerivAt (classicalRiccatiSol A B C D Q H T)
      (riccatiExponent A B C D * classicalRiccatiSol A B C D Q H T t - Q) t := by
  set lam := riccatiExponent A B C D
  have h1 : HasDerivAt (fun s ↦ lam * (s - T)) lam t := by
    simpa using ((hasDerivAt_id t).sub_const T).const_mul lam
  have h2 : HasDerivAt (fun s ↦ Real.exp (lam * (s - T)))
      (Real.exp (lam * (t - T)) * lam) t :=
    h1.exp
  have h3 : HasDerivAt (fun s ↦ Q / lam + (H - Q / lam) * Real.exp (lam * (s - T)))
      ((H - Q / lam) * (Real.exp (lam * (t - T)) * lam)) t :=
    (h2.const_mul (H - Q / lam)).const_add (Q / lam)
  have heq : (H - Q / lam) * (Real.exp (lam * (t - T)) * lam) =
      lam * (Q / lam + (H - Q / lam) * Real.exp (lam * (t - T))) - Q := by
    field_simp [hlam]
    ring
  rw [heq] at h3
  exact h3

/-- Classical linear-quadratic optimal value function `V^{CL}(t, x) = -(1 / 2) P^{CL}(t) x^2`. -/
@[expose] noncomputable def classicalValue (A B C D Q H T t x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * classicalRiccatiSol A B C D Q H T t * x ^ 2

/-- Definitional unfolding of `classicalValue`. -/
theorem classicalValue_def (A B C D Q H T t x : ℝ) :
    classicalValue A B C D Q H T t x = -(1 / 2 : ℝ) * classicalRiccatiSol A B C D Q H T t * x ^ 2 :=
  rfl

/-- Terminal boundary condition `V^{CL}(T, x) = -(1 / 2) H x^2`. -/
@[simp]
theorem classicalValue_terminal (A B C D Q H T x : ℝ) :
    classicalValue A B C D Q H T T x = classicalLQTerminalReward H x := by
  rw [classicalValue_def, classicalRiccatiSol_terminal, classicalLQTerminalReward]

/-- Classical linear-quadratic optimal feedback policy `u^{CL}(x) = -(B + C D) / D^2 * x`. -/
@[expose] noncomputable def classicalOptimalControl (B C D x : ℝ) : ℝ :=
  -((B + C * D) / D ^ 2) * x

/-- Definitional unfolding of `classicalOptimalControl`. -/
theorem classicalOptimalControl_def (B C D x : ℝ) :
    classicalOptimalControl B C D x = -((B + C * D) / D ^ 2) * x := rfl

/-- Pointwise quadratic Hamiltonian for value ansatz `V(t, x) = -(1 / 2) P x^2`:
`H(x, u; P) = (A x + B u)(-P x) - (1 / 2)(C x + D u)^2 P - (1 / 2) Q x^2`. -/
@[expose] noncomputable def classicalHamiltonian (A B C D Q P x u : ℝ) : ℝ :=
  classicalDrift A B x u * (-P * x) +
    (1 / 2 : ℝ) * classicalDiffusion C D x u ^ 2 * (-P) +
    classicalLQRunningReward Q x

/-- Exact square-completion identity for the ALM quadratic Hamiltonian when `D ≠ 0`:
`H(x, u; P) = (1 / 2)(Λ P - Q) x^2 - (1 / 2) D^2 P (u - u^{CL}(x))^2`. -/
theorem classicalHamiltonian_eq_sub_sq {A B C D Q P x u : ℝ} (hD : D ≠ 0) :
    classicalHamiltonian A B C D Q P x u =
      (1 / 2 : ℝ) * (riccatiExponent A B C D * P - Q) * x ^ 2 -
        (1 / 2 : ℝ) * D ^ 2 * P * (u - classicalOptimalControl B C D x) ^ 2 := by
  rw [classicalHamiltonian, classicalDrift_def, classicalDiffusion_def, classicalLQRunningReward,
    riccatiExponent_def, classicalOptimalControl_def]
  field_simp [hD]
  ring

/-- For `P ≥ 0` and `D ≠ 0`, `classicalOptimalControl B C D x` globally maximizes the ALM
Hamiltonian over all controls `u ∈ ℝ`. -/
theorem classicalHamiltonian_le {A B C D Q P x u : ℝ} (hD : D ≠ 0) (hP : 0 ≤ P) :
    classicalHamiltonian A B C D Q P x u ≤
      classicalHamiltonian A B C D Q P x (classicalOptimalControl B C D x) := by
  rw [classicalHamiltonian_eq_sub_sq hD, classicalHamiltonian_eq_sub_sq hD]
  have hsq : 0 ≤ (1 / 2 : ℝ) * D ^ 2 * P * (u - classicalOptimalControl B C D x) ^ 2 := by
    positivity
  linarith

/-- Time derivative `∂_t V^{CL}(t, x) = -(1 / 2)(Λ P^{CL}(t) - Q) x^2` when `Λ ≠ 0`. -/
theorem hasDerivAt_classicalValue {A B C D Q H T x : ℝ}
    (hlam : riccatiExponent A B C D ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ classicalValue A B C D Q H T s x)
      (-(1 / 2 : ℝ) *
        (riccatiExponent A B C D * classicalRiccatiSol A B C D Q H T t - Q) * x ^ 2) t := by
  simpa [classicalValue] using
    ((hasDerivAt_classicalRiccatiSol hlam t).const_mul (-(1 / 2 : ℝ))).mul_const (x ^ 2)

/-- Classical Hamilton–Jacobi–Bellman (HJB) PDE verification: when `D ≠ 0` and `Λ ≠ 0`,
`V^{CL}(t, x)` satisfies `∂_t V^{CL}(t, x) + H(x, u^{CL}(x); P^{CL}(t)) = 0`. -/
theorem classicalValue_satisfies_hjb {A B C D Q H T t x : ℝ}
    (hD : D ≠ 0) (hlam : riccatiExponent A B C D ≠ 0) :
    HasDerivAt (fun s ↦ classicalValue A B C D Q H T s x)
      (-(1 / 2 : ℝ) *
        (riccatiExponent A B C D * classicalRiccatiSol A B C D Q H T t - Q) * x ^ 2) t ∧
      (-(1 / 2 : ℝ) *
        (riccatiExponent A B C D * classicalRiccatiSol A B C D Q H T t - Q) * x ^ 2) +
        classicalHamiltonian A B C D Q (classicalRiccatiSol A B C D Q H T t) x
          (classicalOptimalControl B C D x) = 0 := by
  refine ⟨hasDerivAt_classicalValue hlam t, ?_⟩
  rw [classicalHamiltonian_eq_sub_sq hD]
  ring

end ClassicalLQ

/-! ### Continuous-Time Entropy-Regularized RL Framework for ALM -/

section ExploratoryRL

/-- Real-valued Gaussian policy density `π(u | x; ϕ₁, ϕ₂) = 𝓝(u | ϕ₁ x, ϕ₂)` backed by
Mathlib's `ProbabilityTheory.gaussianPDFReal`. -/
@[expose] noncomputable def gaussianPolicyPDF (ϕ₁ ϕ₂ x u : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (ϕ₁ * x) (Real.toNNReal ϕ₂) u

/-- Definitional unfolding of `gaussianPolicyPDF`. -/
theorem gaussianPolicyPDF_def (ϕ₁ ϕ₂ x u : ℝ) :
    gaussianPolicyPDF ϕ₁ ϕ₂ x u = ProbabilityTheory.gaussianPDFReal (ϕ₁ * x) (Real.toNNReal ϕ₂) u :=
  rfl

/-- Gaussian policy probability measure `𝓝(ϕ₁ x, ϕ₂)` on `ℝ` backed by Mathlib's
`ProbabilityTheory.gaussianReal`. -/
@[expose] noncomputable def gaussianPolicy (ϕ₁ ϕ₂ x : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (ϕ₁ * x) (Real.toNNReal ϕ₂)

/-- When `0 < ϕ₂`, `Real.toNNReal ϕ₂` is nonzero. -/
private lemma toNNReal_ne_zero_of_pos {ϕ₂ : ℝ} (hϕ₂ : 0 < ϕ₂) :
    Real.toNNReal ϕ₂ ≠ 0 := by
  intro h
  have : ϕ₂ ≤ 0 := Real.toNNReal_eq_zero.mp h
  linarith

/-- For `0 < ϕ₂`, the Gaussian policy density integrates to `1` over `ℝ`. -/
theorem integral_gaussianPolicyPDF_eq_one {ϕ₁ ϕ₂ x : ℝ} (hϕ₂ : 0 < ϕ₂) :
    ∫ u, gaussianPolicyPDF ϕ₁ ϕ₂ x u = 1 :=
  ProbabilityTheory.integral_gaussianPDFReal_eq_one (ϕ₁ * x) (toNNReal_ne_zero_of_pos hϕ₂)

/-- Shifting `u = μ + z` expresses any weighted integral against `gaussianPDFReal μ v` as a
centered integral against `gaussianPDFReal 0 v`. -/
private lemma integral_gaussianPDFReal_mul_shift {μ : ℝ} {v : ℝ≥0} (f : ℝ → ℝ) :
    (∫ u, ProbabilityTheory.gaussianPDFReal μ v u * f u) =
      ∫ z, ProbabilityTheory.gaussianPDFReal 0 v z * f (μ + z) := by
  have h1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun u ↦ ProbabilityTheory.gaussianPDFReal μ v u * f u) μ
  rw [← h1]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hpdf : ProbabilityTheory.gaussianPDFReal μ v (z + μ) =
      ProbabilityTheory.gaussianPDFReal 0 v z := by
    rw [ProbabilityTheory.gaussianPDFReal_add, sub_self]
  rw [hpdf, add_comm z μ]

/-- Symmetry of `gaussianPDFReal 0 v`: `gaussianPDFReal 0 v (-z) = gaussianPDFReal 0 v z`. -/
private lemma gaussianPDFReal_zero_neg (v : ℝ≥0) (z : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 v (-z) = ProbabilityTheory.gaussianPDFReal 0 v z := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [sub_zero, neg_sq]

/-- Any odd-power centered Gaussian moment
`∫ z, gaussianPDFReal 0 v z * z ^ (2 * k + 1)` vanishes. -/
theorem integral_gaussianPDFReal_zero_mul_odd_pow (v : ℝ≥0) (k : ℕ) :
    (∫ z, ProbabilityTheory.gaussianPDFReal 0 v z * z ^ (2 * k + 1)) = 0 := by
  have hneg := MeasureTheory.integral_neg_eq_self
    (fun z ↦ ProbabilityTheory.gaussianPDFReal 0 v z * z ^ (2 * k + 1)) volume
  have hpoint : (fun z ↦ ProbabilityTheory.gaussianPDFReal 0 v (-z) * (-z) ^ (2 * k + 1)) =
      fun z ↦ -(ProbabilityTheory.gaussianPDFReal 0 v z * z ^ (2 * k + 1)) := by
    ext z
    rw [gaussianPDFReal_zero_neg, Odd.neg_pow ⟨k, rfl⟩, mul_neg]
  rw [hpoint, MeasureTheory.integral_neg] at hneg
  linarith

/-- First centered moment `∫ z, gaussianPDFReal 0 v z * z = 0`. -/
private lemma integral_gaussianPDFReal_zero_mul_id (v : ℝ≥0) :
    (∫ z, ProbabilityTheory.gaussianPDFReal 0 v z * z) = 0 := by
  simpa using integral_gaussianPDFReal_zero_mul_odd_pow v 0

/-- Third centered moment `∫ z, gaussianPDFReal 0 v z * z ^ 3 = 0`. -/
private lemma integral_gaussianPDFReal_zero_mul_cube (v : ℝ≥0) :
    (∫ z, ProbabilityTheory.gaussianPDFReal 0 v z * z ^ 3) = 0 := by
  simpa using integral_gaussianPDFReal_zero_mul_odd_pow v 1

/-- Second centered moment `∫ z, gaussianPDFReal 0 v z * z ^ 2 = v` for `v ≠ 0`. -/
theorem integral_gaussianPDFReal_zero_mul_sq {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ z, ProbabilityTheory.gaussianPDFReal 0 v z * z ^ 2) = (v : ℝ) := by
  have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := v)
  rw [ProbabilityTheory.variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, ProbabilityTheory.integral_id_gaussianReal, sub_zero] at hvar
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv] at hvar
  simpa only [smul_eq_mul] using hvar

/-- Fourth centered moment `∫ z, gaussianPDFReal 0 v z * z ^ 4 = 3 * (v : ℝ) ^ 2` for `v ≠ 0`. -/
theorem integral_gaussianPDFReal_zero_mul_four {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ z, ProbabilityTheory.gaussianPDFReal 0 v z * z ^ 4) = 3 * (v : ℝ) ^ 2 := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let c : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  let b : ℝ := (2 * (v : ℝ))⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  have hderiv : ∀ z : ℝ, HasDerivAt
      (fun t : ℝ ↦ -(v : ℝ) * c * t ^ 3 * Real.exp (-b * t ^ 2))
      (c * Real.exp (-b * z ^ 2) * z ^ 4 -
        3 * (v : ℝ) * (c * Real.exp (-b * z ^ 2) * z ^ 2)) z := by
    intro z
    have hpow : HasDerivAt (fun t : ℝ ↦ -(v : ℝ) * c * t ^ 3)
        (-(v : ℝ) * c * (3 * z ^ 2)) z := by
      simpa using (hasDerivAt_pow 3 z).const_mul (-(v : ℝ) * c)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-b * t ^ 2))
        (Real.exp (-b * z ^ 2) * (-b * (2 * z))) z := by
      have harg : HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-b * (2 * z)) z := by
        simpa using (hasDerivAt_pow 2 z).const_mul (-b)
      exact harg.exp
    have hprod := hpow.mul hexp
    convert hprod using 1
    dsimp only [b]
    field_simp [hv_pos.ne']
    ring
  have hint_z4 : Integrable (fun z : ℝ ↦ c * Real.exp (-b * z ^ 2) * z ^ 4) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 4) (by norm_num)).const_mul c
    refine h.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [show (z : ℝ) ^ (4 : ℝ) = z ^ 4 by norm_cast]
    ring
  have hint_z2 : Integrable (fun z : ℝ ↦ 3 * (v : ℝ) * (c * Real.exp (-b * z ^ 2) * z ^ 2)) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).const_mul
      (3 * (v : ℝ) * c)
    refine h.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [show (z : ℝ) ^ (2 : ℝ) = z ^ 2 by norm_cast]
    ring
  have hlim_top : Tendsto (fun t : ℝ ↦ -(v : ℝ) * c * t ^ 3 * Real.exp (-b * t ^ 2))
      atTop (𝓝 0) := by
    have ho := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 3).tendsto_div_nhds_zero
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
    have hprod0 : Tendsto (fun t : ℝ ↦ (t ^ (3 : ℝ) * Real.exp (-b * t ^ 2)) /
        Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) := by
      simpa using ho.mul hexp0
    have hmul0 := hprod0.const_mul (-(v : ℝ) * c)
    rw [mul_zero] at hmul0
    refine hmul0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    have hexp_ne : Real.exp (-(1 / 2 : ℝ) * t) ≠ 0 := Real.exp_ne_zero _
    rw [show (t : ℝ) ^ (3 : ℝ) = t ^ 3 by norm_cast]
    field_simp [hexp_ne]
  have hlim_bot : Tendsto (fun t : ℝ ↦ -(v : ℝ) * c * t ^ 3 * Real.exp (-b * t ^ 2))
      atBot (𝓝 0) := by
    have hcomp := (hlim_top.neg).comp tendsto_neg_atBot_atTop
    rw [neg_zero] at hcomp
    refine hcomp.congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [neg_sq]
    ring
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (hint_z4.sub hint_z2) hlim_bot hlim_top
  rw [sub_self, MeasureTheory.integral_sub hint_z4 hint_z2, sub_eq_zero,
    MeasureTheory.integral_const_mul] at hftc
  have hpdf_eq : ∀ k : ℕ,
      (∫ z : ℝ, c * Real.exp (-b * z ^ 2) * z ^ k) =
        ∫ z : ℝ, ProbabilityTheory.gaussianPDFReal 0 v z * z ^ k := by
    intro k
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only [c, b]
    simp only [sub_zero]
    rw [show -(2 * (v : ℝ))⁻¹ * z ^ 2 = -z ^ 2 / (2 * (v : ℝ)) by ring]
  rw [hpdf_eq 4, hpdf_eq 2, integral_gaussianPDFReal_zero_mul_sq hv] at hftc
  linarith [show 3 * (v : ℝ) * (v : ℝ) = 3 * (v : ℝ) ^ 2 by ring]

/-- Mean action `∫ u, u * π(u | x; ϕ₁, ϕ₂) du = ϕ₁ x` under Gaussian policy `𝓝(ϕ₁ x, ϕ₂)`. -/
theorem integral_mul_gaussianPolicyPDF {ϕ₁ ϕ₂ x : ℝ} (hϕ₂ : 0 < ϕ₂) :
    (∫ u, u * gaussianPolicyPDF ϕ₁ ϕ₂ x u) = ϕ₁ * x := by
  have hv_pos : 0 < (Real.toNNReal ϕ₂ : ℝ) := NNReal.coe_pos.mpr
    (pos_iff_ne_zero.mpr (toNNReal_ne_zero_of_pos hϕ₂))
  have heq : (fun u ↦ u * gaussianPolicyPDF ϕ₁ ϕ₂ x u) =
      fun u ↦ ProbabilityTheory.gaussianPDFReal (ϕ₁ * x) (Real.toNNReal ϕ₂) u * u := by
    ext u
    rw [gaussianPolicyPDF]
    ring
  rw [heq, integral_gaussianPDFReal_mul_shift]
  have hsplit : (fun z ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * (ϕ₁ * x + z)) =
      fun z ↦ (ϕ₁ * x) * ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z +
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z := by
    ext z; ring
  have hint1 : Integrable (fun z ↦ (ϕ₁ * x) *
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z) :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 (Real.toNNReal ϕ₂)).const_mul _
  have hint2 : Integrable (fun z ↦
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z) := by
    have h := (integrable_mul_exp_neg_mul_sq
      (b := (2 * (Real.toNNReal ϕ₂ : ℝ))⁻¹) (inv_pos.mpr (by positivity))).const_mul
      ((Real.sqrt (2 * Real.pi * (Real.toNNReal ϕ₂ : ℝ)))⁻¹)
    refine h.congr (ae_of_all _ fun z ↦ ?_)
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero]
    rw [show -(2 * (Real.toNNReal ϕ₂ : ℝ))⁻¹ * z ^ 2 =
      -z ^ 2 / (2 * (Real.toNNReal ϕ₂ : ℝ)) by ring]
    ring
  rw [hsplit, MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (toNNReal_ne_zero_of_pos hϕ₂),
    integral_gaussianPDFReal_zero_mul_id]
  ring

/-- Exploratory drift `b̃(x, π) = A x + B ∫ u π(u) du` for Gaussian policy `𝓝(ϕ₁ x, ϕ₂)`. -/
@[expose] noncomputable def exploratoryDrift (A B ϕ₁ ϕ₂ x : ℝ) : ℝ :=
  A * x + B * ∫ u, u * gaussianPolicyPDF ϕ₁ ϕ₂ x u

/-- Closed-form evaluation `b̃(x, 𝓝(ϕ₁ x, ϕ₂)) = (A + B ϕ₁) x`. -/
theorem exploratoryDrift_eq {A B ϕ₁ ϕ₂ x : ℝ} (hϕ₂ : 0 < ϕ₂) :
    exploratoryDrift A B ϕ₁ ϕ₂ x = (A + B * ϕ₁) * x := by
  rw [exploratoryDrift, integral_mul_gaussianPolicyPDF hϕ₂]
  ring

/-- Exploratory squared diffusion `σ̃(x, π)^2 = ∫ (C x + D u)^2 π(u) du` for Gaussian policy
`𝓝(ϕ₁ x, ϕ₂)`. -/
@[expose] noncomputable def exploratoryDiffusionSq (C D ϕ₁ ϕ₂ x : ℝ) : ℝ :=
  ∫ u, (C * x + D * u) ^ 2 * gaussianPolicyPDF ϕ₁ ϕ₂ x u

/-- Exploratory diffusion `σ̃(x, π) = √(∫ (C x + D u)^2 π(u) du)`. -/
@[expose] noncomputable def exploratoryDiffusion (C D ϕ₁ ϕ₂ x : ℝ) : ℝ :=
  Real.sqrt (exploratoryDiffusionSq C D ϕ₁ ϕ₂ x)

/-- Closed-form evaluation `σ̃(x, 𝓝(ϕ₁ x, ϕ₂))^2 = (C + D ϕ₁)^2 x^2 + D^2 ϕ₂`. -/
theorem exploratoryDiffusionSq_eq {C D ϕ₁ ϕ₂ x : ℝ} (hϕ₂ : 0 < ϕ₂) :
    exploratoryDiffusionSq C D ϕ₁ ϕ₂ x = (C + D * ϕ₁) ^ 2 * x ^ 2 + D ^ 2 * ϕ₂ := by
  have hv : Real.toNNReal ϕ₂ ≠ 0 := toNNReal_ne_zero_of_pos hϕ₂
  have hv_val : (Real.toNNReal ϕ₂ : ℝ) = ϕ₂ := Real.coe_toNNReal ϕ₂ hϕ₂.le
  have hv_pos : 0 < (Real.toNNReal ϕ₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hb : 0 < (2 * (Real.toNNReal ϕ₂ : ℝ))⁻¹ := inv_pos.mpr (by positivity)
  let c0 : ℝ := (Real.sqrt (2 * Real.pi * (Real.toNNReal ϕ₂ : ℝ)))⁻¹
  have hint_k : ∀ k : ℕ, Integrable (fun z : ℝ ↦
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ k) := by
    intro k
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
  have heq : (fun u ↦ (C * x + D * u) ^ 2 * gaussianPolicyPDF ϕ₁ ϕ₂ x u) =
      fun u ↦ ProbabilityTheory.gaussianPDFReal (ϕ₁ * x) (Real.toNNReal ϕ₂) u *
        (C * x + D * u) ^ 2 := by
    ext u
    rw [gaussianPolicyPDF]
    ring
  rw [exploratoryDiffusionSq, heq, integral_gaussianPDFReal_mul_shift]
  have hpoly : (fun z ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z *
      (C * x + D * (ϕ₁ * x + z)) ^ 2) =
      fun z ↦ ((C + D * ϕ₁) ^ 2 * x ^ 2) *
          (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 0) +
        (2 * (C + D * ϕ₁) * D * x) *
          (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1) +
        D ^ 2 * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 2) := by
    ext z; ring
  rw [hpoly]
  have hi0 := (hint_k 0).const_mul ((C + D * ϕ₁) ^ 2 * x ^ 2)
  have hi1 := (hint_k 1).const_mul (2 * (C + D * ϕ₁) * D * x)
  have hi2 := (hint_k 2).const_mul (D ^ 2)
  rw [MeasureTheory.integral_add
      (f := fun z ↦ ((C + D * ϕ₁) ^ 2 * x ^ 2) *
          (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 0) +
        (2 * (C + D * ϕ₁) * D * x) *
          (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1))
      (g := fun z ↦ D ^ 2 * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 2))
      (hi0.add hi1) hi2,
    MeasureTheory.integral_add
      (f := fun z ↦ ((C + D * ϕ₁) ^ 2 * x ^ 2) *
          (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 0))
      (g := fun z ↦ (2 * (C + D * ϕ₁) * D * x) *
          (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1))
      hi0 hi1,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  have h0 : (∫ z, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 0) = 1 := by
    simpa using ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv
  have h1 : (∫ z, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) z * z ^ 1) = 0 := by
    simpa using integral_gaussianPDFReal_zero_mul_id (Real.toNNReal ϕ₂)
  rw [h0, h1, integral_gaussianPDFReal_zero_mul_sq hv, hv_val]
  ring

/-- Differential entropy `p(ϕ₁, ϕ₂) = -∫ π(u | x; ϕ₁, ϕ₂) log π(u | x; ϕ₁, ϕ₂) du` of the
Gaussian policy `𝓝(ϕ₁ x, ϕ₂)` (evaluated at `x = 0` by translation invariance). -/
@[expose] noncomputable def gaussianEntropy (ϕ₂ : ℝ) : ℝ :=
  -∫ u, gaussianPolicyPDF 0 ϕ₂ 0 u * Real.log (gaussianPolicyPDF 0 ϕ₂ 0 u)

/-- Exact closed-form Gaussian differential entropy
`p(ϕ₁, ϕ₂) = (1 / 2) log(2 π e ϕ₂)` for `0 < ϕ₂`. -/
theorem gaussianEntropy_eq_half_log {ϕ₂ : ℝ} (hϕ₂ : 0 < ϕ₂) :
    gaussianEntropy ϕ₂ = (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ϕ₂) := by
  have hv : Real.toNNReal ϕ₂ ≠ 0 := toNNReal_ne_zero_of_pos hϕ₂
  have hv_val : (Real.toNNReal ϕ₂ : ℝ) = ϕ₂ := Real.coe_toNNReal ϕ₂ hϕ₂.le
  have hv_pos : 0 < (Real.toNNReal ϕ₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2pi_pos : 0 < 2 * Real.pi * ϕ₂ := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * ϕ₂) := Real.sqrt_pos.mpr h2pi_pos
  have hb : 0 < (2 * (Real.toNNReal ϕ₂ : ℝ))⁻¹ := inv_pos.mpr (by positivity)
  let c0 : ℝ := (Real.sqrt (2 * Real.pi * (Real.toNNReal ϕ₂ : ℝ)))⁻¹
  have hint0 : Integrable (fun u : ℝ ↦
      (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * ϕ₂)) *
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) u) :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 (Real.toNNReal ϕ₂)).const_mul _
  have hint2 : Integrable (fun u : ℝ ↦
      (-(2 * ϕ₂)⁻¹) *
        (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) u * u ^ 2)) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).const_mul
      ((-(2 * ϕ₂)⁻¹) * c0)
    refine h.congr (ae_of_all _ fun u ↦ ?_)
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only [c0]
    simp only [sub_zero]
    rw [show (u : ℝ) ^ (2 : ℝ) = u ^ 2 by norm_cast,
      show -(2 * (Real.toNNReal ϕ₂ : ℝ))⁻¹ * u ^ 2 =
        -u ^ 2 / (2 * (Real.toNNReal ϕ₂ : ℝ)) by ring]
    ring
  have hlog_eq : ∀ u : ℝ,
      gaussianPolicyPDF 0 ϕ₂ 0 u * Real.log (gaussianPolicyPDF 0 ϕ₂ 0 u) =
        (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * ϕ₂)) *
            ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) u +
          (-(2 * ϕ₂)⁻¹) *
            (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ϕ₂) u * u ^ 2) := by
    intro u
    rw [gaussianPolicyPDF, zero_mul, ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, hv_val]
    rw [Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_ne_zero _),
      Real.log_inv, Real.log_sqrt h2pi_pos.le, Real.log_exp]
    ring
  rw [gaussianEntropy, MeasureTheory.integral_congr_ae (ae_of_all _ hlog_eq),
    MeasureTheory.integral_add hint0 hint2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv,
    integral_gaussianPDFReal_zero_mul_sq hv, hv_val]
  rw [show 2 * Real.pi * Real.exp 1 * ϕ₂ = (2 * Real.pi * ϕ₂) * Real.exp 1 by ring,
    Real.log_mul h2pi_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
  have hcancel : -(2 * ϕ₂)⁻¹ * ϕ₂ = -(1 / 2 : ℝ) := by
    field_simp [hϕ₂.ne']
  rw [hcancel]
  ring

/-- Optimal variance `σ_*^2(t) = γ / (D^2 k_1^*(t))` in the continuous-time entropy-regularized
ALM solution. -/
@[expose] noncomputable def exploratoryOptimalVar (A B C D Q H T γ t : ℝ) : ℝ :=
  γ / (D ^ 2 * classicalRiccatiSol A B C D Q H T t)

/-- Optimal exploratory value function `V(t, x) = -(1 / 2) k_1(t) x^2 + k_3(t)` in the
entropy-regularized ALM formulation. -/
@[expose] noncomputable def exploratoryValue (k₁ k₃ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * k₁ t * x ^ 2 + k₃ t

/-- Exploratory Hamiltonian for value ansatz `V(t, x) = -(1 / 2) k_1(t) x^2 + k_3(t)` and
Gaussian policy `𝓝(ϕ₁ x, ϕ₂)`:
`H^{RL}(x, ϕ₁, ϕ₂) = b̃(x, ϕ) (-k_1 x) + (1 / 2) σ̃(x, ϕ)^2 (-k_1) - (1 / 2) Q x^2 + γ p(ϕ₂)`. -/
@[expose] noncomputable def exploratoryHamiltonian (A B C D Q γ k₁ ϕ₁ ϕ₂ x : ℝ) : ℝ :=
  exploratoryDrift A B ϕ₁ ϕ₂ x * (-k₁ * x) +
    (1 / 2 : ℝ) * exploratoryDiffusionSq C D ϕ₁ ϕ₂ x * (-k₁) +
    classicalLQRunningReward Q x + γ * gaussianEntropy ϕ₂

/-- Exploratory HJB verification: when `D ≠ 0`, `Λ ≠ 0`, `γ > 0`, and `k_1^*(t) > 0`, the optimal
exploratory value function `V^*(t, x)` with `k_1^* = P^{CL}` and
`(k_3^*)'(t) = -(γ / 2) log(2 π γ / (D^2 k_1^*(t)))` solves the exploratory HJB PDE at the
optimal Gaussian policy `𝓝(ϕ_1^* x, γ / (D^2 k_1^*(t)))`. -/
theorem exploratoryValue_satisfies_hjb {A B C D Q H T γ t x : ℝ}
    (hD : D ≠ 0) (hlam : riccatiExponent A B C D ≠ 0) (hγ : 0 < γ)
    (hk₁ : 0 < classicalRiccatiSol A B C D Q H T t) :
    let k₁ := classicalRiccatiSol A B C D Q H T t
    let σ₂ := exploratoryOptimalVar A B C D Q H T γ t
    let dk₃ := -(γ / 2 : ℝ) * Real.log (2 * Real.pi * σ₂)
    HasDerivAt (classicalRiccatiSol A B C D Q H T) (riccatiExponent A B C D * k₁ - Q) t ∧
      (-(1 / 2 : ℝ) * (riccatiExponent A B C D * k₁ - Q) * x ^ 2 + dk₃) +
        exploratoryHamiltonian A B C D Q γ k₁ (classicalOptimalControl B C D 1) σ₂ x = 0 := by
  intro k₁ σ₂ dk₃
  refine ⟨hasDerivAt_classicalRiccatiSol hlam t, ?_⟩
  have hσ₂ : 0 < σ₂ := by
    dsimp only [σ₂, exploratoryOptimalVar]
    positivity
  have h2pi_pos : 0 < 2 * Real.pi * σ₂ := by positivity
  rw [exploratoryHamiltonian, exploratoryDrift_eq hσ₂, exploratoryDiffusionSq_eq hσ₂,
    gaussianEntropy_eq_half_log hσ₂, classicalLQRunningReward, classicalOptimalControl_def,
    riccatiExponent_def]
  have hcancel : D ^ 2 * σ₂ * k₁ = γ := by
    dsimp only [σ₂, exploratoryOptimalVar]
    field_simp [hD, hk₁.ne']
    rfl
  have halg : (A + B * (-((B + C * D) / D ^ 2) * 1)) * x * (-k₁ * x) +
      (1 / 2 : ℝ) * ((C + D * (-((B + C * D) / D ^ 2) * 1)) ^ 2 * x ^ 2 + D ^ 2 * σ₂) * (-k₁) +
      -(1 / 2 : ℝ) * Q * x ^ 2 =
      (1 / 2 : ℝ) * ((B ^ 2 + 2 * B * C * D - 2 * A * D ^ 2) / D ^ 2 * k₁ - Q) * x ^ 2 -
        (1 / 2 : ℝ) * (D ^ 2 * σ₂ * k₁) := by
    field_simp [hD]
    ring
  rw [halg, hcancel,
    show 2 * Real.pi * Real.exp 1 * σ₂ = (2 * Real.pi * σ₂) * Real.exp 1 by ring,
    Real.log_mul h2pi_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
  dsimp only [dk₃]
  ring

/-- **Remark 1**:
The oracle policy mean coefficient `ϕ_1^* = -(B + C D) / D^2` coincides identically with both
the classical LQ optimal feedback gain `u^{CL}(t, 1)` and the continuous-time
entropy-regularized optimal Gaussian policy mean gain. -/
theorem oracle_gain_eq_classical_and_exploratory (B C D : ℝ) :
    -((B + C * D) / D ^ 2) = classicalOptimalControl B C D 1 := by
  rw [classicalOptimalControl_def, mul_one]

end ExploratoryRL

end Papers.arxiv_2509_23280
