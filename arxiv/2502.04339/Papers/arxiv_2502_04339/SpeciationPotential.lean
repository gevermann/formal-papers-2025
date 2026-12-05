module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Jerry George, Rodrigo Veiga, Nicolas
   Macris, "Analysis of Diffusion Models for Manifold Data", arXiv:2502.04339 (v1),
   https://arxiv.org/abs/2502.04339, DOI: https://doi.org/10.1109/ISIT63088.2025.11195641.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04339.SpeciationKernels

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Activation Parity Symmetries, Score Surrogate, and Speciation Potential

This module formalizes Section 3.1 (`main.tex:173–200`) of George, Veiga, and Macris
(`arXiv:2502.04339v1`):

- Odd and even activation parity symmetries of `gamma0`, `gamma1`, `gamma2`
  (`main.tex:174, 182–184`).
- Exact all-orders cumulant cancellation `g_-(x) = g_+(x)` for even activations
  (`main.tex:182–184`).
- Repaired odd-activation second-order score surrogate `approxScoreComponent` and remainder
  `upsilonRepaired` (`\label{eq:scorej}`, `main.tex:177–180`), verified as the exact coordinate
  derivative of `-‖x‖² / (2 h) + log(2 cosh(L(x))) + Q(x)` (`hasDerivAt_approxLogDensity`).
- The 1D reaction-coordinate potential `speciationPotential` (`V(q, t)`), its derivatives, and
  the speciation time `speciationTime` (`t_S = (1 / 2) log(2 ∑_j Γ_0(λ_j)²)`).

## Source correspondence

- `main.tex` (Section 3.1, lines 173–200).
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped NNReal Matrix

namespace Papers.arxiv_2502_04339

/-! ### Parity Symmetries, Score Approximation, and Speciation Potential -/

section ParityAndSpeciationPotential

/-- Sign-reflection invariance of expectation under standard 1D Gaussian `N(0, 1)`. -/
theorem integral_neg_gaussianReal (f : ℝ → ℝ) :
    (∫ u, f (-u) ∂(ProbabilityTheory.gaussianReal 0 1)) =
      ∫ u, f u ∂(ProbabilityTheory.gaussianReal 0 1) := by
  have hneg : (ProbabilityTheory.gaussianReal 0 1).map (MeasurableEquiv.neg ℝ) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  conv_lhs => rw [← hneg]
  rw [integral_map_equiv (MeasurableEquiv.neg ℝ) (fun u ↦ f (-u))]
  simp

/-- Odd activation parity symmetry for `Γ_0`: `Γ_0(-y) = -Γ_0(y)` (`main.tex:174`). -/
theorem gamma0_neg_of_odd {φ : ℝ → ℝ} (hφ : ∀ u, φ (-u) = -φ u) (ρ y : ℝ) :
    gamma0 φ ρ (-y) = -gamma0 φ ρ y := by
  rw [gamma0_apply, gamma0_apply, ← integral_neg_gaussianReal,
    show (fun u : ℝ ↦ φ (Real.sqrt ρ * (-u) + (-y))) = fun u ↦ -φ (Real.sqrt ρ * u + y) from
      funext fun u ↦ by rw [show Real.sqrt ρ * (-u) + (-y) = -(Real.sqrt ρ * u + y) by ring, hφ],
    integral_neg]

/-- Odd activation parity symmetry for `Γ_1`: `Γ_1(-y) = Γ_1(y)` (`main.tex:174`). -/
theorem gamma1_neg_of_odd {φ : ℝ → ℝ} (hφ : ∀ u, φ (-u) = -φ u) (ρ y : ℝ) :
    gamma1 φ ρ (-y) = gamma1 φ ρ y := by
  rw [gamma1_apply, gamma1_apply, ← integral_neg_gaussianReal]; congr 1; ext u
  rw [show Real.sqrt ρ * (-u) + (-y) = -(Real.sqrt ρ * u + y) by ring, hφ]; ring

/-- Odd activation parity symmetry for `Γ^{(2)}`: `Γ^{(2)}(-y) = Γ^{(2)}(y)` (`main.tex:174`). -/
theorem gamma2_neg_of_odd {φ : ℝ → ℝ} (hφ : ∀ u, φ (-u) = -φ u) (ρ y : ℝ) :
    gamma2 φ ρ (-y) = gamma2 φ ρ y := by
  rw [gamma2_apply, gamma2_apply, ← integral_neg_gaussianReal]; congr 1; ext u
  rw [show Real.sqrt ρ * (-u) + (-y) = -(Real.sqrt ρ * u + y) by ring, hφ, neg_sq]

/-- Even activation parity symmetry for `Γ_0`: `Γ_0(-y) = Γ_0(y)` (`main.tex:182–184`). -/
theorem gamma0_neg_of_even {φ : ℝ → ℝ} (hφ : ∀ u, φ (-u) = φ u) (ρ y : ℝ) :
    gamma0 φ ρ (-y) = gamma0 φ ρ y := by
  rw [gamma0_apply, gamma0_apply, ← integral_neg_gaussianReal]; congr 1; ext u
  rw [show Real.sqrt ρ * (-u) + (-y) = -(Real.sqrt ρ * u + y) by ring, hφ]

/-- Even activation parity symmetry for `Γ_1`: `Γ_1(-y) = -Γ_1(y)`. -/
theorem gamma1_neg_of_even {φ : ℝ → ℝ} (hφ : ∀ u, φ (-u) = φ u) (ρ y : ℝ) :
    gamma1 φ ρ (-y) = -gamma1 φ ρ y := by
  rw [gamma1_apply, gamma1_apply, ← integral_neg_gaussianReal,
    show (fun u : ℝ ↦ φ (Real.sqrt ρ * (-u) + (-y)) * (-u)) =
      fun u ↦ -(φ (Real.sqrt ρ * u + y) * u) from funext fun u ↦ by
        rw [show Real.sqrt ρ * (-u) + (-y) = -(Real.sqrt ρ * u + y) by ring, hφ]; ring,
    integral_neg]

/-- Exact cancellation for even activations (`main.tex:182–184`): the linear `e^{-t}` drift
terms for opposite centers `±μ` are identical. -/
theorem sum_gamma0_neg_eq_of_even {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ u, φ (-u) = φ u) (ρ : ℝ) (μ : Fin p → ℝ) (x : Fin d → ℝ) :
    (∑ j : Fin d, x j * gamma0 φ ρ (lambdaCenter F (-μ) j)) =
      ∑ j : Fin d, x j * gamma0 φ ρ (lambdaCenter F μ j) :=
  sum_congr rfl fun j _ ↦ by rw [lambdaCenter_neg, gamma0_neg_of_even hφ]

/-- Exact all-orders cumulant cancellation for even activations (`main.tex:182–184`): for opposite
centers `±μ`, `g_-(x) = g_+(x)` identically. -/
theorem cumulantPotential_neg_eq_of_even {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ u, φ (-u) = φ u) (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    cumulantPotential F φ ρ (-μ) t x = cumulantPotential F φ ρ μ t x := by
  rw [cumulantPotential_def, cumulantPotential_def]; congr 1
  have hneg :
      (∫ ξ : Fin p → ℝ, latentComponentDensity ρ (-μ) ξ * Real.exp (cumulantTilt F φ t x ξ)) =
      ∫ ξ : Fin p → ℝ,
        latentComponentDensity ρ (-μ) (-ξ) * Real.exp (cumulantTilt F φ t x (-ξ)) := by
    simpa using (integral_neg_eq_self (fun ξ : Fin p → ℝ ↦
      latentComponentDensity ρ (-μ) ξ * Real.exp (cumulantTilt F φ t x ξ)) volume).symm
  rw [hneg]; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hdens : latentComponentDensity ρ (-μ) (-ξ) = latentComponentDensity ρ μ ξ := by
    simp only [latentComponentDensity_def, gaussianVecDensity_def]; congr 4
    exact sum_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
  have hemb : ∀ j : Fin d, manifoldEmbed F φ (-ξ) j = manifoldEmbed F φ ξ j := fun j ↦ by
    rw [manifoldEmbed_apply, manifoldEmbed_apply, Matrix.mulVec_neg, Pi.neg_apply, neg_div, hφ]
  have htilt : cumulantTilt F φ t x (-ξ) = cumulantTilt F φ t x ξ := by
    simp only [cumulantTilt_def, hemb]
  dsimp only; rw [hdens, htilt]

private lemma exp_add_add_exp_neg_add_eq (L Q : ℝ) :
    Real.exp (L + Q) + Real.exp (-L + Q) = 2 * Real.exp Q * Real.cosh L := by
  rw [Real.cosh_eq, Real.exp_add, Real.exp_add]; ring

/-- Repaired second-order remainder `Υ_j(x)` (`main.tex:180`, with `1 / h²` instead of `4 / h²` on
the off-diagonal sum). -/
@[expose] def upsilonRepaired {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (h : ℝ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  (x j / h ^ 2) * (gamma2 φ ρ (lambdaCenter F μ j) - gamma0 φ ρ (lambdaCenter F μ j) ^ 2) +
    (1 / h ^ 2) * ∑ l ∈ univ.erase j,
      x l * rowCorr F j l * gamma1 φ ρ (lambdaCenter F μ j) * gamma1 φ ρ (lambdaCenter F μ l)

/-- Pointwise unfolding lemma for `upsilonRepaired`. -/
theorem upsilonRepaired_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (h : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    upsilonRepaired F φ ρ μ h x j =
      (x j / h ^ 2) * (gamma2 φ ρ (lambdaCenter F μ j) - gamma0 φ ρ (lambdaCenter F μ j) ^ 2) +
        (1 / h ^ 2) * ∑ l ∈ univ.erase j,
          x l * rowCorr F j l *
            gamma1 φ ρ (lambdaCenter F μ j) * gamma1 φ ρ (lambdaCenter F μ l) := rfl

/-- Linear odd-activation cumulant term `L(x) = (a / h) ∑_l x_l Γ_0(λ_l)`. -/
@[expose] def approxCumulantLinear {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (h a : ℝ) (x : Fin d → ℝ) : ℝ :=
  (a / h) * ∑ l : Fin d, x l * gamma0 φ ρ (lambdaCenter F μ l)

/-- Pointwise unfolding lemma for `approxCumulantLinear`. -/
theorem approxCumulantLinear_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (h a : ℝ) (x : Fin d → ℝ) :
    approxCumulantLinear F φ ρ μ h a x =
      (a / h) * ∑ l : Fin d, x l * gamma0 φ ρ (lambdaCenter F μ l) := rfl

/-- Repaired quadratic cumulant term `Q(x)` at order `a²` (`main.tex:168–170`, repaired). -/
@[expose] def approxCumulantQuad {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (h a : ℝ) (x : Fin d → ℝ) : ℝ :=
  (a ^ 2 / (2 * h ^ 2)) *
    (∑ k : Fin d,
        ((x k ^ 2 - h) * gamma2 φ ρ (lambdaCenter F μ k) -
          x k ^ 2 * gamma0 φ ρ (lambdaCenter F μ k) ^ 2) +
      ∑ k : Fin d, ∑ l ∈ univ.erase k,
        x k * x l * rowCorr F k l *
          gamma1 φ ρ (lambdaCenter F μ k) * gamma1 φ ρ (lambdaCenter F μ l))

/-- Pointwise unfolding lemma for `approxCumulantQuad`. -/
theorem approxCumulantQuad_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (h a : ℝ) (x : Fin d → ℝ) :
    approxCumulantQuad F φ ρ μ h a x =
      (a ^ 2 / (2 * h ^ 2)) *
        (∑ k : Fin d,
            ((x k ^ 2 - h) * gamma2 φ ρ (lambdaCenter F μ k) -
              x k ^ 2 * gamma0 φ ρ (lambdaCenter F μ k) ^ 2) +
          ∑ k : Fin d, ∑ l ∈ univ.erase k,
            x k * x l * rowCorr F k l *
              gamma1 φ ρ (lambdaCenter F μ k) * gamma1 φ ρ (lambdaCenter F μ l)) := rfl

/-- Truncated second-order odd-activation score component (`\label{eq:scorej}`, `main.tex:177–180`
repaired). -/
@[expose] def approxScoreComponent {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (h a : ℝ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  -(x j / h) +
    (a / h) * gamma0 φ ρ (lambdaCenter F μ j) *
      Real.tanh ((a / h) * ∑ l : Fin d, x l * gamma0 φ ρ (lambdaCenter F μ l)) +
    a ^ 2 * upsilonRepaired F φ ρ μ h x j

/-- Pointwise unfolding lemma for `approxScoreComponent`. -/
theorem approxScoreComponent_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (h a : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    approxScoreComponent F φ ρ μ h a x j =
      -(x j / h) +
        (a / h) * gamma0 φ ρ (lambdaCenter F μ j) *
          Real.tanh ((a / h) * ∑ l : Fin d, x l * gamma0 φ ρ (lambdaCenter F μ l)) +
        a ^ 2 * upsilonRepaired F φ ρ μ h x j := rfl

/-- Exact coordinate derivative of the repaired second-order odd-activation log-density surrogate
`-‖x‖² / (2 h) + log(2 cosh(L(x))) + Q(x)` (`\label{eq:scorej}` repaired, `main.tex:177–180`). -/
theorem hasDerivAt_approxLogDensity {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) {h : ℝ} (hh : h ≠ 0) (a : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    HasDerivAt
      (fun u : ℝ ↦
        -((∑ k : Fin d, Function.update x j u k ^ 2) / (2 * h)) +
          Real.log (2 * Real.cosh (approxCumulantLinear F φ ρ μ h a (Function.update x j u))) +
          approxCumulantQuad F φ ρ μ h a (Function.update x j u))
      (approxScoreComponent F φ ρ μ h a x j) (x j) := by
  have hsq_u : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x j) (x j) := by
    simpa using hasDerivAt_pow 2 (x j)
  have hnorm : HasDerivAt (fun u : ℝ ↦ ∑ k : Fin d, Function.update x j u k ^ 2)
      (2 * x j) (x j) := by
    rw [show (fun u : ℝ ↦ ∑ k : Fin d, Function.update x j u k ^ 2) =
        fun u ↦ u ^ 2 + ∑ k ∈ univ.erase j, x k ^ 2 from funext fun u ↦ by
      rw [← add_sum_erase univ _ (mem_univ j), Function.update_self]; congr 1
      exact sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (ne_of_mem_erase hk)]]
    exact hsq_u.add_const _
  have h1 : HasDerivAt (fun u : ℝ ↦ -((∑ k : Fin d, Function.update x j u k ^ 2) / (2 * h)))
      (-(x j / h)) (x j) := by convert (hnorm.div_const (2 * h)).neg using 1; field_simp [hh]
  have hL : HasDerivAt (fun u : ℝ ↦ approxCumulantLinear F φ ρ μ h a (Function.update x j u))
      ((a / h) * gamma0 φ ρ (lambdaCenter F μ j)) (x j) := by
    rw [show (fun u : ℝ ↦ approxCumulantLinear F φ ρ μ h a (Function.update x j u)) =
        fun u ↦ (a / h) * (u * gamma0 φ ρ (lambdaCenter F μ j) +
          ∑ l ∈ univ.erase j, x l * gamma0 φ ρ (lambdaCenter F μ l)) from funext fun u ↦ by
      rw [approxCumulantLinear_apply, ← add_sum_erase univ _ (mem_univ j), Function.update_self]
      congr 2; exact sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (ne_of_mem_erase hl)]]
    simpa using
      (((hasDerivAt_id (x j)).mul_const (gamma0 φ ρ (lambdaCenter F μ j))).add_const _).const_mul
        (a / h)
  have h2 : HasDerivAt
      (fun u : ℝ ↦
        Real.log (2 * Real.cosh (approxCumulantLinear F φ ρ μ h a (Function.update x j u))))
      ((a / h) * gamma0 φ ρ (lambdaCenter F μ j) *
        Real.tanh ((a / h) * ∑ l : Fin d, x l * gamma0 φ ρ (lambdaCenter F μ l))) (x j) := by
    rw [show (fun u : ℝ ↦
          Real.log (2 * Real.cosh (approxCumulantLinear F φ ρ μ h a (Function.update x j u)))) =
        fun u ↦ Real.log 2 +
          Real.log (Real.cosh (approxCumulantLinear F φ ρ μ h a (Function.update x j u))) from
      funext fun u ↦ Real.log_mul two_ne_zero (Real.cosh_pos _).ne']
    have hcomp := ((Real.hasDerivAt_log_cosh _).comp (x j) hL).const_add (Real.log 2)
    rw [Function.update_eq_self, approxCumulantLinear_apply] at hcomp
    convert hcomp using 1
    · ext u; rfl
    · ring
  set g0 : Fin d → ℝ := fun k ↦ gamma0 φ ρ (lambdaCenter F μ k)
  set g1 : Fin d → ℝ := fun k ↦ gamma1 φ ρ (lambdaCenter F μ k)
  set g2 : Fin d → ℝ := fun k ↦ gamma2 φ ρ (lambdaCenter F μ k)
  set c : Fin d → Fin d → ℝ := fun k l ↦ rowCorr F k l * g1 k * g1 l
  have hQ_diag : HasDerivAt
      (fun u : ℝ ↦ ∑ k : Fin d, ((Function.update x j u k ^ 2 - h) * g2 k -
        Function.update x j u k ^ 2 * g0 k ^ 2)) (2 * x j * (g2 j - g0 j ^ 2)) (x j) := by
    rw [show (fun u : ℝ ↦ ∑ k : Fin d, ((Function.update x j u k ^ 2 - h) * g2 k -
          Function.update x j u k ^ 2 * g0 k ^ 2)) =
        fun u ↦ ((u ^ 2 - h) * g2 j - u ^ 2 * g0 j ^ 2) +
          ∑ k ∈ univ.erase j, ((x k ^ 2 - h) * g2 k - x k ^ 2 * g0 k ^ 2) from funext fun u ↦ by
      rw [← add_sum_erase univ _ (mem_univ j), Function.update_self]; congr 1
      exact sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (ne_of_mem_erase hk)]]
    convert (((hsq_u.sub_const h).mul_const (g2 j)).fun_sub
      (hsq_u.mul_const (g0 j ^ 2))).add_const _ using 1; ring
  have hQ_off : HasDerivAt
      (fun u : ℝ ↦ ∑ k : Fin d, ∑ l ∈ univ.erase k,
        Function.update x j u k * Function.update x j u l * c k l)
      (2 * ∑ l ∈ univ.erase j, x l * c j l) (x j) := by
    rw [show (fun u : ℝ ↦ ∑ k : Fin d, ∑ l ∈ univ.erase k,
          Function.update x j u k * Function.update x j u l * c k l) =
        fun u ↦ (2 * ∑ l ∈ univ.erase j, x l * c j l) * u +
          ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase k).erase j, x k * x l * c k l from funext fun u ↦ by
      rw [← add_sum_erase univ _ (mem_univ j), Function.update_self]
      have hf : (∑ l ∈ univ.erase j, u * Function.update x j u l * c j l) =
          u * ∑ l ∈ univ.erase j, x l * c j l := by
        rw [mul_sum]; exact sum_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (ne_of_mem_erase hl)]; ring
      have hstep : (∑ k ∈ univ.erase j, ∑ l ∈ univ.erase k,
            Function.update x j u k * Function.update x j u l * c k l) =
          ∑ k ∈ univ.erase j,
            (x k * u * c k j + ∑ l ∈ (univ.erase k).erase j, x k * x l * c k l) := by
        refine sum_congr rfl fun k hk ↦ ?_
        rw [← add_sum_erase (univ.erase k) _
              (mem_erase.mpr ⟨(ne_of_mem_erase hk).symm, mem_univ j⟩),
          Function.update_of_ne (ne_of_mem_erase hk), Function.update_self]; congr 1
        exact sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (ne_of_mem_erase hl)]
      rw [hf, hstep, sum_add_distrib]
      have hswap : (∑ k ∈ univ.erase j, x k * u * c k j) = u * ∑ l ∈ univ.erase j, x l * c j l := by
        rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
        rw [show c k j = c j k by simp only [c, rowCorr_symm F k j]; ring]; ring
      rw [hswap]; ring]
    simpa using ((hasDerivAt_id (x j)).const_mul (2 * ∑ l ∈ univ.erase j, x l * c j l)).add_const
      (∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase k).erase j, x k * x l * c k l)
  have h3 : HasDerivAt (fun u : ℝ ↦ approxCumulantQuad F φ ρ μ h a (Function.update x j u))
      (a ^ 2 * upsilonRepaired F φ ρ μ h x j) (x j) := by
    rw [show (fun u : ℝ ↦ approxCumulantQuad F φ ρ μ h a (Function.update x j u)) =
        fun u ↦ (a ^ 2 / (2 * h ^ 2)) *
          ((∑ k : Fin d, ((Function.update x j u k ^ 2 - h) * g2 k -
              Function.update x j u k ^ 2 * g0 k ^ 2)) +
            (∑ k : Fin d, ∑ l ∈ univ.erase k,
              Function.update x j u k * Function.update x j u l * c k l)) from
      funext fun u ↦ by
        simp only [approxCumulantQuad_apply, g0, g1, g2, c]; congr 2
        exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring]
    convert ((hQ_diag.fun_add hQ_off).const_mul (a ^ 2 / (2 * h ^ 2))) using 1
    have hc_sum : (∑ l ∈ univ.erase j, x l * c j l) =
        g1 j * ∑ l ∈ univ.erase j, x l * rowCorr F j l * g1 l := by
      simp only [c]; rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by ring
    rw [hc_sum]; simp only [upsilonRepaired_apply, g0, g1, g2]; field_simp [hh]
    rw [mul_sum]; congr 2; exact sum_congr rfl fun l _ ↦ by ring
  rw [approxScoreComponent_apply]; exact (h1.fun_add h2).fun_add h3

/-- 1D reaction-coordinate potential `V(q, t) = q² / 2 - 2 S_sum log(cosh(e^{-t} q))`
(`main.tex:194`). -/
@[expose] def speciationPotential (S_sum t q : ℝ) : ℝ :=
  q ^ 2 / 2 - 2 * S_sum * Real.log (Real.cosh (Real.exp (-t) * q))

/-- Pointwise unfolding lemma for `speciationPotential`. -/
theorem speciationPotential_apply (S_sum t q : ℝ) :
    speciationPotential S_sum t q =
      q ^ 2 / 2 - 2 * S_sum * Real.log (Real.cosh (Real.exp (-t) * q)) := rfl

/-- First derivative of `speciationPotential` matching the negative drift of `\label{eq:sdenlin}`
(`main.tex:189,192`): `∂_q V(q, t) = q - 2 S_sum e^{-t} tanh(e^{-t} q)`. -/
theorem hasDerivAt_speciationPotential (S_sum t q : ℝ) :
    HasDerivAt (speciationPotential S_sum t)
      (q - 2 * S_sum * Real.exp (-t) * Real.tanh (Real.exp (-t) * q)) q := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) q q := by
    convert (hasDerivAt_pow 2 q).div_const 2 using 1; ring
  have hlin : HasDerivAt (fun u : ℝ ↦ Real.exp (-t) * u) (Real.exp (-t)) q := by
    simpa using (hasDerivAt_id q).const_mul (Real.exp (-t))
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * S_sum * Real.log (Real.cosh (Real.exp (-t) * u)))
      (2 * S_sum * Real.exp (-t) * Real.tanh (Real.exp (-t) * q)) q := by
    convert ((Real.hasDerivAt_log_cosh _).comp q hlin).const_mul (2 * S_sum) using 1
    · ext u; rfl
    · ring
  exact h1.fun_sub h2

/-- Second derivative of `speciationPotential` at `q = 0`:
`∂_q² V(0, t) = 1 - 2 S_sum e^{-2 t}` (`main.tex:196`). -/
theorem hasDerivAt_deriv_speciationPotential_zero (S_sum t : ℝ) :
    HasDerivAt (deriv (speciationPotential S_sum t))
      (1 - 2 * S_sum * Real.exp (-2 * t)) 0 := by
  rw [show deriv (speciationPotential S_sum t) =
      fun q : ℝ ↦ q - 2 * S_sum * Real.exp (-t) * Real.tanh (Real.exp (-t) * q) from
    funext fun q ↦ (hasDerivAt_speciationPotential S_sum t q).deriv]
  have hlin : HasDerivAt (fun q : ℝ ↦ Real.exp (-t) * q) (Real.exp (-t)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.exp (-t))
  have htanh : HasDerivAt (fun q : ℝ ↦ Real.tanh (Real.exp (-t) * q)) (Real.exp (-t)) 0 := by
    convert (Real.hasDerivAt_tanh (Real.exp (-t) * 0)).comp 0 hlin using 1
    · ext u; rfl
    · rw [mul_zero, Real.cosh_zero]; norm_num
  have h2 : HasDerivAt (fun q : ℝ ↦ 2 * S_sum * Real.exp (-t) * Real.tanh (Real.exp (-t) * q))
      (2 * S_sum * Real.exp (-2 * t)) 0 := by
    convert htanh.const_mul (2 * S_sum * Real.exp (-t)) using 1
    rw [mul_assoc (2 * S_sum) (Real.exp (-t)) (Real.exp (-t)), ← Real.exp_add]; ring_nf
  exact (hasDerivAt_id (0 : ℝ)).fun_sub h2

/-- `iteratedDeriv 2` form of the curvature of `V(q, t)` at `q = 0`. -/
theorem iteratedDeriv_two_speciationPotential_zero (S_sum t : ℝ) :
    iteratedDeriv 2 (speciationPotential S_sum t) 0 = 1 - 2 * S_sum * Real.exp (-2 * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_speciationPotential_zero S_sum t).deriv

/-- Speciation time `t_S = (1 / 2) log(2 S_sum)` (`\label{eq:t_spec}`, `main.tex:199`). -/
@[expose] def speciationTime (S_sum : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (2 * S_sum)

/-- Unfolding lemma for `speciationTime`. -/
theorem speciationTime_def (S_sum : ℝ) :
    speciationTime S_sum = (1 / 2 : ℝ) * Real.log (2 * S_sum) := rfl

/-- Speciation condition (`\label{eq:t_spec}`, `main.tex:199`): for `0 < S_sum`,
`1 - 2 S_sum exp(-2 t) = 0 ↔ t = speciationTime S_sum`. -/
theorem deriv2_speciationPotential_zero_eq_zero_iff {S_sum : ℝ} (hS : 0 < S_sum) (t : ℝ) :
    1 - 2 * S_sum * Real.exp (-2 * t) = 0 ↔ t = speciationTime S_sum := by
  have h2S : 0 < 2 * S_sum := by linarith
  have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos (2 * t)
  rw [speciationTime_def, show -2 * t = -(2 * t) by ring, Real.exp_neg]
  calc 1 - 2 * S_sum * (Real.exp (2 * t))⁻¹ = 0 ↔ Real.exp (2 * t) = 2 * S_sum := by
        constructor
        · intro h; have h2 := congrArg (· * Real.exp (2 * t))
            (show 2 * S_sum * (Real.exp (2 * t))⁻¹ = 1 by linarith)
          rw [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one, one_mul] at h2; exact h2.symm
        · intro h; rw [h, mul_inv_cancel₀ h2S.ne', sub_self]
    _ ↔ 2 * t = Real.log (2 * S_sum) :=
        ⟨fun h ↦ by rw [← h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log h2S]⟩
    _ ↔ t = (1 / 2 : ℝ) * Real.log (2 * S_sum) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Curvature sign above speciation time: for `0 < S_sum`,
`V''(0, t) > 0 ↔ speciationTime S_sum < t`. -/
theorem deriv2_speciationPotential_zero_pos_iff {S_sum : ℝ} (hS : 0 < S_sum) (t : ℝ) :
    0 < 1 - 2 * S_sum * Real.exp (-2 * t) ↔ speciationTime S_sum < t := by
  have h2S : 0 < 2 * S_sum := by linarith
  rw [speciationTime_def, show -2 * t = -(2 * t) by ring, Real.exp_neg, sub_pos,
    mul_inv_lt_iff₀ (Real.exp_pos (2 * t)), one_mul, ← Real.log_lt_iff_lt_exp h2S]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end ParityAndSpeciationPotential

end Papers.arxiv_2502_04339
