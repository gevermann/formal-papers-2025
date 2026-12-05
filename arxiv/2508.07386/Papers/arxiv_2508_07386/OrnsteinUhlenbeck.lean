/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Papers.arxiv_2508_07386.DecoupledSpectral

import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Decoupled Brownian Motion with a Hidden Ornstein--Uhlenbeck Internal State

Formalization of the OU Hermite eigensystem, spectral bounds, exact series expansion, and
marginalization in Section 3.2 (`\label{ss:ou}`, lines 337--348) of Sezik, Knight, Alston, Roberts,
Bertrand, Pruessner, and Cocconi, *Conditional splitting probabilities for hidden-state inference
in drift-diffusive processes* (arXiv:2508.07386), under standard Lean axioms:

1. **OU Hermite eigensystem (`main.tex:338--341`)**: length scale `ouLengthScale`
   ($\ell = \sqrt{D_Y / \mu}$), eigenvalues `ouEigval` ($\lambda_n^{(Y)} = n \mu$), and right/left
   eigenfunctions `ouRightEig` / `ouLeftEig` on `Polynomial.hermite`, satisfying exact backward
   (`ProbabilityTheory.ornsteinUhlenbeckGenerator`) and forward (`forwardDriftDiffusionOp`)
   eigenvalue equations, stationary Gaussian identification (`gaussianPDFReal`,
   `ornsteinUhlenbeckStationaryMeasure`), and $L^2(\mathbb{R})$ biorthogonality.
2. **Exact OU joint and conditional splitting densities (`\label{eq:no_coupl_pi}`,
   `main.tex:342--348`)**: `ouJointSplit` and `ouCondSplitPointwise`, absolute summability on
   $(-L/2, L/2)$ (via a polynomial-in-$n$ Hermite bound from `Real.hasSum_hermite_bilinear` and
   sharp exponential decay of `decoupledDirichletMode`), Eq. `\eqref{eq:no_coupl_pi}` expansion,
   marginalization, and normalization. Asymptotic limits (`D → 0⁺`, `L → ∞`, `L → 0⁺`),
   stationary-prior collapse, Mehler--Laplace probabilistic representation, strict positivity, and
   the Figure 2 witness live in `OrnsteinUhlenbeckAsymptotics.lean`.

## Main declarations

* `Papers.«arxiv-2508.07386».ouLengthScale`, `Papers.«arxiv-2508.07386».ouEigval`,
  `Papers.«arxiv-2508.07386».ouRightEig`, `Papers.«arxiv-2508.07386».ouLeftEig`,
  `Papers.«arxiv-2508.07386».ouLeftEig_zero_eq_gaussianPDFReal`,
  `Papers.«arxiv-2508.07386».ornsteinUhlenbeckStationaryMeasure_eq_gaussianReal`,
  `Papers.«arxiv-2508.07386».ornsteinUhlenbeckGenerator_ouRightEig`,
  `Papers.«arxiv-2508.07386».forwardDriftDiffusionOp_ouLeftEig`,
  `Papers.«arxiv-2508.07386».integral_ouLeftEig_mul_ouRightEig`,
  `Papers.«arxiv-2508.07386».integral_ouLeftEig`,
  `Papers.«arxiv-2508.07386».integral_ouRightEig_stationary`.
* `Papers.«arxiv-2508.07386».ouJointSplit`, `Papers.«arxiv-2508.07386».ouCondSplitPointwise`,
  `Papers.«arxiv-2508.07386».summable_norm_ouJointSplit_terms`,
  `Papers.«arxiv-2508.07386».summable_ouJointSplit_terms`,
  `Papers.«arxiv-2508.07386».ouJointSplit_left_eq`,
  `Papers.«arxiv-2508.07386».marginalSplit_ouJointSplit`,
  `Papers.«arxiv-2508.07386».ouCondSplitPointwise_eq`,
  `Papers.«arxiv-2508.07386».integral_ouCondSplitPointwise_eq_one`.

## Source correspondence

* `main.tex` (`\label{ss:ou}`, lines 337--348):
  * Lines 338--341: `ouLengthScale`, `ouEigval`, `ouRightEig`, `ouLeftEig`, eigenvalue equations,
    biorthogonality, and stationary Gaussian identification.
  * `\label{eq:no_coupl_pi}` (lines 342--347): `ouJointSplit`, `summable_ouJointSplit_terms`,
    `ouJointSplit_left_eq`.
  * Line 348: `marginalSplit_ouJointSplit`, `ouCondSplitPointwise`,
    `integral_ouCondSplitPointwise_eq_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

/-! ### 1. Ornstein--Uhlenbeck Characteristic Length Scale and Hermite Eigensystem -/

section OUEigensystem

/-- Characteristic length scale `ℓ = √(D_Y / μ)` of the zero-mean Ornstein--Uhlenbeck process
`dY = -μ Y dt + √(2 D_Y) dW` (`main.tex:338`). -/
def ouLengthScale (D_Y mu : ℝ) : ℝ := Real.sqrt (D_Y / mu)

lemma ouLengthScale_def : ouLengthScale = fun D_Y mu ↦ Real.sqrt (D_Y / mu) := by rfl

@[simp, grind =]
lemma ouLengthScale_apply (D_Y mu : ℝ) : ouLengthScale D_Y mu = Real.sqrt (D_Y / mu) := by rfl

lemma ouLengthScale_pos {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu) : 0 < ouLengthScale D_Y mu :=
  Real.sqrt_pos.mpr (div_pos hDY hmu)

lemma ouLengthScale_sq {D_Y mu : ℝ} (hDY : 0 ≤ D_Y) (hmu : 0 < mu) :
    ouLengthScale D_Y mu ^ 2 = D_Y / mu := Real.sq_sqrt (div_nonneg hDY hmu.le)

/-- `n`-th eigenvalue `λ_n^{(Y)} = n μ` of the zero-mean OU Fokker--Planck operator
(`main.tex:340`). -/
def ouEigval (mu : ℝ) (n : ℕ) : ℝ := (n : ℝ) * mu

lemma ouEigval_def (mu : ℝ) : ouEigval mu = fun n : ℕ ↦ (n : ℝ) * mu := by rfl

@[simp, grind =]
lemma ouEigval_apply (mu : ℝ) (n : ℕ) : ouEigval mu n = (n : ℝ) * mu := by rfl

lemma ouEigval_zero (mu : ℝ) : ouEigval mu 0 = 0 := by simp

lemma ouEigval_nonneg {mu : ℝ} (hmu : 0 ≤ mu) (n : ℕ) : 0 ≤ ouEigval mu n := by
  simp only [ouEigval_apply]; positivity

lemma ouEigval_pos {mu : ℝ} (hmu : 0 < mu) {n : ℕ} (hn : 0 < n) : 0 < ouEigval mu n := by
  simp only [ouEigval_apply]; positivity

/-- `n`-th right eigenfunction `u_n^{(Y)}(Y) = H_n(Y / ℓ)` of the OU backward operator in the
probabilists' Hermite convention (`main.tex:340`). -/
def ouRightEig (D_Y mu : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Polynomial.aeval (y / ouLengthScale D_Y mu) (Polynomial.hermite n)

lemma ouRightEig_def (D_Y mu : ℝ) (n : ℕ) :
    ouRightEig D_Y mu n = fun y ↦ Polynomial.aeval (y / ouLengthScale D_Y mu)
      (Polynomial.hermite n) := by rfl

@[simp, grind =]
lemma ouRightEig_apply (D_Y mu : ℝ) (n : ℕ) (y : ℝ) :
    ouRightEig D_Y mu n y = Polynomial.aeval (y / ouLengthScale D_Y mu)
      (Polynomial.hermite n) := by rfl

lemma ouRightEig_zero (D_Y mu y : ℝ) : ouRightEig D_Y mu 0 y = 1 := by simp [ouRightEig_apply]

/-- `n`-th left eigenfunction `\tilde{u}_n^{(Y)}(Y) = H_n(Y / ℓ) / (n! ℓ √(2π)) exp(-Y² / (2ℓ²))`
of the OU backward operator (`main.tex:340`). -/
def ouLeftEig (D_Y mu : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Polynomial.aeval (y / ouLengthScale D_Y mu) (Polynomial.hermite n) /
      ((n.factorial : ℝ) * ouLengthScale D_Y mu * Real.sqrt (2 * Real.pi)) *
    Real.exp (-(y ^ 2 / (2 * ouLengthScale D_Y mu ^ 2)))

lemma ouLeftEig_def (D_Y mu : ℝ) (n : ℕ) :
    ouLeftEig D_Y mu n = fun y ↦
      Polynomial.aeval (y / ouLengthScale D_Y mu) (Polynomial.hermite n) /
          ((n.factorial : ℝ) * ouLengthScale D_Y mu * Real.sqrt (2 * Real.pi)) *
        Real.exp (-(y ^ 2 / (2 * ouLengthScale D_Y mu ^ 2))) := by rfl

@[simp, grind =]
lemma ouLeftEig_apply (D_Y mu : ℝ) (n : ℕ) (y : ℝ) :
    ouLeftEig D_Y mu n y =
      Polynomial.aeval (y / ouLengthScale D_Y mu) (Polynomial.hermite n) /
          ((n.factorial : ℝ) * ouLengthScale D_Y mu * Real.sqrt (2 * Real.pi)) *
        Real.exp (-(y ^ 2 / (2 * ouLengthScale D_Y mu ^ 2))) := by rfl

/-- The `n = 0` left eigenfunction `\tilde{u}_0^{(Y)}` equals the stationary Gaussian density
`ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (D_Y / mu))` (`main.tex:340`). -/
theorem ouLeftEig_zero_eq_gaussianPDFReal {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu) (y : ℝ) :
    ouLeftEig D_Y mu 0 y = ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y := by
  have hcoe : ((Real.toNNReal (D_Y / mu) : ℝ≥0) : ℝ) = D_Y / mu :=
    Real.coe_toNNReal _ (div_nonneg hDY.le hmu.le)
  rw [ouLeftEig_apply, ouLengthScale_sq hDY.le hmu, ouLengthScale_apply, gaussianPDFReal_def]
  simp only [Polynomial.hermite_zero, map_one, Nat.factorial_zero, Nat.cast_one, one_mul,
    sub_zero, hcoe]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_comm (Real.sqrt (D_Y / mu)),
    one_div, neg_div]

/-- Identification of `ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure mu 0 (√(2 D_Y))`
with the centered Gaussian measure `gaussianReal 0 (Real.toNNReal (D_Y / mu))`. -/
theorem ornsteinUhlenbeckStationaryMeasure_eq_gaussianReal {D_Y : ℝ} (hDY : 0 ≤ D_Y) (mu : ℝ) :
    ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure mu 0 (Real.sqrt (2 * D_Y)) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (D_Y / mu)) := by
  rw [ornsteinUhlenbeckStationaryMeasure_def, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * D_Y),
    mul_div_mul_left _ _ two_ne_zero]

private lemma hermite_ode (n : ℕ) (z : ℝ) :
    Polynomial.aeval z (Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n))) -
      z * Polynomial.aeval z (Polynomial.derivative (Polynomial.hermite n)) +
      (n : ℝ) * Polynomial.aeval z (Polynomial.hermite n) = 0 := by
  have hpoly : Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n)) -
      Polynomial.X * Polynomial.derivative (Polynomial.hermite n) +
      n • Polynomial.hermite n = 0 := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Polynomial.derivative_hermite_succ, map_nsmul, Polynomial.hermite_succ m, smul_sub,
        mul_smul_comm]
      abel
  simpa [map_add, map_sub, map_mul, map_nsmul, aeval_X, nsmul_eq_mul] using
    congrArg (Polynomial.aeval z) hpoly

private lemma hasDerivAt_aeval_div (p : Polynomial ℤ) (ℓ y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Polynomial.aeval (z / ℓ) p)
      (Polynomial.aeval (y / ℓ) (Polynomial.derivative p) / ℓ) y := by
  simpa [Function.comp_def, div_eq_mul_inv] using
    (p.hasDerivAt_aeval (y / ℓ)).comp y ((hasDerivAt_id y).div_const ℓ)

private lemma hasDerivAt_aeval_div_mul_gaussian (p : Polynomial ℤ) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (y : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦ Polynomial.aeval (z / ℓ) p * Real.exp (-(z ^ 2 / (2 * ℓ ^ 2))))
      ((Polynomial.aeval (y / ℓ) (Polynomial.derivative p) / ℓ -
        (y / ℓ ^ 2) * Polynomial.aeval (y / ℓ) p) * Real.exp (-(y ^ 2 / (2 * ℓ ^ 2)))) y := by
  have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have hexp_arg : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / (2 * ℓ ^ 2))) (-(y / ℓ ^ 2)) y := by
    convert (hsq.div_const (2 * ℓ ^ 2)).neg using 1; field_simp [hℓ]
  convert (hasDerivAt_aeval_div p ℓ y).mul hexp_arg.exp using 1; ring

/-- Exact backward Fokker--Planck eigenvalue equation (`main.tex:338, 340`):
`L_B^{(Y)} u_n^{(Y)} = -λ_n^{(Y)} u_n^{(Y)}` for `ProbabilityTheory.ornsteinUhlenbeckGenerator`. -/
theorem ornsteinUhlenbeckGenerator_ouRightEig {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu)
    (n : ℕ) (y : ℝ) :
    ProbabilityTheory.ornsteinUhlenbeckGenerator mu 0 (Real.sqrt (2 * D_Y))
        (ouRightEig D_Y mu n) y =
      -(ouEigval mu n) * ouRightEig D_Y mu n y := by
  set ℓ : ℝ := ouLengthScale D_Y mu
  have hℓ_pos : 0 < ℓ := ouLengthScale_pos hDY hmu
  have hDY_eq : D_Y = mu * ℓ ^ 2 := by rw [ouLengthScale_sq hDY.le hmu]; field_simp [hmu.ne']
  have hd1 : deriv (ouRightEig D_Y mu n) = fun z ↦
      Polynomial.aeval (z / ℓ) (Polynomial.derivative (Polynomial.hermite n)) / ℓ :=
    funext fun z ↦ (hasDerivAt_aeval_div (Polynomial.hermite n) ℓ z).deriv
  have hd2 : deriv (deriv (ouRightEig D_Y mu n)) y =
      Polynomial.aeval (y / ℓ)
        (Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n))) / ℓ ^ 2 := by
    rw [hd1, ((hasDerivAt_aeval_div (Polynomial.derivative (Polynomial.hermite n)) ℓ y).div_const
      ℓ).deriv, div_div, sq]
  rw [ornsteinUhlenbeckGenerator_apply, hd2, hd1, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * D_Y),
    sub_zero, ouEigval_apply, ouRightEig_apply,
    show ouLengthScale D_Y mu = ℓ from rfl, hDY_eq]
  dsimp only
  have hode := hermite_ode n (y / ℓ)
  have hscale : -mu * y * (Polynomial.aeval (y / ℓ) (Polynomial.derivative (Polynomial.hermite n)) /
        ℓ) + 1 / 2 * (2 * (mu * ℓ ^ 2)) * (Polynomial.aeval (y / ℓ)
        (Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n))) / ℓ ^ 2) =
      mu * (Polynomial.aeval (y / ℓ)
        (Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n))) -
        (y / ℓ) * Polynomial.aeval (y / ℓ) (Polynomial.derivative (Polynomial.hermite n))) := by
    field_simp [hℓ_pos.ne']; ring
  rw [hscale]
  linear_combination mu * hode

/-- Exact forward Fokker--Planck eigenvalue equation (`main.tex:338, 340`):
`L_F^{(Y)} \tilde{u}_n^{(Y)} = -λ_n^{(Y)} \tilde{u}_n^{(Y)}`. -/
theorem forwardDriftDiffusionOp_ouLeftEig {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu)
    (n : ℕ) (y : ℝ) :
    forwardDriftDiffusionOp D_Y (fun z ↦ -mu * z) (ouLeftEig D_Y mu n) y =
      -(ouEigval mu n) * ouLeftEig D_Y mu n y := by
  set ℓ : ℝ := ouLengthScale D_Y mu
  have hℓ_pos : 0 < ℓ := ouLengthScale_pos hDY hmu
  have hDY_eq : D_Y = mu * ℓ ^ 2 := by rw [ouLengthScale_sq hDY.le hmu]; field_simp [hmu.ne']
  set C : ℝ := ((n.factorial : ℝ) * ℓ * Real.sqrt (2 * Real.pi))⁻¹
  have hleft_eq : ouLeftEig D_Y mu n = fun z ↦
      C * (Polynomial.aeval (z / ℓ) (Polynomial.hermite n) *
        Real.exp (-(z ^ 2 / (2 * ℓ ^ 2)))) := funext fun z ↦ by
    rw [ouLeftEig_apply]; dsimp [C, ℓ]; ring
  have hd1 : ∀ z, deriv (ouLeftEig D_Y mu n) z =
      C * ((Polynomial.aeval (z / ℓ) (Polynomial.derivative (Polynomial.hermite n)) / ℓ -
        (z / ℓ ^ 2) * Polynomial.aeval (z / ℓ) (Polynomial.hermite n)) *
        Real.exp (-(z ^ 2 / (2 * ℓ ^ 2)))) := fun z ↦ by
    rw [hleft_eq]
    exact ((hasDerivAt_aeval_div_mul_gaussian (Polynomial.hermite n) hℓ_pos.ne' z).const_mul
      C).deriv
  have hflux : (fun z ↦ D_Y * deriv (ouLeftEig D_Y mu n) z - -mu * z * ouLeftEig D_Y mu n z) =
      fun z ↦ (C * (D_Y / ℓ)) *
        (Polynomial.aeval (z / ℓ) (Polynomial.derivative (Polynomial.hermite n)) *
          Real.exp (-(z ^ 2 / (2 * ℓ ^ 2)))) := funext fun z ↦ by
    rw [hd1 z, hleft_eq, hDY_eq]; field_simp [hℓ_pos.ne']; ring
  have hode := hermite_ode n (y / ℓ)
  have hscale : mu * (Polynomial.aeval (y / ℓ)
        (Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n))) -
      (y / ℓ) * Polynomial.aeval (y / ℓ) (Polynomial.derivative (Polynomial.hermite n))) =
      -((n : ℝ) * mu) * Polynomial.aeval (y / ℓ) (Polynomial.hermite n) := by
    linear_combination mu * hode
  rw [forwardDriftDiffusionOp_apply, hflux,
    ((hasDerivAt_aeval_div_mul_gaussian (Polynomial.derivative (Polynomial.hermite n))
      hℓ_pos.ne' y).const_mul (C * (D_Y / ℓ))).deriv, hleft_eq, ouEigval_apply, hDY_eq]
  have hdiv : mu * ℓ ^ 2 / ℓ = mu * ℓ := by field_simp [hℓ_pos.ne']
  rw [hdiv]
  have hfactor : C * (mu * ℓ) *
      ((Polynomial.aeval (y / ℓ)
          (Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n))) / ℓ -
        y / ℓ ^ 2 * Polynomial.aeval (y / ℓ) (Polynomial.derivative (Polynomial.hermite n))) *
        Real.exp (-(y ^ 2 / (2 * ℓ ^ 2)))) =
      C * Real.exp (-(y ^ 2 / (2 * ℓ ^ 2))) *
        (mu * (Polynomial.aeval (y / ℓ)
            (Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n))) -
          (y / ℓ) * Polynomial.aeval (y / ℓ) (Polynomial.derivative (Polynomial.hermite n)))) := by
    field_simp [hℓ_pos.ne']
  rw [hfactor, hscale]; dsimp only; ring

/-- Integrability of `ouLeftEig D_Y mu n y * ouRightEig D_Y mu m y` on `ℝ`. -/
theorem integrable_ouLeftEig_mul_ouRightEig {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu)
    (n m : ℕ) :
    Integrable (fun y : ℝ ↦ ouLeftEig D_Y mu n y * ouRightEig D_Y mu m y) := by
  set ℓ : ℝ := ouLengthScale D_Y mu
  have hℓ_pos : 0 < ℓ := ouLengthScale_pos hDY hmu
  set C : ℝ := ((n.factorial : ℝ) * ℓ * Real.sqrt (2 * Real.pi))⁻¹
  refine (((TauCeti.integrable_aeval_mul_gaussian
      (Polynomial.hermite n * Polynomial.hermite m)).comp_div hℓ_pos.ne').const_mul C).congr
    (Eventually.of_forall fun y ↦ ?_)
  simp only [ouLeftEig_apply, ouRightEig_apply, map_mul, div_pow]
  dsimp [C, ℓ]
  rw [show y ^ 2 / ℓ ^ 2 / 2 = y ^ 2 / (2 * ℓ ^ 2) by ring]; ring

/-- Integrability of `ouLeftEig D_Y mu n` with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_ouLeftEig {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu) (n : ℕ) :
    Integrable (ouLeftEig D_Y mu n) := by
  simpa only [ouRightEig_zero, mul_one] using integrable_ouLeftEig_mul_ouRightEig hDY hmu n 0

/-- Exact $L^2(\mathbb{R})$ biorthogonality (`\eqref{eq:orhonormalandcomplete}`a) of the OU
Hermite eigenfunctions: `∫ y, \tilde{u}_n^{(Y)}(y) u_m^{(Y)}(y) dy = δ_{nm}`. -/
theorem integral_ouLeftEig_mul_ouRightEig {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu)
    (n m : ℕ) :
    ∫ y : ℝ, ouLeftEig D_Y mu n y * ouRightEig D_Y mu m y = if n = m then 1 else 0 := by
  set ℓ : ℝ := ouLengthScale D_Y mu
  have hℓ_pos : 0 < ℓ := ouLengthScale_pos hDY hmu
  set C : ℝ := ((n.factorial : ℝ) * ℓ * Real.sqrt (2 * Real.pi))⁻¹
  have heq : (fun y : ℝ ↦ ouLeftEig D_Y mu n y * ouRightEig D_Y mu m y) =
      fun y ↦ C * (Polynomial.aeval (y / ℓ) (Polynomial.hermite n) *
        Polynomial.aeval (y / ℓ) (Polynomial.hermite m) *
        Real.exp (-((y / ℓ) ^ 2 / 2))) := funext fun y ↦ by
    simp only [ouLeftEig_apply, ouRightEig_apply, div_pow]
    dsimp [C, ℓ]; rw [show y ^ 2 / ℓ ^ 2 / 2 = y ^ 2 / (2 * ℓ ^ 2) by ring]; ring
  rw [heq, integral_const_mul,
    Measure.integral_comp_div (fun z : ℝ ↦ Polynomial.aeval z (Polynomial.hermite n) *
      Polynomial.aeval z (Polynomial.hermite m) * Real.exp (-(z ^ 2 / 2))) ℓ,
    abs_of_pos hℓ_pos, smul_eq_mul, TauCeti.integral_hermite_mul_hermite_mul_gaussian n m]
  split_ifs with hnm
  · subst hnm
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    dsimp [C]; field_simp [hfac, hℓ_pos.ne', hpi]
  · simp

/-- Exact Lebesgue integral of the `n`-th OU left eigenfunction:
`∫ y, \tilde{u}_n^{(Y)}(y) dy = δ_{n, 0}`. -/
theorem integral_ouLeftEig {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu) (n : ℕ) :
    ∫ y : ℝ, ouLeftEig D_Y mu n y = if n = 0 then 1 else 0 := by
  simpa only [ouRightEig_zero, mul_one] using integral_ouLeftEig_mul_ouRightEig hDY hmu n 0

/-- Integrability of `ouRightEig D_Y mu n` under the OU stationary Gaussian measure. -/
theorem integrable_ouRightEig_stationary {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu) (n : ℕ) :
    Integrable (ouRightEig D_Y mu n)
      (ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure mu 0 (Real.sqrt (2 * D_Y))) := by
  have hv_ne : Real.toNNReal (D_Y / mu) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr (div_pos hDY hmu)
  rw [ornsteinUhlenbeckStationaryMeasure_eq_gaussianReal hDY.le mu,
    gaussianReal_of_var_ne_zero 0 hv_ne,
    integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
  refine (integrable_ouLeftEig_mul_ouRightEig hDY hmu 0 n).congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ouLeftEig_zero_eq_gaussianPDFReal hDY hmu y, toReal_gaussianPDF, mul_comm]

/-- Exact stationary expectation of the `n`-th OU right eigenfunction:
`∫ y, u_n^{(Y)}(y) dπ_OU = δ_{n, 0}`. -/
theorem integral_ouRightEig_stationary {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu) (n : ℕ) :
    ∫ y : ℝ, ouRightEig D_Y mu n y
        ∂(ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure mu 0 (Real.sqrt (2 * D_Y))) =
      if n = 0 then 1 else 0 := by
  have hv_ne : Real.toNNReal (D_Y / mu) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr (div_pos hDY hmu)
  rw [ornsteinUhlenbeckStationaryMeasure_eq_gaussianReal hDY.le mu,
    integral_gaussianReal_eq_integral_smul hv_ne]
  have heq : (fun y ↦ gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y • ouRightEig D_Y mu n y) =
      fun y ↦ ouLeftEig D_Y mu 0 y * ouRightEig D_Y mu n y := funext fun y ↦ by
    rw [smul_eq_mul, ouLeftEig_zero_eq_gaussianPDFReal hDY hmu y]
  rw [heq, integral_ouLeftEig_mul_ouRightEig hDY hmu 0 n]
  by_cases hn : n = 0 <;> simp [hn, eq_comm]

end OUEigensystem

/-! ### 2. Hermite Growth Estimates, Mode Decay, and Series Summability -/

section Bounds

private lemma hermite_sq_div_factorial_le (n : ℕ) (z : ℝ) :
    Polynomial.aeval z (Polynomial.hermite n) ^ 2 / (n.factorial : ℝ) ≤
      ((n : ℝ) + 2) ^ 2 * Real.exp (z ^ 2 / 2) := by
  set w : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1w : 1 - w = 1 / ((n : ℝ) + 2) := by dsimp [w]; ring
  have hw_ge_half : (1 / 2 : ℝ) ≤ w := by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [w]; linarith
  have hw_pos : 0 < w := by linarith
  have hw_lt_one : w < 1 := by dsimp [w]; linarith [one_div_pos.mpr hn2_pos]
  have hsum := Real.hasSum_hermite_bilinear (by rwa [abs_of_pos hw_pos] : |w| < 1) z z
  have hle_sum := le_hasSum hsum n fun k _ ↦ by
    rw [mul_assoc]
    exact mul_nonneg (div_nonneg (pow_nonneg hw_pos.le k) (Nat.cast_nonneg _)) (mul_self_nonneg _)
  have h1w2_ge : 1 / ((n : ℝ) + 2) ≤ 1 - w ^ 2 := by
    rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring, h1w]; nlinarith [one_div_pos.mpr hn2_pos]
  have h1w2_pos : 0 < 1 - w ^ 2 := lt_of_lt_of_le (one_div_pos.mpr hn2_pos) h1w2_ge
  have hexp_arg : -((w ^ 2 * (z ^ 2 + z ^ 2) - 2 * w * z * z) / (2 * (1 - w ^ 2))) ≤ z ^ 2 / 2 := by
    have hident : -((w ^ 2 * (z ^ 2 + z ^ 2) - 2 * w * z * z) / (2 * (1 - w ^ 2))) =
        (w / (1 + w)) * z ^ 2 := by
      have : 1 + w ≠ 0 := by linarith
      field_simp [h1w2_pos.ne', this]; ring
    rw [hident]
    have hfrac : w / (1 + w) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    nlinarith [sq_nonneg z]
  have hsqrt_inv : 1 / Real.sqrt (1 - w ^ 2) ≤ Real.sqrt ((n : ℝ) + 2) := by
    have hsq := Real.sqrt_le_sqrt h1w2_ge
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at hsq
    calc 1 / Real.sqrt (1 - w ^ 2) ≤ 1 / (1 / Real.sqrt ((n : ℝ) + 2)) :=
          one_div_le_one_div_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr hn2_pos)) hsq
      _ = Real.sqrt ((n : ℝ) + 2) := one_div_one_div _
  have hwn_ge : 2 / ((n : ℝ) + 2) ≤ w ^ n := by
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / ((n : ℝ) + 2))) n
    have h1 : 1 + (n : ℝ) * (-(1 / ((n : ℝ) + 2))) = 2 / ((n : ℝ) + 2) := by
      field_simp [hn2_pos.ne']; ring
    have h2 : (1 + -(1 / ((n : ℝ) + 2))) ^ n = w ^ n := by dsimp [w]; ring
    linarith
  have hprod_le : (w ^ n) * (Polynomial.aeval z (Polynomial.hermite n) ^ 2 / (n.factorial : ℝ)) ≤
      Real.sqrt ((n : ℝ) + 2) * Real.exp (z ^ 2 / 2) := by
    calc _ = w ^ n / (n.factorial : ℝ) * Polynomial.aeval z (Polynomial.hermite n) *
              Polynomial.aeval z (Polynomial.hermite n) := by ring
      _ ≤ 1 / Real.sqrt (1 - w ^ 2) *
            Real.exp (-((w ^ 2 * (z ^ 2 + z ^ 2) - 2 * w * z * z) / (2 * (1 - w ^ 2)))) := hle_sum
      _ ≤ Real.sqrt ((n : ℝ) + 2) * Real.exp (z ^ 2 / 2) :=
          mul_le_mul hsqrt_inv (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le
            (Real.sqrt_nonneg _)
  have hsq_le : Real.sqrt ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
    nlinarith [Real.sq_sqrt hn2_pos.le, Real.sqrt_nonneg ((n : ℝ) + 2),
      Nat.cast_nonneg (α := ℝ) n]
  calc Polynomial.aeval z (Polynomial.hermite n) ^ 2 / (n.factorial : ℝ)
      ≤ Real.sqrt ((n : ℝ) + 2) * Real.exp (z ^ 2 / 2) / w ^ n :=
        (le_div_iff₀' (pow_pos hw_pos n)).mpr hprod_le
    _ ≤ Real.sqrt ((n : ℝ) + 2) * Real.exp (z ^ 2 / 2) / (2 / ((n : ℝ) + 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hwn_ge
    _ = ((n : ℝ) + 2) / 2 * Real.sqrt ((n : ℝ) + 2) * Real.exp (z ^ 2 / 2) := by
        field_simp [hn2_pos.ne']
    _ ≤ ((n : ℝ) + 2) ^ 2 * Real.exp (z ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith [hsq_le, Real.sqrt_nonneg ((n : ℝ) + 2)])
          (Real.exp_pos _).le

/-- Polynomial-in-`n` pointwise upper bound on normalized probabilist Hermite polynomials
`|H_n(z)| / √(n!) ≤ (n + 2) exp(z² / 4)` derived from Mehler's bilinear formula. -/
theorem abs_hermite_div_sqrt_factorial_le (n : ℕ) (z : ℝ) :
    |Polynomial.aeval z (Polynomial.hermite n)| / Real.sqrt (n.factorial : ℝ) ≤
      ((n : ℝ) + 2) * Real.exp (z ^ 2 / 4) := by
  have h := Real.sqrt_le_sqrt (hermite_sq_div_factorial_le n z)
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)] at h
  refine h.trans_eq ?_
  congr 1
  rw [show z ^ 2 / 2 = z ^ 2 / 4 + z ^ 2 / 4 by ring, Real.exp_add,
    Real.sqrt_mul_self (Real.exp_pos _).le]

private lemma abs_hermite_mul_hermite_div_factorial_le (n : ℕ) (z₁ z₂ : ℝ) :
    |Polynomial.aeval z₁ (Polynomial.hermite n) * Polynomial.aeval z₂ (Polynomial.hermite n)| /
        (n.factorial : ℝ) ≤
      ((n : ℝ) + 2) ^ 2 * Real.exp ((z₁ ^ 2 + z₂ ^ 2) / 4) := by
  have hmul := mul_le_mul (abs_hermite_div_sqrt_factorial_le n z₁)
    (abs_hermite_div_sqrt_factorial_le n z₂) (by positivity) (by positivity)
  calc _ = (|Polynomial.aeval z₁ (Polynomial.hermite n)| / Real.sqrt (n.factorial : ℝ)) *
          (|Polynomial.aeval z₂ (Polynomial.hermite n)| / Real.sqrt (n.factorial : ℝ)) := by
          rw [abs_mul, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ ≤ _ := hmul
    _ = ((n : ℝ) + 2) ^ 2 * Real.exp ((z₁ ^ 2 + z₂ ^ 2) / 4) := by
        rw [show ((n : ℝ) + 2) * Real.exp (z₁ ^ 2 / 4) * (((n : ℝ) + 2) * Real.exp (z₂ ^ 2 / 4)) =
            ((n : ℝ) + 2) ^ 2 * (Real.exp (z₁ ^ 2 / 4) * Real.exp (z₂ ^ 2 / 4)) by ring,
          ← Real.exp_add, show z₁ ^ 2 / 4 + z₂ ^ 2 / 4 = (z₁ ^ 2 + z₂ ^ 2) / 4 by ring]

private lemma integral_abs_hermite_mul_gaussian_le (n : ℕ) :
    ∫ z : ℝ, |Polynomial.aeval z (Polynomial.hermite n)| * Real.exp (-(z ^ 2 / 2)) ≤
      Real.sqrt (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) := by
  set b : ℝ := Real.sqrt (n.factorial : ℝ)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hb_sq : b ^ 2 = (n.factorial : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hint_abs : Integrable (fun z : ℝ ↦
      |Polynomial.aeval z (Polynomial.hermite n)| * Real.exp (-(z ^ 2 / 2))) :=
    (TauCeti.integrable_aeval_mul_gaussian (Polynomial.hermite n)).abs.congr
      (Eventually.of_forall fun z ↦ by dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)])
  have hint_sq : Integrable (fun z : ℝ ↦
      Polynomial.aeval z (Polynomial.hermite n) * Polynomial.aeval z (Polynomial.hermite n) *
        Real.exp (-(z ^ 2 / 2))) := by
    simpa [map_mul] using
      TauCeti.integrable_aeval_mul_gaussian (Polynomial.hermite n * Polynomial.hermite n)
  have hint_g : Integrable (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2))) := by
    simpa using TauCeti.integrable_aeval_mul_gaussian 1
  have hmono := integral_mono hint_abs
    ((hint_sq.add (hint_g.const_mul (n.factorial : ℝ))).div_const (2 * b)) (fun z ↦ by
      have ha2 : |Polynomial.aeval z (Polynomial.hermite n)| ^ 2 =
          Polynomial.aeval z (Polynomial.hermite n) *
            Polynomial.aeval z (Polynomial.hermite n) := by rw [sq_abs, sq]
      have hdiv : |Polynomial.aeval z (Polynomial.hermite n)| ≤
          (Polynomial.aeval z (Polynomial.hermite n) * Polynomial.aeval z (Polynomial.hermite n) +
            (n.factorial : ℝ)) / (2 * b) := (le_div_iff₀' (by positivity)).mpr (by
        nlinarith [sq_nonneg (|Polynomial.aeval z (Polynomial.hermite n)| - b), hb_sq, ha2])
      simpa [add_mul, mul_assoc, div_mul_eq_mul_div, add_div] using
        mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-(z ^ 2 / 2))).le)
  have hg_int : ∫ z : ℝ, Real.exp (-(z ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
    simpa using TauCeti.integral_hermite_mul_hermite_mul_gaussian 0 0
  simp only [Pi.add_apply] at hmono
  rw [integral_div, integral_add hint_sq (hint_g.const_mul _), integral_const_mul,
    TauCeti.integral_hermite_mul_hermite_mul_gaussian n n, hg_int] at hmono
  simp only [↓reduceIte] at hmono
  refine hmono.trans_eq ?_
  rw [show (n.factorial : ℝ) = b ^ 2 from hb_sq.symm]; field_simp [hb_pos.ne']; ring

private lemma integral_abs_ouLeftEig_le {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu) (n : ℕ) :
    ∫ y : ℝ, |ouLeftEig D_Y mu n y| ≤ (Real.sqrt (n.factorial : ℝ))⁻¹ := by
  set ℓ : ℝ := ouLengthScale D_Y mu
  have hℓ_pos : 0 < ℓ := ouLengthScale_pos hDY hmu
  set s : ℝ := Real.sqrt (n.factorial : ℝ)
  have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hs_sq : (n.factorial : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  set C : ℝ := ((n.factorial : ℝ) * ℓ * Real.sqrt (2 * Real.pi))⁻¹
  have hC_pos : 0 < C := inv_pos.mpr (by positivity [Nat.factorial_pos n, Real.pi_pos])
  have heq : (fun y : ℝ ↦ |ouLeftEig D_Y mu n y|) =
      fun y ↦ C * (|Polynomial.aeval (y / ℓ) (Polynomial.hermite n)| *
        Real.exp (-((y / ℓ) ^ 2 / 2))) := funext fun y ↦ by
    rw [ouLeftEig_apply, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity [Nat.factorial_pos n, Real.pi_pos] :
        0 < (n.factorial : ℝ) * ℓ * Real.sqrt (2 * Real.pi)), div_pow,
      show y ^ 2 / ℓ ^ 2 / 2 = y ^ 2 / (2 * ℓ ^ 2) by ring]
    dsimp [C, ℓ]; ring
  rw [heq, integral_const_mul,
    Measure.integral_comp_div (fun z : ℝ ↦ |Polynomial.aeval z (Polynomial.hermite n)| *
      Real.exp (-(z ^ 2 / 2))) ℓ,
    abs_of_pos hℓ_pos, smul_eq_mul]
  calc C * (ℓ * ∫ z : ℝ, |Polynomial.aeval z (Polynomial.hermite n)| * Real.exp (-(z ^ 2 / 2)))
      ≤ C * (ℓ * (s * Real.sqrt (2 * Real.pi))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (integral_abs_hermite_mul_gaussian_le n) hℓ_pos.le) hC_pos.le
    _ = s⁻¹ := by
        have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        dsimp [C]; rw [hs_sq]; field_simp [hs_ne, hℓ_pos.ne', hpi]

/-- Stationary $L^1$ bound on the `n`-th OU right eigenfunction:
`∫ y, |u_n^{(Y)}(y)| dπ_OU ≤ √(n!)`. -/
theorem integral_abs_ouRightEig_stationary_le {D_Y mu : ℝ} (hDY : 0 < D_Y) (hmu : 0 < mu)
    (n : ℕ) :
    ∫ y : ℝ, |ouRightEig D_Y mu n y|
        ∂(ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure mu 0 (Real.sqrt (2 * D_Y))) ≤
      Real.sqrt (n.factorial : ℝ) := by
  have hv_ne : Real.toNNReal (D_Y / mu) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr (div_pos hDY hmu)
  set ℓ : ℝ := ouLengthScale D_Y mu
  have hℓ_pos : 0 < ℓ := ouLengthScale_pos hDY hmu
  set s : ℝ := Real.sqrt (n.factorial : ℝ)
  have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hs_sq : (n.factorial : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  rw [ornsteinUhlenbeckStationaryMeasure_eq_gaussianReal hDY.le mu,
    integral_gaussianReal_eq_integral_smul hv_ne]
  have heq : (fun y ↦ gaussianPDFReal 0 (Real.toNNReal (D_Y / mu)) y • |ouRightEig D_Y mu n y|) =
      fun y ↦ (n.factorial : ℝ) * |ouLeftEig D_Y mu n y| := funext fun y ↦ by
    rw [smul_eq_mul, ← ouLeftEig_zero_eq_gaussianPDFReal hDY hmu y, ouLeftEig_apply,
      ouLeftEig_apply, ouRightEig_apply, Polynomial.hermite_zero, Polynomial.aeval_C, map_one,
      Nat.factorial_zero, Nat.cast_one, one_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity [Nat.factorial_pos n, Real.pi_pos] :
        0 < (n.factorial : ℝ) * ℓ * Real.sqrt (2 * Real.pi))]
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    dsimp [ℓ]; field_simp [hfac_ne, hℓ_pos.ne', hpi_ne]
  rw [heq, integral_const_mul]
  calc (n.factorial : ℝ) * ∫ y : ℝ, |ouLeftEig D_Y mu n y|
      ≤ (n.factorial : ℝ) * s⁻¹ :=
        mul_le_mul_of_nonneg_left (integral_abs_ouLeftEig_le hDY hmu n) (Nat.cast_nonneg _)
    _ = s := by rw [hs_sq]; field_simp [hs_ne]

/-- Exact sharp exponential upper bound on `decoupledDirichletMode` valid for all `λ ≥ 0` and
all `x ∈ [-L / 2, L / 2]`. -/
theorem decoupledDirichletMode_le_exp {D L lam : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hlam : 0 ≤ lam) (s : SplitSide) {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2)) :
    decoupledDirichletMode D L lam s x ≤
      Real.exp (-Real.sqrt (lam / D) * (L / 2 - s.sign * x)) := by
  rcases hlam.eq_or_lt with rfl | hpos
  · simp only [zero_div, Real.sqrt_zero, neg_zero, zero_mul, Real.exp_zero]
    exact (decoupledDirichletMode_mem_Icc hD hL 0 s hx).2
  · set a : ℝ := Real.sqrt (lam / D)
    have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hpos hD)
    set δ : ℝ := L / 2 - s.sign * x
    have hδ : 0 ≤ δ := by
      dsimp [δ]; cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;>
        linarith [hx.1, hx.2]
    rw [decoupledDirichletMode_of_pos hpos, show L / 2 + s.sign * x = L - δ by dsimp [δ]; ring,
      div_le_iff₀ (Real.sinh_pos_iff.mpr (mul_pos ha hL)), Real.sinh_eq, Real.sinh_eq, neg_mul]
    have h1 : Real.exp (-(a * δ)) * Real.exp (a * L) = Real.exp (a * (L - δ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(a * δ)) * Real.exp (-(a * L)) ≤ Real.exp (-(a * (L - δ))) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [mul_nonneg ha.le hδ]
    linarith

/-- Summability of `((n : ℝ) + 2) ^ 2 * exp(-c √n)` for every `c > 0`. -/
theorem summable_sq_add_two_mul_exp_neg_mul_sqrt {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 2) ^ 2 * Real.exp (-c * Real.sqrt (n : ℝ))) := by
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun n : ℕ ↦ (9 * (Nat.factorial 8 : ℝ) / c ^ 8) *
      (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 2))).mul_left _
  refine hp.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
  set m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hexp_ge := Real.pow_div_factorial_le_exp (c * Real.sqrt (m : ℝ)) (by positivity) 8
  rw [mul_pow, show (Real.sqrt (m : ℝ)) ^ 8 = ((Real.sqrt (m : ℝ)) ^ 2) ^ 4 by ring,
    Real.sq_sqrt hm_pos.le] at hexp_ge
  have hexp_neg_le : Real.exp (-c * Real.sqrt (m : ℝ)) ≤
      (Nat.factorial 8 : ℝ) / (c ^ 8 * (m : ℝ) ^ 4) := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    calc 1 / Real.exp (c * Real.sqrt (m : ℝ))
        ≤ 1 / (c ^ 8 * (m : ℝ) ^ 4 / (Nat.factorial 8 : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hexp_ge
      _ = (Nat.factorial 8 : ℝ) / (c ^ 8 * (m : ℝ) ^ 4) := one_div_div _ _
  calc ((m : ℝ) + 2) ^ 2 * Real.exp (-c * Real.sqrt (m : ℝ))
      ≤ (9 * (m : ℝ) ^ 2) * ((Nat.factorial 8 : ℝ) / (c ^ 8 * (m : ℝ) ^ 4)) :=
        mul_le_mul (by nlinarith) hexp_neg_le (Real.exp_pos _).le (by positivity)
    _ = (9 * (Nat.factorial 8 : ℝ) / c ^ 8) * ((m : ℝ) ^ 2)⁻¹ := by
        field_simp [hc.ne', hm_pos.ne']

/-- Pointwise stretched-exponential majorant for the `n`-th term of the OU spectral series
`ouJointSplit` on `[-L / 2, L / 2]`. -/
theorem abs_ouTerm_le {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L) (hDY : 0 < D_Y)
    (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2))
    (y : ℝ) (n : ℕ) :
    |ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
        decoupledDirichletMode D L (ouEigval mu n) s x| ≤
      (Real.exp ((y ^ 2 - y_exit ^ 2) / (4 * ouLengthScale D_Y mu ^ 2)) /
          (ouLengthScale D_Y mu * Real.sqrt (2 * Real.pi))) *
        (((n : ℝ) + 2) ^ 2 *
          Real.exp (-(Real.sqrt (mu / D) * (L / 2 - s.sign * x)) * Real.sqrt (n : ℝ))) := by
  set ℓ : ℝ := ouLengthScale D_Y mu
  have hℓ_pos : 0 < ℓ := ouLengthScale_pos hDY hmu
  have hmode_nn : 0 ≤ decoupledDirichletMode D L (ouEigval mu n) s x :=
    (decoupledDirichletMode_mem_Icc hD hL (ouEigval mu n) s hx).1
  have hmode_le : decoupledDirichletMode D L (ouEigval mu n) s x ≤
      Real.exp (-(Real.sqrt (mu / D) * (L / 2 - s.sign * x)) * Real.sqrt (n : ℝ)) := by
    refine (decoupledDirichletMode_le_exp hD hL (ouEigval_nonneg hmu.le n) s hx).trans_eq ?_
    congr 1; rw [ouEigval_apply, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]; ring
  have hprod : |ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y| =
      (|Polynomial.aeval (y_exit / ℓ) (Polynomial.hermite n) *
          Polynomial.aeval (y / ℓ) (Polynomial.hermite n)| / (n.factorial : ℝ)) *
        (Real.exp (-(y_exit ^ 2 / (2 * ℓ ^ 2))) / (ℓ * Real.sqrt (2 * Real.pi))) := by
    rw [ouLeftEig_apply, ouRightEig_apply, abs_mul, abs_mul, abs_div,
      abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity [Nat.factorial_pos n, Real.pi_pos] :
        0 < (n.factorial : ℝ) * ℓ * Real.sqrt (2 * Real.pi)), abs_mul]
    dsimp [ℓ]; ring
  have hherm := abs_hermite_mul_hermite_div_factorial_le n (y_exit / ℓ) (y / ℓ)
  rw [abs_mul, abs_of_nonneg hmode_nn, hprod]
  calc _ ≤ (((n : ℝ) + 2) ^ 2 * Real.exp (((y_exit / ℓ) ^ 2 + (y / ℓ) ^ 2) / 4)) *
          (Real.exp (-(y_exit ^ 2 / (2 * ℓ ^ 2))) / (ℓ * Real.sqrt (2 * Real.pi))) *
          Real.exp (-(Real.sqrt (mu / D) * (L / 2 - s.sign * x)) * Real.sqrt (n : ℝ)) := by
        gcongr
    _ = _ := by
        have hexp : Real.exp (((y_exit / ℓ) ^ 2 + (y / ℓ) ^ 2) / 4) *
            Real.exp (-(y_exit ^ 2 / (2 * ℓ ^ 2))) =
            Real.exp ((y ^ 2 - y_exit ^ 2) / (4 * ℓ ^ 2)) := by
          rw [← Real.exp_add]; congr 1; field_simp [hℓ_pos.ne']; ring
        rw [← hexp]; ring

end Bounds

/-! ### 3. Exact OU Joint and Conditional Splitting Probability Densities -/

section JointAndConditionalSplit

/-- Exact joint splitting probability density `\Pi(x_{\mathrm{exit}}, y_{\mathrm{exit}} | x, y)`
for a free Brownian particle on `(-L / 2, L / 2)` with a decoupled hidden OU internal state and
fully permeable boundaries (`\label{eq:no_coupl_pi}`, `main.tex:342--347`). -/
def ouJointSplit (D L D_Y mu : ℝ) (s : SplitSide) (y_exit x y : ℝ) : ℝ :=
  spectralDirichletJointSplit D L (ouEigval mu) (ouLeftEig D_Y mu) (ouRightEig D_Y mu)
    s y_exit x y

lemma ouJointSplit_def (D L D_Y mu : ℝ) :
    ouJointSplit D L D_Y mu =
      spectralDirichletJointSplit D L (ouEigval mu) (ouLeftEig D_Y mu) (ouRightEig D_Y mu) := by
  rfl

@[simp, grind =]
lemma ouJointSplit_apply (D L D_Y mu : ℝ) (s : SplitSide) (y_exit x y : ℝ) :
    ouJointSplit D L D_Y mu s y_exit x y =
      ∑' n : ℕ, ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
        decoupledDirichletMode D L (ouEigval mu n) s x := by rfl

/-- Spatial reflection symmetry between right-exit and left-exit joint splitting densities. -/
theorem ouJointSplit_right_eq_left_neg (D L D_Y mu y_exit x y : ℝ) :
    ouJointSplit D L D_Y mu .right y_exit x y = ouJointSplit D L D_Y mu .left y_exit (-x) y := by
  simp only [ouJointSplit_apply, decoupledDirichletMode_apply, SplitSide.sign_right,
    SplitSide.sign_left]
  congr 1; ext n; congr 1; split_ifs <;> ring_nf

/-- Absolute summability of the spectral series `\eqref{eq:no_coupl_pi}` on `(-L / 2, L / 2)`. -/
theorem summable_norm_ouJointSplit_terms {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hDY : 0 < D_Y) (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-L / 2) (L / 2)) (y : ℝ) :
    Summable (fun n : ℕ ↦ ‖ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
      decoupledDirichletMode D L (ouEigval mu n) s x‖) := by
  have hδ : 0 < L / 2 - s.sign * x := by
    cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hx.1, hx.2]
  refine ((summable_sq_add_two_mul_exp_neg_mul_sqrt
      (mul_pos (Real.sqrt_pos.mpr (div_pos hmu hD)) hδ)).mul_left
    (Real.exp ((y ^ 2 - y_exit ^ 2) / (4 * ouLengthScale D_Y mu ^ 2)) /
      (ouLengthScale D_Y mu * Real.sqrt (2 * Real.pi)))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [Real.norm_eq_abs]; exact abs_ouTerm_le hD hL hDY hmu s y_exit ⟨hx.1.le, hx.2.le⟩ y n)

/-- Summability of the OU spectral series `\eqref{eq:no_coupl_pi}` on `(-L / 2, L / 2)`. -/
theorem summable_ouJointSplit_terms {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hDY : 0 < D_Y) (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-L / 2) (L / 2)) (y : ℝ) :
    Summable (fun n : ℕ ↦ ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
      decoupledDirichletMode D L (ouEigval mu n) s x) :=
  (summable_norm_ouJointSplit_terms hD hL hDY hmu s y_exit hx y).of_norm

/-- Exact Eq. `\eqref{eq:no_coupl_pi}` (`main.tex:344--346`) for left exit `x_exit = -L / 2`,
with the `n = 0` mode evaluated continuously as `(L / 2 - x) / L` (`main.tex:254`). -/
theorem ouJointSplit_left_eq {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L) (hDY : 0 < D_Y)
    (hmu : 0 < mu) (y_exit : ℝ) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2)) (y : ℝ) :
    ouJointSplit D L D_Y mu .left y_exit x y =
      (Real.exp (-(y_exit ^ 2 / (2 * ouLengthScale D_Y mu ^ 2))) /
          (Real.sqrt (2 * Real.pi) * ouLengthScale D_Y mu)) *
        ((L / 2 - x) / L +
          ∑' n : ℕ, Polynomial.aeval (y / ouLengthScale D_Y mu) (Polynomial.hermite (n + 1)) *
            Polynomial.aeval (y_exit / ouLengthScale D_Y mu) (Polynomial.hermite (n + 1)) /
            (((n + 1).factorial : ℝ) *
              Real.sinh (Real.sqrt (ouEigval mu (n + 1) / D) * L)) *
            Real.sinh (Real.sqrt (ouEigval mu (n + 1) / D) * (L / 2 - x))) := by
  have hsum := summable_ouJointSplit_terms hD hL hDY hmu .left y_exit hx y
  rw [ouJointSplit_apply, hsum.tsum_eq_zero_add]
  set pref : ℝ := Real.exp (-(y_exit ^ 2 / (2 * ouLengthScale D_Y mu ^ 2))) /
    (Real.sqrt (2 * Real.pi) * ouLengthScale D_Y mu)
  have h0 : ouLeftEig D_Y mu 0 y_exit * ouRightEig D_Y mu 0 y *
      decoupledDirichletMode D L (ouEigval mu 0) .left x = pref * ((L / 2 - x) / L) := by
    rw [ouEigval_zero, decoupledDirichletMode_zero, ouRightEig_zero, ouLeftEig_apply,
      Polynomial.hermite_zero, Polynomial.aeval_C, map_one, Nat.factorial_zero, Nat.cast_one,
      SplitSide.sign_left]
    dsimp [pref]; ring
  have hsucc : ∀ n : ℕ, ouLeftEig D_Y mu (n + 1) y_exit * ouRightEig D_Y mu (n + 1) y *
      decoupledDirichletMode D L (ouEigval mu (n + 1)) .left x =
      pref * (Polynomial.aeval (y / ouLengthScale D_Y mu) (Polynomial.hermite (n + 1)) *
        Polynomial.aeval (y_exit / ouLengthScale D_Y mu) (Polynomial.hermite (n + 1)) /
        (((n + 1).factorial : ℝ) * Real.sinh (Real.sqrt (ouEigval mu (n + 1) / D) * L)) *
        Real.sinh (Real.sqrt (ouEigval mu (n + 1) / D) * (L / 2 - x))) := fun n ↦ by
    rw [ouLeftEig_apply, ouRightEig_apply,
      decoupledDirichletMode_of_pos (ouEigval_pos hmu (Nat.succ_pos n)), SplitSide.sign_left,
      show L / 2 + -1 * x = L / 2 - x by ring]
    dsimp [pref]; ring
  rw [h0]; simp_rw [hsucc, tsum_mul_left]; ring

/-- Marginalization over `y_exit ∈ ℝ` (`main.tex:281, 348`): integrating `ouJointSplit` over all
exit hidden states recovers the exact Brownian splitting probability `(L / 2 + s.sign * x) / L`. -/
theorem marginalSplit_ouJointSplit {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L) (hDY : 0 < D_Y)
    (hmu : 0 < mu) (s : SplitSide) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2)) (y : ℝ) :
    marginalSplit volume (ouJointSplit D L D_Y mu) s x y = (L / 2 + s.sign * x) / L := by
  rw [marginalSplit_apply]
  have hδ : 0 < L / 2 - s.sign * x := by
    cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hx.1, hx.2]
  have hc : 0 < Real.sqrt (mu / D) * (L / 2 - s.sign * x) :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hmu hD)) hδ
  have hF_int : ∀ n : ℕ, Integrable (fun y_exit ↦
      ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
        decoupledDirichletMode D L (ouEigval mu n) s x) := fun n ↦ by
    simpa only [mul_assoc] using
      (integrable_ouLeftEig hDY hmu n).mul_const
        (ouRightEig D_Y mu n y * decoupledDirichletMode D L (ouEigval mu n) s x)
  have hF_sum : Summable (fun n : ℕ ↦ ∫ y_exit : ℝ,
      ‖ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
        decoupledDirichletMode D L (ouEigval mu n) s x‖) := by
    refine ((summable_sq_add_two_mul_exp_neg_mul_sqrt hc).mul_left
      (Real.exp ((y / ouLengthScale D_Y mu) ^ 2 / 4))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hmode_nn : 0 ≤ decoupledDirichletMode D L (ouEigval mu n) s x :=
      (decoupledDirichletMode_mem_Icc hD hL (ouEigval mu n) s ⟨hx.1.le, hx.2.le⟩).1
    have hmode_le : decoupledDirichletMode D L (ouEigval mu n) s x ≤
        Real.exp (-(Real.sqrt (mu / D) * (L / 2 - s.sign * x)) * Real.sqrt (n : ℝ)) := by
      refine (decoupledDirichletMode_le_exp hD hL (ouEigval_nonneg hmu.le n) s
        ⟨hx.1.le, hx.2.le⟩).trans_eq ?_
      congr 1; rw [ouEigval_apply, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]; ring
    rw [show (fun y_exit ↦ ‖ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
          decoupledDirichletMode D L (ouEigval mu n) s x‖) =
        fun y_exit ↦ (|ouRightEig D_Y mu n y| *
          decoupledDirichletMode D L (ouEigval mu n) s x) * |ouLeftEig D_Y mu n y_exit| from
        funext fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hmode_nn]; ring,
      integral_const_mul]
    have hlin_le_sq : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc |ouRightEig D_Y mu n y| * decoupledDirichletMode D L (ouEigval mu n) s x *
            ∫ y_exit : ℝ, |ouLeftEig D_Y mu n y_exit|
        ≤ (|ouRightEig D_Y mu n y| * decoupledDirichletMode D L (ouEigval mu n) s x) *
            (Real.sqrt (n.factorial : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (integral_abs_ouLeftEig_le hDY hmu n)
            (mul_nonneg (abs_nonneg _) hmode_nn)
      _ = (|Polynomial.aeval (y / ouLengthScale D_Y mu) (Polynomial.hermite n)| /
            Real.sqrt (n.factorial : ℝ)) * decoupledDirichletMode D L (ouEigval mu n) s x := by
          rw [ouRightEig_apply, div_eq_mul_inv]; ring
      _ ≤ (((n : ℝ) + 2) * Real.exp ((y / ouLengthScale D_Y mu) ^ 2 / 4)) *
            Real.exp (-(Real.sqrt (mu / D) * (L / 2 - s.sign * x)) * Real.sqrt (n : ℝ)) :=
          mul_le_mul (abs_hermite_div_sqrt_factorial_le n (y / ouLengthScale D_Y mu)) hmode_le
            hmode_nn (by positivity)
      _ = Real.exp ((y / ouLengthScale D_Y mu) ^ 2 / 4) *
            (((n : ℝ) + 2) *
              Real.exp (-(Real.sqrt (mu / D) * (L / 2 - s.sign * x)) * Real.sqrt (n : ℝ))) := by
          ring
      _ ≤ _ := by gcongr
  simp_rw [ouJointSplit_apply]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ n : ℕ, ∫ y_exit : ℝ, ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
      decoupledDirichletMode D L (ouEigval mu n) s x =
      if n = 0 then (L / 2 + s.sign * x) / L else 0 := fun n ↦ by
    rw [show (fun y_exit ↦ ouLeftEig D_Y mu n y_exit * ouRightEig D_Y mu n y *
          decoupledDirichletMode D L (ouEigval mu n) s x) =
        fun y_exit ↦ ouLeftEig D_Y mu n y_exit *
          (ouRightEig D_Y mu n y * decoupledDirichletMode D L (ouEigval mu n) s x) from
        funext fun _ ↦ by ring,
      integral_mul_const, integral_ouLeftEig hDY hmu n]
    cases n <;> simp
  simp_rw [hterm]; rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp

/-- Pointwise conditional splitting probability density `\Pi(y_{\mathrm{exit}} | x_{\mathrm{exit}};
x, y)` for the decoupled Brownian--OU system (`main.tex:348`, Eq. `\eqref{eq:cond_split_def1}`). -/
def ouCondSplitPointwise (D L D_Y mu : ℝ) (s : SplitSide) (y_exit x y : ℝ) : ℝ :=
  condSplitPointwise volume (ouJointSplit D L D_Y mu) s y_exit x y

lemma ouCondSplitPointwise_def (D L D_Y mu : ℝ) :
    ouCondSplitPointwise D L D_Y mu = condSplitPointwise volume (ouJointSplit D L D_Y mu) := by rfl

@[simp, grind =]
lemma ouCondSplitPointwise_apply (D L D_Y mu : ℝ) (s : SplitSide) (y_exit x y : ℝ) :
    ouCondSplitPointwise D L D_Y mu s y_exit x y =
      condSplitPointwise volume (ouJointSplit D L D_Y mu) s y_exit x y := by rfl

/-- Closed ratio form of `ouCondSplitPointwise` on `(-L / 2, L / 2)` (`main.tex:348`). -/
theorem ouCondSplitPointwise_eq {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L) (hDY : 0 < D_Y)
    (hmu : 0 < mu) (s : SplitSide) (y_exit : ℝ) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2))
    (y : ℝ) :
    ouCondSplitPointwise D L D_Y mu s y_exit x y =
      ouJointSplit D L D_Y mu s y_exit x y / ((L / 2 + s.sign * x) / L) := by
  rw [ouCondSplitPointwise_apply, condSplitPointwise_apply,
    marginalSplit_ouJointSplit hD hL hDY hmu s hx y]

/-- Normalization of `ouCondSplitPointwise` in `y_exit ∈ ℝ` on `(-L / 2, L / 2)`. -/
theorem integral_ouCondSplitPointwise_eq_one {D L D_Y mu : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hDY : 0 < D_Y) (hmu : 0 < mu) (s : SplitSide) {x : ℝ} (hx : x ∈ Ioo (-L / 2) (L / 2))
    (y : ℝ) :
    ∫ y_exit : ℝ, ouCondSplitPointwise D L D_Y mu s y_exit x y = 1 := by
  have hnum : 0 < L / 2 + s.sign * x := by
    cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;> linarith [hx.1, hx.2]
  exact integral_condSplitPointwise_eq_one (by
    rw [marginalSplit_ouJointSplit hD hL hDY hmu s hx y]; exact (div_pos hnum hL).ne')

end JointAndConditionalSplit


end Papers.arxiv_2508_07386

end
