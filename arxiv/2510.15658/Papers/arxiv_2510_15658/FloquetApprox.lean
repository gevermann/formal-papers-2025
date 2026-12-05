module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfried Segnou, Riccardo Muolo, Marie
   Dorchain, Hiroya Nakao, Timoteo Carletti, "Synchronization of nonlinearly coupled
   Stuart-Landau oscillators on networks", arXiv:2510.15658 (v1),
   https://arxiv.org/abs/2510.15658, DOI: https://doi.org/10.1098/rspa.2025.0907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2510_15658.Model

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Jacobi–Anger Expansions and Semi-Analytical Floquet Approximations (`b = 0`)

This module formalizes Section 4 of Segnou et al. (`arXiv:2510.15658v1`), deriving the four
real trigonometric Jacobi–Anger Bessel-function series, transforming the non-autonomous `2 × 2`
linearized system at `b = 0` into polar coordinates `(r, φ)`, expanding `cos(2φ)` and `sin(2φ)`
along the Fourier ansatz `φ(t) = -k Ω t / 2 + A_k + 2 |B_k| cos(Ω t + arg B_k)`, and deriving
the `k = 0` and `k = 1` harmonic-balance equations and period-averaged radial growth exponents
`Σ_0(Λ)` and `Σ_1(Λ)`.

## Main declarations

* `Papers.«arxiv-2510.15658».hasSum_cos_mul_cos`, `hasSum_sin_mul_cos`, `hasSum_cos_mul_sin`,
  `hasSum_sin_mul_sin`, `errata_jacobiAnger_sin_sin_counterexample`: the four real Jacobi–Anger
  expansions in terms of `Real.besselJ` (`\eqref{eq:JAexp}`), with the sign/function repair in
  `sin(z sin θ)`.
* `Papers.«arxiv-2510.15658».modeJacobianBZero`, `modeJacobian_b_zero_eq_ofReal`,
  `hasDerivAt_polar_system`: polar-coordinate reduction of the `b = 0` linearized ODE
  (`\eqref{eq:STLinearmodelGraph1matB}`–`\eqref{eq:timeevolrphi}`).
* `Papers.«arxiv-2510.15658».phaseAnsatz`, `hasDerivAt_phaseAnsatz`,
  `hasSum_cos_two_mul_phaseAnsatz`, `hasSum_sin_two_mul_phaseAnsatz`: Fourier Bessel expansion
  of `cos(2φ)` and `sin(2φ)` for arbitrary `k : ℕ` (`\eqref{eq:thetaanss}`–`\eqref{eq:sin2phi}`).
* `Papers.«arxiv-2510.15658».HarmonicBalanceZero`, `harmonicBalanceZero_iff_fourier_modes`,
  `approxFloquetZero`, `radial_period_average_k0`: `k = 0` harmonic-balance system
  (`\eqref{eq:k0finalB}`) and period-averaged growth rate `Σ_0(Λ)` (`\eqref{eq:k0stabr}`).
* `Papers.«arxiv-2510.15658».HarmonicBalanceOne`, `harmonicBalanceOne_iff_fourier_modes`,
  `approxFloquetOne`, `radial_period_average_k1`: `k = 1` harmonic-balance system
  (`\eqref{eq:k1final}`) and period-averaged growth rate `Σ_1(Λ)` (`\eqref{eq:k1stabr}`).

## Source correspondence

- Source preprint: `CarlettiEtAl.tex` (`arXiv:2510.15658v1`).
- `\label{sec:approxFloquet}`, `\eqref{eq:JAexp}`:
  `hasSum_cos_mul_cos`, `hasSum_sin_mul_cos`, `hasSum_cos_mul_sin`, `hasSum_sin_mul_sin`.
- Polar reduction (`\eqref{eq:STLinearmodelGraph1matB}`, `\eqref{eq:ai}`, `\eqref{eq:polcoordB}`,
  `\eqref{eq:dotrdotthetaB}`, `\eqref{eq:aib0a1B}`, `\eqref{eq:timeevolrphi}`):
  `modeJacobianBZero`, `modeJacobian_b_zero_eq_ofReal`, `hasDerivAt_polar_system`.
- Ansatz & Fourier expansions (`\eqref{eq:thetaanss}`, `\eqref{eq:derthetaanss}`,
  `\eqref{eq:cos2phi}`, `\eqref{eq:sin2phi}`):
  `phaseAnsatz`, `hasDerivAt_phaseAnsatz`, `hasSum_cos_two_mul_phaseAnsatz`,
  `hasSum_sin_two_mul_phaseAnsatz`.
- `k = 0` and `k = 1` harmonic balance & Floquet approximations (`\eqref{eq:avecossin}`,
  `\eqref{eq:avcosk0B}`, `\eqref{eq:k0finalB}`, `\eqref{eq:k0stabr}`, `\eqref{eq:k1final}`,
  `\eqref{eq:k1stabr}`):
  `HarmonicBalanceZero`, `harmonicBalanceZero_iff_fourier_modes`, `approxFloquetZero`,
  `radial_period_average_k0`, `HarmonicBalanceOne`, `harmonicBalanceOne_iff_fourier_modes`,
  `approxFloquetOne`, `radial_period_average_k1`.
-/

@[expose] public section

open Complex Matrix BigOperators Filter MeasureTheory
open scoped Real Topology

namespace Papers.arxiv_2510_15658

/-! ### Real Trigonometric Jacobi–Anger Expansions (`\eqref{eq:JAexp}`) -/

section JacobiAnger

private lemma hasSum_jacobiAnger_re (z θ : ℝ) :
    HasSum (fun n : ℤ ↦ Real.besselJ n z * Real.cos ((n : ℝ) * θ))
      (Real.cos (z * Real.sin θ)) := by
  have hc := Complex.hasSum_re (Complex.hasSum_jacobiAnger (z : ℂ) θ)
  have hterm : (fun n : ℤ ↦
      (Complex.besselJ (n : ℂ) (z : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).re) =
      fun n : ℤ ↦ Real.besselJ n z * Real.cos ((n : ℝ) * θ) := by
    ext n
    rw [← Real.ofReal_besselJ_intCast,
      show Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hrhs : (Complex.exp (Complex.I * (z : ℂ) * (Real.sin θ : ℂ))).re =
      Real.cos (z * Real.sin θ) := by
    rw [show Complex.I * (z : ℂ) * (Real.sin θ : ℂ) = ((z * Real.sin θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rwa [hterm, hrhs] at hc

private lemma hasSum_jacobiAnger_im (z θ : ℝ) :
    HasSum (fun n : ℤ ↦ Real.besselJ n z * Real.sin ((n : ℝ) * θ))
      (Real.sin (z * Real.sin θ)) := by
  have hc := Complex.hasSum_im (Complex.hasSum_jacobiAnger (z : ℂ) θ)
  have hterm : (fun n : ℤ ↦
      (Complex.besselJ (n : ℂ) (z : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).im) =
      fun n : ℤ ↦ Real.besselJ n z * Real.sin ((n : ℝ) * θ) := by
    ext n
    rw [← Real.ofReal_besselJ_intCast,
      show Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hrhs : (Complex.exp (Complex.I * (z : ℂ) * (Real.sin θ : ℂ))).im =
      Real.sin (z * Real.sin θ) := by
    rw [show Complex.I * (z : ℂ) * (Real.sin θ : ℂ) = ((z * Real.sin θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im]
  rwa [hterm, hrhs] at hc

private lemma hasSum_int_pair {f : ℤ → ℝ} {L : ℝ} (hf : HasSum f L) :
    HasSum (fun n : ℕ ↦ f (n + 1 : ℤ) + f (-(n + 1 : ℤ))) (L - f 0) := by
  have h1 : HasSum (fun n : ℕ ↦ f (n : ℤ) + f (-(n : ℤ)))
      ((L - f 0) + ∑ i ∈ Finset.range 1, (f (i : ℤ) + f (-(i : ℤ)))) := by
    simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero]
    convert hf.nat_add_neg using 1
    ring
  have hshift := (hasSum_nat_add_iff (f := fun n : ℕ ↦ f (n : ℤ) + f (-(n : ℤ))) 1).mpr h1
  convert hshift using 1
  ext n
  push_cast
  ring_nf

private lemma hasSum_nat_even_odd {g : ℕ → ℝ} {M : ℝ} (hg : HasSum g M) :
    HasSum (fun m : ℕ ↦ g (2 * m) + g (2 * m + 1)) M := by
  have he := (hg.summable.comp_injective fun a b (h : 2 * a = 2 * b) ↦ by omega).hasSum
  have ho := (hg.summable.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega).hasSum
  have hsum : (∑' k, g (2 * k)) + (∑' k, g (2 * k + 1)) = M := (he.even_add_odd ho).unique hg
  have h := he.add ho
  simp only [Function.comp_apply] at h
  rwa [hsum] at h

/-- **Jacobi–Anger expansion for `cos(z sin θ)` (`\eqref{eq:JAexp}`, line 541)**:
`cos(z sin θ) = J_0(z) + 2 ∑_{n ≥ 1} J_{2n}(z) cos(2n θ)`. -/
theorem hasSum_cos_mul_sin (z θ : ℝ) :
    HasSum (fun n : ℕ ↦
        2 * Real.besselJ (2 * (n + 1) : ℤ) z * Real.cos ((2 * (n + 1) : ℤ) * θ))
      (Real.cos (z * Real.sin θ) - Real.besselJ 0 z) := by
  have hp := hasSum_int_pair (hasSum_jacobiAnger_re z θ)
  have hp' : HasSum (fun n : ℕ ↦
      (1 + (-1 : ℝ) ^ (n + 1 : ℤ)) * Real.besselJ (n + 1 : ℤ) z *
        Real.cos (((n + 1 : ℤ) : ℝ) * θ))
      (Real.cos (z * Real.sin θ) - Real.besselJ 0 z) := by
    convert hp using 1
    · ext n
      have hneg : -(n + 1 : ℤ) = -((n : ℤ) + 1) := rfl
      rw [hneg, Real.besselJ_neg_int ((n : ℤ) + 1) z]
      push_cast
      rw [neg_mul, Real.cos_neg]
      ring
    · simp
  have heo := hasSum_nat_even_odd hp'
  convert heo using 1
  ext m
  have hexp1 : ((2 * m : ℕ) : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
  have hexp2 : ((2 * m + 1 : ℕ) : ℤ) + 1 = ((2 * m + 2 : ℕ) : ℤ) := by push_cast; ring
  have harg2 : ((2 * m + 2 : ℕ) : ℤ) = 2 * ((m : ℤ) + 1) := by push_cast; ring
  have hodd_pow : (-1 : ℝ) ^ ((2 * m + 1 : ℕ) : ℤ) = -1 := by
    rw [zpow_natCast]
    exact Odd.neg_one_pow ⟨m, rfl⟩
  have heven_pow : (-1 : ℝ) ^ ((2 * m + 2 : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]
    exact Even.neg_one_pow ⟨m + 1, by ring⟩
  rw [hexp1, hexp2, hodd_pow, heven_pow, harg2]
  push_cast
  ring

/-- **Jacobi–Anger expansion for `sin(z sin θ)` (`\eqref{eq:JAexp}`, line 542, repaired)**:
`sin(z sin θ) = 2 ∑_{n ≥ 1} J_{2n - 1}(z) sin[(2n - 1) θ]`. -/
theorem hasSum_sin_mul_sin (z θ : ℝ) :
    HasSum (fun n : ℕ ↦
        2 * Real.besselJ (2 * n + 1 : ℤ) z * Real.sin ((2 * n + 1 : ℤ) * θ))
      (Real.sin (z * Real.sin θ)) := by
  have hp := hasSum_int_pair (hasSum_jacobiAnger_im z θ)
  have hp' : HasSum (fun n : ℕ ↦
      (1 - (-1 : ℝ) ^ (n + 1 : ℤ)) * Real.besselJ (n + 1 : ℤ) z *
        Real.sin (((n + 1 : ℤ) : ℝ) * θ))
      (Real.sin (z * Real.sin θ)) := by
    convert hp using 1
    · ext n
      have hneg : -(n + 1 : ℤ) = -((n : ℤ) + 1) := rfl
      rw [hneg, Real.besselJ_neg_int ((n : ℤ) + 1) z]
      push_cast
      rw [neg_mul, Real.sin_neg]
      ring
    · simp
  have heo := hasSum_nat_even_odd hp'
  convert heo using 1
  ext m
  have hexp1 : ((2 * m : ℕ) : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
  have hexp2 : ((2 * m + 1 : ℕ) : ℤ) + 1 = ((2 * m + 2 : ℕ) : ℤ) := by push_cast; ring
  have harg1 : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
  have hodd_pow : (-1 : ℝ) ^ ((2 * m + 1 : ℕ) : ℤ) = -1 := by
    rw [zpow_natCast]
    exact Odd.neg_one_pow ⟨m, rfl⟩
  have heven_pow : (-1 : ℝ) ^ ((2 * m + 2 : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]
    exact Even.neg_one_pow ⟨m + 1, by ring⟩
  rw [hexp1, hexp2, hodd_pow, heven_pow, harg1]
  push_cast
  ring

/-- Counterexample showing the misprint in `\eqref{eq:JAexp}` line 542: at `z = π / 2` and
`θ = π / 2`, `sin(z sin θ) = 1`, whereas every term `2 (-1)^{n+1} J_{2n+1}(z) cos[(2n+1) θ]` in
line 542 equals `0`. -/
theorem errata_jacobiAnger_sin_sin_counterexample :
    let z := Real.pi / 2
    let θ := Real.pi / 2
    Real.sin (z * Real.sin θ) = 1 ∧
      ∀ n : ℕ, 2 * (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * n + 1 : ℤ) z *
        Real.cos ((2 * n + 1 : ℤ) * θ) = 0 := by
  intro z θ
  refine ⟨by simp [z, θ], fun n ↦ ?_⟩
  have hcos : Real.cos ((2 * n + 1 : ℤ) * (Real.pi / 2)) = 0 := by
    have harg : (((2 * n + 1 : ℤ) : ℝ) * (Real.pi / 2)) =
        (n : ℝ) * Real.pi + Real.pi / 2 := by
      push_cast
      ring
    rw [harg, Real.cos_add_pi_div_two]
    simp [Real.sin_nat_mul_pi]
  dsimp only [θ]
  rw [hcos, mul_zero]

/-- **Jacobi–Anger expansion for `cos(z cos θ)` (`\eqref{eq:JAexp}`, line 539)**:
`cos(z cos θ) = J_0(z) + 2 ∑_{n ≥ 1} (-1)^n J_{2n}(z) cos(2n θ)`. -/
theorem hasSum_cos_mul_cos (z θ : ℝ) :
    HasSum (fun n : ℕ ↦
        2 * (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) : ℤ) z *
          Real.cos ((2 * (n + 1) : ℤ) * θ))
      (Real.cos (z * Real.cos θ) - Real.besselJ 0 z) := by
  have hs := hasSum_cos_mul_sin z (θ + Real.pi / 2)
  rw [Real.sin_add_pi_div_two] at hs
  convert hs using 1
  ext n
  have harg : ((2 * (n + 1) : ℤ) : ℝ) * (θ + Real.pi / 2) =
      ((2 * (n + 1) : ℤ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [harg, Real.cos_add_nat_mul_pi]
  ring

/-- **Jacobi–Anger expansion for `sin(z cos θ)` (`\eqref{eq:JAexp}`, line 540)**:
`sin(z cos θ) = -2 ∑_{n ≥ 1} (-1)^n J_{2n - 1}(z) cos[(2n - 1) θ]`. -/
theorem hasSum_sin_mul_cos (z θ : ℝ) :
    HasSum (fun n : ℕ ↦
        -2 * (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * n + 1 : ℤ) z *
          Real.cos ((2 * n + 1 : ℤ) * θ))
      (Real.sin (z * Real.cos θ)) := by
  have hs := hasSum_sin_mul_sin z (θ + Real.pi / 2)
  rw [Real.sin_add_pi_div_two] at hs
  convert hs using 1
  ext n
  have harg : ((2 * n + 1 : ℤ) : ℝ) * (θ + Real.pi / 2) =
      (((2 * n + 1 : ℤ) : ℝ) * θ + (n : ℝ) * Real.pi) + Real.pi / 2 := by
    push_cast
    ring
  rw [harg, Real.sin_add_pi_div_two, Real.cos_add_nat_mul_pi]
  have hpow : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by ring
  rw [hpow]
  ring

end JacobiAnger

/-! ### Polar-Coordinate ODE Reduction at `b = 0` (`\eqref{eq:ai}`–`\eqref{eq:timeevolrphi}`) -/

section PolarReduction

/-- Real `2 × 2` coefficient matrix `[a₁₁(t), a₁₂(t); a₂₁(t), a₂₂(t)]` for `b = 0` and real
Laplacian eigenvalue `Λ` (`\eqref{eq:ai}`). -/
noncomputable def modeJacobianBZero (σ β μ : ℂ) (a Λ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Ω := (a - 1) * lcFrequency σ β
  let κ := a * lcAmplitude σ β ^ (a - 1) * Λ * ‖μ‖
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => -2 * σ.re + κ * Real.cos (Ω * t + Complex.arg μ)
    | 0, 1 => -κ * Real.sin (Ω * t + Complex.arg μ)
    | 1, 0 => -2 * β.im * (σ.re / β.re) + κ * Real.sin (Ω * t + Complex.arg μ)
    | 1, 1 => κ * Real.cos (Ω * t + Complex.arg μ)

/-- Entrywise evaluation of `modeJacobianBZero`. -/
@[simp, grind =]
theorem modeJacobianBZero_apply (σ β μ : ℂ) (a Λ t : ℝ) (i j : Fin 2) :
    modeJacobianBZero σ β μ a Λ t i j =
      let Ω := (a - 1) * lcFrequency σ β
      let κ := a * lcAmplitude σ β ^ (a - 1) * Λ * ‖μ‖
      match i, j with
      | 0, 0 => -2 * σ.re + κ * Real.cos (Ω * t + Complex.arg μ)
      | 0, 1 => -κ * Real.sin (Ω * t + Complex.arg μ)
      | 1, 0 => -2 * β.im * (σ.re / β.re) + κ * Real.sin (Ω * t + Complex.arg μ)
      | 1, 1 => κ * Real.cos (Ω * t + Complex.arg μ) := rfl

private lemma couplingCoeff1_b_zero (μ : ℂ) (a ω t : ℝ) :
    couplingCoeff1 μ a 0 ω t = ‖μ‖ * Real.cos ((a - 1) * ω * t + Complex.arg μ) := by
  have h1 : μ.re = ‖μ‖ * Real.cos (Complex.arg μ) := (Complex.norm_mul_cos_arg μ).symm
  have h2 : μ.im = ‖μ‖ * Real.sin (Complex.arg μ) := (Complex.norm_mul_sin_arg μ).symm
  simp only [couplingCoeff1_def, sub_zero, h1, h2, Real.cos_add]
  ring

private lemma couplingCoeff2_b_zero (μ : ℂ) (a ω t : ℝ) :
    couplingCoeff2 μ a 0 ω t = ‖μ‖ * Real.sin ((a - 1) * ω * t + Complex.arg μ) := by
  have h1 : μ.re = ‖μ‖ * Real.cos (Complex.arg μ) := (Complex.norm_mul_cos_arg μ).symm
  have h2 : μ.im = ‖μ‖ * Real.sin (Complex.arg μ) := (Complex.norm_mul_sin_arg μ).symm
  simp only [couplingCoeff2_def, sub_zero, h1, h2, Real.sin_add]
  ring

/-- For `b = 0` and real `Λ`, `modeJacobian` coincides with the real matrix
`modeJacobianBZero` (`\eqref{eq:ai}`). -/
theorem modeJacobian_b_zero_eq_ofReal (σ β μ : ℂ) (a Λ t : ℝ) :
    modeJacobian σ β μ a 0 (Λ : ℂ) t =
      (modeJacobianBZero σ β μ a Λ t).map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [modeJacobian_apply, modeJacobianBZero_apply, couplingCoeff1_b_zero,
      couplingCoeff2_b_zero] <;>
    ring

/-- **Polar-coordinate ODE reduction (`\eqref{eq:dotrdotthetaB}`, `\eqref{eq:timeevolrphi}`)**:
if `(r(t) cos φ(t), r(t) sin φ(t))` with `r(t) > 0` solves
`d/dt [x, y] = modeJacobianBZero [x, y]`, then `r'/r` and `φ'` satisfy `\eqref{eq:timeevolrphi}`.
-/
theorem hasDerivAt_polar_system (σ β μ : ℂ) (a Λ t r' φ' : ℝ) {r φ : ℝ → ℝ}
    (hr_pos : 0 < r t) (hr : HasDerivAt r r' t) (hφ : HasDerivAt φ φ' t)
    (hode : HasDerivAt (fun s : ℝ ↦ ![r s * Real.cos (φ s), r s * Real.sin (φ s)])
      (modeJacobianBZero σ β μ a Λ t *ᵥ ![r t * Real.cos (φ t), r t * Real.sin (φ t)]) t) :
    let Ω := (a - 1) * lcFrequency σ β
    let κ := a * lcAmplitude σ β ^ (a - 1) * Λ * ‖μ‖
    r' / r t = -σ.re - σ.re * Real.cos (2 * φ t) -
        β.im * (σ.re / β.re) * Real.sin (2 * φ t) + κ * Real.cos (Ω * t + Complex.arg μ) ∧
      φ' = -β.im * (σ.re / β.re) - β.im * (σ.re / β.re) * Real.cos (2 * φ t) +
        σ.re * Real.sin (2 * φ t) + κ * Real.sin (Ω * t + Complex.arg μ) := by
  intro Ω κ
  have hx1 : HasDerivAt (fun s ↦ r s * Real.cos (φ s))
      (r' * Real.cos (φ t) + r t * (-Real.sin (φ t) * φ')) t :=
    hr.mul ((Real.hasDerivAt_cos (φ t)).comp t hφ)
  have hy1 : HasDerivAt (fun s ↦ r s * Real.sin (φ s))
      (r' * Real.sin (φ t) + r t * (Real.cos (φ t) * φ')) t :=
    hr.mul ((Real.hasDerivAt_sin (φ t)).comp t hφ)
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have hx2 := p0.hasFDerivAt.comp_hasDerivAt t hode
  have hy2 := p1.hasFDerivAt.comp_hasDerivAt t hode
  have heqx := hx1.unique hx2
  have heqy := hy1.unique hy2
  simp only [p0, p1, ContinuousLinearMap.proj_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    modeJacobianBZero_apply] at heqx heqy
  have hsc : Real.sin (φ t) ^ 2 + Real.cos (φ t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ t)
  have hcos2 : Real.cos (2 * φ t) = 2 * Real.cos (φ t) ^ 2 - 1 := Real.cos_two_mul (φ t)
  have hsin2 : Real.sin (2 * φ t) = 2 * Real.sin (φ t) * Real.cos (φ t) := Real.sin_two_mul (φ t)
  have hcomb1 : r' = r t * (-σ.re - σ.re * Real.cos (2 * φ t) -
      β.im * (σ.re / β.re) * Real.sin (2 * φ t) + κ * Real.cos (Ω * t + Complex.arg μ)) := by
    linear_combination
      Real.cos (φ t) * heqx + Real.sin (φ t) * heqy +
      (-r' + r t * κ * Real.cos (Ω * t + Complex.arg μ)) * hsc +
      (r t * σ.re) * hcos2 + (r t * β.im * (σ.re / β.re)) * hsin2
  have hcomb2 : r t * φ' = r t * (-β.im * (σ.re / β.re) -
      β.im * (σ.re / β.re) * Real.cos (2 * φ t) +
      σ.re * Real.sin (2 * φ t) + κ * Real.sin (Ω * t + Complex.arg μ)) := by
    linear_combination
      (-Real.sin (φ t)) * heqx + Real.cos (φ t) * heqy +
      (-r t * φ' + r t * κ * Real.sin (Ω * t + Complex.arg μ)) * hsc +
      (r t * β.im * (σ.re / β.re)) * hcos2 - (r t * σ.re) * hsin2
  refine ⟨?_, ?_⟩
  · rw [hcomb1, mul_div_cancel_left₀ _ hr_pos.ne']
  · exact mul_left_cancel₀ hr_pos.ne' hcomb2

end PolarReduction

/-! ### Fourier Ansatz and Series Expansions of `cos(2φ)` and `sin(2φ)` -/

section AnsatzExpansion

/-- Single-harmonic phase ansatz `φ_k(t) = -k Ω t / 2 + A_k + 2 |B_k| cos(Ω t + arg B_k)`
(`\eqref{eq:thetaanss}`). -/
noncomputable def phaseAnsatz (Ω : ℝ) (k : ℕ) (A_k : ℝ) (B_k : ℂ) (t : ℝ) : ℝ :=
  -(k : ℝ) * (Ω * t / 2) + A_k + 2 * ‖B_k‖ * Real.cos (Ω * t + Complex.arg B_k)

/-- Time derivative of `phaseAnsatz` (`\eqref{eq:derthetaanss}`). -/
theorem hasDerivAt_phaseAnsatz (Ω : ℝ) (k : ℕ) (A_k : ℝ) (B_k : ℂ) (t : ℝ) :
    HasDerivAt (phaseAnsatz Ω k A_k B_k)
      (-(k : ℝ) * (Ω / 2) - 2 * Ω * ‖B_k‖ * Real.sin (Ω * t + Complex.arg B_k)) t := by
  have hlin1 : HasDerivAt (fun s : ℝ ↦ -(k : ℝ) * (Ω * s / 2) + A_k)
      (-(k : ℝ) * (Ω / 2)) t := by
    have h1 := ((hasDerivAt_id t).const_mul (-(k : ℝ) * (Ω / 2))).add_const A_k
    convert h1 using 1
    · ext s; simp only [id_eq]; ring
    · ring
  have hlin2 : HasDerivAt (fun s : ℝ ↦ Ω * s + Complex.arg B_k) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).add_const (Complex.arg B_k)
  have hcos :=
    ((Real.hasDerivAt_cos (Ω * t + Complex.arg B_k)).comp t hlin2).const_mul (2 * ‖B_k‖)
  convert hlin1.add hcos using 1
  · ext s; dsimp [phaseAnsatz, Function.comp_def]
  · ring

/-- `n`-th term (`n ≥ 1`) in the Fourier–Bessel expansion of `cos(2 φ_k(t))`
(`\eqref{eq:cos2phi}`). -/
noncomputable def cosTwoPhaseTerm (Ω : ℝ) (k : ℕ) (A_k : ℝ) (B_k : ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  let z := 4 * ‖B_k‖
  let m := n + 1
  (-1 : ℝ) ^ m * Real.besselJ (2 * m : ℤ) z *
    (Real.cos ((2 * (m : ℝ) - k) * Ω * t + 2 * A_k + 2 * (m : ℝ) * Complex.arg B_k) +
      Real.cos ((2 * (m : ℝ) + k) * Ω * t - 2 * A_k + 2 * (m : ℝ) * Complex.arg B_k)) +
  (-1 : ℝ) ^ m * Real.besselJ (2 * m - 1 : ℤ) z *
    (Real.sin ((2 * (m : ℝ) - 1 - k) * Ω * t + 2 * A_k + (2 * (m : ℝ) - 1) * Complex.arg B_k) -
      Real.sin ((2 * (m : ℝ) - 1 + k) * Ω * t - 2 * A_k + (2 * (m : ℝ) - 1) * Complex.arg B_k))

/-- `n`-th term (`n ≥ 1`) in the Fourier–Bessel expansion of `sin(2 φ_k(t))`
(`\eqref{eq:sin2phi}`). -/
noncomputable def sinTwoPhaseTerm (Ω : ℝ) (k : ℕ) (A_k : ℝ) (B_k : ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  let z := 4 * ‖B_k‖
  let m := n + 1
  (-1 : ℝ) ^ m * Real.besselJ (2 * m : ℤ) z *
    (Real.sin ((2 * (m : ℝ) - k) * Ω * t + 2 * A_k + 2 * (m : ℝ) * Complex.arg B_k) -
      Real.sin ((2 * (m : ℝ) + k) * Ω * t - 2 * A_k + 2 * (m : ℝ) * Complex.arg B_k)) -
  (-1 : ℝ) ^ m * Real.besselJ (2 * m - 1 : ℤ) z *
    (Real.cos ((2 * (m : ℝ) - 1 - k) * Ω * t + 2 * A_k + (2 * (m : ℝ) - 1) * Complex.arg B_k) +
      Real.cos ((2 * (m : ℝ) - 1 + k) * Ω * t - 2 * A_k + (2 * (m : ℝ) - 1) * Complex.arg B_k))

/-- **Fourier–Bessel series of `cos(2 φ_k(t))` (`\eqref{eq:cos2phi}`)**:
`cos(2 φ_k(t)) = J_0(4|B_k|) cos(-k Ω t + 2 A_k) + ∑_{n ≥ 0} cosTwoPhaseTerm(n, t)`. -/
theorem hasSum_cos_two_mul_phaseAnsatz (Ω : ℝ) (k : ℕ) (A_k : ℝ) (B_k : ℂ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ cosTwoPhaseTerm Ω k A_k B_k n t)
      (Real.cos (2 * phaseAnsatz Ω k A_k B_k t) -
        Real.besselJ 0 (4 * ‖B_k‖) * Real.cos (-(k : ℝ) * Ω * t + 2 * A_k)) := by
  let α := -(k : ℝ) * Ω * t + 2 * A_k
  let z := 4 * ‖B_k‖
  let ψ := Ω * t + Complex.arg B_k
  have h2φ : 2 * phaseAnsatz Ω k A_k B_k t = α + z * Real.cos ψ := by
    dsimp [phaseAnsatz, α, z, ψ]
    ring
  rw [h2φ, Real.cos_add]
  have hc1 := (hasSum_cos_mul_cos z ψ).mul_left (Real.cos α)
  have hs1 := (hasSum_sin_mul_cos z ψ).mul_left (Real.sin α)
  have hdiff := hc1.sub hs1
  convert hdiff using 1
  · ext n
    dsimp [cosTwoPhaseTerm]
    have hb_odd : Real.besselJ ((2 * (n + 1 : ℤ) - 1 : ℤ) : ℝ) (4 * ‖B_k‖) =
        Real.besselJ ((2 * (n : ℤ) + 1 : ℤ) : ℝ) z := by
      dsimp [z]; congr 2; ring
    rw [hb_odd]
    have hcos_id : 2 * Real.cos α * Real.cos (((2 * (n + 1) : ℤ) : ℝ) * ψ) =
        Real.cos ((2 * ((n + 1 : ℕ) : ℝ) - k) * Ω * t + 2 * A_k +
          2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k) +
        Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + k) * Ω * t - 2 * A_k +
          2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k) := by
      rw [Real.two_mul_cos_mul_cos, add_comm]
      congr 1
      · congr 1
        dsimp [α, ψ]
        simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Int.cast_ofNat, Int.cast_one]
        ring
      · rw [← Real.cos_neg]
        congr 1
        dsimp [α, ψ]
        simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Int.cast_ofNat, Int.cast_one]
        ring
    have hsin_id : 2 * Real.sin α * Real.cos (((2 * n + 1 : ℤ) : ℝ) * ψ) =
        Real.sin ((2 * ((n + 1 : ℕ) : ℝ) - 1 - k) * Ω * t + 2 * A_k +
          (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k) -
        Real.sin ((2 * ((n + 1 : ℕ) : ℝ) - 1 + k) * Ω * t - 2 * A_k +
          (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k) := by
      rw [Real.two_mul_sin_mul_cos, add_comm, sub_eq_add_neg]
      congr 1
      · congr 1
        dsimp [α, ψ]
        simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Int.cast_ofNat, Int.cast_one]
        ring
      · rw [← Real.sin_neg]
        congr 1
        dsimp [α, ψ]
        simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Int.cast_ofNat, Int.cast_one]
        ring
    calc (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) : ℤ) z *
            (Real.cos ((2 * ((n + 1 : ℕ) : ℝ) - k) * Ω * t + 2 * A_k +
              2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k) +
            Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + k) * Ω * t - 2 * A_k +
              2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k)) +
          (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * n + 1 : ℤ) z *
            (Real.sin ((2 * ((n + 1 : ℕ) : ℝ) - 1 - k) * Ω * t + 2 * A_k +
              (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k) -
            Real.sin ((2 * ((n + 1 : ℕ) : ℝ) - 1 + k) * Ω * t - 2 * A_k +
              (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k))
        = (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) : ℤ) z *
            (2 * Real.cos α * Real.cos (((2 * (n + 1) : ℤ) : ℝ) * ψ)) +
          (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * n + 1 : ℤ) z *
            (2 * Real.sin α * Real.cos (((2 * n + 1 : ℤ) : ℝ) * ψ)) := by
          rw [hcos_id, hsin_id]
      _ = _ := by ring
  · ring

/-- **Fourier–Bessel series of `sin(2 φ_k(t))` (`\eqref{eq:sin2phi}`)**:
`sin(2 φ_k(t)) = J_0(4|B_k|) sin(-k Ω t + 2 A_k) + ∑_{n ≥ 0} sinTwoPhaseTerm(n, t)`. -/
theorem hasSum_sin_two_mul_phaseAnsatz (Ω : ℝ) (k : ℕ) (A_k : ℝ) (B_k : ℂ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ sinTwoPhaseTerm Ω k A_k B_k n t)
      (Real.sin (2 * phaseAnsatz Ω k A_k B_k t) -
        Real.besselJ 0 (4 * ‖B_k‖) * Real.sin (-(k : ℝ) * Ω * t + 2 * A_k)) := by
  let α := -(k : ℝ) * Ω * t + 2 * A_k
  let z := 4 * ‖B_k‖
  let ψ := Ω * t + Complex.arg B_k
  have h2φ : 2 * phaseAnsatz Ω k A_k B_k t = α + z * Real.cos ψ := by
    dsimp [phaseAnsatz, α, z, ψ]
    ring
  rw [h2φ, Real.sin_add]
  have hc1 := (hasSum_cos_mul_cos z ψ).mul_left (Real.sin α)
  have hs1 := (hasSum_sin_mul_cos z ψ).mul_left (Real.cos α)
  have hadd := hc1.add hs1
  convert hadd using 1
  · ext n
    dsimp [sinTwoPhaseTerm]
    have hb_odd : Real.besselJ ((2 * (n + 1 : ℤ) - 1 : ℤ) : ℝ) (4 * ‖B_k‖) =
        Real.besselJ ((2 * (n : ℤ) + 1 : ℤ) : ℝ) z := by
      dsimp [z]; congr 2; ring
    rw [hb_odd]
    have hsin_id : 2 * Real.sin α * Real.cos (((2 * (n + 1) : ℤ) : ℝ) * ψ) =
        Real.sin ((2 * ((n + 1 : ℕ) : ℝ) - k) * Ω * t + 2 * A_k +
          2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k) -
        Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + k) * Ω * t - 2 * A_k +
          2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k) := by
      rw [Real.two_mul_sin_mul_cos, add_comm, sub_eq_add_neg]
      congr 1
      · congr 1
        dsimp [α, ψ]
        simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Int.cast_ofNat, Int.cast_one]
        ring
      · rw [← Real.sin_neg]
        congr 1
        dsimp [α, ψ]
        simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Int.cast_ofNat, Int.cast_one]
        ring
    have hcos_id : 2 * Real.cos α * Real.cos (((2 * n + 1 : ℤ) : ℝ) * ψ) =
        Real.cos ((2 * ((n + 1 : ℕ) : ℝ) - 1 - k) * Ω * t + 2 * A_k +
          (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k) +
        Real.cos ((2 * ((n + 1 : ℕ) : ℝ) - 1 + k) * Ω * t - 2 * A_k +
          (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k) := by
      rw [Real.two_mul_cos_mul_cos, add_comm]
      congr 1
      · congr 1
        dsimp [α, ψ]
        simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Int.cast_ofNat, Int.cast_one]
        ring
      · rw [← Real.cos_neg]
        congr 1
        dsimp [α, ψ]
        simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Int.cast_ofNat, Int.cast_one]
        ring
    calc (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) : ℤ) z *
            (Real.sin ((2 * ((n + 1 : ℕ) : ℝ) - k) * Ω * t + 2 * A_k +
              2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k) -
            Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + k) * Ω * t - 2 * A_k +
              2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k)) -
          (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * n + 1 : ℤ) z *
            (Real.cos ((2 * ((n + 1 : ℕ) : ℝ) - 1 - k) * Ω * t + 2 * A_k +
              (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k) +
            Real.cos ((2 * ((n + 1 : ℕ) : ℝ) - 1 + k) * Ω * t - 2 * A_k +
              (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k))
        = (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) : ℤ) z *
            (2 * Real.sin α * Real.cos (((2 * (n + 1) : ℤ) : ℝ) * ψ)) -
          (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * n + 1 : ℤ) z *
            (2 * Real.cos α * Real.cos (((2 * n + 1 : ℤ) : ℝ) * ψ)) := by
          rw [hsin_id, hcos_id]
      _ = _ := by ring
  · ring

end AnsatzExpansion

/-! ### `k = 0` and `k = 1` Harmonic Balance and Averaged Floquet Exponents -/

section HarmonicBalance

/-- `k = 0` harmonic-balance algebraic system (`\eqref{eq:k0finalB}`). -/
def HarmonicBalanceZero (σ β μ : ℂ) (a Λ A₀ : ℝ) (B₀ : ℂ) : Prop :=
  let Ω := (a - 1) * lcFrequency σ β;
  let κ := a * lcAmplitude σ β ^ (a - 1) * Λ * ‖μ‖;
  (β.im * (σ.re / β.re) =
      (-β.im * (σ.re / β.re) * Real.cos (2 * A₀) + σ.re * Real.sin (2 * A₀)) *
        Real.besselJ 0 (4 * ‖B₀‖) ∧
    -2 * ‖B₀‖ * Ω * Real.cos (Complex.arg B₀) =
      -2 * Real.besselJ 1 (4 * ‖B₀‖) *
        (β.im * (σ.re / β.re) * Real.sin (2 * A₀) * Real.sin (Complex.arg B₀) +
          σ.re * Real.cos (2 * A₀) * Real.sin (Complex.arg B₀)) +
        κ * Real.cos (Complex.arg μ) ∧
    -2 * ‖B₀‖ * Ω * Real.sin (Complex.arg B₀) =
      2 * Real.besselJ 1 (4 * ‖B₀‖) *
        (β.im * (σ.re / β.re) * Real.sin (2 * A₀) * Real.cos (Complex.arg B₀) +
          σ.re * Real.cos (2 * A₀) * Real.cos (Complex.arg B₀)) +
        κ * Real.sin (Complex.arg μ))

/-- `k = 0` semi-analytical Floquet growth-rate approximation `Σ_0(Λ)` (`\eqref{eq:k0stabr}`). -/
noncomputable def approxFloquetZero (σ β : ℂ) (A₀ : ℝ) (B₀ : ℂ) : ℝ :=
  -σ.re * (1 + Real.besselJ 0 (4 * ‖B₀‖) *
    (Real.cos (2 * A₀) + (β.im / β.re) * Real.sin (2 * A₀)))

/-- Equivalence between `HarmonicBalanceZero` and matching the `0`-th and `1`-st
(`sin(Ω t)` and `cos(Ω t)`) Fourier modes in `\eqref{eq:derthetaanss}` at `k = 0`. -/
theorem harmonicBalanceZero_iff_fourier_modes (σ β μ : ℂ) (a Λ A₀ : ℝ) (B₀ : ℂ) :
    HarmonicBalanceZero σ β μ a Λ A₀ B₀ ↔
      let Ω := (a - 1) * lcFrequency σ β;
      let κ := a * lcAmplitude σ β ^ (a - 1) * Λ * ‖μ‖;
      let c0 := Real.besselJ 0 (4 * ‖B₀‖) * Real.cos (2 * A₀);
      let s0 := Real.besselJ 0 (4 * ‖B₀‖) * Real.sin (2 * A₀);
      let c1_sin := -Real.besselJ 1 (4 * ‖B₀‖) *
        (Real.cos (2 * A₀ + Complex.arg B₀) - Real.cos (-2 * A₀ + Complex.arg B₀));
      let c1_cos := -Real.besselJ 1 (4 * ‖B₀‖) *
        (Real.sin (2 * A₀ + Complex.arg B₀) - Real.sin (-2 * A₀ + Complex.arg B₀));
      let s1_sin := Real.besselJ 1 (4 * ‖B₀‖) *
        (-Real.sin (2 * A₀ + Complex.arg B₀) - Real.sin (-2 * A₀ + Complex.arg B₀));
      let s1_cos := Real.besselJ 1 (4 * ‖B₀‖) *
        (Real.cos (2 * A₀ + Complex.arg B₀) + Real.cos (-2 * A₀ + Complex.arg B₀));
      (0 = -β.im * (σ.re / β.re) * (1 + c0) + σ.re * s0 ∧
      -2 * ‖B₀‖ * Ω * Real.cos (Complex.arg B₀) =
        -β.im * (σ.re / β.re) * c1_sin + σ.re * s1_sin + κ * Real.cos (Complex.arg μ) ∧
      -2 * ‖B₀‖ * Ω * Real.sin (Complex.arg B₀) =
        -β.im * (σ.re / β.re) * c1_cos + σ.re * s1_cos + κ * Real.sin (Complex.arg μ)) := by
  have htrig1 : Real.cos (2 * A₀ + Complex.arg B₀) - Real.cos (-2 * A₀ + Complex.arg B₀) =
      -2 * Real.sin (2 * A₀) * Real.sin (Complex.arg B₀) := by
    rw [Real.cos_add, Real.cos_add, neg_mul, Real.cos_neg, Real.sin_neg]; ring
  have htrig2 : -Real.sin (2 * A₀ + Complex.arg B₀) - Real.sin (-2 * A₀ + Complex.arg B₀) =
      -2 * Real.cos (2 * A₀) * Real.sin (Complex.arg B₀) := by
    rw [Real.sin_add, Real.sin_add, neg_mul, Real.cos_neg, Real.sin_neg]; ring
  have htrig3 : Real.sin (2 * A₀ + Complex.arg B₀) - Real.sin (-2 * A₀ + Complex.arg B₀) =
      2 * Real.sin (2 * A₀) * Real.cos (Complex.arg B₀) := by
    rw [Real.sin_add, Real.sin_add, neg_mul, Real.cos_neg, Real.sin_neg]; ring
  have htrig4 : Real.cos (2 * A₀ + Complex.arg B₀) + Real.cos (-2 * A₀ + Complex.arg B₀) =
      2 * Real.cos (2 * A₀) * Real.cos (Complex.arg B₀) := by
    rw [Real.cos_add, Real.cos_add, neg_mul, Real.cos_neg, Real.sin_neg]; ring
  dsimp only [HarmonicBalanceZero]
  rw [htrig1, htrig2, htrig3, htrig4]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- `k = 1` harmonic-balance algebraic system (`\eqref{eq:k1final}`, repaired). -/
def HarmonicBalanceOne (σ β μ : ℂ) (a Λ A₁ : ℝ) (B₁ : ℂ) : Prop :=
  let Ω := (a - 1) * lcFrequency σ β;
  let κ := a * lcAmplitude σ β ^ (a - 1) * Λ * ‖μ‖;
  (-(Ω / 2) = -β.im * (σ.re / β.re) +
      (β.im * (σ.re / β.re) * Real.sin (2 * A₁ + Complex.arg B₁) +
        σ.re * Real.cos (2 * A₁ + Complex.arg B₁)) * Real.besselJ 1 (4 * ‖B₁‖) ∧
    -2 * ‖B₁‖ * Ω * Real.cos (Complex.arg B₁) =
      -Real.besselJ 0 (4 * ‖B₁‖) *
        (β.im * (σ.re / β.re) * Real.sin (2 * A₁) + σ.re * Real.cos (2 * A₁)) -
      Real.besselJ 2 (4 * ‖B₁‖) *
        (β.im * (σ.re / β.re) * Real.sin (2 * A₁ + 2 * Complex.arg B₁) +
          σ.re * Real.cos (2 * A₁ + 2 * Complex.arg B₁)) +
      κ * Real.cos (Complex.arg μ) ∧
    -2 * ‖B₁‖ * Ω * Real.sin (Complex.arg B₁) =
      -Real.besselJ 0 (4 * ‖B₁‖) *
        (β.im * (σ.re / β.re) * Real.cos (2 * A₁) - σ.re * Real.sin (2 * A₁)) -
      Real.besselJ 2 (4 * ‖B₁‖) *
        (-β.im * (σ.re / β.re) * Real.cos (2 * A₁ + 2 * Complex.arg B₁) +
          σ.re * Real.sin (2 * A₁ + 2 * Complex.arg B₁)) +
      κ * Real.sin (Complex.arg μ))

/-- `k = 1` semi-analytical Floquet growth-rate approximation `Σ_1(Λ)` (`\eqref{eq:k1stabr}`). -/
noncomputable def approxFloquetOne (σ β : ℂ) (A₁ : ℝ) (B₁ : ℂ) : ℝ :=
  -σ.re * (1 - Real.besselJ 1 (4 * ‖B₁‖) *
    (Real.sin (2 * A₁ + Complex.arg B₁) - (β.im / β.re) * Real.cos (2 * A₁ + Complex.arg B₁)))

/-- Extraction of the `0`-th, `sin(Ω t)`, and `cos(Ω t)` Fourier modes from the leading (`J_0`
plus `n = 0`) terms of `hasSum_cos_two_mul_phaseAnsatz` at `k = 1`. -/
theorem cos_two_mul_phaseAnsatz_k1_low_harmonics (Ω A₁ : ℝ) (B₁ : ℂ) (t : ℝ) :
    let c0 := -Real.besselJ 1 (4 * ‖B₁‖) * Real.sin (2 * A₁ + Complex.arg B₁);
    let c1_sin := Real.besselJ 0 (4 * ‖B₁‖) * Real.sin (2 * A₁) +
      Real.besselJ 2 (4 * ‖B₁‖) * Real.sin (2 * A₁ + 2 * Complex.arg B₁);
    let c1_cos := Real.besselJ 0 (4 * ‖B₁‖) * Real.cos (2 * A₁) -
      Real.besselJ 2 (4 * ‖B₁‖) * Real.cos (2 * A₁ + 2 * Complex.arg B₁);
    Real.besselJ 0 (4 * ‖B₁‖) * Real.cos (-(1 : ℕ) * Ω * t + 2 * A₁) +
        cosTwoPhaseTerm Ω 1 A₁ B₁ 0 t =
      c0 + c1_sin * Real.sin (Ω * t) + c1_cos * Real.cos (Ω * t) -
        Real.besselJ 2 (4 * ‖B₁‖) * Real.cos (3 * Ω * t - 2 * A₁ + 2 * Complex.arg B₁) +
        Real.besselJ 1 (4 * ‖B₁‖) * Real.sin (2 * Ω * t - 2 * A₁ + Complex.arg B₁) := by
  dsimp [cosTwoPhaseTerm]
  have hj2 : Real.besselJ ((2 : ℤ) : ℝ) (4 * ‖B₁‖) = Real.besselJ 2 (4 * ‖B₁‖) := by norm_num
  have hj1 : Real.besselJ ((1 : ℤ) : ℝ) (4 * ‖B₁‖) = Real.besselJ 1 (4 * ‖B₁‖) := by norm_num
  have ha0 : -(1 : ℕ) * Ω * t + 2 * A₁ = 2 * A₁ - Ω * t := by push_cast; ring
  have ha1 : (2 * ((0 + 1 : ℕ) : ℝ) - (1 : ℕ)) * Ω * t + 2 * A₁ +
      2 * ((0 + 1 : ℕ) : ℝ) * Complex.arg B₁ = (2 * A₁ + 2 * Complex.arg B₁) + Ω * t := by
    push_cast; ring
  have ha2 : (2 * ((0 + 1 : ℕ) : ℝ) + (1 : ℕ)) * Ω * t - 2 * A₁ +
      2 * ((0 + 1 : ℕ) : ℝ) * Complex.arg B₁ = 3 * Ω * t - 2 * A₁ + 2 * Complex.arg B₁ := by
    push_cast; ring
  have ha3 : (2 * ((0 + 1 : ℕ) : ℝ) - 1 - (1 : ℕ)) * Ω * t + 2 * A₁ +
      (2 * ((0 + 1 : ℕ) : ℝ) - 1) * Complex.arg B₁ = 2 * A₁ + Complex.arg B₁ := by
    push_cast; ring
  have ha4 : (2 * ((0 + 1 : ℕ) : ℝ) - 1 + (1 : ℕ)) * Ω * t - 2 * A₁ +
      (2 * ((0 + 1 : ℕ) : ℝ) - 1) * Complex.arg B₁ = 2 * Ω * t - 2 * A₁ + Complex.arg B₁ := by
    push_cast; ring
  rw [hj2, hj1, ha0, ha1, ha2, ha3, ha4, Real.cos_sub, Real.cos_add]
  ring

/-- Extraction of the `0`-th, `sin(Ω t)`, and `cos(Ω t)` Fourier modes from the leading (`J_0`
plus `n = 0`) terms of `hasSum_sin_two_mul_phaseAnsatz` at `k = 1`. -/
theorem sin_two_mul_phaseAnsatz_k1_low_harmonics (Ω A₁ : ℝ) (B₁ : ℂ) (t : ℝ) :
    let s0 := Real.besselJ 1 (4 * ‖B₁‖) * Real.cos (2 * A₁ + Complex.arg B₁);
    let s1_sin := -Real.besselJ 0 (4 * ‖B₁‖) * Real.cos (2 * A₁) -
      Real.besselJ 2 (4 * ‖B₁‖) * Real.cos (2 * A₁ + 2 * Complex.arg B₁);
    let s1_cos := Real.besselJ 0 (4 * ‖B₁‖) * Real.sin (2 * A₁) -
      Real.besselJ 2 (4 * ‖B₁‖) * Real.sin (2 * A₁ + 2 * Complex.arg B₁);
    Real.besselJ 0 (4 * ‖B₁‖) * Real.sin (-(1 : ℕ) * Ω * t + 2 * A₁) +
        sinTwoPhaseTerm Ω 1 A₁ B₁ 0 t =
      s0 + s1_sin * Real.sin (Ω * t) + s1_cos * Real.cos (Ω * t) +
        Real.besselJ 2 (4 * ‖B₁‖) * Real.sin (3 * Ω * t - 2 * A₁ + 2 * Complex.arg B₁) +
        Real.besselJ 1 (4 * ‖B₁‖) * Real.cos (2 * Ω * t - 2 * A₁ + Complex.arg B₁) := by
  dsimp [sinTwoPhaseTerm]
  have hj2 : Real.besselJ ((2 : ℤ) : ℝ) (4 * ‖B₁‖) = Real.besselJ 2 (4 * ‖B₁‖) := by norm_num
  have hj1 : Real.besselJ ((1 : ℤ) : ℝ) (4 * ‖B₁‖) = Real.besselJ 1 (4 * ‖B₁‖) := by norm_num
  have ha0 : -(1 : ℕ) * Ω * t + 2 * A₁ = 2 * A₁ - Ω * t := by push_cast; ring
  have ha1 : (2 * ((0 + 1 : ℕ) : ℝ) - (1 : ℕ)) * Ω * t + 2 * A₁ +
      2 * ((0 + 1 : ℕ) : ℝ) * Complex.arg B₁ = (2 * A₁ + 2 * Complex.arg B₁) + Ω * t := by
    push_cast; ring
  have ha2 : (2 * ((0 + 1 : ℕ) : ℝ) + (1 : ℕ)) * Ω * t - 2 * A₁ +
      2 * ((0 + 1 : ℕ) : ℝ) * Complex.arg B₁ = 3 * Ω * t - 2 * A₁ + 2 * Complex.arg B₁ := by
    push_cast; ring
  have ha3 : (2 * ((0 + 1 : ℕ) : ℝ) - 1 - (1 : ℕ)) * Ω * t + 2 * A₁ +
      (2 * ((0 + 1 : ℕ) : ℝ) - 1) * Complex.arg B₁ = 2 * A₁ + Complex.arg B₁ := by
    push_cast; ring
  have ha4 : (2 * ((0 + 1 : ℕ) : ℝ) - 1 + (1 : ℕ)) * Ω * t - 2 * A₁ +
      (2 * ((0 + 1 : ℕ) : ℝ) - 1) * Complex.arg B₁ = 2 * Ω * t - 2 * A₁ + Complex.arg B₁ := by
    push_cast; ring
  rw [hj2, hj1, ha0, ha1, ha2, ha3, ha4, Real.sin_sub, Real.sin_add]
  ring

/-- Equivalence between `HarmonicBalanceOne` and matching the `0`-th and `1`-st
(`sin(Ω t)` and `cos(Ω t)`) Fourier modes in `\eqref{eq:derthetaanss}` at `k = 1`. -/
theorem harmonicBalanceOne_iff_fourier_modes (σ β μ : ℂ) (a Λ A₁ : ℝ) (B₁ : ℂ) :
    HarmonicBalanceOne σ β μ a Λ A₁ B₁ ↔
      let Ω := (a - 1) * lcFrequency σ β;
      let κ := a * lcAmplitude σ β ^ (a - 1) * Λ * ‖μ‖;
      let c0 := -Real.besselJ 1 (4 * ‖B₁‖) * Real.sin (2 * A₁ + Complex.arg B₁);
      let s0 := Real.besselJ 1 (4 * ‖B₁‖) * Real.cos (2 * A₁ + Complex.arg B₁);
      let c1_sin := Real.besselJ 0 (4 * ‖B₁‖) * Real.sin (2 * A₁) +
        Real.besselJ 2 (4 * ‖B₁‖) * Real.sin (2 * A₁ + 2 * Complex.arg B₁);
      let c1_cos := Real.besselJ 0 (4 * ‖B₁‖) * Real.cos (2 * A₁) -
        Real.besselJ 2 (4 * ‖B₁‖) * Real.cos (2 * A₁ + 2 * Complex.arg B₁);
      let s1_sin := -Real.besselJ 0 (4 * ‖B₁‖) * Real.cos (2 * A₁) -
        Real.besselJ 2 (4 * ‖B₁‖) * Real.cos (2 * A₁ + 2 * Complex.arg B₁);
      let s1_cos := Real.besselJ 0 (4 * ‖B₁‖) * Real.sin (2 * A₁) -
        Real.besselJ 2 (4 * ‖B₁‖) * Real.sin (2 * A₁ + 2 * Complex.arg B₁);
      (-(Ω / 2) = -β.im * (σ.re / β.re) * (1 + c0) + σ.re * s0 ∧
      -2 * ‖B₁‖ * Ω * Real.cos (Complex.arg B₁) =
        -β.im * (σ.re / β.re) * c1_sin + σ.re * s1_sin + κ * Real.cos (Complex.arg μ) ∧
      -2 * ‖B₁‖ * Ω * Real.sin (Complex.arg B₁) =
        -β.im * (σ.re / β.re) * c1_cos + σ.re * s1_cos + κ * Real.sin (Complex.arg μ)) := by
  dsimp only [HarmonicBalanceOne]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma integral_cos_linear_zero {a b c : ℝ} (ha : a ≠ 0) {T_tot : ℝ}
    (hper : ∃ k : ℤ, a * T_tot = (k : ℝ) * (2 * Real.pi)) :
    (∫ t in (0 : ℝ)..T_tot, Real.cos (a * t + b + c)) = 0 := by
  obtain ⟨k, hk⟩ := hper
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T_tot,
      HasDerivAt (fun s : ℝ ↦ Real.sin (a * s + b + c) / a) (Real.cos (a * t + b + c)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ a * s + b + c) a t := by
      simpa using (((hasDerivAt_id t).const_mul a).add_const b).add_const c
    have h2 := ((Real.hasDerivAt_sin (a * t + b + c)).comp t h1).div_const a
    refine h2.congr_deriv ?_
    field_simp [ha]
  have hcont : Continuous fun t : ℝ ↦ Real.cos (a * t + b + c) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T_tot)]
  have harg : a * T_tot + b + c = (b + c) + (k : ℝ) * (2 * Real.pi) := by linarith
  rw [harg, Real.sin_add_int_mul_two_pi]
  simp

private lemma integral_sin_linear_zero {a b c : ℝ} (ha : a ≠ 0) {T_tot : ℝ}
    (hper : ∃ k : ℤ, a * T_tot = (k : ℝ) * (2 * Real.pi)) :
    (∫ t in (0 : ℝ)..T_tot, Real.sin (a * t + b + c)) = 0 := by
  obtain ⟨k, hk⟩ := hper
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T_tot,
      HasDerivAt (fun s : ℝ ↦ -Real.cos (a * s + b + c) / a) (Real.sin (a * t + b + c)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ a * s + b + c) a t := by
      simpa using (((hasDerivAt_id t).const_mul a).add_const b).add_const c
    have h2 := (((Real.hasDerivAt_cos (a * t + b + c)).comp t h1).neg).div_const a
    refine h2.congr_deriv ?_
    field_simp [ha]
  have hcont : Continuous fun t : ℝ ↦ Real.sin (a * t + b + c) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T_tot)]
  have harg : a * T_tot + b + c = (b + c) + (k : ℝ) * (2 * Real.pi) := by linarith
  rw [harg, Real.cos_add_int_mul_two_pi]
  simp

private lemma coeff_mul_ne_zero {c Ω : ℝ} {m : ℤ} (hc : c = (m : ℝ)) (hm : m ≠ 0) (hΩ : Ω ≠ 0) :
    c * Ω ≠ 0 := by
  rw [hc]
  exact mul_ne_zero (Int.cast_ne_zero.mpr hm) hΩ

private lemma exists_int_period {c Ω : ℝ} {m : ℤ} (hc : c = (m : ℝ)) (hΩ : Ω ≠ 0) (q : ℕ) :
    ∃ k : ℤ, (c * Ω) * ((q : ℝ) * (2 * Real.pi / Ω)) = (k : ℝ) * (2 * Real.pi) := by
  refine ⟨m * (q : ℤ), ?_⟩
  rw [hc, Int.cast_mul, Int.cast_natCast]
  have h1 : Ω * ((q : ℝ) * (2 * Real.pi / Ω)) = (q : ℝ) * (2 * Real.pi) := by field_simp [hΩ]
  calc ((m : ℝ) * Ω) * ((q : ℝ) * (2 * Real.pi / Ω))
      = (m : ℝ) * (Ω * ((q : ℝ) * (2 * Real.pi / Ω))) := by ring
    _ = (m : ℝ) * ((q : ℝ) * (2 * Real.pi)) := by rw [h1]
    _ = (m : ℝ) * (q : ℝ) * (2 * Real.pi) := by ring

private lemma summable_abs_besselJ_nat (z : ℝ) :
    Summable fun n : ℕ ↦ |Real.besselJ (n : ℤ) z| := by
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hs := (Complex.hasSum_besselJ_mul_zpow (z : ℂ) h2ne).summable.norm
  have hnat : Summable fun n : ℕ ↦ ‖Complex.besselJ (n : ℤ) (z : ℂ) * (2 : ℂ) ^ (n : ℤ)‖ :=
    hs.comp_injective fun _ _ h ↦ Nat.cast_injective h
  refine hnat.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
  rw [norm_mul, ← Real.ofReal_besselJ_intCast, Complex.norm_real, norm_zpow, zpow_natCast]
  have h2 : (1 : ℝ) ≤ ‖(2 : ℂ)‖ ^ n := by
    rw [Complex.norm_ofNat]
    exact one_le_pow₀ (by norm_num)
  exact le_mul_of_one_le_right (abs_nonneg _) h2

private lemma summable_cosTwoPhase_bound (z : ℝ) :
    Summable fun n : ℕ ↦
      2 * |Real.besselJ (2 * (n + 1 : ℕ) : ℤ) z| +
        2 * |Real.besselJ (2 * (n + 1 : ℕ) - 1 : ℤ) z| := by
  have hs := summable_abs_besselJ_nat z
  have h1 : Summable fun n : ℕ ↦ 2 * |Real.besselJ (2 * (n + 1 : ℕ) : ℤ) z| := by
    have h1' := (hs.comp_injective fun a b (h : 2 * (a + 1) = 2 * (b + 1)) ↦ by omega).mul_left 2
    refine h1'.congr fun n ↦ ?_
    simp only [Function.comp_apply]; congr 3
  have h2 : Summable fun n : ℕ ↦ 2 * |Real.besselJ (2 * (n + 1 : ℕ) - 1 : ℤ) z| := by
    have h2' := (hs.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega).mul_left 2
    refine h2'.congr fun n ↦ ?_
    simp only [Function.comp_apply]; congr 3; push_cast; ring
  exact h1.add h2

private lemma abs_cosTwoPhaseTerm_le (Ω : ℝ) (k : ℕ) (A_k : ℝ) (B_k : ℂ) (n : ℕ) (t : ℝ) :
    |cosTwoPhaseTerm Ω k A_k B_k n t| ≤
      2 * |Real.besselJ (2 * (n + 1 : ℕ) : ℤ) (4 * ‖B_k‖)| +
        2 * |Real.besselJ (2 * (n + 1 : ℕ) - 1 : ℤ) (4 * ‖B_k‖)| := by
  dsimp [cosTwoPhaseTerm]
  set c1 := Real.cos ((2 * ((n + 1 : ℕ) : ℝ) - k) * Ω * t + 2 * A_k +
      2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k) +
    Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + k) * Ω * t - 2 * A_k +
      2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k)
  set s1 := Real.sin ((2 * ((n + 1 : ℕ) : ℝ) - 1 - k) * Ω * t + 2 * A_k +
      (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k) -
    Real.sin ((2 * ((n + 1 : ℕ) : ℝ) - 1 + k) * Ω * t - 2 * A_k +
      (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k)
  have hsgn : |(-1 : ℝ) ^ (n + 1)| = 1 := by simp
  have h1 : |c1| ≤ 2 := by
    have ha := Real.abs_cos_le_one ((2 * ((n + 1 : ℕ) : ℝ) - k) * Ω * t + 2 * A_k +
      2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k)
    have hb := Real.abs_cos_le_one ((2 * ((n + 1 : ℕ) : ℝ) + k) * Ω * t - 2 * A_k +
      2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k)
    exact (abs_add_le _ _).trans (by linarith)
  have h2 : |s1| ≤ 2 := by
    have ha := Real.abs_sin_le_one ((2 * ((n + 1 : ℕ) : ℝ) - 1 - k) * Ω * t + 2 * A_k +
      (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k)
    have hb := Real.abs_sin_le_one ((2 * ((n + 1 : ℕ) : ℝ) - 1 + k) * Ω * t - 2 * A_k +
      (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k)
    exact (abs_sub _ _).trans (by linarith)
  calc |(-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) : ℤ) (4 * ‖B_k‖) * c1 +
          (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) - 1 : ℤ) (4 * ‖B_k‖) * s1|
      ≤ |(-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) : ℤ) (4 * ‖B_k‖) * c1| +
          |(-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) - 1 : ℤ) (4 * ‖B_k‖) * s1| :=
        abs_add_le _ _
    _ = |Real.besselJ (2 * (n + 1) : ℤ) (4 * ‖B_k‖)| * |c1| +
          |Real.besselJ (2 * (n + 1) - 1 : ℤ) (4 * ‖B_k‖)| * |s1| := by
        simp only [abs_mul, hsgn, one_mul]
    _ ≤ |Real.besselJ (2 * (n + 1) : ℤ) (4 * ‖B_k‖)| * 2 +
          |Real.besselJ (2 * (n + 1) - 1 : ℤ) (4 * ‖B_k‖)| * 2 := by
        gcongr
    _ = 2 * |Real.besselJ (2 * (n + 1 : ℕ) : ℤ) (4 * ‖B_k‖)| +
          2 * |Real.besselJ (2 * (n + 1 : ℕ) - 1 : ℤ) (4 * ‖B_k‖)| := by
        congr 1 <;> (rw [mul_comm]; congr 3)

private lemma abs_sinTwoPhaseTerm_le (Ω : ℝ) (k : ℕ) (A_k : ℝ) (B_k : ℂ) (n : ℕ) (t : ℝ) :
    |sinTwoPhaseTerm Ω k A_k B_k n t| ≤
      2 * |Real.besselJ (2 * (n + 1 : ℕ) : ℤ) (4 * ‖B_k‖)| +
        2 * |Real.besselJ (2 * (n + 1 : ℕ) - 1 : ℤ) (4 * ‖B_k‖)| := by
  dsimp [sinTwoPhaseTerm]
  set s1 := Real.sin ((2 * ((n + 1 : ℕ) : ℝ) - k) * Ω * t + 2 * A_k +
      2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k) -
    Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + k) * Ω * t - 2 * A_k +
      2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k)
  set c1 := Real.cos ((2 * ((n + 1 : ℕ) : ℝ) - 1 - k) * Ω * t + 2 * A_k +
      (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k) +
    Real.cos ((2 * ((n + 1 : ℕ) : ℝ) - 1 + k) * Ω * t - 2 * A_k +
      (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k)
  have hsgn : |(-1 : ℝ) ^ (n + 1)| = 1 := by simp
  have h1 : |s1| ≤ 2 := by
    have ha := Real.abs_sin_le_one ((2 * ((n + 1 : ℕ) : ℝ) - k) * Ω * t + 2 * A_k +
      2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k)
    have hb := Real.abs_sin_le_one ((2 * ((n + 1 : ℕ) : ℝ) + k) * Ω * t - 2 * A_k +
      2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B_k)
    exact (abs_sub _ _).trans (by linarith)
  have h2 : |c1| ≤ 2 := by
    have ha := Real.abs_cos_le_one ((2 * ((n + 1 : ℕ) : ℝ) - 1 - k) * Ω * t + 2 * A_k +
      (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k)
    have hb := Real.abs_cos_le_one ((2 * ((n + 1 : ℕ) : ℝ) - 1 + k) * Ω * t - 2 * A_k +
      (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B_k)
    exact (abs_add_le _ _).trans (by linarith)
  calc |(-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) : ℤ) (4 * ‖B_k‖) * s1 -
          (-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) - 1 : ℤ) (4 * ‖B_k‖) * c1|
      ≤ |(-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) : ℤ) (4 * ‖B_k‖) * s1| +
          |(-1 : ℝ) ^ (n + 1) * Real.besselJ (2 * (n + 1) - 1 : ℤ) (4 * ‖B_k‖) * c1| :=
        abs_sub _ _
    _ = |Real.besselJ (2 * (n + 1) : ℤ) (4 * ‖B_k‖)| * |s1| +
          |Real.besselJ (2 * (n + 1) - 1 : ℤ) (4 * ‖B_k‖)| * |c1| := by
        simp only [abs_mul, hsgn, one_mul]
    _ ≤ |Real.besselJ (2 * (n + 1) : ℤ) (4 * ‖B_k‖)| * 2 +
          |Real.besselJ (2 * (n + 1) - 1 : ℤ) (4 * ‖B_k‖)| * 2 := by
        gcongr
    _ = 2 * |Real.besselJ (2 * (n + 1 : ℕ) : ℤ) (4 * ‖B_k‖)| +
          2 * |Real.besselJ (2 * (n + 1 : ℕ) - 1 : ℤ) (4 * ‖B_k‖)| := by
        congr 1 <;> (rw [mul_comm]; congr 3)

private lemma continuous_cosTwoPhaseTerm (Ω : ℝ) (k : ℕ) (A_k : ℝ) (B_k : ℂ) (n : ℕ) :
    Continuous (cosTwoPhaseTerm Ω k A_k B_k n) := by
  unfold cosTwoPhaseTerm
  fun_prop

private lemma continuous_sinTwoPhaseTerm (Ω : ℝ) (k : ℕ) (A_k : ℝ) (B_k : ℂ) (n : ℕ) :
    Continuous (sinTwoPhaseTerm Ω k A_k B_k n) := by
  unfold sinTwoPhaseTerm
  fun_prop

private lemma integral_bessel_comb_add {c₁ c₂ : ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    (∫ t in a..b, c₁ * (f₁ t + f₂ t) + c₂ * (g₁ t - g₂ t) ∂volume) =
      c₁ * ((∫ t in a..b, f₁ t ∂volume) + (∫ t in a..b, f₂ t ∂volume)) +
        c₂ * ((∫ t in a..b, g₁ t ∂volume) - (∫ t in a..b, g₂ t ∂volume)) := by
  have hi1 : IntervalIntegrable f₁ volume a b := hf₁.intervalIntegrable a b
  have hi2 : IntervalIntegrable f₂ volume a b := hf₂.intervalIntegrable a b
  have hi3 : IntervalIntegrable g₁ volume a b := hg₁.intervalIntegrable a b
  have hi4 : IntervalIntegrable g₂ volume a b := hg₂.intervalIntegrable a b
  rw [intervalIntegral.integral_add ((hi1.add hi2).const_mul c₁) ((hi3.sub hi4).const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi3 hi4]

private lemma integral_bessel_comb_sub {c₁ c₂ : ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    (∫ t in a..b, c₁ * (f₁ t - f₂ t) - c₂ * (g₁ t + g₂ t) ∂volume) =
      c₁ * ((∫ t in a..b, f₁ t ∂volume) - (∫ t in a..b, f₂ t ∂volume)) -
        c₂ * ((∫ t in a..b, g₁ t ∂volume) + (∫ t in a..b, g₂ t ∂volume)) := by
  have hi1 : IntervalIntegrable f₁ volume a b := hf₁.intervalIntegrable a b
  have hi2 : IntervalIntegrable f₂ volume a b := hf₂.intervalIntegrable a b
  have hi3 : IntervalIntegrable g₁ volume a b := hg₁.intervalIntegrable a b
  have hi4 : IntervalIntegrable g₂ volume a b := hg₂.intervalIntegrable a b
  rw [intervalIntegral.integral_sub ((hi1.sub hi2).const_mul c₁) ((hi3.add hi4).const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi3 hi4]

private lemma integral_cosTwoPhaseTerm_k0 {Ω A₀ : ℝ} (hΩ : Ω ≠ 0) (B₀ : ℂ) (n q : ℕ) :
    let T := 2 * Real.pi / Ω
    (∫ t in (0 : ℝ)..((q : ℝ) * T), cosTwoPhaseTerm Ω 0 A₀ B₀ n t) = 0 := by
  intro T
  dsimp [cosTwoPhaseTerm, T]
  have hm1 : (2 * ((n + 1 : ℕ) : ℝ) - (0 : ℕ)) = ((2 * (n + 1 : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  have hm2 : (2 * ((n + 1 : ℕ) : ℝ) + (0 : ℕ)) = ((2 * (n + 1 : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  have hm3 : (2 * ((n + 1 : ℕ) : ℝ) - 1 - (0 : ℕ)) = ((2 * (n + 1 : ℕ) - 1 : ℤ) : ℝ) := by
    push_cast; ring
  have hm4 : (2 * ((n + 1 : ℕ) : ℝ) - 1 + (0 : ℕ)) = ((2 * (n + 1 : ℕ) - 1 : ℤ) : ℝ) := by
    push_cast; ring
  have h1 := integral_cos_linear_zero
    (b := 2 * A₀) (c := 2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B₀)
    (coeff_mul_ne_zero hm1 (by omega) hΩ) (exists_int_period hm1 hΩ q)
  have h2 := integral_cos_linear_zero
    (b := -2 * A₀) (c := 2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B₀)
    (coeff_mul_ne_zero hm2 (by omega) hΩ) (exists_int_period hm2 hΩ q)
  have h3 := integral_sin_linear_zero
    (b := 2 * A₀) (c := (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B₀)
    (coeff_mul_ne_zero hm3 (by omega) hΩ) (exists_int_period hm3 hΩ q)
  have h4 := integral_sin_linear_zero
    (b := -2 * A₀) (c := (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B₀)
    (coeff_mul_ne_zero hm4 (by omega) hΩ) (exists_int_period hm4 hΩ q)
  rw [integral_bessel_comb_add (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [sub_eq_add_neg, neg_mul] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  ring

private lemma integral_sinTwoPhaseTerm_k0 {Ω A₀ : ℝ} (hΩ : Ω ≠ 0) (B₀ : ℂ) (n q : ℕ) :
    let T := 2 * Real.pi / Ω
    (∫ t in (0 : ℝ)..((q : ℝ) * T), sinTwoPhaseTerm Ω 0 A₀ B₀ n t) = 0 := by
  intro T
  dsimp [sinTwoPhaseTerm, T]
  have hm1 : (2 * ((n + 1 : ℕ) : ℝ) - (0 : ℕ)) = ((2 * (n + 1 : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  have hm2 : (2 * ((n + 1 : ℕ) : ℝ) + (0 : ℕ)) = ((2 * (n + 1 : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  have hm3 : (2 * ((n + 1 : ℕ) : ℝ) - 1 - (0 : ℕ)) = ((2 * (n + 1 : ℕ) - 1 : ℤ) : ℝ) := by
    push_cast; ring
  have hm4 : (2 * ((n + 1 : ℕ) : ℝ) - 1 + (0 : ℕ)) = ((2 * (n + 1 : ℕ) - 1 : ℤ) : ℝ) := by
    push_cast; ring
  have h1 := integral_sin_linear_zero
    (b := 2 * A₀) (c := 2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B₀)
    (coeff_mul_ne_zero hm1 (by omega) hΩ) (exists_int_period hm1 hΩ q)
  have h2 := integral_sin_linear_zero
    (b := -2 * A₀) (c := 2 * ((n + 1 : ℕ) : ℝ) * Complex.arg B₀)
    (coeff_mul_ne_zero hm2 (by omega) hΩ) (exists_int_period hm2 hΩ q)
  have h3 := integral_cos_linear_zero
    (b := 2 * A₀) (c := (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B₀)
    (coeff_mul_ne_zero hm3 (by omega) hΩ) (exists_int_period hm3 hΩ q)
  have h4 := integral_cos_linear_zero
    (b := -2 * A₀) (c := (2 * ((n + 1 : ℕ) : ℝ) - 1) * Complex.arg B₀)
    (coeff_mul_ne_zero hm4 (by omega) hΩ) (exists_int_period hm4 hΩ q)
  rw [integral_bessel_comb_sub (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [sub_eq_add_neg, neg_mul] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  ring

private lemma radial_period_average_eval {σ β μ : ℂ} {a Λ Ω T_tot Icos Isin : ℝ}
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hT : T_tot ≠ 0)
    (hcos : (∫ t in (0 : ℝ)..T_tot, Real.cos (2 * φ t)) = T_tot * Icos)
    (hsin : (∫ t in (0 : ℝ)..T_tot, Real.sin (2 * φ t)) = T_tot * Isin)
    (hforc : (∫ t in (0 : ℝ)..T_tot, Real.cos (Ω * t + Complex.arg μ)) = 0) :
    let κ := a * lcAmplitude σ β ^ (a - 1) * Λ * ‖μ‖
    (1 / T_tot) *
        ∫ t in (0 : ℝ)..T_tot,
          (-σ.re - σ.re * Real.cos (2 * φ t) -
            β.im * (σ.re / β.re) * Real.sin (2 * φ t) +
            κ * Real.cos (Ω * t + Complex.arg μ)) =
      -σ.re - σ.re * Icos - β.im * (σ.re / β.re) * Isin := by
  intro κ
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ -σ.re) volume 0 T_tot := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ σ.re * Real.cos (2 * φ t)) volume 0 T_tot :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hφ))).intervalIntegrable
      0 T_tot
  have hi3 : IntervalIntegrable
      (fun t : ℝ ↦ β.im * (σ.re / β.re) * Real.sin (2 * φ t)) volume 0 T_tot :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul hφ))).intervalIntegrable
      0 T_tot
  have hi4 : IntervalIntegrable
      (fun t : ℝ ↦ κ * Real.cos (Ω * t + Complex.arg μ)) volume 0 T_tot :=
    (continuous_const.mul
      (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable
      0 T_tot
  rw [intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
    intervalIntegral.integral_sub (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hcos, hsin, hforc]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_zero, add_zero]
  field_simp [hT]

/-- **Period-averaged radial growth exponent `Σ_0(Λ)` (`\eqref{eq:k0stabr}`)**: integrating the
radial growth rate `\eqref{eq:timeevolrphi}` over `q ≥ 1` periods `q T` (`T = 2π / Ω`) along the
`k = 0` ansatz `φ_0(t)` yields `approxFloquetZero σ β A₀ B₀`. -/
theorem radial_period_average_k0 (σ β μ : ℂ) (a Λ A₀ : ℝ) (B₀ : ℂ)
    (hΩ : (a - 1) * lcFrequency σ β ≠ 0) {q : ℕ} (hq : 0 < q) :
    let Ω := (a - 1) * lcFrequency σ β
    let T := 2 * Real.pi / Ω
    let κ := a * lcAmplitude σ β ^ (a - 1) * Λ * ‖μ‖
    let φ := phaseAnsatz Ω 0 A₀ B₀
    (1 / ((q : ℝ) * T)) *
        ∫ t in (0 : ℝ)..((q : ℝ) * T),
          (-σ.re - σ.re * Real.cos (2 * φ t) -
            β.im * (σ.re / β.re) * Real.sin (2 * φ t) +
            κ * Real.cos (Ω * t + Complex.arg μ)) =
      approxFloquetZero σ β A₀ B₀ := by
  intro Ω T κ φ
  have hT : T ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hΩ
  have hqT : (q : ℝ) * T ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') hT
  have hφ_cont : Continuous φ := by unfold φ phaseAnsatz; fun_prop
  have hcos_φ : Continuous fun t : ℝ ↦ Real.cos (2 * φ t) :=
    Real.continuous_cos.comp (continuous_const.mul hφ_cont)
  have hsin_φ : Continuous fun t : ℝ ↦ Real.sin (2 * φ t) :=
    Real.continuous_sin.comp (continuous_const.mul hφ_cont)
  have hcos_int : (∫ t in (0 : ℝ)..((q : ℝ) * T),
      (Real.cos (2 * φ t) - Real.besselJ 0 (4 * ‖B₀‖) * Real.cos (2 * A₀))) = 0 := by
    have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := 0) (b := (q : ℝ) * T)
      (fun n _ ↦ 2 * |Real.besselJ (2 * (n + 1 : ℕ) : ℤ) (4 * ‖B₀‖)| +
        2 * |Real.besselJ (2 * (n + 1 : ℕ) - 1 : ℤ) (4 * ‖B₀‖)|)
      (fun n ↦ (continuous_cosTwoPhaseTerm Ω 0 A₀ B₀ n).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun t _ ↦ by
        rw [Real.norm_eq_abs]; exact abs_cosTwoPhaseTerm_le Ω 0 A₀ B₀ n t)
      (ae_of_all _ fun _ _ ↦ summable_cosTwoPhase_bound (4 * ‖B₀‖))
      (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun t _ ↦ by
        convert hasSum_cos_two_mul_phaseAnsatz Ω 0 A₀ B₀ t using 2)
    have hterm : ∀ n : ℕ,
        (∫ t in (0 : ℝ)..((q : ℝ) * T), cosTwoPhaseTerm Ω 0 A₀ B₀ n t) = 0 := fun n ↦ by
      dsimp only [T]; exact integral_cosTwoPhaseTerm_k0 hΩ B₀ n q
    refine Eq.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
      ((hdom.congr_fun fun n ↦ (hterm n).symm).tsum_eq.symm.trans tsum_zero)
    dsimp [φ]; ring
  have hsin_int : (∫ t in (0 : ℝ)..((q : ℝ) * T),
      (Real.sin (2 * φ t) - Real.besselJ 0 (4 * ‖B₀‖) * Real.sin (2 * A₀))) = 0 := by
    have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := 0) (b := (q : ℝ) * T)
      (fun n _ ↦ 2 * |Real.besselJ (2 * (n + 1 : ℕ) : ℤ) (4 * ‖B₀‖)| +
        2 * |Real.besselJ (2 * (n + 1 : ℕ) - 1 : ℤ) (4 * ‖B₀‖)|)
      (fun n ↦ (continuous_sinTwoPhaseTerm Ω 0 A₀ B₀ n).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun t _ ↦ by
        rw [Real.norm_eq_abs]; exact abs_sinTwoPhaseTerm_le Ω 0 A₀ B₀ n t)
      (ae_of_all _ fun _ _ ↦ summable_cosTwoPhase_bound (4 * ‖B₀‖))
      (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun t _ ↦ by
        convert hasSum_sin_two_mul_phaseAnsatz Ω 0 A₀ B₀ t using 2)
    have hterm : ∀ n : ℕ,
        (∫ t in (0 : ℝ)..((q : ℝ) * T), sinTwoPhaseTerm Ω 0 A₀ B₀ n t) = 0 := fun n ↦ by
      dsimp only [T]; exact integral_sinTwoPhaseTerm_k0 hΩ B₀ n q
    refine Eq.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
      ((hdom.congr_fun fun n ↦ (hterm n).symm).tsum_eq.symm.trans tsum_zero)
    dsimp [φ]; ring
  have hcos_val : (∫ t in (0 : ℝ)..((q : ℝ) * T), Real.cos (2 * φ t)) =
      (q : ℝ) * T * (Real.besselJ 0 (4 * ‖B₀‖) * Real.cos (2 * A₀)) := by
    rw [intervalIntegral.integral_sub (hcos_φ.intervalIntegrable 0 ((q : ℝ) * T))
      intervalIntegrable_const] at hcos_int
    simp at hcos_int
    linarith
  have hsin_val : (∫ t in (0 : ℝ)..((q : ℝ) * T), Real.sin (2 * φ t)) =
      (q : ℝ) * T * (Real.besselJ 0 (4 * ‖B₀‖) * Real.sin (2 * A₀)) := by
    rw [intervalIntegral.integral_sub (hsin_φ.intervalIntegrable 0 ((q : ℝ) * T))
      intervalIntegrable_const] at hsin_int
    simp at hsin_int
    linarith
  have hforc : (∫ t in (0 : ℝ)..((q : ℝ) * T), Real.cos (Ω * t + Complex.arg μ)) = 0 := by
    have h1 := integral_cos_linear_zero (a := 1 * Ω) (b := Complex.arg μ) (c := 0)
      (coeff_mul_ne_zero (m := 1) (by simp) one_ne_zero hΩ)
      (exists_int_period (m := 1) (by simp) hΩ q)
    simpa using h1
  rw [radial_period_average_eval hφ_cont hqT hcos_val hsin_val hforc]
  dsimp [approxFloquetZero]
  ring

private lemma integral_cosTwoPhaseTerm_k1_succ {Ω A₁ : ℝ} (hΩ : Ω ≠ 0) (B₁ : ℂ) (n q : ℕ) :
    let T := 2 * Real.pi / Ω
    (∫ t in (0 : ℝ)..((q : ℝ) * T), cosTwoPhaseTerm Ω 1 A₁ B₁ (n + 1) t) = 0 := by
  intro T
  dsimp [cosTwoPhaseTerm, T]
  have hm1 : (2 * ((n + 1 + 1 : ℕ) : ℝ) - (1 : ℕ)) = ((2 * (n + 2 : ℕ) - 1 : ℤ) : ℝ) := by
    push_cast; ring
  have hm2 : (2 * ((n + 1 + 1 : ℕ) : ℝ) + (1 : ℕ)) = ((2 * (n + 2 : ℕ) + 1 : ℤ) : ℝ) := by
    push_cast; ring
  have hm3 : (2 * ((n + 1 + 1 : ℕ) : ℝ) - 1 - (1 : ℕ)) = ((2 * (n + 1 : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  have hm4 : (2 * ((n + 1 + 1 : ℕ) : ℝ) - 1 + (1 : ℕ)) = ((2 * (n + 2 : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  have h1 := integral_cos_linear_zero
    (b := 2 * A₁) (c := 2 * ((n + 1 + 1 : ℕ) : ℝ) * Complex.arg B₁)
    (coeff_mul_ne_zero hm1 (by omega) hΩ) (exists_int_period hm1 hΩ q)
  have h2 := integral_cos_linear_zero
    (b := -2 * A₁) (c := 2 * ((n + 1 + 1 : ℕ) : ℝ) * Complex.arg B₁)
    (coeff_mul_ne_zero hm2 (by omega) hΩ) (exists_int_period hm2 hΩ q)
  have h3 := integral_sin_linear_zero
    (b := 2 * A₁) (c := (2 * ((n + 1 + 1 : ℕ) : ℝ) - 1) * Complex.arg B₁)
    (coeff_mul_ne_zero hm3 (by omega) hΩ) (exists_int_period hm3 hΩ q)
  have h4 := integral_sin_linear_zero
    (b := -2 * A₁) (c := (2 * ((n + 1 + 1 : ℕ) : ℝ) - 1) * Complex.arg B₁)
    (coeff_mul_ne_zero hm4 (by omega) hΩ) (exists_int_period hm4 hΩ q)
  rw [integral_bessel_comb_add (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [sub_eq_add_neg, neg_mul] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  ring

private lemma integral_sinTwoPhaseTerm_k1_succ {Ω A₁ : ℝ} (hΩ : Ω ≠ 0) (B₁ : ℂ) (n q : ℕ) :
    let T := 2 * Real.pi / Ω
    (∫ t in (0 : ℝ)..((q : ℝ) * T), sinTwoPhaseTerm Ω 1 A₁ B₁ (n + 1) t) = 0 := by
  intro T
  dsimp [sinTwoPhaseTerm, T]
  have hm1 : (2 * ((n + 1 + 1 : ℕ) : ℝ) - (1 : ℕ)) = ((2 * (n + 2 : ℕ) - 1 : ℤ) : ℝ) := by
    push_cast; ring
  have hm2 : (2 * ((n + 1 + 1 : ℕ) : ℝ) + (1 : ℕ)) = ((2 * (n + 2 : ℕ) + 1 : ℤ) : ℝ) := by
    push_cast; ring
  have hm3 : (2 * ((n + 1 + 1 : ℕ) : ℝ) - 1 - (1 : ℕ)) = ((2 * (n + 1 : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  have hm4 : (2 * ((n + 1 + 1 : ℕ) : ℝ) - 1 + (1 : ℕ)) = ((2 * (n + 2 : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  have h1 := integral_sin_linear_zero
    (b := 2 * A₁) (c := 2 * ((n + 1 + 1 : ℕ) : ℝ) * Complex.arg B₁)
    (coeff_mul_ne_zero hm1 (by omega) hΩ) (exists_int_period hm1 hΩ q)
  have h2 := integral_sin_linear_zero
    (b := -2 * A₁) (c := 2 * ((n + 1 + 1 : ℕ) : ℝ) * Complex.arg B₁)
    (coeff_mul_ne_zero hm2 (by omega) hΩ) (exists_int_period hm2 hΩ q)
  have h3 := integral_cos_linear_zero
    (b := 2 * A₁) (c := (2 * ((n + 1 + 1 : ℕ) : ℝ) - 1) * Complex.arg B₁)
    (coeff_mul_ne_zero hm3 (by omega) hΩ) (exists_int_period hm3 hΩ q)
  have h4 := integral_cos_linear_zero
    (b := -2 * A₁) (c := (2 * ((n + 1 + 1 : ℕ) : ℝ) - 1) * Complex.arg B₁)
    (coeff_mul_ne_zero hm4 (by omega) hΩ) (exists_int_period hm4 hΩ q)
  rw [integral_bessel_comb_sub (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [sub_eq_add_neg, neg_mul] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  ring

private lemma integral_cosTwoPhaseTerm_k1_zero {Ω A₁ : ℝ} (hΩ : Ω ≠ 0) (B₁ : ℂ) (q : ℕ) :
    let T := 2 * Real.pi / Ω
    (∫ t in (0 : ℝ)..((q : ℝ) * T), cosTwoPhaseTerm Ω 1 A₁ B₁ 0 t) =
      (q : ℝ) * T * (-Real.besselJ 1 (4 * ‖B₁‖) * Real.sin (2 * A₁ + Complex.arg B₁)) := by
  intro T
  dsimp [cosTwoPhaseTerm, T]
  have hm1 : (2 * ((0 + 1 : ℕ) : ℝ) - (1 : ℕ)) = ((1 : ℤ) : ℝ) := by push_cast; ring
  have hm2 : (2 * ((0 + 1 : ℕ) : ℝ) + (1 : ℕ)) = ((3 : ℤ) : ℝ) := by push_cast; ring
  have hm4 : (2 * ((0 + 1 : ℕ) : ℝ) - 1 + (1 : ℕ)) = ((2 : ℤ) : ℝ) := by push_cast; ring
  have h1 := integral_cos_linear_zero
    (b := 2 * A₁) (c := 2 * ((0 + 1 : ℕ) : ℝ) * Complex.arg B₁)
    (coeff_mul_ne_zero hm1 one_ne_zero hΩ) (exists_int_period hm1 hΩ q)
  have h2 := integral_cos_linear_zero
    (b := -2 * A₁) (c := 2 * ((0 + 1 : ℕ) : ℝ) * Complex.arg B₁)
    (coeff_mul_ne_zero hm2 (by decide) hΩ) (exists_int_period hm2 hΩ q)
  have h3_arg : (fun t : ℝ ↦
      Real.sin ((2 * ((1 : ℕ) : ℝ) + -1 + -((1 : ℕ) : ℝ)) * Ω * t + 2 * A₁ +
        (2 * ((1 : ℕ) : ℝ) + -1) * Complex.arg B₁)) =
      fun _ ↦ Real.sin (2 * A₁ + Complex.arg B₁) := by
    ext t; congr 1; push_cast; ring
  have h4 := integral_sin_linear_zero
    (b := -2 * A₁) (c := (2 * ((0 + 1 : ℕ) : ℝ) - 1) * Complex.arg B₁)
    (coeff_mul_ne_zero hm4 (by decide) hΩ) (exists_int_period hm4 hΩ q)
  rw [integral_bessel_comb_add (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [sub_eq_add_neg, neg_mul] at h1 h2 h4 ⊢
  rw [h1, h2, h4, h3_arg]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, add_zero, pow_one]
  ring

private lemma integral_sinTwoPhaseTerm_k1_zero {Ω A₁ : ℝ} (hΩ : Ω ≠ 0) (B₁ : ℂ) (q : ℕ) :
    let T := 2 * Real.pi / Ω
    (∫ t in (0 : ℝ)..((q : ℝ) * T), sinTwoPhaseTerm Ω 1 A₁ B₁ 0 t) =
      (q : ℝ) * T * (Real.besselJ 1 (4 * ‖B₁‖) * Real.cos (2 * A₁ + Complex.arg B₁)) := by
  intro T
  dsimp [sinTwoPhaseTerm, T]
  have hm1 : (2 * ((0 + 1 : ℕ) : ℝ) - (1 : ℕ)) = ((1 : ℤ) : ℝ) := by push_cast; ring
  have hm2 : (2 * ((0 + 1 : ℕ) : ℝ) + (1 : ℕ)) = ((3 : ℤ) : ℝ) := by push_cast; ring
  have hm4 : (2 * ((0 + 1 : ℕ) : ℝ) - 1 + (1 : ℕ)) = ((2 : ℤ) : ℝ) := by push_cast; ring
  have h1 := integral_sin_linear_zero
    (b := 2 * A₁) (c := 2 * ((0 + 1 : ℕ) : ℝ) * Complex.arg B₁)
    (coeff_mul_ne_zero hm1 one_ne_zero hΩ) (exists_int_period hm1 hΩ q)
  have h2 := integral_sin_linear_zero
    (b := -2 * A₁) (c := 2 * ((0 + 1 : ℕ) : ℝ) * Complex.arg B₁)
    (coeff_mul_ne_zero hm2 (by decide) hΩ) (exists_int_period hm2 hΩ q)
  have h3_arg : (fun t : ℝ ↦
      Real.cos ((2 * ((1 : ℕ) : ℝ) + -1 + -((1 : ℕ) : ℝ)) * Ω * t + 2 * A₁ +
        (2 * ((1 : ℕ) : ℝ) + -1) * Complex.arg B₁)) =
      fun _ ↦ Real.cos (2 * A₁ + Complex.arg B₁) := by
    ext t; congr 1; push_cast; ring
  have h4 := integral_cos_linear_zero
    (b := -2 * A₁) (c := (2 * ((0 + 1 : ℕ) : ℝ) - 1) * Complex.arg B₁)
    (coeff_mul_ne_zero hm4 (by decide) hΩ) (exists_int_period hm4 hΩ q)
  rw [integral_bessel_comb_sub (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [sub_eq_add_neg, neg_mul] at h1 h2 h4 ⊢
  rw [h1, h2, h4, h3_arg]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, add_zero, zero_add, pow_one]
  ring

/-- **Period-averaged radial growth exponent `Σ_1(Λ)` (`\eqref{eq:k1stabr}`)**: integrating the
radial growth rate `\eqref{eq:timeevolrphi}` over `q ≥ 1` periods `q T` (`T = 2π / Ω`) along the
`k = 1` ansatz `φ_1(t)` yields `approxFloquetOne σ β A₁ B₁`. -/
theorem radial_period_average_k1 (σ β μ : ℂ) (a Λ A₁ : ℝ) (B₁ : ℂ)
    (hΩ : (a - 1) * lcFrequency σ β ≠ 0) {q : ℕ} (hq : 0 < q) :
    let Ω := (a - 1) * lcFrequency σ β
    let T := 2 * Real.pi / Ω
    let κ := a * lcAmplitude σ β ^ (a - 1) * Λ * ‖μ‖
    let φ := phaseAnsatz Ω 1 A₁ B₁
    (1 / ((q : ℝ) * T)) *
        ∫ t in (0 : ℝ)..((q : ℝ) * T),
          (-σ.re - σ.re * Real.cos (2 * φ t) -
            β.im * (σ.re / β.re) * Real.sin (2 * φ t) +
            κ * Real.cos (Ω * t + Complex.arg μ)) =
      approxFloquetOne σ β A₁ B₁ := by
  intro Ω T κ φ
  have hT : T ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hΩ
  have hqT : (q : ℝ) * T ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') hT
  have hφ_cont : Continuous φ := by unfold φ phaseAnsatz; fun_prop
  have hcos_φ : Continuous fun t : ℝ ↦ Real.cos (2 * φ t) :=
    Real.continuous_cos.comp (continuous_const.mul hφ_cont)
  have hsin_φ : Continuous fun t : ℝ ↦ Real.sin (2 * φ t) :=
    Real.continuous_sin.comp (continuous_const.mul hφ_cont)
  have hj0_cos_cont : Continuous fun t : ℝ ↦
      Real.besselJ 0 (4 * ‖B₁‖) * Real.cos (-(1 : ℕ) * Ω * t + 2 * A₁) :=
    continuous_const.mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))
  have hj0_sin_cont : Continuous fun t : ℝ ↦
      Real.besselJ 0 (4 * ‖B₁‖) * Real.sin (-(1 : ℕ) * Ω * t + 2 * A₁) :=
    continuous_const.mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const))
  have hcos_int : (∫ t in (0 : ℝ)..((q : ℝ) * T),
      (Real.cos (2 * φ t) -
        Real.besselJ 0 (4 * ‖B₁‖) * Real.cos (-(1 : ℕ) * Ω * t + 2 * A₁))) =
      (q : ℝ) * T * (-Real.besselJ 1 (4 * ‖B₁‖) * Real.sin (2 * A₁ + Complex.arg B₁)) := by
    have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := 0) (b := (q : ℝ) * T)
      (fun n _ ↦ 2 * |Real.besselJ (2 * (n + 1 : ℕ) : ℤ) (4 * ‖B₁‖)| +
        2 * |Real.besselJ (2 * (n + 1 : ℕ) - 1 : ℤ) (4 * ‖B₁‖)|)
      (fun n ↦ (continuous_cosTwoPhaseTerm Ω 1 A₁ B₁ n).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun t _ ↦ by
        rw [Real.norm_eq_abs]; exact abs_cosTwoPhaseTerm_le Ω 1 A₁ B₁ n t)
      (ae_of_all _ fun _ _ ↦ summable_cosTwoPhase_bound (4 * ‖B₁‖))
      (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun t _ ↦ by
        convert hasSum_cos_two_mul_phaseAnsatz Ω 1 A₁ B₁ t using 2)
    have h0 : (∫ t in (0 : ℝ)..((q : ℝ) * T), cosTwoPhaseTerm Ω 1 A₁ B₁ 0 t) =
        (q : ℝ) * T * (-Real.besselJ 1 (4 * ‖B₁‖) * Real.sin (2 * A₁ + Complex.arg B₁)) := by
      dsimp only [T]; exact integral_cosTwoPhaseTerm_k1_zero hΩ B₁ q
    have hsucc : ∀ n : ℕ,
        (∫ t in (0 : ℝ)..((q : ℝ) * T), cosTwoPhaseTerm Ω 1 A₁ B₁ (n + 1) t) = 0 := fun n ↦ by
      dsimp only [T]; exact integral_cosTwoPhaseTerm_k1_succ hΩ B₁ n q
    have hsum_val : (∑' n : ℕ, ∫ t in (0 : ℝ)..((q : ℝ) * T), cosTwoPhaseTerm Ω 1 A₁ B₁ n t) =
        (q : ℝ) * T * (-Real.besselJ 1 (4 * ‖B₁‖) * Real.sin (2 * A₁ + Complex.arg B₁)) := by
      rw [hdom.summable.tsum_eq_zero_add]
      simp_rw [h0, hsucc, tsum_zero, add_zero]
    exact hdom.tsum_eq.symm.trans hsum_val
  have hsin_int : (∫ t in (0 : ℝ)..((q : ℝ) * T),
      (Real.sin (2 * φ t) -
        Real.besselJ 0 (4 * ‖B₁‖) * Real.sin (-(1 : ℕ) * Ω * t + 2 * A₁))) =
      (q : ℝ) * T * (Real.besselJ 1 (4 * ‖B₁‖) * Real.cos (2 * A₁ + Complex.arg B₁)) := by
    have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := 0) (b := (q : ℝ) * T)
      (fun n _ ↦ 2 * |Real.besselJ (2 * (n + 1 : ℕ) : ℤ) (4 * ‖B₁‖)| +
        2 * |Real.besselJ (2 * (n + 1 : ℕ) - 1 : ℤ) (4 * ‖B₁‖)|)
      (fun n ↦ (continuous_sinTwoPhaseTerm Ω 1 A₁ B₁ n).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun t _ ↦ by
        rw [Real.norm_eq_abs]; exact abs_sinTwoPhaseTerm_le Ω 1 A₁ B₁ n t)
      (ae_of_all _ fun _ _ ↦ summable_cosTwoPhase_bound (4 * ‖B₁‖))
      (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun t _ ↦ by
        convert hasSum_sin_two_mul_phaseAnsatz Ω 1 A₁ B₁ t using 2)
    have h0 : (∫ t in (0 : ℝ)..((q : ℝ) * T), sinTwoPhaseTerm Ω 1 A₁ B₁ 0 t) =
        (q : ℝ) * T * (Real.besselJ 1 (4 * ‖B₁‖) * Real.cos (2 * A₁ + Complex.arg B₁)) := by
      dsimp only [T]; exact integral_sinTwoPhaseTerm_k1_zero hΩ B₁ q
    have hsucc : ∀ n : ℕ,
        (∫ t in (0 : ℝ)..((q : ℝ) * T), sinTwoPhaseTerm Ω 1 A₁ B₁ (n + 1) t) = 0 := fun n ↦ by
      dsimp only [T]; exact integral_sinTwoPhaseTerm_k1_succ hΩ B₁ n q
    have hsum_val : (∑' n : ℕ, ∫ t in (0 : ℝ)..((q : ℝ) * T), sinTwoPhaseTerm Ω 1 A₁ B₁ n t) =
        (q : ℝ) * T * (Real.besselJ 1 (4 * ‖B₁‖) * Real.cos (2 * A₁ + Complex.arg B₁)) := by
      rw [hdom.summable.tsum_eq_zero_add]
      simp_rw [h0, hsucc, tsum_zero, add_zero]
    exact hdom.tsum_eq.symm.trans hsum_val
  have hj0_cos : (∫ t in (0 : ℝ)..((q : ℝ) * T),
      Real.besselJ 0 (4 * ‖B₁‖) * Real.cos (-(1 : ℕ) * Ω * t + 2 * A₁)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have h0 := integral_cos_linear_zero (a := -(1 : ℕ) * Ω) (b := 2 * A₁) (c := 0)
      (coeff_mul_ne_zero (m := -1) (by simp) (by decide) hΩ)
      (exists_int_period (m := -1) (by simp) hΩ q)
    simpa using mul_eq_zero_of_right (Real.besselJ 0 (4 * ‖B₁‖)) h0
  have hj0_sin : (∫ t in (0 : ℝ)..((q : ℝ) * T),
      Real.besselJ 0 (4 * ‖B₁‖) * Real.sin (-(1 : ℕ) * Ω * t + 2 * A₁)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have h0 := integral_sin_linear_zero (a := -(1 : ℕ) * Ω) (b := 2 * A₁) (c := 0)
      (coeff_mul_ne_zero (m := -1) (by simp) (by decide) hΩ)
      (exists_int_period (m := -1) (by simp) hΩ q)
    simpa using mul_eq_zero_of_right (Real.besselJ 0 (4 * ‖B₁‖)) h0
  have hcos_val : (∫ t in (0 : ℝ)..((q : ℝ) * T), Real.cos (2 * φ t)) =
      (q : ℝ) * T * (-Real.besselJ 1 (4 * ‖B₁‖) * Real.sin (2 * A₁ + Complex.arg B₁)) := by
    rw [intervalIntegral.integral_sub (hcos_φ.intervalIntegrable 0 ((q : ℝ) * T))
      (hj0_cos_cont.intervalIntegrable 0 ((q : ℝ) * T)),
      hj0_cos, sub_zero] at hcos_int
    exact hcos_int
  have hsin_val : (∫ t in (0 : ℝ)..((q : ℝ) * T), Real.sin (2 * φ t)) =
      (q : ℝ) * T * (Real.besselJ 1 (4 * ‖B₁‖) * Real.cos (2 * A₁ + Complex.arg B₁)) := by
    rw [intervalIntegral.integral_sub (hsin_φ.intervalIntegrable 0 ((q : ℝ) * T))
      (hj0_sin_cont.intervalIntegrable 0 ((q : ℝ) * T)),
      hj0_sin, sub_zero] at hsin_int
    exact hsin_int
  have hforc : (∫ t in (0 : ℝ)..((q : ℝ) * T), Real.cos (Ω * t + Complex.arg μ)) = 0 := by
    have h1 := integral_cos_linear_zero (a := 1 * Ω) (b := Complex.arg μ) (c := 0)
      (coeff_mul_ne_zero (m := 1) (by simp) one_ne_zero hΩ)
      (exists_int_period (m := 1) (by simp) hΩ q)
    simpa using h1
  rw [radial_period_average_eval hφ_cont hqT hcos_val hsin_val hforc]
  dsimp [approxFloquetOne]
  ring

end HarmonicBalance

end Papers.arxiv_2510_15658
