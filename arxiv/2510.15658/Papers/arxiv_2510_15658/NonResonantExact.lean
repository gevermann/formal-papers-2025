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

public import PaperLib.Analysis.ODE.ComplexFloquet
public import Papers.arxiv_2510_15658.Model

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Floquet Formulation and Exact Solution for Equal Exponents (`a = b`)

This module formalizes Section 3.2 of Segnou et al. (`arXiv:2510.15658v1`), establishing the
non-autonomous Floquet propagator `M_α(t)`, monodromy matrix `C_α = M_α(T)`, Floquet multipliers
and exponents for `a ≠ b + 1`, and the complete closed-form analytical solution for the equal-
exponent case `a = b`, including the lower-triangular monodromy matrix, Floquet exponents
`{-2 σ_Re, 0}`, iterated stroboscopic map `C_α^k`, and asymptotic phase-locking limit.

## Main declarations

* `Papers.«arxiv-2510.15658».fundamentalMatrix`, `monodromyMatrix`,
  `hasDerivAt_fundamentalMatrix`, `exists_floquetRepresentation_modeJacobian`: fundamental
  solution matrix `M_α(t)` solving `dM_α/dt = J_α(t) M_α` with `M_α(0) = I_2`, monodromy matrix
  `C_α = M_α(T)`, and complex Floquet decomposition `(P, Q)`.
* `Papers.«arxiv-2510.15658».IsFloquetMultiplier`, `IsFloquetExponent`,
  `exists_bloch_solution_iff_floquetMultiplier`: Bloch–Floquet multiplier and exponent
  characterizations.
* `Papers.«arxiv-2510.15658».modeJacobian_eq_exponent`, `eqExponentPhi`, `rhoExactSol`,
  `thetaCouplingIntegral`, `fundamentalMatrix_eq_exponent_formula`,
  `monodromyMatrix_eq_exponent`: exact triangular fundamental matrix and monodromy matrix for
  `a = b`.
* `Papers.«arxiv-2510.15658».floquetExponents_eq_exponent`, `monodromyMatrix_pow_eq_exponent`,
  `tendsto_stroboscopic_phase_locking`: exact Floquet exponents `-2 σ_Re` and `0`, `k`-period
  iterated monodromy matrix `C_α^k`, and stroboscopic phase-locking limit as `k → ∞`.

## Source correspondence

- Source preprint: `CarlettiEtAl.tex` (`arXiv:2510.15658v1`).
- `\label{ssec:nonauton}`, `\eqref{eq:Mode}`, `\eqref{eq:maxFloq}`:
  `fundamentalMatrix`, `monodromyMatrix`, `hasDerivAt_fundamentalMatrix`,
  `exists_floquetRepresentation_modeJacobian`, `IsFloquetMultiplier`, `IsFloquetExponent`,
  `exists_bloch_solution_iff_floquetMultiplier`.
- Equal-exponent case `a = b` (`\eqref{eq:SLLinearmodelGraphaeqb}`, `\eqref{eq:rho_solution}`,
  `\eqref{eq:dotthetaaeqb}`, `\eqref{eq:monodmataeqb}`, `\eqref{eq:concaeqb}`):
  `modeJacobian_eq_exponent`, `eqExponentPhi`, `rhoExactSol`, `thetaCouplingIntegral`,
  `fundamentalMatrix_eq_exponent_formula`, `monodromyMatrix_eq_exponent`,
  `floquetExponents_eq_exponent`, `monodromyMatrix_pow_eq_exponent`,
  `tendsto_stroboscopic_phase_locking`.
-/

@[expose] public section

namespace Papers.arxiv_2510_15658

open Complex Matrix BigOperators Filter
open scoped Topology Matrix.Norms.Operator

/-! ### General Non-Autonomous Floquet Propagator and Monodromy Matrix -/

section GeneralFloquet

/-- Continuity of `modeJacobian σ β μ a b Λ` in time `t : ℝ`. -/
theorem continuous_modeJacobian (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ) :
    Continuous (modeJacobian σ β μ a b Λ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [modeJacobian_apply, modeJacobian0_apply, couplingCoeff1_def,
      couplingCoeff2_def] <;>
    fun_prop

/-- Fundamental solution matrix `M_α(t)` solving `dM_α/dt = J_α(t) M_α` with `M_α(0) = I_2`
(`\eqref{eq:Mode}`). -/
noncomputable def fundamentalMatrix (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.dysonSeriesLeft (modeJacobian σ β μ a b Λ) t

/-- Initial condition `M_α(0) = I_2` (`\eqref{eq:Mode}`). -/
@[simp, grind =]
theorem fundamentalMatrix_zero (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ) :
    fundamentalMatrix σ β μ a b Λ 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero (modeJacobian σ β μ a b Λ)

/-- Fundamental matrix differential equation `dM_α/dt = J_α(t) M_α` (`\eqref{eq:Mode}`). -/
theorem hasDerivAt_fundamentalMatrix (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ) (t : ℝ) :
    HasDerivAt (fundamentalMatrix σ β μ a b Λ)
      (modeJacobian σ β μ a b Λ t * fundamentalMatrix σ β μ a b Λ t) t := by
  dsimp [fundamentalMatrix]
  exact TauCeti.hasDerivAt_dysonSeriesLeft (continuous_modeJacobian σ β μ a b Λ) t

/-- Monodromy matrix `C_α := M_α(T)` over period `T` (`\eqref{eq:Mode}`). -/
noncomputable def monodromyMatrix (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ) (T : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fundamentalMatrix σ β μ a b Λ T

/-- Existence of a complex Floquet representation `M_α(t) = P(t) exp(t Q)` when
`(a - b - 1) * ω ≠ 0` over period `T = 2π / ((a - b - 1) ω)`. -/
theorem exists_floquetRepresentation_modeJacobian (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ)
    (hΩ : (a - b - 1) * lcFrequency σ β ≠ 0) :
    let T := 2 * Real.pi / ((a - b - 1) * lcFrequency σ β)
    ∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ),
      TauCeti.IsFloquetRepresentation (modeJacobian σ β μ a b Λ) T P Q ∧
        P 0 = 1 ∧
        ∀ t, HasDerivAt P (modeJacobian σ β μ a b Λ t * P t - P t * Q) t := by
  intro T
  have hT : T ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hΩ
  exact TauCeti.exists_isFloquetRepresentation_of_continuous_periodic
    (continuous_modeJacobian σ β μ a b Λ) hT (modeJacobian_periodic σ β μ a b Λ hΩ)

/-- Predicate that `ν : ℂ` is a Floquet multiplier (eigenvalue of `C_α = M_α(T)`). -/
def IsFloquetMultiplier (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ) (T : ℝ) (ν : ℂ) : Prop :=
  ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ monodromyMatrix σ β μ a b Λ T *ᵥ v = ν • v

/-- Predicate that `ζ : ℂ` is a Floquet exponent over period `T` (`exp(ζ T)` is a Floquet
multiplier). -/
def IsFloquetExponent (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ) (T : ℝ) (ζ : ℂ) : Prop :=
  IsFloquetMultiplier σ β μ a b Λ T (Complex.exp (ζ * (T : ℂ)))

/-- Bloch–Floquet multiplier equivalence: `ν` is a Floquet multiplier over period `T` if and only
if `dx/dt = J_α(t) x` admits a nontrivial quasi-periodic solution `x(t + T) = ν x(t)`. -/
theorem exists_bloch_solution_iff_floquetMultiplier (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ)
    (hΩ : (a - b - 1) * lcFrequency σ β ≠ 0) (ν : ℂ) :
    let T := 2 * Real.pi / ((a - b - 1) * lcFrequency σ β)
    (∃ x : ℝ → Fin 2 → ℂ, x ≠ 0 ∧
        (∀ t, HasDerivAt x (modeJacobian σ β μ a b Λ t *ᵥ x t) t) ∧
        ∀ t, x (t + T) = ν • x t) ↔
      IsFloquetMultiplier σ β μ a b Λ T ν := by
  intro T
  dsimp [IsFloquetMultiplier, monodromyMatrix, fundamentalMatrix]
  exact TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex
    (continuous_modeJacobian σ β μ a b Λ) (modeJacobian_periodic σ β μ a b Λ hΩ) ν

end GeneralFloquet

/-! ### Exact Closed-Form Solution in the Equal-Exponent Case (`a = b`) -/

section EqualExponents

/-- When `a = b`, the mode Jacobian `J_α(t)` is lower-triangular
(`\eqref{eq:SLLinearmodelGraphaeqb}`) with `T₁(t) = μ_Re cos(ω t) + μ_Im sin(ω t)` and
`T₂(t) = μ_Im cos(ω t) - μ_Re sin(ω t)`. -/
theorem modeJacobian_eq_exponent (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) (t : ℝ) :
    let ω := lcFrequency σ β
    let T₁ := μ.re * Real.cos (ω * t) + μ.im * Real.sin (ω * t)
    let T₂ := μ.im * Real.cos (ω * t) - μ.re * Real.sin (ω * t)
    modeJacobian σ β μ a a Λ t =
      modeJacobian0 σ β +
        (((2 * a * lcAmplitude σ β ^ (2 * a - 1) : ℝ) : ℂ) * Λ) •
          Matrix.of fun (i j : Fin 2) ↦
            match i, j with
            | 0, 0 => (T₁ : ℂ)
            | 0, 1 => 0
            | 1, 0 => (T₂ : ℂ)
            | 1, 1 => 0 := by
  intro ω T₁ T₂
  have hT₁ : couplingCoeff1 μ a a ω t = T₁ := by
    simp [couplingCoeff1_def, Real.cos_neg, Real.sin_neg, T₁, sub_eq_add_neg]
  have hT₂ : couplingCoeff2 μ a a ω t = T₂ := by
    simp [couplingCoeff2_def, Real.cos_neg, Real.sin_neg, T₂, sub_eq_add_neg]
  have hp2 : a + a = 2 * a := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [modeJacobian_apply, hT₁, hT₂, hp2, ω] <;> ring

/-- Exponential phase integral in `\eqref{eq:rho_solution}` for `a = b` and `ω ≠ 0`. -/
noncomputable def eqExponentPhi (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) (t : ℝ) : ℂ :=
  let ω := lcFrequency σ β
  ((-2 * σ.re * t : ℝ) : ℂ) +
    2 * ((lcAmplitude σ β ^ (2 * a - 1) : ℝ) : ℂ) * Λ * ((a / ω : ℝ) : ℂ) *
      ((μ.re * Real.sin (ω * t) - μ.im * Real.cos (ω * t) + μ.im : ℝ) : ℂ)

/-- At `t = 0`, `eqExponentPhi` vanishes. -/
@[simp, grind =]
theorem eqExponentPhi_zero (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) :
    eqExponentPhi σ β μ a Λ 0 = 0 := by
  simp [eqExponentPhi]

/-- Time derivative of `eqExponentPhi` equals the `(0, 0)` entry of `modeJacobian σ β μ a a Λ t`
when `lcFrequency σ β ≠ 0`. -/
theorem hasDerivAt_eqExponentPhi (σ β μ : ℂ) (a : ℝ) (Λ : ℂ)
    (hω : lcFrequency σ β ≠ 0) (t : ℝ) :
    HasDerivAt (eqExponentPhi σ β μ a Λ) (modeJacobian σ β μ a a Λ t 0 0) t := by
  let ω := lcFrequency σ β
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hlin
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hlin
  have htrig : HasDerivAt
      (fun s : ℝ ↦ μ.re * Real.sin (ω * s) - μ.im * Real.cos (ω * s) + μ.im)
      (ω * (μ.re * Real.cos (ω * t) + μ.im * Real.sin (ω * t))) t := by
    have h1 := ((hsin.const_mul μ.re).sub (hcos.const_mul μ.im)).add_const μ.im
    refine h1.congr_deriv ?_
    ring
  have htrigC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t htrig
  have hterm2 := htrigC.const_mul
    (2 * ((lcAmplitude σ β ^ (2 * a - 1) : ℝ) : ℂ) * Λ * ((a / ω : ℝ) : ℂ))
  have hterm1 : HasDerivAt (fun s : ℝ ↦ ((-2 * σ.re * s : ℝ) : ℂ))
      ((-2 * σ.re : ℝ) : ℂ) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ -2 * σ.re * s) (-2 * σ.re) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * σ.re)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
  have htot := hterm1.add hterm2
  refine htot.congr_deriv ?_
  rw [modeJacobian_eq_exponent]
  simp only [Matrix.add_apply, modeJacobian0_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, ω]
  rw [Complex.ofRealCLM_apply]
  have hωC : ((lcFrequency σ β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  push_cast
  field_simp [hωC]

/-- Closed-form amplitude mode solution `ρ̂_α(t) = ρ̂_α(0) exp(eqExponentPhi(t))`
(`\eqref{eq:rho_solution}`). -/
noncomputable def rhoExactSol (σ β μ : ℂ) (a : ℝ) (Λ ρ₀ t : ℂ) : ℂ :=
  ρ₀ * Complex.exp (eqExponentPhi σ β μ a Λ t.re)

/-- Closed-form amplitude mode trajectory on `ℝ`: `t ↦ ρ₀ * exp(eqExponentPhi t)`. -/
noncomputable def rhoModeTraj (σ β μ : ℂ) (a : ℝ) (Λ ρ₀ : ℂ) (t : ℝ) : ℂ :=
  ρ₀ * Complex.exp (eqExponentPhi σ β μ a Λ t)

/-- Derivative of `rhoModeTraj`: `dρ̂_α/dt = (J_α(t))_{00} ρ̂_α(t)` (`\eqref{eq:rho_solution}`). -/
theorem hasDerivAt_rhoModeTraj (σ β μ : ℂ) (a : ℝ) (Λ ρ₀ : ℂ)
    (hω : lcFrequency σ β ≠ 0) (t : ℝ) :
    HasDerivAt (rhoModeTraj σ β μ a Λ ρ₀)
      (modeJacobian σ β μ a a Λ t 0 0 * rhoModeTraj σ β μ a Λ ρ₀ t) t := by
  have hexp := (Complex.hasDerivAt_exp _).comp t (hasDerivAt_eqExponentPhi σ β μ a Λ hω t)
  have hmul := hexp.const_mul ρ₀
  refine hmul.congr_deriv ?_
  dsimp [rhoModeTraj]
  ring

/-- Phase-coupling integral `Θ_α(t) = ∫_0^t (J_α(s))_{10} exp(eqExponentPhi(s)) ds`
(`\eqref{eq:dotthetaaeqb}`). -/
noncomputable def thetaCouplingIntegral (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t,
    modeJacobian σ β μ a a Λ s 1 0 * Complex.exp (eqExponentPhi σ β μ a Λ s)

/-- Continuity of the integrand of `thetaCouplingIntegral`. -/
theorem continuous_thetaCouplingIntegrand (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) :
    Continuous fun s : ℝ ↦
      modeJacobian σ β μ a a Λ s 1 0 * Complex.exp (eqExponentPhi σ β μ a Λ s) := by
  have hJ : Continuous fun s : ℝ ↦ modeJacobian σ β μ a a Λ s 1 0 :=
    (continuous_apply_apply 1 0).comp (continuous_modeJacobian σ β μ a a Λ)
  have hΦ : Continuous (eqExponentPhi σ β μ a Λ) := by
    unfold eqExponentPhi
    fun_prop
  exact hJ.mul (Complex.continuous_exp.comp hΦ)

/-- Derivative of `thetaCouplingIntegral`: `dΘ_α/dt = (J_α(t))_{10} exp(eqExponentPhi(t))`. -/
theorem hasDerivAt_thetaCouplingIntegral (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) (t : ℝ) :
    HasDerivAt (thetaCouplingIntegral σ β μ a Λ)
      (modeJacobian σ β μ a a Λ t 1 0 * Complex.exp (eqExponentPhi σ β μ a Λ t)) t := by
  have hc := continuous_thetaCouplingIntegrand σ β μ a Λ
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- Explicit triangular fundamental matrix for `a = b`. -/
noncomputable def triangularFundamentalMatrix (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => Complex.exp (eqExponentPhi σ β μ a Λ t)
    | 0, 1 => 0
    | 1, 0 => thetaCouplingIntegral σ β μ a Λ t
    | 1, 1 => 1

/-- Entrywise evaluation of `triangularFundamentalMatrix`. -/
@[simp, grind =]
theorem triangularFundamentalMatrix_apply (σ β μ : ℂ) (a : ℝ) (Λ : ℂ) (t : ℝ) (i j : Fin 2) :
    triangularFundamentalMatrix σ β μ a Λ t i j =
      match i, j with
      | 0, 0 => Complex.exp (eqExponentPhi σ β μ a Λ t)
      | 0, 1 => 0
      | 1, 0 => thetaCouplingIntegral σ β μ a Λ t
      | 1, 1 => 1 := rfl

/-- Exact equality `M_α(t) = triangularFundamentalMatrix(t)` for all `t : ℝ` when `a = b`
and `ω ≠ 0`. -/
theorem fundamentalMatrix_eq_exponent_formula (σ β μ : ℂ) (a : ℝ) (Λ : ℂ)
    (hω : lcFrequency σ β ≠ 0) (t : ℝ) :
    fundamentalMatrix σ β μ a a Λ t = triangularFundamentalMatrix σ β μ a Λ t := by
  have hcol : ∀ j : Fin 2, ∀ s : ℝ,
      HasDerivAt (fun τ ↦ triangularFundamentalMatrix σ β μ a Λ τ *ᵥ Pi.single j 1)
        (modeJacobian σ β μ a a Λ s *ᵥ
          (triangularFundamentalMatrix σ β μ a Λ s *ᵥ Pi.single j 1)) s := by
    intro j s
    fin_cases j
    · refine hasDerivAt_pi.2 fun i ↦ ?_
      fin_cases i
      · have hd := hasDerivAt_rhoModeTraj σ β μ a Λ 1 hω s
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rhoModeTraj]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rhoModeTraj]
      · have hd := hasDerivAt_thetaCouplingIntegral σ β μ a Λ s
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine hasDerivAt_pi.2 fun i ↦ ?_
      fin_cases i
      · have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) 0 s := hasDerivAt_const s 0
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · have hd : HasDerivAt (fun _ : ℝ ↦ (1 : ℂ)) 0 s := hasDerivAt_const s 1
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ext i j
  have heq := TauCeti.eq_dysonSeriesLeft_mulVec_complex
    (continuous_modeJacobian σ β μ a a Λ) (hcol j) t
  have h0 : triangularFundamentalMatrix σ β μ a Λ 0 *ᵥ Pi.single j 1 = Pi.single j 1 := by
    ext k
    fin_cases j <;> fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, thetaCouplingIntegral]
  rw [h0] at heq
  have hentry := congrFun heq i
  simpa [fundamentalMatrix, Matrix.mulVec_single, Matrix.mul_one] using hentry.symm

/-- **Exact lower-triangular monodromy matrix (`\eqref{eq:monodmataeqb}`)**: when `a = b`,
`ω ≠ 0`, and `T` is a period satisfying `sin(ω T) = 0` and `cos(ω T) = 1` (e.g. `T = 2π / |ω|`),
`C_α = [[e^{-2 σ_Re T}, 0], [Θ_α(T), 1]]`. -/
theorem monodromyMatrix_eq_exponent (σ β μ : ℂ) (a : ℝ) (Λ : ℂ)
    (hω : lcFrequency σ β ≠ 0) {T : ℝ}
    (hsin : Real.sin (lcFrequency σ β * T) = 0)
    (hcos : Real.cos (lcFrequency σ β * T) = 1) :
    monodromyMatrix σ β μ a a Λ T =
      Matrix.of fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => Complex.exp ((-2 * σ.re * T : ℝ) : ℂ)
        | 0, 1 => 0
        | 1, 0 => thetaCouplingIntegral σ β μ a Λ T
        | 1, 1 => 1 := by
  rw [monodromyMatrix, fundamentalMatrix_eq_exponent_formula σ β μ a Λ hω T]
  have hΦ : eqExponentPhi σ β μ a Λ T = ((-2 * σ.re * T : ℝ) : ℂ) := by
    simp [eqExponentPhi, hsin, hcos]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hΦ]

/-- **Floquet exponents for `a = b`**: `-2 σ_Re` and `0` are Floquet exponents of
`monodromyMatrix σ β μ a a Λ T` (`line 480`). -/
theorem floquetExponents_eq_exponent (σ β μ : ℂ) (a : ℝ) (Λ : ℂ)
    (hω : lcFrequency σ β ≠ 0) {T : ℝ}
    (hsin : Real.sin (lcFrequency σ β * T) = 0)
    (hcos : Real.cos (lcFrequency σ β * T) = 1) :
    IsFloquetExponent σ β μ a a Λ T ((-2 * σ.re : ℝ) : ℂ) ∧
      IsFloquetExponent σ β μ a a Λ T 0 := by
  have hC := monodromyMatrix_eq_exponent σ β μ a Λ hω hsin hcos
  constructor
  · have hexp_eq : Complex.exp (((-2 * σ.re : ℝ) : ℂ) * (T : ℂ)) =
        Complex.exp ((-2 * σ.re * T : ℝ) : ℂ) := by
      congr 1
      push_cast
      ring
    rw [IsFloquetExponent, IsFloquetMultiplier, hexp_eq]
    by_cases hden : Complex.exp ((-2 * σ.re * T : ℝ) : ℂ) - 1 = 0
    · refine ⟨![0, 1], fun h ↦ by simpa using congrFun h 1, ?_⟩
      have hexp1 : Complex.exp ((-2 * σ.re * T : ℝ) : ℂ) = 1 := sub_eq_zero.mp hden
      ext i
      fin_cases i
      · simp [hC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hC]
        simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, hexp1]
        simp
    · let θ := thetaCouplingIntegral σ β μ a Λ T
      let d := Complex.exp ((-2 * σ.re * T : ℝ) : ℂ) - 1
      refine ⟨![d, θ], fun h ↦ hden (by have := congrFun h 0; simpa [d] using this), ?_⟩
      ext i
      fin_cases i
      · simp [hC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [hC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, d, θ]
        ring
  · refine ⟨![0, 1], fun h ↦ by simpa using congrFun h 1, ?_⟩
    ext i
    fin_cases i <;>
      simp [hC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Iterated stroboscopic monodromy power `C_α^k` (`line 492`, repaired)**: for every `k : ℕ`,
`C_α^k = [[e^{-2 σ_Re k T}, 0], [Θ_α(T) (1 - e^{-2 σ_Re k T}) / (1 - e^{-2 σ_Re T}), 1]]`
whenever `e^{-2 σ_Re T} ≠ 1`. -/
theorem monodromyMatrix_pow_eq_exponent (σ β μ : ℂ) (a : ℝ) (Λ : ℂ)
    (hω : lcFrequency σ β ≠ 0) {T : ℝ}
    (hsin : Real.sin (lcFrequency σ β * T) = 0)
    (hcos : Real.cos (lcFrequency σ β * T) = 1)
    (hne : Complex.exp ((-2 * σ.re * T : ℝ) : ℂ) ≠ 1) (k : ℕ) :
    (monodromyMatrix σ β μ a a Λ T) ^ k =
      Matrix.of fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => Complex.exp ((-2 * σ.re * (k * T) : ℝ) : ℂ)
        | 0, 1 => 0
        | 1, 0 => thetaCouplingIntegral σ β μ a Λ T *
            ((1 - Complex.exp ((-2 * σ.re * (k * T) : ℝ) : ℂ)) /
              (1 - Complex.exp ((-2 * σ.re * T : ℝ) : ℂ)))
        | 1, 1 => 1 := by
  have hC := monodromyMatrix_eq_exponent σ β μ a Λ hω hsin hcos
  have hden : 1 - Complex.exp ((-2 * σ.re * T : ℝ) : ℂ) ≠ 0 := sub_ne_zero.mpr hne.symm
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, hC]
    have hexp_succ : Complex.exp ((-2 * σ.re * (((n + 1 : ℕ) : ℝ) * T) : ℝ) : ℂ) =
        Complex.exp ((-2 * σ.re * ((n : ℝ) * T) : ℝ) : ℂ) *
          Complex.exp ((-2 * σ.re * T : ℝ) : ℂ) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, zero_mul, add_zero]
      rw [hexp_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
      rw [hexp_succ]
      set e := Complex.exp ((-2 * σ.re * T : ℝ) : ℂ)
      set en := Complex.exp ((-2 * σ.re * ((n : ℝ) * T) : ℝ) : ℂ)
      set Θ := thetaCouplingIntegral σ β μ a Λ T
      have hden' : 1 - e ≠ 0 := hden
      field_simp [hden']
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Stroboscopic asymptotic phase locking (`\eqref{eq:concaeqb}`)**: when `a = b`, `ω ≠ 0`, and
`0 < σ_Re * T`, as `k → ∞` along stroboscopic multiples `k T`, the amplitude perturbation decays
exponentially (`ρ̂_α(k T) → 0`) and the phase perturbation converges to
`θ̂_α(0) + ρ̂_α(0) Θ_α(T) / (1 - e^{-2 σ_Re T})`. -/
theorem tendsto_stroboscopic_phase_locking (σ β μ : ℂ) (a : ℝ) (Λ ρ₀ θ₀ : ℂ)
    (hω : lcFrequency σ β ≠ 0) {T : ℝ} (hσT : 0 < σ.re * T)
    (hsin : Real.sin (lcFrequency σ β * T) = 0)
    (hcos : Real.cos (lcFrequency σ β * T) = 1) :
    Tendsto (fun k : ℕ ↦ ((monodromyMatrix σ β μ a a Λ T) ^ k *ᵥ ![ρ₀, θ₀]) 0)
      atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦ ((monodromyMatrix σ β μ a a Λ T) ^ k *ᵥ ![ρ₀, θ₀]) 1)
      atTop
      (𝓝 (θ₀ + ρ₀ * (thetaCouplingIntegral σ β μ a Λ T /
        (1 - Complex.exp ((-2 * σ.re * T : ℝ) : ℂ))))) := by
  have hne : Complex.exp ((-2 * σ.re * T : ℝ) : ℂ) ≠ 1 := by
    intro h1
    have hnorm := congrArg norm h1
    rw [Complex.norm_exp_ofReal, norm_one] at hnorm
    have hlt : Real.exp (-2 * σ.re * T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hexp_lim : Tendsto (fun k : ℕ ↦ Complex.exp ((-2 * σ.re * ((k : ℝ) * T) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun k : ℕ ↦ ‖Complex.exp ((-2 * σ.re * ((k : ℝ) * T) : ℝ) : ℂ)‖) =
        fun k : ℕ ↦ (Real.exp (-2 * σ.re * T)) ^ k := by
      ext k
      rw [Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [hnorm_eq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hpow := fun k : ℕ ↦
    monodromyMatrix_pow_eq_exponent σ β μ a Λ hω hsin hcos hne k
  constructor
  · have h0 : (fun k : ℕ ↦ ((monodromyMatrix σ β μ a a Λ T) ^ k *ᵥ ![ρ₀, θ₀]) 0) =
        fun k : ℕ ↦ Complex.exp ((-2 * σ.re * ((k : ℝ) * T) : ℝ) : ℂ) * ρ₀ := by
      ext k
      rw [hpow k]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0]
    simpa using hexp_lim.mul_const ρ₀
  · have h1 : (fun k : ℕ ↦ ((monodromyMatrix σ β μ a a Λ T) ^ k *ᵥ ![ρ₀, θ₀]) 1) =
        fun k : ℕ ↦ thetaCouplingIntegral σ β μ a Λ T *
          ((1 - Complex.exp ((-2 * σ.re * ((k : ℝ) * T) : ℝ) : ℂ)) /
            (1 - Complex.exp ((-2 * σ.re * T : ℝ) : ℂ))) * ρ₀ + θ₀ := by
      ext k
      rw [hpow k]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h1]
    have hnum : Tendsto (fun k : ℕ ↦ 1 - Complex.exp ((-2 * σ.re * ((k : ℝ) * T) : ℝ) : ℂ))
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hexp_lim
    have hquot : Tendsto
        (fun k : ℕ ↦ (1 - Complex.exp ((-2 * σ.re * ((k : ℝ) * T) : ℝ) : ℂ)) /
          (1 - Complex.exp ((-2 * σ.re * T : ℝ) : ℂ)))
        atTop (𝓝 (1 / (1 - Complex.exp ((-2 * σ.re * T : ℝ) : ℂ)))) := by
      simpa using hnum.div_const (1 - Complex.exp ((-2 * σ.re * T : ℝ) : ℂ))
    have hlim := ((hquot.const_mul (thetaCouplingIntegral σ β μ a Λ T)).mul_const ρ₀).add_const θ₀
    convert hlim using 2
    ring

end EqualExponents

end Papers.arxiv_2510_15658
