module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harpreet Singh, Malay K. Nandy, "Trapped
   string states in AdS$_5$ black hole geometry: A path toward Hawking radiation",
   arXiv:2507.07690 (v1), https://arxiv.org/abs/2507.07690. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.AnisotropicBasis.HermitePoly
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_07690.Hamiltonian
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.RingTheory.Polynomial.Hermite.Real

/-!
# Quantum String Dynamics, Near-Horizon Separation, and Hermite Oscillator Modes

Formalization of Sections 4 and 5 of *Trapped string states in AdS$_5$ black hole geometry: A
path toward Hawking radiation* (`arXiv:2507.07690v1`) under standard Lean axioms: canonical
quantization of `stringHamiltonian` (`waveEqSymbol`, `waveEqOp`), time and azimuthal separation
(`tSepOp`, `timeODE`, `phiSepOp`, `phiODE`) with complete sinusoidal general solutions (`timeSol`,
`phiSol`), near-`r₀` radial/angular separation (`nearTrappingOp`, `radialODE`, `angularODE`),
the effective radial potential Taylor expansion (`radialEffPot`, `alpha1`, `alpha2`, repaired
`alpha3`, and local source discrepancy on literal `alpha3Literal`), and reduction to the 1D quantum
harmonic oscillator and orthonormal Hermite eigenmodes (`wfApproxODE`, `shoShiftODE`, `shoODE`,
`radialEigenfn`).
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2507_07690

/-! ### 1. Quantum Wave Equation, Canonical Quantization, and Separation (§4) -/

/-- Canonical quantization symbol obtained from `waveEqOp` under `∂_q ↦ i p_q / ħ` (equivalently
`p_q ↦ -i ħ ∂_q` applied to `-stringHamiltonian`). -/
def waveEqSymbol (α' ħ k : ℝ) (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4))
    (p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) : ℂ :=
  ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
      (((f (q 1) : ℝ) : ℂ) * (I * (p (EuclideanSpace.single 1 1) : ℂ) / (ħ : ℂ)) ^ 2 +
        ((q 1 ^ 2 : ℝ) : ℂ)⁻¹ * (I * (p (EuclideanSpace.single 2 1) : ℂ) / (ħ : ℂ)) ^ 2 +
        ((q 1 ^ 2 * Real.cos (q 2) ^ 2 : ℝ) : ℂ)⁻¹ *
          (I * (p (EuclideanSpace.single 3 1) : ℂ) / (ħ : ℂ)) ^ 2 -
        ((f (q 1) : ℝ) : ℂ)⁻¹ * (I * (p (EuclideanSpace.single 0 1) : ℂ) / (ħ : ℂ)) ^ 2) -
    ((1 / (4 * Real.pi * α') * k ^ 2 * q 1 ^ 2 * Real.sin (q 2) ^ 2 : ℝ) : ℂ)

theorem waveEqSymbol_def (α' ħ k : ℝ) (f : ℝ → ℝ) : waveEqSymbol α' ħ k f = fun q p ↦
    ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * (((f (q 1) : ℝ) : ℂ) *
      (I * (p (EuclideanSpace.single 1 1) : ℂ) / (ħ : ℂ)) ^ 2 + ((q 1 ^ 2 : ℝ) : ℂ)⁻¹ *
      (I * (p (EuclideanSpace.single 2 1) : ℂ) / (ħ : ℂ)) ^ 2 + ((q 1 ^ 2 *
      Real.cos (q 2) ^ 2 : ℝ) : ℂ)⁻¹ * (I * (p (EuclideanSpace.single 3 1) : ℂ) / (ħ : ℂ)) ^ 2 -
      ((f (q 1) : ℝ) : ℂ)⁻¹ * (I * (p (EuclideanSpace.single 0 1) : ℂ) / (ħ : ℂ)) ^ 2) -
      ((1 / (4 * Real.pi * α') * k ^ 2 * q 1 ^ 2 * Real.sin (q 2) ^ 2 : ℝ) : ℂ) := by rfl

@[simp] theorem waveEqSymbol_apply (α' ħ k : ℝ) (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4))
    (p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) : waveEqSymbol α' ħ k f q p =
    ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * (((f (q 1) : ℝ) : ℂ) *
      (I * (p (EuclideanSpace.single 1 1) : ℂ) / (ħ : ℂ)) ^ 2 + ((q 1 ^ 2 : ℝ) : ℂ)⁻¹ *
      (I * (p (EuclideanSpace.single 2 1) : ℂ) / (ħ : ℂ)) ^ 2 + ((q 1 ^ 2 *
      Real.cos (q 2) ^ 2 : ℝ) : ℂ)⁻¹ * (I * (p (EuclideanSpace.single 3 1) : ℂ) / (ħ : ℂ)) ^ 2 -
      ((f (q 1) : ℝ) : ℂ)⁻¹ * (I * (p (EuclideanSpace.single 0 1) : ℂ) / (ħ : ℂ)) ^ 2) -
      ((1 / (4 * Real.pi * α') * k ^ 2 * q 1 ^ 2 * Real.sin (q 2) ^ 2 : ℝ) : ℂ) := by rfl

/-- For `ħ ≠ 0`, `waveEqSymbol` equals `-stringHamiltonian` coerced to `ℂ`. -/
theorem waveEqSymbol_eq_neg_stringHamiltonian {α' ħ k : ℝ} (hħ : ħ ≠ 0) (f : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) (p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) :
    waveEqSymbol α' ħ k f q p = -((stringHamiltonian α' k f q p : ℝ) : ℂ) := by
  rw [waveEqSymbol_apply, stringHamiltonian_apply]
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hterm (x : ℝ) : (I * (x : ℂ) / (ħ : ℂ)) ^ 2 = -(((x : ℂ) ^ 2) / (ħ : ℂ) ^ 2) := by
    rw [div_pow, mul_pow, I_sq]; ring
  simp only [hterm, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [hħc]
  ring

/-- String Schrödinger wave operator in coordinate representation (Eq. (22)). -/
def waveEqOp (α' ħ k : ℝ) (f : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ) (r θ φ t : ℝ) : ℂ :=
  ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
      (((f r : ℝ) : ℂ) * deriv (deriv fun r' ↦ Ψ r' θ φ t) r +
        ((r ^ 2 : ℝ) : ℂ)⁻¹ * deriv (deriv fun θ' ↦ Ψ r θ' φ t) θ +
        ((r ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ)⁻¹ * deriv (deriv fun φ' ↦ Ψ r θ φ' t) φ -
        ((f r : ℝ) : ℂ)⁻¹ * deriv (deriv fun t' ↦ Ψ r θ φ t') t) -
    ((1 / (4 * Real.pi * α') * k ^ 2 * r ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) * Ψ r θ φ t

theorem waveEqOp_def (α' ħ k : ℝ) (f : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ) :
    waveEqOp α' ħ k f Ψ = fun r θ φ t ↦ ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
      (((f r : ℝ) : ℂ) * deriv (deriv fun r' ↦ Ψ r' θ φ t) r + ((r ^ 2 : ℝ) : ℂ)⁻¹ *
        deriv (deriv fun θ' ↦ Ψ r θ' φ t) θ + ((r ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ)⁻¹ *
        deriv (deriv fun φ' ↦ Ψ r θ φ' t) φ - ((f r : ℝ) : ℂ)⁻¹ *
        deriv (deriv fun t' ↦ Ψ r θ φ t') t) -
      ((1 / (4 * Real.pi * α') * k ^ 2 * r ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) * Ψ r θ φ t := by rfl

@[simp] theorem waveEqOp_apply (α' ħ k : ℝ) (f : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ)
    (r θ φ t : ℝ) : waveEqOp α' ħ k f Ψ r θ φ t = ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
      (((f r : ℝ) : ℂ) * deriv (deriv fun r' ↦ Ψ r' θ φ t) r + ((r ^ 2 : ℝ) : ℂ)⁻¹ *
        deriv (deriv fun θ' ↦ Ψ r θ' φ t) θ + ((r ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ)⁻¹ *
        deriv (deriv fun φ' ↦ Ψ r θ φ' t) φ - ((f r : ℝ) : ℂ)⁻¹ *
        deriv (deriv fun t' ↦ Ψ r θ φ t') t) -
      ((1 / (4 * Real.pi * α') * k ^ 2 * r ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) * Ψ r θ φ t := by rfl

private theorem hasDerivAt_ofReal_mul (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a * (y : ℂ) + b) a x := by
  have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  simpa only [mul_one] using (hid.const_mul a).add_const b

private theorem hasDerivAt_cexp_ofReal_mul (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (a * (y : ℂ) + b))
      (Complex.exp (a * (x : ℂ) + b) * a) x :=
  (hasDerivAt_ofReal_mul a b x).cexp

private theorem deriv_cexp_linear (a b : ℂ) :
    (deriv fun x : ℝ ↦ Complex.exp (a * (x : ℂ) + b)) =
      fun x : ℝ ↦ a * Complex.exp (a * (x : ℂ) + b) :=
  funext fun x ↦ by rw [(hasDerivAt_cexp_ofReal_mul a b x).deriv, mul_comm]

private theorem deriv_deriv_cexp_linear (a b : ℂ) (x : ℝ) :
    deriv (deriv fun y : ℝ ↦ Complex.exp (a * (y : ℂ) + b)) x =
      a ^ 2 * Complex.exp (a * (x : ℂ) + b) := by
  rw [deriv_cexp_linear, deriv_const_mul_field, deriv_cexp_linear]; ring

/-- Canonical quantization action of `-i ħ ∂_q` on the plane wave
`exp (i (p₀ t + p₁ r + p₂ θ + p₃ φ) / ħ)` recovers the classical momenta `(p₀, p₁, p₂, p₃)`. -/
theorem neg_I_mul_hbar_deriv_planeWave {ħ : ℝ} (hħ : ħ ≠ 0)
    (p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) (r θ φ t : ℝ) :
    let p₀ : ℂ := p (EuclideanSpace.single 0 1)
    let p₁ : ℂ := p (EuclideanSpace.single 1 1)
    let p₂ : ℂ := p (EuclideanSpace.single 2 1)
    let p₃ : ℂ := p (EuclideanSpace.single 3 1)
    let Ψ : ℝ → ℝ → ℝ → ℝ → ℂ := fun r' θ' φ' t' ↦
      Complex.exp (I * (p₀ * (t' : ℂ) + p₁ * (r' : ℂ) + p₂ * (θ' : ℂ) + p₃ * (φ' : ℂ)) /
        (ħ : ℂ));
    -I * (ħ : ℂ) * deriv (fun t' ↦ Ψ r θ φ t') t = p₀ * Ψ r θ φ t ∧
    -I * (ħ : ℂ) * deriv (fun r' ↦ Ψ r' θ φ t) r = p₁ * Ψ r θ φ t ∧
    -I * (ħ : ℂ) * deriv (fun θ' ↦ Ψ r θ' φ t) θ = p₂ * Ψ r θ φ t ∧
    -I * (ħ : ℂ) * deriv (fun φ' ↦ Ψ r θ φ' t) φ = p₃ * Ψ r θ φ t := by
  intro p₀ p₁ p₂ p₃ Ψ
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hΨ : ∀ r' θ' φ' t' : ℝ, Ψ r' θ' φ' t' = Complex.exp (I * p₀ / ħ * (t' : ℂ) +
      (I * p₁ / ħ * (r' : ℂ) + I * p₂ / ħ * (θ' : ℂ) + I * p₃ / ħ * (φ' : ℂ))) := by
    intro r' θ' φ' t'; dsimp [Ψ]; congr 1; ring
  have hr_eq : (fun r' : ℝ ↦ Ψ r' θ φ t) = fun r' : ℝ ↦ Complex.exp (I * p₁ / ħ * (r' : ℂ) +
      (I * p₀ / ħ * (t : ℂ) + I * p₂ / ħ * (θ : ℂ) + I * p₃ / ħ * (φ : ℂ))) := by
    ext r'; rw [hΨ]; congr 1; ring
  have hθ_eq : (fun θ' : ℝ ↦ Ψ r θ' φ t) = fun θ' : ℝ ↦ Complex.exp (I * p₂ / ħ * (θ' : ℂ) +
      (I * p₀ / ħ * (t : ℂ) + I * p₁ / ħ * (r : ℂ) + I * p₃ / ħ * (φ : ℂ))) := by
    ext θ'; rw [hΨ]; congr 1; ring
  have hφ_eq : (fun φ' : ℝ ↦ Ψ r θ φ' t) = fun φ' : ℝ ↦ Complex.exp (I * p₃ / ħ * (φ' : ℂ) +
      (I * p₀ / ħ * (t : ℂ) + I * p₁ / ħ * (r : ℂ) + I * p₂ / ħ * (θ : ℂ))) := by
    ext φ'; rw [hΨ]; congr 1; ring
  have ht_eq : (fun t' : ℝ ↦ Ψ r θ φ t') = fun t' : ℝ ↦ Complex.exp (I * p₀ / ħ * (t' : ℂ) +
      (I * p₁ / ħ * (r : ℂ) + I * p₂ / ħ * (θ : ℂ) + I * p₃ / ħ * (φ : ℂ))) := by
    ext t'; rw [hΨ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht_eq, deriv_cexp_linear]; dsimp only; rw [← congrFun ht_eq t]
    field_simp [hħc]; linear_combination -(p₀ * Ψ r θ φ t) * I_sq
  · rw [hr_eq, deriv_cexp_linear]; dsimp only; rw [← congrFun hr_eq r]
    field_simp [hħc]; linear_combination -(p₁ * Ψ r θ φ t) * I_sq
  · rw [hθ_eq, deriv_cexp_linear]; dsimp only; rw [← congrFun hθ_eq θ]
    field_simp [hħc]; linear_combination -(p₂ * Ψ r θ φ t) * I_sq
  · rw [hφ_eq, deriv_cexp_linear]; dsimp only; rw [← congrFun hφ_eq φ]
    field_simp [hħc]; linear_combination -(p₃ * Ψ r θ φ t) * I_sq

/-- Action of `waveEqOp` on a plane wave equals multiplication by `waveEqSymbol`, hence by
`-(stringHamiltonian : ℂ)`. -/
theorem waveEqOp_planeWave {α' ħ k : ℝ} (hħ : ħ ≠ 0) (f : ℝ → ℝ)
    (p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) (r θ φ t : ℝ) :
    let p₀ : ℂ := p (EuclideanSpace.single 0 1)
    let p₁ : ℂ := p (EuclideanSpace.single 1 1)
    let p₂ : ℂ := p (EuclideanSpace.single 2 1)
    let p₃ : ℂ := p (EuclideanSpace.single 3 1)
    let Ψ : ℝ → ℝ → ℝ → ℝ → ℂ := fun r' θ' φ' t' ↦
      Complex.exp (I * (p₀ * (t' : ℂ) + p₁ * (r' : ℂ) + p₂ * (θ' : ℂ) + p₃ * (φ' : ℂ)) /
        (ħ : ℂ));
    waveEqOp α' ħ k f Ψ r θ φ t =
        waveEqSymbol α' ħ k f (WithLp.toLp 2 ![t, r, θ, φ]) p * Ψ r θ φ t ∧
      waveEqOp α' ħ k f Ψ r θ φ t =
        -((stringHamiltonian α' k f (WithLp.toLp 2 ![t, r, θ, φ]) p : ℝ) : ℂ) * Ψ r θ φ t := by
  intro p₀ p₁ p₂ p₃ Ψ
  have hΨ : ∀ r' θ' φ' t' : ℝ, Ψ r' θ' φ' t' = Complex.exp (I * p₀ / ħ * (t' : ℂ) +
      (I * p₁ / ħ * (r' : ℂ) + I * p₂ / ħ * (θ' : ℂ) + I * p₃ / ħ * (φ' : ℂ))) := by
    intro r' θ' φ' t'; dsimp [Ψ]; congr 1; ring
  have hr_eq : (fun r' : ℝ ↦ Ψ r' θ φ t) = fun r' : ℝ ↦ Complex.exp (I * p₁ / ħ * (r' : ℂ) +
      (I * p₀ / ħ * (t : ℂ) + I * p₂ / ħ * (θ : ℂ) + I * p₃ / ħ * (φ : ℂ))) := by
    ext r'; rw [hΨ]; congr 1; ring
  have hθ_eq : (fun θ' : ℝ ↦ Ψ r θ' φ t) = fun θ' : ℝ ↦ Complex.exp (I * p₂ / ħ * (θ' : ℂ) +
      (I * p₀ / ħ * (t : ℂ) + I * p₁ / ħ * (r : ℂ) + I * p₃ / ħ * (φ : ℂ))) := by
    ext θ'; rw [hΨ]; congr 1; ring
  have hφ_eq : (fun φ' : ℝ ↦ Ψ r θ φ' t) = fun φ' : ℝ ↦ Complex.exp (I * p₃ / ħ * (φ' : ℂ) +
      (I * p₀ / ħ * (t : ℂ) + I * p₁ / ħ * (r : ℂ) + I * p₂ / ħ * (θ : ℂ))) := by
    ext φ'; rw [hΨ]; congr 1; ring
  have ht_eq : (fun t' : ℝ ↦ Ψ r θ φ t') = fun t' : ℝ ↦ Complex.exp (I * p₀ / ħ * (t' : ℂ) +
      (I * p₁ / ħ * (r : ℂ) + I * p₂ / ħ * (θ : ℂ) + I * p₃ / ħ * (φ : ℂ))) := by
    ext t'; rw [hΨ]
  have hsym : waveEqOp α' ħ k f Ψ r θ φ t =
      waveEqSymbol α' ħ k f (WithLp.toLp 2 ![t, r, θ, φ]) p * Ψ r θ φ t := by
    rw [waveEqOp_apply, waveEqSymbol_apply]
    rw [hr_eq, deriv_deriv_cexp_linear, ← congrFun hr_eq r]
    rw [hθ_eq, deriv_deriv_cexp_linear, ← congrFun hθ_eq θ]
    rw [hφ_eq, deriv_deriv_cexp_linear, ← congrFun hφ_eq φ]
    rw [ht_eq, deriv_deriv_cexp_linear, ← congrFun ht_eq t]
    dsimp [p₀, p₁, p₂, p₃]; ring
  exact ⟨hsym, hsym.trans (by rw [waveEqSymbol_eq_neg_stringHamiltonian hħ])⟩

/-- Spatial wave operator after separating time (Eq. (23)). -/
def tSepOp (α' ħ k ε : ℝ) (f : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
      (((f r ^ 2 : ℝ) : ℂ) * deriv (deriv fun r' ↦ ψ r' θ φ) r +
        ((f r / r ^ 2 : ℝ) : ℂ) * deriv (deriv fun θ' ↦ ψ r θ' φ) θ +
        ((f r / (r ^ 2 * Real.cos θ ^ 2) : ℝ) : ℂ) * deriv (deriv fun φ' ↦ ψ r θ φ') φ) -
    ((k ^ 2 / (4 * Real.pi * α') * r ^ 2 * f r * Real.sin θ ^ 2 : ℝ) : ℂ) * ψ r θ φ +
    ((ε ^ 2 : ℝ) : ℂ) * ψ r θ φ

theorem tSepOp_def (α' ħ k ε : ℝ) (f : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) : tSepOp α' ħ k ε f ψ =
    fun r θ φ ↦ ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * (((f r ^ 2 : ℝ) : ℂ) *
      deriv (deriv fun r' ↦ ψ r' θ φ) r + ((f r / r ^ 2 : ℝ) : ℂ) *
      deriv (deriv fun θ' ↦ ψ r θ' φ) θ + ((f r / (r ^ 2 * Real.cos θ ^ 2) : ℝ) : ℂ) *
      deriv (deriv fun φ' ↦ ψ r θ φ') φ) - ((k ^ 2 / (4 * Real.pi * α') * r ^ 2 * f r *
      Real.sin θ ^ 2 : ℝ) : ℂ) * ψ r θ φ + ((ε ^ 2 : ℝ) : ℂ) * ψ r θ φ := by rfl

@[simp] theorem tSepOp_apply (α' ħ k ε : ℝ) (f : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    tSepOp α' ħ k ε f ψ r θ φ = ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * (((f r ^ 2 : ℝ) : ℂ) *
      deriv (deriv fun r' ↦ ψ r' θ φ) r + ((f r / r ^ 2 : ℝ) : ℂ) *
      deriv (deriv fun θ' ↦ ψ r θ' φ) θ + ((f r / (r ^ 2 * Real.cos θ ^ 2) : ℝ) : ℂ) *
      deriv (deriv fun φ' ↦ ψ r θ φ') φ) - ((k ^ 2 / (4 * Real.pi * α') * r ^ 2 * f r *
      Real.sin θ ^ 2 : ℝ) : ℂ) * ψ r θ φ + ((ε ^ 2 : ℝ) : ℂ) * ψ r θ φ := by rfl

/-- Time-coordinate ODE operator `(∂_t^2 + ε^2 / (π α' ħ^2)) T` (Eq. (24)). -/
def timeODE (α' ħ ε : ℝ) (T : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (deriv T) t + ((ε ^ 2 / (Real.pi * α' * ħ ^ 2) : ℝ) : ℂ) * T t

theorem timeODE_def (α' ħ ε : ℝ) (T : ℝ → ℂ) : timeODE α' ħ ε T =
    fun t ↦ deriv (deriv T) t + ((ε ^ 2 / (Real.pi * α' * ħ ^ 2) : ℝ) : ℂ) * T t := by rfl

@[simp] theorem timeODE_apply (α' ħ ε : ℝ) (T : ℝ → ℂ) (t : ℝ) : timeODE α' ħ ε T t =
    deriv (deriv T) t + ((ε ^ 2 / (Real.pi * α' * ħ ^ 2) : ℝ) : ℂ) * T t := by rfl

private theorem deriv_deriv_mul_const_complex (g : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    deriv (deriv fun y ↦ g y * c) x = deriv (deriv g) x * c := by
  simp only [deriv_mul_const_field']

private theorem deriv_deriv_const_mul_complex (c : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    deriv (deriv fun y ↦ c * g y) x = c * deriv (deriv g) x := by
  simp only [deriv_const_mul_field']

/-- Exact algebraic separation identity for `Ψ(r, θ, φ, t) = ψ(r, θ, φ) * T(t)`. -/
theorem waveEqOp_sep_time_identity {α' ħ : ℝ} (hα : α' ≠ 0) (hħ : ħ ≠ 0) {k ε : ℝ}
    {f : ℝ → ℝ} (ψ : ℝ → ℝ → ℝ → ℂ) (T : ℝ → ℂ) (r θ φ t : ℝ) (hf : f r ≠ 0) :
    (f r : ℂ) * waveEqOp α' ħ k f (fun r' θ' φ' t' ↦ ψ r' θ' φ' * T t') r θ φ t =
      T t * tSepOp α' ħ k ε f ψ r θ φ -
        ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * ψ r θ φ * timeODE α' ħ ε T t := by
  have hfc : (f r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hαc : (α' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  rw [waveEqOp_apply, tSepOp_apply, timeODE_apply]
  rw [deriv_deriv_mul_const_complex (fun r' ↦ ψ r' θ φ) (T t) r]
  rw [deriv_deriv_mul_const_complex (fun θ' ↦ ψ r θ' φ) (T t) θ]
  rw [deriv_deriv_mul_const_complex (fun φ' ↦ ψ r θ φ') (T t) φ]
  rw [deriv_deriv_const_mul_complex (ψ r θ φ) T t]
  push_cast
  field_simp [hfc, hπc, hαc, hħc]
  ring

/-- Separated solutions `ψ` of Eq. (23) and `T` of Eq. (24) form a solution `ψ * T`
of Eq. (22). -/
theorem waveEqOp_sep_time {α' ħ : ℝ} (hα : α' ≠ 0) (hħ : ħ ≠ 0) {k ε : ℝ}
    {f : ℝ → ℝ} {r θ φ t : ℝ} (hf : f r ≠ 0) {ψ : ℝ → ℝ → ℝ → ℂ} {T : ℝ → ℂ}
    (hψ : tSepOp α' ħ k ε f ψ r θ φ = 0) (hT : timeODE α' ħ ε T t = 0) :
    waveEqOp α' ħ k f (fun r' θ' φ' t' ↦ ψ r' θ' φ' * T t') r θ φ t = 0 := by
  have hid := waveEqOp_sep_time_identity hα hħ ψ T r θ φ t hf (k := k) (ε := ε)
  rw [hψ, hT, mul_zero, mul_zero, sub_self, mul_eq_zero] at hid
  exact hid.resolve_left (Complex.ofReal_ne_zero.mpr hf)

/-- Converse time separation on nonvanishing points: if `ψ * T` solves Eq. (22), then
`tSepOp / ψ = π α' ħ^2 * (timeODE / T)` and `tSepOp = 0 ↔ timeODE = 0`. -/
theorem waveEqOp_sep_time_converse {α' ħ : ℝ} (hα : α' ≠ 0) (hħ : ħ ≠ 0) {k ε : ℝ}
    {f : ℝ → ℝ} {r θ φ t : ℝ} (hf : f r ≠ 0) {ψ : ℝ → ℝ → ℝ → ℂ} {T : ℝ → ℂ}
    (hψ0 : ψ r θ φ ≠ 0) (hT0 : T t ≠ 0)
    (hΨ : waveEqOp α' ħ k f (fun r' θ' φ' t' ↦ ψ r' θ' φ' * T t') r θ φ t = 0) :
    tSepOp α' ħ k ε f ψ r θ φ / ψ r θ φ =
        ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * (timeODE α' ħ ε T t / T t) ∧
      (tSepOp α' ħ k ε f ψ r θ φ = 0 ↔ timeODE α' ħ ε T t = 0) := by
  have hid := waveEqOp_sep_time_identity hα hħ ψ T r θ φ t hf (k := k) (ε := ε)
  rw [hΨ, mul_zero] at hid
  have hc : ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hα) (pow_ne_zero 2 hħ))
  have hrat : tSepOp α' ħ k ε f ψ r θ φ / ψ r θ φ =
      ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * (timeODE α' ħ ε T t / T t) := by
    field_simp [hψ0, hT0]; linear_combination -hid
  refine ⟨hrat, ?_⟩
  have hiff : tSepOp α' ħ k ε f ψ r θ φ / ψ r θ φ = 0 ↔
      ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * (timeODE α' ħ ε T t / T t) = 0 := by rw [hrat]
  simpa only [div_eq_zero_iff, mul_eq_zero, hc, hψ0, hT0, false_or, or_false] using hiff

/-- General sinusoidal time solution (Eq. (25)). -/
def timeSol (α' ħ ε : ℝ) (C₁ C₂ : ℂ) (t : ℝ) : ℂ :=
  C₁ * Complex.exp (I * (ε : ℂ) * (t : ℂ) / ((ħ : ℂ) * (Real.sqrt (Real.pi * α') : ℂ))) +
    C₂ * Complex.exp (-I * (ε : ℂ) * (t : ℂ) / ((ħ : ℂ) * (Real.sqrt (Real.pi * α') : ℂ)))

theorem timeSol_def (α' ħ ε : ℝ) (C₁ C₂ : ℂ) : timeSol α' ħ ε C₁ C₂ = fun t : ℝ ↦
    C₁ * Complex.exp (I * (ε : ℂ) * (t : ℂ) / ((ħ : ℂ) * (Real.sqrt (Real.pi * α') : ℂ))) +
      C₂ * Complex.exp (-I * (ε : ℂ) * (t : ℂ) /
        ((ħ : ℂ) * (Real.sqrt (Real.pi * α') : ℂ))) := by rfl

@[simp] theorem timeSol_apply (α' ħ ε : ℝ) (C₁ C₂ : ℂ) (t : ℝ) : timeSol α' ħ ε C₁ C₂ t =
    C₁ * Complex.exp (I * (ε : ℂ) * (t : ℂ) / ((ħ : ℂ) * (Real.sqrt (Real.pi * α') : ℂ))) +
      C₂ * Complex.exp (-I * (ε : ℂ) * (t : ℂ) /
        ((ħ : ℂ) * (Real.sqrt (Real.pi * α') : ℂ))) := by rfl

private theorem complex_osc_sol (ω : ℝ) (C₁ C₂ : ℂ) (x : ℝ) :
    let u : ℝ → ℂ := fun t ↦ C₁ * Complex.exp (I * (ω : ℂ) * (t : ℂ)) +
      C₂ * Complex.exp (-I * (ω : ℂ) * (t : ℂ))
    deriv (deriv u) x + ((ω ^ 2 : ℝ) : ℂ) * u x = 0 := by
  intro u
  have hu1 : (fun t : ℝ ↦ C₁ * Complex.exp (I * (ω : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ C₁ * Complex.exp (I * (ω : ℂ) * (t : ℂ) + 0) := by ext t; simp
  have hu2 : (fun t : ℝ ↦ C₂ * Complex.exp (-I * (ω : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ C₂ * Complex.exp (-I * (ω : ℂ) * (t : ℂ) + 0) := by ext t; simp
  have hd1 (t : ℝ) : DifferentiableAt ℝ
      (fun s : ℝ ↦ C₁ * Complex.exp (I * (ω : ℂ) * (s : ℂ))) t := by
    rw [hu1]; exact ((hasDerivAt_cexp_ofReal_mul (I * (ω : ℂ)) 0 t).const_mul C₁).differentiableAt
  have hd2 (t : ℝ) : DifferentiableAt ℝ
      (fun s : ℝ ↦ C₂ * Complex.exp (-I * (ω : ℂ) * (s : ℂ))) t := by
    rw [hu2]
    exact ((hasDerivAt_cexp_ofReal_mul (-I * (ω : ℂ)) 0 t).const_mul C₂).differentiableAt
  have hd_add : deriv u = (deriv fun t : ℝ ↦ C₁ * Complex.exp (I * (ω : ℂ) * (t : ℂ))) +
      (deriv fun t : ℝ ↦ C₂ * Complex.exp (-I * (ω : ℂ) * (t : ℂ))) :=
    funext fun t ↦ deriv_add (hd1 t) (hd2 t)
  have hd1' : DifferentiableAt ℝ
      (deriv fun t : ℝ ↦ C₁ * Complex.exp (I * (ω : ℂ) * (t : ℂ))) x := by
    rw [hu1]; simp only [deriv_const_mul_field', deriv_cexp_linear]
    have heq : (fun y : ℝ ↦ C₁ * (I * (ω : ℂ) * Complex.exp (I * (ω : ℂ) * (y : ℂ) + 0))) =
        fun y : ℝ ↦ (C₁ * (I * (ω : ℂ))) * Complex.exp (I * (ω : ℂ) * (y : ℂ) + 0) := by
      ext y; ring
    rw [heq]
    exact ((hasDerivAt_cexp_ofReal_mul (I * (ω : ℂ)) 0 x).const_mul
      (C₁ * (I * (ω : ℂ)))).differentiableAt
  have hd2' : DifferentiableAt ℝ
      (deriv fun t : ℝ ↦ C₂ * Complex.exp (-I * (ω : ℂ) * (t : ℂ))) x := by
    rw [hu2]; simp only [deriv_const_mul_field', deriv_cexp_linear]
    have heq : (fun y : ℝ ↦ C₂ * (-I * (ω : ℂ) * Complex.exp (-I * (ω : ℂ) * (y : ℂ) + 0))) =
        fun y : ℝ ↦ (C₂ * (-I * (ω : ℂ))) * Complex.exp (-I * (ω : ℂ) * (y : ℂ) + 0) := by
      ext y; ring
    rw [heq]
    exact ((hasDerivAt_cexp_ofReal_mul (-I * (ω : ℂ)) 0 x).const_mul
      (C₂ * (-I * (ω : ℂ)))).differentiableAt
  have hd_sum : deriv (deriv u) x =
      deriv (deriv fun t : ℝ ↦ C₁ * Complex.exp (I * (ω : ℂ) * (t : ℂ))) x +
        deriv (deriv fun t : ℝ ↦ C₂ * Complex.exp (-I * (ω : ℂ) * (t : ℂ))) x := by
    rw [hd_add]; exact deriv_add hd1' hd2'
  rw [hd_sum, hu1, hu2, deriv_deriv_const_mul_complex, deriv_deriv_const_mul_complex,
    deriv_deriv_cexp_linear, deriv_deriv_cexp_linear]
  dsimp [u]; simp only [add_zero, Complex.ofReal_pow]
  have hi2 : I ^ 2 = -1 := I_sq
  linear_combination (C₁ * Complex.exp (I * (ω : ℂ) * (x : ℂ)) * (ω : ℂ) ^ 2 +
    C₂ * Complex.exp (-I * (ω : ℂ) * (x : ℂ)) * (ω : ℂ) ^ 2) * hi2

private theorem eq_complex_osc_sol_of_ode {ω : ℝ} (hω : ω ≠ 0) {u : ℝ → ℂ}
    (hu : ∀ t : ℝ, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t ∧
      deriv (deriv u) t + ((ω ^ 2 : ℝ) : ℂ) * u t = 0) :
    ∃! p : ℂ × ℂ, ∀ t : ℝ,
      u t = p.1 * Complex.exp (I * (ω : ℂ) * (t : ℂ)) +
        p.2 * Complex.exp (-I * (ω : ℂ) * (t : ℂ)) := by
  let w : ℂ := (ω : ℂ)
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  let g₁ : ℝ → ℂ := fun t ↦ Complex.exp (-I * w * (t : ℂ)) * (deriv u t + I * w * u t)
  let g₂ : ℝ → ℂ := fun t ↦ Complex.exp (I * w * (t : ℂ)) * (deriv u t - I * w * u t)
  have hg₁ : ∀ t, HasDerivAt g₁ 0 t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-I * w * (s : ℂ)))
        (Complex.exp (-I * w * (t : ℂ)) * (-I * w)) t := by
      simpa only [add_zero] using hasDerivAt_cexp_ofReal_mul (-I * w) 0 t
    have hlin : HasDerivAt (fun s : ℝ ↦ deriv u s + I * w * u s)
        (deriv (deriv u) t + I * w * deriv u t) t :=
      (hu t).2.1.hasDerivAt.add ((hu t).1.hasDerivAt.const_mul (I * w))
    refine (hexp.mul hlin).congr_deriv ?_
    have hode := (hu t).2.2; push_cast at hode; have hi2 : I ^ 2 = -1 := I_sq
    linear_combination Complex.exp (-I * w * (t : ℂ)) * hode -
      Complex.exp (-I * w * (t : ℂ)) * w ^ 2 * u t * hi2
  have hg₂ : ∀ t, HasDerivAt g₂ 0 t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (I * w * (s : ℂ)))
        (Complex.exp (I * w * (t : ℂ)) * (I * w)) t := by
      simpa only [add_zero] using hasDerivAt_cexp_ofReal_mul (I * w) 0 t
    have hlin : HasDerivAt (fun s : ℝ ↦ deriv u s - I * w * u s)
        (deriv (deriv u) t - I * w * deriv u t) t :=
      (hu t).2.1.hasDerivAt.sub ((hu t).1.hasDerivAt.const_mul (I * w))
    refine (hexp.mul hlin).congr_deriv ?_
    have hode := (hu t).2.2; push_cast at hode; have hi2 : I ^ 2 = -1 := I_sq
    linear_combination Complex.exp (I * w * (t : ℂ)) * hode -
      Complex.exp (I * w * (t : ℂ)) * w ^ 2 * u t * hi2
  have hg₁_c : ∀ t, g₁ t = g₁ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hg₁ s).differentiableAt) (fun s ↦ (hg₁ s).deriv) t 0
  have hg₂_c : ∀ t, g₂ t = g₂ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hg₂ s).differentiableAt) (fun s ↦ (hg₂ s).deriv) t 0
  let C₁ : ℂ := g₁ 0 / (2 * I * w)
  let C₂ : ℂ := -(g₂ 0) / (2 * I * w)
  have h2iw : 2 * I * w ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hw
  refine ⟨(C₁, C₂), fun t ↦ ?_, ?_⟩
  · have h1 : deriv u t + I * w * u t = g₁ 0 * Complex.exp (I * w * (t : ℂ)) := by
      have := congrArg (· * Complex.exp (I * w * (t : ℂ))) (hg₁_c t)
      dsimp only [g₁] at this
      rw [mul_assoc, mul_comm (deriv u t + I * w * u t), ← mul_assoc, ← Complex.exp_add] at this
      simpa only [show -I * w * (t : ℂ) + I * w * (t : ℂ) = 0 by ring, Complex.exp_zero,
        one_mul] using this
    have h2 : deriv u t - I * w * u t = g₂ 0 * Complex.exp (-I * w * (t : ℂ)) := by
      have := congrArg (· * Complex.exp (-I * w * (t : ℂ))) (hg₂_c t)
      dsimp only [g₂] at this
      rw [mul_assoc, mul_comm (deriv u t - I * w * u t), ← mul_assoc, ← Complex.exp_add] at this
      simpa only [show I * w * (t : ℂ) + -I * w * (t : ℂ) = 0 by ring, Complex.exp_zero,
        one_mul] using this
    have hsub : 2 * I * w * u t =
        g₁ 0 * Complex.exp (I * w * (t : ℂ)) - g₂ 0 * Complex.exp (-I * w * (t : ℂ)) := by
      linear_combination h1 - h2
    have he1 : I * (ω : ℂ) * (t : ℂ) = I * w * (t : ℂ) := rfl
    have he2 : -I * (ω : ℂ) * (t : ℂ) = -I * w * (t : ℂ) := rfl
    rw [he1, he2]; dsimp only [C₁, C₂]
    apply mul_left_cancel₀ h2iw
    calc 2 * I * w * u t = g₁ 0 * Complex.exp (I * w * (t : ℂ)) -
          g₂ 0 * Complex.exp (-I * w * (t : ℂ)) := hsub
      _ = 2 * I * w * (g₁ 0 / (2 * I * w) * Complex.exp (I * w * (t : ℂ)) +
          -(g₂ 0) / (2 * I * w) * Complex.exp (-I * w * (t : ℂ))) := by field_simp [h2iw]; ring
  · rintro ⟨D₁, D₂⟩ hD
    have h0 : u 0 = D₁ + D₂ := by simpa using hD 0
    have hC0 : u 0 = C₁ + C₂ := by
      have h10 : deriv u 0 + I * w * u 0 = g₁ 0 := by simp [g₁]
      have h20 : deriv u 0 - I * w * u 0 = g₂ 0 := by simp [g₂]
      dsimp only [C₁, C₂]; field_simp [h2iw]; linear_combination h10 - h20
    have hdD : deriv u 0 = I * w * (D₁ - D₂) := by
      have heq : u = fun t : ℝ ↦ D₁ * Complex.exp (I * w * (t : ℂ)) +
          D₂ * Complex.exp (-I * w * (t : ℂ)) := funext hD
      have h1_eq : (fun t : ℝ ↦ D₁ * Complex.exp (I * w * (t : ℂ))) =
          fun t : ℝ ↦ D₁ * Complex.exp (I * w * (t : ℂ) + 0) := by ext t; simp
      have h2_eq : (fun t : ℝ ↦ D₂ * Complex.exp (-I * w * (t : ℂ))) =
          fun t : ℝ ↦ D₂ * Complex.exp (-I * w * (t : ℂ) + 0) := by ext t; simp
      have hd1 : DifferentiableAt ℝ (fun t : ℝ ↦ D₁ * Complex.exp (I * w * (t : ℂ))) 0 := by
        rw [h1_eq]
        exact ((hasDerivAt_cexp_ofReal_mul (I * w) 0 0).const_mul D₁).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun t : ℝ ↦ D₂ * Complex.exp (-I * w * (t : ℂ))) 0 := by
        rw [h2_eq]
        exact ((hasDerivAt_cexp_ofReal_mul (-I * w) 0 0).const_mul D₂).differentiableAt
      have hsum_fn : (fun t : ℝ ↦ D₁ * Complex.exp (I * w * (t : ℂ)) +
            D₂ * Complex.exp (-I * w * (t : ℂ))) =
          (fun t : ℝ ↦ D₁ * Complex.exp (I * w * (t : ℂ))) +
            (fun t : ℝ ↦ D₂ * Complex.exp (-I * w * (t : ℂ))) := rfl
      rw [heq, hsum_fn, deriv_add hd1 hd2, h1_eq, h2_eq, deriv_const_mul_field',
        deriv_const_mul_field', deriv_cexp_linear, deriv_cexp_linear]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one]
      ring
    have hdC : deriv u 0 = I * w * (C₁ - C₂) := by
      have h10 : deriv u 0 + I * w * u 0 = g₁ 0 := by simp [g₁]
      have h20 : deriv u 0 - I * w * u 0 = g₂ 0 := by simp [g₂]
      dsimp only [C₁, C₂]; field_simp [h2iw]; linear_combination h10 + h20
    have hiw : I * w ≠ 0 := mul_ne_zero I_ne_zero hw
    have hdiff : D₁ - D₂ = C₁ - C₂ := mul_left_cancel₀ hiw (hdD.symm.trans hdC)
    have hsum : D₁ + D₂ = C₁ + C₂ := h0.symm.trans hC0
    ext <;> [linear_combination (hsum + hdiff) / 2; linear_combination (hsum - hdiff) / 2]

/-- `timeSol` solves `timeODE` (Eq. (25) solves Eq. (24)) when `α' > 0` and `ħ ≠ 0`. -/
theorem timeSol_solves_timeODE {α' ħ : ℝ} (hα : 0 < α') (hħ : ħ ≠ 0) (ε : ℝ) (C₁ C₂ : ℂ)
    (t : ℝ) : timeODE α' ħ ε (timeSol α' ħ ε C₁ C₂) t = 0 := by
  let ω : ℝ := ε / (ħ * Real.sqrt (Real.pi * α'))
  have hsq0 : Real.sqrt (Real.pi * α') ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα)).ne'
  have hω2 : ω ^ 2 = ε ^ 2 / (Real.pi * α' * ħ ^ 2) := by
    dsimp [ω]; field_simp [hħ, hsq0]
    rw [Real.sq_sqrt (mul_nonneg Real.pi_pos.le hα.le)]; ring
  have hsol : timeSol α' ħ ε C₁ C₂ = fun s : ℝ ↦ C₁ * Complex.exp (I * (ω : ℂ) * (s : ℂ)) +
      C₂ * Complex.exp (-I * (ω : ℂ) * (s : ℂ)) := by
    ext s; rw [timeSol_apply]; dsimp [ω]; push_cast; ring_nf
  rw [timeODE_apply, hsol, ← hω2]
  exact complex_osc_sol ω C₁ C₂ t

/-- Completeness of `timeSol`: for `α' > 0`, `ħ ≠ 0`, `ε ≠ 0`, every global `C²` solution of
`timeODE` has a unique representation `timeSol α' ħ ε C₁ C₂`. -/
theorem eq_timeSol_of_timeODE {α' ħ ε : ℝ} (hα : 0 < α') (hħ : ħ ≠ 0) (hε : ε ≠ 0) {T : ℝ → ℂ}
    (hT : ∀ t : ℝ, DifferentiableAt ℝ T t ∧ DifferentiableAt ℝ (deriv T) t ∧
      timeODE α' ħ ε T t = 0) :
    ∃! p : ℂ × ℂ, ∀ t : ℝ, T t = timeSol α' ħ ε p.1 p.2 t := by
  let ω : ℝ := ε / (ħ * Real.sqrt (Real.pi * α'))
  have hω : ω ≠ 0 :=
    div_ne_zero hε (mul_ne_zero hħ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα)).ne')
  have hω2 : ω ^ 2 = ε ^ 2 / (Real.pi * α' * ħ ^ 2) := by
    dsimp [ω]; rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le hα.le)]; ring
  have hu : ∀ t : ℝ, DifferentiableAt ℝ T t ∧ DifferentiableAt ℝ (deriv T) t ∧
      deriv (deriv T) t + ((ω ^ 2 : ℝ) : ℂ) * T t = 0 := fun t ↦ by
    refine ⟨(hT t).1, (hT t).2.1, ?_⟩
    rw [hω2]; simpa only [timeODE_apply] using (hT t).2.2
  simpa only [timeSol_apply, ω, Complex.ofReal_div, Complex.ofReal_mul, show ∀ C₁ C₂ (s : ℝ),
    C₁ * Complex.exp (I * (↑ε / (↑ħ * ↑(Real.sqrt (Real.pi * α')))) * (s : ℂ)) +
      C₂ * Complex.exp (-I * (↑ε / (↑ħ * ↑(Real.sqrt (Real.pi * α')))) * (s : ℂ)) =
    C₁ * Complex.exp (I * ↑ε * (s : ℂ) / (↑ħ * ↑(Real.sqrt (Real.pi * α')))) +
      C₂ * Complex.exp (-I * ↑ε * (s : ℂ) / (↑ħ * ↑(Real.sqrt (Real.pi * α')))) by
    intro C₁ C₂ s; ring_nf] using eq_complex_osc_sol_of_ode hω hu

/-- `(r, θ)` wave operator after separating `φ` (Eq. (26)). -/
def phiSepOp (α' ħ k ε K : ℝ) (f : ℝ → ℝ) (Z : ℝ → ℝ → ℂ) (r θ : ℝ) : ℂ :=
  ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
      (((r ^ 2 * f r : ℝ) : ℂ) * deriv (deriv fun r' ↦ Z r' θ) r +
        deriv (deriv fun θ' ↦ Z r θ') θ) -
    ((k ^ 2 * r ^ 4 / (4 * Real.pi * α') * Real.sin θ ^ 2 : ℝ) : ℂ) * Z r θ +
    ((ε ^ 2 * r ^ 2 / f r : ℝ) : ℂ) * Z r θ -
    ((K ^ 2 / Real.cos θ ^ 2 : ℝ) : ℂ) * Z r θ

theorem phiSepOp_def (α' ħ k ε K : ℝ) (f : ℝ → ℝ) (Z : ℝ → ℝ → ℂ) :
    phiSepOp α' ħ k ε K f Z = fun r θ ↦ ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
      (((r ^ 2 * f r : ℝ) : ℂ) * deriv (deriv fun r' ↦ Z r' θ) r +
        deriv (deriv fun θ' ↦ Z r θ') θ) - ((k ^ 2 * r ^ 4 / (4 * Real.pi * α') *
      Real.sin θ ^ 2 : ℝ) : ℂ) * Z r θ + ((ε ^ 2 * r ^ 2 / f r : ℝ) : ℂ) * Z r θ -
      ((K ^ 2 / Real.cos θ ^ 2 : ℝ) : ℂ) * Z r θ := by rfl

@[simp] theorem phiSepOp_apply (α' ħ k ε K : ℝ) (f : ℝ → ℝ) (Z : ℝ → ℝ → ℂ) (r θ : ℝ) :
    phiSepOp α' ħ k ε K f Z r θ = ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
      (((r ^ 2 * f r : ℝ) : ℂ) * deriv (deriv fun r' ↦ Z r' θ) r +
        deriv (deriv fun θ' ↦ Z r θ') θ) - ((k ^ 2 * r ^ 4 / (4 * Real.pi * α') *
      Real.sin θ ^ 2 : ℝ) : ℂ) * Z r θ + ((ε ^ 2 * r ^ 2 / f r : ℝ) : ℂ) * Z r θ -
      ((K ^ 2 / Real.cos θ ^ 2 : ℝ) : ℂ) * Z r θ := by rfl

/-- Azimuthal `φ`-ODE operator `(∂_φ^2 + K^2 / (π α' ħ^2)) Φ` (Eq. (27)). -/
def phiODE (α' ħ K : ℝ) (Φ : ℝ → ℂ) (φ : ℝ) : ℂ :=
  deriv (deriv Φ) φ + ((K ^ 2 / (Real.pi * α' * ħ ^ 2) : ℝ) : ℂ) * Φ φ

theorem phiODE_def (α' ħ K : ℝ) (Φ : ℝ → ℂ) : phiODE α' ħ K Φ =
    fun φ ↦ deriv (deriv Φ) φ + ((K ^ 2 / (Real.pi * α' * ħ ^ 2) : ℝ) : ℂ) * Φ φ := by rfl

@[simp] theorem phiODE_apply (α' ħ K : ℝ) (Φ : ℝ → ℂ) (φ : ℝ) : phiODE α' ħ K Φ φ =
    deriv (deriv Φ) φ + ((K ^ 2 / (Real.pi * α' * ħ ^ 2) : ℝ) : ℂ) * Φ φ := by rfl

/-- Exact algebraic separation identity for `ψ(r, θ, φ) = Z(r, θ) * Φ(φ)`. -/
theorem tSepOp_sep_phi_identity {α' ħ : ℝ} (hα : α' ≠ 0) (hħ : ħ ≠ 0) {k ε K : ℝ}
    {f : ℝ → ℝ} (Z : ℝ → ℝ → ℂ) (Φ : ℝ → ℂ) (r θ φ : ℝ) (hr : r ≠ 0) (hf : f r ≠ 0)
    (hcos : Real.cos θ ≠ 0) :
    ((r ^ 2 / f r : ℝ) : ℂ) * tSepOp α' ħ k ε f (fun r' θ' φ' ↦ Z r' θ' * Φ φ') r θ φ =
      Φ φ * phiSepOp α' ħ k ε K f Z r θ +
        ((Real.pi * α' * ħ ^ 2 / Real.cos θ ^ 2 : ℝ) : ℂ) * Z r θ * phiODE α' ħ K Φ φ := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hfc : (f r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hcc : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hαc : (α' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  rw [tSepOp_apply, phiSepOp_apply, phiODE_apply]
  rw [deriv_deriv_mul_const_complex (fun r' ↦ Z r' θ) (Φ φ) r]
  rw [deriv_deriv_mul_const_complex (fun θ' ↦ Z r θ') (Φ φ) θ]
  rw [deriv_deriv_const_mul_complex (Z r θ) Φ φ]
  push_cast
  field_simp [hrc, hfc, hcc, hπc, hαc, hħc]
  ring

/-- Separated solutions `Z` of Eq. (26) and `Φ` of Eq. (27) form a solution
`Z * Φ` of Eq. (23). -/
theorem tSepOp_sep_phi {α' ħ : ℝ} (hα : α' ≠ 0) (hħ : ħ ≠ 0) {k ε K r θ φ : ℝ}
    {f : ℝ → ℝ} (hr : r ≠ 0) (hf : f r ≠ 0) (hcos : Real.cos θ ≠ 0) {Z : ℝ → ℝ → ℂ} {Φ : ℝ → ℂ}
    (hZ : phiSepOp α' ħ k ε K f Z r θ = 0) (hΦ : phiODE α' ħ K Φ φ = 0) :
    tSepOp α' ħ k ε f (fun r' θ' φ' ↦ Z r' θ' * Φ φ') r θ φ = 0 := by
  have hid := tSepOp_sep_phi_identity hα hħ Z Φ r θ φ hr hf hcos (k := k) (ε := ε) (K := K)
  rw [hZ, hΦ, mul_zero, mul_zero, add_zero, mul_eq_zero] at hid
  exact hid.resolve_left (Complex.ofReal_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hr) hf))

/-- Converse azimuthal separation on nonvanishing points. -/
theorem tSepOp_sep_phi_converse {α' ħ : ℝ} (hα : α' ≠ 0) (hħ : ħ ≠ 0) {k ε K r θ φ : ℝ}
    {f : ℝ → ℝ} (hr : r ≠ 0) (hf : f r ≠ 0) (hcos : Real.cos θ ≠ 0) {Z : ℝ → ℝ → ℂ} {Φ : ℝ → ℂ}
    (hZ0 : Z r θ ≠ 0) (hΦ0 : Φ φ ≠ 0)
    (hψ : tSepOp α' ħ k ε f (fun r' θ' φ' ↦ Z r' θ' * Φ φ') r θ φ = 0) :
    phiSepOp α' ħ k ε K f Z r θ / Z r θ =
        -((Real.pi * α' * ħ ^ 2 / Real.cos θ ^ 2 : ℝ) : ℂ) * (phiODE α' ħ K Φ φ / Φ φ) ∧
      (phiSepOp α' ħ k ε K f Z r θ = 0 ↔ phiODE α' ħ K Φ φ = 0) := by
  have hid := tSepOp_sep_phi_identity hα hħ Z Φ r θ φ hr hf hcos (k := k) (ε := ε) (K := K)
  rw [hψ, mul_zero] at hid
  have hc : ((Real.pi * α' * ħ ^ 2 / Real.cos θ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hα) (pow_ne_zero 2 hħ))
      (pow_ne_zero 2 hcos))
  have hrat : phiSepOp α' ħ k ε K f Z r θ / Z r θ =
      -((Real.pi * α' * ħ ^ 2 / Real.cos θ ^ 2 : ℝ) : ℂ) * (phiODE α' ħ K Φ φ / Φ φ) := by
    field_simp [hZ0, hΦ0]; linear_combination -hid
  refine ⟨hrat, ?_⟩
  have hiff : phiSepOp α' ħ k ε K f Z r θ / Z r θ = 0 ↔
      -((Real.pi * α' * ħ ^ 2 / Real.cos θ ^ 2 : ℝ) : ℂ) * (phiODE α' ħ K Φ φ / Φ φ) = 0 := by
    rw [hrat]
  simpa only [div_eq_zero_iff, mul_eq_zero, neg_eq_zero, hc, hZ0, hΦ0, false_or, or_false]
    using hiff

/-- General sinusoidal azimuthal solution (Eq. (28)). -/
def phiSol (α' ħ K : ℝ) (C₃ C₄ : ℂ) (φ : ℝ) : ℂ := timeSol α' ħ K C₃ C₄ φ

theorem phiSol_def (α' ħ K : ℝ) (C₃ C₄ : ℂ) : phiSol α' ħ K C₃ C₄ = timeSol α' ħ K C₃ C₄ := by rfl

@[simp] theorem phiSol_apply (α' ħ K : ℝ) (C₃ C₄ : ℂ) (φ : ℝ) :
    phiSol α' ħ K C₃ C₄ φ = timeSol α' ħ K C₃ C₄ φ := by rfl

/-- `phiSol` solves `phiODE` (Eq. (28) solves Eq. (27)) when `α' > 0` and `ħ ≠ 0`. -/
theorem phiSol_solves_phiODE {α' ħ : ℝ} (hα : 0 < α') (hħ : ħ ≠ 0) (K : ℝ) (C₃ C₄ : ℂ)
    (φ : ℝ) : phiODE α' ħ K (phiSol α' ħ K C₃ C₄) φ = 0 :=
  timeSol_solves_timeODE hα hħ K C₃ C₄ φ

/-- Completeness of `phiSol`: for `α' > 0`, `ħ ≠ 0`, `K ≠ 0`, every global `C²` solution of
`phiODE` has a unique representation `phiSol α' ħ K C₃ C₄`. -/
theorem eq_phiSol_of_phiODE {α' ħ K : ℝ} (hα : 0 < α') (hħ : ħ ≠ 0) (hK : K ≠ 0) {Φ : ℝ → ℂ}
    (hΦ : ∀ φ : ℝ, DifferentiableAt ℝ Φ φ ∧ DifferentiableAt ℝ (deriv Φ) φ ∧
      phiODE α' ħ K Φ φ = 0) :
    ∃! p : ℂ × ℂ, ∀ φ : ℝ, Φ φ = phiSol α' ħ K p.1 p.2 φ :=
  eq_timeSol_of_timeODE hα hħ hK hΦ

/-! ### 2. Near-`r₀` Separation, Radial Effective Potential, and Source Discrepancy (§5) -/

/-- Near-trapping wave operator obtained by replacing `r^4 sin^2 θ` with `r₀^4 sin^2 θ` in
`phiSepOp` (Eq. (30)). -/
def nearTrappingOp (α' ħ k ε K r₀ : ℝ) (f : ℝ → ℝ) (Z : ℝ → ℝ → ℂ) (r θ : ℝ) : ℂ :=
  ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
      (((r ^ 2 * f r : ℝ) : ℂ) * deriv (deriv fun r' ↦ Z r' θ) r +
        deriv (deriv fun θ' ↦ Z r θ') θ) -
    ((k ^ 2 * r₀ ^ 4 / (4 * Real.pi * α') * Real.sin θ ^ 2 : ℝ) : ℂ) * Z r θ +
    ((ε ^ 2 * r ^ 2 / f r : ℝ) : ℂ) * Z r θ -
    ((K ^ 2 / Real.cos θ ^ 2 : ℝ) : ℂ) * Z r θ

theorem nearTrappingOp_def (α' ħ k ε K r₀ : ℝ) (f : ℝ → ℝ) (Z : ℝ → ℝ → ℂ) :
    nearTrappingOp α' ħ k ε K r₀ f Z = fun r θ ↦ ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
      (((r ^ 2 * f r : ℝ) : ℂ) * deriv (deriv fun r' ↦ Z r' θ) r +
        deriv (deriv fun θ' ↦ Z r θ') θ) - ((k ^ 2 * r₀ ^ 4 / (4 * Real.pi * α') *
      Real.sin θ ^ 2 : ℝ) : ℂ) * Z r θ + ((ε ^ 2 * r ^ 2 / f r : ℝ) : ℂ) * Z r θ -
      ((K ^ 2 / Real.cos θ ^ 2 : ℝ) : ℂ) * Z r θ := by rfl

@[simp] theorem nearTrappingOp_apply (α' ħ k ε K r₀ : ℝ) (f : ℝ → ℝ) (Z : ℝ → ℝ → ℂ)
    (r θ : ℝ) : nearTrappingOp α' ħ k ε K r₀ f Z r θ = ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
      (((r ^ 2 * f r : ℝ) : ℂ) * deriv (deriv fun r' ↦ Z r' θ) r +
        deriv (deriv fun θ' ↦ Z r θ') θ) - ((k ^ 2 * r₀ ^ 4 / (4 * Real.pi * α') *
      Real.sin θ ^ 2 : ℝ) : ℂ) * Z r θ + ((ε ^ 2 * r ^ 2 / f r : ℝ) : ℂ) * Z r θ -
      ((K ^ 2 / Real.cos θ ^ 2 : ℝ) : ℂ) * Z r θ := by rfl

/-- Separated radial ODE operator (Eq. (32)). -/
def radialODE (α' ħ ε κ : ℝ) (f : ℝ → ℝ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((Real.pi * α' * ħ ^ 2 * r ^ 2 * f r : ℝ) : ℂ) * deriv (deriv R) r +
    ((ε ^ 2 * r ^ 2 / f r - κ : ℝ) : ℂ) * R r

theorem radialODE_def (α' ħ ε κ : ℝ) (f : ℝ → ℝ) (R : ℝ → ℂ) : radialODE α' ħ ε κ f R = fun r ↦
    ((Real.pi * α' * ħ ^ 2 * r ^ 2 * f r : ℝ) : ℂ) * deriv (deriv R) r +
      ((ε ^ 2 * r ^ 2 / f r - κ : ℝ) : ℂ) * R r := by rfl

@[simp] theorem radialODE_apply (α' ħ ε κ : ℝ) (f : ℝ → ℝ) (R : ℝ → ℂ) (r : ℝ) :
    radialODE α' ħ ε κ f R r = ((Real.pi * α' * ħ ^ 2 * r ^ 2 * f r : ℝ) : ℂ) *
      deriv (deriv R) r + ((ε ^ 2 * r ^ 2 / f r - κ : ℝ) : ℂ) * R r := by rfl

/-- Separated angular ODE operator (Eq. (33)). -/
def angularODE (α' ħ k K r₀ κ : ℝ) (Θ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * deriv (deriv Θ) θ +
    ((-k ^ 2 * r₀ ^ 4 / (4 * Real.pi * α') * Real.sin θ ^ 2 -
      K ^ 2 / Real.cos θ ^ 2 + κ : ℝ) : ℂ) * Θ θ

theorem angularODE_def (α' ħ k K r₀ κ : ℝ) (Θ : ℝ → ℂ) : angularODE α' ħ k K r₀ κ Θ = fun θ ↦
    ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * deriv (deriv Θ) θ + ((-k ^ 2 * r₀ ^ 4 /
      (4 * Real.pi * α') * Real.sin θ ^ 2 - K ^ 2 / Real.cos θ ^ 2 + κ : ℝ) : ℂ) * Θ θ := by
  rfl

@[simp] theorem angularODE_apply (α' ħ k K r₀ κ : ℝ) (Θ : ℝ → ℂ) (θ : ℝ) :
    angularODE α' ħ k K r₀ κ Θ θ = ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * deriv (deriv Θ) θ +
      ((-k ^ 2 * r₀ ^ 4 / (4 * Real.pi * α') * Real.sin θ ^ 2 -
        K ^ 2 / Real.cos θ ^ 2 + κ : ℝ) : ℂ) * Θ θ := by rfl

/-- Exact radial-angular separation identity for `Z(r, θ) = R(r) * Θ(θ)` in
`nearTrappingOp`. -/
theorem nearTrappingOp_sep_identity (α' ħ k ε K r₀ κ : ℝ) (f : ℝ → ℝ) (R Θ : ℝ → ℂ)
    (r θ : ℝ) :
    nearTrappingOp α' ħ k ε K r₀ f (fun r' θ' ↦ R r' * Θ θ') r θ =
      Θ θ * radialODE α' ħ ε κ f R r + R r * angularODE α' ħ k K r₀ κ Θ θ := by
  rw [nearTrappingOp_apply, radialODE_apply, angularODE_apply]
  rw [deriv_deriv_mul_const_complex R (Θ θ) r, deriv_deriv_const_mul_complex (R r) Θ θ]
  push_cast; ring

/-- Separated solutions `R` of Eq. (32) and `Θ` of Eq. (33) yield a solution `R * Θ` of
Eq. (30). -/
theorem nearTrappingOp_sep {α' ħ k ε K r₀ κ : ℝ} {f : ℝ → ℝ} {R Θ : ℝ → ℂ} {r θ : ℝ}
    (hR : radialODE α' ħ ε κ f R r = 0) (hΘ : angularODE α' ħ k K r₀ κ Θ θ = 0) :
    nearTrappingOp α' ħ k ε K r₀ f (fun r' θ' ↦ R r' * Θ θ') r θ = 0 := by
  rw [nearTrappingOp_sep_identity α' ħ k ε K r₀ κ, hR, hΘ, mul_zero, mul_zero, add_zero]

/-- Converse radial-angular separation on nonvanishing points. -/
theorem nearTrappingOp_sep_converse {α' ħ k ε K r₀ κ : ℝ} {f : ℝ → ℝ} {R Θ : ℝ → ℂ} {r θ : ℝ}
    (hR0 : R r ≠ 0) (hΘ0 : Θ θ ≠ 0)
    (hZ : nearTrappingOp α' ħ k ε K r₀ f (fun r' θ' ↦ R r' * Θ θ') r θ = 0) :
    radialODE α' ħ ε κ f R r / R r = -(angularODE α' ħ k K r₀ κ Θ θ / Θ θ) ∧
      (radialODE α' ħ ε κ f R r = 0 ↔ angularODE α' ħ k K r₀ κ Θ θ = 0) := by
  have hid := nearTrappingOp_sep_identity α' ħ k ε K r₀ κ f R Θ r θ
  rw [hZ] at hid
  have hrat : radialODE α' ħ ε κ f R r / R r = -(angularODE α' ħ k K r₀ κ Θ θ / Θ θ) := by
    field_simp [hR0, hΘ0]; linear_combination -hid
  refine ⟨hrat, ?_⟩
  have hiff : radialODE α' ħ ε κ f R r / R r = 0 ↔
      -(angularODE α' ħ k K r₀ κ Θ θ / Θ θ) = 0 := by rw [hrat]
  simpa only [div_eq_zero_iff, neg_eq_zero, hR0, hΘ0, or_false] using hiff

/-- Effective radial potential `V_eff(r) = κ / (r^2 f(r)) - ε^2 / f(r)^2`. -/
def radialEffPot (κ ε : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ := κ / (r ^ 2 * f r) - ε ^ 2 / f r ^ 2

theorem radialEffPot_def (κ ε : ℝ) (f : ℝ → ℝ) :
    radialEffPot κ ε f = fun r ↦ κ / (r ^ 2 * f r) - ε ^ 2 / f r ^ 2 := by rfl

@[simp] theorem radialEffPot_apply (κ ε : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    radialEffPot κ ε f r = κ / (r ^ 2 * f r) - ε ^ 2 / f r ^ 2 := by rfl

/-- Equivalence between `radialODE = 0` (Eq. (32)) and the Schrödinger form with
`radialEffPot` when `r ≠ 0` and `f r ≠ 0`. -/
theorem radialODE_eq_zero_iff_radialEffPot {α' ħ ε κ : ℝ} {f : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf : f r ≠ 0) (R : ℝ → ℂ) :
    radialODE α' ħ ε κ f R r = 0 ↔
      ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * deriv (deriv R) r -
        ((radialEffPot κ ε f r : ℝ) : ℂ) * R r = 0 := by
  have hrf : ((r ^ 2 * f r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hr) hf)
  have heq : radialODE α' ħ ε κ f R r = ((r ^ 2 * f r : ℝ) : ℂ) *
      (((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * deriv (deriv R) r -
        ((radialEffPot κ ε f r : ℝ) : ℂ) * R r) := by
    rw [radialODE_apply, radialEffPot_apply]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr, Complex.ofReal_ne_zero.mpr hf]; ring
  rw [heq, mul_eq_zero, or_iff_right hrf]

/-- Zeroth Taylor coefficient `α₁` of `radialEffPot` (Eq. (35)). -/
def alpha1 (μ lam r₀ κ ε : ℝ) : ℝ :=
  κ / (r₀ ^ 2 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2)) - ε ^ 2 / (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 2

theorem alpha1_def (μ lam r₀ κ ε : ℝ) : alpha1 μ lam r₀ κ ε =
    κ / (r₀ ^ 2 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2)) -
      ε ^ 2 / (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 2 := by rfl

@[simp] theorem alpha1_apply (μ lam r₀ κ ε : ℝ) : alpha1 μ lam r₀ κ ε =
    κ / (r₀ ^ 2 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2)) -
      ε ^ 2 / (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 2 := by rfl

/-- First Taylor coefficient `α₂` of `radialEffPot` (Eq. (36)). -/
def alpha2 (μ lam r₀ κ ε : ℝ) : ℝ :=
  4 * ε ^ 2 * (μ + lam * r₀ ^ 4) / (r₀ ^ 3 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 3) -
    2 * κ * (1 + 2 * lam * r₀ ^ 2) / (r₀ ^ 3 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 2)

theorem alpha2_def (μ lam r₀ κ ε : ℝ) : alpha2 μ lam r₀ κ ε =
    4 * ε ^ 2 * (μ + lam * r₀ ^ 4) / (r₀ ^ 3 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 3) -
      2 * κ * (1 + 2 * lam * r₀ ^ 2) / (r₀ ^ 3 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 2) := by rfl

@[simp] theorem alpha2_apply (μ lam r₀ κ ε : ℝ) : alpha2 μ lam r₀ κ ε =
    4 * ε ^ 2 * (μ + lam * r₀ ^ 4) / (r₀ ^ 3 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 3) -
      2 * κ * (1 + 2 * lam * r₀ ^ 2) / (r₀ ^ 3 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 2) := by rfl

/-- Repaired second Taylor coefficient `α₃` of `radialEffPot` (Eq. (37) with `1 - μ/r₀² + λ r₀²`
in the second denominator, correcting the typographical `11` in the source). -/
def alpha3 (μ lam r₀ κ ε : ℝ) : ℝ :=
  κ * (6 * μ * lam * r₀ ^ 2 + μ + 10 * lam ^ 2 * r₀ ^ 6 + 9 * lam * r₀ ^ 4 + 3 * r₀ ^ 2) /
      (r₀ ^ 6 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 3) -
    2 * ε ^ 2 * (3 * μ ^ 2 + 16 * μ * lam * r₀ ^ 4 + 3 * μ * r₀ ^ 2 +
        5 * lam ^ 2 * r₀ ^ 8 - lam * r₀ ^ 6) /
      (r₀ ^ 6 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 4)

theorem alpha3_def (μ lam r₀ κ ε : ℝ) : alpha3 μ lam r₀ κ ε =
    κ * (6 * μ * lam * r₀ ^ 2 + μ + 10 * lam ^ 2 * r₀ ^ 6 + 9 * lam * r₀ ^ 4 + 3 * r₀ ^ 2) /
      (r₀ ^ 6 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 3) - 2 * ε ^ 2 * (3 * μ ^ 2 +
      16 * μ * lam * r₀ ^ 4 + 3 * μ * r₀ ^ 2 + 5 * lam ^ 2 * r₀ ^ 8 - lam * r₀ ^ 6) /
      (r₀ ^ 6 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 4) := by rfl

@[simp] theorem alpha3_apply (μ lam r₀ κ ε : ℝ) : alpha3 μ lam r₀ κ ε =
    κ * (6 * μ * lam * r₀ ^ 2 + μ + 10 * lam ^ 2 * r₀ ^ 6 + 9 * lam * r₀ ^ 4 + 3 * r₀ ^ 2) /
      (r₀ ^ 6 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 3) - 2 * ε ^ 2 * (3 * μ ^ 2 +
      16 * μ * lam * r₀ ^ 4 + 3 * μ * r₀ ^ 2 + 5 * lam ^ 2 * r₀ ^ 8 - lam * r₀ ^ 6) /
      (r₀ ^ 6 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 4) := by rfl

/-- Literal source expression for Eq. (37) containing `(11 - μ / r₀^2 + λ r₀^2)^4` in the
second denominator (`Singh-Nandy-10july2025.tex:385`). -/
def alpha3Literal (μ lam r₀ κ ε : ℝ) : ℝ :=
  κ * (6 * μ * lam * r₀ ^ 2 + μ + 10 * lam ^ 2 * r₀ ^ 6 + 9 * lam * r₀ ^ 4 + 3 * r₀ ^ 2) /
      (r₀ ^ 6 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 3) -
    2 * ε ^ 2 * (3 * μ ^ 2 + 16 * μ * lam * r₀ ^ 4 + 3 * μ * r₀ ^ 2 +
        5 * lam ^ 2 * r₀ ^ 8 - lam * r₀ ^ 6) /
      (r₀ ^ 6 * (11 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 4)

theorem alpha3Literal_def (μ lam r₀ κ ε : ℝ) : alpha3Literal μ lam r₀ κ ε =
    κ * (6 * μ * lam * r₀ ^ 2 + μ + 10 * lam ^ 2 * r₀ ^ 6 + 9 * lam * r₀ ^ 4 + 3 * r₀ ^ 2) /
      (r₀ ^ 6 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 3) - 2 * ε ^ 2 * (3 * μ ^ 2 +
      16 * μ * lam * r₀ ^ 4 + 3 * μ * r₀ ^ 2 + 5 * lam ^ 2 * r₀ ^ 8 - lam * r₀ ^ 6) /
      (r₀ ^ 6 * (11 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 4) := by rfl

@[simp] theorem alpha3Literal_apply (μ lam r₀ κ ε : ℝ) : alpha3Literal μ lam r₀ κ ε =
    κ * (6 * μ * lam * r₀ ^ 2 + μ + 10 * lam ^ 2 * r₀ ^ 6 + 9 * lam * r₀ ^ 4 + 3 * r₀ ^ 2) /
      (r₀ ^ 6 * (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 3) - 2 * ε ^ 2 * (3 * μ ^ 2 +
      16 * μ * lam * r₀ ^ 4 + 3 * μ * r₀ ^ 2 + 5 * lam ^ 2 * r₀ ^ 8 - lam * r₀ ^ 6) /
      (r₀ ^ 6 * (11 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 4) := by rfl

private def ads5PolyDenom (μ lam r : ℝ) : ℝ := r ^ 2 - μ + lam * r ^ 4

private theorem ads5PolyDenom_eq {μ lam r : ℝ} (hr : r ≠ 0) :
    ads5PolyDenom μ lam r = r ^ 2 * ads5MetricFn μ lam r := by
  dsimp [ads5PolyDenom]; rw [ads5MetricFn_apply]; field_simp [hr]

private theorem radialEffPot_eq_poly {μ lam r κ ε : ℝ} (hr : r ≠ 0) :
    radialEffPot κ ε (ads5MetricFn μ lam) r =
      κ / ads5PolyDenom μ lam r - ε ^ 2 * r ^ 4 / ads5PolyDenom μ lam r ^ 2 := by
  rw [radialEffPot_apply, ads5PolyDenom_eq hr]; field_simp [hr]

private theorem alpha2_eq_poly {μ lam r κ ε : ℝ} (hr : r ≠ 0) :
    alpha2 μ lam r κ ε =
      4 * ε ^ 2 * r ^ 3 * (μ + lam * r ^ 4) / ads5PolyDenom μ lam r ^ 3 -
        2 * κ * r * (1 + 2 * lam * r ^ 2) / ads5PolyDenom μ lam r ^ 2 := by
  rw [alpha2_apply, ads5PolyDenom_eq hr, ads5MetricFn_apply]; field_simp [hr]

private theorem hasDerivAt_ads5PolyDenom (μ lam r : ℝ) :
    HasDerivAt (ads5PolyDenom μ lam) (2 * r * (1 + 2 * lam * r ^ 2)) r := by
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 - μ + lam * x ^ 4)
      (2 * r ^ (2 - 1) + lam * (4 * r ^ (4 - 1))) r :=
    ((hasDerivAt_pow 2 r).sub_const μ).fun_add ((hasDerivAt_pow 4 r).const_mul lam)
  exact hp.congr_deriv (by ring)

/-- Away from `r₀ = 0` and metric zeros `ads5MetricFn μ lam r₀ = 0`, `radialEffPot` is `C^∞`. -/
theorem contDiffAt_radialEffPot {μ lam r₀ κ ε : ℝ} (hr : r₀ ≠ 0)
    (hf : ads5MetricFn μ lam r₀ ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (radialEffPot κ ε (ads5MetricFn μ lam)) r₀ := by
  rw [radialEffPot_def]
  have hf_sm := contDiffAt_ads5MetricFn (μ := μ) (lam := lam) hr
  have hr2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ r ^ 2 * ads5MetricFn μ lam r) r₀ :=
    ((contDiffAt_id (𝕜 := ℝ) (x := r₀)).pow 2).mul hf_sm
  exact (contDiffAt_const.div hr2 (mul_ne_zero (pow_ne_zero 2 hr) hf)).sub
    (contDiffAt_const.div (hf_sm.pow 2) (pow_ne_zero 2 hf))

/-- Exact value `radialEffPot = α₁` away from `r₀ = 0` and `ads5MetricFn μ lam r₀ = 0`. -/
theorem radialEffPot_eq_alpha1 {μ lam r₀ : ℝ} (hr : r₀ ≠ 0) (hf : ads5MetricFn μ lam r₀ ≠ 0)
    (κ ε : ℝ) :
    radialEffPot κ ε (ads5MetricFn μ lam) r₀ = alpha1 μ lam r₀ κ ε := by
  have hf0 : 1 - μ / r₀ ^ 2 + lam * r₀ ^ 2 ≠ 0 := by rwa [← ads5MetricFn_apply]
  rw [radialEffPot_eq_poly hr, alpha1_apply, ads5PolyDenom_eq hr, ads5MetricFn_apply]
  field_simp [hr, hf0]

/-- First derivative of `radialEffPot` along `ads5MetricFn` equals `α₂`. -/
theorem hasDerivAt_radialEffPot {μ lam r₀ κ ε : ℝ} (hr : r₀ ≠ 0)
    (hf : ads5MetricFn μ lam r₀ ≠ 0) :
    HasDerivAt (radialEffPot κ ε (ads5MetricFn μ lam)) (alpha2 μ lam r₀ κ ε) r₀ := by
  have hP0 : ads5PolyDenom μ lam r₀ ≠ 0 := by
    rw [ads5PolyDenom_eq hr]; exact mul_ne_zero (pow_ne_zero 2 hr) hf
  have hP := hasDerivAt_ads5PolyDenom μ lam r₀
  have h1 : HasDerivAt (fun r : ℝ ↦ κ / ads5PolyDenom μ lam r)
      (-κ * (2 * r₀ * (1 + 2 * lam * r₀ ^ 2)) / ads5PolyDenom μ lam r₀ ^ 2) r₀ :=
    ((hasDerivAt_const r₀ κ).fun_div hP hP0).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ ↦ ε ^ 2 * r ^ 4 / ads5PolyDenom μ lam r ^ 2)
      ((ε ^ 2 * (4 * r₀ ^ 3) * ads5PolyDenom μ lam r₀ ^ 2 - ε ^ 2 * r₀ ^ 4 *
          (2 * ads5PolyDenom μ lam r₀ * (2 * r₀ * (1 + 2 * lam * r₀ ^ 2)))) /
        (ads5PolyDenom μ lam r₀ ^ 2) ^ 2) r₀ := by
    have hnum : HasDerivAt (fun r : ℝ ↦ ε ^ 2 * r ^ 4) (ε ^ 2 * (4 * r₀ ^ 3)) r₀ := by
      simpa using (hasDerivAt_pow 4 r₀).const_mul (ε ^ 2)
    have hden : HasDerivAt (fun r : ℝ ↦ ads5PolyDenom μ lam r ^ 2)
        (2 * ads5PolyDenom μ lam r₀ * (2 * r₀ * (1 + 2 * lam * r₀ ^ 2))) r₀ := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hP.fun_pow 2
    exact hnum.fun_div hden (pow_ne_zero 2 hP0)
  have hev : (fun r ↦ κ / ads5PolyDenom μ lam r - ε ^ 2 * r ^ 4 / ads5PolyDenom μ lam r ^ 2) =ᶠ[
      𝓝 r₀] radialEffPot κ ε (ads5MetricFn μ lam) := by
    filter_upwards [continuousAt_id.preimage_mem_nhds (isOpen_ne.mem_nhds hr)] with r hr'
    exact (radialEffPot_eq_poly hr').symm
  refine ((h1.fun_sub h2).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [alpha2_eq_poly hr]; dsimp [ads5PolyDenom] at hP0 ⊢; field_simp [hP0]; ring

/-- `deriv (radialEffPot κ ε (ads5MetricFn μ lam)) r₀ = alpha2 μ lam r₀ κ ε`. -/
theorem deriv_radialEffPot_eq_alpha2 {μ lam r₀ κ ε : ℝ} (hr : r₀ ≠ 0)
    (hf : ads5MetricFn μ lam r₀ ≠ 0) :
    deriv (radialEffPot κ ε (ads5MetricFn μ lam)) r₀ = alpha2 μ lam r₀ κ ε :=
  (hasDerivAt_radialEffPot hr hf).deriv

/-- Second derivative of `radialEffPot` along `ads5MetricFn` equals `2 * α₃`. -/
theorem hasDerivAt_deriv_radialEffPot {μ lam r₀ κ ε : ℝ} (hr : r₀ ≠ 0)
    (hf : ads5MetricFn μ lam r₀ ≠ 0) :
    HasDerivAt (deriv (radialEffPot κ ε (ads5MetricFn μ lam))) (2 * alpha3 μ lam r₀ κ ε) r₀ := by
  have hP0 : ads5PolyDenom μ lam r₀ ≠ 0 := by
    rw [ads5PolyDenom_eq hr]; exact mul_ne_zero (pow_ne_zero 2 hr) hf
  have hP := hasDerivAt_ads5PolyDenom μ lam r₀
  have hf_cont : ContinuousAt (ads5MetricFn μ lam) r₀ :=
    (contDiffAt_ads5MetricFn hr).continuousAt
  have hev : (fun r ↦ 4 * ε ^ 2 * r ^ 3 * (μ + lam * r ^ 4) / ads5PolyDenom μ lam r ^ 3 -
        2 * κ * r * (1 + 2 * lam * r ^ 2) / ads5PolyDenom μ lam r ^ 2) =ᶠ[𝓝 r₀]
      deriv (radialEffPot κ ε (ads5MetricFn μ lam)) := by
    filter_upwards [continuousAt_id.preimage_mem_nhds (isOpen_ne.mem_nhds hr),
      hf_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hf)] with r hr' hf'
    have hr'' : r ≠ 0 := hr'
    have hf'' : ads5MetricFn μ lam r ≠ 0 := hf'
    rw [← alpha2_eq_poly hr'', deriv_radialEffPot_eq_alpha2 hr'' hf'']
  have hnum1 : HasDerivAt (fun r : ℝ ↦ 4 * ε ^ 2 * r ^ 3 * (μ + lam * r ^ 4))
      (4 * ε ^ 2 * (3 * r₀ ^ 2) * (μ + lam * r₀ ^ 4) +
        4 * ε ^ 2 * r₀ ^ 3 * (lam * (4 * r₀ ^ 3))) r₀ := by
    have ha : HasDerivAt (fun r : ℝ ↦ 4 * ε ^ 2 * r ^ 3) (4 * ε ^ 2 * (3 * r₀ ^ 2)) r₀ := by
      simpa using (hasDerivAt_pow 3 r₀).const_mul (4 * ε ^ 2)
    have hb : HasDerivAt (fun r : ℝ ↦ μ + lam * r ^ 4) (lam * (4 * r₀ ^ 3)) r₀ := by
      simpa using (hasDerivAt_const r₀ μ).fun_add ((hasDerivAt_pow 4 r₀).const_mul lam)
    exact ha.fun_mul hb
  have hden1 : HasDerivAt (fun r : ℝ ↦ ads5PolyDenom μ lam r ^ 3)
      (3 * ads5PolyDenom μ lam r₀ ^ 2 * (2 * r₀ * (1 + 2 * lam * r₀ ^ 2))) r₀ := hP.fun_pow 3
  have hnum2 : HasDerivAt (fun r : ℝ ↦ 2 * κ * r * (1 + 2 * lam * r ^ 2))
      (2 * κ * (1 + 2 * lam * r₀ ^ 2) + 2 * κ * r₀ * (2 * lam * (2 * r₀))) r₀ := by
    have ha : HasDerivAt (fun r : ℝ ↦ 2 * κ * r) (2 * κ) r₀ := by
      simpa using (hasDerivAt_id r₀).const_mul (2 * κ)
    have hb : HasDerivAt (fun r : ℝ ↦ 1 + 2 * lam * r ^ 2) (2 * lam * (2 * r₀)) r₀ := by
      simpa using (hasDerivAt_const r₀ (1 : ℝ)).fun_add ((hasDerivAt_pow 2 r₀).const_mul (2 * lam))
    exact ha.fun_mul hb
  have hden2 : HasDerivAt (fun r : ℝ ↦ ads5PolyDenom μ lam r ^ 2)
      (2 * ads5PolyDenom μ lam r₀ * (2 * r₀ * (1 + 2 * lam * r₀ ^ 2))) r₀ := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hP.fun_pow 2
  have hq := (hnum1.fun_div hden1 (pow_ne_zero 3 hP0)).fun_sub
    (hnum2.fun_div hden2 (pow_ne_zero 2 hP0))
  refine (hq.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [alpha3_apply, ads5PolyDenom_eq hr, ads5MetricFn_apply]
  have hf_raw : (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ≠ 0 := by rwa [← ads5MetricFn_apply]
  dsimp [ads5PolyDenom] at hP0
  field_simp [hr, hf_raw, hP0]; ring

/-- Exact second Taylor coefficient `(1 / 2) * deriv (deriv radialEffPot) r₀ = alpha3`. -/
theorem half_deriv_deriv_radialEffPot_eq_alpha3 {μ lam r₀ κ ε : ℝ} (hr : r₀ ≠ 0)
    (hf : ads5MetricFn μ lam r₀ ≠ 0) :
    (1 / 2 : ℝ) * deriv (deriv (radialEffPot κ ε (ads5MetricFn μ lam))) r₀ =
      alpha3 μ lam r₀ κ ε := by
  rw [(hasDerivAt_deriv_radialEffPot hr hf).deriv]; ring

/-- Second-order Taylor expansion of `radialEffPot` around `r₀`:
`V_eff(r₀ + x) - (α₁ + α₂ x + α₃ x²) = O(x³)` as `x → 0`. -/
theorem radialEffPot_taylor_isBigO {μ lam r₀ κ ε : ℝ} (hr : r₀ ≠ 0)
    (hf : ads5MetricFn μ lam r₀ ≠ 0) :
    (fun x ↦ radialEffPot κ ε (ads5MetricFn μ lam) (r₀ + x) -
        (alpha1 μ lam r₀ κ ε + alpha2 μ lam r₀ κ ε * x + alpha3 μ lam r₀ κ ε * x ^ 2)) =O[𝓝 0]
      (fun x ↦ x ^ 3) := by
  let V : ℝ → ℝ := radialEffPot κ ε (ads5MetricFn μ lam)
  have hcont : ContDiffAt ℝ (3 : ℕ) V r₀ := (contDiffAt_radialEffPot hr hf).of_le (by simp)
  obtain ⟨U, hUo, hr0U, hU_cd⟩ := hcont.contDiffWithinAt.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ _), univ_inter] at hU_cd
  obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp hUo r₀ hr0U
  let s : Set ℝ := Ioo (r₀ - δ) (r₀ + δ)
  have hs_sub : s ⊆ U := fun y hy ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hr0_mem : r₀ ∈ s := ⟨by linarith, by linarith⟩
  have hs_open : IsOpen s := isOpen_Ioo
  have ho : (fun r ↦ V r - taylorWithinEval V 3 s r₀ r) =o[𝓝 r₀] (fun r ↦ (r - r₀) ^ 3) := by
    have hlo := taylor_isLittleO (convex_Ioo (r₀ - δ) (r₀ + δ)) hr0_mem (hU_cd.mono hs_sub)
    rwa [nhdsWithin_eq_nhds.mpr (hs_open.mem_nhds hr0_mem)] at hlo
  have htay : ∀ r : ℝ, taylorWithinEval V 3 s r₀ r =
      alpha1 μ lam r₀ κ ε + alpha2 μ lam r₀ κ ε * (r - r₀) +
        alpha3 μ lam r₀ κ ε * (r - r₀) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 V r₀ * (r - r₀) ^ 3 := fun r ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hk (k : ℕ) : iteratedDerivWithin k V s r₀ = iteratedDeriv k V r₀ :=
      iteratedDerivWithin_of_isOpen hs_open hr0_mem
    simp only [hk, iteratedDeriv_zero, iteratedDeriv_succ]
    dsimp only [V]
    rw [radialEffPot_eq_alpha1 hr hf, deriv_radialEffPot_eq_alpha2 hr hf,
      (hasDerivAt_deriv_radialEffPot hr hf).deriv]
    norm_num [Nat.factorial]; ring
  have hbig_diff : (fun r ↦ V r - (alpha1 μ lam r₀ κ ε + alpha2 μ lam r₀ κ ε * (r - r₀) +
        alpha3 μ lam r₀ κ ε * (r - r₀) ^ 2)) =O[𝓝 r₀] (fun r ↦ (r - r₀) ^ 3) := by
    have h2 : (fun r ↦ (1 / 6 : ℝ) * iteratedDeriv 3 V r₀ * (r - r₀) ^ 3) =O[𝓝 r₀]
        (fun r ↦ (r - r₀) ^ 3) :=
      isBigO_const_mul_self ((1 / 6 : ℝ) * iteratedDeriv 3 V r₀) (fun r ↦ (r - r₀) ^ 3) (𝓝 r₀)
    refine (ho.isBigO.add h2).congr_left fun r ↦ ?_; rw [htay r]; ring
  have htend : Tendsto (fun x : ℝ ↦ r₀ + x) (𝓝 0) (𝓝 r₀) := by
    simpa only [id_eq, add_zero] using
      ((hasDerivAt_const (0 : ℝ) r₀).fun_add (hasDerivAt_id (0 : ℝ))).continuousAt.tendsto
  simpa only [Function.comp_def, add_sub_cancel_left] using hbig_diff.comp_tendsto htend

/-- Algebraic discrepancy between the literal expression `alpha3Literal` (Eq. (37) with `11`) and
the true second Taylor coefficient `alpha3`. -/
theorem alpha3Literal_sub_alpha3 {μ lam r₀ κ ε : ℝ} (hf : 1 - μ / r₀ ^ 2 + lam * r₀ ^ 2 ≠ 0)
    (hf11 : 11 - μ / r₀ ^ 2 + lam * r₀ ^ 2 ≠ 0) (hr : r₀ ≠ 0) :
    alpha3Literal μ lam r₀ κ ε - alpha3 μ lam r₀ κ ε =
      2 * ε ^ 2 * (3 * μ ^ 2 + 16 * μ * lam * r₀ ^ 4 + 3 * μ * r₀ ^ 2 +
          5 * lam ^ 2 * r₀ ^ 8 - lam * r₀ ^ 6) *
        (1 / (1 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 4 - 1 / (11 - μ / r₀ ^ 2 + lam * r₀ ^ 2) ^ 4) /
        r₀ ^ 6 := by
  rw [alpha3Literal_apply, alpha3_apply]
  let f₀ : ℝ := 1 - μ / r₀ ^ 2 + lam * r₀ ^ 2
  let f₁ : ℝ := 11 - μ / r₀ ^ 2 + lam * r₀ ^ 2
  have hf0 : f₀ ≠ 0 := hf
  have hf1 : f₁ ≠ 0 := hf11
  change κ * (6 * μ * lam * r₀ ^ 2 + μ + 10 * lam ^ 2 * r₀ ^ 6 + 9 * lam * r₀ ^ 4 + 3 * r₀ ^ 2) /
      (r₀ ^ 6 * f₀ ^ 3) - 2 * ε ^ 2 * (3 * μ ^ 2 + 16 * μ * lam * r₀ ^ 4 + 3 * μ * r₀ ^ 2 +
      5 * lam ^ 2 * r₀ ^ 8 - lam * r₀ ^ 6) / (r₀ ^ 6 * f₁ ^ 4) -
      (κ * (6 * μ * lam * r₀ ^ 2 + μ + 10 * lam ^ 2 * r₀ ^ 6 + 9 * lam * r₀ ^ 4 + 3 * r₀ ^ 2) /
        (r₀ ^ 6 * f₀ ^ 3) - 2 * ε ^ 2 * (3 * μ ^ 2 + 16 * μ * lam * r₀ ^ 4 + 3 * μ * r₀ ^ 2 +
        5 * lam ^ 2 * r₀ ^ 8 - lam * r₀ ^ 6) / (r₀ ^ 6 * f₀ ^ 4)) =
      2 * ε ^ 2 * (3 * μ ^ 2 + 16 * μ * lam * r₀ ^ 4 + 3 * μ * r₀ ^ 2 +
        5 * lam ^ 2 * r₀ ^ 8 - lam * r₀ ^ 6) * (1 / f₀ ^ 4 - 1 / f₁ ^ 4) / r₀ ^ 6
  field_simp [hr, hf0, hf1]; ring

/-- **Source discrepancy theorem (Eq. (37))**: the literal formula `alpha3Literal` in
`Singh-Nandy-10july2025.tex` line 385 disagrees with `(1/2) * V_eff''(r₀)` on valid exterior
parameters `μ = 1`, `λ = 0`, `r₀ = 2 > √μ`, `κ = 0`, `ε = 1`. -/
theorem alpha3Literal_ne_half_second_deriv :
    Real.sqrt 1 < (2 : ℝ) ∧ 0 < ads5MetricFn 1 0 2 ∧
      alpha3Literal 1 0 2 0 1 ≠
        (1 / 2 : ℝ) * deriv (deriv (radialEffPot 0 1 (ads5MetricFn 1 0))) 2 := by
  have hr2 : Real.sqrt 1 < (2 : ℝ) := by norm_num
  have hf2 : 0 < ads5MetricFn 1 0 2 := ads5MetricFn_pos_of_gt_sqrt le_rfl hr2
  refine ⟨hr2, hf2, ?_⟩
  rw [half_deriv_deriv_radialEffPot_eq_alpha3 (by norm_num) hf2.ne', alpha3Literal_apply,
    alpha3_apply]
  norm_num

/-! ### 3. Harmonic Oscillator Reduction and Hermite Eigenmodes (§5) -/

/-- Effective harmonic oscillator mass `m = 1 / √(π α')`. -/
def shoMass (α' : ℝ) : ℝ := 1 / Real.sqrt (Real.pi * α')
theorem shoMass_def (α' : ℝ) : shoMass α' = 1 / Real.sqrt (Real.pi * α') := by rfl
@[simp] theorem shoMass_apply (α' : ℝ) : shoMass α' = 1 / Real.sqrt (Real.pi * α') := by rfl

/-- Effective harmonic oscillator energy `E = (α₂² / (4 α₃) - α₁) / (2 √(π α'))`. -/
def shoEnergy (α' α₁ α₂ α₃ : ℝ) : ℝ :=
  (α₂ ^ 2 / (4 * α₃) - α₁) / (2 * Real.sqrt (Real.pi * α'))
theorem shoEnergy_def (α' α₁ α₂ α₃ : ℝ) :
    shoEnergy α' α₁ α₂ α₃ = (α₂ ^ 2 / (4 * α₃) - α₁) / (2 * Real.sqrt (Real.pi * α')) := by rfl
@[simp] theorem shoEnergy_apply (α' α₁ α₂ α₃ : ℝ) :
    shoEnergy α' α₁ α₂ α₃ = (α₂ ^ 2 / (4 * α₃) - α₁) / (2 * Real.sqrt (Real.pi * α')) := by rfl

/-- Trapping radius `r_trap = r₀ - α₂ / (2 α₃)`. -/
def trappingRadius (r₀ α₂ α₃ : ℝ) : ℝ := r₀ - α₂ / (2 * α₃)
theorem trappingRadius_def (r₀ α₂ α₃ : ℝ) :
    trappingRadius r₀ α₂ α₃ = r₀ - α₂ / (2 * α₃) := by rfl
@[simp] theorem trappingRadius_apply (r₀ α₂ α₃ : ℝ) :
    trappingRadius r₀ α₂ α₃ = r₀ - α₂ / (2 * α₃) := by rfl

/-- Coordinate relation `r₀ + x = r_trap + ξ` with `ξ = x + α₂ / (2 α₃)`. -/
theorem trappingRadius_add_shift (r₀ α₂ α₃ x : ℝ) :
    r₀ + x = trappingRadius r₀ α₂ α₃ + (x + α₂ / (2 * α₃)) := by
  rw [trappingRadius_apply]; ring

/-- Harmonic oscillator eigenvalues `Eₙ = (n + 1/2) ħ ω`. -/
def oscEigenEnergy (n : ℕ) (ħ ω : ℝ) : ℝ := ((n : ℝ) + 1 / 2) * ħ * ω
theorem oscEigenEnergy_def (n : ℕ) (ħ ω : ℝ) :
    oscEigenEnergy n ħ ω = ((n : ℝ) + 1 / 2) * ħ * ω := by rfl
@[simp] theorem oscEigenEnergy_apply (n : ℕ) (ħ ω : ℝ) :
    oscEigenEnergy n ħ ω = ((n : ℝ) + 1 / 2) * ħ * ω := by rfl

/-- Hermite Gaussian width scale `a = √(m ω / ħ)`. -/
def hermiteScale (m ω ħ : ℝ) : ℝ := Real.sqrt (m * ω / ħ)
theorem hermiteScale_def (m ω ħ : ℝ) : hermiteScale m ω ħ = Real.sqrt (m * ω / ħ) := by rfl
@[simp] theorem hermiteScale_apply (m ω ħ : ℝ) :
    hermiteScale m ω ħ = Real.sqrt (m * ω / ħ) := by rfl

/-- Quadratic-potential near-`r₀` radial ODE operator (Eq. (34)). -/
def wfApproxODE (α' ħ α₁ α₂ α₃ : ℝ) (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Real.pi * α' * ħ ^ 2 * deriv (deriv R) x + (α₁ + α₂ * x + α₃ * x ^ 2) * R x
theorem wfApproxODE_def (α' ħ α₁ α₂ α₃ : ℝ) (R : ℝ → ℝ) : wfApproxODE α' ħ α₁ α₂ α₃ R =
    fun x ↦ -Real.pi * α' * ħ ^ 2 * deriv (deriv R) x + (α₁ + α₂ * x + α₃ * x ^ 2) * R x := by
  rfl
@[simp] theorem wfApproxODE_apply (α' ħ α₁ α₂ α₃ : ℝ) (R : ℝ → ℝ) (x : ℝ) :
    wfApproxODE α' ħ α₁ α₂ α₃ R x =
      -Real.pi * α' * ħ ^ 2 * deriv (deriv R) x + (α₁ + α₂ * x + α₃ * x ^ 2) * R x := by rfl

/-- Completed-square radial ODE operator (Eq. (38)). -/
def shoShiftODE (α' ħ α₁ α₂ α₃ : ℝ) (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Real.pi * α' * ħ ^ 2 * deriv (deriv R) x +
    α₃ * (x + α₂ / (2 * α₃)) ^ 2 * R x - (α₂ ^ 2 / (4 * α₃) - α₁) * R x
theorem shoShiftODE_def (α' ħ α₁ α₂ α₃ : ℝ) (R : ℝ → ℝ) : shoShiftODE α' ħ α₁ α₂ α₃ R =
    fun x ↦ -Real.pi * α' * ħ ^ 2 * deriv (deriv R) x +
      α₃ * (x + α₂ / (2 * α₃)) ^ 2 * R x - (α₂ ^ 2 / (4 * α₃) - α₁) * R x := by rfl
@[simp] theorem shoShiftODE_apply (α' ħ α₁ α₂ α₃ : ℝ) (R : ℝ → ℝ) (x : ℝ) :
    shoShiftODE α' ħ α₁ α₂ α₃ R x = -Real.pi * α' * ħ ^ 2 * deriv (deriv R) x +
      α₃ * (x + α₂ / (2 * α₃)) ^ 2 * R x - (α₂ ^ 2 / (4 * α₃) - α₁) * R x := by rfl

/-- Standard 1D quantum harmonic oscillator Schrödinger operator (Eq. (39)). -/
def shoODE (m ħ ω E : ℝ) (R : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -(ħ ^ 2 / (2 * m)) * deriv (deriv R) ξ + (1 / 2) * m * ω ^ 2 * ξ ^ 2 * R ξ - E * R ξ
theorem shoODE_def (m ħ ω E : ℝ) (R : ℝ → ℝ) : shoODE m ħ ω E R = fun ξ ↦
    -(ħ ^ 2 / (2 * m)) * deriv (deriv R) ξ + (1 / 2) * m * ω ^ 2 * ξ ^ 2 * R ξ - E * R ξ := by rfl
@[simp] theorem shoODE_apply (m ħ ω E : ℝ) (R : ℝ → ℝ) (ξ : ℝ) : shoODE m ħ ω E R ξ =
    -(ħ ^ 2 / (2 * m)) * deriv (deriv R) ξ + (1 / 2) * m * ω ^ 2 * ξ ^ 2 * R ξ - E * R ξ := by rfl

/-- Exact algebraic identity between Eq. (34) and Eq. (38) for `α₃ ≠ 0`. -/
theorem wfApproxODE_eq_shoShiftODE {α₃ : ℝ} (hα₃ : α₃ ≠ 0) (α' ħ α₁ α₂ : ℝ) (R : ℝ → ℝ)
    (x : ℝ) : wfApproxODE α' ħ α₁ α₂ α₃ R x = shoShiftODE α' ħ α₁ α₂ α₃ R x := by
  rw [wfApproxODE_apply, shoShiftODE_apply]; field_simp [hα₃]; ring

/-- Equivalence Eq. (34) ↔ Eq. (38) for `α₃ ≠ 0`. -/
theorem wfApproxODE_iff_shoShiftODE {α₃ : ℝ} (hα₃ : α₃ ≠ 0) (α' ħ α₁ α₂ : ℝ) (R : ℝ → ℝ)
    (x : ℝ) : wfApproxODE α' ħ α₁ α₂ α₃ R x = 0 ↔ shoShiftODE α' ħ α₁ α₂ α₃ R x = 0 := by
  rw [wfApproxODE_eq_shoShiftODE hα₃]

/-- Near-`r₀` radial operator approximation (Eq. (32) → Eq. (34)): replacing the exact
effective potential `V_eff(r₀ + x)` by its quadratic Taylor polynomial `α₁ + α₂ x + α₃ x²` yields
an operator residual of order `O(x³ * R x)` as `x → 0`. -/
theorem radialEffPot_op_sub_wfApproxODE_isBigO {μ lam r₀ κ ε : ℝ} (hr : r₀ ≠ 0)
    (hf : ads5MetricFn μ lam r₀ ≠ 0) (α' ħ : ℝ) (R : ℝ → ℝ) :
    (fun x ↦ (-Real.pi * α' * ħ ^ 2 * deriv (deriv R) x +
          radialEffPot κ ε (ads5MetricFn μ lam) (r₀ + x) * R x) -
        wfApproxODE α' ħ (alpha1 μ lam r₀ κ ε) (alpha2 μ lam r₀ κ ε)
          (alpha3 μ lam r₀ κ ε) R x) =O[𝓝 0]
      (fun x ↦ x ^ 3 * R x) := by
  have hpot := (radialEffPot_taylor_isBigO (κ := κ) (ε := ε) hr hf).mul
    (isBigO_refl R (𝓝 0))
  refine hpot.congr_left fun x ↦ ?_
  rw [wfApproxODE_apply]
  ring

private theorem deriv_deriv_shift (R : ℝ → ℝ) (c x : ℝ) :
    deriv (deriv fun y ↦ R (y + c)) x = deriv (deriv R) (x + c) := by
  have h1 : (deriv fun y ↦ R (y + c)) = fun y ↦ deriv R (y + c) :=
    funext fun y ↦ deriv_comp_add_const R c y
  rw [h1]; exact deriv_comp_add_const (deriv R) c x

/-- Exact proportionality between Eq. (34) (at `x`) and Eq. (39) (at `ξ = x + α₂/(2ω²)`) for
`α' > 0` and `ω ≠ 0`. -/
theorem wfApproxODE_eq_mul_shoODE {α' ω : ℝ} (hα : 0 < α') (hω : ω ≠ 0) (ħ α₁ α₂ : ℝ)
    (R_ξ : ℝ → ℝ) (x : ℝ) :
    wfApproxODE α' ħ α₁ α₂ (ω ^ 2) (fun y ↦ R_ξ (y + α₂ / (2 * ω ^ 2))) x =
      2 * Real.sqrt (Real.pi * α') *
        shoODE (shoMass α') ħ ω (shoEnergy α' α₁ α₂ (ω ^ 2)) R_ξ (x + α₂ / (2 * ω ^ 2)) := by
  have hsq : Real.sqrt (Real.pi * α') ^ 2 = Real.pi * α' :=
    Real.sq_sqrt (mul_nonneg Real.pi_pos.le hα.le)
  have hs0 : Real.sqrt (Real.pi * α') ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα)).ne'
  rw [wfApproxODE_apply, shoODE_apply, shoMass_apply, shoEnergy_apply, deriv_deriv_shift]
  field_simp [hs0, hω]; rw [hsq]; ring

/-- Equivalence Eq. (38) ↔ Eq. (39) under the shift `ξ = x + α₂ / (2 ω²)` for `α' > 0` and
`ω ≠ 0`. -/
theorem shoShiftODE_iff_shoODE {α' ω : ℝ} (hα : 0 < α') (hω : ω ≠ 0) (ħ α₁ α₂ : ℝ)
    (R_ξ : ℝ → ℝ) (x : ℝ) :
    shoShiftODE α' ħ α₁ α₂ (ω ^ 2) (fun y ↦ R_ξ (y + α₂ / (2 * ω ^ 2))) x = 0 ↔
      shoODE (shoMass α') ħ ω (shoEnergy α' α₁ α₂ (ω ^ 2)) R_ξ (x + α₂ / (2 * ω ^ 2)) = 0 := by
  have hs0 : 2 * Real.sqrt (Real.pi * α') ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα)).ne'
  rw [← wfApproxODE_eq_shoShiftODE (pow_ne_zero 2 hω), wfApproxODE_eq_mul_shoODE hα hω,
    mul_eq_zero, or_iff_right hs0]

/-- Normalized harmonic oscillator radial eigenfunction (Eq. (41)) built on
`TauCeti.hermiteFunction`. -/
def radialEigenfn (a : ℝ) (n : ℕ) (ξ : ℝ) : ℝ := Real.sqrt a * TauCeti.hermiteFunction n (a * ξ)
theorem radialEigenfn_def (a : ℝ) (n : ℕ) :
    radialEigenfn a n = fun ξ ↦ Real.sqrt a * TauCeti.hermiteFunction n (a * ξ) := by rfl
@[simp] theorem radialEigenfn_apply (a : ℝ) (n : ℕ) (ξ : ℝ) :
    radialEigenfn a n ξ = Real.sqrt a * TauCeti.hermiteFunction n (a * ξ) := by rfl

/-- `radialEigenfn a n` is `C^∞`. -/
theorem contDiff_radialEigenfn (a : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (radialEigenfn a n) := by
  rw [radialEigenfn_def]
  exact contDiff_const.mul ((TauCeti.contDiff_hermiteFunction n).comp (contDiff_const.mul
    contDiff_id))

/-- Physicists' Hermite polynomial $H_n(x) = 2^{n/2}\,\mathrm{He}_n(\sqrt{2}\,x)$. -/
def physHermite (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (Real.sqrt (2 ^ n)) *
    ((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp (Polynomial.C (Real.sqrt 2) * Polynomial.X)

private lemma physHermite_eval_div_sqrt_two (n : ℕ) (x : ℝ) :
    (physHermite n).eval (x / Real.sqrt 2) / Real.sqrt (2 ^ n) =
      Polynomial.aeval x (Polynomial.hermite n) := by
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have h2n : Real.sqrt (2 ^ n) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [physHermite, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_X]
  have harg : Real.sqrt 2 * (x / Real.sqrt 2) = x := by field_simp [h2]
  rw [harg]
  change Real.sqrt (2 ^ n) * ((Polynomial.hermite n).map (algebraMap ℤ ℝ)).eval₂
      (RingHom.id ℝ) x / Real.sqrt (2 ^ n) =
    (Polynomial.hermite n).eval₂ (algebraMap ℤ ℝ) x
  rw [Polynomial.eval₂_map, RingHom.id_comp]
  field_simp [h2n]

/-- Exact match between `radialEigenfn` and Eq. (41) in physicists' Hermite
polynomials `physHermite`. -/
theorem radialEigenfn_eq_physHermite {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (ξ : ℝ) :
    radialEigenfn a n ξ =
      Real.sqrt (a / (Real.sqrt Real.pi * 2 ^ n * (n.factorial : ℝ))) *
        Real.exp (-(1 / 2) * a ^ 2 * ξ ^ 2) * (physHermite n).eval (a * ξ) := by
  rw [radialEigenfn_apply, TauCeti.hermiteFunction_def]
  have hpoly : Polynomial.aeval (a * ξ * Real.sqrt 2) (Polynomial.hermite n) =
      (physHermite n).eval (a * ξ) / Real.sqrt (2 ^ n) := by
    rw [← physHermite_eval_div_sqrt_two n (a * ξ * Real.sqrt 2),
      mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  have hden : Real.sqrt Real.pi * 2 ^ n * (n.factorial : ℝ) =
      2 ^ n * ((n.factorial : ℝ) * Real.sqrt Real.pi) := by ring
  have hsqrt_div : Real.sqrt (a / (Real.sqrt Real.pi * 2 ^ n * (n.factorial : ℝ))) =
      Real.sqrt a / (Real.sqrt (2 ^ n) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) := by
    rw [Real.sqrt_div ha, hden, Real.sqrt_mul (by positivity)]
  rw [hpoly, hsqrt_div]
  have hexp : Real.exp (-((a * ξ) ^ 2 / 2)) = Real.exp (-(1 / 2) * a ^ 2 * ξ ^ 2) := by
    congr 1; ring
  rw [hexp]; ring

/-- Every Hermite mode `radialEigenfn (hermiteScale m ω ħ) n` solves the harmonic oscillator
equation Eq. (39) with eigenvalue `Eₙ = (n + 1/2) ħ ω`. -/
theorem radialEigenfn_solves_sho {m ω ħ : ℝ} (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ) (n : ℕ)
    (ξ : ℝ) :
    shoODE m ħ ω (oscEigenEnergy n ħ ω) (radialEigenfn (hermiteScale m ω ħ) n) ξ = 0 := by
  let a : ℝ := hermiteScale m ω ħ
  have ha2 : a ^ 2 = m * ω / ħ := Real.sq_sqrt (by positivity)
  have hderiv : deriv (deriv (radialEigenfn a n)) ξ =
      Real.sqrt a * deriv (deriv fun y ↦ TauCeti.hermiteFunction n (a * y)) ξ := by
    rw [radialEigenfn_def]; simp only [deriv_const_mul_field']
  have hosc := TauCeti.hermiteFunction_comp_mul_oscillator n a ξ
  rw [shoODE_apply, oscEigenEnergy_apply, hderiv, radialEigenfn_apply]
  have hscaled : -(ħ ^ 2 / (2 * m)) *
      (Real.sqrt a * deriv (deriv fun y ↦ TauCeti.hermiteFunction n (a * y)) ξ) =
      ħ ^ 2 / (2 * m) * Real.sqrt a *
        (-(a ^ 2) ^ 2 * ξ ^ 2 * TauCeti.hermiteFunction n (a * ξ) +
          a ^ 2 * (2 * (n : ℝ) + 1) * TauCeti.hermiteFunction n (a * ξ)) := by
    linear_combination (ħ ^ 2 / (2 * m) * Real.sqrt a) * hosc
  rw [hscaled, ha2]; field_simp [hm.ne', hω.ne', hħ.ne']; ring

/-- Direct radial solution theorem: when `shoEnergy` matches `oscEigenEnergy n ħ ω` with
`ω^2 = α₃`, the shifted Hermite mode solves Eq. (34) everywhere. -/
theorem radialEigenfn_solves_wfApproxODE {α' ω ħ α₁ α₂ : ℝ} (hα : 0 < α') (hω : 0 < ω)
    (hħ : 0 < ħ) (n : ℕ)
    (hE : shoEnergy α' α₁ α₂ (ω ^ 2) = oscEigenEnergy n ħ ω) (x : ℝ) :
    wfApproxODE α' ħ α₁ α₂ (ω ^ 2)
      (fun y ↦ radialEigenfn (hermiteScale (shoMass α') ω ħ) n (y + α₂ / (2 * ω ^ 2))) x = 0 := by
  rw [wfApproxODE_eq_mul_shoODE hα hω.ne', hE,
    radialEigenfn_solves_sho (by rw [shoMass_apply]; positivity) hω hħ, mul_zero]

/-- `L²` orthonormality of the scaled radial Hermite eigenfunctions `radialEigenfn a n` for
`a > 0`. -/
theorem radialEigenfn_orthonormal {a : ℝ} (ha : 0 < a) (m n : ℕ) :
    ∫ ξ : ℝ, radialEigenfn a m ξ * radialEigenfn a n ξ = if m = n then 1 else 0 := by
  have hpt : (fun ξ : ℝ ↦ radialEigenfn a m ξ * radialEigenfn a n ξ) =
      fun ξ : ℝ ↦ a * (TauCeti.hermiteFunction m (a * ξ) * TauCeti.hermiteFunction n (a * ξ)) := by
    ext ξ; rw [radialEigenfn_apply, radialEigenfn_apply]
    calc Real.sqrt a * TauCeti.hermiteFunction m (a * ξ) *
          (Real.sqrt a * TauCeti.hermiteFunction n (a * ξ))
        = (Real.sqrt a * Real.sqrt a) *
            (TauCeti.hermiteFunction m (a * ξ) * TauCeti.hermiteFunction n (a * ξ)) := by ring
      _ = a * (TauCeti.hermiteFunction m (a * ξ) * TauCeti.hermiteFunction n (a * ξ)) := by
          rw [Real.mul_self_sqrt ha.le]
  rw [hpt, integral_const_mul,
    Measure.integral_comp_mul_left (fun u ↦ TauCeti.hermiteFunction m u *
      TauCeti.hermiteFunction n u) a,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction, abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- Unit `L²` normalization `∫ ξ, (radialEigenfn a n ξ)^2 = 1` for `a > 0`. -/
theorem radialEigenfn_norm_sq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ ξ : ℝ, radialEigenfn a n ξ ^ 2 = 1 := by
  simpa only [sq] using (radialEigenfn_orthonormal ha n n).trans (by simp)

/-! ### 4. Full §4--§5a Non-Vacuity Witness on AdS₅--Schwarzschild -/

/-- Concrete non-vacuity witness on the exterior AdS₅--Schwarzschild geometry (`μ = 1`, `λ = 0`,
`r₀ = 2 > √1`): exhibits physical parameters `(α', ħ, ε, K, κ)` for which the effective potential
has strictly positive curvature `α₃ > 0`, the oscillator energy equals the ground-state eigenvalue
`E₀ = (1/2) ħ ω`, the normalized `n = 0` Hermite eigenmode solves both Eq. (39) and Eq. (34)
with unit `L²` norm, and the separated time and azimuthal factors `timeSol` and `phiSol` solve
Eq. (24) and Eq. (27). -/
theorem exists_trapped_oscillator_mode_witness :
    ∃ (μ lam r₀ α' ħ ε K κ ω a : ℝ) (R : ℝ → ℝ) (T Φ : ℝ → ℂ),
      0 < μ ∧ 0 ≤ lam ∧ Real.sqrt μ < r₀ ∧ 0 < ads5MetricFn μ lam r₀ ∧
      0 < α' ∧ 0 < ħ ∧ ε ≠ 0 ∧ K ≠ 0 ∧
      0 < ω ∧ ω ^ 2 = alpha3 μ lam r₀ κ ε ∧
      shoEnergy α' (alpha1 μ lam r₀ κ ε) (alpha2 μ lam r₀ κ ε) (alpha3 μ lam r₀ κ ε) =
        oscEigenEnergy 0 ħ ω ∧
      a = hermiteScale (shoMass α') ω ħ ∧ 0 < a ∧
      (∀ x, wfApproxODE α' ħ (alpha1 μ lam r₀ κ ε) (alpha2 μ lam r₀ κ ε)
        (alpha3 μ lam r₀ κ ε) R x = 0) ∧
      (∫ ξ : ℝ, radialEigenfn a 0 ξ ^ 2 = 1) ∧
      (∀ t, timeODE α' ħ ε T t = 0) ∧
      (∀ φ, phiODE α' ħ K Φ φ = 0) := by
  let μ : ℝ := 1
  let lam : ℝ := 0
  let r₀ : ℝ := 2
  let α' : ℝ := 128 / (1331 * Real.pi)
  let ħ : ℝ := 1
  let ε : ℝ := 1
  let K : ℝ := 1
  let κ : ℝ := 16 / 3
  let ω : ℝ := Real.sqrt (alpha3 μ lam r₀ κ ε)
  let a : ℝ := hermiteScale (shoMass α') ω ħ
  let R : ℝ → ℝ := fun y ↦ radialEigenfn a 0 (y + alpha2 μ lam r₀ κ ε / (2 * ω ^ 2))
  let T : ℝ → ℂ := timeSol α' ħ ε 1 0
  let Φ : ℝ → ℂ := phiSol α' ħ K 1 0
  have hr_gt : Real.sqrt μ < r₀ := by dsimp [μ, r₀]; norm_num
  have hf_pos : 0 < ads5MetricFn μ lam r₀ := ads5MetricFn_pos_of_gt_sqrt le_rfl hr_gt
  have hα : 0 < α' := by dsimp [α']; positivity
  have hα3_val : alpha3 μ lam r₀ κ ε = 88 / 81 := by
    rw [alpha3_apply]; dsimp [μ, lam, r₀, κ, ε]; norm_num
  have hα1_val : alpha1 μ lam r₀ κ ε = 0 := by
    rw [alpha1_apply]; dsimp [μ, lam, r₀, κ, ε]; norm_num
  have hα2_val : alpha2 μ lam r₀ κ ε = -(32 / 27) := by
    rw [alpha2_apply]; dsimp [μ, lam, r₀, κ, ε]; norm_num
  have hα3_pos : 0 < alpha3 μ lam r₀ κ ε := by rw [hα3_val]; norm_num
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hα3_pos
  have hω_sq : ω ^ 2 = alpha3 μ lam r₀ κ ε := Real.sq_sqrt hα3_pos.le
  have hE : shoEnergy α' (alpha1 μ lam r₀ κ ε) (alpha2 μ lam r₀ κ ε) (alpha3 μ lam r₀ κ ε) =
      oscEigenEnergy 0 ħ ω := by
    have hsqrt_pa : Real.sqrt (Real.pi * α') = 16 / (11 * Real.sqrt 22) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      dsimp [α']; have hπ : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hπ]; norm_num
    have hω_val : ω = 2 * Real.sqrt 22 / 9 := by
      dsimp [ω]; rw [hα3_val, Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
      rw [div_pow, mul_pow]; norm_num
    rw [shoEnergy_apply, oscEigenEnergy_apply, hα1_val, hα2_val, hα3_val, hsqrt_pa, hω_val]
    dsimp [ħ]
    have hs22 : Real.sqrt 22 ≠ 0 := by positivity
    field_simp [hs22]; norm_num
  have ha_pos : 0 < a := by
    dsimp [a]; rw [hermiteScale_apply, shoMass_apply]; positivity
  refine ⟨μ, lam, r₀, α', ħ, ε, K, κ, ω, a, R, T, Φ,
    by norm_num, le_rfl, hr_gt, hf_pos, hα, by norm_num, by norm_num, by norm_num,
    hω_pos, hω_sq, hE, rfl, ha_pos, ?_, radialEigenfn_norm_sq ha_pos 0,
    fun t ↦ timeSol_solves_timeODE hα (by norm_num) ε 1 0 t,
    fun φ ↦ phiSol_solves_phiODE hα (by norm_num) K 1 0 φ⟩
  intro x; rw [← hω_sq]
  exact radialEigenfn_solves_wfApproxODE hα hω_pos (by norm_num) 0 (hω_sq ▸ hE) x

end Papers.arxiv_2507_07690

end
