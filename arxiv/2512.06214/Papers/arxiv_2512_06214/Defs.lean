module

/- Source paper attribution (adapted work):
   Title: A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model
   Creators: Z. I. Ali, M. A. Abebe
   Source: arXiv:2512.06214 (2025-12-05), https://arxiv.org/abs/2512.06214
   Copyright: Copyright © 2025 Z. I. Ali, M. A. Abebe
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Shared Model and Discretization Definitions (`arXiv:2512.06214`)

Core parameter structures, continuous differential operators, space–time grids, Crank–Nicolson
finite-difference coefficients, and tridiagonal matrix operators for Z. I. Ali and M. A. Abebe
(`arXiv:2512.06214v1`).
-/

public section

namespace Papers.arxiv_2512_06214

noncomputable section

/-- Parameters for the American put option pricing model: `E > 0`, `T > 0`, `σ > 0`, `r ≥ 0`. -/
@[ext]
structure BlackScholesParams where
  /-- Strike price `E > 0`. -/
  E : ℝ
  /-- Expiry time `T > 0`. -/
  T : ℝ
  /-- Volatility `σ > 0`. -/
  σ : ℝ
  /-- Risk-free interest rate `r ≥ 0`. -/
  r : ℝ
  hE : 0 < E
  hT : 0 < T
  hσ : 0 < σ
  hr : 0 ≤ r

/-- Benchmark parameter set from Section 5.2 (line 794): `r = 0.1`, `σ = 0.2`, `E = T = 1`. -/
@[expose] def paperBenchmarkParams : BlackScholesParams where
  E := 1
  T := 1
  σ := 1 / 5
  r := 1 / 10
  hE := by norm_num
  hT := by norm_num
  hσ := by norm_num
  hr := by norm_num

@[simp] lemma paperBenchmarkParams_E : paperBenchmarkParams.E = 1 := rfl
@[simp] lemma paperBenchmarkParams_T : paperBenchmarkParams.T = 1 := rfl
@[simp] lemma paperBenchmarkParams_σ : paperBenchmarkParams.σ = 1 / 5 := rfl
@[simp] lemma paperBenchmarkParams_r : paperBenchmarkParams.r = 1 / 10 := rfl

/-- Equal-drift parameter set satisfying `r = σ ^ 2 / 2` (Lemma 3.1): `σ = 0.2`, `r = 0.02`. -/
@[expose] def equalDriftParams : BlackScholesParams where
  E := 1
  T := 1
  σ := 1 / 5
  r := 1 / 50
  hE := by norm_num
  hT := by norm_num
  hσ := by norm_num
  hr := by norm_num

@[simp] lemma equalDriftParams_E : equalDriftParams.E = 1 := rfl
@[simp] lemma equalDriftParams_T : equalDriftParams.T = 1 := rfl
@[simp] lemma equalDriftParams_σ : equalDriftParams.σ = 1 / 5 := rfl
@[simp] lemma equalDriftParams_r : equalDriftParams.r = 1 / 50 := rfl

/-- Standard backward-in-calendar-time Black–Scholes differential operator (`\eqref{Eeq1}`). -/
@[expose] def bsBackwardOp (p : BlackScholesParams) (V : ℝ → ℝ → ℝ) (X t : ℝ) : ℝ :=
  deriv (fun s ↦ V X s) t +
    (1 / 2) * p.σ ^ 2 * X ^ 2 * iteratedDeriv 2 (fun u ↦ V u t) X +
    p.r * X * deriv (fun u ↦ V u t) X -
    p.r * V X t

/-- Printed Black–Scholes differential operator in `\eqref{Eeq1}` (line 141). -/
@[expose] def printedBSBackwardOp (p : BlackScholesParams) (V : ℝ → ℝ → ℝ) (X t : ℝ) : ℝ :=
  deriv (fun s ↦ V X s) t -
    (1 / 2) * p.σ ^ 2 * X ^ 2 * iteratedDeriv 2 (fun u ↦ V u t) X -
    p.r * X * deriv (fun u ↦ V u t) X +
    p.r * V X t

/-- Front-fixing spatial coordinate `y = log (X / X*(τ))` (`\eqref{eq2}`, line 161). -/
@[expose] def frontFixedVar (XStar : ℝ → ℝ) (X τ : ℝ) : ℝ :=
  Real.log (X / XStar τ)

/-- Dimensionless free boundary `X_f(τ) = X*(τ) / E` (`\eqref{eq2-2}`, line 162). -/
@[expose] def normalizedFreeBoundary (E : ℝ) (XStar : ℝ → ℝ) (τ : ℝ) : ℝ :=
  XStar τ / E

/-- Dimensionless option price `v(y, τ) = V(X*(τ) * exp y, T - τ) / E` (`\eqref{eq2-3}`). -/
@[expose] def frontFixedPrice (E : ℝ) (XStar : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (T y τ : ℝ) : ℝ :=
  V (XStar τ * Real.exp y) (T - τ) / E

/-- Reconstruction of the option price `V(X, t)` from its front-fixed counterpart `v(y, τ)`. -/
@[expose] def optionValueFromFixed (E T : ℝ) (Xf : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (X t : ℝ) : ℝ :=
  E * v (Real.log (X / (E * Xf (T - t)))) (T - t)

/-- Fixed-domain nonlinear Black–Scholes PDE operator (`\eqref{Eeq3}`, line 168). -/
@[expose] def fixedDomainBSOp (p : BlackScholesParams) (Xf : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (y τ : ℝ) : ℝ :=
  deriv (fun s ↦ v y s) τ -
    (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u τ) y -
    (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u τ) y -
    (deriv Xf τ / Xf τ) * deriv (fun u ↦ v u τ) y +
    p.r * v y τ

/-- Space–time grid for the front-fixing Crank–Nicolson scheme (Section 2.3, lines 213–230). -/
@[ext]
structure CNGrid where
  /-- Truncated spatial upper bound `Y > 0`. -/
  Y : ℝ
  /-- Number of spatial subintervals `M ≥ 2`. -/
  M : ℕ
  /-- Parabolic mesh ratio `μ = Δτ / (Δy)^2 > 0`. -/
  μ : ℝ
  hY : 0 < Y
  hM : 2 ≤ M
  hμ : 0 < μ

/-- Spatial step size `Δy = Y / M`. -/
@[expose] def CNGrid.Δy (g : CNGrid) : ℝ := g.Y / (g.M : ℝ)

/-- Temporal step size `Δτ = μ * (Δy)^2`. -/
@[expose] def CNGrid.Δτ (g : CNGrid) : ℝ := g.μ * g.Δy ^ 2

/-- Spatial grid node `y_m = m * Δy`. -/
@[expose] def CNGrid.yNode (g : CNGrid) (m : ℕ) : ℝ := (m : ℝ) * g.Δy

/-- Temporal grid node `τ_n = n * Δτ`. -/
@[expose] def CNGrid.tauNode (g : CNGrid) (n : ℕ) : ℝ := (n : ℝ) * g.Δτ

/-- Number of time steps `N = ⌈T / Δτ⌉` (line 218). -/
@[expose] def CNGrid.numTimeSteps (g : CNGrid) (T : ℝ) : ℕ := Nat.ceil (T / g.Δτ)

/-- Canonical truncated grid with `Y = 4E` (line 213, Wilmott–Dewynne–Howison estimate). -/
@[expose] def standardDomainGrid (p : BlackScholesParams) (M : ℕ) (hM : 2 ≤ M)
    (μ : ℝ) (hμ : 0 < μ) : CNGrid where
  Y := 4 * p.E
  M := M
  μ := μ
  hY := mul_pos (by norm_num) p.hE
  hM := hM
  hμ := hμ

@[simp] lemma standardDomainGrid_Y (p : BlackScholesParams) (M : ℕ) (hM : 2 ≤ M)
    (μ : ℝ) (hμ : 0 < μ) : (standardDomainGrid p M hM μ hμ).Y = 4 * p.E := rfl

@[simp] lemma standardDomainGrid_M (p : BlackScholesParams) (M : ℕ) (hM : 2 ≤ M)
    (μ : ℝ) (hμ : 0 < μ) : (standardDomainGrid p M hM μ hμ).M = M := rfl

@[simp] lemma standardDomainGrid_μ (p : BlackScholesParams) (M : ℕ) (hM : 2 ≤ M)
    (μ : ℝ) (hμ : 0 < μ) : (standardDomainGrid p M hM μ hμ).μ = μ := rfl

/-- Positive Caputo–Fabrizio time-step normalization factor (lines 289–291). -/
@[expose] def schemeWeight (α Δτ : ℝ) : ℝ :=
  Δτ * α / (Real.exp ((α / (1 - α)) * Δτ) - 1)

/-- Superdiagonal Crank–Nicolson coefficient `A_n` (line 289). -/
@[expose] def coeffA (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ) : ℝ :=
  schemeWeight α Δτ *
    (p.σ ^ 2 / (4 * Δy ^ 2) + (p.r - p.σ ^ 2 / 2) / (4 * Δy) +
      (xfNext - xfPrev) / (4 * Δy * Δτ * xfPrev))

/-- Subdiagonal Crank–Nicolson coefficient `C_n` (line 290). -/
@[expose] def coeffC (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ) : ℝ :=
  schemeWeight α Δτ *
    (p.σ ^ 2 / (4 * Δy ^ 2) - (p.r - p.σ ^ 2 / 2) / (4 * Δy) -
      (xfNext - xfPrev) / (4 * Δy * Δτ * xfPrev))

/-- Diagonal Crank–Nicolson coefficient `B` (line 291). -/
@[expose] def coeffB (p : BlackScholesParams) (α Δy Δτ : ℝ) : ℝ :=
  -(schemeWeight α Δτ / 2) * (p.σ ^ 2 / Δy ^ 2 + p.r)

/-- Left-hand side of the Crank–Nicolson interior equation `\eqref{13a}` (line 277). -/
@[expose] def cnInteriorLHS (α Δτ : ℝ) (v : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  ((Real.exp ((α / (1 - α)) * Δτ) - 1) / (Δτ * α)) *
    ∑ k ∈ Finset.Icc 1 n, (v (n + 1 - k) m - v (n - k) m) *
      Real.exp (-(α / (1 - α)) * (k : ℝ) * Δτ)

/-- Right-hand side of `\eqref{13a}` (line 278): spatial Crank–Nicolson half-average. -/
@[expose] def cnSpatialHalfAvg (p : BlackScholesParams) (Δy Δτ xfPrev xfNext : ℝ)
    (v : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    ((1 / 2 : ℝ) * p.σ ^ 2 *
        ((v (n + 1) (m + 1) - 2 * v (n + 1) m + v (n + 1) (m - 1)) / Δy ^ 2) +
      (p.r - p.σ ^ 2 / 2) * ((v (n + 1) (m + 1) - v (n + 1) (m - 1)) / (2 * Δy)) -
      p.r * v (n + 1) m +
      ((xfNext - xfPrev) / (Δτ * xfPrev)) *
        ((v (n + 1) (m + 1) - v (n + 1) (m - 1)) / (2 * Δy)) +
      (1 / 2 : ℝ) * p.σ ^ 2 * ((v n (m + 1) - 2 * v n m + v n (m - 1)) / Δy ^ 2) +
      (p.r - p.σ ^ 2 / 2) * ((v n (m + 1) - v n (m - 1)) / (2 * Δy)) +
      ((xfNext - xfPrev) / (Δτ * xfPrev)) *
        ((v n (m + 1) - v n (m - 1)) / (2 * Δy)) -
      p.r * v n m)

/-- Unscaled memory sum on the LHS of `\eqref{13b}` (line 284). -/
@[expose] def cnWeightedLHS (α Δτ : ℝ) (v : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (v (n + 1 - k) m - v (n - k) m) *
    Real.exp (-(α / (1 - α)) * (k : ℝ) * Δτ)

/-- Weighted RHS of `\eqref{13b}` (line 284). -/
@[expose] def cnWeightedRHS (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ)
    (v : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  coeffA p α Δy Δτ xfPrev xfNext * v (n + 1) (m + 1) +
    coeffB p α Δy Δτ * v (n + 1) m +
    coeffC p α Δy Δτ xfPrev xfNext * v (n + 1) (m - 1) +
    coeffA p α Δy Δτ xfPrev xfNext * v n (m + 1) +
    coeffB p α Δy Δτ * v n m +
    coeffC p α Δy Δτ xfPrev xfNext * v n (m - 1)

/-- Corrected $t_{n+1}$-shifted Caputo–Fabrizio memory sum for the implicit Crank–Nicolson step. -/
@[expose] def correctedCNWeightedLHS (α Δτ : ℝ) (v : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (n + 1), (v (n + 2 - k) m - v (n + 1 - k) m) *
    Real.exp (-(α / (1 - α)) * (k : ℝ) * Δτ)

/-- Constant-coefficient tridiagonal `K × K` matrix instantiated from `Matrix.tridiagonalMatrix`. -/
abbrev tridiagMatrix (K : ℕ) (sub diag sup : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.tridiagonalMatrix (fun _ ↦ sub) (fun _ ↦ diag) (fun _ ↦ sup) K

/-- Boundary contribution vector `[sub * v0, 0, ..., 0, sup * vM]` of length `K`. -/
@[expose] def boundaryVec (K : ℕ) (sub sup v0 vM : ℝ) : Fin K → ℝ := fun i ↦
  (if i.1 = 0 then sub * v0 else 0) + (if i.1 + 1 = K then sup * vM else 0)

@[simp]
lemma boundaryVec_apply (K : ℕ) (sub sup v0 vM : ℝ) (i : Fin K) :
    boundaryVec K sub sup v0 vM i =
      (if i.1 = 0 then sub * v0 else 0) + (if i.1 + 1 = K then sup * vM else 0) := rfl

end

end Papers.arxiv_2512_06214
