module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idris Dag, Serkan Uğurluoğlu, Nihat Adar,
   "A time-space B-spline integrator for the Burgers' equation", arXiv:2510.09408,
   https://arxiv.org/abs/2510.09408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09408.BurgersPDE
public import Papers.arxiv_2510_09408.BSplineBases
public import PaperLib.LinearAlgebra.Matrix.DiagDominant

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Space B-Spline Collocation Scheme and Linearization

Formalizes the fully discrete time-space B-spline collocation scheme, repaired tridiagonal
discretization and boundary elimination, linearization and diagonal-dominance solvability, and
iterative relaxation from Section 2 of *A time-space B-spline integrator for the Burgers' equation*
(`arXiv:2510.09408`):

1. **Time-discretized collocation residual**: `timeCollocResidual` and the grid-point Burgers PDE
   residual reduction `burgersResidual_spaceTimeSplineApprox_grid`.
2. **Nodal algebraic stencil and repaired collocation equations**: `nodalSplineVal`,
   `nodalSplineDeriv`, `nodalSplineSecondDeriv`, `collocSubCoeff`, `collocDiagCoeff`,
   `collocSuperCoeff`, `collocRhs`, and the exact algebraic equivalence
   `timeCollocResidual_spaceSplineApprox_eq_zero_iff`.
3. **Repaired boundary conditions, ghost elimination, and linearized step invertibility**:
   `spaceTimeSplineApprox_left_boundary_iff`, `spaceTimeSplineApprox_right_boundary_iff`,
   `linSubCoeff`, `linDiagCoeff`, `linSuperCoeff`, `linearizedStepMatrix`, `linearizedStepRhs`,
   equivalence with the full `(m + 3)` linearized collocation and boundary system, strict row
   diagonal dominance under cell-Péclet boundary bounds and interior step-size bounds, and unique
   solvability in both reduced and full coefficient form.
4. **Iterative relaxation process**: `relaxStep`, `relaxStepVec`, midpoint identity, fixed-point
   characterization, and strict error contraction.

## Main declarations

* `timeCollocResidual`, `burgersResidual_spaceTimeSplineApprox_grid`
* `nodalSplineVal`, `nodalSplineDeriv`, `nodalSplineSecondDeriv`
* `collocSubCoeff`, `collocDiagCoeff`, `collocSuperCoeff`, `collocRhs`,
  `timeCollocResidual_spaceSplineApprox_mul_half_dt`,
  `timeCollocResidual_spaceSplineApprox_eq_zero_iff`
* `spaceTimeSplineApprox_left_boundary_iff`, `spaceTimeSplineApprox_right_boundary_iff`
* `linSubCoeff`, `linDiagCoeff`, `linSuperCoeff`, `linCollocLhs`, `linCollocRhs`,
  `linearizedStepMatrix`, `linearizedStepRhs`, `liftStepCoeffs`,
  `isStrictlyRowDiagDominant_linearizedStepMatrix`, `isUnit_linearizedStepMatrix`,
  `existsUnique_linearizedStep_fin`, `existsUnique_linearizedStep_coeffs`
* `relaxStep`, `relaxStepVec`, `relaxStep_eq_midpoint`, `relaxStep_eq_self_iff`,
  `relaxStep_sub_fixed_eq`, `abs_relaxStep_sub_le`, `abs_relaxStep_sub_lt`

## Source correspondence

`spatimequadraticcubicbsplineburiterative.tex`, Section 2:
* Eq. (8b): `timeCollocResidual`, `burgersResidual_spaceTimeSplineApprox_grid`.
* Eqs. (11)-(12): `nodalSplineVal`, `nodalSplineDeriv`, `nodalSplineSecondDeriv`,
  `collocSubCoeff`, `collocDiagCoeff`, `collocSuperCoeff`, `collocRhs`,
  `timeCollocResidual_spaceSplineApprox_eq_zero_iff`.
* Eq. (13) and linearization: `spaceTimeSplineApprox_left_boundary_iff`,
  `spaceTimeSplineApprox_right_boundary_iff`, `linearizedStepMatrix`, `linearizedStepRhs`,
  `isStrictlyRowDiagDominant_linearizedStepMatrix`, `existsUnique_linearizedStep_coeffs`.
* Eq. (14): `relaxStep`, `relaxStepVec`, `relaxStep_eq_midpoint`, `relaxStep_sub_fixed_eq`.

## Formalization Notes

* Eq. (12) writes `3 \upsilon \Delta t / (2 h^2)` in both the subdiagonal and superdiagonal
  coefficients; expanding `(11)` inside `(8b)` multiplied by `\Delta t / 2` gives
  `3 \nu \Delta t / h^2` (`collocSubCoeff`, `collocSuperCoeff`).
* Eq. (13) writes `\sigma_0^j + 4 \sigma_1^j + \sigma_2^j = U_0`; evaluating the space-time
  B-spline expansion at `(x_0, t^j)` yields
  `(\sigma_{-1}^{j-1} + 4 \sigma_0^{j-1} + \sigma_1^{j-1}) +`
  `(\sigma_{-1}^j + 4 \sigma_0^j + \sigma_1^j) = U_0` (`spaceTimeSplineApprox_left_boundary_iff`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_09408

open Matrix

/-! ### 1. Time-Discretized Collocation Residual -/

section TimeCollocResidual

/-- Time-discretized Burgers' collocation residual at spatial point `x` for two consecutive
time-level spatial profiles `δPrev` and `δCurr` with time step `dt` and viscosity `ν`. -/
def timeCollocResidual (dt ν : ℝ) (δPrev δCurr : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 / dt) * (-δPrev x + δCurr x) + (δPrev x + δCurr x) * (deriv δPrev x + deriv δCurr x) -
    ν * (deriv (deriv δPrev) x + deriv (deriv δCurr) x)

/-- Definitional expansion of `timeCollocResidual`. -/
theorem timeCollocResidual_def (dt ν : ℝ) (δPrev δCurr : ℝ → ℝ) (x : ℝ) :
    timeCollocResidual dt ν δPrev δCurr x =
      (2 / dt) * (-δPrev x + δCurr x) + (δPrev x + δCurr x) * (deriv δPrev x + deriv δCurr x) -
        ν * (deriv (deriv δPrev) x + deriv (deriv δCurr) x) := rfl

/-- Pointwise evaluation of `timeCollocResidual`. -/
@[simp, grind =] theorem timeCollocResidual_apply (dt ν : ℝ) (δPrev δCurr : ℝ → ℝ) (x : ℝ) :
    timeCollocResidual dt ν δPrev δCurr x =
      (2 / dt) * (-δPrev x + δCurr x) + (δPrev x + δCurr x) * (deriv δPrev x + deriv δCurr x) -
        ν * (deriv (deriv δPrev) x + deriv (deriv δCurr) x) := rfl

/-- Reduction of the space-time Burgers PDE residual at grid point
`(gridPoint x₀ h i, gridPoint t₀ dt j)` to the time-discretized collocation residual
`timeCollocResidual` applied to the consecutive spatial spline profiles at `j - 1` and `j`. -/
theorem burgersResidual_spaceTimeSplineApprox_grid {t₀ dt : ℝ} (hdt : 0 < dt) {n : ℕ}
    {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (ν : ℝ) (σ : ℤ → ℤ → ℝ)
    {i j : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) (hj : j ∈ Finset.Icc (0 : ℤ) (n : ℤ)) :
    burgersResidual ν (spaceTimeSplineApprox t₀ dt n x₀ h m σ)
        (gridPoint x₀ h i) (gridPoint t₀ dt j) =
      timeCollocResidual dt ν (spaceSplineApprox x₀ h m (σ (j - 1)))
        (spaceSplineApprox x₀ h m (σ j)) (gridPoint x₀ h i) := by
  rw [burgersResidual_apply, timeCollocResidual_apply,
    spaceTimeSplineApprox_grid hdt hh σ hi hj,
    spaceSplineApprox_grid hh (σ (j - 1)) hi,
    spaceSplineApprox_grid hh (σ j) hi,
    (hasDerivAt_spaceTimeSplineApprox_t_grid hdt hh σ hi hj).deriv,
    (hasDerivAt_spaceTimeSplineApprox_x_grid hdt hh σ hi hj).deriv,
    (hasDerivAt_deriv_spaceTimeSplineApprox_x_grid hdt hh σ hi hj).deriv,
    (hasDerivAt_spaceSplineApprox_grid hh (σ (j - 1)) hi).deriv,
    (hasDerivAt_spaceSplineApprox_grid hh (σ j) hi).deriv,
    (hasDerivAt_deriv_spaceSplineApprox_grid hh (σ (j - 1)) hi).deriv,
    (hasDerivAt_deriv_spaceSplineApprox_grid hh (σ j) hi).deriv]

end TimeCollocResidual

/-! ### 2. Nodal Algebraic Stencil and Repaired Collocation Equations -/

section NodalStencil

/-- Nodal value stencil `σ (i - 1) + 4 * σ i + σ (i + 1)` of a cubic B-spline expansion. -/
def nodalSplineVal (σ : ℤ → ℝ) (i : ℤ) : ℝ :=
  σ (i - 1) + 4 * σ i + σ (i + 1)

/-- Definitional expansion of `nodalSplineVal`. -/
theorem nodalSplineVal_def (σ : ℤ → ℝ) (i : ℤ) :
    nodalSplineVal σ i = σ (i - 1) + 4 * σ i + σ (i + 1) := rfl

/-- Pointwise evaluation of `nodalSplineVal`. -/
@[simp, grind =] theorem nodalSplineVal_apply (σ : ℤ → ℝ) (i : ℤ) :
    nodalSplineVal σ i = σ (i - 1) + 4 * σ i + σ (i + 1) := rfl

/-- Nodal first-derivative stencil `(3 / h) * (-σ (i - 1) + σ (i + 1))` of a cubic B-spline
expansion with mesh size `h`. -/
def nodalSplineDeriv (h : ℝ) (σ : ℤ → ℝ) (i : ℤ) : ℝ :=
  (3 / h) * (-σ (i - 1) + σ (i + 1))

/-- Definitional expansion of `nodalSplineDeriv`. -/
theorem nodalSplineDeriv_def (h : ℝ) (σ : ℤ → ℝ) (i : ℤ) :
    nodalSplineDeriv h σ i = (3 / h) * (-σ (i - 1) + σ (i + 1)) := rfl

/-- Pointwise evaluation of `nodalSplineDeriv`. -/
@[simp, grind =] theorem nodalSplineDeriv_apply (h : ℝ) (σ : ℤ → ℝ) (i : ℤ) :
    nodalSplineDeriv h σ i = (3 / h) * (-σ (i - 1) + σ (i + 1)) := rfl

/-- Nodal second-derivative stencil `(6 / h ^ 2) * (σ (i - 1) - 2 * σ i + σ (i + 1))` of a cubic
B-spline expansion with mesh size `h`. -/
def nodalSplineSecondDeriv (h : ℝ) (σ : ℤ → ℝ) (i : ℤ) : ℝ :=
  (6 / h ^ 2) * (σ (i - 1) - 2 * σ i + σ (i + 1))

/-- Definitional expansion of `nodalSplineSecondDeriv`. -/
theorem nodalSplineSecondDeriv_def (h : ℝ) (σ : ℤ → ℝ) (i : ℤ) :
    nodalSplineSecondDeriv h σ i = (6 / h ^ 2) * (σ (i - 1) - 2 * σ i + σ (i + 1)) := rfl

/-- Pointwise evaluation of `nodalSplineSecondDeriv`. -/
@[simp, grind =] theorem nodalSplineSecondDeriv_apply (h : ℝ) (σ : ℤ → ℝ) (i : ℤ) :
    nodalSplineSecondDeriv h σ i = (6 / h ^ 2) * (σ (i - 1) - 2 * σ i + σ (i + 1)) := rfl

/-- Link between `spaceSplineApprox` at `gridPoint x₀ h i` and `nodalSplineVal`. -/
theorem spaceSplineApprox_grid_eq_nodalSplineVal {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (σ : ℤ → ℝ)
    {i : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) :
    spaceSplineApprox x₀ h m σ (gridPoint x₀ h i) = nodalSplineVal σ i :=
  spaceSplineApprox_grid hh σ hi

/-- Link between the first derivative of `spaceSplineApprox` at `gridPoint x₀ h i` and
`nodalSplineDeriv`. -/
theorem deriv_spaceSplineApprox_grid_eq_nodalSplineDeriv {x₀ h : ℝ} (hh : 0 < h) {m : ℕ}
    (σ : ℤ → ℝ) {i : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) :
    deriv (spaceSplineApprox x₀ h m σ) (gridPoint x₀ h i) = nodalSplineDeriv h σ i :=
  (hasDerivAt_spaceSplineApprox_grid hh σ hi).deriv

/-- Link between the second derivative of `spaceSplineApprox` at `gridPoint x₀ h i` and
`nodalSplineSecondDeriv`. -/
theorem deriv_deriv_spaceSplineApprox_grid_eq_nodalSplineSecondDeriv {x₀ h : ℝ} (hh : 0 < h)
    {m : ℕ} (σ : ℤ → ℝ) {i : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) :
    deriv (deriv (spaceSplineApprox x₀ h m σ)) (gridPoint x₀ h i) =
      nodalSplineSecondDeriv h σ i :=
  (hasDerivAt_deriv_spaceSplineApprox_grid hh σ hi).deriv

/-- Repaired subdiagonal coefficient of the nodal collocation equation. -/
def collocSubCoeff (dt h ν δPrevVal δPrevDeriv δCurrDeriv : ℝ) : ℝ :=
  1 + (dt / 2) * δPrevDeriv + (dt / 2) * δCurrDeriv - (3 * dt / (2 * h)) * δPrevVal -
    3 * ν * dt / h ^ 2

/-- Definitional expansion of `collocSubCoeff`. -/
theorem collocSubCoeff_def (dt h ν δPrevVal δPrevDeriv δCurrDeriv : ℝ) :
    collocSubCoeff dt h ν δPrevVal δPrevDeriv δCurrDeriv =
      1 + (dt / 2) * δPrevDeriv + (dt / 2) * δCurrDeriv - (3 * dt / (2 * h)) * δPrevVal -
        3 * ν * dt / h ^ 2 := rfl

/-- Pointwise evaluation of `collocSubCoeff`. -/
@[simp, grind =] theorem collocSubCoeff_apply (dt h ν δPrevVal δPrevDeriv δCurrDeriv : ℝ) :
    collocSubCoeff dt h ν δPrevVal δPrevDeriv δCurrDeriv =
      1 + (dt / 2) * δPrevDeriv + (dt / 2) * δCurrDeriv - (3 * dt / (2 * h)) * δPrevVal -
        3 * ν * dt / h ^ 2 := rfl

/-- Diagonal coefficient of the nodal collocation equation. -/
def collocDiagCoeff (dt h ν δPrevDeriv δCurrDeriv : ℝ) : ℝ :=
  4 + 2 * dt * δPrevDeriv + 2 * dt * δCurrDeriv + 6 * ν * dt / h ^ 2

/-- Definitional expansion of `collocDiagCoeff`. -/
theorem collocDiagCoeff_def (dt h ν δPrevDeriv δCurrDeriv : ℝ) :
    collocDiagCoeff dt h ν δPrevDeriv δCurrDeriv =
      4 + 2 * dt * δPrevDeriv + 2 * dt * δCurrDeriv + 6 * ν * dt / h ^ 2 := rfl

/-- Pointwise evaluation of `collocDiagCoeff`. -/
@[simp, grind =] theorem collocDiagCoeff_apply (dt h ν δPrevDeriv δCurrDeriv : ℝ) :
    collocDiagCoeff dt h ν δPrevDeriv δCurrDeriv =
      4 + 2 * dt * δPrevDeriv + 2 * dt * δCurrDeriv + 6 * ν * dt / h ^ 2 := rfl

/-- Repaired superdiagonal coefficient of the nodal collocation equation. -/
def collocSuperCoeff (dt h ν δPrevVal δPrevDeriv δCurrDeriv : ℝ) : ℝ :=
  1 + (dt / 2) * δPrevDeriv + (dt / 2) * δCurrDeriv + (3 * dt / (2 * h)) * δPrevVal -
    3 * ν * dt / h ^ 2

/-- Definitional expansion of `collocSuperCoeff`. -/
theorem collocSuperCoeff_def (dt h ν δPrevVal δPrevDeriv δCurrDeriv : ℝ) :
    collocSuperCoeff dt h ν δPrevVal δPrevDeriv δCurrDeriv =
      1 + (dt / 2) * δPrevDeriv + (dt / 2) * δCurrDeriv + (3 * dt / (2 * h)) * δPrevVal -
        3 * ν * dt / h ^ 2 := rfl

/-- Pointwise evaluation of `collocSuperCoeff`. -/
@[simp, grind =] theorem collocSuperCoeff_apply (dt h ν δPrevVal δPrevDeriv δCurrDeriv : ℝ) :
    collocSuperCoeff dt h ν δPrevVal δPrevDeriv δCurrDeriv =
      1 + (dt / 2) * δPrevDeriv + (dt / 2) * δCurrDeriv + (3 * dt / (2 * h)) * δPrevVal -
        3 * ν * dt / h ^ 2 := rfl

/-- Right-hand side of the nodal collocation equation. -/
def collocRhs (dt ν δPrevVal δPrevDeriv δPrevSecondDeriv : ℝ) : ℝ :=
  δPrevVal - (dt / 2) * δPrevVal * δPrevDeriv + (ν * dt / 2) * δPrevSecondDeriv

/-- Definitional expansion of `collocRhs`. -/
theorem collocRhs_def (dt ν δPrevVal δPrevDeriv δPrevSecondDeriv : ℝ) :
    collocRhs dt ν δPrevVal δPrevDeriv δPrevSecondDeriv =
      δPrevVal - (dt / 2) * δPrevVal * δPrevDeriv + (ν * dt / 2) * δPrevSecondDeriv := rfl

/-- Pointwise evaluation of `collocRhs`. -/
@[simp, grind =] theorem collocRhs_apply (dt ν δPrevVal δPrevDeriv δPrevSecondDeriv : ℝ) :
    collocRhs dt ν δPrevVal δPrevDeriv δPrevSecondDeriv =
      δPrevVal - (dt / 2) * δPrevVal * δPrevDeriv + (ν * dt / 2) * δPrevSecondDeriv := rfl

/-- Exact algebraic expansion of `(dt / 2) * timeCollocResidual ...` into the repaired
tridiagonal stencil coefficients applied to `σCurr` minus `collocRhs`. -/
theorem timeCollocResidual_spaceSplineApprox_mul_half_dt {dt x₀ h : ℝ} (hdt : 0 < dt)
    (hh : 0 < h) {m : ℕ} (ν : ℝ) (σPrev σCurr : ℤ → ℝ) {i : ℤ}
    (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) :
    (dt / 2) * timeCollocResidual dt ν (spaceSplineApprox x₀ h m σPrev)
        (spaceSplineApprox x₀ h m σCurr) (gridPoint x₀ h i) =
      collocSubCoeff dt h ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i)
          (nodalSplineDeriv h σCurr i) * σCurr (i - 1) +
        collocDiagCoeff dt h ν (nodalSplineDeriv h σPrev i) (nodalSplineDeriv h σCurr i) *
          σCurr i +
        collocSuperCoeff dt h ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i)
          (nodalSplineDeriv h σCurr i) * σCurr (i + 1) -
        collocRhs dt ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i)
          (nodalSplineSecondDeriv h σPrev i) := by
  have hdt0 : dt ≠ 0 := hdt.ne'
  have hh0 : h ≠ 0 := hh.ne'
  rw [timeCollocResidual_apply,
    spaceSplineApprox_grid_eq_nodalSplineVal hh σPrev hi,
    spaceSplineApprox_grid_eq_nodalSplineVal hh σCurr hi,
    deriv_spaceSplineApprox_grid_eq_nodalSplineDeriv hh σPrev hi,
    deriv_spaceSplineApprox_grid_eq_nodalSplineDeriv hh σCurr hi,
    deriv_deriv_spaceSplineApprox_grid_eq_nodalSplineSecondDeriv hh σPrev hi,
    deriv_deriv_spaceSplineApprox_grid_eq_nodalSplineSecondDeriv hh σCurr hi]
  simp only [nodalSplineVal_apply, nodalSplineDeriv_apply, nodalSplineSecondDeriv_apply,
    collocSubCoeff_apply, collocDiagCoeff_apply, collocSuperCoeff_apply, collocRhs_apply]
  field_simp; ring

/-- Equivalence between vanishing of `timeCollocResidual` at `gridPoint x₀ h i` and the repaired
tridiagonal collocation equation. -/
theorem timeCollocResidual_spaceSplineApprox_eq_zero_iff {dt x₀ h : ℝ} (hdt : 0 < dt)
    (hh : 0 < h) {m : ℕ} (ν : ℝ) (σPrev σCurr : ℤ → ℝ) {i : ℤ}
    (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) :
    timeCollocResidual dt ν (spaceSplineApprox x₀ h m σPrev)
        (spaceSplineApprox x₀ h m σCurr) (gridPoint x₀ h i) = 0 ↔
      collocSubCoeff dt h ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i)
          (nodalSplineDeriv h σCurr i) * σCurr (i - 1) +
        collocDiagCoeff dt h ν (nodalSplineDeriv h σPrev i) (nodalSplineDeriv h σCurr i) *
          σCurr i +
        collocSuperCoeff dt h ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i)
          (nodalSplineDeriv h σCurr i) * σCurr (i + 1) =
        collocRhs dt ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i)
          (nodalSplineSecondDeriv h σPrev i) := by
  have hmul : dt / 2 ≠ 0 := by positivity
  rw [← mul_eq_zero_iff_left hmul,
    timeCollocResidual_spaceSplineApprox_mul_half_dt hdt hh ν σPrev σCurr hi, sub_eq_zero]

end NodalStencil

/-! ### 3. Repaired Boundary Conditions, Ghost Elimination, and Linearized Step Invertibility -/

section LinearizedStep

/-- Repaired left boundary condition: `spaceTimeSplineApprox` equals `U₀` at `(x₀, t^j)` if and
only if `nodalSplineVal (σ j) 0 = U₀ - nodalSplineVal (σ (j - 1)) 0`. -/
theorem spaceTimeSplineApprox_left_boundary_iff {t₀ dt : ℝ} (hdt : 0 < dt) {n : ℕ}
    {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (σ : ℤ → ℤ → ℝ) {j : ℤ}
    (hj : j ∈ Finset.Icc (0 : ℤ) (n : ℤ)) (U₀ : ℝ) :
    spaceTimeSplineApprox t₀ dt n x₀ h m σ (gridPoint x₀ h 0) (gridPoint t₀ dt j) = U₀ ↔
      nodalSplineVal (σ j) 0 = U₀ - nodalSplineVal (σ (j - 1)) 0 := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (m : ℤ) :=
    Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg m⟩
  rw [spaceTimeSplineApprox_grid hdt hh σ h0 hj]; simp only [nodalSplineVal_apply]
  constructor <;> intro hEq <;> linarith

/-- Repaired right boundary condition: `spaceTimeSplineApprox` equals `Uₘ` at `(xₘ, t^j)` if and
only if `nodalSplineVal (σ j) m = Uₘ - nodalSplineVal (σ (j - 1)) m`. -/
theorem spaceTimeSplineApprox_right_boundary_iff {t₀ dt : ℝ} (hdt : 0 < dt) {n : ℕ}
    {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (σ : ℤ → ℤ → ℝ) {j : ℤ}
    (hj : j ∈ Finset.Icc (0 : ℤ) (n : ℤ)) (Uₘ : ℝ) :
    spaceTimeSplineApprox t₀ dt n x₀ h m σ (gridPoint x₀ h (m : ℤ)) (gridPoint t₀ dt j) = Uₘ ↔
      nodalSplineVal (σ j) (m : ℤ) = Uₘ - nodalSplineVal (σ (j - 1)) (m : ℤ) := by
  have hm : (m : ℤ) ∈ Finset.Icc (0 : ℤ) (m : ℤ) :=
    Finset.mem_Icc.mpr ⟨Int.natCast_nonneg m, le_rfl⟩
  rw [spaceTimeSplineApprox_grid hdt hh σ hm hj]; simp only [nodalSplineVal_apply]
  constructor <;> intro hEq <;> linarith

/-- Linearized subdiagonal coefficient obtained by freezing `δCurrDeriv` at `δPrevDeriv`. -/
def linSubCoeff (dt h ν δPrevVal δPrevDeriv : ℝ) : ℝ :=
  1 + dt * δPrevDeriv - (3 * dt / (2 * h)) * δPrevVal - 3 * ν * dt / h ^ 2

/-- Definitional expansion of `linSubCoeff`. -/
theorem linSubCoeff_def (dt h ν δPrevVal δPrevDeriv : ℝ) :
    linSubCoeff dt h ν δPrevVal δPrevDeriv =
      1 + dt * δPrevDeriv - (3 * dt / (2 * h)) * δPrevVal - 3 * ν * dt / h ^ 2 := rfl

/-- Pointwise evaluation of `linSubCoeff`. -/
@[simp, grind =] theorem linSubCoeff_apply (dt h ν δPrevVal δPrevDeriv : ℝ) :
    linSubCoeff dt h ν δPrevVal δPrevDeriv =
      1 + dt * δPrevDeriv - (3 * dt / (2 * h)) * δPrevVal - 3 * ν * dt / h ^ 2 := rfl

/-- Agreement of `linSubCoeff` with `collocSubCoeff` when `δCurrDeriv = δPrevDeriv`. -/
theorem linSubCoeff_eq_collocSubCoeff (dt h ν δPrevVal δPrevDeriv : ℝ) :
    linSubCoeff dt h ν δPrevVal δPrevDeriv =
      collocSubCoeff dt h ν δPrevVal δPrevDeriv δPrevDeriv := by
  simp only [linSubCoeff_apply, collocSubCoeff_apply]; ring

/-- Linearized diagonal coefficient obtained by freezing `δCurrDeriv` at `δPrevDeriv`. -/
def linDiagCoeff (dt h ν δPrevDeriv : ℝ) : ℝ :=
  4 + 4 * dt * δPrevDeriv + 6 * ν * dt / h ^ 2

/-- Definitional expansion of `linDiagCoeff`. -/
theorem linDiagCoeff_def (dt h ν δPrevDeriv : ℝ) :
    linDiagCoeff dt h ν δPrevDeriv = 4 + 4 * dt * δPrevDeriv + 6 * ν * dt / h ^ 2 := rfl

/-- Pointwise evaluation of `linDiagCoeff`. -/
@[simp, grind =] theorem linDiagCoeff_apply (dt h ν δPrevDeriv : ℝ) :
    linDiagCoeff dt h ν δPrevDeriv = 4 + 4 * dt * δPrevDeriv + 6 * ν * dt / h ^ 2 := rfl

/-- Agreement of `linDiagCoeff` with `collocDiagCoeff` when `δCurrDeriv = δPrevDeriv`. -/
theorem linDiagCoeff_eq_collocDiagCoeff (dt h ν δPrevDeriv : ℝ) :
    linDiagCoeff dt h ν δPrevDeriv = collocDiagCoeff dt h ν δPrevDeriv δPrevDeriv := by
  simp only [linDiagCoeff_apply, collocDiagCoeff_apply]; ring

/-- Linearized superdiagonal coefficient obtained by freezing `δCurrDeriv` at `δPrevDeriv`. -/
def linSuperCoeff (dt h ν δPrevVal δPrevDeriv : ℝ) : ℝ :=
  1 + dt * δPrevDeriv + (3 * dt / (2 * h)) * δPrevVal - 3 * ν * dt / h ^ 2

/-- Definitional expansion of `linSuperCoeff`. -/
theorem linSuperCoeff_def (dt h ν δPrevVal δPrevDeriv : ℝ) :
    linSuperCoeff dt h ν δPrevVal δPrevDeriv =
      1 + dt * δPrevDeriv + (3 * dt / (2 * h)) * δPrevVal - 3 * ν * dt / h ^ 2 := rfl

/-- Pointwise evaluation of `linSuperCoeff`. -/
@[simp, grind =] theorem linSuperCoeff_apply (dt h ν δPrevVal δPrevDeriv : ℝ) :
    linSuperCoeff dt h ν δPrevVal δPrevDeriv =
      1 + dt * δPrevDeriv + (3 * dt / (2 * h)) * δPrevVal - 3 * ν * dt / h ^ 2 := rfl

/-- Agreement of `linSuperCoeff` with `collocSuperCoeff` when `δCurrDeriv = δPrevDeriv`. -/
theorem linSuperCoeff_eq_collocSuperCoeff (dt h ν δPrevVal δPrevDeriv : ℝ) :
    linSuperCoeff dt h ν δPrevVal δPrevDeriv =
      collocSuperCoeff dt h ν δPrevVal δPrevDeriv δPrevDeriv := by
  simp only [linSuperCoeff_apply, collocSuperCoeff_apply]; ring

/-- Left-hand side of the linearized collocation equation at spatial index `i`. -/
def linCollocLhs (dt h ν : ℝ) (σPrev σCurr : ℤ → ℝ) (i : ℤ) : ℝ :=
  linSubCoeff dt h ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i) * σCurr (i - 1) +
    linDiagCoeff dt h ν (nodalSplineDeriv h σPrev i) * σCurr i +
    linSuperCoeff dt h ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i) * σCurr (i + 1)

/-- Definitional expansion of `linCollocLhs`. -/
theorem linCollocLhs_def (dt h ν : ℝ) (σPrev σCurr : ℤ → ℝ) (i : ℤ) :
    linCollocLhs dt h ν σPrev σCurr i =
      linSubCoeff dt h ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i) * σCurr (i - 1) +
        linDiagCoeff dt h ν (nodalSplineDeriv h σPrev i) * σCurr i +
        linSuperCoeff dt h ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i) *
          σCurr (i + 1) := rfl

/-- Pointwise evaluation of `linCollocLhs`. -/
@[simp, grind =] theorem linCollocLhs_apply (dt h ν : ℝ) (σPrev σCurr : ℤ → ℝ) (i : ℤ) :
    linCollocLhs dt h ν σPrev σCurr i =
      linSubCoeff dt h ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i) * σCurr (i - 1) +
        linDiagCoeff dt h ν (nodalSplineDeriv h σPrev i) * σCurr i +
        linSuperCoeff dt h ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i) *
          σCurr (i + 1) := rfl

/-- Right-hand side of the linearized collocation equation at spatial index `i`. -/
def linCollocRhs (dt h ν : ℝ) (σPrev : ℤ → ℝ) (i : ℤ) : ℝ :=
  collocRhs dt ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i)
    (nodalSplineSecondDeriv h σPrev i)

/-- Definitional expansion of `linCollocRhs`. -/
theorem linCollocRhs_def (dt h ν : ℝ) (σPrev : ℤ → ℝ) (i : ℤ) :
    linCollocRhs dt h ν σPrev i =
      collocRhs dt ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i)
        (nodalSplineSecondDeriv h σPrev i) := rfl

/-- Pointwise evaluation of `linCollocRhs`. -/
@[simp, grind =] theorem linCollocRhs_apply (dt h ν : ℝ) (σPrev : ℤ → ℝ) (i : ℤ) :
    linCollocRhs dt h ν σPrev i =
      collocRhs dt ν (nodalSplineVal σPrev i) (nodalSplineDeriv h σPrev i)
        (nodalSplineSecondDeriv h σPrev i) := rfl

/-- Boundary-eliminated `(m + 1) × (m + 1)` matrix of the linearized collocation step obtained
by substituting `σ (-1) = g₀ - 4 σ 0 - σ 1` in row `0` and `σ (m + 1) = gₘ - σ (m - 1) - 4 σ m`
in row `m` (assuming `1 ≤ m`). -/
def linearizedStepMatrix (m : ℕ) (dt h ν : ℝ) (σPrev : ℤ → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    let a := linSubCoeff dt h ν (nodalSplineVal σPrev (i : ℕ)) (nodalSplineDeriv h σPrev (i : ℕ))
    let b := linDiagCoeff dt h ν (nodalSplineDeriv h σPrev (i : ℕ))
    let c := linSuperCoeff dt h ν (nodalSplineVal σPrev (i : ℕ)) (nodalSplineDeriv h σPrev (i : ℕ))
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then b - 4 * a else if (j : ℕ) = 1 then c - a else 0
    else if (i : ℕ) = m then
      if (j : ℕ) = m - 1 then a - c else if (j : ℕ) = m then b - 4 * c else 0
    else
      if (j : ℕ) + 1 = (i : ℕ) then a
      else if j = i then b
      else if (j : ℕ) = (i : ℕ) + 1 then c
      else 0

/-- Definitional expansion of `linearizedStepMatrix`. -/
theorem linearizedStepMatrix_def (m : ℕ) (dt h ν : ℝ) (σPrev : ℤ → ℝ) :
    linearizedStepMatrix m dt h ν σPrev =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        let a := linSubCoeff dt h ν (nodalSplineVal σPrev (i : ℕ))
          (nodalSplineDeriv h σPrev (i : ℕ))
        let b := linDiagCoeff dt h ν (nodalSplineDeriv h σPrev (i : ℕ))
        let c := linSuperCoeff dt h ν (nodalSplineVal σPrev (i : ℕ))
          (nodalSplineDeriv h σPrev (i : ℕ))
        if (i : ℕ) = 0 then
          if (j : ℕ) = 0 then b - 4 * a else if (j : ℕ) = 1 then c - a else 0
        else if (i : ℕ) = m then
          if (j : ℕ) = m - 1 then a - c else if (j : ℕ) = m then b - 4 * c else 0
        else
          if (j : ℕ) + 1 = (i : ℕ) then a
          else if j = i then b
          else if (j : ℕ) = (i : ℕ) + 1 then c
          else 0 := rfl

/-- Entrywise evaluation of `linearizedStepMatrix`. -/
@[simp, grind =] theorem linearizedStepMatrix_apply (m : ℕ) (dt h ν : ℝ) (σPrev : ℤ → ℝ)
    (i j : Fin (m + 1)) :
    linearizedStepMatrix m dt h ν σPrev i j =
      let a := linSubCoeff dt h ν (nodalSplineVal σPrev (i : ℕ)) (nodalSplineDeriv h σPrev (i : ℕ))
      let b := linDiagCoeff dt h ν (nodalSplineDeriv h σPrev (i : ℕ))
      let c := linSuperCoeff dt h ν (nodalSplineVal σPrev (i : ℕ))
        (nodalSplineDeriv h σPrev (i : ℕ))
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then b - 4 * a else if (j : ℕ) = 1 then c - a else 0
      else if (i : ℕ) = m then
        if (j : ℕ) = m - 1 then a - c else if (j : ℕ) = m then b - 4 * c else 0
      else
        if (j : ℕ) + 1 = (i : ℕ) then a
        else if j = i then b
        else if (j : ℕ) = (i : ℕ) + 1 then c
        else 0 := rfl

/-- Boundary-eliminated right-hand side vector for `linearizedStepMatrix`. -/
def linearizedStepRhs (m : ℕ) (dt h ν : ℝ) (σPrev : ℤ → ℝ) (g₀ gₘ : ℝ)
    (i : Fin (m + 1)) : ℝ :=
  let r := linCollocRhs dt h ν σPrev (i : ℕ)
  if (i : ℕ) = 0 then
    r - linSubCoeff dt h ν (nodalSplineVal σPrev 0) (nodalSplineDeriv h σPrev 0) * g₀
  else if (i : ℕ) = m then
    r - linSuperCoeff dt h ν (nodalSplineVal σPrev m) (nodalSplineDeriv h σPrev m) * gₘ
  else r

/-- Definitional expansion of `linearizedStepRhs`. -/
theorem linearizedStepRhs_def (m : ℕ) (dt h ν : ℝ) (σPrev : ℤ → ℝ) (g₀ gₘ : ℝ) :
    linearizedStepRhs m dt h ν σPrev g₀ gₘ = fun i : Fin (m + 1) ↦
      let r := linCollocRhs dt h ν σPrev (i : ℕ)
      if (i : ℕ) = 0 then
        r - linSubCoeff dt h ν (nodalSplineVal σPrev 0) (nodalSplineDeriv h σPrev 0) * g₀
      else if (i : ℕ) = m then
        r - linSuperCoeff dt h ν (nodalSplineVal σPrev m) (nodalSplineDeriv h σPrev m) * gₘ
      else r := rfl

/-- Pointwise evaluation of `linearizedStepRhs`. -/
@[simp, grind =] theorem linearizedStepRhs_apply (m : ℕ) (dt h ν : ℝ) (σPrev : ℤ → ℝ) (g₀ gₘ : ℝ)
    (i : Fin (m + 1)) :
    linearizedStepRhs m dt h ν σPrev g₀ gₘ i =
      let r := linCollocRhs dt h ν σPrev (i : ℕ)
      if (i : ℕ) = 0 then
        r - linSubCoeff dt h ν (nodalSplineVal σPrev 0) (nodalSplineDeriv h σPrev 0) * g₀
      else if (i : ℕ) = m then
        r - linSuperCoeff dt h ν (nodalSplineVal σPrev m) (nodalSplineDeriv h σPrev m) * gₘ
      else r := rfl

/-- Recovery of the full `ℤ → ℝ` cubic B-spline coefficient sequence (supported on `[-1, m + 1]`)
from the boundary-eliminated interior vector `v : Fin (m + 1) → ℝ`. -/
def liftStepCoeffs (m : ℕ) (g₀ gₘ : ℝ) (v : Fin (m + 1) → ℝ) (k : ℤ) : ℝ :=
  if k = -1 then
    g₀ - 4 * v 0 - if hm : 1 ≤ m then v ⟨1, by omega⟩ else 0
  else if hk : 0 ≤ k ∧ k ≤ m then
    v ⟨k.toNat, by omega⟩
  else if k = (m : ℤ) + 1 then
    gₘ - (if hm : 1 ≤ m then v ⟨m - 1, by omega⟩ else 0) - 4 * v ⟨m, Nat.lt_succ_self m⟩
  else 0

/-- Definitional expansion of `liftStepCoeffs`. -/
theorem liftStepCoeffs_def (m : ℕ) (g₀ gₘ : ℝ) (v : Fin (m + 1) → ℝ) :
    liftStepCoeffs m g₀ gₘ v = fun k : ℤ ↦
      if k = -1 then
        g₀ - 4 * v 0 - if hm : 1 ≤ m then v ⟨1, by omega⟩ else 0
      else if hk : 0 ≤ k ∧ k ≤ m then
        v ⟨k.toNat, by omega⟩
      else if k = (m : ℤ) + 1 then
        gₘ - (if hm : 1 ≤ m then v ⟨m - 1, by omega⟩ else 0) - 4 * v ⟨m, Nat.lt_succ_self m⟩
      else 0 := rfl

/-- Pointwise evaluation of `liftStepCoeffs`. -/
@[simp, grind =] theorem liftStepCoeffs_apply (m : ℕ) (g₀ gₘ : ℝ) (v : Fin (m + 1) → ℝ) (k : ℤ) :
    liftStepCoeffs m g₀ gₘ v k =
      if k = -1 then
        g₀ - 4 * v 0 - if hm : 1 ≤ m then v ⟨1, by omega⟩ else 0
      else if hk : 0 ≤ k ∧ k ≤ m then
        v ⟨k.toNat, by omega⟩
      else if k = (m : ℤ) + 1 then
        gₘ - (if hm : 1 ≤ m then v ⟨m - 1, by omega⟩ else 0) - 4 * v ⟨m, Nat.lt_succ_self m⟩
      else 0 := rfl

/-- Ghost coefficient `liftStepCoeffs m g₀ gₘ v (-1)` for `1 ≤ m`. -/
theorem liftStepCoeffs_neg_one {m : ℕ} (hm : 1 ≤ m) (g₀ gₘ : ℝ) (v : Fin (m + 1) → ℝ) :
    liftStepCoeffs m g₀ gₘ v (-1) = g₀ - 4 * v 0 - v ⟨1, by omega⟩ := by
  simp [liftStepCoeffs_apply, hm]

/-- Grid-node value `liftStepCoeffs m g₀ gₘ v k` for `k : Fin (m + 1)`. -/
theorem liftStepCoeffs_fin (m : ℕ) (g₀ gₘ : ℝ) (v : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    liftStepCoeffs m g₀ gₘ v (k : ℕ) = v k := by
  have hk0 : (0 : ℤ) ≤ (k : ℕ) := Int.natCast_nonneg k
  have hkm : ((k : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hk_ne : ((k : ℕ) : ℤ) ≠ -1 := by omega
  simp [liftStepCoeffs_apply, hk_ne, hk0, hkm]

/-- Ghost coefficient `liftStepCoeffs m g₀ gₘ v (m + 1)` for `1 ≤ m`. -/
theorem liftStepCoeffs_succ_m {m : ℕ} (hm : 1 ≤ m) (g₀ gₘ : ℝ) (v : Fin (m + 1) → ℝ) :
    liftStepCoeffs m g₀ gₘ v ((m : ℤ) + 1) =
      gₘ - v ⟨m - 1, by omega⟩ - 4 * v ⟨m, Nat.lt_succ_self m⟩ := by
  rw [liftStepCoeffs_apply, ite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_left rfl, dite_eq_left hm]

/-- Support property: `liftStepCoeffs m g₀ gₘ v` vanishes outside `[-1, m + 1]`. -/
theorem liftStepCoeffs_eq_zero_of_not_mem (m : ℕ) (g₀ gₘ : ℝ) (v : Fin (m + 1) → ℝ)
    {k : ℤ} (hk : k ∉ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1)) :
    liftStepCoeffs m g₀ gₘ v k = 0 := by
  rw [Finset.mem_Icc, not_and_or] at hk
  have h1 : k ≠ -1 := by omega
  have h2 : ¬ (0 ≤ k ∧ k ≤ m) := by omega
  have h3 : k ≠ (m : ℤ) + 1 := by omega
  simp [liftStepCoeffs_apply, h1, h2, h3]

private lemma fin_succ_ne {m : ℕ} (i : Fin (m + 1)) (hlt : (i : ℕ) + 1 < m + 1) :
    (⟨(i : ℕ) + 1, hlt⟩ : Fin (m + 1)) ≠ i := fun h' ↦ by
  have hv : (i : ℕ) + 1 = (i : ℕ) := congrArg Fin.val h'; omega

private lemma fin_mulVec_row_zero {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : Fin (m + 1) → ℝ)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) ≠ 0 → (j : ℕ) ≠ 1 → A 0 j = 0) :
    (A *ᵥ v) 0 = A 0 0 * v 0 + A 0 ⟨1, by omega⟩ * v ⟨1, by omega⟩ := by
  let j₂ : Fin (m + 1) := ⟨1, by omega⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ ({0, j₂} : Finset _))
    fun j _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [hzero j (fun h0 ↦ hnot.1 (Fin.ext h0)) (fun h1 ↦ hnot.2 (Fin.ext h1))],
    Finset.sum_pair (fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₂] at this; omega)]

private lemma fin_mulVec_row_last {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : Fin (m + 1) → ℝ)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) ≠ m - 1 → (j : ℕ) ≠ m →
      A ⟨m, Nat.lt_succ_self m⟩ j = 0) :
    (A *ᵥ v) ⟨m, Nat.lt_succ_self m⟩ =
      A ⟨m, Nat.lt_succ_self m⟩ ⟨m - 1, by omega⟩ * v ⟨m - 1, by omega⟩ +
        A ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_self m⟩ * v ⟨m, Nat.lt_succ_self m⟩ := by
  let j₁ : Fin (m + 1) := ⟨m - 1, by omega⟩
  let j₂ : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset _))
    fun j _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [hzero j (fun h1 ↦ hnot.1 (Fin.ext h1)) (fun h2 ↦ hnot.2 (Fin.ext h2))],
    Finset.sum_pair (fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₁, j₂] at this; omega)]

private lemma fin_mulVec_row_interior {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (v : Fin (m + 1) → ℝ) {i : Fin (m + 1)} (hi0 : (i : ℕ) ≠ 0) (him : (i : ℕ) ≠ m)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≠ (i : ℕ) → j ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 →
      A i j = 0) :
    (A *ᵥ v) i =
      A i ⟨(i : ℕ) - 1, by omega⟩ * v ⟨(i : ℕ) - 1, by omega⟩ + A i i * v i +
        A i ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ *
          v ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ := by
  have hilt : (i : ℕ) < m := by have := i.isLt; omega
  let j₁ : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
  let j₃ : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
  have h12 : j₁ ≠ i := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₁] at this; omega
  have h13 : j₁ ≠ j₃ := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₁, j₃] at this; omega
  have h23 : i ≠ j₃ := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₃] at this; omega
  rw [Matrix.mulVec, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ ({j₁, i, j₃} : Finset _)) fun j _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have ha : (j : ℕ) + 1 ≠ (i : ℕ) := fun h' ↦ hnot.1 (Fin.ext (by dsimp [j₁]; omega))
      have hc : (j : ℕ) ≠ (i : ℕ) + 1 := fun h' ↦ hnot.2.2 (Fin.ext (by dsimp [j₃]; omega))
      simp [hzero j ha hnot.2.1 hc],
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]

private lemma fin_offDiagRowSum_zero {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) ≠ 0 → (j : ℕ) ≠ 1 → A 0 j = 0) :
    A.offDiagRowSum 0 = |A 0 ⟨1, by omega⟩| := by
  let j₀ : Fin (m + 1) := ⟨1, by omega⟩
  have hne : j₀ ≠ 0 := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₀] at this; omega
  have hsub : ({j₀} : Finset (Fin (m + 1))) ⊆ Finset.univ.erase 0 :=
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  rw [Matrix.offDiagRowSum_def, ← Finset.sum_subset hsub fun j hj hnot ↦ by
      rw [Finset.mem_erase] at hj; rw [Finset.mem_singleton] at hnot
      simp [hzero j (fun h0 ↦ hj.1 (Fin.ext h0)) (fun h1 ↦ hnot (Fin.ext h1))],
    Finset.sum_singleton, Real.norm_eq_abs]

private lemma fin_offDiagRowSum_last {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) ≠ m - 1 → (j : ℕ) ≠ m →
      A ⟨m, Nat.lt_succ_self m⟩ j = 0) :
    A.offDiagRowSum ⟨m, Nat.lt_succ_self m⟩ =
      |A ⟨m, Nat.lt_succ_self m⟩ ⟨m - 1, by omega⟩| := by
  let idxm : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let j₀ : Fin (m + 1) := ⟨m - 1, by omega⟩
  have hne : j₀ ≠ idxm := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₀, idxm] at this; omega
  have hsub : ({j₀} : Finset (Fin (m + 1))) ⊆ Finset.univ.erase idxm :=
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  rw [Matrix.offDiagRowSum_def, ← Finset.sum_subset hsub fun j hj hnot ↦ by
      rw [Finset.mem_erase] at hj; rw [Finset.mem_singleton] at hnot
      simp [hzero j (fun h1 ↦ hnot (Fin.ext h1)) (fun h2 ↦ hj.1 (Fin.ext h2))],
    Finset.sum_singleton, Real.norm_eq_abs]

private lemma fin_offDiagRowSum_interior {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {i : Fin (m + 1)} (hi0 : (i : ℕ) ≠ 0) (him : (i : ℕ) ≠ m)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≠ (i : ℕ) → j ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 →
      A i j = 0) :
    A.offDiagRowSum i =
      |A i ⟨(i : ℕ) - 1, by omega⟩| + |A i ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩| := by
  have hilt : (i : ℕ) < m := by have := i.isLt; omega
  let j₁ : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
  let j₂ : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
  have h1 : j₁ ≠ i := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₁] at this; omega
  have h2 : j₂ ≠ i := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₂] at this; omega
  have h12 : j₁ ≠ j₂ := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₁, j₂] at this; omega
  have hsub : ({j₁, j₂} : Finset (Fin (m + 1))) ⊆ Finset.univ.erase i :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩)⟩
  rw [Matrix.offDiagRowSum_def, ← Finset.sum_subset hsub fun j hj hnot ↦ by
      rw [Finset.mem_erase] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have ha : (j : ℕ) + 1 ≠ (i : ℕ) := fun h' ↦ hnot.1 (Fin.ext (by dsimp [j₁]; omega))
      have hc : (j : ℕ) ≠ (i : ℕ) + 1 := fun h' ↦ hnot.2 (Fin.ext (by dsimp [j₂]; omega))
      simp [hzero j ha hj.1 hc],
    Finset.sum_pair h12, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma linearizedStepMatrix_mulVec_zero {m : ℕ} (hm : 1 ≤ m) (dt h ν : ℝ)
    (σPrev : ℤ → ℝ) (v : Fin (m + 1) → ℝ) :
    (linearizedStepMatrix m dt h ν σPrev *ᵥ v) 0 =
      (linDiagCoeff dt h ν (nodalSplineDeriv h σPrev 0) -
        4 * linSubCoeff dt h ν (nodalSplineVal σPrev 0) (nodalSplineDeriv h σPrev 0)) * v 0 +
      (linSuperCoeff dt h ν (nodalSplineVal σPrev 0) (nodalSplineDeriv h σPrev 0) -
        linSubCoeff dt h ν (nodalSplineVal σPrev 0) (nodalSplineDeriv h σPrev 0)) *
        v ⟨1, by omega⟩ := by
  rw [fin_mulVec_row_zero hm _ v fun j h0 h1 ↦ by simp [linearizedStepMatrix_apply, h0, h1]]
  simp [linearizedStepMatrix_apply]

private lemma linearizedStepMatrix_mulVec_last {m : ℕ} (hm : 1 ≤ m) (dt h ν : ℝ)
    (σPrev : ℤ → ℝ) (v : Fin (m + 1) → ℝ) :
    (linearizedStepMatrix m dt h ν σPrev *ᵥ v) ⟨m, Nat.lt_succ_self m⟩ =
      (linSubCoeff dt h ν (nodalSplineVal σPrev m) (nodalSplineDeriv h σPrev m) -
        linSuperCoeff dt h ν (nodalSplineVal σPrev m) (nodalSplineDeriv h σPrev m)) *
        v ⟨m - 1, by omega⟩ +
      (linDiagCoeff dt h ν (nodalSplineDeriv h σPrev m) -
        4 * linSuperCoeff dt h ν (nodalSplineVal σPrev m) (nodalSplineDeriv h σPrev m)) *
        v ⟨m, Nat.lt_succ_self m⟩ := by
  have hm_ne : m ≠ 0 := by omega
  have hm1_ne : m ≠ m - 1 := by omega
  rw [fin_mulVec_row_last hm _ v fun j h1 h2 ↦ by simp [linearizedStepMatrix_apply, hm_ne, h1, h2]]
  simp [linearizedStepMatrix_apply, hm_ne, hm1_ne]

private lemma linearizedStepMatrix_mulVec_interior {m : ℕ} (dt h ν : ℝ)
    (σPrev : ℤ → ℝ) (v : Fin (m + 1) → ℝ) {i : Fin (m + 1)}
    (hi0 : (i : ℕ) ≠ 0) (him : (i : ℕ) ≠ m) :
    (linearizedStepMatrix m dt h ν σPrev *ᵥ v) i =
      linSubCoeff dt h ν (nodalSplineVal σPrev (i : ℕ)) (nodalSplineDeriv h σPrev (i : ℕ)) *
        v ⟨(i : ℕ) - 1, by omega⟩ +
      linDiagCoeff dt h ν (nodalSplineDeriv h σPrev (i : ℕ)) * v i +
      linSuperCoeff dt h ν (nodalSplineVal σPrev (i : ℕ)) (nodalSplineDeriv h σPrev (i : ℕ)) *
        v ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ := by
  have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
  have hilt : (i : ℕ) + 1 < m + 1 := by have := i.isLt; omega
  rw [fin_mulVec_row_interior _ v hi0 him fun j h1 h2 h3 ↦ by
    simp [linearizedStepMatrix_apply, hi0, him, h1, h2, h3]]
  simp only [linearizedStepMatrix_apply, hi0, him, ↓reduceIte,
    (by omega : (i : ℕ) - 1 + 1 = (i : ℕ)), fin_succ_ne i hilt]
  split_ifs <;> first | omega | ring

private lemma alg_ghost_left (a b c x0 x1 g0 r : ℝ) :
    (b - 4 * a) * x0 + (c - a) * x1 = r - a * g0 ↔
      a * (g0 - 4 * x0 - x1) + b * x0 + c * x1 = r := by
  constructor <;> intro h <;> linarith

private lemma alg_ghost_right (a b c xm1 xm gm r : ℝ) :
    (a - c) * xm1 + (b - 4 * c) * xm = r - c * gm ↔
      a * xm1 + b * xm + c * (gm - xm1 - 4 * xm) = r := by
  constructor <;> intro h <;> linarith

private lemma linearizedStepMatrix_mulVec_row_iff {m : ℕ} (hm : 1 ≤ m) (dt h ν : ℝ)
    (σPrev σCurr : ℤ → ℝ) (g₀ gₘ : ℝ)
    (hneg1 : σCurr (-1) = g₀ - 4 * σCurr 0 - σCurr 1)
    (hsuccm : σCurr ((m : ℤ) + 1) = gₘ - σCurr ((m : ℤ) - 1) - 4 * σCurr (m : ℤ))
    (i : Fin (m + 1)) :
    (linearizedStepMatrix m dt h ν σPrev *ᵥ (fun k : Fin (m + 1) ↦ σCurr (k : ℕ))) i =
        linearizedStepRhs m dt h ν σPrev g₀ gₘ i ↔
      linCollocLhs dt h ν σPrev σCurr (i : ℕ) = linCollocRhs dt h ν σPrev (i : ℕ) := by
  let v : Fin (m + 1) → ℝ := fun k ↦ σCurr (k : ℕ)
  by_cases hi0 : (i : ℕ) = 0
  · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq
    rw [linearizedStepMatrix_mulVec_zero hm, linearizedStepRhs_apply]; dsimp only [v]
    simp only [Fin.val_zero, ↓reduceIte, Nat.cast_zero, zero_sub, zero_add, Nat.cast_one,
      linCollocLhs_apply, hneg1]
    exact alg_ghost_left _ _ _ _ _ _ _
  · by_cases him : (i : ℕ) = m
    · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him; subst hi_eq
      have hm_sub : (((m - 1 : ℕ) : ℤ)) = (m : ℤ) - 1 := by omega
      rw [linearizedStepMatrix_mulVec_last hm, linearizedStepRhs_apply]; dsimp only [v]
      split_ifs
      · exfalso; omega
      · rw [hm_sub, linCollocLhs_apply, hsuccm]; exact alg_ghost_right _ _ _ _ _ _ _
    · rw [linearizedStepMatrix_mulVec_interior dt h ν σPrev v hi0 him, linearizedStepRhs_apply]
      dsimp only [v]; rw [ite_eq_right hi0, ite_eq_right him]
      have him1_z : (((i : ℕ) - 1 : ℕ) : ℤ) = ((i : ℕ) : ℤ) - 1 := by omega
      rw [him1_z, linCollocLhs_apply, Nat.cast_add, Nat.cast_one]

/-- Equivalence between the full `(m + 3)` linearized collocation and repaired boundary system
for `σCurr : ℤ → ℝ` and the boundary-eliminated matrix system for `(fun i ↦ σCurr (i : ℕ))`
together with the two eliminated ghost formulas (`1 ≤ m`). -/
theorem linearizedStepMatrix_mulVec_eq_iff {m : ℕ} (hm : 1 ≤ m) (dt h ν : ℝ)
    (σPrev σCurr : ℤ → ℝ) (g₀ gₘ : ℝ) :
    ((∀ i ∈ Finset.Icc (0 : ℤ) (m : ℤ),
        linCollocLhs dt h ν σPrev σCurr i = linCollocRhs dt h ν σPrev i) ∧
      nodalSplineVal σCurr 0 = g₀ ∧ nodalSplineVal σCurr (m : ℤ) = gₘ) ↔
    (linearizedStepMatrix m dt h ν σPrev *ᵥ (fun i : Fin (m + 1) ↦ σCurr (i : ℕ)) =
      linearizedStepRhs m dt h ν σPrev g₀ gₘ ∧
      σCurr (-1) = g₀ - 4 * σCurr 0 - σCurr 1 ∧
      σCurr ((m : ℤ) + 1) = gₘ - σCurr ((m : ℤ) - 1) - 4 * σCurr (m : ℤ)) := by
  have hb0 : nodalSplineVal σCurr 0 = g₀ ↔ σCurr (-1) = g₀ - 4 * σCurr 0 - σCurr 1 := by
    simp only [nodalSplineVal_apply, zero_sub, zero_add]; constructor <;> intro hEq <;> linarith
  have hbm : nodalSplineVal σCurr (m : ℤ) = gₘ ↔
      σCurr ((m : ℤ) + 1) = gₘ - σCurr ((m : ℤ) - 1) - 4 * σCurr (m : ℤ) := by
    simp only [nodalSplineVal_apply]; constructor <;> intro hEq <;> linarith
  constructor
  · rintro ⟨hcolloc, hg0, hgm⟩
    have hneg1 := hb0.mp hg0; have hsuccm := hbm.mp hgm
    refine ⟨funext fun i ↦ ?_, hneg1, hsuccm⟩
    rw [linearizedStepMatrix_mulVec_row_iff hm dt h ν σPrev σCurr g₀ gₘ hneg1 hsuccm i]
    exact hcolloc _
      (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ i.isLt⟩)
  · rintro ⟨hmul, hneg1, hsuccm⟩
    refine ⟨fun k hk ↦ ?_, hb0.mpr hneg1, hbm.mpr hsuccm⟩
    rw [Finset.mem_Icc] at hk
    let i : Fin (m + 1) := ⟨k.toNat, by omega⟩
    have hik : ((i : ℕ) : ℤ) = k := by dsimp [i]; omega
    rw [← hik, ← linearizedStepMatrix_mulVec_row_iff hm dt h ν σPrev σCurr g₀ gₘ hneg1 hsuccm i]
    exact congrFun hmul i

/-- Equivalence between `linearizedStepMatrix *ᵥ v = linearizedStepRhs` and the full
`(m + 3)` linearized collocation and repaired boundary system for `liftStepCoeffs m g₀ gₘ v`. -/
theorem linearizedStepMatrix_mulVec_liftStepCoeffs_iff {m : ℕ} (hm : 1 ≤ m) (dt h ν : ℝ)
    (σPrev : ℤ → ℝ) (g₀ gₘ : ℝ) (v : Fin (m + 1) → ℝ) :
    linearizedStepMatrix m dt h ν σPrev *ᵥ v = linearizedStepRhs m dt h ν σPrev g₀ gₘ ↔
      (∀ i ∈ Finset.Icc (0 : ℤ) (m : ℤ),
          linCollocLhs dt h ν σPrev (liftStepCoeffs m g₀ gₘ v) i =
            linCollocRhs dt h ν σPrev i) ∧
        nodalSplineVal (liftStepCoeffs m g₀ gₘ v) 0 = g₀ ∧
        nodalSplineVal (liftStepCoeffs m g₀ gₘ v) (m : ℤ) = gₘ := by
  have hfun : (fun i : Fin (m + 1) ↦ liftStepCoeffs m g₀ gₘ v (i : ℕ)) = v :=
    funext fun i ↦ liftStepCoeffs_fin m g₀ gₘ v i
  have hneg1 : liftStepCoeffs m g₀ gₘ v (-1) =
      g₀ - 4 * liftStepCoeffs m g₀ gₘ v 0 - liftStepCoeffs m g₀ gₘ v 1 := by
    rw [liftStepCoeffs_neg_one hm, show (0 : ℤ) = ((0 : Fin (m + 1)) : ℕ) by simp,
      show (1 : ℤ) = ((⟨1, by omega⟩ : Fin (m + 1)) : ℕ) by simp,
      liftStepCoeffs_fin, liftStepCoeffs_fin]
  have hsuccm : liftStepCoeffs m g₀ gₘ v ((m : ℤ) + 1) =
      gₘ - liftStepCoeffs m g₀ gₘ v ((m : ℤ) - 1) - 4 * liftStepCoeffs m g₀ gₘ v (m : ℤ) := by
    rw [liftStepCoeffs_succ_m hm,
      show (m : ℤ) - 1 = ((⟨m - 1, by omega⟩ : Fin (m + 1)) : ℕ) by simp [Nat.cast_sub hm],
      show (m : ℤ) = ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) : ℕ) by simp,
      liftStepCoeffs_fin, liftStepCoeffs_fin]
  rw [linearizedStepMatrix_mulVec_eq_iff hm dt h ν σPrev (liftStepCoeffs m g₀ gₘ v) g₀ gₘ, hfun]
  exact ⟨fun hsys ↦ ⟨hsys, hneg1, hsuccm⟩, fun ⟨hsys, _, _⟩ ↦ hsys⟩

private lemma linear_row_zero_dom {dt h ν d₀ dx₀ : ℝ} (hdt : 0 < dt) (hh : 0 < h) (hν : 0 < ν)
    (hpec : h * |d₀| < 2 * ν) :
    |linSuperCoeff dt h ν d₀ dx₀ - linSubCoeff dt h ν d₀ dx₀| <
      |linDiagCoeff dt h ν dx₀ - 4 * linSubCoeff dt h ν d₀ dx₀| := by
  have hh0 : h ≠ 0 := hh.ne'
  have hdiff : linSuperCoeff dt h ν d₀ dx₀ - linSubCoeff dt h ν d₀ dx₀ =
      (3 * dt / h ^ 2) * (h * d₀) := by
    simp only [linSuperCoeff_apply, linSubCoeff_apply]; field_simp; ring
  have hdiag : linDiagCoeff dt h ν dx₀ - 4 * linSubCoeff dt h ν d₀ dx₀ =
      (6 * dt / h ^ 2) * (3 * ν + h * d₀) := by
    simp only [linDiagCoeff_apply, linSubCoeff_apply]; field_simp; ring
  have hlb : -(h * |d₀|) ≤ h * d₀ := by have := neg_abs_le d₀; nlinarith
  have hdom : |h * d₀| < 2 * (3 * ν + h * d₀) := by rw [abs_mul, abs_of_pos hh]; linarith
  have hc : 0 < 3 * dt / h ^ 2 := by positivity
  rw [hdiff, hdiag, abs_mul (3 * dt / h ^ 2), abs_mul (6 * dt / h ^ 2), abs_of_pos hc,
    abs_of_pos (by positivity : 0 < 6 * dt / h ^ 2),
    abs_of_pos (by linarith : 0 < 3 * ν + h * d₀)]
  calc (3 * dt / h ^ 2) * |h * d₀|
      < (3 * dt / h ^ 2) * (2 * (3 * ν + h * d₀)) := mul_lt_mul_of_pos_left hdom hc
    _ = (6 * dt / h ^ 2) * (3 * ν + h * d₀) := by ring

private lemma linear_row_last_dom {dt h ν dₘ dxₘ : ℝ} (hdt : 0 < dt) (hh : 0 < h) (hν : 0 < ν)
    (hpec : h * |dₘ| < 2 * ν) :
    |linSubCoeff dt h ν dₘ dxₘ - linSuperCoeff dt h ν dₘ dxₘ| <
      |linDiagCoeff dt h ν dxₘ - 4 * linSuperCoeff dt h ν dₘ dxₘ| := by
  have hh0 : h ≠ 0 := hh.ne'
  have hdiff : linSubCoeff dt h ν dₘ dxₘ - linSuperCoeff dt h ν dₘ dxₘ =
      -(3 * dt / h ^ 2) * (h * dₘ) := by
    simp only [linSubCoeff_apply, linSuperCoeff_apply]; field_simp; ring
  have hdiag : linDiagCoeff dt h ν dxₘ - 4 * linSuperCoeff dt h ν dₘ dxₘ =
      (6 * dt / h ^ 2) * (3 * ν - h * dₘ) := by
    simp only [linDiagCoeff_apply, linSuperCoeff_apply]; field_simp; ring
  have hub : h * dₘ ≤ h * |dₘ| := mul_le_mul_of_nonneg_left (le_abs_self dₘ) hh.le
  have hdom : |h * dₘ| < 2 * (3 * ν - h * dₘ) := by rw [abs_mul, abs_of_pos hh]; linarith
  have hc : 0 < 3 * dt / h ^ 2 := by positivity
  rw [hdiff, hdiag, abs_mul (-(3 * dt / h ^ 2)), abs_mul (6 * dt / h ^ 2), abs_neg,
    abs_of_pos hc, abs_of_pos (by positivity : 0 < 6 * dt / h ^ 2),
    abs_of_pos (by linarith : 0 < 3 * ν - h * dₘ)]
  calc (3 * dt / h ^ 2) * |h * dₘ|
      < (3 * dt / h ^ 2) * (2 * (3 * ν - h * dₘ)) := mul_lt_mul_of_pos_left hdom hc
    _ = (6 * dt / h ^ 2) * (3 * ν - h * dₘ) := by ring

private lemma linear_row_interior_dom {dt h ν d dx : ℝ} (hdt : 0 < dt) (hh : 0 < h) (hν : 0 < ν)
    (hstep : 6 * dt * |dx| + 3 * (dt / h) * |d| < 2) :
    |linSubCoeff dt h ν d dx| + |linSuperCoeff dt h ν d dx| < |linDiagCoeff dt h ν dx| := by
  let diff : ℝ := ν * dt / h ^ 2
  let dxt : ℝ := dt * dx
  let adxt : ℝ := dt * |dx|
  let dt_d : ℝ := (dt / h) * |d|
  have hdiff_pos : 0 < diff := by positivity
  have hadxt_nonneg : 0 ≤ adxt := by positivity
  have hdt_d_nonneg : 0 ≤ dt_d := by positivity
  have hdx_neg : -adxt ≤ dxt := by have := neg_abs_le dx; dsimp [adxt, dxt]; nlinarith
  have hstep' : 6 * adxt + 3 * dt_d < 2 := by dsimp [adxt, dt_d]; linarith [hstep]
  let p : ℝ := 1 + dxt - 3 * diff
  let q : ℝ := (3 * dt / (2 * h)) * d
  have hsub : linSubCoeff dt h ν d dx = p - q := by
    simp only [linSubCoeff_apply, p, q, dxt, diff]; ring
  have hsup : linSuperCoeff dt h ν d dx = p + q := by
    simp only [linSuperCoeff_apply, p, q, dxt, diff]; ring
  have hdiag_eq : linDiagCoeff dt h ν dx = 4 + 4 * dxt + 6 * diff := by
    simp only [linDiagCoeff_apply, dxt, diff]; ring
  have htri : |linSubCoeff dt h ν d dx| + |linSuperCoeff dt h ν d dx| ≤ 2 * |p| + 2 * |q| := by
    rw [hsub, hsup]; linarith [abs_sub p q, abs_add_le p q]
  have hq2 : 2 * |q| = 3 * dt_d := by
    dsimp [q, dt_d]; rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * dt / (2 * h))]; ring
  rw [abs_of_pos (show 0 < linDiagCoeff dt h ν dx by rw [hdiag_eq]; linarith)]
  refine htri.trans_lt ?_; rw [hq2, hdiag_eq]
  rcases le_or_gt 0 p with hp | hp <;> [rw [abs_of_nonneg hp]; rw [abs_of_neg hp]] <;>
    (dsimp [p]; linarith)

/-- **Strict row diagonal dominance of `linearizedStepMatrix`**: for `1 ≤ m`, positive `ν`, `h`,
`dt`, boundary cell-Péclet bounds `h * |nodalSplineVal σPrev 0| < 2 * ν` and
`h * |nodalSplineVal σPrev m| < 2 * ν`, and interior step-size bounds
`6 * dt * |nodalSplineDeriv h σPrev i| + 3 * (dt / h) * |nodalSplineVal σPrev i| < 2` for
`i ∈ Finset.Ioo 0 m`, `linearizedStepMatrix m dt h ν σPrev` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_linearizedStepMatrix {m : ℕ} (hm : 1 ≤ m) {dt h ν : ℝ}
    (hdt : 0 < dt) (hh : 0 < h) (hν : 0 < ν) (σPrev : ℤ → ℝ)
    (hpec0 : h * |nodalSplineVal σPrev 0| < 2 * ν)
    (hpecm : h * |nodalSplineVal σPrev (m : ℤ)| < 2 * ν)
    (hint : ∀ i ∈ Finset.Ioo (0 : ℤ) (m : ℤ),
      6 * dt * |nodalSplineDeriv h σPrev i| + 3 * (dt / h) * |nodalSplineVal σPrev i| < 2) :
    (linearizedStepMatrix m dt h ν σPrev).IsStrictlyRowDiagDominant := by
  intro i
  rw [Real.norm_eq_abs]
  by_cases hi0 : (i : ℕ) = 0
  · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq
    rw [fin_offDiagRowSum_zero hm _ fun j h0 h1 ↦ by simp [linearizedStepMatrix_apply, h0, h1]]
    simp only [linearizedStepMatrix_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte,
      Nat.one_ne_zero]
    exact linear_row_zero_dom hdt hh hν hpec0
  · by_cases him : (i : ℕ) = m
    · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him; subst hi_eq
      have hm_ne : m ≠ 0 := by omega
      have hm1_ne : m ≠ m - 1 := by omega
      rw [fin_offDiagRowSum_last hm _ fun j h1 h2 ↦ by
        simp [linearizedStepMatrix_apply, hm_ne, h1, h2]]
      simp only [linearizedStepMatrix_apply, hm_ne, ↓reduceIte, hm1_ne]
      exact linear_row_last_dom hdt hh hν hpecm
    · have hilt : (i : ℕ) < m := by have := i.isLt; omega
      have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
      rw [fin_offDiagRowSum_interior _ hi0 him fun j h1 h2 h3 ↦ by
        simp [linearizedStepMatrix_apply, hi0, him, h1, h2, h3]]
      have h1 : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
      have h2 := fin_succ_ne i (by omega)
      simp only [linearizedStepMatrix_apply, hi0, him, ↓reduceIte, h1, h2]
      split_ifs <;> first
        | omega
        | exact linear_row_interior_dom hdt hh hν
            (hint ((i : ℕ) : ℤ) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩))

/-- Invertibility (`IsUnit`) of `linearizedStepMatrix` under the cell-Péclet boundary bounds and
interior step-size bounds. -/
theorem isUnit_linearizedStepMatrix {m : ℕ} (hm : 1 ≤ m) {dt h ν : ℝ} (hdt : 0 < dt)
    (hh : 0 < h) (hν : 0 < ν) (σPrev : ℤ → ℝ)
    (hpec0 : h * |nodalSplineVal σPrev 0| < 2 * ν)
    (hpecm : h * |nodalSplineVal σPrev (m : ℤ)| < 2 * ν)
    (hint : ∀ i ∈ Finset.Ioo (0 : ℤ) (m : ℤ),
      6 * dt * |nodalSplineDeriv h σPrev i| + 3 * (dt / h) * |nodalSplineVal σPrev i| < 2) :
    IsUnit (linearizedStepMatrix m dt h ν σPrev) :=
  (isStrictlyRowDiagDominant_linearizedStepMatrix hm hdt hh hν σPrev hpec0 hpecm hint).isUnit

/-- Bijectivity of `(linearizedStepMatrix m dt h ν σPrev).mulVec` under the cell-Péclet boundary
bounds and interior step-size bounds. -/
theorem mulVec_bijective_linearizedStepMatrix {m : ℕ} (hm : 1 ≤ m) {dt h ν : ℝ} (hdt : 0 < dt)
    (hh : 0 < h) (hν : 0 < ν) (σPrev : ℤ → ℝ)
    (hpec0 : h * |nodalSplineVal σPrev 0| < 2 * ν)
    (hpecm : h * |nodalSplineVal σPrev (m : ℤ)| < 2 * ν)
    (hint : ∀ i ∈ Finset.Ioo (0 : ℤ) (m : ℤ),
      6 * dt * |nodalSplineDeriv h σPrev i| + 3 * (dt / h) * |nodalSplineVal σPrev i| < 2) :
    Function.Bijective (linearizedStepMatrix m dt h ν σPrev).mulVec :=
  (isStrictlyRowDiagDominant_linearizedStepMatrix hm hdt hh hν σPrev
    hpec0 hpecm hint).mulVec_bijective

/-- Unique solvability of the reduced `(m + 1) × (m + 1)` linearized step system for arbitrary
boundary data `g₀`, `gₘ`. -/
theorem existsUnique_linearizedStep_fin {m : ℕ} (hm : 1 ≤ m) {dt h ν : ℝ} (hdt : 0 < dt)
    (hh : 0 < h) (hν : 0 < ν) (σPrev : ℤ → ℝ) (g₀ gₘ : ℝ)
    (hpec0 : h * |nodalSplineVal σPrev 0| < 2 * ν)
    (hpecm : h * |nodalSplineVal σPrev (m : ℤ)| < 2 * ν)
    (hint : ∀ i ∈ Finset.Ioo (0 : ℤ) (m : ℤ),
      6 * dt * |nodalSplineDeriv h σPrev i| + 3 * (dt / h) * |nodalSplineVal σPrev i| < 2) :
    ∃! v : Fin (m + 1) → ℝ,
      linearizedStepMatrix m dt h ν σPrev *ᵥ v = linearizedStepRhs m dt h ν σPrev g₀ gₘ :=
  (mulVec_bijective_linearizedStepMatrix hm hdt hh hν σPrev hpec0 hpecm hint).existsUnique _

/-- Unique recovery of the full `ℤ → ℝ` coefficient sequence supported on `[-1, m + 1]`
(including the ghost coefficients `σ (-1)` and `σ (m + 1)`) solving the linearized collocation
and repaired boundary system. -/
theorem existsUnique_linearizedStep_coeffs {m : ℕ} (hm : 1 ≤ m) {dt h ν : ℝ} (hdt : 0 < dt)
    (hh : 0 < h) (hν : 0 < ν) (σPrev : ℤ → ℝ) (g₀ gₘ : ℝ)
    (hpec0 : h * |nodalSplineVal σPrev 0| < 2 * ν)
    (hpecm : h * |nodalSplineVal σPrev (m : ℤ)| < 2 * ν)
    (hint : ∀ i ∈ Finset.Ioo (0 : ℤ) (m : ℤ),
      6 * dt * |nodalSplineDeriv h σPrev i| + 3 * (dt / h) * |nodalSplineVal σPrev i| < 2) :
    ∃! σCurr : ℤ → ℝ,
      (∀ k, k ∉ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) → σCurr k = 0) ∧
      (∀ i ∈ Finset.Icc (0 : ℤ) (m : ℤ),
        linCollocLhs dt h ν σPrev σCurr i = linCollocRhs dt h ν σPrev i) ∧
      nodalSplineVal σCurr 0 = g₀ ∧
      nodalSplineVal σCurr (m : ℤ) = gₘ := by
  obtain ⟨v, hv, hv_uniq⟩ :=
    existsUnique_linearizedStep_fin hm hdt hh hν σPrev g₀ gₘ hpec0 hpecm hint
  have hsys := (linearizedStepMatrix_mulVec_liftStepCoeffs_iff hm dt h ν σPrev g₀ gₘ v).mp hv
  refine ⟨liftStepCoeffs m g₀ gₘ v,
    ⟨fun k hk ↦ liftStepCoeffs_eq_zero_of_not_mem m g₀ gₘ v hk, hsys⟩, ?_⟩
  rintro σ' ⟨hsupp', hcolloc', hb0', hbm'⟩
  have hmul' := (linearizedStepMatrix_mulVec_eq_iff hm dt h ν σPrev σ' g₀ gₘ).mp
    ⟨hcolloc', hb0', hbm'⟩
  have hv_eq : (fun i : Fin (m + 1) ↦ σ' (i : ℕ)) = v := hv_uniq _ hmul'.1
  ext k
  by_cases hneg1 : k = -1
  · subst hneg1; rw [liftStepCoeffs_neg_one hm, hmul'.2.1]
    have h0 := congrFun hv_eq 0; have h1 := congrFun hv_eq ⟨1, by omega⟩
    dsimp at h0 h1; rw [h0, h1]
  · by_cases hk : 0 ≤ k ∧ k ≤ m
    · let idx : Fin (m + 1) := ⟨k.toNat, by omega⟩
      have hidx : ((idx : ℕ) : ℤ) = k := by dsimp [idx]; omega
      rw [← hidx, liftStepCoeffs_fin]; exact congrFun hv_eq idx
    · by_cases hsuccm : k = (m : ℤ) + 1
      · subst hsuccm; rw [liftStepCoeffs_succ_m hm, hmul'.2.2]
        have hm1 := congrFun hv_eq ⟨m - 1, by omega⟩
        have hmm := congrFun hv_eq ⟨m, Nat.lt_succ_self m⟩
        dsimp at hm1 hmm; rw [Nat.cast_sub hm, Nat.cast_one] at hm1; rw [hm1, hmm]
      · have hnot : k ∉ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := by rw [Finset.mem_Icc]; omega
        rw [hsupp' k hnot, liftStepCoeffs_eq_zero_of_not_mem m g₀ gₘ v hnot]

end LinearizedStep

/-! ### 4. Iterative Relaxation Process -/

section Relaxation

/-- Scalar relaxation update `σPrev + (1 / 2) * (σCand - σPrev)`. -/
def relaxStep (σPrev σCand : ℝ) : ℝ := σPrev + (1 / 2 : ℝ) * (σCand - σPrev)

/-- Definitional expansion of `relaxStep`. -/
theorem relaxStep_def (σPrev σCand : ℝ) :
    relaxStep σPrev σCand = σPrev + (1 / 2 : ℝ) * (σCand - σPrev) := rfl

/-- Pointwise evaluation of `relaxStep`. -/
@[simp, grind =] theorem relaxStep_apply (σPrev σCand : ℝ) :
    relaxStep σPrev σCand = σPrev + (1 / 2 : ℝ) * (σCand - σPrev) := rfl

/-- Componentwise relaxation update on coefficient vectors `ι → ℝ`. -/
def relaxStepVec {ι : Type*} (σPrev σCand : ι → ℝ) (i : ι) : ℝ := relaxStep (σPrev i) (σCand i)

/-- Definitional expansion of `relaxStepVec`. -/
theorem relaxStepVec_def {ι : Type*} (σPrev σCand : ι → ℝ) :
    relaxStepVec σPrev σCand = fun i ↦ relaxStep (σPrev i) (σCand i) := rfl

/-- Pointwise evaluation of `relaxStepVec`. -/
@[simp, grind =] theorem relaxStepVec_apply {ι : Type*} (σPrev σCand : ι → ℝ) (i : ι) :
    relaxStepVec σPrev σCand i = relaxStep (σPrev i) (σCand i) := rfl

/-- Midpoint identity `relaxStep σPrev σCand = (σPrev + σCand) / 2`. -/
theorem relaxStep_eq_midpoint (σPrev σCand : ℝ) :
    relaxStep σPrev σCand = (σPrev + σCand) / 2 := by rw [relaxStep_apply]; ring

/-- Fixed-point characterization: `relaxStep σPrev σCand = σCand ↔ σCand = σPrev`. -/
theorem relaxStep_eq_self_iff (σPrev σCand : ℝ) :
    relaxStep σPrev σCand = σCand ↔ σCand = σPrev := by
  rw [relaxStep_apply]; constructor <;> intro h <;> linarith

/-- Contraction of error when the candidate equals the fixed point `σStar`:
`relaxStep σPrev σStar - σStar = (1 / 2) * (σPrev - σStar)`. -/
theorem relaxStep_sub_fixed_eq (σPrev σStar : ℝ) :
    relaxStep σPrev σStar - σStar = (1 / 2 : ℝ) * (σPrev - σStar) := by rw [relaxStep_apply]; ring

/-- Triangle-inequality error bound for `relaxStep`: the relaxed error is at most the average of
the previous error and the candidate error. -/
theorem abs_relaxStep_sub_le (σPrev σCand σStar : ℝ) :
    |relaxStep σPrev σCand - σStar| ≤ (|σPrev - σStar| + |σCand - σStar|) / 2 := by
  have hmid : relaxStep σPrev σCand - σStar = ((σPrev - σStar) + (σCand - σStar)) / 2 := by
    rw [relaxStep_apply]; ring
  rw [hmid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le

/-- Strict error contraction: whenever `σCand` is strictly closer to `σStar` than `σPrev`, the
relaxed iterate `relaxStep σPrev σCand` is also strictly closer to `σStar` than `σPrev`. -/
theorem abs_relaxStep_sub_lt {σPrev σCand σStar : ℝ} (h : |σCand - σStar| < |σPrev - σStar|) :
    |relaxStep σPrev σCand - σStar| < |σPrev - σStar| := by
  linarith [abs_relaxStep_sub_le σPrev σCand σStar]

/-- Componentwise fixed-point characterization for `relaxStepVec`. -/
theorem relaxStepVec_eq_self_iff {ι : Type*} (σPrev σCand : ι → ℝ) :
    relaxStepVec σPrev σCand = σCand ↔ σCand = σPrev := by
  simp only [funext_iff, relaxStepVec_apply, relaxStep_eq_self_iff]

/-- Componentwise error contraction when `σCand` equals a fixed point `σStar`. -/
theorem relaxStepVec_sub_fixed_eq {ι : Type*} (σPrev σStar : ι → ℝ) (i : ι) :
    relaxStepVec σPrev σStar i - σStar i = (1 / 2 : ℝ) * (σPrev i - σStar i) :=
  relaxStep_sub_fixed_eq (σPrev i) (σStar i)

end Relaxation

end Papers.arxiv_2510_09408
