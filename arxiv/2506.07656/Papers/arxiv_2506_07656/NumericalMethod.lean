module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elishan C. Braun, Gabriella Bretti, Melania
   Di Fazio, Laura Medeghini, Mario Pezzella, "Data-Informed Mathematical Characterization of
   Absorption Properties in Artificial and Natural Porous Materials", arXiv:2506.07656,
   https://arxiv.org/abs/2506.07656, DOI: https://doi.org/10.1016/j.amc.2026.130132. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07656.AbsorptionData
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Method of Lines Heun Scheme, Composite Quadrature, and CFL Stability

Formalization under standard Lean axioms of Section 3.1 of Elishan C. Braun, Gabriella Bretti,
Melania Di Fazio, Laura Medeghini, and Mario Pezzella, *Data-Informed Mathematical
Characterization of Absorption Properties in Artificial and Natural Porous Materials*
(`arXiv:2506.07656v1`).

## Main declarations

- **Uniform spatio-temporal grids**:
  `Papers.arxiv_2506_07656.spatialGridPoint`,
  `Papers.arxiv_2506_07656.temporalGridPoint`,
  `Papers.arxiv_2506_07656.spatialGridPoint_endpoint`,
  `Papers.arxiv_2506_07656.temporalGridPoint_endpoint`.
- **Method of Lines (MOL) second-order Heun scheme and boundary conditions**:
  `Papers.arxiv_2506_07656.molSpatialDiff`,
  `Papers.arxiv_2506_07656.discreteImbibitionInit`,
  `Papers.arxiv_2506_07656.discreteImbibitionInit_eq_indicator`,
  `Papers.arxiv_2506_07656.molStepDirichlet`,
  `Papers.arxiv_2506_07656.molStepRobin`,
  `Papers.arxiv_2506_07656.molTrajectoryDirichlet`,
  `Papers.arxiv_2506_07656.molTrajectoryRobin`,
  `Papers.arxiv_2506_07656.molTrajectoryDirichlet_interior_succ`,
  `Papers.arxiv_2506_07656.molTrajectoryRobin_interior_succ`,
  `Papers.arxiv_2506_07656.robin_update_iff_backwardDiff`,
  `Papers.arxiv_2506_07656.molSpatialDiff_const`,
  `Papers.arxiv_2506_07656.molSpatialDiff_eq_zero_of_le_residual`,
  `Papers.arxiv_2506_07656.molTrajectoryDirichlet_const`,
  `Papers.arxiv_2506_07656.molTrajectoryRobin_const`.
- **Composite trapezoidal quadrature for absorbed fluid mass**:
  `Papers.arxiv_2506_07656.trapezoidalAbsorbedFluid`,
  `Papers.arxiv_2506_07656.trapezoidalAbsorbedFluid_eq_endpoint_sum`,
  `Papers.arxiv_2506_07656.trapezoidalAbsorbedFluid_nonneg`,
  `Papers.arxiv_2506_07656.trapezoidalAbsorbedFluid_le_capacity`,
  `Papers.arxiv_2506_07656.trapezoidalAbsorbedFluid_const`.
- **CFL stability condition and experimental convergence order**:
  `Papers.arxiv_2506_07656.SatisfiesCflCondition`,
  `Papers.arxiv_2506_07656.satisfiesCflCondition_iff_div_diffRate`,
  `Papers.arxiv_2506_07656.meanSpaceTimeError`,
  `Papers.arxiv_2506_07656.meanSpaceTimeError_triangle`,
  `Papers.arxiv_2506_07656.experimentalConvergenceOrder`,
  `Papers.arxiv_2506_07656.experimentalConvergenceOrder_eq_two`,
  `Papers.arxiv_2506_07656.numerical_benchmark_params_valid`,
  `Papers.arxiv_2506_07656.numerical_benchmark_reference_cfl`.

## Source correspondence

- `BBDMP.tex` (`arXiv:2506.07656v1`), Section 3.1
  (`\label{sec: Numerical_Method}`, lines 270--337): uniform grids `z_j = j \Delta z` and
  `t_k = k \Delta t`, MOL Heun scheme, discrete initial and
  Dirichlet/Robin boundary conditions, composite trapezoidal quadrature, CFL stability
  condition, benchmark parameters, and mean space-time
  error with experimental convergence order (`\label{eq:Error}`, Table `\ref{tab:Exp_Convergence}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_07656

/-! ### Uniform Spatio-Temporal Grids -/

/-- Spatial grid node `z_j = j * dz` on a uniform mesh with step size `dz`. -/
def spatialGridPoint (dz : ℝ) (j : ℕ) : ℝ := (j : ℝ) * dz

/-- Temporal grid node `t_k = k * dt` on a uniform mesh with step size `dt`. -/
def temporalGridPoint (dt : ℝ) (k : ℕ) : ℝ := (k : ℝ) * dt

theorem spatialGridPoint_def (dz : ℝ) (j : ℕ) : spatialGridPoint dz j = (j : ℝ) * dz := by
  unfold spatialGridPoint; rfl

theorem temporalGridPoint_def (dt : ℝ) (k : ℕ) : temporalGridPoint dt k = (k : ℝ) * dt := by
  unfold temporalGridPoint; rfl

@[simp, grind =]
theorem spatialGridPoint_zero (dz : ℝ) : spatialGridPoint dz 0 = 0 := by
  simp [spatialGridPoint]

@[simp, grind =]
theorem temporalGridPoint_zero (dt : ℝ) : temporalGridPoint dt 0 = 0 := by
  simp [temporalGridPoint]

/-- Right spatial domain endpoint `z_{Nz} = Nz * dz`. -/
theorem spatialGridPoint_endpoint (dz : ℝ) (Nz : ℕ) :
    spatialGridPoint dz Nz = (Nz : ℝ) * dz := by
  unfold spatialGridPoint; rfl

/-- Final simulation time `t_{Nt} = Nt * dt`. -/
theorem temporalGridPoint_endpoint (dt : ℝ) (Nt : ℕ) :
    temporalGridPoint dt Nt = (Nt : ℝ) * dt := by
  unfold temporalGridPoint; rfl

/-- For `0 ≤ dz` and `j ≤ Nz`, `z_j` lies in `[0, Nz * dz]`. -/
theorem spatialGridPoint_mem_Icc {dz : ℝ} (hdz : 0 ≤ dz) {j Nz : ℕ} (hj : j ≤ Nz) :
    spatialGridPoint dz j ∈ Set.Icc 0 ((Nz : ℝ) * dz) := by
  rw [spatialGridPoint_def]
  refine ⟨mul_nonneg (Nat.cast_nonneg j) hdz, ?_⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hdz

/-- For `0 ≤ dt` and `k ≤ Nt`, `t_k` lies in `[0, Nt * dt]`. -/
theorem temporalGridPoint_mem_Icc {dt : ℝ} (hdt : 0 ≤ dt) {k Nt : ℕ} (hk : k ≤ Nt) :
    temporalGridPoint dt k ∈ Set.Icc 0 ((Nt : ℝ) * dt) := by
  rw [temporalGridPoint_def]
  refine ⟨mul_nonneg (Nat.cast_nonneg k) hdt, ?_⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hdt

/-! ### Method of Lines (MOL) Heun Scheme and Boundary Conditions -/

/-- Second-order central finite-difference spatial operator
`(B(u_{j+1}/n0) - 2 * B(u_j/n0) + B(u_{j-1}/n0)) / dz^2` at interior nodes `1 ≤ j ≤ Nz - 1`,
and `0` at boundary nodes. -/
noncomputable def molSpatialDiff (n0 sR sS diffRate dz : ℝ) {Nz : ℕ}
    (u : Fin (Nz + 1) → ℝ) (j : Fin (Nz + 1)) : ℝ :=
  if h : 1 ≤ j.1 ∧ j.1 + 1 ≤ Nz then
    (cubicAbsorption sR sS diffRate (fluidSaturation n0 (u ⟨j.1 + 1, by omega⟩)) -
      2 * cubicAbsorption sR sS diffRate (fluidSaturation n0 (u j)) +
      cubicAbsorption sR sS diffRate (fluidSaturation n0 (u ⟨j.1 - 1, by omega⟩))) / dz ^ 2
  else 0

theorem molSpatialDiff_def (n0 sR sS diffRate dz : ℝ) {Nz : ℕ}
    (u : Fin (Nz + 1) → ℝ) (j : Fin (Nz + 1)) :
    molSpatialDiff n0 sR sS diffRate dz u j =
      if h : 1 ≤ j.1 ∧ j.1 + 1 ≤ Nz then
        (cubicAbsorption sR sS diffRate (fluidSaturation n0 (u ⟨j.1 + 1, by omega⟩)) -
          2 * cubicAbsorption sR sS diffRate (fluidSaturation n0 (u j)) +
          cubicAbsorption sR sS diffRate (fluidSaturation n0 (u ⟨j.1 - 1, by omega⟩))) / dz ^ 2
      else 0 := by
  unfold molSpatialDiff; rfl

/-- At an interior grid index `1 ≤ j ≤ Nz - 1`, `molSpatialDiff` evaluates the three-point
central difference of `cubicAbsorption ∘ fluidSaturation n0`. -/
theorem molSpatialDiff_of_interior (n0 sR sS diffRate dz : ℝ) {Nz : ℕ}
    (u : Fin (Nz + 1) → ℝ) (j : Fin (Nz + 1)) (hj : 1 ≤ j.1 ∧ j.1 + 1 ≤ Nz) :
    molSpatialDiff n0 sR sS diffRate dz u j =
      (cubicAbsorption sR sS diffRate (fluidSaturation n0 (u ⟨j.1 + 1, by omega⟩)) -
        2 * cubicAbsorption sR sS diffRate (fluidSaturation n0 (u j)) +
        cubicAbsorption sR sS diffRate (fluidSaturation n0 (u ⟨j.1 - 1, by omega⟩))) / dz ^ 2 := by
  rw [molSpatialDiff_def]; exact dite_eq_left hj

@[simp, grind =]
theorem molSpatialDiff_zero (n0 sR sS diffRate dz : ℝ) {Nz : ℕ} (u : Fin (Nz + 1) → ℝ) :
    molSpatialDiff n0 sR sS diffRate dz u 0 = 0 := by
  rw [molSpatialDiff_def]; exact dite_eq_right (by simp)

@[simp, grind =]
theorem molSpatialDiff_last (n0 sR sS diffRate dz : ℝ) {Nz : ℕ} (u : Fin (Nz + 1) → ℝ) :
    molSpatialDiff n0 sR sS diffRate dz u (Fin.last Nz) = 0 := by
  rw [molSpatialDiff_def]; exact dite_eq_right (by simp)

/-- The spatial finite-difference operator vanishes identically on spatially constant states. -/
theorem molSpatialDiff_const (n0 sR sS diffRate dz c : ℝ) {Nz : ℕ} (j : Fin (Nz + 1)) :
    molSpatialDiff n0 sR sS diffRate dz (fun _ ↦ c) j = 0 := by
  rw [molSpatialDiff_def]
  split_ifs with h
  · have hnum :
        cubicAbsorption sR sS diffRate (fluidSaturation n0 c) -
          2 * cubicAbsorption sR sS diffRate (fluidSaturation n0 c) +
          cubicAbsorption sR sS diffRate (fluidSaturation n0 c) = 0 := by ring
    rw [hnum, zero_div]
  · rfl

/-- When all nodal fluid contents lie at or below residual threshold `n0 * sR` (`0 < n0`),
the spatial operator vanishes identically. -/
theorem molSpatialDiff_eq_zero_of_le_residual {n0 sR sS diffRate : ℝ} (dz : ℝ)
    (hn0 : 0 < n0) {Nz : ℕ} {u : Fin (Nz + 1) → ℝ} (hu : ∀ i, u i ≤ n0 * sR)
    (j : Fin (Nz + 1)) :
    molSpatialDiff n0 sR sS diffRate dz u j = 0 := by
  rw [molSpatialDiff_def]
  split_ifs with h
  · have hsat : ∀ i, fluidSaturation n0 (u i) ≤ sR := by
      intro i
      rw [fluidSaturation_def, div_le_iff₀ hn0]
      linarith [hu i]
    rw [cubicAbsorption_of_le_left (hsat _), cubicAbsorption_of_le_left (hsat _),
      cubicAbsorption_of_le_left (hsat _)]
    simp
  · rfl

/-- Discrete imbibition initial profile: `n0` at `z_0 = 0` and ambient moisture `thetaBar` for
`0 < j`. -/
noncomputable def discreteImbibitionInit (n0 thetaBar dz : ℝ) (Nz : ℕ) : Fin (Nz + 1) → ℝ :=
  fun j ↦ if spatialGridPoint dz j.1 = 0 then n0 else thetaBar

theorem discreteImbibitionInit_def (n0 thetaBar dz : ℝ) (Nz : ℕ) (j : Fin (Nz + 1)) :
    discreteImbibitionInit n0 thetaBar dz Nz j =
      if spatialGridPoint dz j.1 = 0 then n0 else thetaBar := by
  unfold discreteImbibitionInit; rfl

@[simp, grind =]
theorem discreteImbibitionInit_zero (n0 thetaBar dz : ℝ) (Nz : ℕ) :
    discreteImbibitionInit n0 thetaBar dz Nz 0 = n0 := by
  simp [discreteImbibitionInit]

/-- At positive spatial indices `0 < j` on a grid with `0 < dz`, `discreteImbibitionInit` equals
`thetaBar`. -/
theorem discreteImbibitionInit_of_pos {n0 thetaBar dz : ℝ} (hdz : 0 < dz) (Nz : ℕ)
    (j : Fin (Nz + 1)) (hj : 0 < j.1) :
    discreteImbibitionInit n0 thetaBar dz Nz j = thetaBar := by
  rw [discreteImbibitionInit_def, spatialGridPoint_def]
  have hne : (j.1 : ℝ) * dz ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hj.ne') hdz.ne'
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- For `0 < dz`, `discreteImbibitionInit` agrees with
`n0 * 1_{0}(z_j) + thetaBar * 1_{(0, Nz * dz]}(z_j)`. -/
theorem discreteImbibitionInit_eq_indicator {n0 thetaBar dz : ℝ} (hdz : 0 < dz) (Nz : ℕ)
    (j : Fin (Nz + 1)) :
    discreteImbibitionInit n0 thetaBar dz Nz j =
      Set.indicator {0} (fun _ ↦ n0) (spatialGridPoint dz j.1) +
        Set.indicator (Set.Ioc 0 ((Nz : ℝ) * dz)) (fun _ ↦ thetaBar)
          (spatialGridPoint dz j.1) := by
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have hjz : j = 0 := Fin.ext hj0
    subst hjz
    simp
  · rw [discreteImbibitionInit_of_pos hdz Nz j hjpos, spatialGridPoint_def]
    have hpos : 0 < (j.1 : ℝ) * dz := mul_pos (Nat.cast_pos.mpr hjpos) hdz
    have hle : (j.1 : ℝ) * dz ≤ (Nz : ℝ) * dz :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ j.2)) hdz.le
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hpos.ne'),
      Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hpos, hle⟩), zero_add]

/-- Euler predictor values `u_j + dt * alpha_j` used by the Heun time integrator. -/
noncomputable def molHeunPredictor (n0 sR sS diffRate dz dt : ℝ) {Nz : ℕ}
    (u : Fin (Nz + 1) → ℝ) (j : Fin (Nz + 1)) : ℝ :=
  u j + dt * molSpatialDiff n0 sR sS diffRate dz u j

/-- Enforce discrete Dirichlet boundary values `n0` at `j = 0` and `thetaBar` at `j = Nz`. -/
def applyDirichletBC (n0 thetaBar : ℝ) {Nz : ℕ} (v : Fin (Nz + 1) → ℝ)
    (j : Fin (Nz + 1)) : ℝ :=
  if j.1 = 0 then n0
  else if j.1 = Nz then thetaBar
  else v j

/-- Enforce discrete Robin boundary values `n0` at `j = 0` and the second-order backward
difference Robin condition at `j = Nz`. -/
noncomputable def applyRobinBC (n0 thetaBar ka dz : ℝ) {Nz : ℕ}
    (v : Fin (Nz + 1) → ℝ) (j : Fin (Nz + 1)) : ℝ :=
  let v0 : Fin (Nz + 1) → ℝ := fun i ↦ if i.1 = 0 then n0 else v i
  if j.1 = 0 then n0
  else if j.1 = Nz then
    (4 * v0 ⟨Nz - 1, by omega⟩ - v0 ⟨Nz - 2, by omega⟩ + 2 * ka * thetaBar * dz) /
      (3 + 2 * ka * dz)
  else v j

/-- One time step of the Method of Lines Heun scheme with discrete Dirichlet boundary
conditions. -/
noncomputable def molStepDirichlet (n0 thetaBar sR sS diffRate dz dt : ℝ) {Nz : ℕ}
    (u : Fin (Nz + 1) → ℝ) : Fin (Nz + 1) → ℝ :=
  let uTilde := applyDirichletBC n0 thetaBar (molHeunPredictor n0 sR sS diffRate dz dt u)
  applyDirichletBC n0 thetaBar fun j ↦
    u j + (dt / 2) *
      (molSpatialDiff n0 sR sS diffRate dz u j + molSpatialDiff n0 sR sS diffRate dz uTilde j)

/-- One time step of the Method of Lines Heun scheme with discrete Robin boundary conditions. -/
noncomputable def molStepRobin (n0 thetaBar ka sR sS diffRate dz dt : ℝ) {Nz : ℕ}
    (u : Fin (Nz + 1) → ℝ) : Fin (Nz + 1) → ℝ :=
  let uTilde := applyRobinBC n0 thetaBar ka dz (molHeunPredictor n0 sR sS diffRate dz dt u)
  applyRobinBC n0 thetaBar ka dz fun j ↦
    u j + (dt / 2) *
      (molSpatialDiff n0 sR sS diffRate dz u j + molSpatialDiff n0 sR sS diffRate dz uTilde j)

/-- Discrete trajectory `(k ↦ theta^k)` produced by iterating `molStepDirichlet` from
`discreteImbibitionInit`. -/
noncomputable def molTrajectoryDirichlet (n0 thetaBar sR sS diffRate dz dt : ℝ) (Nz : ℕ) :
    ℕ → Fin (Nz + 1) → ℝ
  | 0 => discreteImbibitionInit n0 thetaBar dz Nz
  | k + 1 =>
    molStepDirichlet n0 thetaBar sR sS diffRate dz dt
      (molTrajectoryDirichlet n0 thetaBar sR sS diffRate dz dt Nz k)

/-- Discrete trajectory `(k ↦ theta^k)` produced by iterating `molStepRobin` from
`discreteImbibitionInit`. -/
noncomputable def molTrajectoryRobin (n0 thetaBar ka sR sS diffRate dz dt : ℝ) (Nz : ℕ) :
    ℕ → Fin (Nz + 1) → ℝ
  | 0 => discreteImbibitionInit n0 thetaBar dz Nz
  | k + 1 =>
    molStepRobin n0 thetaBar ka sR sS diffRate dz dt
      (molTrajectoryRobin n0 thetaBar ka sR sS diffRate dz dt Nz k)

@[simp]
theorem molStepDirichlet_zero (n0 thetaBar sR sS diffRate dz dt : ℝ) {Nz : ℕ}
    (u : Fin (Nz + 1) → ℝ) :
    molStepDirichlet n0 thetaBar sR sS diffRate dz dt u 0 = n0 := by
  simp [molStepDirichlet, applyDirichletBC]

theorem molStepDirichlet_last {Nz : ℕ} (hNz : 1 ≤ Nz)
    (n0 thetaBar sR sS diffRate dz dt : ℝ) (u : Fin (Nz + 1) → ℝ) :
    molStepDirichlet n0 thetaBar sR sS diffRate dz dt u (Fin.last Nz) = thetaBar := by
  have hne : Nz ≠ 0 := by omega
  simp [molStepDirichlet, applyDirichletBC, hne]

/-- Interior Heun predictor-corrector update identity for `molStepDirichlet`. -/
theorem molStepDirichlet_interior (n0 thetaBar sR sS diffRate dz dt : ℝ) {Nz : ℕ}
    (u : Fin (Nz + 1) → ℝ) (j : Fin (Nz + 1)) (hj : 1 ≤ j.1 ∧ j.1 + 1 ≤ Nz) :
    molStepDirichlet n0 thetaBar sR sS diffRate dz dt u j =
      u j + (dt / 2) *
        (molSpatialDiff n0 sR sS diffRate dz u j +
          molSpatialDiff n0 sR sS diffRate dz
            (applyDirichletBC n0 thetaBar (molHeunPredictor n0 sR sS diffRate dz dt u)) j) := by
  have h0 : j.1 ≠ 0 := by omega
  have hN : j.1 ≠ Nz := by omega
  simp [molStepDirichlet, applyDirichletBC, h0, hN]

@[simp]
theorem molStepRobin_zero (n0 thetaBar ka sR sS diffRate dz dt : ℝ) {Nz : ℕ}
    (u : Fin (Nz + 1) → ℝ) :
    molStepRobin n0 thetaBar ka sR sS diffRate dz dt u 0 = n0 := by
  simp [molStepRobin, applyRobinBC]

/-- Interior Heun predictor-corrector update identity for `molStepRobin`. -/
theorem molStepRobin_interior (n0 thetaBar ka sR sS diffRate dz dt : ℝ) {Nz : ℕ}
    (u : Fin (Nz + 1) → ℝ) (j : Fin (Nz + 1)) (hj : 1 ≤ j.1 ∧ j.1 + 1 ≤ Nz) :
    molStepRobin n0 thetaBar ka sR sS diffRate dz dt u j =
      u j + (dt / 2) *
        (molSpatialDiff n0 sR sS diffRate dz u j +
          molSpatialDiff n0 sR sS diffRate dz
            (applyRobinBC n0 thetaBar ka dz (molHeunPredictor n0 sR sS diffRate dz dt u)) j) := by
  have h0 : j.1 ≠ 0 := by omega
  have hN : j.1 ≠ Nz := by omega
  simp [molStepRobin, applyRobinBC, h0, hN]

/-- Discrete Robin boundary condition satisfied at the right endpoint `Fin.last Nz` after
`molStepRobin` for any grid with `2 ≤ Nz`. -/
theorem molStepRobin_last {Nz : ℕ} (hNz : 2 ≤ Nz)
    (n0 thetaBar ka sR sS diffRate dz dt : ℝ) (u : Fin (Nz + 1) → ℝ) :
    let uNext := molStepRobin n0 thetaBar ka sR sS diffRate dz dt u
    uNext (Fin.last Nz) =
      (4 * uNext ⟨Nz - 1, by omega⟩ - uNext ⟨Nz - 2, by omega⟩ + 2 * ka * thetaBar * dz) /
        (3 + 2 * ka * dz) := by
  intro uNext
  have hN0 : Nz ≠ 0 := by omega
  have h1_0 : Nz - 1 ≠ 0 := by omega
  have hlast : uNext (Fin.last Nz) =
      (4 * (if Nz - 1 = 0 then n0 else
          u ⟨Nz - 1, by omega⟩ + (dt / 2) *
            (molSpatialDiff n0 sR sS diffRate dz u ⟨Nz - 1, by omega⟩ +
              molSpatialDiff n0 sR sS diffRate dz
                (applyRobinBC n0 thetaBar ka dz (molHeunPredictor n0 sR sS diffRate dz dt u))
                ⟨Nz - 1, by omega⟩)) -
        (if Nz - 2 = 0 then n0 else
          u ⟨Nz - 2, by omega⟩ + (dt / 2) *
            (molSpatialDiff n0 sR sS diffRate dz u ⟨Nz - 2, by omega⟩ +
              molSpatialDiff n0 sR sS diffRate dz
                (applyRobinBC n0 thetaBar ka dz (molHeunPredictor n0 sR sS diffRate dz dt u))
                ⟨Nz - 2, by omega⟩)) +
        2 * ka * thetaBar * dz) / (3 + 2 * ka * dz) := by
    simp [uNext, molStepRobin, applyRobinBC, hN0]
  have hu1 : uNext ⟨Nz - 1, by omega⟩ =
      u ⟨Nz - 1, by omega⟩ + (dt / 2) *
        (molSpatialDiff n0 sR sS diffRate dz u ⟨Nz - 1, by omega⟩ +
          molSpatialDiff n0 sR sS diffRate dz
            (applyRobinBC n0 thetaBar ka dz (molHeunPredictor n0 sR sS diffRate dz dt u))
            ⟨Nz - 1, by omega⟩) :=
    molStepRobin_interior n0 thetaBar ka sR sS diffRate dz dt u ⟨Nz - 1, by omega⟩
      ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hu2 : uNext ⟨Nz - 2, by omega⟩ =
      if Nz - 2 = 0 then n0 else
        u ⟨Nz - 2, by omega⟩ + (dt / 2) *
          (molSpatialDiff n0 sR sS diffRate dz u ⟨Nz - 2, by omega⟩ +
            molSpatialDiff n0 sR sS diffRate dz
              (applyRobinBC n0 thetaBar ka dz (molHeunPredictor n0 sR sS diffRate dz dt u))
              ⟨Nz - 2, by omega⟩) := by
    by_cases h2 : Nz - 2 = 0
    · have hidx : (⟨Nz - 2, by omega⟩ : Fin (Nz + 1)) = 0 := Fin.ext h2
      rw [ite_eq_left h2, hidx]
      exact molStepRobin_zero n0 thetaBar ka sR sS diffRate dz dt u
    · rw [ite_eq_right h2]
      exact molStepRobin_interior n0 thetaBar ka sR sS diffRate dz dt u ⟨Nz - 2, by omega⟩
        ⟨by dsimp only; omega, by dsimp only; omega⟩
  rw [hlast, ite_eq_right h1_0, ← hu1, ← hu2]

/-- Algebraic equivalence between the discrete Robin update formula and the second-order
backward finite-difference Robin boundary equation
`(3 * u_{Nz} - 4 * u_{Nz-1} + u_{Nz-2}) / (2 * dz) = ka * (thetaBar - u_{Nz})`. -/
theorem robin_update_iff_backwardDiff {uLast uPrev1 uPrev2 thetaBar ka dz : ℝ}
    (hdz : dz ≠ 0) (hden : 3 + 2 * ka * dz ≠ 0) :
    uLast = (4 * uPrev1 - uPrev2 + 2 * ka * thetaBar * dz) / (3 + 2 * ka * dz) ↔
      (3 * uLast - 4 * uPrev1 + uPrev2) / (2 * dz) = ka * (thetaBar - uLast) := by
  have h2dz : 2 * dz ≠ 0 := mul_ne_zero (by norm_num) hdz
  rw [eq_div_iff hden, div_eq_iff h2dz]
  constructor <;> intro h <;> linarith

/-- Boundary preservation at step `k + 1` along `molTrajectoryDirichlet`. -/
theorem molTrajectoryDirichlet_boundary_succ {Nz : ℕ} (hNz : 1 ≤ Nz)
    (n0 thetaBar sR sS diffRate dz dt : ℝ) (k : ℕ) :
    molTrajectoryDirichlet n0 thetaBar sR sS diffRate dz dt Nz (k + 1) 0 = n0 ∧
      molTrajectoryDirichlet n0 thetaBar sR sS diffRate dz dt Nz (k + 1) (Fin.last Nz) =
        thetaBar :=
  ⟨molStepDirichlet_zero _ _ _ _ _ _ _ _, molStepDirichlet_last hNz _ _ _ _ _ _ _ _⟩

/-- Interior Heun update along `molTrajectoryDirichlet` at step `k + 1`. -/
theorem molTrajectoryDirichlet_interior_succ
    (n0 thetaBar sR sS diffRate dz dt : ℝ) (Nz k : ℕ) (j : Fin (Nz + 1))
    (hj : 1 ≤ j.1 ∧ j.1 + 1 ≤ Nz) :
    let u := molTrajectoryDirichlet n0 thetaBar sR sS diffRate dz dt Nz k
    molTrajectoryDirichlet n0 thetaBar sR sS diffRate dz dt Nz (k + 1) j =
      u j + (dt / 2) *
        (molSpatialDiff n0 sR sS diffRate dz u j +
          molSpatialDiff n0 sR sS diffRate dz
            (applyDirichletBC n0 thetaBar (molHeunPredictor n0 sR sS diffRate dz dt u)) j) :=
  molStepDirichlet_interior _ _ _ _ _ _ _ _ j hj

/-- Boundary preservation at step `k + 1` along `molTrajectoryRobin` (`2 ≤ Nz`). -/
theorem molTrajectoryRobin_boundary_succ {Nz : ℕ} (hNz : 2 ≤ Nz)
    (n0 thetaBar ka sR sS diffRate dz dt : ℝ) (k : ℕ) :
    let uNext := molTrajectoryRobin n0 thetaBar ka sR sS diffRate dz dt Nz (k + 1)
    uNext 0 = n0 ∧
      uNext (Fin.last Nz) =
        (4 * uNext ⟨Nz - 1, by omega⟩ - uNext ⟨Nz - 2, by omega⟩ + 2 * ka * thetaBar * dz) /
          (3 + 2 * ka * dz) :=
  ⟨molStepRobin_zero _ _ _ _ _ _ _ _ _, molStepRobin_last hNz _ _ _ _ _ _ _ _ _⟩

/-- Interior Heun update along `molTrajectoryRobin` at step `k + 1`. -/
theorem molTrajectoryRobin_interior_succ
    (n0 thetaBar ka sR sS diffRate dz dt : ℝ) (Nz k : ℕ) (j : Fin (Nz + 1))
    (hj : 1 ≤ j.1 ∧ j.1 + 1 ≤ Nz) :
    let u := molTrajectoryRobin n0 thetaBar ka sR sS diffRate dz dt Nz k
    molTrajectoryRobin n0 thetaBar ka sR sS diffRate dz dt Nz (k + 1) j =
      u j + (dt / 2) *
        (molSpatialDiff n0 sR sS diffRate dz u j +
          molSpatialDiff n0 sR sS diffRate dz
            (applyRobinBC n0 thetaBar ka dz (molHeunPredictor n0 sR sS diffRate dz dt u)) j) :=
  molStepRobin_interior _ _ _ _ _ _ _ _ _ j hj

/-- Steady-state preservation for `molStepDirichlet` when `n0 = c` and `thetaBar = c`. -/
theorem molStepDirichlet_const (c sR sS diffRate dz dt : ℝ) {Nz : ℕ} :
    molStepDirichlet c c sR sS diffRate dz dt (fun (_ : Fin (Nz + 1)) ↦ c) =
      fun _ ↦ c := by
  ext j
  have hpred :
      applyDirichletBC c c
        (molHeunPredictor c sR sS diffRate dz dt (fun (_ : Fin (Nz + 1)) ↦ c)) =
      fun _ ↦ c := by
    ext i
    simp [applyDirichletBC, molHeunPredictor, molSpatialDiff_const]
  simp [molStepDirichlet, applyDirichletBC, hpred, molSpatialDiff_const]

/-- Steady-state preservation for `molTrajectoryDirichlet` when `n0 = c` and `thetaBar = c`. -/
theorem molTrajectoryDirichlet_const (c sR sS diffRate dz dt : ℝ) (Nz k : ℕ) :
    molTrajectoryDirichlet c c sR sS diffRate dz dt Nz k = fun _ ↦ c := by
  induction k with
  | zero =>
    ext j
    simp [molTrajectoryDirichlet, discreteImbibitionInit]
  | succ k ih =>
    simp [molTrajectoryDirichlet, ih, molStepDirichlet_const]

/-- Steady-state preservation for `molStepRobin` when `n0 = c`, `thetaBar = c`, and
`3 + 2 * ka * dz ≠ 0`. -/
theorem molStepRobin_const {c ka dz : ℝ} (hden : 3 + 2 * ka * dz ≠ 0)
    (sR sS diffRate dt : ℝ) {Nz : ℕ} :
    molStepRobin c c ka sR sS diffRate dz dt (fun (_ : Fin (Nz + 1)) ↦ c) =
      fun _ ↦ c := by
  have hrobin : applyRobinBC c c ka dz (fun (_ : Fin (Nz + 1)) ↦ c) = fun _ ↦ c := by
    ext i
    simp only [applyRobinBC, ite_self]
    split_ifs with h0 hN
    · rfl
    · have hnum : 4 * c - c + 2 * ka * c * dz = c * (3 + 2 * ka * dz) := by ring
      rw [hnum, mul_div_cancel_right₀ c hden]
    · rfl
  have hpred :
      molHeunPredictor c sR sS diffRate dz dt (fun (_ : Fin (Nz + 1)) ↦ c) =
      fun _ ↦ c := by
    ext i
    simp [molHeunPredictor, molSpatialDiff_const]
  ext j
  simp [molStepRobin, hpred, hrobin, molSpatialDiff_const]

/-- Steady-state preservation for `molTrajectoryRobin` when `n0 = c`, `thetaBar = c`, and
`3 + 2 * ka * dz ≠ 0`. -/
theorem molTrajectoryRobin_const {c ka dz : ℝ} (hden : 3 + 2 * ka * dz ≠ 0)
    (sR sS diffRate dt : ℝ) (Nz k : ℕ) :
    molTrajectoryRobin c c ka sR sS diffRate dz dt Nz k = fun _ ↦ c := by
  induction k with
  | zero =>
    ext j
    simp [molTrajectoryRobin, discreteImbibitionInit]
  | succ k ih =>
    simp [molTrajectoryRobin, ih, molStepRobin_const hden]

/-! ### Composite Trapezoidal Quadrature for Absorbed Fluid Mass -/

/-- Composite trapezoidal quadrature approximation
`rhoL * (dz / 2) * ∑_{j=0}^{Nz - 1} (u_j + u_{j+1})` to `rhoL * ∫_0^H theta(z, t) dz`. -/
noncomputable def trapezoidalAbsorbedFluid (rhoL dz : ℝ) {Nz : ℕ}
    (u : Fin (Nz + 1) → ℝ) : ℝ :=
  rhoL * (dz / 2) * ∑ j : Fin Nz, (u j.castSucc + u j.succ)

theorem trapezoidalAbsorbedFluid_def (rhoL dz : ℝ) {Nz : ℕ} (u : Fin (Nz + 1) → ℝ) :
    trapezoidalAbsorbedFluid rhoL dz u =
      rhoL * (dz / 2) * ∑ j : Fin Nz, (u j.castSucc + u j.succ) := by
  unfold trapezoidalAbsorbedFluid; rfl

/-- Equivalence of `trapezoidalAbsorbedFluid` with the endpoint-plus-twice-interior formula
`rhoL * (dz / 2) * (u 0 + 2 * ∑_{j=1}^{Nz - 1} u_j + u_{Nz})` for `1 ≤ Nz`. -/
theorem trapezoidalAbsorbedFluid_eq_endpoint_sum (rhoL dz : ℝ) {Nz : ℕ} (hNz : 1 ≤ Nz)
    (u : Fin (Nz + 1) → ℝ) :
    trapezoidalAbsorbedFluid rhoL dz u =
      rhoL * (dz / 2) *
        (u 0 +
          2 * (∑ j ∈ (Finset.Ico 1 Nz).attach,
            u ⟨j.1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp j.2).2⟩) +
          u (Fin.last Nz)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nz ≠ 0)
  rw [trapezoidalAbsorbedFluid_def]
  congr 1
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.castSucc_zero,
    Fin.succ_last]
  have hmid :
      (∑ j : Fin m, u j.succ.castSucc) =
        ∑ j ∈ (Finset.Ico 1 (m + 1)).attach,
          u ⟨j.1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp j.2).2⟩ := by
    refine Finset.sum_bij (fun (j : Fin m) _ ↦
      ⟨j.1 + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_attach _ _
    · intro j₁ _ j₂ _ h
      have hval : j₁.1 + 1 = j₂.1 + 1 := congrArg Subtype.val h
      exact Fin.ext (by omega)
    · intro b _
      have hb := Finset.mem_Ico.mp b.2
      refine ⟨⟨b.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      simp only
      omega
    · intro j _
      rfl
  have hsucc : (∑ i : Fin m, u i.castSucc.succ) = ∑ j : Fin m, u j.succ.castSucc := rfl
  rw [hsucc, hmid]
  ring

/-- Non-negativity of `trapezoidalAbsorbedFluid` for non-negative density, mesh spacing, and
nodal fluid fraction. -/
theorem trapezoidalAbsorbedFluid_nonneg {rhoL dz : ℝ} (hrho : 0 ≤ rhoL) (hdz : 0 ≤ dz)
    {Nz : ℕ} {u : Fin (Nz + 1) → ℝ} (hu : ∀ j, 0 ≤ u j) :
    0 ≤ trapezoidalAbsorbedFluid rhoL dz u := by
  rw [trapezoidalAbsorbedFluid_def]
  refine mul_nonneg (mul_nonneg hrho (div_nonneg hdz (by norm_num))) ?_
  exact Finset.sum_nonneg fun j _ ↦ add_nonneg (hu j.castSucc) (hu j.succ)

/-- Exactness of `trapezoidalAbsorbedFluid` on spatially constant profiles `u_j = c`. -/
theorem trapezoidalAbsorbedFluid_const (rhoL dz c : ℝ) (Nz : ℕ) :
    trapezoidalAbsorbedFluid rhoL dz (fun (_ : Fin (Nz + 1)) ↦ c) =
      rhoL * ((Nz : ℝ) * dz) * c := by
  rw [trapezoidalAbsorbedFluid_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Pore-capacity upper bound `trapezoidalAbsorbedFluid rhoL dz u ≤ rhoL * (Nz * dz) * n0`
whenever `u_j ≤ n0` at every mesh node. -/
theorem trapezoidalAbsorbedFluid_le_capacity {rhoL dz n0 : ℝ} (hrho : 0 ≤ rhoL)
    (hdz : 0 ≤ dz) {Nz : ℕ} {u : Fin (Nz + 1) → ℝ} (hu : ∀ j, u j ≤ n0) :
    trapezoidalAbsorbedFluid rhoL dz u ≤ rhoL * ((Nz : ℝ) * dz) * n0 := by
  rw [← trapezoidalAbsorbedFluid_const rhoL dz n0 Nz, trapezoidalAbsorbedFluid_def,
    trapezoidalAbsorbedFluid_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hrho (div_nonneg hdz (by norm_num)))
  exact Finset.sum_le_sum fun j _ ↦ add_le_add (hu j.castSucc) (hu j.succ)

/-! ### CFL Stability Condition and Experimental Convergence Order -/

/-- CFL-like stability condition `dt ≤ n0 * dz^2 / sSup (|B'| '' [0, 1])` for the explicit MOL
scheme. -/
def SatisfiesCflCondition (n0 sR sS diffRate dz dt : ℝ) : Prop :=
  dt ≤ n0 * dz ^ 2 / sSup ((fun s ↦ |absorptionDeriv sR sS diffRate s|) '' Set.Icc 0 1)

theorem satisfiesCflCondition_def (n0 sR sS diffRate dz dt : ℝ) :
    SatisfiesCflCondition n0 sR sS diffRate dz dt ↔
      dt ≤ n0 * dz ^ 2 / sSup ((fun s ↦ |absorptionDeriv sR sS diffRate s|) '' Set.Icc 0 1) :=
  Iff.rfl

/-- Under `0 ≤ sR < sS ≤ 1` and `0 < diffRate`, `SatisfiesCflCondition` simplifies to
`dt ≤ n0 * dz^2 / diffRate`. -/
theorem satisfiesCflCondition_iff_div_diffRate {n0 sR sS diffRate dz dt : ℝ}
    (hsR : 0 ≤ sR) (hlt : sR < sS) (hsS : sS ≤ 1) (hD : 0 ≤ diffRate) :
    SatisfiesCflCondition n0 sR sS diffRate dz dt ↔ dt ≤ n0 * dz ^ 2 / diffRate := by
  rw [satisfiesCflCondition_def, sSup_image_abs_absorptionDeriv_Icc hsR hlt hsS hD]

/-- Mean space-time L1 grid error
`(1 / (Nz * Nt)) * ∑_{j=0}^{Nz} ∑_{k=0}^{Nt} |theta_j^k - Theta_j^k|` against a reference solution
`Theta`. -/
noncomputable def meanSpaceTimeError (Nz Nt : ℕ)
    (theta Theta : Fin (Nz + 1) → Fin (Nt + 1) → ℝ) : ℝ :=
  (1 / ((Nz : ℝ) * (Nt : ℝ))) *
    ∑ j : Fin (Nz + 1), ∑ k : Fin (Nt + 1), |theta j k - Theta j k|

theorem meanSpaceTimeError_def (Nz Nt : ℕ) (theta Theta : Fin (Nz + 1) → Fin (Nt + 1) → ℝ) :
    meanSpaceTimeError Nz Nt theta Theta =
      (1 / ((Nz : ℝ) * (Nt : ℝ))) *
        ∑ j : Fin (Nz + 1), ∑ k : Fin (Nt + 1), |theta j k - Theta j k| := by
  unfold meanSpaceTimeError; rfl

/-- `meanSpaceTimeError` is always non-negative. -/
theorem meanSpaceTimeError_nonneg (Nz Nt : ℕ)
    (theta Theta : Fin (Nz + 1) → Fin (Nt + 1) → ℝ) :
    0 ≤ meanSpaceTimeError Nz Nt theta Theta := by
  rw [meanSpaceTimeError_def]
  refine mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg Nz) (Nat.cast_nonneg Nt))) ?_
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _

@[simp, grind =]
theorem meanSpaceTimeError_self (Nz Nt : ℕ) (theta : Fin (Nz + 1) → Fin (Nt + 1) → ℝ) :
    meanSpaceTimeError Nz Nt theta theta = 0 := by
  simp [meanSpaceTimeError]

/-- Symmetry of `meanSpaceTimeError`. -/
theorem meanSpaceTimeError_comm (Nz Nt : ℕ)
    (theta Theta : Fin (Nz + 1) → Fin (Nt + 1) → ℝ) :
    meanSpaceTimeError Nz Nt theta Theta = meanSpaceTimeError Nz Nt Theta theta := by
  simp only [meanSpaceTimeError_def, abs_sub_comm]

/-- Triangle inequality for `meanSpaceTimeError`. -/
theorem meanSpaceTimeError_triangle (Nz Nt : ℕ)
    (theta₁ theta₂ theta₃ : Fin (Nz + 1) → Fin (Nt + 1) → ℝ) :
    meanSpaceTimeError Nz Nt theta₁ theta₃ ≤
      meanSpaceTimeError Nz Nt theta₁ theta₂ + meanSpaceTimeError Nz Nt theta₂ theta₃ := by
  simp only [meanSpaceTimeError_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_
    (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg Nz) (Nat.cast_nonneg Nt)))
  exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ abs_sub_le _ _ _

/-- Experimental order of convergence `log_2(errCoarse / errFine)` under halving of mesh
stepsizes. -/
noncomputable def experimentalConvergenceOrder (errCoarse errFine : ℝ) : ℝ :=
  Real.logb 2 (errCoarse / errFine)

theorem experimentalConvergenceOrder_def (errCoarse errFine : ℝ) :
    experimentalConvergenceOrder errCoarse errFine = Real.logb 2 (errCoarse / errFine) := by
  unfold experimentalConvergenceOrder; rfl

/-- When the mean error decreases by a factor of `4` (`errCoarse = 4 * errFine`, `0 < errFine`),
the experimental convergence order equals `2`. -/
theorem experimentalConvergenceOrder_eq_two {errCoarse errFine : ℝ}
    (hFine : 0 < errFine) (hRatio : errCoarse = 4 * errFine) :
    experimentalConvergenceOrder errCoarse errFine = 2 := by
  rw [experimentalConvergenceOrder_def, hRatio, mul_div_cancel_right₀ _ hFine.ne']
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Benchmark parameters (`n0 = 0.285`, `thetaBar = 6.254e-2`, `sR = 0.219`, `sS = 1`,
`D = 9.807e-4`) satisfy all model domain positivity and ordering constraints. -/
theorem numerical_benchmark_params_valid :
    0 < (285 / 1000 : ℝ) ∧
      0 ≤ (219 / 1000 : ℝ) ∧
      (219 / 1000 : ℝ) < (1 : ℝ) ∧
      (1 : ℝ) ≤ 1 ∧
      0 < (9807 / 10000000 : ℝ) ∧
      (6254 / 100000 : ℝ) ∈ Set.Ioo (0 : ℝ) (285 / 1000) := by
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩
  simp only [Set.mem_Ioo]
  norm_num

/-- The reference MOL discretization (`dz = 2^(-9)`, `dt = 2^(-12)`) for the benchmark parameter
set satisfies `SatisfiesCflCondition`. -/
theorem numerical_benchmark_reference_cfl :
    SatisfiesCflCondition (285 / 1000) (219 / 1000) 1 (9807 / 10000000)
      ((2 : ℝ) ^ (-9 : ℤ)) ((2 : ℝ) ^ (-12 : ℤ)) := by
  rw [satisfiesCflCondition_iff_div_diffRate (by norm_num) (by norm_num) le_rfl (by norm_num)]
  norm_num

end Papers.arxiv_2506_07656
