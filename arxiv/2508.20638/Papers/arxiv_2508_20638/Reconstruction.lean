module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernesto Pimentel-García, Lucas O. Müller, Carlos Parés, "High-order fully well-balanced numerical
methods for one-dimensional blood flow with discontinuous properties, friction and gravity",
arXiv:2508.20638 (v1), https://arxiv.org/abs/2508.20638. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.FiniteVolume.WENO
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Papers.arxiv_2508_20638.Collocation
public import Papers.arxiv_2508_20638.HydrostaticReconstruction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Standard Reconstructions, TVD Runge–Kutta Time Stepping, and Single-Vessel Benchmarks

Formalization of the first-, second-, and third-order standard fluctuation reconstruction
operators, explicit Euler and Gottlieb–Shu TVD Runge–Kutta time discretizations (including the
missing-`Δt` discrepancies in the printed stage formulas), the CFL wave-speed time-step bound,
Remark 2 characteristic mesh-averaged scales, and analytical verifications for Single-Vessel
Tests 1, 2, 3, 4, 6, and 7 from Ernesto Pimentel-García, Lucas O. Müller, and Carlos Parés,
*High-order fully well-balanced numerical methods for one-dimensional blood flow with discontinuous
properties, friction and gravity* (`arXiv:2508.20638v1`, Subsections 3.3–3.5 and Section 5.1), in
standard Lean axioms.

## Main declarations

- **Standard fluctuation reconstructions**: `trivialStdReconLeft`, `trivialStdReconQuad`,
  `trivialStdReconRight`, `musclStdReconPoly`, `musclStdReconLeft`, `musclStdReconCenter`,
  `musclStdReconRight`, `musclStdReconPoly_left`, `musclStdReconPoly_center`,
  `musclStdReconPoly_right`, `musclStdRecon_midpoint_conservation`, `musclStdReconLeft_affine`,
  `musclStdReconRight_affine`, `cweno3OptPoly`, `cweno3LeftPoly`, `cweno3RightPoly`,
  `cweno3LinearWeights`, `cweno3SmoothnessIndicators`, `cweno3ScalarRecon`, `cweno3StdReconLeft`,
  `cweno3StdReconQuad`, `cweno3StdReconRight`, `integral_cweno3OptPoly_left`,
  `integral_cweno3OptPoly_center`, `integral_cweno3OptPoly_right`, `cweno3ScalarRecon_const`,
  `cweno3StdReconQuad_gauss_conservation`, `cweno3ScalarRecon_eq_optPoly_of_tau_zero`.
- **Time integrators, printed `Δt` discrepancies, & CFL bound**: `tvdRK2Step`, `tvdRK3Step`,
  `tvdRK2Step_eq_heunStep`, `tvdRK3Step_eq_stages`, `forwardEulerStep_eq_of_eq_zero`,
  `tvdRK2Step_eq_of_eq_zero`, `tvdRK3Step_eq_of_eq_zero`, `tvdRK2Step_strong_stability`,
  `tvdRK3Step_strong_stability`, `literalTVDRK2Step`, `literalTVDRK3Step`,
  `literalTVDRK2Step_zero_sub`, `literalTVDRK3Step_zero_sub`, `tendsto_literalTVDRK2Step_nhds_zero`,
  `tendsto_literalTVDRK3Step_nhds_zero`, `literal_tvdRK_bloodFlow_mesh_counterexample`,
  `maxWaveSpeedOn`, `cflTimeStep`, `maxWaveSpeedOn_pos`, `cflTimeStep_pos`,
  `cflTimeStep_mul_waveSpeed_le`.
- **Single-vessel benchmark verifications**: `test12DiscontinuousSigma`, `wbTestGravity`,
  `test1_subcritical_and_test2_supercritical`, `test3SmoothSigma`, `hasDerivAt_test3SmoothSigma`,
  `isPhysicalState_test3`, `test3_initial_subcritical`, `test6Sigma`, `test6ExactArea`,
  `test6_exact_stationary_solution`, `test7BoundaryFlowRHS`, `test7BoundaryFlowExact`,
  `hasDerivAt_test7BoundaryFlowExact`, `eq_test7BoundaryFlowExact_of_hasDerivAt`,
  `tendsto_test7BoundaryFlowExact_atTop`, `meshMeanOn`, `meshMeanOn_pos`, `meshMeanOn_const`,
  `characteristicTimeScale`, `characteristicMeshWidth`, `remark2_characteristicScales_pos`,
  `test4AreaPerturbation`, `test4PerturbationVec`, `test4AreaPerturbation_pos_and_le`,
  `contDiff_test4AreaPerturbation`, `test4_perturbed_isPhysical_and_subcritical`,
  `test4_initial_subcritical_at_zero`, `test7RiemannInitial`,
  `test7_initial_physical_and_subcritical`.

## Source correspondence

- `arXiv:2508.20638v1`, Subsections 3.3–3.5 (`\label{subsec:first-order}`,
  `\label{subsec:second-order}`, `\label{subsec:third-order}`): `\eqref{eq:semi_discrete_WB1}`,
  `\eqref{eq:fully_discrete_WB1}`, `\eqref{eq:semi_discrete_WB2}`, `\eqref{RK4_collocation}`,
  piecewise-constant, MUSCL-minmod, and CWENO3 reconstructions, and Euler / TVD-RK2 / TVD-RK3
  schemes.
- `arXiv:2508.20638v1`, Section 5 (`\label{section--results}`): Remark 2 characteristic
  mesh-averaged scales and CFL condition, `\eqref{eq:K_A0_pe_discontinuous}`, equation `(5.4)`,
  and Single-Vessel Tests 1, 2, 3, 4, 6, and 7 (`\label{tab:TestsParameters}`,
  `\label{tab:TestInitialValues}`, `\label{tab:Error_TestOrder}`).
-/

@[expose] public section

namespace Papers.arxiv_2508_20638

open Real Filter Set Matrix

/-! ### 1. Standard Fluctuation Reconstruction Operators -/

section TrivialReconstruction

/-- First-order piecewise-constant fluctuation reconstruction at the left cell interface. -/
def trivialStdReconLeft (V : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ := V i
theorem trivialStdReconLeft_def (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    trivialStdReconLeft V i = V i := rfl

/-- First-order piecewise-constant fluctuation reconstruction at quadrature node `m`. -/
def trivialStdReconQuad {s : ℕ} (V : ℤ → Fin 2 → ℝ) (i : ℤ) (_ : Fin s) : Fin 2 → ℝ := V i
theorem trivialStdReconQuad_def {s : ℕ} (V : ℤ → Fin 2 → ℝ) (i : ℤ) (m : Fin s) :
    trivialStdReconQuad V i m = V i := rfl

/-- First-order piecewise-constant fluctuation reconstruction at the right cell interface. -/
def trivialStdReconRight (V : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ := V i
theorem trivialStdReconRight_def (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    trivialStdReconRight V i = V i := rfl

@[simp, grind =] theorem trivialStdReconLeft_apply (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    trivialStdReconLeft V i = V i := rfl
@[simp, grind =] theorem trivialStdReconQuad_apply {s : ℕ} (V : ℤ → Fin 2 → ℝ) (i : ℤ)
    (m : Fin s) : trivialStdReconQuad V i m = V i := rfl
@[simp, grind =] theorem trivialStdReconRight_apply (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    trivialStdReconRight V i = V i := rfl

/-- Zero-fluctuation vanishing for the first-order piecewise-constant reconstruction. -/
theorem trivialStdRecon_zero_of_eq_zero {s : ℕ} {V : ℤ → Fin 2 → ℝ} (hV : V = 0) (i : ℤ)
    (m : Fin s) :
    trivialStdReconLeft V i = 0 ∧ trivialStdReconQuad V i m = 0 ∧
      trivialStdReconRight V i = 0 := by subst hV; simp

/-- Local center-vanishing property of the first-order reconstruction when `V i = 0`. -/
theorem trivialStdRecon_zero_of_center_eq_zero {s : ℕ} {V : ℤ → Fin 2 → ℝ} {i : ℤ}
    (hVi : V i = 0) (m : Fin s) :
    trivialStdReconLeft V i = 0 ∧ trivialStdReconQuad V i m = 0 ∧
      trivialStdReconRight V i = 0 := by simp [hVi]

end TrivialReconstruction

section MUSCLReconstruction

/-- Second-order componentwise MUSCL fluctuation reconstruction polynomial on cell `i` centered at
`x_i` with mesh width `dx`, using the `minmod` slope limiter. -/
noncomputable def musclStdReconPoly (dx x_i : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ) (x : ℝ) :
    Fin 2 → ℝ :=
  fun k ↦ V i k +
    NumericalAnalysis.FiniteVolume.minmodSlope dx (V (i - 1) k) (V i k) (V (i + 1) k) * (x - x_i)
theorem musclStdReconPoly_def (dx x_i : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ) (x : ℝ) :
    musclStdReconPoly dx x_i V i x = fun k ↦ V i k +
      NumericalAnalysis.FiniteVolume.minmodSlope dx (V (i - 1) k) (V i k) (V (i + 1) k) *
        (x - x_i) := rfl
@[simp, grind =] theorem musclStdReconPoly_apply (dx x_i : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ)
    (x : ℝ) (k : Fin 2) :
    musclStdReconPoly dx x_i V i x k = V i k +
      NumericalAnalysis.FiniteVolume.minmodSlope dx (V (i - 1) k) (V i k) (V (i + 1) k) *
        (x - x_i) := rfl

/-- Second-order MUSCL-minmod fluctuation reconstruction at the left cell interface `x_{i-1/2}`. -/
noncomputable def musclStdReconLeft (V : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  fun k ↦ NumericalAnalysis.FiniteVolume.musclLeftPlus (V (i - 1) k) (V i k) (V (i + 1) k)
theorem musclStdReconLeft_def (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    musclStdReconLeft V i = fun k ↦
      NumericalAnalysis.FiniteVolume.musclLeftPlus (V (i - 1) k) (V i k) (V (i + 1) k) := rfl
@[simp, grind =] theorem musclStdReconLeft_apply (V : ℤ → Fin 2 → ℝ) (i : ℤ) (k : Fin 2) :
    musclStdReconLeft V i k =
      NumericalAnalysis.FiniteVolume.musclLeftPlus (V (i - 1) k) (V i k) (V (i + 1) k) := rfl

/-- Second-order MUSCL-minmod fluctuation reconstruction at the cell midpoint `x_i`. -/
def musclStdReconCenter (V : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ := V i
theorem musclStdReconCenter_def (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    musclStdReconCenter V i = V i := rfl
@[simp, grind =] theorem musclStdReconCenter_apply (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    musclStdReconCenter V i = V i := rfl

/-- Second-order MUSCL-minmod fluctuation reconstruction at the right cell interface `x_{i+1/2}`. -/
noncomputable def musclStdReconRight (V : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  fun k ↦ NumericalAnalysis.FiniteVolume.musclRightMinus (V (i - 1) k) (V i k) (V (i + 1) k)
theorem musclStdReconRight_def (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    musclStdReconRight V i = fun k ↦
      NumericalAnalysis.FiniteVolume.musclRightMinus (V (i - 1) k) (V i k) (V (i + 1) k) := rfl
@[simp, grind =] theorem musclStdReconRight_apply (V : ℤ → Fin 2 → ℝ) (i : ℤ) (k : Fin 2) :
    musclStdReconRight V i k =
      NumericalAnalysis.FiniteVolume.musclRightMinus (V (i - 1) k) (V i k) (V (i + 1) k) := rfl

/-- For `0 < dx`, `musclStdReconPoly` at `x_i - dx / 2` coincides with `musclStdReconLeft`. -/
theorem musclStdReconPoly_left {dx : ℝ} (hdx : 0 < dx) (x_i : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    musclStdReconPoly dx x_i V i (x_i - dx / 2) = musclStdReconLeft V i := by
  ext k; rw [musclStdReconPoly_apply, musclStdReconLeft_apply,
    NumericalAnalysis.FiniteVolume.musclLeftPlus_eq_of_minmodSlope hdx]; ring

/-- At the cell center `x_i`, `musclStdReconPoly` evaluates to `musclStdReconCenter V i = V i`. -/
@[simp, grind =] theorem musclStdReconPoly_center (dx x_i : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    musclStdReconPoly dx x_i V i x_i = musclStdReconCenter V i := by ext k; simp

/-- For `0 < dx`, `musclStdReconPoly` at `x_i + dx / 2` coincides with `musclStdReconRight`. -/
theorem musclStdReconPoly_right {dx : ℝ} (hdx : 0 < dx) (x_i : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    musclStdReconPoly dx x_i V i (x_i + dx / 2) = musclStdReconRight V i := by
  ext k; rw [musclStdReconPoly_apply, musclStdReconRight_apply,
    NumericalAnalysis.FiniteVolume.musclRightMinus_eq_of_minmodSlope hdx]; ring

@[simp, grind =] theorem musclStdReconLeft_zero (i : ℤ) :
    musclStdReconLeft (0 : ℤ → Fin 2 → ℝ) i = 0 := by ext k; simp
@[simp, grind =] theorem musclStdReconCenter_zero (i : ℤ) :
    musclStdReconCenter (0 : ℤ → Fin 2 → ℝ) i = 0 := rfl
@[simp, grind =] theorem musclStdReconRight_zero (i : ℤ) :
    musclStdReconRight (0 : ℤ → Fin 2 → ℝ) i = 0 := by ext k; simp

/-- If the fluctuation sequence `V` vanishes identically, all MUSCL reconstructions vanish. -/
theorem musclStdRecon_zero_of_eq_zero {V : ℤ → Fin 2 → ℝ} (hV : V = 0) (i : ℤ) :
    musclStdReconLeft V i = 0 ∧ musclStdReconCenter V i = 0 ∧ musclStdReconRight V i = 0 := by
  subst hV; exact ⟨musclStdReconLeft_zero i, rfl, musclStdReconRight_zero i⟩

/-- Midpoint cell-average conservation: the average of `musclStdReconLeft` and `musclStdReconRight`
equals `V i`. -/
theorem musclStdRecon_midpoint_conservation (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    (1 / 2 : ℝ) • (musclStdReconLeft V i + musclStdReconRight V i) = V i := by
  ext k
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, musclStdReconLeft_apply,
    musclStdReconRight_apply]
  linarith [NumericalAnalysis.FiniteVolume.musclLeftPlus_add_musclRightMinus_div_two
    (V (i - 1) k) (V i k) (V (i + 1) k)]

/-- Vanishing of `musclStdReconCenter V i` whenever the local fluctuation `V i = 0` (ensuring
`P_i(x_i) = U_i^{*,1}` in the second-order well-balanced scheme). -/
theorem musclStdReconCenter_eq_zero_of_center_eq_zero {V : ℤ → Fin 2 → ℝ} {i : ℤ}
    (hVi : V i = 0) : musclStdReconCenter V i = 0 := hVi

/-- Exactness of `musclStdReconLeft` on componentwise affine sequences `j ↦ a + (j : ℝ) • s`. -/
theorem musclStdReconLeft_affine (a s : Fin 2 → ℝ) (i : ℤ) :
    musclStdReconLeft (fun j : ℤ ↦ a + (j : ℝ) • s) i = a + ((i : ℝ) - 1 / 2) • s := by
  ext k; rw [musclStdReconLeft_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_one]
  rw [show a k + ((i : ℝ) - 1) * s k = (a k + (i : ℝ) * s k) - s k by ring,
    show a k + ((i : ℝ) + 1) * s k = (a k + (i : ℝ) * s k) + s k by ring,
    NumericalAnalysis.FiniteVolume.musclLeftPlus_affine]
  ring

/-- Exactness of `musclStdReconRight` on componentwise affine sequences `j ↦ a + (j : ℝ) • s`. -/
theorem musclStdReconRight_affine (a s : Fin 2 → ℝ) (i : ℤ) :
    musclStdReconRight (fun j : ℤ ↦ a + (j : ℝ) • s) i = a + ((i : ℝ) + 1 / 2) • s := by
  ext k; rw [musclStdReconRight_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_one]
  rw [show a k + ((i : ℝ) - 1) * s k = (a k + (i : ℝ) * s k) - s k by ring,
    show a k + ((i : ℝ) + 1) * s k = (a k + (i : ℝ) * s k) + s k by ring,
    NumericalAnalysis.FiniteVolume.musclRightMinus_affine]
  ring

end MUSCLReconstruction

/-! ### 2. Third-Order 1D CWENO Reconstruction -/

section CWENO3Reconstruction

/-- Optimal quadratic reconstruction polynomial on normalized cell coordinate
`ξ = (x - x_i) / dx ∈ [-1/2, 1/2]` matching neighbor cell averages `(vL, vC, vR)`. -/
noncomputable def cweno3OptPoly (vL vC vR ξ : ℝ) : ℝ :=
  vC - (vL - 2 * vC + vR) / 24 + ((vR - vL) / 2) * ξ + ((vL - 2 * vC + vR) / 2) * ξ ^ 2
theorem cweno3OptPoly_def (vL vC vR ξ : ℝ) :
    cweno3OptPoly vL vC vR ξ =
      vC - (vL - 2 * vC + vR) / 24 + ((vR - vL) / 2) * ξ +
        ((vL - 2 * vC + vR) / 2) * ξ ^ 2 := rfl

/-- Left linear directional polynomial matching cell averages `(vL, vC)` on `[-3/2, -1/2]` and
`[-1/2, 1/2]`. -/
noncomputable def cweno3LeftPoly (vL vC ξ : ℝ) : ℝ := vC + (vC - vL) * ξ
theorem cweno3LeftPoly_def (vL vC ξ : ℝ) : cweno3LeftPoly vL vC ξ = vC + (vC - vL) * ξ := rfl

/-- Right linear directional polynomial matching cell averages `(vC, vR)` on `[-1/2, 1/2]` and
`[1/2, 3/2]`. -/
noncomputable def cweno3RightPoly (vC vR ξ : ℝ) : ℝ := vC + (vR - vC) * ξ
theorem cweno3RightPoly_def (vC vR ξ : ℝ) : cweno3RightPoly vC vR ξ = vC + (vR - vC) * ξ := rfl

private lemma integral_quadratic (c₀ c₁ c₂ a b : ℝ) :
    (∫ ξ in a..b, (c₀ + c₁ * ξ + c₂ * ξ ^ 2)) =
      (c₀ * b + c₁ * b ^ 2 / 2 + c₂ * b ^ 3 / 3) -
        (c₀ * a + c₁ * a ^ 2 / 2 + c₂ * a ^ 3 / 3) := by
  have hd : ∀ ξ ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ c₀ * t + c₁ * t ^ 2 / 2 + c₂ * t ^ 3 / 3)
        (c₀ + c₁ * ξ + c₂ * ξ ^ 2) ξ := fun ξ _ ↦
    ((((hasDerivAt_id ξ).const_mul c₀).add
      (((hasDerivAt_pow 2 ξ).const_mul c₁).div_const 2)).add
      (((hasDerivAt_pow 3 ξ).const_mul c₂).div_const 3)).congr_deriv (by dsimp; ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun ξ : ℝ ↦ c₀ + c₁ * ξ + c₂ * ξ ^ 2).intervalIntegrable a b)

/-- Exact left-neighbor cell-average conservation `∫_{-3/2}^{-1/2} P_opt(ξ) dξ = vL`. -/
theorem integral_cweno3OptPoly_left (vL vC vR : ℝ) :
    (∫ ξ in (-3 / 2 : ℝ)..(-1 / 2 : ℝ), cweno3OptPoly vL vC vR ξ) = vL := by
  simp only [cweno3OptPoly_def]; rw [integral_quadratic]; ring

/-- Exact central cell-average conservation `∫_{-1/2}^{1/2} P_opt(ξ) dξ = vC`. -/
theorem integral_cweno3OptPoly_center (vL vC vR : ℝ) :
    (∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), cweno3OptPoly vL vC vR ξ) = vC := by
  simp only [cweno3OptPoly_def]; rw [integral_quadratic]; ring

/-- Exact right-neighbor cell-average conservation `∫_{1/2}^{3/2} P_opt(ξ) dξ = vR`. -/
theorem integral_cweno3OptPoly_right (vL vC vR : ℝ) :
    (∫ ξ in (1 / 2 : ℝ)..(3 / 2 : ℝ), cweno3OptPoly vL vC vR ξ) = vR := by
  simp only [cweno3OptPoly_def]; rw [integral_quadratic]; ring

/-- Exact cell-average conservation of `cweno3LeftPoly` on `[-3/2, -1/2]` and `[-1/2, 1/2]`. -/
theorem integral_cweno3LeftPoly (vL vC : ℝ) :
    (∫ ξ in (-3 / 2 : ℝ)..(-1 / 2 : ℝ), cweno3LeftPoly vL vC ξ) = vL ∧
      (∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), cweno3LeftPoly vL vC ξ) = vC := by
  have hq : ∀ a b : ℝ, (∫ ξ in a..b, cweno3LeftPoly vL vC ξ) =
      ((vC * b + (vC - vL) * b ^ 2 / 2) - (vC * a + (vC - vL) * a ^ 2 / 2)) := fun a b ↦ by
    simpa [cweno3LeftPoly_def] using integral_quadratic vC (vC - vL) 0 a b
  rw [hq, hq]; exact ⟨by ring, by ring⟩

/-- Exact cell-average conservation of `cweno3RightPoly` on `[-1/2, 1/2]` and `[1/2, 3/2]`. -/
theorem integral_cweno3RightPoly (vC vR : ℝ) :
    (∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), cweno3RightPoly vC vR ξ) = vC ∧
      (∫ ξ in (1 / 2 : ℝ)..(3 / 2 : ℝ), cweno3RightPoly vC vR ξ) = vR := by
  have hq : ∀ a b : ℝ, (∫ ξ in a..b, cweno3RightPoly vC vR ξ) =
      ((vC * b + (vR - vC) * b ^ 2 / 2) - (vC * a + (vR - vC) * a ^ 2 / 2)) := fun a b ↦ by
    simpa [cweno3RightPoly_def] using integral_quadratic vC (vR - vC) 0 a b
  rw [hq, hq]; exact ⟨by ring, by ring⟩

/-- Standard positive linear weights `![1 / 2, 1 / 4, 1 / 4]` for third-order 1D CWENO. -/
noncomputable def cweno3LinearWeights : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
theorem cweno3LinearWeights_def : cweno3LinearWeights = ![1 / 2, 1 / 4, 1 / 4] := rfl
@[simp, grind =] theorem cweno3LinearWeights_zero : cweno3LinearWeights 0 = 1 / 2 := rfl
@[simp, grind =] theorem cweno3LinearWeights_one : cweno3LinearWeights 1 = 1 / 4 := rfl
@[simp, grind =] theorem cweno3LinearWeights_two : cweno3LinearWeights 2 = 1 / 4 := rfl

/-- Positivity and unit sum of `cweno3LinearWeights`. -/
theorem cweno3LinearWeights_pos_and_sum :
    (∀ k : Fin 3, 0 < cweno3LinearWeights k) ∧ (∑ k : Fin 3, cweno3LinearWeights k) = 1 :=
  ⟨fun k ↦ by fin_cases k <;> norm_num, by rw [Fin.sum_univ_three]; norm_num⟩

/-- One-dimensional Jiang–Shu smoothness indicators `(SI_0, SI_L, SI_R)` for third-order CWENO
on neighbor cell averages `(vL, vC, vR)` (Cravero–Semplice 2016). -/
noncomputable def cweno3SmoothnessIndicators (vL vC vR : ℝ) : Fin 3 → ℝ :=
  ![(13 / 12) * (vL - 2 * vC + vR) ^ 2 + (1 / 4) * (vR - vL) ^ 2,
    (vC - vL) ^ 2, (vR - vC) ^ 2]
theorem cweno3SmoothnessIndicators_def (vL vC vR : ℝ) :
    cweno3SmoothnessIndicators vL vC vR =
      ![(13 / 12) * (vL - 2 * vC + vR) ^ 2 + (1 / 4) * (vR - vL) ^ 2,
        (vC - vL) ^ 2, (vR - vC) ^ 2] := rfl

/-- Nonnegativity of all three `cweno3SmoothnessIndicators` entries. -/
theorem cweno3SmoothnessIndicators_nonneg (vL vC vR : ℝ) (k : Fin 3) :
    0 ≤ cweno3SmoothnessIndicators vL vC vR k := by
  rw [cweno3SmoothnessIndicators_def]; fin_cases k
  · exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  · exact sq_nonneg _
  · exact sq_nonneg _

/-- Exact vanishing of `cweno3SmoothnessIndicators` on constant states `vL = vC = vR = c`. -/
@[simp, grind =] theorem cweno3SmoothnessIndicators_const (c : ℝ) (k : Fin 3) :
    cweno3SmoothnessIndicators c c c k = 0 := by
  rw [cweno3SmoothnessIndicators_def]; fin_cases k
  · simp; ring
  · simp
  · simp

/-- Scalar third-order CWENOZ reconstruction at local coordinate `ξ ∈ [-1/2, 1/2]` from neighbor
cell averages `(vL, vC, vR)` with regularization `ε`, built via
`NumericalAnalysis.FiniteVolume.cwenoRecon`. -/
noncomputable def cweno3ScalarRecon (ε vL vC vR ξ : ℝ) : ℝ :=
  let si := cweno3SmoothnessIndicators vL vC vR
  NumericalAnalysis.FiniteVolume.cwenoRecon ε (NumericalAnalysis.FiniteVolume.wenoZTau si)
    cweno3LinearWeights si (cweno3OptPoly vL vC vR)
    ![cweno3LeftPoly vL vC, cweno3RightPoly vC vR] ξ
theorem cweno3ScalarRecon_def (ε vL vC vR ξ : ℝ) :
    cweno3ScalarRecon ε vL vC vR ξ =
      let si := cweno3SmoothnessIndicators vL vC vR
      NumericalAnalysis.FiniteVolume.cwenoRecon ε (NumericalAnalysis.FiniteVolume.wenoZTau si)
        cweno3LinearWeights si (cweno3OptPoly vL vC vR)
        ![cweno3LeftPoly vL vC, cweno3RightPoly vC vR] ξ := rfl

/-- Componentwise third-order CWENO fluctuation reconstruction at the left cell interface
(`ξ = -1 / 2`). -/
noncomputable def cweno3StdReconLeft (ε : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  fun k ↦ cweno3ScalarRecon ε (V (i - 1) k) (V i k) (V (i + 1) k) (-1 / 2)
theorem cweno3StdReconLeft_def (ε : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    cweno3StdReconLeft ε V i =
      fun k ↦ cweno3ScalarRecon ε (V (i - 1) k) (V i k) (V (i + 1) k) (-1 / 2) := rfl

/-- Componentwise third-order CWENO fluctuation reconstruction at the 2-point Gauss–Legendre
quadrature nodes `ξ_m = gaussLegendreTwoTableau.nodes m - 1 / 2 = ∓ √3 / 6`. -/
noncomputable def cweno3StdReconQuad (ε : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ) (m : Fin 2) :
    Fin 2 → ℝ :=
  fun k ↦ cweno3ScalarRecon ε (V (i - 1) k) (V i k) (V (i + 1) k)
    (gaussLegendreTwoTableau.nodes m - 1 / 2)
theorem cweno3StdReconQuad_def (ε : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ) (m : Fin 2) :
    cweno3StdReconQuad ε V i m =
      fun k ↦ cweno3ScalarRecon ε (V (i - 1) k) (V i k) (V (i + 1) k)
        (gaussLegendreTwoTableau.nodes m - 1 / 2) := rfl

/-- Componentwise third-order CWENO fluctuation reconstruction at the right cell interface
(`ξ = 1 / 2`). -/
noncomputable def cweno3StdReconRight (ε : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  fun k ↦ cweno3ScalarRecon ε (V (i - 1) k) (V i k) (V (i + 1) k) (1 / 2)
theorem cweno3StdReconRight_def (ε : ℝ) (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    cweno3StdReconRight ε V i =
      fun k ↦ cweno3ScalarRecon ε (V (i - 1) k) (V i k) (V (i + 1) k) (1 / 2) := rfl

/-- Exact constant reproduction of `cweno3ScalarRecon` for any `ε > 0`. -/
theorem cweno3ScalarRecon_const {ε : ℝ} (hε : 0 < ε) (c ξ : ℝ) :
    cweno3ScalarRecon ε c c c ξ = c := by
  obtain ⟨hpos, hsum⟩ := cweno3LinearWeights_pos_and_sum
  have hpOpt : cweno3OptPoly c c c = fun _ ↦ c := by ext t; rw [cweno3OptPoly_def]; ring
  have hpDir : (![cweno3LeftPoly c c, cweno3RightPoly c c] : Fin 2 → ℝ → ℝ) = fun _ _ ↦ c := by
    ext j t; fin_cases j <;> simp [cweno3LeftPoly_def, cweno3RightPoly_def]
  rw [cweno3ScalarRecon_def]; dsimp only; rw [hpOpt, hpDir]
  exact congrFun (NumericalAnalysis.FiniteVolume.cwenoRecon_const (fun l ↦ (hpos l).le) hsum
    (by norm_num) (NumericalAnalysis.FiniteVolume.wenoZTau_nonneg _) hε
    (cweno3SmoothnessIndicators_nonneg c c c) (fun _ ↦ c)) ξ

/-- Zero-fluctuation vanishing for `cweno3StdReconLeft`, `cweno3StdReconQuad`, and
`cweno3StdReconRight` when `ε > 0`. -/
theorem cweno3StdRecon_zero {ε : ℝ} (hε : 0 < ε) (i : ℤ) (m : Fin 2) :
    cweno3StdReconLeft ε 0 i = 0 ∧ cweno3StdReconQuad ε 0 i m = 0 ∧
      cweno3StdReconRight ε 0 i = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext k; simp [cweno3StdReconLeft_def, cweno3StdReconQuad_def,
    cweno3StdReconRight_def, cweno3ScalarRecon_const hε])

/-- Exact 2-point Gauss–Legendre quadrature cell-average conservation of `cweno3StdReconQuad` for
any `ε > 0`: `(1 / 2) • (Q_i(x_{i,1}) + Q_i(x_{i,2})) = V_i`. -/
theorem cweno3StdReconQuad_gauss_conservation {ε : ℝ} (hε : 0 < ε) (V : ℤ → Fin 2 → ℝ) (i : ℤ) :
    (1 / 2 : ℝ) • (cweno3StdReconQuad ε V i 0 + cweno3StdReconQuad ε V i 1) = V i := by
  obtain ⟨hpos, hsum⟩ := cweno3LinearWeights_pos_and_sum
  let ξ0 : ℝ := gaussLegendreTwoTableau.nodes 0 - 1 / 2
  let ξ1 : ℝ := gaussLegendreTwoTableau.nodes 1 - 1 / 2
  have hnodes_sum : ξ0 + ξ1 = 0 := by
    dsimp only [ξ0, ξ1]; rw [gaussLegendreTwoTableau_nodes_zero, gaussLegendreTwoTableau_nodes_one]
    ring
  have hnodes_sq : ξ0 ^ 2 + ξ1 ^ 2 = 1 / 6 := by
    simp only [ξ0, ξ1, gaussLegendreTwoTableau_nodes_zero, gaussLegendreTwoTableau_nodes_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let G : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ (1 / 2 : ℝ) * (f ξ0 + f ξ1)
      map_add' := fun f g ↦ by simp [Pi.add_apply]; ring
      map_smul' := fun r f ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring }
  ext k
  set vL := V (i - 1) k; set vC := V i k; set vR := V (i + 1) k
  have hOpt : G (cweno3OptPoly vL vC vR) = vC := by
    change (1 / 2 : ℝ) * (cweno3OptPoly vL vC vR ξ0 + cweno3OptPoly vL vC vR ξ1) = vC
    rw [cweno3OptPoly_def, cweno3OptPoly_def]
    linear_combination ((vR - vL) / 4) * hnodes_sum + ((vL - 2 * vC + vR) / 4) * hnodes_sq
  have hDir : ∀ j : Fin 2, G (![cweno3LeftPoly vL vC, cweno3RightPoly vC vR] j) = vC := by
    intro j; fin_cases j
    · change (1 / 2 : ℝ) * (cweno3LeftPoly vL vC ξ0 + cweno3LeftPoly vL vC ξ1) = vC
      rw [cweno3LeftPoly_def, cweno3LeftPoly_def]; linear_combination ((vC - vL) / 2) * hnodes_sum
    · change (1 / 2 : ℝ) * (cweno3RightPoly vC vR ξ0 + cweno3RightPoly vC vR ξ1) = vC
      rw [cweno3RightPoly_def, cweno3RightPoly_def]; linear_combination ((vR - vC) / 2) * hnodes_sum
  simpa [G, ξ0, ξ1, cweno3StdReconQuad_def, cweno3ScalarRecon_def] using
    NumericalAnalysis.FiniteVolume.cwenoRecon_map_linear G (fun l ↦ (hpos l).le) hsum (by norm_num)
      (NumericalAnalysis.FiniteVolume.wenoZTau_nonneg _) hε
      (cweno3SmoothnessIndicators_nonneg vL vC vR) hOpt hDir

/-- Whenever `wenoZTau (cweno3SmoothnessIndicators vL vC vR) = 0`, `cweno3ScalarRecon` recovers
`cweno3OptPoly` identically. -/
theorem cweno3ScalarRecon_eq_optPoly_of_tau_zero (ε : ℝ) {vL vC vR : ℝ}
    (htau : NumericalAnalysis.FiniteVolume.wenoZTau (cweno3SmoothnessIndicators vL vC vR) = 0)
    (ξ : ℝ) : cweno3ScalarRecon ε vL vC vR ξ = cweno3OptPoly vL vC vR ξ := by
  rw [cweno3ScalarRecon_def]; dsimp only; rw [htau]
  exact congrFun (NumericalAnalysis.FiniteVolume.cwenoRecon_eq_pOpt_of_tau_zero
    cweno3LinearWeights_pos_and_sum.2 (by norm_num) (cweno3OptPoly vL vC vR) _) ξ

end CWENO3Reconstruction

/-! ### 3. Fully Discrete Time Integrators, `Δt` Discrepancies, and CFL Bound -/

section TimeIntegrators

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Second-order Gottlieb–Shu TVD Runge–Kutta step:
`W^{n+1} = (1 / 2) • U + (1 / 2) • (W^{(1)} + dt • L(W^{(1)}))` with `W^{(1)} = U + dt • L(U)`. -/
noncomputable def tvdRK2Step (L : V → V) (dt : ℝ) (U : V) : V :=
  (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • forwardEulerStep L dt (forwardEulerStep L dt U)
theorem tvdRK2Step_def (L : V → V) (dt : ℝ) (U : V) :
    tvdRK2Step L dt U =
      (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • forwardEulerStep L dt (forwardEulerStep L dt U) := rfl

/-- Identification of `tvdRK2Step` with `heunStep`. -/
theorem tvdRK2Step_eq_heunStep (L : V → V) (dt : ℝ) (U : V) :
    tvdRK2Step L dt U = heunStep L dt U := by
  rw [tvdRK2Step_def, heunStep_apply, forwardEulerStep_apply, forwardEulerStep_apply]; module

/-- Explicit two-stage Shu–Osher representation of `tvdRK2Step` with `dt` on the final stage. -/
theorem tvdRK2Step_eq_stages (L : V → V) (dt : ℝ) (U : V) :
    let W1 := U + dt • L U
    tvdRK2Step L dt U = (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • W1 + (dt / 2) • L W1 := by
  intro W1; rw [tvdRK2Step_def, forwardEulerStep_apply, forwardEulerStep_apply]; dsimp only [W1]
  module

/-- Third-order Gottlieb–Shu TVD Runge–Kutta step, defined via `shuOsherStages` at stage `3`. -/
noncomputable def tvdRK3Step (L : V → V) (dt : ℝ) (U : V) : V :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U 3
theorem tvdRK3Step_def (L : V → V) (dt : ℝ) (U : V) :
    tvdRK3Step L dt U = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U 3 := rfl

/-- Explicit three-stage Gottlieb–Shu representation of `tvdRK3Step` with `dt` on stage `3`. -/
theorem tvdRK3Step_eq_stages (L : V → V) (dt : ℝ) (U : V) :
    let W1 := U + dt • L U
    let W2 := (3 / 4 : ℝ) • U + (1 / 4 : ℝ) • W1 + (dt / 4) • L W1
    tvdRK3Step L dt U = (1 / 3 : ℝ) • U + (2 / 3 : ℝ) • W2 + (2 * dt / 3) • L W2 := by
  intro W1 W2
  have hstage := ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt U)
  have hY0 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U ((0 : Fin 3) : ℕ) = U :=
    shuOsherStages_zero _ _ L dt U
  have hY1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U ((1 : Fin 3) : ℕ) = W1 := by
    have h := (hstage 1).symm; rw [Fin.sum_univ_three] at h
    simp only [shuOsherRK3Tableau_matrix_one_zero,
      shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
      shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2),
      one_smul, zero_smul, add_zero] at h
    rwa [hY0] at h
  have hY2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U ((2 : Fin 3) : ℕ) = W2 := by
    have h := (hstage 2).symm; rw [Fin.sum_univ_three] at h
    simp only [shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul, add_zero] at h
    rw [hY0, hY1] at h; rw [h]; dsimp only [W2, W1]; module
  rw [tvdRK3Step_def, shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply,
    Fin.sum_univ_three, shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two, hY0, hY1, hY2]
  dsimp only [W2, W1]; module

@[simp, grind =] theorem tvdRK2Step_zero (L : V → V) (U : V) : tvdRK2Step L 0 U = U := by
  rw [tvdRK2Step_eq_stages]; simp; module
@[simp, grind =] theorem tvdRK3Step_zero (L : V → V) (U : V) : tvdRK3Step L 0 U = U := by
  rw [tvdRK3Step_eq_stages]; simp; module

/-- Discrete equilibrium preservation for explicit Euler (`L U = 0`). -/
theorem forwardEulerStep_eq_of_eq_zero {L : V → V} {U : V} (hL : L U = 0) (dt : ℝ) :
    forwardEulerStep L dt U = U := by rw [forwardEulerStep_apply, hL, smul_zero, add_zero]

/-- Discrete equilibrium preservation for `tvdRK2Step`: `L U = 0 → tvdRK2Step L dt U = U`. -/
theorem tvdRK2Step_eq_of_eq_zero {L : V → V} {U : V} (hL : L U = 0) (dt : ℝ) :
    tvdRK2Step L dt U = U := by
  rw [tvdRK2Step_def, forwardEulerStep_eq_of_eq_zero hL, forwardEulerStep_eq_of_eq_zero hL]; module

/-- Discrete equilibrium preservation for `tvdRK3Step`: `L U = 0 → tvdRK3Step L dt U = U`. -/
theorem tvdRK3Step_eq_of_eq_zero {L : V → V} {U : V} (hL : L U = 0) (dt : ℝ) :
    tvdRK3Step L dt U = U := by
  rw [tvdRK3Step_eq_stages]
  rw [show U + dt • L U = U by rw [hL, smul_zero, add_zero], hL, smul_zero, add_zero,
    show (3 / 4 : ℝ) • U + (1 / 4 : ℝ) • U = U by module, hL, smul_zero, add_zero]
  module

/-- Strong stability preservation for `tvdRK2Step` under any convex functional `J : V → ℝ`
stabilized by forward Euler on `[0, τ_FE]`. -/
theorem tvdRK2Step_strong_stability {J : V → ℝ} {L : V → V} {τ_FE dt : ℝ} (U : V)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hdt_nn : 0 ≤ dt) (hdt_le : dt ≤ τ_FE) : J (tvdRK2Step L dt U) ≤ J U := by
  have hmem : dt ∈ Set.Icc 0 τ_FE := ⟨hdt_nn, hdt_le⟩
  let Z : V := forwardEulerStep L dt (forwardEulerStep L dt U)
  have h2 : J Z ≤ J U := (hFE dt hmem _).trans (hFE dt hmem U)
  have hconv := hJ.2 (Set.mem_univ U) (Set.mem_univ Z)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul] at hconv
  change J ((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • Z) ≤ J U; linarith

/-- Strong stability preservation for `tvdRK3Step` under any convex functional `J : V → ℝ`
stabilized by forward Euler on `[0, τ_FE]`. -/
theorem tvdRK3Step_strong_stability {J : V → ℝ} {L : V → V} {τ_FE dt : ℝ} (U : V)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hdt_nn : 0 ≤ dt) (hdt_le : dt ≤ τ_FE) : J (tvdRK3Step L dt U) ≤ J U := by
  rw [tvdRK3Step_def]; exact (shuOsherRK3_strong_stability U hJ hFE hdt_nn hdt_le).2

/-- Literal transcription of the printed second-order TVD-RK update (missing `dt` on `L W1`). -/
noncomputable def literalTVDRK2Step (L : V → V) (dt : ℝ) (U : V) : V :=
  let W1 := U + dt • L U
  (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • W1 + (1 / 2 : ℝ) • L W1
theorem literalTVDRK2Step_def (L : V → V) (dt : ℝ) (U : V) :
    literalTVDRK2Step L dt U =
      (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • (U + dt • L U) + (1 / 2 : ℝ) • L (U + dt • L U) := rfl

/-- Literal transcription of the printed third-order TVD-RK update (missing `dt` on `L W2`). -/
noncomputable def literalTVDRK3Step (L : V → V) (dt : ℝ) (U : V) : V :=
  let W1 := U + dt • L U
  let W2 := (3 / 4 : ℝ) • U + (1 / 4 : ℝ) • W1 + (dt / 4) • L W1
  (1 / 3 : ℝ) • U + (2 / 3 : ℝ) • W2 + (2 / 3 : ℝ) • L W2
theorem literalTVDRK3Step_def (L : V → V) (dt : ℝ) (U : V) :
    let W1 := U + dt • L U
    let W2 := (3 / 4 : ℝ) • U + (1 / 4 : ℝ) • W1 + (dt / 4) • L W1
    literalTVDRK3Step L dt U = (1 / 3 : ℝ) • U + (2 / 3 : ℝ) • W2 + (2 / 3 : ℝ) • L W2 := rfl

/-- Both literal printed TVD-RK formulas still fix discrete equilibria `L U = 0`. -/
theorem literalTVDRK_eq_of_eq_zero {L : V → V} {U : V} (hL : L U = 0) (dt : ℝ) :
    literalTVDRK2Step L dt U = U ∧ literalTVDRK3Step L dt U = U := by
  refine ⟨by rw [literalTVDRK2Step_def, hL, smul_zero, add_zero, hL, smul_zero, add_zero]; module,
    ?_⟩
  rw [literalTVDRK3Step_def, show U + dt • L U = U by rw [hL, smul_zero, add_zero], hL, smul_zero,
    add_zero, show (3 / 4 : ℝ) • U + (1 / 4 : ℝ) • U = U by module, hL, smul_zero, add_zero]
  module

/-- Zero-step inconsistency of `literalTVDRK2Step`: at `dt = 0`, it jumps by `(1 / 2) • L U`. -/
theorem literalTVDRK2Step_zero_sub (L : V → V) (U : V) :
    literalTVDRK2Step L 0 U - U = (1 / 2 : ℝ) • L U := by
  rw [literalTVDRK2Step_def, zero_smul, add_zero]; module

/-- Zero-step inconsistency of `literalTVDRK3Step`: at `dt = 0`, it jumps by `(2 / 3) • L U`. -/
theorem literalTVDRK3Step_zero_sub (L : V → V) (U : V) :
    literalTVDRK3Step L 0 U - U = (2 / 3 : ℝ) • L U := by
  rw [literalTVDRK3Step_def, zero_smul, add_zero, zero_div, zero_smul, add_zero,
    show (3 / 4 : ℝ) • U + (1 / 4 : ℝ) • U = U by module]
  module

end TimeIntegrators

section TopologicalZeroStepLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- As `dt → 0`, `literalTVDRK2Step L dt U` converges to `U + (1 / 2) • L U ≠ U` whenever `L` is
continuous at `U` and `L U ≠ 0`. -/
theorem tendsto_literalTVDRK2Step_nhds_zero {L : E → E} {U : E}
    (hcont : ContinuousAt L U) (hLU : L U ≠ 0) :
    Tendsto (fun dt : ℝ ↦ literalTVDRK2Step L dt U) (nhds 0) (nhds (U + (1 / 2 : ℝ) • L U)) ∧
      U + (1 / 2 : ℝ) • L U ≠ U := by
  let W1 : ℝ → E := fun dt ↦ U + dt • L U
  have hW1 : ContinuousAt W1 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hW1_0 : W1 0 = U := by simp [W1]
  have hstep : ContinuousAt (fun dt : ℝ ↦ literalTVDRK2Step L dt U) 0 := by
    change ContinuousAt (fun dt : ℝ ↦
      (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • W1 dt + (1 / 2 : ℝ) • L (W1 dt)) 0
    exact (continuousAt_const.add (continuousAt_const.smul hW1)).add
      (continuousAt_const.smul ((hW1_0 ▸ hcont).comp hW1))
  have hval : literalTVDRK2Step L 0 U = U + (1 / 2 : ℝ) • L U := by
    rw [← literalTVDRK2Step_zero_sub L U]; abel
  refine ⟨hval ▸ hstep.tendsto, fun heq ↦ hLU ?_⟩
  have hsmul : (1 / 2 : ℝ) • L U = 0 := by simpa [add_sub_cancel_left] using congrArg (· - U) heq
  exact (smul_eq_zero.mp hsmul).resolve_left (by norm_num)

/-- As `dt → 0`, `literalTVDRK3Step L dt U` converges to `U + (2 / 3) • L U ≠ U` whenever `L` is
continuous at `U` and `L U ≠ 0`. -/
theorem tendsto_literalTVDRK3Step_nhds_zero {L : E → E} {U : E}
    (hcont : ContinuousAt L U) (hLU : L U ≠ 0) :
    Tendsto (fun dt : ℝ ↦ literalTVDRK3Step L dt U) (nhds 0) (nhds (U + (2 / 3 : ℝ) • L U)) ∧
      U + (2 / 3 : ℝ) • L U ≠ U := by
  let W1 : ℝ → E := fun dt ↦ U + dt • L U
  let W2 : ℝ → E := fun dt ↦ (3 / 4 : ℝ) • U + (1 / 4 : ℝ) • W1 dt + (dt / 4) • L (W1 dt)
  have hW1 : ContinuousAt W1 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hW1_0 : W1 0 = U := by simp [W1]
  have hW2 : ContinuousAt W2 0 :=
    (continuousAt_const.add (continuousAt_const.smul hW1)).add
      ((continuousAt_id.div_const 4).smul ((hW1_0 ▸ hcont).comp hW1))
  have hW2_0 : W2 0 = U := by simp only [W2, W1, zero_smul, add_zero, zero_div]; module
  have hstep : ContinuousAt (fun dt : ℝ ↦ literalTVDRK3Step L dt U) 0 := by
    change ContinuousAt (fun dt : ℝ ↦ (1 / 3 : ℝ) • U + (2 / 3 : ℝ) • W2 dt +
      (2 / 3 : ℝ) • L (W2 dt)) 0
    exact (continuousAt_const.add (continuousAt_const.smul hW2)).add
      (continuousAt_const.smul ((hW2_0 ▸ hcont).comp hW2))
  have hval : literalTVDRK3Step L 0 U = U + (2 / 3 : ℝ) • L U := by
    rw [← literalTVDRK3Step_zero_sub L U]; abel
  refine ⟨hval ▸ hstep.tendsto, fun heq ↦ hLU ?_⟩
  have hsmul : (2 / 3 : ℝ) • L U = 0 := by simpa [add_sub_cancel_left] using congrArg (· - U) heq
  exact (smul_eq_zero.mp hsmul).resolve_left (by norm_num)

end TopologicalZeroStepLimit

/-- Concrete blood-flow mesh counterexample on `ℤ → Fin 2 → ℝ`: under first-order GHR-HLL
spatial semi-discretization on a uniform artery (`m = 1 / 2`, `n = 0`, `ρ = 1050`, `K = 58725`,
`A₀ = 5e-4`, `p_e = 0`, `dx = 1`) with physical state jump `A = 2 A₀` on `i ≤ 0` and `A = A₀` on
`i > 0` (`q = 0`), both `literalTVDRK2Step` and `literalTVDRK3Step` fail zero-step consistency at
`dt = 0`, whereas `tvdRK2Step` and `tvdRK3Step` preserve `U` at `dt = 0`. -/
theorem literal_tvdRK_bloodFlow_mesh_counterexample :
    let σ : Fin 3 → ℝ := ![58725, 5e-4, 0]
    let U : ℤ → Fin 2 → ℝ := fun i ↦ if i ≤ 0 then ![1e-3, 0] else ![5e-4, 0]
    let L : (ℤ → Fin 2 → ℝ) → (ℤ → Fin 2 → ℝ) := fun V i ↦
      -(ghrFluctMinus (1 / 2) 0 1050 (extendState (V i) σ) (extendState (V (i + 1)) σ) +
        ghrFluctPlus (1 / 2) 0 1050 (extendState (V (i - 1)) σ) (extendState (V i) σ))
    (∀ i : ℤ, IsPhysicalState (extendState (U i) σ)) ∧
      L U ≠ 0 ∧ literalTVDRK2Step L 0 U ≠ U ∧ literalTVDRK3Step L 0 U ≠ U ∧
      tvdRK2Step L 0 U = U ∧ tvdRK3Step L 0 U = U := by
  intro σ U L
  have hphys : ∀ i : ℤ, IsPhysicalState (extendState (U i) σ) := fun i ↦ by
    rw [isPhysicalState_extendState]; by_cases hi : i ≤ 0 <;> simp [U, σ, hi] <;> norm_num
  have hL_ne : L U ≠ 0 := by
    intro h0
    have hcell0 : L U 0 = 0 := congrFun h0 0
    have hcell1 : L U 1 = 0 := congrFun h0 1
    have hdiag := ghrFluct_isConsistent (m := 1 / 2) (n := 0) (ρ := 1050)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let Wl := extendState (U 0) σ; let Wr := extendState (U 1) σ
    have hM0 : ghrFluctMinus (1 / 2) 0 1050 Wl Wr = 0 := by
      dsimp only [L] at hcell0
      rwa [show U (0 + 1) = U 1 from rfl, show U (0 - 1) = U 0 by simp [U],
        (hdiag Wl (hphys 0)).2, add_zero, neg_eq_zero] at hcell0
    have hP0 : ghrFluctPlus (1 / 2) 0 1050 Wl Wr = 0 := by
      dsimp only [L] at hcell1
      rwa [show U (1 + 1) = U 1 by simp [U], show U (1 - 1) = U 0 from rfl,
        (hdiag Wr (hphys 1)).1, zero_add, neg_eq_zero] at hcell1
    have hcons := ghrFluct_isSigmaConservative (m := 1 / 2) (n := 0) (ρ := 1050)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) Wl Wr (hphys 0) (hphys 1)
      (by simp [Wl, Wr])
    rw [hM0, hP0, add_zero] at hcons
    have hF1 := congrFun hcons.symm 1
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Wl, Wr, U, σ, le_refl, ↓reduceIte,
      show ¬ ((1 : ℤ) ≤ 0) by decide, bloodFlowFlux_one, extendState_zero, extendState_one,
      extendState_two, extendState_three, Matrix.cons_val_zero, Matrix.cons_val_one] at hF1
    norm_num at hF1; rw [tubePotentialTildePhi_def, tubePotentialTildePhi_def] at hF1
    norm_num at hF1
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3 / 2)]
  refine ⟨hphys, hL_ne, fun h ↦ ?_, fun h ↦ ?_, tvdRK2Step_zero L U, tvdRK3Step_zero L U⟩
  · have hsub := literalTVDRK2Step_zero_sub L U; rw [h, sub_self] at hsub
    exact hL_ne ((smul_eq_zero.mp hsub.symm).resolve_left (by norm_num))
  · have hsub := literalTVDRK3Step_zero_sub L U; rw [h, sub_self] at hsub
    exact hL_ne ((smul_eq_zero.mp hsub.symm).resolve_left (by norm_num))

section CFLCondition

/-- Maximum characteristic wave speed `max_{i ∈ cells} max(|λ₁(W_i)|, |λ₅(W_i)|)` over a nonempty
finite set of active mesh cells (`0` if `cells` is empty). -/
noncomputable def maxWaveSpeedOn (m n ρ : ℝ) (cells : Finset ℤ) (W : ℤ → Fin 5 → ℝ) : ℝ :=
  if h : cells.Nonempty then
    cells.sup' h fun i ↦ max |eigLambda1 m n ρ (W i)| |eigLambda5 m n ρ (W i)|
  else 0
theorem maxWaveSpeedOn_def (m n ρ : ℝ) (cells : Finset ℤ) (W : ℤ → Fin 5 → ℝ) :
    maxWaveSpeedOn m n ρ cells W =
      if h : cells.Nonempty then
        cells.sup' h fun i ↦ max |eigLambda1 m n ρ (W i)| |eigLambda5 m n ρ (W i)|
      else 0 := rfl

/-- CFL time step `Δt = cfl * dx / maxWaveSpeedOn m n ρ cells W`. -/
noncomputable def cflTimeStep (m n ρ cfl dx : ℝ) (cells : Finset ℤ) (W : ℤ → Fin 5 → ℝ) : ℝ :=
  cfl * dx / maxWaveSpeedOn m n ρ cells W
theorem cflTimeStep_def (m n ρ cfl dx : ℝ) (cells : Finset ℤ) (W : ℤ → Fin 5 → ℝ) :
    cflTimeStep m n ρ cfl dx cells W = cfl * dx / maxWaveSpeedOn m n ρ cells W := rfl

/-- Pointwise upper bound `max(|λ₁(W_i)|, |λ₅(W_i)|) ≤ maxWaveSpeedOn` for every active cell. -/
theorem waveSpeed_le_maxWaveSpeedOn (m n ρ : ℝ) {cells : Finset ℤ} (W : ℤ → Fin 5 → ℝ)
    {i : ℤ} (hi : i ∈ cells) :
    max |eigLambda1 m n ρ (W i)| |eigLambda5 m n ρ (W i)| ≤ maxWaveSpeedOn m n ρ cells W := by
  have hne : cells.Nonempty := ⟨i, hi⟩
  rw [maxWaveSpeedOn_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (fun j ↦ max |eigLambda1 m n ρ (W j)| |eigLambda5 m n ρ (W j)|) hi

/-- Strict positivity of `maxWaveSpeedOn` on any nonempty finite mesh of physical states. -/
theorem maxWaveSpeedOn_pos {m n ρ : ℝ} {cells : Finset ℤ} {W : ℤ → Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hne : cells.Nonempty)
    (hphys : ∀ i ∈ cells, IsPhysicalState (W i)) :
    0 < maxWaveSpeedOn m n ρ cells W := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hc : 0 < waveSpeed m n ρ (W i₀) := waveSpeed_pos hm hn hρ (hphys i₀ hi₀)
  have hlocal : waveSpeed m n ρ (W i₀) ≤
      max |eigLambda1 m n ρ (W i₀)| |eigLambda5 m n ρ (W i₀)| := by
    rw [eigLambda1_def, eigLambda5_def]
    rcases le_total 0 (W i₀ 1 / W i₀ 0) with hu | hu
    · exact le_trans (by linarith [le_abs_self (W i₀ 1 / W i₀ 0 + waveSpeed m n ρ (W i₀))])
        (le_max_right _ _)
    · exact le_trans (by linarith [neg_le_abs (W i₀ 1 / W i₀ 0 - waveSpeed m n ρ (W i₀))])
        (le_max_left _ _)
  exact lt_of_lt_of_le hc (hlocal.trans (waveSpeed_le_maxWaveSpeedOn m n ρ W hi₀))

/-- Strict positivity of `cflTimeStep` for `cfl > 0`, `dx > 0`, and physical mesh states. -/
theorem cflTimeStep_pos {m n ρ cfl dx : ℝ} {cells : Finset ℤ} {W : ℤ → Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hcfl : 0 < cfl) (hdx : 0 < dx)
    (hne : cells.Nonempty) (hphys : ∀ i ∈ cells, IsPhysicalState (W i)) :
    0 < cflTimeStep m n ρ cfl dx cells W :=
  div_pos (mul_pos hcfl hdx) (maxWaveSpeedOn_pos hm hn hρ hne hphys)

/-- Exact cellwise CFL wave-speed inequality `Δt * max(|λ₁(W_i)|, |λ₅(W_i)|) ≤ cfl * dx` for every
active cell `i ∈ cells`. -/
theorem cflTimeStep_mul_waveSpeed_le {m n ρ cfl dx : ℝ} {cells : Finset ℤ} {W : ℤ → Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hcfl : 0 ≤ cfl) (hdx : 0 ≤ dx)
    (hphys : ∀ i ∈ cells, IsPhysicalState (W i)) {i : ℤ} (hi : i ∈ cells) :
    cflTimeStep m n ρ cfl dx cells W *
      max |eigLambda1 m n ρ (W i)| |eigLambda5 m n ρ (W i)| ≤ cfl * dx := by
  have hM : 0 < maxWaveSpeedOn m n ρ cells W := maxWaveSpeedOn_pos hm hn hρ ⟨i, hi⟩ hphys
  rw [cflTimeStep_def, div_mul_eq_mul_div, div_le_iff₀ hM]
  exact mul_le_mul_of_nonneg_left (waveSpeed_le_maxWaveSpeedOn m n ρ W hi) (mul_nonneg hcfl hdx)

end CFLCondition

/-! ### 4. Section 5.1 Single-Vessel Benchmark Analytical Verifications -/

section SingleVesselBenchmarks

/-- Piecewise-constant vessel parameter profile `σ(x) = ![K(x), A₀(x), p_e(x)]` with a jump at
`x_g` used in Single-Vessel Tests 1 and 2. -/
noncomputable def test12DiscontinuousSigma (xg Kl Kr A0l A0r pel per x : ℝ) : Fin 3 → ℝ :=
  if x < xg then ![Kl, A0l, pel] else ![Kr, A0r, per]
theorem test12DiscontinuousSigma_def (xg Kl Kr A0l A0r pel per x : ℝ) :
    test12DiscontinuousSigma xg Kl Kr A0l A0r pel per x =
      if x < xg then ![Kl, A0l, pel] else ![Kr, A0r, per] := rfl

/-- Linearly varying gravity profile `g(x) = g_ref - (x / (2 * L)) * g_ref` used in the
well-balanced single-vessel tests. -/
noncomputable def wbTestGravity (g_ref L x : ℝ) : ℝ := g_ref - (x / (2 * L)) * g_ref
theorem wbTestGravity_def (g_ref L x : ℝ) :
    wbTestGravity g_ref L x = g_ref - (x / (2 * L)) * g_ref := rfl

/-- **Test 1 Subcriticality and Test 2 Supercriticality**: on the exact vein parameters of
Single-Vessel Tests 1 and 2 (`m = 10`, `n = -3 / 2`, `ρ = 1050`, `K_ref = 100`,
`A_{0,ref} = 0.00015 ^ 2 * π`, `p_e = 0`, `A_l = A_{0,ref}`), both left boundary states are
physically admissible, Test 1 (`q_l = 4e-10`) is strictly subcritical, and Test 2 (`q_l = 4e-6`)
is strictly supercritical. -/
theorem test1_subcritical_and_test2_supercritical :
    let A0_ref : ℝ := 0.00015 ^ 2 * Real.pi
    let σ0 : Fin 3 → ℝ := test12DiscontinuousSigma (0.5 * 0.015) 100 (0.98 * 100)
      A0_ref (0.98 * A0_ref) 0 0 0
    let W_test1 : Fin 5 → ℝ := extendState ![A0_ref, 4e-10] σ0
    let W_test2 : Fin 5 → ℝ := extendState ![A0_ref, 4e-6] σ0
    IsPhysicalState W_test1 ∧ IsPhysicalState W_test2 ∧
      IsSubcritical 10 (-3 / 2) 1050 W_test1 ∧ IsSupercritical 10 (-3 / 2) 1050 W_test2 := by
  intro A0_ref σ0 W_test1 W_test2
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hA0_pos : 0 < A0_ref := by dsimp [A0_ref]; positivity
  have hσ0 : σ0 = ![100, A0_ref, 0] := by
    dsimp only [σ0]; rw [test12DiscontinuousSigma_def, ite_eq_left_iff.mpr fun h ↦ absurd
      (by norm_num) h]
  have hp1 : IsPhysicalState W_test1 := by simp [W_test1, hσ0, hA0_pos]
  have hp2 : IsPhysicalState W_test2 := by simp [W_test2, hσ0, hA0_pos]
  have hc1_sq : waveSpeed 10 (-3 / 2) 1050 W_test1 ^ 2 = 23 / 21 := by
    rw [waveSpeed_sq (by norm_num) (by norm_num) (by norm_num) hp1]
    simp only [W_test1, hσ0, extendState_zero, extendState_two, extendState_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, div_self hA0_pos.ne', tubeLawDeriv_def,
      Real.one_rpow]
    norm_num
  have hc2_sq : waveSpeed 10 (-3 / 2) 1050 W_test2 ^ 2 = 23 / 21 := by
    rw [waveSpeed_sq (by norm_num) (by norm_num) (by norm_num) hp2]
    simp only [W_test2, hσ0, extendState_zero, extendState_two, extendState_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, div_self hA0_pos.ne', tubeLawDeriv_def,
      Real.one_rpow]
    norm_num
  refine ⟨hp1, hp2, ?_, ?_⟩
  · rw [isSubcritical_iff]
    rw [← abs_of_pos (waveSpeed_pos (by norm_num) (by norm_num) (by norm_num) hp1), ← sq_lt_sq,
      hc1_sq]
    simp only [W_test1, extendState_zero, extendState_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_pow]
    rw [div_lt_iff₀ (sq_pos_of_pos hA0_pos)]
    have hA0_lo : (7e-8 : ℝ) < A0_ref := by dsimp [A0_ref]; nlinarith
    nlinarith
  · rw [isSupercritical_iff]
    rw [← abs_of_pos (waveSpeed_pos (by norm_num) (by norm_num) (by norm_num) hp2), ← sq_lt_sq,
      hc2_sq]
    simp only [W_test2, extendState_zero, extendState_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_pow]
    rw [lt_div_iff₀ (sq_pos_of_pos hA0_pos)]
    have hA0_hi : A0_ref < (8e-8 : ℝ) := by dsimp [A0_ref]; nlinarith
    nlinarith

/-- Smooth affine vessel parameter profile `σ(x) = (1 + 0.01 * x / L) • ![K_ref, A0_ref, pe_ref]`
used in Single-Vessel Test 3. -/
noncomputable def test3SmoothSigma (L K_ref A0_ref pe_ref x : ℝ) : Fin 3 → ℝ :=
  ![K_ref + 0.01 * x * (K_ref / L), A0_ref + 0.01 * x * (A0_ref / L),
    pe_ref + 0.01 * x * (pe_ref / L)]
theorem test3SmoothSigma_def (L K_ref A0_ref pe_ref x : ℝ) :
    test3SmoothSigma L K_ref A0_ref pe_ref x =
      ![K_ref + 0.01 * x * (K_ref / L), A0_ref + 0.01 * x * (A0_ref / L),
        pe_ref + 0.01 * x * (pe_ref / L)] := rfl

/-- Exact spatial derivative of `test3SmoothSigma`. -/
theorem hasDerivAt_test3SmoothSigma (L K_ref A0_ref pe_ref x : ℝ) :
    HasDerivAt (test3SmoothSigma L K_ref A0_ref pe_ref)
      ![0.01 * (K_ref / L), 0.01 * (A0_ref / L), 0.01 * (pe_ref / L)] x := by
  rw [hasDerivAt_pi]; intro j; fin_cases j
  · simpa [test3SmoothSigma_def, mul_assoc] using
      (((hasDerivAt_id x).const_mul (0.01 : ℝ)).mul_const (K_ref / L)).const_add K_ref
  · simpa [test3SmoothSigma_def, mul_assoc] using
      (((hasDerivAt_id x).const_mul (0.01 : ℝ)).mul_const (A0_ref / L)).const_add A0_ref
  · simpa [test3SmoothSigma_def, mul_assoc] using
      (((hasDerivAt_id x).const_mul (0.01 : ℝ)).mul_const (pe_ref / L)).const_add pe_ref

/-- Physical admissibility of `extendState ![A, q] (test3SmoothSigma L K_ref A0_ref pe_ref x)`
across `[0, L]` for positive `L`, `K_ref`, `A0_ref`, and `A`. -/
theorem isPhysicalState_test3 {L K_ref A0_ref A : ℝ} (pe_ref q : ℝ)
    (hL : 0 < L) (hK : 0 < K_ref) (hA0 : 0 < A0_ref) (hA : 0 < A)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    IsPhysicalState (extendState ![A, q] (test3SmoothSigma L K_ref A0_ref pe_ref x)) := by
  rw [isPhysicalState_extendState, test3SmoothSigma_def]
  have h1 : 0 ≤ 0.01 * x * (K_ref / L) :=
    mul_nonneg (mul_nonneg (by norm_num) hx.1) (div_pos hK hL).le
  have h2 : 0 ≤ 0.01 * x * (A0_ref / L) :=
    mul_nonneg (mul_nonneg (by norm_num) hx.1) (div_pos hA0 hL).le
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact ⟨hA, by linarith, by linarith⟩

/-- Strict subcriticality of the Test 3 initial left boundary state (`m = 10`, `n = -3 / 2`,
`ρ = 1050`, `L = 0.015`, `K_ref = 1000`, `A_{0,ref} = 0.00015 ^ 2 * π`, `pe_ref = 1000`,
`q_s = 4e-10`). -/
theorem test3_initial_subcritical :
    let A0_ref : ℝ := 0.00015 ^ 2 * Real.pi
    let W0 : Fin 5 → ℝ := extendState ![A0_ref, 4e-10]
      (test3SmoothSigma 0.015 1000 A0_ref 1000 0)
    IsPhysicalState W0 ∧ IsSubcritical 10 (-3 / 2) 1050 W0 := by
  intro A0_ref W0
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hA0_pos : 0 < A0_ref := by dsimp [A0_ref]; positivity
  have hp : IsPhysicalState W0 := isPhysicalState_test3 1000 4e-10
    (by norm_num) (by norm_num) hA0_pos hA0_pos ⟨le_rfl, by norm_num⟩
  have hc_sq : waveSpeed 10 (-3 / 2) 1050 W0 ^ 2 = 230 / 21 := by
    rw [waveSpeed_sq (by norm_num) (by norm_num) (by norm_num) hp]
    simp only [W0, test3SmoothSigma_def, mul_zero, zero_mul, add_zero, extendState_zero,
      extendState_two, extendState_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_self hA0_pos.ne', tubeLawDeriv_def, Real.one_rpow]; norm_num
  refine ⟨hp, ?_⟩
  rw [isSubcritical_iff, ← abs_of_pos (waveSpeed_pos (by norm_num) (by norm_num) (by norm_num) hp),
    ← sq_lt_sq, hc_sq]
  simp only [W0, extendState_zero, extendState_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    div_pow]
  rw [div_lt_iff₀ (sq_pos_of_pos hA0_pos)]
  nlinarith [show (7e-8 : ℝ) < A0_ref by dsimp [A0_ref]; nlinarith]

/-- Smooth arterial parameter profile `σ(x) = ![K(x), A₀(x), p_e(x)]` for Single-Vessel Test 6
(accuracy benchmark). -/
noncomputable def test6Sigma (x : ℝ) : Fin 3 → ℝ :=
  ![58725 + 100 * Real.exp (-10 * (x - 2.5) ^ 2),
    5e-4 + 1e-4 * Real.exp (-10 * (x - 2.5) ^ 2),
    10000 + 100 * Real.exp (-10 * (x - 2.5) ^ 2)]
theorem test6Sigma_def (x : ℝ) :
    test6Sigma x = ![58725 + 100 * Real.exp (-10 * (x - 2.5) ^ 2),
      5e-4 + 1e-4 * Real.exp (-10 * (x - 2.5) ^ 2),
      10000 + 100 * Real.exp (-10 * (x - 2.5) ^ 2)] := rfl

/-- Exact analytical zero-flow stationary cross-sectional area profile `A*(x)` for Test 6
(`m = 1 / 2`, `n = 0`) with left boundary value `A*(0) = A_l`. -/
noncomputable def test6ExactArea (A_l x : ℝ) : ℝ :=
  let Γ₀ := totalEnergy (1 / 2) 0 1050 (extendState ![A_l, 0] (test6Sigma 0))
  test6Sigma x 1 * (((Γ₀ - test6Sigma x 2) / test6Sigma x 0) + 1) ^ 2
theorem test6ExactArea_def (A_l x : ℝ) :
    test6ExactArea A_l x =
      let Γ₀ := totalEnergy (1 / 2) 0 1050 (extendState ![A_l, 0] (test6Sigma 0))
      test6Sigma x 1 * (((Γ₀ - test6Sigma x 2) / test6Sigma x 0) + 1) ^ 2 := rfl

private lemma hasDerivAt_test6Exp (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-10 * (s - 2.5) ^ 2))
      ((-20 * (x - 2.5)) * Real.exp (-10 * (x - 2.5) ^ 2)) x := by
  have hinner : HasDerivAt (fun s : ℝ ↦ -10 * (s - 2.5) ^ 2) (-20 * (x - 2.5)) x :=
    ((((hasDerivAt_id x).sub_const (2.5 : ℝ)).pow 2).const_mul (-10 : ℝ)).congr_deriv
      (by dsimp; ring)
  simpa [mul_comm] using hinner.exp

private lemma hasDerivAt_test6Sigma (x : ℝ) :
    HasDerivAt test6Sigma
      ![100 * ((-20 * (x - 2.5)) * Real.exp (-10 * (x - 2.5) ^ 2)),
        1e-4 * ((-20 * (x - 2.5)) * Real.exp (-10 * (x - 2.5) ^ 2)),
        100 * ((-20 * (x - 2.5)) * Real.exp (-10 * (x - 2.5) ^ 2))] x := by
  rw [hasDerivAt_pi]; intro j; fin_cases j
  · simpa [test6Sigma_def, mul_assoc] using ((hasDerivAt_test6Exp x).const_mul 100).const_add 58725
  · simpa [test6Sigma_def, mul_assoc] using ((hasDerivAt_test6Exp x).const_mul 1e-4).const_add 5e-4
  · simpa [test6Sigma_def, mul_assoc] using ((hasDerivAt_test6Exp x).const_mul 100).const_add 10000

private lemma test6Sigma_bounds (x : ℝ) :
    0 < test6Sigma x 0 ∧ 58725 ≤ test6Sigma x 0 ∧ 0 < test6Sigma x 1 ∧
      10000 ≤ test6Sigma x 2 ∧ test6Sigma x 2 ≤ 10100 := by
  have hexp_pos : 0 < Real.exp (-10 * (x - 2.5) ^ 2) := Real.exp_pos _
  have hexp_le : Real.exp (-10 * (x - 2.5) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 2.5)])
  simp only [test6Sigma_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by linarith, by linarith, by positivity, by linarith, by linarith⟩

/-- **Test 6 Exact Smooth Stationary Solution Verification**: for any left initial area
`A_l ≥ test6Sigma 0 1` (including both `A_l = 2.0456 * 5e-4` and `A_l = 2.0456 * test6Sigma 0 1`),
`U*(x) = ![test6ExactArea A_l x, 0]` is `C^∞` on `ℝ`, satisfies `A*(0) = A_l`, is physically
admissible and strictly subcritical everywhere, conserves `totalEnergy`, and solves the exact
stationary blood-flow balance law with Poiseuille friction (`γ = 8`, `μ = 0.0045`) and `g = 0`. -/
theorem test6_exact_stationary_solution {A_l : ℝ} (hAl : test6Sigma 0 1 ≤ A_l) :
    let U : ℝ → Fin 2 → ℝ := fun x ↦ ![test6ExactArea A_l x, 0]
    test6ExactArea A_l 0 = A_l ∧
      ContDiff ℝ ⊤ (test6ExactArea A_l) ∧
      (∀ x : ℝ, IsPhysicalState (extendState (U x) (test6Sigma x)) ∧
        IsSubcritical (1 / 2) 0 1050 (extendState (U x) (test6Sigma x)) ∧
        totalEnergy (1 / 2) 0 1050 (extendState (U x) (test6Sigma x)) =
          totalEnergy (1 / 2) 0 1050 (extendState ![A_l, 0] (test6Sigma 0)) ∧
        deriv (fun s ↦ bloodFlowFlux (1 / 2) 0 1050 (extendState (U s) (test6Sigma s))) x +
          nonconsMatrix (1 / 2) 0 1050 (extendState (U x) (test6Sigma x)) *ᵥ
            deriv test6Sigma x =
          bloodFlowSource 1050 8 0.0045 0 (extendState (U x) (test6Sigma x))) := by
  intro U
  set Γ₀ := totalEnergy (1 / 2) 0 1050 (extendState ![A_l, 0] (test6Sigma 0))
  obtain ⟨hK0_pos, hK0_ge, hA00_pos, hpe0_ge, _⟩ := test6Sigma_bounds 0
  have hAl_pos : 0 < A_l := lt_of_lt_of_le hA00_pos hAl
  have hratio0_ge : 1 ≤ (A_l / test6Sigma 0 1) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow ((one_le_div hA00_pos).mpr hAl) (by norm_num)
  have hΓ₀_eq : Γ₀ = test6Sigma 0 0 * ((A_l / test6Sigma 0 1) ^ (1 / 2 : ℝ) - 1) +
      test6Sigma 0 2 := by simp [Γ₀, totalEnergy_def, tubeLaw_def]
  have hΓ₀_ge : 10000 ≤ Γ₀ := by rw [hΓ₀_eq]; nlinarith
  have hbase_pos : ∀ x : ℝ, 0 < ((Γ₀ - test6Sigma x 2) / test6Sigma x 0) + 1 := fun x ↦ by
    obtain ⟨hKx, hKx_ge, _, _, hpex_le⟩ := test6Sigma_bounds x
    have hdiv : -1 < (Γ₀ - test6Sigma x 2) / test6Sigma x 0 := by rw [lt_div_iff₀ hKx]; linarith
    linarith
  have hinit : test6ExactArea A_l 0 = A_l := by
    rw [test6ExactArea_def]
    change test6Sigma 0 1 * (((Γ₀ - test6Sigma 0 2) / test6Sigma 0 0) + 1) ^ 2 = A_l
    have h1 : ((Γ₀ - test6Sigma 0 2) / test6Sigma 0 0) + 1 =
        (A_l / test6Sigma 0 1) ^ (1 / 2 : ℝ) := by rw [hΓ₀_eq]; field_simp [hK0_pos.ne']; ring
    have hsq : ((A_l / test6Sigma 0 1) ^ (1 / 2 : ℝ)) ^ 2 = A_l / test6Sigma 0 1 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_pos hAl_pos hA00_pos).le]; norm_num
    rw [h1, hsq, mul_div_cancel₀ _ hA00_pos.ne']
  have hK_cd : ContDiff ℝ ⊤ (fun x : ℝ ↦ test6Sigma x 0) := by
    change ContDiff ℝ ⊤ (fun x : ℝ ↦ 58725 + 100 * Real.exp (-10 * (x - 2.5) ^ 2)); fun_prop
  have hA0_cd : ContDiff ℝ ⊤ (fun x : ℝ ↦ test6Sigma x 1) := by
    change ContDiff ℝ ⊤ (fun x : ℝ ↦ 5e-4 + 1e-4 * Real.exp (-10 * (x - 2.5) ^ 2)); fun_prop
  have hpe_cd : ContDiff ℝ ⊤ (fun x : ℝ ↦ test6Sigma x 2) := by
    change ContDiff ℝ ⊤ (fun x : ℝ ↦ 10000 + 100 * Real.exp (-10 * (x - 2.5) ^ 2)); fun_prop
  have hA_cd : ContDiff ℝ ⊤ (test6ExactArea A_l) := by
    change ContDiff ℝ ⊤ (fun x : ℝ ↦
      test6Sigma x 1 * (((Γ₀ - test6Sigma x 2) / test6Sigma x 0) + 1) ^ 2)
    exact hA0_cd.mul (((contDiff_const.sub hpe_cd).div hK_cd
      (fun x ↦ (test6Sigma_bounds x).1.ne')).add contDiff_const |>.pow 2)
  have hEnergy : ∀ x : ℝ,
      totalEnergy (1 / 2) 0 1050 (extendState (U x) (test6Sigma x)) = Γ₀ := fun x ↦ by
    obtain ⟨hKx, _, hA0x, _, _⟩ := test6Sigma_bounds x
    have hdiv_eq : test6ExactArea A_l x / test6Sigma x 1 =
        (((Γ₀ - test6Sigma x 2) / test6Sigma x 0) + 1) ^ 2 := by
      rw [test6ExactArea_def]; exact mul_div_cancel_left₀ _ hA0x.ne'
    have hrpow : (test6ExactArea A_l x / test6Sigma x 1) ^ (1 / 2 : ℝ) =
        ((Γ₀ - test6Sigma x 2) / test6Sigma x 0) + 1 := by
      rw [hdiv_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (hbase_pos x).le]
    simp only [U, totalEnergy_def, tubeLaw_def, extendState_zero, extendState_one,
      extendState_two, extendState_three, extendState_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add, Real.rpow_zero, hrpow]
    field_simp [hKx.ne']; ring
  refine ⟨hinit, hA_cd, fun x ↦ ?_⟩
  obtain ⟨hKx, _, hA0x, _, _⟩ := test6Sigma_bounds x
  have hAx : 0 < test6ExactArea A_l x := by
    rw [test6ExactArea_def]; exact mul_pos hA0x (sq_pos_of_pos (hbase_pos x))
  have hphys : IsPhysicalState (extendState (U x) (test6Sigma x)) :=
    (isPhysicalState_extendState _ _).mpr ⟨hAx, hKx, hA0x⟩
  have hsub : IsSubcritical (1 / 2) 0 1050 (extendState (U x) (test6Sigma x)) := by
    rw [isSubcritical_iff]
    simpa [U] using waveSpeed_pos (m := 1 / 2) (n := 0) (ρ := 1050)
      (by norm_num) (by norm_num) (by norm_num) hphys
  have hAx_deriv : HasDerivAt (test6ExactArea A_l) (deriv (test6ExactArea A_l) x) x :=
    (hA_cd.differentiable (by simp)).differentiableAt.hasDerivAt
  have hUx_deriv : HasDerivAt U ![deriv (test6ExactArea A_l) x, 0] x := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hAx_deriv
    · exact hasDerivAt_const x 0
  have hσx_deriv : HasDerivAt test6Sigma (deriv test6Sigma x) x := by
    rw [(hasDerivAt_test6Sigma x).deriv]; exact hasDerivAt_test6Sigma x
  have hΓ_deriv := hasDerivAt_totalEnergy_stationary (m := 1 / 2) (n := 0) (ρ := 1050) (q₀ := 0)
    hAx_deriv hσx_deriv hAx hA0x
  have hΓ_const : HasDerivAt
      (fun s ↦ totalEnergy (1 / 2) 0 1050 (extendState ![test6ExactArea A_l s, 0] (test6Sigma s)))
      0 x := by rw [funext hEnergy]; exact hasDerivAt_const x Γ₀
  have hnum0 := (div_eq_zero_iff.mp (hΓ_deriv.unique hΓ_const)).resolve_right hAx.ne'
  have hden_pos : 0 < -1050 * (0 / test6ExactArea A_l x) ^ 2 +
      test6Sigma x 0 * (test6ExactArea A_l x / test6Sigma x 1) *
        tubeLawDeriv (1 / 2) 0 (test6ExactArea A_l x / test6Sigma x 1) := by
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    exact mul_pos (mul_pos hKx (div_pos hAx hA0x))
      (tubeLawDeriv_pos (by norm_num) (by norm_num) (div_pos hAx hA0x))
  have hslope : deriv (test6ExactArea A_l) x =
      stationarySlopeG (1 / 2) 0 1050 8 0.0045 test6Sigma (deriv test6Sigma) (fun _ ↦ 0)
        0 x (test6ExactArea A_l x) := by
    rw [stationarySlopeG_def, eq_div_iff hden_pos.ne']
    simp only [zero_div, mul_zero, add_zero] at hnum0 ⊢; linarith
  exact ⟨hphys, hsub, hEnergy x, (stationary_solutions_iff_scalar_ode (m := 1 / 2) (n := 0)
    (ρ := 1050) (γ := 8) (μ := 0.0045) (g := fun _ ↦ 0) (σ' := deriv test6Sigma)
    (by norm_num) (by norm_num) (by norm_num) hUx_deriv hσx_deriv hphys hsub.not_isCritical).mpr
    ⟨rfl, hslope⟩⟩

/-- Right-hand side `-(γ * π * μ / (ρ * A_b)) * q + g_ref * A_b` of the Test 7 boundary discharge
ODE `q_t = -(γ π μ / ρ) (q / A_b) + g_ref A_b`. -/
noncomputable def test7BoundaryFlowRHS (ρ γ μ g_ref A_b q : ℝ) : ℝ :=
  -(γ * Real.pi * μ / ρ) * (q / A_b) + g_ref * A_b
theorem test7BoundaryFlowRHS_def (ρ γ μ g_ref A_b q : ℝ) :
    test7BoundaryFlowRHS ρ γ μ g_ref A_b q =
      -(γ * Real.pi * μ / ρ) * (q / A_b) + g_ref * A_b := rfl

/-- Exact analytical solution `q(t)` of the Test 7 boundary ODE with initial discharge `q(0) = q₀`
and asymptotic equilibrium `q_∞ = ρ * g_ref * A_b ^ 2 / (γ * π * μ)`. -/
noncomputable def test7BoundaryFlowExact (ρ γ μ g_ref A_b q₀ t : ℝ) : ℝ :=
  let q_inf := ρ * g_ref * A_b ^ 2 / (γ * Real.pi * μ)
  let rate := γ * Real.pi * μ / (ρ * A_b)
  q_inf + (q₀ - q_inf) * Real.exp (-rate * t)
theorem test7BoundaryFlowExact_def (ρ γ μ g_ref A_b q₀ t : ℝ) :
    test7BoundaryFlowExact ρ γ μ g_ref A_b q₀ t =
      let q_inf := ρ * g_ref * A_b ^ 2 / (γ * Real.pi * μ)
      let rate := γ * Real.pi * μ / (ρ * A_b)
      q_inf + (q₀ - q_inf) * Real.exp (-rate * t) := rfl

@[simp, grind =] theorem test7BoundaryFlowExact_zero (ρ γ μ g_ref A_b q₀ : ℝ) :
    test7BoundaryFlowExact ρ γ μ g_ref A_b q₀ 0 = q₀ := by simp [test7BoundaryFlowExact_def]

/-- Exact time derivative of `test7BoundaryFlowExact` solving `q'(t) = test7BoundaryFlowRHS`. -/
theorem hasDerivAt_test7BoundaryFlowExact {ρ γ μ A_b : ℝ} (g_ref q₀ t : ℝ)
    (hρ : 0 < ρ) (hγ : 0 < γ) (hμ : 0 < μ) (hAb : 0 < A_b) :
    HasDerivAt (test7BoundaryFlowExact ρ γ μ g_ref A_b q₀)
      (test7BoundaryFlowRHS ρ γ μ g_ref A_b
        (test7BoundaryFlowExact ρ γ μ g_ref A_b q₀ t)) t := by
  set q_inf := ρ * g_ref * A_b ^ 2 / (γ * Real.pi * μ)
  set rate := γ * Real.pi * μ / (ρ * A_b)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd_inner : HasDerivAt (fun s : ℝ ↦ -rate * s) (-rate) t := by
    simpa using (hasDerivAt_id t).const_mul (-rate)
  refine ((hd_inner.exp.const_mul (q₀ - q_inf)).const_add q_inf).congr_deriv ?_
  rw [test7BoundaryFlowRHS_def, test7BoundaryFlowExact_def]; dsimp only [q_inf, rate]
  field_simp [hρ.ne', hγ.ne', hμ.ne', hAb.ne', hpi.ne']; ring

/-- Global uniqueness of the Test 7 boundary discharge ODE solution on `ℝ`. -/
theorem eq_test7BoundaryFlowExact_of_hasDerivAt {ρ γ μ A_b : ℝ} (g_ref q₀ : ℝ)
    (hρ : 0 < ρ) (hγ : 0 < γ) (hμ : 0 < μ) (hAb : 0 < A_b)
    {q : ℝ → ℝ} (hq0 : q 0 = q₀)
    (hq : ∀ t : ℝ, HasDerivAt q (test7BoundaryFlowRHS ρ γ μ g_ref A_b (q t)) t) :
    ∀ t : ℝ, q t = test7BoundaryFlowExact ρ γ μ g_ref A_b q₀ t := by
  set rate := γ * Real.pi * μ / (ρ * A_b)
  let d : ℝ → ℝ := fun s ↦
    (q s - test7BoundaryFlowExact ρ γ μ g_ref A_b q₀ s) * Real.exp (rate * s)
  have hd : ∀ s : ℝ, HasDerivAt d 0 s := fun s ↦ by
    have hsub := (hq s).fun_sub (hasDerivAt_test7BoundaryFlowExact g_ref q₀ s hρ hγ hμ hAb)
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (rate * τ)) (rate * Real.exp (rate * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul rate).exp
    refine (hsub.fun_mul hexp).congr_deriv ?_
    simp only [test7BoundaryFlowRHS_def, rate]; field_simp [hρ.ne', hAb.ne']; ring
  intro t
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  rw [show d 0 = 0 by simp [d, hq0]] at hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_right (Real.exp_pos _).ne')

/-- Exponential convergence of `test7BoundaryFlowExact` as `t → +∞` to the Poiseuille–gravity
equilibrium discharge `ρ * g_ref * A_b ^ 2 / (γ * π * μ)` for positive physical parameters. -/
theorem tendsto_test7BoundaryFlowExact_atTop {ρ γ μ A_b : ℝ} (g_ref q₀ : ℝ)
    (hρ : 0 < ρ) (hγ : 0 < γ) (hμ : 0 < μ) (hAb : 0 < A_b) :
    Tendsto (test7BoundaryFlowExact ρ γ μ g_ref A_b q₀) atTop
      (nhds (ρ * g_ref * A_b ^ 2 / (γ * Real.pi * μ))) := by
  set q_inf := ρ * g_ref * A_b ^ 2 / (γ * Real.pi * μ)
  set rate := γ * Real.pi * μ / (ρ * A_b)
  have hrate_pos : 0 < rate := div_pos (mul_pos (mul_pos hγ Real.pi_pos) hμ) (mul_pos hρ hAb)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-rate * t)) atTop (nhds 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ rate * t) atTop atTop :=
      Tendsto.const_mul_atTop hrate_pos Filter.tendsto_id
    have hlin : Tendsto (fun t : ℝ ↦ -rate * t) atTop atBot := by
      simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp hmul
    exact Real.tendsto_exp_atBot.comp hlin
  have hsum : Tendsto (fun t : ℝ ↦ q_inf + (q₀ - q_inf) * Real.exp (-rate * t)) atTop
      (nhds (q_inf + (q₀ - q_inf) * 0)) :=
    (hexp.const_mul (q₀ - q_inf)).const_add q_inf
  rw [mul_zero, add_zero] at hsum
  have hfun : test7BoundaryFlowExact ρ γ μ g_ref A_b q₀ =
      fun t : ℝ ↦ q_inf + (q₀ - q_inf) * Real.exp (-rate * t) :=
    funext fun t ↦ test7BoundaryFlowExact_def ρ γ μ g_ref A_b q₀ t
  rwa [hfun]

/-- Arithmetic mesh average `(∑ i ∈ cells, f i) / cells.card` (`0` if empty) from Remark 2. -/
noncomputable def meshMeanOn {ι : Type*} (cells : Finset ι) (f : ι → ℝ) : ℝ :=
  if cells.Nonempty then (∑ i ∈ cells, f i) / (cells.card : ℝ) else 0
theorem meshMeanOn_def {ι : Type*} (cells : Finset ι) (f : ι → ℝ) :
    meshMeanOn cells f = if cells.Nonempty then (∑ i ∈ cells, f i) / (cells.card : ℝ) else 0 := rfl

/-- Strict positivity of `meshMeanOn` on any nonempty cell set where `f` is pointwise positive. -/
theorem meshMeanOn_pos {ι : Type*} {cells : Finset ι} {f : ι → ℝ}
    (hne : cells.Nonempty) (hf : ∀ i ∈ cells, 0 < f i) : 0 < meshMeanOn cells f := by
  simp only [meshMeanOn_def, hne, ↓reduceIte]
  exact div_pos (Finset.sum_pos hf hne) (Nat.cast_pos.mpr hne.card_pos)

/-- Constant reproduction of `meshMeanOn` on any nonempty cell set. -/
@[simp] theorem meshMeanOn_const {ι : Type*} {cells : Finset ι} (hne : cells.Nonempty) (c : ℝ) :
    meshMeanOn cells (fun _ ↦ c) = c := by
  have hcard : (cells.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  simp [meshMeanOn_def, hne, mul_div_cancel_left₀ c hcard]

/-- Characteristic advective time scale `T̄ = L̄ / Ū` from Remark 2. -/
noncomputable def characteristicTimeScale (Lbar Ubar : ℝ) : ℝ := Lbar / Ubar
theorem characteristicTimeScale_def (Lbar Ubar : ℝ) :
    characteristicTimeScale Lbar Ubar = Lbar / Ubar := rfl

/-- Strict positivity of `characteristicTimeScale Lbar Ubar` for `Lbar > 0` and `Ubar > 0`. -/
theorem characteristicTimeScale_pos {Lbar Ubar : ℝ} (hL : 0 < Lbar) (hU : 0 < Ubar) :
    0 < characteristicTimeScale Lbar Ubar := div_pos hL hU

/-- Dimensionless uniform mesh width `Δx̄ = Δx / L̄` from Remark 2. -/
noncomputable def characteristicMeshWidth (dx Lbar : ℝ) : ℝ := dx / Lbar
theorem characteristicMeshWidth_def (dx Lbar : ℝ) :
    characteristicMeshWidth dx Lbar = dx / Lbar := rfl

/-- Strict positivity of `characteristicMeshWidth dx Lbar` for `dx > 0` and `Lbar > 0`. -/
theorem characteristicMeshWidth_pos {dx Lbar : ℝ} (hdx : 0 < dx) (hL : 0 < Lbar) :
    0 < characteristicMeshWidth dx Lbar := div_pos hdx hL

/-- Positivity of all Remark 2 mesh-averaged characteristic scales (`L̄, T̄, Ā, Ū, K̄, ḡ`) and
`L̄ / T̄ = Ū` for `x₀ < x_f`, positive `A₀, K, g`, and some nonzero discharge `q₀ i ≠ 0`. -/
theorem remark2_characteristicScales_pos {ι : Type*} {x0 xf : ℝ} {cells : Finset ι}
    {q0 K A₀ g : ι → ℝ} (hx : x0 < xf) (hA₀ : ∀ i ∈ cells, 0 < A₀ i)
    (hK : ∀ i ∈ cells, 0 < K i) (hg : ∀ i ∈ cells, 0 < g i) (hq0 : ∃ i ∈ cells, q0 i ≠ 0) :
    let Lbar := xf - x0; let Abar := meshMeanOn cells A₀
    let Ubar := meshMeanOn cells (fun i ↦ |q0 i / A₀ i|)
    let Kbar := meshMeanOn cells K; let gbar := meshMeanOn cells g
    let Tbar := characteristicTimeScale Lbar Ubar
    0 < Lbar ∧ 0 < Tbar ∧ 0 < Abar ∧ 0 < Ubar ∧ 0 < Kbar ∧ 0 < gbar ∧ Lbar / Tbar = Ubar := by
  intro Lbar Abar Ubar Kbar gbar Tbar; obtain ⟨i₀, hi₀, hq0_i₀⟩ := hq0
  have hne : cells.Nonempty := ⟨i₀, hi₀⟩; have hL : 0 < Lbar := sub_pos.mpr hx
  have hU : 0 < Ubar := by
    simp only [Ubar, meshMeanOn_def, hne, ↓reduceIte]
    exact div_pos (Finset.sum_pos' (fun _ _ ↦ abs_nonneg _)
      ⟨i₀, hi₀, abs_pos.mpr (div_ne_zero hq0_i₀ (hA₀ i₀ hi₀).ne')⟩) (Nat.cast_pos.mpr hne.card_pos)
  refine ⟨hL, characteristicTimeScale_pos hL hU, meshMeanOn_pos hne hA₀, hU,
    meshMeanOn_pos hne hK, meshMeanOn_pos hne hg, ?_⟩
  dsimp only [Tbar]; rw [characteristicTimeScale_def, div_div_cancel₀ hL.ne']

/-- Gaussian area perturbation `10⁻¹⁰ * exp(-2000000 * (x - 0.0075) ^ 2)` in Test 4. -/
noncomputable def test4AreaPerturbation (x : ℝ) : ℝ :=
  1e-10 * Real.exp (-2000000 * (x - 0.0075) ^ 2)
theorem test4AreaPerturbation_def (x : ℝ) :
    test4AreaPerturbation x = 1e-10 * Real.exp (-2000000 * (x - 0.0075) ^ 2) := rfl

/-- Perturbation state vector `δ(x) = ![test4AreaPerturbation x, 0, 0, 0, 0]` in Test 4. -/
noncomputable def test4PerturbationVec (x : ℝ) : Fin 5 → ℝ := ![test4AreaPerturbation x, 0, 0, 0, 0]
theorem test4PerturbationVec_def (x : ℝ) :
    test4PerturbationVec x = ![test4AreaPerturbation x, 0, 0, 0, 0] := rfl
@[simp, grind =] theorem test4PerturbationVec_zero (x : ℝ) :
    test4PerturbationVec x 0 = test4AreaPerturbation x := rfl
@[simp, grind =] theorem test4PerturbationVec_one (x : ℝ) : test4PerturbationVec x 1 = 0 := rfl
@[simp, grind =] theorem test4PerturbationVec_two (x : ℝ) : test4PerturbationVec x 2 = 0 := rfl
@[simp, grind =] theorem test4PerturbationVec_three (x : ℝ) : test4PerturbationVec x 3 = 0 := rfl
@[simp, grind =] theorem test4PerturbationVec_four (x : ℝ) : test4PerturbationVec x 4 = 0 := rfl

/-- Positivity, `10⁻¹⁰` upper bound, and unique peak at `x = 0.0075` of `test4AreaPerturbation`. -/
theorem test4AreaPerturbation_pos_and_le (x : ℝ) :
    0 < test4AreaPerturbation x ∧ test4AreaPerturbation x ≤ 1e-10 ∧
      (test4AreaPerturbation x = 1e-10 ↔ x = 0.0075) := by
  rw [test4AreaPerturbation_def]
  have hle : Real.exp (-2000000 * (x - 0.0075) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 0.0075)])
  refine ⟨by positivity, by linarith, ?_⟩
  simp [mul_eq_left₀ (by norm_num : (1e-10 : ℝ) ≠ 0), sub_eq_zero]

/-- Smoothness (`C^∞`) of the Test 4 Gaussian area perturbation `test4AreaPerturbation`. -/
theorem contDiff_test4AreaPerturbation : ContDiff ℝ ⊤ test4AreaPerturbation := by
  rw [funext test4AreaPerturbation_def]; fun_prop

/-- Adding `test4PerturbationVec x` to any physical subcritical state `W` (`0 < m`, `-2 < n ≤ 0`,
`0 < ρ`) preserves both `IsPhysicalState` and `IsSubcritical`. -/
theorem test4_perturbed_isPhysical_and_subcritical {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hphys : IsPhysicalState W) (hsub : IsSubcritical m n ρ W) (x : ℝ) :
    IsPhysicalState (W + test4PerturbationVec x) ∧
      IsSubcritical m n ρ (W + test4PerturbationVec x) := by
  obtain ⟨hA, hK, hA₀⟩ := (isPhysicalState_iff W).mp hphys
  have hδ : 0 < test4AreaPerturbation x := (test4AreaPerturbation_pos_and_le x).1
  have hphys' : IsPhysicalState (W + test4PerturbationVec x) := by
    rw [isPhysicalState_iff]; simp only [Pi.add_apply, test4PerturbationVec_zero,
      test4PerturbationVec_two, test4PerturbationVec_three, add_zero]
    exact ⟨by linarith, hK, hA₀⟩
  refine ⟨hphys', (isSubcritical_iff_sonicArea_lt hm hn_lo hn_hi hρ hphys').mpr ?_⟩
  have hsonic := (isSubcritical_iff_sonicArea_lt hm hn_lo hn_hi hρ hphys).mp hsub
  simp only [Pi.add_apply, test4PerturbationVec_zero, test4PerturbationVec_one,
    test4PerturbationVec_two, test4PerturbationVec_three, add_zero]
  linarith

/-- Physical admissibility and strict subcriticality of Test 4's perturbed initial state
`W₀(0) + δ(0)` at `x = 0` over Test 3's initial state (`m = 10`, `n = -3 / 2`, `ρ = 1050`). -/
theorem test4_initial_subcritical_at_zero :
    let A0_ref : ℝ := 0.00015 ^ 2 * Real.pi
    let W0 : Fin 5 → ℝ := extendState ![A0_ref, 4e-10] (test3SmoothSigma 0.015 1000 A0_ref 1000 0)
    IsPhysicalState (W0 + test4PerturbationVec 0) ∧
      IsSubcritical 10 (-3 / 2) 1050 (W0 + test4PerturbationVec 0) :=
  test4_perturbed_isPhysical_and_subcritical (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) test3_initial_subcritical.1 test3_initial_subcritical.2 0

/-- Piecewise-constant Riemann-problem initial state `W₀(x)` from equation `(5.4)` and Tables 1–2
for Single-Vessel Test 7 (`K_ref = 10`, `A_{0,ref} = 1e-4`, `p_{e,ref} = 66.661`). -/
noncomputable def test7RiemannInitial (xg x : ℝ) : Fin 5 → ℝ :=
  if x < xg then ![1.5 * (1.1 * 1e-4), (1.5 * (1.1 * 1e-4)) * 1.8, 5 * 10, 1.1 * 1e-4, 66.661]
  else ![1.1 * (1.2 * 1e-4), (1.1 * (1.2 * 1e-4)) * 2.0, 50 * 10, 1.2 * 1e-4, 0.1 * 66.661]
theorem test7RiemannInitial_def (xg x : ℝ) :
    test7RiemannInitial xg x =
      if x < xg then ![1.5 * (1.1 * 1e-4), (1.5 * (1.1 * 1e-4)) * 1.8, 5 * 10, 1.1 * 1e-4, 66.661]
      else ![1.1 * (1.2 * 1e-4), (1.1 * (1.2 * 1e-4)) * 2.0, 50 * 10, 1.2 * 1e-4,
        0.1 * 66.661] := rfl

/-- For every jump location `xg` and point `x`, `test7RiemannInitial xg x` is physically admissible
and strictly subcritical (`m = 10`, `n = -3 / 2`, `ρ = 1050`), with discontinuous `stateSigma`. -/
theorem test7_initial_physical_and_subcritical (xg : ℝ) :
    (∀ x : ℝ, IsPhysicalState (test7RiemannInitial xg x) ∧
      IsSubcritical 10 (-3 / 2) 1050 (test7RiemannInitial xg x)) ∧
    (∀ xl xr : ℝ, xl < xg → xg ≤ xr →
      stateSigma (test7RiemannInitial xg xl) ≠ stateSigma (test7RiemannInitial xg xr)) := by
  have hbranch : ∀ {A0 r u K : ℝ} (pe : ℝ), 0 < A0 → 0 < r → 0 < K →
      u ^ 2 < K / 1050 * r * (10 * r ^ (9 : ℕ)) →
      IsPhysicalState ![r * A0, r * A0 * u, K, A0, pe] ∧
        IsSubcritical 10 (-3 / 2) 1050 ![r * A0, r * A0 * u, K, A0, pe] := by
    intro A0 r u K pe hA0 hr hK hbound
    have hp : IsPhysicalState ![r * A0, r * A0 * u, K, A0, pe] :=
      (isPhysicalState_iff _).mpr ⟨mul_pos hr hA0, hK, hA0⟩
    have hc_sq := waveSpeed_sq (m := 10) (n := -3 / 2) (ρ := 1050)
      (by norm_num) (by norm_num) (by norm_num) hp
    refine ⟨hp, ?_⟩
    rw [isSubcritical_iff,
      ← abs_of_pos (waveSpeed_pos (by norm_num) (by norm_num) (by norm_num) hp), ← sq_lt_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_div_cancel_right₀ r hA0.ne', mul_div_cancel_left₀ u (mul_pos hr hA0).ne',
      tubeLawDeriv_def, show (10 - 1 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hc_sq ⊢
    have hnn : 0 ≤ (K / 1050 * r) * ((3 / 2) * r ^ (-3 / 2 - 1 : ℝ)) := by positivity
    linarith
  refine ⟨fun x ↦ ?_, fun xl xr hxl hxr hσ ↦ ?_⟩
  · by_cases hx : x < xg
    · simpa only [test7RiemannInitial_def, hx, ↓reduceIte] using
        hbranch 66.661 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa only [test7RiemannInitial_def, hx, ↓reduceIte] using
        hbranch (0.1 * 66.661) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h0 := congrArg (· 0) hσ; simp only [stateSigma_zero, test7RiemannInitial_def, hxl,
      not_lt.mpr hxr, ↓reduceIte, Matrix.cons_val] at h0; norm_num at h0

end SingleVesselBenchmarks

end Papers.arxiv_2508_20638
