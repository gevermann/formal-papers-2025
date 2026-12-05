module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen E. Read, Giada Risso, Adel Djellouli,
   Katia Bertoldi, Arnaud Lazarus, "Wave-number lock-in in buckled elastic structures: an
   analogue to parametric instabilities", arXiv:2509.01805, https://arxiv.org/abs/2509.01805,
   DOI: https://doi.org/10.1103/56q8-bjw2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Biquadratic
public import PaperLib.Analysis.ODE.HillHarmonicBalance.Companion
public import PaperLib.Analysis.ODE.HillHarmonicBalance.FloquetModes
public import PaperLib.Analysis.ODE.HillHarmonicBalance.HarmonicBalance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Modulated Winkler Foundation for an Inextensible Euler–Bernoulli Beam

This module formalizes the modulated Winkler foundation model of Read, Risso, Djellouli,
Bertoldi, and Lazarus (`arXiv:2509.01805`, Section "A boundary value analogue", Appendix Section
"Modulated Winkler Foundation", and Appendix Section "Floquet theory for the Periodic Winkler
Foundation").

## Main declarations

* `WinklerBeam`, `WinklerBeam.IsPhysical`, `WinklerBeam.stiffness`, `WinklerBeam.wavelength`,
  `WinklerBeam.pCritUnmod`, `WinklerBeam.lambda0`, `WinklerBeam.pBar`, `WinklerBeam.kBar`,
  `WinklerBeam.omegaBar`, `WinklerBeam.lambdaBar`: dimensional beam/foundation parameters and
  dimensionless groups, with `pBar_eq_eight_pi_sq_mul_ratio`, `lambda0_pow_four`, and
  `lambdaBar_eq_two_pi_div_omegaBar`.
* `IsWinklerSol`, `winklerCoeff`, `IsNondimWinklerSol`,
  `isNondimWinklerSol_iff_isScalarLinearODE`, `isWinklerSol_iff_isNondimWinklerSol`:
  fourth-order dimensional and nondimensional Euler–Bernoulli Winkler buckling equations and exact
  equivalence under `x = λ₀ x̄`.
* `unmod_isWinklerSol_iff_isBiquadraticODESol`, `unmod_exists_bounded_periodic_sol_at_pCritUnmod`,
  `unmod_no_bounded_nontrivial_below_pCritUnmod`, `unmod_pCritUnmod_minimal`: unmodulated (`K₁ = 0`)
  biquadratic characteristic analysis, exact critical load `P_cr = 2 √(K₀ EI)` (`P̄_cr = 8 π²`)
  and wavelength `λ₀ = 2 π (EI / K₀)^{1/4}`, nonexistence of imaginary characteristic roots and
  periodic/sinusoidal modes below `P_cr`, and minimality.
* `winklerJ`, `continuous_winklerJ`, `periodic_winklerJ`, `trace_winklerJ_eq_zero`,
  `det_monodromy_winkler_eq_one`, `winklerJ0`, `winklerJ1`, `winklerJNeg1`, `winklerJMode`,
  `winklerJ1_eq_winklerJNeg1`, `winklerJ_eq_hillFourierEval`: 4×4 companion matrix system,
  Liouville–Floquet unit monodromy determinant, and exact Fourier mode expansion
  `J₀ + J₁ e^{i Ω̄ x̄} + J₋₁ e^{-i Ω̄ x̄}`.
* `paperWinklerBeam`, `paperWinklerBeam_quasiperiodic_regime`, `paperWinklerBeam_lockIn_regime`,
  `paperWinklerBeam_unmod_subharmonic_regime`: benchmark instantiations for
  `(K̄, λ̄) = (0.4, 0.42)`, `(0.4, 0.57)`, and the unmodulated `3`-subharmonic `(0, 1 / 3, 8 π²)`.

## Source correspondence

- Source file: `mainPRL.tex`.
- Main text "A boundary value analogue" and Appendix Section "Modulated Winkler Foundation":
  `WinklerBeam`, `IsWinklerSol`, `IsNondimWinklerSol`, `isWinklerSol_iff_isNondimWinklerSol`,
  `unmod_exists_bounded_periodic_sol_at_pCritUnmod`, `winklerJ`, `winklerJ_eq_of`.
- Appendix Subsection "Floquet theory for the Periodic Winkler Foundation": `winklerJ0`,
  `winklerJ1`, `winklerJNeg1`, `winklerJMode`, `winklerJ1_eq_winklerJNeg1`,
  `winklerJ_eq_hillFourierEval`, `paperWinklerBeam_quasiperiodic_regime`,
  `paperWinklerBeam_lockIn_regime`.

## Formalization Notes

- In Appendix Subsection "Floquet theory for the Periodic Winkler Foundation" of `mainPRL.tex`,
  the Fourier expansion of `J(x̄)` writes `-8 π² K̄` in entry `(4, 1)` (0-indexed `(3, 0)`) of `J₁`
  and `J₋₁`. Since entry `(4, 1)` of `J(x̄)` is `-16 π⁴ - 16 π⁴ K̄ cos(Ω̄ x̄)`, the exact factor
  is `-8 π⁴ K̄` (`winklerJ1`, `winklerJNeg1`, `winklerJ_eq_hillFourierEval`, and
  `source_erratum_winkler_J1_ne`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator Real

namespace Papers.arxiv_2509_01805

/-! ### 1. Beam–Foundation Carrier and Dimensionless Groups -/

/-- Parameters of an inextensible Euler–Bernoulli beam resting on a spatially modulated linear
Winkler foundation with stiffness `K(x) = K₀ + K₁ cos(Ω x)` under axial compressive load `P`. -/
@[ext]
structure WinklerBeam where
  /-- Bending modulus `EI`. -/
  EI : ℝ
  /-- Base foundation stiffness per unit length `K₀`. -/
  K0 : ℝ
  /-- Spatial modulation amplitude `K₁`. -/
  K1 : ℝ
  /-- Axial compressive load `P`. -/
  P : ℝ
  /-- Spatial modulation wavenumber `Ω`. -/
  Ω : ℝ

namespace WinklerBeam

/-- Physical positivity conditions: `0 < EI`, `0 < K₀`, and `0 < Ω`. -/
def IsPhysical (b : WinklerBeam) : Prop := 0 < b.EI ∧ 0 < b.K0 ∧ 0 < b.Ω

/-- Unfolded definition of `WinklerBeam.IsPhysical`. -/
theorem isPhysical_def (b : WinklerBeam) :
    b.IsPhysical = (0 < b.EI ∧ 0 < b.K0 ∧ 0 < b.Ω) := rfl

/-- Characterization of `WinklerBeam.IsPhysical`. -/
@[grind =] theorem isPhysical_iff (b : WinklerBeam) :
    b.IsPhysical ↔ 0 < b.EI ∧ 0 < b.K0 ∧ 0 < b.Ω := Iff.rfl

/-- Spatially modulated foundation stiffness `K(x) = K₀ + K₁ cos(Ω x)`. -/
noncomputable def stiffness (b : WinklerBeam) (x : ℝ) : ℝ :=
  b.K0 + b.K1 * Real.cos (b.Ω * x)

/-- Unfolded formula for `WinklerBeam.stiffness`. -/
theorem stiffness_def (b : WinklerBeam) :
    b.stiffness = fun x ↦ b.K0 + b.K1 * Real.cos (b.Ω * x) := rfl

/-- Pointwise evaluation formula for `WinklerBeam.stiffness`. -/
@[simp, grind =] theorem stiffness_apply (b : WinklerBeam) (x : ℝ) :
    b.stiffness x = b.K0 + b.K1 * Real.cos (b.Ω * x) := rfl

/-- Continuity of `b.stiffness`. -/
theorem continuous_stiffness (b : WinklerBeam) : Continuous b.stiffness := by
  unfold stiffness; fun_prop

/-- Modulation wavelength `λ = 2 π / Ω`. -/
noncomputable def wavelength (b : WinklerBeam) : ℝ := 2 * Real.pi / b.Ω

/-- Unfolded formula for `WinklerBeam.wavelength`. -/
theorem wavelength_def (b : WinklerBeam) : b.wavelength = 2 * Real.pi / b.Ω := rfl

/-- Positivity of `b.wavelength` when `0 < b.Ω`. -/
theorem wavelength_pos {b : WinklerBeam} (hΩ : 0 < b.Ω) : 0 < b.wavelength :=
  div_pos Real.two_pi_pos hΩ

/-- Nonvanishing of `b.wavelength` when `b.Ω ≠ 0`. -/
theorem wavelength_ne_zero {b : WinklerBeam} (hΩ : b.Ω ≠ 0) : b.wavelength ≠ 0 :=
  div_ne_zero Real.two_pi_pos.ne' hΩ

/-- Periodicity of `b.stiffness` with period `b.wavelength` when `b.Ω ≠ 0`. -/
theorem periodic_stiffness {b : WinklerBeam} (hΩ : b.Ω ≠ 0) :
    Function.Periodic b.stiffness b.wavelength := fun x ↦ by
  simp only [stiffness_apply, wavelength_def]
  rw [mul_add, mul_div_cancel₀ _ hΩ, Real.cos_add_two_pi]

/-- Unmodulated critical buckling load `P_cr = 2 √(K₀ EI)`. -/
noncomputable def pCritUnmod (b : WinklerBeam) : ℝ := 2 * Real.sqrt (b.K0 * b.EI)

/-- Unfolded formula for `WinklerBeam.pCritUnmod`. -/
theorem pCritUnmod_def (b : WinklerBeam) :
    b.pCritUnmod = 2 * Real.sqrt (b.K0 * b.EI) := rfl

/-- Positivity of `b.pCritUnmod` when `0 < b.EI` and `0 < b.K0`. -/
theorem pCritUnmod_pos {b : WinklerBeam} (hEI : 0 < b.EI) (hK0 : 0 < b.K0) :
    0 < b.pCritUnmod := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK0 hEI))

/-- Exact square of `b.pCritUnmod` when `0 ≤ b.K0 * b.EI`. -/
theorem pCritUnmod_sq {b : WinklerBeam} (h : 0 ≤ b.K0 * b.EI) :
    b.pCritUnmod ^ 2 = 4 * b.K0 * b.EI := by rw [pCritUnmod_def, mul_pow, Real.sq_sqrt h]; ring

/-- Unmodulated critical buckling wavelength `λ₀ = 2 π (EI / K₀)^{1/4}`. -/
noncomputable def lambda0 (b : WinklerBeam) : ℝ := 2 * Real.pi * (b.EI / b.K0) ^ (1 / 4 : ℝ)

/-- Unfolded formula for `WinklerBeam.lambda0`. -/
theorem lambda0_def (b : WinklerBeam) :
    b.lambda0 = 2 * Real.pi * (b.EI / b.K0) ^ (1 / 4 : ℝ) := rfl

/-- Positivity of `b.lambda0` when `0 < b.EI` and `0 < b.K0`. -/
theorem lambda0_pos {b : WinklerBeam} (hEI : 0 < b.EI) (hK0 : 0 < b.K0) : 0 < b.lambda0 :=
  mul_pos Real.two_pi_pos (Real.rpow_pos_of_pos (div_pos hEI hK0) _)

/-- Nonvanishing of `b.lambda0` when `0 < b.EI` and `0 < b.K0`. -/
theorem lambda0_ne_zero {b : WinklerBeam} (hEI : 0 < b.EI) (hK0 : 0 < b.K0) : b.lambda0 ≠ 0 :=
  (lambda0_pos hEI hK0).ne'

/-- Exact fourth power `λ₀⁴ = (2 π)⁴ (EI / K₀)` for `0 < EI` and `0 < K₀`. -/
theorem lambda0_pow_four {b : WinklerBeam} (hEI : 0 < b.EI) (hK0 : 0 < b.K0) :
    b.lambda0 ^ 4 = (2 * Real.pi) ^ 4 * (b.EI / b.K0) := by
  have hr : 0 ≤ b.EI / b.K0 := (div_pos hEI hK0).le
  rw [lambda0_def, mul_pow, ← Real.rpow_natCast ((b.EI / b.K0) ^ (1 / 4 : ℝ)) 4,
    ← Real.rpow_mul hr]
  norm_num

/-- Exact square `λ₀² = 4 π² √(EI / K₀)` for `0 < EI` and `0 < K₀`. -/
theorem lambda0_sq {b : WinklerBeam} (hEI : 0 < b.EI) (hK0 : 0 < b.K0) :
    b.lambda0 ^ 2 = (2 * Real.pi) ^ 2 * Real.sqrt (b.EI / b.K0) := by
  have hr : 0 ≤ b.EI / b.K0 := (div_pos hEI hK0).le
  rw [lambda0_def, mul_pow, ← Real.rpow_natCast ((b.EI / b.K0) ^ (1 / 4 : ℝ)) 2,
    ← Real.rpow_mul hr, Real.sqrt_eq_rpow]
  norm_num

/-- Dimensionless axial load `P̄ = 4 π² P / √(K₀ EI)`. -/
noncomputable def pBar (b : WinklerBeam) : ℝ := 4 * Real.pi ^ 2 * b.P / Real.sqrt (b.K0 * b.EI)

/-- Unfolded formula for `WinklerBeam.pBar`. -/
theorem pBar_def (b : WinklerBeam) :
    b.pBar = 4 * Real.pi ^ 2 * b.P / Real.sqrt (b.K0 * b.EI) := rfl

/-- Equivalence `P̄ = 8 π² (P / P_cr)` when `0 < K₀ EI`. -/
theorem pBar_eq_eight_pi_sq_mul_ratio {b : WinklerBeam} (hKE : 0 < b.K0 * b.EI) :
    b.pBar = 8 * Real.pi ^ 2 * (b.P / b.pCritUnmod) := by
  have hs : Real.sqrt (b.K0 * b.EI) ≠ 0 := (Real.sqrt_pos.mpr hKE).ne'
  rw [pBar_def, pCritUnmod_def]; field_simp [hs]; ring

/-- Characterization `P̄ = 8 π² ↔ P = P_cr` when `0 < K₀ EI`. -/
theorem pBar_eq_eight_pi_sq_iff {b : WinklerBeam} (hKE : 0 < b.K0 * b.EI) :
    b.pBar = 8 * Real.pi ^ 2 ↔ b.P = b.pCritUnmod := by
  have hs : Real.sqrt (b.K0 * b.EI) ≠ 0 := (Real.sqrt_pos.mpr hKE).ne'
  rw [pBar_def, pCritUnmod_def]
  constructor
  · intro h
    have h1 := congrArg (· * Real.sqrt (b.K0 * b.EI)) h
    rw [div_mul_cancel₀ _ hs] at h1
    nlinarith [sq_pos_of_ne_zero Real.pi_ne_zero]
  · intro h; rw [h]; field_simp [hs]; ring

/-- Dimensionless modulation amplitude `K̄ = K₁ / K₀`. -/
noncomputable def kBar (b : WinklerBeam) : ℝ := b.K1 / b.K0

/-- Unfolded formula for `WinklerBeam.kBar`. -/
theorem kBar_def (b : WinklerBeam) : b.kBar = b.K1 / b.K0 := rfl

/-- Dimensionless modulation frequency `Ω̄ = Ω λ₀`. -/
noncomputable def omegaBar (b : WinklerBeam) : ℝ := b.Ω * b.lambda0

/-- Unfolded formula for `WinklerBeam.omegaBar`. -/
theorem omegaBar_def (b : WinklerBeam) : b.omegaBar = b.Ω * b.lambda0 := rfl

/-- Positivity of `b.omegaBar` under `b.IsPhysical`. -/
theorem omegaBar_pos {b : WinklerBeam} (hb : b.IsPhysical) : 0 < b.omegaBar :=
  mul_pos hb.2.2 (lambda0_pos hb.1 hb.2.1)

/-- Nonvanishing of `b.omegaBar` under `b.IsPhysical`. -/
theorem omegaBar_ne_zero {b : WinklerBeam} (hb : b.IsPhysical) : b.omegaBar ≠ 0 :=
  (omegaBar_pos hb).ne'

/-- Dimensionless modulation wavelength `λ̄ = λ / λ₀`. -/
noncomputable def lambdaBar (b : WinklerBeam) : ℝ := b.wavelength / b.lambda0

/-- Unfolded formula for `WinklerBeam.lambdaBar`. -/
theorem lambdaBar_def (b : WinklerBeam) : b.lambdaBar = b.wavelength / b.lambda0 := rfl

/-- Positivity of `b.lambdaBar` under `b.IsPhysical`. -/
theorem lambdaBar_pos {b : WinklerBeam} (hb : b.IsPhysical) : 0 < b.lambdaBar :=
  div_pos (wavelength_pos hb.2.2) (lambda0_pos hb.1 hb.2.1)

/-- Exact identity `λ̄ = 2 π / Ω̄` when `Ω ≠ 0` and `λ₀ ≠ 0`. -/
theorem lambdaBar_eq_two_pi_div_omegaBar {b : WinklerBeam}
    (hΩ : b.Ω ≠ 0) (hl0 : b.lambda0 ≠ 0) : b.lambdaBar = 2 * Real.pi / b.omegaBar := by
  rw [lambdaBar_def, wavelength_def, omegaBar_def]; field_simp [hΩ, hl0]

/-- Product identity `Ω̄ * λ̄ = 2 π` whenever `Ω̄ ≠ 0`. -/
theorem omegaBar_mul_lambdaBar {b : WinklerBeam} (hω : b.omegaBar ≠ 0) :
    b.omegaBar * b.lambdaBar = 2 * Real.pi := by
  have hmul : b.Ω * b.lambda0 ≠ 0 := hω
  rw [lambdaBar_eq_two_pi_div_omegaBar (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul),
    mul_div_cancel₀ _ hω]

end WinklerBeam

/-! ### 2. Dimensional and Nondimensional Winkler Buckling Equations -/

/-- Dimensional Euler–Bernoulli Winkler buckling equation `EI y⁽⁴⁾ + P y'' + K(x) y = 0`. -/
def IsWinklerSol (b : WinklerBeam) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 4 y ∧
    ∀ x : ℝ, b.EI * iteratedDeriv 4 y x + b.P * iteratedDeriv 2 y x + b.stiffness x * y x = 0

/-- Unfolded characterization of `IsWinklerSol`. -/
theorem isWinklerSol_def (b : WinklerBeam) (y : ℝ → ℝ) :
    IsWinklerSol b y = (ContDiff ℝ 4 y ∧ ∀ x : ℝ,
      b.EI * iteratedDeriv 4 y x + b.P * iteratedDeriv 2 y x + b.stiffness x * y x = 0) := rfl

/-- Equivalence characterizing `IsWinklerSol`. -/
@[grind =] theorem isWinklerSol_iff (b : WinklerBeam) (y : ℝ → ℝ) :
    IsWinklerSol b y ↔ ContDiff ℝ 4 y ∧ ∀ x : ℝ,
      b.EI * iteratedDeriv 4 y x + b.P * iteratedDeriv 2 y x + b.stiffness x * y x = 0 := Iff.rfl

/-- Coefficient tuple `Fin 4 → ℝ → ℝ` of `ȳ⁽⁴⁾ + P̄ ȳ'' + 16 π⁴ (1 + K̄ cos(Ω̄ x̄)) ȳ = 0`. -/
noncomputable def winklerCoeff (b : WinklerBeam) : Fin 4 → ℝ → ℝ :=
  ![fun xBar ↦ 16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * xBar)),
    fun _ ↦ 0, fun _ ↦ b.pBar, fun _ ↦ 0]

/-- Unfolded definition of `winklerCoeff`. -/
theorem winklerCoeff_def (b : WinklerBeam) :
    winklerCoeff b = ![fun xBar ↦ 16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * xBar)),
      fun _ ↦ 0, fun _ ↦ b.pBar, fun _ ↦ 0] := rfl

/-- Zeroth-order coefficient of `winklerCoeff`. -/
@[simp, grind =] theorem winklerCoeff_zero (b : WinklerBeam) (xBar : ℝ) :
    winklerCoeff b 0 xBar = 16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * xBar)) := rfl

/-- First-order coefficient of `winklerCoeff`. -/
@[simp, grind =] theorem winklerCoeff_one (b : WinklerBeam) (xBar : ℝ) :
    winklerCoeff b 1 xBar = 0 := rfl

/-- Second-order coefficient of `winklerCoeff`. -/
@[simp, grind =] theorem winklerCoeff_two (b : WinklerBeam) (xBar : ℝ) :
    winklerCoeff b 2 xBar = b.pBar := rfl

/-- Third-order coefficient of `winklerCoeff`. -/
@[simp, grind =] theorem winklerCoeff_three (b : WinklerBeam) (xBar : ℝ) :
    winklerCoeff b 3 xBar = 0 := rfl

/-- Continuity of all coefficients of `winklerCoeff`. -/
theorem continuous_winklerCoeff (b : WinklerBeam) : ∀ j : Fin 4, Continuous (winklerCoeff b j) := by
  intro j; fin_cases j
  · change Continuous fun xBar ↦ 16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * xBar))
    exact continuous_const.mul (continuous_const.add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  all_goals exact continuous_const

/-- Periodicity of `winklerCoeff` with period `b.lambdaBar` when `b.omegaBar ≠ 0`. -/
theorem periodic_winklerCoeff {b : WinklerBeam} (hω : b.omegaBar ≠ 0) :
    ∀ j : Fin 4, Function.Periodic (winklerCoeff b j) b.lambdaBar := by
  intro j xBar; fin_cases j
  · change 16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * (xBar + b.lambdaBar))) =
      16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * xBar))
    rw [mul_add b.omegaBar xBar b.lambdaBar, b.omegaBar_mul_lambdaBar hω, Real.cos_add_two_pi]
  all_goals rfl

/-- Nondimensional Winkler buckling equation
`ȳ⁽⁴⁾ + P̄ ȳ'' + 16 π⁴ (1 + K̄ cos(Ω̄ x̄)) ȳ = 0`. -/
def IsNondimWinklerSol (b : WinklerBeam) (yBar : ℝ → ℝ) : Prop :=
  ContDiff ℝ 4 yBar ∧ ∀ xBar : ℝ,
    iteratedDeriv 4 yBar xBar + b.pBar * iteratedDeriv 2 yBar xBar +
      16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * xBar)) * yBar xBar = 0

/-- Unfolded characterization of `IsNondimWinklerSol`. -/
theorem isNondimWinklerSol_def (b : WinklerBeam) (yBar : ℝ → ℝ) :
    IsNondimWinklerSol b yBar = (ContDiff ℝ 4 yBar ∧ ∀ xBar : ℝ,
      iteratedDeriv 4 yBar xBar + b.pBar * iteratedDeriv 2 yBar xBar +
        16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * xBar)) * yBar xBar = 0) := rfl

/-- Equivalence characterizing `IsNondimWinklerSol`. -/
@[grind =] theorem isNondimWinklerSol_iff (b : WinklerBeam) (yBar : ℝ → ℝ) :
    IsNondimWinklerSol b yBar ↔ ContDiff ℝ 4 yBar ∧ ∀ xBar : ℝ,
      iteratedDeriv 4 yBar xBar + b.pBar * iteratedDeriv 2 yBar xBar +
        16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * xBar)) * yBar xBar = 0 := Iff.rfl

/-- Exact identification of `IsNondimWinklerSol b` with `ODE.IsScalarLinearODE 4 (winklerCoeff b)`.
-/
theorem isNondimWinklerSol_iff_isScalarLinearODE (b : WinklerBeam) (yBar : ℝ → ℝ) :
    IsNondimWinklerSol b yBar ↔ ODE.IsScalarLinearODE 4 (winklerCoeff b) yBar := by
  rw [isNondimWinklerSol_iff, ODE.isScalarLinearODE_iff]
  constructor <;> rintro ⟨hC, heq⟩ <;> refine ⟨hC, fun xBar ↦ ?_⟩ <;> have h := heq xBar
  · rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, winklerCoeff_zero, winklerCoeff_one,
      winklerCoeff_two, winklerCoeff_three, iteratedDeriv_zero, zero_mul, add_zero]
    linarith
  · rw [Fin.sum_univ_four] at h
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, winklerCoeff_zero, winklerCoeff_one,
      winklerCoeff_two, winklerCoeff_three, iteratedDeriv_zero, zero_mul, add_zero] at h
    linarith

private lemma sqrt_mul_div_eq_sqrt_div {K0 EI : ℝ} (hEI : 0 < EI) (hK0 : 0 < K0) :
    Real.sqrt (K0 * EI) / EI = Real.sqrt (K0 / EI) := by
  calc Real.sqrt (K0 * EI) / EI = Real.sqrt (K0 * EI) / Real.sqrt (EI ^ 2) := by
        rw [Real.sqrt_sq hEI.le]
    _ = Real.sqrt (K0 * EI / EI ^ 2) := (Real.sqrt_div (mul_nonneg hK0.le hEI.le) _).symm
    _ = Real.sqrt (K0 / EI) := by congr 1; field_simp [hEI.ne']

/-- **Exact nondimensionalization equivalence.** Under `0 < b.EI` and `0 < b.K0`, `y` solves
`IsWinklerSol b` iff `xBar ↦ y (b.lambda0 * xBar)` solves `IsNondimWinklerSol b`. -/
theorem isWinklerSol_iff_isNondimWinklerSol {b : WinklerBeam} (hEI : 0 < b.EI) (hK0 : 0 < b.K0)
    (y : ℝ → ℝ) :
    IsWinklerSol b y ↔ IsNondimWinklerSol b (fun xBar ↦ y (b.lambda0 * xBar)) := by
  set l0 := b.lambda0
  have hl0_ne : l0 ≠ 0 := b.lambda0_ne_zero hEI hK0
  have hsqrt : Real.sqrt (b.K0 * b.EI) = b.K0 * Real.sqrt (b.EI / b.K0) := by
    calc Real.sqrt (b.K0 * b.EI) = Real.sqrt (b.K0 ^ 2) * Real.sqrt (b.EI / b.K0) := by
          rw [← Real.sqrt_mul (sq_nonneg b.K0)]; congr 1; field_simp [hK0.ne']
      _ = b.K0 * Real.sqrt (b.EI / b.K0) := by rw [Real.sqrt_sq hK0.le]
  have hscale (xBar : ℝ) :
      iteratedDeriv 4 (fun t ↦ y (l0 * t)) xBar +
          b.pBar * iteratedDeriv 2 (fun t ↦ y (l0 * t)) xBar +
          16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * xBar)) * y (l0 * xBar) =
        ((2 * Real.pi) ^ 4 / b.K0) *
          (b.EI * iteratedDeriv 4 y (l0 * xBar) + b.P * iteratedDeriv 2 y (l0 * xBar) +
            b.stiffness (l0 * xBar) * y (l0 * xBar)) := by
    have hd4 := congrFun (TauCeti.iteratedDeriv_comp_mul_left 4 l0 y) xBar
    have hd2 := congrFun (TauCeti.iteratedDeriv_comp_mul_left 2 l0 y) xBar
    dsimp only [Function.comp_def, smul_eq_mul] at hd4 hd2
    rw [hd4, hd2, b.lambda0_pow_four hEI hK0, b.lambda0_sq hEI hK0, WinklerBeam.pBar_def,
      WinklerBeam.kBar_def, WinklerBeam.omegaBar_def, WinklerBeam.stiffness_apply, hsqrt,
      show b.Ω * b.lambda0 * xBar = l0 * xBar * b.Ω by dsimp only [l0]; ring]
    have hs_pos : 0 < Real.sqrt (b.EI / b.K0) := Real.sqrt_pos.mpr (div_pos hEI hK0)
    field_simp [hK0.ne', hs_pos.ne']; ring
  have hfac_ne : (2 * Real.pi) ^ 4 / b.K0 ≠ 0 :=
    div_ne_zero (pow_ne_zero 4 Real.two_pi_pos.ne') hK0.ne'
  constructor
  · rintro ⟨hC, heq⟩
    exact ⟨hC.comp (contDiff_const.mul contDiff_id), fun xBar ↦ by
      rw [hscale xBar, heq (l0 * xBar), mul_zero]⟩
  · rintro ⟨hC, heq⟩
    have hy_eq : y = fun x ↦ (fun t ↦ y (l0 * t)) (l0⁻¹ * x) := by
      ext x; simp [mul_inv_cancel_left₀ hl0_ne]
    refine ⟨by rw [hy_eq]; exact hC.comp (contDiff_const.mul contDiff_id), fun x ↦ ?_⟩
    have h0 := heq (l0⁻¹ * x)
    rw [hscale (l0⁻¹ * x), mul_inv_cancel_left₀ hl0_ne] at h0
    exact (mul_eq_zero.mp h0).resolve_left hfac_ne

/-! ### 3. Unmodulated Critical Buckling Load and Wavelength (`K₁ = 0`) -/

/-- When `b.EI ≠ 0` and `b.K1 = 0`, `IsWinklerSol b y` is equivalent to
`ODE.IsBiquadraticODESol (b.P / b.EI) (b.K0 / b.EI) y`. -/
theorem unmod_isWinklerSol_iff_isBiquadraticODESol {b : WinklerBeam}
    (hEI : b.EI ≠ 0) (hK1 : b.K1 = 0) (y : ℝ → ℝ) :
    IsWinklerSol b y ↔ ODE.IsBiquadraticODESol (b.P / b.EI) (b.K0 / b.EI) y := by
  rw [isWinklerSol_iff, ODE.isBiquadraticODESol_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have hstiff : b.stiffness x = b.K0 := by simp [WinklerBeam.stiffness_apply, hK1]
  simp only [hstiff, smul_eq_mul]
  constructor
  · intro h
    rw [show iteratedDeriv 4 y x + b.P / b.EI * iteratedDeriv 2 y x + b.K0 / b.EI * y x =
      (b.EI * iteratedDeriv 4 y x + b.P * iteratedDeriv 2 y x + b.K0 * y x) / b.EI by
        field_simp [hEI], h, zero_div]
  · intro h
    rw [show b.EI * iteratedDeriv 4 y x + b.P * iteratedDeriv 2 y x + b.K0 * y x =
      b.EI * (iteratedDeriv 4 y x + b.P / b.EI * iteratedDeriv 2 y x + b.K0 / b.EI * y x) by
        field_simp [hEI], h, mul_zero]

/-- When `b.K1 = 0`, `IsNondimWinklerSol b yBar` is equivalent to
`ODE.IsBiquadraticODESol b.pBar (16 * Real.pi ^ 4) yBar`. -/
theorem unmod_isNondimWinklerSol_iff_isBiquadraticODESol {b : WinklerBeam}
    (hK1 : b.K1 = 0) (yBar : ℝ → ℝ) :
    IsNondimWinklerSol b yBar ↔ ODE.IsBiquadraticODESol b.pBar (16 * Real.pi ^ 4) yBar := by
  rw [isNondimWinklerSol_iff, ODE.isBiquadraticODESol_iff]
  have hk : b.kBar = 0 := by simp [WinklerBeam.kBar_def, hK1]
  simp [hk, smul_eq_mul]

/-- **Existence of a bounded periodic buckling mode at `P = P_cr`.** When `0 < b.EI`, `0 < b.K0`,
`b.K1 = 0`, and `b.P = b.pCritUnmod` (`b.pBar = 8 π²`), `cos(2 π x / λ₀)` is a nonzero bounded
`λ₀`-periodic solution of `IsWinklerSol b` (with minimal positive period `λ₀`), and
`cos(2 π x̄)` is a nonzero bounded `1`-periodic solution of `IsNondimWinklerSol b`. -/
theorem unmod_exists_bounded_periodic_sol_at_pCritUnmod {b : WinklerBeam}
    (hEI : 0 < b.EI) (hK0 : 0 < b.K0) (hK1 : b.K1 = 0) (hP : b.P = b.pCritUnmod) :
    let y : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x / b.lambda0)
    let yBar : ℝ → ℝ := fun xBar ↦ Real.cos (2 * Real.pi * xBar)
    y ≠ 0 ∧ (∀ x, |y x| ≤ 1) ∧ Function.Periodic y b.lambda0 ∧
      (∀ T > 0, Function.Periodic y T → b.lambda0 ≤ T) ∧ IsWinklerSol b y ∧
      yBar ≠ 0 ∧ (∀ xBar, |yBar xBar| ≤ 1) ∧ Function.Periodic yBar 1 ∧
      IsNondimWinklerSol b yBar ∧ b.pBar = 8 * Real.pi ^ 2 := by
  intro y yBar
  have hl0_pos : 0 < b.lambda0 := b.lambda0_pos hEI hK0
  have hl0_ne : b.lambda0 ≠ 0 := hl0_pos.ne'
  have hpBar : b.pBar = 8 * Real.pi ^ 2 := (b.pBar_eq_eight_pi_sq_iff (mul_pos hK0 hEI)).mpr hP
  have hkBar : b.kBar = 0 := by simp [WinklerBeam.kBar_def, hK1]
  have hyBar_sol : IsNondimWinklerSol b yBar := by
    refine ⟨Real.contDiff_cos.comp (contDiff_const.mul contDiff_id), fun xBar ↦ ?_⟩
    have hd2 := congrFun (TauCeti.iteratedDeriv_comp_mul_left 2 (2 * Real.pi) Real.cos) xBar
    have hd4 := congrFun (TauCeti.iteratedDeriv_comp_mul_left 4 (2 * Real.pi) Real.cos) xBar
    have hcos2 : iteratedDeriv 2 Real.cos (2 * Real.pi * xBar) = -Real.cos (2 * Real.pi * xBar) :=
      by simp
    have hcos4 : iteratedDeriv 4 Real.cos (2 * Real.pi * xBar) = Real.cos (2 * Real.pi * xBar) :=
      by simp [iteratedDeriv_succ]
    dsimp only [Function.comp_def, smul_eq_mul] at hd2 hd4
    change iteratedDeriv 4 yBar xBar + b.pBar * iteratedDeriv 2 yBar xBar +
      16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * xBar)) * yBar xBar = 0
    rw [show yBar = fun t ↦ Real.cos (2 * Real.pi * t) from rfl, hd4, hd2, hcos4, hcos2,
      hpBar, hkBar]; ring
  have hy_eq : (fun xBar ↦ y (b.lambda0 * xBar)) = yBar := by
    ext xBar; dsimp only [y, yBar]; rw [show 2 * Real.pi * (b.lambda0 * xBar) / b.lambda0 =
      2 * Real.pi * xBar by field_simp [hl0_ne]]
  have hy_per : Function.Periodic y b.lambda0 := fun x ↦ by
    dsimp only [y]
    rw [show 2 * Real.pi * (x + b.lambda0) / b.lambda0 =
      2 * Real.pi * x / b.lambda0 + 2 * Real.pi by field_simp [hl0_ne], Real.cos_add_two_pi]
  have hy_min : ∀ T > 0, Function.Periodic y T → b.lambda0 ≤ T := fun T hT hperT ↦ by
    have h1 : Real.cos (2 * Real.pi * T / b.lambda0) = 1 := by
      have h := hperT 0; dsimp only [y] at h; simpa using h
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp h1
    have hTk : T = (k : ℝ) * b.lambda0 := by
      have hk' : 2 * Real.pi * T = (k : ℝ) * (2 * Real.pi) * b.lambda0 := by
        calc 2 * Real.pi * T = (2 * Real.pi * T / b.lambda0) * b.lambda0 :=
              (div_mul_cancel₀ _ hl0_ne).symm
          _ = (k : ℝ) * (2 * Real.pi) * b.lambda0 := by rw [hk]
      nlinarith [Real.pi_pos]
    have hpos : (0 : ℝ) < (k : ℤ) := by nlinarith
    have hlt : (0 : ℤ) < k := by exact_mod_cast hpos
    have hk1 : (1 : ℝ) ≤ (k : ℤ) := by exact_mod_cast show (1 : ℤ) ≤ k by omega
    nlinarith
  exact ⟨fun h0 ↦ by simpa [y] using congrFun h0 0, fun x ↦ Real.abs_cos_le_one _,
    hy_per, hy_min, (isWinklerSol_iff_isNondimWinklerSol hEI hK0 y).mpr (by rwa [hy_eq]),
    fun h0 ↦ by simpa [yBar] using congrFun h0 0, fun xBar ↦ Real.abs_cos_le_one _,
    fun xBar ↦ by dsimp only [yBar]; rw [mul_add, mul_one, Real.cos_add_two_pi], hyBar_sol, hpBar⟩

/-- When `0 < b.EI`, `0 < b.K0`, and `b.P < b.pCritUnmod`, `ODE.biquadraticPoly` has no roots on
the imaginary axis, and every complex root `z` satisfies `z.re ≠ 0`. -/
theorem unmod_biquadraticPoly_re_ne_zero {b : WinklerBeam}
    (hEI : 0 < b.EI) (hK0 : 0 < b.K0) (hP : b.P < b.pCritUnmod) :
    (∀ ν : ℝ, ODE.biquadraticPoly (b.P / b.EI) (b.K0 / b.EI) (Complex.I * (ν : ℂ)) ≠ 0) ∧
      (∀ z : ℂ, ODE.biquadraticPoly (b.P / b.EI) (b.K0 / b.EI) z = 0 → z.re ≠ 0) := by
  have hc_pos : 0 < b.K0 / b.EI := div_pos hK0 hEI
  let c : ℝ := Real.sqrt (b.K0 / b.EI)
  have hc2 : c ^ 2 = b.K0 / b.EI := Real.sq_sqrt hc_pos.le
  have hdiff_pos : 0 < 2 * c - b.P / b.EI := by
    rw [← show b.pCritUnmod / b.EI = 2 * c by
      rw [WinklerBeam.pCritUnmod_def, mul_div_assoc, sqrt_mul_div_eq_sqrt_div hEI hK0]]
    exact sub_pos.mpr (div_lt_div_of_pos_right hP hEI)
  have him (ν : ℝ) :
      ODE.biquadraticPoly (b.P / b.EI) (b.K0 / b.EI) (Complex.I * (ν : ℂ)) ≠ 0 := by
    have hval : ODE.biquadraticPoly (b.P / b.EI) (b.K0 / b.EI) (Complex.I * (ν : ℂ)) =
        ((ν ^ 4 - (b.P / b.EI) * ν ^ 2 + b.K0 / b.EI : ℝ) : ℂ) := by
      have hi2 : (Complex.I * (ν : ℂ)) ^ 2 = -((ν : ℂ) ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
      have hi4 : (Complex.I * (ν : ℂ)) ^ 4 = (ν : ℂ) ^ 4 := by
        calc (Complex.I * (ν : ℂ)) ^ 4 = ((Complex.I * (ν : ℂ)) ^ 2) ^ 2 := by ring
          _ = (-((ν : ℂ) ^ 2)) ^ 2 := by rw [hi2]
          _ = (ν : ℂ) ^ 4 := by ring
      rw [ODE.biquadraticPoly_apply, hi4, hi2]; push_cast; ring
    have hpos : 0 < ν ^ 4 - (b.P / b.EI) * ν ^ 2 + b.K0 / b.EI := by
      rw [show ν ^ 4 - (b.P / b.EI) * ν ^ 2 + b.K0 / b.EI =
        (ν ^ 2 - c) ^ 2 + (2 * c - b.P / b.EI) * ν ^ 2 by linear_combination -hc2]
      rcases eq_or_ne ν 0 with rfl | hν
      · simp [hc2, hc_pos]
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdiff_pos (sq_pos_of_ne_zero hν))
    rw [hval]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨him, fun z hz hre ↦ ?_⟩
  have hz_eq : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hre]
  exact him z.im (hz_eq ▸ hz)

/-- When `0 < b.EI`, `0 < b.K0`, and `|b.P| < b.pCritUnmod`, the biquadratic discriminant is
strictly negative and the real biquadratic characteristic polynomial has no real roots. -/
theorem unmod_biquadraticDisc_neg_and_realPoly_ne_zero {b : WinklerBeam}
    (hEI : 0 < b.EI) (hK0 : 0 < b.K0) (hP : |b.P| < b.pCritUnmod) :
    ODE.biquadraticDisc (b.P / b.EI) (b.K0 / b.EI) < 0 ∧
      ∀ r : ℝ, ODE.biquadraticRealPoly (b.P / b.EI) (b.K0 / b.EI) r ≠ 0 := by
  have hP2 : b.P ^ 2 < b.pCritUnmod ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos (b.pCritUnmod_pos hEI hK0)])
  have hdisc : ODE.biquadraticDisc (b.P / b.EI) (b.K0 / b.EI) < 0 := by
    rw [ODE.biquadraticDisc_apply, show (b.P / b.EI) ^ 2 - 4 * (b.K0 / b.EI) =
      (b.P ^ 2 - b.pCritUnmod ^ 2) / b.EI ^ 2 by
        rw [b.pCritUnmod_sq (mul_pos hK0 hEI).le]; field_simp [hEI.ne']]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hP2) (sq_pos_of_ne_zero hEI.ne')
  refine ⟨hdisc, fun r hr ↦ ?_⟩
  rw [ODE.biquadraticRealPoly_apply] at hr
  have hdisc' : (b.P / b.EI) ^ 2 - 4 * (b.K0 / b.EI) < 0 := by
    simpa [ODE.biquadraticDisc_apply] using hdisc
  nlinarith [sq_nonneg (r ^ 2 + (b.P / b.EI) / 2)]

private theorem periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun x ↦ by
  calc deriv f (x + T) = deriv (fun t ↦ f (t + T)) x := (deriv_comp_add_const f T x).symm
    _ = deriv f x := by rw [show (fun t ↦ f (t + T)) = f from funext hper]

private theorem periodic_iteratedDeriv {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T)
    (n : ℕ) : Function.Periodic (iteratedDeriv n f) T := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hper
  | succ n ih => simpa only [iteratedDeriv_succ] using periodic_deriv ih

private theorem eq_zero_of_periodic_nonneg_integral_eq_zero {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g T) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hint : ∫ x in (0 : ℝ)..T, g x = 0) (x : ℝ) : g x = 0 := by
  have hae : g =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (Filter.Eventually.of_forall hg_nonneg) (hg_cont.intervalIntegrable 0 T)).mp hint
  have hIoo : Ioo (0 : ℝ) T ⊆ {t : ℝ | g t = 0} := fun x₀ hx₀ ↦ by
    by_contra hx0
    let U : Set ℝ := Ioo 0 T ∩ {t : ℝ | g t ≠ 0}
    have hU_pos : 0 < volume U :=
      (isOpen_Ioo.inter (isOpen_ne.preimage hg_cont)).measure_pos volume ⟨x₀, hx₀, hx0⟩
    have hnull : volume (Ioc 0 T ∩ {t : ℝ | g t ≠ 0}) = 0 := by
      have hae' : volume.restrict (Ioc 0 T) {t : ℝ | g t ≠ 0} = 0 := by
        simpa [Pi.zero_apply] using MeasureTheory.ae_iff.mp hae
      have hm : MeasurableSet {t : ℝ | g t ≠ 0} := (isOpen_ne.preimage hg_cont).measurableSet
      rwa [Measure.restrict_apply hm, Set.inter_comm] at hae'
    exact hU_pos.ne' (measure_mono_null (show U ⊆ Ioc 0 T ∩ {t : ℝ | g t ≠ 0} from
      fun t ht ↦ ⟨Ioo_subset_Ioc_self ht.1, ht.2⟩) hnull)
  have hIcc : Icc (0 : ℝ) T ⊆ {t : ℝ | g t = 0} := by
    rw [← closure_Ioo hT.ne]
    exact (isClosed_eq hg_cont continuous_const).closure_subset_iff.mpr hIoo
  let k : ℤ := ⌊x / T⌋
  let u : ℝ := x - (k : ℝ) * T
  have hu : u ∈ Icc (0 : ℝ) T := ⟨by
    have := (le_div_iff₀ hT).mp (Int.floor_le (x / T)); dsimp only [u, k]; linarith, by
    have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T)); dsimp only [u, k]; linarith⟩
  rw [show x = u + (k : ℝ) * T by dsimp only [u]; ring, hg_per.int_mul k u]
  exact hIcc hu

/-- **Absence of nontrivial periodic or sinusoidal modes below `P_cr`.** When `0 < b.EI`,
`0 < b.K0`, `b.K1 = 0`, and `b.P < b.pCritUnmod`, the characteristic polynomial has no purely
imaginary roots (every complex root has `z.re ≠ 0`), no nontrivial `T`-periodic (`0 < T`)
solution of `IsWinklerSol b` exists, and no nontrivial sinusoidal mode solves `IsWinklerSol b`. -/
theorem unmod_no_bounded_nontrivial_below_pCritUnmod {b : WinklerBeam}
    (hEI : 0 < b.EI) (hK0 : 0 < b.K0) (hK1 : b.K1 = 0) (hP : b.P < b.pCritUnmod) :
    (∀ ν : ℝ, ODE.biquadraticPoly (b.P / b.EI) (b.K0 / b.EI) (Complex.I * (ν : ℂ)) ≠ 0) ∧
      (∀ z : ℂ, ODE.biquadraticPoly (b.P / b.EI) (b.K0 / b.EI) z = 0 → z.re ≠ 0) ∧
      (∀ (T : ℝ) (y : ℝ → ℝ), 0 < T → Function.Periodic y T → IsWinklerSol b y → y = 0) ∧
      (∀ (ω c d : ℝ), IsWinklerSol b (fun x ↦ c * Real.cos (ω * x) + d * Real.sin (ω * x)) →
        ∀ x, c * Real.cos (ω * x) + d * Real.sin (ω * x) = 0) := by
  obtain ⟨him, hre⟩ := unmod_biquadraticPoly_re_ne_zero hEI hK0 hP
  have hper_zero :
      ∀ (T : ℝ) (y : ℝ → ℝ), 0 < T → Function.Periodic y T → IsWinklerSol b y → y = 0 := by
    intro T y hT hper hy
    obtain ⟨hyC4, hy_eq⟩ := ODE.isBiquadraticODESol_iff.mp
      ((unmod_isWinklerSol_iff_isBiquadraticODESol hEI.ne' hK1 y).mp hy)
    set a := b.P / b.EI; set c := b.K0 / b.EI
    have hc : 0 < c := div_pos hK0 hEI
    let s := Real.sqrt c
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
    have hs2 : s ^ 2 = c := Real.sq_sqrt hc.le
    have ha_lt : a < 2 * s := by
      rw [← show b.pCritUnmod / b.EI = 2 * s by
        rw [WinklerBeam.pCritUnmod_def, mul_div_assoc, sqrt_mul_div_eq_sqrt_div hEI hK0]]
      exact div_lt_div_of_pos_right hP hEI
    have hd0 : ∀ x, HasDerivAt y (deriv y x) x := fun x ↦
      (hyC4.differentiable_iteratedDeriv 0 (by decide) x).hasDerivAt
    have hd1 : ∀ x, HasDerivAt (deriv y) (iteratedDeriv 2 y x) x := fun x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hdiff := hyC4.differentiable_iteratedDeriv 1 (by decide) x
      rw [iteratedDeriv_one] at hdiff; exact hdiff.hasDerivAt
    have hd2 : ∀ x, HasDerivAt (iteratedDeriv 2 y) (iteratedDeriv 3 y x) x := fun x ↦ by
      rw [iteratedDeriv_succ (n := 2)]
      exact (hyC4.differentiable_iteratedDeriv 2 (by decide) x).hasDerivAt
    have hd3 : ∀ x, HasDerivAt (iteratedDeriv 3 y) (iteratedDeriv 4 y x) x := fun x ↦ by
      rw [iteratedDeriv_succ (n := 3)]
      exact (hyC4.differentiable_iteratedDeriv 3 (by decide) x).hasDerivAt
    have hcont0 : Continuous y := hyC4.continuous
    have hcont1 : Continuous (deriv y) := by
      simpa only [iteratedDeriv_one] using hyC4.continuous_iteratedDeriv 1 (by decide)
    have hcont2 : Continuous (iteratedDeriv 2 y) := hyC4.continuous_iteratedDeriv 2 (by decide)
    have hcont4 : Continuous (iteratedDeriv 4 y) := hyC4.continuous_iteratedDeriv 4 (by decide)
    have hint_b : IntervalIntegrable
        (fun x ↦ y x * iteratedDeriv 4 y x - iteratedDeriv 2 y x ^ 2) volume 0 T :=
      ((hcont0.mul hcont4).sub (hcont2.pow 2)).intervalIntegrable 0 T
    have hint_c : IntervalIntegrable
        (fun x ↦ deriv y x ^ 2 + y x * iteratedDeriv 2 y x) volume 0 T :=
      ((hcont1.pow 2).add (hcont0.mul hcont2)).intervalIntegrable 0 T
    have h0 : y T = y 0 := by simpa using hper 0
    have h1 : deriv y T = deriv y 0 := by simpa using periodic_deriv hper 0
    have h2 : iteratedDeriv 2 y T = iteratedDeriv 2 y 0 := by
      simpa using periodic_iteratedDeriv hper 2 0
    have h3 : iteratedDeriv 3 y T = iteratedDeriv 3 y 0 := by
      simpa using periodic_iteratedDeriv hper 3 0
    have hftc1 :
        ∫ x in (0 : ℝ)..T, (y x * iteratedDeriv 4 y x - iteratedDeriv 2 y x ^ 2) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (((hd0 x).mul (hd3 x)).sub ((hd1 x).mul (hd2 x))).congr_deriv (by ring))
        hint_b]
      simp only [Pi.sub_apply, Pi.mul_apply, h0, h1, h2, h3, sub_self]
    have hftc2 : ∫ x in (0 : ℝ)..T, (deriv y x ^ 2 + y x * iteratedDeriv 2 y x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ ((hd0 x).mul (hd1 x)).congr_deriv (by ring)) hint_c]
      simp only [Pi.mul_apply, h0, h1, sub_self]
    let g : ℝ → ℝ := fun x ↦ (iteratedDeriv 2 y x + s * y x) ^ 2 + (2 * s - a) * deriv y x ^ 2
    have hid_int : ∫ x in (0 : ℝ)..T, g x = 0 := by
      have hid (x : ℝ) : g x = (2 * s - a) * (deriv y x ^ 2 + y x * iteratedDeriv 2 y x) -
          (y x * iteratedDeriv 4 y x - iteratedDeriv 2 y x ^ 2) := by
        have hode : iteratedDeriv 4 y x + a * iteratedDeriv 2 y x + s ^ 2 * y x = 0 := by
          simpa [hs2, smul_eq_mul] using hy_eq x
        dsimp only [g]; linear_combination (y x) * hode
      simp_rw [hid]
      rw [intervalIntegral.integral_sub (hint_c.const_mul (2 * s - a)) hint_b,
        intervalIntegral.integral_const_mul, hftc1, hftc2]
      norm_num
    have hg_zero : ∀ x : ℝ, g x = 0 := eq_zero_of_periodic_nonneg_integral_eq_zero hT
      (((hcont2.add (continuous_const.mul hcont0)).pow 2).add
        (continuous_const.mul (hcont1.pow 2)))
      (fun x ↦ by
        dsimp only [g]; rw [periodic_iteratedDeriv hper 2 x, hper x, periodic_deriv hper x])
      (fun x ↦ add_nonneg (sq_nonneg _) (mul_nonneg (sub_pos.mpr ha_lt).le (sq_nonneg _))) hid_int
    have hderiv_zero : ∀ x : ℝ, deriv y x = 0 := fun x ↦ by
      have hmul : (2 * s - a) * deriv y x ^ 2 = 0 := by
        nlinarith [hg_zero x, sq_nonneg (iteratedDeriv 2 y x + s * y x),
          mul_nonneg (sub_pos.mpr ha_lt).le (sq_nonneg (deriv y x))]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left (sub_pos.mpr ha_lt).ne')
    have hd2_zero : iteratedDeriv 2 y 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv y = fun _ ↦ 0 from funext hderiv_zero,
        deriv_const']
    have hy0 : y 0 = 0 := by
      have hsq : (iteratedDeriv 2 y 0 + s * y 0) ^ 2 = 0 := by
        nlinarith [hg_zero 0, sq_nonneg (deriv y 0), sub_pos.mpr ha_lt]
      have hmul := sq_eq_zero_iff.mp hsq
      rw [hd2_zero, zero_add] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hs_pos.ne'
    ext x
    exact (is_const_of_deriv_eq_zero (fun t ↦ (hd0 t).differentiableAt) hderiv_zero x 0).trans hy0
  have htrig_zero :
      ∀ (ω c d : ℝ), IsWinklerSol b (fun x ↦ c * Real.cos (ω * x) + d * Real.sin (ω * x)) →
        ∀ x, c * Real.cos (ω * x) + d * Real.sin (ω * x) = 0 := by
    intro ω c d hsol
    rcases eq_or_ne ω 0 with rfl | hω
    · intro x
      have h0 := hsol.2 0
      simp only [zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero,
        iteratedDeriv_const, OfNat.ofNat_ne_zero, ↓reduceIte, zero_add,
        WinklerBeam.stiffness_apply, hK1] at h0
      have hc0 : c = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hK0.ne'
      simp [hc0]
    · have hper : Function.Periodic (fun x ↦ c * Real.cos (ω * x) + d * Real.sin (ω * x))
          (2 * Real.pi / |ω|) := fun x ↦ by
        rcases lt_or_gt_of_ne hω with hneg | hpos
        · have harg : ω * (x + 2 * Real.pi / |ω|) = ω * x - 2 * Real.pi := by
            rw [abs_of_neg hneg]; field_simp [hneg.ne]; ring
          dsimp only; rw [harg, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
        · have harg : ω * (x + 2 * Real.pi / |ω|) = ω * x + 2 * Real.pi := by
            rw [abs_of_pos hpos]; field_simp [hpos.ne']
          dsimp only; rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact fun x ↦ congrFun (hper_zero (2 * Real.pi / |ω|) _
        (div_pos Real.two_pi_pos (abs_pos.mpr hω)) hper hsol) x
  exact ⟨him, hre, hper_zero, htrig_zero⟩

/-- **Minimality of `P_cr`.** If a cosine mode `x ↦ cos(ω x)` solves the unmodulated Winkler
equation (`K₁ = 0`, `0 < EI`, `0 < K₀`), then `ω ≠ 0` and `P_cr ≤ P` (in particular, `P_cr` is
minimal among loads `0 ≤ P` admitting a cosine mode `cos(ω x)` with `ω ≠ 0`). -/
theorem unmod_pCritUnmod_minimal {b : WinklerBeam}
    (hEI : 0 < b.EI) (hK0 : 0 < b.K0) (hK1 : b.K1 = 0) {ω : ℝ}
    (hsol : IsWinklerSol b (fun x ↦ Real.cos (ω * x))) : ω ≠ 0 ∧ b.pCritUnmod ≤ b.P := by
  have heq0 := hsol.2 0
  have hd2 := congrFun (TauCeti.iteratedDeriv_comp_mul_left 2 ω Real.cos) 0
  have hd4 := congrFun (TauCeti.iteratedDeriv_comp_mul_left 4 ω Real.cos) 0
  have hcos2 : iteratedDeriv 2 Real.cos (ω * 0) = -1 := by simp
  have hcos4 : iteratedDeriv 4 Real.cos (ω * 0) = 1 := by simp [iteratedDeriv_succ]
  dsimp only [Function.comp_def, smul_eq_mul] at hd2 hd4
  rw [hd4, hd2, hcos4, hcos2] at heq0
  simp only [WinklerBeam.stiffness_apply, hK1, mul_zero, Real.cos_zero, add_zero, mul_one] at heq0
  have hpoly : b.EI * ω ^ 4 - b.P * ω ^ 2 + b.K0 = 0 := by linarith
  have hω : ω ≠ 0 := fun h ↦ by subst h; norm_num at hpoly; linarith
  have hle : b.pCritUnmod ≤ b.P := by
    by_contra hlt
    have hrem := (unmod_biquadraticPoly_re_ne_zero hEI hK0 (lt_of_not_ge hlt)).1 ω
    have hi2 : (Complex.I * (ω : ℂ)) ^ 2 = -((ω : ℂ) ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
    have hi4 : (Complex.I * (ω : ℂ)) ^ 4 = (ω : ℂ) ^ 4 := by
      calc (Complex.I * (ω : ℂ)) ^ 4 = ((Complex.I * (ω : ℂ)) ^ 2) ^ 2 := by ring
        _ = (-((ω : ℂ) ^ 2)) ^ 2 := by rw [hi2]
        _ = (ω : ℂ) ^ 4 := by ring
    rw [ODE.biquadraticPoly_apply, hi4, hi2] at hrem
    apply hrem
    have hdiv : ω ^ 4 - (b.P / b.EI) * ω ^ 2 + b.K0 / b.EI = 0 := by
      rw [show ω ^ 4 - (b.P / b.EI) * ω ^ 2 + b.K0 / b.EI =
        (b.EI * ω ^ 4 - b.P * ω ^ 2 + b.K0) / b.EI by field_simp [hEI.ne'], hpoly, zero_div]
    exact_mod_cast (show ω ^ 4 + (b.P / b.EI) * -(ω ^ 2) + b.K0 / b.EI = 0 by linarith)
  exact ⟨hω, hle⟩

/-! ### 4. 4×4 Companion Matrix, Monodromy Determinant, and Fourier Expansion -/

/-- The 4×4 real companion matrix `J(x̄)` of the nondimensional modulated Winkler equation. -/
noncomputable def winklerJ (b : WinklerBeam) (xBar : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ODE.realCompanionMatrix 4 (winklerCoeff b) xBar

/-- Unfolded `ODE.realCompanionMatrix` formula for `winklerJ`. -/
theorem winklerJ_def (b : WinklerBeam) (xBar : ℝ) :
    winklerJ b xBar = ODE.realCompanionMatrix 4 (winklerCoeff b) xBar := rfl

/-- Explicit 4×4 matrix presentation of `winklerJ`. -/
theorem winklerJ_eq_of (b : WinklerBeam) (xBar : ℝ) :
    winklerJ b xBar =
      !![0, 1, 0, 0;
         0, 0, 1, 0;
         0, 0, 0, 1;
         -16 * Real.pi ^ 4 * (1 + b.kBar * Real.cos (b.omegaBar * xBar)), 0, -b.pBar, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [winklerJ_def, ODE.realCompanionMatrix_apply, winklerCoeff]

/-- Continuity of `winklerJ b`. -/
theorem continuous_winklerJ (b : WinklerBeam) : Continuous (winklerJ b) :=
  ODE.continuous_realCompanionMatrix (continuous_winklerCoeff b)

/-- Periodicity of `winklerJ b` with period `b.lambdaBar` when `b.omegaBar ≠ 0`. -/
theorem periodic_winklerJ {b : WinklerBeam} (hω : b.omegaBar ≠ 0) :
    Function.Periodic (winklerJ b) b.lambdaBar :=
  ODE.periodic_realCompanionMatrix (periodic_winklerCoeff hω)

/-- Vanishing trace `(winklerJ b x̄).trace = 0` everywhere on `ℝ`. -/
@[simp, grind =]
theorem trace_winklerJ_eq_zero (b : WinklerBeam) (xBar : ℝ) : (winklerJ b xBar).trace = 0 := by
  rw [winklerJ_def, ODE.trace_realCompanionMatrix (by decide : 1 ≤ 4)]; simp [winklerCoeff]

/-- **Liouville–Floquet unit monodromy determinant** for `winklerJ b` over any period `T`. -/
theorem det_monodromy_winkler_eq_one (b : WinklerBeam) {T : ℝ}
    (hper : Function.Periodic (winklerJ b) T) (t₀ : ℝ) :
    (TauCeti.monodromyOp (winklerJ b) T t₀).det = 1 := by
  rw [TauCeti.det_monodromyOp_eq_exp_integral_trace (continuous_winklerJ b) hper t₀]; simp

/-- **Liouville–Floquet unit monodromy determinant** over the modulation period `b.lambdaBar`. -/
theorem det_monodromy_winkler_lambdaBar_eq_one {b : WinklerBeam} (hω : b.omegaBar ≠ 0) (t₀ : ℝ) :
    (TauCeti.monodromyOp (winklerJ b) b.lambdaBar t₀).det = 1 :=
  det_monodromy_winkler_eq_one b (periodic_winklerJ hω) t₀

/-- Companion-system equivalence between `IsNondimWinklerSol b` and `v' = winklerJ b *ᵥ v`. -/
theorem isNondimWinklerSol_iff_hasDerivAt_winklerJ (b : WinklerBeam) (yBar : ℝ → ℝ) :
    IsNondimWinklerSol b yBar ↔ ∃ v : ℝ → Fin 4 → ℝ,
      (∀ xBar, v xBar 0 = yBar xBar) ∧ ∀ xBar, HasDerivAt v (winklerJ b xBar *ᵥ v xBar) xBar := by
  rw [isNondimWinklerSol_iff_isScalarLinearODE]
  exact ODE.isScalarLinearODE_iff_hasDerivAt_jet (by decide : 1 ≤ 4) (continuous_winklerCoeff b)
    yBar

/-- Dyson propagator formula for jets of `IsNondimWinklerSol b`. -/
theorem eq_dysonSeriesLeft_jet_of_isNondimWinklerSol {b : WinklerBeam} {yBar : ℝ → ℝ}
    (hy : IsNondimWinklerSol b yBar) (xBar : ℝ) :
    (fun j : Fin 4 ↦ iteratedDeriv j.1 yBar xBar) =
      TauCeti.dysonSeriesLeft (winklerJ b) xBar *ᵥ (fun j : Fin 4 ↦ iteratedDeriv j.1 yBar 0) :=
  ODE.eq_dysonSeriesLeft_jet_of_isScalarLinearODE (continuous_winklerCoeff b)
    ((isNondimWinklerSol_iff_isScalarLinearODE b yBar).mp hy) xBar

/-- Constant Fourier mode `J₀` of the complexified companion matrix `winklerJ`. -/
noncomputable def winklerJ0 (b : WinklerBeam) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(0 : ℂ), 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; -16 * (Real.pi : ℂ) ^ 4, 0, -(b.pBar : ℂ), 0]

/-- Unfolded matrix definition of `winklerJ0`. -/
theorem winklerJ0_def (b : WinklerBeam) : winklerJ0 b =
    !![(0 : ℂ), 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; -16 * (Real.pi : ℂ) ^ 4, 0, -(b.pBar : ℂ), 0] :=
  rfl

/-- First positive Fourier mode `J₁` of `winklerJ` (with repaired `(3, 0)` entry `-8 π⁴ K̄`). -/
noncomputable def winklerJ1 (b : WinklerBeam) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(0 : ℂ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0;
    -8 * (Real.pi : ℂ) ^ 4 * (b.kBar : ℂ), 0, 0, 0]

/-- Unfolded matrix definition of `winklerJ1`. -/
theorem winklerJ1_def (b : WinklerBeam) : winklerJ1 b =
    !![(0 : ℂ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0;
      -8 * (Real.pi : ℂ) ^ 4 * (b.kBar : ℂ), 0, 0, 0] := rfl

/-- First negative Fourier mode `J₋₁` of `winklerJ` (with repaired `(3, 0)` entry `-8 π⁴ K̄`). -/
noncomputable def winklerJNeg1 (b : WinklerBeam) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(0 : ℂ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0;
    -8 * (Real.pi : ℂ) ^ 4 * (b.kBar : ℂ), 0, 0, 0]

/-- Unfolded matrix definition of `winklerJNeg1`. -/
theorem winklerJNeg1_def (b : WinklerBeam) : winklerJNeg1 b =
    !![(0 : ℂ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0;
      -8 * (Real.pi : ℂ) ^ 4 * (b.kBar : ℂ), 0, 0, 0] := rfl

/-- Symmetry `J₁ = J₋₁` induced by the cosine modulation. -/
theorem winklerJ1_eq_winklerJNeg1 (b : WinklerBeam) : winklerJ1 b = winklerJNeg1 b := rfl

/-- Bi-infinite Fourier mode family `ℤ → Matrix (Fin 4) (Fin 4) ℂ` for `winklerJ`. -/
noncomputable def winklerJMode (b : WinklerBeam) : ℤ → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => winklerJ0 b
  | 1 => winklerJ1 b
  | -1 => winklerJNeg1 b
  | _ => 0

/-- Evaluation of `winklerJMode` at harmonic `0`. -/
@[simp, grind =] theorem winklerJMode_zero (b : WinklerBeam) : winklerJMode b 0 = winklerJ0 b := rfl

/-- Evaluation of `winklerJMode` at harmonic `1`. -/
@[simp, grind =] theorem winklerJMode_one (b : WinklerBeam) : winklerJMode b 1 = winklerJ1 b := rfl

/-- Evaluation of `winklerJMode` at harmonic `-1`. -/
@[simp, grind =]
theorem winklerJMode_neg_one (b : WinklerBeam) : winklerJMode b (-1) = winklerJNeg1 b := rfl

/-- **Exact Fourier matrix decomposition** `(winklerJ b x̄).map Complex.ofReal = J₀ +
J₁ e^{i Ω̄ x̄} + J₋₁ e^{-i Ω̄ x̄}`, written via `ODE.hillFourierEval`. -/
theorem winklerJ_eq_hillFourierEval (b : WinklerBeam) (xBar : ℝ) :
    (winklerJ b xBar).map Complex.ofReal =
      ODE.hillFourierEval {-1, 0, 1} (winklerJMode b) b.omegaBar xBar := by
  have hsum : ∀ i j : Fin 4,
      ODE.hillFourierEval {-1, 0, 1} (winklerJMode b) b.omegaBar xBar i j =
        Complex.exp (-(Complex.I * (b.omegaBar : ℂ) * (xBar : ℂ))) * winklerJNeg1 b i j +
          winklerJ0 b i j +
          Complex.exp (Complex.I * (b.omegaBar : ℂ) * (xBar : ℂ)) * winklerJ1 b i j := by
    intro i j
    rw [ODE.hillFourierEval_apply,
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
    simp only [winklerJMode_neg_one, winklerJMode_zero, winklerJMode_one, Int.cast_neg,
      Int.cast_one, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_one]
    rw [show Complex.I * (-1 : ℂ) * (b.omegaBar : ℂ) * (xBar : ℂ) =
      -(Complex.I * (b.omegaBar : ℂ) * (xBar : ℂ)) by ring]
    ring
  have hcos : Complex.cos ((b.omegaBar : ℂ) * (xBar : ℂ)) =
      (Complex.exp (Complex.I * (b.omegaBar : ℂ) * (xBar : ℂ)) +
        Complex.exp (-(Complex.I * (b.omegaBar : ℂ) * (xBar : ℂ)))) / 2 := by
    change (Complex.exp (((b.omegaBar : ℂ) * (xBar : ℂ)) * Complex.I) +
      Complex.exp (-((b.omegaBar : ℂ) * (xBar : ℂ)) * Complex.I)) / 2 = _
    rw [show ((b.omegaBar : ℂ) * (xBar : ℂ)) * Complex.I =
        Complex.I * (b.omegaBar : ℂ) * (xBar : ℂ) by ring,
      show -((b.omegaBar : ℂ) * (xBar : ℂ)) * Complex.I =
        -(Complex.I * (b.omegaBar : ℂ) * (xBar : ℂ)) by ring]
  ext i j; rw [Matrix.map_apply, winklerJ_eq_of, hsum i j]
  fin_cases i <;> fin_cases j <;>
    simp [winklerJ0_def, winklerJ1_def, winklerJNeg1_def, hcos]; ring

/-- Exact Hill harmonic-balance equivalence for weighted-summable Floquet Fourier series of the
modulated Winkler companion system, yielding a real solution of `IsNondimWinklerSol b`. -/
theorem hasDerivAt_floquetSeries_winkler_iff_hillApply {b : WinklerBeam} (hω : 0 < b.omegaBar)
    {s : ℂ} {r : ℤ → Fin 4 → ℂ} (hr : Summable (fun h : ℤ ↦ (|(h : ℝ)| + 1) * ‖r h‖)) :
    ((∀ xBar : ℝ, HasDerivAt (ODE.floquetSeries r b.omegaBar s)
        ((winklerJ b xBar).map Complex.ofReal *ᵥ ODE.floquetSeries r b.omegaBar s xBar) xBar) ↔
      ∀ h : ℤ, ODE.hillApply {-1, 0, 1} (winklerJMode b) b.omegaBar r h = s • r h) ∧
    ((∀ h : ℤ, ODE.hillApply {-1, 0, 1} (winklerJMode b) b.omegaBar r h = s • r h) →
      IsNondimWinklerSol b (fun xBar ↦ (ODE.floquetSeries r b.omegaBar s xBar 0).re)) := by
  have heq : (∀ xBar : ℝ, HasDerivAt (ODE.floquetSeries r b.omegaBar s)
      ((winklerJ b xBar).map Complex.ofReal *ᵥ ODE.floquetSeries r b.omegaBar s xBar) xBar) ↔
      (∀ xBar : ℝ, HasDerivAt (ODE.floquetSeries r b.omegaBar s)
        (ODE.hillFourierEval {-1, 0, 1} (winklerJMode b) b.omegaBar xBar *ᵥ
          ODE.floquetSeries r b.omegaBar s xBar) xBar) :=
    forall_congr' fun xBar ↦ by rw [winklerJ_eq_hillFourierEval]
  rw [heq, ODE.hasDerivAt_floquetSeries_iff_hillApply hω hr]
  refine ⟨Iff.rfl, fun hhill ↦ ?_⟩
  have hode := (ODE.hasDerivAt_floquetSeries_iff_hillApply hω hr).mpr hhill
  rw [isNondimWinklerSol_iff_hasDerivAt_winklerJ]
  exact ⟨fun xBar j ↦ (ODE.floquetSeries r b.omegaBar s xBar j).re, fun _ ↦ rfl, fun xBar ↦
    ODE.hasDerivAt_re_realMatrix (by simpa [winklerJ_eq_hillFourierEval] using hode xBar)⟩

/-- **Source erratum witness for `mainPRL.tex`, Section C.2**: if the `(3, 0)` entry `-8 π⁴ K̄` of
`J₁` and `J₋₁` is replaced by `-8 π² K̄`, the resulting Fourier sum differs from `(winklerJ b 0)`
whenever `b.kBar ≠ 0`. -/
theorem source_erratum_winkler_J1_ne {b : WinklerBeam} (hk : b.kBar ≠ 0) :
    ((winklerJ b 0).map Complex.ofReal) 3 0 ≠
      winklerJ0 b 3 0 + (-8 * (Real.pi : ℂ) ^ 2 * (b.kBar : ℂ)) +
        (-8 * (Real.pi : ℂ) ^ 2 * (b.kBar : ℂ)) := by
  rw [Matrix.map_apply, winklerJ_eq_of]
  simp only [winklerJ0_def, Matrix.of_apply, Matrix.cons_val_three, mul_zero, Real.cos_zero,
    mul_one]
  intro h
  have hcre : ((-16 * Real.pi ^ 4 * (1 + b.kBar) : ℝ) : ℂ) =
      ((-16 * Real.pi ^ 4 + -8 * Real.pi ^ 2 * b.kBar + -8 * Real.pi ^ 2 * b.kBar : ℝ) : ℂ) := by
    simpa [Matrix.vecHead, Matrix.vecTail] using h
  have hreal : -16 * Real.pi ^ 4 * (1 + b.kBar) =
      -16 * Real.pi ^ 4 + -8 * Real.pi ^ 2 * b.kBar + -8 * Real.pi ^ 2 * b.kBar :=
    Complex.ofReal_injective hcre
  have hpi : Real.pi ^ 2 * (Real.pi ^ 2 - 1) * b.kBar = 0 := by linarith
  have hpi_gt : 1 < Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  rcases mul_eq_zero.mp hpi with h1 | hk0
  · rcases mul_eq_zero.mp h1 with h2 | h3
    · exact (pow_ne_zero 2 Real.pi_ne_zero) h2
    · linarith
  · exact hk hk0

/-! ### 5. Physical Benchmark Instantiations -/

/-- Canonical physical modulated Winkler beam realizing dimensionless `(kBar, lambdaBar, pBar)`
via `EI = 1`, `K₀ = 16 π⁴`, `K₁ = 16 π⁴ kBar`, `P = pBar`, and `Ω = 2 π / lambdaBar` (`λ₀ = 1`). -/
noncomputable def paperWinklerBeam (kBar lambdaBar pBar : ℝ) : WinklerBeam where
  EI := 1; K0 := 16 * Real.pi ^ 4; K1 := 16 * Real.pi ^ 4 * kBar
  P := pBar; Ω := 2 * Real.pi / lambdaBar

/-- Physicality of `paperWinklerBeam` whenever `0 < lambdaBar`. -/
theorem paperWinklerBeam_isPhysical (kBar lambdaBar pBar : ℝ) (hlam : 0 < lambdaBar) :
    (paperWinklerBeam kBar lambdaBar pBar).IsPhysical :=
  ⟨one_pos, mul_pos (by positivity) (pow_pos Real.pi_pos 4), div_pos Real.two_pi_pos hlam⟩

/-- Exact unmodulated wavelength `λ₀ = 1` for `paperWinklerBeam`. -/
@[simp] theorem paperWinklerBeam_lambda0 (kBar lambdaBar pBar : ℝ) :
    (paperWinklerBeam kBar lambdaBar pBar).lambda0 = 1 := by
  have hpow : (1 / (16 * Real.pi ^ 4) : ℝ) = (1 / (2 * Real.pi)) ^ 4 := by ring
  have hpos : 0 < (1 / (2 * Real.pi) : ℝ) := div_pos one_pos Real.two_pi_pos
  rw [WinklerBeam.lambda0_def, paperWinklerBeam, hpow,
    ← Real.rpow_natCast (1 / (2 * Real.pi)) 4, ← Real.rpow_mul hpos.le]
  norm_num; field_simp [Real.pi_ne_zero]

/-- Exact dimensionless modulation amplitude `kBar` for `paperWinklerBeam`. -/
@[simp] theorem paperWinklerBeam_kBar (kBar lambdaBar pBar : ℝ) :
    (paperWinklerBeam kBar lambdaBar pBar).kBar = kBar := by
  rw [WinklerBeam.kBar_def, paperWinklerBeam]; field_simp [Real.pi_ne_zero]

private lemma paperWinklerBeam_sqrt (kBar lambdaBar pBar : ℝ) :
    Real.sqrt ((paperWinklerBeam kBar lambdaBar pBar).K0 *
      (paperWinklerBeam kBar lambdaBar pBar).EI) = 4 * Real.pi ^ 2 := by
  dsimp only [paperWinklerBeam]
  rw [mul_one, show (16 * Real.pi ^ 4 : ℝ) = (4 * Real.pi ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- Exact dimensionless axial load `pBar` for `paperWinklerBeam`. -/
@[simp] theorem paperWinklerBeam_pBar (kBar lambdaBar pBar : ℝ) :
    (paperWinklerBeam kBar lambdaBar pBar).pBar = pBar := by
  rw [WinklerBeam.pBar_def, paperWinklerBeam_sqrt]; dsimp only [paperWinklerBeam]
  field_simp [Real.pi_ne_zero]

/-- Exact unmodulated critical load `P_cr = 8 π²` for `paperWinklerBeam`. -/
@[simp] theorem paperWinklerBeam_pCritUnmod (kBar lambdaBar pBar : ℝ) :
    (paperWinklerBeam kBar lambdaBar pBar).pCritUnmod = 8 * Real.pi ^ 2 := by
  rw [WinklerBeam.pCritUnmod_def, paperWinklerBeam_sqrt]; ring

/-- Exact dimensionless modulation frequency `Ω̄ = 2 π / lambdaBar` for `paperWinklerBeam`. -/
@[simp] theorem paperWinklerBeam_omegaBar (kBar lambdaBar pBar : ℝ) :
    (paperWinklerBeam kBar lambdaBar pBar).omegaBar = 2 * Real.pi / lambdaBar := by
  rw [WinklerBeam.omegaBar_def, paperWinklerBeam_lambda0, mul_one]; rfl

/-- Exact dimensionless modulation wavelength `lambdaBar` when `lambdaBar ≠ 0`. -/
theorem paperWinklerBeam_lambdaBar (kBar lambdaBar pBar : ℝ) (hlam : lambdaBar ≠ 0) :
    (paperWinklerBeam kBar lambdaBar pBar).lambdaBar = lambdaBar := by
  rw [WinklerBeam.lambdaBar_def, WinklerBeam.wavelength_def, paperWinklerBeam_lambda0]
  dsimp only [paperWinklerBeam]; field_simp [Real.pi_ne_zero, hlam]

private theorem paperWinklerBeam_regime_spec {kBar lambdaBar pBar : ℝ}
    (hk : kBar ∈ Set.Icc (0 : ℝ) 0.5) (hl : lambdaBar ∈ Set.Icc (0.01 : ℝ) 2) (t₀ : ℝ) :
    let b := paperWinklerBeam kBar lambdaBar pBar
    b.IsPhysical ∧ b.lambda0 = 1 ∧ b.kBar = kBar ∧ b.lambdaBar = lambdaBar ∧ b.pBar = pBar ∧
      b.lambdaBar ∈ Set.Icc (0.01 : ℝ) 2 ∧ b.kBar ∈ Set.Icc (0 : ℝ) 0.5 ∧
      (∀ xBar : ℝ, (winklerJ b xBar).map Complex.ofReal =
        ODE.hillFourierEval {-1, 0, 1} (winklerJMode b) b.omegaBar xBar) ∧
      (TauCeti.monodromyOp (winklerJ b) lambdaBar t₀).det = 1 := by
  intro b
  have hlam : 0 < lambdaBar := by linarith [hl.1]
  have hphys : b.IsPhysical := paperWinklerBeam_isPhysical _ _ _ hlam
  have hlbar : b.lambdaBar = lambdaBar := paperWinklerBeam_lambdaBar _ _ _ hlam.ne'
  refine ⟨hphys, paperWinklerBeam_lambda0 _ _ _, paperWinklerBeam_kBar _ _ _, hlbar,
    paperWinklerBeam_pBar _ _ _, hlbar ▸ hl, (paperWinklerBeam_kBar _ _ _).symm ▸ hk,
    fun xBar ↦ winklerJ_eq_hillFourierEval b xBar, ?_⟩
  rw [← hlbar]; exact det_monodromy_winkler_lambdaBar_eq_one (b.omegaBar_ne_zero hphys) t₀

/-- **Quasiperiodic benchmark geometry** `(K̄, λ̄, P̄_cr) = (0.4, 0.42, 0.98 · 8 π²)`. -/
theorem paperWinklerBeam_quasiperiodic_regime (t₀ : ℝ) :
    let b := paperWinklerBeam 0.4 0.42 (0.98 * 8 * Real.pi ^ 2)
    b.IsPhysical ∧ b.lambda0 = 1 ∧ b.kBar = 0.4 ∧ b.lambdaBar = 0.42 ∧
      b.pBar = 0.98 * 8 * Real.pi ^ 2 ∧
      b.lambdaBar ∈ Set.Icc (0.01 : ℝ) 2 ∧ b.kBar ∈ Set.Icc (0 : ℝ) 0.5 ∧
      (∀ xBar : ℝ, (winklerJ b xBar).map Complex.ofReal =
        ODE.hillFourierEval {-1, 0, 1} (winklerJMode b) b.omegaBar xBar) ∧
      (TauCeti.monodromyOp (winklerJ b) 0.42 t₀).det = 1 :=
  paperWinklerBeam_regime_spec ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ t₀

/-- **Period-doubled lock-in benchmark geometry** `(K̄, λ̄, P̄_cr) = (0.4, 0.57, 0.90 · 8 π²)`. -/
theorem paperWinklerBeam_lockIn_regime (t₀ : ℝ) :
    let b := paperWinklerBeam 0.4 0.57 (0.90 * 8 * Real.pi ^ 2)
    b.IsPhysical ∧ b.lambda0 = 1 ∧ b.kBar = 0.4 ∧ b.lambdaBar = 0.57 ∧
      b.pBar = 0.90 * 8 * Real.pi ^ 2 ∧
      b.lambdaBar ∈ Set.Icc (0.01 : ℝ) 2 ∧ b.kBar ∈ Set.Icc (0 : ℝ) 0.5 ∧
      (∀ xBar : ℝ, (winklerJ b xBar).map Complex.ofReal =
        ODE.hillFourierEval {-1, 0, 1} (winklerJMode b) b.omegaBar xBar) ∧
      (TauCeti.monodromyOp (winklerJ b) 0.57 t₀).det = 1 :=
  paperWinklerBeam_regime_spec ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ t₀

/-- **Rational `3`-subharmonic unmodulated benchmark** `(K̄, λ̄, P̄) = (0, 1 / 3, 8 π²)`: admits
the `1`-periodic (`3 λ̄`-periodic) critical mode `x ↦ cos(2 π x)` while `winklerJ` is
`(1 / 3)`-periodic with unit monodromy determinant. -/
theorem paperWinklerBeam_unmod_subharmonic_regime (t₀ : ℝ) :
    let b := paperWinklerBeam 0 (1 / 3) (8 * Real.pi ^ 2)
    b.IsPhysical ∧ b.K1 = 0 ∧ b.kBar = 0 ∧ b.lambda0 = 1 ∧ b.lambdaBar = 1 / 3 ∧
      b.pBar = 8 * Real.pi ^ 2 ∧ b.P = b.pCritUnmod ∧
      Function.Periodic (fun x ↦ Real.cos (2 * Real.pi * x)) (3 * b.lambdaBar) ∧
      IsWinklerSol b (fun x ↦ Real.cos (2 * Real.pi * x)) ∧
      IsNondimWinklerSol b (fun xBar ↦ Real.cos (2 * Real.pi * xBar)) ∧
      (TauCeti.monodromyOp (winklerJ b) (1 / 3) t₀).det = 1 := by
  intro b
  have hphys : b.IsPhysical := paperWinklerBeam_isPhysical _ _ _ (by norm_num)
  have hK1 : b.K1 = 0 := by simp [b, paperWinklerBeam]
  have hl0 : b.lambda0 = 1 := paperWinklerBeam_lambda0 _ _ _
  have hlbar : b.lambdaBar = 1 / 3 := paperWinklerBeam_lambdaBar _ _ _ (by norm_num)
  have hP : b.P = b.pCritUnmod := by rw [paperWinklerBeam_pCritUnmod]; rfl
  have hsol := unmod_exists_bounded_periodic_sol_at_pCritUnmod hphys.1 hphys.2.1 hK1 hP
  have hy_eq : (fun x ↦ Real.cos (2 * Real.pi * x / b.lambda0)) =
      (fun x ↦ Real.cos (2 * Real.pi * x)) := by ext x; rw [hl0, div_one]
  refine ⟨hphys, hK1, paperWinklerBeam_kBar _ _ _, hl0, hlbar, paperWinklerBeam_pBar _ _ _, hP,
    ?_, hy_eq ▸ hsol.2.2.2.2.1, hsol.2.2.2.2.2.2.2.2.1, ?_⟩
  · rw [hlbar, show (3 : ℝ) * (1 / 3) = 1 by norm_num]; exact hsol.2.2.2.2.2.2.2.1
  · rw [← hlbar]; exact det_monodromy_winkler_lambdaBar_eq_one (b.omegaBar_ne_zero hphys) t₀

end Papers.arxiv_2509_01805
