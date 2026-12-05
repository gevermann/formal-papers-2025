module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on
   Complex Domains with Cartesian Meshes", arXiv:2501.17106 (arXiv:2501.17106v1),
   https://arxiv.org/abs/2501.17106, DOI: https://doi.org/10.1007/s10915-016-0188-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Compressible 1D and 2D Euler Equations and Shock-Obstacle Benchmarks

Formalization of the one- and two-dimensional compressible Euler gas-dynamics models and
shock/obstacle boundary-value benchmarks in Sections 5.1.3 and 5.2.2–5.2.5 of
`arXiv:2501.17106v1` (Baeza–Mulet–Zorío) under standard Lean axioms, together with canonical
carrier bridges to `PaperLib.Analysis.CompressibleEuler`:

1. **1D Euler equations and two-blast-wave problem** (`Section 5.1.3`):
   ideal-gas equation of state, physical flux, exact bridges to `CompressibleEuler` (`d = 1`),
   solid-wall reflection symmetry, exact Fréchet Jacobian and strict hyperbolicity
   (`v - c < v < v + c`), and physical admissibility of the Woodward–Colella two-blast-wave
   initial condition.
2. **2D Euler equations and complex-domain benchmarks** (`Sections 5.2.2–5.2.5`):
   2D Euler fluxes, exact bridges to `CompressibleEuler` (`d = 2`), frame-rotation equivariance,
   arbitrary unit-normal solid-wall reflection and normal-flux reversal, Double Mach Reflection
   initial states with exact Mach 10 Rankine–Hugoniot jump and `CompressibleEuler` normal-shock
   density/pressure ratios, circular obstacle outward unit normals, and steady-state supersonic
   inflow past a `20°` solid triangle wedge.

## Main declarations

- **1D Euler (`Section 5.1.3`)**: `euler1DVel`, `euler1DPressure`, `euler1DFlux`,
  `euler1DAdmissible`, `euler1DSoundSpeed`, `euler1DReflect`, `euler1DFromPrimitive`,
  `euler1DPressure_eq_eulerPressureOfCons`, `euler1DFlux_eq_eulerFlux`,
  `euler1DAdmissible_iff_mem_eulerAdmissibleSet`, `euler1DFlux_reflect`,
  `euler1D_characteristicSpeeds_lt`, `euler1DJacobian`, `hasFDerivAt_euler1DFlux`,
  `euler1DJacobian_eigenvalues`, `blastWaveLeft`, `blastWaveMiddle`, `blastWaveRight`,
  `blastWaveInitial`, `blastWaveInitial_admissible`.
- **2D Euler (`Sections 5.2.2–5.2.5`)**: `euler2DVelX`, `euler2DVelY`, `euler2DPressure`,
  `euler2DFluxX`, `euler2DFluxY`, `euler2DAdmissible`, `euler2DSoundSpeed`, `euler2DRotate`,
  `euler2DReflect`, `euler2DFromPrimitive`, `euler2DPressure_eq_eulerPressureOfCons`,
  `euler2DFluxX_eq_eulerFlux`, `euler2DFluxY_eq_eulerFlux`,
  `euler2DAdmissible_iff_mem_eulerAdmissibleSet`, `euler2DFluxX_rotate`, `euler2DFluxY_rotate`,
  `euler2DReflect_involutive`, `euler2DNormalFlux_reflect`,
  `euler2DReflect_eq_self_normal_flux_zero`, `dmrLeftState`, `dmrRightState`, `dmrInitial`,
  `dmrInitial_admissible`, `dmr_rankineHugoniot`, `dmr_normalShock_ratios`, `circleUnitNormal`,
  `norm_circleUnitNormal`, `euler2DNormalFlux_reflect_circleUnitNormal`, `triangleHalfAngle`,
  `triangleSupersonicState`, `triangleSupersonicState_mach`, `triangleSupersonicState_supersonic`.

## Source correspondence

- `weights_open.tex` (`arXiv:2501.17106v1`):
  Section 5.1.3 and Sections 5.2.2–5.2.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17106

private lemma fin3_eq {f g : Fin 3 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    f = g := by ext i; fin_cases i <;> assumption

private lemma fin4_eq {f g : Fin 4 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by ext i; fin_cases i <;> assumption

/-! ### 1. 1D Euler Equations and Two-Blast-Wave Benchmark -/

section Euler1D

/-- Velocity $v = (\rho v) / \rho$ of a 1D Euler conserved state. -/
noncomputable def euler1DVel (U : Fin 3 → ℝ) : ℝ := U 1 / U 0
/-- Ideal-gas pressure $p = (\gamma - 1)(E - \frac{1}{2}(\rho v)^2 / \rho)$ for 1D Euler. -/
noncomputable def euler1DPressure (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (U 2 - (1 / 2) * (U 1 ^ 2 / U 0))
/-- Physical flux $f(U)$ of the 1D Euler equations. -/
noncomputable def euler1DFlux (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i.1 with
  | 0 => U 1 | 1 => euler1DPressure γ U + U 1 ^ 2 / U 0
  | _ => euler1DVel U * (U 2 + euler1DPressure γ U)
/-- Physical admissibility of a 1D Euler state: positive density and positive pressure. -/
def euler1DAdmissible (γ : ℝ) (U : Fin 3 → ℝ) : Prop := 0 < U 0 ∧ 0 < euler1DPressure γ U
/-- Speed of sound $c = \sqrt{\gamma p / \rho}$ for a 1D Euler state. -/
noncomputable def euler1DSoundSpeed (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (γ * euler1DPressure γ U / U 0)
/-- Solid-wall reflection involution `(ρ, ρv, E) ↦ (ρ, -ρv, E)` for 1D Euler. -/
def euler1DReflect (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i.1 with | 0 => U 0 | 1 => -U 1 | _ => U 2
/-- Conserved 1D Euler state from primitive variables `(ρ, v, p)`. -/
noncomputable def euler1DFromPrimitive (γ ρ v p : ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i.1 with | 0 => ρ | 1 => ρ * v | _ => p / (γ - 1) + (1 / 2) * ρ * v ^ 2

theorem euler1DVel_def (U : Fin 3 → ℝ) : euler1DVel U = U 1 / U 0 := by rfl
theorem euler1DPressure_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DPressure γ U = (γ - 1) * (U 2 - (1 / 2) * (U 1 ^ 2 / U 0)) := by rfl
theorem euler1DFlux_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U = fun i ↦ match i.1 with
      | 0 => U 1 | 1 => euler1DPressure γ U + U 1 ^ 2 / U 0
      | _ => euler1DVel U * (U 2 + euler1DPressure γ U) := by rfl
theorem euler1DAdmissible_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DAdmissible γ U = (0 < U 0 ∧ 0 < euler1DPressure γ U) := by rfl
theorem euler1DSoundSpeed_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DSoundSpeed γ U = Real.sqrt (γ * euler1DPressure γ U / U 0) := by rfl
theorem euler1DReflect_def (U : Fin 3 → ℝ) :
    euler1DReflect U = fun i ↦ match i.1 with | 0 => U 0 | 1 => -U 1 | _ => U 2 := by rfl
theorem euler1DFromPrimitive_def (γ ρ v p : ℝ) :
    euler1DFromPrimitive γ ρ v p =
      fun i ↦ match i.1 with | 0 => ρ | 1 => ρ * v | _ => p / (γ - 1) + (1 / 2) * ρ * v ^ 2 := by
  rfl

@[simp, grind =] theorem euler1DFlux_zero (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U 0 = U 1 := by rfl
@[simp, grind =] theorem euler1DFlux_one (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U 1 = euler1DPressure γ U + U 1 ^ 2 / U 0 := by rfl
@[simp, grind =] theorem euler1DFlux_two (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U 2 = euler1DVel U * (U 2 + euler1DPressure γ U) := by rfl
@[simp, grind =] theorem euler1DAdmissible_iff {γ : ℝ} {U : Fin 3 → ℝ} :
    euler1DAdmissible γ U ↔ 0 < U 0 ∧ 0 < euler1DPressure γ U := by rfl
@[simp, grind =] theorem euler1DReflect_zero (U : Fin 3 → ℝ) : euler1DReflect U 0 = U 0 := by rfl
@[simp, grind =] theorem euler1DReflect_one (U : Fin 3 → ℝ) : euler1DReflect U 1 = -U 1 := by rfl
@[simp, grind =] theorem euler1DReflect_two (U : Fin 3 → ℝ) : euler1DReflect U 2 = U 2 := by rfl
@[simp, grind =] theorem euler1DFromPrimitive_zero (γ ρ v p : ℝ) :
    euler1DFromPrimitive γ ρ v p 0 = ρ := by rfl
@[simp, grind =] theorem euler1DFromPrimitive_one (γ ρ v p : ℝ) :
    euler1DFromPrimitive γ ρ v p 1 = ρ * v := by rfl
@[simp, grind =] theorem euler1DFromPrimitive_two (γ ρ v p : ℝ) :
    euler1DFromPrimitive γ ρ v p 2 = p / (γ - 1) + (1 / 2) * ρ * v ^ 2 := by rfl

/-- Agreement of `euler1DPressure` with `CompressibleEuler.eulerPressureOfCons` under
`CompressibleEuler.finToCons` (`d = 1`). -/
theorem euler1DPressure_eq_eulerPressureOfCons (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DPressure γ U =
      CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons U) := by
  rw [euler1DPressure_def, CompressibleEuler.eulerPressureOfCons_def,
    CompressibleEuler.finToCons_fst, CompressibleEuler.finToCons_energy,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp only [CompressibleEuler.finToCons_momentum_apply, Real.norm_eq_abs, sq_abs]
  change (γ - 1) * (U 2 - 1 / 2 * (U 1 ^ 2 / U 0)) = (γ - 1) * (U 2 - U 1 ^ 2 / (2 * U 0))
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Agreement of `euler1DFlux` with `CompressibleEuler.eulerFlux` (`d = 1`). -/
theorem euler1DFlux_eq_eulerFlux (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U = CompressibleEuler.consToFin
      (CompressibleEuler.eulerFlux γ 0 (CompressibleEuler.finToCons U)) := by
  refine fin3_eq ?_ ?_ ?_
  · rw [euler1DFlux_zero, CompressibleEuler.consToFin_zero_idx,
      CompressibleEuler.eulerFlux_fst]; rfl
  · change euler1DFlux γ U 1 = CompressibleEuler.consToFin _ (0 : Fin 1).castSucc.succ
    simp only [euler1DFlux_one, CompressibleEuler.consToFin_momentum_idx,
      CompressibleEuler.eulerFlux_momentum, ← euler1DPressure_eq_eulerPressureOfCons,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul]
    change euler1DPressure γ U + U 1 ^ 2 / U 0 = U 1 / U 0 * U 1 + euler1DPressure γ U * 1
    simp only [div_eq_mul_inv]; ring
  · change euler1DFlux γ U 2 = CompressibleEuler.consToFin _ (Fin.last 2)
    rw [euler1DFlux_two, euler1DVel_def, CompressibleEuler.consToFin_last_idx,
      CompressibleEuler.eulerFlux_energy, ← euler1DPressure_eq_eulerPressureOfCons]
    exact mul_comm _ _

/-- Equivalence between `euler1DAdmissible` and membership in
`CompressibleEuler.eulerAdmissibleSet 1` when `1 < γ`. -/
theorem euler1DAdmissible_iff_mem_eulerAdmissibleSet {γ : ℝ} (hγ : 1 < γ) (U : Fin 3 → ℝ) :
    euler1DAdmissible γ U ↔
      CompressibleEuler.finToCons U ∈ CompressibleEuler.eulerAdmissibleSet 1 := by
  rw [euler1DAdmissible_iff, euler1DPressure_eq_eulerPressureOfCons,
    CompressibleEuler.eulerPressureOfCons_def, CompressibleEuler.mem_eulerAdmissibleSet_iff,
    CompressibleEuler.finToCons_fst, mul_pos_iff_of_pos_left (sub_pos.mpr hγ)]

/-- Velocity recovery on `euler1DFromPrimitive`. -/
theorem euler1DVel_fromPrimitive {ρ : ℝ} (hρ : ρ ≠ 0) (γ v p : ℝ) :
    euler1DVel (euler1DFromPrimitive γ ρ v p) = v := by
  rw [euler1DVel_def, euler1DFromPrimitive_one, euler1DFromPrimitive_zero,
    mul_div_cancel_left₀ _ hρ]

/-- Pressure recovery on `euler1DFromPrimitive`. -/
theorem euler1DPressure_fromPrimitive {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) (v p : ℝ) :
    euler1DPressure γ (euler1DFromPrimitive γ ρ v p) = p := by
  rw [euler1DPressure_def, euler1DFromPrimitive_two, euler1DFromPrimitive_one,
    euler1DFromPrimitive_zero]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hke : (ρ * v) ^ 2 / ρ = ρ * v ^ 2 := by
    rw [mul_pow, sq, mul_assoc, mul_div_cancel_left₀ _ hρ]
  rw [hke, show p / (γ - 1) + 1 / 2 * ρ * v ^ 2 - 1 / 2 * (ρ * v ^ 2) = p / (γ - 1) by ring,
    mul_div_cancel₀ _ hγ1]

/-- Admissibility of `euler1DFromPrimitive` when `0 < ρ` and `0 < p`. -/
theorem euler1DAdmissible_fromPrimitive {γ ρ p : ℝ} (hγ : γ ≠ 1) (hρ : 0 < ρ) (hp : 0 < p)
    (v : ℝ) : euler1DAdmissible γ (euler1DFromPrimitive γ ρ v p) := by
  refine ⟨hρ, ?_⟩; rw [euler1DPressure_fromPrimitive hγ hρ.ne']; exact hp

@[simp, grind =] theorem euler1DReflect_involutive (U : Fin 3 → ℝ) :
    euler1DReflect (euler1DReflect U) = U := by exact fin3_eq (by simp) (by simp) (by simp)
@[simp, grind =] theorem euler1DVel_reflect (U : Fin 3 → ℝ) :
    euler1DVel (euler1DReflect U) = -euler1DVel U := by
  rw [euler1DVel_def, euler1DVel_def, euler1DReflect_one, euler1DReflect_zero, neg_div]
@[simp, grind =] theorem euler1DPressure_reflect (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DPressure γ (euler1DReflect U) = euler1DPressure γ U := by simp [euler1DPressure_def]
/-- Physical admissibility invariance under 1D wall reflection. -/
@[grind =] theorem euler1DAdmissible_reflect (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DAdmissible γ (euler1DReflect U) ↔ euler1DAdmissible γ U := by simp

/-- 1D Euler wall-reflection flux identity $f(R U) = -R(f(U))$. -/
theorem euler1DFlux_reflect (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ (euler1DReflect U) = -euler1DReflect (euler1DFlux γ U) := by
  exact fin3_eq (by simp) (by simp) (by simp [neg_mul])

/-- Positive sound speed on physically admissible 1D Euler states. -/
theorem euler1DSoundSpeed_pos {γ : ℝ} (hγ : 0 < γ) {U : Fin 3 → ℝ}
    (hU : euler1DAdmissible γ U) : 0 < euler1DSoundSpeed γ U := by
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hγ hU.2) hU.1)

/-- Strict separation of characteristic speeds $v - c < v < v + c$ on admissible 1D states. -/
theorem euler1D_characteristicSpeeds_lt {γ : ℝ} (hγ : 0 < γ) {U : Fin 3 → ℝ}
    (hU : euler1DAdmissible γ U) :
    euler1DVel U - euler1DSoundSpeed γ U < euler1DVel U ∧
      euler1DVel U < euler1DVel U + euler1DSoundSpeed γ U := by
  let hc := euler1DSoundSpeed_pos hγ hU; exact ⟨sub_lt_self _ hc, lt_add_of_pos_right _ hc⟩

/-- Analytical Jacobian linear map $A(U)$ of the 1D Euler flux at `U`. -/
noncomputable def euler1DJacobian (γ : ℝ) (U : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  let v := euler1DVel U
  let H := (U 2 + euler1DPressure γ U) / U 0
  let p := fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  ContinuousLinearMap.pi fun i ↦ match i.1 with
  | 0 => p 1
  | 1 => ((γ - 3) / 2 * v ^ 2) • p 0 + ((3 - γ) * v) • p 1 + (γ - 1) • p 2
  | _ => (v * ((γ - 1) / 2 * v ^ 2 - H)) • p 0 + (H - (γ - 1) * v ^ 2) • p 1 + (γ * v) • p 2

/-- Fréchet differentiability of `euler1DFlux γ` at `U` (`U 0 ≠ 0`) with derivative
`euler1DJacobian γ U`. -/
theorem hasFDerivAt_euler1DFlux (γ : ℝ) {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt (euler1DFlux γ) (euler1DJacobian γ U) U := by
  dsimp only [euler1DJacobian]
  change HasFDerivAt (fun W i ↦ euler1DFlux γ W i) _ U
  rw [hasFDerivAt_pi]
  let p := fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have h0 : HasFDerivAt (fun W : Fin 3 → ℝ ↦ W 0) (p 0) U := (p 0).hasFDerivAt
  have h1 : HasFDerivAt (fun W : Fin 3 → ℝ ↦ W 1) (p 1) U := (p 1).hasFDerivAt
  have h2 : HasFDerivAt (fun W : Fin 3 → ℝ ↦ W 2) (p 2) U := (p 2).hasFDerivAt
  have hinv : HasFDerivAt (fun W : Fin 3 → ℝ ↦ (W 0)⁻¹) ((-(U 0 ^ 2)⁻¹) • p 0) U := by
    refine ((hasFDerivAt_inv hρ).comp U h0).congr_fderiv ?_
    ext W; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring
  have hdiv : HasFDerivAt (fun W : Fin 3 → ℝ ↦ W 1 ^ 2 / W 0)
      ((2 * U 1 / U 0) • p 1 - (U 1 ^ 2 / U 0 ^ 2) • p 0) U := by
    refine (((h1.pow 2).fun_mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun W ↦ div_eq_mul_inv (W 1 ^ 2) (W 0))).congr_fderiv ?_
    ext W; simp [smul_smul]; field_simp [hρ]; ring
  have hv : HasFDerivAt euler1DVel ((U 0)⁻¹ • p 1 - (U 1 / U 0 ^ 2) • p 0) U := by
    refine ((h1.fun_mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun W ↦ div_eq_mul_inv (W 1) (W 0))).congr_fderiv ?_
    ext W; simp [smul_smul]; field_simp [hρ]; ring
  have hp : HasFDerivAt (euler1DPressure γ)
      ((γ - 1) • (p 2 - (1 / 2 : ℝ) • ((2 * U 1 / U 0) • p 1 - (U 1 ^ 2 / U 0 ^ 2) • p 0))) U :=
    (h2.sub (hdiv.const_mul (1 / 2))).const_mul (γ - 1)
  intro i; fin_cases i
  · exact h1
  · refine (hp.add hdiv).congr_fderiv (by ext W; simp [p, euler1DVel_def]; field_simp [hρ]; ring)
  · refine (hv.fun_mul (h2.add hp)).congr_fderiv ?_
    ext W; simp [p, euler1DVel_def, euler1DPressure_def]; field_simp [hρ]; ring

/-- The speeds `v - c`, `v`, and `v + c` are genuine eigenvalues of `euler1DJacobian γ U` with
nonzero eigenvectors whenever `0 < γ` and `euler1DAdmissible γ U`. -/
theorem euler1DJacobian_eigenvalues {γ : ℝ} (hγ : 0 < γ) {U : Fin 3 → ℝ}
    (hU : euler1DAdmissible γ U) :
    let v := euler1DVel U
    let c := euler1DSoundSpeed γ U
    let H := (U 2 + euler1DPressure γ U) / U 0
    let r1 : Fin 3 → ℝ := fun i ↦ match i.1 with | 0 => 1 | 1 => v - c | _ => H - v * c
    let r2 : Fin 3 → ℝ := fun i ↦ match i.1 with | 0 => 1 | 1 => v | _ => v ^ 2 / 2
    let r3 : Fin 3 → ℝ := fun i ↦ match i.1 with | 0 => 1 | 1 => v + c | _ => H + v * c
    r1 ≠ 0 ∧ euler1DJacobian γ U r1 = (v - c) • r1 ∧
    r2 ≠ 0 ∧ euler1DJacobian γ U r2 = v • r2 ∧
    r3 ≠ 0 ∧ euler1DJacobian γ U r3 = (v + c) • r3 := by
  dsimp only
  have hρ : U 0 ≠ 0 := hU.1.ne'
  set v := euler1DVel U; set c := euler1DSoundSpeed γ U
  set H := (U 2 + euler1DPressure γ U) / U 0
  have hc2 : c ^ 2 = γ * euler1DPressure γ U / U 0 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hγ.le hU.2.le) hU.1.le)
  have hH : (γ - 1) * H = c ^ 2 + (γ - 1) * (v ^ 2 / 2) := by
    dsimp only [H, v]; rw [hc2, euler1DPressure_def, euler1DVel_def]; field_simp [hρ]; ring
  refine ⟨fun h ↦ one_ne_zero (congrFun h 0),
    fin3_eq (by simp [euler1DJacobian, v, c, H]) ?_ ?_,
    fun h ↦ one_ne_zero (congrFun h 0),
    fin3_eq (by simp [euler1DJacobian, v]) (by simp [euler1DJacobian, v]; ring)
      (by simp [euler1DJacobian, v]; ring),
    fun h ↦ one_ne_zero (congrFun h 0),
    fin3_eq (by simp [euler1DJacobian, v, c, H]) ?_ ?_⟩ <;>
    (dsimp only [euler1DJacobian]; simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.smul_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two])
  · linear_combination hH
  · linear_combination v * hH
  · linear_combination hH
  · linear_combination v * hH

/-- Left state `(1, 0, 2500)` of the two-blast-wave test at `γ = 7 / 5`. -/
noncomputable def blastWaveLeft : Fin 3 → ℝ := euler1DFromPrimitive (7 / 5) 1 0 1000
/-- Middle state `(1, 0, 1 / 40)` of the two-blast-wave test at `γ = 7 / 5`. -/
noncomputable def blastWaveMiddle : Fin 3 → ℝ := euler1DFromPrimitive (7 / 5) 1 0 (1 / 100)
/-- Right state `(1, 0, 250)` of the two-blast-wave test at `γ = 7 / 5`. -/
noncomputable def blastWaveRight : Fin 3 → ℝ := euler1DFromPrimitive (7 / 5) 1 0 100
/-- Piecewise-constant initial condition for the 1D Euler two-blast-wave test on `(0, 1)`. -/
noncomputable def blastWaveInitial (x : ℝ) : Fin 3 → ℝ :=
  if x < 1 / 10 then blastWaveLeft else if x < 9 / 10 then blastWaveMiddle else blastWaveRight

theorem blastWaveLeft_def : blastWaveLeft = euler1DFromPrimitive (7 / 5) 1 0 1000 := by rfl
theorem blastWaveMiddle_def :
    blastWaveMiddle = euler1DFromPrimitive (7 / 5) 1 0 (1 / 100) := by rfl
theorem blastWaveRight_def : blastWaveRight = euler1DFromPrimitive (7 / 5) 1 0 100 := by rfl
theorem blastWaveInitial_def (x : ℝ) : blastWaveInitial x = if x < 1 / 10 then blastWaveLeft
    else if x < 9 / 10 then blastWaveMiddle else blastWaveRight := by rfl

/-- Every point of `blastWaveInitial` is physically admissible at `γ = 7 / 5`. -/
theorem blastWaveInitial_admissible (x : ℝ) : euler1DAdmissible (7 / 5) (blastWaveInitial x) := by
  rw [blastWaveInitial_def]
  split_ifs <;> exact euler1DAdmissible_fromPrimitive (by norm_num) (by norm_num) (by norm_num) 0

end Euler1D

/-! ### 2. 2D Euler Equations, Double Mach Reflection, Circles, and Triangle -/

section Euler2D

/-- Horizontal velocity $v^x = (\rho v^x) / \rho$ of a 2D Euler conserved state. -/
noncomputable def euler2DVelX (U : Fin 4 → ℝ) : ℝ := U 1 / U 0
/-- Vertical velocity $v^y = (\rho v^y) / \rho$ of a 2D Euler conserved state. -/
noncomputable def euler2DVelY (U : Fin 4 → ℝ) : ℝ := U 2 / U 0
/-- Ideal-gas pressure $p = (\gamma - 1)(E - \frac{1}{2}((\rho v^x)^2 + (\rho v^y)^2) / \rho)$. -/
noncomputable def euler2DPressure (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  (γ - 1) * (U 3 - (1 / 2) * ((U 1 ^ 2 + U 2 ^ 2) / U 0))
/-- Horizontal 2D Euler physical flux $f(U)$. -/
noncomputable def euler2DFluxX (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ match i.1 with
  | 0 => U 1 | 1 => euler2DPressure γ U + U 1 ^ 2 / U 0
  | 2 => (U 1 * U 2) / U 0 | _ => (U 1 / U 0) * (U 3 + euler2DPressure γ U)
/-- Vertical 2D Euler physical flux $g(U)$. -/
noncomputable def euler2DFluxY (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ match i.1 with
  | 0 => U 2 | 1 => (U 1 * U 2) / U 0
  | 2 => euler2DPressure γ U + U 2 ^ 2 / U 0 | _ => (U 2 / U 0) * (U 3 + euler2DPressure γ U)
/-- Physical admissibility of a 2D Euler state: positive density and positive pressure. -/
def euler2DAdmissible (γ : ℝ) (U : Fin 4 → ℝ) : Prop := 0 < U 0 ∧ 0 < euler2DPressure γ U
/-- Speed of sound $c = \sqrt{\gamma p / \rho}$ for a 2D Euler state. -/
noncomputable def euler2DSoundSpeed (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (γ * euler2DPressure γ U / U 0)
/-- Frame rotation of a 2D Euler conserved state into the frame with x-axis `(cos θ, sin θ)`. -/
noncomputable def euler2DRotate (θ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ match i.1 with
  | 0 => U 0 | 1 => Real.cos θ * U 1 + Real.sin θ * U 2
  | 2 => -Real.sin θ * U 1 + Real.cos θ * U 2 | _ => U 3
/-- Wall-normal momentum reflection across the hyperplane orthogonal to `n`. -/
def euler2DReflect (n : EuclideanSpace ℝ (Fin 2)) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let mn := U 1 * n 0 + U 2 * n 1
  fun i ↦ match i.1 with
  | 0 => U 0 | 1 => U 1 - 2 * mn * n 0 | 2 => U 2 - 2 * mn * n 1 | _ => U 3
/-- Conserved 2D Euler state from primitive variables `(ρ, v^x, v^y, p)`. -/
noncomputable def euler2DFromPrimitive (γ ρ vx vy p : ℝ) : Fin 4 → ℝ :=
  fun i ↦ match i.1 with
  | 0 => ρ | 1 => ρ * vx | 2 => ρ * vy
  | _ => p / (γ - 1) + (1 / 2) * ρ * (vx ^ 2 + vy ^ 2)

theorem euler2DVelX_def (U : Fin 4 → ℝ) : euler2DVelX U = U 1 / U 0 := by rfl
theorem euler2DVelY_def (U : Fin 4 → ℝ) : euler2DVelY U = U 2 / U 0 := by rfl
theorem euler2DPressure_def (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DPressure γ U = (γ - 1) * (U 3 - (1 / 2) * ((U 1 ^ 2 + U 2 ^ 2) / U 0)) := by rfl
theorem euler2DFluxX_def (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ U = fun i ↦ match i.1 with
      | 0 => U 1 | 1 => euler2DPressure γ U + U 1 ^ 2 / U 0
      | 2 => (U 1 * U 2) / U 0 | _ => (U 1 / U 0) * (U 3 + euler2DPressure γ U) := by rfl
theorem euler2DFluxY_def (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ U = fun i ↦ match i.1 with
      | 0 => U 2 | 1 => (U 1 * U 2) / U 0 | 2 => euler2DPressure γ U + U 2 ^ 2 / U 0
      | _ => (U 2 / U 0) * (U 3 + euler2DPressure γ U) := by rfl
theorem euler2DAdmissible_def (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DAdmissible γ U = (0 < U 0 ∧ 0 < euler2DPressure γ U) := by rfl
theorem euler2DSoundSpeed_def (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DSoundSpeed γ U = Real.sqrt (γ * euler2DPressure γ U / U 0) := by rfl
theorem euler2DRotate_def (θ : ℝ) (U : Fin 4 → ℝ) :
    euler2DRotate θ U = fun i ↦ match i.1 with
      | 0 => U 0 | 1 => Real.cos θ * U 1 + Real.sin θ * U 2
      | 2 => -Real.sin θ * U 1 + Real.cos θ * U 2 | _ => U 3 := by rfl
theorem euler2DReflect_def (n : EuclideanSpace ℝ (Fin 2)) (U : Fin 4 → ℝ) :
    euler2DReflect n U = fun i ↦ match i.1 with
      | 0 => U 0 | 1 => U 1 - 2 * (U 1 * n 0 + U 2 * n 1) * n 0
      | 2 => U 2 - 2 * (U 1 * n 0 + U 2 * n 1) * n 1 | _ => U 3 := by rfl
theorem euler2DFromPrimitive_def (γ ρ vx vy p : ℝ) :
    euler2DFromPrimitive γ ρ vx vy p = fun i ↦ match i.1 with
      | 0 => ρ | 1 => ρ * vx | 2 => ρ * vy
      | _ => p / (γ - 1) + (1 / 2) * ρ * (vx ^ 2 + vy ^ 2) := by rfl

@[simp, grind =] theorem euler2DFluxX_zero (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ U 0 = U 1 := by rfl
@[simp, grind =] theorem euler2DFluxX_one (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ U 1 = euler2DPressure γ U + U 1 ^ 2 / U 0 := by rfl
@[simp, grind =] theorem euler2DFluxX_two (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ U 2 = (U 1 * U 2) / U 0 := by rfl
@[simp, grind =] theorem euler2DFluxX_three (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ U 3 = (U 1 / U 0) * (U 3 + euler2DPressure γ U) := by rfl
@[simp, grind =] theorem euler2DFluxY_zero (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ U 0 = U 2 := by rfl
@[simp, grind =] theorem euler2DFluxY_one (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ U 1 = (U 1 * U 2) / U 0 := by rfl
@[simp, grind =] theorem euler2DFluxY_two (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ U 2 = euler2DPressure γ U + U 2 ^ 2 / U 0 := by rfl
@[simp, grind =] theorem euler2DFluxY_three (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ U 3 = (U 2 / U 0) * (U 3 + euler2DPressure γ U) := by rfl
@[simp, grind =] theorem euler2DAdmissible_iff {γ : ℝ} {U : Fin 4 → ℝ} :
    euler2DAdmissible γ U ↔ 0 < U 0 ∧ 0 < euler2DPressure γ U := by rfl
@[simp, grind =] theorem euler2DRotate_zero_idx (θ : ℝ) (U : Fin 4 → ℝ) :
    euler2DRotate θ U 0 = U 0 := by rfl
@[simp, grind =] theorem euler2DRotate_one_idx (θ : ℝ) (U : Fin 4 → ℝ) :
    euler2DRotate θ U 1 = Real.cos θ * U 1 + Real.sin θ * U 2 := by rfl
@[simp, grind =] theorem euler2DRotate_two_idx (θ : ℝ) (U : Fin 4 → ℝ) :
    euler2DRotate θ U 2 = -Real.sin θ * U 1 + Real.cos θ * U 2 := by rfl
@[simp, grind =] theorem euler2DRotate_three_idx (θ : ℝ) (U : Fin 4 → ℝ) :
    euler2DRotate θ U 3 = U 3 := by rfl
@[simp, grind =] theorem euler2DReflect_zero (n : EuclideanSpace ℝ (Fin 2)) (U : Fin 4 → ℝ) :
    euler2DReflect n U 0 = U 0 := by rfl
@[simp, grind =] theorem euler2DReflect_one (n : EuclideanSpace ℝ (Fin 2)) (U : Fin 4 → ℝ) :
    euler2DReflect n U 1 = U 1 - 2 * (U 1 * n 0 + U 2 * n 1) * n 0 := by rfl
@[simp, grind =] theorem euler2DReflect_two (n : EuclideanSpace ℝ (Fin 2)) (U : Fin 4 → ℝ) :
    euler2DReflect n U 2 = U 2 - 2 * (U 1 * n 0 + U 2 * n 1) * n 1 := by rfl
@[simp, grind =] theorem euler2DReflect_three (n : EuclideanSpace ℝ (Fin 2)) (U : Fin 4 → ℝ) :
    euler2DReflect n U 3 = U 3 := by rfl
@[simp, grind =] theorem euler2DFromPrimitive_zero (γ ρ vx vy p : ℝ) :
    euler2DFromPrimitive γ ρ vx vy p 0 = ρ := by rfl
@[simp, grind =] theorem euler2DFromPrimitive_one (γ ρ vx vy p : ℝ) :
    euler2DFromPrimitive γ ρ vx vy p 1 = ρ * vx := by rfl
@[simp, grind =] theorem euler2DFromPrimitive_two (γ ρ vx vy p : ℝ) :
    euler2DFromPrimitive γ ρ vx vy p 2 = ρ * vy := by rfl
@[simp, grind =] theorem euler2DFromPrimitive_three (γ ρ vx vy p : ℝ) :
    euler2DFromPrimitive γ ρ vx vy p 3 = p / (γ - 1) + (1 / 2) * ρ * (vx ^ 2 + vy ^ 2) := by rfl

/-- Agreement of `euler2DPressure` with `CompressibleEuler.eulerPressureOfCons` under
`CompressibleEuler.finToCons` (`d = 2`). -/
theorem euler2DPressure_eq_eulerPressureOfCons (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DPressure γ U =
      CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons U) := by
  rw [euler2DPressure_def, CompressibleEuler.eulerPressureOfCons_def,
    CompressibleEuler.finToCons_fst, CompressibleEuler.finToCons_energy,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [CompressibleEuler.finToCons_momentum_apply, Real.norm_eq_abs, sq_abs]
  change (γ - 1) * (U 3 - 1 / 2 * ((U 1 ^ 2 + U 2 ^ 2) / U 0)) =
    (γ - 1) * (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0))
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Agreement of `euler2DFluxX` with `CompressibleEuler.eulerFlux γ 0` (`d = 2`). -/
theorem euler2DFluxX_eq_eulerFlux (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ U = CompressibleEuler.consToFin
      (CompressibleEuler.eulerFlux γ 0 (CompressibleEuler.finToCons U)) := by
  refine fin4_eq ?_ ?_ ?_ ?_
  · rw [euler2DFluxX_zero, CompressibleEuler.consToFin_zero_idx,
      CompressibleEuler.eulerFlux_fst]; rfl
  · change euler2DFluxX γ U 1 = CompressibleEuler.consToFin _ (0 : Fin 2).castSucc.succ
    simp only [euler2DFluxX_one, CompressibleEuler.consToFin_momentum_idx,
      CompressibleEuler.eulerFlux_momentum, ← euler2DPressure_eq_eulerPressureOfCons,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul]
    change euler2DPressure γ U + U 1 ^ 2 / U 0 = U 1 / U 0 * U 1 + euler2DPressure γ U * 1
    simp only [div_eq_mul_inv]; ring
  · change euler2DFluxX γ U 2 = CompressibleEuler.consToFin _ (1 : Fin 2).castSucc.succ
    simp only [euler2DFluxX_two, CompressibleEuler.consToFin_momentum_idx,
      CompressibleEuler.eulerFlux_momentum, ← euler2DPressure_eq_eulerPressureOfCons,
      PiLp.add_apply, PiLp.smul_apply, ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul]
    change U 1 * U 2 / U 0 = U 1 / U 0 * U 2 + euler2DPressure γ U * 0
    simp only [div_eq_mul_inv]; ring
  · change euler2DFluxX γ U 3 = CompressibleEuler.consToFin _ (Fin.last 3)
    rw [euler2DFluxX_three, CompressibleEuler.consToFin_last_idx,
      CompressibleEuler.eulerFlux_energy, ← euler2DPressure_eq_eulerPressureOfCons]
    exact mul_comm _ _

/-- Agreement of `euler2DFluxY` with `CompressibleEuler.eulerFlux γ 1` (`d = 2`). -/
theorem euler2DFluxY_eq_eulerFlux (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ U = CompressibleEuler.consToFin
      (CompressibleEuler.eulerFlux γ 1 (CompressibleEuler.finToCons U)) := by
  refine fin4_eq ?_ ?_ ?_ ?_
  · rw [euler2DFluxY_zero, CompressibleEuler.consToFin_zero_idx,
      CompressibleEuler.eulerFlux_fst]; rfl
  · change euler2DFluxY γ U 1 = CompressibleEuler.consToFin _ (0 : Fin 2).castSucc.succ
    simp only [euler2DFluxY_one, CompressibleEuler.consToFin_momentum_idx,
      CompressibleEuler.eulerFlux_momentum, ← euler2DPressure_eq_eulerPressureOfCons,
      PiLp.add_apply, PiLp.smul_apply, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
      not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul]
    change U 1 * U 2 / U 0 = U 2 / U 0 * U 1 + euler2DPressure γ U * 0
    simp only [div_eq_mul_inv]; ring
  · change euler2DFluxY γ U 2 = CompressibleEuler.consToFin _ (1 : Fin 2).castSucc.succ
    simp only [euler2DFluxY_two, CompressibleEuler.consToFin_momentum_idx,
      CompressibleEuler.eulerFlux_momentum, ← euler2DPressure_eq_eulerPressureOfCons,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul]
    change euler2DPressure γ U + U 2 ^ 2 / U 0 = U 2 / U 0 * U 2 + euler2DPressure γ U * 1
    simp only [div_eq_mul_inv]; ring
  · change euler2DFluxY γ U 3 = CompressibleEuler.consToFin _ (Fin.last 3)
    rw [euler2DFluxY_three, CompressibleEuler.consToFin_last_idx,
      CompressibleEuler.eulerFlux_energy, ← euler2DPressure_eq_eulerPressureOfCons]
    exact mul_comm _ _

/-- Equivalence between `euler2DAdmissible` and membership in
`CompressibleEuler.eulerAdmissibleSet 2` when `1 < γ`. -/
theorem euler2DAdmissible_iff_mem_eulerAdmissibleSet {γ : ℝ} (hγ : 1 < γ) (U : Fin 4 → ℝ) :
    euler2DAdmissible γ U ↔
      CompressibleEuler.finToCons U ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [euler2DAdmissible_iff, euler2DPressure_eq_eulerPressureOfCons,
    CompressibleEuler.eulerPressureOfCons_def, CompressibleEuler.mem_eulerAdmissibleSet_iff,
    CompressibleEuler.finToCons_fst, mul_pos_iff_of_pos_left (sub_pos.mpr hγ)]

/-- Velocity recovery on `euler2DFromPrimitive`. -/
theorem euler2DVel_fromPrimitive {ρ : ℝ} (hρ : ρ ≠ 0) (γ vx vy p : ℝ) :
    euler2DVelX (euler2DFromPrimitive γ ρ vx vy p) = vx ∧
      euler2DVelY (euler2DFromPrimitive γ ρ vx vy p) = vy := by
  exact ⟨by rw [euler2DVelX_def, euler2DFromPrimitive_one, euler2DFromPrimitive_zero,
      mul_div_cancel_left₀ _ hρ],
    by rw [euler2DVelY_def, euler2DFromPrimitive_two, euler2DFromPrimitive_zero,
      mul_div_cancel_left₀ _ hρ]⟩

/-- Pressure recovery on `euler2DFromPrimitive`. -/
theorem euler2DPressure_fromPrimitive {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) (vx vy p : ℝ) :
    euler2DPressure γ (euler2DFromPrimitive γ ρ vx vy p) = p := by
  rw [euler2DPressure_def, euler2DFromPrimitive_three, euler2DFromPrimitive_one,
    euler2DFromPrimitive_two, euler2DFromPrimitive_zero]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hke : ((ρ * vx) ^ 2 + (ρ * vy) ^ 2) / ρ = ρ * (vx ^ 2 + vy ^ 2) := by
    rw [mul_pow, mul_pow, ← mul_add, sq, mul_assoc, mul_div_cancel_left₀ _ hρ]
  rw [hke, show p / (γ - 1) + 1 / 2 * ρ * (vx ^ 2 + vy ^ 2) -
      1 / 2 * (ρ * (vx ^ 2 + vy ^ 2)) = p / (γ - 1) by ring, mul_div_cancel₀ _ hγ1]

/-- Admissibility of `euler2DFromPrimitive` when `0 < ρ` and `0 < p`. -/
theorem euler2DAdmissible_fromPrimitive {γ ρ p : ℝ} (hγ : γ ≠ 1) (hρ : 0 < ρ) (hp : 0 < p)
    (vx vy : ℝ) : euler2DAdmissible γ (euler2DFromPrimitive γ ρ vx vy p) := by
  refine ⟨hρ, ?_⟩; rw [euler2DPressure_fromPrimitive hγ hρ.ne']; exact hp

@[simp, grind =] theorem euler2DPressure_rotate (γ θ : ℝ) (U : Fin 4 → ℝ) :
    euler2DPressure γ (euler2DRotate θ U) = euler2DPressure γ U := by
  have hsq : (Real.cos θ * U 1 + Real.sin θ * U 2) ^ 2 +
      (-Real.sin θ * U 1 + Real.cos θ * U 2) ^ 2 = U 1 ^ 2 + U 2 ^ 2 := by
    linear_combination (U 1 ^ 2 + U 2 ^ 2) * Real.cos_sq_add_sin_sq θ
  simp only [euler2DPressure_def, euler2DRotate_zero_idx, euler2DRotate_one_idx,
    euler2DRotate_two_idx, euler2DRotate_three_idx]; rw [hsq]

/-- Rotational equivariance of the 2D Euler x-flux:
`f(R_θ U) = R_θ(cos θ • f(U) + sin θ • g(U))`. -/
theorem euler2DFluxX_rotate (γ θ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ (euler2DRotate θ U) =
      euler2DRotate θ (Real.cos θ • euler2DFluxX γ U + Real.sin θ • euler2DFluxY γ U) := by
  refine fin4_eq (by simp) ?_ ?_ ?_
  · simp only [euler2DFluxX_one, euler2DPressure_rotate, euler2DRotate_one_idx,
      euler2DRotate_zero_idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, euler2DFluxY_one,
      euler2DFluxX_two, euler2DFluxY_two]
    linear_combination (-(euler2DPressure γ U)) * Real.cos_sq_add_sin_sq θ
  · simp only [euler2DFluxX_two, euler2DRotate_one_idx, euler2DRotate_two_idx,
      euler2DRotate_zero_idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, euler2DFluxX_one,
      euler2DFluxY_one, euler2DFluxY_two]; ring
  · simp only [euler2DFluxX_three, euler2DPressure_rotate, euler2DRotate_one_idx,
      euler2DRotate_zero_idx, euler2DRotate_three_idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      euler2DFluxY_three]; ring

/-- Rotational equivariance of the 2D Euler y-flux:
`g(R_θ U) = R_θ(-sin θ • f(U) + cos θ • g(U))`. -/
theorem euler2DFluxY_rotate (γ θ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ (euler2DRotate θ U) =
      euler2DRotate θ (-Real.sin θ • euler2DFluxX γ U + Real.cos θ • euler2DFluxY γ U) := by
  refine fin4_eq (by simp) ?_ ?_ ?_
  · simp only [euler2DFluxY_one, euler2DRotate_one_idx, euler2DRotate_two_idx,
      euler2DRotate_zero_idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, euler2DFluxX_one,
      euler2DFluxX_two, euler2DFluxY_two]; ring
  · simp only [euler2DFluxY_two, euler2DPressure_rotate, euler2DRotate_two_idx,
      euler2DRotate_zero_idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, euler2DFluxX_two,
      euler2DFluxX_one, euler2DFluxY_one]
    linear_combination (-(euler2DPressure γ U)) * Real.cos_sq_add_sin_sq θ
  · simp only [euler2DFluxY_three, euler2DPressure_rotate, euler2DRotate_two_idx,
      euler2DRotate_zero_idx, euler2DRotate_three_idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      euler2DFluxX_three]; ring

private lemma sq_sum_eq_one_of_norm_eq_one {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    n 0 ^ 2 + n 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq n; rw [hn, one_pow, Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

/-- `euler2DReflect n` is an involution whenever `‖n‖ = 1`. -/
theorem euler2DReflect_involutive {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (U : Fin 4 → ℝ) :
    euler2DReflect n (euler2DReflect n U) = U := by
  have hn2 := sq_sum_eq_one_of_norm_eq_one hn
  refine fin4_eq rfl ?_ ?_ rfl <;> simp only [euler2DReflect_one, euler2DReflect_two]
  · linear_combination (4 * (U 1 * n 0 + U 2 * n 1) * n 0) * hn2
  · linear_combination (4 * (U 1 * n 0 + U 2 * n 1) * n 1) * hn2

/-- Pressure invariance under unit-normal wall reflection. -/
theorem euler2DPressure_reflect {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (γ : ℝ)
    (U : Fin 4 → ℝ) : euler2DPressure γ (euler2DReflect n U) = euler2DPressure γ U := by
  have hsq : euler2DReflect n U 1 ^ 2 + euler2DReflect n U 2 ^ 2 = U 1 ^ 2 + U 2 ^ 2 := by
    simp only [euler2DReflect_one, euler2DReflect_two]
    linear_combination (4 * (U 1 * n 0 + U 2 * n 1) ^ 2) * sq_sum_eq_one_of_norm_eq_one hn
  simp only [euler2DPressure_def, euler2DReflect_zero, euler2DReflect_three]; rw [hsq]

/-- Reversal of normal momentum under `euler2DReflect`. -/
theorem euler2DReflect_normal_momentum {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (U : Fin 4 → ℝ) :
    euler2DReflect n U 1 * n 0 + euler2DReflect n U 2 * n 1 = -(U 1 * n 0 + U 2 * n 1) := by
  simp only [euler2DReflect_one, euler2DReflect_two]
  linear_combination (-2 * (U 1 * n 0 + U 2 * n 1)) * sq_sum_eq_one_of_norm_eq_one hn

private lemma normalFlux_reflect_mom_aux (p ρ u₁ u₂ n₀ n₁ : ℝ) (hn2 : n₀ ^ 2 + n₁ ^ 2 = 1) :
    n₀ * (p + (u₁ - 2 * (u₁ * n₀ + u₂ * n₁) * n₀) ^ 2 / ρ) +
        n₁ * ((u₁ - 2 * (u₁ * n₀ + u₂ * n₁) * n₀) *
          (u₂ - 2 * (u₁ * n₀ + u₂ * n₁) * n₁) / ρ) =
      -(n₀ * (p + u₁ ^ 2 / ρ) + n₁ * (u₁ * u₂ / ρ) -
        2 * ((n₀ * (p + u₁ ^ 2 / ρ) + n₁ * (u₁ * u₂ / ρ)) * n₀ +
          (n₀ * (u₁ * u₂ / ρ) + n₁ * (p + u₂ ^ 2 / ρ)) * n₁) * n₀) := by
  simp only [div_eq_mul_inv]
  linear_combination
    (-2 * n₀ * p - 2 * (u₁ * n₀ + u₂ * n₁) * (u₁ - 2 * (u₁ * n₀ + u₂ * n₁) * n₀) * ρ⁻¹) * hn2

/-- Reflecting wall normal-flux identity: for `‖n‖ = 1`, the normal flux
$F_n(U) = n_x f(U) + n_y g(U)$ satisfies $F_n(R_n U) = -R_n(F_n U)$. -/
theorem euler2DNormalFlux_reflect {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (γ : ℝ) (U : Fin 4 → ℝ) :
    n 0 • euler2DFluxX γ (euler2DReflect n U) + n 1 • euler2DFluxY γ (euler2DReflect n U) =
      -euler2DReflect n (n 0 • euler2DFluxX γ U + n 1 • euler2DFluxY γ U) := by
  have hn2 := sq_sum_eq_one_of_norm_eq_one hn
  have hnm := euler2DReflect_normal_momentum hn U; have hp := euler2DPressure_reflect hn γ U
  refine fin4_eq (by simpa [mul_comm] using hnm) ?_ ?_ ?_
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, euler2DFluxX_one,
      euler2DFluxY_one, euler2DFluxX_two, euler2DFluxY_two, euler2DReflect_one,
      euler2DReflect_two, euler2DReflect_zero, hp]
    exact normalFlux_reflect_mom_aux (euler2DPressure γ U) (U 0) (U 1) (U 2) (n 0) (n 1) hn2
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, euler2DFluxX_one,
      euler2DFluxY_one, euler2DFluxX_two, euler2DFluxY_two, euler2DReflect_one,
      euler2DReflect_two, euler2DReflect_zero, hp]
    linear_combination normalFlux_reflect_mom_aux (euler2DPressure γ U) (U 0) (U 2) (U 1)
      (n 1) (n 0) (by linarith)
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, euler2DFluxX_three,
      euler2DFluxY_three, euler2DReflect_zero, euler2DReflect_three, hp]
    rw [show n 0 * (euler2DReflect n U 1 / U 0 * (U 3 + euler2DPressure γ U)) +
        n 1 * (euler2DReflect n U 2 / U 0 * (U 3 + euler2DPressure γ U)) =
        (euler2DReflect n U 1 * n 0 + euler2DReflect n U 2 * n 1) *
          ((U 3 + euler2DPressure γ U) / U 0) by ring, hnm]; ring

/-- Zero normal mass and energy flux at wall-tangent states `euler2DReflect n U = U`. -/
theorem euler2DReflect_eq_self_normal_flux_zero {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (γ : ℝ) {U : Fin 4 → ℝ} (hU : euler2DReflect n U = U) :
    (n 0 • euler2DFluxX γ U + n 1 • euler2DFluxY γ U) 0 = 0 ∧
      (n 0 • euler2DFluxX γ U + n 1 • euler2DFluxY γ U) 3 = 0 := by
  have hflux := euler2DNormalFlux_reflect hn γ U; rw [hU] at hflux
  refine ⟨?_, ?_⟩
  · have h0 := congrFun hflux 0; simp only [Pi.neg_apply, euler2DReflect_zero] at h0; linarith
  · have h3 := congrFun hflux 3; simp only [Pi.neg_apply, euler2DReflect_three] at h3; linarith

/-- Left post-shock conserved state `(8, 66, 0, 563.5)` for Double Mach Reflection
(with primitive velocity `(v^x, v^y) = (8.25, 0)` and density `ρ = 8`). -/
noncomputable def dmrLeftState : Fin 4 → ℝ :=
  fun i ↦ match i.1 with | 0 => 8 | 1 => 66 | 2 => 0 | _ => 1127 / 2
/-- Right pre-shock conserved state `(1.4, 0, 0, 2.5)` for Double Mach Reflection. -/
noncomputable def dmrRightState : Fin 4 → ℝ :=
  fun i ↦ match i.1 with | 0 => 7 / 5 | 1 => 0 | 2 => 0 | _ => 5 / 2
/-- Piecewise-constant Double Mach Reflection initial condition split at `x = xHat`. -/
noncomputable def dmrInitial (xHat x : ℝ) : Fin 4 → ℝ :=
  if x ≤ xHat then dmrLeftState else dmrRightState

theorem dmrLeftState_def : dmrLeftState =
    fun i : Fin 4 ↦ match i.1 with | 0 => 8 | 1 => 66 | 2 => 0 | _ => 1127 / 2 := by rfl
theorem dmrRightState_def : dmrRightState =
    fun i : Fin 4 ↦ match i.1 with | 0 => 7 / 5 | 1 => 0 | 2 => 0 | _ => 5 / 2 := by rfl
theorem dmrInitial_def (xHat x : ℝ) :
    dmrInitial xHat x = if x ≤ xHat then dmrLeftState else dmrRightState := by rfl

@[simp, grind =] theorem dmrLeftState_zero : dmrLeftState 0 = 8 := by rfl
@[simp, grind =] theorem dmrLeftState_one : dmrLeftState 1 = 66 := by rfl
@[simp, grind =] theorem dmrLeftState_two : dmrLeftState 2 = 0 := by rfl
@[simp, grind =] theorem dmrLeftState_three : dmrLeftState 3 = 1127 / 2 := by rfl
@[simp, grind =] theorem dmrRightState_zero : dmrRightState 0 = 7 / 5 := by rfl
@[simp, grind =] theorem dmrRightState_one : dmrRightState 1 = 0 := by rfl
@[simp, grind =] theorem dmrRightState_two : dmrRightState 2 = 0 := by rfl
@[simp, grind =] theorem dmrRightState_three : dmrRightState 3 = 5 / 2 := by rfl

/-- Post-shock pressure `p_L = 116.5 = 233 / 2` of `dmrLeftState` at `γ = 7 / 5`. -/
theorem dmrLeftState_pressure : euler2DPressure (7 / 5) dmrLeftState = 233 / 2 := by
  rw [euler2DPressure_def]; norm_num
/-- Pre-shock pressure `p_R = 1` of `dmrRightState` at `γ = 7 / 5`. -/
theorem dmrRightState_pressure : euler2DPressure (7 / 5) dmrRightState = 1 := by
  rw [euler2DPressure_def]; norm_num
/-- Pre-shock sound speed `c_R = 1` of `dmrRightState` at `γ = 7 / 5`. -/
theorem dmrRightState_soundSpeed : euler2DSoundSpeed (7 / 5) dmrRightState = 1 := by
  rw [euler2DSoundSpeed_def, dmrRightState_pressure]; norm_num

/-- Physical admissibility of `dmrInitial` at `γ = 7 / 5`. -/
theorem dmrInitial_admissible (xHat x : ℝ) : euler2DAdmissible (7 / 5) (dmrInitial xHat x) := by
  rw [dmrInitial_def]; split_ifs
  · rw [euler2DAdmissible_iff, dmrLeftState_pressure]; norm_num
  · rw [euler2DAdmissible_iff, dmrRightState_pressure]; norm_num

/-- Exact Rankine–Hugoniot jump condition for the Mach 10 Double Mach Reflection shock at
`γ = 7 / 5` with shock speed `S = 10`: `f(U_L) - f(U_R) = 10 • (U_L - U_R)`. -/
theorem dmr_rankineHugoniot :
    euler2DFluxX (7 / 5) dmrLeftState - euler2DFluxX (7 / 5) dmrRightState =
      (10 : ℝ) • (dmrLeftState - dmrRightState) := by
  refine fin4_eq ?_ ?_ ?_ ?_ <;>
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, euler2DFluxX_zero, euler2DFluxX_one,
      euler2DFluxX_two, euler2DFluxX_three, dmrLeftState_pressure, dmrRightState_pressure,
      dmrLeftState_zero, dmrLeftState_one, dmrLeftState_two, dmrLeftState_three,
      dmrRightState_zero, dmrRightState_one, dmrRightState_two, dmrRightState_three] <;>
    norm_num

/-- The Double Mach Reflection left and right states satisfy the exact Mach 10 normal-shock
density and pressure jump ratios at `γ = 7 / 5`. -/
theorem dmr_normalShock_ratios :
    dmrLeftState 0 =
      dmrRightState 0 * CompressibleEuler.normalShockDensityRatio (7 / 5) 10 ∧
    euler2DPressure (7 / 5) dmrLeftState =
      euler2DPressure (7 / 5) dmrRightState *
        CompressibleEuler.normalShockPressureRatio (7 / 5) 10 := by
  rw [dmrLeftState_zero, dmrRightState_zero, dmrLeftState_pressure, dmrRightState_pressure,
    CompressibleEuler.normalShockDensityRatio_def, CompressibleEuler.normalShockPressureRatio_def]
  norm_num

/-- Outward unit normal `(‖x - c‖)⁻¹ • (x - c)` to a circular obstacle centered at `c`. -/
noncomputable def circleUnitNormal (c x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (‖x - c‖)⁻¹ • (x - c)

theorem circleUnitNormal_def (c x : EuclideanSpace ℝ (Fin 2)) :
    circleUnitNormal c x = (‖x - c‖)⁻¹ • (x - c) := by rfl

/-- Unit-norm property of `circleUnitNormal` away from the circle center `c`. -/
theorem norm_circleUnitNormal {c x : EuclideanSpace ℝ (Fin 2)} (hxc : x ≠ c) :
    ‖circleUnitNormal c x‖ = 1 := by
  rw [circleUnitNormal_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxc))]

/-- Normal-flux reflection identity specialized to `circleUnitNormal`. -/
theorem euler2DNormalFlux_reflect_circleUnitNormal {c x : EuclideanSpace ℝ (Fin 2)} (hxc : x ≠ c)
    (γ : ℝ) (U : Fin 4 → ℝ) :
    let n := circleUnitNormal c x
    n 0 • euler2DFluxX γ (euler2DReflect n U) + n 1 • euler2DFluxY γ (euler2DReflect n U) =
      -euler2DReflect n (n 0 • euler2DFluxX γ U + n 1 • euler2DFluxY γ U) := by
  exact euler2DNormalFlux_reflect (norm_circleUnitNormal hxc) γ U

/-- Half-angle $\theta = 20^\circ = \pi / 9$ of the solid triangle wedge. -/
noncomputable def triangleHalfAngle : ℝ := Real.pi / 9
theorem triangleHalfAngle_def : triangleHalfAngle = Real.pi / 9 := by rfl
/-- Degree conversion `triangleHalfAngle = 20 * (π / 180)`. -/
theorem triangleHalfAngle_eq_deg : triangleHalfAngle = 20 * (Real.pi / 180) := by
  rw [triangleHalfAngle_def]; ring

/-- Conserved 2D Euler inflow state `(1, √γ * M₁, 0, 1 / (γ - 1) + γ * M₁² / 2)` for the
supersonic triangle flow. -/
noncomputable def triangleSupersonicState (M₁ γ : ℝ) : Fin 4 → ℝ :=
  euler2DFromPrimitive γ 1 (Real.sqrt γ * M₁) 0 1
theorem triangleSupersonicState_def (M₁ γ : ℝ) :
    triangleSupersonicState M₁ γ = euler2DFromPrimitive γ 1 (Real.sqrt γ * M₁) 0 1 := by rfl

/-- Sound speed `c = √γ` of `triangleSupersonicState`. -/
theorem triangleSupersonicState_soundSpeed {γ : ℝ} (hγ : 1 < γ) (M₁ : ℝ) :
    euler2DSoundSpeed γ (triangleSupersonicState M₁ γ) = Real.sqrt γ := by
  rw [euler2DSoundSpeed_def, triangleSupersonicState_def,
    euler2DPressure_fromPrimitive hγ.ne' one_ne_zero, euler2DFromPrimitive_zero, mul_one, div_one]

/-- Mach-number identity `v^x / c = M₁` of `triangleSupersonicState`. -/
theorem triangleSupersonicState_mach {γ : ℝ} (hγ : 1 < γ) (M₁ : ℝ) :
    euler2DVelX (triangleSupersonicState M₁ γ) /
      euler2DSoundSpeed γ (triangleSupersonicState M₁ γ) = M₁ := by
  have hc : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr (zero_lt_one.trans hγ)).ne'
  rw [triangleSupersonicState_soundSpeed hγ, triangleSupersonicState_def,
    (euler2DVel_fromPrimitive one_ne_zero γ _ 0 1).1, mul_div_cancel_left₀ _ hc]

/-- Supersonic condition `c < v^x` whenever `1 < M₁`. -/
theorem triangleSupersonicState_supersonic {γ M₁ : ℝ} (hγ : 1 < γ) (hM : 1 < M₁) :
    euler2DSoundSpeed γ (triangleSupersonicState M₁ γ) <
      euler2DVelX (triangleSupersonicState M₁ γ) := by
  have hc : 0 < Real.sqrt γ := Real.sqrt_pos.mpr (zero_lt_one.trans hγ)
  rw [triangleSupersonicState_soundSpeed hγ, triangleSupersonicState_def,
    (euler2DVel_fromPrimitive one_ne_zero γ _ 0 1).1]
  exact lt_mul_of_one_lt_right hc hM

end Euler2D

end Papers.arxiv_2501_17106
