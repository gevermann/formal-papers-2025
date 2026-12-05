module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sahu, Emanuele Macca, Rathan
   Samala, "Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
   Source Term", arXiv:2510.08134, https://arxiv.org/abs/2510.08134, DOI:
   https://doi.org/10.1016/j.jcp.2026.115100. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08134.BalanceLaws
public import Papers.arxiv_2510_08134.ConsistencyTaylor
public import Papers.arxiv_2510_08134.CentralScheme

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fluid Dynamics Limit ($\varepsilon = 0$) Consistency (`arXiv:2510.08134`, Section 4.1)

Formalization of Section 4.1 (`\eqref{Ce0}`, `\eqref{CEN0}`, `\eqref{CENE}` of `manuscript.tex`)
from S. Sahu, E. Macca, and R. Samala, *Semi-Implicit Central scheme for Hyperbolic Systems of
Balance Laws with Relaxed Source Term* (`arXiv:2510.08134`), under standard Lean axioms.

## Main declarations

- **Equilibrium ($\varepsilon = 0$) scheme & bridges**: `jinXinEqPredictor`, `jinXinEqCorrector`,
  `isCsEbt2ScalarPredictor_advection_iff`, `isCsEbt2ScalarCorrector_advection_iff`,
  `jinXinEqCorrector_eq_conservativeUpdate`, `jinXinEqCorrector_lam_eq`.
- **Full $2 \times 2$ Jin–Xin AP ($\varepsilon \to 0^+$) stiff-limit convergence**:
  `jinXinFullSystemPredictor_iff_eq`, `jinXinFullSystemPredictor_tendsto_zero`,
  `jinXinFullSystemPredictor_eq_tendsto_zero`, `jinXinFullSystemCorrector_iff_eq`,
  `jinXinFullSystemCorrector_tendsto_zero`, `jinXinFullSystem_ap_limit_tendsto`,
  `jinXinFullSystem_ap_limit_minmod_tendsto`.
- **Printed `\eqref{CEN0}` discrepancy & refutation**: `paperWrongCen0Mid`, `paperWrongCen0Last`,
  `not_paperWrongCen0Last_secondOrder_consistent`,
  `not_paperWrongCen0Last_secondOrder_consistent_sin_pi_div_four`.
- **Second-order consistency (`\eqref{CENE}`) & wave realization**:
  `jinXinEqCorrector_expansion_isBigO`, `jinXinEq_secondOrder_consistent`,
  `jinXinEq_truncationError_isBigO`, `jinXinEq_secondOrder_consistent_sin`,
  `jinXinEq_secondOrder_consistent_sin_pi_div_four`.

## Source correspondence

- `manuscript.tex`, Section 3 (`\label{CSEBT2:scheme}`) and Section 4.1 (`\eqref{Ce0}`,
  `\eqref{CEN0}`, `\eqref{CENE}`).
-/

public section

namespace Papers.arxiv_2510_08134

noncomputable section

open Filter Set NumericalAnalysis.FiniteVolume
open scoped Asymptotics Topology

/-! ### 1. Scalar Equilibrium Predictor–Corrector Scheme ($\varepsilon = 0$) -/

section EquilibriumScheme

/-- Equilibrium ($\varepsilon = 0$) predictor `u - (dt / 2) * (a * u' / dx)`. -/
def jinXinEqPredictor (a dt dx u u' : ℝ) : ℝ := u - (dt / 2) * (a * u' / dx)

/-- Equilibrium ($\varepsilon = 0$) corrector step for `u_t + a u_x = 0`. -/
def jinXinEqCorrector (a dt dx uL uR uL' uR' uPredL uPredR : ℝ) : ℝ :=
  (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - (dt / dx) * (a * uPredR - a * uPredL)

section
variable (a dt dx u u' uL uR uL' uR' uPredL uPredR c : ℝ)
theorem jinXinEqPredictor_def :
    jinXinEqPredictor a dt dx u u' = u - (dt / 2) * (a * u' / dx) := by rfl
@[simp, grind =] theorem jinXinEqPredictor_zero_dt :
    jinXinEqPredictor a 0 dx u u' = u := by simp [jinXinEqPredictor_def]
@[simp, grind =] theorem jinXinEqPredictor_zero_slope :
    jinXinEqPredictor a dt dx u 0 = u := by simp [jinXinEqPredictor_def]
@[simp, grind =] theorem jinXinEqPredictor_zero_speed :
    jinXinEqPredictor 0 dt dx u u' = u := by simp [jinXinEqPredictor_def]
theorem jinXinEqCorrector_def : jinXinEqCorrector a dt dx uL uR uL' uR' uPredL uPredR =
    (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - (dt / dx) * (a * uPredR - a * uPredL) := by rfl
@[simp, grind =] theorem jinXinEqCorrector_zero_dt :
    jinXinEqCorrector a 0 dx uL uR uL' uR' uPredL uPredR =
      (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') := by simp [jinXinEqCorrector_def]
@[simp, grind =] theorem jinXinEqCorrector_zero_speed :
    jinXinEqCorrector 0 dt dx uL uR uL' uR' uPredL uPredR =
      (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') := by simp [jinXinEqCorrector_def]
@[simp, grind =] theorem jinXinEqCorrector_const :
    jinXinEqCorrector a dt dx c c 0 0 c c = c := by simp [jinXinEqCorrector_def]; ring
end

/-- Bridge between `jinXinEqCorrector` and `conservativeUpdate` on a `ℤ`-indexed grid. -/
theorem jinXinEqCorrector_eq_conservativeUpdate (a dt dx : ℝ) (u u' uPred : ℤ → ℝ) (i : ℤ) :
    jinXinEqCorrector a dt dx (u i) (u (i + 1)) (u' i) (u' (i + 1)) (uPred i) (uPred (i + 1)) =
      conservativeUpdate dt dx
        (fun j ↦ (1 / 2) * (u j + u (j + 1)) + (1 / 8) * (u' j - u' (j + 1)))
        (fun j ↦ a * uPred (j + 1)) i := by
  rw [jinXinEqCorrector_def, conservativeUpdate_def, smul_eq_mul, show i - 1 + 1 = i by omega]

end EquilibriumScheme

/-! ### 2. Bridges to CS-EBT2 and the Jin–Xin Equilibrium Manifold -/

section SchemeBridges

private lemma minmod_mul_left (a x y : ℝ) : minmod (a * x) (a * y) = a * minmod x y := by
  rcases le_total 0 a with ha | ha
  · exact minmod_mul_of_nonneg ha x y
  · have hneg := minmod_mul_of_nonneg (neg_nonneg.mpr ha) x y
    calc minmod (a * x) (a * y) = minmod (-((-a) * x)) (-((-a) * y)) := by simp
      _ = -minmod ((-a) * x) ((-a) * y) := minmod_neg _ _
      _ = a * minmod x y := by rw [hneg]; ring

/-- Bridge from `IsCsEbt2ScalarPredictor` (`f u = a * u`, `g = 0`) to `jinXinEqPredictor`. -/
theorem isCsEbt2ScalarPredictor_advection_iff {a ε dt dx uL uC uR uC' uPred : ℝ}
    (hslope : minmod (a * uR - a * uC) (a * uC - a * uL) = a * uC') :
    IsCsEbt2ScalarPredictor (fun u ↦ a * u) 0 ε dt dx uL uC uR uPred ↔
      uPred = jinXinEqPredictor a dt dx uC uC' := by
  rw [isCsEbt2ScalarPredictor_iff, jinXinEqPredictor_def, hslope, Pi.zero_apply, zero_div,
    zero_sub, mul_neg, ← sub_eq_add_neg]

/-- Bridge from `IsCsEbt2ScalarPredictor` (`f u = a * u`, `g = 0`) via `minmodGridSlope`. -/
theorem isCsEbt2ScalarPredictor_advection_minmodGridSlope_iff
    (a ε dt dx : ℝ) (u : ℝ → ℝ) (x uPred : ℝ) :
    IsCsEbt2ScalarPredictor (fun z ↦ a * z) 0 ε dt dx (u (x - dx)) (u x) (u (x + dx)) uPred ↔
      uPred = jinXinEqPredictor a dt dx (u x) (minmodGridSlope u dx x) := by
  refine isCsEbt2ScalarPredictor_advection_iff ?_
  rw [minmodGridSlope_def, ← mul_sub, ← mul_sub, minmod_mul_left]

/-- Exact specialization on an affine profile `z ↦ m * z + b`. -/
theorem isCsEbt2ScalarPredictor_advection_affine_iff (a m b ε dt dx x uPred : ℝ) :
    let u : ℝ → ℝ := fun z ↦ m * z + b
    IsCsEbt2ScalarPredictor (fun z ↦ a * z) 0 ε dt dx (u (x - dx)) (u x) (u (x + dx)) uPred ↔
      uPred = jinXinEqPredictor a dt dx (m * x + b) (m * dx) := by
  intro u; rw [isCsEbt2ScalarPredictor_advection_minmodGridSlope_iff]
  simp only [u, minmodGridSlope_affine]

/-- Monotone-profile evaluation of `minmodGridSlope` for `0 ≤ dx`. -/
theorem minmodGridSlope_eq_min_of_monotone {u : ℝ → ℝ} (hu : Monotone u) {dx : ℝ}
    (hdx : 0 ≤ dx) (x : ℝ) :
    minmodGridSlope u dx x = min (u (x + dx) - u x) (u x - u (x - dx)) := by
  have h1 : 0 ≤ u (x + dx) - u x := sub_nonneg.mpr (hu (by linarith))
  have h2 : 0 ≤ u x - u (x - dx) := sub_nonneg.mpr (hu (by linarith))
  rw [minmodGridSlope_def, minmod_def]; split_ifs with hpos hneg
  · rfl
  · exfalso; linarith [hneg.1, h1]
  · rw [min_def]; split_ifs with hle
    · linarith [show ¬ 0 < u (x + dx) - u x from fun ha ↦ hpos ⟨ha, ha.trans_le hle⟩]
    · linarith [show ¬ 0 < u x - u (x - dx) from fun hb ↦ hpos ⟨by linarith, hb⟩]

/-- Bridge from `IsCsEbt2ScalarPredictor` to `jinXinEqPredictor` for `0 ≤ a` on a monotone
profile `u` with `0 ≤ dx`. -/
theorem isCsEbt2ScalarPredictor_advection_monotone_iff {a dx : ℝ} (ha : 0 ≤ a) (hdx : 0 ≤ dx)
    {u : ℝ → ℝ} (hu : Monotone u) (ε dt x uPred : ℝ) :
    IsCsEbt2ScalarPredictor (fun z ↦ a * z) 0 ε dt dx (u (x - dx)) (u x) (u (x + dx)) uPred ↔
      uPred = jinXinEqPredictor a dt dx (u x) (min (u (x + dx) - u x) (u x - u (x - dx))) := by
  refine isCsEbt2ScalarPredictor_advection_iff ?_
  rw [← mul_sub, ← mul_sub, minmod_mul_of_nonneg ha, ← minmodGridSlope_def,
    minmodGridSlope_eq_min_of_monotone hu hdx x]

/-- Bridge: `IsCsEbt2ScalarCorrector` (`f u = a * u`, `g = dg = 0`) is `jinXinEqCorrector`. -/
theorem isCsEbt2ScalarCorrector_advection_iff
    (a ε dt dx uL uR uL' uR' uPredL uPredR uNext : ℝ) :
    IsCsEbt2ScalarCorrector (fun u ↦ a * u) 0 0 ε dt dx uL uR uL' uR' uPredL uPredR uNext ↔
      uNext = jinXinEqCorrector a dt dx uL uR uL' uR' uPredL uPredR := by
  simp [isCsEbt2ScalarCorrector_iff, jinXinEqCorrector_def]

/-- Row 0 of `IsCsEbt2SystemPredictor` on `v = a * u` yields `jinXinEqPredictor`. -/
theorem isCsEbt2SystemPredictor_jinXin_rowZero_of_eq {a ε dt dx : ℝ}
    {UL UC UR UPred : Fin 2 → ℝ} (hL : UL 1 = a * UL 0) (hC : UC 1 = a * UC 0)
    (hR : UR 1 = a * UR 0)
    (hpred : IsCsEbt2SystemPredictor jinXinFlux (jinXinRelaxSource a) ε dt dx UL UC UR UPred) :
    UPred 0 = jinXinEqPredictor a dt dx (UC 0) (minmod (UR 0 - UC 0) (UC 0 - UL 0)) := by
  have h0 := congr_fun ((isCsEbt2SystemPredictor_iff).mp hpred) 0
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, jinXinRelaxSource_zero,
    mul_zero, zero_sub, vecMinmod_apply, jinXinFlux_zero, hL, hC, hR] at h0
  rw [h0, jinXinEqPredictor_def, ← mul_sub, ← mul_sub, minmod_mul_left]; ring

/-- Row 0 of `IsCsEbt2SystemCorrector` with `UPred 1 = a * UPred 0` gives `jinXinEqCorrector`. -/
theorem isCsEbt2SystemCorrector_jinXin_rowZero_of_eq {a ε dt dx : ℝ}
    {UL UR UL' UR' UPredL UPredR UNext : Fin 2 → ℝ}
    (hpL : UPredL 1 = a * UPredL 0) (hpR : UPredR 1 = a * UPredR 0)
    (hcorr : IsCsEbt2SystemCorrector jinXinFlux (jinXinRelaxSource a)
      (fun _ ↦ Matrix.of ![![0, 0], ![a, -1]]) ε dt dx UL UR UL' UR' UPredL UPredR UNext) :
    UNext 0 = jinXinEqCorrector a dt dx (UL 0) (UR 0) (UL' 0) (UR' 0) (UPredL 0) (UPredR 0) := by
  have h0 := congr_fun ((isCsEbt2SystemCorrector_iff).mp hcorr) 0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    csEbt2SystemSourceApprox_apply, jinXinRelaxSource_zero, mul_zero, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_zero, zero_mul, sub_zero, jinXinFlux_zero, hpL, hpR] at h0
  rw [h0, jinXinEqCorrector_def]

/-- Equilibrium manifold bridge via `isJinXinSolution_rowZero_equilibrium_iff`. -/
theorem jinXinEquilibrium_conservation_iff {a ε : ℝ} {I Ω : Set ℝ}
    {u : ℝ × ℝ → ℝ} {U : ℝ × ℝ → Fin 2 → ℝ} (hU : ∀ q, U q = ![u q, a * u q]) :
    (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 0) t ∧
      DifferentiableAt ℝ (fun y ↦ jinXinFlux (U (t, y)) 0) x ∧
      deriv (fun τ ↦ U (τ, x) 0) t + deriv (fun y ↦ jinXinFlux (U (t, y)) 0) x =
        jinXinSource a ε (U (t, x)) 0) ↔
      IsClassicalScalarBalanceSolution (fun z ↦ a * z) 0 I Ω u :=
  (isJinXinSolution_rowZero_equilibrium_iff hU).trans isClassicalScalarBalanceSolution_zero_iff.symm

end SchemeBridges

/-! ### 3. Full $2 \times 2$ Jin–Xin Asymptotic-Preserving ($\varepsilon \to 0^+$) Stiff Limit -/

section AsymptoticPreservingLimit

private lemma two_mul_sq_add_two_mul_add_sq_pos {dt : ℝ} (hdt : 0 < dt) (ε : ℝ) :
    0 < 2 * ε ^ 2 + 2 * ε * dt + dt ^ 2 := by
  nlinarith [sq_nonneg (2 * ε + dt), sq_pos_of_pos hdt]

private lemma vec2_eq_cons (W : Fin 2 → ℝ) : W = ![W 0, W 1] := by
  ext i; fin_cases i <;> rfl

private lemma vecMinmodGridSlope_jinXin_eq (a dx y : ℝ) (u : ℝ → ℝ) :
    vecMinmodGridSlope (fun z ↦ (![u z, a * u z] : Fin 2 → ℝ)) dx y =
      ![minmodGridSlope u dx y, a * minmodGridSlope u dx y] := by
  ext i; fin_cases i
  · simp [vecMinmodGridSlope_apply]
  · simp [vecMinmodGridSlope_apply, minmodGridSlope_def, ← mul_sub, minmod_mul_left]

/-- Exact algebraic reduction of the full $2 \times 2$ Jin–Xin CS-EBT2 predictor step
(`\label{CSEBT2:scheme}`) for `ε ≠ 0` and `ε + dt / 2 ≠ 0`. -/
theorem jinXinFullSystemPredictor_iff_eq {a ε dt dx uL vL uC vC uR vR uPred vPred : ℝ}
    (hε : ε ≠ 0) (hden : ε + dt / 2 ≠ 0) :
    IsCsEbt2SystemPredictor jinXinFlux (jinXinRelaxSource a) ε dt dx
      ![uL, vL] ![uC, vC] ![uR, vR] ![uPred, vPred] ↔
      uPred = uC - (dt / (2 * dx)) * minmod (vR - vC) (vC - vL) ∧
      vPred = (ε * vC + (dt / 2) * a * uPred -
        ε * (dt / (2 * dx)) * minmod (uR - uC) (uC - uL)) / (ε + dt / 2) := by
  rw [isCsEbt2SystemPredictor_iff, funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, jinXinRelaxSource_zero,
    jinXinRelaxSource_one, mul_zero, zero_sub, vecMinmod_apply, jinXinFlux_zero, jinXinFlux_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine and_congr ?_ ?_
  · constructor <;> intro h <;> linarith [show (dt / 2) * (dx⁻¹ * minmod (vR - vC) (vC - vL)) =
      (dt / (2 * dx)) * minmod (vR - vC) (vC - vL) by ring]
  · constructor
    · intro h
      have h1 : ε * vPred = ε * vC + (dt / 2) * a * uPred -
          ε * (dt / (2 * dx)) * minmod (uR - uC) (uC - uL) - (dt / 2) * vPred := by
        calc ε * vPred = ε * (vC + (dt / 2) * (ε⁻¹ * -(vPred - a * uPred) -
              dx⁻¹ * minmod (uR - uC) (uC - uL))) := by rw [← h]
          _ = ε * vC + (dt / 2) * (ε * ε⁻¹) * -(vPred - a * uPred) -
              ε * (dt / (2 * dx)) * minmod (uR - uC) (uC - uL) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hε]; ring
      exact eq_div_of_mul_eq hden (by linarith)
    · intro h
      have h1 : vPred * (ε + dt / 2) = ε * vC + (dt / 2) * a * uPred -
          ε * (dt / (2 * dx)) * minmod (uR - uC) (uC - uL) := (eq_div_iff hden).mp h
      calc vPred = (ε * vPred) * ε⁻¹ := by rw [mul_comm, inv_mul_cancel_left₀ hε]
        _ = (ε * vC + (dt / 2) * a * uPred -
              ε * (dt / (2 * dx)) * minmod (uR - uC) (uC - uL) - (dt / 2) * vPred) * ε⁻¹ := by
            congr 1; linarith
        _ = vC * (ε * ε⁻¹) + (dt / 2) * (ε⁻¹ * -(vPred - a * uPred) -
              (ε * ε⁻¹) * (dx⁻¹ * minmod (uR - uC) (uC - uL))) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hε]; ring

/-- As `ε → 0⁺` with fixed `(dt, dx)` (`0 < dt`), the full $2 \times 2$ Jin–Xin CS-EBT2 predictor
state converges to `![uPred₀, a * uPred₀]` on the equilibrium manifold `v = a * u`. -/
theorem jinXinFullSystemPredictor_tendsto_zero (a : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (dx uL vL uC vC uR vR : ℝ) :
    let uPred₀ := uC - (dt / (2 * dx)) * minmod (vR - vC) (vC - vL)
    let vPred : ℝ → ℝ := fun ε ↦
      (ε * vC + (dt / 2) * a * uPred₀ -
        ε * (dt / (2 * dx)) * minmod (uR - uC) (uC - uL)) / (ε + dt / 2)
    Tendsto (fun ε : ℝ ↦ (![uPred₀, vPred ε] : Fin 2 → ℝ))
      (𝓝[>] 0) (𝓝 ![uPred₀, a * uPred₀]) := by
  intro uPred₀ vPred
  have hden0 : (0 : ℝ) + dt / 2 ≠ 0 := by linarith
  have hdt2 : dt / 2 ≠ 0 := by linarith
  have hv0 : vPred 0 = a * uPred₀ := by
    calc vPred 0 = ((dt / 2) * (a * uPred₀)) / (dt / 2) := by dsimp only [vPred]; ring
      _ = a * uPred₀ := mul_div_cancel_left₀ _ hdt2
  have hcont : ContinuousAt vPred 0 := by
    dsimp only [vPred]; fun_prop (disch := exact hden0)
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · exact tendsto_const_nhds
  · have ht : Tendsto vPred (𝓝[>] 0) (𝓝 (vPred 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [hv0] at ht
    exact ht

/-- For well-prepared equilibrium stencil inputs `(u, a * u)` (`0 < dt`), the full $2 \times 2$
Jin–Xin CS-EBT2 predictor converges as `ε → 0⁺` to the scalar `\eqref{Ce0}` predictor embedded on
`v = a * u`. -/
theorem jinXinFullSystemPredictor_eq_tendsto_zero (a : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (dx uL uC uR : ℝ) :
    let uPred₀ := jinXinEqPredictor a dt dx uC (minmod (uR - uC) (uC - uL))
    let vPred : ℝ → ℝ := fun ε ↦
      (ε * (a * uC) + (dt / 2) * a * uPred₀ -
        ε * (dt / (2 * dx)) * minmod (uR - uC) (uC - uL)) / (ε + dt / 2)
    Tendsto (fun ε : ℝ ↦ (![uPred₀, vPred ε] : Fin 2 → ℝ))
      (𝓝[>] 0) (𝓝 ![uPred₀, a * uPred₀]) := by
  have huPred : uC - (dt / (2 * dx)) * minmod (a * uR - a * uC) (a * uC - a * uL) =
      jinXinEqPredictor a dt dx uC (minmod (uR - uC) (uC - uL)) := by
    rw [jinXinEqPredictor_def, ← mul_sub, ← mul_sub, minmod_mul_left]; ring
  simpa only [huPred] using
    jinXinFullSystemPredictor_tendsto_zero a hdt dx uL (a * uL) uC (a * uC) uR (a * uR)

/-- Exact algebraic reduction of the full $2 \times 2$ Jin–Xin CS-EBT2 corrector step
(`\label{CSEBT2:scheme}`) for `ε ≠ 0` and `2 * ε ^ 2 + 2 * ε * dt + dt ^ 2 ≠ 0`. -/
theorem jinXinFullSystemCorrector_iff_eq
    {a ε dt dx uL vL uR vR uL' vL' uR' vR' uPredL vPredL uPredR vPredR uNext vNext : ℝ}
    (hε : ε ≠ 0) (hden : 2 * ε ^ 2 + 2 * ε * dt + dt ^ 2 ≠ 0) :
    IsCsEbt2SystemCorrector jinXinFlux (jinXinRelaxSource a)
      (fun _ ↦ Matrix.of ![![0, 0], ![a, -1]]) ε dt dx
      ![uL, vL] ![uR, vR] ![uL', vL'] ![uR', vR'] ![uPredL, vPredL] ![uPredR, vPredR]
      ![uNext, vNext] ↔
      uNext = (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - (dt / dx) * (vPredR - vPredL) ∧
      vNext = (2 * ε ^ 2 * ((1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') -
          (dt / dx) * (uPredR - uPredL)) +
        (2 * ε * dt + dt ^ 2) * a * uNext -
        (ε * dt ^ 2 / dx) * (uR - uL - a * (vR - vL))) /
        (2 * ε ^ 2 + 2 * ε * dt + dt ^ 2) := by
  rw [isCsEbt2SystemCorrector_iff, funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    csEbt2SystemSourceApprox_apply, jinXinRelaxSource_zero, jinXinRelaxSource_one, mul_zero,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_mul, sub_zero, jinXinFlux_zero,
    jinXinFlux_one]
  refine and_congr Iff.rfl ?_
  set base := (1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') - (dt / dx) * (uPredR - uPredL)
  set src := (dt / (2 * ε)) * (2 * -(vNext - a * uNext) -
    (dt / 2) * ((a + a) * (0 - dx⁻¹ * (vR - vL)) +
      (-1 + -1) * (ε⁻¹ * -(vNext - a * uNext) - dx⁻¹ * (uR - uL))))
  have hmul : (2 * ε ^ 2) * (base + src) =
      2 * ε ^ 2 * base - (2 * ε * dt + dt ^ 2) * (vNext - a * uNext) -
        (ε * dt ^ 2 / dx) * (uR - uL - a * (vR - vL)) := by
    have hε1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε
    have hε2 : ε ^ 2 * ε⁻¹ ^ 2 = 1 := by rw [← mul_pow, hε1, one_pow]
    dsimp only [src]
    calc (2 * ε ^ 2) * (base + (dt / (2 * ε)) * (2 * -(vNext - a * uNext) -
          (dt / 2) * ((a + a) * (0 - dx⁻¹ * (vR - vL)) +
            (-1 + -1) * (ε⁻¹ * -(vNext - a * uNext) - dx⁻¹ * (uR - uL)))))
        = 2 * ε ^ 2 * base - (2 * ε * dt) * (ε * ε⁻¹) * (vNext - a * uNext) -
          dt ^ 2 * (ε ^ 2 * ε⁻¹ ^ 2) * (vNext - a * uNext) -
          (ε * dt ^ 2 * dx⁻¹) * (ε * ε⁻¹) * (uR - uL - a * (vR - vL)) := by ring
      _ = _ := by rw [hε1, hε2]; ring
  constructor
  · intro h
    have h1 : vNext * (2 * ε ^ 2 + 2 * ε * dt + dt ^ 2) =
        2 * ε ^ 2 * base + (2 * ε * dt + dt ^ 2) * a * uNext -
          (ε * dt ^ 2 / dx) * (uR - uL - a * (vR - vL)) := by
      have h0 : 2 * ε ^ 2 * vNext = 2 * ε ^ 2 * (base + src) := congr_arg (2 * ε ^ 2 * ·) h
      linarith [hmul]
    exact eq_div_of_mul_eq hden h1
  · intro h
    have h1 : vNext * (2 * ε ^ 2 + 2 * ε * dt + dt ^ 2) =
        2 * ε ^ 2 * base + (2 * ε * dt + dt ^ 2) * a * uNext -
          (ε * dt ^ 2 / dx) * (uR - uL - a * (vR - vL)) := (eq_div_iff hden).mp h
    have h2 : 2 * ε ^ 2 * vNext = 2 * ε ^ 2 * (base + src) := by linarith [hmul]
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hε)) h2

/-- As `ε → 0⁺` with fixed `(dt, dx)` (`0 < dt`), if the predicted `v`-components converge to
`a * uPredL₀` and `a * uPredR₀`, the full $2 \times 2$ Jin–Xin CS-EBT2 corrector converges to
`![uNext₀, a * uNext₀]` where `uNext₀ = jinXinEqCorrector ...`. -/
theorem jinXinFullSystemCorrector_tendsto_zero (a : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (dx uL vL uR vR uL' vL' uR' vR' uPredL₀ uPredR₀ : ℝ) {vPredL vPredR : ℝ → ℝ}
    (hvL : Tendsto vPredL (𝓝[>] 0) (𝓝 (a * uPredL₀)))
    (hvR : Tendsto vPredR (𝓝[>] 0) (𝓝 (a * uPredR₀))) :
    let uNext : ℝ → ℝ := fun ε ↦
      (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - (dt / dx) * (vPredR ε - vPredL ε)
    let vNext : ℝ → ℝ := fun ε ↦
      (2 * ε ^ 2 * ((1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') -
          (dt / dx) * (uPredR₀ - uPredL₀)) +
        (2 * ε * dt + dt ^ 2) * a * uNext ε -
        (ε * dt ^ 2 / dx) * (uR - uL - a * (vR - vL))) /
        (2 * ε ^ 2 + 2 * ε * dt + dt ^ 2)
    let uNext₀ := jinXinEqCorrector a dt dx uL uR uL' uR' uPredL₀ uPredR₀
    Tendsto (fun ε : ℝ ↦ (![uNext ε, vNext ε] : Fin 2 → ℝ))
      (𝓝[>] 0) (𝓝 ![uNext₀, a * uNext₀]) := by
  intro uNext vNext uNext₀
  have huNext : Tendsto uNext (𝓝[>] 0) (𝓝 uNext₀) := by
    have hlim : (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') -
        (dt / dx) * (a * uPredR₀ - a * uPredL₀) = uNext₀ := by
      dsimp only [uNext₀]; rw [jinXinEqCorrector_def]
    rw [← hlim]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (hvR.sub hvL))
  have hvNext : Tendsto vNext (𝓝[>] 0) (𝓝 (a * uNext₀)) := by
    have hden0 : 2 * (0 : ℝ) ^ 2 + 2 * 0 * dt + dt ^ 2 ≠ 0 :=
      (two_mul_sq_add_two_mul_add_sq_pos hdt 0).ne'
    have hnum : Tendsto (fun ε : ℝ ↦
        2 * ε ^ 2 * ((1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') -
          (dt / dx) * (uPredR₀ - uPredL₀)) +
        (2 * ε * dt + dt ^ 2) * a * uNext ε -
        (ε * dt ^ 2 / dx) * (uR - uL - a * (vR - vL)))
        (𝓝[>] 0) (𝓝 (dt ^ 2 * a * uNext₀)) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2 * ((1 / 2) * (vL + vR) + (1 / 8) * (vL' - vR') -
          (dt / dx) * (uPredR₀ - uPredL₀))) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul (hid.pow 2)).mul tendsto_const_nhds
      have h2 : Tendsto (fun ε : ℝ ↦ (2 * ε * dt + dt ^ 2) * a * uNext ε)
          (𝓝[>] 0) (𝓝 (dt ^ 2 * a * uNext₀)) := by
        simpa using ((((tendsto_const_nhds.mul hid).mul tendsto_const_nhds).add
          tendsto_const_nhds).mul tendsto_const_nhds).mul huNext
      have h3 : Tendsto (fun ε : ℝ ↦ (ε * dt ^ 2 / dx) * (uR - uL - a * (vR - vL)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using ((hid.mul tendsto_const_nhds).div_const dx).mul tendsto_const_nhds
      simpa using (h1.add h2).sub h3
    have hden : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2 + 2 * ε * dt + dt ^ 2)
        (𝓝[>] 0) (𝓝 (2 * (0 : ℝ) ^ 2 + 2 * 0 * dt + dt ^ 2)) :=
      (by fun_prop : Continuous fun ε : ℝ ↦ 2 * ε ^ 2 + 2 * ε * dt +
        dt ^ 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hdiv := hnum.div hden hden0
    have hval : dt ^ 2 * a * uNext₀ / (2 * (0 : ℝ) ^ 2 + 2 * 0 * dt + dt ^ 2) = a * uNext₀ := by
      have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt.ne'
      calc dt ^ 2 * a * uNext₀ / (2 * (0 : ℝ) ^ 2 + 2 * 0 * dt + dt ^ 2)
          = (dt ^ 2 * (a * uNext₀)) / dt ^ 2 := by ring
        _ = a * uNext₀ := mul_div_cancel_left₀ _ hdt2
    rw [hval] at hdiv
    exact hdiv
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · exact huNext
  · exact hvNext

/-- End-to-end two-stage Asymptotic-Preserving ($\varepsilon \to 0^+$) convergence of the full
$2 \times 2$ Jin–Xin CS-EBT2 predictor–corrector scheme on well-prepared equilibrium states
`![u, a * u]` and slopes `![u', a * u']`: for every `ε > 0` (`0 < dt`), unique predictor–corrector
states `(UPredL ε, UPredR ε, UNext ε)` exist and converge as `ε → 0⁺` to the scalar `\eqref{Ce0}`
predictor–corrector states embedded on `v = a * u`. -/
theorem jinXinFullSystem_ap_limit_tendsto (a : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (dx uLL uL uR uRR uL' uR' : ℝ) :
    let Dg : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 0], ![a, -1]]
    let uPredL₀ := jinXinEqPredictor a dt dx uL (minmod (uR - uL) (uL - uLL))
    let uPredR₀ := jinXinEqPredictor a dt dx uR (minmod (uRR - uR) (uR - uL))
    let uNext₀ := jinXinEqCorrector a dt dx uL uR uL' uR' uPredL₀ uPredR₀
    ∃ UPredL UPredR UNext : ℝ → Fin 2 → ℝ,
      (∀ {ε : ℝ}, 0 < ε →
        (∀ W, IsCsEbt2SystemPredictor jinXinFlux (jinXinRelaxSource a) ε dt dx
          ![uLL, a * uLL] ![uL, a * uL] ![uR, a * uR] W ↔ W = UPredL ε) ∧
        (∀ W, IsCsEbt2SystemPredictor jinXinFlux (jinXinRelaxSource a) ε dt dx
          ![uL, a * uL] ![uR, a * uR] ![uRR, a * uRR] W ↔ W = UPredR ε) ∧
        (∀ W, IsCsEbt2SystemCorrector jinXinFlux (jinXinRelaxSource a) Dg ε dt dx
          ![uL, a * uL] ![uR, a * uR] ![uL', a * uL'] ![uR', a * uR']
          (UPredL ε) (UPredR ε) W ↔ W = UNext ε)) ∧
      Tendsto UPredL (𝓝[>] 0) (𝓝 ![uPredL₀, a * uPredL₀]) ∧
      Tendsto UPredR (𝓝[>] 0) (𝓝 ![uPredR₀, a * uPredR₀]) ∧
      Tendsto UNext (𝓝[>] 0) (𝓝 ![uNext₀, a * uNext₀]) := by
  intro Dg uPredL₀ uPredR₀ uNext₀
  let vPredL : ℝ → ℝ := fun ε ↦
    (ε * (a * uL) + (dt / 2) * a * uPredL₀ -
      ε * (dt / (2 * dx)) * minmod (uR - uL) (uL - uLL)) / (ε + dt / 2)
  let vPredR : ℝ → ℝ := fun ε ↦
    (ε * (a * uR) + (dt / 2) * a * uPredR₀ -
      ε * (dt / (2 * dx)) * minmod (uRR - uR) (uR - uL)) / (ε + dt / 2)
  let uNext : ℝ → ℝ := fun ε ↦
    (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - (dt / dx) * (vPredR ε - vPredL ε)
  let vNext : ℝ → ℝ := fun ε ↦
    (2 * ε ^ 2 * ((1 / 2) * (a * uL + a * uR) + (1 / 8) * (a * uL' - a * uR') -
        (dt / dx) * (uPredR₀ - uPredL₀)) +
      (2 * ε * dt + dt ^ 2) * a * uNext ε -
      (ε * dt ^ 2 / dx) * (uR - uL - a * (a * uR - a * uL))) /
      (2 * ε ^ 2 + 2 * ε * dt + dt ^ 2)
  refine ⟨fun ε ↦ ![uPredL₀, vPredL ε], fun ε ↦ ![uPredR₀, vPredR ε],
    fun ε ↦ ![uNext ε, vNext ε], ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have hden1 : ε + dt / 2 ≠ 0 := by linarith
    have hden2 : 2 * ε ^ 2 + 2 * ε * dt + dt ^ 2 ≠ 0 :=
      (two_mul_sq_add_two_mul_add_sq_pos hdt ε).ne'
    have huL_eq : uL - (dt / (2 * dx)) * minmod (a * uR - a * uL) (a * uL - a * uLL) =
        uPredL₀ := by
      dsimp only [uPredL₀]
      rw [jinXinEqPredictor_def, ← mul_sub, ← mul_sub, minmod_mul_left]; ring
    have huR_eq : uR - (dt / (2 * dx)) * minmod (a * uRR - a * uR) (a * uR - a * uL) =
        uPredR₀ := by
      dsimp only [uPredR₀]
      rw [jinXinEqPredictor_def, ← mul_sub, ← mul_sub, minmod_mul_left]; ring
    refine ⟨fun W ↦ ?_, fun W ↦ ?_, fun W ↦ ?_⟩
    · rw [vec2_eq_cons W, jinXinFullSystemPredictor_iff_eq hε.ne' hden1, huL_eq]
      constructor
      · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1, vPredL]
      · intro h
        have h0 := congr_fun h 0; have h1 := congr_fun h 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        exact ⟨h0, by simpa only [h0] using h1⟩
    · rw [vec2_eq_cons W, jinXinFullSystemPredictor_iff_eq hε.ne' hden1, huR_eq]
      constructor
      · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1, vPredR]
      · intro h
        have h0 := congr_fun h 0; have h1 := congr_fun h 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        exact ⟨h0, by simpa only [h0] using h1⟩
    · rw [vec2_eq_cons W, jinXinFullSystemCorrector_iff_eq hε.ne' hden2]
      constructor
      · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1, uNext, vNext]
      · intro h
        have h0 := congr_fun h 0; have h1 := congr_fun h 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        exact ⟨h0, by simpa only [h0] using h1⟩
  · exact jinXinFullSystemPredictor_eq_tendsto_zero a hdt dx uLL uL uR
  · exact jinXinFullSystemPredictor_eq_tendsto_zero a hdt dx uL uR uRR
  · have hvL : Tendsto vPredL (𝓝[>] 0) (𝓝 (a * uPredL₀)) :=
      (tendsto_pi_nhds.mp (jinXinFullSystemPredictor_eq_tendsto_zero a hdt dx uLL uL uR)) 1
    have hvR : Tendsto vPredR (𝓝[>] 0) (𝓝 (a * uPredR₀)) :=
      (tendsto_pi_nhds.mp (jinXinFullSystemPredictor_eq_tendsto_zero a hdt dx uL uR uRR)) 1
    exact jinXinFullSystemCorrector_tendsto_zero a hdt dx uL (a * uL) uR (a * uR)
      uL' (a * uL') uR' (a * uR') uPredL₀ uPredR₀ hvL hvR

/-- Spatial-profile MinMod specialization of `jinXinFullSystem_ap_limit_tendsto` at `(x, dx)`
(`0 < dt`) using `vecMinmodGridSlope (fun z ↦ ![u z, a * u z]) dx` (`minmodGridSlope u dx`). -/
theorem jinXinFullSystem_ap_limit_minmod_tendsto (a : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (dx x : ℝ) (u : ℝ → ℝ) :
    let U : ℝ → Fin 2 → ℝ := fun z ↦ ![u z, a * u z]
    let Dg : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 0], ![a, -1]]
    let uPredL₀ := jinXinEqPredictor a dt dx (u (x - dx / 2)) (minmodGridSlope u dx (x - dx / 2))
    let uPredR₀ := jinXinEqPredictor a dt dx (u (x + dx / 2)) (minmodGridSlope u dx (x + dx / 2))
    let uNext_eq := jinXinEqCorrector a dt dx (u (x - dx / 2)) (u (x + dx / 2))
      (minmodGridSlope u dx (x - dx / 2)) (minmodGridSlope u dx (x + dx / 2)) uPredL₀ uPredR₀
    ∃ UPredL UPredR UNext : ℝ → Fin 2 → ℝ,
      (∀ {ε : ℝ}, 0 < ε →
        (∀ W, IsCsEbt2SystemPredictor jinXinFlux (jinXinRelaxSource a) ε dt dx
          (U (x - 3 * dx / 2)) (U (x - dx / 2)) (U (x + dx / 2)) W ↔ W = UPredL ε) ∧
        (∀ W, IsCsEbt2SystemPredictor jinXinFlux (jinXinRelaxSource a) ε dt dx
          (U (x - dx / 2)) (U (x + dx / 2)) (U (x + 3 * dx / 2)) W ↔ W = UPredR ε) ∧
        (∀ W, IsCsEbt2SystemCorrector jinXinFlux (jinXinRelaxSource a) Dg ε dt dx
          (U (x - dx / 2)) (U (x + dx / 2))
          (vecMinmodGridSlope U dx (x - dx / 2)) (vecMinmodGridSlope U dx (x + dx / 2))
          (UPredL ε) (UPredR ε) W ↔ W = UNext ε)) ∧
      Tendsto UPredL (𝓝[>] 0) (𝓝 ![uPredL₀, a * uPredL₀]) ∧
      Tendsto UPredR (𝓝[>] 0) (𝓝 ![uPredR₀, a * uPredR₀]) ∧
      Tendsto UNext (𝓝[>] 0) (𝓝 ![uNext_eq, a * uNext_eq]) := by
  have hsL : minmod (u (x + dx / 2) - u (x - dx / 2))
      (u (x - dx / 2) - u (x - 3 * dx / 2)) = minmodGridSlope u dx (x - dx / 2) := by
    rw [minmodGridSlope_def, show x - dx / 2 + dx = x + dx / 2 by ring,
      show x - dx / 2 - dx = x - 3 * dx / 2 by ring]
  have hsR : minmod (u (x + 3 * dx / 2) - u (x + dx / 2))
      (u (x + dx / 2) - u (x - dx / 2)) = minmodGridSlope u dx (x + dx / 2) := by
    rw [minmodGridSlope_def, show x + dx / 2 + dx = x + 3 * dx / 2 by ring,
      show x + dx / 2 - dx = x - dx / 2 by ring]
  simpa only [hsL, hsR, vecMinmodGridSlope_jinXin_eq] using
    jinXinFullSystem_ap_limit_tendsto a hdt dx
      (u (x - 3 * dx / 2)) (u (x - dx / 2)) (u (x + dx / 2)) (u (x + 3 * dx / 2))
      (minmodGridSlope u dx (x - dx / 2)) (minmodGridSlope u dx (x + dx / 2))

end AsymptoticPreservingLimit

/-! ### 4. Algebraic Reduction and Source Erratum Formulas -/

section AlgebraicAndErratum

/-- Exact algebraic reduction of the two-step $\varepsilon = 0$ predictor–corrector scheme. -/
theorem jinXinEqCorrector_eq (a dt dx uL uR uL' uR' : ℝ) :
    jinXinEqCorrector a dt dx uL uR uL' uR'
        (jinXinEqPredictor a dt dx uL uL') (jinXinEqPredictor a dt dx uR uR') =
      (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') -
        (dt / dx) * a * (uR - uL) + (1 / 2) * a ^ 2 * (dt / dx) ^ 2 * (uR' - uL') := by
  rw [jinXinEqCorrector_def, jinXinEqPredictor_def, jinXinEqPredictor_def]
  rcases eq_or_ne dx 0 with rfl | hdx <;> [simp; (field_simp [hdx]; ring)]

/-- Specialization of `jinXinEqCorrector_eq` under `dt = lam * dx` for `dx ≠ 0`. -/
theorem jinXinEqCorrector_lam_eq (a lam : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (uL uR uL' uR' : ℝ) :
    jinXinEqCorrector a (lam * dx) dx uL uR uL' uR'
        (jinXinEqPredictor a (lam * dx) dx uL uL') (jinXinEqPredictor a (lam * dx) dx uR uR') =
      (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') -
        lam * a * (uR - uL) + (1 / 2) * a ^ 2 * lam ^ 2 * (uR' - uL') := by
  rw [jinXinEqCorrector_eq, mul_div_cancel_right₀ lam hdx]

/-- Intermediate fluid-limit corrector expression omitting the wave speed `a` inside the
predictor increments `(dt / 2) * (u' / dx)`. -/
def paperWrongCen0Mid (a dt dx uL uR uL' uR' : ℝ) : ℝ :=
  (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') -
    (dt / dx) * a * ((uR - (dt / 2) * (uR' / dx)) - (uL - (dt / 2) * (uL' / dx)))

/-- Fluid-limit pre-limit corrector expression writing `+(1 / 2) * a * lam ^ 2 * (vL' - vR')`
(`v_k' = a * u_k'`), reversing the sign of the slope difference. -/
def paperWrongCen0Last (a lam uL uR uL' uR' : ℝ) : ℝ :=
  (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') -
    lam * a * (uR - uL) + (1 / 2) * a * lam ^ 2 * (a * uL' - a * uR')

section
variable (a lam dt dx uL uR uL' uR' : ℝ)
theorem paperWrongCen0Mid_def : paperWrongCen0Mid a dt dx uL uR uL' uR' =
    (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') -
      (dt / dx) * a * ((uR - (dt / 2) * (uR' / dx)) - (uL - (dt / 2) * (uL' / dx))) := by rfl
theorem paperWrongCen0Last_def : paperWrongCen0Last a lam uL uR uL' uR' =
    (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') -
      lam * a * (uR - uL) + (1 / 2) * a * lam ^ 2 * (a * uL' - a * uR') := by rfl
end

/-- Expanded form of `paperWrongCen0Mid` under `dt = lam * dx` for `dx ≠ 0`. -/
theorem paperWrongCen0Mid_lam_eq (a lam : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (uL uR uL' uR' : ℝ) :
    paperWrongCen0Mid a (lam * dx) dx uL uR uL' uR' = (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') -
      lam * a * (uR - uL) + (1 / 2) * a * lam ^ 2 * (uR' - uL') := by
  rw [paperWrongCen0Mid_def]; field_simp [hdx]; ring

/-- Discrepancy between the true $\varepsilon = 0$ scheme and `paperWrongCen0Mid` (`dx ≠ 0`). -/
theorem jinXinEqCorrector_sub_paperWrongCen0Mid (a lam : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (uL uR uL' uR' : ℝ) : jinXinEqCorrector a (lam * dx) dx uL uR uL' uR'
      (jinXinEqPredictor a (lam * dx) dx uL uL') (jinXinEqPredictor a (lam * dx) dx uR uR') -
    paperWrongCen0Mid a (lam * dx) dx uL uR uL' uR' =
    (1 / 2) * a * (a - 1) * lam ^ 2 * (uR' - uL') := by
  rw [jinXinEqCorrector_lam_eq a lam hdx, paperWrongCen0Mid_lam_eq a lam hdx]; ring

/-- Expanded form of `paperWrongCen0Last` exhibiting the sign flip. -/
theorem paperWrongCen0Last_eq (a lam uL uR uL' uR' : ℝ) :
    paperWrongCen0Last a lam uL uR uL' uR' = (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') -
      lam * a * (uR - uL) - (1 / 2) * a ^ 2 * lam ^ 2 * (uR' - uL') := by
  rw [paperWrongCen0Last_def]; ring

/-- Discrepancy between the true $\varepsilon = 0$ scheme and `paperWrongCen0Last` (`dx ≠ 0`). -/
theorem jinXinEqCorrector_sub_paperWrongCen0Last (a lam : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (uL uR uL' uR' : ℝ) : jinXinEqCorrector a (lam * dx) dx uL uR uL' uR'
      (jinXinEqPredictor a (lam * dx) dx uL uL') (jinXinEqPredictor a (lam * dx) dx uR uR') -
    paperWrongCen0Last a lam uL uR uL' uR' = a ^ 2 * lam ^ 2 * (uR' - uL') := by
  rw [jinXinEqCorrector_lam_eq a lam hdx, paperWrongCen0Last_eq]; ring

end AlgebraicAndErratum

/-! ### 5. Second-Order Consistency, Traveling-Wave Realization, and Erratum Witness -/

section Consistency

/-- Third-order asymptotic expansion of the $\varepsilon = 0$ scheme as `dx → 0⁺`. -/
theorem jinXinEqCorrector_expansion_isBigO (a lam : ℝ) {u A : ℝ → ℝ} {uPrime : ℝ → ℝ → ℝ}
    {x : ℝ} (hu : ContDiff ℝ 3 u) (hA : DifferentiableAt ℝ A x)
    (hp : (fun dx ↦ uPrime dx (x + dx / 2) / dx - (deriv u (x + dx / 2) + A (x + dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm : (fun dx ↦ uPrime dx (x - dx / 2) / dx - (deriv u (x - dx / 2) + A (x - dx / 2) * dx))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦ jinXinEqCorrector a (lam * dx) dx (u (x - dx / 2)) (u (x + dx / 2))
        (uPrime dx (x - dx / 2)) (uPrime dx (x + dx / 2))
        (jinXinEqPredictor a (lam * dx) dx (u (x - dx / 2)) (uPrime dx (x - dx / 2)))
        (jinXinEqPredictor a (lam * dx) dx (u (x + dx / 2)) (uPrime dx (x + dx / 2))) -
      (u x - a * lam * dx * deriv u x +
        (1 / 2) * a ^ 2 * lam ^ 2 * dx ^ 2 * iteratedDeriv 2 u x))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hmid := midpoint_reconstruction_isBigO hu hA hp hm
  have hcd := (isBigO_mul_dx_of_isBigO (central_diff_half_isBigO hu x)).const_mul_left (-lam * a)
  have hsd := (isBigO_mul_dx_of_isBigO (isBigO_mul_dx_of_isBigO
    ((slope_diff_second_deriv_isBigO hu hA hp hm).congr_right
      fun dx ↦ (pow_one dx).symm))).const_mul_left ((1 / 2) * a ^ 2 * lam ^ 2)
  refine ((hmid.add hcd).add hsd).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  rw [jinXinEqCorrector_lam_eq a lam hdx.ne']; field_simp [hdx.ne']; ring

private lemma hasDerivAt_slice_fst {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (τ y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u (s, y)) (fderiv ℝ u (τ, y) (1, 0)) τ :=
  ((hu.differentiable (by norm_num)) (τ, y)).hasFDerivAt.comp_hasDerivAt τ
    (HasDerivAt.prodMk (hasDerivAt_id τ) (hasDerivAt_const τ y))

private lemma hasDerivAt_slice_snd {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (τ y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ u (τ, z)) (fderiv ℝ u (τ, y) (0, 1)) y :=
  ((hu.differentiable (by norm_num)) (τ, y)).hasFDerivAt.comp_hasDerivAt y
    (HasDerivAt.prodMk (hasDerivAt_const y τ) (hasDerivAt_id y))

private lemma time_deriv_eq_neg_advection {a : ℝ} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hsol : TauCeti.PDE.IsClassicalConservationSolution (fun z ↦ a * z) univ univ u)
    (τ y : ℝ) : fderiv ℝ u (τ, y) (1, 0) = -a * fderiv ℝ u (τ, y) (0, 1) := by
  have ht := hasDerivAt_slice_fst hu τ y; have hx := hasDerivAt_slice_snd hu τ y
  have hpde := ((TauCeti.PDE.isClassicalConservationSolution_iff.mp hsol)
    τ (mem_univ τ) y (mem_univ y)).2.2
  rw [ht.deriv, (hx.const_mul a).deriv] at hpde; linarith

private lemma second_time_deriv_eq_advection_sq {a : ℝ} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hsol : TauCeti.PDE.IsClassicalConservationSolution (fun z ↦ a * z) univ univ u)
    (t x : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ u (s, x)) t = a ^ 2 * iteratedDeriv 2 (fun y ↦ u (t, y)) x := by
  set D2 := fderiv ℝ (fderiv ℝ u) (t, x)
  have hD2 : HasFDerivAt (fderiv ℝ u) D2 (t, x) :=
    ((hu.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) (t, x)).hasFDerivAt
  have ht_fd (v : ℝ × ℝ) : HasDerivAt (fun τ ↦ fderiv ℝ u (τ, x) v) (D2 (1, 0) v) t :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      (hD2.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)))
  have hx_fd (v : ℝ × ℝ) : HasDerivAt (fun y ↦ fderiv ℝ u (t, y) v) (D2 (0, 1) v) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt x
      (hD2.comp_hasDerivAt x (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id x)))
  have hutt : iteratedDeriv 2 (fun s ↦ u (s, x)) t = D2 (1, 0) (1, 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun s ↦ u (s, x)) = fun τ ↦
      fderiv ℝ u (τ, x) (1, 0) from funext fun τ ↦ (hasDerivAt_slice_fst hu τ x).deriv]
    exact (ht_fd (1, 0)).deriv
  have huxx : iteratedDeriv 2 (fun y ↦ u (t, y)) x = D2 (0, 1) (0, 1) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun y ↦ u (t, y)) = fun z ↦
      fderiv ℝ u (t, z) (0, 1) from funext fun z ↦ (hasDerivAt_slice_snd hu t z).deriv]
    exact (hx_fd (0, 1)).deriv
  have heq_t : D2 (1, 0) (1, 0) = -a * D2 (1, 0) (0, 1) := (ht_fd (1, 0)).unique <| by
    rw [show (fun τ ↦ fderiv ℝ u (τ, x) (1, 0)) = fun τ ↦ -a * fderiv ℝ u (τ, x) (0, 1) from
      funext fun τ ↦ time_deriv_eq_neg_advection hu hsol τ x]; exact (ht_fd (0, 1)).const_mul (-a)
  have heq_x : D2 (0, 1) (1, 0) = -a * D2 (0, 1) (0, 1) := (hx_fd (1, 0)).unique <| by
    rw [show (fun y ↦ fderiv ℝ u (t, y) (1, 0)) = fun y ↦ -a * fderiv ℝ u (t, y) (0, 1) from
      funext fun y ↦ time_deriv_eq_neg_advection hu hsol t y]; exact (hx_fd (0, 1)).const_mul (-a)
  rw [hutt, huxx, heq_t, (hu.contDiffAt (x := (t, x))).isSymmSndFDerivAt
    (by norm_num) (1, 0) (0, 1), heq_x]; ring

/-- Cauchy–Kowalevski third-order temporal expansion of a `C^3` solution of `u_t + (a u)_x = 0`
at `(t + lam * dx, x)` as `dx → 0⁺`. -/
theorem exact_advection_expansion_isBigO (a lam : ℝ) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hsol : TauCeti.PDE.IsClassicalConservationSolution (fun z ↦ a * z) univ univ u)
    (t x : ℝ) :
    (fun dx : ℝ ↦ u (t + lam * dx, x) - (u (t, x) - a * lam * dx * deriv (fun y ↦ u (t, y)) x +
      (1 / 2) * a ^ 2 * lam ^ 2 * dx ^ 2 * iteratedDeriv 2 (fun y ↦ u (t, y)) x))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hu_t : ContDiff ℝ 3 (fun s ↦ u (s, x)) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hdt : deriv (fun s ↦ u (s, x)) t = -a * deriv (fun y ↦ u (t, y)) x := by
    rw [(hasDerivAt_slice_fst hu t x).deriv, (hasDerivAt_slice_snd hu t x).deriv]
    exact time_deriv_eq_neg_advection hu hsol t x
  refine (taylor_order3_shift_isBigO_nhdsWithin hu_t t lam).congr_left fun dx ↦ ?_
  rw [hdt, second_time_deriv_eq_advection_sq hu hsol t x]; ring

/-- Second-order (`O(dx^3)` step) consistency of `jinXinEqCorrector` on `u_t + (a u)_x = 0`. -/
theorem jinXinEq_secondOrder_consistent (a lam : ℝ) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hsol : TauCeti.PDE.IsClassicalConservationSolution (fun z ↦ a * z) univ univ u)
    (t x : ℝ) {A : ℝ → ℝ} {uPrime : ℝ → ℝ → ℝ} (hA : DifferentiableAt ℝ A x)
    (hp : (fun dx ↦ uPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ u (t, y)) (x + dx / 2) + A (x + dx / 2) * dx)) =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm : (fun dx ↦ uPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ u (t, y)) (x - dx / 2) + A (x - dx / 2) * dx)) =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦ jinXinEqCorrector a (lam * dx) dx (u (t, x - dx / 2)) (u (t, x + dx / 2))
        (uPrime dx (x - dx / 2)) (uPrime dx (x + dx / 2))
        (jinXinEqPredictor a (lam * dx) dx (u (t, x - dx / 2)) (uPrime dx (x - dx / 2)))
        (jinXinEqPredictor a (lam * dx) dx (u (t, x + dx / 2)) (uPrime dx (x + dx / 2))) -
      u (t + lam * dx, x)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hu_x : ContDiff ℝ 3 (fun y ↦ u (t, y)) := hu.comp (contDiff_const.prodMk contDiff_id)
  exact ((jinXinEqCorrector_expansion_isBigO a lam hu_x hA hp hm).sub
    (exact_advection_expansion_isBigO a lam hu hsol t x)).congr_left fun _ ↦ by ring

/-- Local truncation error `(uNum - uExact) / (lam * dx) = O(dx^2)` for `lam ≠ 0`. -/
theorem jinXinEq_truncationError_isBigO (a : ℝ) {lam : ℝ} (hlam : lam ≠ 0) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 3 u)
    (hsol : TauCeti.PDE.IsClassicalConservationSolution (fun z ↦ a * z) univ univ u)
    (t x : ℝ) {A : ℝ → ℝ} {uPrime : ℝ → ℝ → ℝ} (hA : DifferentiableAt ℝ A x)
    (hp : (fun dx ↦ uPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ u (t, y)) (x + dx / 2) + A (x + dx / 2) * dx)) =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm : (fun dx ↦ uPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ u (t, y)) (x - dx / 2) + A (x - dx / 2) * dx)) =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    (fun dx : ℝ ↦ (jinXinEqCorrector a (lam * dx) dx (u (t, x - dx / 2)) (u (t, x + dx / 2))
        (uPrime dx (x - dx / 2)) (uPrime dx (x + dx / 2))
        (jinXinEqPredictor a (lam * dx) dx (u (t, x - dx / 2)) (uPrime dx (x - dx / 2)))
        (jinXinEqPredictor a (lam * dx) dx (u (t, x + dx / 2)) (uPrime dx (x + dx / 2))) -
      u (t + lam * dx, x)) / (lam * dx)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  refine (Asymptotics.isBigO_const_mul_left_iff hlam).mp ?_
  refine (isBigO_div_dx_of_isBigO
    (jinXinEq_secondOrder_consistent a lam hu hsol t x hA hp hm)).congr' ?_
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx); field_simp [hlam, hdx.ne']

/-- Traveling wave `(t, x) ↦ Real.sin (x - a * t)` solves `u_t + (a u)_x = 0` globally. -/
theorem isClassicalConservationSolution_sin_wave (a : ℝ) :
    TauCeti.PDE.IsClassicalConservationSolution (fun z ↦ a * z) univ univ
      (fun q : ℝ × ℝ ↦ Real.sin (q.2 - a * q.1)) := by
  rw [TauCeti.PDE.isClassicalConservationSolution_iff]; intro t _ x _
  have ht := ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul a)).sin
  have hx := (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (a * t))).sin).const_mul a
  refine ⟨ht.differentiableAt, hx.differentiableAt, ?_⟩; rw [ht.deriv, hx.deriv]; ring

private lemma sin_wave_slope_expansion (a t x : ℝ) (hcos : Real.cos (x - a * t) ≠ 0)
    (hsin : Real.sin (x - a * t) ≠ 0) :
    let u : ℝ × ℝ → ℝ := fun q ↦ Real.sin (q.2 - a * q.1)
    let uPrime : ℝ → ℝ → ℝ := fun dx y ↦ minmodGridSlope (fun z ↦ u (t, z)) dx y
    ContDiff ℝ 3 u ∧ iteratedDeriv 2 (fun y ↦ u (t, y)) x = -Real.sin (x - a * t) ∧
      ∃ A : ℝ → ℝ, DifferentiableAt ℝ A x ∧
        (fun dx ↦ uPrime dx (x + dx / 2) / dx - (deriv (fun y ↦ u (t, y)) (x + dx / 2) +
          A (x + dx / 2) * dx)) =O[𝓝[>] 0] (fun dx ↦ dx ^ 2) ∧
        (fun dx ↦ uPrime dx (x - dx / 2) / dx - (deriv (fun y ↦ u (t, y)) (x - dx / 2) +
          A (x - dx / 2) * dx)) =O[𝓝[>] 0] (fun dx ↦ dx ^ 2) := by
  intro u uPrime
  have hu : ContDiff ℝ 3 u :=
    Real.contDiff_sin.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  have hu_x : ContDiff ℝ 3 (fun y ↦ u (t, y)) := hu.comp (contDiff_const.prodMk contDiff_id)
  have h1 : deriv (fun y ↦ u (t, y)) = fun y ↦ Real.cos (y - a * t) := by
    ext y; rw [(((hasDerivAt_id' y).fun_sub (hasDerivAt_const y (a * t))).sin).deriv]; ring
  have h2 : iteratedDeriv 2 (fun y ↦ u (t, y)) x = -Real.sin (x - a * t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
      (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (a * t))).cos).deriv]; ring
  exact ⟨hu, h2, exists_minmodGridSlope_smooth_expansion hu_x (by rw [h1]; exact hcos)
    (by rw [h2]; exact neg_ne_zero.mpr hsin)⟩

/-- Second-order consistency on `Real.sin (x - a * t)` away from `cos = 0` and `sin = 0`. -/
theorem jinXinEq_secondOrder_consistent_sin (a lam t x : ℝ)
    (hcos : Real.cos (x - a * t) ≠ 0) (hsin : Real.sin (x - a * t) ≠ 0) :
    let u : ℝ × ℝ → ℝ := fun q ↦ Real.sin (q.2 - a * q.1)
    let uPrime : ℝ → ℝ → ℝ := fun dx y ↦ minmodGridSlope (fun z ↦ u (t, z)) dx y
    (fun dx : ℝ ↦ jinXinEqCorrector a (lam * dx) dx (u (t, x - dx / 2)) (u (t, x + dx / 2))
        (uPrime dx (x - dx / 2)) (uPrime dx (x + dx / 2))
        (jinXinEqPredictor a (lam * dx) dx (u (t, x - dx / 2)) (uPrime dx (x - dx / 2)))
        (jinXinEqPredictor a (lam * dx) dx (u (t, x + dx / 2)) (uPrime dx (x + dx / 2))) -
      u (t + lam * dx, x)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  intro u uPrime; obtain ⟨hu, _, A, hA, hp, hm⟩ := sin_wave_slope_expansion a t x hcos hsin
  exact jinXinEq_secondOrder_consistent a lam hu (isClassicalConservationSolution_sin_wave a)
    t x hA hp hm

/-- Concrete space-time instantiation of `jinXinEq_secondOrder_consistent_sin` at `(0, pi/4)`. -/
theorem jinXinEq_secondOrder_consistent_sin_pi_div_four (a lam : ℝ) :
    let u : ℝ × ℝ → ℝ := fun q ↦ Real.sin (q.2 - a * q.1)
    let uPrime : ℝ → ℝ → ℝ := fun dx y ↦ minmodGridSlope (fun z ↦ u (0, z)) dx y
    (fun dx : ℝ ↦ jinXinEqCorrector a (lam * dx) dx (u (0, Real.pi / 4 - dx / 2))
        (u (0, Real.pi / 4 + dx / 2)) (uPrime dx (Real.pi / 4 - dx / 2))
        (uPrime dx (Real.pi / 4 + dx / 2))
        (jinXinEqPredictor a (lam * dx) dx (u (0, Real.pi / 4 - dx / 2))
          (uPrime dx (Real.pi / 4 - dx / 2)))
        (jinXinEqPredictor a (lam * dx) dx (u (0, Real.pi / 4 + dx / 2))
          (uPrime dx (Real.pi / 4 + dx / 2))) -
      u (0 + lam * dx, Real.pi / 4)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) :=
  jinXinEq_secondOrder_consistent_sin a lam 0 (Real.pi / 4) (by simp) (by simp)

/-- `paperWrongCen0Last` fails `O(dx ^ 3)` consistency when `a ≠ 0`, `lam ≠ 0`, `u_xx ≠ 0`. -/
theorem not_paperWrongCen0Last_secondOrder_consistent {a lam : ℝ} (ha : a ≠ 0) (hlam : lam ≠ 0)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hsol : TauCeti.PDE.IsClassicalConservationSolution (fun z ↦ a * z) univ univ u)
    {t x : ℝ} (hu2 : iteratedDeriv 2 (fun y ↦ u (t, y)) x ≠ 0)
    {A : ℝ → ℝ} {uPrime : ℝ → ℝ → ℝ} (hA : DifferentiableAt ℝ A x)
    (hp : (fun dx ↦ uPrime dx (x + dx / 2) / dx -
      (deriv (fun y ↦ u (t, y)) (x + dx / 2) + A (x + dx / 2) * dx)) =O[𝓝[>] 0] (fun dx ↦ dx ^ 2))
    (hm : (fun dx ↦ uPrime dx (x - dx / 2) / dx -
      (deriv (fun y ↦ u (t, y)) (x - dx / 2) + A (x - dx / 2) * dx)) =O[𝓝[>] 0] (fun dx ↦ dx ^ 2)) :
    ¬ ((fun dx : ℝ ↦ paperWrongCen0Last a lam (u (t, x - dx / 2)) (u (t, x + dx / 2))
        (uPrime dx (x - dx / 2)) (uPrime dx (x + dx / 2)) -
      u (t + lam * dx, x)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3)) := by
  intro hwrong
  have hsub : (fun dx ↦ a ^ 2 * lam ^ 2 * (uPrime dx (x + dx / 2) - uPrime dx (x - dx / 2)))
      =O[𝓝[>] 0] (fun dx ↦ dx ^ 3) := by
    refine ((jinXinEq_secondOrder_consistent a lam hu hsol t x hA hp hm).sub hwrong).congr' ?_
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
    rw [← jinXinEqCorrector_sub_paperWrongCen0Last a lam hdx.ne']; ring
  have hdiv : (fun dx ↦
      a ^ 2 * lam ^ 2 * ((uPrime dx (x + dx / 2) - uPrime dx (x - dx / 2)) / dx ^ 2))
      =O[𝓝[>] 0] (fun dx ↦ dx) := by
    refine (isBigO_div_dx_of_isBigO (isBigO_div_dx_of_isBigO hsub)).congr' ?_
      (Filter.Eventually.of_forall fun dx ↦ pow_one dx)
    filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx); field_simp [hdx.ne']
  have hu_x : ContDiff ℝ 3 (fun y ↦ u (t, y)) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hconst : (fun _ : ℝ ↦ a ^ 2 * lam ^ 2 * iteratedDeriv 2 (fun y ↦ u (t, y)) x)
      =O[𝓝[>] 0] (fun dx ↦ dx) := (hdiv.sub ((slope_diff_second_deriv_isBigO hu_x hA hp
        hm).const_mul_left (a ^ 2 * lam ^ 2))).congr_left fun _ ↦ by ring
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hlam)) hu2
    (tendsto_nhds_unique tendsto_const_nhds
      (hconst.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)))

/-- Counterexample on `Real.sin (x - a * t)` at `(0, pi / 4)` for `a ≠ 0`, `lam ≠ 0`. -/
theorem not_paperWrongCen0Last_secondOrder_consistent_sin_pi_div_four
    {a lam : ℝ} (ha : a ≠ 0) (hlam : lam ≠ 0) :
    let u : ℝ × ℝ → ℝ := fun q ↦ Real.sin (q.2 - a * q.1)
    let uPrime : ℝ → ℝ → ℝ := fun dx y ↦ minmodGridSlope (fun z ↦ u (0, z)) dx y
    ¬ ((fun dx : ℝ ↦ paperWrongCen0Last a lam (u (0, Real.pi / 4 - dx / 2))
        (u (0, Real.pi / 4 + dx / 2)) (uPrime dx (Real.pi / 4 - dx / 2))
        (uPrime dx (Real.pi / 4 + dx / 2)) -
      u (0 + lam * dx, Real.pi / 4)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3)) := by
  intro u uPrime
  have hcos : Real.cos (Real.pi / 4 - a * 0) ≠ 0 := by simp
  have hsin : Real.sin (Real.pi / 4 - a * 0) ≠ 0 := by simp
  obtain ⟨hu, h2, A, hA, hp, hm⟩ := sin_wave_slope_expansion a 0 (Real.pi / 4) hcos hsin
  exact not_paperWrongCen0Last_secondOrder_consistent ha hlam hu
    (isClassicalConservationSolution_sin_wave a) (by rw [h2]; exact neg_ne_zero.mpr hsin)
    hA hp hm

/-- Zero-parameter counterexample at `a = 1 / 2`, `lam = 1 / 2`, `t = 0`, `x = Real.pi / 4`. -/
theorem not_paperWrongCen0Last_secondOrder_consistent_witness :
    let u : ℝ × ℝ → ℝ := fun q ↦ Real.sin (q.2 - (1 / 2 : ℝ) * q.1)
    let uPrime : ℝ → ℝ → ℝ := fun dx y ↦ minmodGridSlope (fun z ↦ u (0, z)) dx y
    ¬ ((fun dx : ℝ ↦ paperWrongCen0Last (1 / 2) (1 / 2) (u (0, Real.pi / 4 - dx / 2))
        (u (0, Real.pi / 4 + dx / 2)) (uPrime dx (Real.pi / 4 - dx / 2))
        (uPrime dx (Real.pi / 4 + dx / 2)) -
      u (0 + (1 / 2) * dx, Real.pi / 4)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3)) :=
  not_paperWrongCen0Last_secondOrder_consistent_sin_pi_div_four (by norm_num) (by norm_num)

end Consistency

end

end Papers.arxiv_2510_08134
