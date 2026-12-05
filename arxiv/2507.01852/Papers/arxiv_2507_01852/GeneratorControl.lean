/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, Koto Omiloli, Ayobami
   Olajube, Olugbenga Anubi, "Predictive Energy Management for Mitigating Load Altering Attacks
   for Islanded Microgrids Using Battery Energy Storage Systems", arXiv:2507.01852,
   https://arxiv.org/abs/2507.01852. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_01852.GeneratorPrimeMover

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gas-Turbine-Driven AC Generator Adaptive Voltage Control

Formalization of the second half of Section 3.1 of Vedula–Omiloli–Olajube–Anubi
(`arXiv:2507.01852`): open-loop dq-frame electrical dynamics, linear regressor parameterization,
adaptive voltage control and parameter update laws, Lyapunov/Barbalat voltage regulation, uniform
Lyapunov stability of the origin, and kernel non-convergence counterexamples.

## Main declarations

- `Papers.arxiv_2507_01852.IsGenElecDynamics`,
  `Papers.arxiv_2507_01852.voltageError`,
  `Papers.arxiv_2507_01852.filteredError`,
  `Papers.arxiv_2507_01852.regressorY`,
  `Papers.arxiv_2507_01852.regressorYAdj`,
  `Papers.arxiv_2507_01852.hasDerivWithinAt_filteredError_openLoop`: open-loop electrical dynamics
  and linear regressor parameterization (plus `openLoop_L151_erratum_counterexample`).
- `Papers.arxiv_2507_01852.GenClosedLoopState`,
  `Papers.arxiv_2507_01852.genClosedLoopVF`,
  `Papers.arxiv_2507_01852.isGenClosedLoop_iff_elec_adaptive`,
  `Papers.arxiv_2507_01852.genLyapunov`,
  `Papers.arxiv_2507_01852.genLyapunovFDeriv_genClosedLoopVF`,
  `Papers.arxiv_2507_01852.prop1_global_existence_boundedness_and_regulation`,
  `Papers.arxiv_2507_01852.prop1_origin_lyapunov_stable`,
  `Papers.arxiv_2507_01852.prop1_not_asymptotically_stable_origin`: closed-loop adaptive
  control, Lyapunov dissipation, $L^2$ integrability, Barbalat voltage regulation, uniform
  Lyapunov stability, and kernel non-convergence counterexample.

## Source correspondence

- `main.tex` (`arXiv:2507.01852`, Section 3.1, lines 115–199):
  - Eq. `\eqref{ac_dynamics}`b–c (lines 115–116): `IsGenElecDynamics`.
  - Voltage error & filtered error `\eqref{filtered_error_dynamics}` (lines 129–139):
    `voltageError`, `filteredError`.
  - Open-loop filtered error `\eqref{open_loop_filtered_error}` & `\eqref{parameterized_open_loop}`
    (lines 149–159): `regressorY`, `hasDerivWithinAt_filteredError_openLoop`.
  - Control/closed-loop/update laws `\eqref{control_law_acgenerator}`,
    `\eqref{closed_loop_acdynamics}`, `\eqref{parameter_proj_update}` (lines 161–172):
    `genClosedLoopVF`, `isGenClosedLoop_iff_elec_adaptive`.
  - `Proposition 1` & proof (lines 174–199): `genLyapunov`, `genLyapunovFDeriv_genClosedLoopVF`,
    `prop1_global_existence_boundedness_and_regulation`, `prop1_origin_lyapunov_stable`.

## Formalization Notes

Three discrepancies in the electrical adaptive control portion of Section 3.1 (`arXiv:2507.01852`,
lines 149–199):
1. Line 151 (`\eqref{open_loop_filtered_error}`): missing factor `l` in `+ ω_e J i` instead of
   `+ l ω_e J i` (`openLoop_L151_erratum_counterexample`, `openLoop_ieee9_L151_erratum`).
2. Line 184 (`\dot{V}` step): printed `-(1/2) \tilde{\theta}^\top \dot{\hat{\theta}}` instead of
   `-(1/\gamma) \tilde{\theta}^\top \dot{\hat{\theta}}` (`lyapunov_L184_erratum`).
3. Lines 174–176 (`Proposition 1`): claims global asymptotic stability of the full origin
   `(η, \tilde{v}_c, \tilde{\theta}) = 0`, whereas `Y(i_0, v_{c_r}) : ℝ^3 → ℝ^2` has nontrivial
   kernel giving nonzero equilibria `(0, 0, thetaTilde0)` (`prop1_not_asymptotically_stable_origin`,
   `prop1_ieee9_stationary_nonconvergence`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2507_01852


/-! ### 4. Open-Loop Electrical Dynamics and Regressor Parameterization -/

section OpenLoopElectrical

/-- Electrical dynamics of the AC generator at constant mechanical speed `ωm` on `[0, ∞)`. -/
def IsGenElecDynamics (p : GenParams) (ωm : ℝ)
    (i vc v : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ t ≥ (0 : ℝ), HasDerivWithinAt i
    ((1 / p.l) • (-(p.r • i t - (p.l * genElecSpeed p ωm) • skewJCLM (i t)) + v t - vc t))
    (Ici 0) t) ∧
  (∀ t ≥ (0 : ℝ), HasDerivWithinAt vc
    ((1 / p.c) • (i t - p.ir) + genElecSpeed p ωm • skewJCLM (vc t)) (Ici 0) t)
theorem isGenElecDynamics_def (p : GenParams) (ωm : ℝ)
    (i vc v : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsGenElecDynamics p ωm i vc v =
      ((∀ t ≥ (0 : ℝ), HasDerivWithinAt i
        ((1 / p.l) • (-(p.r • i t - (p.l * genElecSpeed p ωm) • skewJCLM (i t)) + v t - vc t))
        (Ici 0) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt vc
        ((1 / p.c) • (i t - p.ir) + genElecSpeed p ωm • skewJCLM (vc t)) (Ici 0) t)) := rfl
@[simp, grind =] theorem isGenElecDynamics_iff {p : GenParams} {ωm : ℝ}
    {i vc v : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsGenElecDynamics p ωm i vc v ↔
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt i
        ((1 / p.l) • (-(p.r • i t - (p.l * genElecSpeed p ωm) • skewJCLM (i t)) + v t - vc t))
        (Ici 0) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt vc
        ((1 / p.c) • (i t - p.ir) + genElecSpeed p ωm • skewJCLM (vc t)) (Ici 0) t) := Iff.rfl

/-- Terminal voltage tracking error `ṽ_c = v_c - v_{c_r}`. -/
def voltageError (p : GenParams) (vc : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vc - p.vcr
theorem voltageError_def (p : GenParams) (vc : EuclideanSpace ℝ (Fin 2)) :
    voltageError p vc = vc - p.vcr := rfl
@[simp, grind =] theorem voltageError_apply (p : GenParams) (vc : EuclideanSpace ℝ (Fin 2)) :
    voltageError p vc = vc - p.vcr := rfl

/-- Filtered error variable `η = ṽ_c' + α ṽ_c` expressed in terms of `(i, v_c)`. -/
noncomputable def filteredError (p : GenParams) (α ωm : ℝ)
    (i vc : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / p.c) • (i - p.ir) + genElecSpeed p ωm • skewJCLM vc + α • (vc - p.vcr)
theorem filteredError_def (p : GenParams) (α ωm : ℝ) (i vc : EuclideanSpace ℝ (Fin 2)) :
    filteredError p α ωm i vc =
      (1 / p.c) • (i - p.ir) + genElecSpeed p ωm • skewJCLM vc + α • (vc - p.vcr) := rfl
@[simp, grind =] theorem filteredError_apply (p : GenParams) (α ωm : ℝ)
    (i vc : EuclideanSpace ℝ (Fin 2)) : filteredError p α ωm i vc =
      (1 / p.c) • (i - p.ir) + genElecSpeed p ωm • skewJCLM vc + α • (vc - p.vcr) := rfl

/-- First regressor column `-i`. -/
def regressorCol0 (i : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := -i

/-- Second regressor column `2 ω_e J i - ω_e J i_r + α (i - i_r)`. -/
noncomputable def regressorCol1 (p : GenParams) (ωm α : ℝ)
    (i : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let ωe := genElecSpeed p ωm
  (2 * ωe) • skewJCLM i - ωe • skewJCLM p.ir + α • (i - p.ir)

/-- Third regressor column `-ω_e^2 v_c + α ω_e J v_c`. -/
noncomputable def regressorCol2 (p : GenParams) (ωm α : ℝ)
    (vc : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let ωe := genElecSpeed p ωm
  (-(ωe ^ 2)) • vc + (α * ωe) • skewJCLM vc

/-- Regressor matrix `Y : ℝ^3 →L[ℝ] ℝ^2` linearly parameterizing the open-loop generator
filtered error dynamics. -/
noncomputable def regressorY (p : GenParams) (ωm α : ℝ) (i vc : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (regressorCol0 i) +
  (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (regressorCol1 p ωm α i) +
  (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (regressorCol2 p ωm α vc)
theorem regressorY_def (p : GenParams) (ωm α : ℝ) (i vc : EuclideanSpace ℝ (Fin 2)) :
    regressorY p ωm α i vc =
      (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (regressorCol0 i) +
      (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (regressorCol1 p ωm α i) +
      (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (regressorCol2 p ωm α vc) := rfl
@[simp, grind =] theorem regressorY_apply (p : GenParams) (ωm α : ℝ)
    (i vc : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 3)) :
    regressorY p ωm α i vc θ = θ.ofLp 0 • regressorCol0 i +
      θ.ofLp 1 • regressorCol1 p ωm α i + θ.ofLp 2 • regressorCol2 p ωm α vc := rfl

/-- Adjoint (transpose) regressor operator `Yᵀ : ℝ^2 →L[ℝ] ℝ^3`. -/
noncomputable def regressorYAdj (p : GenParams) (ωm α : ℝ) (i vc : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (innerSL ℝ (regressorCol0 i)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
  (innerSL ℝ (regressorCol1 p ωm α i)).smulRight (EuclideanSpace.single 1 (1 : ℝ)) +
  (innerSL ℝ (regressorCol2 p ωm α vc)).smulRight (EuclideanSpace.single 2 (1 : ℝ))
theorem regressorYAdj_def (p : GenParams) (ωm α : ℝ) (i vc : EuclideanSpace ℝ (Fin 2)) :
    regressorYAdj p ωm α i vc =
      (innerSL ℝ (regressorCol0 i)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
      (innerSL ℝ (regressorCol1 p ωm α i)).smulRight (EuclideanSpace.single 1 (1 : ℝ)) +
      (innerSL ℝ (regressorCol2 p ωm α vc)).smulRight (EuclideanSpace.single 2 (1 : ℝ)) := rfl
@[simp, grind =] theorem regressorYAdj_apply (p : GenParams) (ωm α : ℝ)
    (i vc η : EuclideanSpace ℝ (Fin 2)) : regressorYAdj p ωm α i vc η =
      ⟪regressorCol0 i, η⟫_ℝ • EuclideanSpace.single 0 (1 : ℝ) +
      ⟪regressorCol1 p ωm α i, η⟫_ℝ • EuclideanSpace.single 1 (1 : ℝ) +
      ⟪regressorCol2 p ωm α vc, η⟫_ℝ • EuclideanSpace.single 2 (1 : ℝ) := rfl

/-- Exact adjointness identity `⟪Y θ, η⟫_ℝ = ⟪θ, Yᵀ η⟫_ℝ`. -/
theorem inner_regressorY_eq_regressorYAdj (p : GenParams) (ωm α : ℝ)
    (i vc η : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 3)) :
    ⟪regressorY p ωm α i vc θ, η⟫_ℝ = ⟪θ, regressorYAdj p ωm α i vc η⟫_ℝ := by
  rw [regressorY_apply, regressorYAdj_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  ring

/-- Expansion of `regressorY p ωm α i vc (trueTheta p)`. -/
theorem regressorY_trueTheta_eq (p : GenParams) (ωm α : ℝ) (i vc : EuclideanSpace ℝ (Fin 2)) :
    regressorY p ωm α i vc (trueTheta p) =
      -(p.r • i) + (2 * p.l * genElecSpeed p ωm) • skewJCLM i -
        (p.l * genElecSpeed p ωm) • skewJCLM p.ir -
        (p.c * p.l * genElecSpeed p ωm ^ 2) • vc +
        (α * p.l) • (i - p.ir + (p.c * genElecSpeed p ωm) • skewJCLM vc) := by
  rw [regressorY_apply]
  simp only [trueTheta_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, regressorCol0, regressorCol1, regressorCol2]
  module

/-- **Open-loop filtered error dynamics**: along any trajectory `(i, v_c, v)` satisfying
`IsGenElecDynamics p ωm i vc v` with `IsPosGenParams p`, `c l η' = Y θ + v - v_c` on `[0, ∞)`. -/
theorem hasDerivWithinAt_filteredError_openLoop {p : GenParams} (hp : IsPosGenParams p)
    {ωm α : ℝ} {i vc v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdyn : IsGenElecDynamics p ωm i vc v) :
    ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (fun s ↦ filteredError p α ωm (i s) (vc s))
        ((1 / (p.c * p.l)) •
          (regressorY p ωm α (i t) (vc t) (trueTheta p) + v t - vc t)) (Ici 0) t := by
  intro t ht
  have hi := hdyn.1 t ht; have hvc := hdyn.2 t ht
  have h1 := ((hi.sub_const p.ir).const_smul (1 / p.c)).add
    ((skewJCLM.hasFDerivAt.comp_hasDerivWithinAt t hvc).const_smul (genElecSpeed p ωm))
  have hcomb : HasDerivWithinAt (fun s ↦ filteredError p α ωm (i s) (vc s))
      ((1 / p.c) • ((1 / p.l) •
        (-(p.r • i t - (p.l * genElecSpeed p ωm) • skewJCLM (i t)) + v t - vc t)) +
      genElecSpeed p ωm • skewJCLM ((1 / p.c) • (i t - p.ir) +
        genElecSpeed p ωm • skewJCLM (vc t)) +
      α • ((1 / p.c) • (i t - p.ir) + genElecSpeed p ωm • skewJCLM (vc t))) (Ici 0) t :=
    (h1.add ((hvc.sub_const p.vcr).const_smul α)).congr (fun _ _ ↦ rfl) rfl
  refine hcomb.congr_deriv ?_
  rw [regressorY_trueTheta_eq]
  simp only [map_add, map_sub, map_smul, skewJCLM_sq]
  have hc := hp.c_ne_zero; have hl := hp.l_ne_zero; have hcl := hp.cl_ne_zero
  apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hcl
  simp only [smul_add, smul_sub, smul_neg, smul_smul]; field_simp [hc, hl, hcl]; module

/-- Literal printed open-loop right-hand side (missing factor `l` on `+ ω_e J i`). -/
noncomputable def literalSourceOpenLoopRHS (p : GenParams) (ωm α : ℝ)
    (i vc v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let ωe := genElecSpeed p ωm;
  -(p.r • i - (p.l * ωe) • skewJCLM i) + ωe • skewJCLM i -
    (p.l * ωe) • skewJCLM p.ir - (p.c * p.l * ωe ^ 2) • vc +
    (α * p.l) • (i - p.ir + (p.c * ωe) • skewJCLM vc) + v - vc

/-- Counterexample showing that `literalSourceOpenLoopRHS` disagrees with `Y θ + v - v_c`
whenever `p.l ≠ 1`, `genElecSpeed p ωm ≠ 0`, and `i ≠ 0`. -/
theorem openLoop_L151_erratum_counterexample {p : GenParams} (_hp : IsPosGenParams p)
    (hl1 : p.l ≠ 1) {ωm α : ℝ} (hω : genElecSpeed p ωm ≠ 0)
    {i vc v : EuclideanSpace ℝ (Fin 2)} (hi : i ≠ 0) :
    literalSourceOpenLoopRHS p ωm α i vc v ≠
      regressorY p ωm α i vc (trueTheta p) + v - vc := by
  intro heq
  have hdiff : literalSourceOpenLoopRHS p ωm α i vc v -
      (regressorY p ωm α i vc (trueTheta p) + v - vc) =
      ((1 - p.l) * genElecSpeed p ωm) • skewJCLM i := by
    dsimp only [literalSourceOpenLoopRHS]; rw [regressorY_trueTheta_eq]; module
  rw [heq, sub_self] at hdiff
  have hzero := (smul_eq_zero.mp hdiff.symm).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hl1.symm) hω)
  exact hi (norm_eq_zero.mp (by simpa [norm_skewJCLM] using congrArg norm hzero))

/-- Concrete IEEE 9-bus witness of `openLoop_L151_erratum_counterexample`. -/
theorem openLoop_ieee9_L151_erratum :
    literalSourceOpenLoopRHS ieee9Gen1Params (genSyncMechSpeed 8 60) 1
      ieee9Gen1Params.ir ieee9Gen1Params.vcr 0 ≠
      regressorY ieee9Gen1Params (genSyncMechSpeed 8 60) 1
        ieee9Gen1Params.ir ieee9Gen1Params.vcr (trueTheta ieee9Gen1Params) +
        0 - ieee9Gen1Params.vcr := by
  refine openLoop_L151_erratum_counterexample isPosGenParams_ieee9Gen1Params
    (by rw [ieee9Gen1Params_l]; norm_num) ?_ ?_
  · rw [genElecSpeed_apply, genSyncMechSpeed_apply, ieee9Gen1Params_z]; positivity
  · intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    rw [ieee9Gen1Params_ir] at h0; norm_num at h0

end OpenLoopElectrical

/-! ### 5. Closed-Loop Adaptive System, Lyapunov Dissipation, and Barbalat Convergence -/

section ClosedLoopAdaptive

/-- 7-dimensional closed-loop state `(η, ṽ_c, θ̃)` in `ℝ² × ℝ² × ℝ³`. -/
abbrev GenClosedLoopState :=
  EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)

private noncomputable def projEta : GenClosedLoopState →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) _
private noncomputable def projVtc : GenClosedLoopState →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) _)
private noncomputable def projTheta : GenClosedLoopState →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) _)

/-- Terminal capacitor voltage `v_c = ṽ_c + v_{c_r}` reconstructed from `z`. -/
def closedLoopVc (p : GenParams) (z : GenClosedLoopState) : EuclideanSpace ℝ (Fin 2) :=
  z.2.1 + p.vcr
theorem closedLoopVc_def (p : GenParams) (z : GenClosedLoopState) :
    closedLoopVc p z = z.2.1 + p.vcr := rfl
@[simp, grind =] theorem closedLoopVc_apply (p : GenParams) (z : GenClosedLoopState) :
    closedLoopVc p z = z.2.1 + p.vcr := rfl

/-- Generator current `i = i_r + c (η - α ṽ_c - ω_e J v_c)` reconstructed from `z`. -/
noncomputable def closedLoopCurr (p : GenParams) (ωm α : ℝ) (z : GenClosedLoopState) :
    EuclideanSpace ℝ (Fin 2) :=
  p.ir + p.c • (z.1 - α • z.2.1 - genElecSpeed p ωm • skewJCLM (closedLoopVc p z))
theorem closedLoopCurr_def (p : GenParams) (ωm α : ℝ) (z : GenClosedLoopState) :
    closedLoopCurr p ωm α z =
      p.ir + p.c • (z.1 - α • z.2.1 - genElecSpeed p ωm • skewJCLM (closedLoopVc p z)) := rfl
@[simp, grind =] theorem closedLoopCurr_apply (p : GenParams) (ωm α : ℝ)
    (z : GenClosedLoopState) : closedLoopCurr p ωm α z =
      p.ir + p.c • (z.1 - α • z.2.1 - genElecSpeed p ωm • skewJCLM (closedLoopVc p z)) := rfl

/-- Parameter estimate `θ̂ = θ - θ̃` reconstructed from `z : GenClosedLoopState`. -/
noncomputable def closedLoopThetaHat (p : GenParams) (z : GenClosedLoopState) :
    EuclideanSpace ℝ (Fin 3) := trueTheta p - z.2.2
theorem closedLoopThetaHat_def (p : GenParams) (z : GenClosedLoopState) :
    closedLoopThetaHat p z = trueTheta p - z.2.2 := rfl
@[simp, grind =] theorem closedLoopThetaHat_apply (p : GenParams) (z : GenClosedLoopState) :
    closedLoopThetaHat p z = trueTheta p - z.2.2 := rfl

/-- Adaptive voltage control law `v = -Y θ̂ - k η + v_{c_r}`. -/
noncomputable def closedLoopControl (p : GenParams) (ωm : ℝ) (g : GenCtrlGains)
    (z : GenClosedLoopState) : EuclideanSpace ℝ (Fin 2) :=
  -regressorY p ωm g.α (closedLoopCurr p ωm g.α z) (closedLoopVc p z) (closedLoopThetaHat p z) -
    g.k • z.1 + p.vcr
theorem closedLoopControl_def (p : GenParams) (ωm : ℝ) (g : GenCtrlGains)
    (z : GenClosedLoopState) : closedLoopControl p ωm g z =
      -regressorY p ωm g.α (closedLoopCurr p ωm g.α z) (closedLoopVc p z)
        (closedLoopThetaHat p z) - g.k • z.1 + p.vcr := rfl
@[simp, grind =] theorem closedLoopControl_apply (p : GenParams) (ωm : ℝ) (g : GenCtrlGains)
    (z : GenClosedLoopState) : closedLoopControl p ωm g z =
      -regressorY p ωm g.α (closedLoopCurr p ωm g.α z) (closedLoopVc p z)
        (closedLoopThetaHat p z) - g.k • z.1 + p.vcr := rfl

/-- Autonomous closed-loop vector field for `z = (η, ṽ_c, θ̃)`. -/
noncomputable def genClosedLoopVF (p : GenParams) (ωm : ℝ) (g : GenCtrlGains)
    (z : GenClosedLoopState) : GenClosedLoopState :=
  let i := closedLoopCurr p ωm g.α z; let vc := closedLoopVc p z
  ( (1 / (p.c * p.l)) • (regressorY p ωm g.α i vc z.2.2 - g.k • z.1 - z.2.1), z.1 - g.α • z.2.1,
    -g.γ • regressorYAdj p ωm g.α i vc z.1 )
theorem genClosedLoopVF_def (p : GenParams) (ωm : ℝ) (g : GenCtrlGains)
    (z : GenClosedLoopState) : genClosedLoopVF p ωm g z =
      let i := closedLoopCurr p ωm g.α z; let vc := closedLoopVc p z
      ( (1 / (p.c * p.l)) • (regressorY p ωm g.α i vc z.2.2 - g.k • z.1 - z.2.1), z.1 - g.α • z.2.1,
        -g.γ • regressorYAdj p ωm g.α i vc z.1 ) := rfl
@[simp, grind =] theorem genClosedLoopVF_apply (p : GenParams) (ωm : ℝ) (g : GenCtrlGains)
    (z : GenClosedLoopState) : genClosedLoopVF p ωm g z =
      let i := closedLoopCurr p ωm g.α z; let vc := closedLoopVc p z
      ( (1 / (p.c * p.l)) • (regressorY p ωm g.α i vc z.2.2 - g.k • z.1 - z.2.1), z.1 - g.α • z.2.1,
        -g.γ • regressorYAdj p ωm g.α i vc z.1 ) := rfl

private lemma hasDerivWithinAt_closedLoopState_iff
    {v : GenClosedLoopState} {z : ℝ → GenClosedLoopState} {t : ℝ} :
    HasDerivWithinAt z v (Ici 0) t ↔
      HasDerivWithinAt (fun s ↦ (z s).1) v.1 (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ (z s).2.1) v.2.1 (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ (z s).2.2) v.2.2 (Ici 0) t :=
  ⟨fun hz ↦ ⟨projEta.hasFDerivAt.comp_hasDerivWithinAt t hz,
      projVtc.hasFDerivAt.comp_hasDerivWithinAt t hz,
      projTheta.hasFDerivAt.comp_hasDerivWithinAt t hz⟩,
    fun ⟨h1, h2, h3⟩ ↦ h1.prodMk (h2.prodMk h3)⟩

/-- Exact equivalence between trajectories of `genClosedLoopVF` on `[0, ∞)` and solutions
`(i, v_c, v, θ̂)` of the electrical generator dynamics under the adaptive control and update
laws. -/
theorem isGenClosedLoop_iff_elec_adaptive {p : GenParams} (hp : IsPosGenParams p)
    {ωm : ℝ} {g : GenCtrlGains} (z : ℝ → GenClosedLoopState) :
    (∀ t ≥ (0 : ℝ), HasDerivWithinAt z (genClosedLoopVF p ωm g (z t)) (Ici 0) t) ↔
      let vc := fun t ↦ closedLoopVc p (z t)
      let i := fun t ↦ closedLoopCurr p ωm g.α (z t)
      let θHat := fun t ↦ closedLoopThetaHat p (z t)
      let v := fun t ↦ closedLoopControl p ωm g (z t)
      IsGenElecDynamics p ωm i vc v ∧
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt θHat
          (g.γ • regressorYAdj p ωm g.α (i t) (vc t) (z t).1) (Ici 0) t) ∧
        (∀ t ≥ (0 : ℝ), (z t).1 = filteredError p g.α ωm (i t) (vc t)) := by
  dsimp only
  have hc := hp.c_ne_zero; have hl := hp.l_ne_zero
  constructor
  · intro hz
    have hcomp := fun t ht ↦ hasDerivWithinAt_closedLoopState_iff.mp (hz t ht)
    have hi_sub : ∀ t : ℝ, closedLoopCurr p ωm g.α (z t) - p.ir =
        p.c • ((z t).1 - g.α • (z t).2.1 - genElecSpeed p ωm • skewJCLM (closedLoopVc p (z t))) :=
      fun t ↦ by rw [closedLoopCurr_apply, add_sub_cancel_left]
    have hη_eq : ∀ t : ℝ, (z t).1 =
        filteredError p g.α ωm (closedLoopCurr p ωm g.α (z t)) (closedLoopVc p (z t)) := fun t ↦ by
      rw [filteredError_apply, hi_sub, smul_smul, one_div_mul_cancel hc, one_smul,
        closedLoopVc_apply, add_sub_cancel_right]; module
    have hvc_dyn : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s ↦ closedLoopVc p (z s))
        ((1 / p.c) • (closedLoopCurr p ωm g.α (z t) - p.ir) +
          genElecSpeed p ωm • skewJCLM (closedLoopVc p (z t))) (Ici 0) t := fun t ht ↦ by
      refine ((hcomp t ht).2.1.add_const p.vcr).congr_deriv ?_
      rw [genClosedLoopVF_apply, hi_sub, smul_smul, one_div_mul_cancel hc, one_smul]; module
    have hi_dyn : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s ↦ closedLoopCurr p ωm g.α (z s))
        ((1 / p.l) • (-(p.r • closedLoopCurr p ωm g.α (z t) -
          (p.l * genElecSpeed p ωm) • skewJCLM (closedLoopCurr p ωm g.α (z t))) +
          closedLoopControl p ωm g (z t) - closedLoopVc p (z t))) (Ici 0) t := fun t ht ↦ by
      have h1 := (hcomp t ht).1; have h2 := (hcomp t ht).2.1.const_smul g.α
      have h3 := (skewJCLM.hasFDerivAt.comp_hasDerivWithinAt t (hvc_dyn t ht)).const_smul
        (genElecSpeed p ωm)
      refine (((((h1.sub h2).sub h3).const_smul p.c).const_add p.ir)).congr_deriv ?_
      have hY_rem : regressorY p ωm g.α (closedLoopCurr p ωm g.α (z t)) (closedLoopVc p (z t))
          (z t).2.2 =
          regressorY p ωm g.α (closedLoopCurr p ωm g.α (z t)) (closedLoopVc p (z t))
            (trueTheta p) -
          regressorY p ωm g.α (closedLoopCurr p ωm g.α (z t)) (closedLoopVc p (z t))
            (closedLoopThetaHat p (z t)) := by
        rw [← map_sub]; congr 1; simp [closedLoopThetaHat_apply]
      have hv_eq : closedLoopControl p ωm g (z t) - closedLoopVc p (z t) =
          -regressorY p ωm g.α (closedLoopCurr p ωm g.α (z t)) (closedLoopVc p (z t))
            (closedLoopThetaHat p (z t)) - g.k • (z t).1 - (z t).2.1 := by
        simp only [closedLoopControl_apply, closedLoopVc_apply]; module
      have hsub_z : (z t).1 - g.α • (z t).2.1 =
          (1 / p.c) • (closedLoopCurr p ωm g.α (z t) - p.ir) +
            genElecSpeed p ωm • skewJCLM (closedLoopVc p (z t)) := by
        rw [hi_sub, smul_smul, one_div_mul_cancel hc, one_smul]; module
      apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hl
      rw [show (-(p.r • closedLoopCurr p ωm g.α (z t) -
            (p.l * genElecSpeed p ωm) • skewJCLM (closedLoopCurr p ωm g.α (z t))) +
          closedLoopControl p ωm g (z t) - closedLoopVc p (z t)) =
        -(p.r • closedLoopCurr p ωm g.α (z t) -
            (p.l * genElecSpeed p ωm) • skewJCLM (closedLoopCurr p ωm g.α (z t))) +
          (closedLoopControl p ωm g (z t) - closedLoopVc p (z t)) by module]
      simp only [genClosedLoopVF_apply]
      rw [hsub_z]; simp only [map_add, map_sub, map_smul, skewJCLM_sq]
      have hs_hl : ∀ x : EuclideanSpace ℝ (Fin 2), p.l • (1 / p.l) • x = x := fun x ↦ by
        rw [smul_smul, mul_one_div_cancel hl, one_smul]
      have hs_hcl : ∀ x : EuclideanSpace ℝ (Fin 2),
          p.l • p.c • (1 / (p.c * p.l)) • x = x := fun x ↦ by
        rw [smul_smul, smul_smul, show p.l * p.c * (1 / (p.c * p.l)) = 1 by field_simp [hc, hl],
          one_smul]
      rw [smul_sub, smul_sub, smul_sub, smul_sub, hs_hcl, hs_hl,
        hY_rem, regressorY_trueTheta_eq, hv_eq]
      simp only [smul_add, smul_sub, smul_neg, smul_smul]
      rw [show p.l * (p.c * (g.α * (1 / p.c))) = g.α * p.l by field_simp [hc],
        show p.l * (p.c * (genElecSpeed p ωm * (1 / p.c))) =
          p.l * genElecSpeed p ωm by field_simp [hc]]
      module
    refine ⟨⟨hi_dyn, hvc_dyn⟩, fun t ht ↦ ?_, fun t _ ↦ hη_eq t⟩
    refine ((hasDerivWithinAt_const t (Ici 0) (trueTheta p)).sub (hcomp t ht).2.2).congr_deriv ?_
    simp only [genClosedLoopVF_apply]; module
  · rintro ⟨hdyn, hθ, hη⟩ t ht
    rw [hasDerivWithinAt_closedLoopState_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hopen := hasDerivWithinAt_filteredError_openLoop (α := g.α) hp hdyn t ht
      refine (hopen.congr (fun s hs ↦ hη s hs) (hη t ht)).congr_deriv ?_
      simp only [genClosedLoopVF_apply]; congr 1
      have hsub : trueTheta p - closedLoopThetaHat p (z t) = (z t).2.2 := by
        simp [closedLoopThetaHat_apply]
      have hvc_sub : closedLoopVc p (z t) - p.vcr = (z t).2.1 := by simp [closedLoopVc_apply]
      calc regressorY p ωm g.α (closedLoopCurr p ωm g.α (z t)) (closedLoopVc p (z t))
              (trueTheta p) + closedLoopControl p ωm g (z t) - closedLoopVc p (z t)
          = regressorY p ωm g.α (closedLoopCurr p ωm g.α (z t)) (closedLoopVc p (z t))
              (trueTheta p) - regressorY p ωm g.α (closedLoopCurr p ωm g.α (z t))
              (closedLoopVc p (z t)) (closedLoopThetaHat p (z t)) -
              g.k • (z t).1 - (closedLoopVc p (z t) - p.vcr) := by
            simp only [closedLoopControl_apply]; module
        _ = regressorY p ωm g.α (closedLoopCurr p ωm g.α (z t)) (closedLoopVc p (z t))
              (z t).2.2 - g.k • (z t).1 - (z t).2.1 := by rw [← map_sub, hsub, hvc_sub]
    · have h2 : HasDerivWithinAt (fun s ↦ (z s).2.1)
          ((1 / p.c) • (closedLoopCurr p ωm g.α (z t) - p.ir) +
            genElecSpeed p ωm • skewJCLM (closedLoopVc p (z t))) (Ici 0) t := by
        refine ((hdyn.2 t ht).sub_const p.vcr).congr
          (fun s _ ↦ by simp [closedLoopVc_apply]) (by simp [closedLoopVc_apply])
      refine h2.congr_deriv ?_
      have hηt := hη t ht
      rw [filteredError_apply, closedLoopVc_apply, add_sub_cancel_right] at hηt
      simp only [genClosedLoopVF_apply, closedLoopVc_apply]; rw [hηt]; module
    · have h3 := (hasDerivWithinAt_const t (Ici 0) (trueTheta p)).sub (hθ t ht)
      rw [show ((fun _ : ℝ ↦ trueTheta p) - fun s ↦ closedLoopThetaHat p (z s)) =
        fun s ↦ (z s).2.2 from funext fun s ↦ by simp [closedLoopThetaHat_apply]] at h3
      refine h3.congr_deriv ?_
      simp only [genClosedLoopVF_apply, regressorYAdj_apply, smul_add]; module

private lemma contDiff_closedLoopVc (p : GenParams) : ContDiff ℝ 1 (closedLoopVc p) :=
  projVtc.contDiff.add contDiff_const

private lemma contDiff_closedLoopCurr (p : GenParams) (ωm α : ℝ) :
    ContDiff ℝ 1 (closedLoopCurr p ωm α) :=
  contDiff_const.add ((contDiff_const (c := p.c)).smul
    ((projEta.contDiff.sub ((contDiff_const (c := α)).smul projVtc.contDiff)).sub
      ((contDiff_const (c := genElecSpeed p ωm)).smul
        (skewJCLM.contDiff.comp (contDiff_closedLoopVc p)))))

/-- The autonomous closed-loop vector field `genClosedLoopVF` is `C^1`. -/
theorem contDiff_genClosedLoopVF (p : GenParams) (ωm : ℝ) (g : GenCtrlGains) :
    ContDiff ℝ 1 (genClosedLoopVF p ωm g) := by
  have hη : ContDiff ℝ 1 (fun z : GenClosedLoopState ↦ z.1) := projEta.contDiff
  have hvtc : ContDiff ℝ 1 (fun z : GenClosedLoopState ↦ z.2.1) := projVtc.contDiff
  have htt : ContDiff ℝ 1 (fun z : GenClosedLoopState ↦ z.2.2) := projTheta.contDiff
  have hi := contDiff_closedLoopCurr p ωm g.α; have hvc := contDiff_closedLoopVc p
  have hc0 : ContDiff ℝ 1 (fun z ↦ regressorCol0 (closedLoopCurr p ωm g.α z)) := hi.neg
  have hc1 : ContDiff ℝ 1 (fun z ↦ regressorCol1 p ωm g.α (closedLoopCurr p ωm g.α z)) :=
    (((contDiff_const (c := 2 * genElecSpeed p ωm)).smul (skewJCLM.contDiff.comp hi)).sub
      contDiff_const).add ((contDiff_const (c := g.α)).smul (hi.sub contDiff_const))
  have hc2 : ContDiff ℝ 1 (fun z ↦ regressorCol2 p ωm g.α (closedLoopVc p z)) :=
    ((contDiff_const (c := -(genElecSpeed p ωm ^ 2))).smul hvc).add
      ((contDiff_const (c := g.α * genElecSpeed p ωm)).smul (skewJCLM.contDiff.comp hvc))
  have hY : ContDiff ℝ 1 (fun z : GenClosedLoopState ↦
      regressorY p ωm g.α (closedLoopCurr p ωm g.α z) (closedLoopVc p z) z.2.2) := by
    have hproj : ∀ j : Fin 3, ContDiff ℝ 1 (fun z : GenClosedLoopState ↦ z.2.2.ofLp j) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp htt
    change ContDiff ℝ 1 fun z ↦
      z.2.2.ofLp 0 • regressorCol0 (closedLoopCurr p ωm g.α z) +
      z.2.2.ofLp 1 • regressorCol1 p ωm g.α (closedLoopCurr p ωm g.α z) +
      z.2.2.ofLp 2 • regressorCol2 p ωm g.α (closedLoopVc p z)
    exact (((hproj 0).smul hc0).add ((hproj 1).smul hc1)).add ((hproj 2).smul hc2)
  have hYAdj : ContDiff ℝ 1 (fun z : GenClosedLoopState ↦
      regressorYAdj p ωm g.α (closedLoopCurr p ωm g.α z) (closedLoopVc p z) z.1) := by
    rw [show (fun z : GenClosedLoopState ↦
        regressorYAdj p ωm g.α (closedLoopCurr p ωm g.α z) (closedLoopVc p z) z.1) = fun z ↦
        ⟪regressorCol0 (closedLoopCurr p ωm g.α z), z.1⟫_ℝ •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        ⟪regressorCol1 p ωm g.α (closedLoopCurr p ωm g.α z), z.1⟫_ℝ •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        ⟪regressorCol2 p ωm g.α (closedLoopVc p z), z.1⟫_ℝ •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from
      funext fun z ↦ regressorYAdj_apply _ _ _ _ _ _]
    exact (((hc0.inner ℝ hη).smul (contDiff_const (c := EuclideanSpace.single (0 : Fin 3) 1))).add
      ((hc1.inner ℝ hη).smul (contDiff_const (c := EuclideanSpace.single (1 : Fin 3) 1)))).add
      ((hc2.inner ℝ hη).smul (contDiff_const (c := EuclideanSpace.single (2 : Fin 3) 1)))
  change ContDiff ℝ 1 fun z ↦
    ( (1 / (p.c * p.l)) • (regressorY p ωm g.α (closedLoopCurr p ωm g.α z)
        (closedLoopVc p z) z.2.2 - g.k • z.1 - z.2.1), z.1 - g.α • z.2.1,
      -g.γ • regressorYAdj p ωm g.α (closedLoopCurr p ωm g.α z) (closedLoopVc p z) z.1 )
  exact ((contDiff_const (c := 1 / (p.c * p.l))).smul
    ((hY.sub ((contDiff_const (c := g.k)).smul hη)).sub hvtc)).prodMk
    ((hη.sub ((contDiff_const (c := g.α)).smul hvtc)).prodMk
      ((contDiff_const (c := -g.γ)).smul hYAdj))

/-- The autonomous closed-loop vector field `genClosedLoopVF` is locally Lipschitz on
`Set.univ`. -/
theorem locallyLipschitzOn_genClosedLoopVF (p : GenParams) (ωm : ℝ) (g : GenCtrlGains) :
    LocallyLipschitzOn univ (genClosedLoopVF p ωm g) :=
  (contDiff_genClosedLoopVF p ωm g).locallyLipschitz.locallyLipschitzOn

/-- Closed-loop Lyapunov candidate `V(η, ṽ_c, θ̃) = (c l / 2) ‖η‖² + (1 / (2 γ)) ‖θ̃‖² +
(1 / 2) ‖ṽ_c‖²`. -/
noncomputable def genLyapunov (p : GenParams) (γ : ℝ) (z : GenClosedLoopState) : ℝ :=
  ((p.c * p.l) / 2) * ‖z.1‖ ^ 2 + (1 / (2 * γ)) * ‖z.2.2‖ ^ 2 + (1 / 2) * ‖z.2.1‖ ^ 2
theorem genLyapunov_def (p : GenParams) (γ : ℝ) (z : GenClosedLoopState) : genLyapunov p γ z =
    ((p.c * p.l) / 2) * ‖z.1‖ ^ 2 + (1 / (2 * γ)) * ‖z.2.2‖ ^ 2 + (1 / 2) * ‖z.2.1‖ ^ 2 := rfl
@[simp, grind =] theorem genLyapunov_apply (p : GenParams) (γ : ℝ) (z : GenClosedLoopState) :
    genLyapunov p γ z =
      ((p.c * p.l) / 2) * ‖z.1‖ ^ 2 + (1 / (2 * γ)) * ‖z.2.2‖ ^ 2 + (1 / 2) * ‖z.2.1‖ ^ 2 := rfl
theorem genLyapunov_nonneg {p : GenParams} (hp : IsPosGenParams p) {γ : ℝ} (hγ : 0 < γ)
    (z : GenClosedLoopState) : 0 ≤ genLyapunov p γ z := by
  have hcl := hp.cl_pos; rw [genLyapunov_apply]; positivity

/-- Fréchet derivative of `genLyapunov p γ` at `z : GenClosedLoopState`. -/
noncomputable def genLyapunovFDeriv (p : GenParams) (γ : ℝ) (z : GenClosedLoopState) :
    GenClosedLoopState →L[ℝ] ℝ :=
  (p.c * p.l) • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) _)) +
  (1 / γ) • ((innerSL ℝ z.2.2).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) _))) +
  ((innerSL ℝ z.2.1).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) _)))

/-- `genLyapunov p γ` has Fréchet derivative `genLyapunovFDeriv p γ z` everywhere. -/
theorem hasFDerivAt_genLyapunov (p : GenParams) (γ : ℝ) (z : GenClosedLoopState) :
    HasFDerivAt (genLyapunov p γ) (genLyapunovFDeriv p γ z) z := by
  have hπ1 : HasFDerivAt (fun x : GenClosedLoopState ↦ x.1) projEta z := projEta.hasFDerivAt
  have hπ2 : HasFDerivAt (fun x : GenClosedLoopState ↦ x.2.1) projVtc z := projVtc.hasFDerivAt
  have hπ3 : HasFDerivAt (fun x : GenClosedLoopState ↦ x.2.2) projTheta z := projTheta.hasFDerivAt
  refine (((hπ1.norm_sq).const_mul ((p.c * p.l) / 2)).add
    ((hπ3.norm_sq).const_mul (1 / (2 * γ)))).add ((hπ2.norm_sq).const_mul (1 / 2))
    |>.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro w
  simp only [genLyapunovFDeriv, projEta, projVtc, projTheta, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
  norm_num; ring

/-- Exact closed-loop Lyapunov dissipation identity `V'(z)(f(z)) = -k ‖η‖² - α ‖ṽ_c‖²`. -/
theorem genLyapunovFDeriv_genClosedLoopVF {p : GenParams} (hp : IsPosGenParams p)
    (ωm : ℝ) {g : GenCtrlGains} (hg : IsPosGenCtrlGains g) (z : GenClosedLoopState) :
    genLyapunovFDeriv p g.γ z (genClosedLoopVF p ωm g z) =
      -g.k * ‖z.1‖ ^ 2 - g.α * ‖z.2.1‖ ^ 2 := by
  change (p.c * p.l) * ⟪z.1, (genClosedLoopVF p ωm g z).1⟫_ℝ +
      (1 / g.γ) * ⟪z.2.2, (genClosedLoopVF p ωm g z).2.2⟫_ℝ +
      ⟪z.2.1, (genClosedLoopVF p ωm g z).2.1⟫_ℝ = -g.k * ‖z.1‖ ^ 2 - g.α * ‖z.2.1‖ ^ 2
  rw [genClosedLoopVF_apply]; dsimp only
  have hadj : ⟪z.1, regressorY p ωm g.α (closedLoopCurr p ωm g.α z)
        (closedLoopVc p z) z.2.2⟫_ℝ =
      ⟪z.2.2, regressorYAdj p ωm g.α (closedLoopCurr p ωm g.α z)
        (closedLoopVc p z) z.1⟫_ℝ := by
    rw [real_inner_comm, inner_regressorY_eq_regressorYAdj]
  rw [inner_smul_right, inner_smul_right, inner_sub_right, inner_sub_right,
    inner_sub_right, inner_smul_right, inner_smul_right, hadj,
    real_inner_comm z.2.1 z.1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hc := hp.c_ne_zero; have hl := hp.l_ne_zero; have hγ := hg.γ_pos.ne'
  field_simp [hc, hl, hγ]; ring

/-- Erratum witness for the intermediate expression using `-(1/2)` instead of `-(1/γ)` on
`⟪θ̃, θ̂'⟫`. -/
theorem lyapunov_L184_erratum {p : GenParams} {ωm : ℝ} {g : GenCtrlGains} (hγ2 : g.γ ≠ 2)
    {z : GenClosedLoopState}
    (hcross : ⟪z.1, regressorY p ωm g.α (closedLoopCurr p ωm g.α z)
      (closedLoopVc p z) z.2.2⟫_ℝ ≠ 0) :
    let Y := regressorY p ωm g.α (closedLoopCurr p ωm g.α z) (closedLoopVc p z)
    let YAdj := regressorYAdj p ωm g.α (closedLoopCurr p ωm g.α z) (closedLoopVc p z)
    ⟪z.1, Y z.2.2 - g.k • z.1 - z.2.1⟫_ℝ - (1 / 2 : ℝ) * ⟪z.2.2, g.γ • YAdj z.1⟫_ℝ +
        ⟪z.2.1, z.1 - g.α • z.2.1⟫_ℝ ≠
      -g.k * ‖z.1‖ ^ 2 - g.α * ‖z.2.1‖ ^ 2 := by
  intro Y YAdj heq
  have hadj : ⟪z.2.2, YAdj z.1⟫_ℝ = ⟪z.1, Y z.2.2⟫_ℝ := by
    rw [← inner_regressorY_eq_regressorYAdj, real_inner_comm]
  have h1 : ⟪z.1, Y z.2.2 - g.k • z.1 - z.2.1⟫_ℝ - (1 / 2 : ℝ) * ⟪z.2.2, g.γ • YAdj z.1⟫_ℝ +
      ⟪z.2.1, z.1 - g.α • z.2.1⟫_ℝ =
      (1 - g.γ / 2) * ⟪z.1, Y z.2.2⟫_ℝ + (-g.k * ‖z.1‖ ^ 2 - g.α * ‖z.2.1‖ ^ 2) := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hadj,
      inner_sub_right, inner_smul_right, real_inner_comm z.2.1 z.1, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]; ring
  rw [h1] at heq
  rcases mul_eq_zero.mp (by linarith : (1 - g.γ / 2) * ⟪z.1, Y z.2.2⟫_ℝ = 0) with h0 | h0
  · exact hγ2 (by linarith)
  · exact hcross h0

private lemma genLyapunov_sublevel_subset_closedBall {p : GenParams} (hp : IsPosGenParams p)
    {γ : ℝ} (hγ : 0 < γ) (z₀ : GenClosedLoopState) :
    let V₀ := genLyapunov p γ z₀
    let R := max (max (Real.sqrt (2 * V₀ / (p.c * p.l))) (Real.sqrt (2 * V₀)))
      (Real.sqrt (2 * γ * V₀))
    {z : GenClosedLoopState | genLyapunov p γ z ≤ V₀} ⊆
      Metric.closedBall (0 : GenClosedLoopState) R := by
  intro V₀ R z hz; rw [mem_closedBall_zero_iff]
  have hcl := hp.cl_pos
  have ht1 : 0 ≤ ((p.c * p.l) / 2) * ‖z.1‖ ^ 2 := by positivity
  have ht2 : 0 ≤ (1 / (2 * γ)) * ‖z.2.2‖ ^ 2 := by positivity
  have ht3 : 0 ≤ (1 / 2 : ℝ) * ‖z.2.1‖ ^ 2 := by positivity
  change ((p.c * p.l) / 2) * ‖z.1‖ ^ 2 + (1 / (2 * γ)) * ‖z.2.2‖ ^ 2 +
    (1 / 2) * ‖z.2.1‖ ^ 2 ≤ V₀ at hz
  have hnorm1 : ‖z.1‖ ≤ Real.sqrt (2 * V₀ / (p.c * p.l)) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt
      (by rw [le_div_iff₀ hcl]; linarith : ‖z.1‖ ^ 2 ≤ 2 * V₀ / (p.c * p.l))
  have hnorm2 : ‖z.2.1‖ ≤ Real.sqrt (2 * V₀) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using
      Real.sqrt_le_sqrt (by linarith : ‖z.2.1‖ ^ 2 ≤ 2 * V₀)
  have hnorm3 : ‖z.2.2‖ ≤ Real.sqrt (2 * γ * V₀) := by
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (1 / (2 * γ)) * ‖z.2.2‖ ^ 2 ≤ V₀)
      (by positivity : 0 ≤ 2 * γ)
    rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * γ ≠ 0), one_mul] at h2
    simpa [Real.sqrt_sq (norm_nonneg _)] using
      Real.sqrt_le_sqrt (by linarith : ‖z.2.2‖ ^ 2 ≤ 2 * γ * V₀)
  change max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖) ≤ R
  exact max_le (hnorm1.trans ((le_max_left _ _).trans (le_max_left _ _)))
    (max_le (hnorm2.trans ((le_max_right _ _).trans (le_max_left _ _)))
      (hnorm3.trans (le_max_right _ _)))

private lemma genLyapunov_norm_quad_bounds {p : GenParams} (hp : IsPosGenParams p)
    {γ : ℝ} (hγ : 0 < γ) : ∃ C > (0 : ℝ), ∀ z z₀ : GenClosedLoopState,
      genLyapunov p γ z ≤ genLyapunov p γ z₀ → ‖z‖ ≤ C * ‖z₀‖ := by
  let cmin : ℝ := min (min ((p.c * p.l) / 2) (1 / 2)) (1 / (2 * γ))
  let cmax : ℝ := ((p.c * p.l) / 2) + (1 / (2 * γ)) + (1 / 2)
  have hcmin_pos : 0 < cmin := lt_min (lt_min (div_pos hp.cl_pos two_pos) (by norm_num))
    (div_pos one_pos (mul_pos two_pos hγ))
  have hcmax_pos : 0 < cmax := by have hcl := hp.cl_pos; dsimp only [cmax]; positivity
  refine ⟨Real.sqrt (cmax / cmin),
    Real.sqrt_pos.mpr (div_pos hcmax_pos hcmin_pos), fun z z₀ hle ↦ ?_⟩
  have hV_upper : genLyapunov p γ z₀ ≤ cmax * ‖z₀‖ ^ 2 := by
    have hsq1 : ‖z₀.1‖ ^ 2 ≤ ‖z₀‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (show ‖z₀.1‖ ≤ max ‖z₀.1‖ ‖z₀.2‖ from le_max_left _ _)
    have hsq2 : ‖z₀.2.1‖ ^ 2 ≤ ‖z₀‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (show ‖z₀.2.1‖ ≤ max ‖z₀.1‖ (max ‖z₀.2.1‖ ‖z₀.2.2‖) from
        (le_max_left _ _).trans (le_max_right _ _))
    have hsq3 : ‖z₀.2.2‖ ^ 2 ≤ ‖z₀‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (show ‖z₀.2.2‖ ≤ max ‖z₀.1‖ (max ‖z₀.2.1‖ ‖z₀.2.2‖) from
        (le_max_right _ _).trans (le_max_right _ _))
    have hcl := hp.cl_pos
    calc genLyapunov p γ z₀
        ≤ ((p.c * p.l) / 2) * ‖z₀‖ ^ 2 + (1 / (2 * γ)) * ‖z₀‖ ^ 2 + (1 / 2) * ‖z₀‖ ^ 2 := by
          dsimp [genLyapunov]; gcongr
      _ = cmax * ‖z₀‖ ^ 2 := by dsimp [cmax]; ring
  have hV_lower : cmin * ‖z‖ ^ 2 ≤ genLyapunov p γ z := by
    have hc1 : cmin ≤ (p.c * p.l) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hc2 : cmin ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hc3 : cmin ≤ 1 / (2 * γ) := min_le_right _ _
    have hsum : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2 := by
      change (max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖)) ^ 2 ≤ _
      rcases max_choice ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖) with h1 | h23
      · rw [h1]; linarith [sq_nonneg ‖z.2.1‖, sq_nonneg ‖z.2.2‖]
      · rcases max_choice ‖z.2.1‖ ‖z.2.2‖ with h2 | h3
        · rw [h23, h2]; linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2.2‖]
        · rw [h23, h3]; linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2.1‖]
    calc cmin * ‖z‖ ^ 2 ≤ cmin * (‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hcmin_pos.le
      _ = cmin * ‖z.1‖ ^ 2 + cmin * ‖z.2.2‖ ^ 2 + cmin * ‖z.2.1‖ ^ 2 := by ring
      _ ≤ ((p.c * p.l) / 2) * ‖z.1‖ ^ 2 + (1 / (2 * γ)) * ‖z.2.2‖ ^ 2 +
            (1 / 2) * ‖z.2.1‖ ^ 2 := by gcongr
      _ = genLyapunov p γ z := rfl
  have hsq_le : ‖z‖ ^ 2 ≤ (cmax / cmin) * ‖z₀‖ ^ 2 := by
    have h1 := hV_lower.trans (hle.trans hV_upper)
    rw [div_mul_eq_mul_div, le_div_iff₀ hcmin_pos]; linarith
  have hrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_mul (div_nonneg hcmax_pos.le hcmin_pos.le),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt

private lemma integrableOn_normSq_of_bound {u : ℝ → EuclideanSpace ℝ (Fin 2)} {B c : ℝ}
    (hc : 0 < c) (hu_cont : ContinuousOn u (Ici 0))
    (hbound : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, c * ‖u s‖ ^ 2 ≤ B) :
    IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ici (0 : ℝ)) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (B / c) 0 (fun T ↦ ?_) tendsto_id ?_
  · rcases le_total 0 T with hT | hT
    · exact ((hu_cont.mono Icc_subset_Ici_self).norm.pow 2).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    · change IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioc 0 T) volume
      rw [Ioc_eq_empty (not_lt.mpr hT)]; exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hmul : c * ∫ s in (0 : ℝ)..T, ‖‖u s‖ ^ 2‖ ≤ B := by
      rw [show (fun s ↦ ‖‖u s‖ ^ 2‖) = fun s ↦ ‖u s‖ ^ 2 from
        funext fun s ↦ Real.norm_of_nonneg (sq_nonneg _), ← intervalIntegral.integral_const_mul]
      exact hbound T hT
    exact (le_div_iff₀' hc).mpr hmul

private lemma uniformContinuousOn_of_deriv_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u u' : ℝ → E} {M : ℝ}
    (hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu'_cont : ContinuousOn u' (Ici 0)) (hu'_bd : ∀ t ≥ (0 : ℝ), ‖u' t‖ ≤ M) :
    UniformContinuousOn u (Ici (0 : ℝ)) := by
  have hmem : MemLp u' (⊤ : ENNReal) (volume.restrict (Ici (0 : ℝ))) :=
    memLp_top_of_bound (hu'_cont.aestronglyMeasurable measurableSet_Ici) M
      ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall hu'_bd))
  exact ODE.uniformContinuousOn_of_hasDerivWithinAt_add
    (fun t ht ↦ (hu_deriv t ht).continuousWithinAt)
    (fun t ht ↦ ((hu_deriv t ht.le).mono (Ioi_subset_Ici ht.le)).congr_deriv (by simp))
    integrableOn_zero hmem

private lemma barbalat_normSq_tendsto_zero {u u' : ℝ → EuclideanSpace ℝ (Fin 2)} {R M : ℝ}
    (hu_int : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ici (0 : ℝ)) volume)
    (hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu'_cont : ContinuousOn u' (Ici 0))
    (hu_bd : ∀ t ≥ (0 : ℝ), ‖u t‖ ≤ R) (hu'_bd : ∀ t ≥ (0 : ℝ), ‖u' t‖ ≤ M) :
    Tendsto u atTop (𝓝 0) := by
  have hu_cont : ContinuousOn u (Ici 0) := fun t ht ↦ (hu_deriv t ht).continuousWithinAt
  let g : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2; let g' : ℝ → ℝ := fun t ↦ 2 * ⟪u t, u' t⟫_ℝ
  have hg'_bd : ∀ t ≥ (0 : ℝ), ‖g' t‖ ≤ 2 * (max R 0 * max M 0) := fun t ht ↦ by
    have h1 : ‖u t‖ ≤ max R 0 := (hu_bd t ht).trans (le_max_left _ _)
    have h2 : ‖u' t‖ ≤ max M 0 := (hu'_bd t ht).trans (le_max_left _ _)
    calc ‖g' t‖ = 2 * |⟪u t, u' t⟫_ℝ| := by dsimp [g']; rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * (‖u t‖ * ‖u' t‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
      _ ≤ 2 * (max R 0 * max M 0) := by gcongr
  have hg'_lp : MemLp g' (⊤ : ENNReal) (volume.restrict (Ici (0 : ℝ))) :=
    memLp_top_of_bound ((continuousOn_const.mul (hu_cont.inner hu'_cont)).aestronglyMeasurable
      measurableSet_Ici) _ ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall hg'_bd))
  have hg_lim := (ODE.tendsto_zero_of_integrableOn_of_hasDerivWithinAt_add hu_int
    (hu_cont.norm.pow 2) (fun t ht ↦ by
      simpa only [zero_add] using ((hu_deriv t ht.le).hasDerivAt
        (Ici_mem_nhds ht)).norm_sq.hasDerivWithinAt) integrableOn_zero hg'_lp).2
  have hnorm_lim : Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hg_lim
    change Tendsto (fun x ↦ Real.sqrt (g x)) atTop (𝓝 (Real.sqrt 0)) at hsqrt
    rwa [show (fun x ↦ Real.sqrt (g x)) = fun x ↦ ‖u x‖ from
      funext fun x ↦ Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim

/-- **Truthful adaptive control theorem**: for positive generator parameters `p` and positive
control gains `g`, from any initial state `z₀ = (η₀, ṽ_{c,0}, θ̃₀)`:
1. there exists a unique global forward ODE solution `z` on `[0, ∞)`;
2. `genLyapunov p g.γ ∘ z` is antitone on `[0, ∞)` and `z` is uniformly norm-bounded;
3. the squared norms `‖η(t)‖²` and `‖ṽ_c(t)‖²` are Lebesgue integrable on `[0, ∞)`;
4. `η`, `ṽ_c`, and `z` are uniformly continuous on `[0, ∞)`;
5. `η(t) → 0`, `ṽ_c(t) → 0`, and `v_c(t) → v_{c_r}` as `t → +∞`. -/
theorem prop1_global_existence_boundedness_and_regulation {p : GenParams} (hp : IsPosGenParams p)
    (ωm : ℝ) {g : GenCtrlGains} (hg : IsPosGenCtrlGains g) (z₀ : GenClosedLoopState) :
    ∃ z : ℝ → GenClosedLoopState,
      ODE.IsGlobalForwardODESol (genClosedLoopVF p ωm g) univ z₀ z ∧
      (∀ y : ℝ → GenClosedLoopState,
        ODE.IsGlobalForwardODESol (genClosedLoopVF p ωm g) univ z₀ y → EqOn y z (Ici 0)) ∧
      AntitoneOn (genLyapunov p g.γ ∘ z) (Ici 0) ∧
      (∀ t ≥ (0 : ℝ), genLyapunov p g.γ (z t) ≤ genLyapunov p g.γ z₀) ∧
      (∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ C * ‖z₀‖) ∧
      IntegrableOn (fun t ↦ ‖(z t).1‖ ^ 2) (Ici (0 : ℝ)) volume ∧
      IntegrableOn (fun t ↦ ‖(z t).2.1‖ ^ 2) (Ici (0 : ℝ)) volume ∧
      UniformContinuousOn (fun t ↦ (z t).1) (Ici (0 : ℝ)) ∧
      UniformContinuousOn (fun t ↦ (z t).2.1) (Ici (0 : ℝ)) ∧
      UniformContinuousOn z (Ici (0 : ℝ)) ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (z t).2.1) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ closedLoopVc p (z t)) atTop (𝓝 p.vcr) := by
  let V := genLyapunov p g.γ; let V' := genLyapunovFDeriv p g.γ; let V₀ := V z₀
  let R := max (max (Real.sqrt (2 * V₀ / (p.c * p.l))) (Real.sqrt (2 * V₀)))
    (Real.sqrt (2 * g.γ * V₀))
  let K : Set GenClosedLoopState := Metric.closedBall 0 R
  have hK_comp : IsCompact K := isCompact_closedBall 0 R
  have hsub : {z ∈ univ | V z ≤ V z₀} ⊆ K := fun z hz ↦
    genLyapunov_sublevel_subset_closedBall hp hg.γ_pos z₀ hz.2
  have hdiss : ∀ z ∈ (univ : Set GenClosedLoopState),
      V' z (genClosedLoopVF p ωm g z) ≤ 0 := fun z _ ↦ by
    rw [genLyapunovFDeriv_genClosedLoopVF hp ωm hg z]
    linarith [mul_nonneg hg.k_pos.le (sq_nonneg ‖z.1‖), mul_nonneg hg.α_pos.le (sq_nonneg ‖z.2.1‖)]
  obtain ⟨z, hz, hzK, hVz, huniq⟩ :=
    ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt isOpen_univ
      (locallyLipschitzOn_genClosedLoopVF p ωm g) hK_comp (subset_univ _) (mem_univ z₀) hsub
      (fun z _ ↦ hasFDerivAt_genLyapunov p g.γ z) hdiss
  have hVz_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (V ∘ z) (-g.k * ‖(z t).1‖ ^ 2 - g.α * ‖(z t).2.1‖ ^ 2) (Ici 0) t :=
    fun t ht ↦ ((hasFDerivAt_genLyapunov p g.γ (z t)).comp_hasDerivWithinAt t
      (hz.hasDerivWithinAt ht)).congr_deriv (genLyapunovFDeriv_genClosedLoopVF hp ωm hg (z t))
  have hV_anti : AntitoneOn (V ∘ z) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hVz_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hVz_deriv t (interior_subset ht)).mono interior_subset) fun t _ ↦ by
        linarith [mul_nonneg hg.k_pos.le (sq_nonneg ‖(z t).1‖),
          mul_nonneg hg.α_pos.le (sq_nonneg ‖(z t).2.1‖)]
  obtain ⟨C, hC_pos, hC_bd⟩ := genLyapunov_norm_quad_bounds hp hg.γ_pos
  have hi_sum : ∀ T ≥ (0 : ℝ), IntervalIntegrable
      (fun s ↦ g.k * ‖(z s).1‖ ^ 2 + g.α * ‖(z s).2.1‖ ^ 2) volume 0 T := fun T hT ↦
    ((by fun_prop : Continuous fun x : GenClosedLoopState ↦
      g.k * ‖x.1‖ ^ 2 + g.α * ‖x.2.1‖ ^ 2).comp_continuousOn
      (hz.continuousOn.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc (μ := volume) hT
  have hint_total : ∀ T ≥ (0 : ℝ),
      ∫ s in (0 : ℝ)..T, (g.k * ‖(z s).1‖ ^ 2 + g.α * ‖(z s).2.1‖ ^ 2) ≤ V z₀ := fun T hT ↦ by
    have hcont : ContinuousOn (V ∘ z) (Icc 0 T) :=
      ContinuousOn.mono (fun s hs ↦ (hVz_deriv s hs).continuousWithinAt) Icc_subset_Ici_self
    have hoo : ∀ s ∈ Ioo (0 : ℝ) T,
        HasDerivAt (V ∘ z) (-(g.k * ‖(z s).1‖ ^ 2 + g.α * ‖(z s).2.1‖ ^ 2)) s := fun s hs ↦
      ((hasFDerivAt_genLyapunov p g.γ (z s)).comp_hasDerivAt s (hz.hasDerivAt hs.1)).congr_deriv
        (by rw [genLyapunovFDeriv_genClosedLoopVF hp ωm hg (z s)]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont hoo
      (hi_sum T hT).neg
    rw [intervalIntegral.integral_neg, show (V ∘ z) 0 = V z₀ from congrArg V hz.apply_zero,
      show (V ∘ z) T = V (z T) from rfl] at hftc
    linarith [genLyapunov_nonneg hp hg.γ_pos (z T)]
  have hη_int : IntegrableOn (fun t ↦ ‖(z t).1‖ ^ 2) (Ici (0 : ℝ)) volume := by
    refine integrableOn_normSq_of_bound (B := V z₀) hg.k_pos
      (continuous_fst.comp_continuousOn hz.continuousOn) fun T hT ↦ ?_
    have hi1 : IntervalIntegrable (fun s ↦ g.k * ‖(z s).1‖ ^ 2) volume 0 T :=
      ((by fun_prop : Continuous fun x : GenClosedLoopState ↦ g.k * ‖x.1‖ ^ 2).comp_continuousOn
        (hz.continuousOn.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc (μ := volume) hT
    exact (intervalIntegral.integral_mono_on hT hi1 (hi_sum T hT) fun s _ ↦
      le_add_of_nonneg_right (mul_nonneg hg.α_pos.le (sq_nonneg _))).trans (hint_total T hT)
  have hvtc_int : IntegrableOn (fun t ↦ ‖(z t).2.1‖ ^ 2) (Ici (0 : ℝ)) volume := by
    refine integrableOn_normSq_of_bound (B := V z₀) hg.α_pos
      ((continuous_fst.comp continuous_snd).comp_continuousOn hz.continuousOn) fun T hT ↦ ?_
    have hi1 : IntervalIntegrable (fun s ↦ g.α * ‖(z s).2.1‖ ^ 2) volume 0 T :=
      ((by fun_prop : Continuous fun x : GenClosedLoopState ↦ g.α * ‖x.2.1‖ ^ 2).comp_continuousOn
        (hz.continuousOn.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc (μ := volume) hT
    exact (intervalIntegral.integral_mono_on hT hi1 (hi_sum T hT) fun s _ ↦
      le_add_of_nonneg_left (mul_nonneg hg.k_pos.le (sq_nonneg _))).trans (hint_total T hT)
  have hvf_cont := (contDiff_genClosedLoopVF p ωm g).continuous
  obtain ⟨Mvf, hMvf⟩ := (hK_comp.image hvf_cont).isBounded.exists_norm_le
  have hzf_bd : ∀ t ≥ (0 : ℝ), ‖genClosedLoopVF p ωm g (z t)‖ ≤ Mvf := fun t ht ↦
    hMvf _ ⟨z t, hzK t ht, rfl⟩
  have hzf_cont := hvf_cont.comp_continuousOn hz.continuousOn
  have hη_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (fun s ↦ (z s).1) (genClosedLoopVF p ωm g (z t)).1 (Ici 0) t :=
    fun t ht ↦ (hasDerivWithinAt_closedLoopState_iff.mp (hz.hasDerivWithinAt ht)).1
  have hvtc_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (fun s ↦ (z s).2.1) (genClosedLoopVF p ωm g (z t)).2.1 (Ici 0) t :=
    fun t ht ↦ (hasDerivWithinAt_closedLoopState_iff.mp (hz.hasDerivWithinAt ht)).2.1
  have hη_bd : ∀ t ≥ (0 : ℝ), ‖(z t).1‖ ≤ R := fun t ht ↦
    (le_max_left _ _).trans (mem_closedBall_zero_iff.mp (hzK t ht))
  have hvtc_bd : ∀ t ≥ (0 : ℝ), ‖(z t).2.1‖ ≤ R := fun t ht ↦
    ((le_max_left _ _).trans (le_max_right _ _)).trans (mem_closedBall_zero_iff.mp (hzK t ht))
  have hη'_bd : ∀ t ≥ (0 : ℝ), ‖(genClosedLoopVF p ωm g (z t)).1‖ ≤ Mvf := fun t ht ↦
    (le_max_left _ _).trans (hzf_bd t ht)
  have hvtc'_bd : ∀ t ≥ (0 : ℝ), ‖(genClosedLoopVF p ωm g (z t)).2.1‖ ≤ Mvf := fun t ht ↦
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hzf_bd t ht)
  have hvtc_lim := barbalat_normSq_tendsto_zero hvtc_int hvtc_deriv
    ((continuous_fst.comp continuous_snd).comp_continuousOn hzf_cont) hvtc_bd hvtc'_bd
  exact ⟨z, hz, huniq, hV_anti, hVz, ⟨C, hC_pos, fun t ht ↦ hC_bd (z t) z₀ (hVz t ht)⟩,
    hη_int, hvtc_int,
    uniformContinuousOn_of_deriv_bound hη_deriv (continuous_fst.comp_continuousOn hzf_cont) hη'_bd,
    uniformContinuousOn_of_deriv_bound hvtc_deriv
      ((continuous_fst.comp continuous_snd).comp_continuousOn hzf_cont) hvtc'_bd,
    uniformContinuousOn_of_deriv_bound (fun t ht ↦ hz.hasDerivWithinAt ht) hzf_cont hzf_bd,
    barbalat_normSq_tendsto_zero hη_int hη_deriv (continuous_fst.comp_continuousOn hzf_cont)
      hη_bd hη'_bd,
    hvtc_lim, by simpa [closedLoopVc_apply] using hvtc_lim.add_const p.vcr⟩

/-- **Uniform Lyapunov stability of the origin `(η, ṽ_c, θ̃) = 0`**: for positive generator
parameters `p`, mechanical speed `ωm`, and positive control gains `g`, there exists a constant
`C > 0` independent of initial state `z₀` (and hence for every `ε > 0`, a `δ > 0`) such that
every closed-loop trajectory starting in `‖z₀‖ < δ` remains inside `‖z t‖ < ε` for all `t ≥ 0`
while regulating `η(t) → 0` and `v_c(t) → v_{c_r}`. -/
theorem prop1_origin_lyapunov_stable {p : GenParams} (hp : IsPosGenParams p)
    (ωm : ℝ) {g : GenCtrlGains} (hg : IsPosGenCtrlGains g) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z₀ : GenClosedLoopState, ‖z₀‖ < δ →
      ∃ z : ℝ → GenClosedLoopState,
        ODE.IsGlobalForwardODESol (genClosedLoopVF p ωm g) univ z₀ z ∧
        (∀ t ≥ (0 : ℝ), ‖z t‖ < ε) ∧
        Tendsto (fun t ↦ (z t).1) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ closedLoopVc p (z t)) atTop (𝓝 p.vcr) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := genLyapunov_norm_quad_bounds hp hg.γ_pos
  intro ε hε
  refine ⟨ε / C, div_pos hε hC_pos, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨z, hz, _, _, hVz, _, _, _, _, _, _, hη, _, hvc⟩ :=
    prop1_global_existence_boundedness_and_regulation hp ωm hg z₀
  refine ⟨z, hz, fun t ht ↦ ?_, hη, hvc⟩
  have h1 : ‖z t‖ ≤ C * ‖z₀‖ := hC_bd (z t) z₀ (hVz t ht)
  have h2 : C * ‖z₀‖ < C * (ε / C) := mul_lt_mul_of_pos_left hz₀ hC_pos
  rw [mul_div_cancel₀ _ hC_pos.ne'] at h2
  exact h1.trans_lt h2

/-- **Counterexample to full-state origin stabilization**: for every choice of generator
parameters `p`, mechanical speed `ωm`, and adaptive control gains `g`, the closed-loop system
admits a nonzero equilibrium `z₀ = (0, 0, thetaTilde0) ≠ 0` such that the constant curve
`t ↦ z₀` is a global forward solution that never converges to `0`. -/
theorem prop1_not_asymptotically_stable_origin (p : GenParams) (ωm : ℝ) (g : GenCtrlGains) :
    ∃ thetaTilde0 : EuclideanSpace ℝ (Fin 3), thetaTilde0 ≠ 0 ∧
      let z₀ : GenClosedLoopState := (0, (0, thetaTilde0))
      z₀ ≠ 0 ∧ genClosedLoopVF p ωm g z₀ = 0 ∧
      ODE.IsGlobalForwardODESol (genClosedLoopVF p ωm g) univ z₀ (fun _ ↦ z₀) ∧
      ¬ Tendsto (fun _ : ℝ ↦ z₀) atTop (𝓝 0) := by
  let zZero : GenClosedLoopState := (0, (0, 0))
  let i₀ := closedLoopCurr p ωm g.α zZero; let vc₀ := closedLoopVc p zZero
  let Y₀ := (regressorY p ωm g.α i₀ vc₀).toLinearMap
  have hfin : 0 < Module.finrank ℝ (LinearMap.ker Y₀) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Y₀
    have hdom : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    have hcod : Module.finrank ℝ (LinearMap.range Y₀) ≤ 2 := by
      have h1 := Submodule.finrank_le (LinearMap.range Y₀); rwa [finrank_euclideanSpace_fin] at h1
    omega
  have : Nontrivial (LinearMap.ker Y₀) := Module.nontrivial_of_finrank_pos hfin
  obtain ⟨⟨thetaTilde0, hker⟩, hne⟩ := exists_ne (0 : LinearMap.ker Y₀)
  have hθ_ne : thetaTilde0 ≠ 0 := fun h ↦ hne (Subtype.ext h)
  refine ⟨thetaTilde0, hθ_ne, ?_⟩
  intro z₀
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hθ_ne (congrArg (fun z : GenClosedLoopState ↦ z.2.2) h)
  have hvf : genClosedLoopVF p ωm g z₀ = 0 := by
    have hYθ : regressorY p ωm g.α i₀ vc₀ thetaTilde0 = 0 := LinearMap.mem_ker.mp hker
    have hcurr : closedLoopCurr p ωm g.α z₀ = i₀ := by
      simp [closedLoopCurr_apply, closedLoopVc_apply, i₀, z₀, zZero]
    have hvc : closedLoopVc p z₀ = vc₀ := by simp [closedLoopVc_apply, vc₀, z₀, zZero]
    simp only [genClosedLoopVF_apply, hcurr, hvc, z₀, hYθ]; simp
  exact ⟨hz₀_ne, hvf, ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ by
      rw [hvf]; exact (hasDerivAt_const t z₀).hasDerivWithinAt⟩,
    fun hlim ↦ hz₀_ne (tendsto_nhds_unique tendsto_const_nhds hlim)⟩

/-- Concrete IEEE 9-bus stationary non-convergence counterexample for the adaptive generator
closed loop. -/
theorem prop1_ieee9_stationary_nonconvergence :
    ∃ thetaTilde0 : EuclideanSpace ℝ (Fin 3), thetaTilde0 ≠ 0 ∧
      let z₀ : GenClosedLoopState := (0, (0, thetaTilde0))
      z₀ ≠ 0 ∧ ODE.IsGlobalForwardODESol
        (genClosedLoopVF ieee9Gen1Params (genSyncMechSpeed 8 60) ⟨1, 1, 1⟩)
        univ z₀ (fun _ ↦ z₀) ∧ ¬ Tendsto (fun _ : ℝ ↦ z₀) atTop (𝓝 0) := by
  obtain ⟨thetaTilde0, hne, hz₀, _, hsol, hnot⟩ :=
    prop1_not_asymptotically_stable_origin ieee9Gen1Params (genSyncMechSpeed 8 60) ⟨1, 1, 1⟩
  exact ⟨thetaTilde0, hne, hz₀, hsol, hnot⟩

end ClosedLoopAdaptive

end Papers.arxiv_2507_01852
