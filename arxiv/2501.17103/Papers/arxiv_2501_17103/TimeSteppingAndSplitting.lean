module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Boundary Extrapolation Technique for Finite Difference Methods on Complex Domains
   with Cartesian Meshes", arXiv:2501.17103, https://arxiv.org/abs/2501.17103v1, DOI:
   https://doi.org/10.1007/s10915-015-0043-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Taylor

/-!
# Shu–Osher RK3-TVD Time Integration, Boundary Stages, and Donat–Marquina Flux Splitting

Formalization under standard Lean axioms of the Shu–Osher third-order TVD Runge–Kutta time
discretization, Carpenter–Gottlieb–Abarbanel–Don time-dependent inflow boundary stage values, and
fifth-order Donat–Marquina characteristic flux splitting from Antonio Baeza, Pep Mulet, and David
Zorío, *High order boundary extrapolation technique for finite difference methods on complex
domains with Cartesian meshes* (`arXiv:2501.17103v1`,
`BMZ16a.tex`, Sections 2.1 and 5.1.1).

## Main declarations

* **Shu–Osher RK3-TVD time stepping**:
  `Papers.arxiv_2501_17103.ConservationLaw.eulerStep`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3TvdStage1`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3TvdStage2`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3TvdStep`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3Tvd_isStageSolution_shuOsherRK3Tableau`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3TvdStep_eq_shuOsherRK3Tableau_stageOut`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3TvdStep_mem_convex`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3TvdStep_seminorm_le`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3TvdStep_autonomous_linear`.
* **Carpenter RK3 inflow boundary stages**:
  `Papers.arxiv_2501_17103.ConservationLaw.rk3InflowVal1`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3InflowVal2`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3InflowVal3`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3Inflow_stage3_eq_taylor3`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3Inflow_stage3_sub_isBigO`,
  `Papers.arxiv_2501_17103.ConservationLaw.rk3Inflow_naive_order_drop`.
* **Donat–Marquina characteristic flux splitting**:
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquinaSplitNeg`,
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquinaSplitPos`,
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquinaSplitNeg_add_pos`,
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquina_mixed_iff_exists_zero`,
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquina_twoPoint_signJump_no_zero`,
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquinaSplit_fderiv_eigenvector`,
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquina_eigenvalue_strict_signs_iff`,
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquina_eigenvalue_nonStrict_signs_iff`,
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquina_eigenvalue_sharp_at_abs`,
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquinaNumFlux`,
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquinaNumFlux_const`,
  `Papers.arxiv_2501_17103.ConservationLaw.donatMarquinaNumFlux_acoustic_witness`.

## Source correspondence

* `BMZ16a.tex` (`arXiv:2501.17103v1`):
  * `\label{rk3tvd}` (lines 265–276) & Section 5.1.1 (lines 893–904): `eulerStep`,
    `rk3TvdStage1`, `rk3TvdStage2`, `rk3TvdStep`, `rk3Tvd_isStageSolution_shuOsherRK3Tableau`,
    `rk3TvdStep_eq_shuOsherRK3Tableau_stageOut`, `rk3TvdStep_mem_convex`,
    `rk3TvdStep_seminorm_le`, `rk3TvdStep_autonomous_linear`, `rk3InflowVal1`, `rk3InflowVal2`,
    `rk3InflowVal3`, `rk3Inflow_stage2_eq`, `rk3Inflow_stage3_eq_taylor3`,
    `rk3Inflow_stage3_sub_isBigO`, `rk3Inflow_naive_order_drop`.
  * `\label{char}` (lines 278–315): `donatMarquinaSplitNeg`, `donatMarquinaSplitPos`,
    `donatMarquinaSplitNeg_add_pos`, `donatMarquina_mixed_iff_exists_zero`,
    `donatMarquina_twoPoint_signJump_no_zero`, `donatMarquinaSplit_fderiv_eigenvector`,
    `donatMarquina_eigenvalue_strict_signs_iff`, `donatMarquina_eigenvalue_nonStrict_signs_iff`,
    `donatMarquina_eigenvalue_sharp_at_abs`, `donatMarquinaNumFlux`, `donatMarquinaNumFlux_const`,
    `donatMarquinaNumFlux_acoustic_witness`.

## Formalization Notes

* Lines 303 & 310–315: discrete two-point ranges
  $\mathcal{M}_{i+1/2} = \{u_i, u_{i+1}\}$ can change sign without hitting $0$
  (`donatMarquina_twoPoint_signJump_no_zero`), and strict eigenvalue signs
  $\pm \lambda_k((f^{\pm,k})'(u)) > 0$ require $|\lambda_k| < \alpha$ rather than
  $|\lambda_k| \le \alpha$ (`donatMarquina_eigenvalue_sharp_at_abs`).
-/

@[expose] public section

namespace Papers.arxiv_2501_17103.ConservationLaw

private lemma not_isBigO_const_mul_pow_gt {c : ℝ} {m n : ℕ} (hc : 0 < c) (hmn : m < n) :
    ¬ ((fun h : ℝ ↦ c * h ^ m) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ n)) := by
  intro hbad
  obtain ⟨C, hC, hCw⟩ := hbad.exists_nonneg
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hCw.bound
  let h₀ : ℝ := min (min (δ / 2) 1) (c / (2 * (C + 1)))
  have hh₀_pos : 0 < h₀ := lt_min (lt_min (half_pos hδ) zero_lt_one) (by positivity)
  have hh₀_le1 : h₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hh₀_mem : h₀ ∈ Metric.ball 0 δ ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hh₀_pos]
        exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ), hh₀_pos⟩
  have hineq : ‖c * h₀ ^ m‖ ≤ C * ‖h₀ ^ n‖ := hsub hh₀_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hc (pow_pos hh₀_pos m)),
    abs_of_pos (pow_pos hh₀_pos n)] at hineq
  have hpow : h₀ ^ n ≤ h₀ ^ (m + 1) := pow_le_pow_of_le_one hh₀_pos.le hh₀_le1 hmn
  have hle1 : c * h₀ ^ m ≤ C * h₀ * h₀ ^ m := by
    have := hineq.trans (mul_le_mul_of_nonneg_left hpow hC)
    rwa [pow_succ, ← mul_assoc, mul_comm (C * h₀ ^ m), ← mul_assoc, mul_comm h₀ C] at this
  have hle2 : c ≤ C * h₀ := le_of_mul_le_mul_right hle1 (pow_pos hh₀_pos m)
  have hmul : C * h₀ ≤ C * c / (2 * (C + 1)) :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC).trans_eq (by ring)
  have hlt : C * c / (2 * (C + 1)) < c := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-! ### 1. Shu–Osher RK3-TVD Time Stepping and Time-Dependent Inflow Boundary Stages -/

section Rk3TvdAndInflowBoundary

section Rk3TvdModule
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Forward Euler step `u - dt • L u` for the semi-discrete ODE `u' = -L(u)`. -/
def eulerStep (dt : ℝ) (L : V → V) (u : V) : V := u - dt • L u

lemma eulerStep_def (dt : ℝ) (L : V → V) : eulerStep dt L = fun u ↦ u - dt • L u := rfl

@[simp, grind =] lemma eulerStep_apply (dt : ℝ) (L : V → V) (u : V) :
    eulerStep dt L u = u - dt • L u := rfl

/-- `eulerStep dt L` agrees with `forwardEulerStep (-L) dt` from `RungeKutta`. -/
theorem eulerStep_eq_forwardEulerStep_neg (dt : ℝ) (L : V → V) (u : V) :
    eulerStep dt L u = forwardEulerStep (-L) dt u := by simp [sub_eq_add_neg]

/-- First stage `u^{(1)} = u - dt • L u` of Shu–Osher RK3-TVD. -/
def rk3TvdStage1 (dt : ℝ) (L : V → V) (u : V) : V := u - dt • L u

lemma rk3TvdStage1_def (dt : ℝ) (L : V → V) : rk3TvdStage1 dt L = fun u ↦ u - dt • L u := rfl

@[simp, grind =] lemma rk3TvdStage1_apply (dt : ℝ) (L : V → V) (u : V) :
    rk3TvdStage1 dt L u = u - dt • L u := rfl

/-- Second stage `u^{(2)} = (3 / 4) • u + (1 / 4) • u^{(1)} - ((1 / 4) * dt) • L(u^{(1)})` of
Shu–Osher RK3-TVD. -/
noncomputable def rk3TvdStage2 (dt : ℝ) (L : V → V) (u : V) : V :=
  (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • rk3TvdStage1 dt L u -
    ((1 / 4 : ℝ) * dt) • L (rk3TvdStage1 dt L u)

lemma rk3TvdStage2_def (dt : ℝ) (L : V → V) (u : V) :
    rk3TvdStage2 dt L u = (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • rk3TvdStage1 dt L u -
      ((1 / 4 : ℝ) * dt) • L (rk3TvdStage1 dt L u) := rfl

/-- Full time step `u^{n+1} = (1 / 3) • u + (2 / 3) • u^{(2)} - ((2 / 3) * dt) • L(u^{(2)})` of
Shu–Osher RK3-TVD. -/
noncomputable def rk3TvdStep (dt : ℝ) (L : V → V) (u : V) : V :=
  (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • rk3TvdStage2 dt L u -
    ((2 / 3 : ℝ) * dt) • L (rk3TvdStage2 dt L u)

lemma rk3TvdStep_def (dt : ℝ) (L : V → V) (u : V) :
    rk3TvdStep dt L u = (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • rk3TvdStage2 dt L u -
      ((2 / 3 : ℝ) * dt) • L (rk3TvdStage2 dt L u) := rfl

/-- Stage 1 of RK3-TVD equals `eulerStep dt L u`. -/
theorem rk3TvdStage1_eq_eulerStep (dt : ℝ) (L : V → V) (u : V) :
    rk3TvdStage1 dt L u = eulerStep dt L u := rfl

/-- Shu–Osher convex-combination identity for Stage 2. -/
theorem rk3TvdStage2_eq_convex_eulerStep (dt : ℝ) (L : V → V) (u : V) :
    rk3TvdStage2 dt L u = (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • eulerStep dt L (rk3TvdStage1 dt L u) := by
  rw [rk3TvdStage2_def, eulerStep_apply]; module

/-- Shu–Osher convex-combination identity for the final RK3-TVD step. -/
theorem rk3TvdStep_eq_convex_eulerStep (dt : ℝ) (L : V → V) (u : V) :
    rk3TvdStep dt L u = (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • eulerStep dt L (rk3TvdStage2 dt L u) := by
  rw [rk3TvdStep_def, eulerStep_apply]; module

/-- Stage-1 equivalence with `shuOsherStages` for ODE vector field `-L`. -/
theorem rk3TvdStage1_eq_shuOsherStages (dt : ℝ) (L : V → V) (u : V) :
    rk3TvdStage1 dt L u = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (-L) dt u 1 := by
  have h := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution (-L) dt u) 1).symm
  rw [Fin.sum_univ_three] at h
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, shuOsherStages_zero,
    shuOsherRK3Tableau_matrix_one_zero, shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide),
    one_smul, zero_smul, Pi.neg_apply, smul_neg] at h
  rw [h, rk3TvdStage1_apply]; module

/-- Stage-2 equivalence with `shuOsherStages` for ODE vector field `-L`. -/
theorem rk3TvdStage2_eq_shuOsherStages (dt : ℝ) (L : V → V) (u : V) :
    rk3TvdStage2 dt L u = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (-L) dt u 2 := by
  have h := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution (-L) dt u) 2).symm
  rw [Fin.sum_univ_three] at h
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
    shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul,
    ← rk3TvdStage1_eq_shuOsherStages, Pi.neg_apply, smul_neg] at h
  rw [h, rk3TvdStage2_def, rk3TvdStage1_apply]; module

/-- Full-step equivalence with `shuOsherStages` for ODE vector field `-L`. -/
theorem rk3TvdStep_eq_shuOsherStages (dt : ℝ) (L : V → V) (u : V) :
    rk3TvdStep dt L u = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (-L) dt u 3 := by
  have h := shuOsherStages_three_eq_stageOut (-L) dt u
  rw [ButcherTableau.stageOut_apply, Fin.sum_univ_three] at h
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
    shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two, ← rk3TvdStage1_eq_shuOsherStages,
    ← rk3TvdStage2_eq_shuOsherStages, Pi.neg_apply, smul_neg] at h
  rw [h, rk3TvdStep_def, rk3TvdStage2_def, rk3TvdStage1_apply]; module

private lemma rk3TvdStageVec_eq_shuOsherStages (dt : ℝ) (L : V → V) (u : V) :
    (fun i : Fin 3 ↦ match i.1 with
        | 0 => u | 1 => rk3TvdStage1 dt L u | _ => rk3TvdStage2 dt L u) =
      fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (-L) dt u i := by
  ext i; fin_cases i
  · simp
  · exact rk3TvdStage1_eq_shuOsherStages dt L u
  · exact rk3TvdStage2_eq_shuOsherStages dt L u

/-- The three stages solve `shuOsherRK3Tableau.IsStageSolution (-L) dt u`. -/
theorem rk3Tvd_isStageSolution_shuOsherRK3Tableau (dt : ℝ) (L : V → V) (u : V) :
    shuOsherRK3Tableau.IsStageSolution (-L) dt u
      (fun i : Fin 3 ↦ match i.1 with
        | 0 => u | 1 => rk3TvdStage1 dt L u | _ => rk3TvdStage2 dt L u) :=
  rk3TvdStageVec_eq_shuOsherStages dt L u ▸ shuOsherRK3Tableau_isStageSolution (-L) dt u

/-- `rk3TvdStep dt L u` coincides with `shuOsherRK3Tableau.stageOut`. -/
theorem rk3TvdStep_eq_shuOsherRK3Tableau_stageOut (dt : ℝ) (L : V → V) (u : V) :
    rk3TvdStep dt L u = shuOsherRK3Tableau.stageOut (-L) dt u
      (fun i : Fin 3 ↦ match i.1 with
        | 0 => u | 1 => rk3TvdStage1 dt L u | _ => rk3TvdStage2 dt L u) := by
  rw [rk3TvdStep_eq_shuOsherStages, shuOsherStages_three_eq_stageOut]
  exact congrArg (shuOsherRK3Tableau.stageOut (-L) dt u)
    (rk3TvdStageVec_eq_shuOsherStages dt L u).symm

/-- Convex-set invariance of RK3-TVD under forward-Euler invariance of a convex set `S`. -/
theorem rk3TvdStep_mem_convex {S : Set V} (hS : Convex ℝ S) {dt : ℝ} {L : V → V} {u : V}
    (hu : u ∈ S) (hFE : ∀ v ∈ S, eulerStep dt L v ∈ S) :
    rk3TvdStage1 dt L u ∈ S ∧ rk3TvdStage2 dt L u ∈ S ∧ rk3TvdStep dt L u ∈ S := by
  have h1 : rk3TvdStage1 dt L u ∈ S := hFE u hu
  have h2 : rk3TvdStage2 dt L u ∈ S := by
    rw [rk3TvdStage2_eq_convex_eulerStep]
    exact hS hu (hFE _ h1) (by norm_num) (by norm_num) (by norm_num)
  have h3 : rk3TvdStep dt L u ∈ S := by
    rw [rk3TvdStep_eq_convex_eulerStep]
    exact hS hu (hFE _ h2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3⟩

/-- Strong stability / TVD seminorm preservation of RK3-TVD for any `p : Seminorm ℝ V`. -/
theorem rk3TvdStep_seminorm_le (p : Seminorm ℝ V) {dt : ℝ} {L : V → V}
    (hFE : ∀ v : V, p (eulerStep dt L v) ≤ p v) (u : V) : p (rk3TvdStep dt L u) ≤ p u := by
  have hcvx : ∀ {a b : ℝ} {x y : V}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      p x ≤ p u → p y ≤ p u → p (a • x + b • y) ≤ p u :=
    fun {a b x y} ha hb hab hx hy ↦ calc
      p (a • x + b • y) ≤ p (a • x) + p (b • y) := map_add_le_add p _ _
      _ = a * p x + b * p y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * p u + b * p u := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
      _ = p u := by rw [← add_mul, hab, one_mul]
  have h1 : p (rk3TvdStage1 dt L u) ≤ p u := hFE u
  have h2 : p (rk3TvdStage2 dt L u) ≤ p u := by
    rw [rk3TvdStage2_eq_convex_eulerStep]
    exact hcvx (by norm_num) (by norm_num) (by norm_num) le_rfl ((hFE _).trans h1)
  rw [rk3TvdStep_eq_convex_eulerStep]
  exact hcvx (by norm_num) (by norm_num) (by norm_num) le_rfl ((hFE _).trans h2)

/-- Stationary-state preservation: `L u = 0 → rk3TvdStep dt L u = u`. -/
theorem rk3TvdStep_eq_self_of_eq_zero (dt : ℝ) {L : V → V} {u : V} (hu : L u = 0) :
    rk3TvdStep dt L u = u := by
  have h1 : rk3TvdStage1 dt L u = u := by simp [hu]
  have h2 : rk3TvdStage2 dt L u = u := by
    rw [rk3TvdStage2_def, h1, hu, smul_zero, sub_zero, ← add_smul]; norm_num
  rw [rk3TvdStep_def, h2, hu, smul_zero, sub_zero, ← add_smul]; norm_num

/-- Autonomous linear stability polynomial `1 + z + z^2 / 2 + z^3 / 6` of RK3-TVD
(`z = dt * lam`). -/
theorem rk3TvdStep_autonomous_linear (dt lam : ℝ) (u : V) :
    rk3TvdStep dt (fun v : V ↦ (-lam) • v) u =
      (1 + dt * lam + (dt * lam) ^ 2 / 2 + (dt * lam) ^ 3 / 6) • u := by
  let z : ℝ := dt * lam
  have h1 : rk3TvdStage1 dt (fun v : V ↦ (-lam) • v) u = (1 + z) • u := by
    rw [rk3TvdStage1_apply, smul_smul, sub_eq_add_neg, ← neg_smul, add_smul, one_smul]
    congr 2; dsimp [z]; ring
  have h2 : rk3TvdStage2 dt (fun v : V ↦ (-lam) • v) u = (1 + z / 2 + z ^ 2 / 4) • u := by
    rw [rk3TvdStage2_def, h1, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul,
      ← add_smul, ← add_smul]
    congr 1; dsimp [z]; ring
  rw [rk3TvdStep_def, h2, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul,
    ← add_smul, ← add_smul]
  congr 1; dsimp [z]; ring

end Rk3TvdModule

section InflowBoundaryStages

/-- First-stage Carpenter–Gottlieb–Abarbanel–Don inflow boundary value `g(t)`. -/
def rk3InflowVal1 (g : ℝ → ℝ) (t : ℝ) : ℝ := g t

lemma rk3InflowVal1_def (g : ℝ → ℝ) : rk3InflowVal1 g = g := rfl

@[simp, grind =] lemma rk3InflowVal1_apply (g : ℝ → ℝ) (t : ℝ) : rk3InflowVal1 g t = g t := rfl

/-- Second-stage Carpenter–Gottlieb–Abarbanel–Don inflow boundary value `g(t) + dt * g'(t)`. -/
noncomputable def rk3InflowVal2 (g : ℝ → ℝ) (dt t : ℝ) : ℝ := g t + dt * deriv g t

lemma rk3InflowVal2_def (g : ℝ → ℝ) (dt : ℝ) :
    rk3InflowVal2 g dt = fun t ↦ g t + dt * deriv g t := rfl

@[simp, grind =] lemma rk3InflowVal2_apply (g : ℝ → ℝ) (dt t : ℝ) :
    rk3InflowVal2 g dt t = g t + dt * deriv g t := rfl

/-- Third-stage Carpenter–Gottlieb–Abarbanel–Don inflow boundary value
`g(t) + (1 / 2) * dt * g'(t) + (1 / 4) * dt ^ 2 * g''(t)`. -/
noncomputable def rk3InflowVal3 (g : ℝ → ℝ) (dt t : ℝ) : ℝ :=
  g t + (1 / 2) * dt * deriv g t + (1 / 4) * dt ^ 2 * iteratedDeriv 2 g t

lemma rk3InflowVal3_def (g : ℝ → ℝ) (dt : ℝ) :
    rk3InflowVal3 g dt =
      fun t ↦ g t + (1 / 2) * dt * deriv g t + (1 / 4) * dt ^ 2 * iteratedDeriv 2 g t := rfl

@[simp, grind =] lemma rk3InflowVal3_apply (g : ℝ → ℝ) (dt t : ℝ) :
    rk3InflowVal3 g dt t =
      g t + (1 / 2) * dt * deriv g t + (1 / 4) * dt ^ 2 * iteratedDeriv 2 g t := rfl

/-- Stage-1 RK3-TVD boundary progression produces `rk3InflowVal2 g dt`. -/
theorem rk3Inflow_stage1_eq (g : ℝ → ℝ) (dt t : ℝ) :
    rk3InflowVal1 g t + dt * deriv (rk3InflowVal1 g) t = rk3InflowVal2 g dt t := rfl

/-- Stage-2 RK3-TVD boundary progression: for `C^2` inflow `g`, the second RK3-TVD convex stage
combination applied to `(rk3InflowVal1 g, rk3InflowVal2 g dt)` produces `rk3InflowVal3 g dt`. -/
theorem rk3Inflow_stage2_eq {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (dt t : ℝ) :
    (3 / 4) * rk3InflowVal1 g t +
      (1 / 4) * (rk3InflowVal2 g dt t + dt * deriv (rk3InflowVal2 g dt) t) =
      rk3InflowVal3 g dt t := by
  have hd0 : HasDerivAt g (deriv g t) t := ((hg.differentiable (by norm_num)) t).hasDerivAt
  have hd1 : HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := by
    rw [iteratedDeriv_succ]
    simpa [iteratedDeriv_one] using
      ((hg.differentiable_iteratedDeriv 1 (by norm_num)) t).hasDerivAt
  have hderiv2 : deriv (rk3InflowVal2 g dt) t = deriv g t + dt * iteratedDeriv 2 g t :=
    (hd0.add (hd1.const_mul dt)).deriv
  rw [hderiv2, rk3InflowVal1_apply, rk3InflowVal2_apply, rk3InflowVal3_apply]; ring

/-- Stage-3 RK3-TVD boundary progression: for `C^3` inflow `g`, applying the final RK3-TVD convex
combination to `(rk3InflowVal1 g, rk3InflowVal3 g dt)` yields the third-order Taylor polynomial
`g(t) + dt * g'(t) + dt^2 / 2 * g''(t) + dt^3 / 6 * g'''(t)`. -/
theorem rk3Inflow_stage3_eq_taylor3 {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (dt t : ℝ) :
    (1 / 3) * rk3InflowVal1 g t +
      (2 / 3) * (rk3InflowVal3 g dt t + dt * deriv (rk3InflowVal3 g dt) t) =
      g t + dt * deriv g t + dt ^ 2 / 2 * iteratedDeriv 2 g t +
        dt ^ 3 / 6 * iteratedDeriv 3 g t := by
  have hd0 : HasDerivAt g (deriv g t) t := ((hg.differentiable (by norm_num)) t).hasDerivAt
  have hd1 : HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := by
    rw [iteratedDeriv_succ]
    simpa [iteratedDeriv_one] using
      ((hg.differentiable_iteratedDeriv 1 (by norm_num)) t).hasDerivAt
  have hd2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g t) t := by
    have hdiff2 := ((hg.differentiable_iteratedDeriv 2 (by norm_num)) t).hasDerivAt
    rwa [← iteratedDeriv_succ] at hdiff2
  have hderiv3 : deriv (rk3InflowVal3 g dt) t =
      deriv g t + (1 / 2) * dt * iteratedDeriv 2 g t +
        (1 / 4) * dt ^ 2 * iteratedDeriv 3 g t :=
    ((hd0.add (hd1.const_mul ((1 / 2) * dt))).add (hd2.const_mul ((1 / 4) * dt ^ 2))).deriv
  rw [hderiv3, rk3InflowVal1_apply, rk3InflowVal3_apply]; ring

/-- Fourth-order local accuracy `O(dt ^ 4)` of the Carpenter–Gottlieb–Abarbanel–Don RK3-TVD
inflow stage combination for any `C^4` boundary datum `g`. -/
theorem rk3Inflow_stage3_sub_isBigO {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) (t : ℝ) :
    (fun dt : ℝ ↦ g (t + dt) - ((1 / 3) * rk3InflowVal1 g t +
      (2 / 3) * (rk3InflowVal3 g dt t + dt * deriv (rk3InflowVal3 g dt) t)))
      =O[nhds 0] (fun dt : ℝ ↦ dt ^ 4) := by
  have hg3 : ContDiff ℝ 3 g := hg.of_le (by norm_num)
  have htaylor4 : (fun dt : ℝ ↦ g (t + dt) - taylorWithinEval g 4 Set.univ t (t + dt))
      =O[nhds 0] (fun dt : ℝ ↦ dt ^ 4) := by
    have hshift : ContinuousAt (fun dt : ℝ ↦ t + dt) 0 := by fun_prop
    have hlo := (taylor_isLittleO_univ (x₀ := t) hg).comp_tendsto (by simpa using hshift.tendsto)
    simpa [Function.comp_def] using hlo.isBigO
  have hterm4 : (fun dt : ℝ ↦ taylorWithinEval g 4 Set.univ t (t + dt) -
      taylorWithinEval g 3 Set.univ t (t + dt)) =O[nhds 0] (fun dt : ℝ ↦ dt ^ 4) := by
    have heq : (fun dt : ℝ ↦ taylorWithinEval g 4 Set.univ t (t + dt) -
        taylorWithinEval g 3 Set.univ t (t + dt)) =
        fun dt : ℝ ↦ ((Nat.factorial 4 : ℝ)⁻¹ * iteratedDeriv 4 g t) * dt ^ 4 := funext fun dt ↦ by
      rw [show (4 : ℕ) = 3 + 1 from rfl, taylorWithinEval_succ, add_sub_cancel_left,
        iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]; ring
    rw [heq]; exact (Asymptotics.isBigO_refl (fun dt : ℝ ↦ dt ^ 4) (nhds 0)).const_mul_left _
  have hpoly : ∀ dt : ℝ, taylorWithinEval g 3 Set.univ t (t + dt) =
      g t + dt * deriv g t + dt ^ 2 / 2 * iteratedDeriv 2 g t +
        dt ^ 3 / 6 * iteratedDeriv 3 g t := fun dt ↦ by
    simp only [taylor_within_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, add_sub_cancel_left, iteratedDerivWithin_univ, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial, Nat.cast_one, smul_eq_mul]
    norm_num; ring
  refine (htaylor4.add hterm4).congr' (Filter.Eventually.of_forall fun dt ↦ ?_)
    Filter.EventuallyEq.rfl
  dsimp only; rw [sub_add_sub_cancel, hpoly dt, rk3Inflow_stage3_eq_taylor3 hg3 dt t]

/-- Naive inflow boundary stage values `(g(t), g(t + dt), g(t + dt / 2))` drop local order: on
`g(τ) = τ ^ 3` at `t = 0`, the naive combination has error `(5 / 12) * dt ^ 3 = O(dt ^ 3)`
(violating `O(dt ^ 4)`), whereas Carpenter's values are exact. -/
theorem rk3Inflow_naive_order_drop :
    let g : ℝ → ℝ := fun τ ↦ τ ^ 3
    (∀ dt : ℝ, g dt - ((1 / 3) * rk3InflowVal1 g 0 +
      (2 / 3) * (rk3InflowVal3 g dt 0 + dt * deriv (rk3InflowVal3 g dt) 0)) = 0) ∧
    ((fun dt : ℝ ↦ g dt - ((1 / 3) * g 0 +
      (2 / 3) * (g (0 + dt / 2) + dt * deriv (fun τ ↦ g (τ + dt / 2)) 0)))
      =O[nhds 0] (fun dt : ℝ ↦ dt ^ 3)) ∧
    ¬ ((fun dt : ℝ ↦ g dt - ((1 / 3) * g 0 +
      (2 / 3) * (g (0 + dt / 2) + dt * deriv (fun τ ↦ g (τ + dt / 2)) 0)))
      =O[nhds 0] (fun dt : ℝ ↦ dt ^ 4)) := by
  intro g
  have hd1_eq : deriv g = fun τ : ℝ ↦ 3 * τ ^ 2 := funext fun τ ↦ (hasDerivAt_pow 3 τ).deriv
  have hd2_eq : iteratedDeriv 2 g = fun τ : ℝ ↦ 6 * τ := funext fun τ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq]
    exact (((hasDerivAt_pow 2 τ).const_mul 3).congr_deriv (by ring)).deriv
  have hd3_0 : iteratedDeriv 3 g 0 = 6 := by
    rw [iteratedDeriv_succ, hd2_eq]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul 6).congr_deriv (by ring)).deriv
  have hg3 : ContDiff ℝ 3 g := contDiff_id.pow 3
  have hcarp : ∀ dt : ℝ, g dt - ((1 / 3) * rk3InflowVal1 g 0 +
      (2 / 3) * (rk3InflowVal3 g dt 0 + dt * deriv (rk3InflowVal3 g dt) 0)) = 0 := fun dt ↦ by
    rw [rk3Inflow_stage3_eq_taylor3 hg3 dt 0, hd1_eq, hd2_eq, hd3_0]; simp only [g]; ring
  have hnaive_eq : ∀ dt : ℝ, g dt - ((1 / 3) * g 0 +
      (2 / 3) * (g (0 + dt / 2) + dt * deriv (fun τ ↦ g (τ + dt / 2)) 0)) =
      (5 / 12) * dt ^ 3 := fun dt ↦ by
    have hd : deriv (fun τ : ℝ ↦ (τ + dt / 2) ^ 3) 0 = 3 * (dt / 2) ^ 2 := by
      have hp := (((hasDerivAt_id (0 : ℝ)).add_const (dt / 2)).pow 3).deriv; simp at hp ⊢
    simp only [g, hd]; ring
  refine ⟨hcarp, ?_, fun hbad ↦ not_isBigO_const_mul_pow_gt (c := 5 / 12) (m := 3) (n := 4)
    (by norm_num) (by norm_num) ?_⟩
  · simp_rw [hnaive_eq]
    exact (Asymptotics.isBigO_refl (fun dt : ℝ ↦ dt ^ 3) (nhds 0)).const_mul_left (5 / 12)
  · simp_rw [hnaive_eq] at hbad; exact hbad.mono nhdsWithin_le_nhds

end InflowBoundaryStages
end Rk3TvdAndInflowBoundary

/-! ### 2. Donat–Marquina Characteristic Flux-Splitting and System WENO Assembly -/

section DonatMarquinaSplitting

/-- Negative Donat–Marquina split flux `f^{-,k}(v)` on `Fin m → ℝ` (`0` if `λ_k > 0` on `M`,
`f(v)` if `λ_k < 0` on `M`, and `(1 / 2) • (f(v) - α • v)` in the mixed fallback). -/
noncomputable def donatMarquinaSplitNeg {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (eig_k : (Fin m → ℝ) → ℝ) (M : Set (Fin m → ℝ)) (α : ℝ) (v : Fin m → ℝ) : Fin m → ℝ := by
  classical
  exact if ∀ u ∈ M, 0 < eig_k u then 0
    else if ∀ u ∈ M, eig_k u < 0 then f v else (1 / 2 : ℝ) • (f v - α • v)

lemma donatMarquinaSplitNeg_def {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (eig_k : (Fin m → ℝ) → ℝ) (M : Set (Fin m → ℝ)) (α : ℝ) (v : Fin m → ℝ) :
    donatMarquinaSplitNeg f eig_k M α v =
      @ite _ (∀ u ∈ M, 0 < eig_k u) (Classical.propDecidable _) 0
        (@ite _ (∀ u ∈ M, eig_k u < 0) (Classical.propDecidable _) (f v)
          ((1 / 2 : ℝ) • (f v - α • v))) := rfl

/-- Positive Donat–Marquina split flux `f^{+,k}(v)` on `Fin m → ℝ` (`f(v)` if `λ_k > 0` on `M`,
`0` if `λ_k < 0` on `M`, and `(1 / 2) • (f(v) + α • v)` in the mixed fallback). -/
noncomputable def donatMarquinaSplitPos {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (eig_k : (Fin m → ℝ) → ℝ) (M : Set (Fin m → ℝ)) (α : ℝ) (v : Fin m → ℝ) : Fin m → ℝ := by
  classical
  exact if ∀ u ∈ M, 0 < eig_k u then f v
    else if ∀ u ∈ M, eig_k u < 0 then 0 else (1 / 2 : ℝ) • (f v + α • v)

lemma donatMarquinaSplitPos_def {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (eig_k : (Fin m → ℝ) → ℝ) (M : Set (Fin m → ℝ)) (α : ℝ) (v : Fin m → ℝ) :
    donatMarquinaSplitPos f eig_k M α v =
      @ite _ (∀ u ∈ M, 0 < eig_k u) (Classical.propDecidable _) (f v)
        (@ite _ (∀ u ∈ M, eig_k u < 0) (Classical.propDecidable _) 0
          ((1 / 2 : ℝ) • (f v + α • v))) := rfl

@[simp, grind =] lemma donatMarquinaSplitNeg_of_forall_pos {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    {eig_k : (Fin m → ℝ) → ℝ} {M : Set (Fin m → ℝ)} (hpos : ∀ u ∈ M, 0 < eig_k u)
    (α : ℝ) (v : Fin m → ℝ) : donatMarquinaSplitNeg f eig_k M α v = 0 := by
  classical
  change (if ∀ u ∈ M, 0 < eig_k u then 0 else _) = 0
  simp [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]

@[simp, grind =] lemma donatMarquinaSplitPos_of_forall_pos {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    {eig_k : (Fin m → ℝ) → ℝ} {M : Set (Fin m → ℝ)} (hpos : ∀ u ∈ M, 0 < eig_k u)
    (α : ℝ) (v : Fin m → ℝ) : donatMarquinaSplitPos f eig_k M α v = f v := by
  classical
  change (if ∀ u ∈ M, 0 < eig_k u then f v else _) = f v
  simp [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]

/-- On nonempty `M`, uniform negativity `∀ u ∈ M, eig_k u < 0` gives
`(f^{-,k}(v), f^{+,k}(v)) = (f(v), 0)`. -/
theorem donatMarquinaSplit_of_forall_neg {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    {eig_k : (Fin m → ℝ) → ℝ} {M : Set (Fin m → ℝ)} (hne : M.Nonempty)
    (hneg : ∀ u ∈ M, eig_k u < 0) (α : ℝ) (v : Fin m → ℝ) :
    donatMarquinaSplitNeg f eig_k M α v = f v ∧ donatMarquinaSplitPos f eig_k M α v = 0 := by
  classical
  obtain ⟨u₀, hu₀⟩ := hne
  have hnp : ¬ ∀ u ∈ M, 0 < eig_k u := fun hp ↦ lt_asymm (hp u₀ hu₀) (hneg u₀ hu₀)
  refine ⟨?_, ?_⟩
  · change (if ∀ u ∈ M, 0 < eig_k u then 0 else if ∀ u ∈ M, eig_k u < 0 then f v else _) = f v
    rw [ite_eq_right_iff.mpr fun h ↦ (hnp h).elim, ite_eq_left_iff.mpr fun h ↦ (h hneg).elim]
  · change (if ∀ u ∈ M, 0 < eig_k u then f v else if ∀ u ∈ M, eig_k u < 0 then 0 else _) = 0
    rw [ite_eq_right_iff.mpr fun h ↦ (hnp h).elim, ite_eq_left_iff.mpr fun h ↦ (h hneg).elim]

/-- In the mixed/sonic regime, Donat–Marquina reduces to Lax–Friedrichs splitting
`(1 / 2) • (f(v) ∓ α • v)`. -/
theorem donatMarquinaSplit_of_mixed {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    {eig_k : (Fin m → ℝ) → ℝ} {M : Set (Fin m → ℝ)}
    (hnp : ¬ ∀ u ∈ M, 0 < eig_k u) (hnn : ¬ ∀ u ∈ M, eig_k u < 0) (α : ℝ) (v : Fin m → ℝ) :
    donatMarquinaSplitNeg f eig_k M α v = (1 / 2 : ℝ) • (f v - α • v) ∧
      donatMarquinaSplitPos f eig_k M α v = (1 / 2 : ℝ) • (f v + α • v) := by
  classical
  refine ⟨?_, ?_⟩
  · change (if ∀ u ∈ M, 0 < eig_k u then 0 else if ∀ u ∈ M, eig_k u < 0 then f v
        else (1 / 2 : ℝ) • (f v - α • v)) = (1 / 2 : ℝ) • (f v - α • v)
    rw [ite_eq_right_iff.mpr fun h ↦ (hnp h).elim, ite_eq_right_iff.mpr fun h ↦ (hnn h).elim]
  · change (if ∀ u ∈ M, 0 < eig_k u then f v else if ∀ u ∈ M, eig_k u < 0 then 0
        else (1 / 2 : ℝ) • (f v + α • v)) = (1 / 2 : ℝ) • (f v + α • v)
    rw [ite_eq_right_iff.mpr fun h ↦ (hnp h).elim, ite_eq_right_iff.mpr fun h ↦ (hnn h).elim]

/-- Exact flux conservation `f^{-,k}(v) + f^{+,k}(v) = f(v)` across all branches. -/
@[simp, grind =] theorem donatMarquinaSplitNeg_add_pos {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (eig_k : (Fin m → ℝ) → ℝ) (M : Set (Fin m → ℝ)) (α : ℝ) (v : Fin m → ℝ) :
    donatMarquinaSplitNeg f eig_k M α v + donatMarquinaSplitPos f eig_k M α v = f v := by
  classical
  dsimp only [donatMarquinaSplitNeg, donatMarquinaSplitPos]
  split_ifs
  · simp
  · simp
  · module

/-- Connected-range IVT equivalence: if `M` is preconnected and `eig_k` is continuous on `M`, then
`¬ (∀ u ∈ M, 0 < eig_k u) ∧ ¬ (∀ u ∈ M, eig_k u < 0) ↔ ∃ u ∈ M, eig_k u = 0`. -/
theorem donatMarquina_mixed_iff_exists_zero {State : Type*} [TopologicalSpace State]
    {eig_k : State → ℝ} {M : Set State} (hM : IsPreconnected M) (hc : ContinuousOn eig_k M) :
    (¬ (∀ u ∈ M, 0 < eig_k u) ∧ ¬ (∀ u ∈ M, eig_k u < 0)) ↔ ∃ u ∈ M, eig_k u = 0 := by
  constructor
  · rintro ⟨hnp, hnn⟩; push Not at hnp hnn
    obtain ⟨u₁, hu₁, hle⟩ := hnp; obtain ⟨u₂, hu₂, hge⟩ := hnn
    rcases (hM.image eig_k hc).Icc_subset (Set.mem_image_of_mem eig_k hu₁)
        (Set.mem_image_of_mem eig_k hu₂) ⟨hle, hge⟩ with ⟨u, hu, hu0⟩
    exact ⟨u, hu, hu0⟩
  · rintro ⟨u, hu, hu0⟩
    exact ⟨fun hp ↦ by linarith [hp u hu], fun hn ↦ by linarith [hn u hu]⟩

/-- Discrete two-point counterexample: on `M = {-1, 1}` with `eig_k(u) = u`, the eigenvalue
changes sign without vanishing on `M`. -/
theorem donatMarquina_twoPoint_signJump_no_zero :
    let M : Set ℝ := {-1, 1}
    M.Nonempty ∧ ContinuousOn (fun u : ℝ ↦ u) M ∧
      ¬ (∀ u ∈ M, 0 < u) ∧ ¬ (∀ u ∈ M, u < 0) ∧ ¬ (∃ u ∈ M, u = 0) :=
  ⟨⟨-1, by simp⟩, continuousOn_id, fun hp ↦ by linarith [hp (-1) (by simp)],
    fun hn ↦ by linarith [hn 1 (by simp)], fun ⟨_, hu, h0⟩ ↦ by subst h0; simp at hu⟩

/-- Fréchet derivative action of the Donat–Marquina sonic/mixed split fluxes on a right Jacobian
eigenvector `Df r = lam • r`. -/
theorem donatMarquinaSplit_fderiv_eigenvector {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {Df : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {eig_k : (Fin m → ℝ) → ℝ} {M : Set (Fin m → ℝ)}
    {u r : Fin m → ℝ} {lam α : ℝ}
    (hnp : ¬ ∀ w ∈ M, 0 < eig_k w) (hnn : ¬ ∀ w ∈ M, eig_k w < 0)
    (hf : HasFDerivAt f Df u) (hr : Df r = lam • r) :
    ∃ Dneg Dpos : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ),
      HasFDerivAt (donatMarquinaSplitNeg f eig_k M α) Dneg u ∧
      HasFDerivAt (donatMarquinaSplitPos f eig_k M α) Dpos u ∧
      Dneg r = ((lam - α) / 2) • r ∧ Dpos r = ((lam + α) / 2) • r := by
  have heq_neg : donatMarquinaSplitNeg f eig_k M α = fun v ↦ (1 / 2 : ℝ) • (f v - α • v) :=
    funext fun v ↦ (donatMarquinaSplit_of_mixed f hnp hnn α v).1
  have heq_pos : donatMarquinaSplitPos f eig_k M α = fun v ↦ (1 / 2 : ℝ) • (f v + α • v) :=
    funext fun v ↦ (donatMarquinaSplit_of_mixed f hnp hnn α v).2
  let idMap := ContinuousLinearMap.id ℝ (Fin m → ℝ)
  refine ⟨(1 / 2 : ℝ) • (Df - α • idMap), (1 / 2 : ℝ) • (Df + α • idMap), ?_, ?_, ?_, ?_⟩
  · rw [heq_neg]; exact (hf.sub ((hasFDerivAt_id u).const_smul α)).const_smul (1 / 2 : ℝ)
  · rw [heq_pos]; exact (hf.add ((hasFDerivAt_id u).const_smul α)).const_smul (1 / 2 : ℝ)
  · change (1 / 2 : ℝ) • (Df r - α • r) = ((lam - α) / 2) • r; rw [hr]; module
  · change (1 / 2 : ℝ) • (Df r + α • r) = ((lam + α) / 2) • r; rw [hr]; module

/-- Strict Lax–Friedrichs eigenvalue signs hold iff `|lam| < α`. -/
theorem donatMarquina_eigenvalue_strict_signs_iff (lam α : ℝ) :
    ((lam - α) / 2 < 0 ∧ 0 < (lam + α) / 2) ↔ |lam| < α := by
  rw [abs_lt]; constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- Non-strict Lax–Friedrichs eigenvalue signs hold iff `|lam| ≤ α`. -/
theorem donatMarquina_eigenvalue_nonStrict_signs_iff (lam α : ℝ) :
    ((lam - α) / 2 ≤ 0 ∧ 0 ≤ (lam + α) / 2) ↔ |lam| ≤ α := by
  rw [abs_le]; constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- Sharpness at `α = |lam|`: non-strict dissipation holds while strict signs fail. -/
theorem donatMarquina_eigenvalue_sharp_at_abs (lam : ℝ) :
    ((lam - |lam|) / 2 ≤ 0 ∧ 0 ≤ (lam + |lam|) / 2) ∧
      ¬ ((lam - |lam|) / 2 < 0 ∧ 0 < (lam + |lam|) / 2) :=
  ⟨(donatMarquina_eigenvalue_nonStrict_signs_iff lam |lam|).mpr le_rfl,
    fun h ↦ lt_irrefl |lam| ((donatMarquina_eigenvalue_strict_signs_iff lam |lam|).mp h)⟩

/-- Characteristic-wise Donat–Marquina numerical interface flux assembling positive and negative
reconstructed characteristic projections. -/
noncomputable def donatMarquinaNumFlux {m q : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (eig : Fin m → (Fin m → ℝ) → ℝ)
    (M : Set (Fin m → ℝ)) (α : Fin m → ℝ)
    (rVec lVec : (Fin m → ℝ) → Fin m → (Fin m → ℝ))
    (interpPos interpNeg : (Fin q → (Fin m → ℝ)) → (Fin m → ℝ))
    (reconPos reconNeg : (Fin q → ℝ) → ℝ)
    (uStencilPos uStencilNeg : Fin q → (Fin m → ℝ)) : Fin m → ℝ :=
  let uPlus := interpPos uStencilPos; let uMinus := interpNeg uStencilNeg
  (∑ k : Fin m, reconPos (fun s ↦ dotProduct (lVec uPlus k)
    (donatMarquinaSplitPos f (eig k) M (α k) (uStencilPos s))) • rVec uPlus k) +
  (∑ k : Fin m, reconNeg (fun s ↦ dotProduct (lVec uMinus k)
    (donatMarquinaSplitNeg f (eig k) M (α k) (uStencilNeg s))) • rVec uMinus k)

lemma donatMarquinaNumFlux_def {m q : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (eig : Fin m → (Fin m → ℝ) → ℝ)
    (M : Set (Fin m → ℝ)) (α : Fin m → ℝ)
    (rVec lVec : (Fin m → ℝ) → Fin m → (Fin m → ℝ))
    (interpPos interpNeg : (Fin q → (Fin m → ℝ)) → (Fin m → ℝ))
    (reconPos reconNeg : (Fin q → ℝ) → ℝ)
    (uStencilPos uStencilNeg : Fin q → (Fin m → ℝ)) :
    donatMarquinaNumFlux f eig M α rVec lVec interpPos interpNeg reconPos reconNeg
        uStencilPos uStencilNeg =
      (∑ k : Fin m, reconPos (fun s ↦ dotProduct (lVec (interpPos uStencilPos) k)
        (donatMarquinaSplitPos f (eig k) M (α k) (uStencilPos s))) •
          rVec (interpPos uStencilPos) k) +
      (∑ k : Fin m, reconNeg (fun s ↦ dotProduct (lVec (interpNeg uStencilNeg) k)
        (donatMarquinaSplitNeg f (eig k) M (α k) (uStencilNeg s))) •
          rVec (interpNeg uStencilNeg) k) := rfl

/-- Exact consistency of `donatMarquinaNumFlux` on constant states whenever the interpolators and
reconstructors reproduce constants and `∑_k (l^k(u_0) ⬝ w) • r^k(u_0) = w`. -/
theorem donatMarquinaNumFlux_const {m q : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (eig : Fin m → (Fin m → ℝ) → ℝ)
    (M : Set (Fin m → ℝ)) (α : Fin m → ℝ)
    {rVec lVec : (Fin m → ℝ) → Fin m → (Fin m → ℝ)}
    {interpPos interpNeg : (Fin q → (Fin m → ℝ)) → (Fin m → ℝ)}
    {reconPos reconNeg : (Fin q → ℝ) → ℝ} {u₀ : Fin m → ℝ}
    (hInterpPos : interpPos (fun _ ↦ u₀) = u₀) (hInterpNeg : interpNeg (fun _ ↦ u₀) = u₀)
    (hReconPos : ∀ c : ℝ, reconPos (fun _ ↦ c) = c) (hReconNeg : ∀ c : ℝ, reconNeg (fun _ ↦ c) = c)
    (hBasis : ∀ w : Fin m → ℝ, (∑ k : Fin m, dotProduct (lVec u₀ k) w • rVec u₀ k) = w) :
    donatMarquinaNumFlux f eig M α rVec lVec interpPos interpNeg reconPos reconNeg
      (fun _ ↦ u₀) (fun _ ↦ u₀) = f u₀ := by
  rw [donatMarquinaNumFlux_def, hInterpPos, hInterpNeg]
  simp_rw [hReconPos, hReconNeg, ← Finset.sum_add_distrib, ← add_smul, ← dotProduct_add,
    add_comm (donatMarquinaSplitPos f _ M _ u₀) (donatMarquinaSplitNeg f _ M _ u₀),
    donatMarquinaSplitNeg_add_pos]
  exact hBasis (f u₀)

/-- Non-degenerate `2 × 2` hyperbolic acoustic system witness (`m = 2`, `q = 5` WENO5 stencil
width, wave speed `0 < c`) with opposite-sign eigenvalues `-c < 0 < c`. -/
theorem donatMarquinaNumFlux_acoustic_witness {c : ℝ} (hc : 0 < c) (u₀ : Fin 2 → ℝ) :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i ↦ if i = 0 then u 1 else c ^ 2 * u 0
    let eig : Fin 2 → (Fin 2 → ℝ) → ℝ := fun k _ ↦ if k = 0 then -c else c
    let rVec : (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) := fun _ k i ↦
      if i = 0 then 1 else if k = 0 then -c else c
    let lVec : (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) := fun _ k i ↦
      if i = 0 then 1 / 2 else if k = 0 then -1 / (2 * c) else 1 / (2 * c)
    let interp5 : (Fin 5 → (Fin 2 → ℝ)) → (Fin 2 → ℝ) := fun s ↦ s 2
    let recon5 : (Fin 5 → ℝ) → ℝ := fun s ↦
      (1 / 30 : ℝ) * s 0 - (13 / 60 : ℝ) * s 1 + (47 / 60 : ℝ) * s 2 +
        (9 / 20 : ℝ) * s 3 - (1 / 20 : ℝ) * s 4
    donatMarquinaNumFlux f eig {u₀} (fun _ ↦ c) rVec lVec interp5 interp5 recon5 recon5
      (fun _ ↦ u₀) (fun _ ↦ u₀) = f u₀ := by
  intro f eig rVec lVec interp5 recon5
  have hRecon : ∀ d : ℝ, recon5 (fun _ ↦ d) = d := fun d ↦ by simp only [recon5]; ring
  have hBasis : ∀ w : Fin 2 → ℝ, (∑ k : Fin 2, dotProduct (lVec u₀ k) w • rVec u₀ k) = w :=
    fun w ↦ by
      ext i; rw [Fin.sum_univ_two]
      have hl0 : dotProduct (lVec u₀ 0) w = (1 / 2) * w 0 + (-1 / (2 * c)) * w 1 := by
        simp [dotProduct, Fin.sum_univ_two, lVec]
      have hl1 : dotProduct (lVec u₀ 1) w = (1 / 2) * w 0 + (1 / (2 * c)) * w 1 := by
        simp [dotProduct, Fin.sum_univ_two, lVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl0, hl1]
      fin_cases i
      · change ((1 / 2) * w 0 + (-1 / (2 * c)) * w 1) * rVec u₀ 0 0 +
            ((1 / 2) * w 0 + (1 / (2 * c)) * w 1) * rVec u₀ 1 0 = w 0
        simp only [rVec, ↓reduceIte]; field_simp [hc.ne']; ring
      · change ((1 / 2) * w 0 + (-1 / (2 * c)) * w 1) * rVec u₀ 0 1 +
            ((1 / 2) * w 0 + (1 / (2 * c)) * w 1) * rVec u₀ 1 1 = w 1
        simp only [rVec, Fin.isValue, one_ne_zero, ↓reduceIte]; field_simp [hc.ne']; ring
  exact donatMarquinaNumFlux_const f eig {u₀} (fun _ ↦ c) rfl rfl hRecon hRecon hBasis

end DonatMarquinaSplitting

end Papers.arxiv_2501_17103.ConservationLaw
