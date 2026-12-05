module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03455.BurgersExactSolution
public import Papers.arxiv_2508_03455.Defs
public import Papers.arxiv_2508_03455.InterpolationOperators
public import Papers.arxiv_2508_03455.SplineInterpolation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2508_03455.AdvectiveStability
import Papers.arxiv_2508_03455.AdvectiveStep
import Papers.arxiv_2508_03455.CharacteristicEstimates
import Papers.arxiv_2508_03455.CharacteristicPerturbation
import Papers.arxiv_2508_03455.Consistency
import Papers.arxiv_2508_03455.ConsistencyHelpers
import Papers.arxiv_2508_03455.ConvergenceHs
import Papers.arxiv_2508_03455.PeriodicSobolev

/-!
# Weighted $H^s(\mathbb{T})$ Convergence, $L^2(\mathbb{T})$ Estimates, and Burgers Rate

Formalizes Section 3.4 (Theorem 3.4), concrete Hermite and spline convergence
corollaries, the cubic Hermite grid scheme, and the Section 4 viscous
Burgers $O(h^s)$ convergence rate in `arXiv:2508.03455v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_03455.lpNormT_le_hsWeightedNorm`: comparison
  $\|v\|_{0,2} \le \|v\|_{s,2,\Delta}$.
* `Papers.arxiv_2508_03455.hsWeightedNorm_init_err_le`: initial weighted error bound.
* `weightedHsAndL2Convergence_estimate`: Theorem 3.4, establishing $O(\Delta t + h^q/\Delta t)$
  convergence in both
  $\|\cdot\|_{s,2,\Delta}$ and $L^2(\mathbb{T})$ (with periodic-flux and uniform-timestep
  specializations).
* `Papers.arxiv_2508_03455.hermite_convergence_estimate`, `spline_convergence_estimate`:
  concrete convergence theorems for degree-$(2s - 1)$ periodic Hermite and spline interpolation
  ($q = 2s$).
* `cubicHermite_grid_equations`: nodal grid equations for cubic ($s = 2$) periodic Hermite
  semi-Lagrangian steps.
* `Papers.arxiv_2508_03455.burgers_hermite_O_hs_convergence`,
  `burgers_spline_O_hs_convergence`: joint verification of all convergence hypotheses and
  $O(h^s)$ rate for the Section 4 Cole–Hopf viscous Burgers problem with $\Delta t = (10 h)^s$.

## Source correspondence

* `FSL_main.tex` (`arXiv:2508.03455v2`), Sections 2.2, 3.4 (`Theorem~\ref{thm:2}`), and 4.

## Formalization Notes

* In `\label{dSL-V-Hermite}` (lines 146–147 of `FSL_main.tex`), the printed numerator
  references $\tilde{U}^n$ instead of $\tilde{U}^{n-1}$; `cubicHermite_grid_equations` proves the
  exact relation using the previous-step interpolant $u_h^{n-1}$.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Weighted Norm Comparison, Initial Bound, and One-Step Recurrence -/

/-- Comparison $\|v\|_{0,2} \le \|v\|_{s,2,\Delta}$ for $h \ge 0$ and $\Delta t > 0$. -/
theorem lpNormT_le_hsWeightedNorm {h dt : ℝ} (s : ℕ) (hh : 0 ≤ h) (hdt : 0 < dt)
    (v : UnitAddCircle → ℝ) : lpNormT 2 v ≤ hsWeightedNorm s h dt v := by
  rw [hsWeightedNorm_def]
  refine (Real.sqrt_sq (lpNormT_nonneg 2 v)).symm.trans_le (Real.sqrt_le_sqrt ?_)
  linarith [mul_nonneg (div_nonneg (pow_nonneg hh (2 * s)) hdt.le)
    (sq_nonneg (sobolevSeminormT s 2 v))]

/-- Initial weighted $H^s(\mathbb{T})$ interpolation error bound. -/
theorem hsWeightedNorm_init_err_le {s q : ℕ} {h dt Cs Cq M : ℝ}
    (hh0 : 0 ≤ h) (hdt0 : 0 < dt) (hdt1 : dt < 1)
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) (hP2 : HasL2InterpBound s h Cs Ih)
    (hP3 : HasHsInterpBound s q h Cq Ih)
    {u₀ : UnitAddCircle → ℝ} (hu₀ : MemPeriodicHs q u₀) (hMq : sobolevNormT q u₀ ≤ M) :
    hsWeightedNorm s h dt (fun x ↦ u₀ x - Ih u₀ x) ^ 2 ≤
      ((Cs * Cq * M) ^ 2 + (Cq * M) ^ 2) * (h ^ (2 * q) / dt ^ 2) := by
  have hP3' := (hasHsInterpBound_iff s q h Cq Ih).mp hP3
  have hsq : s < q := hP3'.1
  have hCs : 0 < Cs := ((hasL2InterpBound_iff s h Cs Ih).mp hP2).1
  have hCq : 0 < Cq := hP3'.2.1
  have hq_le : sobolevSeminormT q 2 u₀ ≤ M :=
    (sobolevSeminormT_le_sobolevNormT le_rfl u₀).trans hMq
  have hl2 : lpNormT 2 (fun x ↦ u₀ x - Ih u₀ x) ≤ Cs * Cq * M * h ^ q := by
    have h1 := lpNormT_id_sub_interp_le_hq hh0 hProj hP2 hP3 hu₀
    have h2 : Cs * Cq * h ^ q * sobolevSeminormT q 2 u₀ ≤ Cs * Cq * h ^ q * M :=
      mul_le_mul_of_nonneg_left hq_le (by positivity)
    linarith
  have hsemi : sobolevSeminormT s 2 (fun x ↦ u₀ x - Ih u₀ x) ≤ Cq * M * h ^ (q - s) := by
    have h1 := hP3'.2.2 u₀ hu₀
    have h2 : Cq * h ^ (q - s) * sobolevSeminormT q 2 u₀ ≤ Cq * h ^ (q - s) * M :=
      mul_le_mul_of_nonneg_left hq_le (by positivity)
    linarith
  have hq_div_le : h ^ (2 * q) ≤ h ^ (2 * q) / dt ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hdt0)]
    exact mul_le_of_le_one_right (pow_nonneg hh0 _) (pow_le_one₀ hdt0.le hdt1.le)
  have hdt_inv : h ^ (2 * q) / dt ≤ h ^ (2 * q) / dt ^ 2 := by
    have heq : h ^ (2 * q) / dt = (h ^ (2 * q) / dt ^ 2) * dt := by
      field_simp [hdt0.ne']
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) hdt1.le
  have hsq1 : lpNormT 2 (fun x ↦ u₀ x - Ih u₀ x) ^ 2 ≤
      (Cs * Cq * M) ^ 2 * (h ^ (2 * q) / dt ^ 2) := by
    have h1 : lpNormT 2 (fun x ↦ u₀ x - Ih u₀ x) ^ 2 ≤ (Cs * Cq * M) ^ 2 * h ^ (2 * q) :=
      (pow_le_pow_left₀ (lpNormT_nonneg 2 _) hl2 2).trans_eq (by
        rw [mul_pow, ← pow_mul, mul_comm q 2])
    exact h1.trans (mul_le_mul_of_nonneg_left hq_div_le (sq_nonneg _))
  have hsq2 : (h ^ (2 * s) / dt) * sobolevSeminormT s 2 (fun x ↦ u₀ x - Ih u₀ x) ^ 2 ≤
      (Cq * M) ^ 2 * (h ^ (2 * q) / dt ^ 2) := by
    have h1 : sobolevSeminormT s 2 (fun x ↦ u₀ x - Ih u₀ x) ^ 2 ≤
        (Cq * M) ^ 2 * h ^ (2 * (q - s)) :=
      (pow_le_pow_left₀ (sobolevSeminormT_nonneg s 2 _) hsemi 2).trans_eq (by
        rw [mul_pow, ← pow_mul, mul_comm (q - s) 2])
    have h2q : 2 * s + 2 * (q - s) = 2 * q := by omega
    have hmul : (h ^ (2 * s) / dt) * ((Cq * M) ^ 2 * h ^ (2 * (q - s))) =
        (Cq * M) ^ 2 * (h ^ (2 * q) / dt) := by
      rw [← h2q, pow_add]; ring
    calc (h ^ (2 * s) / dt) * sobolevSeminormT s 2 (fun x ↦ u₀ x - Ih u₀ x) ^ 2
        ≤ (h ^ (2 * s) / dt) * ((Cq * M) ^ 2 * h ^ (2 * (q - s))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Cq * M) ^ 2 * (h ^ (2 * q) / dt) := hmul
      _ ≤ (Cq * M) ^ 2 * (h ^ (2 * q) / dt ^ 2) :=
          mul_le_mul_of_nonneg_left hdt_inv (sq_nonneg _)
  rw [hsWeightedNorm_sq s hh0 hdt0]
  exact (add_le_add hsq1 hsq2).trans_eq (by ring)

private theorem weighted_step_recurrence {s q n : ℕ} (hs : 2 ≤ s) (hsq : s < q)
    {ν T wf M Cs Cq CΔ2 h dt : ℝ} (hν : 0 ≤ ν) (hM0 : 0 ≤ M) (hwf0 : 0 ≤ wf)
    (hh0 : 0 < h) (hh1 : h < 1) (hdt0 : 0 < dt) (hdt1 : dt < 1)
    (hratio1 : h ^ (2 * s) / dt ≤ CΔ2)
    {f : ℝ → ℝ} (hf : MemWInftyR (s + 1) f) (hwf : wInftyNormR (s + 1) f ≤ wf)
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) (hP1 : HasOrthogonalSeminorm s Ih)
    (hP2 : HasL2InterpBound s h Cs Ih) (hP3 : HasHsInterpBound s q h Cq Ih)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u)
    (hM_all : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧ sobolevNormT q (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M)
    (ht0 : 0 ≤ (n : ℝ) * dt) (htT : ((n + 1 : ℕ) : ℝ) * dt ≤ T)
    (hu_mem : MemPeriodicHs s (semiLagrangianIter Ih ν dt f u₀ n))
    (hu_bd : hsStarNorm s (semiLagrangianIter Ih ν dt f u₀ n) ≤ M + 1)
    (hdt_cfl : dt ≤ 1 / (12 * (wf + 1) *
      ((1 + advectiveHsBoundPoly s wf (M + 1)) * (M + 1) + 1) +
      2 * (charDiffWeightedPoly s CΔ2 wf M ((1 + advectiveHsBoundPoly s wf (M + 1)) * (M + 1)) *
        (2 * M)) + 2)) :
    let Mw := (1 + advectiveHsBoundPoly s wf (M + 1)) * (M + 1)
    let Cηw := charCompWeightedPoly s CΔ2 wf Mw
    let CP2 := charDiffWeightedPoly s CΔ2 wf M Mw * (2 * M)
    let α₂ := (2 * Cηw + Cηw ^ 2) + (1 + 2 * Cs ^ 2) * (1 + Cηw) ^ 2 +
      48 * (1 + Cs ^ 2) * CP2 ^ 2 * (1 + Cηw) ^ 2
    let Kτw := (48 * (1 + Cs ^ 2) * CP2 ^ 2 + 6 * (1 + Cs ^ 2)) *
      consistencyWeightedConst s ν CΔ2 wf M ^ 2
    let Kρ := 6 * (Cs * Cq * M) ^ 2 + (Cq * M) ^ 2
    let ePrev := fun x ↦ u ((n : ℝ) * dt) x - semiLagrangianIter Ih ν dt f u₀ n x
    let eCurr := fun x ↦ u (((n + 1 : ℕ) : ℝ) * dt) x -
      semiLagrangianIter Ih ν dt f u₀ (n + 1) x
    MemPeriodicHs s (semiLagrangianIter Ih ν dt f u₀ (n + 1)) ∧
      hsWeightedNorm s h dt eCurr ^ 2 ≤ (1 + α₂ * dt) * hsWeightedNorm s h dt ePrev ^ 2 +
        (Kτw * dt ^ 3 + Kρ * (h ^ (2 * q) / dt)) := by
  intro Mw Cηw CP2 α₂ Kτw Kρ ePrev eCurr
  change dt ≤ 1 / (12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2) at hdt_cfl
  set uhPrev := semiLagrangianIter Ih ν dt f u₀ n
  set gPrev := diffusiveStep ν dt uhPrev
  set wPrev := advectiveStep dt f gPrev
  set tPrev := (n : ℝ) * dt
  set tCurr := ((n + 1 : ℕ) : ℝ) * dt
  have ht_eq : tCurr = tPrev + dt := by dsimp [tPrev, tCurr]; push_cast; ring
  have htPrev_mem : tPrev ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have htCurr_mem : tCurr ∈ Icc 0 T := ⟨by positivity, htT⟩
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have huPrev_s4 := (hreg'.1 tPrev htPrev_mem).1
  have huCurr_s4 := (hreg'.1 tCurr htCurr_mem).1
  have hCΔ2_0 : 0 ≤ CΔ2 := (div_nonneg (pow_nonneg hh0.le _) hdt0.le).trans hratio1
  have hMw_pos : 0 < Mw := by have := advectiveHsBoundPoly_pos s wf (M + 1); positivity
  have hCηw_pos : 0 < Cηw := charCompWeightedPoly_pos s CΔ2 wf Mw
  have hCP2_0 : 0 ≤ CP2 := mul_nonneg (charDiffWeightedPoly_pos s hCΔ2_0 wf M Mw).le (by positivity)
  have hwf1 : wInftySeminormR 1 f ≤ wf :=
    (wInftySeminormR_le_wInftyNormR (by omega : 1 ≤ s + 1) f).trans hwf
  have hwfs : wInftyNormR s f ≤ wf := (wInftyNormR_mono (Nat.le_succ s) f).trans hwf
  have hgPrev_hs : MemPeriodicHs s gPrev := hu_mem.diffusiveStep ν dt
  have hgPrev_bd : hsStarNorm s gPrev ≤ M + 1 :=
    (hsStarNorm_diffusiveStep_le ν dt hu_mem).trans hu_bd
  have hgPrev_w1 : sobolevSeminormT 1 ∞ gPrev ≤ 2 * (M + 1) :=
    ((sobolevSeminormT_top_le_wInftyNormT (by omega : 1 ≤ s - 1) gPrev).trans
      (wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) hgPrev_hs)).trans (by linarith)
  have hden_pos : 0 < 12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2 := by positivity
  have hmul_den : dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2) ≤ 1 := by
    calc dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2)
        ≤ (1 / (12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2)) *
            (12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2) :=
          mul_le_mul_of_nonneg_right hdt_cfl hden_pos.le
      _ = 1 := one_div_mul_cancel hden_pos.ne'
  have hdt_thresh : dt < advectiveThreshold f gPrev := by
    rw [lt_advectiveThreshold_iff hdt0.le]; refine ⟨hdt1, ?_⟩
    have hM_le_Mw : M + 1 ≤ Mw :=
      le_mul_of_one_le_left (by positivity) (by linarith [advectiveHsBoundPoly_pos s wf (M + 1)])
    have h1 : 3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ gPrev ≤ 6 * (wf + 1) * (Mw + 1) := by
      have h_a : wInftySeminormR 1 f ≤ wf + 1 := by linarith
      have h_b : sobolevSeminormT 1 ∞ gPrev ≤ 2 * (Mw + 1) := by linarith
      have hwf_nn := wInftySeminormR_nonneg 1 f
      have hg_nn := sobolevSeminormT_nonneg 1 ∞ gPrev
      calc 3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ gPrev
          ≤ 3 * (wf + 1) * (2 * (Mw + 1)) := by gcongr
        _ = 6 * (wf + 1) * (Mw + 1) := by ring
    have h2 : 3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ gPrev * dt ≤
        (6 * (wf + 1) * (Mw + 1)) * dt := mul_le_mul_of_nonneg_right h1 hdt0.le
    have hpos_rem : 0 < dt * (6 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2) :=
      mul_pos hdt0 (add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith : 0 ≤ Mw + 1))
          (by linarith)) zero_lt_two)
    have heq_den : (6 * (wf + 1) * (Mw + 1)) * dt + dt * (6 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2) =
        dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2) := by ring
    linarith
  have hwPrev_bd : hsStarNorm s wPrev ≤ Mw := by
    have h1 := hsStarNorm_advectiveStep_le hs hdt0.le (hf.mono (Nat.le_succ s)) hgPrev_hs hdt_thresh
    have hpoly : advectiveHsBoundPoly s (wInftyNormR s f) (hsStarNorm s gPrev) ≤
        advectiveHsBoundPoly s wf (M + 1) :=
      advectiveHsBoundPoly_mono s (wInftyNormR_nonneg s f) hwfs
        (hsStarNorm_nonneg s gPrev) hgPrev_bd
    have hmul : (1 + advectiveHsBoundPoly s (wInftyNormR s f) (hsStarNorm s gPrev) * dt) ≤
        1 + advectiveHsBoundPoly s wf (M + 1) := by
      have hp0 := (advectiveHsBoundPoly_pos s (wInftyNormR s f) (hsStarNorm s gPrev)).le
      have hmul_dt : advectiveHsBoundPoly s (wInftyNormR s f) (hsStarNorm s gPrev) * dt ≤
          advectiveHsBoundPoly s (wInftyNormR s f) (hsStarNorm s gPrev) * 1 :=
        mul_le_mul_of_nonneg_left hdt1.le hp0
      linarith
    exact h1.trans (mul_le_mul hmul hgPrev_bd (hsStarNorm_nonneg s gPrev)
      (by linarith [advectiveHsBoundPoly_pos s wf (M + 1)]))
  have hwPrev_hs : MemPeriodicHs s wPrev :=
    memPeriodicHs_advectiveStep hs hdt0.le (hf.mono (Nat.le_succ s)) hgPrev_hs hdt_thresh
  have hcfl_w : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ wPrev ≤ 1 / 2 := by
    have hw1 : sobolevSeminormT 1 ∞ wPrev ≤ 2 * Mw :=
      ((sobolevSeminormT_top_le_wInftyNormT (by omega : 1 ≤ s - 1) wPrev).trans
        (wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) hwPrev_hs)).trans (by linarith)
    have hwf_nn := wInftySeminormR_nonneg 1 f
    have hw_nn := sobolevSeminormT_nonneg 1 ∞ wPrev
    have h1 : wInftySeminormR 1 f * sobolevSeminormT 1 ∞ wPrev ≤ (wf + 1) * (2 * Mw) := by
      gcongr; linarith
    have h2 : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ wPrev ≤
        dt * ((wf + 1) * (2 * Mw)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hdt0.le
    have h3 : 4 * (wf + 1) * Mw ≤ 12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2 := by
      have hle : (wf + 1) * Mw ≤ (wf + 1) * (Mw + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h4 : dt * (4 * (wf + 1) * Mw) ≤ dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2) :=
      mul_le_mul_of_nonneg_left h3 hdt0.le
    have heq2 : 2 * (dt * ((wf + 1) * (2 * Mw))) = dt * (4 * (wf + 1) * Mw) := by ring
    linarith
  have huCurr_s_bd : hsStarNorm s (u tCurr) ≤ M :=
    (hsStarNorm_le_sobolevNormT (by omega) (u tCurr)).trans
      ((sobolevNormT_mono (by omega : s ≤ s + 4) _).trans (hM_all tCurr htCurr_mem).1)
  have hcfl_u : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ (u tCurr) ≤ 1 / 2 := by
    have hM_le_Mw : M ≤ Mw := (by linarith : M ≤ M + 1).trans (le_mul_of_one_le_left (by positivity)
      (by linarith [advectiveHsBoundPoly_pos s wf (M + 1)]))
    have hu1 : sobolevSeminormT 1 ∞ (u tCurr) ≤ 2 * M :=
      ((sobolevSeminormT_top_le_wInftyNormT (by omega : 1 ≤ s - 1) (u tCurr)).trans
        (wInftyNormT_pred_le_two_mul_hsStarNorm (by omega)
          (huCurr_s4.mono (by omega)))).trans (by linarith)
    have hwf_nn := wInftySeminormR_nonneg 1 f
    have hu_nn := sobolevSeminormT_nonneg 1 ∞ (u tCurr)
    have h1 : wInftySeminormR 1 f * sobolevSeminormT 1 ∞ (u tCurr) ≤ (wf + 1) * (2 * Mw) :=
      mul_le_mul (by linarith) (by linarith) hu_nn (by linarith)
    have h2 : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ (u tCurr) ≤
        dt * ((wf + 1) * (2 * Mw)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hdt0.le
    have h3 : 4 * (wf + 1) * Mw ≤ 12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2 := by
      have hle : (wf + 1) * Mw ≤ (wf + 1) * (Mw + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h4 : dt * (4 * (wf + 1) * Mw) ≤ dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2) :=
      mul_le_mul_of_nonneg_left h3 hdt0.le
    have heq2 : 2 * (dt * ((wf + 1) * (2 * Mw))) = dt * (4 * (wf + 1) * Mw) := by ring
    linarith
  have hd := semiLagrangian_error_step_decomp hs hν hdt0 hdt1 hf hProj hP1 hreg ht0 htT
    hu_mem hdt_thresh hcfl_w hcfl_u
  rcases hd with ⟨huhCurr_hs, _, _, hη_hs, hθ_hs, hτ_hs, hρ_hs, hsplit_uw, hl2_sq, hsemi_sq, _⟩
  set uhCurr := semiLagrangianIter Ih ν dt f u₀ (n + 1)
  set η := (diffusiveStep ν dt ePrev) ∘ approxChar dt (f ∘ wPrev)
  set θ := fun x ↦ diffusiveStep ν dt (u tPrev) (approxChar dt (f ∘ u tCurr) x) -
    diffusiveStep ν dt (u tPrev) (approxChar dt (f ∘ wPrev) x)
  set τ := truncationError ν dt f (u tPrev) (u tCurr)
  set ρ := fun x ↦ u tCurr x - Ih (u tCurr) x
  have hwt_sq : hsWeightedNorm s h dt eCurr ^ 2 ≤ (1 + dt) * hsWeightedNorm s h dt (Ih η) ^ 2 +
      (6 / dt) * hsWeightedNorm s h dt (Ih θ) ^ 2 +
      6 * dt * hsWeightedNorm s h dt (Ih τ) ^ 2 +
      ((6 / dt) * lpNormT 2 ρ ^ 2 + (h ^ (2 * s) / dt) * sobolevSeminormT s 2 ρ ^ 2) := by
    have hw_mul := mul_le_mul_of_nonneg_left hsemi_sq (by positivity : 0 ≤ h ^ (2 * s) / dt)
    have hsum := add_le_add hl2_sq hw_mul
    rw [hsWeightedNorm_sq s hh0.le hdt0, hsWeightedNorm_sq s hh0.le hdt0,
      hsWeightedNorm_sq s hh0.le hdt0, hsWeightedNorm_sq s hh0.le hdt0]
    have hdt_6 : (h ^ (2 * s) / dt) * ((6 / dt) * (dt ^ 2 * sobolevSeminormT s 2 (Ih τ) ^ 2)) =
        6 * dt * ((h ^ (2 * s) / dt) * sobolevSeminormT s 2 (Ih τ) ^ 2) := by
      field_simp [hdt0.ne']
    have hdt_6' : (6 / dt) * (dt ^ 2 * lpNormT 2 (Ih τ) ^ 2) = 6 * dt * lpNormT 2 (Ih τ) ^ 2 := by
      field_simp [hdt0.ne']
    have heq_rhs : (1 + dt) * lpNormT 2 (Ih η) ^ 2 + (6 / dt) * (lpNormT 2 (Ih θ) ^ 2 +
        dt ^ 2 * lpNormT 2 (Ih τ) ^ 2 + lpNormT 2 ρ ^ 2) + (h ^ (2 * s) / dt) *
        ((1 + dt) * sobolevSeminormT s 2 (Ih η) ^ 2 + (6 / dt) * (sobolevSeminormT s 2 (Ih θ) ^ 2 +
        dt ^ 2 * sobolevSeminormT s 2 (Ih τ) ^ 2) + sobolevSeminormT s 2 ρ ^ 2) =
        (1 + dt) * (lpNormT 2 (Ih η) ^ 2 + (h ^ (2 * s) / dt) * sobolevSeminormT s 2 (Ih η) ^ 2) +
        (6 / dt) * (lpNormT 2 (Ih θ) ^ 2 + (h ^ (2 * s) / dt) * sobolevSeminormT s 2 (Ih θ) ^ 2) +
        ((6 / dt) * (dt ^ 2 * lpNormT 2 (Ih τ) ^ 2) + (h ^ (2 * s) / dt) * ((6 / dt) *
          (dt ^ 2 * sobolevSeminormT s 2 (Ih τ) ^ 2))) +
        ((6 / dt) * lpNormT 2 ρ ^ 2 + (h ^ (2 * s) / dt) * sobolevSeminormT s 2 ρ ^ 2) := by ring
    linarith [hsum, hdt_6, hdt_6', heq_rhs]
  have hCs : 0 < Cs := ((hasL2InterpBound_iff s h Cs Ih).mp hP2).1
  have hCq : 0 < Cq := ((hasHsInterpBound_iff s q h Cq Ih).mp hP3).2.1
  have hIη := hsWeightedNorm_interp_sq_le ⟨hh0, hh1⟩ ⟨hdt0, hdt1⟩ hProj hP1 hP2 hη_hs
  have hIθ : hsWeightedNorm s h dt (Ih θ) ^ 2 ≤ (1 + Cs ^ 2) * hsWeightedNorm s h dt θ ^ 2 :=
    (hsWeightedNorm_interp_sq_le ⟨hh0, hh1⟩ ⟨hdt0, hdt1⟩ hProj hP1 hP2 hθ_hs).trans
      (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg Cs) hdt1.le))
        (sq_nonneg _))
  have hIτ : hsWeightedNorm s h dt (Ih τ) ^ 2 ≤ (1 + Cs ^ 2) * hsWeightedNorm s h dt τ ^ 2 :=
    (hsWeightedNorm_interp_sq_le ⟨hh0, hh1⟩ ⟨hdt0, hdt1⟩ hProj hP1 hP2 hτ_hs).trans
      (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg Cs) hdt1.le))
        (sq_nonneg _))
  have hη_bd : hsWeightedNorm s h dt η ≤ (1 + Cηw * dt) * hsWeightedNorm s h dt ePrev := by
    have hePrev_hs : MemPeriodicHs s ePrev := (huPrev_s4.mono (by omega)).sub hu_mem
    have hcomp := hsWeightedNorm_comp_approxChar_le hs hh0.le hdt0 hdt1.le hratio1
      (hf.mono (Nat.le_succ s)) (hePrev_hs.diffusiveStep ν dt) hwPrev_hs hcfl_w
    have hpoly : charCompWeightedPoly s CΔ2 (wInftyNormR s f) (hsStarNorm s wPrev) ≤ Cηw :=
      charCompWeightedPoly_mono s hCΔ2_0 le_rfl (wInftyNormR_nonneg s f) hwfs
        (hsStarNorm_nonneg s wPrev) hwPrev_bd
    have hdiff := hsWeightedNorm_diffusiveStep_le ν hh0.le hdt0 hePrev_hs
    have hmul1 : 1 + charCompWeightedPoly s CΔ2 (wInftyNormR s f) (hsStarNorm s wPrev) * dt ≤
        1 + Cηw * dt := by linarith [mul_le_mul_of_nonneg_right hpoly hdt0.le]
    exact hcomp.trans (mul_le_mul hmul1 hdiff (hsWeightedNorm_nonneg _ _ _ _) (by positivity))
  have hη_sq : hsWeightedNorm s h dt η ^ 2 ≤
      (1 + Cηw * dt) ^ 2 * hsWeightedNorm s h dt ePrev ^ 2 :=
    (pow_le_pow_left₀ (hsWeightedNorm_nonneg _ _ _ _) hη_bd 2).trans_eq (mul_pow _ _ 2)
  have hη_sq1 : hsWeightedNorm s h dt η ^ 2 ≤ (1 + Cηw) ^ 2 * hsWeightedNorm s h dt ePrev ^ 2 :=
    hη_sq.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (by linarith [mul_le_mul_of_nonneg_left hdt1.le hCηw_pos.le]) 2) (sq_nonneg _))
  have hθ_lin : hsWeightedNorm s h dt θ ≤ CP2 * dt *
      (hsWeightedNorm s h dt η + hsWeightedNorm s h dt θ + dt * hsWeightedNorm s h dt τ) := by
    have huPrev_w1 : MemPeriodicWInfty (s + 1) (diffusiveStep ν dt (u tPrev)) :=
      ((huPrev_s4.memPeriodicWInfty_pred (by omega)).mono
        (by omega : s + 1 ≤ s + 4 - 1)).diffusiveStep ν dt
    have hdiff_sub := hsWeightedNorm_comp_approxChar_sub_le hs hh0.le hdt0 hdt1.le hratio1 hf
      huPrev_w1 (huCurr_s4.mono (by omega)) hwPrev_hs
    have hpoly : charDiffWeightedPoly s CΔ2 (wInftyNormR (s + 1) f) (hsStarNorm s (u tCurr))
        (hsStarNorm s wPrev) ≤ charDiffWeightedPoly s CΔ2 wf M Mw :=
      charDiffWeightedPoly_mono s hCΔ2_0 le_rfl (wInftyNormR_nonneg (s + 1) f) hwf
        (hsStarNorm_nonneg s _) huCurr_s_bd (hsStarNorm_nonneg s _) hwPrev_bd
    have hu_w1 : wInftyNormT (s + 1) (diffusiveStep ν dt (u tPrev)) ≤ 2 * M :=
      ((wInftyNormT_diffusiveStep_le ν dt
        ((huPrev_s4.memPeriodicWInfty_pred (by omega)).mono
          (by omega : s + 1 ≤ s + 4 - 1))).trans
        (wInftyNormT_mono (by omega : s + 1 ≤ s + 4 - 1) (u tPrev))).trans
        ((wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) huPrev_s4).trans
          (mul_le_mul_of_nonneg_left
            ((hsStarNorm_le_sobolevNormT (by omega) _).trans (hM_all tPrev htPrev_mem).1)
            zero_le_two))
    have htri_u : hsWeightedNorm s h dt (fun x ↦ u tCurr x - wPrev x) ≤
        hsWeightedNorm s h dt η + hsWeightedNorm s h dt θ + dt * hsWeightedNorm s h dt τ := by
      have heq : (fun x ↦ u tCurr x - wPrev x) = fun x ↦ (η x + θ x) + dt * τ x :=
        funext hsplit_uw
      rw [heq]
      have h1 := hsWeightedNorm_add_le hh0.le hdt0 (hη_hs.add hθ_hs) (hτ_hs.const_mul dt)
      have h2 := hsWeightedNorm_add_le hh0.le hdt0 hη_hs hθ_hs
      rw [hsWeightedNorm_const_mul, abs_of_nonneg hdt0.le] at h1; linarith
    have hpre : charDiffWeightedPoly s CΔ2 (wInftyNormR (s + 1) f) (hsStarNorm s (u tCurr))
        (hsStarNorm s wPrev) * dt * wInftyNormT (s + 1) (diffusiveStep ν dt (u tPrev)) ≤
        CP2 * dt := by
      dsimp only [CP2]
      calc charDiffWeightedPoly s CΔ2 (wInftyNormR (s + 1) f) (hsStarNorm s (u tCurr))
              (hsStarNorm s wPrev) * dt * wInftyNormT (s + 1) (diffusiveStep ν dt (u tPrev))
          ≤ charDiffWeightedPoly s CΔ2 wf M Mw * dt * (2 * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpoly hdt0.le) hu_w1
              (wInftyNormT_nonneg _ _)
              (mul_nonneg (charDiffWeightedPoly_pos s hCΔ2_0 wf M Mw).le hdt0.le)
        _ = charDiffWeightedPoly s CΔ2 wf M Mw * (2 * M) * dt := by ring
    exact hdiff_sub.trans (mul_le_mul hpre htri_u (hsWeightedNorm_nonneg _ _ _ _)
      (mul_nonneg hCP2_0 hdt0.le))
  have hCP2_dt : CP2 * dt ≤ 1 / 2 := by
    have hnonneg : 0 ≤ dt * (12 * (wf + 1) * (Mw + 1) + 2) :=
      mul_nonneg hdt0.le (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
        (by linarith : 0 ≤ Mw + 1)) zero_le_two)
    have heq : dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2) =
        2 * (CP2 * dt) + dt * (12 * (wf + 1) * (Mw + 1) + 2) := by ring
    linarith
  have hθ_bd : hsWeightedNorm s h dt θ ≤
      2 * CP2 * dt * (hsWeightedNorm s h dt η + dt * hsWeightedNorm s h dt τ) := by
    have h1 : (1 - CP2 * dt) * hsWeightedNorm s h dt θ ≤
        CP2 * dt * (hsWeightedNorm s h dt η + dt * hsWeightedNorm s h dt τ) := by linarith
    have h2 : (1 / 2 : ℝ) * hsWeightedNorm s h dt θ ≤ (1 - CP2 * dt) * hsWeightedNorm s h dt θ :=
      mul_le_mul_of_nonneg_right (by linarith) (hsWeightedNorm_nonneg _ _ _ _)
    linarith
  have hθ_sq : hsWeightedNorm s h dt θ ^ 2 ≤ 8 * CP2 ^ 2 * dt ^ 2 *
      (hsWeightedNorm s h dt η ^ 2 + dt ^ 2 * hsWeightedNorm s h dt τ ^ 2) := by
    have hsq1 := pow_le_pow_left₀ (hsWeightedNorm_nonneg _ _ _ _) hθ_bd 2
    have h2 : (hsWeightedNorm s h dt η + dt * hsWeightedNorm s h dt τ) ^ 2 ≤
        2 * (hsWeightedNorm s h dt η ^ 2 + dt ^ 2 * hsWeightedNorm s h dt τ ^ 2) :=
      (le_add_of_nonneg_right
        (sq_nonneg (hsWeightedNorm s h dt η - dt * hsWeightedNorm s h dt τ))).trans_eq (by ring)
    have hmul : (2 * CP2 * dt) ^ 2 * (hsWeightedNorm s h dt η + dt * hsWeightedNorm s h dt τ) ^ 2 ≤
        (2 * CP2 * dt) ^ 2 *
          (2 * (hsWeightedNorm s h dt η ^ 2 + dt ^ 2 * hsWeightedNorm s h dt τ ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    exact (hsq1.trans_eq (mul_pow _ _ 2)).trans (hmul.trans_eq (by ring))
  have hτ_bd : hsWeightedNorm s h dt τ ≤ consistencyWeightedConst s ν CΔ2 wf M * dt := by
    have h1 := hsWeightedNorm_truncationError_le hs hν hh0.le hdt0 hdt1.le ht0
      (ht_eq ▸ htT) hratio1 hf hwf hsol hreg (fun t ht ↦ ⟨(hM_all t ht).1, (hM_all t ht).2.2⟩)
      (by simpa [ht_eq] using hcfl_u)
    simpa [τ, tPrev, tCurr, ht_eq] using h1
  have hτ_sq : hsWeightedNorm s h dt τ ^ 2 ≤
      consistencyWeightedConst s ν CΔ2 wf M ^ 2 * dt ^ 2 :=
    (pow_le_pow_left₀ (hsWeightedNorm_nonneg _ _ _ _) hτ_bd 2).trans_eq (mul_pow _ _ 2)
  have hM_q : sobolevSeminormT q 2 (u tCurr) ≤ M :=
    (sobolevSeminormT_le_sobolevNormT le_rfl (u tCurr)).trans (hM_all tCurr htCurr_mem).2.1
  have hρ_l2 : lpNormT 2 ρ ≤ Cs * Cq * M * h ^ q := by
    have h1 := lpNormT_id_sub_interp_le_hq hh0.le hProj hP2 hP3 (hreg'.1 tCurr htCurr_mem).2.1
    have h2 : Cs * Cq * h ^ q * sobolevSeminormT q 2 (u tCurr) ≤ Cs * Cq * h ^ q * M :=
      mul_le_mul_of_nonneg_left hM_q (by positivity)
    linarith
  have hρ_semi : sobolevSeminormT s 2 ρ ≤ Cq * M * h ^ (q - s) := by
    have h1 := ((hasHsInterpBound_iff s q h Cq Ih).mp hP3).2.2 (u tCurr)
      (hreg'.1 tCurr htCurr_mem).2.1
    have h2 : Cq * h ^ (q - s) * sobolevSeminormT q 2 (u tCurr) ≤ Cq * h ^ (q - s) * M :=
      mul_le_mul_of_nonneg_left hM_q (by positivity)
    linarith
  have hρ_term : (6 / dt) * lpNormT 2 ρ ^ 2 + (h ^ (2 * s) / dt) * sobolevSeminormT s 2 ρ ^ 2 ≤
      Kρ * (h ^ (2 * q) / dt) := by
    have h1 : lpNormT 2 ρ ^ 2 ≤ (Cs * Cq * M) ^ 2 * h ^ (2 * q) :=
      (pow_le_pow_left₀ (lpNormT_nonneg 2 ρ) hρ_l2 2).trans_eq (by
        rw [mul_pow, ← pow_mul, mul_comm q 2])
    have h2 : sobolevSeminormT s 2 ρ ^ 2 ≤ (Cq * M) ^ 2 * h ^ (2 * (q - s)) :=
      (pow_le_pow_left₀ (sobolevSeminormT_nonneg s 2 ρ) hρ_semi 2).trans_eq (by
        rw [mul_pow, ← pow_mul, mul_comm (q - s) 2])
    have h1' : (6 / dt) * lpNormT 2 ρ ^ 2 ≤
        (6 * (Cs * Cq * M) ^ 2) * (h ^ (2 * q) / dt) :=
      (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 / dt)).trans_eq (by ring)
    have h2q : 2 * s + 2 * (q - s) = 2 * q := by omega
    have h2' : (h ^ (2 * s) / dt) * sobolevSeminormT s 2 ρ ^ 2 ≤
        (Cq * M) ^ 2 * (h ^ (2 * q) / dt) := by
      calc (h ^ (2 * s) / dt) * sobolevSeminormT s 2 ρ ^ 2
          ≤ (h ^ (2 * s) / dt) * ((Cq * M) ^ 2 * h ^ (2 * (q - s))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (Cq * M) ^ 2 * ((h ^ (2 * s) * h ^ (2 * (q - s))) / dt) := by ring
        _ = (Cq * M) ^ 2 * (h ^ (2 * q) / dt) := by rw [← pow_add, h2q]
    dsimp only [Kρ]; linarith
  have hterm1 : (1 + dt) * hsWeightedNorm s h dt (Ih η) ^ 2 ≤
      (1 + ((2 * Cηw + Cηw ^ 2) + (1 + 2 * Cs ^ 2) * (1 + Cηw) ^ 2) * dt) *
        hsWeightedNorm s h dt ePrev ^ 2 := by
    have ha : (1 + dt) * (1 + Cs ^ 2 * dt) * (1 + Cηw * dt) ^ 2 ≤
        1 + ((2 * Cηw + Cηw ^ 2) + (1 + 2 * Cs ^ 2) * (1 + Cηw) ^ 2) * dt := by
      have hdt_sq : dt ^ 2 ≤ dt := (sq dt).symm ▸ mul_le_of_le_one_left hdt0.le hdt1.le
      have h_b1 : (1 + Cηw * dt) ^ 2 ≤ 1 + (2 * Cηw + Cηw ^ 2) * dt := by
        calc (1 + Cηw * dt) ^ 2 = 1 + 2 * Cηw * dt + Cηw ^ 2 * dt ^ 2 := by ring
          _ ≤ 1 + 2 * Cηw * dt + Cηw ^ 2 * dt := by gcongr
          _ = 1 + (2 * Cηw + Cηw ^ 2) * dt := by ring
      have h_b2 : (1 + Cηw * dt) ^ 2 ≤ (1 + Cηw) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (by linarith [mul_le_mul_of_nonneg_left hdt1.le hCηw_pos.le]) 2
      have h_b3 : (1 + Cs ^ 2 * dt) * (1 + Cηw * dt) ^ 2 ≤
          1 + ((2 * Cηw + Cηw ^ 2) + Cs ^ 2 * (1 + Cηw) ^ 2) * dt := by
        calc (1 + Cs ^ 2 * dt) * (1 + Cηw * dt) ^ 2
            = (1 + Cηw * dt) ^ 2 + Cs ^ 2 * dt * (1 + Cηw * dt) ^ 2 := by ring
          _ ≤ (1 + (2 * Cηw + Cηw ^ 2) * dt) + Cs ^ 2 * dt * (1 + Cηw) ^ 2 :=
              add_le_add h_b1 (mul_le_mul_of_nonneg_left h_b2 (by positivity))
          _ = 1 + ((2 * Cηw + Cηw ^ 2) + Cs ^ 2 * (1 + Cηw) ^ 2) * dt := by ring
      have h_c2 : 1 + Cs ^ 2 * dt ≤ 1 + Cs ^ 2 :=
        add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg Cs) hdt1.le)
      calc (1 + dt) * (1 + Cs ^ 2 * dt) * (1 + Cηw * dt) ^ 2
          = (1 + Cs ^ 2 * dt) * (1 + Cηw * dt) ^ 2 +
              dt * (1 + Cs ^ 2 * dt) * (1 + Cηw * dt) ^ 2 := by ring
        _ ≤ (1 + ((2 * Cηw + Cηw ^ 2) + Cs ^ 2 * (1 + Cηw) ^ 2) * dt) +
              dt * (1 + Cs ^ 2) * (1 + Cηw) ^ 2 := by
            refine add_le_add h_b3 ?_
            have h1 : dt * (1 + Cs ^ 2 * dt) ≤ dt * (1 + Cs ^ 2) :=
              mul_le_mul_of_nonneg_left h_c2 hdt0.le
            exact mul_le_mul h1 h_b2 (sq_nonneg _) (by positivity)
        _ = 1 + ((2 * Cηw + Cηw ^ 2) + (1 + 2 * Cs ^ 2) * (1 + Cηw) ^ 2) * dt := by ring
    have hstep1 : (1 + dt) * hsWeightedNorm s h dt (Ih η) ^ 2 ≤
        (1 + dt) * (1 + Cs ^ 2 * dt) * (1 + Cηw * dt) ^ 2 *
          hsWeightedNorm s h dt ePrev ^ 2 := by
      calc (1 + dt) * hsWeightedNorm s h dt (Ih η) ^ 2
          ≤ (1 + dt) * ((1 + Cs ^ 2 * dt) * hsWeightedNorm s h dt η ^ 2) :=
            mul_le_mul_of_nonneg_left hIη (by linarith)
        _ ≤ (1 + dt) * ((1 + Cs ^ 2 * dt) *
              ((1 + Cηw * dt) ^ 2 * hsWeightedNorm s h dt ePrev ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_sq (by positivity))
              (by linarith)
        _ = (1 + dt) * (1 + Cs ^ 2 * dt) * (1 + Cηw * dt) ^ 2 *
              hsWeightedNorm s h dt ePrev ^ 2 := by ring
    exact hstep1.trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  have hterm2 : (6 / dt) * hsWeightedNorm s h dt (Ih θ) ^ 2 ≤
      48 * (1 + Cs ^ 2) * CP2 ^ 2 * (1 + Cηw) ^ 2 * dt * hsWeightedNorm s h dt ePrev ^ 2 +
      48 * (1 + Cs ^ 2) * CP2 ^ 2 * consistencyWeightedConst s ν CΔ2 wf M ^ 2 * dt ^ 3 := by
    have h6 : (6 / dt) * hsWeightedNorm s h dt (Ih θ) ^ 2 ≤
        48 * (1 + Cs ^ 2) * CP2 ^ 2 * dt *
          (hsWeightedNorm s h dt η ^ 2 + dt ^ 2 * hsWeightedNorm s h dt τ ^ 2) := by
      calc (6 / dt) * hsWeightedNorm s h dt (Ih θ) ^ 2
          ≤ (6 / dt) * ((1 + Cs ^ 2) * hsWeightedNorm s h dt θ ^ 2) :=
            mul_le_mul_of_nonneg_left hIθ (by positivity)
        _ ≤ (6 / dt) * ((1 + Cs ^ 2) * (8 * CP2 ^ 2 * dt ^ 2 *
              (hsWeightedNorm s h dt η ^ 2 + dt ^ 2 * hsWeightedNorm s h dt τ ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_sq (by positivity))
              (by positivity)
        _ = 48 * (1 + Cs ^ 2) * CP2 ^ 2 * dt *
              (hsWeightedNorm s h dt η ^ 2 + dt ^ 2 * hsWeightedNorm s h dt τ ^ 2) := by
            field_simp [hdt0.ne']; ring
    have hdt_pow : dt ^ 5 ≤ dt ^ 3 := by
      have hdt2 : dt ^ 2 ≤ 1 := pow_le_one₀ hdt0.le hdt1.le
      calc dt ^ 5 = dt ^ 2 * dt ^ 3 := by ring
        _ ≤ 1 * dt ^ 3 := mul_le_mul_of_nonneg_right hdt2 (pow_nonneg hdt0.le 3)
        _ = dt ^ 3 := one_mul _
    have hτ5 : dt * (dt ^ 2 * hsWeightedNorm s h dt τ ^ 2) ≤
        consistencyWeightedConst s ν CΔ2 wf M ^ 2 * dt ^ 3 := by
      calc dt * (dt ^ 2 * hsWeightedNorm s h dt τ ^ 2)
          ≤ dt * (dt ^ 2 * (consistencyWeightedConst s ν CΔ2 wf M ^ 2 * dt ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ_sq (sq_nonneg _)) hdt0.le
        _ = consistencyWeightedConst s ν CΔ2 wf M ^ 2 * dt ^ 5 := by ring
        _ ≤ consistencyWeightedConst s ν CΔ2 wf M ^ 2 * dt ^ 3 :=
            mul_le_mul_of_nonneg_left hdt_pow (sq_nonneg _)
    have h1 : 48 * (1 + Cs ^ 2) * CP2 ^ 2 * dt * hsWeightedNorm s h dt η ^ 2 ≤
        48 * (1 + Cs ^ 2) * CP2 ^ 2 * (1 + Cηw) ^ 2 * dt * hsWeightedNorm s h dt ePrev ^ 2 :=
      (mul_le_mul_of_nonneg_left hη_sq1 (by positivity)).trans_eq (by ring)
    have h2 : 48 * (1 + Cs ^ 2) * CP2 ^ 2 * (dt * (dt ^ 2 * hsWeightedNorm s h dt τ ^ 2)) ≤
        48 * (1 + Cs ^ 2) * CP2 ^ 2 * consistencyWeightedConst s ν CΔ2 wf M ^ 2 * dt ^ 3 :=
      (mul_le_mul_of_nonneg_left hτ5 (by positivity)).trans_eq (by ring)
    linarith
  have hterm3 : 6 * dt * hsWeightedNorm s h dt (Ih τ) ^ 2 ≤
      6 * (1 + Cs ^ 2) * consistencyWeightedConst s ν CΔ2 wf M ^ 2 * dt ^ 3 := by
    calc 6 * dt * hsWeightedNorm s h dt (Ih τ) ^ 2
        ≤ 6 * dt * ((1 + Cs ^ 2) * hsWeightedNorm s h dt τ ^ 2) :=
          mul_le_mul_of_nonneg_left hIτ (by positivity)
      _ ≤ 6 * dt * ((1 + Cs ^ 2) * (consistencyWeightedConst s ν CΔ2 wf M ^ 2 * dt ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ_sq (by positivity))
            (by positivity)
      _ = _ := by ring
  refine ⟨huhCurr_hs, ?_⟩
  have hfin := hwt_sq.trans
    (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hρ_term)
  exact hfin.trans_eq (by dsimp only [α₂, Kτw, Kρ]; ring)

/-! ### 2. Theorem 3.4: Weighted $H^s(\mathbb{T})$ and $L^2(\mathbb{T})$ -/

/-- **Theorem 3.4**: weighted $H^s(\mathbb{T})$
and optimal $L^2(\mathbb{T})$ convergence of the fully semi-Lagrangian scheme under `(P1)`–`(P3)`
and `\label{hyp:delta}`. -/
theorem weightedHsAndL2Convergence_estimate {s q : ℕ} (hs : 2 ≤ s) (hsq : s < q)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : MemWInftyR (s + 1) f)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u)
    {Cs Cq CΔ2 ε : ℝ} (hCs : 0 < Cs) (hCq : 0 < Cq) (hCΔ2 : 0 < CΔ2) (hε : 0 < ε) :
    ∃ (h₀ dt₀ Ce2 : ℝ), h₀ ∈ Set.Ioo 0 1 ∧ dt₀ ∈ Set.Ioo 0 1 ∧ 0 < Ce2 ∧
      ∀ {h dt : ℝ}, h ∈ Set.Ioo 0 h₀ → dt ∈ Set.Ioo 0 dt₀ →
        h ^ (2 * s) / dt ≤ CΔ2 →
        h ^ (2 * (q - s)) / dt ^ (1 + ε) ≤ CΔ2 →
        ∀ {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)},
          IsHsProjection s Ih → HasOrthogonalSeminorm s Ih →
          HasL2InterpBound s h Cs Ih → HasHsInterpBound s q h Cq Ih →
          ∀ n : ℕ, (n : ℝ) * dt ≤ T →
            hsWeightedNorm s h dt (fun x ↦ u ((n : ℝ) * dt) x -
                semiLagrangianIter Ih ν dt f u₀ n x) ≤
              Ce2 * (dt + h ^ q / dt) ∧
            lpNormT 2 (fun x ↦ u ((n : ℝ) * dt) x -
                semiLagrangianIter Ih ν dt f u₀ n x) ≤
              Ce2 * (dt + h ^ q / dt) := by
  obtain ⟨h₀, dt₀_s, M, hh₀, hdt₀_s, hM0, hM_sub, hboot⟩ :=
    hsConvergence_stability_bound hs hsq hν hT hf hsol hreg hCs hCq hCΔ2 hε
  set wf := wInftyNormR (s + 1) f
  have hwf0 : 0 ≤ wf := wInftyNormR_nonneg (s + 1) f
  set Mw := (1 + advectiveHsBoundPoly s wf (M + 1)) * (M + 1)
  set Cηw := charCompWeightedPoly s CΔ2 wf Mw
  set CP2 := charDiffWeightedPoly s CΔ2 wf M Mw * (2 * M)
  set α₂ := (2 * Cηw + Cηw ^ 2) + (1 + 2 * Cs ^ 2) * (1 + Cηw) ^ 2 +
    48 * (1 + Cs ^ 2) * CP2 ^ 2 * (1 + Cηw) ^ 2
  set Kτw := (48 * (1 + Cs ^ 2) * CP2 ^ 2 + 6 * (1 + Cs ^ 2)) *
    consistencyWeightedConst s ν CΔ2 wf M ^ 2
  set Kρ := 6 * (Cs * Cq * M) ^ 2 + (Cq * M) ^ 2
  set K₀ := (Cs * Cq * M) ^ 2 + (Cq * M) ^ 2
  set Eexp := Real.exp (α₂ * T)
  set Ce2 := Real.sqrt (Eexp * (K₀ + T * Kτw + T * Kρ) + 1)
  have hα0 : 0 ≤ α₂ := by
    have hCΔ2_0 : 0 ≤ CΔ2 := hCΔ2.le
    have := (charCompWeightedPoly_pos s CΔ2 wf Mw).le
    have := (charDiffWeightedPoly_pos s hCΔ2_0 wf M Mw).le; positivity
  have hKτw0 : 0 ≤ Kτw := by
    have := (charDiffWeightedPoly_pos s hCΔ2.le wf M Mw).le; positivity
  have hKρ0 : 0 ≤ Kρ := by positivity
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hEexp_pos : 0 < Eexp := Real.exp_pos _
  have hCe2_pos : 0 < Ce2 := Real.sqrt_pos.mpr (by positivity)
  have hCe2_sq : Ce2 ^ 2 = Eexp * (K₀ + T * Kτw + T * Kρ) + 1 := Real.sq_sqrt (by positivity)
  set dt_cfl := 1 / (12 * (wf + 1) * (Mw + 1) + 2 * CP2 + 2)
  have hdt_cfl_pos : 0 < dt_cfl := by
    have := advectiveHsBoundPoly_pos s wf (M + 1)
    have := (charDiffWeightedPoly_pos s hCΔ2.le wf M Mw).le; positivity
  set dt₀ := min dt₀_s dt_cfl
  have hdt₀ : dt₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hdt₀_s.1 hdt_cfl_pos, (min_le_left _ _).trans_lt hdt₀_s.2⟩
  refine ⟨h₀, dt₀, Ce2, hh₀, hdt₀, hCe2_pos,
    fun {h dt} hh hdt hratio1 hratio2 {Ih} hProj hP1 hP2 hP3 n hnT ↦ ?_⟩
  have hh01 : h ∈ Ioo 0 1 := ⟨hh.1, hh.2.trans hh₀.2⟩
  have hdt_stab : dt ∈ Ioo 0 dt₀_s := ⟨hdt.1, hdt.2.trans_le (min_le_left _ _)⟩
  have hdt01 : dt ∈ Ioo 0 1 := ⟨hdt.1, hdt_stab.2.trans hdt₀_s.2⟩
  have hh0_pos : 0 < h := hh01.1
  have hdt0_pos : 0 < dt := hdt01.1
  have hdt_cfl_le : dt ≤ dt_cfl := hdt.2.le.trans (min_le_right _ _)
  let uh := semiLagrangianIter Ih ν dt f u₀
  let e : ℕ → (UnitAddCircle → ℝ) := fun k x ↦ u ((k : ℝ) * dt) x - uh k x
  have hsol' := (isDiffusiveConservationSolution_iff ν f T u₀ u).mp hsol
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have hu₀_q : MemPeriodicHs q u₀ := by
    simpa [hsol'.1] using (hreg'.1 0 ⟨le_rfl, hT.le⟩).2.1
  have he0_sq : hsWeightedNorm s h dt (e 0) ^ 2 ≤ K₀ * (h ^ (2 * q) / dt ^ 2) := by
    have hMq0 : sobolevNormT q u₀ ≤ M := by
      simpa [hsol'.1] using (hM_sub 0 ⟨le_rfl, hT.le⟩).2.1
    simpa [e, uh, semiLagrangianIter_zero, hsol'.1] using hsWeightedNorm_init_err_le
      hh01.1.le hdt01.1 hdt01.2 hProj hP2 hP3 hu₀_q hMq0
  set B : ℝ := Kτw * dt ^ 3 + Kρ * (h ^ (2 * q) / dt)
  have hB0 : 0 ≤ B := by positivity
  have hstep : ∀ k < n, hsWeightedNorm s h dt (e (k + 1)) ^ 2 ≤
      (1 + α₂ * dt) * hsWeightedNorm s h dt (e k) ^ 2 + B := fun k hk ↦ by
    have hkT : (k : ℝ) * dt ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hdt0_pos.le).trans hnT
    have hk1T : ((k + 1 : ℕ) : ℝ) * dt ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hdt0_pos.le).trans hnT
    obtain ⟨hk_mem, _, hk_bd⟩ := hboot hh hdt_stab hratio1 hratio2 hProj hP1 hP2 hP3 k hkT
    have hrec := (weighted_step_recurrence hs hsq hν hM0 hwf0 hh01.1 hh01.2 hdt01.1 hdt01.2
      hratio1 hf le_rfl hProj hP1 hP2 hP3 hsol hreg hM_sub
      (mul_nonneg (Nat.cast_nonneg k) hdt0_pos.le) hk1T hk_mem hk_bd
      (by dsimp only [dt_cfl, Mw, CP2] at hdt_cfl_le; exact hdt_cfl_le)).2
    simpa only [α₂, Kτw, Kρ, Mw, Cηw, CP2, e, uh, B] using hrec
  have hgron := discrete_gronwall (E := fun k ↦ hsWeightedNorm s h dt (e k) ^ 2) (sq_nonneg _) hα0
    hdt01.1.le hB0 hnT hstep n le_rfl
  set R : ℝ := dt + h ^ q / dt
  have hR0 : 0 ≤ R := by positivity
  have hdt_sq_le : dt ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ hdt01.1.le (by dsimp [R]; linarith [show 0 ≤ h ^ q / dt by positivity]) 2
  have hq_sq_le : h ^ (2 * q) / dt ^ 2 ≤ R ^ 2 := by
    rw [show h ^ (2 * q) / dt ^ 2 = (h ^ q / dt) ^ 2 by rw [div_pow, ← pow_mul, mul_comm q 2]]
    exact pow_le_pow_left₀ (by positivity) (by dsimp [R]; linarith [hdt0_pos]) 2
  have hnB_eq : (n : ℝ) * B = ((n : ℝ) * dt) * (Kτw * dt ^ 2 + Kρ * (h ^ (2 * q) / dt ^ 2)) := by
    dsimp only [B]; field_simp [hdt01.1.ne']
  have hnB_le : (n : ℝ) * B ≤ (T * Kτw + T * Kρ) * R ^ 2 := by
    rw [hnB_eq]
    calc ((n : ℝ) * dt) * (Kτw * dt ^ 2 + Kρ * (h ^ (2 * q) / dt ^ 2))
        ≤ T * (Kτw * dt ^ 2 + Kρ * (h ^ (2 * q) / dt ^ 2)) :=
          mul_le_mul_of_nonneg_right hnT (by positivity)
      _ ≤ T * (Kτw * R ^ 2 + Kρ * R ^ 2) := by gcongr
      _ = (T * Kτw + T * Kρ) * R ^ 2 := by ring
  have hfin_sq : hsWeightedNorm s h dt (e n) ^ 2 ≤ (Ce2 * R) ^ 2 := by
    calc hsWeightedNorm s h dt (e n) ^ 2
        ≤ Eexp * (hsWeightedNorm s h dt (e 0) ^ 2 + (n : ℝ) * B) := hgron
      _ ≤ Eexp * (K₀ * R ^ 2 + (T * Kτw + T * Kρ) * R ^ 2) := by
          gcongr; exact he0_sq.trans (mul_le_mul_of_nonneg_left hq_sq_le hK₀0)
      _ = Eexp * (K₀ + T * Kτw + T * Kρ) * R ^ 2 := by ring
      _ ≤ Ce2 ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
      _ = (Ce2 * R) ^ 2 := by ring
  have hwt := le_of_sq_le_sq hfin_sq (mul_nonneg hCe2_pos.le hR0)
  exact ⟨hwt, (lpNormT_le_hsWeightedNorm s hh01.1.le hdt01.1 (e n)).trans hwt⟩

/-- Periodic-flux specialization of `weightedHsAndL2Convergence_estimate`. -/
theorem weightedHsAndL2Convergence_estimate_periodic {s q : ℕ} (hs : 2 ≤ s) (hsq : s < q)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {f : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty (s + 1) f)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hsol : IsDiffusiveConservationSolution ν (periodicLift f) T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u)
    {Cs Cq CΔ2 ε : ℝ} (hCs : 0 < Cs) (hCq : 0 < Cq) (hCΔ2 : 0 < CΔ2) (hε : 0 < ε) :
    ∃ (h₀ dt₀ Ce2 : ℝ), h₀ ∈ Set.Ioo 0 1 ∧ dt₀ ∈ Set.Ioo 0 1 ∧ 0 < Ce2 ∧
      ∀ {h dt : ℝ}, h ∈ Set.Ioo 0 h₀ → dt ∈ Set.Ioo 0 dt₀ →
        h ^ (2 * s) / dt ≤ CΔ2 → h ^ (2 * (q - s)) / dt ^ (1 + ε) ≤ CΔ2 →
        ∀ {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)},
          IsHsProjection s Ih → HasOrthogonalSeminorm s Ih →
          HasL2InterpBound s h Cs Ih → HasHsInterpBound s q h Cq Ih →
          ∀ n : ℕ, (n : ℝ) * dt ≤ T →
            hsWeightedNorm s h dt (fun x ↦ u ((n : ℝ) * dt) x -
                semiLagrangianIter Ih ν dt (periodicLift f) u₀ n x) ≤
              Ce2 * (dt + h ^ q / dt) ∧
            lpNormT 2 (fun x ↦ u ((n : ℝ) * dt) x -
                semiLagrangianIter Ih ν dt (periodicLift f) u₀ n x) ≤
              Ce2 * (dt + h ^ q / dt) :=
  weightedHsAndL2Convergence_estimate hs hsq hν hT (memWInftyR_periodicLift hf) hsol hreg hCs hCq
    hCΔ2 hε

/-- Uniform time-partition specialization ($\Delta t = T / N_t$, $0 \le n \le N_t$) of
`weightedHsAndL2Convergence_estimate`. -/
theorem weightedHsAndL2Convergence_estimate_uniform {s q : ℕ} (hs : 2 ≤ s) (hsq : s < q)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : MemWInftyR (s + 1) f)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u)
    {Cs Cq CΔ2 ε : ℝ} (hCs : 0 < Cs) (hCq : 0 < Cq) (hCΔ2 : 0 < CΔ2) (hε : 0 < ε) :
    ∃ (h₀ dt₀ Ce2 : ℝ), h₀ ∈ Set.Ioo 0 1 ∧ dt₀ ∈ Set.Ioo 0 1 ∧ 0 < Ce2 ∧
      ∀ {h : ℝ} {Nt : ℕ}, h ∈ Set.Ioo 0 h₀ → 0 < Nt →
        let dt := T / (Nt : ℝ)
        dt < dt₀ → h ^ (2 * s) / dt ≤ CΔ2 → h ^ (2 * (q - s)) / dt ^ (1 + ε) ≤ CΔ2 →
        ∀ {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)},
          IsHsProjection s Ih → HasOrthogonalSeminorm s Ih →
          HasL2InterpBound s h Cs Ih → HasHsInterpBound s q h Cq Ih →
          ∀ n : ℕ, n ≤ Nt →
            hsWeightedNorm s h dt (fun x ↦ u ((n : ℝ) * dt) x -
                semiLagrangianIter Ih ν dt f u₀ n x) ≤
              Ce2 * (dt + h ^ q / dt) ∧
            lpNormT 2 (fun x ↦ u ((n : ℝ) * dt) x -
                semiLagrangianIter Ih ν dt f u₀ n x) ≤
              Ce2 * (dt + h ^ q / dt) := by
  obtain ⟨h₀, dt₀, Ce2, hh₀, hdt₀, hCe2, hest⟩ :=
    weightedHsAndL2Convergence_estimate hs hsq hν hT hf hsol hreg hCs hCq hCΔ2 hε
  refine ⟨h₀, dt₀, Ce2, hh₀, hdt₀, hCe2, fun {h Nt} hh hNt hdt_lt hratio1 hratio2 {Ih}
      hProj hP1 hP2 hP3 n hn ↦ ?_⟩
  let dt := T / (Nt : ℝ)
  have hNt_pos : (0 : ℝ) < (Nt : ℝ) := Nat.cast_pos.mpr hNt
  have hdt_pos : 0 < dt := div_pos hT hNt_pos
  have hnT : (n : ℝ) * dt ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt_pos.le).trans_eq
      (mul_div_cancel₀ T hNt_pos.ne')
  exact hest hh ⟨hdt_pos, hdt_lt⟩ hratio1 hratio2 hProj hP1 hP2 hP3 n hnT

/-! ### 3. Concrete Periodic Hermite and Spline Convergence Theorems ($q = 2s$) -/

/-- Joint $H^s(\mathbb{T})$, weighted $H^s(\mathbb{T})$, and $L^2(\mathbb{T})$ convergence of the
fully semi-Lagrangian scheme with degree-$(2s - 1)$ periodic Hermite interpolation
`periodicHermiteInterp mesh s` ($q = 2s$, $s \ge 2$). -/
theorem hermite_convergence_estimate {s : ℕ} (hs : 2 ≤ s)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : MemWInftyR (s + 1) f)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s (2 * s) u)
    {CΔ2 ε : ℝ} (hCΔ2 : 0 < CΔ2) (hε : 0 < ε) :
    ∃ (h₀ dt₀ Ce Ce2 : ℝ), h₀ ∈ Set.Ioo 0 1 ∧ dt₀ ∈ Set.Ioo 0 1 ∧ 0 < Ce ∧ 0 < Ce2 ∧
      ∀ {Nx : ℕ} (mesh : PeriodicMesh Nx) {dt : ℝ},
        let h := mesh.meshSize
        let Ih := periodicHermiteInterp mesh s
        h ∈ Set.Ioo 0 h₀ → dt ∈ Set.Ioo 0 dt₀ →
        h ^ (2 * s) / dt ≤ CΔ2 → h ^ (2 * s) / dt ^ (1 + ε) ≤ CΔ2 →
        ∀ n : ℕ, (n : ℝ) * dt ≤ T →
          hsStarNorm s (fun x ↦ u ((n : ℝ) * dt) x -
              semiLagrangianIter Ih ν dt f u₀ n x) ≤
            Ce * (dt + h ^ s / Real.sqrt dt + h ^ (2 * s) / dt) ∧
          hsWeightedNorm s h dt (fun x ↦ u ((n : ℝ) * dt) x -
              semiLagrangianIter Ih ν dt f u₀ n x) ≤
            Ce2 * (dt + h ^ (2 * s) / dt) ∧
          lpNormT 2 (fun x ↦ u ((n : ℝ) * dt) x -
              semiLagrangianIter Ih ν dt f u₀ n x) ≤
            Ce2 * (dt + h ^ (2 * s) / dt) := by
  have hsq : s < 2 * s := by omega
  obtain ⟨h₁, dt₁, Ce, hh₁, hdt₁, hCe, hhs⟩ :=
    hsConvergence_estimate hs hsq hν hT hf hsol hreg zero_lt_one zero_lt_one hCΔ2 hε
  obtain ⟨h₂, dt₂, Ce2, hh₂, hdt₂, hCe2, hl2⟩ :=
    weightedHsAndL2Convergence_estimate hs hsq hν hT hf hsol hreg zero_lt_one zero_lt_one hCΔ2 hε
  refine ⟨min h₁ h₂, min dt₁ dt₂, Ce, Ce2,
    ⟨lt_min hh₁.1 hh₂.1, (min_le_left _ _).trans_lt hh₁.2⟩,
    ⟨lt_min hdt₁.1 hdt₂.1, (min_le_left _ _).trans_lt hdt₁.2⟩, hCe, hCe2,
    fun {Nx} mesh {dt} hh hdt hr1 hr2 n hnT ↦ ?_⟩
  let h := mesh.meshSize
  let Ih := periodicHermiteInterp mesh s
  have hh1 : h ∈ Ioo 0 h₁ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hh2 : h ∈ Ioo 0 h₂ := ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
  have hdt1 : dt ∈ Ioo 0 dt₁ := ⟨hdt.1, hdt.2.trans_le (min_le_left _ _)⟩
  have hdt2 : dt ∈ Ioo 0 dt₂ := ⟨hdt.1, hdt.2.trans_le (min_le_right _ _)⟩
  have hr2' : h ^ (2 * (2 * s - s)) / dt ^ (1 + ε) ≤ CΔ2 := by
    rwa [show 2 * (2 * s - s) = 2 * s by omega]
  have hs1 : 1 ≤ s := by omega
  have hProj := isHsProjection_periodicHermiteInterp mesh hs1
  have hP1 := hasOrthogonalSeminorm_periodicHermiteInterp mesh hs1
  have hP2 := hasL2InterpBound_periodicHermiteInterp mesh hs1
  have hP3 := hasHsInterpBound_periodicHermiteInterp mesh hs1 hsq le_rfl
  have e_hs := hhs hh1 hdt1 hr1 hr2' hProj hP1 hP2 hP3 n hnT
  have e_l2 := hl2 hh2 hdt2 hr1 hr2' hProj hP1 hP2 hP3 n hnT
  exact ⟨by rwa [show 2 * s - s = s by omega] at e_hs, e_l2.1, e_l2.2⟩

/-- Joint $H^s(\mathbb{T})$, weighted $H^s(\mathbb{T})$, and $L^2(\mathbb{T})$ convergence of the
fully semi-Lagrangian scheme with degree-$(2s - 1)$ periodic spline interpolation
`periodicSplineInterp mesh s` ($q = 2s$, $s \ge 2$). -/
theorem spline_convergence_estimate {s : ℕ} (hs : 2 ≤ s)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : MemWInftyR (s + 1) f)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s (2 * s) u)
    {CΔ2 ε : ℝ} (hCΔ2 : 0 < CΔ2) (hε : 0 < ε) :
    ∃ (h₀ dt₀ Ce Ce2 : ℝ), h₀ ∈ Set.Ioo 0 1 ∧ dt₀ ∈ Set.Ioo 0 1 ∧ 0 < Ce ∧ 0 < Ce2 ∧
      ∀ {Nx : ℕ} (mesh : PeriodicMesh Nx) {dt : ℝ},
        let h := mesh.meshSize
        let Ih := periodicSplineInterp mesh s
        h ∈ Set.Ioo 0 h₀ → dt ∈ Set.Ioo 0 dt₀ →
        h ^ (2 * s) / dt ≤ CΔ2 → h ^ (2 * s) / dt ^ (1 + ε) ≤ CΔ2 →
        ∀ n : ℕ, (n : ℝ) * dt ≤ T →
          hsStarNorm s (fun x ↦ u ((n : ℝ) * dt) x -
              semiLagrangianIter Ih ν dt f u₀ n x) ≤
            Ce * (dt + h ^ s / Real.sqrt dt + h ^ (2 * s) / dt) ∧
          hsWeightedNorm s h dt (fun x ↦ u ((n : ℝ) * dt) x -
              semiLagrangianIter Ih ν dt f u₀ n x) ≤
            Ce2 * (dt + h ^ (2 * s) / dt) ∧
          lpNormT 2 (fun x ↦ u ((n : ℝ) * dt) x -
              semiLagrangianIter Ih ν dt f u₀ n x) ≤
            Ce2 * (dt + h ^ (2 * s) / dt) := by
  have hsq : s < 2 * s := by omega
  have hCs : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  obtain ⟨h₁, dt₁, Ce, hh₁, hdt₁, hCe, hhs⟩ :=
    hsConvergence_estimate hs hsq hν hT hf hsol hreg hCs hCs hCΔ2 hε
  obtain ⟨h₂, dt₂, Ce2, hh₂, hdt₂, hCe2, hl2⟩ :=
    weightedHsAndL2Convergence_estimate hs hsq hν hT hf hsol hreg hCs hCs hCΔ2 hε
  refine ⟨min h₁ h₂, min dt₁ dt₂, Ce, Ce2,
    ⟨lt_min hh₁.1 hh₂.1, (min_le_left _ _).trans_lt hh₁.2⟩,
    ⟨lt_min hdt₁.1 hdt₂.1, (min_le_left _ _).trans_lt hdt₁.2⟩, hCe, hCe2,
    fun {Nx} mesh {dt} hh hdt hr1 hr2 n hnT ↦ ?_⟩
  let h := mesh.meshSize
  let Ih := periodicSplineInterp mesh s
  have hh1 : h ∈ Ioo 0 h₁ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hh2 : h ∈ Ioo 0 h₂ := ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
  have hdt1 : dt ∈ Ioo 0 dt₁ := ⟨hdt.1, hdt.2.trans_le (min_le_left _ _)⟩
  have hdt2 : dt ∈ Ioo 0 dt₂ := ⟨hdt.1, hdt.2.trans_le (min_le_right _ _)⟩
  have hr2' : h ^ (2 * (2 * s - s)) / dt ^ (1 + ε) ≤ CΔ2 := by
    rwa [show 2 * (2 * s - s) = 2 * s by omega]
  have hs1 : 1 ≤ s := by omega
  have hProj := isHsProjection_periodicSplineInterp mesh hs1
  have hP1 := hasOrthogonalSeminorm_periodicSplineInterp mesh hs1
  have hP2 := hasL2InterpBound_periodicSplineInterp mesh hs1
  have hP3 := hasHsInterpBound_periodicSplineInterp mesh hs1 hsq le_rfl
  have e_hs := hhs hh1 hdt1 hr1 hr2' hProj hP1 hP2 hP3 n hnT
  have e_l2 := hl2 hh2 hdt2 hr1 hr2' hProj hP1 hP2 hP3 n hnT
  exact ⟨by rwa [show 2 * s - s = s by omega] at e_hs, e_l2.1, e_l2.2⟩

/-! ### 4. Cubic Hermite ($s = 2$) Grid Equations -/

private theorem deriv_periodicLift_diffusiveStep {ν dt : ℝ} {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs 2 v) (y : ℝ) :
    deriv (periodicLift (diffusiveStep ν dt v)) y = (1 / 2 : ℝ) *
      (periodicDeriv v ((y : UnitAddCircle) -
          ((Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)) +
        periodicDeriv v ((y : UnitAddCircle) +
          ((Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle))) := by
  set d := Real.sqrt 2 * Real.sqrt (ν * dt)
  have hcd : ContDiff ℝ 1 (periodicLift v) := by
    simpa using ((memPeriodicHs_succ_iff 1 v).mp hv).1
  have hdiff : Differentiable ℝ (periodicLift v) := hcd.differentiable one_ne_zero
  have h_eq : periodicLift (diffusiveStep ν dt v) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (periodicLift v (t - d) + periodicLift v (t + d)) := by
    ext t; simp [periodicLift_apply, diffusiveStep_apply, d, QuotientAddGroup.mk_sub,
      QuotientAddGroup.mk_add]
  have hd1 : HasDerivAt (fun t : ℝ ↦ periodicLift v (t - d))
      (deriv (periodicLift v) (y - d)) y :=
    ((hdiff (y - d)).hasDerivAt.comp y ((hasDerivAt_id y).sub_const d)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ periodicLift v (t + d))
      (deriv (periodicLift v) (y + d)) y :=
    ((hdiff (y + d)).hasDerivAt.comp y ((hasDerivAt_id y).add_const d)).congr_deriv (by ring)
  have hd_tot : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (periodicLift v (t - d) +
      periodicLift v (t + d))) ((1 / 2 : ℝ) * (deriv (periodicLift v) (y - d) +
      deriv (periodicLift v) (y + d))) y :=
    (hd1.add hd2).const_mul (1 / 2 : ℝ)
  rw [h_eq, hd_tot.deriv, ← periodicDeriv_coe, ← periodicDeriv_coe,
    QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add]

/-- Corrected cubic Hermite ($s = 2$) nodal grid update equations,
relating nodal values $u_m^n = u_h^n(x_m)$ and slopes $v_m^n = \partial_x u_h^n(x_m)$ of
$u_h^n = \mathcal{I}_h^{\mathrm{H}}(\mathcal{S}_{\Delta t}^{\mathrm{A}}
(\mathcal{S}_{\Delta t}^{\mathrm{V}} u_h^{n-1}))$ to the previous-step interpolant $u_h^{n-1}$. -/
theorem cubicHermite_grid_equations {Nx : ℕ} (mesh : PeriodicMesh Nx) {ν dt : ℝ}
    (hν : 0 ≤ ν) (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} (hf : MemWInftyR 2 f) {uPrev : UnitAddCircle → ℝ} (huPrev : MemPeriodicHs 2 uPrev)
    (hdt : dt < advectiveThreshold f (diffusiveStep ν dt uPrev)) (m : Fin Nx) :
    let uCurr := periodicHermiteInterp mesh 2 (advectiveStep dt f (diffusiveStep ν dt uPrev))
    let um := uCurr (mesh.gridPoint m)
    let vm := periodicDeriv uCurr (mesh.gridPoint m)
    let zMinus := mesh.gridPoint m -
      ((f um * dt + Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)
    let zPlus := mesh.gridPoint m -
      ((f um * dt - Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)
    let denom := 1 + (dt / 2) * deriv f um *
      (periodicDeriv uPrev zMinus + periodicDeriv uPrev zPlus)
    um = (1 / 2 : ℝ) * (uPrev zMinus + uPrev zPlus) ∧
      0 < denom ∧
      vm = ((1 / 2 : ℝ) * (periodicDeriv uPrev zMinus + periodicDeriv uPrev zPlus)) / denom ∧
      Real.sqrt (ν * dt) ^ 2 = ν * dt := by
  intro uCurr um vm zMinus zPlus denom
  set g := diffusiveStep ν dt uPrev
  set w := advectiveStep dt f g
  have hg_hs : MemPeriodicHs 2 g := huPrev.diffusiveStep ν dt
  have hw_hs : MemPeriodicHs 2 w := memPeriodicHs_advectiveStep le_rfl hdt0 hf hg_hs hdt
  have hIh := (isPeriodicHermiteInterp_iff mesh 2 (periodicHermiteInterp mesh 2)).mp
    (isPeriodicHermiteInterp_periodicHermiteInterp mesh (by norm_num : 1 ≤ 2))
  have hw_cd : ContDiff ℝ (2 - 1 : ℕ) (periodicLift w) := by
    simpa using ((memPeriodicHs_succ_iff 1 w).mp hw_hs).1
  have hnod := (hIh.2 w hw_cd).2
  have hum_eq : um = w (mesh.gridPoint m) := by
    simpa [uCurr, um, periodicIteratedDeriv_zero] using hnod m 0 (by norm_num)
  have hvm_eq : vm = periodicDeriv w (mesh.gridPoint m) := by
    simpa [uCurr, vm, periodicDeriv_def] using hnod m 1 (by norm_num)
  have hfp := (isAdvectiveFixedPoint_iff dt f g w).mp
    (isAdvectiveFixedPoint_advectiveStep_of_lt le_rfl hdt0 hf hg_hs hdt) (mesh.gridPoint m)
  have hsub_m : ∀ δ : ℝ, approxChar dt (f ∘ w) (mesh.gridPoint m) - (δ : UnitAddCircle) =
      mesh.gridPoint m - ((f um * dt + δ : ℝ) : UnitAddCircle) := fun δ ↦ by
    rw [approxChar_apply, Function.comp_apply, ← hum_eq, QuotientAddGroup.mk_add, sub_sub]
  have hsub_p : ∀ δ : ℝ, approxChar dt (f ∘ w) (mesh.gridPoint m) + (δ : UnitAddCircle) =
      mesh.gridPoint m - ((f um * dt - δ : ℝ) : UnitAddCircle) := fun δ ↦ by
    rw [approxChar_apply, Function.comp_apply, ← hum_eq, QuotientAddGroup.mk_sub,
      sub_sub_eq_add_sub, sub_add_eq_add_sub]
  have hu_eq : um = (1 / 2 : ℝ) * (uPrev zMinus + uPrev zPlus) := by
    rw [hum_eq, hfp]; simp only [g, diffusiveStep_apply, hsub_m, hsub_p]; rfl
  set x := mesh.nodes m.succ
  have hx_coe : (x : UnitAddCircle) = mesh.gridPoint m := (mesh.gridPoint_def m).symm
  have hX_coe : ((approxCharLift dt (f ∘ w) x : ℝ) : UnitAddCircle) =
      approxChar dt (f ∘ w) (mesh.gridPoint m) := by
    rw [coe_approxCharLift, hx_coe]
  have hderiv_g : deriv (periodicLift g) (approxCharLift dt (f ∘ w) x) =
      (1 / 2 : ℝ) * (periodicDeriv uPrev zMinus + periodicDeriv uPrev zPlus) := by
    rw [deriv_periodicLift_diffusiveStep huPrev, hX_coe, hsub_m, hsub_p]
  have hγ_eq : advectiveGamma dt f g x = denom := by
    rw [advectiveGamma_def]; dsimp only
    change 1 + deriv f (periodicLift w x) *
      deriv (periodicLift g) (approxCharLift dt (f ∘ w) x) * dt = denom
    rw [hderiv_g, show periodicLift w x = um by
      rw [periodicLift_apply, hx_coe, ← hum_eq]]
    dsimp only [denom]; ring
  have hγ_pos : 0 < denom := by
    rw [← hγ_eq]
    linarith [(advectiveGamma_bounds le_rfl hdt0 hf hg_hs hdt x).1]
  have hvm_formula : vm =
      ((1 / 2 : ℝ) * (periodicDeriv uPrev zMinus + periodicDeriv uPrev zPlus)) / denom := by
    rw [hvm_eq, ← hx_coe, periodicDeriv_coe,
      (hasDerivAt_periodicLift_advectiveStep le_rfl hdt0 hf hg_hs hdt x).deriv, hderiv_g, hγ_eq]
  exact ⟨hu_eq, hγ_pos, hvm_formula, Real.sq_sqrt (mul_nonneg hν hdt0)⟩

/-! ### 5. Section 4 Viscous Burgers Joint Convergence Rate $O(h^s)$ -/

private theorem exists_nat_threshold_inv_lt (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → (1 : ℝ) / (N : ℝ) < c := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hc
  refine ⟨N₀ + 1, Nat.succ_pos N₀, fun {N} hN ↦ ?_⟩
  have hN0 : (0 : ℝ) < (N₀ + 1 : ℝ) := by positivity
  have hle : ((N₀ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  push_cast at hle
  exact lt_of_le_of_lt (one_div_le_one_div_of_le hN0 hle) hN₀

/-- Joint Section 4 viscous Burgers convergence theorem for `periodicHermiteInterp`: all hypotheses
of Theorems 3.2 and 3.4 hold jointly on `burgersExactSolution`, `burgersFlux 1`, and
`uniformPeriodicMesh Nx`, yielding the $O(h^s)$ rate when $\Delta t = (10 h)^s$ ($s \ge 2$). -/
theorem burgers_hermite_O_hs_convergence {s : ℕ} (hs : 2 ≤ s) :
    ∃ (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℝ), 0 < C ∧ ∀ {Nx : ℕ} (hNx : N₀ ≤ Nx),
      let mesh := uniformPeriodicMesh Nx (Nat.lt_of_lt_of_le hN₀ hNx)
      let h := mesh.meshSize
      let dt := (10 * h) ^ s
      let Ih := periodicHermiteInterp mesh s
      dt ∈ Set.Ioo 0 1 ∧ ∀ n : ℕ, (n : ℝ) * dt ≤ burgersT →
        hsWeightedNorm s h dt (fun x ↦ burgersExactSolution ((n : ℝ) * dt) x -
            semiLagrangianIter Ih burgersNu dt (burgersFlux 1) (burgersExactSolution 0) n x) ≤
          C * h ^ s ∧
        lpNormT 2 (fun x ↦ burgersExactSolution ((n : ℝ) * dt) x -
            semiLagrangianIter Ih burgersNu dt (burgersFlux 1) (burgersExactSolution 0) n x) ≤
          C * h ^ s := by
  have hν : 0 ≤ burgersNu := by rw [burgersNu_def]; positivity
  have hT : 0 < burgersT := by rw [burgersT_def]; norm_num
  have hsol := isDiffusiveConservationSolution_burgersFlux (B := 1) le_rfl
  have hreg := solutionBochnerRegularity_burgers s (2 * s)
  have hf := memWInftyR_burgersFlux 1 (s + 1)
  obtain ⟨h₀, dt₀, _, Ce2, hh₀, hdt₀, _, hCe2, hest⟩ :=
    hermite_convergence_estimate hs hν hT hf hsol hreg zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  have hmin_pos : 0 < min h₀ (min (1 / 10 : ℝ) (dt₀ ^ ((1 : ℝ) / (s : ℝ)) / 10)) :=
    lt_min hh₀.1 (lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos hdt₀.1 _) (by norm_num)))
  obtain ⟨N₀, hN₀_pos, hN₀_lt⟩ := exists_nat_threshold_inv_lt _ hmin_pos
  set C : ℝ := Ce2 * (2 * (10 : ℝ) ^ s)
  have hC_pos : 0 < C := by positivity
  refine ⟨N₀, hN₀_pos, C, hC_pos, fun {Nx} hNx ↦ ?_⟩
  have hNx_pos : 0 < Nx := Nat.lt_of_lt_of_le hN₀_pos hNx
  set mesh := uniformPeriodicMesh Nx hNx_pos
  set h := mesh.meshSize
  set dt := (10 * h) ^ s
  set Ih := periodicHermiteInterp mesh s
  have hh_eq : h = 1 / (Nx : ℝ) := meshSize_uniformPeriodicMesh Nx hNx_pos
  have hh_lt : h < min h₀ (min (1 / 10 : ℝ) (dt₀ ^ ((1 : ℝ) / (s : ℝ)) / 10)) :=
    hh_eq ▸ hN₀_lt hNx
  have hh_pos : 0 < h := mesh.meshSize_pos
  have hh_h₀ : h ∈ Ioo 0 h₀ := ⟨hh_pos, hh_lt.trans_le (min_le_left _ _)⟩
  have hh_10 : h ∈ Ioo 0 (1 / 10 : ℝ) :=
    ⟨hh_pos, hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hh_dt : 10 * h < dt₀ ^ ((1 : ℝ) / (s : ℝ)) := by
    have hlt := hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hdt_lt : dt < dt₀ := by
    have hrpow := Real.rpow_lt_rpow (by positivity) hh_dt hs_pos
    rw [← Real.rpow_mul hdt₀.1.le, one_div_mul_cancel hs_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hrpow
    exact hrpow
  have hburg := burgers_hyp_delta hs (q := 2 * s) rfl hh_10
  have hdt_Ioo : dt ∈ Ioo 0 dt₀ := ⟨hburg.1.1, hdt_lt⟩
  have hr1 : h ^ (2 * s) / dt ≤ 1 :=
    hburg.2.1.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hr2 : h ^ (2 * s) / dt ^ (1 + (1 / 2 : ℝ)) ≤ 1 := by
    simpa [show 2 * (2 * s - s) = 2 * s by omega] using hburg.2.2.1
  have hrate : dt + h ^ (2 * s) / dt ≤ 2 * (10 : ℝ) ^ s * h ^ s :=
    hburg.2.2.2.trans_eq (by rw [mul_pow]; ring)
  refine ⟨hburg.1, fun n hnT ↦ ?_⟩
  have hconv := hest mesh hh_h₀ hdt_Ioo hr1 hr2 n hnT
  have hbd : Ce2 * (dt + h ^ (2 * s) / dt) ≤ C * h ^ s := by
    calc Ce2 * (dt + h ^ (2 * s) / dt) ≤ Ce2 * (2 * (10 : ℝ) ^ s * h ^ s) :=
          mul_le_mul_of_nonneg_left hrate hCe2.le
      _ = C * h ^ s := by dsimp only [C]; ring
  exact ⟨hconv.2.1.trans hbd, hconv.2.2.trans hbd⟩

/-- Joint Section 4 viscous Burgers convergence theorem for `periodicSplineInterp`: all hypotheses
of Theorems 3.2 and 3.4 hold jointly on `burgersExactSolution`, `burgersFlux 1`, and
`uniformPeriodicMesh Nx`, yielding the $O(h^s)$ rate when $\Delta t = (10 h)^s$ ($s \ge 2$). -/
theorem burgers_spline_O_hs_convergence {s : ℕ} (hs : 2 ≤ s) :
    ∃ (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℝ), 0 < C ∧ ∀ {Nx : ℕ} (hNx : N₀ ≤ Nx),
      let mesh := uniformPeriodicMesh Nx (Nat.lt_of_lt_of_le hN₀ hNx)
      let h := mesh.meshSize
      let dt := (10 * h) ^ s
      let Ih := periodicSplineInterp mesh s
      dt ∈ Set.Ioo 0 1 ∧ ∀ n : ℕ, (n : ℝ) * dt ≤ burgersT →
        hsWeightedNorm s h dt (fun x ↦ burgersExactSolution ((n : ℝ) * dt) x -
            semiLagrangianIter Ih burgersNu dt (burgersFlux 1) (burgersExactSolution 0) n x) ≤
          C * h ^ s ∧
        lpNormT 2 (fun x ↦ burgersExactSolution ((n : ℝ) * dt) x -
            semiLagrangianIter Ih burgersNu dt (burgersFlux 1) (burgersExactSolution 0) n x) ≤
          C * h ^ s := by
  have hν : 0 ≤ burgersNu := by rw [burgersNu_def]; positivity
  have hT : 0 < burgersT := by rw [burgersT_def]; norm_num
  have hsol := isDiffusiveConservationSolution_burgersFlux (B := 1) le_rfl
  have hreg := solutionBochnerRegularity_burgers s (2 * s)
  have hf := memWInftyR_burgersFlux 1 (s + 1)
  obtain ⟨h₀, dt₀, _, Ce2, hh₀, hdt₀, _, hCe2, hest⟩ :=
    spline_convergence_estimate hs hν hT hf hsol hreg zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  have hmin_pos : 0 < min h₀ (min (1 / 10 : ℝ) (dt₀ ^ ((1 : ℝ) / (s : ℝ)) / 10)) :=
    lt_min hh₀.1 (lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos hdt₀.1 _) (by norm_num)))
  obtain ⟨N₀, hN₀_pos, hN₀_lt⟩ := exists_nat_threshold_inv_lt _ hmin_pos
  set C : ℝ := Ce2 * (2 * (10 : ℝ) ^ s)
  have hC_pos : 0 < C := by positivity
  refine ⟨N₀, hN₀_pos, C, hC_pos, fun {Nx} hNx ↦ ?_⟩
  have hNx_pos : 0 < Nx := Nat.lt_of_lt_of_le hN₀_pos hNx
  set mesh := uniformPeriodicMesh Nx hNx_pos
  set h := mesh.meshSize
  set dt := (10 * h) ^ s
  set Ih := periodicSplineInterp mesh s
  have hh_eq : h = 1 / (Nx : ℝ) := meshSize_uniformPeriodicMesh Nx hNx_pos
  have hh_lt : h < min h₀ (min (1 / 10 : ℝ) (dt₀ ^ ((1 : ℝ) / (s : ℝ)) / 10)) :=
    hh_eq ▸ hN₀_lt hNx
  have hh_pos : 0 < h := mesh.meshSize_pos
  have hh_h₀ : h ∈ Ioo 0 h₀ := ⟨hh_pos, hh_lt.trans_le (min_le_left _ _)⟩
  have hh_10 : h ∈ Ioo 0 (1 / 10 : ℝ) :=
    ⟨hh_pos, hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hh_dt : 10 * h < dt₀ ^ ((1 : ℝ) / (s : ℝ)) := by
    have hlt := hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hdt_lt : dt < dt₀ := by
    have hrpow := Real.rpow_lt_rpow (by positivity) hh_dt hs_pos
    rw [← Real.rpow_mul hdt₀.1.le, one_div_mul_cancel hs_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hrpow
    exact hrpow
  have hburg := burgers_hyp_delta hs (q := 2 * s) rfl hh_10
  have hdt_Ioo : dt ∈ Ioo 0 dt₀ := ⟨hburg.1.1, hdt_lt⟩
  have hr1 : h ^ (2 * s) / dt ≤ 1 :=
    hburg.2.1.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hr2 : h ^ (2 * s) / dt ^ (1 + (1 / 2 : ℝ)) ≤ 1 := by
    simpa [show 2 * (2 * s - s) = 2 * s by omega] using hburg.2.2.1
  have hrate : dt + h ^ (2 * s) / dt ≤ 2 * (10 : ℝ) ^ s * h ^ s :=
    hburg.2.2.2.trans_eq (by rw [mul_pow]; ring)
  refine ⟨hburg.1, fun n hnT ↦ ?_⟩
  have hconv := hest mesh hh_h₀ hdt_Ioo hr1 hr2 n hnT
  have hbd : Ce2 * (dt + h ^ (2 * s) / dt) ≤ C * h ^ s := by
    calc Ce2 * (dt + h ^ (2 * s) / dt) ≤ Ce2 * (2 * (10 : ℝ) ^ s * h ^ s) :=
          mul_le_mul_of_nonneg_left hrate hCe2.le
      _ = C * h ^ s := by dsimp only [C]; ring
  exact ⟨hconv.2.1.trans hbd, hconv.2.2.trans hbd⟩

end Papers.arxiv_2508_03455
