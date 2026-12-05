/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08157.StabilityHelpers

import Mathlib.Analysis.MeanInequalities
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Wasserstein Stability Estimates for Time-Delayed Leader-Follower Mean-Field Systems

Quantitative Wasserstein stability estimates with `p`-independent constants for the time-delayed
Hegselmann--Krause leader-follower mean-field systems on `EuclideanSpace ℝ (Fin d)`
(arXiv:2508.08157, Section 4.1), built on the scalar Grönwall, leader-distance, kernel-coupling,
and characteristic-flow engine in `Papers.«arxiv-2508.08157».StabilityHelpers`:

1. **Case (i) hybrid ODE--PDE stability (Lemma `\ref{4.3}`)**:
   `caseOneStabilityConst`,
   `caseOne_wasserstein_stability_of_radius`,
   `caseOne_wasserstein_stability`, and
   `caseOne_wasserstein_stability_window` for all `1 ≤ p < ∞` and `p = ∞` with one
   explicit `p`-independent constant.
2. **Case (ii) coupled PDE stability (Lemma `\ref{stab}`)**:
   `caseTwoStabilityConst`,
   `caseTwo_wasserstein_stability_of_radius`,
   `caseTwo_wasserstein_stability`, and
   `caseTwo_wasserstein_stability_window` for all `1 ≤ p ≤ ∞` (including `p = ∞`)
   with one explicit `p`-independent constant.

## Main declarations

* `caseOneStabilityConst`, `caseOneStabilityConst_def`,
  `caseOneStabilityConst_pos`,
  `caseOne_wasserstein_stability_of_radius`,
  `caseOne_wasserstein_stability`,
  `caseOne_wasserstein_stability_window`.
* `caseTwoStabilityConst`, `caseTwoStabilityConst_def`,
  `caseTwoStabilityConst_pos`,
  `caseTwo_wasserstein_stability_of_radius`,
  `caseTwo_wasserstein_stability`,
  `caseTwo_wasserstein_stability_window`.
* Re-exported via `public import Papers.«arxiv-2508.08157».StabilityHelpers`:
  `integral_gronwall_le`, `delayed_integral_gronwall_le`,
  `leaderLpDist`, `leaderLInftyDist`,
  `norm_integral_kernelInteraction_sub_le`.

## Source correspondence

* Section 4.1 (`\subsection{Wasserstein stability estimate}`): Lemma `\ref{4.3}` and Lemma
  `\ref{stab}`.

## Formalization Notes

None in this module (the stability proof uses pointwise Grönwall along the characteristic ODE flow
together with coupling `L^p` norms, bypassing the paper's formal assumption that an optimal Monge
transport map `\mathcal{S}_0` exists for arbitrary probability measures).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Prob (d : ℕ) := ProbabilityMeasure (Vec d)
private abbrev wDist {d : ℕ} (p : ℝ≥0∞) (α β : Prob d) : ℝ :=
  (TauCeti.wassersteinEDist p (α : Measure (Vec d)) (β : Measure (Vec d))).toReal

/-! ### 1. Case (i) Hybrid ODE--PDE Wasserstein Stability (Lemma `\ref{4.3}`) -/

section CaseOneStability

/-- Explicit `p`-independent Wasserstein stability constant for the hybrid mean-field system,
depending only on `K, Lψ, Lφ, Lρ, R, T`. -/
def caseOneStabilityConst (K : ℝ) (Lψ Lφ Lρ : ℝ≥0) (R T : ℝ) : ℝ :=
  let Cψ : ℝ := 2 * R * (Lψ : ℝ) + K
  let Cφ : ℝ := 2 * R * (Lφ : ℝ) + K
  let Cρ : ℝ := 2 * R * (Lρ : ℝ) + K
  let A : ℝ := Cφ + Cρ
  let E₁ : ℝ := Real.exp (Cψ * T) * Real.exp (Real.exp (Cψ * T) * Cψ * T)
  let E₂ : ℝ := Real.exp (A * T) * Real.exp (Real.exp (A * T) * Cφ * T)
  max E₂ (E₁ + E₂ * Cρ * T * E₁)

/-- Definitional unfolding of `caseOneStabilityConst`. -/
theorem caseOneStabilityConst_def (K : ℝ) (Lψ Lφ Lρ : ℝ≥0) (R T : ℝ) :
    caseOneStabilityConst K Lψ Lφ Lρ R T =
      max (Real.exp ((2 * R * (Lφ : ℝ) + K + (2 * R * (Lρ : ℝ) + K)) * T) *
            Real.exp (Real.exp ((2 * R * (Lφ : ℝ) + K + (2 * R * (Lρ : ℝ) + K)) * T) *
              (2 * R * (Lφ : ℝ) + K) * T))
        (Real.exp ((2 * R * (Lψ : ℝ) + K) * T) *
            Real.exp (Real.exp ((2 * R * (Lψ : ℝ) + K) * T) * (2 * R * (Lψ : ℝ) + K) * T) +
          Real.exp ((2 * R * (Lφ : ℝ) + K + (2 * R * (Lρ : ℝ) + K)) * T) *
            Real.exp (Real.exp ((2 * R * (Lφ : ℝ) + K + (2 * R * (Lρ : ℝ) + K)) * T) *
              (2 * R * (Lφ : ℝ) + K) * T) *
            (2 * R * (Lρ : ℝ) + K) * T *
            (Real.exp ((2 * R * (Lψ : ℝ) + K) * T) *
              Real.exp (Real.exp ((2 * R * (Lψ : ℝ) + K) * T) * (2 * R * (Lψ : ℝ) + K) * T))) :=
  rfl

/-- Strict positivity of `caseOneStabilityConst`. -/
theorem caseOneStabilityConst_pos (K : ℝ) (Lψ Lφ Lρ : ℝ≥0) (R T : ℝ) :
    0 < caseOneStabilityConst K Lψ Lφ Lρ R T :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (le_max_left _ _)

private lemma leaderLpDist_stability_on_Icc {d m : ℕ} [NeZero m]
    {ψ : Vec d → Vec d → ℝ} {Lψ : ℝ≥0} (hψ : IsLipWeightKernel ψ Lψ)
    {τ₁ T R b K : ℝ} (hτ₁ : 0 ≤ τ₁) (hb0 : 0 ≤ b) (hbT : b < T) (hR : 0 ≤ R)
    (hK : kernelInfNorm ψ ≤ K) {y₀₁ y₀₂ y₁ y₂ : Fin m → ℝ → Vec d}
    (hy₁ : IsLeaderSolOn ψ τ₁ y₀₁ T y₁) (hy₂ : IsLeaderSolOn ψ τ₁ y₀₂ T y₂)
    (hy₁_ball : ∀ j, ∀ t ∈ Ico (-τ₁) T, ‖y₁ j t‖ ≤ R)
    (hy₂_ball : ∀ j, ∀ t ∈ Ico (-τ₁) T, ‖y₂ j t‖ ≤ R) {p : ℝ} (hp1 : 1 ≤ p) :
    let Cψ : ℝ := 2 * R * (Lψ : ℝ) + K
    ∀ t ∈ Icc (-τ₁) b,
      leaderLpDist p (fun j ↦ y₁ j t) (fun j ↦ y₂ j t) ≤
        Real.exp (Cψ * T) * Real.exp (Real.exp (Cψ * T) * Cψ * T) *
          sSup ((fun s ↦ leaderLpDist p (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) '' Icc (-τ₁) 0) := by
  intro Cψ
  obtain ⟨hy₁_c, hy₁_d, hy₁_eq⟩ := (isLeaderSolOn_iff ..).1 hy₁
  obtain ⟨hy₂_c, hy₂_d, hy₂_eq⟩ := (isLeaderSolOn_iff ..).1 hy₂
  have hCψ_nn : 0 ≤ Cψ := by
    have := kernelInfNorm_nonneg ψ; dsimp only [Cψ]; nlinarith [Lψ.coe_nonneg]
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  let ξ : ℝ → ℝ := fun s ↦ leaderLpDist p (fun j ↦ y₁ j s) (fun j ↦ y₂ j s)
  have hξ_c : ContinuousOn ξ (Icc (-τ₁) b) :=
    (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
      (((hy₁_c j).mono (Icc_subset_Ico_right hbT)).sub
        ((hy₂_c j).mono (Icc_subset_Ico_right hbT))).norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
    ).rpow_const fun _ _ ↦ Or.inr (inv_nonneg.2 hp0.le)
  have hB_c : ContinuousOn (fun s ↦ Cψ * ξ (s - τ₁)) (Icc 0 b) :=
    continuousOn_const.mul (hξ_c.comp (continuous_id.sub continuous_const).continuousOn
      fun s (hs : s ∈ Icc 0 b) ↦ ⟨by change -τ₁ ≤ s - τ₁; linarith [hs.1],
        by change s - τ₁ ≤ b; linarith [hs.2]⟩)
  have hpt (j : Fin m) (t : ℝ) (ht : t ∈ Icc 0 b) :
      ‖y₁ j t - y₂ j t‖ ≤ Real.exp (Cψ * b) * ‖y₁ j 0 - y₂ j 0‖ +
        Real.exp (Cψ * b) * ∫ s in (0 : ℝ)..t, Cψ * ξ (s - τ₁) := by
    let u : ℝ → ℝ := fun s ↦ ‖y₁ j s - y₂ j s‖
    have hu_c : ContinuousOn u (Icc 0 b) :=
      (((hy₁_c j).mono fun s (hs : s ∈ Icc 0 b) ↦ ⟨by linarith [hs.1], hs.2.trans_lt hbT⟩).sub
        ((hy₂_c j).mono fun s (hs : s ∈ Icc 0 b) ↦ ⟨by linarith [hs.1], hs.2.trans_lt hbT⟩)).norm
    have hu_ineq : ∀ r ∈ Icc 0 b, u r ≤ ‖y₁ j 0 - y₂ j 0‖ +
        ∫ s in (0 : ℝ)..r, (Cψ * u s + Cψ * ξ (s - τ₁)) := fun r hr ↦ by
      have hrhs (yk : Fin m → ℝ → Vec d) (hyk : ∀ l, ContinuousOn (yk l) (Ico (-τ₁) T)) :
          ContinuousOn (fun s ↦ particleLeaderRHS ψ τ₁ yk j s) (Icc 0 r) := by
        rw [show (fun s ↦ particleLeaderRHS ψ τ₁ yk j s) = fun s ↦
            ((m : ℝ)⁻¹) • ∑ l : Fin m, ψ (yk j s) (yk l (s - τ₁)) • (yk l (s - τ₁) - yk j s) from
          funext fun s ↦ particleLeaderRHS_apply ..]
        refine ContinuousOn.const_smul
          (continuousOn_finsetSum (Finset.univ : Finset (Fin m)) fun l _ ↦ ?_) ((m : ℝ)⁻¹)
        have h1 : ContinuousOn (yk j) (Icc 0 r) :=
          (hyk j).mono fun s (hs : s ∈ Icc 0 r) ↦
            ⟨by linarith [hs.1], hs.2.trans_lt (hr.2.trans_lt hbT)⟩
        have h2 : ContinuousOn (fun s ↦ yk l (s - τ₁)) (Icc 0 r) :=
          (hyk l).comp (continuous_id.sub continuous_const).continuousOn
            fun s (hs : s ∈ Icc 0 r) ↦ ⟨by change -τ₁ ≤ s - τ₁; linarith [hs.1],
              by change s - τ₁ < T; linarith [hs.2, hr.2, hbT]⟩
        exact (hψ.isWeightKernel.continuous.comp_continuousOn (h1.prodMk h2)).smul (h2.sub h1)
      have hi₁ : IntervalIntegrable (fun s ↦ particleLeaderRHS ψ τ₁ y₁ j s) volume 0 r :=
        ((hrhs y₁ hy₁_c).mono (by rw [uIcc_of_le hr.1])).intervalIntegrable
      have hi₂ : IntervalIntegrable (fun s ↦ particleLeaderRHS ψ τ₁ y₂ j s) volume 0 r :=
        ((hrhs y₂ hy₂_c).mono (by rw [uIcc_of_le hr.1])).intervalIntegrable
      have hftc₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
        ((hy₁_c j).mono fun s (hs : s ∈ Icc 0 r) ↦
          ⟨by linarith [hs.1], hs.2.trans_lt (hr.2.trans_lt hbT)⟩)
        (fun s hs ↦ (hy₁_d j s ⟨hs.1.le, hs.2.trans (hr.2.trans_lt hbT)⟩).hasDerivAt
          (Ici_mem_nhds hs.1)) hi₁
      have hftc₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
        ((hy₂_c j).mono fun s (hs : s ∈ Icc 0 r) ↦
          ⟨by linarith [hs.1], hs.2.trans_lt (hr.2.trans_lt hbT)⟩)
        (fun s hs ↦ (hy₂_d j s ⟨hs.1.le, hs.2.trans (hr.2.trans_lt hbT)⟩).hasDerivAt
          (Ici_mem_nhds hs.1)) hi₂
      have hsub : y₁ j r - y₂ j r = (y₁ j 0 - y₂ j 0) +
          ∫ s in (0 : ℝ)..r, (particleLeaderRHS ψ τ₁ y₁ j s - particleLeaderRHS ψ τ₁ y₂ j s) := by
        rw [intervalIntegral.integral_sub hi₁ hi₂, hftc₁, hftc₂]; abel
      exact (show u r = _ by dsimp only [u]; rw [hsub]).trans_le <| (norm_add_le _ _).trans <|
        add_le_add le_rfl <| (intervalIntegral.norm_integral_le_integral_norm hr.1).trans <|
        intervalIntegral.integral_mono_on hr.1 (hi₁.sub hi₂).norm
          (((continuousOn_const.mul hu_c).add hB_c).mono
            (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable
          fun s hs ↦ by
            have hlip := norm_particleLeaderRHS_sub_le (y₂ := y₂) hψ
              (hy₁_ball j s ⟨by linarith [hs.1], hs.2.trans_lt (hr.2.trans_lt hbT)⟩)
              (fun l ↦ hy₁_ball l (s - τ₁) ⟨by linarith [hs.1], by linarith [hs.2, hr.2, hbT]⟩)
            have havg : (m : ℝ)⁻¹ * ∑ l : Fin m, ‖y₁ l (s - τ₁) - y₂ l (s - τ₁)‖ ≤ ξ (s - τ₁) := by
              simpa [leaderLpDist_def, ξ] using
                leaderLpDist_one_le_leaderLpDist hp1 (fun l ↦ y₁ l (s - τ₁)) (fun l ↦ y₂ l (s - τ₁))
            have hCψ_ge : 2 * R * (Lψ : ℝ) + kernelInfNorm ψ ≤ Cψ := by dsimp only [Cψ]; linarith
            exact (hlip.trans <| (mul_le_mul_of_nonneg_left (add_le_add le_rfl havg)
              (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hR) Lψ.coe_nonneg)
                (kernelInfNorm_nonneg ψ))).trans <|
              mul_le_mul_of_nonneg_right hCψ_ge
                (add_nonneg (norm_nonneg _) (leaderLpDist_nonneg _ _ _))).trans_eq
              (by change Cψ * (u s + ξ (s - τ₁)) = Cψ * u s + Cψ * ξ (s - τ₁); ring)
    have hG := integral_gronwall_le hCψ_nn hb0 hu_c hB_c hu_ineq t ht
    have hint : ∫ s in (0 : ℝ)..t, Real.exp (Cψ * (t - s)) * (Cψ * ξ (s - τ₁)) ≤
        Real.exp (Cψ * b) * ∫ s in (0 : ℝ)..t, Cψ * ξ (s - τ₁) := by
      rw [← intervalIntegral.integral_const_mul]
      have hLi : IntervalIntegrable (fun s ↦ Real.exp (Cψ * (t - s)) * (Cψ * ξ (s - τ₁)))
          volume 0 t :=
        (((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hB_c).mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hRi : IntervalIntegrable (fun s ↦ Real.exp (Cψ * b) * (Cψ * ξ (s - τ₁))) volume 0 t :=
        ((hB_c.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
          (μ := volume)).const_mul _
      exact intervalIntegral.integral_mono_on ht.1 hLi hRi fun s hs ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) hCψ_nn))
          (mul_nonneg hCψ_nn (leaderLpDist_nonneg _ _ _))
    exact hG.trans <| (add_le_add (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hCψ_nn)) (norm_nonneg _)) hint).trans_eq
      (by ring)
  let H : ℝ := sSup ((fun s ↦ leaderLpDist p (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) '' Icc (-τ₁) 0)
  have hH_nn : 0 ≤ H := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ leaderLpDist_nonneg _ _ _
  have hξ_hist : ∀ s ∈ Icc (-τ₁) 0, ξ s ≤ H := fun s hs ↦ by
    have hbdd : BddAbove ((fun r ↦ leaderLpDist p (fun j ↦ y₀₁ j r) (fun j ↦ y₀₂ j r)) ''
        Icc (-τ₁) 0) := by
      refine ⟨2 * R, ?_⟩; rintro _ ⟨r, hr, rfl⟩
      refine (leaderLpDist_le_leaderLInftyDist hp0 _ _).trans <| Real.sSup_le ?_ (by positivity)
      rintro _ ⟨j, rfl⟩
      have h1 : ‖y₀₁ j r‖ ≤ R := by
        rw [← hy₁_eq j r hr]; exact hy₁_ball j r ⟨hr.1, hr.2.trans_lt (hb0.trans_lt hbT)⟩
      have h2 : ‖y₀₂ j r‖ ≤ R := by
        rw [← hy₂_eq j r hr]; exact hy₂_ball j r ⟨hr.1, hr.2.trans_lt (hb0.trans_lt hbT)⟩
      linarith [norm_sub_le (y₀₁ j r) (y₀₂ j r)]
    have heq : ξ s = leaderLpDist p (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s) := by
      simp only [ξ, leaderLpDist_def]; congr 3; ext j; rw [hy₁_eq j s hs, hy₂_eq j s hs]
    rw [heq]; exact le_csSup hbdd ⟨s, hs, rfl⟩
  have hflow : ∀ t ∈ Icc 0 b, ξ t ≤ Real.exp (Cψ * b) * ξ 0 +
      Real.exp (Cψ * b) * ∫ s in (0 : ℝ)..t, (Cψ * ξ (s - τ₁) + 0) := fun t ht ↦ by
    simp only [add_zero]
    let D : ℝ := Real.exp (Cψ * b) * ∫ s in (0 : ℝ)..t, Cψ * ξ (s - τ₁)
    have hD_nn : 0 ≤ D := mul_nonneg (Real.exp_pos _).le <|
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ mul_nonneg hCψ_nn (leaderLpDist_nonneg _ _ _)
    have hsum_le : (∑ j : Fin m, ‖y₁ j t - y₂ j t‖ ^ p) ^ (1 / p) ≤
        Real.exp (Cψ * b) * (∑ j : Fin m, ‖y₁ j 0 - y₂ j 0‖ ^ p) ^ (1 / p) +
          (m : ℝ) ^ (1 / p) * D := by
      have hm1 := (Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hpt j t ht) hp0.le)
        (by positivity)).trans (Real.Lp_add_le_of_nonneg (s := Finset.univ)
          (f := fun j : Fin m ↦ Real.exp (Cψ * b) * ‖y₁ j 0 - y₂ j 0‖) (g := fun _ : Fin m ↦ D) hp1
          (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (fun _ _ ↦ hD_nn))
      refine hm1.trans_eq (congrArg₂ (· + ·) ?_ ?_)
      · simp_rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Finset.mul_sum]
        rw [Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos _).le _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          Real.mul_rpow hm.le (Real.rpow_nonneg hD_nn _), ← Real.rpow_mul hD_nn,
          mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hsc := mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (inv_nonneg.2 hm.le) p⁻¹)
    rw [mul_add, one_div, ← Real.mul_rpow (inv_nonneg.2 hm.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), ← leaderLpDist_def,
      mul_left_comm, ← Real.mul_rpow (inv_nonneg.2 hm.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), ← leaderLpDist_def,
      ← mul_assoc, Real.inv_rpow hm.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hm _).ne', one_mul]
      at hsc
    exact hsc
  have hcl :=
    delayed_flow_gronwall_close hCψ_nn hCψ_nn le_rfl hH_nn hτ₁ hb0 hbT.le hξ_c hξ_hist hflow
  intro t ht
  rcases le_or_gt t 0 with hle | hgt
  · have hE1 : 1 ≤ Real.exp (Cψ * T) * Real.exp (Real.exp (Cψ * T) * Cψ * T) := by
      have h1 : 1 ≤ Real.exp (Cψ * T) := Real.one_le_exp (mul_nonneg hCψ_nn (hb0.trans hbT.le))
      have h2 : 1 ≤ Real.exp (Real.exp (Cψ * T) * Cψ * T) := Real.one_le_exp
        (mul_nonneg (mul_nonneg (Real.exp_pos (Cψ * T)).le hCψ_nn) (hb0.trans hbT.le))
      nlinarith
    exact (hξ_hist t ⟨ht.1, hle⟩).trans (le_mul_of_one_le_left hH_nn hE1)
  · simpa only [mul_zero, add_zero] using hcl t ⟨hgt.le, ht.2⟩

private lemma wDist_one_empirical_le {d m : ℕ} [NeZero m] (u v : Fin m → Vec d) :
    wDist 1 (TauCeti.Probability.empiricalMeasureOfFintype u)
      (TauCeti.Probability.empiricalMeasureOfFintype v) ≤ leaderLpDist 1 u v := by
  classical
  let _ : MeasurableSpace (Fin m) := ⊤
  have : MeasurableSingletonClass (Fin m) := ⟨fun _ ↦ trivial⟩
  let ρ : Measure (Fin m) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))
  let π : Measure (Vec d × Vec d) := ρ.map fun j ↦ (u j, v j)
  have hπ : TauCeti.IsCoupling π (TauCeti.Probability.empiricalMeasureOfFintype u : Measure _)
      (TauCeti.Probability.empiricalMeasureOfFintype v : Measure _) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_countable _),
          TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]; rfl,
     by rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_countable _),
          TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]; rfl⟩
  have hle : TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype u : Measure (Vec d))
      (TauCeti.Probability.empiricalMeasureOfFintype v : Measure (Vec d)) ≤
      ∫⁻ j : Fin m, ‖edist (u j) (v j)‖ₑ ∂ρ := by
    refine (TauCeti.wassersteinEDist_le hπ 1).trans_eq ?_
    rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
      (measurable_of_countable _).aemeasurable,
      eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable _).aestronglyMeasurable]
    rfl
  have hlint : ∫⁻ j : Fin m, ‖edist (u j) (v j)‖ₑ ∂ρ =
      ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖u j - v j‖) := by
    rw [show ∫⁻ j : Fin m, ‖edist (u j) (v j)‖ₑ ∂ρ =
        ∫⁻ j : Fin m, ENNReal.ofReal ‖u j - v j‖ ∂ρ from
      lintegral_congr fun j ↦ by rw [eNorm_eq_self, edist_dist, dist_eq_norm],
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (ae_of_all _ fun _ ↦ norm_nonneg _)]
    congr 1
    have havg := TauCeti.Probability.integral_empiricalMeasureOfFintype (x := id)
      (f := fun j : Fin m ↦ ‖u j - v j‖) (measurable_of_countable _).stronglyMeasurable
    have hmap : (TauCeti.Probability.empiricalMeasureOfFintype (id : Fin m → Fin m) :
        Measure (Fin m)) = ρ := by
      rw [TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn, Measure.map_id]
    rw [hmap, Fintype.card_fin] at havg
    simpa [smul_eq_mul] using havg
  rw [hlint] at hle
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))] at hr
  rw [leaderLpDist_def]
  simpa only [inv_one, Real.rpow_one] using hr

private lemma caseOne_stability_finite_of_radius {d m : ℕ} [NeZero m]
    {ψ φ ρ : Vec d → Vec d → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T R : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T) (hR : 0 ≤ R)
    {y₀₁ y₀₂ y₁ y₂ : Fin m → ℝ → Vec d} {g₁ g₂ ν₁ ν₂ : ℝ → Prob d}
    (hg₁ : ContinuousOn g₁ (Icc (-τ₂) 0)) (hg₂ : ContinuousOn g₂ (Icc (-τ₂) 0))
    (hsol₁ : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀₁ g₁ T y₁ ν₁)
    (hsol₂ : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀₂ g₂ T y₂ ν₂)
    (hν₁_b : ∀ t ∈ Ico (-τ₂) T, (ν₁ t : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (hν₂_b : ∀ t ∈ Ico (-τ₂) T, (ν₂ t : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (hy₁_b : ∀ j, ∀ t ∈ Ico (-τ₁) T, ‖y₁ j t‖ ≤ R)
    (hy₂_b : ∀ j, ∀ t ∈ Ico (-τ₁) T, ‖y₂ j t‖ ≤ R) {p : ℝ} (hp1 : 1 ≤ p) :
    ∀ t ∈ Ico 0 T, wDist (ENNReal.ofReal p) (ν₁ t) (ν₂ t) +
        leaderLpDist p (fun j ↦ y₁ j t) (fun j ↦ y₂ j t) ≤
        caseOneStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T *
          sSup ((fun s ↦ wDist (ENNReal.ofReal p) (g₁ s) (g₂ s)) '' Icc (-τ₂) 0) +
        caseOneStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T *
          sSup ((fun s ↦ leaderLpDist p (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) '' Icc (-τ₁) 0) := by
  obtain ⟨hy₁, hν₁_sol, hν₁_eq⟩ := (isCaseOneSol_iff ..).1 hsol₁
  obtain ⟨hy₂, hν₂_sol, hν₂_eq⟩ := (isCaseOneSol_iff ..).1 hsol₂
  let K : ℝ := kernelBound ψ φ ρ
  let Cψ : ℝ := 2 * R * (Lψ : ℝ) + K; let Cφ : ℝ := 2 * R * (Lφ : ℝ) + K
  let Cρ : ℝ := 2 * R * (Lρ : ℝ) + K
  let E₁ : ℝ := Real.exp (Cψ * T) * Real.exp (Real.exp (Cψ * T) * Cψ * T)
  let E₂ : ℝ := Real.exp ((Cφ + Cρ) * T) * Real.exp (Real.exp ((Cφ + Cρ) * T) * Cφ * T)
  have hKψ : kernelInfNorm ψ ≤ K := le_max_left _ _
  have hKφ : kernelInfNorm φ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKρ : kernelInfNorm ρ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  have hpE1 : 1 ≤ pE := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  intro t₀ ht₀
  let b : ℝ := max ((t₀ + T) / 2) (T / 2)
  have hb_mem : b ∈ Ioo 0 T :=
    ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith [ht₀.2]) (by linarith)⟩
  have ht₀_Icc : t₀ ∈ Icc 0 b := ⟨ht₀.1, le_trans (by linarith [ht₀.2]) (le_max_left _ _)⟩
  have hlead := leaderLpDist_stability_on_Icc hψ hτ₁ hb_mem.1.le hb_mem.2 hR hKψ
    hy₁ hy₂ hy₁_b hy₂_b hp1
  let Hν : ℝ := sSup ((fun s ↦ wDist pE (g₁ s) (g₂ s)) '' Icc (-τ₂) 0)
  let Hy : ℝ := sSup ((fun s ↦ leaderLpDist p (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) '' Icc (-τ₁) 0)
  have hHν_nn : 0 ≤ Hν := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg
  have hHy_nn : 0 ≤ Hy := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ leaderLpDist_nonneg _ _ _
  have hv_eq (y : Fin m → ℝ → Vec d) (ν : ℝ → Prob d) (s : ℝ) (x : Vec d) :
      caseTwoFollowerVel φ ρ τ₁ τ₂
          (fun r ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ y j r : Measure _))
          (fun r ↦ (ν r : Measure _)) s x =
        caseOneVel φ ρ τ₁ τ₂ y (fun r ↦ (ν r : Measure _)) s x := by
    have hsm : StronglyMeasurable fun z : Vec d ↦ ρ x z • (z - x) :=
      ((hρ.isWeightKernel.continuous.comp (continuous_const.prodMk continuous_id)).smul
        (continuous_id.sub continuous_const)).stronglyMeasurable
    rw [caseTwoFollowerVel_apply, caseOneVel_apply,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, Fintype.card_fin]
  have hθ_bd := follower_pde_stability_step hφ hρ hτ₁ hτ₂ hb_mem hR hKφ hKρ
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hHy_nn) hg₁ hg₂ hν₁_sol hν₂_sol
    hν₁_eq hν₂_eq
    (continuousOn_empiricalMeasureOfFintype fun j ↦ (hy₁.1 j).mono (Icc_subset_Ico_right hb_mem.2))
    (continuousOn_empiricalMeasureOfFintype fun j ↦ (hy₂.1 j).mono (Icc_subset_Ico_right hb_mem.2))
    (fun s hs ↦ empiricalMeasureOfFintype_compl_closedBall_eq_zero fun j ↦ hy₁_b j s hs)
    (fun s hs ↦ empiricalMeasureOfFintype_compl_closedBall_eq_zero fun j ↦ hy₂_b j s hs)
    hν₁_b hν₂_b (fun s _ x _ ↦ hv_eq y₁ ν₁ s x) (fun s _ x _ ↦ hv_eq y₂ ν₂ s x)
    (fun s hs ↦ (wDist_one_empirical_le (fun j ↦ y₁ j (s - τ₁)) (fun j ↦ y₂ j (s - τ₁))).trans <|
      (leaderLpDist_one_le_leaderLpDist hp1 _ _).trans <|
      hlead (s - τ₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    hpE1 ENNReal.ofReal_ne_top t₀ ht₀_Icc
  calc
    wDist pE (ν₁ t₀) (ν₂ t₀) + leaderLpDist p (fun j ↦ y₁ j t₀) (fun j ↦ y₂ j t₀)
        ≤ (E₂ * Hν + E₂ * T * (Cρ * (E₁ * Hy))) + E₁ * Hy :=
          add_le_add hθ_bd (hlead t₀ ⟨by linarith [ht₀.1], ht₀_Icc.2⟩)
    _ = E₂ * Hν + (E₁ + E₂ * Cρ * T * E₁) * Hy := by ring
    _ ≤ caseOneStabilityConst K Lψ Lφ Lρ R T * Hν + caseOneStabilityConst K Lψ Lφ Lρ R T * Hy :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hHν_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hHy_nn)

/-- Quantitative `W_p` (`1 ≤ p < ∞`) and `W_∞` stability on `[0, T)` for any two hybrid mean-field
solutions uniformly supported in `closedBall 0 R`, with the single `p`-independent constant
`caseOneStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T`. -/
theorem caseOne_wasserstein_stability_of_radius {d m : ℕ} [NeZero m]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T R : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T) (hR : 0 ≤ R)
    {y₀₁ y₀₂ y₁ y₂ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {g₁ g₂ ν₁ ν₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hg₁ : ContinuousOn g₁ (Icc (-τ₂) 0)) (hg₂ : ContinuousOn g₂ (Icc (-τ₂) 0))
    (hsol₁ : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀₁ g₁ T y₁ ν₁)
    (hsol₂ : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀₂ g₂ T y₂ ν₂)
    (hν₁_ball : ∀ t ∈ Ico (-τ₂) T,
      (ν₁ t : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hν₂_ball : ∀ t ∈ Ico (-τ₂) T,
      (ν₂ t : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hy₁_ball : ∀ j, ∀ t ∈ Ico (-τ₁) T, ‖y₁ j t‖ ≤ R)
    (hy₂_ball : ∀ j, ∀ t ∈ Ico (-τ₁) T, ‖y₂ j t‖ ≤ R) :
    let C : ℝ := caseOneStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T
    (∀ (p : ℝ), 1 ≤ p → ∀ t ∈ Ico 0 T,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (ν₁ t : Measure (EuclideanSpace ℝ (Fin d)))
          (ν₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal +
        leaderLpDist p (fun j ↦ y₁ j t) (fun j ↦ y₂ j t) ≤
        C * sSup ((fun s ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (g₁ s : Measure (EuclideanSpace ℝ (Fin d)))
            (g₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-τ₂) 0) +
        C * sSup ((fun s ↦ leaderLpDist p (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) '' Icc (-τ₁) 0)) ∧
    (∀ t ∈ Ico 0 T,
      (TauCeti.wassersteinEDist ∞ (ν₁ t : Measure (EuclideanSpace ℝ (Fin d)))
          (ν₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal +
        leaderLInftyDist (fun j ↦ y₁ j t) (fun j ↦ y₂ j t) ≤
        C * sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞
            (g₁ s : Measure (EuclideanSpace ℝ (Fin d)))
            (g₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-τ₂) 0) +
        C * sSup ((fun s ↦ leaderLInftyDist (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) ''
          Icc (-τ₁) 0)) := by
  dsimp only
  have hC_nn : 0 ≤ caseOneStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T :=
    (caseOneStabilityConst_pos ..).le
  have hfin := fun (p : ℝ) (hp1 : 1 ≤ p) ↦ caseOne_stability_finite_of_radius hψ hφ hρ hτ₁ hτ₂ hT hR
    hg₁ hg₂ hsol₁ hsol₂ hν₁_ball hν₂_ball hy₁_ball hy₂_ball hp1
  refine ⟨hfin, fun t ht ↦ ?_⟩
  have hg₁_b : ∀ s ∈ Icc (-τ₂) 0, (g₁ s : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 := fun s hs ↦ by
    rw [← hsol₁.2.2 s hs]; exact hν₁_ball s ⟨hs.1, hs.2.trans_lt hT⟩
  have hg₂_b : ∀ s ∈ Icc (-τ₂) 0, (g₂ s : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 := fun s hs ↦ by
    rw [← hsol₂.2.2 s hs]; exact hν₂_ball s ⟨hs.1, hs.2.trans_lt hT⟩
  refine le_of_tendsto ((tendsto_wDist_atTop (hν₁_ball t ⟨by linarith [ht.1], ht.2⟩)
      (hν₂_ball t ⟨by linarith [ht.1], ht.2⟩)).add
    ((tendsto_leaderLpDist_atTop _ _).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with p hp
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hstep := hfin (p : ℝ) hpR t ht
  rw [ENNReal.ofReal_coe_nnreal] at hstep
  have hbdd : BddAbove ((fun s ↦ leaderLInftyDist (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) ''
      Icc (-τ₁) 0) := by
    refine ⟨2 * R, ?_⟩; rintro _ ⟨s, hs, rfl⟩
    refine Real.sSup_le ?_ (by positivity); rintro _ ⟨j, rfl⟩
    have h1 : ‖y₀₁ j s‖ ≤ R := by
      rw [← hsol₁.1.2.2 j s hs]; exact hy₁_ball j s ⟨hs.1, hs.2.trans_lt hT⟩
    have h2 : ‖y₀₂ j s‖ ≤ R := by
      rw [← hsol₂.1.2.2 j s hs]; exact hy₂_ball j s ⟨hs.1, hs.2.trans_lt hT⟩
    linarith [norm_sub_le (y₀₁ j s) (y₀₂ j s)]
  have hSy : sSup ((fun s ↦ leaderLpDist (p : ℝ) (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) ''
      Icc (-τ₁) 0) ≤
      sSup ((fun s ↦ leaderLInftyDist (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) '' Icc (-τ₁) 0) := by
    refine csSup_le ((nonempty_Icc.2 (neg_nonpos.2 hτ₁)).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (leaderLpDist_le_leaderLInftyDist (zero_lt_one.trans_le hpR) _ _).trans
      (le_csSup hbdd ⟨s, hs, rfl⟩)
  exact hstep.trans (add_le_add
    (mul_le_mul_of_nonneg_left (sup_wDist_mono le_top hg₁_b hg₂_b) hC_nn)
    (mul_le_mul_of_nonneg_left hSy hC_nn))

/-- Existential `p`-independent `W_p` and `W_∞` stability on `[0, T)` for uniformly compactly
supported hybrid mean-field solutions. -/
theorem caseOne_wasserstein_stability {d m : ℕ} [NeZero m]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    {y₀₁ y₀₂ y₁ y₂ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {g₁ g₂ ν₁ ν₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hg₁ : ContinuousOn g₁ (Icc (-τ₂) 0)) (hg₂ : ContinuousOn g₂ (Icc (-τ₂) 0))
    (hsol₁ : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀₁ g₁ T y₁ ν₁)
    (hsol₂ : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀₂ g₂ T y₂ ν₂)
    (hν₁_supp : IsUniformCompactSupport ν₁ (Ico (-τ₂) T))
    (hν₂_supp : IsUniformCompactSupport ν₂ (Ico (-τ₂) T)) :
    ∃ C > 0,
      (∀ (p : ℝ), 1 ≤ p → ∀ t ∈ Ico 0 T,
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (ν₁ t : Measure (EuclideanSpace ℝ (Fin d)))
            (ν₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal +
          leaderLpDist p (fun j ↦ y₁ j t) (fun j ↦ y₂ j t) ≤
          C * sSup ((fun s ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
              (g₁ s : Measure (EuclideanSpace ℝ (Fin d)))
              (g₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-τ₂) 0) +
          C * sSup ((fun s ↦ leaderLpDist p (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) ''
            Icc (-τ₁) 0)) ∧
      (∀ t ∈ Ico 0 T,
        (TauCeti.wassersteinEDist ∞ (ν₁ t : Measure (EuclideanSpace ℝ (Fin d)))
            (ν₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal +
          leaderLInftyDist (fun j ↦ y₁ j t) (fun j ↦ y₂ j t) ≤
          C * sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞
              (g₁ s : Measure (EuclideanSpace ℝ (Fin d)))
              (g₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-τ₂) 0) +
          C * sSup ((fun s ↦ leaderLInftyDist (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) ''
            Icc (-τ₁) 0)) := by
  obtain ⟨R₁, hR₁, hν₁R⟩ := hν₁_supp; obtain ⟨R₂, _, hν₂R⟩ := hν₂_supp
  have hy₀₁_c : ∀ j, ContinuousOn (y₀₁ j) (Icc (-τ₁) 0) := fun j ↦
    ((hsol₁.1.1 j).mono (Icc_subset_Ico_right hT)).congr fun s hs ↦ (hsol₁.1.2.2 j s hs).symm
  have hy₀₂_c : ∀ j, ContinuousOn (y₀₂ j) (Icc (-τ₁) 0) := fun j ↦
    ((hsol₂.1.1 j).mono (Icc_subset_Ico_right hT)).congr fun s hs ↦ (hsol₂.1.2.2 j s hs).symm
  let R : ℝ := max (max R₁ R₂) (max (leaderInitRadius τ₁ y₀₁) (leaderInitRadius τ₁ y₀₂))
  refine ⟨caseOneStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T, caseOneStabilityConst_pos ..,
    caseOne_wasserstein_stability_of_radius hψ hφ hρ hτ₁ hτ₂ hT
      (le_max_of_le_left (le_max_of_le_left hR₁)) hg₁ hg₂ hsol₁ hsol₂
      (fun t ht ↦ measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall
        ((le_max_left R₁ R₂).trans (le_max_left _ _)))) (hν₁R t ht))
      (fun t ht ↦ measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall
        ((le_max_right R₁ R₂).trans (le_max_left _ _)))) (hν₂R t ht))
      (fun j t ht ↦ (norm_le_leaderInitRadius_of_isLeaderSolOn hψ.isWeightKernel hτ₁ hy₀₁_c
        hsol₁.1 j t ht).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (fun j t ht ↦ (norm_le_leaderInitRadius_of_isLeaderSolOn hψ.isWeightKernel hτ₁ hy₀₂_c
        hsol₂.1 j t ht).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- Common-window `[-max τ₁ τ₂, 0]` `W_p` and `W_∞` stability on `[0, T)` for hybrid mean-field
solutions. -/
theorem caseOne_wasserstein_stability_window {d m : ℕ} [NeZero m]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    {y₀₁ y₀₂ y₁ y₂ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {g₁ g₂ ν₁ ν₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hy₀₁ : ∀ j, ContinuousOn (y₀₁ j) (Icc (-max τ₁ τ₂) 0))
    (hy₀₂ : ∀ j, ContinuousOn (y₀₂ j) (Icc (-max τ₁ τ₂) 0))
    (hg₁ : IsNarrowBoundedContOn g₁ (Icc (-max τ₁ τ₂) 0))
    (hg₂ : IsNarrowBoundedContOn g₂ (Icc (-max τ₁ τ₂) 0))
    (hsol₁ : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀₁ g₁ T y₁ ν₁)
    (hsol₂ : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀₂ g₂ T y₂ ν₂)
    (hν₁_supp : IsUniformCompactSupport ν₁ (Ico (-τ₂) T))
    (hν₂_supp : IsUniformCompactSupport ν₂ (Ico (-τ₂) T)) :
    ∃ C > 0,
      (∀ (p : ℝ), 1 ≤ p → ∀ t ∈ Ico 0 T,
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (ν₁ t : Measure (EuclideanSpace ℝ (Fin d)))
            (ν₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal +
          leaderLpDist p (fun j ↦ y₁ j t) (fun j ↦ y₂ j t) ≤
          C * sSup ((fun s ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
              (g₁ s : Measure (EuclideanSpace ℝ (Fin d)))
              (g₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-max τ₁ τ₂) 0) +
          C * sSup ((fun s ↦ leaderLpDist p (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) ''
            Icc (-max τ₁ τ₂) 0)) ∧
      (∀ t ∈ Ico 0 T,
        (TauCeti.wassersteinEDist ∞ (ν₁ t : Measure (EuclideanSpace ℝ (Fin d)))
            (ν₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal +
          leaderLInftyDist (fun j ↦ y₁ j t) (fun j ↦ y₂ j t) ≤
          C * sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞
              (g₁ s : Measure (EuclideanSpace ℝ (Fin d)))
              (g₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-max τ₁ τ₂) 0) +
          C * sSup ((fun s ↦ leaderLInftyDist (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) ''
            Icc (-max τ₁ τ₂) 0)) := by
  have hsub₁ : Icc (-τ₁) 0 ⊆ Icc (-max τ₁ τ₂) 0 :=
    Icc_subset_Icc_left (neg_le_neg (le_max_left _ _))
  have hsub₂ : Icc (-τ₂) 0 ⊆ Icc (-max τ₁ τ₂) 0 :=
    Icc_subset_Icc_left (neg_le_neg (le_max_right _ _))
  obtain ⟨C, hC, hfin, htop⟩ := caseOne_wasserstein_stability hψ hφ hρ hτ₁ hτ₂ hT
    (hg₁.1.mono hsub₂) (hg₂.1.mono hsub₂) hsol₁ hsol₂ hν₁_supp hν₂_supp
  obtain ⟨_, _, hg₁R⟩ := hg₁.2; obtain ⟨_, _, hg₂R⟩ := hg₂.2
  have hy_bdd : BddAbove ((fun s ↦ leaderLInftyDist (fun j ↦ y₀₁ j s) (fun j ↦ y₀₂ j s)) ''
      Icc (-max τ₁ τ₂) 0) :=
    ⟨finWindowRadius y₀₁ (Icc (-max τ₁ τ₂) 0) + finWindowRadius y₀₂ (Icc (-max τ₁ τ₂) 0),
      fun _ ⟨s, hs, hr⟩ ↦ hr ▸ Real.sSup_le (fun _ ⟨j, hj⟩ ↦ hj ▸ (norm_sub_le _ _).trans
        (add_le_add (norm_le_finWindowRadius hy₀₁ hs) (norm_le_finWindowRadius hy₀₂ hs)))
        (add_nonneg (finWindowRadius_nonneg _ _) (finWindowRadius_nonneg _ _))⟩
  refine ⟨C, hC, fun p hp1 t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine (hfin p hp1 t ht).trans (add_le_add
      (mul_le_mul_of_nonneg_left (csSup_le_csSup (bddAbove_wDist_image hg₁R hg₂R _)
        ((nonempty_Icc.2 (neg_nonpos.2 hτ₂)).image _) (image_mono hsub₂)) hC.le)
      (mul_le_mul_of_nonneg_left (csSup_le_csSup ?_
        ((nonempty_Icc.2 (neg_nonpos.2 hτ₁)).image _) (image_mono hsub₁)) hC.le))
    obtain ⟨B, hB⟩ := hy_bdd
    exact ⟨B, fun _ ⟨s, hs, hr⟩ ↦ hr ▸ (leaderLpDist_le_leaderLInftyDist
      (zero_lt_one.trans_le hp1) _ _).trans (hB ⟨s, hs, rfl⟩)⟩
  · exact (htop t ht).trans (add_le_add
      (mul_le_mul_of_nonneg_left (csSup_le_csSup (bddAbove_wDist_image hg₁R hg₂R ∞)
        ((nonempty_Icc.2 (neg_nonpos.2 hτ₂)).image _) (image_mono hsub₂)) hC.le)
      (mul_le_mul_of_nonneg_left (csSup_le_csSup hy_bdd
        ((nonempty_Icc.2 (neg_nonpos.2 hτ₁)).image _) (image_mono hsub₁)) hC.le))

end CaseOneStability

/-! ### 2. Case (ii) Coupled PDE Wasserstein Stability (Lemma `\ref{stab}`) -/

section CaseTwoStability

/-- Explicit `p`-independent Wasserstein stability constant for the macroscopic mean-field system,
depending only on `K, Lψ, Lφ, Lρ, R, T`. -/
def caseTwoStabilityConst (K : ℝ) (Lψ Lφ Lρ : ℝ≥0) (R T : ℝ) : ℝ :=
  caseOneStabilityConst K Lψ Lφ Lρ R T

/-- Definitional unfolding of `caseTwoStabilityConst`. -/
theorem caseTwoStabilityConst_def (K : ℝ) (Lψ Lφ Lρ : ℝ≥0) (R T : ℝ) :
    caseTwoStabilityConst K Lψ Lφ Lρ R T = caseOneStabilityConst K Lψ Lφ Lρ R T := rfl

/-- Strict positivity of `caseTwoStabilityConst`. -/
theorem caseTwoStabilityConst_pos (K : ℝ) (Lψ Lφ Lρ : ℝ≥0) (R T : ℝ) :
    0 < caseTwoStabilityConst K Lψ Lφ Lρ R T := caseOneStabilityConst_pos K Lψ Lφ Lρ R T

private lemma caseTwo_stability_finite_of_radius {d : ℕ}
    {ψ φ ρ : Vec d → Vec d → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T R : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T) (hR : 0 ≤ R)
    {f₁ f₂ g₁ g₂ μ₁ μ₂ ν₁ ν₂ : ℝ → Prob d}
    (hf₁ : ContinuousOn f₁ (Icc (-τ₁) 0)) (hf₂ : ContinuousOn f₂ (Icc (-τ₁) 0))
    (hg₁ : ContinuousOn g₁ (Icc (-τ₂) 0)) (hg₂ : ContinuousOn g₂ (Icc (-τ₂) 0))
    (hsol₁ : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f₁ g₁ T μ₁ ν₁)
    (hsol₂ : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f₂ g₂ T μ₂ ν₂)
    (hμ₁_b : ∀ t ∈ Ico (-τ₁) T, (μ₁ t : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (hμ₂_b : ∀ t ∈ Ico (-τ₁) T, (μ₂ t : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (hν₁_b : ∀ t ∈ Ico (-τ₂) T, (ν₁ t : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (hν₂_b : ∀ t ∈ Ico (-τ₂) T, (ν₂ t : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    ∀ t ∈ Ico 0 T, wDist p (μ₁ t) (μ₂ t) + wDist p (ν₁ t) (ν₂ t) ≤
      caseTwoStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T *
        sSup ((fun s ↦ wDist p (f₁ s) (f₂ s)) '' Icc (-τ₁) 0) +
      caseTwoStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T *
        sSup ((fun s ↦ wDist p (g₁ s) (g₂ s)) '' Icc (-τ₂) 0) := by
  obtain ⟨hμ₁_sol, hν₁_sol, hμ₁_eq, hν₁_eq⟩ := (isCaseTwoSol_iff ..).1 hsol₁
  obtain ⟨hμ₂_sol, hν₂_sol, hμ₂_eq, hν₂_eq⟩ := (isCaseTwoSol_iff ..).1 hsol₂
  let K : ℝ := kernelBound ψ φ ρ
  let Cψ : ℝ := 2 * R * (Lψ : ℝ) + K; let Cφ : ℝ := 2 * R * (Lφ : ℝ) + K
  let Cρ : ℝ := 2 * R * (Lρ : ℝ) + K
  let E₁ : ℝ := Real.exp (Cψ * T) * Real.exp (Real.exp (Cψ * T) * Cψ * T)
  let E₂ : ℝ := Real.exp ((Cφ + Cρ) * T) * Real.exp (Real.exp ((Cφ + Cρ) * T) * Cφ * T)
  have hK_nn : 0 ≤ K := kernelBound_nonneg ψ φ ρ
  have hCψ_nn : 0 ≤ Cψ := by dsimp only [Cψ]; positivity
  have hKψ : kernelInfNorm ψ ≤ K := le_max_left _ _
  have hKφ : kernelInfNorm φ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKρ : kernelInfNorm ρ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  intro t₀ ht₀
  let b : ℝ := max ((t₀ + T) / 2) (T / 2)
  have hb_mem : b ∈ Ioo 0 T :=
    ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith [ht₀.2]) (by linarith)⟩
  have hb0 : 0 ≤ b := hb_mem.1.le
  have ht₀_Icc : t₀ ∈ Icc 0 b := ⟨ht₀.1, le_trans (by linarith [ht₀.2]) (le_max_left _ _)⟩
  have hμ₁_c := continuousOn_union_Icc (neg_nonpos.2 hτ₁) hb0
    (hf₁.congr fun s hs ↦ hμ₁_eq s hs) (hμ₁_sol.1.mono (Icc_subset_Ico_right hb_mem.2))
  have hμ₂_c := continuousOn_union_Icc (neg_nonpos.2 hτ₁) hb0
    (hf₂.congr fun s hs ↦ hμ₂_eq s hs) (hμ₂_sol.1.mono (Icc_subset_Ico_right hb_mem.2))
  let Hf : ℝ := sSup ((fun s ↦ wDist p (f₁ s) (f₂ s)) '' Icc (-τ₁) 0)
  let Hg : ℝ := sSup ((fun s ↦ wDist p (g₁ s) (g₂ s)) '' Icc (-τ₂) 0)
  have hHf_nn : 0 ≤ Hf := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg
  have hHg_nn : 0 ≤ Hg := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg
  have hpc : Continuous fun s ↦ (projIcc 0 b hb0 s : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  let mkU : (ℝ → Prob d) → ℝ → Vec d → Vec d := fun μ s x ↦
    ∫ z, ψ (radialRetract R x) z • (z - radialRetract R x) ∂
      (μ ((projIcc 0 b hb0 s : ℝ) - τ₁) : Measure _)
  have hUp (μ : ℝ → Prob d) (hμc : ContinuousOn μ (Icc (-τ₁) b))
      (hμb : ∀ s ∈ Ico (-τ₁) T, (μ s : Measure (Vec d)) (closedBall 0 R)ᶜ = 0) :
      Continuous (uncurry (mkU μ)) ∧ (∀ s, LipschitzWith ⟨Cψ, hCψ_nn⟩ (mkU μ s)) ∧
      (∀ s x, ‖mkU μ s x‖ ≤ 2 * R * kernelInfNorm ψ) ∧
      (∀ s ∈ Ioo 0 b, ∀ x ∈ closedBall 0 R,
        mkU μ s x = caseTwoLeaderVel ψ τ₁ (fun r ↦ (μ r : Measure _)) s x) := by
    have hμdc := hμc.comp_continuous (hpc.sub continuous_const) fun s ↦
      ⟨by change -τ₁ ≤ (projIcc 0 b hb0 s : ℝ) - τ₁; linarith [(projIcc 0 b hb0 s).2.1],
       by change (projIcc 0 b hb0 s : ℝ) - τ₁ ≤ b; linarith [(projIcc 0 b hb0 s).2.2]⟩
    have hμdb (s : ℝ) :
        (μ ((projIcc 0 b hb0 s : ℝ) - τ₁) : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 :=
      hμb ((projIcc 0 b hb0 s : ℝ) - τ₁) ⟨by linarith [(projIcc 0 b hb0 s).2.1],
        by linarith [(projIcc 0 b hb0 s).2.2, hb_mem.2]⟩
    exact ⟨continuous_kernelInt_retract hψ hR hμdc hμdb,
      fun s ↦ (lipschitzWith_kernelInt_retract hψ hR (hμdb s)).weaken
        (Subtype.mk_le_mk.2 (by dsimp only [Cψ]; linarith)),
      fun s x ↦ norm_kernelInt_retract_le hψ.isWeightKernel hR (hμdb s) x,
      fun s hs x hx ↦ by
        dsimp only [mkU]
        rw [caseTwoLeaderVel_apply, congrArg Subtype.val (projIcc_of_mem hb0 ⟨hs.1.le, hs.2.le⟩),
          radialRetract_eq_self (mem_closedBall_zero_iff.1 hx)]⟩
  obtain ⟨hu₁_c, hu₁_l, hu₁_b, hu₁_e⟩ := hUp μ₁ hμ₁_c hμ₁_b
  obtain ⟨hu₂_c, hu₂_l, hu₂_b, hu₂_e⟩ := hUp μ₂ hμ₂_c hμ₂_b
  have hξ_step := pde_stability_step hτ₁ hb_mem hR hCψ_nn hCψ_nn le_rfl hf₁ hf₂ hμ₁_sol hμ₂_sol
    hμ₁_eq hμ₂_eq hμ₁_b hμ₂_b hu₁_c hu₁_l hu₁_b hu₁_e hu₂_c hu₂_l hu₂_b hu₂_e hp1 hp_top
    (fun s hs x y ↦ by
      have hret : ‖radialRetract R x - radialRetract R y‖ ≤ ‖x - y‖ := by
        simpa [dist_eq_norm] using (lipschitzWith_one_radialRetract (E := Vec d) hR).dist_le_mul x y
      have h1 := hμ₁_b (s - τ₁) ⟨by linarith [hs.1], by linarith [hs.2, hb_mem.2]⟩
      have h2 := hμ₂_b (s - τ₁) ⟨by linarith [hs.1], by linarith [hs.2, hb_mem.2]⟩
      dsimp only [mkU]; rw [congrArg Subtype.val (projIcc_of_mem hb0 hs)]
      exact ((norm_integral_kernelInteraction_sub_le hψ (norm_radialRetract_le hR x)
        (z₂ := radialRetract R y) h1 h2).trans <|
        mul_le_mul (by dsimp only [Cψ]; linarith) (add_le_add hret (wDist_le_of_mono hp1 h1 h2))
          (add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg) hCψ_nn).trans_eq (by ring))
  have hξ_bd : ∀ t ∈ Icc (-τ₁) b, wDist p (μ₁ t) (μ₂ t) ≤ E₁ * Hf := fun t ht ↦ by
    rcases le_or_gt t 0 with hle | hgt
    · have hE1 : 1 ≤ E₁ := by
        have h1 : 1 ≤ Real.exp (Cψ * T) := Real.one_le_exp (mul_nonneg hCψ_nn hT.le)
        have h2 : 1 ≤ Real.exp (Real.exp (Cψ * T) * Cψ * T) :=
          Real.one_le_exp (mul_nonneg (mul_nonneg (Real.exp_pos (Cψ * T)).le hCψ_nn) hT.le)
        dsimp only [E₁]; nlinarith
      have hhist : wDist p (μ₁ t) (μ₂ t) ≤ Hf := by
        have h1 : ∀ s ∈ Icc (-τ₁) 0, (f₁ s : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 := fun s hs ↦ by
          rw [← hμ₁_eq s hs]; exact hμ₁_b s ⟨hs.1, hs.2.trans_lt hT⟩
        have h2 : ∀ s ∈ Icc (-τ₁) 0, (f₂ s : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 := fun s hs ↦ by
          rw [← hμ₂_eq s hs]; exact hμ₂_b s ⟨hs.1, hs.2.trans_lt hT⟩
        rw [hμ₁_eq t ⟨ht.1, hle⟩, hμ₂_eq t ⟨ht.1, hle⟩]
        exact le_csSup (bddAbove_wDist_image h1 h2 p) ⟨t, ⟨ht.1, hle⟩, rfl⟩
      exact hhist.trans (le_mul_of_one_le_left hHf_nn hE1)
    · simpa only [mul_zero, add_zero] using hξ_step t ⟨hgt.le, ht.2⟩
  have hθ_bd := follower_pde_stability_step hφ hρ hτ₁ hτ₂ hb_mem hR hKφ hKρ
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hHf_nn) hg₁ hg₂ hν₁_sol hν₂_sol
    hν₁_eq hν₂_eq hμ₁_c hμ₂_c hμ₁_b hμ₂_b hν₁_b hν₂_b (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun s hs ↦ (wDist_le_of_mono hp1
        (hμ₁_b (s - τ₁) ⟨by linarith [hs.1], by linarith [hs.2, hb_mem.2]⟩)
        (hμ₂_b (s - τ₁) ⟨by linarith [hs.1], by linarith [hs.2, hb_mem.2]⟩)).trans
      (hξ_bd (s - τ₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    hp1 hp_top t₀ ht₀_Icc
  calc
    wDist p (μ₁ t₀) (μ₂ t₀) + wDist p (ν₁ t₀) (ν₂ t₀)
        ≤ E₁ * Hf + (E₂ * Hg + E₂ * T * (Cρ * (E₁ * Hf))) :=
          add_le_add (hξ_bd t₀ ⟨by linarith [ht₀.1], ht₀_Icc.2⟩) hθ_bd
    _ = (E₁ + E₂ * Cρ * T * E₁) * Hf + E₂ * Hg := by ring
    _ ≤ caseTwoStabilityConst K Lψ Lφ Lρ R T * Hf + caseTwoStabilityConst K Lψ Lφ Lρ R T * Hg := by
        rw [caseTwoStabilityConst_def]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hHf_nn)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hHg_nn)

/-- Quantitative `W_p` (`1 ≤ p ≤ ∞`) stability on `[0, T)` for any two macroscopic mean-field
solutions uniformly supported in `closedBall 0 R`, with the single `p`-independent constant
`caseTwoStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T`. -/
theorem caseTwo_wasserstein_stability_of_radius {d : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T R : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T) (hR : 0 ≤ R)
    {f₁ f₂ g₁ g₂ μ₁ μ₂ ν₁ ν₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hf₁ : ContinuousOn f₁ (Icc (-τ₁) 0)) (hf₂ : ContinuousOn f₂ (Icc (-τ₁) 0))
    (hg₁ : ContinuousOn g₁ (Icc (-τ₂) 0)) (hg₂ : ContinuousOn g₂ (Icc (-τ₂) 0))
    (hsol₁ : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f₁ g₁ T μ₁ ν₁)
    (hsol₂ : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f₂ g₂ T μ₂ ν₂)
    (hμ₁_ball : ∀ t ∈ Ico (-τ₁) T,
      (μ₁ t : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hμ₂_ball : ∀ t ∈ Ico (-τ₁) T,
      (μ₂ t : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hν₁_ball : ∀ t ∈ Ico (-τ₂) T,
      (ν₁ t : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hν₂_ball : ∀ t ∈ Ico (-τ₂) T,
      (ν₂ t : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    ∀ t ∈ Ico 0 T,
      (TauCeti.wassersteinEDist p (μ₁ t : Measure (EuclideanSpace ℝ (Fin d)))
          (μ₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal +
        (TauCeti.wassersteinEDist p (ν₁ t : Measure (EuclideanSpace ℝ (Fin d)))
          (ν₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤
        caseTwoStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T *
          sSup ((fun s ↦ (TauCeti.wassersteinEDist p
            (f₁ s : Measure (EuclideanSpace ℝ (Fin d)))
            (f₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-τ₁) 0) +
        caseTwoStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T *
          sSup ((fun s ↦ (TauCeti.wassersteinEDist p
            (g₁ s : Measure (EuclideanSpace ℝ (Fin d)))
            (g₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-τ₂) 0) := by
  by_cases hp_top : p = ∞
  · subst hp_top; intro t ht
    have hC_nn : 0 ≤ caseTwoStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T :=
      (caseTwoStabilityConst_pos ..).le
    have hf₁_b : ∀ s ∈ Icc (-τ₁) 0, (f₁ s : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 := fun s hs ↦ by
      rw [← hsol₁.2.2.1 s hs]; exact hμ₁_ball s ⟨hs.1, hs.2.trans_lt hT⟩
    have hf₂_b : ∀ s ∈ Icc (-τ₁) 0, (f₂ s : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 := fun s hs ↦ by
      rw [← hsol₂.2.2.1 s hs]; exact hμ₂_ball s ⟨hs.1, hs.2.trans_lt hT⟩
    have hg₁_b : ∀ s ∈ Icc (-τ₂) 0, (g₁ s : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 := fun s hs ↦ by
      rw [← hsol₁.2.2.2 s hs]; exact hν₁_ball s ⟨hs.1, hs.2.trans_lt hT⟩
    have hg₂_b : ∀ s ∈ Icc (-τ₂) 0, (g₂ s : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 := fun s hs ↦ by
      rw [← hsol₂.2.2.2 s hs]; exact hν₂_ball s ⟨hs.1, hs.2.trans_lt hT⟩
    refine le_of_tendsto ((tendsto_wDist_atTop (hμ₁_ball t ⟨by linarith [ht.1], ht.2⟩)
        (hμ₂_ball t ⟨by linarith [ht.1], ht.2⟩)).add
      (tendsto_wDist_atTop (hν₁_ball t ⟨by linarith [ht.1], ht.2⟩)
        (hν₂_ball t ⟨by linarith [ht.1], ht.2⟩))) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with q hq
    exact (caseTwo_stability_finite_of_radius hψ hφ hρ hτ₁ hτ₂ hT hR hf₁ hf₂ hg₁ hg₂ hsol₁ hsol₂
      hμ₁_ball hμ₂_ball hν₁_ball hν₂_ball (by exact_mod_cast hq) ENNReal.coe_ne_top t ht).trans
      (add_le_add (mul_le_mul_of_nonneg_left (sup_wDist_mono le_top hf₁_b hf₂_b) hC_nn)
        (mul_le_mul_of_nonneg_left (sup_wDist_mono le_top hg₁_b hg₂_b) hC_nn))
  · exact caseTwo_stability_finite_of_radius hψ hφ hρ hτ₁ hτ₂ hT hR hf₁ hf₂ hg₁ hg₂ hsol₁ hsol₂
      hμ₁_ball hμ₂_ball hν₁_ball hν₂_ball hp1 hp_top

/-- Existential `p`-independent `W_p` (`1 ≤ p ≤ ∞`) stability on `[0, T)` for uniformly compactly
supported macroscopic mean-field solutions. -/
theorem caseTwo_wasserstein_stability {d : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    {f₁ f₂ g₁ g₂ μ₁ μ₂ ν₁ ν₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hf₁ : ContinuousOn f₁ (Icc (-τ₁) 0)) (hf₂ : ContinuousOn f₂ (Icc (-τ₁) 0))
    (hg₁ : ContinuousOn g₁ (Icc (-τ₂) 0)) (hg₂ : ContinuousOn g₂ (Icc (-τ₂) 0))
    (hsol₁ : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f₁ g₁ T μ₁ ν₁)
    (hsol₂ : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f₂ g₂ T μ₂ ν₂)
    (hμ₁_supp : IsUniformCompactSupport μ₁ (Ico (-τ₁) T))
    (hμ₂_supp : IsUniformCompactSupport μ₂ (Ico (-τ₁) T))
    (hν₁_supp : IsUniformCompactSupport ν₁ (Ico (-τ₂) T))
    (hν₂_supp : IsUniformCompactSupport ν₂ (Ico (-τ₂) T)) :
    ∃ C > 0, ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ t ∈ Ico 0 T,
      (TauCeti.wassersteinEDist p (μ₁ t : Measure (EuclideanSpace ℝ (Fin d)))
          (μ₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal +
        (TauCeti.wassersteinEDist p (ν₁ t : Measure (EuclideanSpace ℝ (Fin d)))
          (ν₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤
        C * sSup ((fun s ↦ (TauCeti.wassersteinEDist p
            (f₁ s : Measure (EuclideanSpace ℝ (Fin d)))
            (f₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-τ₁) 0) +
        C * sSup ((fun s ↦ (TauCeti.wassersteinEDist p
            (g₁ s : Measure (EuclideanSpace ℝ (Fin d)))
            (g₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-τ₂) 0) := by
  obtain ⟨R₁, hR₁, hμ₁R⟩ := hμ₁_supp; obtain ⟨R₂, _, hμ₂R⟩ := hμ₂_supp
  obtain ⟨R₃, _, hν₁R⟩ := hν₁_supp; obtain ⟨R₄, _, hν₂R⟩ := hν₂_supp
  let R : ℝ := max (max R₁ R₂) (max R₃ R₄)
  refine ⟨caseTwoStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R T, caseTwoStabilityConst_pos ..,
    fun p hp1 ↦ caseTwo_wasserstein_stability_of_radius hψ hφ hρ hτ₁ hτ₂ hT
      (le_max_of_le_left (le_max_of_le_left hR₁)) hf₁ hf₂ hg₁ hg₂ hsol₁ hsol₂
      (fun t ht ↦ measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall
        ((le_max_left R₁ R₂).trans (le_max_left _ _)))) (hμ₁R t ht))
      (fun t ht ↦ measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall
        ((le_max_right R₁ R₂).trans (le_max_left _ _)))) (hμ₂R t ht))
      (fun t ht ↦ measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall
        ((le_max_left R₃ R₄).trans (le_max_right _ _)))) (hν₁R t ht))
      (fun t ht ↦ measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall
        ((le_max_right R₃ R₄).trans (le_max_right _ _)))) (hν₂R t ht)) hp1⟩

/-- Common-window `[-max τ₁ τ₂, 0]` `W_p` (`1 ≤ p ≤ ∞`) stability on `[0, T)` for macroscopic
mean-field solutions. -/
theorem caseTwo_wasserstein_stability_window {d : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    {f₁ f₂ g₁ g₂ μ₁ μ₂ ν₁ ν₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hf₁ : IsNarrowBoundedContOn f₁ (Icc (-max τ₁ τ₂) 0))
    (hf₂ : IsNarrowBoundedContOn f₂ (Icc (-max τ₁ τ₂) 0))
    (hg₁ : IsNarrowBoundedContOn g₁ (Icc (-max τ₁ τ₂) 0))
    (hg₂ : IsNarrowBoundedContOn g₂ (Icc (-max τ₁ τ₂) 0))
    (hsol₁ : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f₁ g₁ T μ₁ ν₁)
    (hsol₂ : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f₂ g₂ T μ₂ ν₂)
    (hμ₁_supp : IsUniformCompactSupport μ₁ (Ico (-τ₁) T))
    (hμ₂_supp : IsUniformCompactSupport μ₂ (Ico (-τ₁) T))
    (hν₁_supp : IsUniformCompactSupport ν₁ (Ico (-τ₂) T))
    (hν₂_supp : IsUniformCompactSupport ν₂ (Ico (-τ₂) T)) :
    ∃ C > 0, ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ t ∈ Ico 0 T,
      (TauCeti.wassersteinEDist p (μ₁ t : Measure (EuclideanSpace ℝ (Fin d)))
          (μ₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal +
        (TauCeti.wassersteinEDist p (ν₁ t : Measure (EuclideanSpace ℝ (Fin d)))
          (ν₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤
        C * sSup ((fun s ↦ (TauCeti.wassersteinEDist p
            (f₁ s : Measure (EuclideanSpace ℝ (Fin d)))
            (f₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-max τ₁ τ₂) 0) +
        C * sSup ((fun s ↦ (TauCeti.wassersteinEDist p
            (g₁ s : Measure (EuclideanSpace ℝ (Fin d)))
            (g₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-max τ₁ τ₂) 0) := by
  have hsub₁ : Icc (-τ₁) 0 ⊆ Icc (-max τ₁ τ₂) 0 :=
    Icc_subset_Icc_left (neg_le_neg (le_max_left _ _))
  have hsub₂ : Icc (-τ₂) 0 ⊆ Icc (-max τ₁ τ₂) 0 :=
    Icc_subset_Icc_left (neg_le_neg (le_max_right _ _))
  obtain ⟨C, hC, hstab⟩ := caseTwo_wasserstein_stability hψ hφ hρ hτ₁ hτ₂ hT
    (hf₁.1.mono hsub₁) (hf₂.1.mono hsub₁) (hg₁.1.mono hsub₂) (hg₂.1.mono hsub₂)
    hsol₁ hsol₂ hμ₁_supp hμ₂_supp hν₁_supp hν₂_supp
  obtain ⟨_, _, hf₁R⟩ := hf₁.2; obtain ⟨_, _, hf₂R⟩ := hf₂.2
  obtain ⟨_, _, hg₁R⟩ := hg₁.2; obtain ⟨_, _, hg₂R⟩ := hg₂.2
  exact ⟨C, hC, fun p hp1 t ht ↦ (hstab p hp1 t ht).trans (add_le_add
    (mul_le_mul_of_nonneg_left (csSup_le_csSup (bddAbove_wDist_image hf₁R hf₂R p)
      ((nonempty_Icc.2 (neg_nonpos.2 hτ₁)).image _) (image_mono hsub₁)) hC.le)
    (mul_le_mul_of_nonneg_left (csSup_le_csSup (bddAbove_wDist_image hg₁R hg₂R p)
      ((nonempty_Icc.2 (neg_nonpos.2 hτ₂)).image _) (image_mono hsub₂)) hC.le))⟩

end CaseTwoStability

end Papers.arxiv_2508_08157
