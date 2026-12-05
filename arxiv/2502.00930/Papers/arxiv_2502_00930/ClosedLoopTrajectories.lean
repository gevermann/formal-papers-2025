/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstic, Paulo Tabuada, "Event-Triggered Newton-Based Extremum Seeking
   Control", arXiv:2502.00930, https://arxiv.org/abs/2502.00930v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00930.TheoremMain

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Constructive Parameter and Closed-Loop Trajectory Witnesses

Constructs explicit parameter configurations and non-equilibrium global `[0, ∞)` closed-loop
trajectories in `namespace Papers.arxiv_2502_00930` jointly satisfying all hypotheses of the
stability theorems in `TheoremMain.lean`:

- **Section 1**: `exists_omega_for_theorem1_continuousNewtonES` and
  `exists_sigma_nu_omega_for_theorem1_setNewtonES` — parameter witnesses on `benchmarkExtremumMap`
  (`Q^* = 7`, `θ^* = 5`, `H^* = -0.15`).
- **Section 2**: `exists_trajectory_for_theorem1_averaged_setNewtonES` and
  `exists_benchmark_trajectory_for_theorem1_averaged_setNewtonES` — exact piecewise-affine
  geometric-decay closed-loop trajectories `(gHatAv, θtildeAv, gammaTildeAv, uAv, tBar)` with
  non-equilibrium initial data jointly satisfying `IsAveragedSETNewtonESSchedule` and all
  hypotheses of `theorem1_averaged_setNewtonES`.
- **Section 3**: `exists_trajectory_for_theorem1_continuousNewtonES` and
  `exists_benchmark_trajectory_for_theorem1_continuousNewtonES` — global forward ODE existence via
  `ODE.exists_globalForwardODESol_or_compact_exit` and `continuousNewtonES_ball_invariant_on_Icc`
  producing non-equilibrium closed-loop trajectories `(θhat, gamma)` satisfying
  `IsContinuousNewtonESSolOn` and all hypotheses of `theorem1_continuousNewtonES` (full hybrid
  sampled-data trajectory existence for `theorem1_setNewtonES_practicalClosedLoop` is proved in
  `PracticalClosedLoopExistence.lean`).
-/

public section

open Filter Metric Set
open scoped Real Topology

namespace Papers.arxiv_2502_00930

/-! ### 1. Parameter Non-Vacuity Witnesses on Benchmark Plant and Controller -/

/-- Parameter non-vacuity witness for `theorem1_continuousNewtonES` on `benchmarkExtremumMap`
(`Q^* = 7`, `θ^* = 5`, `H^* = -0.15`) and `benchmarkNewtonController` (`K = 18`, `ω_r = 1`,
`σ = 0.9`, `β = 1`) with `a = 0.1`, `R = 1`, `δ = 1 / 2`: there exists a probing frequency `ω > 0`
satisfying the exact large-frequency threshold `4 * theorem1WindowConst ... / ω < R`. -/
theorem exists_omega_for_theorem1_continuousNewtonES :
    ∃ d : DitherSignal,
      d.amp = benchmarkDitherSignal.amp ∧
      (1 : ℝ) * |benchmarkExtremumMap.hStar| ≤ 1 / 2 ∧
      4 * theorem1WindowConst benchmarkExtremumMap d benchmarkNewtonController 1 (1 / 2) /
        d.omega < 1 := by
  let C_w := theorem1WindowConst benchmarkExtremumMap benchmarkDitherSignal
    benchmarkNewtonController 1 (1 / 2)
  have hCw : 0 ≤ C_w := theorem1WindowConst_nonneg benchmarkExtremumMap benchmarkDitherSignal
    benchmarkNewtonController 1 (by norm_num)
  let d : DitherSignal := ⟨benchmarkDitherSignal.amp, 4 * C_w + 1,
    benchmarkDitherSignal.amp_pos, by positivity⟩
  refine ⟨d, rfl, by simp [benchmarkExtremumMap_hStar]; norm_num, ?_⟩
  have hind := theorem1WindowConst_indep_omega benchmarkExtremumMap
    (d₁ := d) (d₂ := benchmarkDitherSignal) rfl benchmarkNewtonController 1 (1 / 2)
  rw [hind]
  change 4 * C_w / (4 * C_w + 1) < 1
  rw [div_lt_one (by positivity)]
  linarith

/-- Parameter non-vacuity witness for `theorem1_setNewtonES_practicalClosedLoop` on
`benchmarkExtremumMap` (`Q^* = 7 ≠ 0`, `θ^* = 5`, `H^* = -0.15`): there exist
`c : NewtonController` (with `K = 18`, `ω_r = 1`, `β = 1`, small `σ ∈ (0, 1)`), positive deadband
`nu > 0`, and `d : DitherSignal` (`a = 0.1`, large `ω > 0`) simultaneously satisfying `0 < nu`,
`IsNewtonWellPosed`, `0 < tauDwellExact`, `R * |H^*| ≤ δ < 1`, and the exact closed-loop stability
threshold of `theorem1_setNewtonES_practicalClosedLoop` for `R = 1`, `δ = 1 / 2`. -/
theorem exists_sigma_nu_omega_for_theorem1_setNewtonES :
    ∃ (c : NewtonController) (nu : ℝ) (d : DitherSignal),
      c.gain = benchmarkNewtonController.gain ∧
      c.omegaR = benchmarkNewtonController.omegaR ∧
      c.beta = benchmarkNewtonController.beta ∧
      d.amp = benchmarkDitherSignal.amp ∧
      0 < nu ∧
      IsNewtonWellPosed benchmarkExtremumMap c (1 / benchmarkExtremumMap.hStar) ∧
      0 < tauDwellExact benchmarkExtremumMap d c ∧
      (1 : ℝ) * |benchmarkExtremumMap.hStar| ≤ 1 / 2 ∧
      (let L := Real.log 2 / theorem1DecayRate d c (1 / 2)
       let M_e := practicalSamplingBallErrorBound benchmarkExtremumMap d c nu 1
       4 * theorem1WindowResidual benchmarkExtremumMap d c 1 (1 / 2) M_e (L * M_e) < 1) := by
  let m := benchmarkExtremumMap
  let c₀ := benchmarkNewtonController
  let d₀ := benchmarkDitherSignal
  let lam₀ := theorem1DecayRate d₀ c₀ (1 / 2)
  have hlam₀ : 0 < lam₀ := theorem1DecayRate_pos d₀ c₀ (by norm_num)
  let L₀ := Real.log 2 / lam₀
  have hL₀ : 0 < L₀ := div_pos (Real.log_pos (by norm_num)) hlam₀
  let L_Z₀ := reducedLipZ m d₀ c₀ 1
  let G_max := d₀.amp * (|m.qStar| + (|m.hStar| / 2) * (max (1 : ℝ) 0 + d₀.amp) ^ 2)
  have hG_nn : 0 ≤ G_max := by have := d₀.amp_pos.le; positivity
  let B_coeff := 4 * c₀.gain * L₀ * Real.exp (L_Z₀ * L₀)
  have hB_pos : 0 < B_coeff := by have := c₀.gain_pos; positivity
  let A := B_coeff * (G_max / c₀.beta)
  have hA_nn : 0 ≤ A := by have := c₀.beta_pos.le; positivity
  let σ := min (1 / 2 : ℝ) (1 / (4 * (A + 1)))
  have hσ_pos : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ_lt1 : σ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let nu := c₀.beta / (4 * (B_coeff + 1))
  have hν_pos : 0 < nu := by have := c₀.beta_pos; positivity
  let c : NewtonController := ⟨c₀.gain, c₀.omegaR, σ, c₀.beta, c₀.gain_pos, c₀.omegaR_pos,
    hσ_pos, hσ_lt1, c₀.beta_pos⟩
  let M_e := practicalSamplingBallErrorBound m d₀ c nu 1
  have hMe_nn : 0 ≤ M_e := practicalSamplingBallErrorBound_nonneg m d₀ c hν_pos.le 1
  let C_e := theorem1ErrorWindowConst m d₀ c 1 (1 / 2) M_e
  have hCe_nn : 0 ≤ C_e := theorem1ErrorWindowConst_nonneg m d₀ c 1 (by norm_num) hMe_nn
  let d : DitherSignal := ⟨d₀.amp, 8 * C_e + 1, d₀.amp_pos, by positivity⟩
  refine ⟨c, nu, d, rfl, rfl, rfl, rfl, hν_pos,
    ⟨by simpa [m, c, c₀] using instIsNewtonWellPosedBenchmark.beta_gt_abs_hStar,
     by rw [mul_one_div_cancel m.hStar_ne]; exact zero_lt_one⟩,
    tauDwellExact_pos m d c, by simp [benchmarkExtremumMap_hStar]; norm_num, ?_⟩
  have hlam_eq : theorem1DecayRate d c (1 / 2) = lam₀ := by
    simp only [lam₀, theorem1DecayRate_apply]; rfl
  have hLZ_eq : reducedLipZ m d c 1 = L_Z₀ := by
    simp only [L_Z₀, reducedLipZ_def]; rfl
  have hMe_eq : practicalSamplingBallErrorBound m d c nu 1 = M_e :=
    practicalSamplingBallErrorBound_indep_omega m (d₁ := d) (d₂ := d₀) rfl c nu 1
  have hCe_eq : theorem1ErrorWindowConst m d c 1 (1 / 2) M_e = C_e :=
    theorem1ErrorWindowConst_indep_omega m (d₁ := d) (d₂ := d₀) rfl c 1 (1 / 2) M_e
  dsimp only
  rw [theorem1WindowResidual_apply, hlam_eq, hLZ_eq, hMe_eq, hCe_eq]
  change 4 * (c₀.gain * (L₀ * M_e) * Real.exp (L_Z₀ * L₀) + C_e / (8 * C_e + 1)) < 1
  have hterm1 : 4 * (c₀.gain * (L₀ * M_e) * Real.exp (L_Z₀ * L₀)) < 1 / 2 := by
    have hrew : 4 * (c₀.gain * (L₀ * M_e) * Real.exp (L_Z₀ * L₀)) =
        σ * A + B_coeff * (nu / c₀.beta) := by
      dsimp [M_e, A, B_coeff, G_max, c]
      rw [practicalSamplingBallErrorBound_apply, samplingBallErrorBound_apply]
      ring
    rw [hrew]
    have h1a : σ * A < 1 / 4 := by
      have hσ_le : σ ≤ 1 / (4 * (A + 1)) := min_le_right _ _
      have hmul : σ * A ≤ (1 / (4 * (A + 1))) * A := mul_le_mul_of_nonneg_right hσ_le hA_nn
      have hlt : (1 / (4 * (A + 1))) * A < 1 / 4 := by
        rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact hmul.trans_lt hlt
    have h1b : B_coeff * (nu / c₀.beta) < 1 / 4 := by
      have hnu_div : nu / c₀.beta = 1 / (4 * (B_coeff + 1)) := by
        dsimp [nu]; field_simp [c₀.beta_pos.ne']
      rw [hnu_div, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hterm2 : 4 * (C_e / (8 * C_e + 1)) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-! ### 2. Full Closed-Loop Trajectory Existence for Averaged SET-NewtonES -/

private noncomputable def avgScaleFactor (α r Δ s : ℝ) : ℝ :=
  if s < 0 then 1 - α * s
  else
    let k := ⌊s / Δ⌋₊
    r ^ k * (1 - α * (s - (k : ℝ) * Δ))

private lemma avgScaleFactor_eq_on_Ico {α r Δ : ℝ} (hΔ : 0 < Δ) (k : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ico ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ)) :
    avgScaleFactor α r Δ s = r ^ k * (1 - α * (s - (k : ℝ) * Δ)) := by
  have hs0 : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg k) hΔ.le).trans hs.1
  have hnotlt : ¬ s < 0 := not_lt.mpr hs0
  have hfl : ⌊s / Δ⌋₊ = k := (Nat.floor_eq_iff (div_nonneg hs0 hΔ.le)).mpr
    ⟨(le_div_iff₀ hΔ).mpr hs.1, (div_lt_iff₀ hΔ).mpr (by simpa [Nat.cast_add] using hs.2)⟩
  simp [avgScaleFactor, ite_eq_right hnotlt, hfl]

private lemma avgScaleFactor_eq_on_Icc {α r Δ : ℝ} (hΔ : 0 < Δ) (hαΔ : α * Δ = 1 - r)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ)) :
    avgScaleFactor α r Δ s = r ^ k * (1 - α * (s - (k : ℝ) * Δ)) := by
  rcases hs.2.lt_or_eq with hlt | rfl
  · exact avgScaleFactor_eq_on_Ico hΔ k ⟨hs.1, hlt⟩
  · have hmem : ((k + 1 : ℕ) : ℝ) * Δ ∈
        Set.Ico (((k + 1 : ℕ) : ℝ) * Δ) (((k + 2 : ℕ) : ℝ) * Δ) :=
      ⟨le_rfl, mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self (k + 1)) hΔ⟩
    rw [avgScaleFactor_eq_on_Ico hΔ (k + 1) hmem, sub_self, mul_zero, sub_zero, pow_succ,
      show (((k + 1 : ℕ) : ℝ) * Δ - (k : ℝ) * Δ) = Δ by rw [Nat.cast_succ]; ring, hαΔ]
    ring

private lemma continuousOn_avgScaleFactor {α r Δ : ℝ} (hΔ : 0 < Δ) (hαΔ : α * Δ = 1 - r) :
    ContinuousOn (avgScaleFactor α r Δ) (Set.Ici 0) := fun s hs ↦ by
  let k := ⌊s / Δ⌋₊
  have hs_div : 0 ≤ s / Δ := div_nonneg hs hΔ.le
  have hk_le : (k : ℝ) * Δ ≤ s := (le_div_iff₀ hΔ).mp (Nat.floor_le hs_div)
  have hs_lt : s < ((k + 1 : ℕ) : ℝ) * Δ :=
    (div_lt_iff₀ hΔ).mp (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (s / Δ))
  let fR : ℝ → ℝ := fun u ↦ r ^ k * (1 - α * (u - (k : ℝ) * Δ))
  have hfR : Continuous fR := by fun_prop
  rcases hk_le.eq_or_lt with heq | hgt
  · rcases eq_or_ne k 0 with hk0 | hkne
    · have hs0_eq : s = 0 := by rw [← heq, hk0, Nat.cast_zero, zero_mul]
      subst hs0_eq
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hfR.continuousAt ε hε
      refine ⟨min δ₁ Δ, lt_min hδ₁ hΔ, fun u hu hdu ↦ ?_⟩
      have hu_lt : u < Δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu] at hdu
        exact hdu.trans_le (min_le_right _ _)
      rw [avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ 0
          ⟨by simpa using hu, by simpa using hu_lt.le⟩,
        avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ 0
          ⟨by simp, by simpa using hΔ.le⟩]
      simpa only [fR, hk0, pow_zero, Nat.cast_zero, zero_mul, sub_zero, one_mul] using
        hball₁ (hdu.trans_le (min_le_left _ _))
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkne
      have hs_eq : s = ((m + 1 : ℕ) : ℝ) * Δ := by rw [← heq, hm]
      let fL : ℝ → ℝ := fun u ↦ r ^ m * (1 - α * (u - (m : ℝ) * Δ))
      have hfL : Continuous fL := by fun_prop
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hfL.continuousAt ε hε
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hfR.continuousAt ε hε
      refine ⟨min Δ (min δ₁ δ₂), lt_min hΔ (lt_min hδ₁ hδ₂), fun u _ hdu ↦ ?_⟩
      have hdist_Δ : |u - ((m + 1 : ℕ) : ℝ) * Δ| < Δ :=
        (hs_eq ▸ Real.dist_eq u s ▸ hdu).trans_le (min_le_left _ _)
      by_cases hle : u ≤ ((m + 1 : ℕ) : ℝ) * Δ
      · have hge : (m : ℝ) * Δ ≤ u := by
          have : ((m + 1 : ℕ) : ℝ) * Δ - Δ = (m : ℝ) * Δ := by rw [Nat.cast_succ]; ring
          linarith [(abs_lt.mp hdist_Δ).1]
        rw [avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ m ⟨hge, hle⟩, hs_eq,
          avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ m
            ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hΔ.le, le_rfl⟩]
        exact hball₁ ((hs_eq ▸ hdu).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      · have hgt' : ((m + 1 : ℕ) : ℝ) * Δ < u := not_le.mp hle
        have hle' : u ≤ ((m + 2 : ℕ) : ℝ) * Δ := by
          have : ((m + 1 : ℕ) : ℝ) * Δ + Δ = ((m + 2 : ℕ) : ℝ) * Δ := by
            push_cast; ring
          linarith [(abs_lt.mp hdist_Δ).2]
        rw [avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ (m + 1) ⟨hgt'.le, hle'⟩, hs_eq,
          avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ (m + 1) ⟨le_rfl,
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (m + 1)) hΔ.le⟩]
        simpa only [fR, hm] using
          hball₂ ((hs_eq ▸ hdu).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  · have hnhds : Set.Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) ∈ 𝓝[Set.Ici 0] s :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hgt hs_lt)
    exact (hfR.continuousAt.continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun u hu ↦
        avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ k hu)
      (avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ k ⟨hk_le, hs_lt.le⟩))

private lemma hasDerivWithinAt_avgScaleFactor {α r Δ : ℝ} (hΔ : 0 < Δ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (avgScaleFactor α r Δ) (-α * r ^ ⌊s / Δ⌋₊) (Set.Ici s) s := by
  let k := ⌊s / Δ⌋₊
  have hs_div : 0 ≤ s / Δ := div_nonneg hs hΔ.le
  have hk_le : (k : ℝ) * Δ ≤ s := (le_div_iff₀ hΔ).mp (Nat.floor_le hs_div)
  have hs_lt : s < ((k + 1 : ℕ) : ℝ) * Δ :=
    (div_lt_iff₀ hΔ).mp (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (s / Δ))
  have hnhds : Set.Ico ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) ∈ 𝓝[≥] s := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio (((k + 1 : ℕ) : ℝ) * Δ), isOpen_Iio.mem_nhds hs_lt,
      fun u hu ↦ ⟨hk_le.trans hu.2, hu.1⟩⟩
  have hlin : HasDerivWithinAt (fun u : ℝ ↦ r ^ k * (1 - α * (u - (k : ℝ) * Δ)))
      (-α * r ^ k) (Set.Ici s) s := by
    have hd := ((((hasDerivAt_id' s).sub_const ((k : ℝ) * Δ)).const_mul α).const_sub 1).const_mul
      (r ^ k)
    exact hd.hasDerivWithinAt.congr_deriv (by ring)
  exact hlin.congr_of_eventuallyEq
    (Filter.eventually_of_mem hnhds fun u hu ↦
      avgScaleFactor_eq_on_Ico (α := α) (r := r) hΔ k hu)
    (avgScaleFactor_eq_on_Ico (α := α) (r := r) hΔ k ⟨hk_le, hs_lt⟩)

private lemma avgScaleFactor_bounds {α r Δ : ℝ} (hα : 0 < α) (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hαΔ : α * Δ = 1 - r) (k : ℕ) {s : ℝ} (hs : (k : ℝ) * Δ ≤ s) :
    0 < avgScaleFactor α r Δ s ∧ avgScaleFactor α r Δ s ≤ r ^ k ∧
      (s < ((k + 1 : ℕ) : ℝ) * Δ → r ^ (k + 1) < avgScaleFactor α r Δ s) ∧
      (((k + 1 : ℕ) : ℝ) * Δ < s → avgScaleFactor α r Δ s < r ^ (k + 1)) := by
  have hs0 : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg k) hΔ.le).trans hs
  let m := ⌊s / Δ⌋₊
  have hm_ge : k ≤ m := Nat.le_floor ((le_div_iff₀ hΔ).mpr hs)
  have hm_le : (m : ℝ) * Δ ≤ s := (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hs0 hΔ.le))
  have hs_lt_m : s < ((m + 1 : ℕ) : ℝ) * Δ :=
    (div_lt_iff₀ hΔ).mp (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (s / Δ))
  have hval := avgScaleFactor_eq_on_Ico (α := α) (r := r) hΔ m ⟨hm_le, hs_lt_m⟩
  have hsub_nn : 0 ≤ s - (m : ℝ) * Δ := sub_nonneg.mpr hm_le
  have hsub_lt : s - (m : ℝ) * Δ < Δ := by
    have : ((m + 1 : ℕ) : ℝ) * Δ - (m : ℝ) * Δ = Δ := by rw [Nat.cast_succ]; ring
    linarith
  have hfac_gt : r < 1 - α * (s - (m : ℝ) * Δ) := by linarith [mul_lt_mul_of_pos_left hsub_lt hα]
  have hfac_le1 : 1 - α * (s - (m : ℝ) * Δ) ≤ 1 := by linarith [mul_nonneg hα.le hsub_nn]
  have hm_gt : r ^ (m + 1) < avgScaleFactor α r Δ s := by
    rw [hval, pow_succ]
    exact mul_lt_mul_of_pos_left hfac_gt (pow_pos hr0 m)
  have hm_ub : avgScaleFactor α r Δ s ≤ r ^ m := by
    rw [hval]
    exact mul_le_of_le_one_right (pow_pos hr0 m).le hfac_le1
  have hr_pow_anti : ∀ {a b : ℕ}, a ≤ b → r ^ b ≤ r ^ a := fun hab ↦
    pow_le_pow_of_le_one hr0.le hr1.le hab
  refine ⟨(pow_pos hr0 (m + 1)).trans hm_gt, hm_ub.trans (hr_pow_anti hm_ge), fun hlt ↦ ?_,
    fun hgt ↦ ?_⟩
  · have hmk : m = k := (Nat.floor_eq_iff (div_nonneg hs0 hΔ.le)).mpr
      ⟨(le_div_iff₀ hΔ).mpr hs, (div_lt_iff₀ hΔ).mpr (by simpa [Nat.cast_add] using hlt)⟩
    simpa [hmk] using hm_gt
  · have hm_ge1 : k + 1 ≤ m :=
      Nat.le_floor ((le_div_iff₀ hΔ).mpr (by simpa [Nat.cast_add] using hgt.le))
    rcases hm_ge1.eq_or_lt with heq | hlt_m
    · rw [hval, ← heq]
      have hgt' : ((k + 1 : ℕ) : ℝ) * Δ < s := hgt
      have hpos_sub : 0 < α * (s - ((k + 1 : ℕ) : ℝ) * Δ) :=
        mul_pos hα (sub_pos.mpr hgt')
      exact mul_lt_of_lt_one_right (pow_pos hr0 (k + 1)) (by linarith)
    · exact hm_ub.trans_lt ((hr_pow_anti (Nat.succ_le_of_lt hlt_m)).trans_lt
        (pow_lt_pow_right_of_lt_one₀ hr0 hr1 (Nat.lt_succ_self (k + 1))))

/-- **Constructive trajectory witness for `theorem1_averaged_setNewtonES`**: for any plant `m`,
dither `d`, controller `c` with `|m.hStar| < c.beta`, nonzero initial parameter error `θ₀ ≠ 0`, and
initial Riccati error `γ₀ : ℝ`, there exists a closed-form piecewise-affine geometric-decay
closed-loop trajectory `(gHatAv, θtildeAv, gammaTildeAv, uAv, tBar)` with `θtildeAv 0 = θ₀`,
`gammaTildeAv 0 = γ₀`, `gHatAv 0 ≠ 0`, `StrictMono tBar`, and `¬ Dynamics.IsZenoSchedule tBar`
jointly satisfying `IsAveragedSETNewtonESSchedule` and every hypothesis and conclusion of
`theorem1_averaged_setNewtonES`. -/
theorem exists_trajectory_for_theorem1_averaged_setNewtonES (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (hH : |m.hStar| < c.beta) {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) (γ₀ : ℝ) :
    ∃ (gHatAv θtildeAv gammaTildeAv uAv : ℝ → ℝ) (tBar : ℕ → ℝ),
      θtildeAv 0 = θ₀ ∧
      gammaTildeAv 0 = γ₀ ∧
      gHatAv 0 ≠ 0 ∧
      StrictMono tBar ∧
      IsAveragedSETNewtonESSchedule c (fun _ ↦ 1 / m.hStar) gHatAv uAv tBar ∧
      ContinuousOn gHatAv (Set.Ici 0) ∧
      ContinuousOn θtildeAv (Set.Ici 0) ∧
      ContinuousOn gammaTildeAv (Set.Ici 0) ∧
      (∀ s ≥ 0, HasDerivWithinAt gHatAv
        (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain *
            samplingError tBar (fun _ ↦ 1 / m.hStar) gHatAv s) (Set.Ici s) s) ∧
      (∀ s ≥ 0, HasDerivWithinAt θtildeAv
        (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * θtildeAv s -
          (1 / d.omega) * c.gain *
            samplingError tBar (fun _ ↦ 1 / m.hStar) gHatAv s) (Set.Ici s) s) ∧
      (∀ s ≥ 0, HasDerivWithinAt gammaTildeAv
        (-(c.omegaR / d.omega) * gammaTildeAv s) (Set.Ici s) s) ∧
      gHatAv 0 = (d.amp ^ 2 * m.hStar / 2) * θtildeAv 0 ∧
      Dynamics.HasDwellTime (fun k ↦ tBar k / d.omega) (tauDwellExact m d c) ∧
      ¬ Dynamics.IsZenoSchedule tBar := by
  have hH_pos : 0 < |m.hStar| := abs_pos.mpr m.hStar_ne
  let α := (d.amp ^ 2 / (2 * d.omega)) * c.gain
  have hα : 0 < α := mul_pos (div_pos (pow_pos d.amp_pos 2) (mul_pos zero_lt_two d.omega_pos))
    c.gain_pos
  let q := c.sigma * |m.hStar| / c.beta
  have hq : 0 < q := div_pos (mul_pos c.sigma_pos hH_pos) c.beta_pos
  let r := 1 / (1 + q)
  have hr0 : 0 < r := div_pos zero_lt_one (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let Δ := (1 - r) / α
  have hΔ : 0 < Δ := div_pos (sub_pos.mpr hr1) hα
  have hαΔ : α * Δ = 1 - r := mul_div_cancel₀ (1 - r) hα.ne'
  let g₀ := (d.amp ^ 2 * m.hStar / 2) * θ₀
  have hg₀ : g₀ ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 2 d.amp_pos.ne')
    m.hStar_ne) two_ne_zero) hθ₀
  let tBar : ℕ → ℝ := fun k ↦ (k : ℝ) * Δ
  let gHatAv : ℝ → ℝ := fun s ↦ g₀ * avgScaleFactor α r Δ s
  let θtildeAv : ℝ → ℝ := fun s ↦ θ₀ * avgScaleFactor α r Δ s
  let gammaTildeAv : ℝ → ℝ := fun s ↦ γ₀ * Real.exp (-(c.omegaR / d.omega) * s)
  let gammaAv : ℝ → ℝ := fun _ ↦ 1 / m.hStar
  let uAv : ℝ → ℝ := zohControl c.gain tBar gammaAv gHatAv
  have hscale0 : avgScaleFactor α r Δ 0 = 1 := by simp [avgScaleFactor]
  have htBar_strict : StrictMono tBar :=
    strictMono_nat_of_lt_succ fun k ↦ mul_lt_mul_of_pos_right
      (by exact_mod_cast Nat.lt_succ_self k) hΔ
  have htrig_form : ∀ (k : ℕ) {s : ℝ}, tBar k ≤ s →
      triggerFunction c.sigma c.beta (gHatAv s) (epochError tBar gammaAv gHatAv k s) =
        |g₀| * (c.sigma + c.beta / |m.hStar|) *
          (avgScaleFactor α r Δ s - r ^ (k + 1)) := fun k s hs ↦ by
    obtain ⟨hs_pos, hs_ub, _, _⟩ := avgScaleFactor_bounds hα hr0 hr1 hΔ hαΔ k hs
    have hgk : gHatAv (tBar k) = g₀ * r ^ k := by
      dsimp [gHatAv, tBar]
      rw [avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ k ⟨le_rfl,
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hΔ.le⟩]
      ring
    have habs_g : |gHatAv s| = |g₀| * avgScaleFactor α r Δ s := by
      dsimp [gHatAv]; rw [abs_mul, abs_of_pos hs_pos]
    have habs_e : |epochError tBar gammaAv gHatAv k s| =
        (1 / |m.hStar|) * |g₀| * (r ^ k - avgScaleFactor α r Δ s) := by
      rw [epochError_apply, hgk]
      dsimp [gammaAv, gHatAv]
      rw [show 1 / m.hStar * (g₀ * r ^ k) - 1 / m.hStar * (g₀ * avgScaleFactor α r Δ s) =
          (1 / m.hStar) * g₀ * (r ^ k - avgScaleFactor α r Δ s) by ring,
        abs_mul, abs_mul, abs_one_div, abs_of_nonneg (sub_nonneg.mpr hs_ub)]
    have hr_rel : (c.sigma + c.beta / |m.hStar|) * r = c.beta / |m.hStar| := by
      have hden : c.beta + c.sigma * |m.hStar| ≠ 0 :=
        (add_pos c.beta_pos (mul_pos c.sigma_pos hH_pos)).ne'
      dsimp [r, q]
      field_simp [c.beta_pos.ne', hH_pos.ne', hden]
      ring
    rw [triggerFunction_apply, habs_g, habs_e, pow_succ]
    calc c.sigma * (|g₀| * avgScaleFactor α r Δ s) -
          c.beta * (1 / |m.hStar| * |g₀| * (r ^ k - avgScaleFactor α r Δ s))
        = |g₀| * ((c.sigma + c.beta / |m.hStar|) * avgScaleFactor α r Δ s -
            (c.beta / |m.hStar|) * r ^ k) := by ring
      _ = |g₀| * ((c.sigma + c.beta / |m.hStar|) * avgScaleFactor α r Δ s -
            ((c.sigma + c.beta / |m.hStar|) * r) * r ^ k) := by rw [hr_rel]
      _ = |g₀| * (c.sigma + c.beta / |m.hStar|) *
            (avgScaleFactor α r Δ s - r ^ k * r) := by ring
  have hc_pos : 0 < |g₀| * (c.sigma + c.beta / |m.hStar|) :=
    mul_pos (abs_pos.mpr hg₀) (add_pos c.sigma_pos (div_pos c.beta_pos hH_pos))
  have hstat : IsStaticEventTriggeredSchedule c.sigma c.beta gHatAv
      (epochError tBar gammaAv gHatAv) tBar := by
    refine ⟨by simp [tBar], htBar_strict.monotone, fun k ↦ ?_, fun k s hs ↦ ?_⟩
    · have hS_eq : {s : ℝ | tBar k < s ∧
          triggerFunction c.sigma c.beta (gHatAv s) (epochError tBar gammaAv gHatAv k s) < 0} =
          Set.Ioi (tBar (k + 1)) := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
        refine ⟨fun ⟨hgt, hneg⟩ ↦ ?_, fun hgt1 ↦ ?_⟩
        · rw [htrig_form k hgt.le] at hneg
          by_contra hle
          have hle' : s ≤ ((k + 1 : ℕ) : ℝ) * Δ := not_lt.mp hle
          rcases hle'.lt_or_eq with hlt1 | rfl
          · have hgt_r := (avgScaleFactor_bounds hα hr0 hr1 hΔ hαΔ k hgt.le).2.2.1 hlt1
            linarith [mul_pos hc_pos (sub_pos.mpr hgt_r)]
          · have heq_r : avgScaleFactor α r Δ (((k + 1 : ℕ) : ℝ) * Δ) = r ^ (k + 1) := by
              rw [avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ (k + 1) ⟨le_rfl,
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (k + 1)) hΔ.le⟩]
              ring
            rw [heq_r, sub_self, mul_zero] at hneg
            exact lt_irrefl 0 hneg
        · have hgt : tBar k < s := (htBar_strict (Nat.lt_succ_self k)).trans hgt1
          refine ⟨hgt, ?_⟩
          rw [htrig_form k hgt.le]
          have hlt_r := (avgScaleFactor_bounds hα hr0 hr1 hΔ hαΔ k hgt.le).2.2.2 hgt1
          exact mul_neg_of_pos_of_neg hc_pos (sub_neg.mpr hlt_r)
      rw [hS_eq]
      exact ⟨fun hemp ↦ False.elim ((Set.nonempty_Ioi (a := tBar (k + 1))).ne_empty hemp),
        fun _ ↦ ⟨htBar_strict (Nat.lt_succ_self k), csInf_Ioi.symm⟩⟩
    · rw [htrig_form k hs.1]
      have hgt_r := (avgScaleFactor_bounds hα hr0 hr1 hΔ hαΔ k hs.1).2.2.1 hs.2
      exact (mul_pos hc_pos (sub_pos.mpr hgt_r)).le
  have hsched : IsAveragedSETNewtonESSchedule c gammaAv gHatAv uAv tBar :=
    (isAveragedSETNewtonESSchedule_zohControl_iff c gammaAv gHatAv tBar).mpr hstat
  have hg_cont : ContinuousOn gHatAv (Set.Ici 0) :=
    continuousOn_const.mul (continuousOn_avgScaleFactor hΔ hαΔ)
  have hθ_cont : ContinuousOn θtildeAv (Set.Ici 0) :=
    continuousOn_const.mul (continuousOn_avgScaleFactor hΔ hαΔ)
  have hγ_cont : ContinuousOn gammaTildeAv (Set.Ici 0) :=
    (by fun_prop : Continuous gammaTildeAv).continuousOn
  have hg_d : ∀ s ≥ 0, HasDerivWithinAt gHatAv
      (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain *
          samplingError tBar gammaAv gHatAv s) (Set.Ici s) s := fun s hs ↦ by
    let k := ⌊s / Δ⌋₊
    have hk_le : tBar k ≤ s := (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hs hΔ.le))
    have hs_lt : s < tBar (k + 1) :=
      (div_lt_iff₀ hΔ).mp (by simpa [tBar, Nat.cast_add] using Nat.lt_floor_add_one (s / Δ))
    have herr : samplingError tBar gammaAv gHatAv s =
        (1 / m.hStar) * (g₀ * r ^ k - gHatAv s) := by
      rw [samplingError_eq_of_mem_Ico htBar_strict.monotone gammaAv gHatAv ⟨hk_le, hs_lt⟩]
      dsimp [gammaAv, gHatAv, tBar]
      rw [avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ k ⟨le_rfl,
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hΔ.le⟩]
      ring
    refine ((hasDerivWithinAt_avgScaleFactor hΔ hs).const_mul g₀).congr_deriv ?_
    rw [herr]
    dsimp [α]
    field_simp [m.hStar_ne, d.omega_pos.ne']
    ring
  have hθ_d : ∀ s ≥ 0, HasDerivWithinAt θtildeAv
      (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * θtildeAv s -
        (1 / d.omega) * c.gain *
          samplingError tBar gammaAv gHatAv s) (Set.Ici s) s := fun s hs ↦ by
    let k := ⌊s / Δ⌋₊
    have hk_le : tBar k ≤ s := (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hs hΔ.le))
    have hs_lt : s < tBar (k + 1) :=
      (div_lt_iff₀ hΔ).mp (by simpa [tBar, Nat.cast_add] using Nat.lt_floor_add_one (s / Δ))
    have herr : samplingError tBar gammaAv gHatAv s =
        (1 / m.hStar) * (g₀ * r ^ k - gHatAv s) := by
      rw [samplingError_eq_of_mem_Ico htBar_strict.monotone gammaAv gHatAv ⟨hk_le, hs_lt⟩]
      dsimp [gammaAv, gHatAv, tBar]
      rw [avgScaleFactor_eq_on_Icc (α := α) (r := r) hΔ hαΔ k ⟨le_rfl,
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hΔ.le⟩]
      ring
    refine ((hasDerivWithinAt_avgScaleFactor hΔ hs).const_mul θ₀).congr_deriv ?_
    rw [herr]
    dsimp [α, g₀, gHatAv, θtildeAv]
    field_simp [m.hStar_ne, d.omega_pos.ne']
    ring
  have hγ_d : ∀ s ≥ 0, HasDerivWithinAt gammaTildeAv
      (-(c.omegaR / d.omega) * gammaTildeAv s) (Set.Ici s) s := fun s _ ↦ by
    have hd := (((hasDerivAt_id' s).const_mul (-(c.omegaR / d.omega))).exp).const_mul γ₀
    exact hd.hasDerivWithinAt.congr_deriv (by dsimp [gammaTildeAv]; ring)
  have hg0_val : gHatAv 0 = (d.amp ^ 2 * m.hStar / 2) * θtildeAv 0 := by
    simp [gHatAv, θtildeAv, g₀, hscale0]
  have hg0_ne : gHatAv 0 ≠ 0 := by simpa [gHatAv, hscale0] using hg₀
  obtain ⟨hdwell, hnotZeno, _⟩ := theorem1_averaged_setNewtonES hsched hg_cont hθ_cont hγ_cont
    hg_d hθ_d hγ_d hH hg0_val hg0_ne
  exact ⟨gHatAv, θtildeAv, gammaTildeAv, uAv, tBar, by simp [θtildeAv, hscale0],
    by simp [gammaTildeAv], hg0_ne, htBar_strict, hsched, hg_cont, hθ_cont, hγ_cont, hg_d, hθ_d,
    hγ_d, hg0_val, hdwell, hnotZeno⟩

/-- Benchmark non-equilibrium trajectory specialization for `theorem1_averaged_setNewtonES` on
`benchmarkExtremumMap`, `benchmarkDitherSignal`, and `benchmarkNewtonController` (`θ₀ = 1`,
`γ₀ = 1`). -/
theorem exists_benchmark_trajectory_for_theorem1_averaged_setNewtonES :
    let m := benchmarkExtremumMap
    let d := benchmarkDitherSignal
    let c := benchmarkNewtonController
    ∃ (gHatAv θtildeAv gammaTildeAv uAv : ℝ → ℝ) (tBar : ℕ → ℝ),
      θtildeAv 0 = 1 ∧
      gammaTildeAv 0 = 1 ∧
      gHatAv 0 ≠ 0 ∧
      StrictMono tBar ∧
      IsAveragedSETNewtonESSchedule c (fun _ ↦ 1 / m.hStar) gHatAv uAv tBar ∧
      ContinuousOn gHatAv (Set.Ici 0) ∧
      ContinuousOn θtildeAv (Set.Ici 0) ∧
      ContinuousOn gammaTildeAv (Set.Ici 0) ∧
      (∀ s ≥ 0, HasDerivWithinAt gHatAv
        (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain *
            samplingError tBar (fun _ ↦ 1 / m.hStar) gHatAv s) (Set.Ici s) s) ∧
      (∀ s ≥ 0, HasDerivWithinAt θtildeAv
        (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * θtildeAv s -
          (1 / d.omega) * c.gain *
            samplingError tBar (fun _ ↦ 1 / m.hStar) gHatAv s) (Set.Ici s) s) ∧
      (∀ s ≥ 0, HasDerivWithinAt gammaTildeAv
        (-(c.omegaR / d.omega) * gammaTildeAv s) (Set.Ici s) s) ∧
      gHatAv 0 = (d.amp ^ 2 * m.hStar / 2) * θtildeAv 0 ∧
      Dynamics.HasDwellTime (fun k ↦ tBar k / d.omega) (tauDwellExact m d c) ∧
      ¬ Dynamics.IsZenoSchedule tBar :=
  exists_trajectory_for_theorem1_averaged_setNewtonES
    benchmarkExtremumMap benchmarkDitherSignal benchmarkNewtonController
    instIsNewtonWellPosedBenchmark.beta_gt_abs_hStar one_ne_zero 1

/-! ### 3. Full Closed-Loop Trajectory Existence for Continuous-Time Newton-ES -/

private lemma riccatiFilterRHS_eq (omegaR hHat gamma : ℝ) :
    riccatiFilterRHS omegaR hHat gamma = omegaR * gamma - omegaR * hHat * gamma ^ 2 := rfl

/-- **Global forward trajectory existence for continuous-time Newton-ES**: under the hypotheses of
`theorem1_continuousNewtonES`, for *every* initial state `(θ₀, γ₀)` inside the `R / 2` ball around
`(θ^*, 1 / H^*)`, there exists a global `[0, ∞)` solution `(θhat, gamma)` of the nonlinear
time-varying closed-loop ODE (`IsContinuousNewtonESSolOn m d c θhat gamma (Set.Ici 0)`) starting at
`(θ₀, γ₀)` (combining `ODE.exists_globalForwardODESol_or_compact_exit` with finite-horizon ball
invariance `continuousNewtonES_ball_invariant_on_Icc` to rule out finite-time Riccati blow-up). -/
theorem exists_trajectory_for_theorem1_continuousNewtonES {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {R δ θ₀ γ₀ : ℝ}
    (hR : 0 < R) (hδ1 : δ < 1) (hRh : R * |m.hStar| ≤ δ)
    (hω : 4 * theorem1WindowConst m d c R δ / d.omega < R)
    (hx₀ : ‖reducedFastState (θ₀ - m.thetaStar) γ₀ -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2) :
    ∃ θhat gamma : ℝ → ℝ,
      θhat 0 = θ₀ ∧
      gamma 0 = γ₀ ∧
      IsContinuousNewtonESSolOn m d c θhat gamma (Set.Ici 0) := by
  let v : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z ↦
    let y := plantOutput m (inputFromError m d (z.2.1 - m.thetaStar) z.1)
    ((1 : ℝ), -c.gain * z.2.2 * gradEstimate d y z.1,
      riccatiFilterRHS c.omegaR (hessianEstimate d y z.1) z.2.2)
  have hv_smooth : ContDiff ℝ 1 v := by
    simp only [v, plantOutput_apply, inputFromError_apply, gradEstimate_apply,
      hessianEstimate_apply, riccatiFilterRHS_eq]
    fun_prop
  have hv_lip : LocallyLipschitzOn Set.univ v := hv_smooth.locallyLipschitz.locallyLipschitzOn
  have hv1_lip : LocallyLipschitzOn Set.univ (fun _ : ℝ ↦ (1 : ℝ)) :=
    (contDiff_const (𝕜 := ℝ) (n := 1)).locallyLipschitz.locallyLipschitzOn
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip
      (Set.mem_univ ((0 : ℝ), θ₀, γ₀)) with
    ⟨x, hx, _⟩ | ⟨T_max, _, x, _, hx, _, hexit⟩
  · have hx1_sol : ODE.IsGlobalForwardODESol (fun _ : ℝ ↦ (1 : ℝ)) Set.univ 0 (fun t ↦ (x t).1) :=
      ⟨congrArg Prod.fst hx.apply_zero, fun _ _ ↦ trivial,
        fun t ht ↦ (hx.hasDerivWithinAt ht).fst⟩
    have hid_sol : ODE.IsGlobalForwardODESol (fun _ : ℝ ↦ (1 : ℝ)) Set.univ 0 id :=
      ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ (hasDerivAt_id' t).hasDerivWithinAt⟩
    have htime : ∀ t ∈ Set.Ici 0, (x t).1 = t :=
      ODE.eqOn_Ici_of_locallyLipschitzOn hv1_lip hx1_sol hid_sol
    refine ⟨fun t ↦ (x t).2.1, fun t ↦ (x t).2.2,
      congrArg (fun p ↦ p.2.1) hx.apply_zero, congrArg (fun p ↦ p.2.2) hx.apply_zero,
      fun t ht ↦ ?_⟩
    have hd2 : HasDerivWithinAt (fun u ↦ (x u).2) (v (x t)).2 (Set.Ici 0) t :=
      (hx.hasDerivWithinAt ht).snd
    have hdθ : HasDerivWithinAt (fun u ↦ (x u).2.1) (v (x t)).2.1 (Set.Ici 0) t := hd2.fst
    have hdγ : HasDerivWithinAt (fun u ↦ (x u).2.2) (v (x t)).2.2 (Set.Ici 0) t := hd2.snd
    exact ⟨hdθ.congr_deriv (by dsimp [v]; rw [htime t ht]),
      hdγ.congr_deriv (by dsimp [v]; rw [htime t ht])⟩
  · let K : Set (ℝ × ℝ × ℝ) :=
      Set.Icc 0 T_max ×ˢ
        (Set.Icc (m.thetaStar - R) (m.thetaStar + R) ×ˢ
          Set.Icc (1 / m.hStar - R) (1 / m.hStar + R))
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨t₀, ht₀, hout⟩ := hexit K hK (Set.subset_univ K)
    have hx_loc := hx.restrict_Icc ht₀.1 ht₀.2
    have hx1_loc : ODE.IsLocalForwardODESol (fun _ : ℝ ↦ (1 : ℝ)) Set.univ 0 t₀
        (fun t ↦ (x t).1) :=
      ⟨ht₀.1, congrArg Prod.fst hx_loc.apply_zero, fun _ _ ↦ trivial,
        fun t ht ↦ (hx_loc.hasDerivWithinAt ht).fst⟩
    have hid_loc : ODE.IsLocalForwardODESol (fun _ : ℝ ↦ (1 : ℝ)) Set.univ 0 t₀ id :=
      ⟨ht₀.1, rfl, fun _ _ ↦ trivial, fun t _ ↦ (hasDerivAt_id' t).hasDerivWithinAt⟩
    have htime : ∀ t ∈ Set.Icc 0 t₀, (x t).1 = t :=
      ODE.eqOn_Icc_of_locallyLipschitzOn hv1_lip hx1_loc hid_loc
    have hsol_loc : IsContinuousNewtonESSolOn m d c (fun t ↦ (x t).2.1) (fun t ↦ (x t).2.2)
        (Set.Icc 0 t₀) := fun t ht ↦ by
      have hd2 : HasDerivWithinAt (fun u ↦ (x u).2) (v (x t)).2 (Set.Icc 0 t₀) t :=
        (hx_loc.hasDerivWithinAt ht).snd
      have hdθ : HasDerivWithinAt (fun u ↦ (x u).2.1) (v (x t)).2.1 (Set.Icc 0 t₀) t := hd2.fst
      have hdγ : HasDerivWithinAt (fun u ↦ (x u).2.2) (v (x t)).2.2 (Set.Icc 0 t₀) t := hd2.snd
      exact ⟨hdθ.congr_deriv (by dsimp [v]; rw [htime t ht]),
        hdγ.congr_deriv (by dsimp [v]; rw [htime t ht])⟩
    have hx0_loc : ‖reducedFastState ((x 0).2.1 - m.thetaStar) (x 0).2.2 -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2 := by
      simpa [congrArg (fun p ↦ p.2.1) hx_loc.apply_zero,
        congrArg (fun p ↦ p.2.2) hx_loc.apply_zero] using hx₀
    have hball := continuousNewtonES_ball_invariant_on_Icc ht₀.1 hR hδ1 hRh hω hsol_loc hx0_loc
      t₀ ⟨ht₀.1, le_rfl⟩
    have hθ_bd : |(x t₀).2.1 - m.thetaStar| ≤ R := by
      have h0 := PiLp.norm_apply_le (reducedFastState ((x t₀).2.1 - m.thetaStar) (x t₀).2.2 -
        reducedFastState 0 (1 / m.hStar)) 0
      simpa only [PiLp.sub_apply, reducedFastState_zero, sub_zero, Real.norm_eq_abs] using
        h0.trans hball
    have hγ_bd : |(x t₀).2.2 - 1 / m.hStar| ≤ R := by
      have h1 := PiLp.norm_apply_le (reducedFastState ((x t₀).2.1 - m.thetaStar) (x t₀).2.2 -
        reducedFastState 0 (1 / m.hStar)) 1
      simpa only [PiLp.sub_apply, reducedFastState_one, Real.norm_eq_abs] using h1.trans hball
    have hmemK : x t₀ ∈ K := by
      refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [htime t₀ ⟨ht₀.1, le_rfl⟩]; exact ⟨ht₀.1, ht₀.2.le⟩
      · linarith [(abs_le.mp hθ_bd).1]
      · linarith [(abs_le.mp hθ_bd).2]
      · linarith [(abs_le.mp hγ_bd).1]
      · linarith [(abs_le.mp hγ_bd).2]
    exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩ hmemK)

/-- Benchmark non-equilibrium trajectory witness for `theorem1_continuousNewtonES` on
`benchmarkExtremumMap` (`Q^* = 7`, `θ^* = 5`, `H^* = -0.15`) and `benchmarkNewtonController` at
initial state `θ₀ = 49 / 10 ≠ 5`, `γ₀ = -13 / 2 ≠ -20 / 3`. -/
theorem exists_benchmark_trajectory_for_theorem1_continuousNewtonES :
    let m := benchmarkExtremumMap
    let c := benchmarkNewtonController
    ∃ (d : DitherSignal) (θhat gamma : ℝ → ℝ),
      d.amp = benchmarkDitherSignal.amp ∧
      θhat 0 ≠ m.thetaStar ∧
      gamma 0 ≠ 1 / m.hStar ∧
      IsNewtonWellPosed m c (gamma 0) ∧
      (1 : ℝ) * |m.hStar| ≤ 1 / 2 ∧
      4 * theorem1WindowConst m d c 1 (1 / 2) / d.omega < 1 ∧
      ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
          reducedFastState 0 (1 / m.hStar)‖ ≤ (1 : ℝ) / 2 ∧
      IsContinuousNewtonESSolOn m d c θhat gamma (Set.Ici 0) := by
  let m := benchmarkExtremumMap
  let c := benchmarkNewtonController
  obtain ⟨d, ha, hRh, hω⟩ := exists_omega_for_theorem1_continuousNewtonES
  let θ₀ : ℝ := 49 / 10
  let γ₀ : ℝ := -13 / 2
  have hx₀ : ‖reducedFastState (θ₀ - m.thetaStar) γ₀ -
      reducedFastState 0 (1 / m.hStar)‖ ≤ (1 : ℝ) / 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, reducedFastState_zero, reducedFastState_one,
      Real.norm_eq_abs, sq_abs, m, θ₀, γ₀, benchmarkExtremumMap_thetaStar,
      benchmarkExtremumMap_hStar]
    norm_num
  obtain ⟨θhat, gamma, hθ0, hγ0, hsol⟩ := exists_trajectory_for_theorem1_continuousNewtonES
    zero_lt_one (by norm_num) hRh hω hx₀
  refine ⟨d, θhat, gamma, ha, ?_, ?_, ?_, hRh, hω, by rw [hθ0, hγ0]; exact hx₀, hsol⟩
  · rw [hθ0]; simp [θ₀, benchmarkExtremumMap_thetaStar]; norm_num
  · rw [hγ0]; simp [γ₀, benchmarkExtremumMap_hStar]; norm_num
  · rw [hγ0]
    refine ⟨instIsNewtonWellPosedBenchmark.beta_gt_abs_hStar, ?_⟩
    simp [γ₀, benchmarkExtremumMap_hStar]; norm_num

end Papers.arxiv_2502_00930
