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

public import Papers.arxiv_2502_00930.ClosedLoopTrajectories

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global Hybrid Trajectory Existence for Sampled-Data SET-NewtonES

Constructs full infinite-horizon `[0, ∞)` closed-loop hybrid trajectories `(θhat, gamma, ts)`
satisfying `IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts` from arbitrary initial
conditions `(θ₀, γ₀)` inside the `R / 2` ball around `(θ^*, 1 / H^*)` whenever `0 < ν` and the
stability small-gain condition of `theorem1_setNewtonES_practicalClosedLoop` holds.

## Proof architecture

1. **Epoch-by-epoch continuation without finite-time Riccati escape**: on step `k` starting at
   `t_k = ts k`, `θhat` evolves affinely under held ZOH control `u_k` while `gamma` evolves under
   the 1D non-autonomous Riccati ODE (`ODE.exists_globalForwardODESol_or_compact_exit`). By
   `practicalClosedLoop_ball_invariant_on_Icc`, `gamma` stays inside `closedBall (1 / H^*) R` as
   long as `0 ≤ Ξ_ν`, ruling out compact exit before the causal trigger set `{t > t_k | Ξ_ν ≤ 0}`
   fires.
2. **Causal closed-threshold trigger stability**: at each active trigger instant `t_{k+1}`,
   continuity gives `Ξ_ν(t_{k+1}) ≤ 0` and `0 < Ξ_ν` on `[t_k, t_{k+1})`, so `t_{k+1} = sInf S_k`
   holds independently of how `(θhat, gamma)` evolves after switching to `u_{k+1}` on
   `(t_{k+1}, ∞)`.
3. **Uniform positive minimum dwell time**: on `closedBall (0, 1 / H^*) R`, the right-derivative of
   `p(t) = gamma(t) * Ĝ(t)` is uniformly bounded by a `k`-independent constant `L_p`, forcing
   `t_{k+1} - t_k ≥ ν / (β * (L_p + 1)) > 0` on every active step and ensuring `t_k → +∞` whenever
   switching does not terminate finitely.
-/

public section

open Filter Metric Set
open scoped Real Topology

namespace Papers.arxiv_2502_00930

private lemma riccatiFilterRHS_eq' (omegaR hHat gamma : ℝ) :
    riccatiFilterRHS omegaR hHat gamma = omegaR * gamma - omegaR * hHat * gamma ^ 2 := rfl

private lemma isRiccatiFilterSolOn_iff' (omegaR : ℝ) (hHat gamma : ℝ → ℝ) (S : Set ℝ) :
    IsRiccatiFilterSolOn omegaR hHat gamma S ↔
      ∀ t ∈ S, HasDerivWithinAt gamma (riccatiFilterRHS omegaR (hHat t) (gamma t)) S t := Iff.rfl

private lemma mem_nhdsWithin_Ici_of_Ico_loc {a b t : ℝ} (ht : t ∈ Set.Ico a b) :
    Set.Icc a b ∈ 𝓝[≥] t := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Iio b, isOpen_Iio.mem_nhds ht.2, fun _ hu ↦ ⟨ht.1.trans hu.2, hu.1.le⟩⟩

private lemma icc_mem_nhdsWithin_Ici_zero {B t : ℝ} (ht : t < B) :
    Set.Icc 0 B ∈ 𝓝[Set.Ici 0] t := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Iio B, isOpen_Iio.mem_nhds ht, fun _ hu ↦ ⟨hu.2, hu.1.le⟩⟩

private lemma icc_left_mem_nhdsWithin_Icc_loc {a b c t : ℝ} (ht : t < b) :
    Set.Icc a b ∈ 𝓝[Set.Icc a c] t := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Iio b, isOpen_Iio.mem_nhds ht, fun _ hu ↦ ⟨hu.2.1, hu.1.le⟩⟩

private lemma icc_right_mem_nhdsWithin_Icc_loc {a b c t : ℝ} (ht : b < t) :
    Set.Icc b c ∈ 𝓝[Set.Icc a c] t := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Ioi b, isOpen_Ioi.mem_nhds ht, fun _ hu ↦ ⟨hu.1.le, hu.2.2⟩⟩

private lemma continuousOn_ite_le {a b c : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc b c)) (hmatch : f b = g b) :
    ContinuousOn (fun t ↦ if t ≤ b then f t else g t) (Set.Icc a c) := fun t ht ↦ by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf t ⟨ht.1, hlt.le⟩) ε hε
    refine ⟨min δ₁ (b - t), lt_min hδ₁ (sub_pos.mpr hlt), fun u hu hdu ↦ ?_⟩
    have hub : u < b := by
      rw [Real.dist_eq] at hdu
      linarith [(abs_lt.mp (hdu.trans_le (min_le_right _ _))).2]
    simpa only [ite_eq_left hub.le, ite_eq_left hlt.le] using
      hb₁ ⟨hu.1, hub.le⟩ (hdu.trans_le (min_le_left _ _))
  · obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf t ⟨hab, le_rfl⟩) ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg t ⟨le_rfl, hbc⟩) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hdu ↦ ?_⟩
    by_cases hub : u ≤ t
    · simpa only [ite_eq_left hub, ite_eq_left le_rfl] using
        hb₁ ⟨hu.1, hub⟩ (hdu.trans_le (min_le_left _ _))
    · simpa only [ite_eq_right hub, ite_eq_left le_rfl, hmatch] using
        hb₂ ⟨(not_le.mp hub).le, hu.2⟩ (hdu.trans_le (min_le_right _ _))
  · obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg t ⟨hgt.le, ht.2⟩) ε hε
    refine ⟨min δ₂ (t - b), lt_min hδ₂ (sub_pos.mpr hgt), fun u hu hdu ↦ ?_⟩
    have hub : b < u := by
      rw [Real.dist_eq] at hdu
      linarith [(abs_lt.mp (hdu.trans_le (min_le_right _ _))).1]
    simpa only [ite_eq_right (not_le.mpr hub), ite_eq_right (not_le.mpr hgt)] using
      hb₂ ⟨hub.le, hu.2⟩ (hdu.trans_le (min_le_left _ _))

private lemma first_crossing_of_continuousOn {φ : ℝ → ℝ} {T s₁ : ℝ}
    (hs₁ : s₁ ∈ Set.Ioo 0 T) (hφ_cont : ContinuousOn φ (Set.Ico 0 T))
    (hφ0 : 0 < φ 0) (hφ1 : φ s₁ ≤ 0) :
    ∃ s_next ∈ Set.Ioo 0 T, s_next ≤ s₁ ∧ φ s_next ≤ 0 ∧ ∀ s ∈ Set.Ico 0 s_next, 0 < φ s := by
  have hT_pos : 0 < T := hs₁.1.trans hs₁.2
  let S := {s : ℝ | s ∈ Set.Ioo 0 T ∧ φ s ≤ 0}
  have hs₁S : s₁ ∈ S := ⟨hs₁, hφ1⟩
  have hne : S.Nonempty := ⟨s₁, hs₁S⟩
  have hbdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1.le⟩
  let s_next := sInf S
  have hs_le_s₁ : s_next ≤ s₁ := csInf_le hbdd hs₁S
  have hs_lt_T : s_next < T := hs_le_s₁.trans_lt hs₁.2
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.continuousWithinAt_iff.mp (hφ_cont 0 ⟨le_rfl, hT_pos⟩)
    (φ 0 / 2) (half_pos hφ0)
  let δ := min (δ₀ / 2) (s₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos hs₁.1)
  have hs_pos : 0 < s_next := by
    refine lt_of_lt_of_le hδ_pos (le_csInf hne fun u hu ↦ ?_)
    by_contra hlt
    have hu_lt_T : u < T := (not_le.mp hlt).trans ((min_le_right _ _).trans_lt
      ((half_lt_self hs₁.1).trans hs₁.2))
    have hdu : dist u 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1.1]
      exact (not_le.mp hlt).trans ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
    have hb := hball₀ ⟨hu.1.1.le, hu_lt_T⟩ hdu
    rw [Real.dist_eq] at hb
    linarith [(abs_lt.mp hb).1, hu.2]
  have hφ_le : φ s_next ≤ 0 := by
    have hex_seq : ∀ n : ℕ, ∃ u ∈ S, s_next ≤ u ∧ u ≤ s_next + 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨u, huS, hult⟩ := exists_lt_of_csInf_lt hne
        (lt_add_of_pos_right s_next (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨u, huS, csInf_le hbdd huS, hult.le⟩
    choose u huS hulo huhi using hex_seq
    have hup : Tendsto (fun n : ℕ ↦ s_next + 1 / ((n : ℝ) + 1)) atTop (𝓝 s_next) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := s_next)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hu_tend : Tendsto u atTop (𝓝 s_next) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hulo huhi
    have hcw : ContinuousWithinAt φ (Set.Ico 0 T) s_next := hφ_cont s_next ⟨hs_pos.le, hs_lt_T⟩
    have hcomp : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ s_next)) :=
      hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Eventually.of_forall fun n ↦ ⟨(huS n).1.1.le, (huS n).1.2⟩))
    exact le_of_tendsto' hcomp fun n ↦ (huS n).2
  refine ⟨s_next, ⟨hs_pos, hs_lt_T⟩, hs_le_s₁, hφ_le, fun s hs ↦ ?_⟩
  rcases hs.1.eq_or_lt with rfl | hs_gt0
  · exact hφ0
  · by_contra hle0
    exact hs.2.not_ge (csInf_le hbdd ⟨⟨hs_gt0, hs.2.trans hs_lt_T⟩, not_lt.mp hle0⟩)

private def ActivePrefixSol (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (nu θ₀ γ₀ : ℝ) (k : ℕ) (ts : ℕ → ℝ) (θhat gamma : ℝ → ℝ) : Prop :=
  ts 0 = 0 ∧
  Monotone ts ∧
  (∀ j ≥ k, ts j = ts k) ∧
  StrictMonoOn ts (Set.Iic k) ∧
  θhat 0 = θ₀ ∧
  gamma 0 = γ₀ ∧
  ContinuousOn θhat (Set.Icc 0 (ts k)) ∧
  ContinuousOn gamma (Set.Icc 0 (ts k)) ∧
  (∀ t ∈ Set.Ico 0 (ts k), HasDerivWithinAt θhat
    (zohControl c.gain ts gamma
      (fun u ↦ gradEstimate d (plantOutput m (inputFromError m d (θhat u - m.thetaStar) u)) u) t)
    (Set.Ici t) t) ∧
  IsRiccatiFilterSolOn c.omegaR
    (fun t ↦ hessianEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t)
    gamma (Set.Icc 0 (ts k)) ∧
  (∀ j < k,
    let gHat := fun u ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat u - m.thetaStar) u)) u
    practicalTriggerFunction c.sigma c.beta nu (gHat (ts (j + 1)))
      (epochError ts gamma gHat j (ts (j + 1))) ≤ 0 ∧
    ∀ t ∈ Set.Ico (ts j) (ts (j + 1)),
      0 < practicalTriggerFunction c.sigma c.beta nu (gHat t) (epochError ts gamma gHat j t))

private lemma activePrefixSol_gamma_right_deriv {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {nu θ₀ γ₀ : ℝ} {k : ℕ} {ts : ℕ → ℝ} {θhat gamma : ℝ → ℝ}
    (hP : ActivePrefixSol m d c nu θ₀ γ₀ k ts θhat gamma) {t : ℝ} (ht : t ∈ Set.Ico 0 (ts k)) :
    HasDerivWithinAt gamma
      (riccatiFilterRHS c.omegaR
        (hessianEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t)
        (gamma t)) (Set.Ici t) t :=
  ((isRiccatiFilterSolOn_iff' _ _ _ _).mp hP.2.2.2.2.2.2.2.2.2.1 t
    ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico_loc ht)

private lemma activePrefixSol_exists_mem_Ico {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {nu θ₀ γ₀ : ℝ} {k : ℕ} {ts : ℕ → ℝ} {θhat gamma : ℝ → ℝ}
    (hP : ActivePrefixSol m d c nu θ₀ γ₀ k ts θhat gamma) {t : ℝ} (ht : t ∈ Set.Ico 0 (ts k)) :
    ∃ j < k, t ∈ Set.Ico (ts j) (ts (j + 1)) := by
  classical
  have hex : ∃ n : ℕ, t < ts n := ⟨k, ht.2⟩
  have hne0 : Nat.find hex ≠ 0 := fun h0 ↦ by
    have hf := Nat.find_spec hex; rw [h0, hP.1] at hf; linarith [ht.1]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  have hjk : j < k := by
    have hle : Nat.find hex ≤ k := Nat.find_min' hex ht.2
    omega
  refine ⟨j, hjk, not_lt.mp (Nat.find_min hex ?_), by simpa only [hj] using Nat.find_spec hex⟩
  omega

private lemma activePrefixSol_trigger_nonneg {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {nu θ₀ γ₀ : ℝ} {k : ℕ} {ts : ℕ → ℝ} {θhat gamma : ℝ → ℝ}
    (hP : ActivePrefixSol m d c nu θ₀ γ₀ k ts θhat gamma) (hν : 0 < nu) :
    ∀ t ∈ Set.Icc 0 (ts k),
      let gHat := fun u ↦
        gradEstimate d (plantOutput m (inputFromError m d (θhat u - m.thetaStar) u)) u
      0 ≤ practicalTriggerFunction c.sigma c.beta nu (gHat t) (samplingError ts gamma gHat t) := by
  intro t ht gHat
  rcases ht.2.lt_or_eq with hlt | rfl
  · obtain ⟨j, hjk, hmem⟩ := activePrefixSol_exists_mem_Ico hP ⟨ht.1, hlt⟩
    rw [samplingError_eq_of_mem_Ico hP.2.1 gamma gHat hmem]
    exact ((hP.2.2.2.2.2.2.2.2.2.2 j hjk).2 t hmem).le
  · rw [samplingError_eq_of_terminal hP.2.1 gamma gHat hP.2.2.1 le_rfl, sub_self,
      practicalTriggerFunction_zero_right]
    exact add_nonneg (mul_nonneg c.sigma_pos.le (abs_nonneg _)) hν.le

private lemma activePrefixSol_ext_on_Icc {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {nu θ₀ γ₀ S : ℝ} {k : ℕ} {ts : ℕ → ℝ} {θhat gamma γ_tail : ℝ → ℝ}
    (hP : ActivePrefixSol m d c nu θ₀ γ₀ k ts θhat gamma) (hS : 0 ≤ S)
    (hγ0 : γ_tail 0 = gamma (ts k))
    (hγ_cont : ContinuousOn γ_tail (Set.Icc 0 S))
    (hγ_deriv : ∀ s ∈ Set.Icc 0 S,
      let t := ts k + s
      let g_k := gradEstimate d (plantOutput m (inputFromError m d
        (θhat (ts k) - m.thetaStar) (ts k))) (ts k)
      let u_k := -c.gain * gamma (ts k) * g_k
      let θ := θhat (ts k) + u_k * s
      let y := plantOutput m (inputFromError m d (θ - m.thetaStar) t)
      HasDerivWithinAt γ_tail (riccatiFilterRHS c.omegaR (hessianEstimate d y t) (γ_tail s))
        (Set.Icc 0 S) s) :
    let g_k := gradEstimate d (plantOutput m (inputFromError m d
      (θhat (ts k) - m.thetaStar) (ts k))) (ts k)
    let u_k := -c.gain * gamma (ts k) * g_k
    let θ_ext : ℝ → ℝ := fun t ↦ if t ≤ ts k then θhat t else θhat (ts k) + u_k * (t - ts k)
    let γ_ext : ℝ → ℝ := fun t ↦ if t ≤ ts k then gamma t else γ_tail (t - ts k)
    let gHat_ext : ℝ → ℝ := fun u ↦
      gradEstimate d (plantOutput m (inputFromError m d (θ_ext u - m.thetaStar) u)) u
    (∀ t ≤ ts k, θ_ext t = θhat t ∧ γ_ext t = gamma t) ∧
    (∀ t ≥ ts k, θ_ext t = θhat (ts k) + u_k * (t - ts k) ∧ γ_ext t = γ_tail (t - ts k)) ∧
    ContinuousOn θ_ext (Set.Icc 0 (ts k + S)) ∧
    ContinuousOn γ_ext (Set.Icc 0 (ts k + S)) ∧
    (∀ t ∈ Set.Ico 0 (ts k + S),
      HasDerivWithinAt θ_ext (zohControl c.gain ts γ_ext gHat_ext t) (Set.Ici t) t) ∧
    IsRiccatiFilterSolOn c.omegaR
      (fun t ↦ hessianEstimate d (plantOutput m (inputFromError m d (θ_ext t - m.thetaStar) t)) t)
      γ_ext (Set.Icc 0 (ts k + S)) := by
  intro g_k u_k θ_ext γ_ext gHat_ext
  have htk0 : 0 ≤ ts k := hP.1 ▸ hP.2.1 (Nat.zero_le k)
  have hle_left : ∀ t ≤ ts k, θ_ext t = θhat t ∧ γ_ext t = gamma t :=
    fun t ht ↦ ⟨ite_eq_left ht, ite_eq_left ht⟩
  have hge_right : ∀ t ≥ ts k,
      θ_ext t = θhat (ts k) + u_k * (t - ts k) ∧ γ_ext t = γ_tail (t - ts k) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hgt
    · simp [θ_ext, γ_ext, hγ0]
    · exact ⟨ite_eq_right (not_le.mpr hgt), ite_eq_right (not_le.mpr hgt)⟩
  have hθ_c : ContinuousOn θ_ext (Set.Icc 0 (ts k + S)) :=
    continuousOn_ite_le htk0 (le_add_of_nonneg_right hS) hP.2.2.2.2.2.2.1
      ((by fun_prop : Continuous fun t ↦ θhat (ts k) + u_k * (t - ts k)).continuousOn)
      (by simp)
  have hγ_c : ContinuousOn γ_ext (Set.Icc 0 (ts k + S)) :=
    continuousOn_ite_le htk0 (le_add_of_nonneg_right hS) hP.2.2.2.2.2.2.2.1
      (hγ_cont.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦
        ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩) (by rw [sub_self]; exact hγ0.symm)
  have hd_γ_left : ∀ t ∈ Set.Icc 0 (ts k),
      HasDerivWithinAt γ_ext
        (riccatiFilterRHS c.omegaR
          (hessianEstimate d (plantOutput m (inputFromError m d (θ_ext t - m.thetaStar) t)) t)
          (γ_ext t)) (Set.Icc 0 (ts k)) t := fun t ht ↦ by
    have hd0 := (isRiccatiFilterSolOn_iff' _ _ _ _).mp hP.2.2.2.2.2.2.2.2.2.1 t ht
    rw [(hle_left t ht.2).1, (hle_left t ht.2).2]
    exact hd0.congr (fun u hu ↦ (hle_left u hu.2).2) (hle_left t ht.2).2
  have hd_γ_right : ∀ t ∈ Set.Icc (ts k) (ts k + S),
      HasDerivWithinAt γ_ext
        (riccatiFilterRHS c.omegaR
          (hessianEstimate d (plantOutput m (inputFromError m d (θ_ext t - m.thetaStar) t)) t)
          (γ_ext t)) (Set.Icc (ts k) (ts k + S)) t := fun t ht ↦ by
    have hmaps : Set.MapsTo (fun u : ℝ ↦ u - ts k) (Set.Icc (ts k) (ts k + S)) (Set.Icc 0 S) :=
      fun u hu ↦ ⟨sub_nonneg.mpr hu.1, sub_le_iff_le_add'.mpr hu.2⟩
    have hd_sub : HasDerivWithinAt (fun u ↦ u - ts k) 1 (Set.Icc (ts k) (ts k + S)) t :=
      ((hasDerivAt_id' t).sub_const (ts k)).hasDerivWithinAt
    have hd_comp := (hγ_deriv (t - ts k) (hmaps ht)).comp t hd_sub hmaps
    refine (hd_comp.congr_deriv ?_).congr (fun u hu ↦ (hge_right u hu.1).2) (hge_right t ht.1).2
    rw [mul_one, add_sub_cancel, ← (hge_right t ht.1).1, ← (hge_right t ht.1).2]
  refine ⟨hle_left, hge_right, hθ_c, hγ_c, fun t ht ↦ ?_,
    (isRiccatiFilterSolOn_iff' _ _ _ _).mpr fun t ht ↦ ?_⟩
  · rcases lt_or_ge t (ts k) with hlt | hge
    · obtain ⟨j, hjk, hmem⟩ := activePrefixSol_exists_mem_Ico hP ⟨ht.1, hlt⟩
      have htsj_le : ts j ≤ ts k := hP.2.1 hjk.le
      have hzoh : zohControl c.gain ts γ_ext gHat_ext t =
          zohControl c.gain ts gamma
            (fun u ↦ gradEstimate d (plantOutput m (inputFromError m d
              (θhat u - m.thetaStar) u)) u) t := by
        rw [zohControl_eq_of_mem_Ico hP.2.1 γ_ext gHat_ext hmem,
          zohControl_eq_of_mem_Ico hP.2.1 gamma _ hmem]
        simp only [gHat_ext, (hle_left (ts j) htsj_le).1, (hle_left (ts j) htsj_le).2]
      have hnhds : Set.Iio (ts k) ∈ 𝓝[≥] t :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt)
      rw [hzoh]
      exact (hP.2.2.2.2.2.2.2.2.1 t ⟨ht.1, hlt⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun u hu ↦ (hle_left u (le_of_lt hu)).1)
        (hle_left t hlt.le).1
    · have hzoh : zohControl c.gain ts γ_ext gHat_ext t = u_k := by
        rw [zohControl_apply, ts_samplingEpoch_of_terminal hP.2.1 hP.2.2.1 hge]
        simp only [u_k, g_k, gHat_ext, (hle_left (ts k) le_rfl).1, (hle_left (ts k) le_rfl).2]
      rw [hzoh]
      have hd := (((hasDerivAt_id' t).sub_const (ts k)).const_mul u_k).const_add (θhat (ts k))
      exact (hd.hasDerivWithinAt.congr_deriv (by ring)).congr
        (fun u hu ↦ (hge_right u (hge.trans hu)).1) (hge_right t hge).1
  · rcases lt_trichotomy t (ts k) with hlt | rfl | hgt
    · exact (hd_γ_left t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
        (icc_left_mem_nhdsWithin_Icc_loc hlt)
    · rw [← Set.Icc_union_Icc_eq_Icc htk0 (le_add_of_nonneg_right hS)]
      exact (hd_γ_left (ts k) ⟨htk0, le_rfl⟩).union
        (hd_γ_right (ts k) ⟨le_rfl, le_add_of_nonneg_right hS⟩)
    · exact (hd_γ_right t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
        (icc_right_mem_nhdsWithin_Icc_loc hgt)

private noncomputable def practicalMinDwell (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (nu R : ℝ) : ℝ :=
  let Y_max := |m.qStar| + (|m.hStar| / 2) * (R + d.amp) ^ 2
  let G_max := d.amp * Y_max
  let Γ_max := |1 / m.hStar| + R
  let U_max := c.gain * Γ_max * G_max
  let H_max := (8 / d.amp ^ 2) * Y_max
  let D_γ := c.omegaR * Γ_max + c.omegaR * H_max * Γ_max ^ 2
  let D_y := |m.hStar| * (R + d.amp) * (U_max + d.amp * d.omega)
  let D_g := d.amp * d.omega * Y_max + d.amp * D_y
  let L_p := D_γ * G_max + Γ_max * D_g
  nu / (c.beta * (L_p + 1))

private lemma practicalMinDwell_pos (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    {nu R : ℝ} (hν : 0 < nu) (hR : 0 < R) :
    0 < practicalMinDwell m d c nu R := by
  dsimp [practicalMinDwell]
  have ha := d.amp_pos; have hω := d.omega_pos
  have hK := c.gain_pos; have hωr := c.omegaR_pos; have hβ := c.beta_pos
  positivity

private lemma activePrefixSol_dwell_step_ge {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {nu R δ θ₀ γ₀ : ℝ} {k : ℕ} {ts : ℕ → ℝ} {θhat gamma : ℝ → ℝ}
    (hR : 0 < R) (hδ1 : δ < 1) (hRh : R * |m.hStar| ≤ δ) (hν : 0 < nu)
    (h_small :
      let L := Real.log 2 / theorem1DecayRate d c δ
      let M_e := practicalSamplingBallErrorBound m d c nu R
      4 * theorem1WindowResidual m d c R δ M_e (L * M_e) < R)
    (hx₀ : ‖reducedFastState (θ₀ - m.thetaStar) γ₀ -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2)
    (hP : ActivePrefixSol m d c nu θ₀ γ₀ (k + 1) ts θhat gamma) :
    practicalMinDwell m d c nu R ≤ ts (k + 1) - ts k := by
  have ht1_nn : 0 ≤ ts (k + 1) := hP.1 ▸ hP.2.1 (Nat.zero_le (k + 1))
  have hlt_step : ts k < ts (k + 1) :=
    hP.2.2.2.1 (Set.mem_Iic.mpr (Nat.le_succ k)) (Set.mem_Iic.mpr le_rfl) (Nat.lt_succ_self k)
  have hball_all : ∀ t ∈ Set.Icc 0 (ts (k + 1)),
      ‖reducedFastState (θhat t - m.thetaStar) (gamma t) -
          reducedFastState 0 (1 / m.hStar)‖ ≤ R := fun t ht ↦
    (practicalClosedLoop_ball_invariant_on_Icc ht1_nn hR hδ1 hRh hν.le
      hP.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.1
      hP.2.2.2.2.2.2.2.2.1 (fun u hu ↦ activePrefixSol_gamma_right_deriv hP hu)
      hP.1 hP.2.1 (Or.inl ⟨k + 1, hP.2.2.1⟩)
      (activePrefixSol_trigger_nonneg hP hν) h_small
      (by simpa [hP.2.2.2.2.1, hP.2.2.2.2.2.1] using hx₀) t ht).1
  let Y_max := |m.qStar| + (|m.hStar| / 2) * (R + d.amp) ^ 2
  let G_max := d.amp * Y_max
  let Γ_max := |1 / m.hStar| + R
  let U_max := c.gain * Γ_max * G_max
  let H_max := (8 / d.amp ^ 2) * Y_max
  let D_γ := c.omegaR * Γ_max + c.omegaR * H_max * Γ_max ^ 2
  let D_y := |m.hStar| * (R + d.amp) * (U_max + d.amp * d.omega)
  let D_g := d.amp * d.omega * Y_max + d.amp * D_y
  let L_p := D_γ * G_max + Γ_max * D_g
  have ha_pos := d.amp_pos; have hω_pos := d.omega_pos
  have hY_nn : 0 ≤ Y_max := by dsimp [Y_max]; positivity
  have hG_nn : 0 ≤ G_max := by dsimp [G_max]; positivity
  have hΓ_nn : 0 ≤ Γ_max := by dsimp [Γ_max]; positivity
  have hU_nn : 0 ≤ U_max := by dsimp [U_max]; have := c.gain_pos.le; positivity
  have hLp_nn : 0 ≤ L_p := by
    dsimp [L_p, D_γ, H_max, D_g, D_y]
    have := c.omegaR_pos.le; positivity
  have hpt_bds : ∀ t ∈ Set.Icc 0 (ts (k + 1)),
      |θhat t - m.thetaStar| ≤ R ∧ |gamma t| ≤ Γ_max ∧
      |plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)| ≤ Y_max ∧
      |gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t| ≤ G_max :=
    fun t ht ↦ by
      have hb := hball_all t ht
      have h0 := PiLp.norm_apply_le (reducedFastState (θhat t - m.thetaStar) (gamma t) -
        reducedFastState 0 (1 / m.hStar)) 0
      have h1 := PiLp.norm_apply_le (reducedFastState (θhat t - m.thetaStar) (gamma t) -
        reducedFastState 0 (1 / m.hStar)) 1
      have hθ : |θhat t - m.thetaStar| ≤ R := by
        simpa only [PiLp.sub_apply, reducedFastState_zero, sub_zero, Real.norm_eq_abs] using
          h0.trans hb
      have hγ_sub : |gamma t - 1 / m.hStar| ≤ R := by
        simpa only [PiLp.sub_apply, reducedFastState_one, Real.norm_eq_abs] using h1.trans hb
      have hγ : |gamma t| ≤ Γ_max := by
        have htri := abs_sub_le (gamma t) (1 / m.hStar) 0
        rw [sub_zero, sub_zero] at htri
        dsimp [Γ_max]; linarith
      have hdith : |d.amp * Real.sin (d.omega * t)| ≤ d.amp := by
        rw [abs_mul, abs_of_pos ha_pos]
        exact mul_le_of_le_one_right ha_pos.le (Real.abs_sin_le_one _)
      have hinp : |(θhat t - m.thetaStar) + d.amp * Real.sin (d.omega * t)| ≤ R + d.amp :=
        (abs_add_le _ _).trans (add_le_add hθ hdith)
      have hy : |plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)| ≤ Y_max := by
        rw [plantOutput_apply, inputFromError_apply, add_sub_cancel_right]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hinp 2)
          (div_nonneg (abs_nonneg _) (by norm_num))
      have hg : |gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t| ≤
          G_max := by
        rw [gradEstimate_apply, mul_assoc, abs_mul, abs_mul, abs_of_pos ha_pos]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)) ha_pos.le).trans
          (mul_le_mul_of_nonneg_left hy ha_pos.le)
      exact ⟨hθ, hγ, hy, hg⟩
  let gHat : ℝ → ℝ := fun u ↦
    gradEstimate d (plantOutput m (inputFromError m d (θhat u - m.thetaStar) u)) u
  let p : ℝ → ℝ := fun u ↦ gamma u * gHat u
  have htk0 : 0 ≤ ts k := hP.1 ▸ hP.2.1 (Nat.zero_le k)
  have hsub_Icc : Set.Icc (ts k) (ts (k + 1)) ⊆ Set.Icc 0 (ts (k + 1)) :=
    Set.Icc_subset_Icc_left htk0
  have hg_cont : ContinuousOn gHat (Set.Icc (ts k) (ts (k + 1))) := by
    have hθc := hP.2.2.2.2.2.2.1.mono hsub_Icc
    simp only [gHat, gradEstimate_apply, plantOutput_apply, inputFromError_apply]
    have hsin : ContinuousOn (fun t ↦ Real.sin (d.omega * t)) (Set.Icc (ts k) (ts (k + 1))) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    exact (continuousOn_const.mul hsin).mul
      (continuousOn_const.add (continuousOn_const.mul
        (ContinuousOn.pow ((((hθc.sub continuousOn_const).add
          (continuousOn_const.mul hsin)).add continuousOn_const).sub continuousOn_const) 2)))
  have hp_cont : ContinuousOn p (Set.Icc (ts k) (ts (k + 1))) :=
    (hP.2.2.2.2.2.2.2.1.mono hsub_Icc).mul hg_cont
  let u_k := -c.gain * gamma (ts k) * gHat (ts k)
  have huk_bd : |u_k| ≤ U_max := by
    obtain ⟨_, hγk, _, hgk⟩ := hpt_bds (ts k) ⟨htk0, hlt_step.le⟩
    dsimp [u_k, U_max]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos c.gain_pos, mul_assoc, mul_assoc c.gain]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hγk hgk (abs_nonneg _) hΓ_nn) c.gain_pos.le
  let y_fn : ℝ → ℝ := fun t ↦ plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)
  let hHat_fn : ℝ → ℝ := fun t ↦ hessianEstimate d (y_fn t) t
  let γ_d_fn : ℝ → ℝ := fun t ↦ riccatiFilterRHS c.omegaR (hHat_fn t) (gamma t)
  let y_d_fn : ℝ → ℝ := fun t ↦
    m.hStar * ((θhat t - m.thetaStar) + d.amp * Real.sin (d.omega * t)) *
      (u_k + d.amp * d.omega * Real.cos (d.omega * t))
  let g_d_fn : ℝ → ℝ := fun t ↦
    d.amp * d.omega * Real.cos (d.omega * t) * y_fn t +
      d.amp * Real.sin (d.omega * t) * y_d_fn t
  let p_d_fn : ℝ → ℝ := fun t ↦ γ_d_fn t * gHat t + gamma t * g_d_fn t
  have hp_deriv : ∀ t ∈ Set.Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt p (p_d_fn t) (Set.Ici t) t ∧ ‖p_d_fn t‖ ≤ L_p := fun t ht ↦ by
    have ht_all : t ∈ Set.Ico 0 (ts (k + 1)) := ⟨htk0.trans ht.1, ht.2⟩
    obtain ⟨hθ_t, hγ_t, hy_t, hg_t⟩ := hpt_bds t ⟨ht_all.1, ht_all.2.le⟩
    have hd_θ : HasDerivWithinAt θhat u_k (Set.Ici t) t := by
      have hd := hP.2.2.2.2.2.2.2.2.1 t ht_all
      rwa [zohControl_eq_of_mem_Ico hP.2.1 gamma gHat ht] at hd
    have hd_sin : HasDerivWithinAt (fun u ↦ d.amp * Real.sin (d.omega * u))
        (d.amp * d.omega * Real.cos (d.omega * t)) (Set.Ici t) t :=
      (((Real.hasDerivAt_sin (d.omega * t)).comp t
        ((hasDerivAt_id' t).const_mul d.omega)).const_mul d.amp).hasDerivWithinAt.congr_deriv
        (by ring)
    have hd_inp : HasDerivWithinAt
        (fun u ↦ (θhat u - m.thetaStar) + d.amp * Real.sin (d.omega * u))
        (u_k + d.amp * d.omega * Real.cos (d.omega * t)) (Set.Ici t) t :=
      (hd_θ.sub_const m.thetaStar).add hd_sin
    have hd_y : HasDerivWithinAt y_fn (y_d_fn t) (Set.Ici t) t := by
      have heq : y_fn = fun u ↦
          m.qStar +
            (m.hStar / 2) * ((θhat u - m.thetaStar) + d.amp * Real.sin (d.omega * u)) ^ 2 := by
        ext u; simp [y_fn, plantOutput_apply, inputFromError_apply]
      rw [heq]
      exact (((hd_inp.pow 2).const_mul (m.hStar / 2)).const_add m.qStar).congr_deriv
        (by dsimp [y_d_fn]; ring)
    have hd_g : HasDerivWithinAt gHat (g_d_fn t) (Set.Ici t) t := by
      have heq : gHat = fun u ↦ (d.amp * Real.sin (d.omega * u)) * y_fn u := by
        ext u; simp [gHat, y_fn, gradEstimate_apply]
      rw [heq]
      exact (hd_sin.mul hd_y).congr_deriv rfl
    have hd_γ : HasDerivWithinAt gamma (γ_d_fn t) (Set.Ici t) t :=
      activePrefixSol_gamma_right_deriv hP ht_all
    refine ⟨hd_γ.mul hd_g, ?_⟩
    rw [Real.norm_eq_abs]
    have hh_bd : |hHat_fn t| ≤ H_max := by
      dsimp only [hHat_fn, H_max]
      rw [hessianEstimate_apply, mul_assoc, abs_mul, abs_neg, abs_div,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), abs_pow, abs_of_pos ha_pos, abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hy_t)
        (by positivity)
    have hγd_bd : |γ_d_fn t| ≤ D_γ := by
      dsimp [γ_d_fn, D_γ]
      rw [riccatiFilterRHS_eq']
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos c.omegaR_pos]
        exact mul_le_mul_of_nonneg_left hγ_t c.omegaR_pos.le
      · rw [abs_mul, abs_mul, abs_of_pos c.omegaR_pos, abs_pow, mul_assoc, mul_assoc c.omegaR]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hh_bd (pow_le_pow_left₀ (abs_nonneg _) hγ_t 2) (by positivity)
            (by dsimp [H_max]; positivity)) c.omegaR_pos.le
    have hyd_bd : |y_d_fn t| ≤ D_y := by
      dsimp [y_d_fn, D_y]
      rw [abs_mul, abs_mul]
      have hinp_bd : |(θhat t - m.thetaStar) + d.amp * Real.sin (d.omega * t)| ≤ R + d.amp := by
        refine (abs_add_le _ _).trans (add_le_add hθ_t ?_)
        rw [abs_mul, abs_of_pos ha_pos]
        exact mul_le_of_le_one_right ha_pos.le (Real.abs_sin_le_one _)
      have hvel_bd : |u_k + d.amp * d.omega * Real.cos (d.omega * t)| ≤ U_max + d.amp * d.omega :=
        (abs_add_le _ _).trans (add_le_add huk_bd (by
          rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hω_pos]
          exact mul_le_of_le_one_right (mul_pos ha_pos hω_pos).le (Real.abs_cos_le_one _)))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hinp_bd (abs_nonneg _)) hvel_bd
        (abs_nonneg _) (by positivity)
    have hgd_bd : |g_d_fn t| ≤ D_g := by
      dsimp [g_d_fn, D_g]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hω_pos]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (mul_pos ha_pos hω_pos).le (Real.abs_cos_le_one _))
          (abs_nonneg _) |>.trans (mul_le_mul_of_nonneg_left hy_t (mul_pos ha_pos hω_pos).le)
      · rw [abs_mul, abs_mul, abs_of_pos ha_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans hyd_bd) ha_pos.le
    dsimp [p_d_fn, L_p]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine mul_le_mul hγd_bd hg_t (abs_nonneg _) ?_
      dsimp [D_γ, H_max]
      have := c.omegaR_pos.le
      positivity
    · rw [abs_mul]; exact mul_le_mul hγ_t hgd_bd (abs_nonneg _) hΓ_nn
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hp_cont
    (fun t ht ↦ (hp_deriv t ht).1) (fun t ht ↦ (hp_deriv t ht).2) (ts (k + 1))
    ⟨hlt_step.le, le_rfl⟩
  rw [Real.norm_eq_abs, abs_sub_comm] at hmvt
  have htrig_end := (hP.2.2.2.2.2.2.2.2.2.2 k (Nat.lt_succ_self k)).1
  rw [practicalTriggerFunction_apply, epochError_apply] at htrig_end
  have hnu_le : nu ≤ c.beta * |p (ts k) - p (ts (k + 1))| := by
    have := mul_nonneg c.sigma_pos.le (abs_nonneg (gHat (ts (k + 1))))
    dsimp [p]
    linarith
  have hstep_pos : 0 < ts (k + 1) - ts k := sub_pos.mpr hlt_step
  have hchain : nu ≤ (ts (k + 1) - ts k) * (c.beta * (L_p + 1)) := by
    calc nu ≤ c.beta * |p (ts k) - p (ts (k + 1))| := hnu_le
      _ ≤ c.beta * (L_p * (ts (k + 1) - ts k)) :=
          mul_le_mul_of_nonneg_left hmvt c.beta_pos.le
      _ ≤ c.beta * ((L_p + 1) * (ts (k + 1) - ts k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) hstep_pos.le) c.beta_pos.le
      _ = (ts (k + 1) - ts k) * (c.beta * (L_p + 1)) := by ring
  change nu / (c.beta * (L_p + 1)) ≤ ts (k + 1) - ts k
  exact (div_le_iff₀ (mul_pos c.beta_pos (by linarith [hLp_nn]))).mpr hchain

private def PrefixOrGlobal (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (nu θ₀ γ₀ : ℝ) (k : ℕ) (ts : ℕ → ℝ) (θhat gamma : ℝ → ℝ) : Prop :=
  ActivePrefixSol m d c nu θ₀ γ₀ k ts θhat gamma ∨
    (θhat 0 = θ₀ ∧ gamma 0 = γ₀ ∧ IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts)

private lemma step_prefixOrGlobal {m : ExtremumMap} {d : DitherSignal} {c : NewtonController}
    {nu R δ θ₀ γ₀ : ℝ} (hR : 0 < R) (hδ1 : δ < 1) (hRh : R * |m.hStar| ≤ δ) (hν : 0 < nu)
    (h_small :
      let L := Real.log 2 / theorem1DecayRate d c δ
      let M_e := practicalSamplingBallErrorBound m d c nu R
      4 * theorem1WindowResidual m d c R δ M_e (L * M_e) < R)
    (hx₀ : ‖reducedFastState (θ₀ - m.thetaStar) γ₀ -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2)
    (k : ℕ) {ts : ℕ → ℝ} {θhat gamma : ℝ → ℝ}
    (hcur : PrefixOrGlobal m d c nu θ₀ γ₀ k ts θhat gamma) :
    ∃ (ts' : ℕ → ℝ) (θhat' gamma' : ℝ → ℝ),
      PrefixOrGlobal m d c nu θ₀ γ₀ (k + 1) ts' θhat' gamma' ∧
      (ActivePrefixSol m d c nu θ₀ γ₀ k ts θhat gamma →
        (∀ j ≤ k, ts' j = ts j) ∧
        ∀ t ≤ ts k, θhat' t = θhat t ∧ gamma' t = gamma t) := by
  classical
  rcases hcur with hP | ⟨hθ0, hγ0, hglob⟩
  · let t_k := ts k
    have htk0 : 0 ≤ t_k := hP.1 ▸ hP.2.1 (Nat.zero_le k)
    let g_k := gradEstimate d (plantOutput m (inputFromError m d
      (θhat t_k - m.thetaStar) t_k)) t_k
    let u_k := -c.gain * gamma t_k * g_k
    let w : ℝ × ℝ → ℝ × ℝ := fun z ↦
      let t := t_k + z.1
      let θ := θhat t_k + u_k * z.1
      let y := plantOutput m (inputFromError m d (θ - m.thetaStar) t)
      ((1 : ℝ), riccatiFilterRHS c.omegaR (hessianEstimate d y t) z.2)
    have hw_smooth : ContDiff ℝ 1 w := by
      simp only [w, plantOutput_apply, inputFromError_apply, hessianEstimate_apply,
        riccatiFilterRHS_eq']
      fun_prop
    have hw_lip : LocallyLipschitzOn Set.univ w := hw_smooth.locallyLipschitz.locallyLipschitzOn
    have hv1_lip : LocallyLipschitzOn Set.univ (fun _ : ℝ ↦ (1 : ℝ)) :=
      (contDiff_const (𝕜 := ℝ) (n := 1)).locallyLipschitz.locallyLipschitzOn
    rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hw_lip
        (Set.mem_univ ((0 : ℝ), gamma t_k)) with
      ⟨z, hz, _⟩ | ⟨T_max, hT_pos, z, _, hz, _, hexit⟩
    · have hz1 : ODE.IsGlobalForwardODESol (fun _ : ℝ ↦ (1 : ℝ)) Set.univ 0 (fun s ↦ (z s).1) :=
        ⟨congrArg Prod.fst hz.apply_zero, fun _ _ ↦ trivial,
          fun s hs ↦ (hz.hasDerivWithinAt hs).fst⟩
      have hid1 : ODE.IsGlobalForwardODESol (fun _ : ℝ ↦ (1 : ℝ)) Set.univ 0 id :=
        ⟨rfl, fun _ _ ↦ trivial, fun s _ ↦ (hasDerivAt_id' s).hasDerivWithinAt⟩
      have htime : ∀ s ∈ Set.Ici 0, (z s).1 = s :=
        ODE.eqOn_Ici_of_locallyLipschitzOn hv1_lip hz1 hid1
      let γ_tail : ℝ → ℝ := fun s ↦ (z s).2
      have hγ_tail0 : γ_tail 0 = gamma t_k := congrArg Prod.snd hz.apply_zero
      have hγ_tail_cont : ContinuousOn γ_tail (Set.Ici 0) :=
        continuous_snd.comp_continuousOn hz.continuousOn
      have hγ_tail_d : ∀ (S : ℝ), 0 ≤ S → ∀ s ∈ Set.Icc 0 S,
          let t := t_k + s
          let θ := θhat t_k + u_k * s
          let y := plantOutput m (inputFromError m d (θ - m.thetaStar) t)
          HasDerivWithinAt γ_tail (riccatiFilterRHS c.omegaR (hessianEstimate d y t) (γ_tail s))
            (Set.Icc 0 S) s := fun S hS s hs ↦ by
        have hd2 : HasDerivWithinAt γ_tail (w (z s)).2 (Set.Icc 0 S) s :=
          ((hz.restrict_Icc hS).hasDerivWithinAt hs).snd
        exact hd2.congr_deriv (by dsimp [w, γ_tail]; rw [htime s hs.1])
      let θ_ext : ℝ → ℝ := fun t ↦ if t ≤ t_k then θhat t else θhat t_k + u_k * (t - t_k)
      let γ_ext : ℝ → ℝ := fun t ↦ if t ≤ t_k then gamma t else γ_tail (t - t_k)
      let gHat_ext : ℝ → ℝ := fun u ↦
        gradEstimate d (plantOutput m (inputFromError m d (θ_ext u - m.thetaStar) u)) u
      have hext_Icc : ∀ S ≥ 0,
          (∀ t ≤ t_k, θ_ext t = θhat t ∧ γ_ext t = gamma t) ∧
          (∀ t ≥ t_k, θ_ext t = θhat t_k + u_k * (t - t_k) ∧ γ_ext t = γ_tail (t - t_k)) ∧
          ContinuousOn θ_ext (Set.Icc 0 (t_k + S)) ∧
          ContinuousOn γ_ext (Set.Icc 0 (t_k + S)) ∧
          (∀ t ∈ Set.Ico 0 (t_k + S),
            HasDerivWithinAt θ_ext (zohControl c.gain ts γ_ext gHat_ext t) (Set.Ici t) t) ∧
          IsRiccatiFilterSolOn c.omegaR
            (fun t ↦ hessianEstimate d
              (plantOutput m (inputFromError m d (θ_ext t - m.thetaStar) t)) t)
            γ_ext (Set.Icc 0 (t_k + S)) := fun S hS ↦
        activePrefixSol_ext_on_Icc hP hS hγ_tail0
          (hγ_tail_cont.mono Set.Icc_subset_Ici_self) (hγ_tail_d S hS)
      have hle_left : ∀ t ≤ t_k, θ_ext t = θhat t ∧ γ_ext t = gamma t := (hext_Icc 0 le_rfl).1
      have hθ_c_glob : ContinuousOn θ_ext (Set.Ici 0) := fun t ht ↦ by
        have ht0 : 0 ≤ t := ht
        have hnhds : Set.Icc 0 (t_k + (t + 1)) ∈ 𝓝[Set.Ici 0] t :=
          icc_mem_nhdsWithin_Ici_zero (by linarith)
        exact ((hext_Icc (t + 1) (by linarith)).2.2.1 t
          ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hnhds
      have hγ_c_glob : ContinuousOn γ_ext (Set.Ici 0) := fun t ht ↦ by
        have ht0 : 0 ≤ t := ht
        have hnhds : Set.Icc 0 (t_k + (t + 1)) ∈ 𝓝[Set.Ici 0] t :=
          icc_mem_nhdsWithin_Ici_zero (by linarith)
        exact ((hext_Icc (t + 1) (by linarith)).2.2.2.1 t
          ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hnhds
      let φ : ℝ → ℝ := fun s ↦ practicalTriggerFunction c.sigma c.beta nu
        (gHat_ext (t_k + s)) (epochError ts γ_ext gHat_ext k (t_k + s))
      have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
        have hg_c : ContinuousOn gHat_ext (Set.Ici 0) := by
          simp only [gHat_ext, gradEstimate_apply, plantOutput_apply, inputFromError_apply]
          have hsin : ContinuousOn (fun t ↦ Real.sin (d.omega * t)) (Set.Ici 0) :=
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
          exact (continuousOn_const.mul hsin).mul
            (continuousOn_const.add (continuousOn_const.mul
              (ContinuousOn.pow ((((hθ_c_glob.sub continuousOn_const).add
                (continuousOn_const.mul hsin)).add continuousOn_const).sub continuousOn_const) 2)))
        have hmap : Set.MapsTo (fun s : ℝ ↦ t_k + s) (Set.Ici 0) (Set.Ici 0) :=
          fun s hs ↦ add_nonneg htk0 hs
        have hc_g : ContinuousOn (fun s ↦ gHat_ext (t_k + s)) (Set.Ici 0) :=
          hg_c.comp (continuousOn_const.add continuousOn_id) hmap
        have hc_γ : ContinuousOn (fun s ↦ γ_ext (t_k + s)) (Set.Ici 0) :=
          hγ_c_glob.comp (continuousOn_const.add continuousOn_id) hmap
        simp only [φ, practicalTriggerFunction_apply, epochError_apply]
        exact ((continuousOn_const.mul hc_g.abs).add continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_const.sub (hc_γ.mul hc_g)).abs)
      have hφ0 : 0 < φ 0 := by
        simp only [φ, add_zero, epochError_apply, t_k, sub_self,
          practicalTriggerFunction_zero_right]
        exact add_pos_of_nonneg_of_pos (mul_nonneg c.sigma_pos.le (abs_nonneg _)) hν
      by_cases hne_φ : {s : ℝ | 0 < s ∧ φ s ≤ 0}.Nonempty
      · obtain ⟨s₁, hs₁_pos, hφ_s₁⟩ := hne_φ
        obtain ⟨s_next, hs_next_ioo, _, hφ_le, hφ_pos⟩ :=
          first_crossing_of_continuousOn (T := s₁ + 1) ⟨hs₁_pos, by linarith⟩
            (hφ_cont.mono Set.Ico_subset_Ici_self) hφ0 hφ_s₁
        let ts' : ℕ → ℝ := fun j ↦ if j ≤ k then ts j else t_k + s_next
        have hts'_le : ∀ j ≤ k, ts' j = ts j := fun j hj ↦ ite_eq_left hj
        have hts'_k1 : ts' (k + 1) = t_k + s_next := ite_eq_right (Nat.not_succ_le_self k)
        have hmono' : Monotone ts' := fun a b hab ↦ by
          dsimp [ts']; split_ifs with ha hb hb
          · exact hP.2.1 hab
          · exact (hP.2.1 ha).trans (le_add_of_nonneg_right hs_next_ioo.1.le)
          · omega
          · exact le_rfl
        refine ⟨ts', θ_ext, γ_ext, Or.inl ?_, fun _ ↦ ⟨hts'_le, hle_left⟩⟩
        refine ⟨by rw [hts'_le 0 (Nat.zero_le k), hP.1], hmono',
          fun j hj ↦ by rw [hts'_k1]; exact ite_eq_right (by omega), ?_,
          by rw [(hle_left 0 htk0).1, hP.2.2.2.2.1],
          by rw [(hle_left 0 htk0).2, hP.2.2.2.2.2.1],
          by rw [hts'_k1]; exact (hext_Icc s_next hs_next_ioo.1.le).2.2.1,
          by rw [hts'_k1]; exact (hext_Icc s_next hs_next_ioo.1.le).2.2.2.1,
          ?_, by rw [hts'_k1]; exact (hext_Icc s_next hs_next_ioo.1.le).2.2.2.2.2, ?_⟩
        · intro a ha b hb hab
          by_cases hbk : b ≤ k
          · rw [hts'_le a (hab.le.trans hbk), hts'_le b hbk]
            exact hP.2.2.2.1 (hab.le.trans hbk) hbk hab
          · have hbeq : b = k + 1 := by change b ≤ k + 1 at hb; omega
            subst hbeq
            rw [hts'_le a (Nat.le_of_lt_succ hab), hts'_k1]
            exact (hP.2.1 (Nat.le_of_lt_succ hab)).trans_lt
              (lt_add_of_pos_right t_k hs_next_ioo.1)
        · rw [hts'_k1]
          intro t ht
          have hd := (hext_Icc s_next hs_next_ioo.1.le).2.2.2.2.1 t ht
          have hzoh_eq : zohControl c.gain ts' γ_ext gHat_ext t =
              zohControl c.gain ts γ_ext gHat_ext t := by
            rcases lt_or_ge t t_k with hlt | hge
            · obtain ⟨j, hjk, hmem⟩ := activePrefixSol_exists_mem_Ico hP ⟨ht.1, hlt⟩
              have hmem' : t ∈ Set.Ico (ts' j) (ts' (j + 1)) := by
                rwa [hts'_le j hjk.le, hts'_le (j + 1) hjk]
              rw [zohControl_eq_of_mem_Ico hmono' γ_ext gHat_ext hmem',
                zohControl_eq_of_mem_Ico hP.2.1 γ_ext gHat_ext hmem, hts'_le j hjk.le]
            · have hmem' : t ∈ Set.Ico (ts' k) (ts' (k + 1)) := by
                rw [hts'_le k le_rfl, hts'_k1]; exact ⟨hge, ht.2⟩
              rw [zohControl_eq_of_mem_Ico hmono' γ_ext gHat_ext hmem', zohControl_apply,
                ts_samplingEpoch_of_terminal hP.2.1 hP.2.2.1 hge, hts'_le k le_rfl]
          rwa [hzoh_eq]
        · intro j hj
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | rfl
          · obtain ⟨hend, hico⟩ := hP.2.2.2.2.2.2.2.2.2.2 j hjk
            have htsj : ts' j = ts j := hts'_le j hjk.le
            have htsj1 : ts' (j + 1) = ts (j + 1) := hts'_le (j + 1) hjk
            have hj_le_k : ts j ≤ t_k := hP.2.1 hjk.le
            have hj1_le_k : ts (j + 1) ≤ t_k := hP.2.1 hjk
            refine ⟨?_, fun t ht ↦ ?_⟩
            · rw [htsj1, epochError_apply, htsj]
              simpa only [epochError_apply, gHat_ext, (hle_left (ts j) hj_le_k).1,
                (hle_left (ts j) hj_le_k).2, (hle_left (ts (j + 1)) hj1_le_k).1,
                (hle_left (ts (j + 1)) hj1_le_k).2] using hend
            · rw [htsj, htsj1] at ht
              have ht_le_k : t ≤ t_k := ht.2.le.trans hj1_le_k
              rw [epochError_apply, htsj]
              simpa only [epochError_apply, gHat_ext, (hle_left (ts j) hj_le_k).1,
                (hle_left (ts j) hj_le_k).2, (hle_left t ht_le_k).1,
                (hle_left t ht_le_k).2] using hico t ht
          · rw [hts'_le j le_rfl, hts'_k1]
            refine ⟨?_, fun t ht ↦ ?_⟩
            · rw [epochError_apply, hts'_le j le_rfl]
              simpa only [φ, epochError_apply] using hφ_le
            · have hs_mem : t - t_k ∈ Set.Ico 0 s_next :=
                ⟨sub_nonneg.mpr ht.1, sub_lt_iff_lt_add'.mpr ht.2⟩
              have hpos := hφ_pos (t - t_k) hs_mem
              rw [epochError_apply, hts'_le j le_rfl]
              simpa only [φ, epochError_apply, add_sub_cancel] using hpos
      · have hemp_φ : ∀ s > 0, 0 < φ s := fun s hs ↦
          not_le.mp fun hle ↦ hne_φ ⟨s, hs, hle⟩
        refine ⟨ts, θ_ext, γ_ext, Or.inr ⟨by rw [(hle_left 0 htk0).1, hP.2.2.2.2.1],
          by rw [(hle_left 0 htk0).2, hP.2.2.2.2.2.1], ?_⟩,
          fun _ ↦ ⟨fun _ _ ↦ rfl, hle_left⟩⟩
        refine ⟨hθ_c_glob, fun t ht ↦ ?_,
          (isRiccatiFilterSolOn_iff' _ _ _ _).mpr fun t ht ↦ ?_, ?_⟩
        · exact (hext_Icc (t + 1) (by linarith)).2.2.2.2.1 t ⟨ht, by linarith⟩
        · have ht0 : 0 ≤ t := ht
          have hd := (isRiccatiFilterSolOn_iff' _ _ _ _).mp
            (hext_Icc (t + 1) (by linarith)).2.2.2.2.2 t ⟨ht0, by linarith⟩
          exact hd.mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_Ici_zero (by linarith))
        · refine ⟨hP.1, hP.2.1, fun j ↦ ?_, fun j t ht ↦ ?_⟩
          · rcases lt_or_ge j k with hjk | hge
            · obtain ⟨hend, hico⟩ := hP.2.2.2.2.2.2.2.2.2.2 j hjk
              have hj_le_k : ts j ≤ t_k := hP.2.1 hjk.le
              have hj1_le_k : ts (j + 1) ≤ t_k := hP.2.1 hjk
              let S_j := {t : ℝ | ts j < t ∧ practicalTriggerFunction c.sigma c.beta nu
                (gHat_ext t) (epochError ts γ_ext gHat_ext j t) ≤ 0}
              have hj1_mem : ts (j + 1) ∈ S_j := by
                refine ⟨hP.2.2.2.1 hjk.le hjk (Nat.lt_succ_self j), ?_⟩
                simpa only [epochError_apply, gHat_ext, (hle_left (ts j) hj_le_k).1,
                  (hle_left (ts j) hj_le_k).2, (hle_left (ts (j + 1)) hj1_le_k).1,
                  (hle_left (ts (j + 1)) hj1_le_k).2] using hend
              have hlb : ∀ u ∈ S_j, ts (j + 1) ≤ u := fun u hu ↦ by
                by_contra hlt
                have hu_ico : u ∈ Set.Ico (ts j) (ts (j + 1)) := ⟨hu.1.le, not_le.mp hlt⟩
                have hu_le_k : u ≤ t_k := hu_ico.2.le.trans hj1_le_k
                have hpos := hico u hu_ico
                have hpos' : 0 < practicalTriggerFunction c.sigma c.beta nu
                    (gHat_ext u) (epochError ts γ_ext gHat_ext j u) := by
                  simpa only [epochError_apply, gHat_ext, (hle_left (ts j) hj_le_k).1,
                    (hle_left (ts j) hj_le_k).2, (hle_left u hu_le_k).1,
                    (hle_left u hu_le_k).2] using hpos
                linarith [hu.2]
              exact ⟨fun he ↦ False.elim (Set.notMem_empty (ts (j + 1)) (he ▸ hj1_mem)),
                fun _ ↦ ⟨hj1_mem.1, (le_antisymm (csInf_le ⟨ts (j + 1), hlb⟩ hj1_mem)
                  (le_csInf ⟨ts (j + 1), hj1_mem⟩ hlb)).symm⟩⟩
            · have htsj : ts j = t_k := hP.2.2.1 j hge
              have htsj1 : ts (j + 1) = t_k := hP.2.2.1 (j + 1) (Nat.le_succ_of_le hge)
              have hemp : {t : ℝ | ts j < t ∧ practicalTriggerFunction c.sigma c.beta nu
                  (gHat_ext t) (epochError ts γ_ext gHat_ext j t) ≤ 0} = ∅ := by
                ext t
                simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
                intro hgt
                rw [htsj] at hgt
                have hpos := hemp_φ (t - t_k) (sub_pos.mpr hgt)
                simpa only [φ, epochError_apply, htsj, add_sub_cancel] using hpos
              rw [hemp]
              exact ⟨fun _ ↦ htsj1.trans htsj.symm,
                fun hne ↦ False.elim (Set.not_nonempty_empty hne)⟩
          · rcases lt_or_ge j k with hjk | hge
            · obtain ⟨_, hico⟩ := hP.2.2.2.2.2.2.2.2.2.2 j hjk
              have hj_le_k : ts j ≤ t_k := hP.2.1 hjk.le
              have ht_le_k : t ≤ t_k := ht.2.le.trans (hP.2.1 hjk)
              exact (by
                simpa only [epochError_apply, gHat_ext, (hle_left (ts j) hj_le_k).1,
                  (hle_left (ts j) hj_le_k).2, (hle_left t ht_le_k).1,
                  (hle_left t ht_le_k).2] using hico t ht :
                0 < practicalTriggerFunction c.sigma c.beta nu (gHat_ext t)
                  (epochError ts γ_ext gHat_ext j t)).le
            · rw [hP.2.2.1 j hge, hP.2.2.1 (j + 1) (Nat.le_succ_of_le hge)] at ht
              exact False.elim (lt_irrefl _ (ht.1.trans_lt ht.2))
    · have hz1_ico : ∀ S ∈ Set.Ico 0 T_max, ∀ s ∈ Set.Icc 0 S, (z s).1 = s := fun S hS ↦ by
        have hz_loc := hz.restrict_Icc hS.1 hS.2
        have hz1_loc : ODE.IsLocalForwardODESol (fun _ : ℝ ↦ (1 : ℝ)) Set.univ 0 S
            (fun s ↦ (z s).1) :=
          ⟨hS.1, congrArg Prod.fst hz_loc.apply_zero, fun _ _ ↦ trivial,
            fun s hs ↦ (hz_loc.hasDerivWithinAt hs).fst⟩
        have hid_loc : ODE.IsLocalForwardODESol (fun _ : ℝ ↦ (1 : ℝ)) Set.univ 0 S id :=
          ⟨hS.1, rfl, fun _ _ ↦ trivial, fun s _ ↦ (hasDerivAt_id' s).hasDerivWithinAt⟩
        exact ODE.eqOn_Icc_of_locallyLipschitzOn hv1_lip hz1_loc hid_loc
      let γ_tail : ℝ → ℝ := fun s ↦ (z s).2
      have hγ_tail0 : γ_tail 0 = gamma t_k := congrArg Prod.snd hz.apply_zero
      have hγ_tail_cont : ContinuousOn γ_tail (Set.Ico 0 T_max) :=
        continuous_snd.comp_continuousOn hz.continuousOn
      have hγ_tail_d : ∀ S ∈ Set.Ico 0 T_max, ∀ s ∈ Set.Icc 0 S,
          let t := t_k + s
          let θ := θhat t_k + u_k * s
          let y := plantOutput m (inputFromError m d (θ - m.thetaStar) t)
          HasDerivWithinAt γ_tail (riccatiFilterRHS c.omegaR (hessianEstimate d y t) (γ_tail s))
            (Set.Icc 0 S) s := fun S hS s hs ↦ by
        have hd2 : HasDerivWithinAt γ_tail (w (z s)).2 (Set.Icc 0 S) s :=
          ((hz.restrict_Icc hS.1 hS.2).hasDerivWithinAt hs).snd
        exact hd2.congr_deriv (by
          dsimp [w, γ_tail]; rw [hz1_ico S hS s hs])
      let θ_cand : ℝ → ℝ := fun t ↦ if t ≤ t_k then θhat t else θhat t_k + u_k * (t - t_k)
      let γ_cand : ℝ → ℝ := fun t ↦ if t ≤ t_k then gamma t else γ_tail (t - t_k)
      let gHat_cand : ℝ → ℝ := fun u ↦
        gradEstimate d (plantOutput m (inputFromError m d (θ_cand u - m.thetaStar) u)) u
      have hext_Icc : ∀ S ∈ Set.Ico 0 T_max,
          (∀ t ≤ t_k, θ_cand t = θhat t ∧ γ_cand t = gamma t) ∧
          (∀ t ≥ t_k, θ_cand t = θhat t_k + u_k * (t - t_k) ∧ γ_cand t = γ_tail (t - t_k)) ∧
          ContinuousOn θ_cand (Set.Icc 0 (t_k + S)) ∧
          ContinuousOn γ_cand (Set.Icc 0 (t_k + S)) ∧
          (∀ t ∈ Set.Ico 0 (t_k + S),
            HasDerivWithinAt θ_cand (zohControl c.gain ts γ_cand gHat_cand t) (Set.Ici t) t) ∧
          IsRiccatiFilterSolOn c.omegaR
            (fun t ↦ hessianEstimate d
              (plantOutput m (inputFromError m d (θ_cand t - m.thetaStar) t)) t)
            γ_cand (Set.Icc 0 (t_k + S)) := fun S hS ↦
        activePrefixSol_ext_on_Icc hP hS.1 hγ_tail0
          (hγ_tail_cont.mono (Set.Icc_subset_Ico_right hS.2)) (hγ_tail_d S hS)
      let φ : ℝ → ℝ := fun s ↦ practicalTriggerFunction c.sigma c.beta nu
        (gHat_cand (t_k + s)) (epochError ts γ_cand gHat_cand k (t_k + s))
      have hφ_cont : ContinuousOn φ (Set.Ico 0 T_max) := by
        have hθ_c_ico : ContinuousOn θ_cand (Set.Ico 0 (t_k + T_max)) := fun t ht ↦ by
          let S₁ := (max (t - t_k) 0 + T_max) / 2
          have hS₁ : S₁ ∈ Set.Ico 0 T_max :=
            ⟨by dsimp [S₁]; linarith [le_max_right (t - t_k) 0],
             by dsimp [S₁]; linarith [max_lt (sub_lt_iff_lt_add'.mpr ht.2) hT_pos]⟩
          have ht_lt : t < t_k + S₁ := by dsimp [S₁]; linarith [le_max_left (t - t_k) 0, ht.2]
          have hnhds : Set.Icc 0 (t_k + S₁) ∈ 𝓝[Set.Ico 0 (t_k + T_max)] t := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Set.Iio (t_k + S₁), isOpen_Iio.mem_nhds ht_lt, fun _ hu ↦ ⟨hu.2.1, hu.1.le⟩⟩
          exact ((hext_Icc S₁ hS₁).2.2.1 t ⟨ht.1, ht_lt.le⟩).mono_of_mem_nhdsWithin hnhds
        have hγ_c_ico : ContinuousOn γ_cand (Set.Ico 0 (t_k + T_max)) := fun t ht ↦ by
          let S₁ := (max (t - t_k) 0 + T_max) / 2
          have hS₁ : S₁ ∈ Set.Ico 0 T_max :=
            ⟨by dsimp [S₁]; linarith [le_max_right (t - t_k) 0],
             by dsimp [S₁]; linarith [max_lt (sub_lt_iff_lt_add'.mpr ht.2) hT_pos]⟩
          have ht_lt : t < t_k + S₁ := by dsimp [S₁]; linarith [le_max_left (t - t_k) 0, ht.2]
          have hnhds : Set.Icc 0 (t_k + S₁) ∈ 𝓝[Set.Ico 0 (t_k + T_max)] t := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Set.Iio (t_k + S₁), isOpen_Iio.mem_nhds ht_lt, fun _ hu ↦ ⟨hu.2.1, hu.1.le⟩⟩
          exact ((hext_Icc S₁ hS₁).2.2.2.1 t ⟨ht.1, ht_lt.le⟩).mono_of_mem_nhdsWithin hnhds
        have hg_c : ContinuousOn gHat_cand (Set.Ico 0 (t_k + T_max)) := by
          simp only [gHat_cand, gradEstimate_apply, plantOutput_apply, inputFromError_apply]
          have hsin : ContinuousOn (fun t ↦ Real.sin (d.omega * t)) (Set.Ico 0 (t_k + T_max)) :=
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
          exact (continuousOn_const.mul hsin).mul
            (continuousOn_const.add (continuousOn_const.mul
              (ContinuousOn.pow ((((hθ_c_ico.sub continuousOn_const).add
                (continuousOn_const.mul hsin)).add continuousOn_const).sub continuousOn_const) 2)))
        have hmap : Set.MapsTo (fun s : ℝ ↦ t_k + s) (Set.Ico 0 T_max) (Set.Ico 0 (t_k + T_max)) :=
          fun s hs ↦ ⟨add_nonneg htk0 hs.1, by linarith [hs.2]⟩
        have hc_g : ContinuousOn (fun s ↦ gHat_cand (t_k + s)) (Set.Ico 0 T_max) :=
          hg_c.comp (continuousOn_const.add continuousOn_id) hmap
        have hc_γ : ContinuousOn (fun s ↦ γ_cand (t_k + s)) (Set.Ico 0 T_max) :=
          hγ_c_ico.comp (continuousOn_const.add continuousOn_id) hmap
        simp only [φ, practicalTriggerFunction_apply, epochError_apply]
        exact ((continuousOn_const.mul hc_g.abs).add continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_const.sub (hc_γ.mul hc_g)).abs)
      have hφ0 : 0 < φ 0 := by
        simp only [φ, add_zero, epochError_apply, t_k, sub_self,
          practicalTriggerFunction_zero_right]
        exact add_pos_of_nonneg_of_pos (mul_nonneg c.sigma_pos.le (abs_nonneg _)) hν
      have hex_fire : ∃ s₁ ∈ Set.Ioo 0 T_max, φ s₁ ≤ 0 := by
        by_contra hall_not
        have hall : ∀ s₁ ∈ Set.Ioo 0 T_max, 0 < φ s₁ :=
          fun s₁ hs₁ ↦ not_le.mp fun hle ↦ hall_not ⟨s₁, hs₁, hle⟩
        let K_box : Set (ℝ × ℝ) :=
          Set.Icc 0 T_max ×ˢ Set.Icc (1 / m.hStar - R) (1 / m.hStar + R)
        obtain ⟨s₀, hs₀, hout⟩ :=
          hexit K_box (isCompact_Icc.prod isCompact_Icc) (Set.subset_univ _)
        obtain ⟨hle_s₀, hge_s₀, hθ_c_s₀, hγ_c_s₀, hθ_d_s₀, hγ_ric_s₀⟩ := hext_Icc s₀ hs₀
        have hγ_d_s₀ : ∀ t ∈ Set.Ico 0 (t_k + s₀), HasDerivWithinAt γ_cand
            (riccatiFilterRHS c.omegaR
              (hessianEstimate d (plantOutput m (inputFromError m d
                (θ_cand t - m.thetaStar) t)) t) (γ_cand t)) (Set.Ici t) t := fun t ht ↦
          ((isRiccatiFilterSolOn_iff' _ _ _ _).mp hγ_ric_s₀ t
            ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico_loc ht)
        have htrig_s₀ : ∀ t ∈ Set.Icc 0 (t_k + s₀),
            0 ≤ practicalTriggerFunction c.sigma c.beta nu
              (gHat_cand t) (samplingError ts γ_cand gHat_cand t) := fun t ht ↦ by
          rcases le_or_gt t t_k with hle_tk | hgt_tk
          · have hbase := activePrefixSol_trigger_nonneg hP hν t ⟨ht.1, hle_tk⟩
            dsimp only at hbase
            rcases hle_tk.lt_or_eq with hlt_tk | rfl
            · obtain ⟨j, hjk, hmem⟩ := activePrefixSol_exists_mem_Ico hP ⟨ht.1, hlt_tk⟩
              have hj_le : ts j ≤ t_k := hP.2.1 hjk.le
              rw [samplingError_eq_of_mem_Ico hP.2.1 γ_cand gHat_cand hmem]
              rw [samplingError_eq_of_mem_Ico hP.2.1 gamma _ hmem] at hbase
              simpa only [epochError_apply, gHat_cand, (hle_s₀ (ts j) hj_le).1,
                (hle_s₀ (ts j) hj_le).2, (hle_s₀ t hle_tk).1, (hle_s₀ t hle_tk).2] using hbase
            · rw [samplingError_eq_of_terminal hP.2.1 γ_cand gHat_cand hP.2.2.1 le_rfl,
                sub_self, practicalTriggerFunction_zero_right]
              exact add_nonneg (mul_nonneg c.sigma_pos.le (abs_nonneg _)) hν.le
          · rw [samplingError_eq_of_terminal hP.2.1 γ_cand gHat_cand hP.2.2.1 hgt_tk.le]
            have hpos := hall (t - t_k)
              ⟨sub_pos.mpr hgt_tk, (sub_le_iff_le_add'.mpr ht.2).trans_lt hs₀.2⟩
            simpa only [φ, epochError_apply, add_sub_cancel] using hpos.le
        have hball := (practicalClosedLoop_ball_invariant_on_Icc
          (add_nonneg htk0 hs₀.1) hR hδ1 hRh hν.le hθ_c_s₀ hγ_c_s₀ hθ_d_s₀ hγ_d_s₀
          hP.1 hP.2.1 (Or.inl ⟨k, hP.2.2.1⟩) htrig_s₀ h_small
          (by simpa [(hle_s₀ 0 htk0).1, (hle_s₀ 0 htk0).2, hP.2.2.2.2.1,
            hP.2.2.2.2.2.1] using hx₀) (t_k + s₀) ⟨add_nonneg htk0 hs₀.1, le_rfl⟩).1
        have hγ_bd : |γ_cand (t_k + s₀) - 1 / m.hStar| ≤ R := by
          have h1 := PiLp.norm_apply_le (reducedFastState (θ_cand (t_k + s₀) - m.thetaStar)
            (γ_cand (t_k + s₀)) - reducedFastState 0 (1 / m.hStar)) 1
          simpa only [PiLp.sub_apply, reducedFastState_one, Real.norm_eq_abs] using h1.trans hball
        rw [(hge_s₀ (t_k + s₀) (le_add_of_nonneg_right hs₀.1)).2, add_sub_cancel_left] at hγ_bd
        have hmemK : z s₀ ∈ K_box := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hz1_ico s₀ hs₀ s₀ ⟨hs₀.1, le_rfl⟩]; exact ⟨hs₀.1, hs₀.2.le⟩
          · linarith [(abs_le.mp hγ_bd).1]
          · linarith [(abs_le.mp hγ_bd).2]
        exact hout s₀ ⟨le_rfl, hs₀.2⟩ hmemK
      obtain ⟨s₁, hs₁, hφ_s₁⟩ := hex_fire
      obtain ⟨s_next, hs_next, _, hφ_le, hφ_pos⟩ :=
        first_crossing_of_continuousOn hs₁ hφ_cont hφ0 hφ_s₁
      obtain ⟨hle_sn, hge_sn, hθ_c_sn, hγ_c_sn, hθ_d_sn, hγ_ric_sn⟩ :=
        hext_Icc s_next ⟨hs_next.1.le, hs_next.2⟩
      let ts' : ℕ → ℝ := fun j ↦ if j ≤ k then ts j else t_k + s_next
      have hts'_le : ∀ j ≤ k, ts' j = ts j := fun j hj ↦ ite_eq_left hj
      have hts'_k1 : ts' (k + 1) = t_k + s_next := ite_eq_right (Nat.not_succ_le_self k)
      have hmono' : Monotone ts' := fun a b hab ↦ by
        dsimp [ts']; split_ifs with ha hb hb
        · exact hP.2.1 hab
        · exact (hP.2.1 ha).trans (le_add_of_nonneg_right hs_next.1.le)
        · omega
        · exact le_rfl
      refine ⟨ts', θ_cand, γ_cand, Or.inl ?_, fun _ ↦ ⟨hts'_le, hle_sn⟩⟩
      refine ⟨by rw [hts'_le 0 (Nat.zero_le k), hP.1], hmono',
        fun j hj ↦ by rw [hts'_k1]; exact ite_eq_right (by omega), ?_,
        by rw [(hle_sn 0 htk0).1, hP.2.2.2.2.1],
        by rw [(hle_sn 0 htk0).2, hP.2.2.2.2.2.1],
        by rw [hts'_k1]; exact hθ_c_sn,
        by rw [hts'_k1]; exact hγ_c_sn,
        ?_, by rw [hts'_k1]; exact hγ_ric_sn, ?_⟩
      · intro a ha b hb hab
        by_cases hbk : b ≤ k
        · rw [hts'_le a (hab.le.trans hbk), hts'_le b hbk]
          exact hP.2.2.2.1 (hab.le.trans hbk) hbk hab
        · have hbeq : b = k + 1 := by change b ≤ k + 1 at hb; omega
          subst hbeq
          rw [hts'_le a (Nat.le_of_lt_succ hab), hts'_k1]
          exact (hP.2.1 (Nat.le_of_lt_succ hab)).trans_lt (lt_add_of_pos_right t_k hs_next.1)
      · rw [hts'_k1]
        intro t ht
        have hd := hθ_d_sn t ht
        have hzoh_eq : zohControl c.gain ts' γ_cand gHat_cand t =
            zohControl c.gain ts γ_cand gHat_cand t := by
          rcases lt_or_ge t t_k with hlt | hge
          · obtain ⟨j, hjk, hmem⟩ := activePrefixSol_exists_mem_Ico hP ⟨ht.1, hlt⟩
            have hmem' : t ∈ Set.Ico (ts' j) (ts' (j + 1)) := by
              rwa [hts'_le j hjk.le, hts'_le (j + 1) hjk]
            rw [zohControl_eq_of_mem_Ico hmono' γ_cand gHat_cand hmem',
              zohControl_eq_of_mem_Ico hP.2.1 γ_cand gHat_cand hmem, hts'_le j hjk.le]
          · have hmem' : t ∈ Set.Ico (ts' k) (ts' (k + 1)) := by
              rw [hts'_le k le_rfl, hts'_k1]; exact ⟨hge, ht.2⟩
            rw [zohControl_eq_of_mem_Ico hmono' γ_cand gHat_cand hmem', zohControl_apply,
              ts_samplingEpoch_of_terminal hP.2.1 hP.2.2.1 hge, hts'_le k le_rfl]
        rwa [hzoh_eq]
      · intro j hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | rfl
        · obtain ⟨hend, hico⟩ := hP.2.2.2.2.2.2.2.2.2.2 j hjk
          have htsj : ts' j = ts j := hts'_le j hjk.le
          have htsj1 : ts' (j + 1) = ts (j + 1) := hts'_le (j + 1) hjk
          have hj_le_k : ts j ≤ t_k := hP.2.1 hjk.le
          have hj1_le_k : ts (j + 1) ≤ t_k := hP.2.1 hjk
          refine ⟨?_, fun t ht ↦ ?_⟩
          · rw [htsj1, epochError_apply, htsj]
            simpa only [epochError_apply, gHat_cand, (hle_sn (ts j) hj_le_k).1,
              (hle_sn (ts j) hj_le_k).2, (hle_sn (ts (j + 1)) hj1_le_k).1,
              (hle_sn (ts (j + 1)) hj1_le_k).2] using hend
          · rw [htsj, htsj1] at ht
            have ht_le_k : t ≤ t_k := ht.2.le.trans hj1_le_k
            rw [epochError_apply, htsj]
            simpa only [epochError_apply, gHat_cand, (hle_sn (ts j) hj_le_k).1,
              (hle_sn (ts j) hj_le_k).2, (hle_sn t ht_le_k).1,
              (hle_sn t ht_le_k).2] using hico t ht
        · rw [hts'_le j le_rfl, hts'_k1]
          refine ⟨?_, fun t ht ↦ ?_⟩
          · rw [epochError_apply, hts'_le j le_rfl]
            simpa only [φ, epochError_apply] using hφ_le
          · have hs_mem : t - t_k ∈ Set.Ico 0 s_next :=
              ⟨sub_nonneg.mpr ht.1, sub_lt_iff_lt_add'.mpr ht.2⟩
            have hpos := hφ_pos (t - t_k) hs_mem
            rw [epochError_apply, hts'_le j le_rfl]
            simpa only [φ, epochError_apply, add_sub_cancel] using hpos
  · exact ⟨ts, θhat, gamma, Or.inr ⟨hθ0, hγ0, hglob⟩,
      fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩

/-- **Global hybrid trajectory existence for sampled-data `SET-NewtonES`**: under the hypotheses of
`theorem1_setNewtonES_practicalClosedLoop` (`0 < R`, `δ < 1`, `R * |H^*| ≤ δ`, `0 < nu`, and
`4 * theorem1WindowResidual m d c R δ M_e (L * M_e) < R`), for *every* initial state `(θ₀, γ₀)`
within `R / 2` of `(θ^*, 1 / H^*)`, there exists a global `[0, ∞)` closed-loop hybrid trajectory
`(θhat, gamma, ts)` satisfying `θhat 0 = θ₀`, `gamma 0 = γ₀`, and
`IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts`. -/
theorem exists_trajectory_for_theorem1_setNewtonES_practicalClosedLoop {m : ExtremumMap}
    {d : DitherSignal} {c : NewtonController} {nu R δ θ₀ γ₀ : ℝ}
    (hR : 0 < R) (hδ1 : δ < 1) (hRh : R * |m.hStar| ≤ δ) (hν : 0 < nu)
    (h_small :
      let L := Real.log 2 / theorem1DecayRate d c δ
      let M_e := practicalSamplingBallErrorBound m d c nu R
      4 * theorem1WindowResidual m d c R δ M_e (L * M_e) < R)
    (hx₀ : ‖reducedFastState (θ₀ - m.thetaStar) γ₀ -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2) :
    ∃ (θhat gamma : ℝ → ℝ) (ts : ℕ → ℝ),
      θhat 0 = θ₀ ∧
      gamma 0 = γ₀ ∧
      IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts := by
  classical
  have hbase : PrefixOrGlobal m d c nu θ₀ γ₀ 0 (fun _ ↦ 0) (fun _ ↦ θ₀) (fun _ ↦ γ₀) :=
    Or.inl ⟨rfl, monotone_const, fun _ _ ↦ rfl,
      fun a ha b hb hab ↦ by change a ≤ 0 at ha; change b ≤ 0 at hb; omega,
      rfl, rfl, continuousOn_const, continuousOn_const,
      fun _ ht ↦ False.elim (lt_irrefl _ (ht.1.trans_lt ht.2)),
      (isRiccatiFilterSolOn_iff' _ _ _ _).mpr fun t ht ↦ by
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        subst ht0
        let L := riccatiFilterRHS c.omegaR
          (hessianEstimate d (plantOutput m (inputFromError m d (θ₀ - m.thetaStar) 0)) 0) γ₀
        have hlin : HasDerivWithinAt (fun u ↦ γ₀ + L * u) L (Set.Icc 0 0) 0 :=
          (((hasDerivAt_id' 0).const_mul L).const_add γ₀).hasDerivWithinAt.congr_deriv (by ring)
        exact hlin.congr (fun u hu ↦ by rw [le_antisymm hu.2 hu.1, mul_zero, add_zero])
          (by rw [mul_zero, add_zero]),
      fun _ hj ↦ False.elim (Nat.not_lt_zero _ hj)⟩
  let seq : (k : ℕ) →
      Σ' (ts : ℕ → ℝ) (θhat gamma : ℝ → ℝ), PrefixOrGlobal m d c nu θ₀ γ₀ k ts θhat gamma :=
    Nat.rec ⟨fun _ ↦ 0, fun _ ↦ θ₀, fun _ ↦ γ₀, hbase⟩ fun k ih ↦
      let step := step_prefixOrGlobal hR hδ1 hRh hν h_small hx₀ k ih.2.2.2
      ⟨Classical.choose step,
       Classical.choose (Classical.choose_spec step),
       Classical.choose (Classical.choose_spec (Classical.choose_spec step)),
       (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec step))).1⟩
  have hstep_compat : ∀ k : ℕ, ActivePrefixSol m d c nu θ₀ γ₀ k (seq k).1 (seq k).2.1
      (seq k).2.2.1 →
      (∀ j ≤ k, (seq (k + 1)).1 j = (seq k).1 j) ∧
      ∀ t ≤ (seq k).1 k,
        (seq (k + 1)).2.1 t = (seq k).2.1 t ∧ (seq (k + 1)).2.2.1 t = (seq k).2.2.1 t := fun k ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (step_prefixOrGlobal hR hδ1 hRh hν h_small hx₀ k (seq k).2.2.2)))).2
  by_cases hex_glob : ∃ k : ℕ, (seq k).2.1 0 = θ₀ ∧ (seq k).2.2.1 0 = γ₀ ∧
      IsPracticalClosedLoopSETNewtonESSol m d c nu (seq k).2.1 (seq k).2.2.1 (seq k).1
  · obtain ⟨k, hθ0, hγ0, hglob⟩ := hex_glob
    exact ⟨(seq k).2.1, (seq k).2.2.1, (seq k).1, hθ0, hγ0, hglob⟩
  · have hall_act : ∀ k : ℕ, ActivePrefixSol m d c nu θ₀ γ₀ k (seq k).1 (seq k).2.1
        (seq k).2.2.1 := fun k ↦
      (seq k).2.2.2.resolve_right fun hg ↦ hex_glob ⟨k, hg⟩
    have hcompat : ∀ {a b : ℕ}, a ≤ b →
        (∀ j ≤ a, (seq b).1 j = (seq a).1 j) ∧
        ∀ t ≤ (seq a).1 a, (seq b).2.1 t = (seq a).2.1 t ∧ (seq b).2.2.1 t = (seq a).2.2.1 t := by
      intro a b hab
      induction hab with
      | refl => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
      | @step m' ham ih =>
        obtain ⟨hts_step, hfn_step⟩ := hstep_compat m' (hall_act m')
        have hts_am : (seq a).1 a ≤ (seq m').1 m' := by
          rw [← ih.1 a le_rfl]
          exact (hall_act m').2.1 ham
        exact ⟨fun j hj ↦ (hts_step j (hj.trans ham)).trans (ih.1 j hj),
          fun t ht ↦ ⟨(hfn_step t (ht.trans hts_am)).1.trans (ih.2 t ht).1,
            (hfn_step t (ht.trans hts_am)).2.trans (ih.2 t ht).2⟩⟩
    let ts_inf : ℕ → ℝ := fun k ↦ (seq k).1 k
    have hts_eq : ∀ {j M : ℕ}, j ≤ M → (seq M).1 j = ts_inf j := fun hj ↦ (hcompat hj).1 _ le_rfl
    have hts_zero : ts_inf 0 = 0 := (hall_act 0).1
    have hstep_ge : ∀ k : ℕ, practicalMinDwell m d c nu R ≤ ts_inf (k + 1) - ts_inf k := fun k ↦ by
      have hstep := activePrefixSol_dwell_step_ge hR hδ1 hRh hν h_small hx₀ (hall_act (k + 1))
      rw [hts_eq (Nat.le_succ k), hts_eq le_rfl] at hstep
      linarith
    have hstrict : StrictMono ts_inf :=
      strictMono_nat_of_lt_succ fun k ↦ by linarith [practicalMinDwell_pos m d c hν hR, hstep_ge k]
    have hdwell : Dynamics.HasDwellTime ts_inf (practicalMinDwell m d c nu R) :=
      Dynamics.hasDwellTime_iff.mpr
        ⟨⟨hts_zero, hstrict.monotone⟩, practicalMinDwell_pos m d c hν hR, hstep_ge⟩
    have htop : Tendsto ts_inf atTop atTop := hdwell.tendsto_atTop
    let θ_inf : ℝ → ℝ := fun t ↦
      if 0 ≤ t then (seq (ODE.gluedSwitchIndex ts_inf t + 1)).2.1 t else θ₀
    let γ_inf : ℝ → ℝ := fun t ↦
      if 0 ≤ t then (seq (ODE.gluedSwitchIndex ts_inf t + 1)).2.2.1 t else γ₀
    have heq_on_Ico : ∀ (M : ℕ) {t : ℝ}, t ∈ Set.Ico 0 (ts_inf M) →
        θ_inf t = (seq M).2.1 t ∧ γ_inf t = (seq M).2.2.1 t := fun M t ht ↦ by
      let idx := ODE.gluedSwitchIndex ts_inf t
      have hmem := ODE.mem_Ico_gluedSwitchIndex hts_zero hstrict htop ht.1
      have hidx_lt : idx < M := hstrict.lt_iff_lt.mp (hmem.1.trans_lt ht.2)
      have hle_M : idx + 1 ≤ M := hidx_lt
      have ht_le : t ≤ (seq (idx + 1)).1 (idx + 1) := hmem.2.le
      obtain ⟨hθ_m, hγ_m⟩ := (hcompat hle_M).2 t ht_le
      exact ⟨by simp only [θ_inf, ite_eq_left ht.1, idx, hθ_m],
        by simp only [γ_inf, ite_eq_left ht.1, idx, hγ_m]⟩
    have heq_on_Icc : ∀ (M : ℕ) {t : ℝ}, t ∈ Set.Icc 0 (ts_inf M) →
        θ_inf t = (seq (M + 1)).2.1 t ∧ γ_inf t = (seq (M + 1)).2.2.1 t := fun M t ht ↦
      heq_on_Ico (M + 1) ⟨ht.1, ht.2.trans_lt (hstrict (Nat.lt_succ_self M))⟩
    have h0_eq : θ_inf 0 = θ₀ ∧ γ_inf 0 = γ₀ := by
      obtain ⟨h1, h2⟩ := heq_on_Icc 0 ⟨le_rfl, hts_zero.le⟩
      exact ⟨h1.trans (hall_act 1).2.2.2.2.1, h2.trans (hall_act 1).2.2.2.2.2.1⟩
    let gHat_inf : ℝ → ℝ := fun u ↦
      gradEstimate d (plantOutput m (inputFromError m d (θ_inf u - m.thetaStar) u)) u
    have hθ_c : ContinuousOn θ_inf (Set.Ici 0) := fun t ht ↦ by
      obtain ⟨M, hM⟩ := (tendsto_atTop.mp htop (t + 1)).exists
      have ht_lt : t < ts_inf M := by linarith
      have hnhds : Set.Icc 0 (ts_inf M) ∈ 𝓝[Set.Ici 0] t :=
        icc_mem_nhdsWithin_Ici_zero ht_lt
      have hcM : ContinuousWithinAt (seq (M + 1)).2.1 (Set.Ici 0) t :=
        ((hall_act (M + 1)).2.2.2.2.2.2.1 t
          ⟨ht, ht_lt.le.trans (hstrict (Nat.lt_succ_self M)).le⟩).mono_of_mem_nhdsWithin
          (icc_mem_nhdsWithin_Ici_zero (ht_lt.trans (hstrict (Nat.lt_succ_self M))))
      exact hcM.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun u hu ↦ (heq_on_Icc M hu).1)
        (heq_on_Icc M ⟨ht, ht_lt.le⟩).1
    refine ⟨θ_inf, γ_inf, ts_inf, h0_eq.1, h0_eq.2, hθ_c, fun t ht ↦ ?_,
      (isRiccatiFilterSolOn_iff' _ _ _ _).mpr fun t ht ↦ ?_, ?_⟩
    · let idx := ODE.gluedSwitchIndex ts_inf t
      have hmem : t ∈ Set.Ico (ts_inf idx) (ts_inf (idx + 1)) :=
        ODE.mem_Ico_gluedSwitchIndex hts_zero hstrict htop ht
      let M := idx + 2
      have ht_lt : t < ts_inf M := hmem.2.trans (hstrict (Nat.lt_succ_self (idx + 1)))
      have hnhds : Set.Ico 0 (ts_inf M) ∈ 𝓝[≥] t := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Set.Iio (ts_inf M), isOpen_Iio.mem_nhds ht_lt, fun u hu ↦ ⟨ht.trans hu.2, hu.1⟩⟩
      have hd := (hall_act M).2.2.2.2.2.2.2.2.1 t ⟨ht, ht_lt⟩
      have hmem_M : t ∈ Set.Ico ((seq M).1 idx) ((seq M).1 (idx + 1)) := by
        rwa [hts_eq (by omega : idx ≤ M), hts_eq (by omega : idx + 1 ≤ M)]
      have hzoh : zohControl c.gain (seq M).1 (seq M).2.2.1
          (fun u ↦ gradEstimate d (plantOutput m (inputFromError m d
            ((seq M).2.1 u - m.thetaStar) u)) u) t =
          zohControl c.gain ts_inf γ_inf gHat_inf t := by
        rw [zohControl_eq_of_mem_Ico (hall_act M).2.1 _ _ hmem_M,
          zohControl_eq_of_mem_Ico hstrict.monotone γ_inf gHat_inf hmem,
          hts_eq (by omega : idx ≤ M)]
        have hidx_lt : ts_inf idx < ts_inf M := hstrict (by omega : idx < M)
        have heq_idx := heq_on_Ico M
          ⟨hts_zero ▸ hstrict.monotone (Nat.zero_le idx), hidx_lt⟩
        dsimp only [gHat_inf]
        rw [heq_idx.1, heq_idx.2]
      rw [← hzoh]
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun u hu ↦ (heq_on_Ico M hu).1)
        (heq_on_Ico M ⟨ht, ht_lt⟩).1
    · obtain ⟨M, hM⟩ := (tendsto_atTop.mp htop (t + 1)).exists
      have ht_lt : t < ts_inf M := by linarith
      have hnhds : Set.Ico 0 (ts_inf M) ∈ 𝓝[Set.Ici 0] t := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Set.Iio (ts_inf M), isOpen_Iio.mem_nhds ht_lt, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
      have hdM := ((isRiccatiFilterSolOn_iff' _ _ _ _).mp
        (hall_act M).2.2.2.2.2.2.2.2.2.1 t ⟨ht, ht_lt.le⟩).mono_of_mem_nhdsWithin
        (icc_mem_nhdsWithin_Ici_zero ht_lt)
      have heq_t := heq_on_Ico M ⟨ht, ht_lt⟩
      have hrhs : riccatiFilterRHS c.omegaR
          (hessianEstimate d (plantOutput m (inputFromError m d (θ_inf t - m.thetaStar) t)) t)
          (γ_inf t) =
          riccatiFilterRHS c.omegaR
            (hessianEstimate d (plantOutput m (inputFromError m d
              ((seq M).2.1 t - m.thetaStar) t)) t) ((seq M).2.2.1 t) := by
        simp only [heq_t.1, heq_t.2]
      rw [hrhs]
      exact hdM.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun u hu ↦ (heq_on_Ico M hu).2) heq_t.2
    · refine ⟨hts_zero, hstrict.monotone, fun k ↦ ?_, fun k t ht ↦ ?_⟩
      · let M := k + 2
        obtain ⟨hend, hico⟩ := (hall_act M).2.2.2.2.2.2.2.2.2.2 k (by omega)
        have htsk : (seq M).1 k = ts_inf k := hts_eq (by omega)
        have htsk1 : (seq M).1 (k + 1) = ts_inf (k + 1) := hts_eq (by omega)
        have hk_lt_M : ts_inf k < ts_inf M := hstrict (by omega : k < M)
        have hk1_lt_M : ts_inf (k + 1) < ts_inf M := hstrict (by omega : k + 1 < M)
        have heq_k := heq_on_Ico M ⟨hts_zero ▸ hstrict.monotone (Nat.zero_le k), hk_lt_M⟩
        have heq_k1 := heq_on_Ico M
          ⟨hts_zero ▸ hstrict.monotone (Nat.zero_le (k + 1)), hk1_lt_M⟩
        let S_k := {t : ℝ | ts_inf k < t ∧ practicalTriggerFunction c.sigma c.beta nu
          (gHat_inf t) (epochError ts_inf γ_inf gHat_inf k t) ≤ 0}
        have hk1_mem : ts_inf (k + 1) ∈ S_k := by
          refine ⟨hstrict (Nat.lt_succ_self k), ?_⟩
          dsimp only at hend
          rw [epochError_apply, htsk, htsk1] at hend
          simpa only [epochError_apply, gHat_inf, heq_k.1, heq_k.2, heq_k1.1,
            heq_k1.2] using hend
        have hlb : ∀ u ∈ S_k, ts_inf (k + 1) ≤ u := fun u hu ↦ by
          by_contra hlt
          have hu_ico : u ∈ Set.Ico ((seq M).1 k) ((seq M).1 (k + 1)) := by
            rw [htsk, htsk1]; exact ⟨hu.1.le, not_le.mp hlt⟩
          have hu_lt_M : u < ts_inf M := (not_le.mp hlt).trans hk1_lt_M
          have heq_u := heq_on_Ico M
            ⟨(hts_zero ▸ hstrict.monotone (Nat.zero_le k)).trans hu.1.le, hu_lt_M⟩
          have hpos := hico u hu_ico
          have hpos' : 0 < practicalTriggerFunction c.sigma c.beta nu (gHat_inf u)
              (epochError ts_inf γ_inf gHat_inf k u) := by
            simpa only [epochError_apply, htsk, gHat_inf, heq_k.1, heq_k.2, heq_u.1,
              heq_u.2] using hpos
          linarith [hu.2]
        exact ⟨fun he ↦ False.elim (Set.notMem_empty (ts_inf (k + 1)) (he ▸ hk1_mem)),
          fun _ ↦ ⟨hk1_mem.1, (le_antisymm (csInf_le ⟨ts_inf (k + 1), hlb⟩ hk1_mem)
            (le_csInf ⟨ts_inf (k + 1), hk1_mem⟩ hlb)).symm⟩⟩
      · let M := k + 2
        obtain ⟨_, hico⟩ := (hall_act M).2.2.2.2.2.2.2.2.2.2 k (by omega)
        have htsk : (seq M).1 k = ts_inf k := hts_eq (by omega)
        have htsk1 : (seq M).1 (k + 1) = ts_inf (k + 1) := hts_eq (by omega)
        have ht_ico_M : t ∈ Set.Ico ((seq M).1 k) ((seq M).1 (k + 1)) := by
          rwa [htsk, htsk1]
        have hk_lt_M : ts_inf k < ts_inf M := hstrict (by omega : k < M)
        have ht_lt_M : t < ts_inf M := ht.2.trans (hstrict (by omega : k + 1 < M))
        have heq_k := heq_on_Ico M ⟨hts_zero ▸ hstrict.monotone (Nat.zero_le k), hk_lt_M⟩
        have heq_t := heq_on_Ico M
          ⟨(hts_zero ▸ hstrict.monotone (Nat.zero_le k)).trans ht.1, ht_lt_M⟩
        exact (by
          simpa only [epochError_apply, htsk, gHat_inf, heq_k.1, heq_k.2, heq_t.1,
            heq_t.2] using hico t ht_ico_M :
          0 < practicalTriggerFunction c.sigma c.beta nu (gHat_inf t)
            (epochError ts_inf γ_inf gHat_inf k t)).le

/-- **Benchmark non-equilibrium hybrid trajectory witness for
`theorem1_setNewtonES_practicalClosedLoop`**: on `benchmarkExtremumMap` (`Q^* = 7`, `θ^* = 5`,
`H^* = -0.15`), there exist controller `c` (`K = 18`, `ω_r = 1`, `β = 1`, `σ ∈ (0, 1)`), positive
practical deadband `nu > 0`, dither `d` (`a = 0.1`, `ω > 0`), and a genuine non-equilibrium global
`[0, ∞)` closed-loop hybrid trajectory `(θhat, gamma, ts)` starting at `θ₀ = 49 / 10 ≠ 5`,
`γ₀ = -13 / 2 ≠ -20 / 3` jointly satisfying `IsNewtonWellPosed`, `0 < tauDwellExact`,
`IsPracticalClosedLoopSETNewtonESSol`, and every hypothesis and conclusion of
`theorem1_setNewtonES_practicalClosedLoop`. -/
theorem exists_benchmark_trajectory_for_theorem1_setNewtonES_practicalClosedLoop :
    let m := benchmarkExtremumMap
    ∃ (c : NewtonController) (nu : ℝ) (d : DitherSignal) (θhat gamma : ℝ → ℝ) (ts : ℕ → ℝ),
      c.gain = benchmarkNewtonController.gain ∧
      c.omegaR = benchmarkNewtonController.omegaR ∧
      c.beta = benchmarkNewtonController.beta ∧
      d.amp = benchmarkDitherSignal.amp ∧
      0 < nu ∧
      θhat 0 ≠ m.thetaStar ∧
      gamma 0 ≠ 1 / m.hStar ∧
      IsNewtonWellPosed m c (gamma 0) ∧
      0 < tauDwellExact m d c ∧
      (1 : ℝ) * |m.hStar| ≤ 1 / 2 ∧
      (let L := Real.log 2 / theorem1DecayRate d c (1 / 2)
       let M_e := practicalSamplingBallErrorBound m d c nu 1
       4 * theorem1WindowResidual m d c 1 (1 / 2) M_e (L * M_e) < 1) ∧
      ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
          reducedFastState 0 (1 / m.hStar)‖ ≤ (1 : ℝ) / 2 ∧
      IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts ∧
      (∀ B : ℝ, {k : ℕ | ts k < ts (k + 1) ∧ ts k ≤ B}.Finite) := by
  let m := benchmarkExtremumMap
  obtain ⟨c, nu, d, hK, hωr, hβ, ha, hν, _, hdwell, hRh, h_small⟩ :=
    exists_sigma_nu_omega_for_theorem1_setNewtonES
  let θ₀ : ℝ := 49 / 10
  let γ₀ : ℝ := -13 / 2
  have hx₀ : ‖reducedFastState (θ₀ - m.thetaStar) γ₀ -
      reducedFastState 0 (1 / m.hStar)‖ ≤ (1 : ℝ) / 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, reducedFastState_zero, reducedFastState_one,
      Real.norm_eq_abs, sq_abs, m, θ₀, γ₀, benchmarkExtremumMap_thetaStar,
      benchmarkExtremumMap_hStar]
    norm_num
  obtain ⟨θhat, gamma, ts, hθ0, hγ0, hsol⟩ :=
    exists_trajectory_for_theorem1_setNewtonES_practicalClosedLoop
      zero_lt_one (by norm_num) hRh hν h_small hx₀
  have hmain := theorem1_setNewtonES_practicalClosedLoop zero_lt_one (by norm_num) hRh hν hsol
    h_small (by rw [hθ0, hγ0]; exact hx₀)
  refine ⟨c, nu, d, θhat, gamma, ts, hK, hωr, hβ, ha, hν, ?_, ?_, ?_, hdwell, hRh, h_small,
    by rw [hθ0, hγ0]; exact hx₀, hsol, hmain.2.1⟩
  · rw [hθ0]; simp [θ₀, benchmarkExtremumMap_thetaStar]; norm_num
  · rw [hγ0]; simp [γ₀, benchmarkExtremumMap_hStar]; norm_num
  · rw [hγ0]
    refine ⟨by rw [hβ]; exact instIsNewtonWellPosedBenchmark.beta_gt_abs_hStar, ?_⟩
    simp [γ₀, benchmarkExtremumMap_hStar]; norm_num

end Papers.arxiv_2502_00930
