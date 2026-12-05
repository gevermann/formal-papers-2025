/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Markou, "Opinion dynamics for an increasing population of agents. A symmetric continuous
agent model.", arXiv:2505.19791 (2025-05-26), https://arxiv.org/abs/2505.19791. Original paper
copyright (c) 2025 Ioannis Markou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2505_19791/README.md. -/

public import Papers.arxiv_2505_19791.KineticSupport

import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.ODE.Gronwall

/-!
# Kinetic `1`-Wasserstein Stability and Uniqueness (Theorem 4)

Duhamel comparison along `ODE.nonautonomousFlow`, Kantorovich-Rubinstein `1`-Wasserstein
stability (`dist (f t) (f' t) ≤ C_T * dist f₀ f₀'`), and uniqueness on `[0, T)` (Theorem 4
`\label{thm: Well_posedness2}` of `arXiv:2505.19791`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2505_19791

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ProbEuc (d : ℕ) := ProbabilityMeasure (Euc d)
private abbrev W1Euc (d : ℕ) := TauCeti.WassersteinSpace 1 (Euc d)

section StabilityAndUniqueness

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma le_mul_exp_of_le_add_integral {u : ℝ → ℝ} {T A B : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hu_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hu_cont : ContinuousOn u (Icc 0 T))
    (hle : ∀ t ∈ Icc 0 T, u t ≤ A + B * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Icc 0 T, u t ≤ A * Real.exp (B * t) := by
  intro t ht
  by_cases hB0 : B = 0
  · subst hB0; simpa using hle t ht
  let u_ext (s : ℝ) : ℝ := u (min (max s 0) T)
  have hu_ext_mem (s : ℝ) : min (max s 0) T ∈ Icc 0 T :=
    ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩
  have hu_ext_cont : Continuous u_ext :=
    hu_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      hu_ext_mem
  have hu_ext_eq {s : ℝ} (hs : s ∈ Icc 0 T) : u_ext s = u s := by simp [u_ext, hs.1, hs.2]
  let H (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, u_ext s
  have hH_deriv (r : ℝ) : HasDerivAt H (u_ext r) r :=
    intervalIntegral.integral_hasDerivAt_right (hu_ext_cont.intervalIntegrable 0 r)
      (hu_ext_cont.stronglyMeasurableAtFilter _ _) hu_ext_cont.continuousAt
  have hH_nonneg {r : ℝ} (hr : r ∈ Icc 0 T) : 0 ≤ H r :=
    intervalIntegral.integral_nonneg hr.1 fun s _ ↦ hu_nonneg _ (hu_ext_mem s)
  have hH_eq {r : ℝ} (hr : r ∈ Icc 0 T) : H r = ∫ s in (0 : ℝ)..r, u s :=
    intervalIntegral.integral_congr fun s hs ↦ hu_ext_eq (uIcc_subset_Icc (left_mem_Icc.2 hT) hr hs)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (f := H) (f' := u_ext) (δ := 0)
    (K := B) (ε := A) (a := 0) (b := T)
    (continuous_iff_continuousAt.2 fun r ↦ (hH_deriv r).continuousAt).continuousOn
    (fun r _ ↦ (hH_deriv r).hasDerivWithinAt) (by simp [H]) (fun r hr ↦ by
      have hr' := Ico_subset_Icc_self hr
      rw [hu_ext_eq hr', Real.norm_of_nonneg (hu_nonneg r hr'),
        Real.norm_of_nonneg (hH_nonneg hr'), hH_eq hr']
      linarith [hle r hr']) t ht
  rw [sub_zero, Real.norm_of_nonneg (hH_nonneg ht), gronwallBound_of_K_ne_0 hB0] at hgron
  have hid : A + B * (0 * Real.exp (B * t) + A / B * (Real.exp (B * t) - 1)) =
      A * Real.exp (B * t) := by
    field_simp; ring
  calc u t ≤ A + B * ∫ s in (0 : ℝ)..t, u s := hle t ht
    _ = A + B * H t := by rw [hH_eq ht]
    _ ≤ A + B * (0 * Real.exp (B * t) + A / B * (Real.exp (B * t) - 1)) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hgron hB)
    _ = A * Real.exp (B * t) := hid

private lemma dist_nonautonomousFlow_integral_le {v w : ℝ → Euc d → Euc d} {Lv Lw : ℝ≥0}
    (hv_cont : Continuous (Function.uncurry v)) (hv_lip : ∀ t, LipschitzWith Lv (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)
    (hw_cont : Continuous (Function.uncurry w)) (hw_lip : ∀ t, LipschitzWith Lw (w t))
    (hw_bound : ∃ M, ∀ t, ‖w t 0‖ ≤ M)
    {δ : ℝ → ℝ} (hδ_cont : Continuous δ) (hδ : ∀ u z, ‖v u z - w u z‖ ≤ δ u)
    {s t : ℝ} (hst : s ≤ t) (x : Euc d) :
    dist (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t x)
      (ODE.nonautonomousFlow w hw_cont hw_lip hw_bound s t x) ≤
      Real.exp ((Lv : ℝ) * (t - s)) * ∫ u in s..t, δ u := by
  let γ₁ (u : ℝ) := ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s u x
  let γ₂ (u : ℝ) := ODE.nonautonomousFlow w hw_cont hw_lip hw_bound s u x
  let φ (τ : ℝ) : ℝ := dist (γ₁ (s + τ)) (γ₂ (s + τ))
  have hδ0 (u : ℝ) : 0 ≤ δ u := (norm_nonneg _).trans (hδ u 0)
  have hγ₁_cont : Continuous γ₁ := continuous_iff_continuousAt.2 fun u ↦
    (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ s u x).continuousAt
  have hγ₂_cont : Continuous γ₂ := continuous_iff_continuousAt.2 fun u ↦
    (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ s u x).continuousAt
  have hφ_cont : Continuous φ := (hγ₁_cont.comp (continuous_const.add continuous_id)).dist
    (hγ₂_cont.comp (continuous_const.add continuous_id))
  let F (u : ℝ) : Euc d := v u (γ₁ u) - w u (γ₂ u)
  have hF_cont : Continuous F :=
    (hv_cont.comp (continuous_id.prodMk hγ₁_cont)).sub
      (hw_cont.comp (continuous_id.prodMk hγ₂_cont))
  have hgron := le_mul_exp_of_le_add_integral (u := φ) (T := t - s)
    (A := ∫ u in s..t, δ u) (B := Lv) (sub_nonneg.2 hst) Lv.coe_nonneg
    (fun _ _ ↦ dist_nonneg) hφ_cont.continuousOn (fun τ hτ ↦ by
      have hsub : γ₁ (s + τ) - γ₂ (s + τ) = ∫ u in s..(s + τ), F u := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := s + τ)
          (fun u _ ↦ (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ s u x).sub
            (ODE.hasDerivAt_nonautonomousFlow _ _ _ _ s u x))
          (hF_cont.intervalIntegrable s (s + τ))
        simpa [γ₁, γ₂] using hftc.symm
      have hi1 : IntervalIntegrable (fun u ↦ ‖F u‖) volume s (s + τ) :=
        hF_cont.norm.intervalIntegrable s (s + τ)
      have hiL : IntervalIntegrable (fun u ↦ (Lv : ℝ) * dist (γ₁ u) (γ₂ u)) volume s (s + τ) :=
        (continuous_const.mul (hγ₁_cont.dist hγ₂_cont)).intervalIntegrable s (s + τ)
      have hi2 := hiL.add (hδ_cont.intervalIntegrable s (s + τ))
      have hshift : ∫ u in s..(s + τ), dist (γ₁ u) (γ₂ u) = ∫ q in (0 : ℝ)..τ, φ q := by
        simpa [φ, zero_add] using
          (intervalIntegral.integral_comp_add_left (fun u ↦ dist (γ₁ u) (γ₂ u)) s
            (a := 0) (b := τ)).symm
      have hmon : ∫ u in s..(s + τ), δ u ≤ ∫ u in s..t, δ u :=
        intervalIntegral.integral_mono_interval le_rfl (by linarith [hτ.1])
          (by linarith [hτ.2]) (ae_of_all _ hδ0) (hδ_cont.intervalIntegrable s t)
      calc φ τ = ‖∫ u in s..(s + τ), F u‖ := by dsimp only [φ]; rw [dist_eq_norm, hsub]
        _ ≤ ∫ u in s..(s + τ), ‖F u‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith [hτ.1])
        _ ≤ ∫ u in s..(s + τ), ((Lv : ℝ) * dist (γ₁ u) (γ₂ u) + δ u) := by
            refine intervalIntegral.integral_mono_on (by linarith [hτ.1]) hi1 hi2 fun u _ ↦ ?_
            have h1 : ‖v u (γ₁ u) - v u (γ₂ u)‖ ≤ (Lv : ℝ) * dist (γ₁ u) (γ₂ u) := by
              simpa [dist_eq_norm] using (hv_lip u).dist_le_mul (γ₁ u) (γ₂ u)
            exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 (hδ u (γ₂ u)))
        _ = (Lv : ℝ) * (∫ u in s..(s + τ), dist (γ₁ u) (γ₂ u)) + ∫ u in s..(s + τ), δ u := by
            rw [intervalIntegral.integral_add (f := fun u ↦ (Lv : ℝ) * dist (γ₁ u) (γ₂ u))
              hiL (hδ_cont.intervalIntegrable s (s + τ)), intervalIntegral.integral_const_mul]
        _ ≤ (∫ u in s..t, δ u) + (Lv : ℝ) * ∫ q in (0 : ℝ)..τ, φ q := by rw [hshift]; linarith)
  simpa [φ, add_sub_cancel, mul_comm] using hgron (t - s) ⟨sub_nonneg.2 hst, le_rfl⟩

private lemma lipschitzWith_trunc_sub (M : ℝ) {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ) :
    LipschitzWith 1 (fun z : Euc d ↦ max (-M) (min M (φ z - φ 0))) := by
  have h1 : LipschitzWith 1 (fun z : Euc d ↦ φ z - φ 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [Real.dist_eq] using hφ.dist_le_mul x y
  simpa using (LipschitzWith.const (-M)).max ((LipschitzWith.const M).min h1)

/-- Quantitative two-solution Duhamel stability estimate comparing weak solutions with differing
initial data, population growth functions `bᵢ, Nᵢ`, and incoming opinion maps `Xᵢ` on `[0, T']`. -/
theorem wasserstein_dist_le_of_two_weak_solutions
    (d : ℕ) (ψ : ℝ → ℝ) {Lψ ψM : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) {T_bd Rstar N_min N_max B_b : ℝ}
    (hT_bd : 0 ≤ T_bd) (hRstar : 0 ≤ Rstar) (hN_min : 0 < N_min) (hN_max : N_min ≤ N_max)
    (hB_b : 0 ≤ B_b) :
    ∃ K_init K_src K_X : ℝ, 1 ≤ K_init ∧ 0 ≤ K_src ∧ 0 ≤ K_X ∧
      ∀ {b₁ b₂ : ℝ → ℝ → ℝ} {N₁ N₂ : ℝ → ℝ}
        {X₁ X₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
        {f₁₀ f₂₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} {T T' : ℝ}
        {f₁ f₂ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
        {δ_bN : ℝ} {δ_X : ℝ → ℝ},
        IsKineticConsensusWeakSolution ψ b₁ N₁ X₁ f₁₀ T f₁ →
        IsKineticConsensusWeakSolution ψ b₂ N₂ X₂ f₂₀ T f₂ →
        HasPopulationGrowth b₁ N₁ → HasPopulationGrowth b₂ N₂ →
        Measurable (fun t ↦ X₁ t (N₁ t)) → Measurable (fun t ↦ X₂ t (N₂ t)) →
        0 < T' → T' < T → T' ≤ T_bd →
        (∀ t ∈ Icc 0 T', ((f₁ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rstar)ᶜ = 0) →
        (∀ t ∈ Icc 0 T', ((f₂ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rstar)ᶜ = 0) →
        (∀ t ∈ Icc 0 T', ‖X₁ t (N₁ t)‖ ≤ Rstar) →
        (∀ t ∈ Icc 0 T', ‖X₂ t (N₂ t)‖ ≤ Rstar) →
        N₁ 0 = N₂ 0 → N_min ≤ N₁ 0 →
        (∀ t ∈ Icc 0 T', N₁ t ≤ N_max ∧ N₂ t ≤ N_max) →
        (∀ t ∈ Icc 0 T', b₁ t (N₁ t) ≤ B_b ∧ b₂ t (N₂ t) ≤ B_b) →
        0 ≤ δ_bN → (∀ t ∈ Icc 0 T', |b₁ t (N₁ t) * N₁ t - b₂ t (N₂ t) * N₂ t| ≤ δ_bN) →
        Continuous δ_X → (∀ t ∈ Icc 0 T', ‖X₁ t (N₁ t) - X₂ t (N₂ t)‖ ≤ δ_X t) →
        ∀ t ∈ Icc 0 T',
          dist (f₁ t) (f₂ t) ≤
            K_init * dist (f₁ 0) (f₂ 0) + K_src * δ_bN + K_X * ∫ r in (0 : ℝ)..T', δ_X r := by
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hLψ0 : 0 ≤ Lψ := hψ.lipConst_nonneg
  let χ : ContDiffBump (0 : Euc d) := ⟨Rstar + 1, Rstar + 2, by positivity, by linarith⟩
  obtain ⟨Cχ, hCχ⟩ :=
    ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (χ.hasCompactSupport.fderiv ℝ)
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hχ_lip : LipschitzWith ⟨Cχ, hCχ0⟩ (χ : Euc d → ℝ) :=
    lipschitzWith_of_nnNorm_fderiv_le ((χ.contDiff (n := 1)).differentiable one_ne_zero)
      fun z ↦ NNReal.coe_le_coe.1 (hCχ z)
  have hχ_dist (a b : Euc d) : |χ a - χ b| ≤ Cχ * dist a b := by
    have h := hχ_lip.dist_le_mul a b
    rw [Real.dist_eq] at h
    exact h
  let M_v : ℝ := ψM * (2 * Rstar + 2)
  have hM_v0 : 0 ≤ M_v := mul_nonneg hψM0 (by linarith)
  let C_V : ℝ := ψM + Lψ * (2 * Rstar + 2)
  have hC_V0 : 0 ≤ C_V := add_nonneg hψM0 (mul_nonneg hLψ0 (by linarith))
  let L_v : ℝ≥0 := ⟨Cχ * M_v + C_V, add_nonneg (mul_nonneg hCχ0 hM_v0) hC_V0⟩
  have hLv_eq : (L_v : ℝ) = Cχ * M_v + C_V := rfl
  let M_cap : ℝ := Rstar + T_bd * M_v + 1
  have hM_cap0 : 0 ≤ M_cap := by dsimp [M_cap]; positivity
  let K_Φ : ℝ := Real.exp ((L_v : ℝ) * T_bd)
  have hK_Φ_ge1 : 1 ≤ K_Φ := Real.one_le_exp (mul_nonneg L_v.coe_nonneg hT_bd)
  have hK_Φ0 : 0 ≤ K_Φ := (Real.exp_pos _).le
  have hN_max0 : 0 ≤ N_max := hN_min.le.trans hN_max
  let B_gron : ℝ := N_min⁻¹ * (N_max + T_bd * B_b * N_max) * (K_Φ * C_V)
  have hB_gron0 : 0 ≤ B_gron := by dsimp [B_gron]; positivity
  let E_gron : ℝ := Real.exp (B_gron * T_bd)
  have hE_gron_ge1 : 1 ≤ E_gron := Real.one_le_exp (mul_nonneg hB_gron0 hT_bd)
  have hE_gron0 : 0 ≤ E_gron := (Real.exp_pos _).le
  let K_init : ℝ := N_min⁻¹ * N_max * K_Φ * E_gron
  let K_src : ℝ := N_min⁻¹ * (2 * T_bd * M_cap) * E_gron
  let K_X : ℝ := N_min⁻¹ * (B_b * N_max * K_Φ) * E_gron
  have hK_init : 1 ≤ K_init := by
    have hN_ratio : 1 ≤ N_min⁻¹ * N_max := by rw [← div_eq_inv_mul, one_le_div hN_min]; exact hN_max
    simpa [K_init, mul_assoc] using mul_le_mul (mul_le_mul hN_ratio hK_Φ_ge1 zero_le_one
      (by positivity)) hE_gron_ge1 zero_le_one (by positivity)
  have hK_src0 : 0 ≤ K_src := by dsimp [K_src]; positivity
  have hK_X0 : 0 ≤ K_X := by dsimp [K_X]; positivity
  refine ⟨K_init, K_src, K_X, hK_init, hK_src0, hK_X0, ?_⟩
  intro b₁ b₂ N₁ N₂ X₁ X₂ f₁₀ f₂₀ T T' f₁ f₂ δ_bN δ_X
    hf₁ hf₂ hN₁ hN₂ hX₁_meas hX₂_meas hT'0 hT'T hT'bd
    hsupp₁ hsupp₂ hX₁_bd hX₂_bd hN0_eq hN₁_min hN_max hB_b_bd hδ_bN0 hδ_bN hδ_X_cont hδ_X
  have hf₁' := (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hf₁
  have hf₂' := (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hf₂
  let τ (t : ℝ) : ℝ := min (max t 0) T'
  have hτ_mem (t : ℝ) : τ t ∈ Icc 0 T' := ⟨le_min (le_max_right t 0) hT'0.le, min_le_right _ _⟩
  have hτ_id {t : ℝ} (ht : t ∈ Icc 0 T') : τ t = t := by simp [τ, ht.1, ht.2]
  have hf_τ {g : ℝ → W1Euc d} (hg : ContinuousOn g (Ico 0 T)) : Continuous (fun t ↦ g (τ t)) :=
    hg.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      fun t ↦ ⟨(hτ_mem t).1, (hτ_mem t).2.trans_lt hT'T⟩
  have hf₁_τ := hf_τ hf₁'.2.1
  have hf₂_τ := hf_τ hf₂'.2.1
  have hsupp_ball {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
      (hμ : μ (Metric.closedBall 0 Rstar)ᶜ = 0) : ∫ y, ‖y‖ ∂μ ≤ Rstar := by
    calc ∫ y, ‖y‖ ∂μ ≤ ∫ _, Rstar ∂μ :=
          integral_mono_ae ((integrable_const Rstar).mono' continuous_norm.aestronglyMeasurable
            ((ae_iff.2 hμ).mono fun y hy ↦ by
              simpa [Metric.mem_closedBall, dist_zero_right] using hy))
            (integrable_const Rstar) ((ae_iff.2 hμ).mono fun y hy ↦ by
              simpa [Metric.mem_closedBall, dist_zero_right] using hy)
      _ = Rstar := by simp
  let v₁ (t : ℝ) (x : Euc d) : Euc d := χ x • kineticVelocity ψ (f₁ (τ t) : Measure (Euc d)) x
  let v₂ (t : ℝ) (x : Euc d) : Euc d := χ x • kineticVelocity ψ (f₂ (τ t) : Measure (Euc d)) x
  have hv_norm_ball {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
      (hμ1 : TauCeti.HasFiniteMoment 1 μ)
      (hμ : μ (Metric.closedBall 0 Rstar)ᶜ = 0) {z : Euc d} (hz : ‖z‖ ≤ Rstar + 2) :
      ‖kineticVelocity ψ μ z‖ ≤ M_v := by
    calc ‖kineticVelocity ψ μ z‖ ≤ ψM * (∫ y, ‖y‖ ∂μ + ‖z‖) :=
          norm_kineticVelocity_le hψ.nonneg hψ_bd hμ1 z
      _ ≤ ψM * (Rstar + (Rstar + 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hsupp_ball hμ) hz) hψM0
      _ = M_v := by dsimp [M_v]; ring
  have hv_lip_gen {g : ℝ → W1Euc d} (hg_supp : ∀ t, ((g t : ProbEuc d) : Measure (Euc d))
      (Metric.closedBall 0 Rstar)ᶜ = 0) (t : ℝ) :
      LipschitzWith L_v (fun x ↦ χ x • kineticVelocity ψ (g t : Measure (Euc d)) x) := by
    refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
    change ‖χ z • kineticVelocity ψ (g t : Measure (Euc d)) z -
        χ z' • kineticVelocity ψ (g t : Measure (Euc d)) z'‖ ≤ (L_v : ℝ) * dist z z'
    have hχ_eq_zero {w : Euc d} (hw : Rstar + 2 ≤ ‖w‖) : χ w = 0 :=
      Function.notMem_support.1 (by
        rw [χ.support_eq, Metric.mem_ball, dist_zero_right]; exact not_lt.2 hw)
    have hv_bd {w : Euc d} (hw : ‖w‖ ≤ Rstar + 2) :
        ‖kineticVelocity ψ (g t : Measure (Euc d)) w‖ ≤ M_v :=
      hv_norm_ball (g t).hasFiniteMoment (hg_supp t) hw
    have h_mix {a b : Euc d} (ha : ‖a‖ < Rstar + 2) (hb : Rstar + 2 ≤ ‖b‖) :
        ‖χ a • kineticVelocity ψ (g t : Measure (Euc d)) a -
          χ b • kineticVelocity ψ (g t : Measure (Euc d)) b‖ ≤ (L_v : ℝ) * dist a b := by
      rw [hχ_eq_zero hb, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs,
        show |χ a| = |χ a - χ b| by rw [hχ_eq_zero hb, sub_zero]]
      calc |χ a - χ b| * ‖kineticVelocity ψ (g t : Measure (Euc d)) a‖
          ≤ (Cχ * dist a b) * M_v := mul_le_mul (hχ_dist a b) (hv_bd ha.le) (norm_nonneg _)
            (mul_nonneg hCχ0 dist_nonneg)
        _ ≤ (L_v : ℝ) * dist a b := by
            rw [mul_right_comm]
            exact mul_le_mul_of_nonneg_right (by rw [hLv_eq]; linarith) dist_nonneg
    rcases le_or_gt (Rstar + 2) ‖z‖ with hz | hz <;>
      rcases le_or_gt (Rstar + 2) ‖z'‖ with hz' | hz'
    · rw [hχ_eq_zero hz, hχ_eq_zero hz', zero_smul, zero_smul, sub_self, norm_zero]
      exact mul_nonneg L_v.coe_nonneg dist_nonneg
    · rw [norm_sub_rev, dist_comm]; exact h_mix hz' hz
    · exact h_mix hz hz'
    · rw [show χ z • kineticVelocity ψ (g t : Measure (Euc d)) z -
          χ z' • kineticVelocity ψ (g t : Measure (Euc d)) z' =
        (χ z - χ z') • kineticVelocity ψ (g t : Measure (Euc d)) z +
          χ z' • (kineticVelocity ψ (g t : Measure (Euc d)) z -
            kineticVelocity ψ (g t : Measure (Euc d)) z') by rw [sub_smul, smul_sub]; abel]
      have h1 : ‖(χ z - χ z') • kineticVelocity ψ (g t : Measure (Euc d)) z‖ ≤
          Cχ * M_v * dist z z' := by
        rw [norm_smul, Real.norm_eq_abs, mul_right_comm]
        exact mul_le_mul (hχ_dist z z') (hv_bd hz.le) (norm_nonneg _) (mul_nonneg hCχ0 dist_nonneg)
      have hz_cb : z ∈ Metric.closedBall (0 : Euc d) (Rstar + 2) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz.le
      have hz'_cb : z' ∈ Metric.closedBall (0 : Euc d) (Rstar + 2) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz'.le
      have h2 : ‖χ z' • (kineticVelocity ψ (g t : Measure (Euc d)) z -
            kineticVelocity ψ (g t : Measure (Euc d)) z')‖ ≤ C_V * dist z z' := by
        rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
        refine (mul_le_mul χ.le_one (norm_kineticVelocity_sub_le_of_support hψ hψ_bd
          (hg_supp t) hz_cb hz'_cb) (norm_nonneg _) zero_le_one).trans_eq ?_
        rw [one_mul, dist_eq_norm]; dsimp [C_V]; ring
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by
        rw [hLv_eq]; ring))
  have hv₁_cont : Continuous (Function.uncurry v₁) :=
    (χ.continuous.comp continuous_snd).smul (continuous_kineticVelocity_uncurry hψ hψ_bd hf₁_τ)
  have hv₂_cont : Continuous (Function.uncurry v₂) :=
    (χ.continuous.comp continuous_snd).smul (continuous_kineticVelocity_uncurry hψ hψ_bd hf₂_τ)
  have hv₁_lip (t : ℝ) : LipschitzWith L_v (v₁ t) := hv_lip_gen (fun r ↦ hsupp₁ (τ r) (hτ_mem r)) t
  have hv₂_lip (t : ℝ) : LipschitzWith L_v (v₂ t) := hv_lip_gen (fun r ↦ hsupp₂ (τ r) (hτ_mem r)) t
  have hv_bd0 {g : ℝ → W1Euc d} (hg_supp : ∀ t, ((g t : ProbEuc d) : Measure (Euc d))
      (Metric.closedBall 0 Rstar)ᶜ = 0) :
      ∃ M, ∀ t, ‖χ 0 • kineticVelocity ψ (g t : Measure (Euc d)) 0‖ ≤ M :=
    ⟨M_v, fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_mul χ.le_one (hv_norm_ball (g t).hasFiniteMoment (hg_supp t)
        (by norm_num; linarith)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
  have hv₁_bound := hv_bd0 (fun r ↦ hsupp₁ (τ r) (hτ_mem r))
  have hv₂_bound := hv_bd0 (fun r ↦ hsupp₂ (τ r) (hτ_mem r))
  have hv_diff (u : ℝ) (z : Euc d) :
      ‖v₁ u z - v₂ u z‖ ≤ C_V * dist (f₁ (τ u)) (f₂ (τ u)) := by
    by_cases hz : ‖z‖ ≤ Rstar + 2
    · rw [show v₁ u z - v₂ u z = χ z • (kineticVelocity ψ (f₁ (τ u) : Measure (Euc d)) z -
          kineticVelocity ψ (f₂ (τ u) : Measure (Euc d)) z) by simp [v₁, v₂, smul_sub],
        norm_smul, Real.norm_of_nonneg χ.nonneg]
      refine (mul_le_mul χ.le_one (norm_kineticVelocity_sub_measure_le hψ hψ_bd
        (hsupp₁ _ (hτ_mem u)) (hsupp₂ _ (hτ_mem u))
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
        (norm_nonneg _) zero_le_one).trans_eq ?_
      rw [one_mul]; dsimp [C_V]; ring
    · have h0 : χ z = 0 := Function.notMem_support.1 (by
        rw [χ.support_eq, Metric.mem_ball, dist_zero_right]; exact not_lt.2 (not_le.1 hz).le)
      simp only [v₁, v₂, h0, zero_smul, sub_self, norm_zero]
      exact mul_nonneg hC_V0 dist_nonneg
  let ν₁ (t : ℝ) : FiniteMeasure (Euc d) :=
    (N₁ (τ t)).toNNReal • (f₁ (τ t) : ProbEuc d).toFiniteMeasure
  let ν₂ (t : ℝ) : FiniteMeasure (Euc d) :=
    (N₂ (τ t)).toNNReal • (f₂ (τ t) : ProbEuc d).toFiniteMeasure
  have hν_eq (Ni : ℝ → ℝ) (fi : ℝ → W1Euc d) (t : ℝ) :
      (((Ni (τ t)).toNNReal • (fi (τ t) : ProbEuc d).toFiniteMeasure : FiniteMeasure (Euc d)) :
        Measure (Euc d)) = ENNReal.ofReal (Ni (τ t)) • (fi (τ t) : Measure (Euc d)) := by
    simp [ENNReal.ofReal]
  have hν_cont_gen {Ni : ℝ → ℝ} {bi : ℝ → ℝ → ℝ} {fi : ℝ → W1Euc d}
      (hNi : HasPopulationGrowth bi Ni) (hfi_τ : Continuous (fun t ↦ fi (τ t))) :
      ContinuousOn (fun t ↦ (Ni (τ t)).toNNReal • (fi (τ t) : ProbEuc d).toFiniteMeasure)
        (Icc 0 T') :=
    continuousOn_finiteMeasure_of_continuousOn_wasserstein hfi_τ.continuousOn
      (hNi.continuousOn.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
        fun t ↦ (hτ_mem t).1).continuousOn
  have hν₁_cont := hν_cont_gen hN₁ hf₁_τ
  have hν₂_cont := hν_cont_gen hN₂ hf₂_τ
  let h_src₁ (t : ℝ) : Measure (Euc d) :=
    ENNReal.ofReal (b₁ (τ t) (N₁ (τ t)) * N₁ (τ t)) • Measure.dirac (X₁ (τ t) (N₁ (τ t)))
  let h_src₂ (t : ℝ) : Measure (Euc d) :=
    ENNReal.ofReal (b₂ (τ t) (N₂ (τ t)) * N₂ (τ t)) • Measure.dirac (X₂ (τ t) (N₂ (τ t)))
  have hc_gen {bi : ℝ → ℝ → ℝ} {Ni : ℝ → ℝ} {Xi : ℝ → ℝ → Euc d} {fi₀ : W1Euc d}
      {fi : ℝ → W1Euc d} {νi : ℝ → FiniteMeasure (Euc d)}
      (hfi : IsKineticConsensusWeakSolution ψ bi Ni Xi fi₀ T fi) (hNi : HasPopulationGrowth bi Ni)
      (hXi : Measurable (fun t ↦ Xi t (Ni t))) (hνi_cont : ContinuousOn νi (Icc 0 T'))
      (hνi_eq : ∀ t, (νi t : Measure (Euc d)) =
        ENNReal.ofReal (Ni (τ t)) • (fi (τ t) : Measure (Euc d)))
      (hsuppi : ∀ t ∈ Icc 0 T', ((fi t : ProbEuc d) : Measure (Euc d))
        (Metric.closedBall 0 Rstar)ᶜ = 0)
      {vi : ℝ → Euc d → Euc d}
      (hvi_eq : ∀ t x, vi t x = χ x • kineticVelocity ψ (fi (τ t) : Measure (Euc d)) x)
      (hvi_cont : Continuous (Function.uncurry vi)) :
      IsContinuityEquationWithSource (fun t ↦ (νi t : Measure (Euc d))) vi
        (fun t ↦ ENNReal.ofReal (bi (τ t) (Ni (τ t)) * Ni (τ t)) •
          Measure.dirac (Xi (τ t) (Ni (τ t))))
        0 T' := by
    have hc0 := isContinuityEquationWithSource_of_isKineticConsensusWeakSolution hfi hNi hψ hψ_bd
      hXi hT'0 hT'T
    have hc0' : IsContinuityEquationWithSource (fun t ↦ (νi t : Measure (Euc d)))
        (fun t x ↦ kineticVelocity ψ (fi (τ t) : Measure (Euc d)) x)
        (fun t ↦ ENNReal.ofReal (bi (τ t) (Ni (τ t)) * Ni (τ t)) •
          Measure.dirac (Xi (τ t) (Ni (τ t))))
        0 T' := by simpa [hνi_eq] using hc0
    refine hc0'.congr hvi_cont.measurable (ae_of_all _ fun t _ ↦ ?_)
    have hnull : (νi t : Measure (Euc d)) (Metric.closedBall 0 Rstar)ᶜ = 0 := by
      rw [hνi_eq, smul_apply, hsuppi (τ t) (hτ_mem t), smul_zero]
    refine (ae_iff.2 hnull).mono fun x hx ↦ ?_
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ Rstar).trans
        (by dsimp [χ]; linarith))
    simp [hvi_eq t x, hχ1]
  have hc₁ : IsContinuityEquationWithSource (fun t ↦ (ν₁ t : Measure (Euc d))) v₁ h_src₁ 0 T' :=
    hc_gen hf₁ hN₁ hX₁_meas hν₁_cont (hν_eq N₁ f₁) hsupp₁ (fun _ _ ↦ rfl) hv₁_cont
  have hc₂ : IsContinuityEquationWithSource (fun t ↦ (ν₂ t : Measure (Euc d))) v₂ h_src₂ 0 T' :=
    hc_gen hf₂ hN₂ hX₂_meas hν₂_cont (hν_eq N₂ f₂) hsupp₂ (fun _ _ ↦ rfl) hv₂_cont
  let Φ₁ := ODE.nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound
  let Φ₂ := ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound
  have hFlow_diff {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T') (x : Euc d) :
      dist (Φ₁ r t x) (Φ₂ r t x) ≤ K_Φ * C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u) := by
    have h1 := dist_nonautonomousFlow_integral_le hv₁_cont hv₁_lip hv₁_bound hv₂_cont hv₂_lip
      hv₂_bound (continuous_const.mul (hf₁_τ.dist hf₂_τ)) hv_diff hrt x
    have hexp : Real.exp ((L_v : ℝ) * (t - r)) ≤ K_Φ :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) L_v.coe_nonneg)
    have hint_le : ∫ u in r..t, C_V * dist (f₁ (τ u)) (f₂ (τ u)) ≤
        C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u) := by
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hC_V0
      have hsub := intervalIntegral.integral_mono_interval hr hrt le_rfl
        (ae_of_all _ fun _ ↦ dist_nonneg)
        ((hf₁_τ.dist hf₂_τ).intervalIntegrable (μ := volume) 0 t)
      refine hsub.trans_eq (intervalIntegral.integral_congr fun u hu ↦ ?_)
      rw [hτ_id (uIcc_subset_Icc (left_mem_Icc.2 hT'0.le) ⟨hr.trans hrt, ht⟩ hu)]
    calc dist (Φ₁ r t x) (Φ₂ r t x)
        ≤ Real.exp ((L_v : ℝ) * (t - r)) * ∫ u in r..t, C_V * dist (f₁ (τ u)) (f₂ (τ u)) := h1
      _ ≤ K_Φ * (C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u)) :=
          mul_le_mul hexp hint_le (intervalIntegral.integral_nonneg hrt fun _ _ ↦ by positivity)
            hK_Φ0
      _ = K_Φ * C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u) := by ring
  have hb₁_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ b₁ r (N₁ r) :=
    ((hasPopulationGrowth_iff _ _).1 hN₁).2.2.1 r hr (N₁ r) (hN₁.pos hr).le
  have hb₂_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ b₂ r (N₂ r) :=
    ((hasPopulationGrowth_iff _ _).1 hN₂).2.2.1 r hr (N₂ r) (hN₂.pos hr).le
  have hb_cont_gen {bi : ℝ → ℝ → ℝ} {Ni : ℝ → ℝ} (hNi : HasPopulationGrowth bi Ni) :
      ContinuousOn (fun r ↦ bi r (Ni r) * Ni r) (Icc 0 T') :=
    ((((hasPopulationGrowth_iff _ _).1 hNi).2.1.comp ((continuousOn_id.prodMk hNi.continuousOn).mono
      Icc_subset_Ici_self) fun _ (hr : _ ∈ Icc 0 T') ↦ ⟨hr.1, mem_univ _⟩)).mul
      (hNi.continuousOn.mono Icc_subset_Ici_self)
  have hb₁_cont := hb_cont_gen hN₁
  have hb₂_cont := hb_cont_gen hN₂
  have hint_δX0 : 0 ≤ ∫ r in (0 : ℝ)..T', δ_X r :=
    intervalIntegral.integral_nonneg hT'0.le fun r hr ↦ (norm_nonneg _).trans (hδ_X r ⟨hr.1, hr.2⟩)
  let A_err : ℝ := N_min⁻¹ * (N_max * K_Φ * dist (f₁ 0) (f₂ 0) + 2 * T_bd * M_cap * δ_bN +
    B_b * N_max * K_Φ * ∫ r in (0 : ℝ)..T', δ_X r)
  have hA_err0 : 0 ≤ A_err :=
    mul_nonneg (inv_nonneg.2 hN_min.le)
      (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hN_max0 hK_Φ0) dist_nonneg)
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hT_bd) hM_cap0) hδ_bN0))
        (mul_nonneg (mul_nonneg (mul_nonneg hB_b hN_max0) hK_Φ0) hint_δX0))
  have h_gron_step : ∀ t ∈ Icc 0 T',
      dist (f₁ t) (f₂ t) ≤ A_err + B_gron * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u) := by
    intro t ht
    let rhs := A_err + B_gron * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u)
    have hrhs0 : 0 ≤ rhs := add_nonneg hA_err0
      (mul_nonneg hB_gron0 (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ dist_nonneg))
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero
      (f₁ t).hasFiniteMoment (f₂ t).hasFiniteMoment (0 : Euc d)]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup₂_le fun φ hφ ↦ iSup_le fun hφ0 ↦
      ENNReal.ofReal_le_ofReal ?_)).trans_eq (ENNReal.toReal_ofReal hrhs0)
    let gfun (z : Euc d) : ℝ := max (-M_cap) (min M_cap (φ z - φ 0))
    have hg_lip : LipschitzWith 1 gfun := lipschitzWith_trunc_sub M_cap hφ
    have hg_bd (z : Euc d) : ‖gfun z‖ ≤ M_cap := by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    let g : Euc d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup gfun hg_lip.continuous
      M_cap hg_bd
    have hg_dist_le (x y : Euc d) : dist (g x) (g y) ≤ dist x y := by
      change dist (gfun x) (gfun y) ≤ dist x y
      simpa using hg_lip.dist_le_mul x y
    have hg_abs_le (x : Euc d) : |g x| ≤ M_cap := by
      change |gfun x| ≤ M_cap
      simpa [Real.norm_eq_abs] using hg_bd x
    have hg_eq {z : Euc d} (hz : z ∈ Metric.closedBall (0 : Euc d) Rstar) : g z = φ z := by
      have hzR : ‖z‖ ≤ Rstar := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hφz : |φ z| ≤ M_cap := by
        calc |φ z| = dist (φ z) (φ 0) := by rw [Real.dist_eq, hφ0, sub_zero]
          _ ≤ ‖z‖ := by simpa [dist_zero_right] using hφ.dist_le_mul z 0
          _ ≤ M_cap := hzR.trans (by dsimp [M_cap]; linarith [mul_nonneg hT_bd hM_v0])
      simp [g, gfun, hφ0, min_eq_right (abs_le.1 hφz).2, max_eq_right (abs_le.1 hφz).1]
    have hg_int_eq (f : W1Euc d) (hf_s : ((f : ProbEuc d) : Measure (Euc d))
        (Metric.closedBall 0 Rstar)ᶜ = 0) :
        ∫ x, φ x ∂(f : Measure (Euc d)) = ∫ x, g x ∂(f : Measure (Euc d)) :=
      (integral_congr_ae ((ae_iff.2 hf_s).mono fun x hx ↦ hg_eq hx)).symm
    have hduh₁ := hc₁.integral_eq_duhamel hv₁_cont hv₁_lip
      (ODE.nonautonomousFlow_self v₁ hv₁_cont hv₁_lip hv₁_bound)
      (fun s x τ ↦ ODE.hasDerivAt_nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound s τ x)
      hν₁_cont (left_mem_Icc.2 hT'0.le) ht g
    have hduh₂ := hc₂.integral_eq_duhamel hv₂_cont hv₂_lip
      (ODE.nonautonomousFlow_self v₂ hv₂_cont hv₂_lip hv₂_bound)
      (fun s x τ ↦ ODE.hasDerivAt_nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound s τ x)
      hν₂_cont (left_mem_Icc.2 hT'0.le) ht g
    have hν₁_int (s : ℝ) (hs : s ∈ Icc 0 T') (F : Euc d → ℝ) :
        ∫ x, F x ∂(ν₁ s : Measure (Euc d)) = N₁ s * ∫ x, F x ∂(f₁ s : Measure (Euc d)) := by
      rw [hν_eq, integral_smul_measure, smul_eq_mul, hτ_id hs,
        ENNReal.toReal_ofReal (hN₁.pos hs.1).le]
    have hν₂_int (s : ℝ) (hs : s ∈ Icc 0 T') (F : Euc d → ℝ) :
        ∫ x, F x ∂(ν₂ s : Measure (Euc d)) = N₂ s * ∫ x, F x ∂(f₂ s : Measure (Euc d)) := by
      rw [hν_eq, integral_smul_measure, smul_eq_mul, hτ_id hs,
        ENNReal.toReal_ofReal (hN₂.pos hs.1).le]
    rw [hν₁_int t ht, hν₁_int 0 (left_mem_Icc.2 hT'0.le)] at hduh₁
    rw [hν₂_int t ht, hν₂_int 0 (left_mem_Icc.2 hT'0.le)] at hduh₂
    have h_src_eq₁ : ∫ r in (0 : ℝ)..t, ∫ x, g (Φ₁ r t x) ∂h_src₁ r =
        ∫ r in (0 : ℝ)..t, b₁ r (N₁ r) * N₁ r * g (Φ₁ r t (X₁ r (N₁ r))) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        have hr' := uIcc_subset_Icc (left_mem_Icc.2 hT'0.le) ht hr
        dsimp only [h_src₁]
        rw [integral_smul_measure, integral_dirac, smul_eq_mul, hτ_id hr',
          ENNReal.toReal_ofReal (mul_nonneg (hb₁_nn hr'.1) (hN₁.pos hr'.1).le)]
    have h_src_eq₂ : ∫ r in (0 : ℝ)..t, ∫ x, g (Φ₂ r t x) ∂h_src₂ r =
        ∫ r in (0 : ℝ)..t, b₂ r (N₂ r) * N₂ r * g (Φ₂ r t (X₂ r (N₂ r))) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        have hr' := uIcc_subset_Icc (left_mem_Icc.2 hT'0.le) ht hr
        dsimp only [h_src₂]
        rw [integral_smul_measure, integral_dirac, smul_eq_mul, hτ_id hr',
          ENNReal.toReal_ofReal (mul_nonneg (hb₂_nn hr'.1) (hN₂.pos hr'.1).le)]
    rw [h_src_eq₁] at hduh₁; rw [h_src_eq₂] at hduh₂
    have h_mass₁ :=
      hc₁.measureReal_univ_sub_eq_intervalIntegral hν₁_cont (left_mem_Icc.2 hT'0.le) ht
    have h_mass₂ :=
      hc₂.measureReal_univ_sub_eq_intervalIntegral hν₂_cont (left_mem_Icc.2 hT'0.le) ht
    have hm₁ (s : ℝ) (hs : s ∈ Icc 0 T') : (ν₁ s : Measure (Euc d)).real univ = N₁ s := by
      rw [hν_eq, measureReal_def, smul_apply, smul_eq_mul, hτ_id hs, measure_univ, mul_one,
        ENNReal.toReal_ofReal (hN₁.pos hs.1).le]
    have hm₂ (s : ℝ) (hs : s ∈ Icc 0 T') : (ν₂ s : Measure (Euc d)).real univ = N₂ s := by
      rw [hν_eq, measureReal_def, smul_apply, smul_eq_mul, hτ_id hs, measure_univ, mul_one,
        ENNReal.toReal_ofReal (hN₂.pos hs.1).le]
    have hN_diff_le : |N₂ t - N₁ t| ≤ T_bd * δ_bN := by
      rw [hm₁ t ht, hm₁ 0 (left_mem_Icc.2 hT'0.le)] at h_mass₁
      rw [hm₂ t ht, hm₂ 0 (left_mem_Icc.2 hT'0.le)] at h_mass₂
      have hsrc₁ : ∫ r in (0 : ℝ)..t, (h_src₁ r).real univ =
          ∫ r in (0 : ℝ)..t, b₁ r (N₁ r) * N₁ r :=
        intervalIntegral.integral_congr fun r hr ↦ by
          have hr' := uIcc_subset_Icc (left_mem_Icc.2 hT'0.le) ht hr
          simp [h_src₁, measureReal_def, smul_apply, measure_univ, hτ_id hr',
            ENNReal.toReal_ofReal (mul_nonneg (hb₁_nn hr'.1) (hN₁.pos hr'.1).le)]
      have hsrc₂ : ∫ r in (0 : ℝ)..t, (h_src₂ r).real univ =
          ∫ r in (0 : ℝ)..t, b₂ r (N₂ r) * N₂ r :=
        intervalIntegral.integral_congr fun r hr ↦ by
          have hr' := uIcc_subset_Icc (left_mem_Icc.2 hT'0.le) ht hr
          simp [h_src₂, measureReal_def, smul_apply, measure_univ, hτ_id hr',
            ENNReal.toReal_ofReal (mul_nonneg (hb₂_nn hr'.1) (hN₂.pos hr'.1).le)]
      rw [hsrc₁] at h_mass₁; rw [hsrc₂] at h_mass₂
      have hN_diff : N₂ t - N₁ t =
          ∫ r in (0 : ℝ)..t, (b₂ r (N₂ r) * N₂ r - b₁ r (N₁ r) * N₁ r) := by
        rw [intervalIntegral.integral_sub
          (hb₂_cont.mono (uIcc_subset_Icc (left_mem_Icc.2 hT'0.le) ht)).intervalIntegrable
          (hb₁_cont.mono (uIcc_subset_Icc (left_mem_Icc.2 hT'0.le) ht)).intervalIntegrable]
        linarith [hN0_eq]
      rw [hN_diff]
      have h_bd : ∀ r ∈ uIoc 0 t, ‖b₂ r (N₂ r) * N₂ r - b₁ r (N₁ r) * N₁ r‖ ≤ δ_bN :=
        fun r hr ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact hδ_bN r (uIcc_subset_Icc (left_mem_Icc.2 hT'0.le) ht (uIoc_subset_uIcc hr))
      calc |∫ r in (0 : ℝ)..t, (b₂ r (N₂ r) * N₂ r - b₁ r (N₁ r) * N₁ r)|
          ≤ δ_bN * |t - 0| := by
            simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const h_bd
        _ ≤ T_bd * δ_bN := by
            rw [sub_zero, abs_of_nonneg ht.1, mul_comm]
            exact mul_le_mul_of_nonneg_right (ht.2.trans hT'bd) hδ_bN0
    have hg_int_bd : |∫ x, g x ∂(f₂ t : Measure (Euc d))| ≤ M_cap := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact hg_abs_le x)).trans_eq (by simp)
    have h_init1 : ∫ x, g (Φ₁ 0 t x) ∂(f₁ 0 : Measure (Euc d)) -
        ∫ x, g (Φ₁ 0 t x) ∂(f₂ 0 : Measure (Euc d)) ≤ K_Φ * dist (f₁ 0) (f₂ 0) := by
      let ψ_i (z : Euc d) : ℝ := K_Φ⁻¹ * g (Φ₁ 0 t z)
      have hψ_i_lip : LipschitzWith 1 ψ_i := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        have hlip_Φ := ODE.lipschitzWith_nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound 0 t
        have hlt : Real.exp ((L_v : ℝ) * |t - 0|) ≤ K_Φ := Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans hT'bd)
            L_v.coe_nonneg)
        have hΦd : dist (Φ₁ 0 t x) (Φ₁ 0 t y) ≤ Real.exp ((L_v : ℝ) * |t - 0|) * dist x y :=
          hlip_Φ.dist_le_mul x y
        calc |K_Φ⁻¹ * g (Φ₁ 0 t x) - K_Φ⁻¹ * g (Φ₁ 0 t y)|
            = K_Φ⁻¹ * dist (g (Φ₁ 0 t x)) (g (Φ₁ 0 t y)) := by
              rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 (Real.exp_pos _)), Real.dist_eq]
          _ ≤ K_Φ⁻¹ * dist (Φ₁ 0 t x) (Φ₁ 0 t y) := by
              gcongr; exact hg_dist_le (Φ₁ 0 t x) (Φ₁ 0 t y)
          _ ≤ K_Φ⁻¹ * (K_Φ * dist x y) := by
              gcongr
              exact hΦd.trans (mul_le_mul_of_nonneg_right hlt dist_nonneg)
          _ = dist x y := by field_simp
      have hψ_i_int (μ : Measure (Euc d)) [IsProbabilityMeasure μ] : Integrable ψ_i μ :=
        (integrable_const (K_Φ⁻¹ * M_cap)).mono'
          (continuous_const.mul (g.continuous.comp
            ((ODE.lipschitzWith_nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound 0 t).continuous))
            |>.aestronglyMeasurable) (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (Real.exp_pos _))]
            exact mul_le_mul_of_nonneg_left (hg_abs_le _) (inv_nonneg.2 (Real.exp_pos _).le))
      have hsub := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hψ_i_lip
        (hψ_i_int (f₁ 0 : Measure (Euc d))) (hψ_i_int (f₂ 0 : Measure (Euc d)))
      have hle := (ENNReal.ofReal_le_iff_le_toReal
        (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist (f₁ 0) (f₂ 0))).1 hsub
      rw [← TauCeti.WassersteinSpace.dist_def] at hle
      have hle' := mul_le_mul_of_nonneg_left hle hK_Φ0
      have hK_ne : K_Φ ≠ 0 := (Real.exp_pos _).ne'
      have heq_l : K_Φ * (∫ x, ψ_i x ∂(f₁ 0 : Measure (Euc d)) -
          ∫ x, ψ_i x ∂(f₂ 0 : Measure (Euc d))) =
          ∫ x, g (Φ₁ 0 t x) ∂(f₁ 0 : Measure (Euc d)) -
            ∫ x, g (Φ₁ 0 t x) ∂(f₂ 0 : Measure (Euc d)) := by
        simp only [ψ_i, integral_const_mul, ← mul_sub, mul_inv_cancel_left₀ hK_ne]
      exact heq_l ▸ hle'
    have hi_g {v : ℝ → Euc d → Euc d} {Lv : ℝ≥0} (hvc : Continuous (Function.uncurry v))
        (hvl : ∀ r, LipschitzWith Lv (v r)) (hvb : ∃ M, ∀ r, ‖v r 0‖ ≤ M) :
        Integrable (fun x ↦ g (ODE.nonautonomousFlow v hvc hvl hvb 0 t x))
          (f₂ 0 : Measure (Euc d)) :=
      (integrable_const M_cap).mono' (g.continuous.comp
        (ODE.lipschitzWith_nonautonomousFlow v hvc hvl hvb 0 t).continuous).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hg_abs_le _)
    have hi1 := hi_g hv₁_cont hv₁_lip hv₁_bound
    have hi2 := hi_g hv₂_cont hv₂_lip hv₂_bound
    have h_init2 : ∫ x, (g (Φ₁ 0 t x) - g (Φ₂ 0 t x)) ∂(f₂ 0 : Measure (Euc d)) ≤
        K_Φ * C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u) := by
      calc ∫ x, (g (Φ₁ 0 t x) - g (Φ₂ 0 t x)) ∂(f₂ 0 : Measure (Euc d))
          ≤ ∫ _, (K_Φ * C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u))
              ∂(f₂ 0 : Measure (Euc d)) :=
            integral_mono (hi1.sub hi2) (integrable_const _) fun x ↦
              ((by rw [Real.dist_eq]; exact le_abs_self _ :
                g (Φ₁ 0 t x) - g (Φ₂ 0 t x) ≤ dist (g (Φ₁ 0 t x)) (g (Φ₂ 0 t x))).trans
                (hg_dist_le _ _)).trans (hFlow_diff le_rfl ht.1 ht.2 x)
        _ = K_Φ * C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u) := by simp
    let S₁ (r : ℝ) : ℝ := b₁ r (N₁ r) * N₁ r * g (Φ₁ r t (X₁ r (N₁ r)))
    let S₂ (r : ℝ) : ℝ := b₂ r (N₂ r) * N₂ r * g (Φ₂ r t (X₂ r (N₂ r)))
    have hS_int_gen {bi : ℝ → ℝ → ℝ} {Ni : ℝ → ℝ} {Xi : ℝ → ℝ → Euc d}
        {vi : ℝ → Euc d → Euc d} (hNi : HasPopulationGrowth bi Ni)
        (hXi : Measurable (fun t ↦ Xi t (Ni t)))
        (hbi_cont : ContinuousOn (fun r ↦ bi r (Ni r) * Ni r) (Icc 0 T'))
        (hbi_nn : ∀ {r}, 0 ≤ r → 0 ≤ bi r (Ni r))
        (hbi_le : ∀ r ∈ Icc 0 T', bi r (Ni r) ≤ B_b) (hNi_le : ∀ r ∈ Icc 0 T', Ni r ≤ N_max)
        (hvc : Continuous (Function.uncurry vi)) (hvl : ∀ r, LipschitzWith L_v (vi r))
        (hvb : ∃ M, ∀ r, ‖vi r 0‖ ≤ M) :
        IntervalIntegrable (fun r ↦ bi r (Ni r) * Ni r *
          g (ODE.nonautonomousFlow vi hvc hvl hvb r t (Xi r (Ni r)))) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      refine (integrableOn_const (C := B_b * N_max * M_cap)
        (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
      · have hΦ₀ : Continuous fun p : (ℝ × ℝ) × Euc d ↦
            ODE.nonautonomousFlow vi hvc hvl hvb p.1.1 p.1.2 p.2 :=
          ODE.continuous_nonautonomousFlow vi hvc hvl hvb
        have hΦc : Continuous fun p : ℝ × Euc d ↦
            ODE.nonautonomousFlow vi hvc hvl hvb p.1 t p.2 :=
          hΦ₀.comp ((continuous_fst.prodMk (continuous_const (y := t))).prodMk continuous_snd)
        have h1 : AEStronglyMeasurable (fun r ↦ bi r (Ni r) * Ni r)
            (volume.restrict (Ioc 0 t)) :=
          (hbi_cont.mono
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
            measurableSet_Ioc
        have h2 : AEStronglyMeasurable
            (fun r ↦ g (ODE.nonautonomousFlow vi hvc hvl hvb r t (Xi r (Ni r))))
            (volume.restrict (Ioc 0 t)) :=
          (g.continuous.measurable.comp
            (hΦc.measurable.comp (measurable_id.prodMk hXi))).aestronglyMeasurable
        convert h1.mul h2 using 1
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr' : r ∈ Icc 0 T' := ⟨hr.1.le, hr.2.trans ht.2⟩
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (hbi_nn hr'.1) (hNi.pos hr'.1).le)]
        exact mul_le_mul (mul_le_mul (hbi_le r hr') (hNi_le r hr') (hNi.pos hr'.1).le hB_b)
          (hg_abs_le _) (abs_nonneg _) (mul_nonneg hB_b hN_max0)
    have hS₁_int : IntervalIntegrable S₁ volume 0 t :=
      hS_int_gen hN₁ hX₁_meas hb₁_cont hb₁_nn (fun r hr ↦ (hB_b_bd r hr).1)
        (fun r hr ↦ (hN_max r hr).1) hv₁_cont hv₁_lip hv₁_bound
    have hS₂_int : IntervalIntegrable S₂ volume 0 t :=
      hS_int_gen hN₂ hX₂_meas hb₂_cont hb₂_nn (fun r hr ↦ (hB_b_bd r hr).2)
        (fun r hr ↦ (hN_max r hr).2) hv₂_cont hv₂_lip hv₂_bound
    let C_src_const : ℝ :=
      δ_bN * M_cap + B_b * N_max * (K_Φ * C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u))
    have h_src_diff : (∫ r in (0 : ℝ)..t, S₁ r) - ∫ r in (0 : ℝ)..t, S₂ r ≤
        T_bd * δ_bN * M_cap +
          T_bd * (B_b * N_max) * (K_Φ * C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u)) +
          B_b * N_max * K_Φ * ∫ r in (0 : ℝ)..T', δ_X r := by
      have hi_rhs : IntervalIntegrable (fun r ↦ C_src_const + B_b * N_max * K_Φ * δ_X r)
          volume 0 t :=
        (continuous_const.add (continuous_const.mul hδ_X_cont)).intervalIntegrable 0 t
      have h_pt : ∀ r ∈ Icc 0 t, S₁ r - S₂ r ≤ C_src_const + B_b * N_max * K_Φ * δ_X r := by
        intro r hr
        have hr' : r ∈ Icc 0 T' := ⟨hr.1, hr.2.trans ht.2⟩
        have hbN₂ : 0 ≤ b₂ r (N₂ r) * N₂ r := mul_nonneg (hb₂_nn hr'.1) (hN₂.pos hr'.1).le
        have hbN₂_le : b₂ r (N₂ r) * N₂ r ≤ B_b * N_max :=
          mul_le_mul (hB_b_bd r hr').2 (hN_max r hr').2 (hN₂.pos hr'.1).le hB_b
        have h1 : (b₁ r (N₁ r) * N₁ r - b₂ r (N₂ r) * N₂ r) * g (Φ₁ r t (X₁ r (N₁ r))) ≤
            δ_bN * M_cap := (le_abs_self _).trans <| by
          rw [abs_mul]; exact mul_le_mul (hδ_bN r hr') (hg_abs_le _) (abs_nonneg _) hδ_bN0
        have h2 : b₂ r (N₂ r) * N₂ r * (g (Φ₁ r t (X₁ r (N₁ r))) - g (Φ₂ r t (X₁ r (N₁ r)))) ≤
            B_b * N_max * (K_Φ * C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u)) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_of_nonneg hbN₂, ← Real.dist_eq]
          exact mul_le_mul hbN₂_le
            ((hg_dist_le _ _).trans (hFlow_diff hr.1 hr.2 ht.2 (X₁ r (N₁ r))))
            dist_nonneg (mul_nonneg hB_b hN_max0)
        have h3 : b₂ r (N₂ r) * N₂ r * (g (Φ₂ r t (X₁ r (N₁ r))) - g (Φ₂ r t (X₂ r (N₂ r)))) ≤
            B_b * N_max * K_Φ * δ_X r := by
          have hlip_Φ := ODE.lipschitzWith_nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound r t
          have hexp : Real.exp ((L_v : ℝ) * |t - r|) ≤ K_Φ := Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg (sub_nonneg.2 hr.2)]; linarith [hr.1, ht.2])
              L_v.coe_nonneg)
          have hΦd : dist (Φ₂ r t (X₁ r (N₁ r))) (Φ₂ r t (X₂ r (N₂ r))) ≤
              Real.exp ((L_v : ℝ) * |t - r|) * dist (X₁ r (N₁ r)) (X₂ r (N₂ r)) :=
            hlip_Φ.dist_le_mul (X₁ r (N₁ r)) (X₂ r (N₂ r))
          have hdiff : dist (g (Φ₂ r t (X₁ r (N₁ r)))) (g (Φ₂ r t (X₂ r (N₂ r)))) ≤ K_Φ * δ_X r :=
            (hg_dist_le _ _).trans (hΦd.trans
              (mul_le_mul hexp (by rw [dist_eq_norm]; exact hδ_X r hr') dist_nonneg hK_Φ0))
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_of_nonneg hbN₂, ← Real.dist_eq]
          exact (mul_le_mul hbN₂_le hdiff dist_nonneg (mul_nonneg hB_b hN_max0)).trans_eq (by ring)
        calc S₁ r - S₂ r
            = (b₁ r (N₁ r) * N₁ r - b₂ r (N₂ r) * N₂ r) * g (Φ₁ r t (X₁ r (N₁ r))) +
                b₂ r (N₂ r) * N₂ r * (g (Φ₁ r t (X₁ r (N₁ r))) - g (Φ₂ r t (X₁ r (N₁ r)))) +
                b₂ r (N₂ r) * N₂ r * (g (Φ₂ r t (X₁ r (N₁ r))) - g (Φ₂ r t (X₂ r (N₂ r)))) := by
                  dsimp [S₁, S₂]; ring
          _ ≤ C_src_const + B_b * N_max * K_Φ * δ_X r := by
                have hle := add_le_add (add_le_add h1 h2) h3
                simpa [C_src_const, add_assoc] using hle
      have h_int_mono := intervalIntegral.integral_mono_on ht.1 (hS₁_int.sub hS₂_int) hi_rhs h_pt
      rw [intervalIntegral.integral_sub hS₁_int hS₂_int] at h_int_mono
      have h_rhs_eq : ∫ r in (0 : ℝ)..t, (C_src_const + B_b * N_max * K_Φ * δ_X r) =
          t * C_src_const + B_b * N_max * K_Φ * ∫ r in (0 : ℝ)..t, δ_X r := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
            ((hδ_X_cont.intervalIntegrable (μ := volume) 0 t).const_mul (B_b * N_max * K_Φ)),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          intervalIntegral.integral_const_mul]
      have hδX_mono : ∫ r in (0 : ℝ)..t, δ_X r ≤ ∫ r in (0 : ℝ)..T', δ_X r := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hδ_X_cont.intervalIntegrable (μ := volume) 0 t)
          (hδ_X_cont.intervalIntegrable (μ := volume) t T')
        have hnonneg : 0 ≤ ∫ r in t..T', δ_X r :=
          intervalIntegral.integral_nonneg ht.2 fun r hr ↦
            (norm_nonneg _).trans (hδ_X r ⟨ht.1.trans hr.1, hr.2⟩)
        linarith
      have hC_src0 : 0 ≤ C_src_const := add_nonneg (mul_nonneg hδ_bN0 hM_cap0)
        (mul_nonneg (mul_nonneg hB_b hN_max0)
          (mul_nonneg (mul_nonneg hK_Φ0 hC_V0)
            (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ dist_nonneg)))
      have h_step1 : (∫ r in (0 : ℝ)..t, S₁ r) - ∫ r in (0 : ℝ)..t, S₂ r ≤
          t * C_src_const + B_b * N_max * K_Φ * ∫ r in (0 : ℝ)..t, δ_X r := by
        rw [← h_rhs_eq]
        exact h_int_mono
      have h_step2 : t * C_src_const + B_b * N_max * K_Φ * ∫ r in (0 : ℝ)..t, δ_X r ≤
          T_bd * C_src_const + B_b * N_max * K_Φ * ∫ r in (0 : ℝ)..T', δ_X r :=
        add_le_add (mul_le_mul_of_nonneg_right (ht.2.trans hT'bd) hC_src0)
          (mul_le_mul_of_nonneg_left hδX_mono (mul_nonneg (mul_nonneg hB_b hN_max0) hK_Φ0))
      refine h_step1.trans (h_step2.trans_eq ?_)
      simp only [C_src_const]; ring
    have hN1_0_nn : 0 ≤ N₁ 0 := (hN₁.pos le_rfl).le
    have hN1_0_le : N₁ 0 ≤ N_max := (hN_max 0 (left_mem_Icc.2 hT'0.le)).1
    have hN1_t_ge : N_min ≤ N₁ t := hN₁_min.trans (hN₁.monotoneOn le_rfl ht.1 ht.1)
    have h_alg : N₁ t * (∫ x, φ x ∂(f₁ t : Measure (Euc d)) - ∫ x, φ x ∂(f₂ t : Measure (Euc d))) ≤
        N_min * rhs := by
      rw [hg_int_eq (f₁ t) (hsupp₁ t ht), hg_int_eq (f₂ t) (hsupp₂ t ht)]
      have hmain : N₁ t * (∫ x, g x ∂(f₁ t : Measure (Euc d)) -
            ∫ x, g x ∂(f₂ t : Measure (Euc d))) =
          N₁ 0 * (∫ x, g (Φ₁ 0 t x) ∂(f₁ 0 : Measure (Euc d)) -
              ∫ x, g (Φ₁ 0 t x) ∂(f₂ 0 : Measure (Euc d))) +
            N₁ 0 * ∫ x, (g (Φ₁ 0 t x) - g (Φ₂ 0 t x)) ∂(f₂ 0 : Measure (Euc d)) +
            ((∫ r in (0 : ℝ)..t, S₁ r) - ∫ r in (0 : ℝ)..t, S₂ r) +
            (N₂ t - N₁ t) * ∫ x, g x ∂(f₂ t : Measure (Euc d)) := by
        rw [← hN0_eq] at hduh₂
        rw [integral_sub hi1 hi2, mul_sub,
          show N₁ t * ∫ x, g x ∂(f₂ t : Measure (Euc d)) =
            N₂ t * ∫ x, g x ∂(f₂ t : Measure (Euc d)) -
              (N₂ t - N₁ t) * ∫ x, g x ∂(f₂ t : Measure (Euc d)) by ring,
          hduh₁, hduh₂]
        dsimp only [Φ₁, Φ₂, S₁, S₂]
        ring
      have hterm1 : N₁ 0 * (∫ x, g (Φ₁ 0 t x) ∂(f₁ 0 : Measure (Euc d)) -
            ∫ x, g (Φ₁ 0 t x) ∂(f₂ 0 : Measure (Euc d))) ≤ N_max * (K_Φ * dist (f₁ 0) (f₂ 0)) := by
        by_cases hsign : 0 ≤ ∫ x, g (Φ₁ 0 t x) ∂(f₁ 0 : Measure (Euc d)) -
            ∫ x, g (Φ₁ 0 t x) ∂(f₂ 0 : Measure (Euc d))
        · exact mul_le_mul hN1_0_le h_init1 hsign hN_max0
        · exact (mul_nonpos_of_nonneg_of_nonpos hN1_0_nn (not_le.1 hsign).le).trans
            (mul_nonneg hN_max0 (mul_nonneg hK_Φ0 dist_nonneg))
      have hterm2 : N₁ 0 * ∫ x, (g (Φ₁ 0 t x) - g (Φ₂ 0 t x)) ∂(f₂ 0 : Measure (Euc d)) ≤
          N_max * (K_Φ * C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u)) := by
        by_cases hsign : 0 ≤ ∫ x, (g (Φ₁ 0 t x) - g (Φ₂ 0 t x)) ∂(f₂ 0 : Measure (Euc d))
        · exact mul_le_mul hN1_0_le h_init2 hsign hN_max0
        · exact (mul_nonpos_of_nonneg_of_nonpos hN1_0_nn (not_le.1 hsign).le).trans
            (mul_nonneg hN_max0 (mul_nonneg (mul_nonneg hK_Φ0 hC_V0)
              (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ dist_nonneg)))
      have hterm4 : (N₂ t - N₁ t) * ∫ x, g x ∂(f₂ t : Measure (Euc d)) ≤ T_bd * δ_bN * M_cap :=
        (le_abs_self _).trans <| by
          rw [abs_mul]
          exact mul_le_mul hN_diff_le hg_int_bd (abs_nonneg _) (mul_nonneg hT_bd hδ_bN0)
      rw [hmain]
      calc N₁ 0 * (∫ x, g (Φ₁ 0 t x) ∂(f₁ 0 : Measure (Euc d)) -
              ∫ x, g (Φ₁ 0 t x) ∂(f₂ 0 : Measure (Euc d))) +
            N₁ 0 * ∫ x, (g (Φ₁ 0 t x) - g (Φ₂ 0 t x)) ∂(f₂ 0 : Measure (Euc d)) +
            ((∫ r in (0 : ℝ)..t, S₁ r) - ∫ r in (0 : ℝ)..t, S₂ r) +
            (N₂ t - N₁ t) * ∫ x, g x ∂(f₂ t : Measure (Euc d))
          ≤ N_max * (K_Φ * dist (f₁ 0) (f₂ 0)) +
              N_max * (K_Φ * C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u)) +
              (T_bd * δ_bN * M_cap +
                T_bd * (B_b * N_max) * (K_Φ * C_V * ∫ u in (0 : ℝ)..t, dist (f₁ u) (f₂ u)) +
                B_b * N_max * K_Φ * ∫ r in (0 : ℝ)..T', δ_X r) +
              T_bd * δ_bN * M_cap :=
                add_le_add (add_le_add (add_le_add hterm1 hterm2) h_src_diff) hterm4
        _ = N_min * rhs := by simp only [rhs, A_err, B_gron]; field_simp [hN_min.ne']; ring
    by_cases hpos : 0 ≤ ∫ x, φ x ∂(f₁ t : Measure (Euc d)) - ∫ x, φ x ∂(f₂ t : Measure (Euc d))
    · exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hN1_t_ge hpos).trans h_alg) hN_min
    · exact (not_le.1 hpos).le.trans hrhs0
  have hgron := le_mul_exp_of_le_add_integral hT'0.le hB_gron0
    (fun _ _ ↦ dist_nonneg)
    (continuous_dist.comp_continuousOn
      ((hf₁'.2.1.mono fun _ (hr : _ ∈ Icc 0 T') ↦ ⟨hr.1, hr.2.trans_lt hT'T⟩).prodMk
        (hf₂'.2.1.mono fun _ (hr : _ ∈ Icc 0 T') ↦ ⟨hr.1, hr.2.trans_lt hT'T⟩))) h_gron_step
  intro t ht
  calc dist (f₁ t) (f₂ t)
      ≤ A_err * Real.exp (B_gron * t) := hgron t ht
    _ ≤ A_err * E_gron := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans hT'bd) hB_gron0)) hA_err0
    _ = K_init * dist (f₁ 0) (f₂ 0) + K_src * δ_bN + K_X * ∫ r in (0 : ℝ)..T', δ_X r := by
        simp only [A_err, K_init, K_src, K_X]; ring

/-- **Theorem 4 (`\label{thm: Well_posedness2}`, `1`-Wasserstein stability):**
if `ψ ≤ ψM`, `f₀, f₀'` are supported in `closedBall 0 Rin`, and `‖X t (N t)‖ ≤ XB` on `[0, T)`,
then there exists `C_T > 0` (depending only on `ψ, Lψ, ψM, b, N, T, Rin, XB`) such that
`dist (f t) (f' t) ≤ C_T * dist f₀ f₀'` for all `t ∈ [0, T)`. -/
theorem wasserstein_dist_le_of_isKineticConsensusWeakSolution
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB T : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB) (hT : 0 < T)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) :
    ∃ C_T > 0,
      ∀ {f₀ f₀' : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
        {f f' : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))},
        ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0 →
        ((f₀' : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0 →
        IsKineticConsensusWeakSolution ψ b N X f₀ T f →
        IsKineticConsensusWeakSolution ψ b N X f₀' T f' →
        ∀ t ∈ Ico 0 T, dist (f t) (f' t) ≤ C_T * dist f₀ f₀' := by
  let Rstar := max Rin XB
  have hb_cont : ContinuousOn (fun t ↦ b t (N t)) (Icc 0 T) :=
    ((hasPopulationGrowth_iff _ _).1 hN).2.1.comp (continuousOn_id.prodMk
      (hN.continuousOn.mono Icc_subset_Ici_self)) fun _ (ht : _ ∈ Icc 0 T) ↦ ⟨ht.1, mem_univ _⟩
  obtain ⟨B_b0, hB_b0⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont
  let B_b := max B_b0 0
  obtain ⟨K_init, _, _, hK_init, _, _, hcmp⟩ :=
    wasserstein_dist_le_of_two_weak_solutions d ψ hψ hψ_bd hT.le (le_max_of_le_right hXB)
      (hN.pos le_rfl) (hN.monotoneOn le_rfl hT.le hT.le) (le_max_right B_b0 0)
  refine ⟨K_init, zero_lt_one.trans_le hK_init, fun {f₀ f₀' f f'} hf₀ hf₀' hf hf' t ht ↦ ?_⟩
  have hf_eq := (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hf
  have hf'_eq := (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hf'
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hf_eq.2.2.1, hf'_eq.2.2.1]
    exact le_mul_of_one_le_left dist_nonneg hK_init
  · let T' := (t + T) / 2
    have hT'0 : 0 < T' := by dsimp [T']; linarith [ht_pos, ht.2]
    have hT'T : T' < T := by dsimp [T']; linarith [ht.2]
    have hsupp : ∀ r ∈ Icc 0 T',
        ((f r : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 Rstar)ᶜ = 0 :=
      fun r hr ↦ measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution hf hN hψ hψ_bd
        hX_meas hRin hf₀ hX_bd ⟨hr.1, hr.2.trans_lt hT'T⟩
    have hsupp' : ∀ r ∈ Icc 0 T',
        ((f' r : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 Rstar)ᶜ = 0 :=
      fun r hr ↦ measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution hf' hN hψ hψ_bd
        hX_meas hRin hf₀' hX_bd ⟨hr.1, hr.2.trans_lt hT'T⟩
    have hX_R : ∀ r ∈ Icc 0 T', ‖X r (N r)‖ ≤ Rstar :=
      fun r hr ↦ (hX_bd r ⟨hr.1, hr.2.trans_lt hT'T⟩).trans (le_max_right Rin XB)
    have hN_le : ∀ r ∈ Icc 0 T', N r ≤ N T ∧ N r ≤ N T := fun r hr ↦
      ⟨hN.monotoneOn hr.1 hT.le (hr.2.trans hT'T.le), hN.monotoneOn hr.1 hT.le (hr.2.trans hT'T.le)⟩
    have hBb_le : ∀ r ∈ Icc 0 T', b r (N r) ≤ B_b ∧ b r (N r) ≤ B_b := fun r hr ↦ by
      have h1 := (le_abs_self (b r (N r))).trans
        (by simpa [Real.norm_eq_abs] using hB_b0 r ⟨hr.1, hr.2.trans hT'T.le⟩)
      exact ⟨h1.trans (le_max_left _ _), h1.trans (le_max_left _ _)⟩
    have hmain := hcmp (δ_X := fun _ ↦ (0 : ℝ)) hf hf' hN hN hX_meas hX_meas hT'0 hT'T hT'T.le
      hsupp hsupp' hX_R hX_R rfl le_rfl hN_le hBb_le le_rfl (fun _ _ ↦ by simp) continuous_const
      (fun _ _ ↦ by simp) t ⟨ht.1, by dsimp [T']; linarith [ht.2]⟩
    simpa [hf_eq.2.2.1, hf'_eq.2.2.1] using hmain

/-- **`1`-Wasserstein stability for arbitrary Lipschitz `ψ` given bounded support on `[0, T)`:**
truncates `ψ` at `2 * max Rin XB + 1` using support preservation. -/
theorem wasserstein_dist_le_of_isKineticConsensusWeakSolution_of_bddSupport
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB T : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB) (hT : 0 < T)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) :
    ∃ C_T > 0,
      ∀ {f₀ f₀' : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
        {f f' : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))},
        (∃ Rs : ℝ, ∀ t ∈ Ico 0 T,
          ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rs)ᶜ = 0) →
        (∃ Rs' : ℝ, ∀ t ∈ Ico 0 T,
          ((f' t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rs')ᶜ = 0) →
        ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0 →
        ((f₀' : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0 →
        IsKineticConsensusWeakSolution ψ b N X f₀ T f →
        IsKineticConsensusWeakSolution ψ b N X f₀' T f' →
        ∀ t ∈ Ico 0 T, dist (f t) (f' t) ≤ C_T * dist f₀ f₀' := by
  let Rstar := max Rin XB
  let B := 2 * Rstar + 1
  have hB0 : 0 ≤ B := by positivity
  have hψ_tr := isLipschitzCommWeight_truncatedWeight hψ hB0
  have hbd : ∀ r ≥ (0 : ℝ), ψ (min r B) ≤ ψ 0 + Lψ * B := fun r hr ↦ by
    have h1 := (le_abs_self _).trans (hψ.lip (min r B) (le_min hr hB0) 0 le_rfl)
    rw [sub_zero, abs_of_nonneg (le_min hr hB0)] at h1
    nlinarith [min_le_right r B, hψ.lipConst_nonneg]
  obtain ⟨C_T, hC_T, hstab⟩ := wasserstein_dist_le_of_isKineticConsensusWeakSolution hN hψ_tr hbd
    hX_meas hRin hXB hT hX_bd
  refine ⟨C_T, hC_T, fun {f₀ f₀' f f'} hsupp hsupp' hf₀ hf₀' hf hf' t ht ↦ ?_⟩
  have htr : IsKineticConsensusWeakSolution (fun r ↦ ψ (min r B)) b N X f₀ T f :=
    isKineticConsensusWeakSolution_truncatedWeight (R := Rstar) hf (fun τ hτ ↦
      measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution_of_bddSupport hf hN hψ
        hsupp hX_meas hRin hf₀ hX_bd hτ) (by dsimp [B, Rstar]; linarith)
  have htr' : IsKineticConsensusWeakSolution (fun r ↦ ψ (min r B)) b N X f₀' T f' :=
    isKineticConsensusWeakSolution_truncatedWeight (R := Rstar) hf' (fun τ hτ ↦
      measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution_of_bddSupport hf' hN hψ
        hsupp' hX_meas hRin hf₀' hX_bd hτ) (by dsimp [B, Rstar]; linarith)
  exact hstab hf₀ hf₀' htr htr' t ht

/-- **Theorem 4 (`\label{thm: Well_posedness2}`, uniqueness for bounded weights):**
two weak solutions sharing bounded `ψ`, `f₀` supported in `closedBall 0 Rin`, and bounded
`‖X t (N t)‖ ≤ XB` on `[0, T)` agree on `[0, T)`. -/
theorem eqOn_of_isKineticConsensusWeakSolution
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB T : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    {f f' : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB)
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hf' : IsKineticConsensusWeakSolution ψ b N X f₀ T f') :
    EqOn f f' (Ico 0 T) := by
  intro t ht
  obtain ⟨C_T, _, hstab⟩ := wasserstein_dist_le_of_isKineticConsensusWeakSolution hN hψ hψ_bd
    hX_meas hRin hXB (lt_of_le_of_lt ht.1 ht.2) hX_bd
  have hle := hstab hf₀ hf₀ hf hf' t ht
  rw [dist_self, mul_zero] at hle
  exact dist_le_zero.1 hle

/-- **Uniqueness for arbitrary Lipschitz `ψ` given bounded support on `[0, T)`:** -/
theorem eqOn_of_isKineticConsensusWeakSolution_of_bddSupport
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB T : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    {f f' : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hsupp : ∃ Rs : ℝ, ∀ t ∈ Ico 0 T,
      ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rs)ᶜ = 0)
    (hsupp' : ∃ Rs' : ℝ, ∀ t ∈ Ico 0 T,
      ((f' t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rs')ᶜ = 0)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB)
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hf' : IsKineticConsensusWeakSolution ψ b N X f₀ T f') :
    EqOn f f' (Ico 0 T) := by
  intro t ht
  obtain ⟨C_T, _, hstab⟩ := wasserstein_dist_le_of_isKineticConsensusWeakSolution_of_bddSupport
    hN hψ hX_meas hRin hXB (lt_of_le_of_lt ht.1 ht.2) hX_bd
  have hle := hstab hsupp hsupp' hf₀ hf₀ hf hf' t ht
  rw [dist_self, mul_zero] at hle
  exact dist_le_zero.1 hle

end StabilityAndUniqueness

end Papers.arxiv_2505_19791
