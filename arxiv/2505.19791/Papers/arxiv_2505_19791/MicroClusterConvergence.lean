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

public import Papers.arxiv_2505_19791.MicroVarianceBalance
public import Papers.arxiv_2505_19791.MicroWellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Compact

/-!
# Microscopic Dissipation, Bounds, and Finite-Growth Clustering

A priori uniform bounds, coercivity, `L¹` dissipation integrability (Proposition 3
`\label{proposition: Energy_bound}`), pairwise dichotomy and mono-clustering (Proposition 4
`\label{proposition: clustering}`), and finite measurable cluster partition (Corollary 2
`\label{corollary: clustering}`) for global classical solutions of `arXiv:2505.19791` without
continuity assumptions on `X`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_19791

section GlobalHelpers

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma commWeight_continuousOn (hψ : IsLipschitzCommWeight ψ Lψ) : ContinuousOn ψ (Ici 0) :=
  Metric.continuousOn_iff.2 fun r hr ε hε ↦ ⟨ε / (Lψ + 1),
    div_pos hε (by linarith [hψ.lipConst_nonneg]), fun r' hr' hd ↦ by
      have hL : 0 < Lψ + 1 := by linarith [hψ.lipConst_nonneg]
      rw [Real.dist_eq] at hd ⊢; nlinarith [mul_le_mul_of_nonneg_left hd.le
        hψ.lipConst_nonneg, hψ.lip r' hr' r hr, mul_div_cancel₀ ε hL.ne']⟩

private lemma commWeight_le_of_nonneg (hψ : IsLipschitzCommWeight ψ Lψ) {R r : ℝ} (hr0 : 0 ≤ r)
    (hrR : r ≤ R) : ψ r ≤ ψ 0 + Lψ * R := by
  have h1 := hψ.lip r hr0 0 le_rfl; rw [sub_zero, abs_of_nonneg hr0] at h1
  linarith [(le_abs_self _).trans h1, mul_le_mul_of_nonneg_left hrR hψ.lipConst_nonneg]

private lemma max_nonneg_of_bd (hN : HasPopulationGrowth b N) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀) (XB : ℝ) : 0 ≤ max R₀ XB :=
  (norm_nonneg (x₀ 0)).trans ((hx₀_bd 0 ⟨le_rfl, hN.zero_pos.le⟩).trans (le_max_left _ _))

private lemma trajectory_exp_damping_le (hN : HasPopulationGrowth b N) {T ψM R K : ℝ}
    (hψM0 : 0 ≤ ψM) (hψ_nn : ∀ r ≥ (0 : ℝ), 0 ≤ ψ r)
    (hψ_le : ∀ τ ∈ Icc 0 T, ∀ s₁ ∈ Icc 0 (N τ), ∀ s₂ ∈ Icc 0 (N τ), ψ ‖x τ s₁ - x τ s₂‖ ≤ ψM)
    (hR0 : 0 ≤ R) (hK0 : 0 ≤ K) (hx_RK : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ R + K)
    {s t t_init : ℝ} (hp : (s, t) ∈ consensusDomain N T) (ht_init0 : 0 ≤ t_init)
    (ht_init_le : t_init ≤ t) (hsN_init : s ≤ N t_init) (hinit_leR : ‖x t_init s‖ ≤ R)
    (hx_der : ∀ τ ∈ Icc t_init T,
      HasDerivWithinAt (fun u ↦ x u s) (consensusKernelField ψ N x τ s) (Icc t_init T) τ) :
    ‖x t s‖ - R ≤ (1 - Real.exp (-ψM * T)) * K := by
  have hp' := mem_consensusDomain_iff.1 hp; by_cases hleR : ‖x t s‖ ≤ R
  · exact (sub_nonpos.2 hleR).trans (mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2
      (by nlinarith [hp'.1, hp'.2.1]))) hK0)
  have hx_c : ContinuousOn (fun τ ↦ x τ s) (Icc t_init t) := fun τ hτ ↦
    (hx_der τ ⟨hτ.1, hτ.2.trans hp'.2.1⟩).continuousWithinAt.mono (Icc_subset_Icc_right hp'.2.1)
  let A := {τ ∈ Icc t_init t | ‖x τ s‖ ≤ R}; have hAb : BddAbove A := ⟨t, fun _ h ↦ h.1.2⟩
  let τ₀ := sSup A; have hτ₀ : τ₀ ∈ A := (hx_c.norm.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Iic).csSup_mem ⟨t_init, ⟨le_rfl, ht_init_le⟩, hinit_leR⟩ hAb
  have hτ₀_lt : τ₀ < t := lt_of_le_of_ne hτ₀.1.2 fun h ↦ (lt_of_not_ge hleR).not_ge (h ▸ hτ₀.2)
  have hnp_fn (τ : ℝ) (hτ : τ ∈ interior (Icc τ₀ t)) : 0 < ‖x τ s‖ := by
    rw [interior_Icc] at hτ; exact hR0.trans_lt <| by_contra fun hc ↦
      hτ.1.not_ge (le_csSup hAb ⟨⟨hτ₀.1.1.trans hτ.1.le, hτ.2.le⟩, not_lt.1 hc⟩)
  let g := fun τ ↦ Real.exp (ψM * τ) * (‖x τ s‖ - (R + K))
  have hg_anti : AntitoneOn g (Icc τ₀ t) := antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun τ ↦ Real.exp (ψM * τ) *
      (⟪x τ s, consensusKernelField ψ N x τ s⟫ / ‖x τ s‖ + ψM * (‖x τ s‖ - (R + K))))
    (convex_Icc τ₀ t) ((Real.continuous_exp.comp (continuous_const.mul
      continuous_id)).continuousOn.mul ((hx_c.mono (Icc_subset_Icc_left hτ₀.1.1)).norm.sub
      continuousOn_const))
    (fun τ hτ ↦ by
      have hnp := hnp_fn τ hτ; rw [interior_Icc] at hτ
      have hs := ((hx_der τ ⟨hτ₀.1.1.trans hτ.1.le, hτ.2.le.trans hp'.2.1⟩).hasDerivAt
        (Icc_mem_nhds (hτ₀.1.1.trans_lt hτ.1) (hτ.2.trans_le hp'.2.1))).norm_sq.sqrt
          (pow_ne_zero 2 hnp.ne')
      rw [show (fun u ↦ Real.sqrt (‖x u s‖ ^ 2)) = fun u ↦ ‖x u s‖ from
        funext fun u ↦ Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnp.le] at hs
      exact (((hasDerivAt_id τ).const_mul ψM).exp.mul (hs.sub_const (R + K))
        ).hasDerivWithinAt.congr_deriv (by dsimp [id]; field_simp [hnp.ne']; ring))
    (fun τ hτ ↦ by
      have hnp := hnp_fn τ hτ; rw [interior_Icc] at hτ
      have hτ0 := ht_init0.trans (hτ₀.1.1.trans hτ.1.le); have hτT := hτ.2.le.trans hp'.2.1
      have hsNτ := hsN_init.trans (hN.monotoneOn ht_init0 hτ0 (hτ₀.1.1.trans hτ.1.le))
      have hxτs := hx_RK (s, τ) (mem_consensusDomain_iff.2 ⟨hτ0, hτT, hp'.2.2.1, hsNτ⟩)
      have hNτ := hN.pos hτ0
      have hk : ⟪x τ s, consensusKernelField ψ N x τ s⟫ ≤ ψM * (R + K - ‖x τ s‖) * ‖x τ s‖ := by
        rw [consensusKernelField_def, inner_smul_right]; let L := innerSL ℝ (x τ s)
        by_cases hint : IntervalIntegrable (fun s' ↦ ψ ‖x τ s' - x τ s‖ • (x τ s' - x τ s))
            volume 0 (N τ)
        · have hint' : IntervalIntegrable (fun s' ↦ ψ ‖x τ s' - x τ s‖ * ⟪x τ s, x τ s' - x τ s⟫)
              volume 0 (N τ) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hNτ.le).2 <|
            (L.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hNτ.le).1
              hint)).congr (ae_of_all _ fun _ ↦ by simp [L])
          have hm := intervalIntegral.integral_mono_on hNτ.le hint' (intervalIntegrable_const
            (c := ψM * ((R + K - ‖x τ s‖) * ‖x τ s‖))) fun s' hs' ↦ by
              have hd : ⟪x τ s, x τ s' - x τ s⟫ ≤ (R + K - ‖x τ s‖) * ‖x τ s‖ := by
                rw [inner_sub_right, real_inner_self_eq_norm_sq]
                nlinarith [real_inner_le_norm (x τ s) (x τ s'), mul_le_mul_of_nonneg_left
                  (hx_RK (s', τ) (mem_consensusDomain_iff.2 ⟨hτ0, hτT, hs'.1, hs'.2⟩))
                  (norm_nonneg (x τ s))]
              exact (mul_le_mul_of_nonneg_left hd (hψ_nn _ (norm_nonneg _))).trans
                (mul_le_mul_of_nonneg_right (hψ_le τ ⟨hτ0, hτT⟩ s' hs' s ⟨hp'.2.2.1, hsNτ⟩)
                  (mul_nonneg (sub_nonneg.2 hxτs) (norm_nonneg _)))
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
          rw [show ⟪x τ s, ∫ s' in (0 : ℝ)..N τ, ψ ‖x τ s' - x τ s‖ • (x τ s' - x τ s)⟫ =
              ∫ s' in (0 : ℝ)..N τ, ψ ‖x τ s' - x τ s‖ * ⟪x τ s, x τ s' - x τ s⟫ from by
            simpa [L] using (L.intervalIntegral_comp_comm hint).symm]
          exact ((mul_le_mul_of_nonneg_left hm (inv_nonneg.2 hNτ.le)).trans_eq (by
            rw [← mul_assoc, inv_mul_cancel₀ hNτ.ne', one_mul])).trans_eq (by ring)
        · rw [intervalIntegral.integral_undef hint, inner_zero_right, mul_zero]
          exact mul_nonneg (mul_nonneg hψM0 (sub_nonneg.2 hxτs)) (norm_nonneg _)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [(div_le_iff₀ hnp).2 hk]))
  have hmul := mul_le_mul_of_nonneg_left ((hg_anti (left_mem_Icc.2 hτ₀_lt.le)
    (right_mem_Icc.2 hτ₀_lt.le) hτ₀_lt.le).trans (mul_le_mul_of_nonneg_left
      (by linarith [hτ₀.2] : ‖x τ₀ s‖ - (R + K) ≤ -K) (Real.exp_pos _).le))
    (Real.exp_pos (-(ψM * t))).le
  dsimp only [g] at hmul; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    ← mul_assoc, ← Real.exp_add, show -(ψM * t) + ψM * τ₀ = -ψM * (t - τ₀) by ring] at hmul
  nlinarith [Real.exp_le_exp.2 (by nlinarith [hp'.2.1, ht_init0.trans hτ₀.1.1] :
    -ψM * T ≤ -ψM * (t - τ₀))]

/-- Global a priori radius bound: `‖x t s‖ ≤ max R₀ XB` on `[0, N_t]`. -/
theorem norm_le_of_global_classical (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ XB : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀) (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Icc (0 : ℝ) (N t)) : ‖x t s‖ ≤ max R₀ XB := by
  have hT : 0 < t + 1 := by linarith
  rcases (isClassicalConsensusSolution_iff _ _ _ _ _ _).1 (hx (t + 1) hT) with
    ⟨_, ⟨M, hx_bd⟩, hx_init, hx_bdry, hx_der1, hx_der2⟩
  let R := max R₀ XB; have hR0 := max_nonneg_of_bd hN hx₀_bd XB
  let M₀ := max M 0; let ψM := ψ 0 + Lψ * (2 * M₀)
  have hψM0 : 0 ≤ ψM :=
    add_nonneg (hψ.nonneg 0 le_rfl) (mul_nonneg hψ.lipConst_nonneg (by positivity))
  let S := (fun p : ℝ × ℝ ↦ max (‖x p.2 p.1‖ - R) 0) '' consensusDomain N (t + 1)
  have h00 : (0, 0) ∈ consensusDomain N (t + 1) :=
    mem_consensusDomain_iff.2 ⟨le_rfl, hT.le, le_rfl, hN.zero_pos.le⟩
  have hS_bdd : BddAbove S := ⟨max (M - R) 0, by
    rintro _ ⟨p, hp, rfl⟩; exact max_le_max (sub_le_sub_right (hx_bd p hp) R) le_rfl⟩
  let K := sSup S; let c := 1 - Real.exp (-ψM * (t + 1))
  have hK0 : 0 ≤ K := (le_max_right (‖x 0 0‖ - R) 0).trans (le_csSup hS_bdd ⟨(0, 0), h00, rfl⟩)
  have hc0 : 0 ≤ c := by linarith [Real.exp_le_one_iff.2 (by nlinarith : -ψM * (t + 1) ≤ 0)]
  have hK_le : K ≤ c * K := by
    refine csSup_le ⟨_, (0, 0), h00, rfl⟩ ?_; rintro _ ⟨⟨s', τ'⟩, hp, rfl⟩
    refine max_le ?_ (mul_nonneg hc0 hK0)
    have hp' := mem_consensusDomain_iff.1 hp; by_cases hleR : ‖x τ' s'‖ ≤ R
    · exact (sub_nonpos.2 hleR).trans (mul_nonneg hc0 hK0)
    push Not at hleR
    have hx_RK : ∀ p ∈ consensusDomain N (t + 1), ‖x p.2 p.1‖ ≤ R + K := fun p h ↦ by
      linarith [le_max_left (‖x p.2 p.1‖ - R) 0, le_csSup hS_bdd ⟨p, h, rfl⟩]
    have hψ_le : ∀ τ ∈ Icc 0 (t + 1), ∀ s₁ ∈ Icc 0 (N τ), ∀ s₂ ∈ Icc 0 (N τ),
        ψ ‖x τ s₁ - x τ s₂‖ ≤ ψM := fun τ hτ s₁ hs₁ s₂ hs₂ ↦ commWeight_le_of_nonneg hψ
      (norm_nonneg _) (((norm_sub_le _ _).trans (add_le_add ((hx_bd (s₁, τ)
        (mem_consensusDomain_iff.2 ⟨hτ.1, hτ.2, hs₁.1, hs₁.2⟩)).trans (le_max_left M 0))
        ((hx_bd (s₂, τ) (mem_consensusDomain_iff.2 ⟨hτ.1, hτ.2, hs₂.1, hs₂.2⟩)).trans
          (le_max_left M 0)))).trans_eq (two_mul M₀).symm)
    rcases le_or_gt s' (N 0) with hsN0 | hsN0
    · exact trajectory_exp_damping_le hN hψM0 hψ.nonneg hψ_le hR0 hK0 hx_RK hp le_rfl hp'.1
        hsN0 ((hx_init s' ⟨hp'.2.2.1, hsN0⟩).symm ▸ (hx₀_bd s' ⟨hp'.2.2.1, hsN0⟩).trans
          (le_max_left _ _)) fun u hu ↦ hx_der1 (s', u)
            (mem_consensusDomain₁_iff.2 ⟨hp'.2.2.1, hsN0, hu.1, hu.2⟩)
    · have hτ'_pos : 0 < τ' := lt_of_le_of_ne hp'.1 fun h0 ↦ hsN0.not_ge (h0 ▸ hp'.2.2.2)
      have hs_lt : s' < N τ' := lt_of_le_of_ne hp'.2.2.2 fun heq ↦ hleR.not_ge <| by
        rw [heq, hx_bdry τ' ⟨hτ'_pos.le, hp'.2.1⟩]
        exact (hX_bd τ' hp'.1).trans (le_max_right R₀ XB)
      obtain ⟨ht₀_pos, _, ht₀_le, hNt₀⟩ :=
        populationGrowthInv_props_of_lt hN le_rfl hp'.1 hsN0 hs_lt
      have ht₀_lt : populationGrowthInv N s' < τ' :=
        lt_of_le_of_ne ht₀_le fun h ↦ hs_lt.ne (h ▸ hNt₀.symm)
      have hinit : ‖x (populationGrowthInv N s') s'‖ ≤ R := by
        have h1 := (hX_bd _ ht₀_pos.le).trans (le_max_right R₀ XB)
        rwa [← hx_bdry _ ⟨ht₀_pos.le, ht₀_lt.le.trans hp'.2.1⟩, hNt₀] at h1
      exact trajectory_exp_damping_le hN hψM0 hψ.nonneg hψ_le hR0 hK0 hx_RK hp ht₀_pos.le
        ht₀_lt.le (le_of_eq hNt₀.symm) hinit fun u hu ↦ hx_der2 (s', u)
          (mem_consensusDomain₂_iff.2 ⟨hsN0, hp'.2.2.2.trans (hN.monotoneOn hp'.1 hT.le
            hp'.2.1), hu.1, hu.2⟩)
  have hK_eq : K = 0 := le_antisymm (nonpos_of_mul_nonpos_right (by linarith)
    (by linarith [Real.exp_pos (-ψM * (t + 1))])) hK0
  linarith [le_max_left (‖x t s‖ - R) 0, (le_csSup hS_bdd ⟨(s, t),
    mem_consensusDomain_iff.2 ⟨ht, by linarith, hs.1, hs.2⟩, rfl⟩).trans_eq hK_eq]

private lemma norm_sub_le_two_mul_of_global (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ XB : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) {t s s' : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Icc (0 : ℝ) (N t)) (hs' : s' ∈ Icc (0 : ℝ) (N t)) :
    ‖x t s - x t s'‖ ≤ 2 * max R₀ XB :=
  (norm_sub_le _ _).trans (by linarith [norm_le_of_global_classical hN hψ hx₀_bd hX_bd hx ht hs,
    norm_le_of_global_classical hN hψ hx₀_bd hX_bd hx ht hs'])

private lemma hasDerivWithinAt_trajectory_of_lt (hN : HasPopulationGrowth b N)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) {t₁ t₂ s : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₁₂ : t₁ ≤ t₂) (hs0 : 0 ≤ s) (hs1 : s < N t₁) : ∀ τ ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun u ↦ x u s) (consensusKernelField ψ N x τ s) (Icc t₁ t₂) τ :=
  fun τ hτ ↦ by
  have hxT := (isClassicalConsensusSolution_iff _ _ _ _ _ _).1 (hx (t₂ + 1) (by linarith))
  rcases le_or_gt s (N 0) with hsN0 | hsN0
  · exact (hxT.2.2.2.2.1 (s, τ) (mem_consensusDomain₁_iff.2 ⟨hs0, hsN0, ht₁.trans hτ.1,
      hτ.2.trans (by linarith)⟩)).mono fun _ hu ↦ ⟨ht₁.trans hu.1, hu.2.trans (by linarith)⟩
  · obtain ⟨_, _, hinv_le, hNinv⟩ := populationGrowthInv_props_of_lt hN le_rfl ht₁ hsN0 hs1
    have hinv_lt : populationGrowthInv N s < t₁ :=
      lt_of_le_of_ne hinv_le fun h ↦ hs1.ne (h ▸ hNinv.symm)
    exact (hxT.2.2.2.2.2 (s, τ) (mem_consensusDomain₂_iff.2 ⟨hsN0, hs1.le.trans (hN.monotoneOn
      ht₁ (by linarith : 0 ≤ t₂ + 1) (ht₁₂.trans (by linarith))), hinv_lt.le.trans hτ.1,
      hτ.2.trans (by linarith)⟩)).mono fun _ hu ↦ ⟨hinv_lt.le.trans hu.1, hu.2.trans (by linarith)⟩

private lemma norm_trajectory_sub_le (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ XB : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) {t₁ t₂ s : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₁₂ : t₁ ≤ t₂) (hs0 : 0 ≤ s) (hs1 : s < N t₁) :
    ‖x t₂ s - x t₁ s‖ ≤ (ψ 0 + Lψ * (2 * max R₀ XB)) * (2 * max R₀ XB) * (t₂ - t₁) := by
  let R := max R₀ XB; have hR0 := max_nonneg_of_bd hN hx₀_bd XB
  have hCψ0 : 0 ≤ ψ 0 + Lψ * (2 * R) :=
    add_nonneg (hψ.nonneg 0 le_rfl) (mul_nonneg hψ.lipConst_nonneg (by positivity))
  refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := (ψ 0 + Lψ * (2 * R)) * (2 * R))
    (hasDerivWithinAt_trajectory_of_lt hN hx ht₁ ht₁₂ hs0 hs1) (fun τ hτ ↦ ?_) (convex_Icc t₁ t₂)
    (left_mem_Icc.2 ht₁₂) (right_mem_Icc.2 ht₁₂)).trans_eq
    (by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht₁₂)])
  have hτ0 := ht₁.trans hτ.1; have hNt := hN.pos hτ0
  rw [consensusKernelField_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNt.le),
    inv_mul_le_iff₀ hNt]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s' hs' ↦ ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg hNt.le, mul_comm])
  rw [uIoc_of_le hNt.le] at hs'; rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
  have hd := norm_sub_le_two_mul_of_global hN hψ hx₀_bd hX_bd hx hτ0 ⟨hs'.1.le, hs'.2⟩
    ⟨hs0, hs1.le.trans (hN.monotoneOn ht₁ hτ0 hτ.1)⟩
  exact mul_le_mul (commWeight_le_of_nonneg hψ (norm_nonneg _) hd) hd (norm_nonneg _) hCψ0

private lemma continuousOn_trajectory_of_lt (hN : HasPopulationGrowth b N)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) {t₀ s : ℝ} (ht₀ : 0 ≤ t₀)
    (hs0 : 0 ≤ s) (hs1 : s < N t₀) : ContinuousOn (fun t ↦ x t s) (Ici t₀) := fun t ht ↦
  ((hasDerivWithinAt_trajectory_of_lt (t₂ := t + 1) hN hx ht₀ (by linarith [show t₀ ≤ t from ht])
    hs0 hs1 t ⟨ht, by linarith⟩).continuousWithinAt).mono_of_mem_nhdsWithin <| mem_nhdsWithin.2
    ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ hu ↦ ⟨hu.2, hu.1.le⟩⟩

/-- Global bound `‖m₁(t) - X(t, N_t)‖² ≤ (2 * max R₀ XB)²`. -/
theorem microAvgBoundaryDistSq_le (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ XB : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : 0 ≤ t) :
    microAvgBoundaryDistSq N X x t ≤ (2 * max R₀ XB) ^ 2 := by
  have hNt := hN.pos ht; rw [microAvgBoundaryDistSq_def, microMomentOne_def]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (C := max R₀ XB)
    (f := fun s ↦ x t s) (a := 0) (b := N t) fun s hs ↦ norm_le_of_global_classical hN hψ
      hx₀_bd hX_bd hx ht (by rw [uIoc_of_le hNt.le] at hs; exact ⟨hs.1.le, hs.2⟩)
  rw [sub_zero, abs_of_nonneg hNt.le, mul_comm, ← inv_mul_le_iff₀ hNt,
    ← Real.norm_of_nonneg (inv_nonneg.2 hNt.le), ← norm_smul] at hi
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (by linarith [(hX_bd t ht).trans (le_max_right R₀ XB)])) 2

/-- Global bound `V(x_t) ≤ (max R₀ XB)²`. -/
theorem microVariance_le_sq (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    {R₀ XB : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : 0 ≤ t) :
    microVariance N x t ≤ (max R₀ XB) ^ 2 := by
  have hxT := hx (t + 1) (by linarith); have hNt := hN.pos ht
  rw [microVariance_eq_momentTwo_sub_norm_sq_of_sol hN hxT ⟨ht, by linarith⟩, microMomentTwo_def]
  have hi := intervalIntegral.integral_mono_on hNt.le (hxT.intervalIntegrable_norm_sq hN
    ⟨ht, by linarith⟩) intervalIntegrable_const fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_of_global_classical hN hψ hx₀_bd hX_bd hx ht hs) 2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  linarith [sq_nonneg ‖microMomentOne N x t‖, (inv_mul_le_iff₀ hNt).2 hi]

private lemma integrable_prod_Ioc_of_bound {a : ℝ} {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ p ∈ Ioc 0 a ×ˢ Ioc 0 a, ‖f p‖ ≤ C) :
    Integrable f ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 a))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 a)) := ⟨by simp⟩
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_; rw [Measure.prod_restrict]
  exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) hC

private lemma dissKernel_integrable_and_eq (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ XB : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : 0 ≤ t) :
    let μt := volume.restrict (Ioc (0 : ℝ) (N t))
    let F : ℝ × ℝ → ℝ := fun p ↦ ψ ‖x t p.1 - x t p.2‖ * ‖x t p.1 - x t p.2‖ ^ 2
    Integrable F (μt.prod μt) ∧ ∫ p, F p ∂(μt.prod μt) = N t ^ 2 * microDissipation ψ N x t ∧
      microDissipation ψ N x t ≤ (ψ 0 + Lψ * (2 * max R₀ XB)) * (2 * max R₀ XB) ^ 2 := by
  intro μt F; let R := max R₀ XB; have hR0 := max_nonneg_of_bd hN hx₀_bd XB; have hNt := hN.pos ht
  have hdm : Measurable (fun p : ℝ × ℝ ↦ ‖x t p.1 - x t p.2‖) :=
    (((hx (t + 1) (by linarith)).measurable_slice t).comp measurable_fst |>.sub
      (((hx (t + 1) (by linarith)).measurable_slice t).comp measurable_snd)).norm
  have hFm : Measurable F := by
    rw [show F = fun p : ℝ × ℝ ↦ ψ (max ‖x t p.1 - x t p.2‖ 0) * ‖x t p.1 - x t p.2‖ ^ 2 from
      funext fun _ ↦ by rw [max_eq_left (norm_nonneg _)]]
    exact (((commWeight_continuousOn hψ).comp_continuous (continuous_id.max continuous_const)
      fun _ ↦ le_max_right _ 0).measurable.comp hdm).mul (hdm.pow_const 2)
  have hCψ0 : 0 ≤ ψ 0 + Lψ * (2 * R) :=
    add_nonneg (hψ.nonneg 0 le_rfl) (mul_nonneg hψ.lipConst_nonneg (by positivity))
  let M_D := (ψ 0 + Lψ * (2 * R)) * (2 * R) ^ 2
  have hF_bd : ∀ p ∈ Ioc 0 (N t) ×ˢ Ioc 0 (N t), ‖F p‖ ≤ M_D := fun p hp ↦ by
    have hd := norm_sub_le_two_mul_of_global hN hψ hx₀_bd hX_bd hx ht
      ⟨hp.1.1.le, hp.1.2⟩ ⟨hp.2.1.le, hp.2.2⟩
    rw [Real.norm_of_nonneg (mul_nonneg (hψ.nonneg _ (norm_nonneg _)) (sq_nonneg _))]
    exact mul_le_mul (commWeight_le_of_nonneg hψ (norm_nonneg _) hd)
      (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg _) hCψ0
  have hF_int := integrable_prod_Ioc_of_bound hFm hF_bd
  have hF_eq : ∫ p, F p ∂(μt.prod μt) = N t ^ 2 * microDissipation ψ N x t := by
    rw [integral_prod _ hF_int]; simp_rw [← intervalIntegral.integral_of_le hNt.le, F]
    rw [microDissipation_def, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hNt.ne'), one_mul]
  have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  have hm := integral_mono_ae hF_int (integrable_const M_D) (by
    rw [Measure.prod_restrict]; exact ae_restrict_of_forall_mem
      (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ (le_abs_self (F p)).trans (hF_bd p hp))
  rw [integral_const, Measure.real_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
    smul_eq_mul, hF_eq, Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hNt.le] at hm
  exact ⟨hF_int, hF_eq, le_of_mul_le_mul_left (hm.trans_eq (by ring)) (sq_pos_of_pos hNt)⟩

/-- Positive lower bound on compact `[0, 2 * R]` for Type I communication weights. -/
theorem exists_pos_lower_bound_of_typeI {ψM : ℝ} (hψ : IsTypeICommWeight ψ Lψ ψM)
    {R : ℝ} (hR : 0 ≤ R) : ∃ ψ_star > (0 : ℝ), ∀ r ∈ Icc 0 (2 * R), ψ_star ≤ ψ r := by
  obtain ⟨r₀, hr₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * R)).exists_isMinOn
    ⟨0, left_mem_Icc.2 (by positivity)⟩
    ((commWeight_continuousOn hψ.isLipschitz).mono Icc_subset_Ici_self)
  exact ⟨ψ r₀, hψ.pos r₀ hr₀.1, fun _ hr ↦ hmin hr⟩

/-- Coercivity inequality `2 * ψ_* * V(x_t) ≤ D(x_t)`. -/
theorem two_mul_psi_mul_microVariance_le_microDissipation (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ XB : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    {ψ_star : ℝ} (hψ_lb : ∀ r ∈ Icc 0 (2 * max R₀ XB), ψ_star ≤ ψ r) {t : ℝ} (ht : 0 ≤ t) :
    2 * ψ_star * microVariance N x t ≤ microDissipation ψ N x t := by
  have hNt := hN.pos ht; have hxm := (hx (t + 1) (by linarith)).measurable_slice t
  let μt := volume.restrict (Ioc 0 (N t)); let H : ℝ × ℝ → ℝ := fun p ↦ ‖x t p.1 - x t p.2‖ ^ 2
  obtain ⟨hG_int, hG_eq, _⟩ := dissKernel_integrable_and_eq hN hψ hx₀_bd hX_bd hx ht
  have hH_int : Integrable H (μt.prod μt) := integrable_prod_Ioc_of_bound
    (((hxm.comp measurable_fst).sub (hxm.comp measurable_snd)).norm.pow_const 2) fun p hp ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_two_mul_of_global hN hψ hx₀_bd hX_bd
        hx ht ⟨hp.1.1.le, hp.1.2⟩ ⟨hp.2.1.le, hp.2.2⟩) 2
  have hle_prod : ψ_star * ∫ p, H p ∂(μt.prod μt) ≤
      ∫ p, ψ ‖x t p.1 - x t p.2‖ * ‖x t p.1 - x t p.2‖ ^ 2 ∂(μt.prod μt) := by
    rw [← integral_const_mul]; refine integral_mono_ae (hH_int.const_mul ψ_star) hG_int ?_
    rw [Measure.prod_restrict]; exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod
      measurableSet_Ioc) fun p hp ↦ mul_le_mul_of_nonneg_right (hψ_lb _ ⟨norm_nonneg _,
      norm_sub_le_two_mul_of_global hN hψ hx₀_bd hX_bd hx ht ⟨hp.1.1.le, hp.1.2⟩
      ⟨hp.2.1.le, hp.2.2⟩⟩) (sq_nonneg _)
  have hH_eq : ∫ p, H p ∂(μt.prod μt) =
      ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t, ‖x t s' - x t s‖ ^ 2 := by
    rw [integral_prod _ hH_int]; dsimp only [μt]
    simp_rw [← intervalIntegral.integral_of_le hNt.le, H, norm_sub_rev]
  rw [microVariance_def, ← hH_eq]; rw [hG_eq] at hle_prod
  exact (show 2 * ψ_star * ((2 * N t ^ 2)⁻¹ * ∫ p, H p ∂(μt.prod μt)) =
    (N t ^ 2)⁻¹ * (ψ_star * ∫ p, H p ∂(μt.prod μt)) by field_simp).trans_le
    ((mul_le_mul_of_nonneg_left hle_prod (inv_nonneg.2 (sq_nonneg (N t)))).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hNt.ne'), one_mul]))


end GlobalHelpers

section FiniteGrowthDissipation

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

/-- **Proposition 3**: when the population remains uniformly
bounded (`N_∞ < ∞`, i.e., `BddAbove (N '' Ici 0)`), the microscopic dissipation functional
`microDissipation ψ N x` is integrable on `[0, ∞)` without continuity on `X`. -/
theorem integrableOn_microDissipation_of_bddAbove (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0)) :
    IntegrableOn (microDissipation ψ N x) (Ici 0) volume := by
  let R := max R₀ XB
  have hb_int := (integrableOn_Ici_iff_integrableOn_Ioi).1 (hN.bddAbove_iff_integrableOn.1 hbdd)
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (microVariance N x 0 + (2 * R) ^ 2 *
    ∫ t in Ioi (0 : ℝ), b t (N t)) 0 (fun n : ℕ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le
      n.cast_nonneg).1 (intervalIntegrable_microDissipation hN hψ
        (hx ((n : ℝ) + 1) (by positivity)) ⟨n.cast_nonneg, by linarith⟩))
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
  have hn : 0 ≤ (n : ℝ) := n.cast_nonneg
  have hxT := hx ((n : ℝ) + 1) (by positivity)
  have hV_c : ContinuousOn (microVariance N x) (Icc 0 n) :=
    (continuousOn_microVariance hN hψ hxT (by positivity)).mono (Icc_subset_Icc_right (by linarith))
  have hD_int : IntervalIntegrable (microDissipation ψ N x) volume 0 n :=
    intervalIntegrable_microDissipation hN hψ hxT ⟨hn, by linarith⟩
  have hV_int : IntervalIntegrable (fun t ↦ -b t (N t) * microVariance N x t) volume 0 n := by
    have hc : ContinuousOn (fun t ↦ -b t (N t) * microVariance N x t) (uIcc 0 (n : ℝ)) := by
      rw [uIcc_of_le hn]
      exact (hN.continuousOn_rate.mono Icc_subset_Ici_self).neg.mul hV_c
    exact hc.intervalIntegrable
  have hM_int : IntervalIntegrable (fun t ↦ b t (N t) * microAvgBoundaryDistSq N X x t)
      volume 0 n :=
    intervalIntegrable_rate_mul_avgBoundaryDistSq hN hψ hxT ⟨hn, by linarith⟩
  have hVM_int : IntervalIntegrable (fun t ↦ -b t (N t) * microVariance N x t +
      b t (N t) * microAvgBoundaryDistSq N X x t) volume 0 n := hV_int.add hM_int
  have hbal := microVariance_sub_balance hN hψ hxT (left_mem_Icc.2 (by positivity))
    ⟨hn, by linarith⟩ hn
  rw [intervalIntegral.integral_sub hVM_int hD_int] at hbal
  have hIcc : uIcc 0 (n : ℝ) ⊆ Ici 0 := by rw [uIcc_of_le hn]; exact Icc_subset_Ici_self
  have hnonneg := intervalIntegral.integral_mono_on hn hVM_int
    ((hN.continuousOn_rate.mul_const ((2 * R) ^ 2)).mono hIcc).intervalIntegrable fun t ht ↦ by
      nlinarith [hN.rate_nonneg ht.1, microVariance_nonneg (x := x) (hN.pos ht.1).le,
        microAvgBoundaryDistSq_le hN hψ hx₀_bd hX_bd hx ht.1]
  have hbn_le : ∫ t in (0 : ℝ)..n, b t (N t) * (2 * R) ^ 2 ≤
      (2 * R) ^ 2 * ∫ t in Ioi (0 : ℝ), b t (N t) := by
    rw [intervalIntegral.integral_mul_const, mul_comm _ ((2 * R) ^ 2),
      intervalIntegral.integral_of_le hn, integral_Ioc_eq_integral_Ioo]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hb_int (ae_restrict_of_forall_mem
      measurableSet_Ioi fun t ht ↦ hN.rate_nonneg ht.le) Ioo_subset_Ioi_self.eventuallySubset)
      (sq_nonneg _)
  rw [intervalIntegral.integral_congr fun t ht ↦
    Real.norm_of_nonneg (microDissipation_nonneg hN hψ x (uIcc_of_le hn ▸ ht).1)]
  linarith [microVariance_nonneg (x := x) (hN.pos hn).le]

end FiniteGrowthDissipation

section FiniteGrowthClustering

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma eventually_lt_N_pair (hN : HasPopulationGrowth b N) (hbdd : BddAbove (N '' Ici 0))
    {s₁ s₂ : ℝ} (hs₁ : s₁ < sSup (N '' Ici 0)) (hs₂ : s₂ < sSup (N '' Ici 0)) :
    ∀ᶠ t in atTop, s₁ < N t ∧ s₂ < N t :=
  ((hN.tendsto_limit_of_bddAbove hbdd).eventually (lt_mem_nhds hs₁)).and
    ((hN.tendsto_limit_of_bddAbove hbdd).eventually (lt_mem_nhds hs₂))

private lemma isCoboundedUnder_pair_dist (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ XB : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀) (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0)) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ico (0 : ℝ) (sSup (N '' Ici 0)))
    (hs₂ : s₂ ∈ Ico (0 : ℝ) (sSup (N '' Ici 0))) :
    atTop.IsCoboundedUnder (· ≥ ·) (fun t ↦ ‖x t s₁ - x t s₂‖) := ⟨2 * max R₀ XB, fun _ ha ↦ by
  obtain ⟨t, hat, ht0, h1, h2⟩ := ((Filter.eventually_map.1 ha).and
    ((eventually_ge_atTop (0 : ℝ)).and (eventually_lt_N_pair hN hbdd hs₁.2 hs₂.2))).exists
  exact hat.trans (norm_sub_le_two_mul_of_global hN hψ hx₀_bd hX_bd hx ht0 ⟨hs₁.1, h1.le⟩
    ⟨hs₂.1, h2.le⟩)⟩

private lemma pair_dist_sub_le (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    {R₀ XB : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) {t₁ t₂ s s' : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hs : s ∈ Ico (0 : ℝ) (N t₁)) (hs' : s' ∈ Ico (0 : ℝ) (N t₁)) :
    |‖x t₂ s - x t₂ s'‖ - ‖x t₁ s - x t₁ s'‖| ≤
      2 * ((ψ 0 + Lψ * (2 * max R₀ XB)) * (2 * max R₀ XB)) * (t₂ - t₁) :=
  (abs_norm_sub_norm_le _ _).trans <| by
    rw [show (x t₂ s - x t₂ s') - (x t₁ s - x t₁ s') =
      (x t₂ s - x t₁ s) - (x t₂ s' - x t₁ s') by abel]
    linarith [norm_sub_le (x t₂ s - x t₁ s) (x t₂ s' - x t₁ s'),
      norm_trajectory_sub_le hN hψ hx₀_bd hX_bd hx ht₁ ht₁₂ hs.1 hs.2,
      norm_trajectory_sub_le hN hψ hx₀_bd hX_bd hx ht₁ ht₁₂ hs'.1 hs'.2]

private lemma pair_dist_floor_bound (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ XB : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀) (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) {δ T₀ t s s' : ℝ} {K : ℕ}
    (hδ : 0 < δ) (ht : max T₀ 0 + δ + (K : ℝ) * δ ≤ t) (hs0 : 0 ≤ s) (hs'0 : 0 ≤ s')
    (hN_ev : ∀ u ≥ T₀, s < N u ∧ s' < N u) :
    let k := Nat.floor (t / δ)
    K ≤ k ∧ s < N ((k : ℝ) * δ) ∧ s' < N ((k : ℝ) * δ) ∧
      |‖x t s - x t s'‖ - ‖x ((k : ℝ) * δ) s - x ((k : ℝ) * δ) s'‖| ≤
        2 * ((ψ 0 + Lψ * (2 * max R₀ XB)) * (2 * max R₀ XB)) * δ := by
  intro k; have ht0 : 0 ≤ t := by linarith [le_max_right T₀ 0, mul_nonneg K.cast_nonneg hδ.le]
  have hk_le : (k : ℝ) * δ ≤ t := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg ht0 hδ.le))
  have hk_gt : t - δ < (k : ℝ) * δ := by
    have hlt := Nat.lt_floor_add_one (t / δ); rw [div_lt_iff₀ hδ] at hlt
    change t < ((k : ℝ) + 1) * δ at hlt; linarith
  obtain ⟨hsN, hs'N⟩ := hN_ev ((k : ℝ) * δ)
    (by linarith [le_max_left T₀ 0, mul_nonneg K.cast_nonneg hδ.le])
  have := hψ.nonneg 0 le_rfl; have := hψ.lipConst_nonneg; have := max_nonneg_of_bd hN hx₀_bd XB
  exact ⟨Nat.le_floor ((le_div_iff₀ hδ).2 (by linarith [le_max_right T₀ 0])), hsN, hs'N,
    (pair_dist_sub_le hN hψ hx₀_bd hX_bd hx (mul_nonneg k.cast_nonneg hδ.le) hk_le
      ⟨hs0, hsN⟩ ⟨hs'0, hs'N⟩).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩

private lemma prod_measure_strip_le (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ XB : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) (hbdd : BddAbove (N '' Ici 0))
    {ε lo hi cε δ : ℝ} (hcε : 0 < cε) (hδ : 0 < δ)
    (hψ_lb : ∀ r ∈ Icc (lo - ε / 4) (min (hi + ε / 4) (2 * max R₀ XB)), cε ≤ ψ r * r ^ 2)
    (hLδ : 2 * ((ψ 0 + Lψ * (2 * max R₀ XB)) * (2 * max R₀ XB)) * δ ≤ ε / 4)
    (tₖ : ℝ) (htₖ : 0 ≤ tₖ) :
    let N_inf := sSup (N '' Ici 0)
    let μp := (volume.restrict (Ico (0 : ℝ) N_inf)).prod (volume.restrict (Ico (0 : ℝ) N_inf))
    let V : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ∈ Ico 0 (N tₖ) ∧ p.2 ∈ Ico 0 (N tₖ) ∧
      lo ≤ ‖x tₖ p.1 - x tₖ p.2‖ ∧ ‖x tₖ p.1 - x tₖ p.2‖ ≤ hi }
    MeasurableSet V ∧
      δ * cε * (μp V).toReal ≤ N_inf ^ 2 * ∫ τ in tₖ..(tₖ + δ), microDissipation ψ N x τ := by
  intro N_inf μp V; let nm : ℝ × ℝ → ℝ := fun p ↦ ‖x tₖ p.1 - x tₖ p.2‖
  have hxmt := (hx (tₖ + 1) (by linarith)).measurable_slice tₖ
  have hnm : Measurable nm := ((hxmt.comp measurable_fst).sub (hxmt.comp measurable_snd)).norm
  have hV_meas : MeasurableSet V := by
    rw [show V = ((Prod.fst ⁻¹' Ico 0 (N tₖ)) ∩ (Prod.snd ⁻¹' Ico 0 (N tₖ))) ∩
        ((nm ⁻¹' Ici lo) ∩ (nm ⁻¹' Iic hi)) by ext; simp [V, nm, and_assoc]]
    exact ((measurableSet_Ico.preimage measurable_fst).inter (measurableSet_Ico.preimage
      measurable_snd)).inter ((measurableSet_Ici.preimage hnm).inter (measurableSet_Iic.preimage
        hnm))
  have hV_sub : V ⊆ Ico 0 N_inf ×ˢ Ico 0 N_inf := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans_le (le_csSup hbdd ⟨tₖ, htₖ, rfl⟩)⟩,
     ⟨hp.2.1.1, hp.2.1.2.trans_le (le_csSup hbdd ⟨tₖ, htₖ, rfl⟩)⟩⟩
  have hμp_V : (μp V).toReal = (volume V).toReal := by
    dsimp only [μp]; rw [Measure.prod_restrict, Measure.restrict_apply hV_meas,
      inter_eq_left.2 hV_sub, ← Measure.volume_eq_prod]
  have hpoint : ∀ τ ∈ Icc tₖ (tₖ + δ),
      cε * (μp V).toReal ≤ N_inf ^ 2 * microDissipation ψ N x τ := fun τ hτ ↦ by
    have hτ0 : 0 ≤ τ := htₖ.trans hτ.1; have hNτ := hN.pos hτ0
    let μτ := volume.restrict (Ioc 0 (N τ))
    let F : ℝ × ℝ → ℝ := fun p ↦ ψ ‖x τ p.1 - x τ p.2‖ * ‖x τ p.1 - x τ p.2‖ ^ 2
    obtain ⟨_, htot_eq, _⟩ := dissKernel_integrable_and_eq hN hψ hx₀_bd hX_bd hx hτ0
    have hF_on : IntegrableOn F (Ioc 0 (N τ) ×ˢ Ioc 0 (N τ)) volume := by
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    let V' := V ∩ (Ioc 0 (N τ) ×ˢ Ioc 0 (N τ)); have hV'_sub : V' ⊆ _ := inter_subset_right
    have hZ : volume (({(0 : ℝ)} ×ˢ univ) ∪ (univ ×ˢ {(0 : ℝ)})) = 0 := by
      rw [Measure.volume_eq_prod]
      exact measure_union_null (by simp [Measure.prod_prod]) (by simp [Measure.prod_prod])
    have hvol_V : volume V ≤ volume V' := (measure_mono fun p hp ↦ by
      have hNt_le := hN.monotoneOn htₖ hτ0 hτ.1
      exact (eq_or_lt_of_le hp.1.1).elim (fun h1 ↦ Or.inr (Or.inl ⟨h1.symm, trivial⟩)) fun h1 ↦
        (eq_or_lt_of_le hp.2.1.1).elim (fun h2 ↦ Or.inr (Or.inr ⟨trivial, h2.symm⟩)) fun h2 ↦
          Or.inl ⟨hp, ⟨h1, hp.1.2.le.trans hNt_le⟩, ⟨h2, hp.2.1.2.le.trans hNt_le⟩⟩).trans
      ((measure_union_le V' (({(0 : ℝ)} ×ˢ univ) ∪ (univ ×ˢ {(0 : ℝ)}))).trans
        (by rw [hZ, add_zero]))
    have hV'_fin : volume V' ≠ ⊤ := ((measure_mono hV'_sub).trans_lt (by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top])).ne
    have hm := setIntegral_mono_on (integrableOn_const (C := cε) (hs := hV'_fin))
      (hF_on.mono_set hV'_sub) (hV_meas.inter (measurableSet_Ioc.prod measurableSet_Ioc))
      fun p hp ↦ by
        have hpd := pair_dist_sub_le hN hψ hx₀_bd hX_bd hx htₖ hτ.1 hp.1.1 hp.1.2.1
        have := hψ.nonneg 0 le_rfl; have := hψ.lipConst_nonneg
        have := max_nonneg_of_bd hN hx₀_bd XB
        have hstep := abs_sub_le_iff.1 (hpd.trans ((mul_le_mul_of_nonneg_left
          (by linarith [hτ.2]) (by positivity)).trans hLδ))
        have h2R := norm_sub_le_two_mul_of_global hN hψ hx₀_bd hX_bd hx hτ0
          ⟨hp.2.1.1.le, hp.2.1.2⟩ ⟨hp.2.2.1.le, hp.2.2.2⟩
        exact hψ_lb _ ⟨by linarith [hp.1.2.2.1], le_min (by linarith [hp.1.2.2.2]) h2R⟩
    rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] at hm
    refine (hμp_V ▸ mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hV'_fin hvol_V) hcε.le).trans
      (hm.trans ((setIntegral_mono_set hF_on (Eventually.of_forall fun p ↦ mul_nonneg
        (hψ.nonneg _ (norm_nonneg _)) (sq_nonneg _)) hV'_sub.eventuallySubset).trans ?_))
    rw [show ∫ p in Ioc 0 (N τ) ×ˢ Ioc 0 (N τ), F p = ∫ p, F p ∂(μτ.prod μτ) by
      dsimp only [μτ]; rw [Measure.volume_eq_prod, Measure.prod_restrict], htot_eq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hNτ.le (le_csSup hbdd ⟨τ, hτ0, rfl⟩) 2)
      (microDissipation_nonneg hN hψ x hτ0)
  have hD_int := (intervalIntegrable_microDissipation (t := tₖ + δ) hN hψ
    (hx (tₖ + δ + 1) (by linarith [htₖ, hδ.le]))
    ⟨by linarith [htₖ, hδ.le], by linarith⟩).mono_set (by
      rw [uIcc_of_le (by linarith : tₖ ≤ tₖ + δ), uIcc_of_le (by linarith : 0 ≤ tₖ + δ)]
      exact Icc_subset_Icc_left htₖ)
  have hmono := intervalIntegral.integral_mono_on (by linarith : tₖ ≤ tₖ + δ)
    intervalIntegrable_const (hD_int.const_mul (N_inf ^ 2)) hpoint
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, add_sub_cancel_left,
    smul_eq_mul, ← mul_assoc] at hmono; exact ⟨hV_meas, hmono⟩

private lemma pair_sim_measurableSet (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (sSup (N '' Ici 0))) :
    MeasurableSet { s' ∈ Ico (0 : ℝ) (sSup (N '' Ici 0)) |
      Tendsto (fun t ↦ ‖x t s - x t s'‖) atTop (𝓝 0) } := by
  let N_inf := sSup (N '' Ici 0); let I : Set ℝ := Ico 0 N_inf
  let R := max R₀ XB; have hR0 := max_nonneg_of_bd hN hx₀_bd XB
  let L_p := 2 * ((ψ 0 + Lψ * (2 * R)) * (2 * R)) + 1
  have hL_p : 0 < L_p := by
    have := hψ.nonneg 0 le_rfl; have := hψ.lipConst_nonneg; dsimp [L_p]; positivity
  let δm (m : ℕ) : ℝ := 1 / (4 * L_p * ((m : ℝ) + 1))
  have hδm (m : ℕ) : 0 < δm m := by dsimp [δm]; positivity
  let A (m k : ℕ) : Set ℝ :=
    { s' ∈ I | ‖x ((k : ℝ) * δm m) s - x ((k : ℝ) * δm m) s'‖ ≤ 1 / (2 * ((m : ℝ) + 1)) }
  rw [show { s' ∈ I | Tendsto (fun t ↦ ‖x t s - x t s'‖) atTop (𝓝 0) } =
      ⋂ m : ℕ, ⋃ K : ℕ, ⋂ k : ℕ, ⋂ (_ : K ≤ k), A m k by
    ext s'; refine ⟨fun ⟨hs'I, hs'⟩ ↦ mem_iInter.2 fun m ↦ mem_iUnion.2 ?_, fun hm ↦ ?_⟩
    · obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hs' (1 / (2 * ((m : ℝ) + 1))) (by positivity)
      refine ⟨Nat.ceil (max T 0 / δm m), mem_iInter.2 fun k ↦ mem_iInter.2 fun hk ↦ ⟨hs'I, ?_⟩⟩
      have := (div_le_iff₀ (hδm m)).1 (Nat.ceil_le.1 hk)
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using
        (hT _ (by linarith [le_max_left T 0])).le
    · have hs'I : s' ∈ I := let ⟨_, hK⟩ := mem_iUnion.1 (mem_iInter.1 hm 0)
        (mem_iInter.1 (mem_iInter.1 hK _) le_rfl).1
      refine ⟨hs'I, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
      obtain ⟨m, hm'⟩ := exists_nat_gt (ε⁻¹)
      have hεm : 1 / ((m : ℝ) + 1) < ε := by
        rw [one_div, inv_lt_comm₀ (by positivity) hε]; linarith
      obtain ⟨K, hK⟩ := mem_iUnion.1 (mem_iInter.1 hm m)
      obtain ⟨T₀, hT₀⟩ := (eventually_lt_N_pair hN hbdd hs.2 hs'I.2).exists_forall_of_atTop
      refine ⟨max T₀ 0 + δm m + (K : ℝ) * δm m, fun t ht ↦ ?_⟩
      obtain ⟨hK_le, _, _, hpd⟩ := pair_dist_floor_bound hN hψ hx₀_bd
        hX_bd hx (hδm m) ht hs.1 hs'I.1 hT₀
      have hAk := (mem_iInter.1 (mem_iInter.1 hK (Nat.floor (t / δm m))) hK_le).2
      have hpd' : |‖x t s - x t s'‖ - ‖x ((Nat.floor (t / δm m) : ℝ) * δm m) s -
          x ((Nat.floor (t / δm m) : ℝ) * δm m) s'‖| ≤ 1 / (4 * ((m : ℝ) + 1)) := by
        calc |‖x t s - x t s'‖ - ‖x ((Nat.floor (t / δm m) : ℝ) * δm m) s -
              x ((Nat.floor (t / δm m) : ℝ) * δm m) s'‖|
            ≤ L_p * δm m := hpd.trans (mul_le_mul_of_nonneg_right
              (by dsimp only [L_p, R]; linarith) (hδm m).le)
          _ = 1 / (4 * ((m : ℝ) + 1)) := by dsimp only [δm]; field_simp [hL_p.ne']
      have hstep := (abs_le.1 hpd').2; have hm0 : 0 < (m : ℝ) + 1 := by positivity
      have h34 : 1 / (2 * ((m : ℝ) + 1)) + 1 / (4 * ((m : ℝ) + 1)) < 1 / ((m : ℝ) + 1) := by
        rw [show 1 / (2 * ((m : ℝ) + 1)) + 1 / (4 * ((m : ℝ) + 1)) =
          (3 / 4 : ℝ) / ((m : ℝ) + 1) by field_simp; ring]; gcongr; norm_num
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; linarith]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_Ico.inter (measurableSet_Iic.preimage
      (measurable_const.sub ((hx ((k : ℝ) * δm m + 1)
        (by linarith [mul_nonneg k.cast_nonneg (hδm m).le])).measurable_slice
        ((k : ℝ) * δm m))).norm)

/-- **Proposition 4**: for a strictly unit-supported Type II
communication weight and finite limiting population `N_∞ < ∞`, almost every pair of agents
`(s, s') ∈ [0, N_∞)²` either converges to consensus (`‖x t s - x t s'‖ → 0`) or stays
asymptotically separated by at least the interaction radius `1`
(`1 ≤ liminf ‖x t s - x t s'‖`). -/
theorem ae_tendsto_zero_or_liminf_ge_one_of_bddAbove (hN : HasPopulationGrowth b N)
    (hψ : IsStrictlyUnitSupportedCommWeight ψ Lψ) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0)) :
    ∀ᵐ p ∂((volume.restrict (Ico (0 : ℝ) (sSup (N '' Ici 0)))).prod
      (volume.restrict (Ico (0 : ℝ) (sSup (N '' Ici 0))))),
      Tendsto (fun t ↦ ‖x t p.1 - x t p.2‖) atTop (𝓝 0) ∨
        1 ≤ liminf (fun t ↦ ‖x t p.1 - x t p.2‖) atTop := by
  let N_inf := sSup (N '' Ici 0)
  let μp := (volume.restrict (Ico (0 : ℝ) N_inf)).prod (volume.restrict (Ico (0 : ℝ) N_inf))
  have hD_tot := integrableOn_microDissipation_of_bddAbove hN hψ.isTypeII.isLipschitz hx₀_bd
    hX_bd hx hbdd
  let L_pair := 2 * ((ψ 0 + Lψ * (2 * max R₀ XB)) * (2 * max R₀ XB)) + 1
  have hL_pair : 0 < L_pair := by
    have := hψ.isTypeII.isLipschitz.nonneg 0 le_rfl; have := hψ.isTypeII.isLipschitz.lipConst_nonneg
    have := max_nonneg_of_bd hN hx₀_bd XB; dsimp only [L_pair]; positivity
  let εf : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 4); let δf : ℕ → ℝ := fun m ↦ εf m / (4 * L_pair)
  have hε_le (m : ℕ) : εf m ≤ 1 / 4 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  let V : ℕ → ℕ → Set (ℝ × ℝ) := fun m k ↦
    { p : ℝ × ℝ | p.1 ∈ Ico 0 (N (k * δf m)) ∧ p.2 ∈ Ico 0 (N (k * δf m)) ∧
      3 * εf m / 4 ≤ ‖x (k * δf m) p.1 - x (k * δf m) p.2‖ ∧
      ‖x (k * δf m) p.1 - x (k * δf m) p.2‖ ≤ 1 - 3 * εf m / 4 }
  have hL_le : 2 * ((ψ 0 + Lψ * (2 * max R₀ XB)) * (2 * max R₀ XB)) ≤ L_pair := by
    dsimp only [L_pair]; linarith
  have hlimsup_null : ∀ m : ℕ, μp (limsup (V m) atTop) = 0 := fun m ↦ by
    have hε : 0 < εf m := by dsimp [εf]; positivity
    have hδ : 0 < δf m := div_pos hε (by positivity); have hm_le := hε_le m
    obtain ⟨r₀, hr₀K, hr₀_min⟩ := (isCompact_Icc (a := εf m / 2)
      (b := 1 - εf m / 2)).exists_isMinOn ⟨εf m / 2, left_mem_Icc.2 (by linarith)⟩
      (((commWeight_continuousOn hψ.isTypeII.isLipschitz).mono fun r (hr : r ∈ Icc _ _) ↦
        (by linarith : 0 ≤ εf m / 2).trans hr.1).mul (continuousOn_id.pow 2))
    have hcε : 0 < ψ r₀ * r₀ ^ 2 := mul_pos (hψ.pos_on ⟨(by linarith : 0 < εf m / 2).le.trans
      hr₀K.1, lt_of_le_of_lt hr₀K.2 (by linarith)⟩) (sq_pos_of_pos (lt_of_lt_of_le (by linarith)
      hr₀K.1))
    have hLδ : 2 * ((ψ 0 + Lψ * (2 * max R₀ XB)) * (2 * max R₀ XB)) * δf m ≤ εf m / 4 :=
      (mul_le_mul_of_nonneg_right hL_le hδ.le).trans_eq (by dsimp [δf]; field_simp [hL_pair.ne'])
    have hN_inf_nn : 0 ≤ N_inf := hN.zero_pos.le.trans (le_csSup hbdd ⟨0, mem_Ici.2 le_rfl, rfl⟩)
    have hsumm : Summable fun k : ℕ ↦ (μp (V m k)).toReal :=
      summable_of_sum_range_le (fun _ ↦ ENNReal.toReal_nonneg) (c := (N_inf ^ 2 /
        (δf m * (ψ r₀ * r₀ ^ 2))) * ∫ τ in Ici (0 : ℝ), microDissipation ψ N x τ) fun n ↦ by
      have hstrip (k : ℕ) : (μp (V m k)).toReal ≤ (N_inf ^ 2 / (δf m * (ψ r₀ * r₀ ^ 2))) *
          ∫ τ in ((k : ℝ) * δf m)..(((k + 1 : ℕ) : ℝ) * δf m), microDissipation ψ N x τ := by
        have h1 := (prod_measure_strip_le (lo := 3 * εf m / 4) (hi := 1 - 3 * εf m / 4) hN
          hψ.isTypeII.isLipschitz hx₀_bd hX_bd hx hbdd hcε hδ
          (fun _ hr ↦ hr₀_min ⟨by linarith [hr.1], by linarith [hr.2.trans (min_le_left _ _)]⟩)
          hLδ ((k : ℝ) * δf m) (mul_nonneg k.cast_nonneg hδ.le)).2
        rw [show (k : ℝ) * δf m + δf m = ((k + 1 : ℕ) : ℝ) * δf m by push_cast; ring] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos hδ hcε)]; nlinarith
      have hsum_int := intervalIntegral.sum_integral_adjacent_intervals (n := n)
        (a := fun k : ℕ ↦ (k : ℝ) * δf m) fun k _ ↦
          (intervalIntegrable_microDissipation hN hψ.isTypeII.isLipschitz
            (hx ((((k + 1 : ℕ) : ℝ) * δf m) + 1) (by positivity))
            ⟨mul_nonneg (Nat.cast_nonneg (k + 1)) hδ.le, by linarith⟩).mono_set (by
              rw [uIcc_of_le (mul_le_mul_of_nonneg_right (by norm_cast; omega) hδ.le),
                uIcc_of_le (mul_nonneg (Nat.cast_nonneg (k + 1)) hδ.le)]
              exact Icc_subset_Icc_left (mul_nonneg k.cast_nonneg hδ.le))
      rw [Nat.cast_zero, zero_mul] at hsum_int
      refine (Finset.sum_le_sum fun k _ ↦ hstrip k).trans ?_
      rw [← Finset.mul_sum, hsum_int, intervalIntegral.integral_of_le
        (mul_nonneg n.cast_nonneg hδ.le)]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hD_tot (ae_restrict_of_forall_mem
        measurableSet_Ici fun _ hτ ↦ microDissipation_nonneg hN hψ.isTypeII.isLipschitz x hτ)
        (Eventually.of_forall fun _ h ↦ h.1.le)) (by positivity)
    have hfin (k : ℕ) : μp (V m k) ≠ ∞ := ((measure_mono (subset_univ _)).trans_lt (by
      dsimp only [μp]; rw [← univ_prod_univ, Measure.prod_prod]
      simp only [Measure.restrict_apply .univ, univ_inter, Real.volume_Ico, sub_zero]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
    exact measure_limsup_atTop_eq_zero <| by
      rw [show ∑' k : ℕ, μp (V m k) = ENNReal.ofReal (∑' k : ℕ, (μp (V m k)).toReal) by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsumm]
        congr 1; ext k; exact (ENNReal.ofReal_toReal (hfin k)).symm]
      exact ENNReal.ofReal_ne_top
  have hmem_ae : ∀ᵐ p ∂μp, p ∈ Ico 0 N_inf ×ˢ Ico 0 N_inf := by
    rw [ae_iff, show {p | p ∉ Ico 0 N_inf ×ˢ Ico 0 N_inf} = (Ico 0 N_inf ×ˢ Ico 0 N_inf)ᶜ from rfl]
    dsimp only [μp]; rw [Measure.prod_restrict,
      Measure.restrict_apply (measurableSet_Ico.prod measurableSet_Ico).compl, compl_inter_self,
      measure_empty]
  have hnot_bad : ∀ᵐ p ∂μp, p ∉ (Ico 0 N_inf ×ˢ Ico 0 N_inf) ∩ ⋃ m : ℕ, limsup (V m) atTop := by
    rw [ae_iff]; exact measure_mono_null (fun _ hp ↦ (not_not.1 hp).2)
      (measure_iUnion_null hlimsup_null)
  filter_upwards [hmem_ae, hnot_bad] with p hp_mem hp_not_bad
  by_contra hp; refine hp_not_bad ⟨hp_mem, mem_iUnion.2 ?_⟩; push Not at hp
  rcases hp with ⟨hnot_lim, hnot_inf⟩; let f : ℝ → ℝ := fun t ↦ ‖x t p.1 - x t p.2‖
  obtain ⟨T₀, hT₀⟩ := ((eventually_lt_N_pair hN hbdd hp_mem.1.2 hp_mem.2.2).and
    (eventually_ge_atTop (0 : ℝ))).exists_forall_of_atTop
  have hf_c : ContinuousOn f (Ici T₀) :=
    ((continuousOn_trajectory_of_lt hN hx (hT₀ T₀ le_rfl).2 hp_mem.1.1 (hT₀ T₀ le_rfl).1.1).sub
      (continuousOn_trajectory_of_lt hN hx (hT₀ T₀ le_rfl).2 hp_mem.2.1 (hT₀ T₀ le_rfl).1.2)).norm
  obtain ⟨η₁, hη₁, hfreq1⟩ : ∃ η₁ > (0 : ℝ), ∃ᶠ t in atTop, η₁ ≤ f t := by
    by_contra hcon; push Not at hcon; refine hnot_lim (Metric.tendsto_atTop.2 fun η hη ↦ ?_)
    obtain ⟨T₁, hT₁⟩ := (hcon (η / 2) (half_pos hη)).exists_forall_of_atTop
    exact ⟨T₁, fun t ht ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hT₁ t ht).trans (half_lt_self hη)⟩
  have hcob := isCoboundedUnder_pair_dist hN hψ.isTypeII.isLipschitz hx₀_bd hX_bd hx hbdd
    hp_mem.1 hp_mem.2
  obtain ⟨y, hy, hfreq2⟩ : ∃ y < (1 : ℝ), ∃ᶠ t in atTop, f t ≤ y := by
    by_contra hcon; push Not at hcon; exact hnot_inf.not_ge (le_of_forall_lt_imp_le_of_dense
      fun y hy ↦ le_liminf_of_le hcob ((hcon y hy).mono fun _ h ↦ h.le))
  obtain ⟨m, hm⟩ := exists_nat_gt ((min η₁ (1 - y))⁻¹)
  have hε_lt : εf m < min η₁ (1 - y) := by
    dsimp only [εf]; rw [one_div, inv_lt_comm₀ (by positivity) (lt_min hη₁ (sub_pos.2 hy))]
    linarith
  have hδ : 0 < δf m := div_pos (by dsimp [εf]; positivity) (by positivity)
  have hεm_le := hε_le m; refine ⟨m, ?_⟩; rw [limsup_eq_iInf_iSup_of_nat]
  refine mem_iInter.2 fun K ↦ mem_iUnion.2 ?_
  obtain ⟨t₁, ht₁_val, ht₁_ge⟩ :=
    (hfreq1.and_eventually (eventually_ge_atTop (max T₀ 0 + δf m + (K : ℝ) * δf m))).exists
  obtain ⟨t₂, ht₂_val, ht₂_ge⟩ := (hfreq2.and_eventually (eventually_ge_atTop t₁)).exists
  obtain ⟨τ, hτ, hτ_in⟩ : ∃ τ ∈ Icc t₁ t₂, f τ ∈ Icc (εf m) (1 - εf m) := by
    by_cases hle : f t₁ ≤ 1 - εf m
    · exact ⟨t₁, left_mem_Icc.2 ht₂_ge, (hε_lt.trans_le (min_le_left _ _)).le.trans ht₁_val, hle⟩
    · push Not at hle
      obtain ⟨τ, hτ, hτ_eq⟩ := intermediate_value_Icc' ht₂_ge (hf_c.mono fun u hu ↦
        (le_trans (by linarith [le_max_left T₀ 0, mul_nonneg K.cast_nonneg hδ.le]) ht₁_ge).trans
          hu.1) ⟨ht₂_val.trans (by linarith [hε_lt.trans_le (min_le_right _ _)]), hle.le⟩
      exact ⟨τ, hτ, by linarith, hτ_eq.le⟩
  obtain ⟨hK_le, hp1k, hp2k, hpd⟩ := pair_dist_floor_bound hN hψ.isTypeII.isLipschitz hx₀_bd hX_bd
    hx hδ (ht₁_ge.trans hτ.1) hp_mem.1.1 hp_mem.2.1 fun u hu ↦ (hT₀ u hu).1
  have hstep := abs_sub_le_iff.1 ((hpd.trans (mul_le_mul_of_nonneg_right hL_le hδ.le)).trans_eq
    (by dsimp only [δf]; field_simp [hL_pair.ne']) :
      |‖x τ p.1 - x τ p.2‖ - ‖x ((Nat.floor (τ / δf m) : ℝ) * δf m) p.1 -
        x ((Nat.floor (τ / δf m) : ℝ) * δf m) p.2‖| ≤ εf m / 4)
  exact ⟨Nat.floor (τ / δf m), mem_iUnion.2 ⟨hK_le, ⟨⟨hp_mem.1.1, hp1k⟩, ⟨hp_mem.2.1, hp2k⟩,
    by linarith [hτ_in.1], by linarith [hτ_in.2]⟩⟩⟩

/-- **Corollary 2** and **Theorem 2(i)** cluster partition:
under the hypotheses of Proposition 4 (`N_∞ < ∞` and strictly unit-supported Type II weight `ψ`),
there exists a finite measurable partition `C : Fin J → Set ℝ` (`J ≥ 1`) of `[0, N_∞)` up to a
Lebesgue null set such that trajectories inside each `C j` synchronize (`‖x t s - x t s'‖ → 0`)
while trajectories in distinct clusters stay asymptotically separated by at least `1`. -/
theorem exists_clusterPartition_of_bddAbove (hN : HasPopulationGrowth b N)
    (hψ : IsStrictlyUnitSupportedCommWeight ψ Lψ) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0)) :
    ∃ (J : ℕ) (C : Fin J → Set ℝ),
      1 ≤ J ∧ (∀ j, MeasurableSet (C j)) ∧ (∀ j, C j ⊆ Ico (0 : ℝ) (sSup (N '' Ici 0))) ∧
      Pairwise (Function.onFun Disjoint C) ∧
      (∑ j : Fin J, (volume (C j)).toReal = sSup (N '' Ici 0)) ∧
      (volume (Ico (0 : ℝ) (sSup (N '' Ici 0)) \ ⋃ j, C j) = 0) ∧
      (∀ j, ∀ s ∈ C j, ∀ s' ∈ C j, Tendsto (fun t ↦ ‖x t s - x t s'‖) atTop (𝓝 0)) ∧
      (∀ i j, i ≠ j → ∀ s ∈ C i, ∀ s' ∈ C j,
        1 ≤ liminf (fun t ↦ ‖x t s - x t s'‖) atTop) := by
  let N_inf := sSup (N '' Ici 0); let I : Set ℝ := Ico 0 N_inf; let μ := volume.restrict I
  have hN_inf_pos : 0 < N_inf := hN.zero_pos.trans_le (le_csSup hbdd ⟨0, mem_Ici.2 le_rfl, rfl⟩)
  let R := max R₀ XB; have hR0 := max_nonneg_of_bd hN hx₀_bd XB
  let Sim (s s' : ℝ) : Prop := Tendsto (fun t ↦ ‖x t s - x t s'‖) atTop (𝓝 0)
  let Sep (s s' : ℝ) : Prop := 1 ≤ liminf (fun t ↦ ‖x t s - x t s'‖) atTop
  have hSim_symm {s s'} (h : Sim s s') : Sim s' s := by simpa [Sim, norm_sub_rev] using h
  have hSim_trans {s₁ s₂ s₃} (h12 : Sim s₁ s₂) (h23 : Sim s₂ s₃) : Sim s₁ s₃ :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h12.add h23)
      (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hSep_symm {s s'} (h : Sep s s') : Sep s' s := by simpa [Sep, norm_sub_rev] using h
  have hnot_Sep_self (s : ℝ) (h : Sep s s) : False := by
    simp only [Sep, sub_self, norm_zero, Filter.liminf_const] at h; linarith
  have hSim_Sep_disj {s s'} (hsim : Sim s s') (hsep : Sep s s') : False := by
    obtain ⟨_, h1, h2⟩ := ((eventually_lt_of_lt_liminf (u := fun t ↦ ‖x t _ - x t _‖)
      ((by norm_num : (1 / 2 : ℝ) < 1).trans_le hsep) ⟨0, Filter.eventually_map.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)⟩).and
      (hsim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists; linarith
  have hSim_Sep_trans {s₁ s₂ s₃} (hs₁ : s₁ ∈ I) (hs₃ : s₃ ∈ I)
      (h12 : Sim s₁ s₂) (h23 : Sep s₂ s₃) : Sep s₁ s₃ :=
    le_of_forall_lt_imp_le_of_dense fun y hy ↦ le_liminf_of_le
      (isCoboundedUnder_pair_dist hN hψ.isTypeII.isLipschitz hx₀_bd hX_bd hx hbdd hs₁ hs₃) <| by
      let ε := (1 - y) / 2; have hε : 0 < ε := by dsimp [ε]; linarith
      filter_upwards [eventually_lt_of_lt_liminf (u := fun t ↦ ‖x t s₂ - x t s₃‖)
        ((show y + ε < 1 by dsimp [ε]; linarith).trans_le h23) ⟨0, Filter.eventually_map.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _)⟩, h12.eventually (gt_mem_nhds hε)]
        with t ht1 ht2
      have := norm_sub_le_norm_sub_add_norm_sub (x t s₂) (x t s₁) (x t s₃)
      rw [norm_sub_rev (x t s₂) (x t s₁)] at this; linarith
  have hSim_meas : ∀ s ∈ I, MeasurableSet { s' ∈ I | Sim s s' } := fun s hs ↦
    pair_sim_measurableSet hN hψ.isTypeII.isLipschitz hx₀_bd hX_bd hx hbdd hs
  let G : Set ℝ := { s ∈ I | ∀ᵐ s' ∂μ, Sim s s' ∨ Sep s s' }
  have hG_ae : ∀ᵐ s ∂μ, s ∈ G := (ae_restrict_mem measurableSet_Ico).and (Measure.ae_ae_of_ae_prod
    (ae_tendsto_zero_or_liminf_ge_one_of_bddAbove hN hψ hx₀_bd hX_bd hx hbdd))
  have hG_ne : G.Nonempty := by_contra fun hcon ↦ by
    rw [not_nonempty_iff_eq_empty.1 hcon] at hG_ae
    have hu := congr_arg (fun m : Measure ℝ ↦ m univ)
      (Measure.measure_univ_eq_zero.1 (by simpa [ae_iff] using hG_ae))
    simp [μ, I, Real.volume_Ico] at hu; linarith [hN_inf_pos]
  obtain ⟨T_net, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).totallyBounded (1 / 3) (by norm_num)
  let S_net := hT_fin.toFinset
  let IsSep (F : Finset ℝ) : Prop := (∀ s ∈ F, s ∈ G) ∧ (F : Set ℝ).Pairwise Sep
  have hcard_le (F : Finset ℝ) : IsSep F → F.card ≤ S_net.card := fun ⟨hFG, hFsep⟩ ↦ by
    rcases F.eq_empty_or_nonempty with rfl | _; · simp
    have hN_ev := (eventually_ge_atTop (0 : ℝ)).and ((Filter.eventually_all_finset F).2 fun s hs ↦
      (hN.tendsto_limit_of_bddAbove hbdd).eventually (lt_mem_nhds (hFG s hs).1.2))
    have hsep_ev : ∀ᶠ t in atTop, ∀ p ∈ F ×ˢ F, p.1 ≠ p.2 → 2 / 3 < ‖x t p.1 - x t p.2‖ :=
      (Filter.eventually_all_finset (F ×ˢ F)).2 fun p hp ↦ by
        by_cases hne : p.1 ≠ p.2
        · rw [Finset.mem_product] at hp
          exact (eventually_lt_of_lt_liminf (u := fun t ↦ ‖x t p.1 - x t p.2‖)
            ((by norm_num : (2 / 3 : ℝ) < 1).trans_le (hFsep hp.1 hp.2 hne)) ⟨0,
              Filter.eventually_map.2 (Eventually.of_forall fun _ ↦ norm_nonneg _)⟩).mono
                fun t ht _ ↦ ht
        · exact Eventually.of_forall fun _ h ↦ (hne h).elim
    obtain ⟨t, ⟨ht0, hNt⟩, hdist_t⟩ := (hN_ev.and hsep_ev).exists
    have hcov (s : ℝ) (hs : s ∈ F) : ∃ y ∈ S_net, dist (x t s) y < 1 / 3 := by
      have hmem : x t s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
        Metric.mem_closedBall.2 <| (dist_zero_right (x t s)).symm ▸
          norm_le_of_global_classical hN hψ.isTypeII.isLipschitz hx₀_bd hX_bd hx ht0
            ⟨(hFG s hs).1.1, (hNt s hs).le⟩
      have hcov_mem := hT_cov hmem
      simp only [mem_iUnion, exists_prop] at hcov_mem
      obtain ⟨y, hyT, hyb⟩ := hcov_mem
      exact ⟨y, hT_fin.mem_toFinset.2 hyT, by simpa [Metric.mem_ball] using hyb⟩
    classical
    let φ (s : ℝ) := if hs : s ∈ F then (hcov s hs).choose else 0
    have hφ (s : ℝ) (hs : s ∈ F) : φ s ∈ S_net ∧ dist (x t s) (φ s) < 1 / 3 := by
      simp only [φ, hs, dite_true]; exact (hcov s hs).choose_spec
    refine Finset.card_le_card_of_injOn φ (fun s hs ↦ (hφ s (Finset.mem_coe.1 hs)).1)
      fun s₁ hs₁ s₂ hs₂ heq ↦ by_contra fun hne ↦ ?_
    have h23 := hdist_t (s₁, s₂) (Finset.mem_product.2 ⟨hs₁, hs₂⟩) hne; dsimp at h23
    rw [← dist_eq_norm] at h23
    linarith [dist_triangle_right (x t s₁) (x t s₂) (φ s₁), (hφ s₁ (Finset.mem_coe.1 hs₁)).2,
      heq ▸ (hφ s₂ (Finset.mem_coe.1 hs₂)).2]
  let Ks : Set ℕ := { k : ℕ | ∃ F : Finset ℝ, IsSep F ∧ F.card = k }
  have hKs_bdd : BddAbove Ks := ⟨S_net.card, by rintro _ ⟨F, hF, rfl⟩; exact hcard_le F hF⟩
  obtain ⟨s₀, hs₀⟩ := hG_ne
  have h1mem : 1 ∈ Ks := ⟨{s₀}, ⟨fun s hs ↦ by
    rcases Finset.mem_singleton.1 hs with rfl; exact hs₀, by simp⟩, Finset.card_singleton s₀⟩
  obtain ⟨F, hF_sep, hF_card⟩ := Nat.sSup_mem ⟨1, h1mem⟩ hKs_bdd
  have hcov_ae : ∀ᵐ s ∂μ, ∃ r ∈ F, Sim r s := by
    filter_upwards [hG_ae, (Filter.eventually_all_finset F).2 fun r hr ↦ (hF_sep.1 r hr).2]
      with s hsG hsr; by_contra hcon; push Not at hcon
    have hsep (r : ℝ) (hr : r ∈ F) : Sep r s := (hsr r hr).resolve_left (hcon r hr)
    have hle := le_csSup hKs_bdd ⟨insert s F, ⟨fun r hr ↦ (Finset.mem_insert.1 hr).elim
      (fun h ↦ h ▸ hsG) (hF_sep.1 r), fun r₁ hr₁ r₂ hr₂ hne ↦ by
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hr₁) with rfl | h1 <;>
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hr₂) with rfl | h2
        · exact (hne rfl).elim
        · exact hSep_symm (hsep r₂ h2)
        · exact hsep r₁ h1
        · exact hF_sep.2 h1 h2 hne⟩, rfl⟩
    rw [Finset.card_insert_of_notMem (fun hm ↦ hnot_Sep_self s (hsep s hm)), hF_card] at hle; omega
  let e := F.equivFin.symm; let C (j : Fin F.card) : Set ℝ := { s ∈ I | Sim (e j).1 s }
  have hC_meas (j : Fin F.card) : MeasurableSet (C j) := hSim_meas _ (hF_sep.1 _ (e j).2).1
  have hC_sub (j : Fin F.card) : C j ⊆ I := fun _ hs ↦ hs.1
  have hC_disj : Pairwise (Function.onFun Disjoint C) := fun i j hij ↦ disjoint_left.2
    fun s hsi hsj ↦ hSim_Sep_disj (hSim_trans hsi.2 (hSim_symm hsj.2))
      (hF_sep.2 (e i).2 (e j).2 fun heq ↦ hij (e.injective (Subtype.ext heq)))
  have hnull : volume (I \ ⋃ j, C j) = 0 := by
    have hμ0 : μ (I \ ⋃ j, C j) = 0 :=
      measure_mono_null (t := {s | ¬∃ r ∈ F, Sim r s}) (fun s hs ⟨r, hrF, hrs⟩ ↦
        hs.2 (mem_iUnion.2 ⟨e.symm ⟨r, hrF⟩, hs.1, by simpa [e] using hrs⟩)) (ae_iff.1 hcov_ae)
    dsimp only [μ] at hμ0
    rwa [Measure.restrict_apply (measurableSet_Ico.diff (MeasurableSet.iUnion hC_meas)),
      inter_eq_left.2 sdiff_subset] at hμ0
  have hsum_vol : ∑ j : Fin F.card, (volume (C j)).toReal = N_inf := by
    have hvol_U : volume (⋃ j, C j) = volume I := le_antisymm (measure_mono (iUnion_subset hC_sub))
      ((measure_mono (t := (⋃ j, C j) ∪ (I \ ⋃ j, C j)) fun s hs ↦
        (Classical.em (s ∈ ⋃ j, C j)).elim Or.inl fun h ↦ Or.inr ⟨hs, h⟩).trans
        ((measure_union_le _ _).trans (by simp [hnull])))
    rw [measure_iUnion hC_disj hC_meas] at hvol_U
    have htoReal := congr_arg ENNReal.toReal (show ∑ j : Fin F.card, volume (C j) =
      ENNReal.ofReal N_inf by rw [← (hasSum_fintype _).tsum_eq, hvol_U, Real.volume_Ico, sub_zero])
    rwa [ENNReal.toReal_sum (fun j _ ↦ ((measure_mono (hC_sub j)).trans_lt
      (by simp [I, Real.volume_Ico])).ne), ENNReal.toReal_ofReal hN_inf_pos.le] at htoReal
  refine ⟨F.card, C, hF_card ▸ le_csSup hKs_bdd h1mem, hC_meas, hC_sub, hC_disj, hsum_vol, hnull,
    fun j s hs s' hs' ↦ hSim_trans (hSim_symm hs.2) hs'.2, fun i j hij s hsi s' hsj ↦
      hSep_symm (hSim_Sep_trans hsj.1 hsi.1 (hSim_symm hsj.2) (hSep_symm (hSim_Sep_trans hsi.1
        (hF_sep.1 _ (e j).2).1 (hSim_symm hsi.2)
        (hF_sep.2 (e i).2 (e j).2 fun heq ↦ hij (e.injective (Subtype.ext heq))))))⟩

/-- **Proposition 4 / Theorem 2(i) (`Type I` pairwise synchronization)**: for a positive Type I
communication weight and finite limiting population `N_∞ < ∞` (with no bounded-rate assumption
`b ≤ B` and no continuity on `X`), almost every pair `(s, s') ∈ [0, N_∞)²` synchronizes
(`‖x t s - x t s'‖ → 0`). -/
theorem ae_tendsto_zero_of_typeI_bddAbove (hN : HasPopulationGrowth b N) {ψM : ℝ}
    (hψ : IsTypeICommWeight ψ Lψ ψM) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0)) :
    ∀ᵐ p ∂((volume.restrict (Ico (0 : ℝ) (sSup (N '' Ici 0)))).prod
      (volume.restrict (Ico (0 : ℝ) (sSup (N '' Ici 0))))),
      Tendsto (fun t ↦ ‖x t p.1 - x t p.2‖) atTop (𝓝 0) := by
  let N_inf := sSup (N '' Ici 0); let R := max R₀ XB; have hR0 := max_nonneg_of_bd hN hx₀_bd XB
  let μp := (volume.restrict (Ico (0 : ℝ) N_inf)).prod (volume.restrict (Ico (0 : ℝ) N_inf))
  have hD_tot := integrableOn_microDissipation_of_bddAbove hN hψ.isLipschitz hx₀_bd hX_bd hx hbdd
  obtain ⟨ψ_star, hψ_star, hψ_lb⟩ := exists_pos_lower_bound_of_typeI hψ hR0
  let L_pair := 2 * ((ψ 0 + Lψ * (2 * R)) * (2 * R)) + 1
  have hL_pair : 0 < L_pair := by
    have := hψ.isLipschitz.nonneg 0 le_rfl; have := hψ.isLipschitz.lipConst_nonneg
    dsimp only [L_pair]; positivity
  let εf : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 4); let δf : ℕ → ℝ := fun m ↦ εf m / (4 * L_pair)
  let V : ℕ → ℕ → Set (ℝ × ℝ) := fun m k ↦
    { p : ℝ × ℝ | p.1 ∈ Ico 0 (N (k * δf m)) ∧ p.2 ∈ Ico 0 (N (k * δf m)) ∧
      3 * εf m / 4 ≤ ‖x (k * δf m) p.1 - x (k * δf m) p.2‖ ∧
      ‖x (k * δf m) p.1 - x (k * δf m) p.2‖ ≤ 2 * R }
  have hL_le : 2 * ((ψ 0 + Lψ * (2 * R)) * (2 * R)) ≤ L_pair := by dsimp only [L_pair]; linarith
  have hlimsup_null : ∀ m : ℕ, μp (limsup (V m) atTop) = 0 := fun m ↦ by
    have hε : 0 < εf m := by dsimp [εf]; positivity
    have hδ : 0 < δf m := div_pos hε (by positivity)
    let cε := ψ_star * (εf m / 2) ^ 2
    have hcε : 0 < cε := mul_pos hψ_star (sq_pos_of_pos (half_pos hε))
    have hLδ : 2 * ((ψ 0 + Lψ * (2 * max R₀ XB)) * (2 * max R₀ XB)) * δf m ≤ εf m / 4 :=
      (mul_le_mul_of_nonneg_right hL_le hδ.le).trans_eq (by dsimp [δf]; field_simp [hL_pair.ne'])
    have hN_inf_nn : 0 ≤ N_inf := hN.zero_pos.le.trans (le_csSup hbdd ⟨0, mem_Ici.2 le_rfl, rfl⟩)
    have hψ_strip : ∀ r ∈ Icc (3 * εf m / 4 - εf m / 4) (min (2 * R + εf m / 4) (2 * max R₀ XB)),
        cε ≤ ψ r * r ^ 2 := fun r hr ↦ by
      have hr_lo : εf m / 2 ≤ r := by linarith [hr.1]
      have hr_hi : r ≤ 2 * R := hr.2.trans (min_le_right _ _)
      exact mul_le_mul (hψ_lb r ⟨(half_pos hε).le.trans hr_lo, hr_hi⟩)
        (pow_le_pow_left₀ (half_pos hε).le hr_lo 2) (sq_nonneg _)
        (hψ.isLipschitz.nonneg r ((half_pos hε).le.trans hr_lo))
    have hsumm : Summable fun k : ℕ ↦ (μp (V m k)).toReal :=
      summable_of_sum_range_le (fun _ ↦ ENNReal.toReal_nonneg) (c := (N_inf ^ 2 / (δf m * cε)) *
        ∫ τ in Ici (0 : ℝ), microDissipation ψ N x τ) fun n ↦ by
      have hstrip (k : ℕ) : (μp (V m k)).toReal ≤ (N_inf ^ 2 / (δf m * cε)) *
          ∫ τ in ((k : ℝ) * δf m)..(((k + 1 : ℕ) : ℝ) * δf m), microDissipation ψ N x τ := by
        have h1 := (prod_measure_strip_le hN hψ.isLipschitz hx₀_bd hX_bd hx hbdd hcε hδ hψ_strip
          hLδ ((k : ℝ) * δf m) (mul_nonneg k.cast_nonneg hδ.le)).2
        rw [show (k : ℝ) * δf m + δf m = ((k + 1 : ℕ) : ℝ) * δf m by push_cast; ring] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos hδ hcε)]; nlinarith
      have hsum_int := intervalIntegral.sum_integral_adjacent_intervals (n := n)
        (a := fun k : ℕ ↦ (k : ℝ) * δf m) fun k _ ↦
          (intervalIntegrable_microDissipation hN hψ.isLipschitz
            (hx ((((k + 1 : ℕ) : ℝ) * δf m) + 1) (by positivity))
            ⟨mul_nonneg (Nat.cast_nonneg (k + 1)) hδ.le, by linarith⟩).mono_set (by
              rw [uIcc_of_le (mul_le_mul_of_nonneg_right (by norm_cast; omega) hδ.le),
                uIcc_of_le (mul_nonneg (Nat.cast_nonneg (k + 1)) hδ.le)]
              exact Icc_subset_Icc_left (mul_nonneg k.cast_nonneg hδ.le))
      rw [Nat.cast_zero, zero_mul] at hsum_int
      refine (Finset.sum_le_sum fun k _ ↦ hstrip k).trans ?_
      rw [← Finset.mul_sum, hsum_int, intervalIntegral.integral_of_le
        (mul_nonneg n.cast_nonneg hδ.le)]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hD_tot (ae_restrict_of_forall_mem
        measurableSet_Ici fun _ hτ ↦ microDissipation_nonneg hN hψ.isLipschitz x hτ)
        (Eventually.of_forall fun _ h ↦ h.1.le)) (by positivity)
    have hfin (k : ℕ) : μp (V m k) ≠ ∞ := ((measure_mono (subset_univ _)).trans_lt (by
      dsimp only [μp]; rw [← univ_prod_univ, Measure.prod_prod]
      simp only [Measure.restrict_apply .univ, univ_inter, Real.volume_Ico, sub_zero]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
    exact measure_limsup_atTop_eq_zero <| by
      rw [show ∑' k : ℕ, μp (V m k) = ENNReal.ofReal (∑' k : ℕ, (μp (V m k)).toReal) by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsumm]
        congr 1; ext k; exact (ENNReal.ofReal_toReal (hfin k)).symm]
      exact ENNReal.ofReal_ne_top
  have hmem_ae : ∀ᵐ p ∂μp, p ∈ Ico 0 N_inf ×ˢ Ico 0 N_inf := by
    rw [ae_iff, show {p | p ∉ Ico 0 N_inf ×ˢ Ico 0 N_inf} = (Ico 0 N_inf ×ˢ Ico 0 N_inf)ᶜ from rfl]
    dsimp only [μp]; rw [Measure.prod_restrict,
      Measure.restrict_apply (measurableSet_Ico.prod measurableSet_Ico).compl, compl_inter_self,
      measure_empty]
  have hnot_bad : ∀ᵐ p ∂μp, p ∉ (Ico 0 N_inf ×ˢ Ico 0 N_inf) ∩ ⋃ m : ℕ, limsup (V m) atTop := by
    rw [ae_iff]; exact measure_mono_null (fun _ hp ↦ (not_not.1 hp).2)
      (measure_iUnion_null hlimsup_null)
  filter_upwards [hmem_ae, hnot_bad] with p hp_mem hp_not_bad
  by_contra hnot_lim; refine hp_not_bad ⟨hp_mem, mem_iUnion.2 ?_⟩
  let f : ℝ → ℝ := fun t ↦ ‖x t p.1 - x t p.2‖
  obtain ⟨T₀, hT₀⟩ := ((eventually_lt_N_pair hN hbdd hp_mem.1.2 hp_mem.2.2).and
    (eventually_ge_atTop (0 : ℝ))).exists_forall_of_atTop
  obtain ⟨η₁, hη₁, hfreq1⟩ : ∃ η₁ > (0 : ℝ), ∃ᶠ t in atTop, η₁ ≤ f t := by
    by_contra hcon; push Not at hcon; refine hnot_lim (Metric.tendsto_atTop.2 fun η hη ↦ ?_)
    obtain ⟨T₁, hT₁⟩ := (hcon (η / 2) (half_pos hη)).exists_forall_of_atTop
    exact ⟨T₁, fun t ht ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hT₁ t ht).trans (half_lt_self hη)⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (η₁⁻¹)
  have hε_lt : εf m < η₁ := by
    dsimp only [εf]; rw [one_div, inv_lt_comm₀ (by positivity) hη₁]; linarith
  have hδ : 0 < δf m := div_pos (by dsimp [εf]; positivity) (by positivity)
  refine ⟨m, ?_⟩; rw [limsup_eq_iInf_iSup_of_nat]; refine mem_iInter.2 fun K ↦ mem_iUnion.2 ?_
  obtain ⟨t, ht_val, ht_ge⟩ :=
    (hfreq1.and_eventually (eventually_ge_atTop (max T₀ 0 + δf m + (K : ℝ) * δf m))).exists
  obtain ⟨hK_le, hp1k, hp2k, hpd⟩ := pair_dist_floor_bound hN hψ.isLipschitz hx₀_bd hX_bd hx hδ
    ht_ge hp_mem.1.1 hp_mem.2.1 fun u hu ↦ (hT₀ u hu).1
  have hstep := abs_sub_le_iff.1 ((hpd.trans (mul_le_mul_of_nonneg_right hL_le hδ.le)).trans_eq
    (by dsimp only [δf]; field_simp [hL_pair.ne']) :
      |‖x t p.1 - x t p.2‖ - ‖x ((Nat.floor (t / δf m) : ℝ) * δf m) p.1 -
        x ((Nat.floor (t / δf m) : ℝ) * δf m) p.2‖| ≤ εf m / 4)
  have hk0 : 0 ≤ (Nat.floor (t / δf m) : ℝ) * δf m := mul_nonneg (Nat.cast_nonneg _) hδ.le
  exact ⟨Nat.floor (t / δf m), mem_iUnion.2 ⟨hK_le, ⟨⟨hp_mem.1.1, hp1k⟩, ⟨hp_mem.2.1, hp2k⟩,
    by linarith [hε_lt.le.trans ht_val], norm_sub_le_two_mul_of_global hN hψ.isLipschitz hx₀_bd
      hX_bd hx hk0 ⟨hp_mem.1.1, hp1k.le⟩ ⟨hp_mem.2.1, hp2k.le⟩⟩⟩⟩

/-- **Theorem 2(i) (`Type I` mono-cluster partition)**: for a positive Type I communication weight
and finite limiting population `N_∞ < ∞` (without assuming bounded `b(t, N_t) ≤ B` or continuity
on `X`), there exists a full-measure set `C ⊆ [0, N_∞)` on which every pair of trajectories
synchronizes (`‖x t s - x t s'‖ → 0`). -/
theorem exists_monoCluster_of_typeI_bddAbove (hN : HasPopulationGrowth b N) {ψM : ℝ}
    (hψ : IsTypeICommWeight ψ Lψ ψM) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0)) :
    ∃ C : Set ℝ, MeasurableSet C ∧ C ⊆ Ico (0 : ℝ) (sSup (N '' Ici 0)) ∧
      (volume C).toReal = sSup (N '' Ici 0) ∧
      volume (Ico (0 : ℝ) (sSup (N '' Ici 0)) \ C) = 0 ∧
      ∀ s ∈ C, ∀ s' ∈ C, Tendsto (fun t ↦ ‖x t s - x t s'‖) atTop (𝓝 0) := by
  let N_inf := sSup (N '' Ici 0); let I : Set ℝ := Ico 0 N_inf; let μ := volume.restrict I
  have hN_inf_pos : 0 < N_inf := hN.zero_pos.trans_le (le_csSup hbdd ⟨0, mem_Ici.2 le_rfl, rfl⟩)
  let Sim (s s' : ℝ) : Prop := Tendsto (fun t ↦ ‖x t s - x t s'‖) atTop (𝓝 0)
  have hSim_symm {s s'} (h : Sim s s') : Sim s' s := by simpa [Sim, norm_sub_rev] using h
  have hSim_trans {s₁ s₂ s₃} (h12 : Sim s₁ s₂) (h23 : Sim s₂ s₃) : Sim s₁ s₃ :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h12.add h23)
      (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
  let G : Set ℝ := { s ∈ I | ∀ᵐ s' ∂μ, Sim s s' }
  have hG_ae : ∀ᵐ s ∂μ, s ∈ G := (ae_restrict_mem measurableSet_Ico).and
    (Measure.ae_ae_of_ae_prod (ae_tendsto_zero_of_typeI_bddAbove hN hψ hx₀_bd hX_bd hx hbdd))
  have hG_ne : G.Nonempty := by_contra fun hcon ↦ by
    rw [not_nonempty_iff_eq_empty.1 hcon] at hG_ae
    have hu := congr_arg (fun m : Measure ℝ ↦ m univ)
      (Measure.measure_univ_eq_zero.1 (by simpa [ae_iff] using hG_ae))
    simp [μ, I, Real.volume_Ico] at hu; linarith [hN_inf_pos]
  obtain ⟨s₀, hs₀⟩ := hG_ne
  let C : Set ℝ := { s' ∈ I | Sim s₀ s' }
  have hC_meas : MeasurableSet C :=
    pair_sim_measurableSet hN hψ.isLipschitz hx₀_bd hX_bd hx hbdd hs₀.1
  have hC_sub : C ⊆ I := fun _ h ↦ h.1
  have hnull : volume (I \ C) = 0 := by
    have hμ0 : μ (I \ C) = 0 := by
      have hae : ∀ᵐ s' ∂μ, s' ∈ C := (ae_restrict_mem measurableSet_Ico).and hs₀.2
      exact measure_mono_null (fun _ hs ↦ hs.2) (ae_iff.1 hae)
    dsimp only [μ] at hμ0
    rwa [Measure.restrict_apply (measurableSet_Ico.diff hC_meas),
      inter_eq_left.2 sdiff_subset] at hμ0
  have hvol : (volume C).toReal = N_inf := by
    have hvol_C : volume C = volume I := le_antisymm (measure_mono hC_sub)
      ((measure_mono (t := C ∪ (I \ C)) fun s hs ↦
        (Classical.em (s ∈ C)).elim Or.inl fun h ↦ Or.inr ⟨hs, h⟩).trans
        ((measure_union_le _ _).trans (by simp [hnull])))
    rw [hvol_C, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hN_inf_pos.le]
  exact ⟨C, hC_meas, hC_sub, hvol, hnull, fun s hs s' hs' ↦ hSim_trans (hSim_symm hs.2) hs'.2⟩

end FiniteGrowthClustering

end Papers.arxiv_2505_19791
