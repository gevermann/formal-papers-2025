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

public import Papers.arxiv_2508_08157.ParticleProjections

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exponential Consensus in the Time-Delayed Leader-Follower Particle System

Recursive one-step diameter contraction and global exponential convergence to consensus for the
time-delayed Hegselmann--Krause leader-follower particle system on `EuclideanSpace ℝ (Fin d)`
(arXiv:2508.08157, Section 2):

1. **One-step diameter contraction (`Lemma \ref{6}`) and zero-delay sharpness**:
   `particleDiam_mul_delay_le`, `exists_particleDiam_mul_delay_le` (with `0 < max τ₁ τ₂` explicit),
   and the zero-delay sharpness theorem `not_lemma6_zero_delay`.
2. **Explicit consensus rate and global exponential decay (`Theorem \ref{decay_Th}`)**:
   `particleConsensusRate`, `particleConsensusRate_def`,
   `particleConsensusRate_pos`,
   `particleDiam_le_exp_consensusRate_of_radius_le`,
   `particle_consensus_decay`, `exists_uniform_consensus_decay`,
   and the non-constant-kernel intended-domain witness
   `exists_nontrivial_isParticleSol_consensus_witness`.

## Main declarations

* `particleDiam_mul_delay_le`, `exists_particleDiam_mul_delay_le`,
  `not_lemma6_zero_delay`.
* `particleConsensusRate`, `particleConsensusRate_pos`,
  `particleDiam_le_exp_consensusRate_of_radius_le`,
  `particle_consensus_decay`, `exists_uniform_consensus_decay`,
  `exists_nontrivial_isParticleSol_consensus_witness`.

## Source correspondence

* Section 1 (`\label{sec1}`): Theorem `\ref{decay_Th}`.
* Section 2 (`\label{sec2}`): Lemma `\ref{6}` (`\eqref{C}`) and Subsection
  `Proof of Theorem \ref{decay_Th}`.

## Formalization Notes

None in this module (positive delay `0 < max τ₁ τ₂` is made explicit in `particleDiam_mul_delay_le`
with sharpness proved in `not_lemma6_zero_delay`, while `particle_consensus_decay` holds for all
`0 ≤ τ₁, τ₂`; intermediate derivative steps use the system's true delays `t - τ₁` and `t - τ₂`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal

section ConsensusDecay

variable {d m N : ℕ}

private lemma ballKernelMin_antitone
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) :
    ballKernelMin ψ C₂ ≤ ballKernelMin ψ C₁ := by
  rw [ballKernelMin_def, ballKernelMin_def]
  have hne : (uncurry ψ '' (closedBall 0 C₁ ×ˢ closedBall 0 C₁)).Nonempty :=
    ⟨ψ 0 0, (0, 0), ⟨mem_closedBall_self hC₁, mem_closedBall_self hC₁⟩, rfl⟩
  have hbdd : BddBelow (uncurry ψ '' (closedBall 0 C₂ ×ˢ closedBall 0 C₂)) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact (hψ.pos _ _).le⟩
  exact csInf_le_csInf hbdd hne
    (Set.image_mono
      (Set.prod_mono (closedBall_subset_closedBall hC) (closedBall_subset_closedBall hC)))

private lemma kernelMinBound_antitone
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) :
    kernelMinBound ψ φ ρ C₂ ≤ kernelMinBound ψ φ ρ C₁ := by
  rw [kernelMinBound_def, kernelMinBound_def]
  exact min_le_min (ballKernelMin_antitone hψ hC₁ hC)
    (min_le_min (ballKernelMin_antitone hφ hC₁ hC) (ballKernelMin_antitone hρ hC₁ hC))

private lemma avg_kernel_mul_sub_le_min {κ : Type*} [Fintype κ] [Nonempty κ]
    (a b : κ → ℝ) {c Λ K U : ℝ} (hcU : c ≤ U)
    (haL : ∀ l, Λ ≤ a l) (haU : ∀ l, a l ≤ K) (hb : ∀ l, b l ≤ U) :
    ((Fintype.card κ : ℝ)⁻¹) * ∑ l : κ, a l * (b l - c) ≤
      Λ * (((Fintype.card κ : ℝ)⁻¹) * ∑ l : κ, (b l - U)) + K * (U - c) := by
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hsum : ∑ l : κ, a l * (b l - c) ≤ ∑ l : κ, (Λ * (b l - U) + K * (U - c)) :=
    Finset.sum_le_sum fun l _ ↦ by
      have h1 : a l * (b l - U) ≤ Λ * (b l - U) :=
        mul_le_mul_of_nonpos_right (haL l) (sub_nonpos.2 (hb l))
      have h2 : a l * (U - c) ≤ K * (U - c) :=
        mul_le_mul_of_nonneg_right (haU l) (sub_nonneg.2 hcU)
      linarith [show a l * (b l - c) = a l * (b l - U) + a l * (U - c) by ring]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard.le)
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hmul
  calc ((Fintype.card κ : ℝ)⁻¹) * ∑ l : κ, a l * (b l - c)
      ≤ ((Fintype.card κ : ℝ)⁻¹) * (Λ * ∑ l : κ, (b l - U)) +
          ((Fintype.card κ : ℝ)⁻¹) * (Fintype.card κ * (K * (U - c))) := hmul
    _ = Λ * (((Fintype.card κ : ℝ)⁻¹) * ∑ l : κ, (b l - U)) + K * (U - c) := by
          rw [← mul_assoc ((Fintype.card κ : ℝ)⁻¹) (Fintype.card κ), inv_mul_cancel₀ hcard.ne',
            one_mul]
          ring

private lemma follower_inner_rhs_le_min [NeZero m] [NeZero N]
    {φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsWeightKernel φ) {Λ K U : ℝ}
    {τ₁ τ₂ : ℝ} {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {i : Fin N} {t : ℝ}
    (hφK : ∀ l : Fin N, φ (x i t) (x l (t - τ₂)) ≤ K)
    (hρL : ∀ l : Fin m, Λ ≤ ρ (x i t) (y l (t - τ₁)))
    (hρK : ∀ l : Fin m, ρ (x i t) (y l (t - τ₁)) ≤ K)
    {v : EuclideanSpace ℝ (Fin d)}
    (hxi : inner ℝ (x i t) v ≤ U)
    (hx_del : ∀ l : Fin N, inner ℝ (x l (t - τ₂)) v ≤ U)
    (hy_del : ∀ l : Fin m, inner ℝ (y l (t - τ₁)) v ≤ U) :
    inner ℝ (particleFollowerRHS φ ρ τ₁ τ₂ y x i t) v ≤
      Λ * (((m : ℝ)⁻¹) * ∑ l : Fin m, (inner ℝ (y l (t - τ₁)) v - U)) +
        2 * K * (U - inner ℝ (x i t) v) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hgap : 0 ≤ U - inner ℝ (x i t) v := sub_nonneg.2 hxi
  rw [particleFollowerRHS_apply, inner_add_left, inner_smul_left, inner_smul_left,
    sum_inner, sum_inner]
  simp only [starRingEnd_apply, star_trivial, inner_smul_left, inner_sub_left]
  have hsum1 : ∑ l : Fin N, φ (x i t) (x l (t - τ₂)) *
      (inner ℝ (x l (t - τ₂)) v - inner ℝ (x i t) v) ≤
      ∑ _l : Fin N, K * (U - inner ℝ (x i t) v) :=
    Finset.sum_le_sum fun l _ ↦
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hx_del l) _)
        (hφ.pos _ _).le).trans (mul_le_mul_of_nonneg_right (hφK l) hgap)
  have h1 : (N : ℝ)⁻¹ * ∑ l : Fin N,
      φ (x i t) (x l (t - τ₂)) * (inner ℝ (x l (t - τ₂)) v - inner ℝ (x i t) v) ≤
      K * (U - inner ℝ (x i t) v) := by
    have hm := mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.2 hN.le)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN.ne',
      one_mul] at hm
    exact hm
  have h2 := avg_kernel_mul_sub_le_min (κ := Fin m)
    (fun l ↦ ρ (x i t) (y l (t - τ₁))) (fun l ↦ inner ℝ (y l (t - τ₁)) v) hxi
    hρL hρK hy_del
  simp only [Fintype.card_fin] at h2
  linarith

private lemma leader_inner_rhs_le_min [NeZero m]
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Λ K U : ℝ} {τ₁ : ℝ} {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {j : Fin m} {t : ℝ}
    (hψL : ∀ l : Fin m, Λ ≤ ψ (y j t) (y l (t - τ₁)))
    (hψK : ∀ l : Fin m, ψ (y j t) (y l (t - τ₁)) ≤ K)
    {v : EuclideanSpace ℝ (Fin d)}
    (hyj : inner ℝ (y j t) v ≤ U)
    (hy_del : ∀ l : Fin m, inner ℝ (y l (t - τ₁)) v ≤ U) :
    inner ℝ (particleLeaderRHS ψ τ₁ y j t) v ≤
      Λ * (((m : ℝ)⁻¹) * ∑ l : Fin m, (inner ℝ (y l (t - τ₁)) v - U)) +
        K * (U - inner ℝ (y j t) v) := by
  rw [particleLeaderRHS_apply, inner_smul_left, sum_inner]
  simp only [starRingEnd_apply, star_trivial, inner_smul_left, inner_sub_left]
  have h1 := avg_kernel_mul_sub_le_min (κ := Fin m)
    (fun l ↦ ψ (y j t) (y l (t - τ₁))) (fun l ↦ inner ℝ (y l (t - τ₁)) v) hyj
    hψL hψK hy_del
  simpa only [Fintype.card_fin] using h1

private lemma sum_y_avg_cancel [NeZero m] (y : Fin m → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (M m' : ℝ) :
    (((m : ℝ)⁻¹) * ∑ l : Fin m, (inner ℝ (y l) v - M)) +
      (((m : ℝ)⁻¹) * ∑ l : Fin m, (inner ℝ (y l) (-v) - (-m'))) = -(M - m') := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  simp only [inner_neg_right, ← mul_add, ← Finset.sum_add_distrib]
  have hterm : ∑ l : Fin m, ((inner ℝ (y l) v - M) + (-inner ℝ (y l) v - -m')) =
      ∑ _l : Fin m, (-(M - m')) := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

private lemma exp_gronwall_convex_comb {f f' : ℝ → ℝ} {a b r C : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, f' t ≤ r * (C - f t)) :
    f b ≤ Real.exp (-r * (b - a)) * f a + (1 - Real.exp (-r * (b - a))) * C := by
  let g : ℝ → ℝ := fun t ↦ (f t - C) * Real.exp (r * t)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (hcont.sub continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt g ((f' t + r * (f t - C)) * Real.exp (r * t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ f s - C) (f' t) t := (hderiv t ht).sub_const C
    have h2 : HasDerivAt (fun s ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
    convert h1.mul h2 using 1
    ring
  have hanti : AntitoneOn g (Icc a b) := by
    have hIoo : interior (Icc a b) = Ioo a b := interior_Icc
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hg_cont
      (fun t ht ↦ (hg_deriv t (hIoo ▸ ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [hIoo] at ht
    rw [(hg_deriv t ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq t ht]) (Real.exp_pos _).le
  have hle : g b ≤ g a := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  dsimp [g] at hle
  have hdiv : f b - C ≤ (f a - C) * (Real.exp (r * a) / Real.exp (r * b)) := by
    rw [← mul_div_assoc]; exact (le_div_iff₀ (Real.exp_pos _)).2 hle
  have hexp : Real.exp (r * a) / Real.exp (r * b) = Real.exp (-r * (b - a)) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [hexp] at hdiv; linarith

private lemma particleDiam_mul_delay_pair_le [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ_pos : 0 < max τ₁ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) {n : ℕ} (hn : 2 ≤ n)
    (a b : Fin N ⊕ Fin m) :
    let τ := max τ₁ τ₂
    let Λ := kernelMinBound ψ φ ρ (particleInitRadius τ y₀ x₀)
    let K := kernelBound ψ φ ρ
    ‖Sum.elim x y a ((n : ℝ) * τ) - Sum.elim x y b ((n : ℝ) * τ)‖ ≤
      (1 - (Λ / (2 * K)) * (1 - Real.exp (-K * τ))) * particleWindowDiam τ y x (n - 2) := by
  dsimp only
  set τ : ℝ := max τ₁ τ₂
  set Λ : ℝ := kernelMinBound ψ φ ρ (particleInitRadius τ y₀ x₀)
  set K : ℝ := kernelBound ψ φ ρ
  have hC₀ : 0 ≤ particleInitRadius τ y₀ x₀ := particleInitRadius_nonneg _ _ _
  have hΛ_pos : 0 < Λ := kernelMinBound_pos hψ hφ hρ hC₀
  have hΛ_le_K : Λ ≤ K := kernelMinBound_le_kernelBound hψ hC₀
  have hK : 0 < K := kernelBound_pos hψ
  have hD_nn : 0 ≤ particleWindowDiam τ y x (n - 2) := particleWindowDiam_nonneg _ _ _ _
  have hC_nn : 0 ≤ 1 - (Λ / (2 * K)) * (1 - Real.exp (-K * τ)) := by
    have h1 : Λ / (2 * K) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h2 : 1 - Real.exp (-K * τ) ≤ 1 := by linarith [Real.exp_pos (-K * τ)]
    have h3 : 0 ≤ 1 - Real.exp (-K * τ) := by
      linarith [Real.exp_le_one_iff.2 (by nlinarith : -K * τ ≤ 0)]
    nlinarith [div_nonneg hΛ_pos.le (by linarith : (0 : ℝ) ≤ 2 * K)]
  let agent : Fin N ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin d) := Sum.elim x y
  by_cases h0 : agent a ((n : ℝ) * τ) - agent b ((n : ℝ) * τ) = 0
  · change ‖agent a _ - agent b _‖ ≤ _
    rw [h0, norm_zero]; exact mul_nonneg hC_nn hD_nn
  · have hpos : 0 < ‖agent a ((n : ℝ) * τ) - agent b ((n : ℝ) * τ)‖ := norm_pos_iff.2 h0
    set T₁ : ℝ := ((n - 1 : ℕ) : ℝ) * τ
    set T₂ : ℝ := ((n - 2 : ℕ) : ℝ) * τ
    have hT₁_eq : T₁ = (n : ℝ) * τ - τ := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have h := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
        simpa only [Nat.cast_one] using h
      rw [show T₁ = ((n - 1 : ℕ) : ℝ) * τ from rfl, this]; ring
    have hT₂_eq : T₂ = (n : ℝ) * τ - 2 * τ := by
      have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        have h := Nat.cast_sub (R := ℝ) hn
        simpa only [Nat.cast_ofNat] using h
      rw [show T₂ = ((n - 2 : ℕ) : ℝ) * τ from rfl, this]; ring
    have hT₂_nn : 0 ≤ T₂ := mul_nonneg (Nat.cast_nonneg _) hτ_pos.le
    have hT₁_le : T₁ ≤ (n : ℝ) * τ := by rw [hT₁_eq]; linarith
    have hT₁_ge : T₂ - τ ≤ T₁ := by rw [hT₁_eq, hT₂_eq]; linarith
    have hT₁_pos : 0 < T₁ := by
      rw [hT₁_eq]; have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [hτ_pos]
    have hIcc_sub : Icc T₁ ((n : ℝ) * τ) ⊆ Ici (-τ) :=
      fun _ hs ↦ mem_Ici.2 (by linarith [hs.1, hT₁_pos])
    have hIcc_sub₂ : Icc (T₂ - τ) T₂ ⊆ Ici (-τ) :=
      fun _ hs ↦ mem_Ici.2 (by linarith [hs.1, hT₂_nn])
    let rhs : Fin N ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin d) :=
      Sum.elim (particleFollowerRHS φ ρ τ₁ τ₂ y x) (particleLeaderRHS ψ τ₁ y)
    have h_range : ∀ c w s, T₂ - τ ≤ s →
        projWindowMin y x T₂ τ w ≤ inner ℝ (agent c s) w ∧
          inner ℝ (agent c s) w ≤ projWindowMax y x T₂ τ w := fun c w s hs ↦
      match c with
      | .inl i => ⟨(projWindowMin_le_inner_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol hT₂_nn w hs).1 i,
          (inner_le_projWindowMax_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol hT₂_nn w hs).1 i⟩
      | .inr j => ⟨(projWindowMin_le_inner_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol hT₂_nn w hs).2 j,
          (inner_le_projWindowMax_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol hT₂_nn w hs).2 j⟩
    have hwt (t : ℝ) (ht : 0 ≤ t) :=
      (kernelMinBound_le_particleWeights hψ hφ hρ hτ₁ hτ₂ hsol (t := t) ht).2
    have h_ineq : ∀ c w, ∀ t ∈ Ioo T₁ ((n : ℝ) * τ),
        inner ℝ (rhs c t) w ≤
          Λ * (((m : ℝ)⁻¹) * ∑ l : Fin m, (inner ℝ (y l (t - τ₁)) w - projWindowMax y x T₂ τ w)) +
            2 * K * (projWindowMax y x T₂ τ w - inner ℝ (agent c t) w) := by
      intro c w t ht
      have ht_pos : 0 ≤ t := (hT₁_pos.trans ht.1).le
      have ht1 : T₂ - τ ≤ t - τ₁ := by rw [hT₁_eq, hT₂_eq] at *; linarith [ht.1, le_max_left τ₁ τ₂]
      have ht2 : T₂ - τ ≤ t - τ₂ := by rw [hT₁_eq, hT₂_eq] at *; linarith [ht.1, le_max_right τ₁ τ₂]
      cases c with
      | inl i =>
        exact follower_inner_rhs_le_min hφ (fun l ↦ le_kernelBound_mid hφ _ _)
          (fun l ↦ (hwt t ht_pos).2.2 i l) (fun l ↦ le_kernelBound_right hρ _ _)
          (h_range (.inl i) w t (by linarith [ht.1, hT₁_ge])).2
          (fun l ↦ (h_range (.inl l) w (t - τ₂) ht2).2)
          (fun l ↦ (h_range (.inr l) w (t - τ₁) ht1).2)
      | inr j =>
        have hjt := (h_range (.inr j) w t (by linarith [ht.1, hT₁_ge])).2
        have h1 := leader_inner_rhs_le_min (fun l ↦ (hwt t ht_pos).1 j l)
          (fun l ↦ le_kernelBound_left (φ := φ) (ρ := ρ) hψ _ _) hjt
          (fun l ↦ (h_range (.inr l) w (t - τ₁) ht1).2)
        change inner ℝ (rhs (.inr j) t) w ≤
          Λ * (((m : ℝ)⁻¹) * ∑ l : Fin m, (inner ℝ (y l (t - τ₁)) w - projWindowMax y x T₂ τ w)) +
            K * (projWindowMax y x T₂ τ w - inner ℝ (agent (.inr j) t) w) at h1
        linarith [mul_le_mul_of_nonneg_right (by linarith [hK] : K ≤ 2 * K) (sub_nonneg.2 hjt)]
    let v : EuclideanSpace ℝ (Fin d) :=
      ‖agent a ((n : ℝ) * τ) - agent b ((n : ℝ) * τ)‖⁻¹ •
        (agent a ((n : ℝ) * τ) - agent b ((n : ℝ) * τ))
    have hv : ‖v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hv_in : inner ℝ (agent a ((n : ℝ) * τ) - agent b ((n : ℝ) * τ)) v =
        ‖agent a ((n : ℝ) * τ) - agent b ((n : ℝ) * τ)‖ := by
      simp only [v, inner_smul_right, real_inner_self_eq_norm_sq, sq]
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    set M : ℝ := projWindowMax y x T₂ τ v
    set m' : ℝ := projWindowMin y x T₂ τ v
    have hM_neg : projWindowMax y x T₂ τ (-v) = -m' := by
      dsimp [m']; rw [projWindowMin_eq_neg_projWindowMax_neg, neg_neg]
    have hMD : M - m' ≤ particleWindowDiam τ y x (n - 2) :=
      projWindowMax_sub_projWindowMin_le_particleWindowDiam hτ_pos.le (n - 2)
        (fun k ↦ (hsol.2.1 k).mono hIcc_sub₂) (fun k ↦ (hsol.1 k).mono hIcc_sub₂) hv.le
    have hmM : m' ≤ M := by have h := h_range a v T₁ hT₁_ge; linarith [h.1, h.2]
    set Cval : ℝ := (1 - Λ / (2 * K)) * (M - m')
    have h_cont : ∀ c, ContinuousOn (agent c) (Icc T₁ ((n : ℝ) * τ)) := fun c ↦
      match c with | .inl i => (hsol.2.1 i).mono hIcc_sub | .inr j => (hsol.1 j).mono hIcc_sub
    have h_deriv : ∀ c, ∀ t ∈ Ioo T₁ ((n : ℝ) * τ), HasDerivAt (agent c) (rhs c t) t :=
      fun c t ht ↦ match c with
      | .inl i => hsol.2.2.2.1 i t (hT₁_pos.trans ht.1)
      | .inr j => hsol.2.2.1 j t (hT₁_pos.trans ht.1)
    have hcomb := exp_gronwall_convex_comb (r := 2 * K) (C := Cval) hT₁_le
      (((h_cont a).sub (h_cont b)).inner continuousOn_const)
      (fun t ht ↦ by
        simpa using
          ((h_deriv a t ht).sub (h_deriv b t ht)).inner ℝ (hasDerivAt_const t v))
      (fun t ht ↦ by
        have hu := h_ineq a v t ht
        have hl := h_ineq b (-v) t ht
        rw [hM_neg] at hl
        have hCeq : 2 * K * Cval = (2 * K - Λ) * (M - m') := by
          dsimp [Cval]; field_simp [hK.ne']
        have hf' : inner ℝ (rhs a t - rhs b t) v =
            inner ℝ (rhs a t) v + inner ℝ (rhs b t) (-v) := by
          rw [inner_sub_left, inner_neg_right, sub_eq_add_neg]
        have hq_neg : -m' - inner ℝ (agent b t) (-v) = inner ℝ (agent b t) v - m' := by
          simp [inner_neg_right]; ring
        rw [hq_neg] at hl
        have hsc := sum_y_avg_cancel (fun l ↦ y l (t - τ₁)) v M m'
        have havg_mul := mul_le_mul_of_nonneg_left hsc.le hΛ_pos.le
        rw [mul_add] at havg_mul
        have hadd : inner ℝ (rhs a t) v + inner ℝ (rhs b t) (-v) ≤
            Λ * (-(M - m')) + 2 * K * ((M - m') - inner ℝ (agent a t - agent b t) v) := by
          rw [inner_sub_left]; linarith [hu, hl, havg_mul]
        rw [hf', Pi.sub_apply, mul_sub, hCeq]; exact hadd.trans_eq (by ring))
    rw [show (n : ℝ) * τ - T₁ = τ by rw [hT₁_eq]; ring,
      show -(2 * K) * τ = -2 * K * τ by ring] at hcomb
    have hfT₁ : inner ℝ (agent a T₁ - agent b T₁) v ≤ M - m' := by
      rw [inner_sub_left]; linarith [(h_range a v T₁ hT₁_ge).2, (h_range b v T₁ hT₁_ge).1]
    have hstep1 : Real.exp (-2 * K * τ) * inner ℝ (agent a T₁ - agent b T₁) v +
        (1 - Real.exp (-2 * K * τ)) * Cval ≤
        (1 - (Λ / (2 * K)) * (1 - Real.exp (-2 * K * τ))) * (M - m') := by
      have h1 := mul_le_mul_of_nonneg_left hfT₁ (Real.exp_pos (-2 * K * τ)).le
      have h2 : Real.exp (-2 * K * τ) * (M - m') + (1 - Real.exp (-2 * K * τ)) * Cval =
          (1 - (Λ / (2 * K)) * (1 - Real.exp (-2 * K * τ))) * (M - m') := by
        dsimp [Cval]; ring
      linarith
    have h1m_le : 1 - Real.exp (-K * τ) ≤ 1 - Real.exp (-2 * K * τ) := by
      linarith [Real.exp_le_exp.2 (by nlinarith : -2 * K * τ ≤ -K * τ)]
    have hrate_le : 1 - (Λ / (2 * K)) * (1 - Real.exp (-2 * K * τ)) ≤
        1 - (Λ / (2 * K)) * (1 - Real.exp (-K * τ)) := by
      linarith [mul_le_mul_of_nonneg_left h1m_le
        (div_nonneg hΛ_pos.le (by linarith : (0 : ℝ) ≤ 2 * K))]
    rw [← hv_in]
    exact hcomb.trans (hstep1.trans
      ((mul_le_mul_of_nonneg_right hrate_le (sub_nonneg.2 hmM)).trans
        (mul_le_mul_of_nonneg_left hMD hC_nn)))

/-- One-step discrete-time diameter contraction at `n * τ`: for `2 ≤ n` and `0 < τ := max τ₁ τ₂`,
`particleDiam y x (n * τ) ≤ (1 - (Λ / (2 * K)) * (1 - exp (-K * τ))) * D_{n-2}`. -/
theorem particleDiam_mul_delay_le [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ_pos : 0 < max τ₁ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) {n : ℕ} (hn : 2 ≤ n) :
    let τ := max τ₁ τ₂
    let Λ := kernelMinBound ψ φ ρ (particleInitRadius τ y₀ x₀)
    let K := kernelBound ψ φ ρ
    particleDiam y x ((n : ℝ) * τ) ≤
      (1 - (Λ / (2 * K)) * (1 - Real.exp (-K * τ))) * particleWindowDiam τ y x (n - 2) := by
  dsimp only
  set τ : ℝ := max τ₁ τ₂
  set Λ : ℝ := kernelMinBound ψ φ ρ (particleInitRadius τ y₀ x₀)
  set K : ℝ := kernelBound ψ φ ρ
  have hC₀ : 0 ≤ particleInitRadius τ y₀ x₀ := particleInitRadius_nonneg _ _ _
  have hΛ_pos : 0 < Λ := kernelMinBound_pos hψ hφ hρ hC₀
  have hΛ_le_K : Λ ≤ K := kernelMinBound_le_kernelBound hψ hC₀
  have hK : 0 < K := kernelBound_pos hψ
  have hC_nn : 0 ≤ 1 - (Λ / (2 * K)) * (1 - Real.exp (-K * τ)) := by
    have h1 : Λ / (2 * K) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h2 : 1 - Real.exp (-K * τ) ≤ 1 := by linarith [Real.exp_pos (-K * τ)]
    have h3 : 0 ≤ 1 - Real.exp (-K * τ) := by
      linarith [Real.exp_le_one_iff.2 (by nlinarith : -K * τ ≤ 0)]
    nlinarith [div_nonneg hΛ_pos.le (by linarith : (0 : ℝ) ≤ 2 * K)]
  have hB : 0 ≤ (1 - (Λ / (2 * K)) * (1 - Real.exp (-K * τ))) * particleWindowDiam τ y x (n - 2) :=
    mul_nonneg hC_nn (particleWindowDiam_nonneg _ _ _ _)
  have hpair := fun a b ↦ particleDiam_mul_delay_pair_le hψ hφ hρ hτ₁ hτ₂ hτ_pos hsol hn a b
  rw [particleDiam_def, finDiam_def, finDiam_def, finCrossDiam_def]
  refine max_le (Real.sSup_le ?_ hB) (max_le (Real.sSup_le ?_ hB) (Real.sSup_le ?_ hB))
  · rintro _ ⟨i, j, rfl⟩; exact hpair (.inl i) (.inl j)
  · rintro _ ⟨i, j, rfl⟩; exact hpair (.inr i) (.inr j)
  · rintro _ ⟨i, j, rfl⟩; exact hpair (.inr i) (.inl j)

/-- Existential one-step discrete-time diameter contraction: for `0 < max τ₁ τ₂`, there exists a
strict contraction factor `C ∈ Ioo 0 1` such that `particleDiam y x (n * τ) ≤ C * D_{n-2}` for all
`n ≥ 2`. -/
theorem exists_particleDiam_mul_delay_le [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ_pos : 0 < max τ₁ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) :
    ∃ C ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ, 2 ≤ n →
      particleDiam y x ((n : ℝ) * max τ₁ τ₂) ≤
        C * particleWindowDiam (max τ₁ τ₂) y x (n - 2) := by
  let τ := max τ₁ τ₂
  let Λ := kernelMinBound ψ φ ρ (particleInitRadius τ y₀ x₀)
  let K := kernelBound ψ φ ρ
  have hC₀ : 0 ≤ particleInitRadius τ y₀ x₀ := particleInitRadius_nonneg _ _ _
  have hΛ : 0 < Λ := kernelMinBound_pos hψ hφ hρ hC₀
  have hK : 0 < K := kernelBound_pos hψ
  have hΛK : Λ ≤ K := kernelMinBound_le_kernelBound hψ hC₀
  have h1K_pos : 0 < 1 - Real.exp (-K * τ) := by
    linarith [Real.exp_lt_one_iff.2 (by nlinarith : -K * τ < 0)]
  have h1K_le : 1 - Real.exp (-K * τ) ≤ 1 := by linarith [Real.exp_pos (-K * τ)]
  have hLK_pos : 0 < Λ / (2 * K) := div_pos hΛ (by linarith)
  have hLK_le : Λ / (2 * K) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  have hprod_pos : 0 < (Λ / (2 * K)) * (1 - Real.exp (-K * τ)) := mul_pos hLK_pos h1K_pos
  have hprod_le : (Λ / (2 * K)) * (1 - Real.exp (-K * τ)) ≤ 1 / 2 :=
    (mul_le_mul hLK_le h1K_le h1K_pos.le (by norm_num)).trans (by norm_num)
  exact ⟨1 - (Λ / (2 * K)) * (1 - Real.exp (-K * τ)), ⟨by linarith, by linarith⟩,
    fun n hn ↦ particleDiam_mul_delay_le hψ hφ hρ hτ₁ hτ₂ hτ_pos hsol hn⟩

private lemma trivial_exp_particleSol_of_delays (τ₁ τ₂ : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let y : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun i t ↦ Real.exp (-t) • (if (i : ℕ) = 0 then -e₀ else e₀)
    let x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun i t ↦ Real.exp (-2 * t) •
        (if (i : ℕ) = 0 then -e₀ else if (i : ℕ) = 1 then 0 else e₀)
    IsWeightKernel ψ ∧ IsParticleSol ψ ψ ψ τ₁ τ₂ y x y x ∧ 0 < particleDiam y x 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
  let yv : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if (i : ℕ) = 0 then -e₀ else e₀
  let xv : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ if (i : ℕ) = 0 then -e₀ else if (i : ℕ) = 1 then 0 else e₀
  let y : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i t ↦ Real.exp (-t) • yv i
  let x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i t ↦ Real.exp (-2 * t) • xv i
  have hψ : IsWeightKernel ψ := ⟨continuous_const, fun _ _ ↦ zero_lt_one, ⟨1, fun _ _ ↦ le_rfl⟩⟩
  have hsum_y : ∀ s : ℝ, ∑ j : Fin 2, y j s = 0 := fun s ↦ by
    simp only [y, yv, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero, ← smul_add, neg_add_cancel, smul_zero]
  have hsum_x : ∀ s : ℝ, ∑ j : Fin 3, x j s = 0 := fun s ↦ by
    simp only [x, xv, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, smul_zero, add_zero, ← smul_add,
      neg_add_cancel]
  have hsol : IsParticleSol ψ ψ ψ τ₁ τ₂ y x y x := by
    refine ⟨fun i ↦ (Real.continuous_exp.comp continuous_neg).continuousOn.smul continuousOn_const,
      fun i ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        continuousOn_const, fun i t _ ↦ ?_, fun i t _ ↦ ?_, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    · have hrhs : particleLeaderRHS ψ τ₁ y i t = -y i t := by
        rw [particleLeaderRHS_apply]
        simp only [ψ, one_smul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, hsum_y, zero_sub, smul_neg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        norm_num
      rw [hrhs]
      simpa [y, neg_smul] using ((hasDerivAt_id t).neg.exp).smul_const (yv i)
    · have hrhs : particleFollowerRHS ψ ψ τ₁ τ₂ y x i t = (-2 : ℝ) • x i t := by
        rw [particleFollowerRHS_apply]
        simp only [ψ, one_smul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, hsum_x, hsum_y, zero_sub, smul_neg, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul]
        rw [← neg_smul, ← neg_smul, ← add_smul]
        norm_num
      rw [hrhs]
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
      simpa [x, smul_smul] using hd.smul_const (xv i)
  have hdiam : 0 < particleDiam y x 0 := by
    have he0 : ‖e₀‖ = 1 := by simp [e₀]
    have h2 : ‖y 1 0 - y 0 0‖ = 2 := by
      simp only [y, yv, neg_zero, Real.exp_zero, one_smul, Fin.val_one, Fin.val_zero,
        Nat.one_ne_zero, ↓reduceIte, sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul, Real.norm_ofNat,
        he0, mul_one]
    have hle : ‖y 1 0 - y 0 0‖ ≤ particleDiam y x 0 := by
      rw [particleDiam_def]
      exact le_max_of_le_right (le_max_of_le_left (norm_sub_le_finDiam (y · 0) 1 0))
    linarith
  exact ⟨hψ, hsol, hdiam⟩

private lemma particleWindowDiam_zero_eq_particleDiam
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    particleWindowDiam 0 y x 0 = particleDiam y x 0 := by
  rw [particleWindowDiam_def, particleDiam_def,
    pairWindowDist_def, pairWindowDist_def, pairWindowDist_def,
    finDiam_def, finDiam_def, finCrossDiam_def]
  simp only [Nat.cast_zero, zero_mul, sub_zero, Icc_self]
  congr 1 <;> [skip; congr 1] <;> · congr 1; ext r; simp [mem_ofPred_eq]

/-- Sharpness of `0 < max τ₁ τ₂` in `particleDiam_mul_delay_le`: when `τ₁ = τ₂ = 0`, no
`C ∈ Ioo 0 1` satisfies `particleDiam y x (n * 0) ≤ C * particleWindowDiam 0 y x (n - 2)` for
`2 ≤ n`. -/
theorem not_lemma6_zero_delay :
    ¬ ∀ {d m N : ℕ} [NeZero m] [NeZero N]
        {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        {Lψ Lφ Lρ : ℝ≥0}
        {τ₁ τ₂ : ℝ} {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
        {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
        {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
        {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)},
        IsLipWeightKernel ψ Lψ → IsLipWeightKernel φ Lφ → IsLipWeightKernel ρ Lρ →
        0 ≤ τ₁ → 0 ≤ τ₂ → 2 ≤ m → m < N →
        IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x →
        ∃ C ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ, 2 ≤ n →
          particleDiam y x ((n : ℝ) * max τ₁ τ₂) ≤
            C * particleWindowDiam (max τ₁ τ₂) y x (n - 2) := by
  intro H
  obtain ⟨_, hsol, hdiam⟩ := trivial_exp_particleSol_of_delays 0 0
  have hψL : IsLipWeightKernel (fun _ _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) 0 :=
    ⟨LipschitzWith.const 1, fun _ _ ↦ zero_lt_one, ⟨1, fun _ _ ↦ le_rfl⟩⟩
  obtain ⟨C, hC, hbd⟩ := H hψL hψL hψL le_rfl le_rfl le_rfl (by decide) hsol
  have h2 := hbd 2 le_rfl
  rw [max_self, mul_zero, show (2 - 2 : ℕ) = 0 from rfl,
    particleWindowDiam_zero_eq_particleDiam] at h2
  nlinarith [hC.1, hC.2, hdiam]

/-- Explicit exponential consensus decay rate `γ` for the delayed leader-follower system, extended
to `max τ₁ τ₂ = 0` via `Λ = kernelMinBound ψ φ ρ C₀`. -/
noncomputable def particleConsensusRate
    (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ C₀ : ℝ) : ℝ :=
  let τ := max τ₁ τ₂
  let Λ := kernelMinBound ψ φ ρ C₀
  let K := kernelBound ψ φ ρ
  if τ = 0 then Λ
  else -(1 / (3 * τ)) * Real.log
    (1 - Real.exp (-2 * K * τ) * (Λ / (2 * K)) * (1 - Real.exp (-K * τ)))

/-- Definition equation for `particleConsensusRate`. -/
theorem particleConsensusRate_def
    (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (τ₁ τ₂ C₀ : ℝ) :
    particleConsensusRate ψ φ ρ τ₁ τ₂ C₀ =
      let τ := max τ₁ τ₂
      let Λ := kernelMinBound ψ φ ρ C₀
      let K := kernelBound ψ φ ρ
      if τ = 0 then Λ
      else -(1 / (3 * τ)) * Real.log
        (1 - Real.exp (-2 * K * τ) * (Λ / (2 * K)) * (1 - Real.exp (-K * τ))) :=
  rfl

/-- Positivity of `particleConsensusRate` (`0 < γ`). -/
theorem particleConsensusRate_pos
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ C₀ : ℝ} (hτ : 0 ≤ max τ₁ τ₂) (hC₀ : 0 ≤ C₀) :
    0 < particleConsensusRate ψ φ ρ τ₁ τ₂ C₀ := by
  rw [particleConsensusRate_def]; dsimp only
  set τ : ℝ := max τ₁ τ₂
  set Λ : ℝ := kernelMinBound ψ φ ρ C₀
  set K : ℝ := kernelBound ψ φ ρ
  have hΛ : 0 < Λ := kernelMinBound_pos hψ hφ hρ hC₀
  have hK : 0 < K := kernelBound_pos hψ
  have hΛK : Λ ≤ K := kernelMinBound_le_kernelBound hψ hC₀
  by_cases hτ0 : τ = 0
  · simp [hτ0, hΛ]
  · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
    have hE : 0 < Real.exp (-2 * K * τ) := Real.exp_pos _
    have hE_le : Real.exp (-2 * K * τ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h1K : 0 < 1 - Real.exp (-K * τ) := by
      linarith [Real.exp_lt_one_iff.2 (by nlinarith : -K * τ < 0)]
    have hLK_pos : 0 < Λ / (2 * K) := div_pos hΛ (by linarith)
    have hLK_le : Λ / (2 * K) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
    set θ := Real.exp (-2 * K * τ) * (Λ / (2 * K)) * (1 - Real.exp (-K * τ))
    have hθ_pos : 0 < θ := mul_pos (mul_pos hE hLK_pos) h1K
    have hθ_lt : θ < 1 := by
      have h1 : Real.exp (-2 * K * τ) * (Λ / (2 * K)) ≤ 1 / 2 :=
        (mul_le_mul hE_le hLK_le hLK_pos.le zero_le_one).trans (by norm_num)
      have h2 : θ ≤ (1 / 2) * (1 - Real.exp (-K * τ)) := mul_le_mul_of_nonneg_right h1 h1K.le
      linarith [Real.exp_pos (-K * τ)]
    have hlog : Real.log (1 - θ) < 0 := Real.log_neg (by linarith) (by linarith)
    simp only [hτ0, ↓reduceIte]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos one_pos (by linarith))) hlog

private lemma particleWindowDiam_succ_le_comb [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) (n : ℕ) :
    let τ := max τ₁ τ₂
    let K := kernelBound ψ φ ρ
    particleWindowDiam τ y x (n + 1) ≤
      Real.exp (-2 * K * τ) * particleDiam y x ((n : ℝ) * τ) +
        (1 - Real.exp (-2 * K * τ)) * particleWindowDiam τ y x n := by
  dsimp only
  set τ : ℝ := max τ₁ τ₂
  set K : ℝ := kernelBound ψ φ ρ
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  have hT : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ
  have hK : 0 < K := kernelBound_pos hψ
  have hexp_nn : 0 ≤ Real.exp (-2 * K * τ) := (Real.exp_pos _).le
  have h1m_nn : 0 ≤ 1 - Real.exp (-2 * K * τ) := by
    linarith [Real.exp_le_one_iff.2 (by nlinarith : -2 * K * τ ≤ 0)]
  have hB : 0 ≤ Real.exp (-2 * K * τ) * particleDiam y x ((n : ℝ) * τ) +
      (1 - Real.exp (-2 * K * τ)) * particleWindowDiam τ y x n := by
    nlinarith [particleDiam_nonneg y x ((n : ℝ) * τ), particleWindowDiam_nonneg τ y x n]
  have hIcc_sub : Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) ⊆ Ici (-τ) :=
    fun _ hs ↦ mem_Ici.2 (by linarith [hs.1, hT])
  have hx_cont := fun k ↦ (hsol.2.1 k).mono hIcc_sub
  have hy_cont := fun k ↦ (hsol.1 k).mono hIcc_sub
  have hwin_eq : (((n + 1 : ℕ) : ℝ) * τ - τ) = (n : ℝ) * τ := by push_cast; ring
  have hstep (p q p₀ q₀ : EuclideanSpace ℝ (Fin d)) {s t : ℝ}
      (hs_mem : s ∈ Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ))
      (ht_mem : t ∈ Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ))
      (hp0 : ∀ v, inner ℝ p₀ v ≤ projWindowMax y x ((n : ℝ) * τ) τ v)
      (hq0 : ∀ v, projWindowMin y x ((n : ℝ) * τ) τ v ≤ inner ℝ q₀ v)
      (hpq0 : ‖p₀ - q₀‖ ≤ particleDiam y x ((n : ℝ) * τ))
      (hp : ∀ v, inner ℝ p v ≤ Real.exp (-2 * K * (s - (n : ℝ) * τ)) * inner ℝ p₀ v +
        (1 - Real.exp (-2 * K * (s - (n : ℝ) * τ))) * projWindowMax y x ((n : ℝ) * τ) τ v)
      (hq : ∀ v, Real.exp (-2 * K * (t - (n : ℝ) * τ)) * inner ℝ q₀ v +
        (1 - Real.exp (-2 * K * (t - (n : ℝ) * τ))) * projWindowMin y x ((n : ℝ) * τ) τ v ≤
        inner ℝ q v) :
      ‖p - q‖ ≤ Real.exp (-2 * K * τ) * particleDiam y x ((n : ℝ) * τ) +
        (1 - Real.exp (-2 * K * τ)) * particleWindowDiam τ y x n := by
    by_cases h0 : p - q = 0
    · rw [h0, norm_zero]; exact hB
    · have hpos : 0 < ‖p - q‖ := norm_pos_iff.2 h0
      let v : EuclideanSpace ℝ (Fin d) := ‖p - q‖⁻¹ • (p - q)
      have hv : ‖v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hv_in : inner ℝ (p - q) v = ‖p - q‖ := by
        simp only [v, inner_smul_right, real_inner_self_eq_norm_sq, sq]
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      have hspread :=
        projWindowMax_sub_projWindowMin_le_particleWindowDiam hτ n hx_cont hy_cont hv.le
      have hexp_s : Real.exp (-2 * K * τ) ≤ Real.exp (-2 * K * (s - (n : ℝ) * τ)) := by
        have hs_ub : s ≤ (n : ℝ) * τ + τ := by push_cast at hs_mem; linarith [hs_mem.2]
        exact Real.exp_le_exp.2 (by nlinarith [hs_mem.1, hK])
      have hexp_t : Real.exp (-2 * K * τ) ≤ Real.exp (-2 * K * (t - (n : ℝ) * τ)) := by
        have ht_ub : t ≤ (n : ℝ) * τ + τ := by push_cast at ht_mem; linarith [ht_mem.2]
        exact Real.exp_le_exp.2 (by nlinarith [ht_mem.1, hK])
      have hp' : inner ℝ p v ≤ Real.exp (-2 * K * τ) * inner ℝ p₀ v +
          (1 - Real.exp (-2 * K * τ)) * projWindowMax y x ((n : ℝ) * τ) τ v := by
        have h1 := hp v
        have h2 := mul_le_mul_of_nonneg_right hexp_s (sub_nonneg.2 (hp0 v))
        linarith
      have hq' : Real.exp (-2 * K * τ) * inner ℝ q₀ v +
          (1 - Real.exp (-2 * K * τ)) * projWindowMin y x ((n : ℝ) * τ) τ v ≤ inner ℝ q v := by
        have h1 := hq v
        have h2 := mul_le_mul_of_nonneg_right hexp_t (sub_nonneg.2 (hq0 v))
        linarith
      have hpq0' : inner ℝ p₀ v - inner ℝ q₀ v ≤ particleDiam y x ((n : ℝ) * τ) := by
        rw [← inner_sub_left]
        exact (real_inner_le_norm _ _).trans (by rw [hv, mul_one]; exact hpq0)
      have hmul1 := mul_le_mul_of_nonneg_left hpq0' hexp_nn
      have hmul2 := mul_le_mul_of_nonneg_left hspread h1m_nn
      calc ‖p - q‖ = inner ℝ p v - inner ℝ q v := by rw [← hv_in, inner_sub_left]
        _ ≤ Real.exp (-2 * K * τ) * (inner ℝ p₀ v - inner ℝ q₀ v) +
            (1 - Real.exp (-2 * K * τ)) *
              (projWindowMax y x ((n : ℝ) * τ) τ v - projWindowMin y x ((n : ℝ) * τ) τ v) := by
            linarith
        _ ≤ Real.exp (-2 * K * τ) * particleDiam y x ((n : ℝ) * τ) +
            (1 - Real.exp (-2 * K * τ)) * particleWindowDiam τ y x n := add_le_add hmul1 hmul2
  have hx0 : ∀ i v, inner ℝ (x i ((n : ℝ) * τ)) v ≤ projWindowMax y x ((n : ℝ) * τ) τ v :=
    fun i v ↦ (le_projWindowMax hx_cont hy_cont v).1 i _ (right_mem_Icc.2 (by linarith))
  have hy0 : ∀ j v, inner ℝ (y j ((n : ℝ) * τ)) v ≤ projWindowMax y x ((n : ℝ) * τ) τ v :=
    fun j v ↦ (le_projWindowMax hx_cont hy_cont v).2 j _ (right_mem_Icc.2 (by linarith))
  have h0x : ∀ i v, projWindowMin y x ((n : ℝ) * τ) τ v ≤ inner ℝ (x i ((n : ℝ) * τ)) v :=
    fun i v ↦ (projWindowMin_le hx_cont hy_cont v).1 i _ (right_mem_Icc.2 (by linarith))
  have h0y : ∀ j v, projWindowMin y x ((n : ℝ) * τ) τ v ≤ inner ℝ (y j ((n : ℝ) * τ)) v :=
    fun j v ↦ (projWindowMin_le hx_cont hy_cont v).2 j _ (right_mem_Icc.2 (by linarith))
  rw [particleWindowDiam_def]
  refine max_le (Real.sSup_le ?_ hB) (max_le (Real.sSup_le ?_ hB) (Real.sSup_le ?_ hB))
  · rintro _ ⟨i, j, s, hs, t, ht, rfl⟩; rw [hwin_eq] at hs ht
    exact hstep (x i s) (x j t) (x i ((n : ℝ) * τ)) (x j ((n : ℝ) * τ)) hs ht (hx0 i) (h0x j)
      (by rw [particleDiam_def]; exact le_max_of_le_left (norm_sub_le_finDiam (x · _) i j))
      (fun v ↦ follower_inner_le_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n le_rfl hs.1 v i)
      (fun v ↦ le_follower_inner_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n le_rfl ht.1 v j)
  · rintro _ ⟨i, j, s, hs, t, ht, rfl⟩; rw [hwin_eq] at hs ht
    exact hstep (y i s) (y j t) (y i ((n : ℝ) * τ)) (y j ((n : ℝ) * τ)) hs ht (hy0 i) (h0y j)
      (by rw [particleDiam_def]; exact le_max_of_le_right (le_max_of_le_left
        (norm_sub_le_finDiam (y · _) i j)))
      (fun v ↦ leader_inner_le_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n le_rfl hs.1 v i)
      (fun v ↦ le_leader_inner_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n le_rfl ht.1 v j)
  · rintro _ ⟨i, j, s, hs, t, ht, rfl⟩; rw [hwin_eq] at hs ht
    exact hstep (y i s) (x j t) (y i ((n : ℝ) * τ)) (x j ((n : ℝ) * τ)) hs ht (hy0 i) (h0x j)
      (by rw [particleDiam_def]; exact le_max_of_le_right (le_max_of_le_right
        (norm_sub_le_finCrossDiam (y · _) (x · _) i j)))
      (fun v ↦ leader_inner_le_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n le_rfl hs.1 v i)
      (fun v ↦ le_follower_inner_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n le_rfl ht.1 v j)

private lemma zero_delay_pair_dist_le [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ 0 0 y₀ x₀ y x) {Λ : ℝ} (hΛ_pos : 0 < Λ)
    (hΛψ : ∀ t ≥ 0, ∀ i j : Fin m, Λ ≤ ψ (y i t) (y j t))
    (hΛρ : ∀ t ≥ 0, ∀ (i : Fin N) (j : Fin m), Λ ≤ ρ (x i t) (y j t))
    {t : ℝ} (ht : 0 ≤ t) (a b : Fin N ⊕ Fin m) :
    ‖Sum.elim x y a t - Sum.elim x y b t‖ ≤ particleDiam y x 0 * Real.exp (-Λ * t) := by
  let agent : Fin N ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin d) := Sum.elim x y
  let rhs : Fin N ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin d) :=
    Sum.elim (particleFollowerRHS φ ρ 0 0 y x) (particleLeaderRHS ψ 0 y)
  have hcont : ∀ c, ContinuousOn (agent c) (Ici 0) := fun c ↦ by
    have h0 : (-max (0 : ℝ) 0 : ℝ) = 0 := by simp
    cases c with
    | inl i => exact (hsol.2.1 i).mono (by rw [h0])
    | inr j => exact (hsol.1 j).mono (by rw [h0])
  have hderiv : ∀ c, ∀ s > 0, HasDerivAt (agent c) (rhs c s) s := fun c s hs ↦
    match c with | .inl i => hsol.2.2.2.1 i s hs | .inr j => hsol.2.2.1 j s hs
  have heps : ∀ ε > 0, ∀ c₁ c₂ : Fin N ⊕ Fin m,
      ‖agent c₁ t - agent c₂ t‖ ≤
        particleDiam y x 0 * Real.exp (-Λ * t) + ε * Real.exp ((1 - Λ) * t) := by
    intro ε hε
    let M : ℝ → ℝ :=
      fun s ↦ particleDiam y x 0 * Real.exp (-Λ * s) + ε * Real.exp ((1 - Λ) * s)
    have hM_cont : Continuous M :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hM_pos : ∀ s : ℝ, 0 < M s := fun s ↦ by
      have h1 : 0 ≤ particleDiam y x 0 * Real.exp (-Λ * s) :=
        mul_nonneg (particleDiam_nonneg _ _ _) (Real.exp_pos _).le
      have h2 : 0 < ε * Real.exp ((1 - Λ) * s) := mul_pos hε (Real.exp_pos _)
      linarith
    have hM0 : ∀ c₁ c₂ : Fin N ⊕ Fin m, ‖agent c₁ 0 - agent c₂ 0‖ < M 0 := fun c₁ c₂ ↦ by
      have hle : ‖agent c₁ 0 - agent c₂ 0‖ ≤ particleDiam y x 0 := by
        rw [particleDiam_def]
        cases c₁ <;> cases c₂
        · exact le_max_of_le_left (norm_sub_le_finDiam (x · 0) _ _)
        · rw [norm_sub_rev]
          exact le_max_of_le_right
            (le_max_of_le_right (norm_sub_le_finCrossDiam (y · 0) (x · 0) _ _))
        · exact le_max_of_le_right
            (le_max_of_le_right (norm_sub_le_finCrossDiam (y · 0) (x · 0) _ _))
        · exact le_max_of_le_right (le_max_of_le_left (norm_sub_le_finDiam (y · 0) _ _))
      have hM0_eq : M 0 = particleDiam y x 0 + ε := by simp [M]
      linarith
    by_contra! h_bad
    obtain ⟨a₀, b₀, hab₀⟩ := h_bad
    let A : Set ℝ :=
      {s ∈ Icc 0 t | ∃ p : (Fin N ⊕ Fin m) × (Fin N ⊕ Fin m), M s ≤ ‖agent p.1 s - agent p.2 s‖}
    have hA_closed : IsClosed A := by
      have hset : A = ⋃ p : (Fin N ⊕ Fin m) × (Fin N ⊕ Fin m),
          Icc 0 t ∩ (fun s ↦ ‖agent p.1 s - agent p.2 s‖ - M s) ⁻¹' Ici 0 := by
        ext s; simp only [A, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_Ici,
          sub_nonneg]
        exact ⟨fun ⟨hs, p, hp⟩ ↦ ⟨p, hs, hp⟩, fun ⟨p, hs, hp⟩ ↦ ⟨hs, p, hp⟩⟩
      rw [hset]
      refine isClosed_iUnion_of_finite fun p ↦ ?_
      exact (((((hcont p.1).mono Icc_subset_Ici_self).sub
        ((hcont p.2).mono Icc_subset_Ici_self)).norm.sub
          hM_cont.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    have hA_ne : A.Nonempty := ⟨t, ⟨ht, le_rfl⟩, (a₀, b₀), hab₀.le⟩
    have hA_bdd : BddBelow A := ⟨0, fun _ hs ↦ hs.1.1⟩
    obtain ⟨hs₀_Icc, ⟨p, hp_ge⟩⟩ := hA_closed.csInf_mem hA_ne hA_bdd
    set s₀ : ℝ := sInf A
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_Icc.1 fun h0 ↦ by
      have := hM0 p.1 p.2; rw [h0] at this; linarith
    have hlt_on : ∀ s ∈ Ioo 0 s₀, ∀ c₁ c₂, ‖agent c₁ s - agent c₂ s‖ < M s := fun s hs c₁ c₂ ↦ by
      by_contra! hge
      exact (csInf_le hA_bdd ⟨⟨hs.1.le, hs.2.le.trans hs₀_Icc.2⟩, (c₁, c₂), hge⟩).not_gt hs.2
    have hle_s₀ : ∀ c₁ c₂, ‖agent c₁ s₀ - agent c₂ s₀‖ ≤ M s₀ := fun c₁ c₂ ↦ by
      have hsub : Icc 0 s₀ ⊆ Ici 0 := Icc_subset_Ici_self
      have hc : ContinuousWithinAt (fun s ↦ M s - ‖agent c₁ s - agent c₂ s‖) (Icc 0 s₀) s₀ :=
        (hM_cont.continuousWithinAt).sub
          ((((hcont c₁).sub (hcont c₂)).norm.mono hsub).continuousWithinAt
            (right_mem_Icc.2 hs₀_pos.le))
      have hne : (𝓝[Ioo 0 s₀] s₀).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        rw [closure_Ioo hs₀_pos.ne]; exact right_mem_Icc.2 hs₀_pos.le
      have hlim := ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_mono s₀ Ioo_subset_Icc_self))
        (eventually_nhdsWithin_of_forall fun s hs ↦ sub_nonneg.2 (hlt_on s hs c₁ c₂).le)
      linarith
    have hp_eq : ‖agent p.1 s₀ - agent p.2 s₀‖ = M s₀ := le_antisymm (hle_s₀ p.1 p.2) hp_ge
    have hpos : 0 < ‖agent p.1 s₀ - agent p.2 s₀‖ := by rw [hp_eq]; exact hM_pos s₀
    set v : EuclideanSpace ℝ (Fin d) :=
      ‖agent p.1 s₀ - agent p.2 s₀‖⁻¹ • (agent p.1 s₀ - agent p.2 s₀)
    have hv : ‖v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hv_in : inner ℝ (agent p.1 s₀ - agent p.2 s₀) v = M s₀ := by
      simp only [v, inner_smul_right, real_inner_self_eq_norm_sq, sq]
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, hp_eq]
    have hproj (c : Fin N ⊕ Fin m) :
        inner ℝ (agent p.2 s₀) v ≤ inner ℝ (agent c s₀) v ∧
          inner ℝ (agent c s₀) v ≤ inner ℝ (agent p.1 s₀) v := by
      have h1 : inner ℝ (agent c s₀ - agent p.2 s₀) v ≤ M s₀ :=
        (real_inner_le_norm _ _).trans (by rw [hv, mul_one]; exact hle_s₀ c p.2)
      have h2 : inner ℝ (agent p.1 s₀ - agent c s₀) v ≤ M s₀ :=
        (real_inner_le_norm _ _).trans (by rw [hv, mul_one]; exact hle_s₀ p.1 c)
      simp only [inner_sub_left] at h1 h2 hv_in; exact ⟨by linarith, by linarith⟩
    have hrhs_in (c : Fin N ⊕ Fin m) (w : EuclideanSpace ℝ (Fin d))
        (hw : ∀ z, inner ℝ (agent z s₀) w ≤ inner ℝ (agent c s₀) w) :
        inner ℝ (rhs c s₀) w ≤ Λ * (((m : ℝ)⁻¹) * ∑ l : Fin m,
          (inner ℝ (y l s₀) w - inner ℝ (agent c s₀) w)) := by
      cases c with
      | inl i =>
        have h1 := follower_inner_rhs_le_min hφ (fun l ↦ le_kernelBound_mid (ψ := ψ) hφ _ _)
          (fun l ↦ by simpa only [sub_zero] using hΛρ s₀ hs₀_pos.le i l)
          (fun l ↦ le_kernelBound_right (ψ := ψ) hρ _ _) (τ₁ := 0) (τ₂ := 0)
          (U := inner ℝ (x i s₀) w) le_rfl
          (fun l ↦ by simpa only [sub_zero, agent, Sum.elim_inl] using hw (.inl l))
          (fun l ↦ by simpa only [sub_zero, agent, Sum.elim_inl, Sum.elim_inr] using hw (.inr l))
        rw [sub_self, mul_zero, add_zero] at h1
        simpa only [sub_zero, rhs, agent, Sum.elim_inl] using h1
      | inr j =>
        have h1 := leader_inner_rhs_le_min
          (fun l ↦ by simpa only [sub_zero] using hΛψ s₀ hs₀_pos.le j l)
          (fun l ↦ le_kernelBound_left (φ := φ) (ρ := ρ) hψ _ _) (τ₁ := 0)
          (U := inner ℝ (y j s₀) w) le_rfl
          (fun l ↦ by simpa only [sub_zero, agent, Sum.elim_inr] using hw (.inr l))
        rw [sub_self, mul_zero, add_zero] at h1
        simpa only [sub_zero, rhs, agent, Sum.elim_inr] using h1
    have hup := hrhs_in p.1 v (fun z ↦ (hproj z).2)
    have hdn := hrhs_in p.2 (-v) fun z ↦ by
      simp only [inner_neg_right, neg_le_neg_iff]; exact (hproj z).1
    have hsum := sum_y_avg_cancel (y · s₀) v (inner ℝ (agent p.1 s₀) v) (inner ℝ (agent p.2 s₀) v)
    have hderiv_ub : inner ℝ (rhs p.1 s₀ - rhs p.2 s₀) v ≤ -Λ * M s₀ := by
      have h3 : inner ℝ (rhs p.1 s₀ - rhs p.2 s₀) v =
          inner ℝ (rhs p.1 s₀) v + inner ℝ (rhs p.2 s₀) (-v) := by
        rw [inner_sub_left, inner_neg_right, sub_eq_add_neg]
      have h4 : inner ℝ (agent p.1 s₀) v - inner ℝ (agent p.2 s₀) v = M s₀ := by
        rw [← inner_sub_left, hv_in]
      have hdn' : inner ℝ (rhs p.2 s₀) (-v) ≤ Λ * (((m : ℝ)⁻¹) * ∑ l : Fin m,
          (inner ℝ (y l s₀) (-v) - (-inner ℝ (agent p.2 s₀) v))) := by
        simpa only [inner_neg_right] using hdn
      have havg_mul := mul_le_mul_of_nonneg_left hsum.le hΛ_pos.le
      rw [mul_add, h4, mul_neg, ← neg_mul] at havg_mul
      linarith [hup, hdn', h3, havg_mul]
    let g : ℝ → ℝ := fun s ↦ inner ℝ (agent p.1 s - agent p.2 s) v - M s
    have hMd : HasDerivAt M (-Λ * M s₀ + ε * Real.exp ((1 - Λ) * s₀)) s₀ := by
      have hd1 : HasDerivAt (fun s ↦ particleDiam y x 0 * Real.exp (-Λ * s))
          (particleDiam y x 0 * (-Λ * Real.exp (-Λ * s₀))) s₀ := by
        have h : HasDerivAt (fun s ↦ Real.exp (-Λ * s)) (-Λ * Real.exp (-Λ * s₀)) s₀ := by
          simpa [mul_comm] using ((hasDerivAt_id s₀).const_mul (-Λ)).exp
        exact h.const_mul _
      have hd2 : HasDerivAt (fun s ↦ ε * Real.exp ((1 - Λ) * s))
          (ε * ((1 - Λ) * Real.exp ((1 - Λ) * s₀))) s₀ := by
        have h : HasDerivAt (fun s ↦ Real.exp ((1 - Λ) * s))
            ((1 - Λ) * Real.exp ((1 - Λ) * s₀)) s₀ := by
          simpa [mul_comm] using ((hasDerivAt_id s₀).const_mul (1 - Λ)).exp
        exact h.const_mul ε
      convert hd1.add hd2 using 1; dsimp [M]; ring
    have hgd : HasDerivAt g (inner ℝ (rhs p.1 s₀ - rhs p.2 s₀) v -
        (-Λ * M s₀ + ε * Real.exp ((1 - Λ) * s₀))) s₀ := by
      have h1 : HasDerivAt (fun s ↦ inner ℝ (agent p.1 s - agent p.2 s) v)
          (inner ℝ (rhs p.1 s₀ - rhs p.2 s₀) v) s₀ := by
        simpa using ((hderiv p.1 s₀ hs₀_pos).sub (hderiv p.2 s₀ hs₀_pos)).inner ℝ
          (hasDerivAt_const s₀ v)
      exact h1.sub hMd
    have hg_max : 0 ≤ inner ℝ (rhs p.1 s₀ - rhs p.2 s₀) v -
        (-Λ * M s₀ + ε * Real.exp ((1 - Λ) * s₀)) := by
      have hts := (hasDerivAt_iff_tendsto_slope.1 hgd).mono_left (nhdsLT_le_nhdsNE s₀)
      refine ge_of_tendsto hts ?_
      filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with s hs
      have hs_lt : g s < 0 := by
        have hns : inner ℝ (agent p.1 s - agent p.2 s) v < M s :=
          (real_inner_le_norm (agent p.1 s - agent p.2 s) v).trans_lt
            (by rw [hv, mul_one]; exact hlt_on s hs p.1 p.2)
        dsimp [g]; linarith
      have hgU : g s₀ = 0 := by dsimp [g]; rw [hv_in, sub_self]
      rw [slope_def_field, hgU, sub_zero]
      exact div_nonneg_of_nonpos hs_lt.le (sub_nonpos.2 hs.2.le)
    have hpos_e : 0 < ε * Real.exp ((1 - Λ) * s₀) := mul_pos hε (Real.exp_pos _)
    linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hexp : 0 < Real.exp ((1 - Λ) * t) := Real.exp_pos _
  have h1 := heps (δ / Real.exp ((1 - Λ) * t)) (div_pos hδ hexp) a b
  rwa [div_mul_cancel₀ _ hexp.ne'] at h1

private lemma particleDiam_zero_delay_decay [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ 0 0 y₀ x₀ y x) {Λ : ℝ} (hΛ_pos : 0 < Λ)
    (hΛψ : ∀ t ≥ 0, ∀ i j : Fin m, Λ ≤ ψ (y i t) (y j t))
    (hΛρ : ∀ t ≥ 0, ∀ (i : Fin N) (j : Fin m), Λ ≤ ρ (x i t) (y j t)) :
    ∀ t : ℝ, 0 ≤ t → particleDiam y x t ≤ Real.exp (-Λ * t) * particleWindowDiam 0 y x 0 := by
  intro t ht
  rw [particleWindowDiam_zero_eq_particleDiam, particleDiam_def, finDiam_def, finDiam_def,
    finCrossDiam_def]
  have hB : 0 ≤ Real.exp (-Λ * t) * particleDiam y x 0 :=
    mul_nonneg (Real.exp_pos _).le (particleDiam_nonneg _ _ _)
  have hlim := fun a b ↦ zero_delay_pair_dist_le hψ hφ hρ hsol hΛ_pos hΛψ hΛρ ht a b
  refine max_le (Real.sSup_le ?_ hB) (max_le (Real.sSup_le ?_ hB) (Real.sSup_le ?_ hB))
  · rintro _ ⟨i, j, rfl⟩; exact (hlim (.inl i) (.inl j)).trans_eq (mul_comm _ _)
  · rintro _ ⟨i, j, rfl⟩; exact (hlim (.inr i) (.inr j)).trans_eq (mul_comm _ _)
  · rintro _ ⟨i, j, rfl⟩; exact (hlim (.inr i) (.inl j)).trans_eq (mul_comm _ _)

/-- Uniform-radius exponential consensus decay: if `particleInitRadius (max τ₁ τ₂) y₀ x₀ ≤ C₀`,
then `particleDiam y x t ≤ exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ C₀ * (t - 2 * max τ₁ τ₂)) * D₀`
for all `t ≥ 0`. -/
theorem particleDiam_le_exp_consensusRate_of_radius_le [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x)
    {C₀ : ℝ} (hC₀ : particleInitRadius (max τ₁ τ₂) y₀ x₀ ≤ C₀) :
    ∀ t : ℝ, 0 ≤ t →
      particleDiam y x t ≤
        Real.exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ C₀ * (t - 2 * max τ₁ τ₂)) *
          particleWindowDiam (max τ₁ τ₂) y x 0 := by
  let τ : ℝ := max τ₁ τ₂
  let Λ : ℝ := kernelMinBound ψ φ ρ C₀
  let K : ℝ := kernelBound ψ φ ρ
  have hC₀_nn : 0 ≤ C₀ := (particleInitRadius_nonneg _ _ _).trans hC₀
  have hΛ_pos : 0 < Λ := kernelMinBound_pos hψ hφ hρ hC₀_nn
  have hΛ_le : Λ ≤ kernelMinBound ψ φ ρ (particleInitRadius τ y₀ x₀) :=
    kernelMinBound_antitone hψ hφ hρ (particleInitRadius_nonneg _ _ _) hC₀
  by_cases hτ0 : τ = 0
  · have hτ₁0 : τ₁ = 0 := le_antisymm (le_trans (le_max_left _ _) hτ0.le) hτ₁
    have hτ₂0 : τ₂ = 0 := le_antisymm (le_trans (le_max_right _ _) hτ0.le) hτ₂
    subst hτ₁0 hτ₂0
    simp only [show particleConsensusRate ψ φ ρ 0 0 C₀ = Λ by simp [particleConsensusRate_def, Λ],
      max_self, mul_zero, sub_zero]
    exact particleDiam_zero_delay_decay hψ hφ hρ hsol hΛ_pos
      (fun t ht i j ↦ hΛ_le.trans (by
        simpa [hτ0] using
          (kernelMinBound_le_particleWeights hψ hφ hρ le_rfl le_rfl hsol ht).2.1 i j))
      (fun t ht i j ↦ hΛ_le.trans (by
        simpa [hτ0] using
          (kernelMinBound_le_particleWeights hψ hφ hρ le_rfl le_rfl hsol ht).2.2.2 i j))
  · have hτ : 0 < τ := lt_of_le_of_ne (le_max_of_le_left hτ₁) (Ne.symm hτ0)
    let Ctilde : ℝ := 1 - Real.exp (-2 * K * τ) * (Λ / (2 * K)) * (1 - Real.exp (-K * τ))
    have hγ_pos : 0 < particleConsensusRate ψ φ ρ τ₁ τ₂ C₀ :=
      particleConsensusRate_pos hψ hφ hρ hτ.le hC₀_nn
    have hrate_eq : particleConsensusRate ψ φ ρ τ₁ τ₂ C₀ = -(1 / (3 * τ)) * Real.log Ctilde := by
      simp [particleConsensusRate_def, hτ0, Ctilde, τ, Λ, K]
    have hCtilde_pos : 0 < Ctilde := by
      have hK : 0 < K := kernelBound_pos hψ
      have hE : Real.exp (-2 * K * τ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hΛK : Λ / (2 * K) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) zero_lt_two]
        linarith [kernelMinBound_le_kernelBound (φ := φ) (ρ := ρ) hψ hC₀_nn]
      have h1K : 1 - Real.exp (-K * τ) ≤ 1 := by linarith [Real.exp_pos (-K * τ)]
      have h1K_nn : 0 ≤ 1 - Real.exp (-K * τ) := by
        linarith [Real.exp_le_one_iff.2 (by nlinarith : -K * τ ≤ 0)]
      have h1 : Real.exp (-2 * K * τ) * (Λ / (2 * K)) ≤ 1 / 2 :=
        (mul_le_mul hE hΛK (div_nonneg hΛ_pos.le (by linarith)) zero_le_one).trans (by norm_num)
      linarith [mul_le_mul h1 h1K h1K_nn (by norm_num)]
    have hstep3 : ∀ k : ℕ, 2 ≤ k →
        particleWindowDiam τ y x (k + 1) ≤ Ctilde * particleWindowDiam τ y x (k - 2) := by
      intro k hk
      have hcomb := particleWindowDiam_succ_le_comb hψ hφ hρ hτ₁ hτ₂ hsol k
      have h6 := particleDiam_mul_delay_le hψ hφ hρ hτ₁ hτ₂ hτ hsol hk
      have hK : 0 < K := kernelBound_pos hψ
      have h1K : 0 ≤ 1 - Real.exp (-K * τ) := by
        linarith [Real.exp_le_one_iff.2 (by nlinarith : -K * τ ≤ 0)]
      have hΛ_K : (1 - (kernelMinBound ψ φ ρ (particleInitRadius τ y₀ x₀) / (2 * K)) *
          (1 - Real.exp (-K * τ))) ≤ 1 - (Λ / (2 * K)) * (1 - Real.exp (-K * τ)) := by
        have := div_le_div_of_nonneg_right hΛ_le (by linarith : 0 ≤ 2 * K); nlinarith
      have h6' := h6.trans (mul_le_mul_of_nonneg_right hΛ_K (particleWindowDiam_nonneg _ _ _ _))
      have hDmono := antitone_particleWindowDiam hψ hφ hρ hτ₁ hτ₂ hsol (by omega : k - 2 ≤ k)
      have hE_nn : 0 ≤ Real.exp (-2 * K * τ) := (Real.exp_pos _).le
      have h1m_nn : 0 ≤ 1 - Real.exp (-2 * K * τ) := by
        linarith [Real.exp_le_one_iff.2 (by nlinarith : -2 * K * τ ≤ 0)]
      calc particleWindowDiam τ y x (k + 1)
          ≤ Real.exp (-2 * K * τ) * particleDiam y x ((k : ℝ) * τ) +
              (1 - Real.exp (-2 * K * τ)) * particleWindowDiam τ y x k := hcomb
        _ ≤ Real.exp (-2 * K * τ) * ((1 - (Λ / (2 * K)) * (1 - Real.exp (-K * τ))) *
              particleWindowDiam τ y x (k - 2)) +
            (1 - Real.exp (-2 * K * τ)) * particleWindowDiam τ y x (k - 2) := by gcongr
        _ = Ctilde * particleWindowDiam τ y x (k - 2) := by dsimp [Ctilde]; ring
    have hD3k : ∀ k : ℕ, particleWindowDiam τ y x (3 * k) ≤
        Ctilde ^ k * particleWindowDiam τ y x 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have h := hstep3 (3 * k + 2) (by omega)
        rw [show 3 * k + 2 + 1 = 3 * (k + 1) by omega, show 3 * k + 2 - 2 = 3 * k by omega] at h
        calc particleWindowDiam τ y x (3 * (k + 1))
            ≤ Ctilde * particleWindowDiam τ y x (3 * k) := h
          _ ≤ Ctilde * (Ctilde ^ k * particleWindowDiam τ y x 0) :=
              mul_le_mul_of_nonneg_left ih hCtilde_pos.le
          _ = Ctilde ^ (k + 1) * particleWindowDiam τ y x 0 := by ring
    intro t ht
    let k : ℕ := Nat.floor ((t + τ) / (3 * τ))
    have h3k_lb : ((3 * k : ℕ) : ℝ) * τ - τ ≤ t := by
      have h1 := (le_div_iff₀ (by linarith)).1
        (Nat.floor_le (div_nonneg (by linarith) (by linarith) : 0 ≤ (t + τ) / (3 * τ)))
      push_cast; linarith
    have ht_ub : t < ((3 * k : ℕ) : ℝ) * τ + 2 * τ := by
      have h1 : t + τ < ((k : ℝ) + 1) * (3 * τ) :=
        (div_lt_iff₀ (by linarith)).1 (Nat.lt_floor_add_one _)
      push_cast; linarith
    have hd_bd := (particleDiam_le_particleWindowDiam hψ hφ hρ hτ₁ hτ₂ hsol (3 * k) h3k_lb).trans
      (hD3k k)
    have hexp_Ctilde : Ctilde ^ k =
        Real.exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ C₀ * (((3 * k : ℕ) : ℝ) * τ)) := by
      have hlog_eq : -particleConsensusRate ψ φ ρ τ₁ τ₂ C₀ * (3 * τ) = Real.log Ctilde := by
        rw [hrate_eq]; field_simp [hτ.ne']
      calc Ctilde ^ k = (Real.exp (Real.log Ctilde)) ^ k := by rw [Real.exp_log hCtilde_pos]
        _ = Real.exp ((k : ℝ) * Real.log Ctilde) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ C₀ * (((3 * k : ℕ) : ℝ) * τ)) := by
              congr 1; rw [← hlog_eq]; push_cast; ring
    have hexp_mon : Real.exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ C₀ * (((3 * k : ℕ) : ℝ) * τ)) ≤
        Real.exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ C₀ * (t - 2 * τ)) :=
      Real.exp_le_exp.2 (by nlinarith [hγ_pos])
    rw [hexp_Ctilde] at hd_bd
    exact hd_bd.trans (mul_le_mul_of_nonneg_right hexp_mon (particleWindowDiam_nonneg _ _ _ _))

/-- Exponential consensus decay for every classical solution of the delayed leader-follower
particle system: `particleDiam y x t ≤ exp (-γ * (t - 2 * max τ₁ τ₂)) * D₀` with `0 < γ`. -/
theorem particle_consensus_decay [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) :
    let γ := particleConsensusRate ψ φ ρ τ₁ τ₂ (particleInitRadius (max τ₁ τ₂) y₀ x₀)
    0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
      particleDiam y x t ≤
        Real.exp (-γ * (t - 2 * max τ₁ τ₂)) * particleWindowDiam (max τ₁ τ₂) y x 0 :=
  ⟨particleConsensusRate_pos hψ hφ hρ (le_max_of_le_left hτ₁) (particleInitRadius_nonneg _ _ _),
    particleDiam_le_exp_consensusRate_of_radius_le hψ hφ hρ hτ₁ hτ₂ hsol le_rfl⟩

/-- Population-independent exponential consensus decay: there exists `γ > 0` depending only on
`ψ, φ, ρ, τ₁, τ₂, C₀` (independent of `m` and `N`) such that every classical solution with initial
radius at most `C₀` satisfies `particleDiam y x t ≤ exp (-γ * (t - 2 * max τ₁ τ₂)) * D₀`. -/
theorem exists_uniform_consensus_decay {d : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ C₀ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hC₀ : 0 ≤ C₀) :
    ∃ γ > 0, ∀ (m N : ℕ) [NeZero m] [NeZero N]
      (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
      (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x →
      particleInitRadius (max τ₁ τ₂) y₀ x₀ ≤ C₀ →
      ∀ t : ℝ, 0 ≤ t →
        particleDiam y x t ≤
          Real.exp (-γ * (t - 2 * max τ₁ τ₂)) * particleWindowDiam (max τ₁ τ₂) y x 0 :=
  ⟨particleConsensusRate ψ φ ρ τ₁ τ₂ C₀,
    particleConsensusRate_pos hψ hφ hρ (le_max_of_le_left hτ₁) hC₀,
    fun _ _ _ _ _ _ _ _ hsol hrad ↦
      particleDiam_le_exp_consensusRate_of_radius_le hψ hφ hρ hτ₁ hτ₂ hsol hrad⟩

/-- Non-vacuous intended-domain witness for `particle_consensus_decay` in
`EuclideanSpace ℝ (Fin 2)` with the non-constant Cucker--Smale kernel
`w x y = (1 + ‖x - y‖ ^ 2)⁻¹`, `2 = m < N = 3`, delays `τ₁ = τ₂ = 1`, and strictly positive
initial diameter `d(0) > 0`. -/
theorem exists_nontrivial_isParticleSol_consensus_witness :
    let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ (1 + ‖x - y‖ ^ 2)⁻¹
    let y₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun i t ↦ ((i : ℝ) + t) • EuclideanSpace.single 0 1
    let x₀ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun j t ↦ ((j : ℝ) + 2 * t) • EuclideanSpace.single 1 1
    ∃ (y : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
      (x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)),
      IsParticleSol w w w 1 1 y₀ x₀ y x ∧
      0 < particleDiam y x 0 ∧
      0 < particleConsensusRate w w w 1 1 (particleInitRadius (max (1 : ℝ) 1) y₀ x₀) ∧
      ∀ t : ℝ, 0 ≤ t →
        particleDiam y x t ≤
          Real.exp (-particleConsensusRate w w w 1 1
            (particleInitRadius (max (1 : ℝ) 1) y₀ x₀) * (t - 2 * max (1 : ℝ) 1)) *
            particleWindowDiam (max (1 : ℝ) 1) y x 0 := by
  dsimp only
  obtain ⟨hw_kernel, _, y, x, hsol, _, _, hy01, _, _⟩ :=
    existsUnique_isParticleSol_concreteWitness
  have hdec := particle_consensus_decay hw_kernel.isWeightKernel hw_kernel.isWeightKernel
    hw_kernel.isWeightKernel zero_le_one zero_le_one hsol
  have hdiam_pos : 0 < particleDiam y x 0 := by
    have hne : y 0 0 - y 1 0 ≠ 0 := sub_ne_zero.2 hy01
    have hpos : 0 < ‖y 0 0 - y 1 0‖ := norm_pos_iff.2 hne
    have hle : ‖y 0 0 - y 1 0‖ ≤ particleDiam y x 0 := by
      rw [particleDiam_def]
      exact le_max_of_le_right (le_max_of_le_left (norm_sub_le_finDiam (y · 0) 0 1))
    linarith
  exact ⟨y, x, hsol, hdiam_pos, hdec.1, hdec.2⟩

end ConsensusDecay

end Papers.arxiv_2508_08157
