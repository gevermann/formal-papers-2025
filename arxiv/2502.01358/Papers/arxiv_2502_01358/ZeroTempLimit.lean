/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Thomas
   Pock, "Diffusion at Absolute Zero: Langevin Sampling Using Successive Moreau Envelopes
   [conference paper]", arXiv:2502.01358, https://arxiv.org/abs/2502.01358. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01358.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Zero-Temperature Diffusion Limit

This module formalizes Section II-B ("Relation to Denoising Score Matching") of Habring, Falk,
and Pock (`arXiv:2502.01358`), proving that the tempered soft-minimum diffusion potential
$G_T^t(x)$ converges to the Moreau envelope $M_G^t(x)$ as $T \to 0^+$ both pointwise and
uniformly on compact sets.

## Main declarations

* `Papers.arxiv_2502_01358.diffusionPotential_tendsto_moreauPotential`: pointwise convergence
  $G_T^t(x) \to M_G^t(x)$ as $T \to 0^+$ (`\label{sec:relation_to_diffusion}`, Lemma,
  lines 258–260).
* `Papers.arxiv_2502_01358.diffusionPotential_tendstoUniformlyOn_moreauPotential`: uniform
  convergence $G_T^t \to M_G^t$ on every compact set $K \subset \mathbb{R}^d$ as $T \to 0^+$
  (covering in particular locally Lipschitz $\nabla G$, lines 259–260).

## Source correspondence

Read against `main.tex` (`arXiv:2502.01358`):

* `\label{sec:relation_to_diffusion}` Lemma (lines 258–263):
  `diffusionPotential_tendsto_moreauPotential`,
  `diffusionPotential_tendstoUniformlyOn_moreauPotential`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2502_01358

section ZeroTempLimit

variable {d : ℕ}

private lemma integrable_exp_neg_mul_norm_sq_euc {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖y‖ ^ 2)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖y‖ ^ 2)) volume :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp b * Real.exp (-(b * ‖y‖))) volume :=
    (TauCeti.integrable_exp_neg_mul_norm volume hb).const_mul _
  refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hsq : ‖y‖ ≤ ‖y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖y‖ - 1 / 2)]
  nlinarith

private lemma gaussian_kernel_integrable {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : Continuous G) {m : ℝ} (hm : ∀ y : EuclideanSpace ℝ (Fin d), m ≤ G y)
    {t T : ℝ} (ht : 0 < t) (hT : 0 < T) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) volume := by
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) volume := by
    refine (Real.continuous_exp.comp ?_).aestronglyMeasurable
    exact (hcont.neg.sub
      (((continuous_const.sub continuous_id).norm.pow 2).div_const _)).div_const _
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-m / T) * Real.exp (-(1 / (2 * t * T)) * ‖y - x‖ ^ 2)) volume := by
    have hb : 0 < 1 / (2 * t * T) := by positivity
    exact ((integrable_exp_neg_mul_norm_sq_euc hb).comp_sub_right x).const_mul _
  refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hmy : m ≤ G y := hm y
  have hnorm_symm : ‖x - y‖ ^ 2 = ‖y - x‖ ^ 2 := by rw [norm_sub_rev]
  rw [hnorm_symm]
  have halg : (-G y - ‖y - x‖ ^ 2 / (2 * t)) / T - (-m / T + -(1 / (2 * t * T)) * ‖y - x‖ ^ 2) =
      -(G y - m) / T := by
    field_simp
    ring
  have hnonpos : -(G y - m) / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le
  linarith

private lemma gaussian_kernel_integral_pos {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : Continuous G) {m : ℝ} (hm : ∀ y : EuclideanSpace ℝ (Fin d), m ≤ G y)
    {t T : ℝ} (ht : 0 < t) (hT : 0 < T) (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∫ y : EuclideanSpace ℝ (Fin d),
      Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T) := by
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (gaussian_kernel_integrable hcont hm ht hT x)).2 ?_
  have hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) = Set.univ := by
    ext y
    simp [(Real.exp_pos _).ne']
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

private lemma moreauPotential_continuous_of_bddBelow {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddBelow (Set.range G)) {t : ℝ} (ht : 0 < t) :
    Continuous (moreauPotential G t) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow (Set.range G) := ⟨m, hm⟩
  have hm' : ∀ y, m ≤ G y := fun y ↦ hm ⟨y, rfl⟩
  rw [Metric.continuous_iff]
  intro x ε hε
  let B : ℝ := Real.sqrt (2 * t * (G x - m + 1 / (2 * t) + 1))
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  let δ : ℝ := min 1 (ε * t / (2 * B + 2))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy
  have hxy_le1 : ‖y - x‖ ≤ 1 := hy.le.trans (min_le_left _ _)
  have hxy_bound : ‖y - x‖ * (2 * B + 2) ≤ ε * t := by
    have hle : ‖y - x‖ ≤ ε * t / (2 * B + 2) := hy.le.trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * B + 2)).1 hle
    linarith
  have hstep : ∀ u v : EuclideanSpace ℝ (Fin d), ‖u - x‖ ≤ 1 → ‖v - x‖ ≤ 1 →
      ‖u - v‖ * (2 * B + 2) ≤ ε * t →
        moreauPotential G t u < moreauPotential G t v + ε := by
    intro u v _ hv huv
    let η : ℝ := min (ε / 2) 1
    have hη_pos : 0 < η := by positivity
    have hlt : moreauPotential G t v < moreauPotential G t v + η := by linarith
    rw [moreauPotential_eq_sInf hbdd' ht v] at hlt
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
    rw [← moreauPotential_eq_sInf hbdd' ht v] at hz
    have hMv_le : moreauPotential G t v ≤ G x + ‖v - x‖ ^ 2 / (2 * t) :=
      moreauPotential_le_add_div hbdd' ht v x
    have hvx_sq : ‖v - x‖ ^ 2 / (2 * t) ≤ 1 / (2 * t) := by
      have : ‖v - x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (v - x)]
      gcongr
    have hmz : m ≤ G z := hm' z
    have hη_le1 : η ≤ 1 := min_le_right _ _
    have hvz_sq : ‖v - z‖ ^ 2 ≤ B ^ 2 := by
      have hdiv : ‖v - z‖ ^ 2 / (2 * t) ≤ G x - m + 1 / (2 * t) + 1 := by linarith
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t)).1 hdiv
      have hB_sq : B ^ 2 = 2 * t * (G x - m + 1 / (2 * t) + 1) := by
        refine Real.sq_sqrt ?_
        have hGx_ge : m ≤ G x := hm' x
        have : 0 ≤ 1 / (2 * t) := by positivity
        nlinarith
      linarith
    have hvz_le_B : ‖v - z‖ ≤ B := by
      nlinarith [norm_nonneg (v - z)]
    have huz_le : ‖u - z‖ ≤ B + ‖u - v‖ := by
      calc ‖u - z‖ = ‖(u - v) + (v - z)‖ := by abel_nf
        _ ≤ ‖u - v‖ + ‖v - z‖ := norm_add_le _ _
        _ ≤ B + ‖u - v‖ := by linarith
    have hdiff_sq : ‖u - z‖ ^ 2 - ‖v - z‖ ^ 2 ≤ ‖u - v‖ * (2 * B + 2) := by
      have huv_le2 : ‖u - v‖ ≤ 2 := by
        calc ‖u - v‖ = ‖(u - x) - (v - x)‖ := by abel_nf
          _ ≤ ‖u - x‖ + ‖v - x‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith
      have hsum : ‖u - z‖ + ‖v - z‖ ≤ 2 * B + 2 := by linarith
      have hsub : ‖u - z‖ - ‖v - z‖ ≤ ‖u - v‖ := by
        have := norm_sub_norm_le (u - z) (v - z)
        simpa [sub_sub_sub_cancel_right] using this
      have hnonneg_sub : 0 ≤ ‖u - z‖ + ‖v - z‖ := by positivity
      have hnonneg_uv : 0 ≤ ‖u - v‖ := norm_nonneg _
      nlinarith
    have hMu_le : moreauPotential G t u ≤ G z + ‖u - z‖ ^ 2 / (2 * t) :=
      moreauPotential_le_add_div hbdd' ht u z
    have hdiv_diff : ‖u - z‖ ^ 2 / (2 * t) - ‖v - z‖ ^ 2 / (2 * t) ≤ ε / 2 := by
      rw [← sub_div, div_le_iff₀ (by positivity)]
      linarith
    have hη_le_eps : η ≤ ε / 2 := min_le_left _ _
    linarith
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have h := hstep x y (by simp) hxy_le1 (by simpa [norm_sub_rev] using hxy_bound)
    linarith
  · have h := hstep y x hxy_le1 (by simp) hxy_bound
    linarith

private lemma diffusionPotential_ge_moreau_sub {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : Continuous G) (hbdd : BddBelow (Set.range G)) {t T : ℝ} (ht : 0 < t)
    (hT_pos : 0 < T) (hT_lt : T < 1) (x : EuclideanSpace ℝ (Fin d)) :
    moreauPotential G t x -
      T * (moreauPotential G t x +
        Real.log (∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t)))) ≤
      diffusionPotential G t T x := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow (Set.range G) := ⟨m, hm⟩
  have hm' : ∀ y, m ≤ G y := fun y ↦ hm ⟨y, rfl⟩
  let I₁ : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t))
  have hI₁_eq : I₁ = ∫ y : EuclideanSpace ℝ (Fin d),
      Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / 1) := by
    simp [I₁]
  have hI₁_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t))) volume := by
    simpa using gaussian_kernel_integrable hcont hm' ht zero_lt_one x
  have hI₁_pos : 0 < I₁ := by
    rw [hI₁_eq]
    exact gaussian_kernel_integral_pos hcont hm' ht zero_lt_one x
  have hIT_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) volume :=
    gaussian_kernel_integrable hcont hm' ht hT_pos x
  have hIT_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin d),
      Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T) :=
    gaussian_kernel_integral_pos hcont hm' ht hT_pos x
  have hinv_pos : 0 < 1 / T - 1 := by
    rw [sub_pos, one_lt_div hT_pos]
    exact hT_lt
  have hdom_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / T - 1) * moreauPotential G t x) *
        Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t))) volume :=
    hI₁_int.const_mul _
  have hint_le : (∫ y : EuclideanSpace ℝ (Fin d),
      Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) ≤
      Real.exp (-(1 / T - 1) * moreauPotential G t x) * I₁ := by
    rw [← integral_const_mul]
    refine integral_mono hIT_int hdom_int fun y ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hM_le : moreauPotential G t x ≤ G y + ‖x - y‖ ^ 2 / (2 * t) :=
      moreauPotential_le_add_div hbdd' ht x y
    have halg : (-G y - ‖x - y‖ ^ 2 / (2 * t)) / T =
        -(1 / T - 1) * (G y + ‖x - y‖ ^ 2 / (2 * t)) + (-G y - ‖x - y‖ ^ 2 / (2 * t)) := by
      field_simp
      ring
    rw [halg]
    nlinarith
  have hlog_le : Real.log (∫ y : EuclideanSpace ℝ (Fin d),
      Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) ≤
      -(1 / T - 1) * moreauPotential G t x + Real.log I₁ := by
    calc Real.log (∫ y, Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T))
        ≤ Real.log (Real.exp (-(1 / T - 1) * moreauPotential G t x) * I₁) :=
          Real.log_le_log hIT_pos hint_le
      _ = -(1 / T - 1) * moreauPotential G t x + Real.log I₁ := by
          rw [Real.log_mul (Real.exp_pos _).ne' hI₁_pos.ne', Real.log_exp]
  rw [diffusionPotential_def]
  have hmul : -T * (-(1 / T - 1) * moreauPotential G t x + Real.log I₁) ≤
      -T * Real.log (∫ y, Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) :=
    mul_le_mul_of_nonpos_left hlog_le (by linarith)
  have halg2 : -T * (-(1 / T - 1) * moreauPotential G t x + Real.log I₁) =
      moreauPotential G t x - T * (moreauPotential G t x + Real.log I₁) := by
    field_simp
    ring
  linarith

private lemma diffusionPotential_le_of_ball_bound {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : Continuous G) {m : ℝ} (hm : ∀ y : EuclideanSpace ℝ (Fin d), m ≤ G y)
    {t T : ℝ} (ht : 0 < t) (hT : 0 < T) (x y₀ : EuclideanSpace ℝ (Fin d)) {r M : ℝ}
    (hr : 0 < r) (hball : ∀ y ∈ Metric.closedBall y₀ r, G y + ‖x - y‖ ^ 2 / (2 * t) ≤ M) :
    diffusionPotential G t T x ≤
      M - T * Real.log (volume.real (Metric.closedBall y₀ r)) := by
  have hIT_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) volume :=
    gaussian_kernel_integrable hcont hm ht hT x
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall y₀ r
  have hS_meas : MeasurableSet S := measurableSet_closedBall
  have hS_fin : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  have hS_pos : 0 < volume.real S := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨(Metric.isOpen_ball.measure_pos volume ⟨y₀, Metric.mem_ball_self hr⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall), measure_closedBall_lt_top⟩
  have hset_le : ∫ y in S, Real.exp (-M / T) ≤
      ∫ y in S, Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T) := by
    refine setIntegral_mono_on (integrableOn_const hS_fin) hIT_int.integrableOn hS_meas ?_
    intro y hy
    refine Real.exp_le_exp.2 ?_
    have hMy := hball y hy
    exact div_le_div_of_nonneg_right (by linarith) hT.le
  have hconst_int : ∫ y in S, Real.exp (-M / T) = volume.real S * Real.exp (-M / T) := by
    simp [Measure.real]
  have htot_ge : volume.real S * Real.exp (-M / T) ≤
      ∫ y : EuclideanSpace ℝ (Fin d), Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T) := by
    calc volume.real S * Real.exp (-M / T)
        = ∫ y in S, Real.exp (-M / T) := hconst_int.symm
      _ ≤ ∫ y in S, Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T) := hset_le
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin d), Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T) :=
          setIntegral_le_integral hIT_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hlog_ge : Real.log (volume.real S) + (-M / T) ≤
      Real.log (∫ y : EuclideanSpace ℝ (Fin d), Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) := by
    calc Real.log (volume.real S) + (-M / T)
        = Real.log (volume.real S * Real.exp (-M / T)) := by
          rw [Real.log_mul hS_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ Real.log (∫ y, Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) :=
          Real.log_le_log (by positivity) htot_ge
  rw [diffusionPotential_def]
  have hmul : -T * Real.log (∫ y, Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) ≤
      -T * (Real.log (volume.real S) + (-M / T)) :=
    mul_le_mul_of_nonpos_left hlog_ge (by linarith)
  have halg : -T * (Real.log (volume.real S) + (-M / T)) =
      M - T * Real.log (volume.real S) := by
    field_simp
    ring
  linarith

/-- **Zero-Temperature Limit Lemma (`\label{sec:relation_to_diffusion}`, pointwise convergence)**:
For any continuous bounded-below potential $G : \mathbb{R}^d \to \mathbb{R}$, $t > 0$, and
$x \in \mathbb{R}^d$, the tempered diffusion potential converges to the Moreau envelope as
$T \to 0^+$: $G_T^t(x) \to M_G^t(x)$. -/
theorem diffusionPotential_tendsto_moreauPotential {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : Continuous G) (hbdd : BddBelow (Set.range G)) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun T : ℝ ↦ diffusionPotential G t T x) (𝓝[>] 0)
      (𝓝 (moreauPotential G t x)) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow (Set.range G) := ⟨m, hm⟩
  have hm' : ∀ y, m ≤ G y := fun y ↦ hm ⟨y, rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let I₁ : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t))
  have hlt : moreauPotential G t x < moreauPotential G t x + ε / 2 := by linarith
  rw [moreauPotential_eq_sInf hbdd' ht x] at hlt
  obtain ⟨_, ⟨y₀, rfl⟩, hy₀⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  rw [← moreauPotential_eq_sInf hbdd' ht x] at hy₀
  have hcont_obj : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ G y + ‖x - y‖ ^ 2 / (2 * t)) :=
    hcont.add (((continuous_const.sub continuous_id).norm.pow 2).div_const _)
  have hnhds := Metric.eventually_nhds_iff.1
    (hcont_obj.continuousAt.tendsto.eventually (eventually_lt_nhds (hy₀.trans (by linarith :
      moreauPotential G t x + ε / 2 < moreauPotential G t x + 3 * ε / 4))))
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := hnhds
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hball_le : ∀ y ∈ Metric.closedBall y₀ r,
      G y + ‖x - y‖ ^ 2 / (2 * t) ≤ moreauPotential G t x + 3 * ε / 4 := by
    intro y hy
    rw [Metric.mem_closedBall] at hy
    exact (hr₀_ball (hy.trans_lt (half_lt_self hr₀_pos))).le
  let c₁ : ℝ := |moreauPotential G t x + Real.log I₁| + 1
  let c₂ : ℝ := |Real.log (volume.real (Metric.closedBall y₀ r))| + 1
  let δ : ℝ := min (1 / 2) (min (ε / (2 * c₁)) (ε / (8 * c₂)))
  have hδ_pos : 0 < δ := by positivity
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun T hT_dist hT_pos ↦ ?_⟩
  rw [mem_Ioi] at hT_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hT_pos] at hT_dist
  have hT_lt1 : T < 1 := by linarith [min_le_left (1 / 2 : ℝ) (min (ε / (2 * c₁)) (ε / (8 * c₂)))]
  have hT_c₁ : T * c₁ ≤ ε / 2 := by
    have hle : T ≤ ε / (2 * c₁) :=
      hT_dist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have := (le_div_iff₀ (by positivity : 0 < 2 * c₁)).1 hle
    linarith
  have hT_c₂ : T * c₂ ≤ ε / 8 := by
    have hle : T ≤ ε / (8 * c₂) :=
      hT_dist.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have := (le_div_iff₀ (by positivity : 0 < 8 * c₂)).1 hle
    linarith
  have hlow := diffusionPotential_ge_moreau_sub hcont hbdd' ht hT_pos hT_lt1 x
  have hhigh := diffusionPotential_le_of_ball_bound hcont hm' ht hT_pos x y₀ hr_pos hball_le
  have hb1 : T * (moreauPotential G t x + Real.log I₁) ≤ T * c₁ := by
    refine mul_le_mul_of_nonneg_left ?_ hT_pos.le
    linarith [le_abs_self (moreauPotential G t x + Real.log I₁)]
  have hb2 : -T * Real.log (volume.real (Metric.closedBall y₀ r)) ≤ T * c₂ := by
    have : -Real.log (volume.real (Metric.closedBall y₀ r)) ≤ c₂ := by
      linarith [neg_le_abs (Real.log (volume.real (Metric.closedBall y₀ r)))]
    nlinarith
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith, by linarith⟩

/-- **Zero-Temperature Limit Lemma (`\label{sec:relation_to_diffusion}`, uniform convergence on
compact sets)**: For any continuous bounded-below potential $G : \mathbb{R}^d \to \mathbb{R}$
(in particular whenever $\nabla G$ is locally Lipschitz continuous) and $t > 0$, $G_T^t \to M_G^t$
uniformly on every compact set $K \subset \mathbb{R}^d$ as $T \to 0^+$. -/
theorem diffusionPotential_tendstoUniformlyOn_moreauPotential
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : Continuous G) (hbdd : BddBelow (Set.range G))
    {t : ℝ} (ht : 0 < t) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun T x ↦ diffusionPotential G t T x) (moreauPotential G t)
      (𝓝[>] 0) K := by
  obtain ⟨m, hm⟩ := hbdd
  classical
  have hbdd' : BddBelow (Set.range G) := ⟨m, hm⟩
  have hm' : ∀ y, m ≤ G y := fun y ↦ hm ⟨y, rfl⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp
  have hM_cont : Continuous (moreauPotential G t) := moreauPotential_continuous_of_bddBelow hbdd' ht
  obtain ⟨xMax, _, hxMax⟩ := hK.exists_isMaxOn hK_ne hM_cont.continuousOn
  obtain ⟨xMin, _, hxMin⟩ := hK.exists_isMinOn hK_ne hM_cont.continuousOn
  obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R_K 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hG1_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨zMax, _, hzMax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn hG1_ne
      hcont.continuousOn
  let M_ball : ℝ := G zMax + (R + 1) ^ 2 / (2 * t)
  have hI₁_low : ∀ x ∈ K,
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * Real.exp (-M_ball) ≤
        ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t)) := by
    intro x hx
    have hx_norm : ‖x‖ ≤ R := by
      have : dist x 0 ≤ R_K := hRK hx
      rw [dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hIT_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t))) volume := by
      simpa using gaussian_kernel_integrable hcont hm' ht zero_lt_one x
    have hset : ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, Real.exp (-M_ball) ≤
        ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t)) := by
      refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
        hIT_int.integrableOn measurableSet_closedBall fun y hy ↦ Real.exp_le_exp.2 ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hGy : G y ≤ G zMax := hzMax (by simpa [dist_zero_right] using hy)
      have hxy : ‖x - y‖ ≤ R + 1 := by
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ R + 1 := by linarith
      have hsq : ‖x - y‖ ^ 2 / (2 * t) ≤ (R + 1) ^ 2 / (2 * t) := by
        have : ‖x - y‖ ^ 2 ≤ (R + 1) ^ 2 := by nlinarith [norm_nonneg (x - y)]
        gcongr
      dsimp [M_ball]
      linarith
    have hconst : ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, Real.exp (-M_ball) =
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * Real.exp (-M_ball) := by
      simp [Measure.real]
    calc volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * Real.exp (-M_ball)
        = ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, Real.exp (-M_ball) :=
          hconst.symm
      _ ≤ ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
            Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t)) := hset
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t)) :=
          setIntegral_le_integral hIT_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hI₁_low_pos :
      0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        Real.exp (-M_ball) := by
    have hvol_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨(Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall), measure_closedBall_lt_top⟩
    positivity
  let I₁_hi : ℝ := ∫ y : EuclideanSpace ℝ (Fin d),
    Real.exp (-m) * Real.exp (-(1 / (2 * t)) * ‖y‖ ^ 2)
  have hI₁_hi_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-m) * Real.exp (-(1 / (2 * t)) * ‖y‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq_euc (by positivity)).const_mul _
  have hI₁_high : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t))) ≤ I₁_hi := by
    intro x
    have hIT_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t))) volume := by
      simpa using gaussian_kernel_integrable hcont hm' ht zero_lt_one x
    have hshift_eq : I₁_hi = ∫ y : EuclideanSpace ℝ (Fin d),
        Real.exp (-m) * Real.exp (-(1 / (2 * t)) * ‖y - x‖ ^ 2) :=
      (integral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-m) * Real.exp (-(1 / (2 * t)) * ‖y‖ ^ 2)) x).symm
    rw [hshift_eq]
    refine integral_mono hIT_int (hI₁_hi_int.comp_sub_right x) fun y ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hmy : m ≤ G y := hm' y
    have hnorm_symm : ‖x - y‖ ^ 2 = ‖y - x‖ ^ 2 := by rw [norm_sub_rev]
    rw [hnorm_symm]
    have halg : -G y - ‖y - x‖ ^ 2 / (2 * t) - (-m + -(1 / (2 * t)) * ‖y - x‖ ^ 2) =
        -(G y - m) := by
      ring
    linarith
  have hI₁_hi_pos : 0 < I₁_hi :=
    lt_of_lt_of_le hI₁_low_pos ((hI₁_low xMax ‹_›).trans (hI₁_high xMax))
  let C_low : ℝ := max (|moreauPotential G t xMax| + |Real.log I₁_hi| + 1)
    (|moreauPotential G t xMin| +
      |Real.log (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        Real.exp (-M_ball))| + 1)
  have hC_low_pos : 0 < C_low := by positivity
  have hcover : ∀ x ∈ K, ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ x ∈ U ∧
      ∃ cU : ℝ, 0 < cU ∧ ∀ z ∈ U, ∀ T : ℝ, 0 < T →
        diffusionPotential G t T z - moreauPotential G t z ≤ 3 * ε / 4 + T * cU := by
    intro x _
    have hlt : moreauPotential G t x < moreauPotential G t x + ε / 8 := by linarith
    rw [moreauPotential_eq_sInf hbdd' ht x] at hlt
    obtain ⟨_, ⟨y₀, rfl⟩, hy₀⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
    rw [← moreauPotential_eq_sInf hbdd' ht x] at hy₀
    have hcont_obj : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ G y + ‖x - y‖ ^ 2 / (2 * t)) :=
      hcont.add (((continuous_const.sub continuous_id).norm.pow 2).div_const _)
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.eventually_nhds_iff.1
      (hcont_obj.continuousAt.tendsto.eventually (eventually_lt_nhds (hy₀.trans (by linarith :
        moreauPotential G t x + ε / 8 < moreauPotential G t x + ε / 4))))
    let r : ℝ := r₀ / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    let B_rad : ℝ := ‖x - y₀‖ + r + 1
    have hBrad_pos : 0 < B_rad := by positivity
    let δ_quad : ℝ := min 1 (ε * t / (4 * B_rad + 4))
    have hδ_quad_pos : 0 < δ_quad := by positivity
    obtain ⟨δ_M, hδ_M_pos, hδ_M_ball⟩ := Metric.eventually_nhds_iff.1
      (hM_cont.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (moreauPotential G t x)
        (by positivity : 0 < ε / 4)))
    let δ : ℝ := min δ_quad δ_M
    have hδ_pos : 0 < δ := lt_min hδ_quad_pos hδ_M_pos
    let cU : ℝ := |Real.log (volume.real (Metric.closedBall y₀ r))| + 1
    refine ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, cU, by positivity, ?_⟩
    intro z hz T hT
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzx_le_quad : ‖z - x‖ ≤ δ_quad := hz.le.trans (min_le_left _ _)
    have hzx_lt_M : dist z x < δ_M := by
      rw [dist_eq_norm]
      exact hz.trans_le (min_le_right _ _)
    have hMz_diff : |moreauPotential G t z - moreauPotential G t x| < ε / 4 := by
      simpa [Real.dist_eq] using hδ_M_ball hzx_lt_M
    have hball_z : ∀ y ∈ Metric.closedBall y₀ r,
        G y + ‖z - y‖ ^ 2 / (2 * t) ≤ moreauPotential G t z + 3 * ε / 4 := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have hy_x : G y + ‖x - y‖ ^ 2 / (2 * t) ≤ moreauPotential G t x + ε / 4 :=
        (hr₀_ball (by rw [dist_eq_norm]; exact hy.trans_lt (half_lt_self hr₀_pos))).le
      have hxy_le : ‖x - y‖ ≤ B_rad := by
        calc ‖x - y‖ = ‖(x - y₀) - (y - y₀)‖ := by abel_nf
          _ ≤ ‖x - y₀‖ + ‖y - y₀‖ := norm_sub_le _ _
          _ ≤ ‖x - y₀‖ + r + 1 := by linarith
      have hzx_le1 : ‖z - x‖ ≤ 1 := hzx_le_quad.trans (min_le_left _ _)
      have hzy_le : ‖z - y‖ ≤ B_rad + 1 := by
        calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by abel_nf
          _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
          _ ≤ 1 + B_rad := by linarith
          _ = B_rad + 1 := by ring
      have hsq_diff : ‖z - y‖ ^ 2 / (2 * t) - ‖x - y‖ ^ 2 / (2 * t) ≤ ε / 4 := by
        rw [← sub_div, div_le_iff₀ (by positivity)]
        have hsub_n : ‖z - y‖ - ‖x - y‖ ≤ ‖z - x‖ := by
          have := norm_sub_norm_le (z - y) (x - y)
          simpa [sub_sub_sub_cancel_right] using this
        have hsum_n : ‖z - y‖ + ‖x - y‖ ≤ 2 * B_rad + 2 := by linarith
        have hzx_mul : ‖z - x‖ * (4 * B_rad + 4) ≤ ε * t := by
          have := hzx_le_quad.trans (min_le_right _ _)
          exact (le_div_iff₀ (by positivity)).1 this
        have hnonneg1 : 0 ≤ ‖z - y‖ + ‖x - y‖ := by positivity
        have hnonneg2 : 0 ≤ ‖z - x‖ := norm_nonneg _
        nlinarith
      have hMz_low : -(ε / 4) < moreauPotential G t z - moreauPotential G t x :=
        (abs_lt.1 hMz_diff).1
      linarith
    have hhigh := diffusionPotential_le_of_ball_bound hcont hm' ht hT z y₀ hr_pos hball_z
    have hcU_bound : -T * Real.log (volume.real (Metric.closedBall y₀ r)) ≤ T * cU := by
      have : -Real.log (volume.real (Metric.closedBall y₀ r)) ≤ cU := by
        linarith [neg_le_abs (Real.log (volume.real (Metric.closedBall y₀ r)))]
      nlinarith
    linarith
  choose U hU_open hxU cU hcU_pos hcU_bound using hcover
  let U' : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun x ↦ if hx : x ∈ K then U x hx else ∅
  have hU'_open : ∀ x : EuclideanSpace ℝ (Fin d), IsOpen (U' x) := by
    intro x
    by_cases hx : x ∈ K
    · simpa [U', hx] using hU_open x hx
    · simp [U', hx]
  have hU'_cov : K ⊆ ⋃ x : EuclideanSpace ℝ (Fin d), U' x := by
    intro x hx
    refine Set.mem_iUnion.2 ⟨x, ?_⟩
    simpa [U', hx] using hxU x hx
  obtain ⟨s_fin, hs_cov⟩ := hK.elim_finite_subcover U' hU'_open hU'_cov
  let cU' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if hx : x ∈ K then cU x hx else 0
  have hs_ne : s_fin.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have := hs_cov hx₀
    simp [hemp] at this
  let C_high : ℝ := s_fin.sup' hs_ne cU' + 1
  have hC_high_pos : 0 < C_high := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    obtain ⟨x₁, hx₁_mem, hx₁_in⟩ := Set.mem_iUnion₂.1 (hs_cov hx₀)
    have hx₁_K : x₁ ∈ K := by
      by_contra hnot
      simp [U', hnot] at hx₁_in
    have h1 : 0 ≤ cU' x₁ := by
      simpa [cU', hx₁_K] using (hcU_pos x₁ hx₁_K).le
    have h2 : cU' x₁ ≤ s_fin.sup' hs_ne cU' := Finset.le_sup' cU' hx₁_mem
    linarith
  let δ_T : ℝ := min (1 / 2) (min (ε / (2 * C_low)) (ε / (8 * C_high)))
  have hδ_T_pos : 0 < δ_T := by positivity
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ_T, hδ_T_pos, fun T hT_dist hT_pos x hx ↦ ?_⟩
  rw [mem_Ioi] at hT_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hT_pos] at hT_dist
  have hT_lt1 : T < 1 := by
    linarith [min_le_left (1 / 2 : ℝ) (min (ε / (2 * C_low)) (ε / (8 * C_high)))]
  have hT_Clow : T * C_low ≤ ε / 2 := by
    have hle : T ≤ ε / (2 * C_low) :=
      hT_dist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have := (le_div_iff₀ (by positivity : 0 < 2 * C_low)).1 hle
    linarith
  have hT_Chigh : T * C_high ≤ ε / 8 := by
    have hle : T ≤ ε / (8 * C_high) :=
      hT_dist.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have := (le_div_iff₀ (by positivity : 0 < 8 * C_high)).1 hle
    linarith
  have hlow := diffusionPotential_ge_moreau_sub hcont hbdd' ht hT_pos hT_lt1 x
  let I₁ : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-G y - ‖x - y‖ ^ 2 / (2 * t))
  have hI₁_pos_x : 0 < I₁ := lt_of_lt_of_le hI₁_low_pos (hI₁_low x hx)
  have hlog_ub : Real.log I₁ ≤ Real.log I₁_hi := Real.log_le_log hI₁_pos_x (hI₁_high x)
  have hM_ub : moreauPotential G t x ≤ moreauPotential G t xMax := hxMax hx
  have hsum_le_Clow : moreauPotential G t x + Real.log I₁ ≤ C_low := by
    have h1 : moreauPotential G t xMax ≤ |moreauPotential G t xMax| := le_abs_self _
    have h2 : Real.log I₁_hi ≤ |Real.log I₁_hi| := le_abs_self _
    have h3 : |moreauPotential G t xMax| + |Real.log I₁_hi| + 1 ≤ C_low := le_max_left _ _
    linarith
  have hlow_final : moreauPotential G t x - ε < diffusionPotential G t T x := by
    have h1 : T * (moreauPotential G t x + Real.log I₁) ≤ T * C_low :=
      mul_le_mul_of_nonneg_left hsum_le_Clow hT_pos.le
    linarith
  obtain ⟨x₁, hx₁_mem, hx_in_U'⟩ := Set.mem_iUnion₂.1 (hs_cov hx)
  have hx₁_K : x₁ ∈ K := by
    by_contra hnot
    simp [U', hnot] at hx_in_U'
  have hx_in_U : x ∈ U x₁ hx₁_K := by simpa [U', hx₁_K] using hx_in_U'
  have hhigh_x₁ := hcU_bound x₁ hx₁_K x hx_in_U T hT_pos
  have hcU_le : cU x₁ hx₁_K ≤ C_high := by
    have h1 : cU x₁ hx₁_K = cU' x₁ := by simp [cU', hx₁_K]
    rw [h1]
    exact (Finset.le_sup' cU' hx₁_mem).trans (by linarith)
  have hhigh_final : diffusionPotential G t T x < moreauPotential G t x + ε := by
    have : T * cU x₁ hx₁_K ≤ T * C_high := mul_le_mul_of_nonneg_left hcU_le hT_pos.le
    linarith
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith, by linarith⟩

end ZeroTempLimit

end Papers.arxiv_2502_01358
