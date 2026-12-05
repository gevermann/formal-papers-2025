/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23273.ConsistencySteps

import Mathlib.Analysis.MeanInequalities

/-!
# Statistical Consistency for Robust Sparse Phase Retrieval

This module formalizes Step 4, Theorem 3.2 (`\label{consistency}`), and Remarks 1–3 in
Section 3 (`\label{Statistical}`) of `IP2025.tex`:

1. **Step 4 & Theorem 3.2 (`\label{consistency}`, lines 571–591, 735–743)**: finite-sample
   recovery bound
   $\min\{\|\hat{\mathbf{x}} - \mathbf{x}^\diamond\|, \|\hat{\mathbf{x}} + \mathbf{x}^\diamond\|\}
   \le (2 + 4\alpha / (\underline{C}_2 \|\mathbf{x}^\diamond\|)) r_n$ on $E_1 \cap E_2$, and the
   asymptotic $O_{\mathbb{P}}(r_n)$ consistency theorem (repaired with uniform signal-norm lower
   bound $c_0 \le \|\mathbf{x}^\diamond_n\|$; see `ConsistencyWitnesses.lean` for the joint
   witness and Erratum #8 counterexample).
2. **Remarks 1–3 (`\label{explanation-con}`, `\label{explanation-con-lambda}`,
   `\label{explanation-con-rate}`, lines 747–781)**: noiseless inlier moment sandwich,
   polynomial-logarithmic parameter scaling
   $\lambda = (p \log n / n)^\varrho / \sqrt{\|\mathbf{x}^\diamond\|_0}$ for
   $\varrho \in (1/3, 1/2)$, and simplified convergence rates under coordinate magnitude bounds.

## Main declarations

* `Papers.«arxiv-2505.23273».min_norm_sub_add_le_of_isGlobalMin`
* `Papers.«arxiv-2505.23273».tendsto_measureReal_min_norm_gt_mul_rate_zero`
* `Papers.«arxiv-2505.23273».noiseless_inlier_moment_sandwich`
* `Papers.«arxiv-2505.23273».eventually_lambda_scaling_satisfies_cond`
* `Papers.«arxiv-2505.23273».convergenceRate_le_of_coord_bounds`
* `Papers.«arxiv-2505.23273».le_convergenceRate_of_coord_bounds`
* `Papers.«arxiv-2505.23273».convergenceRate_eq_statThreshold`

## Source correspondence

Anchored to `IP2025.tex` (Section 3, lines 571–591 and 735–785):

* `\label{consistency}` (lines 571–591, 735–743): `min_norm_sub_add_le_of_isGlobalMin`,
  `tendsto_measureReal_min_norm_gt_mul_rate_zero`.
* `\label{explanation-con}` (lines 747–764): `noiseless_inlier_moment_sandwich`.
* `\label{explanation-con-lambda}` (lines 768–774): `eventually_lambda_scaling_satisfies_cond`.
* `\label{explanation-con-rate}` (lines 779–781): `convergenceRate_le_of_coord_bounds`,
  `le_convergenceRate_of_coord_bounds`, `convergenceRate_eq_statThreshold`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2505_23273

section FourStepProof

/-- **Step 4 & Finite-Sample Recovery Bound (`Theorem 3.2`)**: for any global minimizer `xhat`
of `huberPRObjective α lam a b`, whenever `E₁` and `E₂` hold and `2 ≤ n`,
`min ‖xhat - x₀‖ ‖xhat + x₀‖ ≤ (2 + 4 * α / (C₂ * ‖x₀‖)) * convergenceRate n p lam C₂ x₀`. -/
theorem min_norm_sub_add_le_of_isGlobalMin {n p : ℕ} (hn : 2 ≤ n)
    {α lam C₁ C₂ ρ₀ meanAbsEps : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1)
    (hstab : IsStableDesign a C₁) (hC₁ : 1 / 2 < C₁)
    (hρ₀_pos : 0 < ρ₀) (hρ₀_lt : ρ₀ < 1 - 1 / (2 * C₁))
    (hα_cond : 6 * meanAbsEps ≤ α * (2 * (1 - ρ₀) * C₁ - 1))
    (ht_cond : statThreshold n p ≤ (1 / 18) * α * (2 * (1 - ρ₀) * C₁ - 1))
    (ht43 : α * statThreshold n p ^ ((4 : ℝ) / 3) ≤
      (1 / 5) * C₂ * statThreshold n p ^ ((2 : ℝ) / 3))
    (ht13 : (1 / (n : ℝ)) * statThreshold n p ^ ((1 : ℝ) / 3) * α ≤
      (1 / 20) * C₂ * statThreshold n p ^ ((2 : ℝ) / 3))
    {ε : Fin n → ℝ}
    (hC₂ : IsInlierMomentLowerBound a (inlierIndices α ρ₀ ε) C₂)
    (hE1 : (1 / (n : ℝ)) * ∑ i : Fin n, |ε i| ≤ meanAbsEps + statThreshold n p)
    (hE2 : supSphereScoreBilinear α a ε ≤ statThreshold n p * α + α / (n : ℝ))
    {x₀ xhat : EuclideanSpace ℝ (Fin p)} (hx₀ : x₀ ≠ 0)
    (hmin : 2 * statThreshold n p ^ ((1 : ℝ) / 6) ≤ minNonzeroMag x₀)
    (hlam_up : lam * (Real.sqrt (l0Norm x₀) + halfNormPow x₀) ≤
      (1 / 4) * C₂ * statThreshold n p ^ ((2 : ℝ) / 3))
    (hlam_low : (Real.sqrt 2 / 2) * C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2 *
      statThreshold n p ≤ lam * Real.sqrt (l0Norm x₀))
    (hlam_step1 : lam * halfNormPow x₀ ≤ (1 / 20) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1))
    (hglobal : ∀ x : EuclideanSpace ℝ (Fin p),
      huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) xhat ≤
        huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x) :
    min ‖xhat - x₀‖ ‖xhat + x₀‖ ≤
      (2 + 4 * α / (C₂ * ‖x₀‖)) * convergenceRate n p lam C₂ x₀ := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hC₂_pos : 0 < C₂ := hC₂.1
  have hnorm_x₀_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  have hρ₀_le : ρ₀ ≤ 1 := by
    have : 0 < 1 / (2 * C₁) := by positivity
    linarith
  have hlam_step2 : lam * halfNormPow x₀ ≤ (1 / 4) * C₂ * statThreshold n p ^ ((2 : ℝ) / 3) := by
    have : 0 ≤ lam * Real.sqrt (l0Norm x₀) := mul_nonneg hlam.le (Real.sqrt_nonneg _)
    linarith
  have hnot_gt : ¬ (huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) x₀ <
      huberPRObjective α lam a (fun i ↦ prMeasurement (a i) x₀ (ε i)) xhat) :=
    not_lt_of_ge (hglobal x₀)
  have hlt_alpha : ‖xhat - x₀‖ * ‖xhat + x₀‖ < (1 - ρ₀) * α := by
    by_contra hge
    exact hnot_gt (huberPRObjective_gt_of_step1 hn1 hα hlam.le hstab hC₁ hρ₀_pos hρ₀_lt
      hα_cond ht_cond hlam_step1 hE1 (not_lt.1 hge))
  have hle_t13 : ‖xhat - x₀‖ * ‖xhat + x₀‖ ≤ statThreshold n p ^ ((1 : ℝ) / 3) := by
    by_contra hgt
    exact hnot_gt (huberPRObjective_gt_of_step2 hn1 hα hlam.le hρ₀_le ha hC₂ hE2
      ht43 ht13 hlam_step2 (not_le.1 hgt) hlt_alpha)
  have hlt_raw : min ‖xhat - x₀‖ ‖xhat + x₀‖ <
      2 * statThreshold n p * α / (C₂ * ‖x₀‖) +
        2 * α / (C₂ * ‖x₀‖ * (n : ℝ)) + 2 * convergenceRate n p lam C₂ x₀ := by
    by_contra hge
    exact hnot_gt (huberPRObjective_gt_of_step3 hn1 hα hlam hρ₀_le ha hC₂ hE2 hx₀ hmin
      hle_t13 hlt_alpha.le (not_lt.1 hge))
  have ht_le_r : statThreshold n p ≤ convergenceRate n p lam C₂ x₀ :=
    statThreshold_le_convergenceRate hC₂_pos hx₀ hlam_low
  have h2_le_nr : 2 ≤ (n : ℝ) * convergenceRate n p lam C₂ x₀ := by
    calc (2 : ℝ) ≤ (n : ℝ) * statThreshold n p := two_le_mul_statThreshold hn p
      _ ≤ (n : ℝ) * convergenceRate n p lam C₂ x₀ :=
          mul_le_mul_of_nonneg_left ht_le_r hn_pos.le
  have hinv_le_r : 1 / (n : ℝ) ≤ convergenceRate n p lam C₂ x₀ := by
    rw [div_le_iff₀ hn_pos]
    linarith
  have hden_pos : 0 < C₂ * ‖x₀‖ := mul_pos hC₂_pos hnorm_x₀_pos
  have hbound :
      2 * statThreshold n p * α / (C₂ * ‖x₀‖) +
        2 * α / (C₂ * ‖x₀‖ * (n : ℝ)) + 2 * convergenceRate n p lam C₂ x₀ ≤
      (2 + 4 * α / (C₂ * ‖x₀‖)) * convergenceRate n p lam C₂ x₀ := by
    have h1 : 2 * statThreshold n p * α / (C₂ * ‖x₀‖) ≤
        (2 * α / (C₂ * ‖x₀‖)) * convergenceRate n p lam C₂ x₀ := by
      have : 2 * statThreshold n p * α ≤ (2 * α) * convergenceRate n p lam C₂ x₀ := by
        nlinarith
      calc 2 * statThreshold n p * α / (C₂ * ‖x₀‖)
          ≤ (2 * α) * convergenceRate n p lam C₂ x₀ / (C₂ * ‖x₀‖) :=
            div_le_div_of_nonneg_right this hden_pos.le
        _ = (2 * α / (C₂ * ‖x₀‖)) * convergenceRate n p lam C₂ x₀ := by ring
    have h2 : 2 * α / (C₂ * ‖x₀‖ * (n : ℝ)) ≤
        (2 * α / (C₂ * ‖x₀‖)) * convergenceRate n p lam C₂ x₀ := by
      calc 2 * α / (C₂ * ‖x₀‖ * (n : ℝ))
          = (2 * α / (C₂ * ‖x₀‖)) * (1 / (n : ℝ)) := by ring
        _ ≤ (2 * α / (C₂ * ‖x₀‖)) * convergenceRate n p lam C₂ x₀ :=
            mul_le_mul_of_nonneg_left hinv_le_r (by positivity)
    calc 2 * statThreshold n p * α / (C₂ * ‖x₀‖) +
          2 * α / (C₂ * ‖x₀‖ * (n : ℝ)) + 2 * convergenceRate n p lam C₂ x₀
        ≤ (2 * α / (C₂ * ‖x₀‖)) * convergenceRate n p lam C₂ x₀ +
            (2 * α / (C₂ * ‖x₀‖)) * convergenceRate n p lam C₂ x₀ +
            2 * convergenceRate n p lam C₂ x₀ := by linarith
      _ = (2 + 4 * α / (C₂ * ‖x₀‖)) * convergenceRate n p lam C₂ x₀ := by ring
  linarith

/-- **Theorem 3.2 (Consistency, `\label{consistency}`, repaired per Erratum #8)**: under i.i.d.
symmetric sub-exponential noise, unit-norm stable designs with inlier moment lower bound
`\label{cond-ai-c2}`, $p_n \log n / n \to 0$, uniform signal-norm lower bound
$c_0 \le \|\mathbf{x}^\diamond_n\|$ (see `not_consistency_without_norm_lower_bound`), minimum
nonzero signal magnitude bound `\label{cond-true-min}`, and regularization scaling
`\label{cond-lambda-consistency}`, any global minimizer $\hat{\mathbf{x}}$ satisfies
$\min\{\|\hat{\mathbf{x}} - \mathbf{x}^\diamond\|, \|\hat{\mathbf{x}} + \mathbf{x}^\diamond\|\}
= O_{\mathbb{P}}(r_n)$. -/
theorem tendsto_measureReal_min_norm_gt_mul_rate_zero
    {p : ℕ → ℕ} (hp_pos : ∀ᶠ n in atTop, 1 ≤ p n)
    (hp_rate : Tendsto (fun n : ℕ ↦ (p n : ℝ) * Real.log n / (n : ℝ)) atTop (𝓝 0))
    {α C₁ C₂ ρ₀ c₀ K : ℝ} (hα : 0 < α) (hC₁ : 1 / 2 < C₁)
    (hρ₀_pos : 0 < ρ₀) (hρ₀_lt : ρ₀ < 1 - 1 / (2 * C₁)) (hc₀ : 0 < c₀)
    {a : ∀ n, Fin n → EuclideanSpace ℝ (Fin (p n))} (ha : ∀ n i, ‖a n i‖ = 1)
    (hstab : ∀ᶠ n in atTop, IsStableDesign (a n) C₁)
    {Ω : ℕ → Type*} {instM : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : ∀ n, Fin n → Ω n → ℝ}
    (h_indep : ∀ n, iIndepFun (ε n) (P n))
    (h_meas : ∀ n i, Measurable (ε n i))
    (h_ident : ∀ n (hn : 0 < n) i, IdentDistrib (ε n i) (ε n ⟨0, hn⟩) (P n) (P n))
    (h_symm : ∀ n i, IdentDistrib (ε n i) (-ε n i) (P n) (P n))
    (h_subexp : ∀ n (hn : 0 < n),
      TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ |ε n ⟨0, hn⟩ ω|) K (P n))
    (hα_cond : ∀ᶠ n in atTop, ∀ (hn : 0 < n),
      6 * (P n)[fun ω' ↦ |ε n ⟨0, hn⟩ ω'|] ≤ α * (2 * (1 - ρ₀) * C₁ - 1))
    (hC₂_ev : ∀ᶠ n in atTop, ∀ ω,
      IsInlierMomentLowerBound (a n) (inlierIndices α ρ₀ (fun i ↦ ε n i ω)) C₂)
    {lam : ℕ → ℝ} (hlam_pos : ∀ᶠ n in atTop, 0 < lam n)
    {x₀ : ∀ n, EuclideanSpace ℝ (Fin (p n))}
    (hx₀_norm : ∀ᶠ n in atTop, c₀ ≤ ‖x₀ n‖)
    (hx₀_min : ∀ᶠ n in atTop,
      2 * statThreshold n (p n) ^ ((1 : ℝ) / 6) ≤ minNonzeroMag (x₀ n))
    (hlam_up : ∀ᶠ n in atTop,
      lam n * (Real.sqrt (l0Norm (x₀ n)) + halfNormPow (x₀ n)) ≤
        (1 / 4) * C₂ * statThreshold n (p n) ^ ((2 : ℝ) / 3))
    (hlam_low : ∀ᶠ n in atTop,
      (Real.sqrt 2 / 2) * C₂ * Real.sqrt (minNonzeroMag (x₀ n)) * ‖x₀ n‖ ^ 2 *
        statThreshold n (p n) ≤ lam n * Real.sqrt (l0Norm (x₀ n)))
    {xhat : ∀ n, Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hglobal : ∀ n ω (x : EuclideanSpace ℝ (Fin (p n))),
      huberPRObjective α (lam n) (a n)
          (fun i ↦ prMeasurement (a n i) (x₀ n) (ε n i ω)) (xhat n ω) ≤
        huberPRObjective α (lam n) (a n)
          (fun i ↦ prMeasurement (a n i) (x₀ n) (ε n i ω)) x) :
    ∃ M : ℝ, 0 < M ∧
      Tendsto (fun n : ℕ ↦
        (P n).real {ω | M * convergenceRate n (p n) (lam n) C₂ (x₀ n) <
          min ‖xhat n ω - x₀ n‖ ‖xhat n ω + x₀ n‖}) atTop (𝓝 0) := by
  have hC₂_pos : 0 < C₂ := by
    obtain ⟨n₀, hn₀⟩ := hC₂_ev.exists
    have hne : Nonempty (Ω n₀) := by
      by_contra hemp
      have : IsEmpty (Ω n₀) := not_nonempty_iff.1 hemp
      have h0 : (P n₀) Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty]
      simp at h0
    obtain ⟨m⟩ := hne
    exact (hn₀ m).1
  refine ⟨2 + 4 * α / (C₂ * c₀), by positivity, ?_⟩
  have ht_zero : Tendsto (fun n : ℕ ↦ statThreshold n (p n)) atTop (𝓝 0) :=
    tendsto_statThreshold_zero hp_pos hp_rate
  have hgap_pos : 0 < 2 * (1 - ρ₀) * C₁ - 1 := by
    have h1 : 1 / (2 * C₁) < 1 - ρ₀ := by linarith
    have h2 := (div_lt_iff₀ (by linarith : 0 < 2 * C₁)).1 h1
    linarith
  have h_t_step1 : ∀ᶠ n in atTop,
      statThreshold n (p n) ≤ (1 / 18) * α * (2 * (1 - ρ₀) * C₁ - 1) :=
    ht_zero.eventually (eventually_le_nhds (by positivity))
  have ht23_zero : Tendsto (fun n : ℕ ↦ statThreshold n (p n) ^ ((2 : ℝ) / 3)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ ((2 : ℝ) / 3)) 0 :=
      Real.continuous_rpow_const (by norm_num) |>.continuousAt
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)] using
      hcont.tendsto.comp ht_zero
  have h_t43 : ∀ᶠ n in atTop,
      α * statThreshold n (p n) ^ ((4 : ℝ) / 3) ≤
        (1 / 5) * C₂ * statThreshold n (p n) ^ ((2 : ℝ) / 3) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      ht23_zero.eventually (eventually_le_nhds (show (0 : ℝ) < C₂ / (5 * α) by positivity))] with
      n hn ht_small
    have ht_pos : 0 < statThreshold n (p n) := statThreshold_pos hn
    have h43 : statThreshold n (p n) ^ ((4 : ℝ) / 3) =
        statThreshold n (p n) ^ ((2 : ℝ) / 3) * statThreshold n (p n) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add ht_pos]
      congr 1; norm_num
    rw [h43]
    have hpos23 : 0 ≤ statThreshold n (p n) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg ht_pos.le _
    calc α * (statThreshold n (p n) ^ ((2 : ℝ) / 3) * statThreshold n (p n) ^ ((2 : ℝ) / 3))
        = (α * statThreshold n (p n) ^ ((2 : ℝ) / 3)) * statThreshold n (p n) ^ ((2 : ℝ) / 3) := by
          ring
      _ ≤ (α * (C₂ / (5 * α))) * statThreshold n (p n) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_small hα.le) hpos23
      _ = (1 / 5) * C₂ * statThreshold n (p n) ^ ((2 : ℝ) / 3) := by
          field_simp [hα.ne']
  have h_t13 : ∀ᶠ n : ℕ in atTop,
      (1 / (n : ℝ)) * statThreshold n (p n) ^ ((1 : ℝ) / 3) * α ≤
        (1 / 20) * C₂ * statThreshold n (p n) ^ ((2 : ℝ) / 3) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      ht23_zero.eventually (eventually_le_nhds (show (0 : ℝ) < C₂ / (20 * α) by positivity))] with
      n hn ht_small
    have ht_pos : 0 < statThreshold n (p n) := statThreshold_pos hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hinv_le : 1 / (n : ℝ) ≤ statThreshold n (p n) := by
      rw [div_le_iff₀ hn_pos]; linarith [one_le_mul_statThreshold hn (p n)]
    have ht13_nn : 0 ≤ statThreshold n (p n) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ht_pos.le _
    have hpos23 : 0 ≤ statThreshold n (p n) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg ht_pos.le _
    have h43 : statThreshold n (p n) * statThreshold n (p n) ^ ((1 : ℝ) / 3) =
        statThreshold n (p n) ^ ((2 : ℝ) / 3) * statThreshold n (p n) ^ ((2 : ℝ) / 3) := by
      nth_rw 1 [← Real.rpow_one (statThreshold n (p n))]
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
      congr 1; norm_num
    calc (1 / (n : ℝ)) * statThreshold n (p n) ^ ((1 : ℝ) / 3) * α
        ≤ statThreshold n (p n) * statThreshold n (p n) ^ ((1 : ℝ) / 3) * α := by gcongr
      _ = (α * statThreshold n (p n) ^ ((2 : ℝ) / 3)) * statThreshold n (p n) ^ ((2 : ℝ) / 3) := by
          rw [h43]; ring
      _ ≤ (α * (C₂ / (20 * α))) * statThreshold n (p n) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_small hα.le) hpos23
      _ = (1 / 20) * C₂ * statThreshold n (p n) ^ ((2 : ℝ) / 3) := by
          field_simp [hα.ne']
  have h_lam_step1 : ∀ᶠ n in atTop,
      lam n * halfNormPow (x₀ n) ≤ (1 / 20) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1) := by
    have hbound_pos : 0 < (1 / 20) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1) := by positivity
    filter_upwards [hlam_pos, hlam_up,
      ht23_zero.eventually (eventually_le_nhds
        (show (0 : ℝ) < (4 / C₂) * ((1 / 20) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1)) by
          positivity))] with
      n hlamn hup ht_small
    have h1 : lam n * halfNormPow (x₀ n) ≤
        lam n * (Real.sqrt (l0Norm (x₀ n)) + halfNormPow (x₀ n)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hlamn.le
    calc lam n * halfNormPow (x₀ n)
        ≤ (1 / 4) * C₂ * statThreshold n (p n) ^ ((2 : ℝ) / 3) := h1.trans hup
      _ ≤ (1 / 4) * C₂ * ((4 / C₂) * ((1 / 20) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1))) :=
          mul_le_mul_of_nonneg_left ht_small (by positivity)
      _ = (1 / 20) * α ^ 2 * (2 * (1 - ρ₀) * C₁ - 1) := by
          field_simp [hC₂_pos.ne']
  have h_bad_zero : Tendsto (fun n : ℕ ↦
      Real.exp (-(n : ℝ) * statThreshold n (p n) ^ 2 /
        (4 * (K ^ 2 + K * statThreshold n (p n)))) + 2 / (1 + 2 * (n : ℝ)))
      atTop (𝓝 0) := by
    have hK : 0 < K := (h_subexp 1 zero_lt_one).parameter_pos
    have h_net : Tendsto (fun n : ℕ ↦ 2 / (1 + 2 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop 1
          (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two))
    have h_den : Tendsto (fun n : ℕ ↦ 4 * (K ^ 2 + K * statThreshold n (p n)))
        atTop (𝓝 (4 * K ^ 2)) := by
      have h1 : Tendsto (fun n : ℕ ↦ K ^ 2 + K * statThreshold n (p n))
          atTop (𝓝 (K ^ 2 + K * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul ht_zero)
      simpa using h1.const_mul 4
    have h_num : Tendsto (fun n : ℕ ↦ (n : ℝ) * statThreshold n (p n) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono' (f₁ := fun n : ℕ ↦ 6 * Real.log (1 + 2 * (n : ℝ))) atTop ?_ ?_
      · filter_upwards [eventually_ge_atTop 1, hp_pos] with n hn hp
        have hp_ge : (1 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hp
        have hlog : 0 ≤ Real.log (1 + 2 * (n : ℝ)) :=
          Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
        rw [mul_sq_statThreshold hn (p n)]
        nlinarith
      · have hlog : Tendsto (fun n : ℕ ↦ Real.log (1 + 2 * (n : ℝ))) atTop atTop :=
          Real.tendsto_log_atTop.comp
            (tendsto_atTop_add_const_left atTop 1
              (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two))
        exact hlog.const_mul_atTop (by norm_num)
    have h_ratio : Tendsto (fun n : ℕ ↦
        (n : ℝ) * statThreshold n (p n) ^ 2 / (4 * (K ^ 2 + K * statThreshold n (p n))))
        atTop atTop := by
      have h_inv : Tendsto (fun n : ℕ ↦ (4 * (K ^ 2 + K * statThreshold n (p n)))⁻¹)
          atTop (𝓝 ((4 * K ^ 2)⁻¹)) := h_den.inv₀ (by positivity)
      have h_mul := h_inv.pos_mul_atTop (by positivity) h_num
      simpa only [div_eq_inv_mul] using h_mul
    have h_exp : Tendsto (fun n : ℕ ↦
        Real.exp (-(n : ℝ) * statThreshold n (p n) ^ 2 /
          (4 * (K ^ 2 + K * statThreshold n (p n))))) atTop (𝓝 0) := by
      have h_neg : Tendsto (fun n : ℕ ↦
          -((n : ℝ) * statThreshold n (p n) ^ 2 /
            (4 * (K ^ 2 + K * statThreshold n (p n))))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp h_ratio
      have h_eq : (fun n : ℕ ↦
          Real.exp (-(n : ℝ) * statThreshold n (p n) ^ 2 /
            (4 * (K ^ 2 + K * statThreshold n (p n))))) =
          (fun n : ℕ ↦ Real.exp (-((n : ℝ) * statThreshold n (p n) ^ 2 /
            (4 * (K ^ 2 + K * statThreshold n (p n)))))) := by
        ext n; ring_nf
      rw [h_eq]
      exact Real.tendsto_exp_atBot.comp h_neg
    simpa using h_exp.add h_net
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_bad_zero ?_ ?_
  · filter_upwards with n
    exact measureReal_nonneg
  · filter_upwards [eventually_ge_atTop 2, hstab, hα_cond, hC₂_ev, hlam_pos,
      hx₀_norm, hx₀_min, hlam_up, hlam_low, h_t_step1, h_t43, h_t13, h_lam_step1] with
      n hn hstab_n hα_n hC₂_n hlam_n hx₀_norm_n hx₀_min_n hlam_up_n hlam_low_n
      ht1_n ht43_n ht13_n hlam1_n
    have hn1 : 1 ≤ n := by omega
    have hx₀_ne : x₀ n ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hc₀ hx₀_norm_n)
    have hsub_compl :
        {ω | (2 + 4 * α / (C₂ * c₀)) * convergenceRate n (p n) (lam n) C₂ (x₀ n) <
            min ‖xhat n ω - x₀ n‖ ‖xhat n ω + x₀ n‖} ⊆
          (eventE1 (P n) (p n) (ε n))ᶜ ∪ (eventE2 α (a n) (ε n))ᶜ := by
      intro ω hω
      by_cases hE1 : ω ∈ eventE1 (P n) (p n) (ε n)
      · right
        intro hE2
        have hbound := min_norm_sub_add_le_of_isGlobalMin hn hα hlam_n (ha n) hstab_n hC₁
          hρ₀_pos hρ₀_lt (hα_n hn1) ht1_n ht43_n ht13_n (hC₂_n ω)
          ((mem_eventE1_iff hn1).1 hE1) ((mem_eventE2_iff).1 hE2) hx₀_ne hx₀_min_n
          hlam_up_n hlam_low_n hlam1_n (hglobal n ω)
        have hM_mono :
            (2 + 4 * α / (C₂ * ‖x₀ n‖)) * convergenceRate n (p n) (lam n) C₂ (x₀ n) ≤
              (2 + 4 * α / (C₂ * c₀)) * convergenceRate n (p n) (lam n) C₂ (x₀ n) := by
          refine mul_le_mul_of_nonneg_right ?_
            (convergenceRate_nonneg n (p n) hlam_n.le hC₂_pos.le (x₀ n))
          have : 4 * α / (C₂ * ‖x₀ n‖) ≤ 4 * α / (C₂ * c₀) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hx₀_norm_n hC₂_pos.le)
          linarith
        simp only [Set.mem_ofPred_eq] at hω
        linarith
      · left; exact hE1
    calc (P n).real {ω | (2 + 4 * α / (C₂ * c₀)) * convergenceRate n (p n) (lam n) C₂ (x₀ n) <
            min ‖xhat n ω - x₀ n‖ ‖xhat n ω + x₀ n‖}
        ≤ (P n).real ((eventE1 (P n) (p n) (ε n))ᶜ ∪ (eventE2 α (a n) (ε n))ᶜ) :=
          measureReal_mono hsub_compl
      _ ≤ (P n).real (eventE1 (P n) (p n) (ε n))ᶜ +
            (P n).real (eventE2 α (a n) (ε n))ᶜ :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-(n : ℝ) * statThreshold n (p n) ^ 2 /
            (4 * (K ^ 2 + K * statThreshold n (p n)))) + 2 / (1 + 2 * (n : ℝ)) :=
          add_le_add (measureReal_compl_eventE1_le hn1 (p n) (h_indep n) (h_ident n hn1)
            (h_subexp n hn1))
            (measureReal_compl_eventE2_le hn1 hα.le (ha n) (h_indep n) (h_meas n) (h_symm n))

end FourStepProof

/-! ### 3. Remarks 1–3 (`\label{explanation-con}`, `\label{explanation-con-lambda}`,
`\label{explanation-con-rate}`) -/

section Remarks

/-- **Remark 1 (`\label{explanation-con}`)**: in the noiseless regime $\varepsilon = 0$,
$\mathcal{I}_0^{\mathrm{in}} = \{1, \dots, n\}$ and unit-norm sensing vectors satisfy the
two-sided restricted-isometry moment sandwich
$\underline{C}_2 \|u\|^2 \|v\|^2 \le \frac{1}{n}\sum_{i=1}^n \langle u, a_i\rangle^2
\langle a_i, v\rangle^2 \le \|u\|^2 \|v\|^2$. -/
theorem noiseless_inlier_moment_sandwich {n p : ℕ} (hn : 1 ≤ n)
    {α ρ₀ C₂ : ℝ} (hα : 0 ≤ α) (hρ₀ : 0 ≤ ρ₀)
    {a : Fin n → EuclideanSpace ℝ (Fin p)} (ha : ∀ i, ‖a i‖ = 1)
    (hC₂ : IsInlierMomentLowerBound a (inlierIndices α ρ₀ (fun _ ↦ 0)) C₂)
    (u v : EuclideanSpace ℝ (Fin p)) :
    C₂ * ‖u‖ ^ 2 * ‖v‖ ^ 2 ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, (⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ) ^ 2 ∧
      (1 / (n : ℝ)) * ∑ i : Fin n, (⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hI : inlierIndices α ρ₀ (fun _ : Fin n ↦ (0 : ℝ)) = Finset.univ := by
    ext i
    simp [mul_nonneg hρ₀ hα]
  refine ⟨?_, ?_⟩
  · have hlow := hC₂.2 u v
    rwa [hI] at hlow
  · have hterm : ∀ i : Fin n, (⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      intro i
      have h1 : |⟪u, a i⟫_ℝ| ≤ ‖u‖ := by simpa [ha i] using abs_real_inner_le_norm u (a i)
      have h2 : |⟪a i, v⟫_ℝ| ≤ ‖v‖ := by simpa [ha i] using abs_real_inner_le_norm (a i) v
      have h12 : |⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := by
        rw [abs_mul]
        exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      calc (⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ) ^ 2
          = |⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖u‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h12 2
        _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
    calc (1 / (n : ℝ)) * ∑ i : Fin n, (⟪u, a i⟫_ℝ * ⟪a i, v⟫_ℝ) ^ 2
        ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (‖u‖ ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']

/-- **Remark 2 (`\label{explanation-con-lambda}`)**: when $1 \le p_n$, $p_n \log n / n \to 0$,
and the sparsity and nonzero coordinate magnitudes of $\mathbf{x}^\diamond_n$ are bounded away
from $0$ and $\infty$, the choice
$\lambda_n = (p_n \log n / n)^\varrho / \sqrt{\|\mathbf{x}^\diamond_n\|_0}$ with
$\varrho \in (1/3, 1/2)$ satisfies both inequalities in `\label{cond-lambda-consistency}` for
all sufficiently large $n$. -/
theorem eventually_lambda_scaling_satisfies_cond
    {p : ℕ → ℕ} (hp_pos : ∀ᶠ n in atTop, 1 ≤ p n)
    (hp_rate : Tendsto (fun n : ℕ ↦ (p n : ℝ) * Real.log n / (n : ℝ)) atTop (𝓝 0))
    {C₂ s_max c₁ c₂ ϱ : ℝ} (hC₂ : 0 < C₂) (hs_max : 1 ≤ s_max) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hϱ_low : (1 : ℝ) / 3 < ϱ) (hϱ_high : ϱ < (1 : ℝ) / 2)
    {x₀ : ∀ n, EuclideanSpace ℝ (Fin (p n))}
    (hx₀_ne : ∀ᶠ n in atTop, x₀ n ≠ 0)
    (hx₀_card : ∀ᶠ n in atTop, (l0Norm (x₀ n) : ℝ) ≤ s_max)
    (hx₀_min : ∀ᶠ n in atTop, c₁ ≤ minNonzeroMag (x₀ n))
    (hx₀_coord : ∀ᶠ n in atTop, ∀ j ∈ signalSupport (x₀ n), |x₀ n j| ≤ c₂) :
    let lam : ℕ → ℝ := fun n ↦
      ((p n : ℝ) * Real.log n / (n : ℝ)) ^ ϱ / Real.sqrt (l0Norm (x₀ n))
    ∀ᶠ n in atTop,
      lam n * (Real.sqrt (l0Norm (x₀ n)) + halfNormPow (x₀ n)) ≤
        (1 / 4) * C₂ * statThreshold n (p n) ^ ((2 : ℝ) / 3) ∧
      (Real.sqrt 2 / 2) * C₂ * Real.sqrt (minNonzeroMag (x₀ n)) * ‖x₀ n‖ ^ 2 *
        statThreshold n (p n) ≤ lam n * Real.sqrt (l0Norm (x₀ n)) := by
  intro lam
  set u : ℕ → ℝ := fun n ↦ (p n : ℝ) * Real.log n / (n : ℝ)
  have hu_pos_ev : ∀ᶠ n in atTop, 0 < u n := by
    filter_upwards [eventually_ge_atTop 3, hp_pos] with n hn hp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hp_pos' : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast hp
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    dsimp [u]
    positivity
  have hu_sand_ev : ∀ᶠ n in atTop,
      u n ≤ statThreshold n (p n) ^ 2 ∧ statThreshold n (p n) ^ 2 ≤ 12 * u n := by
    filter_upwards [eventually_ge_atTop 3, hp_pos] with n hn hp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hp_ge : (1 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hp
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog_ge : Real.log (n : ℝ) ≤ Real.log (1 + 2 * (n : ℝ)) :=
      Real.log_le_log hn_pos (by linarith)
    have hlog_le : Real.log (1 + 2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log (1 + 2 * (n : ℝ))
          ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    rw [sq_statThreshold]
    refine ⟨?_, ?_⟩
    · have hnum : (p n : ℝ) * Real.log (n : ℝ) ≤
          2 * (2 * (p n : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) := by
        have h1 : (p n : ℝ) ≤ 2 * (2 * (p n : ℝ) + 1) := by linarith
        exact mul_le_mul h1 hlog_ge hlog_pos.le (by positivity)
      exact div_le_div_of_nonneg_right hnum hn_pos.le
    · have hp3 : 2 * (p n : ℝ) + 1 ≤ 3 * (p n : ℝ) := by linarith
      have hlog_1_nonneg : 0 ≤ Real.log (1 + 2 * (n : ℝ)) := hlog_pos.le.trans hlog_ge
      have hnum : 2 * (2 * (p n : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) ≤
          12 * ((p n : ℝ) * Real.log (n : ℝ)) := by
        calc 2 * (2 * (p n : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ))
            ≤ 2 * (3 * (p n : ℝ)) * (2 * Real.log (n : ℝ)) := by gcongr
          _ = 12 * ((p n : ℝ) * Real.log (n : ℝ)) := by ring
      calc 2 * (2 * (p n : ℝ) + 1) * Real.log (1 + 2 * (n : ℝ)) / (n : ℝ)
          ≤ 12 * ((p n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hnum hn_pos.le
        _ = 12 * u n := by dsimp [u]; ring
  have h_pow1_zero : Tendsto (fun n : ℕ ↦ u n ^ (ϱ - (1 : ℝ) / 3)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (ϱ - (1 : ℝ) / 3)) 0 :=
      Real.continuous_rpow_const (by linarith) |>.continuousAt
    have ht := hcont.tendsto.comp hp_rate
    rw [Function.comp_def, Real.zero_rpow (by linarith : (ϱ - (1 : ℝ) / 3) ≠ 0)] at ht
    exact ht
  have h_pow2_zero : Tendsto (fun n : ℕ ↦ u n ^ ((1 : ℝ) / 2 - ϱ)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2 - ϱ)) 0 :=
      Real.continuous_rpow_const (by linarith) |>.continuousAt
    have ht := hcont.tendsto.comp hp_rate
    rw [Function.comp_def, Real.zero_rpow (by linarith : ((1 : ℝ) / 2 - ϱ) ≠ 0)] at ht
    exact ht
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have h_c_up_pos : 0 < C₂ / (4 * (1 + Real.sqrt c₂ * Real.sqrt s_max)) := by positivity
  have h_c_lo_pos : 0 < 1 / ((Real.sqrt 2 / 2) * C₂ * Real.sqrt c₂ * (s_max * c₂ ^ 2) *
      Real.sqrt 12) := by positivity
  filter_upwards [hu_pos_ev, hu_sand_ev, hx₀_ne, hx₀_card, hx₀_min, hx₀_coord,
    h_pow1_zero.eventually (eventually_le_nhds h_c_up_pos),
    h_pow2_zero.eventually (eventually_le_nhds h_c_lo_pos)] with
    n hu_pos ⟨hu_low, hu_high⟩ hx₀_n hcard_n hmin_n hcoord_n h_small1 h_small2
  have hl0_pos : 0 < (l0Norm (x₀ n) : ℝ) := by exact_mod_cast l0Norm_pos_iff.2 hx₀_n
  have hsqrt_l0_pos : 0 < Real.sqrt (l0Norm (x₀ n)) := Real.sqrt_pos.2 hl0_pos
  have hlam_mul_sqrt : lam n * Real.sqrt (l0Norm (x₀ n)) = u n ^ ϱ := by
    dsimp [lam, u]
    exact div_mul_cancel₀ _ hsqrt_l0_pos.ne'
  have hhalf_le : halfNormPow (x₀ n) ≤ Real.sqrt c₂ * (l0Norm (x₀ n) : ℝ) := by
    have hx₀_sum : halfNormPow (x₀ n) = ∑ j ∈ signalSupport (x₀ n), Real.sqrt |x₀ n j| := by
      rw [halfNormPow_def]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have : x₀ n j = 0 := not_not.1 (mem_signalSupport.not.1 hj)
      simp [this]
    calc halfNormPow (x₀ n) = ∑ j ∈ signalSupport (x₀ n), Real.sqrt |x₀ n j| := hx₀_sum
      _ ≤ ∑ _j ∈ signalSupport (x₀ n), Real.sqrt c₂ :=
          Finset.sum_le_sum fun j hj ↦ Real.sqrt_le_sqrt (hcoord_n j hj)
      _ = Real.sqrt c₂ * (l0Norm (x₀ n) : ℝ) := by
          simp [l0Norm_def, mul_comm]
  have hnorm_sq_le : ‖x₀ n‖ ^ 2 ≤ s_max * c₂ ^ 2 := by
    have hnorm_sum : ‖x₀ n‖ ^ 2 = ∑ j ∈ signalSupport (x₀ n), |x₀ n j| ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have : x₀ n j = 0 := not_not.1 (mem_signalSupport.not.1 hj)
      simp [this]
    calc ‖x₀ n‖ ^ 2 = ∑ j ∈ signalSupport (x₀ n), |x₀ n j| ^ 2 := hnorm_sum
      _ ≤ ∑ _j ∈ signalSupport (x₀ n), c₂ ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord_n j hj) 2
      _ = (l0Norm (x₀ n) : ℝ) * c₂ ^ 2 := by simp [l0Norm_def]
      _ ≤ s_max * c₂ ^ 2 := mul_le_mul_of_nonneg_right hcard_n (sq_nonneg c₂)
  have hmin_le_c2 : minNonzeroMag (x₀ n) ≤ c₂ := by
    obtain ⟨j, hj, heq⟩ := exists_norm_coord_eq_minNonzeroMag hx₀_n
    rw [← heq]
    exact hcoord_n j hj
  have ht_pos : 0 < statThreshold n (p n) := by
    have : 0 < statThreshold n (p n) ^ 2 := lt_of_lt_of_le hu_pos hu_low
    nlinarith [statThreshold_nonneg n (p n)]
  have ht_ge_u12 : u n ^ ((1 : ℝ) / 2) ≤ statThreshold n (p n) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff.2 ⟨statThreshold_nonneg n (p n), hu_low⟩)
  have ht_le_u12 : statThreshold n (p n) ≤ Real.sqrt 12 * u n ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12),
      ← Real.sqrt_sq (statThreshold_nonneg n (p n))]
    exact Real.sqrt_le_sqrt hu_high
  refine ⟨?_, ?_⟩
  · have hfactor_le :
        lam n * (Real.sqrt (l0Norm (x₀ n)) + halfNormPow (x₀ n)) ≤
          (1 + Real.sqrt c₂ * Real.sqrt s_max) * u n ^ ϱ := by
      have hdiv : halfNormPow (x₀ n) / Real.sqrt (l0Norm (x₀ n)) ≤
          Real.sqrt c₂ * Real.sqrt s_max := by
        calc halfNormPow (x₀ n) / Real.sqrt (l0Norm (x₀ n))
            ≤ (Real.sqrt c₂ * (l0Norm (x₀ n) : ℝ)) / Real.sqrt (l0Norm (x₀ n)) :=
              div_le_div_of_nonneg_right hhalf_le hsqrt_l0_pos.le
          _ = Real.sqrt c₂ * Real.sqrt (l0Norm (x₀ n)) := by
              have hsq : (l0Norm (x₀ n) : ℝ) =
                  Real.sqrt (l0Norm (x₀ n)) * Real.sqrt (l0Norm (x₀ n)) :=
                (Real.mul_self_sqrt hl0_pos.le).symm
              nth_rw 1 [hsq]
              field_simp [hsqrt_l0_pos.ne']
          _ ≤ Real.sqrt c₂ * Real.sqrt s_max :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard_n) (Real.sqrt_nonneg _)
      have hnonneg_u : 0 ≤ u n ^ ϱ := Real.rpow_nonneg hu_pos.le _
      calc lam n * (Real.sqrt (l0Norm (x₀ n)) + halfNormPow (x₀ n))
          = u n ^ ϱ * (1 + halfNormPow (x₀ n) / Real.sqrt (l0Norm (x₀ n))) := by
            dsimp [lam, u]
            field_simp [hsqrt_l0_pos.ne']
        _ ≤ u n ^ ϱ * (1 + Real.sqrt c₂ * Real.sqrt s_max) :=
            mul_le_mul_of_nonneg_left (by linarith) hnonneg_u
        _ = (1 + Real.sqrt c₂ * Real.sqrt s_max) * u n ^ ϱ := by ring
    have ht23_ge : u n ^ ((1 : ℝ) / 3) ≤ statThreshold n (p n) ^ ((2 : ℝ) / 3) := by
      calc u n ^ ((1 : ℝ) / 3)
          = (u n ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_mul hu_pos.le]
            congr 1; norm_num
        _ ≤ statThreshold n (p n) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) ht_ge_u12 (by norm_num)
    have hu_split : u n ^ ϱ = u n ^ ((1 : ℝ) / 3) * u n ^ (ϱ - (1 : ℝ) / 3) := by
      rw [← Real.rpow_add hu_pos]
      congr 1; ring
    have hpos13 : 0 ≤ u n ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hu_pos.le _
    calc lam n * (Real.sqrt (l0Norm (x₀ n)) + halfNormPow (x₀ n))
        ≤ (1 + Real.sqrt c₂ * Real.sqrt s_max) *
            (u n ^ ((1 : ℝ) / 3) * u n ^ (ϱ - (1 : ℝ) / 3)) := by
          rw [← hu_split]; exact hfactor_le
      _ = ((1 + Real.sqrt c₂ * Real.sqrt s_max) * u n ^ (ϱ - (1 : ℝ) / 3)) *
            u n ^ ((1 : ℝ) / 3) := by ring
      _ ≤ ((1 + Real.sqrt c₂ * Real.sqrt s_max) *
            (C₂ / (4 * (1 + Real.sqrt c₂ * Real.sqrt s_max)))) *
            u n ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_small1 (by positivity)) hpos13
      _ = (1 / 4) * C₂ * u n ^ ((1 : ℝ) / 3) := by
          field_simp [(by positivity : (1 + Real.sqrt c₂ * Real.sqrt s_max) ≠ 0)]
      _ ≤ (1 / 4) * C₂ * statThreshold n (p n) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left ht23_ge (by positivity)
  · rw [hlam_mul_sqrt]
    have hu_split : u n ^ ((1 : ℝ) / 2) = u n ^ ϱ * u n ^ ((1 : ℝ) / 2 - ϱ) := by
      rw [← Real.rpow_add hu_pos]
      congr 1; ring
    have hpos_ϱ : 0 ≤ u n ^ ϱ := Real.rpow_nonneg hu_pos.le _
    set M_const : ℝ :=
      (Real.sqrt 2 / 2) * C₂ * Real.sqrt c₂ * (s_max * c₂ ^ 2) * Real.sqrt 12
    have hM_pos : 0 < M_const := by positivity
    have hsqrt_min : Real.sqrt (minNonzeroMag (x₀ n)) ≤ Real.sqrt c₂ :=
      Real.sqrt_le_sqrt hmin_le_c2
    calc (Real.sqrt 2 / 2) * C₂ * Real.sqrt (minNonzeroMag (x₀ n)) * ‖x₀ n‖ ^ 2 *
          statThreshold n (p n)
        ≤ (Real.sqrt 2 / 2) * C₂ * Real.sqrt c₂ * (s_max * c₂ ^ 2) *
            (Real.sqrt 12 * u n ^ ((1 : ℝ) / 2)) := by
          gcongr
      _ = M_const * u n ^ ((1 : ℝ) / 2) := by
          dsimp [M_const]; ring
      _ = (M_const * u n ^ ((1 : ℝ) / 2 - ϱ)) * u n ^ ϱ := by
          rw [hu_split]; ring
      _ ≤ (M_const * (1 / M_const)) * u n ^ ϱ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_small2 hM_pos.le) hpos_ϱ
      _ = u n ^ ϱ := by
          field_simp [hM_pos.ne']

/-- **Remark 3 (`\label{explanation-con-rate}`, upper bound)**: when the nonzero coordinates of
`x₀` are bounded below by `c₁ > 0`, `convergenceRate n p lam C₂ x₀` simplifies to
`O(lam / Real.sqrt (l0Norm x₀))`. -/
theorem convergenceRate_le_of_coord_bounds (n p : ℕ) {lam C₂ c₁ : ℝ}
    (hlam : 0 ≤ lam) (hC₂ : 0 < C₂) (hc₁ : 0 < c₁)
    {x₀ : EuclideanSpace ℝ (Fin p)} (hx₀ : x₀ ≠ 0)
    (hmin : c₁ ≤ minNonzeroMag x₀) :
    convergenceRate n p lam C₂ x₀ ≤
      (Real.sqrt 2 / (C₂ * Real.sqrt c₁ * c₁ ^ 2)) * (lam / Real.sqrt (l0Norm x₀)) := by
  rw [convergenceRate_def]
  have hl0_pos : 0 < (l0Norm x₀ : ℝ) := by exact_mod_cast l0Norm_pos_iff.2 hx₀
  have hsqrt_l0_pos : 0 < Real.sqrt (l0Norm x₀) := Real.sqrt_pos.2 hl0_pos
  have hnorm_sq_ge : (l0Norm x₀ : ℝ) * c₁ ^ 2 ≤ ‖x₀‖ ^ 2 := by
    have hnorm_sum : ‖x₀‖ ^ 2 = ∑ j ∈ signalSupport x₀, |x₀ j| ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have : x₀ j = 0 := not_not.1 (mem_signalSupport.not.1 hj)
      simp [this]
    calc (l0Norm x₀ : ℝ) * c₁ ^ 2
        = ∑ _j ∈ signalSupport x₀, c₁ ^ 2 := by simp [l0Norm_def]
      _ ≤ ∑ j ∈ signalSupport x₀, |x₀ j| ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have h1 : c₁ ≤ |x₀ j| := hmin.trans (minNonzeroMag_le_norm_coord (mem_signalSupport.1 hj))
          exact pow_le_pow_left₀ hc₁.le h1 2
      _ = ‖x₀‖ ^ 2 := hnorm_sum.symm
  have hden_ge : C₂ * Real.sqrt c₁ * ((l0Norm x₀ : ℝ) * c₁ ^ 2) ≤
      C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmin) hC₂.le)
      hnorm_sq_ge (by positivity) (by positivity)
  calc Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
        (C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2)
      ≤ Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
          (C₂ * Real.sqrt c₁ * ((l0Norm x₀ : ℝ) * c₁ ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = (Real.sqrt 2 / (C₂ * Real.sqrt c₁ * c₁ ^ 2)) * (lam / Real.sqrt (l0Norm x₀)) := by
        have hsq : (l0Norm x₀ : ℝ) = Real.sqrt (l0Norm x₀) * Real.sqrt (l0Norm x₀) :=
          (Real.mul_self_sqrt hl0_pos.le).symm
        rw [hsq]
        field_simp [hC₂.ne', (Real.sqrt_pos.2 hc₁).ne', hc₁.ne', hsqrt_l0_pos.ne']
        rw [Real.sqrt_sq hsqrt_l0_pos.le]

/-- **Remark 3 (`\label{explanation-con-rate}`, lower bound)**: when the nonzero coordinates of
`x₀` are bounded above by `c₂ > 0`, `convergenceRate n p lam C₂ x₀` is bounded below by a
constant multiple of `lam / Real.sqrt (l0Norm x₀)`. -/
theorem le_convergenceRate_of_coord_bounds (n p : ℕ) {lam C₂ c₂ : ℝ}
    (hlam : 0 ≤ lam) (hC₂ : 0 < C₂) (hc₂ : 0 < c₂)
    {x₀ : EuclideanSpace ℝ (Fin p)} (hx₀ : x₀ ≠ 0)
    (hcoord : ∀ j ∈ signalSupport x₀, |x₀ j| ≤ c₂) :
    (Real.sqrt 2 / (C₂ * Real.sqrt c₂ * c₂ ^ 2)) * (lam / Real.sqrt (l0Norm x₀)) ≤
      convergenceRate n p lam C₂ x₀ := by
  rw [convergenceRate_def]
  have hl0_pos : 0 < (l0Norm x₀ : ℝ) := by exact_mod_cast l0Norm_pos_iff.2 hx₀
  have hsqrt_l0_pos : 0 < Real.sqrt (l0Norm x₀) := Real.sqrt_pos.2 hl0_pos
  have hmin_pos : 0 < minNonzeroMag x₀ := minNonzeroMag_pos_iff.2 hx₀
  have hmin_le : minNonzeroMag x₀ ≤ c₂ := by
    obtain ⟨j, hj, heq⟩ := exists_norm_coord_eq_minNonzeroMag hx₀
    rw [← heq]
    exact hcoord j hj
  have hnorm_sq_le : ‖x₀‖ ^ 2 ≤ (l0Norm x₀ : ℝ) * c₂ ^ 2 := by
    have hnorm_sum : ‖x₀‖ ^ 2 = ∑ j ∈ signalSupport x₀, |x₀ j| ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have : x₀ j = 0 := not_not.1 (mem_signalSupport.not.1 hj)
      simp [this]
    calc ‖x₀‖ ^ 2 = ∑ j ∈ signalSupport x₀, |x₀ j| ^ 2 := hnorm_sum
      _ ≤ ∑ _j ∈ signalSupport x₀, c₂ ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord j hj) 2
      _ = (l0Norm x₀ : ℝ) * c₂ ^ 2 := by simp [l0Norm_def]
  have hden_le : C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2 ≤
      C₂ * Real.sqrt c₂ * ((l0Norm x₀ : ℝ) * c₂ ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmin_le) hC₂.le)
      hnorm_sq_le (sq_nonneg _) (by positivity)
  calc (Real.sqrt 2 / (C₂ * Real.sqrt c₂ * c₂ ^ 2)) * (lam / Real.sqrt (l0Norm x₀))
      = Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
          (C₂ * Real.sqrt c₂ * ((l0Norm x₀ : ℝ) * c₂ ^ 2)) := by
        have hsq : (l0Norm x₀ : ℝ) = Real.sqrt (l0Norm x₀) * Real.sqrt (l0Norm x₀) :=
          (Real.mul_self_sqrt hl0_pos.le).symm
        rw [hsq]
        field_simp [hC₂.ne', (Real.sqrt_pos.2 hc₂).ne', hc₂.ne', hsqrt_l0_pos.ne']
        rw [Real.sqrt_sq hsqrt_l0_pos.le]
    _ ≤ Real.sqrt 2 * lam * Real.sqrt (l0Norm x₀) /
          (C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos (mul_pos hC₂ (Real.sqrt_pos.2 hmin_pos))
            (sq_pos_of_pos (norm_pos_iff.2 hx₀))) hden_le

/-- **Remark 3 (`\label{explanation-con-rate}`, rate calibration $r_n = t_n$)**: when $\lambda$
is chosen at the lower boundary of `\label{cond-lambda-consistency}`,
`convergenceRate n p lam C₂ x₀` equals `statThreshold n p`. -/
theorem convergenceRate_eq_statThreshold {n p : ℕ} {C₂ : ℝ} (hC₂ : 0 < C₂)
    {x₀ : EuclideanSpace ℝ (Fin p)} (hx₀ : x₀ ≠ 0) :
    convergenceRate n p
        ((Real.sqrt 2 / 2) * C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2 *
          statThreshold n p / Real.sqrt (l0Norm x₀))
        C₂ x₀ =
      statThreshold n p := by
  rw [convergenceRate_def]
  have hl0_pos : 0 < (l0Norm x₀ : ℝ) := by exact_mod_cast l0Norm_pos_iff.2 hx₀
  have hsqrt_l0_pos : 0 < Real.sqrt (l0Norm x₀) := Real.sqrt_pos.2 hl0_pos
  have hmin_pos : 0 < minNonzeroMag x₀ := minNonzeroMag_pos_iff.2 hx₀
  have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  calc Real.sqrt 2 *
          ((Real.sqrt 2 / 2) * C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2 *
            statThreshold n p / Real.sqrt (l0Norm x₀)) *
          Real.sqrt (l0Norm x₀) /
        (C₂ * Real.sqrt (minNonzeroMag x₀) * ‖x₀‖ ^ 2)
      = ((Real.sqrt 2 * Real.sqrt 2) / 2) * statThreshold n p := by
        field_simp [hC₂.ne', (Real.sqrt_pos.2 hmin_pos).ne', hnorm_pos.ne', hsqrt_l0_pos.ne']
    _ = statThreshold n p := by rw [hsq2]; ring

end Remarks

end Papers.arxiv_2505_23273
