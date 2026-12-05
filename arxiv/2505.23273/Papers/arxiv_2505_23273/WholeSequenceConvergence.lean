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

public import Papers.arxiv_2505_23273.AlgorithmConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Whole-Sequence Convergence of the Majorization–Minimization Algorithm

This module formalizes Theorem 5.5 (`\label{who-conv-u}`, lines 1267–1366) in Section 5.2 of
`IP2025.tex`:

1. **Concave tangent bound and abstract Kurdyka–Łojasiewicz convergence
   (`rpow_one_sub_sub_ge_deriv_mul`, `tendsto_of_sufficient_decrease_subdiffKL`)**: any sequence
   $\{u^k\} \subset \mathbb{R}^d$ satisfying sufficient decrease
   $\psi(u^{k+1}) + \delta\|u^{k+1} - u^k\|^2 \le \psi(u^k)$, subgradient relative error
   $\mathrm{dist}(0, \partial\psi(u^{k+1})) \le B\|u^{k+1} - u^k\|$, and the KL inequality
   with concave desingularizing profile $\varphi(t) = c t^{1 - \varrho}$ ($\varrho \in [0, 1)$)
   near a cluster point $u^*$ converges as a whole sequence $u^k \to u^*$.
2. **Subgradient relative error bounds at MM iterates**:
   `exists_limitingSubdiff_mmStep_le_real` (for $\mathbb{H} = \mathbb{R}$) and
   `exists_limitingSubdiff_mmStep_le_complex_lift` (for the real-lifted objective on
   $\mathbb{R}^{2p}$ when $\mathbb{H} = \mathbb{C}$).
3. **Whole-sequence convergence to a fixed point (`Theorem 5.5`, `\label{who-conv-u}`)**:
   `tendsto_mmSeq_and_fixedPointInclusion_real` and `tendsto_mmSeq_and_fixedPointInclusion_complex`.

## Main declarations

* `Papers.«arxiv-2505.23273».rpow_one_sub_sub_ge_deriv_mul`
* `Papers.«arxiv-2505.23273».tendsto_of_sufficient_decrease_subdiffKL`
* `Papers.«arxiv-2505.23273».exists_limitingSubdiff_mmStep_le_real`
* `Papers.«arxiv-2505.23273».exists_limitingSubdiff_mmStep_le_complex_lift`
* `Papers.«arxiv-2505.23273».tendsto_mmSeq_and_fixedPointInclusion_real`
* `Papers.«arxiv-2505.23273».tendsto_mmSeq_and_fixedPointInclusion_complex`

## Source correspondence

Anchored to `IP2025.tex` (Section 5.2, lines 1267–1366):

* Theorem 5.5 (`\label{who-conv-u}`, lines 1267–1366): `rpow_one_sub_sub_ge_deriv_mul`,
  `tendsto_of_sufficient_decrease_subdiffKL`, `exists_limitingSubdiff_mmStep_le_real`,
  `exists_limitingSubdiff_mmStep_le_complex_lift`, `tendsto_mmSeq_and_fixedPointInclusion_real`,
  `tendsto_mmSeq_and_fixedPointInclusion_complex`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

namespace Papers.arxiv_2505_23273

private lemma opNorm_innerSL_real_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) :
    ‖innerSL ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ by
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm v w

private lemma complexToRealVec_add {p : ℕ} (x y : EuclideanSpace ℂ (Fin p)) :
    complexToRealVec (x + y) = complexToRealVec x + complexToRealVec y := by
  ext k
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · simp [complexToRealVec_castAdd, PiLp.add_apply]
  · simp [complexToRealVec_addNat, PiLp.add_apply]

private lemma complexToRealVec_sub {p : ℕ} (x y : EuclideanSpace ℂ (Fin p)) :
    complexToRealVec (x - y) = complexToRealVec x - complexToRealVec y := by
  ext k
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · simp [complexToRealVec_castAdd, PiLp.sub_apply]
  · simp [complexToRealVec_addNat, PiLp.sub_apply]

private lemma complexToRealVec_smul {p : ℕ} (c : ℝ) (x : EuclideanSpace ℂ (Fin p)) :
    complexToRealVec ((c : ℂ) • x) = c • complexToRealVec x := by
  ext k
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · simp [complexToRealVec_castAdd, PiLp.smul_apply]
  · simp [complexToRealVec_addNat, PiLp.smul_apply]

private lemma contDiff_one_huberPRLoss {𝕜 : Type*} [RCLike 𝕜] {n p : ℕ}
    {α : ℝ} (hα : 0 < α)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ) :
    ContDiff ℝ 1 (huberPRLoss α a b) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_huberPRLoss hα a b, Metric.continuous_iff.2 fun x ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuous_iff.1 (continuous_huberPRGrad α a b) x (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hnorm : ‖fderiv ℝ (huberPRLoss α a b) y - fderiv ℝ (huberPRLoss α a b) x‖ ≤
      2 * ‖huberPRGrad α a b y - huberPRGrad α a b x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [sub_apply, fderiv_huberPRLoss_apply hα, fderiv_huberPRLoss_apply hα,
      ← mul_sub, ← (RCLike.re : 𝕜 →+ ℝ).map_sub,
      ← inner_sub_left (huberPRGrad α a b y) (huberPRGrad α a b x) v,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs := (RCLike.abs_re_le_norm ⟪huberPRGrad α a b y - huberPRGrad α a b x, v⟫_𝕜).trans
      (norm_inner_le_norm (huberPRGrad α a b y - huberPRGrad α a b x) v)
    nlinarith [norm_nonneg v]
  have hgd := hcont y hy
  simp only [dist_eq_norm] at hgd ⊢
  linarith

/-- Concave tangent inequality for $\varphi(t) = c t^{1 - \varrho}$ ($c > 0$, $\varrho \in [0, 1)$):
for $0 \le s \le t$ with $0 < t$, $\varphi(t) - \varphi(s) \ge \varphi'(t)(t - s)$. -/
theorem rpow_one_sub_sub_ge_deriv_mul {c ϱ s t : ℝ}
    (hc : 0 < c) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1) (hs0 : 0 ≤ s) (ht0 : 0 < t) (hst : s ≤ t) :
    (c * (1 - ϱ) * t ^ (-ϱ)) * (t - s) ≤ c * t ^ (1 - ϱ) - c * s ^ (1 - ϱ) := by
  have hp_pos : 0 < 1 - ϱ := sub_pos.2 hϱ1
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · rw [Real.zero_rpow hp_pos.ne', mul_zero, sub_zero, sub_zero]
    have hpow_eq : t ^ (-ϱ) * t = t ^ (1 - ϱ) := by
      calc t ^ (-ϱ) * t = t ^ (-ϱ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (-ϱ + 1) := (Real.rpow_add ht0 _ _).symm
        _ = t ^ (1 - ϱ) := by congr 1; ring
    calc (c * (1 - ϱ) * t ^ (-ϱ)) * t
        = c * (1 - ϱ) * (t ^ (-ϱ) * t) := by ring
      _ = c * (1 - ϱ) * t ^ (1 - ϱ) := by rw [hpow_eq]
      _ ≤ c * 1 * t ^ (1 - ϱ) := by
          gcongr
          linarith
      _ = c * t ^ (1 - ϱ) := by ring
  · have hamgm := Real.geom_mean_le_arith_mean2_weighted hϱ0 hp_pos.le zero_le_one
      (div_nonneg hs_pos.le ht0.le) (by ring : ϱ + (1 - ϱ) = 1)
    rw [Real.one_rpow, one_mul, Real.div_rpow hs_pos.le ht0.le] at hamgm
    have hmul_t : s ^ (1 - ϱ) / t ^ (1 - ϱ) * t ≤
        (ϱ * 1 + (1 - ϱ) * (s / t)) * t :=
      mul_le_mul_of_nonneg_right hamgm ht0.le
    have hdiv_t : s ^ (1 - ϱ) / t ^ (1 - ϱ) * t = s ^ (1 - ϱ) * t ^ ϱ := by
      rw [div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos ht0 _).ne']
      calc s ^ (1 - ϱ) * t = s ^ (1 - ϱ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ (1 - ϱ) * t ^ (1 - ϱ + ϱ) := by congr 2; ring
        _ = s ^ (1 - ϱ) * (t ^ (1 - ϱ) * t ^ ϱ) := by rw [Real.rpow_add ht0]
        _ = s ^ (1 - ϱ) * t ^ ϱ * t ^ (1 - ϱ) := by ring
    have hrhs_t : (ϱ * 1 + (1 - ϱ) * (s / t)) * t = t - (1 - ϱ) * (t - s) := by
      have hst_div : s / t * t = s := div_mul_cancel₀ s ht0.ne'
      calc (ϱ * 1 + (1 - ϱ) * (s / t)) * t
          = ϱ * t + (1 - ϱ) * (s / t * t) := by ring
        _ = ϱ * t + (1 - ϱ) * s := by rw [hst_div]
        _ = t - (1 - ϱ) * (t - s) := by ring
    rw [hdiv_t, hrhs_t] at hmul_t
    have hneg_ϱ : 0 < t ^ (-ϱ) := Real.rpow_pos_of_pos ht0 (-ϱ)
    have hmul_neg : (s ^ (1 - ϱ) * t ^ ϱ) * t ^ (-ϱ) ≤
        (t - (1 - ϱ) * (t - s)) * t ^ (-ϱ) :=
      mul_le_mul_of_nonneg_right hmul_t hneg_ϱ.le
    have hlhs_cancel : (s ^ (1 - ϱ) * t ^ ϱ) * t ^ (-ϱ) = s ^ (1 - ϱ) := by
      rw [mul_assoc, ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, mul_one]
    have hrhs_expand : (t - (1 - ϱ) * (t - s)) * t ^ (-ϱ) =
        t ^ (1 - ϱ) - (1 - ϱ) * t ^ (-ϱ) * (t - s) := by
      have ht_pow : t * t ^ (-ϱ) = t ^ (1 - ϱ) := by
        calc t * t ^ (-ϱ) = t ^ (1 : ℝ) * t ^ (-ϱ) := by rw [Real.rpow_one]
          _ = t ^ (1 + -ϱ) := (Real.rpow_add ht0 _ _).symm
      calc (t - (1 - ϱ) * (t - s)) * t ^ (-ϱ)
          = t * t ^ (-ϱ) - (1 - ϱ) * t ^ (-ϱ) * (t - s) := by ring
        _ = t ^ (1 - ϱ) - (1 - ϱ) * t ^ (-ϱ) * (t - s) := by rw [ht_pow]
    rw [hlhs_cancel, hrhs_expand] at hmul_neg
    have hscale := mul_le_mul_of_nonneg_left hmul_neg hc.le
    linarith [show c * (t ^ (1 - ϱ) - (1 - ϱ) * t ^ (-ϱ) * (t - s)) =
      c * t ^ (1 - ϱ) - (c * (1 - ϱ) * t ^ (-ϱ)) * (t - s) by ring]

/-- **Abstract KL convergence theorem (`Theorem 5.5` descent core)**:
any sequence $\{u^k\} \subset \mathbb{R}^d$ satisfying sufficient decrease
$\psi(u^{k+1}) + \delta\|u^{k+1} - u^k\|^2 \le \psi(u^k)$, subgradient relative error
$\mathrm{dist}(0, \partial\psi(u^{k+1})) \le B\|u^{k+1} - u^k\|$, and the KL inequality
with $\varphi(t) = c t^{1 - \varrho}$ ($\varrho \in [0, 1)$) near a cluster point $u^*$
converges as a whole sequence $u^k \to u^*$. -/
theorem tendsto_of_sufficient_decrease_subdiffKL {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    {u_star : EuclideanSpace ℝ (Fin d)} {δ B η c : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hη : 0 < η) (hc : 0 < c) {ϱ : ℚ} (hϱ_mem : (ϱ : ℝ) ∈ Set.Ico 0 1)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : U ∈ 𝓝 u_star)
    (hdec : ∀ k : ℕ, ψ (u (k + 1)) + δ * ‖u (k + 1) - u k‖ ^ 2 ≤ ψ (u k))
    (hsubg : ∀ k : ℕ, ∃ ξ ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ (ψ z : EReal)) (u (k + 1)),
      ‖ξ‖ ≤ B * ‖u (k + 1) - u k‖)
    (hcl : MapClusterPt u_star atTop u)
    (hval_lim : Tendsto (fun k ↦ ψ (u k)) atTop (nhds (ψ u_star)))
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (fun z ↦ (ψ z : EReal)) U (ψ u_star) η
      (fun t ↦ c * t ^ (1 - (ϱ : ℝ)))) :
    Tendsto u atTop (nhds u_star) := by
  have hant : Antitone (fun k ↦ ψ (u k)) := antitone_nat_of_succ_le fun k ↦ by
    have := hdec k
    have : 0 ≤ δ * ‖u (k + 1) - u k‖ ^ 2 := by positivity
    linarith
  have hge_star : ∀ k : ℕ, ψ u_star ≤ ψ (u k) := fun k ↦
    le_of_tendsto hval_lim (Filter.eventually_atTop.2 ⟨k, fun _ hkm ↦ hant hkm⟩)
  have hstep_zero : Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (nhds 0) := by
    have hsum : Summable (fun k ↦ ‖u (k + 1) - u k‖ ^ 2) := by
      refine summable_of_sum_range_le (c := (ψ (u 0) - ψ u_star) / δ)
        (fun _ ↦ sq_nonneg _) fun N ↦ ?_
      have hs : δ * ∑ k ∈ Finset.range N, ‖u (k + 1) - u k‖ ^ 2 ≤ ψ (u 0) - ψ (u N) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, mul_add]
          linarith [hdec N]
      rw [le_div_iff₀ hδ, mul_comm]
      linarith [hge_star N]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  by_cases hfin : ∃ k₀ : ℕ, ψ (u k₀) = ψ u_star
  · obtain ⟨k₀, hk₀⟩ := hfin
    have hconst : ∀ k ≥ k₀, u k = u k₀ := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction m with
      | zero => rfl
      | succ m ih =>
        have hle_k₀ : ψ (u (k₀ + m)) ≤ ψ (u k₀) := hant (Nat.le_add_right k₀ m)
        have hge_k₀ : ψ (u k₀) ≤ ψ (u (k₀ + m)) := hk₀ ▸ hge_star (k₀ + m)
        have hle_succ : ψ (u (k₀ + m + 1)) ≤ ψ (u k₀) := hant (Nat.le_add_right k₀ (m + 1))
        have hge_succ : ψ (u k₀) ≤ ψ (u (k₀ + m + 1)) := hk₀ ▸ hge_star (k₀ + m + 1)
        have hnorm0 : ‖u (k₀ + m + 1) - u (k₀ + m)‖ = 0 := by
          have hd := hdec (k₀ + m)
          have hsq0 : ‖u (k₀ + m + 1) - u (k₀ + m)‖ ^ 2 ≤ 0 := by nlinarith
          exact sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
        have heq_step : u (k₀ + m + 1) = u (k₀ + m) := sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
        rw [← add_assoc, heq_step, ih (Nat.le_add_right k₀ m)]
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := subseq_tendsto_of_neBot hcl
    have h_ev : ∀ᶠ m in atTop, u (φ m) = u k₀ :=
      (hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop k₀)).mono fun m hm ↦ hconst _ hm
    have hu_eq : u k₀ = u_star :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (h_ev.mono fun m hm ↦ hm.symm)) hφ_lim
    refine tendsto_const_nhds.congr' ?_
    exact (eventually_ge_atTop k₀).mono fun k hk ↦ by rw [hconst k hk, hu_eq]
  · push Not at hfin
    have hstrict : ∀ k : ℕ, ψ u_star < ψ (u k) := fun k ↦
      lt_of_le_of_ne (hge_star k) (Ne.symm (hfin k))
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.1 hU
    set p_exp : ℝ := 1 - (ϱ : ℝ)
    have hp_pos : 0 < p_exp := sub_pos.2 hϱ_mem.2
    let Δ : ℕ → ℝ := fun k ↦ c * (ψ (u k) - ψ u_star) ^ p_exp
    have hΔ_zero : Tendsto Δ atTop (nhds 0) := by
      have hdiff_lim : Tendsto (fun k ↦ ψ (u k) - ψ u_star) atTop (nhds 0) := by
        simpa using hval_lim.sub (tendsto_const_nhds (x := ψ u_star))
      have hpow_lim : Tendsto (fun k ↦ (ψ (u k) - ψ u_star) ^ p_exp) atTop
          (nhds ((0 : ℝ) ^ p_exp)) :=
        (Real.continuousAt_rpow_const 0 p_exp (Or.inr hp_pos.le)).tendsto.comp hdiff_lim
      rw [Real.zero_rpow hp_pos.ne'] at hpow_lim
      simpa [Δ] using (tendsto_const_nhds (x := c)).mul hpow_lim
    have hev_val : ∀ᶠ k in atTop, ψ (u k) < ψ u_star + η :=
      hval_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))
    have hev_small : ∀ᶠ k in atTop,
        ‖u (k + 1) - u k‖ + (B / δ) * Δ (k + 1) < r₀ / 4 := by
      have hlim : Tendsto (fun k ↦ ‖u (k + 1) - u k‖ + (B / δ) * Δ (k + 1)) atTop (nhds 0) := by
        simpa using hstep_zero.add
          ((tendsto_const_nhds (x := B / δ)).mul (hΔ_zero.comp (tendsto_add_atTop_nat 1)))
      exact hlim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := subseq_tendsto_of_neBot hcl
    have hev_ball : ∀ᶠ m in atTop, u (φ m) ∈ Metric.ball u_star (r₀ / 4) :=
      hφ_lim.eventually (Metric.ball_mem_nhds u_star (by linarith))
    have hev_all : ∀ᶠ m in atTop,
        u (φ m) ∈ Metric.ball u_star (r₀ / 4) ∧
        ψ (u (φ m)) < ψ u_star + η ∧
        ‖u (φ m + 1) - u (φ m)‖ + (B / δ) * Δ (φ m + 1) < r₀ / 4 :=
      hev_ball.and ((hφ_mono.tendsto_atTop.eventually hev_val).and
        (hφ_mono.tendsto_atTop.eventually hev_small))
    obtain ⟨m₀, hm₀⟩ := hev_all.exists
    set K : ℕ := φ m₀
    obtain ⟨hK_ball, hK_η, hK_small⟩ := hm₀
    have hkl_diff : ∀ k : ℕ, u (k + 1) ∈ U → ψ (u (k + 1)) < ψ u_star + η →
        2 * ‖u (k + 2) - u (k + 1)‖ ≤
          (B / δ) * (Δ (k + 1) - Δ (k + 2)) + ‖u (k + 1) - u k‖ := by
      intro k hkU hkη
      obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hsubg k
      have hkl_ineq := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).2
        (u (k + 1)) hkU (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (by
          simp only [EReal.toReal_coe]
          exact ⟨hstrict (k + 1), hkη⟩)
        ξ hξ_mem
      simp only [EReal.toReal_coe] at hkl_ineq
      set tk : ℝ := ψ (u (k + 1)) - ψ u_star
      set tk1 : ℝ := ψ (u (k + 2)) - ψ u_star
      have htk_pos : 0 < tk := sub_pos.2 (hstrict (k + 1))
      have htk1_pos : 0 < tk1 := sub_pos.2 (hstrict (k + 2))
      have htk_ge : tk1 ≤ tk := sub_le_sub_right (hant (Nat.le_succ (k + 1))) _
      have hd_eq : deriv (fun t : ℝ ↦ c * t ^ p_exp) tk =
          c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ)) := by
        have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ p_exp)
            (c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ))) tk := by
          refine ((Real.hasDerivAt_rpow_const (x := tk) (p := p_exp)
            (Or.inl htk_pos.ne')).const_mul c).congr_deriv ?_
          dsimp [p_exp]
          have hsub : 1 - (ϱ : ℝ) - 1 = -(ϱ : ℝ) := by ring
          rw [hsub]
          ring
        exact hd.deriv
      rw [hd_eq] at hkl_ineq
      have hφ'_pos : 0 < c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ)) := by positivity
      have hprod_ge : 1 ≤ (c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ))) * (B * ‖u (k + 1) - u k‖) :=
        hkl_ineq.trans (mul_le_mul_of_nonneg_left hξ_norm hφ'_pos.le)
      have hconc := rpow_one_sub_sub_ge_deriv_mul hc hϱ_mem.1 hϱ_mem.2 htk1_pos.le htk_pos htk_ge
      have hdiff_eq : tk - tk1 = ψ (u (k + 1)) - ψ (u (k + 2)) := by dsimp [tk, tk1]; ring
      rw [hdiff_eq] at hconc
      have hΔ_ge : (c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ))) * (δ * ‖u (k + 2) - u (k + 1)‖ ^ 2) ≤
          Δ (k + 1) - Δ (k + 2) := by
        have hstep_dec : δ * ‖u (k + 2) - u (k + 1)‖ ^ 2 ≤ ψ (u (k + 1)) - ψ (u (k + 2)) := by
          linarith [hdec (k + 1)]
        exact (mul_le_mul_of_nonneg_left hstep_dec hφ'_pos.le).trans hconc
      have hsq_le : ‖u (k + 2) - u (k + 1)‖ ^ 2 ≤
          ((B / δ) * (Δ (k + 1) - Δ (k + 2))) * ‖u (k + 1) - u k‖ := by
        have h1 : δ * ‖u (k + 2) - u (k + 1)‖ ^ 2 ≤
            (δ * ‖u (k + 2) - u (k + 1)‖ ^ 2) *
              ((c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ))) * (B * ‖u (k + 1) - u k‖)) :=
          le_mul_of_one_le_right (by positivity) hprod_ge
        have h2 : (δ * ‖u (k + 2) - u (k + 1)‖ ^ 2) *
            ((c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ))) * (B * ‖u (k + 1) - u k‖)) =
            δ * (((c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ))) * (δ * ‖u (k + 2) - u (k + 1)‖ ^ 2)) *
              ((B / δ) * ‖u (k + 1) - u k‖)) := by
          field_simp [hδ.ne']
        rw [h2] at h1
        have h3 := le_of_mul_le_mul_left h1 hδ
        have h4 : ((c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ))) * (δ * ‖u (k + 2) - u (k + 1)‖ ^ 2)) *
            ((B / δ) * ‖u (k + 1) - u k‖) ≤
            (Δ (k + 1) - Δ (k + 2)) * ((B / δ) * ‖u (k + 1) - u k‖) :=
          mul_le_mul_of_nonneg_right hΔ_ge (by positivity)
        linarith [show (Δ (k + 1) - Δ (k + 2)) * ((B / δ) * ‖u (k + 1) - u k‖) =
          ((B / δ) * (Δ (k + 1) - Δ (k + 2))) * ‖u (k + 1) - u k‖ by ring]
      set a_val : ℝ := (B / δ) * (Δ (k + 1) - Δ (k + 2))
      set b_val : ℝ := ‖u (k + 1) - u k‖
      have ha_nn : 0 ≤ a_val := by
        have hΔ_mono : Δ (k + 2) ≤ Δ (k + 1) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow htk1_pos.le htk_ge hp_pos.le) hc.le
        dsimp [a_val]
        positivity
      have hb_nn : 0 ≤ b_val := norm_nonneg _
      have hamgm : 2 * Real.sqrt (a_val * b_val) ≤ a_val + b_val := by
        have hsq : 0 ≤ (Real.sqrt a_val - Real.sqrt b_val) ^ 2 := sq_nonneg _
        rw [sub_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, mul_assoc,
          ← Real.sqrt_mul ha_nn] at hsq
        linarith
      have hnorm_le_sqrt : ‖u (k + 2) - u (k + 1)‖ ≤ Real.sqrt (a_val * b_val) := by
        calc ‖u (k + 2) - u (k + 1)‖
            = Real.sqrt (‖u (k + 2) - u (k + 1)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (a_val * b_val) := Real.sqrt_le_sqrt hsq_le
      linarith
    have hΔ_nn_all : ∀ k : ℕ, 0 ≤ Δ k := fun k ↦ by
      dsimp [Δ]
      exact mul_nonneg hc.le (Real.rpow_nonneg (sub_pos.2 (hstrict k)).le _)
    have hind : ∀ m : ℕ,
        u (K + m) ∈ U ∧
        ∑ i ∈ Finset.range m, ‖u (K + 1 + i + 1) - u (K + 1 + i)‖ + ‖u (K + 1 + m) - u (K + m)‖ ≤
          ‖u (K + 1) - u K‖ + (B / δ) * (Δ (K + 1) - Δ (K + 1 + m)) := by
      intro m
      induction m with
      | zero =>
        refine ⟨by simpa using hr₀_sub (Metric.ball_subset_ball (by linarith) hK_ball), ?_⟩
        simp
      | succ m ih =>
        obtain ⟨hmU, hm_sum⟩ := ih
        have hΔ_nn : 0 ≤ Δ (K + 1 + m) := hΔ_nn_all (K + 1 + m)
        have hdist_K1 : ‖u (K + 1 + m) - u (K + 1)‖ ≤
            ∑ i ∈ Finset.range m, ‖u (K + 1 + i + 1) - u (K + 1 + i)‖ := by
          clear hmU hm_sum hΔ_nn
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ]
            have htri : ‖u (K + 1 + (m + 1)) - u (K + 1)‖ ≤
                ‖u (K + 1 + m) - u (K + 1)‖ + ‖u (K + 1 + m + 1) - u (K + 1 + m)‖ := by
              have heq : u (K + 1 + (m + 1)) - u (K + 1) =
                  (u (K + 1 + m) - u (K + 1)) + (u (K + 1 + m + 1) - u (K + 1 + m)) := by
                have : K + 1 + (m + 1) = K + 1 + m + 1 := by ring
                rw [this]; abel
              rw [heq]
              exact norm_add_le _ _
            linarith
        have hBδ_Δ : 0 ≤ (B / δ) * Δ (K + 1 + m) := mul_nonneg (div_nonneg hB.le hδ.le) hΔ_nn
        have hm_sum' : ∑ i ∈ Finset.range m, ‖u (K + 1 + i + 1) - u (K + 1 + i)‖ +
            ‖u (K + 1 + m) - u (K + m)‖ ≤
            ‖u (K + 1) - u K‖ + ((B / δ) * Δ (K + 1) - (B / δ) * Δ (K + 1 + m)) := by
          linarith [show (B / δ) * (Δ (K + 1) - Δ (K + 1 + m)) =
            (B / δ) * Δ (K + 1) - (B / δ) * Δ (K + 1 + m) by ring]
        have hstep_nn : 0 ≤ ‖u (K + 1 + m) - u (K + m)‖ := norm_nonneg _
        have hK_dist : dist (u K) u_star < r₀ / 4 := by simpa [Metric.mem_ball] using hK_ball
        have hsucc_ball : u (K + (m + 1)) ∈ Metric.ball u_star r₀ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have heq : u (K + (m + 1)) - u_star =
              (u (K + 1 + m) - u (K + 1)) + (u (K + 1) - u K) + (u K - u_star) := by
            have : K + (m + 1) = K + 1 + m := by ring
            rw [this]; abel
          rw [heq]
          have htri1 := norm_add_le ((u (K + 1 + m) - u (K + 1)) + (u (K + 1) - u K)) (u K - u_star)
          have htri2 := norm_add_le (u (K + 1 + m) - u (K + 1)) (u (K + 1) - u K)
          rw [dist_eq_norm] at hK_dist
          have hΔ1_nn : 0 ≤ (B / δ) * Δ (K + 1) :=
            mul_nonneg (div_nonneg hB.le hδ.le) (hΔ_nn_all (K + 1))
          linarith
        have hsuccU : u (K + (m + 1)) ∈ U := hr₀_sub hsucc_ball
        have hsuccU' : u (K + m + 1) ∈ U := by
          simpa [Nat.add_assoc] using hsuccU
        have hsucc_η : ψ (u (K + m + 1)) < ψ u_star + η :=
          lt_of_le_of_lt (hant (Nat.le_add_right K (m + 1))) hK_η
        have hstep_m := hkl_diff (K + m) hsuccU' hsucc_η
        have hidx1 : K + m + 1 = K + 1 + m := by ring
        have hidx2 : K + m + 2 = K + 1 + m + 1 := by ring
        rw [hidx1, hidx2] at hstep_m
        refine ⟨hsuccU, ?_⟩
        rw [Finset.sum_range_succ]
        have hidx3 : K + 1 + (m + 1) = K + 1 + m + 1 := by ring
        have hidx_trail : K + (m + 1) = K + 1 + m := by ring
        rw [hidx3, hidx_trail]
        have hexp_rhs : (B / δ) * (Δ (K + 1) - Δ (K + 1 + m)) +
            (B / δ) * (Δ (K + 1 + m) - Δ (K + 1 + m + 1)) =
            (B / δ) * (Δ (K + 1) - Δ (K + 1 + m + 1)) := by ring
        linarith
    have hsummable_tail : Summable (fun i : ℕ ↦ ‖u (K + 1 + i + 1) - u (K + 1 + i)‖) := by
      refine summable_of_sum_range_le (c := ‖u (K + 1) - u K‖ + (B / δ) * Δ (K + 1))
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      have hΔ_nn : 0 ≤ Δ (K + 1 + m) := hΔ_nn_all (K + 1 + m)
      have h1 := (hind m).2
      have h2 : 0 ≤ (B / δ) * Δ (K + 1 + m) := mul_nonneg (div_nonneg hB.le hδ.le) hΔ_nn
      have h3 : 0 ≤ ‖u (K + 1 + m) - u (K + m)‖ := norm_nonneg _
      have hexp : (B / δ) * (Δ (K + 1) - Δ (K + 1 + m)) =
          (B / δ) * Δ (K + 1) - (B / δ) * Δ (K + 1 + m) := by ring
      linarith
    have hcauchy_tail : CauchySeq (fun m : ℕ ↦ u (K + 1 + m)) := by
      refine cauchySeq_of_summable_dist ?_
      refine hsummable_tail.congr fun i ↦ ?_
      rw [dist_eq_norm, norm_sub_rev, show K + 1 + (i + 1) = K + 1 + i + 1 by ring]
    obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_tail
    have hu_full : Tendsto u atTop (nhds u_lim) := by
      rw [← tendsto_add_atTop_iff_nat (K + 1)]
      exact hu_lim.congr fun m ↦ congrArg u (by omega)
    have hlim_eq : u_lim = u_star := by
      have hsub := hu_full.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique hsub hφ_lim
    rwa [hlim_eq] at hu_full

/-- Subgradient relative error bound at `y = mmStep α lam τ a b x` for real variables (`𝕜 = ℝ`):
there exists `ξ ∈ limitingSubdiff F y` with `‖ξ‖ ≤ (τ⁻¹ + L) * ‖y - x‖` whenever `x, y ∈ B_r`. -/
theorem exists_limitingSubdiff_mmStep_le_real {n p : ℕ}
    {α lam τ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hτ0 : 0 < τ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    {r : ℝ} (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin p)}
    (hx_ball : x ∈ Metric.closedBall 0 r)
    (hy_ball : mmStep α lam τ a b x ∈ Metric.closedBall 0 r) :
    ∃ ξ ∈ VariationalAnalysis.limitingSubdiff
        (fun z : EuclideanSpace ℝ (Fin p) ↦ (huberPRObjective α lam a b z : EReal))
        (mmStep α lam τ a b x),
      ‖ξ‖ ≤ (τ⁻¹ + unifiedLipConst α r a) * ‖mmStep α lam τ a b x - x‖ := by
  set y := mmStep α lam τ a b x
  have hy_min : IsLocalMin (fun z ↦ huberPRMajorizer α lam a b τ z x) y :=
    Filter.Eventually.of_forall fun z ↦
      isGlobalMin_huberPRMajorizer_halfThreshVec hlam hτ0 α a b z x
  let q : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦
    huberPRLoss α a b x + 2 * ⟪huberPRGrad α a b x, z - x⟫_ℝ + (1 / (2 * τ)) * ‖z - x‖ ^ 2
  have hq_fderiv : HasFDerivAt q
      (innerSL ℝ ((2 : ℝ) • huberPRGrad α a b x + τ⁻¹ • (y - x))) y := by
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p) ↦
        huberPRLoss α a b x + 2 * ⟪huberPRGrad α a b x, z - x⟫_ℝ)
        ((2 : ℝ) • innerSL ℝ (huberPRGrad α a b x)) y := by
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪huberPRGrad α a b x, z - x⟫_ℝ)
          ((innerSL ℝ (huberPRGrad α a b x)).comp (ContinuousLinearMap.id ℝ _)) y :=
        (innerSL ℝ (huberPRGrad α a b x)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).sub_const x)
      exact (h1.const_mul 2).const_add (huberPRLoss α a b x)
    have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p) ↦ (1 / (2 * τ)) * ‖z - x‖ ^ 2)
        ((1 / (2 * τ)) • ((2 : ℕ) • innerSL ℝ (y - x))) y := by
      have h2 := (hasStrictFDerivAt_norm_sq (y - x)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const x)
      exact h2.const_mul (1 / (2 * τ))
    convert hlin.add hquad using 1
    ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, inner_add_left, inner_smul_left, conj_trivial]
    have h2τ : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτ0.ne'
    field_simp [hτ0.ne', h2τ]
  have hmaj_eq : (fun z ↦ (huberPRMajorizer α lam a b τ z x : EReal)) =
      fun z ↦ (q z : EReal) + (lam : EReal) * (halfNormPow z : EReal) := by
    funext z
    simp [huberPRMajorizer_def, q, RCLike.re_to_real, EReal.coe_add, EReal.coe_mul]
  have hy_min_ereal : IsLocalMin
      (fun z ↦ (q z : EReal) + (lam : EReal) * (halfNormPow z : EReal)) y := by
    rw [← hmaj_eq]
    exact hy_min.mono fun z hz ↦ EReal.coe_le_coe_iff.2 hz
  have hq_c1 : ContDiffAt ℝ 1 q y := by
    have hq_eq : q = fun z : EuclideanSpace ℝ (Fin p) ↦
        huberPRLoss α a b x + 2 * (innerSL ℝ (huberPRGrad α a b x)) (z - x) +
          (1 / (2 * τ)) * ‖z - x‖ ^ 2 := by
      funext z
      simp [q]
    have hq_smooth : ContDiff ℝ ⊤ q := by
      rw [hq_eq]
      refine (contDiff_const.add
        (contDiff_const.mul ((innerSL ℝ (huberPRGrad α a b x)).contDiff.comp
          (contDiff_id.sub contDiff_const)))).add
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
    exact (hq_smooth.of_le le_top).contDiffAt
  have hfermat := zero_mem_fderiv_add_smul_limitingSubdiff_of_isLocalMin
    hy_min_ereal hq_c1 hlam (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  rw [hq_fderiv.fderiv] at hfermat
  obtain ⟨ζ, hζ_mem, hζ_eq⟩ := hfermat
  have hf_fderiv : HasFDerivAt (huberPRLoss α a b)
      (innerSL ℝ ((2 : ℝ) • huberPRGrad α a b y)) y := by
    have hd := ((differentiable_huberPRLoss hα a b) y).hasFDerivAt
    convert hd using 1
    ext v
    rw [fderiv_huberPRLoss_real_apply hα a b y v, innerSL_apply_apply]
  have hsum_rule := limitingSubdiff_add_smul_eq
    ((contDiff_one_huberPRLoss hα a b).contDiffAt (x := y)) hlam
    (φ₂ := fun z : EuclideanSpace ℝ (Fin p) ↦ (halfNormPow z : EReal))
  have hloss_fderiv : fderiv ℝ (huberPRLoss α a b) y =
      innerSL ℝ ((2 : ℝ) • huberPRGrad α a b y) := hf_fderiv.fderiv
  have hmem_F : fderiv ℝ (huberPRLoss α a b) y + lam • ζ ∈
      VariationalAnalysis.limitingSubdiff
        (fun z : EuclideanSpace ℝ (Fin p) ↦ (huberPRObjective α lam a b z : EReal)) y := by
    have heqF : (fun z : EuclideanSpace ℝ (Fin p) ↦ (huberPRObjective α lam a b z : EReal)) =
        fun z ↦ (huberPRLoss α a b z : EReal) + (lam : EReal) * (halfNormPow z : EReal) := by
      funext z
      simp [huberPRObjective_def, EReal.coe_add, EReal.coe_mul]
    rw [heqF, hsum_rule]
    exact ⟨ζ, hζ_mem, rfl⟩
  refine ⟨fderiv ℝ (huberPRLoss α a b) y + lam • ζ, hmem_F, ?_⟩
  have hvec_eq : fderiv ℝ (huberPRLoss α a b) y + lam • ζ =
      innerSL ℝ ((2 : ℝ) • (huberPRGrad α a b y - huberPRGrad α a b x) - τ⁻¹ • (y - x)) := by
    have hlamζ : lam • ζ = -innerSL ℝ ((2 : ℝ) • huberPRGrad α a b x + τ⁻¹ • (y - x)) :=
      eq_neg_of_add_eq_zero_right hζ_eq
    rw [hloss_fderiv, hlamζ]
    ext v
    simp only [add_apply, neg_apply, innerSL_apply_apply, inner_sub_left, inner_add_left,
      inner_smul_left, conj_trivial]
    ring
  rw [hvec_eq]
  have hop := opNorm_innerSL_real_le
    ((2 : ℝ) • (huberPRGrad α a b y - huberPRGrad α a b x) - τ⁻¹ • (y - x))
  have hlip := norm_huberPRGrad_sub_le hα.le hr a b hy_ball hx_ball
  have htri := norm_sub_le ((2 : ℝ) • (huberPRGrad α a b y - huberPRGrad α a b x)) (τ⁻¹ • (y - x))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hτ0)] at htri
  have h2lip : 2 * ‖huberPRGrad α a b y - huberPRGrad α a b x‖ ≤
      unifiedLipConst α r a * ‖y - x‖ := by
    have h1 := mul_le_mul_of_nonneg_left hlip zero_le_two
    have hsum_eq : ∑ i : Fin n, (α * ‖a i‖ ^ 2 + 2 * r ^ 2 * ‖a i‖ ^ 4) =
        ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← Finset.sum_mul, hsum_eq] at h1
    rw [unifiedLipConst_def]
    calc 2 * ‖huberPRGrad α a b y - huberPRGrad α a b x‖
        ≤ 2 * (1 / (n : ℝ) * ((∑ i : Fin n,
            (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) * ‖y - x‖)) := h1
      _ = ((2 / (n : ℝ)) * ∑ i : Fin n,
            (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) * ‖y - x‖ := by ring
      _ ≤ ((4 / (n : ℝ)) * ∑ i : Fin n,
            (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) * ‖y - x‖ := by
          have hnn : 0 ≤ ((2 / (n : ℝ)) * ∑ i : Fin n,
              (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) * ‖y - x‖ := by
            refine mul_nonneg (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun i _ ↦ by positivity)) (norm_nonneg _)
          have h2eq : ((4 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) *
              ‖y - x‖ = 2 * (((2 / (n : ℝ)) * ∑ i : Fin n,
                (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) * ‖y - x‖) := by ring
          linarith
  linarith [show (τ⁻¹ + unifiedLipConst α r a) * ‖y - x‖ =
    unifiedLipConst α r a * ‖y - x‖ + τ⁻¹ * ‖y - x‖ by ring]

/-- **Theorem 5.5 (`\label{who-conv-u}`, real case $\mathbb{H} = \mathbb{R}$)**:
the whole sequence $\{\mathbf{x}^k\}$ generated by `Algorithm 1` converges to a vector
$\mathbf{x}^* \in S$ satisfying the fixed point inclusion
$x^*_j \in \chi_{2\lambda\tau^*}((\mathbf{x}^* - 2\tau^* g(\mathbf{x}^*))_j)$ for some
$\tau^* \in [\gamma\beta^{\overline{j}}, \gamma]$. -/
theorem tendsto_mmSeq_and_fixedPointInclusion_real {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ x_star ∈ sublevelSet α lam a b x₀,
      Tendsto (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀) atTop (nhds x_star) ∧
      ∃ τ_star ∈ Set.Icc
          (γ * β ^ armijoMaxIndex δ γ β
            (unifiedLipConst α (levelSetRadius α a (sublevelSet α lam a b x₀)) a))
          γ,
        0 < τ_star ∧
        ∀ j : Fin p,
          x_star j ∈ halfThreshSet (2 * lam * τ_star)
            ((x_star - (2 * τ_star : ℝ) • huberPRGrad α a b x_star) j) := by
  set xseq := mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀
  have hcomp := isCompact_sublevelSet hα.le hlam a b x₀
  obtain ⟨x_star, hx_star_mem, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (mmSeq_mem_sublevelSet hα hlam hδ hγ hβ0 hβ1 a b x₀)
  have hcl : MapClusterPt x_star atTop xseq :=
    (ClusterPt.of_le_nhds' hφ_lim inferInstance).mono (Filter.map_mono hφ_mono.tendsto_atTop)
  have hval_lim : Tendsto (fun k ↦ huberPRObjective α lam a b (xseq k)) atTop
      (nhds (huberPRObjective α lam a b x_star)) :=
    tendsto_huberPRObjective_mmSeq_of_mapClusterPt hα hlam hδ hγ hβ0 hβ1 a b x₀ x_star hcl
  obtain ⟨U, hU, η, hη_pos, c, hc_pos, ϱ, hϱ_mem, hkl⟩ :=
    exists_rat_exponent_subdiffKL_huberPRObjective_real hα a b x_star
  set r := levelSetRadius α a (sublevelSet α lam a b x₀)
  set L := unifiedLipConst α r a
  set τ_lo := γ * β ^ armijoMaxIndex δ γ β L
  have hr_nn : 0 ≤ r := levelSetRadius_nonneg hα.le hlam a b x₀
  have hτ_lo_pos : 0 < τ_lo := mul_pos hγ (pow_pos hβ0 _)
  have hB_pos : 0 < τ_lo⁻¹ + L := by
    have : 0 ≤ L := unifiedLipConst_nonneg hα.le r a
    positivity
  have hx_lim : Tendsto xseq atTop (nhds x_star) := by
    refine tendsto_of_sufficient_decrease_subdiffKL hδ hB_pos hη_pos hc_pos hϱ_mem hU
      (fun k ↦ ?_) (fun k ↦ ?_) hcl hval_lim hkl
    · linarith [huberPRObjective_mmSeq_succ_le hα hlam hδ hγ hβ0 hβ1 a b x₀ k]
    · have hxk_ball : xseq k ∈ Metric.closedBall 0 r :=
        sublevelSet_subset_closedBall_levelSetRadius hα.le hlam a b x₀
          (mmSeq_mem_sublevelSet hα hlam hδ hγ hβ0 hβ1 a b x₀ k)
      have hxk1_ball : xseq (k + 1) ∈ Metric.closedBall 0 r :=
        sublevelSet_subset_closedBall_levelSetRadius hα.le hlam a b x₀
          (mmSeq_mem_sublevelSet hα hlam hδ hγ hβ0 hβ1 a b x₀ (k + 1))
      have hτk_mem := mmStepSize_mem_Icc hα hlam hδ hγ hβ0 hβ1 a b x₀ k
      have hτk_pos : 0 < mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k :=
        lt_of_lt_of_le hτ_lo_pos hτk_mem.1
      obtain ⟨ξ, hξ_mem, hξ_norm⟩ := exists_limitingSubdiff_mmStep_le_real hα hlam hτk_pos a b
        hr_nn hxk_ball hxk1_ball
      refine ⟨ξ, hξ_mem, hξ_norm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
      have hinv_le : (mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k)⁻¹ ≤ τ_lo⁻¹ :=
        inv_anti₀ hτ_lo_pos hτk_mem.1
      linarith
  obtain ⟨τ_star, hτ_star_mem, hτ_star_pos, hfp⟩ :=
    mem_halfThreshSet_of_mapClusterPt hα hlam hδ hγ hβ0 hβ1 a b x₀ x_star hcl
  exact ⟨x_star, hx_star_mem, hx_lim, τ_star, hτ_star_mem, hτ_star_pos, hfp⟩

/-- Subgradient relative error bound for the real-lifted complex objective
`u ↦ huberPRObjective α lam a b (realToComplexVec u)` at `u^{k+1} = complexToRealVec x^{k+1}`. -/
theorem exists_limitingSubdiff_mmStep_le_complex_lift {n p : ℕ}
    {α lam τ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hτ0 : 0 < τ)
    (a : Fin n → EuclideanSpace ℂ (Fin p)) (b : Fin n → ℝ)
    {r : ℝ} (hr : 0 ≤ r) {x : EuclideanSpace ℂ (Fin p)}
    (hx_ball : x ∈ Metric.closedBall 0 r)
    (hy_ball : mmStep α lam τ a b x ∈ Metric.closedBall 0 r) :
    ∃ ξ ∈ VariationalAnalysis.limitingSubdiff
        (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
          (huberPRObjective α lam a b (realToComplexVec u) : EReal))
        (complexToRealVec (mmStep α lam τ a b x)),
      ‖ξ‖ ≤ (τ⁻¹ + unifiedLipConst α r a) *
        ‖complexToRealVec (mmStep α lam τ a b x) - complexToRealVec x‖ := by
  set y := mmStep α lam τ a b x
  let liftCLM : EuclideanSpace ℝ (Fin (p + p)) →L[ℝ] EuclideanSpace ℂ (Fin p) :=
    { toFun := realToComplexVec
      map_add' := fun u v ↦ by
        ext j; simp [realToComplexVec_apply, PiLp.add_apply, Complex.ext_iff]
      map_smul' := fun c u ↦ by
        ext j; simp [realToComplexVec_apply, PiLp.smul_apply, Complex.ext_iff]
      cont := by
        refine Isometry.continuous (Isometry.of_dist_eq fun u v ↦ ?_)
        rw [dist_eq_norm, dist_eq_norm, ← norm_complexToRealVec
          (realToComplexVec u - realToComplexVec v), complexToRealVec_sub,
          complexToRealVec_realToComplexVec, complexToRealVec_realToComplexVec] }
  have hl_symm : ∀ z : EuclideanSpace ℂ (Fin p), liftCLM (complexToRealVec z) = z :=
    realToComplexVec_complexToRealVec
  let q_lift : EuclideanSpace ℝ (Fin (p + p)) → ℝ := fun u ↦
    huberPRLoss α a b x + 2 * Complex.re ⟪huberPRGrad α a b x, liftCLM u - x⟫_ℂ +
      (1 / (2 * τ)) * ‖liftCLM u - x‖ ^ 2
  have hmaj_eq : (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
      (huberPRMajorizer α lam a b τ (liftCLM u) x : EReal)) =
      fun u ↦ (q_lift u : EReal) + (lam : EReal) * (halfNormPow (liftCLM u) : EReal) := by
    funext u
    simp [huberPRMajorizer_def, q_lift, EReal.coe_add, EReal.coe_mul]
  have hy_min : IsLocalMin
      (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
        (q_lift u : EReal) + (lam : EReal) * (halfNormPow (liftCLM u) : EReal))
      (complexToRealVec y) := by
    rw [← hmaj_eq]
    refine Filter.Eventually.of_forall fun u ↦ EReal.coe_le_coe_iff.2 ?_
    rw [hl_symm y]
    exact isGlobalMin_huberPRMajorizer_halfThreshVec hlam hτ0 α a b (liftCLM u) x
  have hq_fderiv : HasFDerivAt q_lift
      (innerSL ℝ (complexToRealVec ((2 : ℂ) • huberPRGrad α a b x + (τ⁻¹ : ℂ) • (y - x))))
      (complexToRealVec y) := by
    have hdiff_lift : ∀ u : EuclideanSpace ℝ (Fin (p + p)),
        liftCLM u - x = realToComplexVec (u - complexToRealVec x) := fun u ↦ by
      calc liftCLM u - x = liftCLM u - liftCLM (complexToRealVec x) := by rw [hl_symm x]
        _ = liftCLM (u - complexToRealVec x) := (liftCLM.map_sub u (complexToRealVec x)).symm
        _ = realToComplexVec (u - complexToRealVec x) := rfl
    have hsub_fderiv : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦ u - complexToRealVec x)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (p + p))))
        (complexToRealVec y) :=
      (hasFDerivAt_id (complexToRealVec y)).sub_const (complexToRealVec x)
    have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
        2 * Complex.re ⟪huberPRGrad α a b x, liftCLM u - x⟫_ℂ)
        (innerSL ℝ (complexToRealVec ((2 : ℂ) • huberPRGrad α a b x)))
        (complexToRealVec y) := by
      have heq_lin : (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
          2 * Complex.re ⟪huberPRGrad α a b x, liftCLM u - x⟫_ℂ) =
          fun u ↦ innerSL ℝ (complexToRealVec ((2 : ℂ) • huberPRGrad α a b x))
            (u - complexToRealVec x) := by
        funext u
        rw [hdiff_lift u, innerSL_apply_apply, ← real_inner_complexToRealVec,
          complexToRealVec_realToComplexVec, two_smul, complexToRealVec_add, inner_add_left]
        ring
      rw [heq_lin]
      convert (innerSL ℝ (complexToRealVec ((2 : ℂ) • huberPRGrad α a b x))).hasFDerivAt.comp
        (complexToRealVec y) hsub_fderiv using 1
      · rfl
      · exact (ContinuousLinearMap.comp_id
          (innerSL ℝ (complexToRealVec ((2 : ℂ) • huberPRGrad α a b x)))).symm
    have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
        (1 / (2 * τ)) * ‖liftCLM u - x‖ ^ 2)
        (innerSL ℝ (complexToRealVec ((τ⁻¹ : ℂ) • (y - x))))
        (complexToRealVec y) := by
      have heq_quad : (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
          (1 / (2 * τ)) * ‖liftCLM u - x‖ ^ 2) =
          fun u ↦ (1 / (2 * τ)) * ‖u - complexToRealVec x‖ ^ 2 := by
        funext u
        rw [hdiff_lift u, ← norm_complexToRealVec (realToComplexVec (u - complexToRealVec x)),
          complexToRealVec_realToComplexVec]
      rw [heq_quad]
      have hsq := ((hasStrictFDerivAt_norm_sq
        (complexToRealVec y - complexToRealVec x)).hasFDerivAt.comp
        (complexToRealVec y) hsub_fderiv).const_mul (1 / (2 * τ))
      convert hsq using 1
      · rfl
      · ext v
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
        have hinv_smul : ((τ⁻¹ : ℂ) • (y - x)) = ((τ⁻¹ : ℝ) : ℂ) • (y - x) := by
          rw [Complex.ofReal_inv]
        rw [hinv_smul, complexToRealVec_smul, complexToRealVec_sub, inner_smul_left, conj_trivial]
        have h2τ : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτ0.ne'
        field_simp [hτ0.ne', h2τ]
    have htot := (h1.add h2).const_add (huberPRLoss α a b x)
    convert htot using 1
    · funext u
      dsimp [q_lift]
      ring
    · ext v
      rw [add_apply, innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply,
        complexToRealVec_add, inner_add_left]
  have hq_c1 : ContDiffAt ℝ 1 q_lift (complexToRealVec y) := by
    have hq_eq : q_lift = fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
        huberPRLoss α a b x +
          (innerSL ℝ (complexToRealVec ((2 : ℂ) • huberPRGrad α a b x)))
            (u - complexToRealVec x) +
          (1 / (2 * τ)) * ‖u - complexToRealVec x‖ ^ 2 := by
      funext u
      have hdiff_u : liftCLM u - x = realToComplexVec (u - complexToRealVec x) := by
        calc liftCLM u - x = liftCLM u - liftCLM (complexToRealVec x) := by rw [hl_symm x]
          _ = liftCLM (u - complexToRealVec x) := (liftCLM.map_sub u (complexToRealVec x)).symm
          _ = realToComplexVec (u - complexToRealVec x) := rfl
      dsimp only [q_lift]
      rw [hdiff_u, innerSL_apply_apply, ← real_inner_complexToRealVec,
        complexToRealVec_realToComplexVec, two_smul, complexToRealVec_add, inner_add_left,
        ← norm_complexToRealVec (realToComplexVec (u - complexToRealVec x)),
        complexToRealVec_realToComplexVec]
      ring
    have hq_smooth : ContDiff ℝ ⊤ q_lift := by
      rw [hq_eq]
      refine (contDiff_const.add
        ((innerSL ℝ (complexToRealVec ((2 : ℂ) • huberPRGrad α a b x))).contDiff.comp
          (contDiff_id.sub contDiff_const))).add
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
    exact (hq_smooth.of_le le_top).contDiffAt
  have hfermat := zero_mem_fderiv_add_smul_limitingSubdiff_of_isLocalMin
    hy_min hq_c1 hlam (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  rw [hq_fderiv.fderiv] at hfermat
  obtain ⟨ζ, hζ_mem, hζ_eq⟩ := hfermat
  have hf_fderiv : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦ huberPRLoss α a b (liftCLM u))
      (innerSL ℝ (complexToRealVec ((2 : ℂ) • huberPRGrad α a b y)))
      (complexToRealVec y) := by
    have hbase : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦ huberPRLoss α a b (liftCLM u))
        ((fderiv ℝ (huberPRLoss α a b) y).comp liftCLM)
        (complexToRealVec y) := by
      have hc :=
        ((differentiable_huberPRLoss hα a b) (liftCLM (complexToRealVec y))).hasFDerivAt.comp
          (complexToRealVec y) liftCLM.hasFDerivAt
      rwa [hl_symm y] at hc
    convert hbase using 1
    ext v
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      fderiv_huberPRLoss_apply hα a b y (liftCLM v), RCLike.re_to_complex,
      ← real_inner_complexToRealVec, two_smul, complexToRealVec_add, inner_add_left]
    have hlv : complexToRealVec (liftCLM v) = v := complexToRealVec_realToComplexVec v
    rw [hlv]
    ring
  have hf_c1 : ContDiffAt ℝ 1
      (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦ huberPRLoss α a b (liftCLM u))
      (complexToRealVec y) := by
    have hcomp := (contDiff_one_huberPRLoss hα a b).comp (liftCLM.contDiff (n := 1))
    simpa [Function.comp_def] using hcomp.contDiffAt (x := complexToRealVec y)
  have hsum_rule := limitingSubdiff_add_smul_eq hf_c1 hlam
    (φ₂ := fun u : EuclideanSpace ℝ (Fin (p + p)) ↦ (halfNormPow (liftCLM u) : EReal))
  have hmem_F : fderiv ℝ (fun u ↦ huberPRLoss α a b (liftCLM u)) (complexToRealVec y) + lam • ζ ∈
      VariationalAnalysis.limitingSubdiff
        (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
          (huberPRObjective α lam a b (liftCLM u) : EReal))
        (complexToRealVec y) := by
    have heqF : (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
        (huberPRObjective α lam a b (liftCLM u) : EReal)) =
        fun u ↦ (huberPRLoss α a b (liftCLM u) : EReal) +
          (lam : EReal) * (halfNormPow (liftCLM u) : EReal) := by
      funext u
      simp [huberPRObjective_def, EReal.coe_add, EReal.coe_mul]
    rw [heqF, hsum_rule]
    exact ⟨ζ, hζ_mem, rfl⟩
  refine ⟨fderiv ℝ (fun u ↦ huberPRLoss α a b (liftCLM u)) (complexToRealVec y) + lam • ζ,
    hmem_F, ?_⟩
  have hvec_eq : fderiv ℝ (fun u ↦ huberPRLoss α a b (liftCLM u)) (complexToRealVec y) + lam • ζ =
      innerSL ℝ (complexToRealVec
        ((2 : ℂ) • (huberPRGrad α a b y - huberPRGrad α a b x) - (τ⁻¹ : ℂ) • (y - x))) := by
    have hlamζ : lam • ζ = -innerSL ℝ (complexToRealVec
        ((2 : ℂ) • huberPRGrad α a b x + (τ⁻¹ : ℂ) • (y - x))) :=
      eq_neg_of_add_eq_zero_right hζ_eq
    rw [hf_fderiv.fderiv, hlamζ]
    ext v
    simp only [add_apply, neg_apply, innerSL_apply_apply]
    have hdiff_vec : complexToRealVec
        ((2 : ℂ) • (huberPRGrad α a b y - huberPRGrad α a b x) - (τ⁻¹ : ℂ) • (y - x)) =
        complexToRealVec ((2 : ℂ) • huberPRGrad α a b y) -
          (complexToRealVec ((2 : ℂ) • huberPRGrad α a b x) +
            complexToRealVec ((τ⁻¹ : ℂ) • (y - x))) := by
      rw [smul_sub, ← sub_sub, complexToRealVec_sub, complexToRealVec_sub, sub_sub]
    rw [hdiff_vec, complexToRealVec_add, inner_sub_left, inner_add_left]
    ring
  rw [hvec_eq]
  have hop := opNorm_innerSL_real_le (complexToRealVec
    ((2 : ℂ) • (huberPRGrad α a b y - huberPRGrad α a b x) - (τ⁻¹ : ℂ) • (y - x)))
  rw [norm_complexToRealVec] at hop
  have hsub_norm : ‖y - x‖ = ‖complexToRealVec y - complexToRealVec x‖ := by
    rw [← norm_complexToRealVec (y - x), complexToRealVec_sub]
  rw [← hsub_norm]
  have hlip := norm_huberPRGrad_sub_le hα.le hr a b hy_ball hx_ball
  have htri := norm_sub_le ((2 : ℂ) • (huberPRGrad α a b y - huberPRGrad α a b x))
    ((τ⁻¹ : ℂ) • (y - x))
  rw [norm_smul, Complex.norm_ofNat, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hτ0] at htri
  have h2lip : 2 * ‖huberPRGrad α a b y - huberPRGrad α a b x‖ ≤
      unifiedLipConst α r a * ‖y - x‖ := by
    have h1 := mul_le_mul_of_nonneg_left hlip zero_le_two
    have hsum_eq : ∑ i : Fin n, (α * ‖a i‖ ^ 2 + 2 * r ^ 2 * ‖a i‖ ^ 4) =
        ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← Finset.sum_mul, hsum_eq] at h1
    rw [unifiedLipConst_def]
    calc 2 * ‖huberPRGrad α a b y - huberPRGrad α a b x‖
        ≤ 2 * (1 / (n : ℝ) * ((∑ i : Fin n,
            (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) * ‖y - x‖)) := h1
      _ = ((2 / (n : ℝ)) * ∑ i : Fin n,
            (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) * ‖y - x‖ := by ring
      _ ≤ ((4 / (n : ℝ)) * ∑ i : Fin n,
            (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) * ‖y - x‖ := by
          have hnn : 0 ≤ ((2 / (n : ℝ)) * ∑ i : Fin n,
              (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) * ‖y - x‖ := by
            refine mul_nonneg (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun i _ ↦ by positivity)) (norm_nonneg _)
          have h2eq : ((4 / (n : ℝ)) * ∑ i : Fin n, (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) *
              ‖y - x‖ = 2 * (((2 / (n : ℝ)) * ∑ i : Fin n,
                (α + 2 * r ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2) * ‖y - x‖) := by ring
          linarith
  linarith [show (τ⁻¹ + unifiedLipConst α r a) * ‖y - x‖ =
    unifiedLipConst α r a * ‖y - x‖ + τ⁻¹ * ‖y - x‖ by ring]

/-- **Theorem 5.5 (`\label{who-conv-u}`, complex case $\mathbb{H} = \mathbb{C}$)**:
the whole sequence $\{\mathbf{x}^k\}$ generated by `Algorithm 1` converges to a vector
$\mathbf{x}^* \in S$ satisfying the fixed point inclusion
$x^*_j \in \chi_{2\lambda\tau^*}((\mathbf{x}^* - 2\tau^* g(\mathbf{x}^*))_j)$ for some
$\tau^* \in [\gamma\beta^{\overline{j}}, \gamma]$. -/
theorem tendsto_mmSeq_and_fixedPointInclusion_complex {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace ℂ (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace ℂ (Fin p)) :
    ∃ x_star ∈ sublevelSet α lam a b x₀,
      Tendsto (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀) atTop (nhds x_star) ∧
      ∃ τ_star ∈ Set.Icc
          (γ * β ^ armijoMaxIndex δ γ β
            (unifiedLipConst α (levelSetRadius α a (sublevelSet α lam a b x₀)) a))
          γ,
        0 < τ_star ∧
        ∀ j : Fin p,
          x_star j ∈ halfThreshSet (2 * lam * τ_star)
            ((x_star - (2 * τ_star : ℂ) • huberPRGrad α a b x_star) j) := by
  set xseq := mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀
  have hcomp := isCompact_sublevelSet hα.le hlam a b x₀
  obtain ⟨x_star, hx_star_mem, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (mmSeq_mem_sublevelSet hα hlam hδ hγ hβ0 hβ1 a b x₀)
  have hcl : MapClusterPt x_star atTop xseq :=
    (ClusterPt.of_le_nhds' hφ_lim inferInstance).mono (Filter.map_mono hφ_mono.tendsto_atTop)
  have hval_lim : Tendsto (fun k ↦ huberPRObjective α lam a b (xseq k)) atTop
      (nhds (huberPRObjective α lam a b x_star)) :=
    tendsto_huberPRObjective_mmSeq_of_mapClusterPt hα hlam hδ hγ hβ0 hβ1 a b x₀ x_star hcl
  set useq : ℕ → EuclideanSpace ℝ (Fin (p + p)) := fun k ↦ complexToRealVec (xseq k)
  set u_star : EuclideanSpace ℝ (Fin (p + p)) := complexToRealVec x_star
  obtain ⟨U, hU, η, hη_pos, c, hc_pos, ϱ, hϱ_mem, hkl⟩ :=
    exists_rat_exponent_subdiffKL_huberPRObjective_complex_lift hα a b u_star
  set r := levelSetRadius α a (sublevelSet α lam a b x₀)
  set L := unifiedLipConst α r a
  set τ_lo := γ * β ^ armijoMaxIndex δ γ β L
  have hr_nn : 0 ≤ r := levelSetRadius_nonneg hα.le hlam a b x₀
  have hτ_lo_pos : 0 < τ_lo := mul_pos hγ (pow_pos hβ0 _)
  have hB_pos : 0 < τ_lo⁻¹ + L := by
    have : 0 ≤ L := unifiedLipConst_nonneg hα.le r a
    positivity
  have hlift_cont : Continuous (complexToRealVec (p := p)) := by
    refine Isometry.continuous (Isometry.of_dist_eq fun x y ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, ← norm_complexToRealVec (x - y), complexToRealVec_sub]
  have hcl_u : MapClusterPt u_star atTop useq :=
    (ClusterPt.of_le_nhds' ((hlift_cont.tendsto x_star).comp hφ_lim) inferInstance).mono
      (Filter.map_mono hφ_mono.tendsto_atTop)
  have hval_lim_u : Tendsto (fun k ↦ huberPRObjective α lam a b (realToComplexVec (useq k)))
      atTop (nhds (huberPRObjective α lam a b (realToComplexVec u_star))) := by
    simpa [useq, u_star, realToComplexVec_complexToRealVec] using hval_lim
  have hu_lim : Tendsto useq atTop (nhds u_star) := by
    refine tendsto_of_sufficient_decrease_subdiffKL hδ hB_pos hη_pos hc_pos hϱ_mem hU
      (fun k ↦ ?_) (fun k ↦ ?_) hcl_u hval_lim_u hkl
    · have hnorm_eq : ‖useq (k + 1) - useq k‖ = ‖xseq (k + 1) - xseq k‖ := by
        rw [← norm_complexToRealVec (xseq (k + 1) - xseq k), complexToRealVec_sub]
      simp only [useq, realToComplexVec_complexToRealVec, hnorm_eq]
      linarith [huberPRObjective_mmSeq_succ_le hα hlam hδ hγ hβ0 hβ1 a b x₀ k]
    · have hxk_ball : xseq k ∈ Metric.closedBall 0 r :=
        sublevelSet_subset_closedBall_levelSetRadius hα.le hlam a b x₀
          (mmSeq_mem_sublevelSet hα hlam hδ hγ hβ0 hβ1 a b x₀ k)
      have hxk1_ball : xseq (k + 1) ∈ Metric.closedBall 0 r :=
        sublevelSet_subset_closedBall_levelSetRadius hα.le hlam a b x₀
          (mmSeq_mem_sublevelSet hα hlam hδ hγ hβ0 hβ1 a b x₀ (k + 1))
      have hτk_mem := mmStepSize_mem_Icc hα hlam hδ hγ hβ0 hβ1 a b x₀ k
      have hτk_pos : 0 < mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k :=
        lt_of_lt_of_le hτ_lo_pos hτk_mem.1
      obtain ⟨ξ, hξ_mem, hξ_norm⟩ := exists_limitingSubdiff_mmStep_le_complex_lift hα hlam hτk_pos
        a b hr_nn hxk_ball hxk1_ball
      refine ⟨ξ, hξ_mem, hξ_norm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
      have hinv_le : (mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k)⁻¹ ≤ τ_lo⁻¹ :=
        inv_anti₀ hτ_lo_pos hτk_mem.1
      linarith
  have hx_lim : Tendsto xseq atTop (nhds x_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hu_lim ⊢
    refine hu_lim.congr fun k ↦ ?_
    rw [← norm_complexToRealVec (xseq k - x_star), complexToRealVec_sub]
  obtain ⟨τ_star, hτ_star_mem, hτ_star_pos, hfp⟩ :=
    mem_halfThreshSet_of_mapClusterPt hα hlam hδ hγ hβ0 hβ1 a b x₀ x_star hcl
  exact ⟨x_star, hx_star_mem, hx_lim, τ_star, hτ_star_mem, hτ_star_pos, hfp⟩

end Papers.arxiv_2505_23273
