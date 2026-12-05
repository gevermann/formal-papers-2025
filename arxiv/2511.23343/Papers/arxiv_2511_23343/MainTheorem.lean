module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.EntireGrowthOrder
public import PaperLib.Analysis.Complex.SchwarzFunction
public import PaperLib.Dynamics.Complex.WanderingDomain
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2511_23343.Parameters

import PaperLib.Analysis.Complex.AnalyticBoundaryExtension.Extension
import PaperLib.Analysis.Complex.WarschawskiApprox
import PaperLib.Dynamics.Complex.FatouJulia
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Group.Pointwise
import Papers.arxiv_2511_23343.InductiveStep
import Papers.arxiv_2511_23343.InductiveStepAux
import Papers.arxiv_2511_23343.OrderExtremes

/-!
# The Limiting Function and Main Theorem (`arXiv:2511.23343v1`, Section 5 & Theorem 1.1)

Formalizes Section 5 and Theorem 1.1 (`\label{thm:intro}`) of Adi Glücksam and Leticia
Pardo-Simón, *"Simply Connected Wandering Domains of Small Order Entire Functions"*
(`arXiv:2511.23343v1`), proved under standard Lean axioms.

## Main declarations

* `theorem_1_1_normalized`: for every normalized analytic domain `U` containing `0` and every
  `α ∈ (0, 1)`, constructs an entire function `f` of exact growth order `α` realizing `U` as a
  univalent wandering domain (`(5.1)`, `(5.2)`, Remark 5.1).
* `theorem_1_1`: full Theorem 1.1 (`\label{thm:intro}`) for any bounded simply connected domain
  `U ⊆ ℂ` with regular analytic boundary, obtained from `theorem_1_1_normalized` by translation
  conjugation.
* `corollary_all_orders`: the paper's all-orders Corollary (lines 98–99), combining `theorem_1_1`
  for `ρ ∈ (0, 1)` with `exists_wandering_domain_of_non_unit_order` for `ρ = 0`, `1 ≤ ρ < ∞`,
  and `ρ = ∞`.

## Source correspondence

Formalizes Section 5 (lines 1411–1473, equations `(5.1)`–`(5.3)` and Remark 5.1), Theorem 1.1
(lines 83–85), and Corollary 1.2 (lines 98–99) of `arXiv:2511.23343v1`.
-/

public section

namespace Papers.arxiv_2511_23343

open Bornology Complex Filter Metric Set Topology
open scoped Real

/-! ### 1. Scale, Limit, and Iterate-Convergence Helpers -/

private lemma doubleExpScaleSeq_tendsto_atTop (k₁ : ℕ) :
    Tendsto (doubleExpScaleSeq k₁) atTop atTop := by
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + k₁)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat k₁)
  exact (Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp hpow)).congr fun k ↦ by
    simp [doubleExpScaleSeq_apply]

private lemma collarRadius_doubleExpScaleSeq_succ (k₁ k : ℕ) :
    collarRadius (doubleExpScaleSeq k₁) (k + 1) =
      collarRadius (doubleExpScaleSeq k₁) k / 2 := by
  simp only [collarRadius_apply, doubleExpScaleSeq_apply, Real.log_exp]
  rw [show k + 1 + 1 + k₁ = (k + 1 + k₁) + 1 by omega, pow_succ]
  ring

private lemma three_pow_div_tau_lt_collarRadius_sq_div_sixteen {U : Set ℂ} {α : ℝ} {τ : ℕ → ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hs : ScaleEnv U α τ) {k : ℕ} (hk : 1 ≤ k) :
    (3 : ℝ) ^ k / τ k < collarRadius τ k ^ 2 / 16 := by
  have hτk_gt1 : 1 < τ k := one_lt_tau hs.admissible hk
  have hτk_pos : 0 < τ k := zero_lt_one.trans hτk_gt1
  have hτk1_gt1 : 1 < τ (k + 1) := one_lt_tau hs.admissible (by omega)
  have hτk1_pos : 0 < τ (k + 1) := zero_lt_one.trans hτk1_gt1
  have hlogk_pos : 0 < Real.log (τ k) := Real.log_pos hτk_gt1
  have hlogk1_pos : 0 < Real.log (τ (k + 1)) := Real.log_pos hτk1_gt1
  have hll_pos : 0 < Real.log (Real.log (τ (k + 1))) :=
    zero_lt_one.trans (one_lt_log_log_tau hs.admissible (by omega))
  have hc1 : 11 * Real.log (τ (k + 1)) ≤ τ k ^ (α / 7) := by
    have h := Real.log_le_log (pow_pos hτk1_pos 11)
      (((isAdmissibleScaleSeq_iff α τ).mp hs.admissible).2.2.1 k hk)
    rw [Real.log_pow, Real.log_exp] at h
    simpa using h
  have hrpow_le : τ k ^ (α / 7) ≤ τ k := by
    simpa using Real.rpow_le_rpow_of_exponent_le hτk_gt1.le (by linarith [hα.2] : α / 7 ≤ 1)
  have hll_le : Real.log (Real.log (τ (k + 1))) ≤ Real.log (τ k) :=
    Real.log_le_log hlogk1_pos (by linarith)
  have hinv_le : 1 / Real.log (τ k) ≤ collarRadius τ k := by
    rw [collarRadius_apply]
    exact one_div_le_one_div_of_le hll_pos hll_le
  have hinv_sq : 1 / Real.log (τ k) ^ 2 ≤ collarRadius τ k ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hinv_le 2
    rwa [one_div_pow] at h
  have h3log := (hs.three_log k hk).1
  have hρk_lt : collarRadius τ k < 1 / 16 :=
    (collarRadius_anti hs.admissible (Nat.zero_le k)).trans_lt hs.rho_small
  have hstep : (3 : ℝ) ^ k / τ k * Real.log (τ k) ^ 2 < 1 / 16 := h3log.trans hρk_lt
  have hdiv : (3 : ℝ) ^ k / τ k < (1 / 16) * (1 / Real.log (τ k) ^ 2) := by
    rw [mul_one_div, lt_div_iff₀ (sq_pos_of_pos hlogk_pos)]
    exact hstep
  exact hdiv.trans_le
    (by linarith [mul_le_mul_of_nonneg_left hinv_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)])

private lemma norm_sub_le_sum_Icc (g : ℕ → ℂ) {k m : ℕ} (hmk : k ≤ m) :
    ‖g m - g (k - 1)‖ ≤ ∑ ℓ ∈ Finset.Icc k m, ‖g ℓ - g (ℓ - 1)‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero => simp
  | succ d ih =>
    have hIcc : Finset.Icc k (k + (d + 1)) = insert (k + d + 1) (Finset.Icc k (k + d)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + d + 1 ∉ Finset.Icc k (k + d) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have htri := norm_add_le (g (k + d + 1) - g (k + d)) (g (k + d) - g (k - 1))
    rw [sub_add_sub_cancel] at htri
    have hsub : k + d + 1 - 1 = k + d := by omega
    rw [← Nat.add_assoc, hsub]
    exact htri.trans (add_le_add le_rfl ih)

private lemma exists_limit_of_cauchy_sequence {U : Set ℂ} {α : ℝ} {τ : ℕ → ℝ}
    (hs : ScaleEnv U α τ) (hτ_tend : Tendsto τ atTop atTop) {fSeq : ℕ → ℂ → ℂ}
    (hf_diff : ∀ k ≥ 1, Differentiable ℂ (fSeq k))
    (hf_sa : ∀ k ≥ 2, ∀ z ∈ closedBall (0 : ℂ) (2 * τ (k - 1) + 1),
      ‖fSeq k z - fSeq (k - 1) z‖ < 1 / τ (k + 1)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      TendstoLocallyUniformlyOn (fun k : ℕ ↦ fSeq (k + 1)) f atTop Set.univ ∧
      (∀ k ≥ 2, ∀ z ∈ closedBall (0 : ℂ) (2 * τ (k - 1) + 1),
        ‖f z - fSeq (k - 1) z‖ ≤ 2 / τ (k + 1)) := by
  have hτ1_gt2 : 2 < τ 1 := by linarith [hs.tau_gt_100 le_rfl]
  have htele : ∀ k ≥ 2, ∀ z ∈ closedBall (0 : ℂ) (2 * τ (k - 1) + 1), ∀ m ≥ k,
      ‖fSeq m z - fSeq (k - 1) z‖ < 2 / τ (k + 1) := by
    intro k hk z hz m hmk
    have hsum_bound := norm_sub_le_sum_Icc (fun ℓ ↦ fSeq ℓ z) hmk
    have hterm_lt : ∀ ℓ ∈ Finset.Icc k m, ‖fSeq ℓ z - fSeq (ℓ - 1) z‖ < 1 / τ (ℓ + 1) := by
      intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      have hz_ℓ : z ∈ closedBall (0 : ℂ) (2 * τ (ℓ - 1) + 1) := by
        rw [mem_closedBall_zero_iff] at hz ⊢
        linarith [tau_mono hs.admissible (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ ℓ - 1)]
      exact hf_sa ℓ (by omega) z hz_ℓ
    have hlt_sum : ∑ ℓ ∈ Finset.Icc k m, ‖fSeq ℓ z - fSeq (ℓ - 1) z‖ <
        ∑ ℓ ∈ Finset.Icc k m, 1 / τ (ℓ + 1) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hmk) hterm_lt
    exact (hsum_bound.trans_lt hlt_sum).trans
      (sum_Icc_inv_tau_lt hs.admissible hs.pow4 hτ1_gt2 (by omega) hmk)
  have hcauchy_pt : ∀ z : ℂ, CauchySeq (fun n : ℕ ↦ fSeq n z) := by
    intro z; rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK⟩ := (hτ_tend.eventually_ge_atTop (max ‖z‖ (2 / ε + 1))).exists_forall_of_atTop
    refine ⟨max K 2, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simpa using hε
    have hz_m : z ∈ closedBall (0 : ℂ) (2 * τ m + 1) := by
      rw [mem_closedBall_zero_iff]
      have h1 := (le_max_left ‖z‖ _).trans (hK m ((le_max_left K 2).trans hm))
      linarith [hs.tau_gt_100 (by omega : 1 ≤ m)]
    have hbd := htele (m + 1) (by omega) z (by simpa using hz_m) n (by omega)
    rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega] at hbd
    have hτ_big : 2 / ε < τ (m + 2) := by
      have h1 := (le_max_right ‖z‖ (2 / ε + 1)).trans (hK (m + 2) (by omega))
      linarith
    have hdiv_lt : 2 / τ (m + 2) < ε := by
      rw [div_lt_iff₀ (by linarith [hs.tau_gt_100 (by omega : 1 ≤ m + 2)])]
      have h2 := (div_lt_iff₀ hε).mp hτ_big
      linarith
    rw [dist_eq_norm, norm_sub_rev]
    exact hbd.trans hdiv_lt
  let f : ℂ → ℂ := fun z ↦ (cauchySeq_tendsto_of_complete (hcauchy_pt z)).choose
  have hf_tend : ∀ z : ℂ, Tendsto (fun n : ℕ ↦ fSeq n z) atTop (𝓝 (f z)) := fun z ↦
    (cauchySeq_tendsto_of_complete (hcauchy_pt z)).choose_spec
  have hf_bound : ∀ k ≥ 2, ∀ z ∈ closedBall (0 : ℂ) (2 * τ (k - 1) + 1),
      ‖f z - fSeq (k - 1) z‖ ≤ 2 / τ (k + 1) := by
    intro k hk z hz
    have hev : ∀ᶠ m in atTop, ‖fSeq m z - fSeq (k - 1) z‖ ≤ 2 / τ (k + 1) :=
      eventually_atTop.mpr ⟨k, fun m hm ↦ (htele k hk z hz m hm).le⟩
    exact le_of_tendsto (((hf_tend z).sub_const (fSeq (k - 1) z)).norm) hev
  have hf_loc : TendstoLocallyUniformlyOn (fun k : ℕ ↦ fSeq (k + 1)) f atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨N, hN⟩ := (hτ_tend.eventually_ge_atTop (max R (2 / ε + 1))).exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨max N 1, fun n hn z hz ↦ ?_⟩
    have hz_cb : z ∈ closedBall (0 : ℂ) (2 * τ (n + 1) + 1) := by
      rw [mem_closedBall_zero_iff]
      have h1 := mem_closedBall_zero_iff.mp (hKR hz)
      have h2 := (le_max_left R _).trans (hN (n + 1) (by omega))
      linarith [hs.tau_gt_100 (by omega : 1 ≤ n + 1)]
    have hbd := hf_bound (n + 2) (by omega) z (by simpa using hz_cb)
    have hτ_big : 2 / ε < τ (n + 3) := by
      linarith [(le_max_right R (2 / ε + 1)).trans (hN (n + 3) (by omega))]
    have hdiv_lt : 2 / τ (n + 3) < ε := by
      rw [div_lt_iff₀ (by linarith [hs.tau_gt_100 (by omega : 1 ≤ n + 3)])]
      linarith [(div_lt_iff₀ hε).mp hτ_big]
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 + 1 = n + 3 by omega] at hbd
    rw [dist_eq_norm]; exact hbd.trans_lt hdiv_lt
  have hf_diff_univ : DifferentiableOn ℂ f Set.univ :=
    hf_loc.differentiableOn
      (Eventually.of_forall fun k ↦ (hf_diff (k + 1) (by omega)).differentiableOn) isOpen_univ
  exact ⟨f, differentiableOn_univ.mp hf_diff_univ, hf_loc, hf_bound⟩

private lemma tendsto_iterate_of_tendstoLocallyUniformly {fSeq : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hf_cont : Continuous f) (hf_loc : TendstoLocallyUniformlyOn fSeq f atTop Set.univ)
    (n : ℕ) (z : ℂ) : Tendsto (fun m : ℕ ↦ (fSeq m)^[n] z) atTop (𝓝 (f^[n] z)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have hunif : TendstoUniformlyOn fSeq f atTop (closedBall (f^[n] z) 1) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hf_loc _
        (subset_univ _) (isCompact_closedBall _ _)
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 2) (half_pos hε)
    have h1 := (Metric.tendsto_nhds.mp ih) (min δ 1) (lt_min hδ_pos one_pos)
    have h2 := (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with m hm1 hm2
    have ha : dist (fSeq m ((fSeq m)^[n] z)) (f ((fSeq m)^[n] z)) < ε / 2 := by
      rw [dist_comm]; exact hm2 _ (mem_closedBall.mpr (hm1.trans_le (min_le_right _ _)).le)
    have hb := hδ (hm1.trans_le (min_le_left _ _))
    linarith [dist_triangle (fSeq m ((fSeq m)^[n] z)) (f ((fSeq m)^[n] z)) (f (f^[n] z))]

/-! ### 2. Normalized Main Theorem (Section 5) -/

/-- **Main theorem for normalized analytic domains (`arXiv:2511.23343v1`, Section 5):**
for every bounded simply connected domain `U ⊆ ℂ` containing `0` with regular analytic boundary
and every `α ∈ (0, 1)`, there exists an entire function `f` of exact growth order `α` for which
`U` is a wandering domain and every iterate `f^[n]` is univalent on `U`. -/
theorem theorem_1_1_normalized {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Complex.exactGrowthOrder f = (α : EReal) ∧
      Dynamics.DisjointIterateWanderingDomain f U ∧ ∀ n : ℕ, Set.InjOn (f^[n]) U := by
  obtain ⟨T_seq, _, hseq⟩ := exists_sequence_of_entire_functions hU hα true
  obtain ⟨T_env, _, henv⟩ := exists_scaleEnv_threshold hU hα
  obtain ⟨T_net, _, hnet_all⟩ := exists_threshold_boundaryNet hU α
  obtain ⟨k₁, hτ_adm, hτ1_gt⟩ :=
    exists_doubleExpScaleSeq_admissible hα (max T_seq (max T_env T_net))
  let τ : ℕ → ℝ := doubleExpScaleSeq k₁
  have hT_seq : T_seq < τ 1 := lt_of_le_of_lt (le_max_left _ _) hτ1_gt
  have hT_env : T_env < τ 1 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hτ1_gt
  have hT_net : T_net < τ 1 :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hτ1_gt
  have hs : ScaleEnv U α τ := henv τ hτ_adm hT_env
  have hnet := hnet_all τ hτ_adm hT_net
  have hτ_tend : Tendsto τ atTop atTop := doubleExpScaleSeq_tendsto_atTop k₁
  obtain ⟨fSeq, hf_diff, hf_sa, _, hf_sc1, hf_sc2, hf_sc3, _, hf_sd2, hf_se1, hf_se2, hf_rem51,
    C_g, hCg_pos, hf_growth⟩ := hseq τ hτ_adm hT_seq
  obtain ⟨f, hf_hol, hf_loc, hf_err⟩ := exists_limit_of_cauchy_sequence hs hτ_tend hf_diff hf_sa
  have hf_iter_tend : ∀ n : ℕ, ∀ z : ℂ,
      Tendsto (fun m : ℕ ↦ (fSeq (m + 1))^[n] z) atTop (𝓝 (f^[n] z)) :=
    fun n z ↦ tendsto_iterate_of_tendstoLocallyUniformly hf_hol.continuous hf_loc n z
  have hτ1_gt2 : 2 < τ 1 := by linarith [hs.tau_gt_100 le_rfl]
  -- Equation (5.2): attracting disc A = B(-τ₁, 3/4) captures closure A and f^[k+1](Q_k).
  let A : Set ℂ := Metric.ball (-(τ 1 : ℂ)) (3 / 4)
  have hf_maps_A : Set.MapsTo f (closure A) A := by
    intro z hz
    have hz_cl : z ∈ closedBall (-(τ 1 : ℂ)) (3 / 4) := by
      rwa [closure_ball (-(τ 1 : ℂ)) (by norm_num : (3 / 4 : ℝ) ≠ 0)] at hz
    have hz_cl1 : z ∈ closedBall (-(τ 1 : ℂ)) 1 :=
      closedBall_subset_closedBall (by norm_num) hz_cl
    have hz_cb : z ∈ closedBall (0 : ℂ) (2 * τ 1 + 1) := by
      rw [mem_closedBall_zero_iff]
      have htri := norm_le_norm_add_norm_sub' z (-(τ 1 : ℂ))
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg
        (by linarith [hs.tau_gt_100 le_rfl])] at htri
      linarith [mem_closedBall_iff_norm.mp hz_cl, hs.tau_gt_100 le_rfl]
    have h1 := hf_se1 z hz_cl1
    have h2 := hf_err 2 le_rfl z hz_cb
    have hτ1_100 := hs.tau_gt_100 le_rfl
    have hτ3_100 := hs.tau_gt_100 (by omega : 1 ≤ 3)
    have hinv1 : 1 / τ 1 < 1 / 100 := one_div_lt_one_div_of_lt (by norm_num) hτ1_100
    have hinv3 : 2 / τ 3 < 2 / 100 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have htri := norm_add_le (f z - fSeq 1 z) (fSeq 1 z - (-(τ 1 : ℂ)))
    rw [sub_add_sub_cancel] at htri
    rw [mem_ball, dist_eq_norm]
    linarith
  have hf_iter_A : ∀ {z : ℂ}, z ∈ A → ∀ m : ℕ, f^[m] z ∈ A := by
    intro z hz m
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hf_maps_A (subset_closure ih)
  have hf_net_A : ∀ k ≥ 1, ∀ a ∈ boundaryNet U τ k, f^[k + 1] a ∈ A := by
    intro k hk a ha
    have ha_fr : a ∈ frontier (collarDomain U τ k) := (hnet.2 k hk).2.1 (Finset.mem_coe.mpr ha)
    have ha_cl : a ∈ closure (collarDomain U τ k) := frontier_subset_closure ha_fr
    have ha_riem : ‖riemannMapInv U a‖ ≤ 1 + collarRadius τ k :=
      hs.norm_riemannMapInv_le hU k ha_cl
    have hρk_lt : collarRadius τ k < 1 := collarRadius_lt_one hs.admissible k
    have hfk_close : ‖f^[k] a - (fSeq (max 1 (k - 1)))^[k] a‖ < collarRadius τ k ^ 2 := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [show max 1 (1 - 1) = 1 by omega, Function.iterate_one, Function.iterate_one]
        have ha_cb : a ∈ closedBall (0 : ℂ) (2 * τ 1 + 1) := by
          rw [mem_closedBall_zero_iff]
          linarith [hs.norm_le_of_mem_closure_collarDomain hU 1 ha_cl,
            hs.four_domainLipConst_lt_tau le_rfl]
        have h1 := hf_err 2 le_rfl a ha_cb
        have h3 := three_pow_div_tau_lt_collarRadius_sq_div_sixteen hα hs le_rfl
        have hτ13 : τ 1 ≤ τ 3 := tau_mono hs.admissible le_rfl (by omega)
        have hdiv : 2 / τ 3 < (3 : ℝ) ^ 1 / τ 1 := by
          rw [pow_one, div_lt_div_iff₀ (by linarith [hs.tau_gt_100 (by omega : 1 ≤ 3)])
            (by linarith [hs.tau_gt_100 le_rfl])]
          nlinarith [hs.tau_gt_100 le_rfl]
        have hρ1_pos : 0 < collarRadius τ 1 ^ 2 := sq_pos_of_pos (collarRadius_pos hs.admissible 1)
        linarith
      · rw [show max 1 (k - 1) = k - 1 by omega]
        have hk1 : 1 ≤ k - 1 := by omega
        have hm_bd : ∀ m ≥ k,
            ‖(fSeq m)^[k] a - (fSeq (k - 1))^[k] a‖ ≤ collarRadius τ k ^ 2 / 8 := by
          intro m hmk
          have hdiff_prev :
              ‖(fSeq m)^[k - 1] a - (fSeq (k - 1))^[k - 1] a‖ <
                2 * (3 : ℝ) ^ (k - 1) / τ (k + 1) := by
            have h := hf_sc2 m (by omega) (k - 1) hk1 (by omega) (k - 1) hk1 (by omega) a
              (by simpa only [show k - 1 + 1 = k by omega] using ha_cl)
            simpa only [show k - 1 + 2 = k + 1 by omega] using h.1.trans h.2
          -- Derivative bound ‖deriv (fSeq (k - 1)) w‖ ≤ 2 near (fSeq (k - 1))^[k - 1] a
          let r_d : ℝ := collarRadius τ (k - 1) / 10 -
            ∑ ℓ ∈ Finset.Icc (k - 1) (k - 1), (3 : ℝ) ^ ℓ / τ (ℓ + 1)
          have h3_lt_k1 := hs.three_pow_div_tau_lt hk1
          have hτ_k1_pos : 0 < τ (k - 1) := by linarith [hs.tau_gt_100 hk1]
          have hτ_k_pos : 0 < τ k := by linarith [hs.tau_gt_100 hk]
          have hτ_k11_pos : 0 < τ (k + 1) := by linarith [hs.tau_gt_100 (by omega : 1 ≤ k + 1)]
          have hsum_d : ∑ ℓ ∈ Finset.Icc (k - 1) (k - 1), (3 : ℝ) ^ ℓ / τ (ℓ + 1) =
              (3 : ℝ) ^ (k - 1) / τ k := by
            simp only [Finset.Icc_self, Finset.sum_singleton, show k - 1 + 1 = k by omega]
          have hterm_k1 : (3 : ℝ) ^ (k - 1) / τ k ≤ (3 : ℝ) ^ (k - 1) / τ (k - 1) :=
            div_le_div_of_nonneg_left (by positivity) hτ_k1_pos
              (tau_mono hs.admissible hk1 (by omega))
          have hterm_k11 : (3 : ℝ) ^ (k - 1) / τ (k + 1) ≤ (3 : ℝ) ^ (k - 1) / τ (k - 1) :=
            div_le_div_of_nonneg_left (by positivity) hτ_k1_pos
              (tau_mono hs.admissible hk1 (by omega))
          have hrd_pos : 0 < r_d := by
            dsimp [r_d]; rw [hsum_d]; linarith [collarRadius_pos hs.admissible (k - 1)]
          have hmem_ball : (fSeq m)^[k - 1] a ∈ ball ((fSeq (k - 1))^[k - 1] a) r_d := by
            rw [mem_ball, dist_eq_norm]; refine hdiff_prev.trans ?_
            dsimp [r_d]; rw [hsum_d]
            have : 2 * (3 : ℝ) ^ (k - 1) / τ (k + 1) = 2 * ((3 : ℝ) ^ (k - 1) / τ (k + 1)) := by
              ring
            linarith [collarRadius_pos hs.admissible (k - 1)]
          have hderiv_le2 : ∀ w ∈ ball ((fSeq (k - 1))^[k - 1] a) r_d,
              ‖deriv (fSeq (k - 1)) w‖ ≤ 2 := fun w hw ↦ by
            have hsd := hf_sd2 (k - 1) hk1 (k - 1) hk1 le_rfl a
              (by simpa only [show k - 1 + 1 = k by omega] using ha_cl) w hw
            have hlog_lt := hs.log_pow_div_tau_lt (p := 3) le_rfl hk1
            have hsum_lt := hs.sum_inv_tau_lt_half_log (p := 3) (k := k - 1) hk1
            have htri := norm_add_le (deriv (fSeq (k - 1)) w - 1) 1
            rw [sub_add_cancel, norm_one] at htri
            have : Real.log (τ (k - 1)) ^ 3 / (2 * τ (k - 1)) =
                (Real.log (τ (k - 1)) ^ 3 / τ (k - 1)) / 2 := by ring
            linarith
          have hlip :=
            (convex_ball ((fSeq (k - 1))^[k - 1] a) r_d).norm_image_sub_le_of_norm_deriv_le
              (fun w _ ↦ hf_diff (k - 1) hk1 w) hderiv_le2 (mem_ball_self hrd_pos) hmem_ball
          have hiter_approx := iterate_approx_riemannMapInv hU hs hk2 hf_sc1
            (fun m' hm' _ j hj1 hjm ν hν1 hνj z hz ↦ (hf_sc2 m' hm' j hj1 hjm ν hν1 hνj z hz).1)
            (fun m' hm' _ z hz ↦ hf_sc3 m' hm' z hz) hk1 le_rfl
            (by simpa only [show k - 1 + 1 = k by omega] using ha_cl)
          have hprev_cb : (fSeq m)^[k - 1] a ∈ closedBall (0 : ℂ) (2 * τ (k - 1) + 1) := by
            rw [mem_closedBall_zero_iff]
            have h1 := norm_add_le ((fSeq m)^[k - 1] a - (fSeq (k - 1))^[k - 1] a)
              ((fSeq (k - 1))^[k - 1] a - (riemannMapInv U a + (τ (k - 1) : ℂ)))
            rw [sub_add_sub_cancel] at h1
            have h2 := norm_add_le ((fSeq m)^[k - 1] a - (riemannMapInv U a + (τ (k - 1) : ℂ)))
              (riemannMapInv U a + (τ (k - 1) : ℂ))
            rw [sub_add_cancel] at h2
            have h3 := norm_add_le (riemannMapInv U a) (τ (k - 1) : ℂ)
            rw [Complex.norm_real, Real.norm_of_nonneg hτ_k1_pos.le] at h3
            have hρk1_lt : collarRadius τ (k - 1) < 1 := collarRadius_lt_one hs.admissible (k - 1)
            have : 2 * (3 : ℝ) ^ (k - 1) / τ (k - 1) = 2 * ((3 : ℝ) ^ (k - 1) / τ (k - 1)) := by
              ring
            have : 2 * (3 : ℝ) ^ (k - 1) / τ (k + 1) = 2 * ((3 : ℝ) ^ (k - 1) / τ (k + 1)) := by
              ring
            linarith [hs.tau_gt_100 hk1]
          -- Telescope ‖fSeq m w - fSeq (k - 1) w‖ < 2 / τ (k + 1)
          have hstep_sa :
              ‖fSeq m ((fSeq m)^[k - 1] a) - fSeq (k - 1) ((fSeq m)^[k - 1] a)‖ <
                2 / τ (k + 1) := by
            set w_m : ℂ := (fSeq m)^[k - 1] a
            have hsum_b := norm_sub_le_sum_Icc (fun ℓ ↦ fSeq ℓ w_m) hmk
            have hlt_sum :
                ∑ ℓ ∈ Finset.Icc k m, ‖fSeq ℓ w_m - fSeq (ℓ - 1) w_m‖ <
                ∑ ℓ ∈ Finset.Icc k m, 1 / τ (ℓ + 1) :=
              Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hmk) fun ℓ hℓ ↦ by
                rw [Finset.mem_Icc] at hℓ
                have hw_ℓ : w_m ∈ closedBall (0 : ℂ) (2 * τ (ℓ - 1) + 1) := by
                  rw [mem_closedBall_zero_iff] at hprev_cb ⊢
                  linarith [tau_mono hs.admissible hk1 (by omega : k - 1 ≤ ℓ - 1)]
                exact hf_sa ℓ (by omega) _ hw_ℓ
            exact (hsum_b.trans_lt hlt_sum).trans
              (sum_Icc_inv_tau_lt hs.admissible hs.pow4 hτ1_gt2 (by omega) hmk)
          have htri := norm_add_le
            (fSeq m ((fSeq m)^[k - 1] a) - fSeq (k - 1) ((fSeq m)^[k - 1] a))
            (fSeq (k - 1) ((fSeq m)^[k - 1] a) - fSeq (k - 1) ((fSeq (k - 1))^[k - 1] a))
          rw [sub_add_sub_cancel] at htri
          have hiter_eq : ∀ g : ℂ → ℂ, g^[k] a = g (g^[k - 1] a) := fun g ↦ by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply']
          rw [hiter_eq (fSeq m), hiter_eq (fSeq (k - 1))]
          have h3pow_eq : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          have h3ge : (3 : ℝ) ≤ (3 : ℝ) ^ (k - 1) := by
            calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
              _ ≤ (3 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) hk1
          have hcomb : 2 / τ (k + 1) + 2 * (2 * (3 : ℝ) ^ (k - 1) / τ (k + 1)) ≤
              2 * ((3 : ℝ) ^ k / τ k) := by
            have h1 : 2 / τ (k + 1) + 2 * (2 * (3 : ℝ) ^ (k - 1) / τ (k + 1)) =
                (2 + 4 * (3 : ℝ) ^ (k - 1)) / τ (k + 1) := by ring
            have h2 : 2 + 4 * (3 : ℝ) ^ (k - 1) ≤ 2 * (3 : ℝ) ^ k := by linarith
            have hτ_le : τ k ≤ τ (k + 1) := tau_mono hs.admissible hk (by omega)
            rw [h1]
            calc (2 + 4 * (3 : ℝ) ^ (k - 1)) / τ (k + 1)
                ≤ (2 * (3 : ℝ) ^ k) / τ (k + 1) :=
                  div_le_div_of_nonneg_right h2 hτ_k11_pos.le
              _ ≤ (2 * (3 : ℝ) ^ k) / τ k :=
                  div_le_div_of_nonneg_left (by positivity) hτ_k_pos hτ_le
              _ = 2 * ((3 : ℝ) ^ k / τ k) := by ring
          have hsq_lt := three_pow_div_tau_lt_collarRadius_sq_div_sixteen hα hs hk
          linarith
        have hev : ∀ᶠ m in atTop,
            ‖(fSeq (m + 1))^[k] a - (fSeq (k - 1))^[k] a‖ ≤ collarRadius τ k ^ 2 / 8 :=
          eventually_atTop.mpr ⟨k, fun m hm ↦ hm_bd (m + 1) (by omega)⟩
        have hlim := le_of_tendsto (((hf_iter_tend k a).sub_const _).norm) hev
        have hρk_sq : 0 < collarRadius τ k ^ 2 := sq_pos_of_pos (collarRadius_pos hs.admissible k)
        linarith
    have hfk_se2 : fSeq k (f^[k] a) ∈ Metric.ball (-(τ 1 : ℂ)) (1 / 2) :=
      hf_se2 k hk a ha (mem_ball_iff_norm.mpr hfk_close)
    have hfk_cb : f^[k] a ∈ closedBall (0 : ℂ) (2 * τ k + 1) := by
      rw [mem_closedBall_zero_iff]
      have hρk_sq_lt1 : collarRadius τ k ^ 2 < 1 := by
        nlinarith [collarRadius_pos hs.admissible k]
      have hprev_approx :
          ‖(fSeq (max 1 (k - 1)))^[k] a - (riemannMapInv U a + (τ k : ℂ))‖ < 1 := by
        rcases eq_or_lt_of_le hk with rfl | hk2
        · rw [show max 1 (1 - 1) = 1 by omega, Function.iterate_one]
          have h1 := hf_sc1 a ha_cl
          have hτ2 : 100 < τ 2 := hs.tau_gt_100 (by omega)
          have hsq : 1 < τ 2 ^ 2 := by nlinarith
          exact h1.trans ((div_lt_one (by positivity)).mpr hsq)
        · rw [show max 1 (k - 1) = k - 1 by omega]
          have h1 := hf_sc3 (k - 1) (by omega) a
            (by simpa only [show k - 1 + 1 = k by omega] using ha_cl)
          rw [show k - 1 + 1 = k by omega] at h1
          exact h1.trans (by linarith [hs.three_pow_div_tau_lt hk])
      have htri1 := norm_add_le (f^[k] a - (fSeq (max 1 (k - 1)))^[k] a)
        ((fSeq (max 1 (k - 1)))^[k] a - (riemannMapInv U a + (τ k : ℂ)))
      rw [sub_add_sub_cancel] at htri1
      have htri2 := norm_add_le (f^[k] a - (riemannMapInv U a + (τ k : ℂ)))
        (riemannMapInv U a + (τ k : ℂ))
      rw [sub_add_cancel] at htri2
      have htri3 := norm_add_le (riemannMapInv U a) (τ k : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.tau_gt_100 hk])] at htri3
      linarith [hs.tau_gt_100 hk]
    have herr_k : ‖f (f^[k] a) - fSeq k (f^[k] a)‖ ≤ 2 / τ (k + 2) := by
      have h := hf_err (k + 1) (by omega) (f^[k] a) (by simpa using hfk_cb)
      simpa only [show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 2 by omega] using h
    have hinv_k2 : 2 / τ (k + 2) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by linarith [hs.tau_gt_100 (by omega : 1 ≤ k + 2)]) (by norm_num)]
      linarith [hs.tau_gt_100 (by omega : 1 ≤ k + 2)]
    rw [Function.iterate_succ_apply', mem_ball, dist_eq_norm]
    have htri := norm_add_le (f (f^[k] a) - fSeq k (f^[k] a)) (fSeq k (f^[k] a) - (-(τ 1 : ℂ)))
    rw [sub_add_sub_cancel] at htri
    linarith [mem_ball_iff_norm.mp hfk_se2]
  -- Iterate approximation on closure (collarDomain U τ (k + 1)) for all k ≥ 1
  have hf_iter_collar : ∀ k ≥ 1, ∀ z ∈ closure (collarDomain U τ (k + 1)),
      ‖f^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < 3 * (3 : ℝ) ^ k / τ k := by
    intro k hk z hz
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Function.iterate_one, pow_one]
      have hz1 : z ∈ closure (collarDomain U τ 1) :=
        hs.closure_collarDomain_mono hU (by omega : 1 ≤ 2) hz
      have hz_cb : z ∈ closedBall (0 : ℂ) (2 * τ 1 + 1) := by
        rw [mem_closedBall_zero_iff]
        linarith [hs.norm_le_of_mem_closure_collarDomain hU 1 hz1,
          hs.four_domainLipConst_lt_tau le_rfl]
      have h1 := hf_err 2 le_rfl z hz_cb
      have h2 := hf_sc1 z hz1
      have hτ1_pos : 0 < τ 1 := by linarith [hs.tau_gt_100 le_rfl]
      have hτ2_100 : 100 < τ 2 := hs.tau_gt_100 (by omega)
      have hτ3_pos : 0 < τ 3 := by linarith [hs.tau_gt_100 (by omega : 1 ≤ 3)]
      have h13 : 2 / τ 3 ≤ 2 / τ 1 :=
        div_le_div_of_nonneg_left (by norm_num) hτ1_pos (tau_mono hs.admissible le_rfl (by omega))
      have h21 : 1 / τ 2 ^ 2 < 1 / τ 1 := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) hτ1_pos]
        nlinarith [tau_mono hs.admissible le_rfl (by omega : 1 ≤ 2)]
      have htri := norm_add_le (f z - fSeq 1 z) (fSeq 1 z - (riemannMapInv U z + (τ 1 : ℂ)))
      rw [sub_add_sub_cancel] at htri
      have h3 : 2 / τ 1 + 1 / τ 1 = 3 / τ 1 := by ring
      have h3' : (3 : ℝ) / τ 1 < 3 * 3 / τ 1 := by
        rw [div_lt_div_iff₀ hτ1_pos hτ1_pos]; linarith
      linarith
    · have hm_sc2 : ∀ m ≥ k,
          ‖(fSeq m)^[k] z - (fSeq (k - 1))^[k] z‖ < 2 * (3 : ℝ) ^ k / τ (k + 1) := by
        intro m hmk
        have h := hf_sc2 m (by omega) (k - 1) (by omega) (by omega) k hk (by omega) z hz
        have h' := h.1.trans h.2
        rwa [show k - 1 + 2 = k + 1 by omega] at h'
      have hev : ∀ᶠ m in atTop,
          ‖(fSeq (m + 1))^[k] z - (fSeq (k - 1))^[k] z‖ ≤ 2 * (3 : ℝ) ^ k / τ (k + 1) :=
        eventually_atTop.mpr ⟨k, fun m hm ↦ (hm_sc2 (m + 1) (by omega)).le⟩
      have hlim := le_of_tendsto (((hf_iter_tend k z).sub_const _).norm) hev
      have hz_k : z ∈ closure (collarDomain U τ k) :=
        hs.closure_collarDomain_mono hU (by omega : k ≤ k + 1) hz
      have hsc3_k := hf_sc3 (k - 1) (by omega) z
        (by simpa only [show k - 1 + 1 = k by omega] using hz_k)
      rw [show k - 1 + 1 = k by omega] at hsc3_k
      have hτ_le : τ k ≤ τ (k + 1) := tau_mono hs.admissible hk (by omega)
      have hτk_pos : 0 < τ k := by linarith [hs.tau_gt_100 hk]
      have hdiv_le : 2 * (3 : ℝ) ^ k / τ (k + 1) ≤ 2 * (3 : ℝ) ^ k / τ k :=
        div_le_div_of_nonneg_left (by positivity) hτk_pos hτ_le
      have htri := norm_add_le (f^[k] z - (fSeq (k - 1))^[k] z)
        ((fSeq (k - 1))^[k] z - (riemannMapInv U z + (τ k : ℂ)))
      rw [sub_add_sub_cancel] at htri
      have hsum_eq : 2 * (3 : ℝ) ^ k / τ k + (3 : ℝ) ^ k / τ k = 3 * (3 : ℝ) ^ k / τ k := by ring
      linarith
  -- Iterate bounds on U: ‖f^[k] z - τ k‖ < 2 for all k ≥ 1 and z ∈ U
  have hf_iter_U : ∀ k ≥ 1, ∀ z ∈ U, ‖f^[k] z - (τ k : ℂ)‖ < 2 := by
    intro k hk z hz
    have hz_cl : z ∈ closure (collarDomain U τ (k + 1)) :=
      subset_closure (subset_collarDomain hU hs.admissible (k + 1) hz)
    have h1 := hf_iter_collar k hk z hz_cl
    have hsmall : 3 * (3 : ℝ) ^ k / τ k < 1 := by
      have h3 := hs.three_pow_div_tau_lt hk
      have hρ := collarRadius_lt_one hs.admissible k
      have : 3 * (3 : ℝ) ^ k / τ k = 3 * ((3 : ℝ) ^ k / τ k) := by ring
      linarith
    have hriem_lt : ‖riemannMapInv U z‖ < 1 := by
      obtain ⟨w, hw, rfl⟩ := (bijOn_riemannMapExt_unitBall hU).2.2 hz
      have hw_ext : w ∈ ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
        ball_subset_ball (by linarith [riemannExtRadius_pos hU]) hw
      rw [riemannMapInv_leftInv hU hw_ext]
      exact mem_ball_zero_iff.mp hw
    have htri := norm_add_le (f^[k] z - (riemannMapInv U z + (τ k : ℂ))) (riemannMapInv U z)
    rw [show f^[k] z - (riemannMapInv U z + (τ k : ℂ)) + riemannMapInv U z =
      f^[k] z - (τ k : ℂ) by ring] at htri
    linarith
  have hf_iter_U_lo : ∀ k ≥ 1, ∀ z ∈ U, τ k - 2 < ‖f^[k] z‖ := by
    intro k hk z hz
    have h := hf_iter_U k hk z hz
    have htri := norm_sub_norm_le (τ k : ℂ) (f^[k] z)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.tau_gt_100 hk]),
      norm_sub_rev] at htri
    linarith
  -- Locally uniform escape on U
  have hcob : Dynamics.TendstoLocallyUniformlyCoboundedOn (fun n : ℕ ↦ f^[n]) U := by
    rw [Dynamics.tendstoLocallyUniformlyCoboundedOn_iff]
    intro K hKU _ M
    obtain ⟨N, hN⟩ := (hτ_tend.eventually_ge_atTop (M + 2)).exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨max N 1, fun n hn z hz ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    linarith [hf_iter_U_lo n hn1 z (hKU hz), hN n ((le_max_left N 1).trans hn)]
  -- Frontier lies in the Julia set
  have hfr_julia : frontier U ⊆ Dynamics.juliaSet f := by
    intro ζ hζ
    rw [Dynamics.mem_juliaSet_iff, Dynamics.mem_fatouSet_iff]
    rintro ⟨V, hVo, _, hζV, hVn⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVo ζ hζV
    obtain ⟨z₀, hz₀_U, hz₀_ball⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hζ) r hr_pos
    have hz₀_V : z₀ ∈ V := hr_sub (by rwa [mem_ball, dist_comm])
    obtain ⟨k, hk1, a, ha, ha_dist⟩ :=
      frontier_accum_of_boundaryNet_dense hU hs.admissible hnet.1
        (fun j hj ↦ (hnet.2 j hj).2.2.2.2) hζ hr_pos 1 le_rfl
    have ha_V : a ∈ V := hr_sub (mem_ball_iff_norm.mpr ha_dist)
    have ha_fk1_A : f^[k + 1] a ∈ A := hf_net_A k hk1 a ha
    obtain ⟨φ, hφ_mono, ⟨h, _, hh_conv⟩ | hV_cob⟩ := hVn (fun n ↦ f^[n]) fun n ↦ ⟨n, rfl⟩
    · have hcomp := (hh_conv.tendsto_at hz₀_V).norm
      have hbd : ∀ᶠ m in atTop, ‖h z₀‖ + 1 ≤ ‖f^[φ m] z₀‖ := by
        obtain ⟨N, hN⟩ := (hτ_tend.eventually_ge_atTop (‖h z₀‖ + 3)).exists_forall_of_atTop
        refine (hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop (max N 1))).mono fun m hm ↦ ?_
        have hφ1 : 1 ≤ φ m := (le_max_right N 1).trans hm
        linarith [hf_iter_U_lo (φ m) hφ1 z₀ hz₀_U, hN (φ m) ((le_max_left N 1).trans hm)]
      linarith [ge_of_tendsto hcomp hbd]
    · have ha_bdd : ∀ m ≥ k + 1, ‖f^[m] a‖ ≤ τ 1 + 3 / 4 := fun m hm ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [add_comm, Function.iterate_add_apply]
        have hmem := hf_iter_A ha_fk1_A d
        have htri := norm_add_le (f^[d] (f^[k + 1] a) - (-(τ 1 : ℂ))) (-(τ 1 : ℂ))
        rw [sub_add_cancel, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hs.tau_gt_100 le_rfl])] at htri
        linarith [mem_ball_iff_norm.mp hmem]
      have hcob_a := hV_cob {a} (singleton_subset_iff.mpr ha_V) isCompact_singleton (τ 1 + 1)
      obtain ⟨N, hN⟩ := hcob_a.exists_forall_of_atTop
      let m : ℕ := max N (k + 1)
      have hm_le : k + 1 ≤ φ m := (le_max_right N (k + 1)).trans (hφ_mono.id_le m)
      linarith [hN m (le_max_left _ _) a rfl, ha_bdd (φ m) hm_le]
  have hfc : Dynamics.PlanarFatouComponent f U :=
    Dynamics.planarFatouComponent_of_tendstoLocallyUniformlyCoboundedOn hf_hol
      ((isNormalizedAnalyticDomain_iff U).mp hU).1 hU.isConnected hcob hfr_julia
  -- Pairwise disjointness of forward images f^[m] '' U
  have hdisj : Pairwise fun m n : ℕ ↦ Disjoint (f^[m] '' U) (f^[n] '' U) := by
    have hdisj_lt : ∀ {m n : ℕ}, m < n → Disjoint (f^[m] '' U) (f^[n] '' U) := by
      intro m n hmn; rw [disjoint_left]; rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
      have hn1 : 1 ≤ n := by omega
      have hlo := heq ▸ hf_iter_U_lo n hn1 z₂ hz₂
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
      · simp only [Function.iterate_zero, id_eq] at hlo
        have hz₁_bd := hs.norm_le_of_mem_closure_collarDomain hU 0
          (subset_closure (subset_collarDomain hU hs.admissible 0 hz₁))
        linarith [hs.four_domainLipConst_lt_tau le_rfl, tau_mono hs.admissible le_rfl hn1,
          hs.tau_gt_100 le_rfl]
      · have hhi_m : ‖f^[m] z₁‖ < τ m + 2 := by
          have htri := norm_add_le (f^[m] z₁ - (τ m : ℂ)) (τ m : ℂ)
          rw [sub_add_cancel, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hs.tau_gt_100 hm1])] at htri
          linarith [hf_iter_U m hm1 z₁ hz₁]
        have hpow4 := hs.pow4 m hm1
        have hτ_mn := tau_mono hs.admissible (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ n)
        have hτm_100 := hs.tau_gt_100 hm1
        have hsq : 10000 < τ m ^ 2 := by nlinarith
        have h4_eq : τ m ^ 4 = τ m ^ 2 * τ m ^ 2 := by ring
        nlinarith
    exact fun m n hne ↦ (lt_or_gt_of_ne hne).elim hdisj_lt fun h ↦ (hdisj_lt h).symm
  have hwd : Dynamics.DisjointIterateWanderingDomain f U :=
    Dynamics.disjointIterateWanderingDomain_iff.mpr ⟨hfc, hdisj⟩
  -- Univalence of every iterate f^[n] on U
  have hinj : ∀ n : ℕ, Set.InjOn (f^[n]) U := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0; · simp
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hsub : ball (0 : ℂ) (1 + collarRadius τ (n + 1)) ⊆
        ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
      ball_subset_ball (by
        linarith [collarRadius_anti hs.admissible (Nat.zero_le (n + 1)), hs.rho_ext,
          riemannExtRadius_pos hU])
    have hF_diff : DifferentiableOn ℂ (f^[n] ∘ riemannMapExt U)
        (ball (0 : ℂ) (1 + collarRadius τ (n + 1))) :=
      (hf_hol.iterate n).differentiableOn.comp ((differentiableOn_riemannMapExt hU).mono hsub)
        (mapsTo_univ _ _)
    have hF_approx : ∀ w ∈ ball (0 : ℂ) (1 + collarRadius τ (n + 1)),
        ‖(f^[n] ∘ riemannMapExt U) w - (w + (τ n : ℂ))‖ <
          ((1 + collarRadius τ (n + 1)) - 1) / 2 := fun w hw ↦ by
      have h1 := hf_iter_collar n hn1 (riemannMapExt U w)
        (subset_closure (collarDomain_apply U τ (n + 1) ▸ mem_image_of_mem _ hw))
      rw [riemannMapInv_leftInv hU (hsub hw)] at h1
      have hhalf := collarRadius_doubleExpScaleSeq_succ k₁ n
      have h3 := hs.three_pow_div_tau_lt hn1
      have : 3 * (3 : ℝ) ^ n / τ n = 3 * ((3 : ℝ) ^ n / τ n) := by ring
      dsimp only [Function.comp_apply]; linarith [collarRadius_pos hs.admissible n]
    have hG_inj : Set.InjOn (f^[n] ∘ riemannMapExt U) (closedBall (0 : ℂ) 1) :=
      Complex.injOn_closedBall_of_norm_sub_affine_lt_half zero_lt_one
        (by linarith [collarRadius_pos hs.admissible (n + 1)]) hF_diff hF_approx
    intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨w₁, hw₁, rfl⟩ := (bijOn_riemannMapExt_unitBall hU).2.2 hz₁
    obtain ⟨w₂, hw₂, rfl⟩ := (bijOn_riemannMapExt_unitBall hU).2.2 hz₂
    exact congrArg (riemannMapExt U)
      (hG_inj (ball_subset_closedBall hw₁) (ball_subset_closedBall hw₂) heq)
  -- Exact growth order: exactGrowthOrder f = α
  have hord_le : Complex.exactGrowthOrder f ≤ (α : EReal) := by
    refine (Complex.exactGrowthOrder_le_of_eventually_maxModulus_le_exp hf_hol hα.1.le
      (by positivity : 0 < C_g + 1) ?_).2
    refine eventually_atTop.mpr ⟨2 * τ 1 + 1, fun R hR ↦ ?_⟩
    have hR_pos : 0 < R := by linarith [hs.tau_gt_100 le_rfl]
    have hR_ge1 : 1 ≤ R := by linarith [hs.tau_gt_100 le_rfl]
    have hex : ∃ k : ℕ, 1 ≤ k ∧ R ≤ 2 * τ k := by
      obtain ⟨N, hN⟩ := (hτ_tend.eventually_ge_atTop R).exists_forall_of_atTop
      exact ⟨max N 1, le_max_right _ _, by
        linarith [hN (max N 1) (le_max_left _ _), hs.tau_gt_100 (le_max_right N 1)]⟩
    classical
    let k : ℕ := Nat.find hex
    have hk_spec : 1 ≤ k ∧ R ≤ 2 * τ k := Nat.find_spec hex
    have hk2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by omega
      rw [hk1] at hk_spec; linarith
    have hprev_lt : 2 * τ (k - 1) < R := by
      by_contra hge; exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, le_of_not_gt hge⟩
    rw [Complex.maxModulus_le_iff hf_hol.continuous hR_pos.le]; intro z hz
    have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have hfk_bd : ‖fSeq k z‖ ≤ Real.exp (C_g * R ^ α) := hzn ▸ hf_growth k hk2 z (by linarith)
    have herr := hf_err (k + 1) (by omega) z
      (by rw [mem_closedBall_zero_iff, hzn, show k + 1 - 1 = k by omega]; linarith)
    rw [show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 2 by omega] at herr
    have herr_lt1 : 2 / τ (k + 2) < 1 := by
      rw [div_lt_one (by linarith [hs.tau_gt_100 (by omega : 1 ≤ k + 2)])]
      linarith [hs.tau_gt_100 (by omega : 1 ≤ k + 2)]
    have hexp_ge1 : 1 ≤ Real.exp (C_g * R ^ α) :=
      Real.one_le_exp (mul_nonneg hCg_pos.le (Real.rpow_nonneg hR_pos.le α))
    have htri := norm_add_le (f z - fSeq k z) (fSeq k z); rw [sub_add_cancel] at htri
    have hlog2 : Real.log 2 < 1 := by
      linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
    have hrpow_ge1 : 1 ≤ R ^ α := Real.one_le_rpow hR_ge1 hα.1.le
    calc ‖f z‖ ≤ 2 * Real.exp (C_g * R ^ α) := by linarith
      _ = Real.exp (Real.log 2 + C_g * R ^ α) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp ((C_g + 1) * R ^ α) := Real.exp_le_exp.mpr (by nlinarith)
  have hord_ge : (α : EReal) ≤ Complex.exactGrowthOrder f := by
    let d : ℝ := (1 / 2 : ℝ) ^ (1 / α) * (1 / 2)
    have hd_pos : 0 < d := by dsimp [d]; positivity
    refine Complex.le_exactGrowthOrder_of_maxModulus_ge_seq hα.1 (by norm_num : (0 : ℝ) < 1 / 2)
      hd_pos hτ_tend (eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩)
    have hτk_pos : 0 < τ k := by linarith [hs.tau_gt_100 (by omega : 1 ≤ k)]
    have hrem := hf_rem51 rfl k hk
    have hcb : -(τ k : ℂ) ∈ closedBall (0 : ℂ) (2 * τ k + 1) := by
      rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτk_pos.le]
      linarith
    have herr := hf_err (k + 1) (by omega) (-(τ k : ℂ)) (by simpa using hcb)
    rw [show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 2 by omega] at herr
    have hinv1 : 1 / τ (k + 1) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by linarith [hs.tau_gt_100 (by omega : 1 ≤ k + 1)]) (by norm_num)]
      linarith [hs.tau_gt_100 (by omega : 1 ≤ k + 1)]
    have hinv2 : 2 / τ (k + 2) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by linarith [hs.tau_gt_100 (by omega : 1 ≤ k + 2)]) (by norm_num)]
      linarith [hs.tau_gt_100 (by omega : 1 ≤ k + 2)]
    set E : ℝ := Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α)
    have hE_ge1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have htri := norm_add_le (f (-(τ k : ℂ)) - fSeq k (-(τ k : ℂ)))
      (fSeq k (-(τ k : ℂ)) - ((-E : ℝ) : ℂ))
    rw [sub_add_sub_cancel] at htri
    have hrev := norm_sub_norm_le ((-E : ℝ) : ℂ) (f (-(τ k : ℂ)))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by linarith), norm_sub_rev] at hrev
    have hpow_eq : (d * τ k) ^ α = (1 / 2 : ℝ) * (τ k / 2) ^ α := by
      dsimp only [d]
      rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        show 1 / α * α = 1 by field_simp [hα.1.ne'], Real.rpow_one]
      ring_nf
    have hle_max : ‖f (-(τ k : ℂ))‖ ≤ Complex.maxModulus f (τ k) := by
      have h := Complex.norm_le_maxModulus_self hf_hol.continuous (-(τ k : ℂ))
      rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at h
    rw [hpow_eq]; linarith
  exact ⟨f, hf_hol, le_antisymm hord_le hord_ge, hwd, hinj⟩

/-! ### 3. Translation Invariance and Full Theorem 1.1 -/

private lemma isRegularAnalyticCurve_translate {Γ : Set ℂ}
    (hΓ : Complex.IsRegularAnalyticCurve Γ) (z₀ : ℂ) :
    Complex.IsRegularAnalyticCurve ((fun z : ℂ ↦ z - z₀) '' Γ) := by
  rw [Complex.isRegularAnalyticCurve_def] at hΓ ⊢
  rintro _ ⟨z₁, hz₁, rfl⟩
  obtain ⟨r, V, φ, hr, hVo, hz₁V, hφ_diff, hφ0, hφ_deriv, hφ_bij, hφ_eq⟩ := hΓ z₁ hz₁
  let e : ℂ ≃ₜ ℂ := Homeomorph.subRight z₀
  refine ⟨r, e '' V, fun w ↦ φ w - z₀, hr, e.isOpenMap V hVo, ⟨z₁, hz₁V, rfl⟩,
    hφ_diff.sub (differentiableOn_const z₀), by simp [hφ0], ?_, ?_, ?_⟩
  · simpa [deriv_sub_const] using hφ_deriv
  · refine ⟨fun w hw ↦ ⟨φ w, hφ_bij.1 hw, rfl⟩,
      fun w₁ hw₁ w₂ hw₂ h ↦ hφ_bij.2.1 hw₁ hw₂ (sub_left_inj.mp h), ?_⟩
    rintro _ ⟨y, hyV, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hφ_bij.2.2 hyV
    exact ⟨w, hw, rfl⟩
  · have h_inter : e '' V ∩ e '' Γ = e '' (V ∩ Γ) := (Set.image_inter e.injective).symm
    change e '' V ∩ e '' Γ = (e ∘ φ) '' (ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0})
    rw [h_inter, hφ_eq, Set.image_comp]

private lemma isNormalizedAnalyticDomain_translate {U : Set ℂ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUs : IsSimplyConnected U)
    (hUa : Complex.IsRegularAnalyticCurve (frontier U)) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    IsNormalizedAnalyticDomain ((fun z : ℂ ↦ z - z₀) '' U) := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.subRight z₀
  change IsNormalizedAnalyticDomain (e '' U)
  rw [isNormalizedAnalyticDomain_iff]
  refine ⟨e.isOpenMap U hUo, ?_, (e.isSimplyConnected_image).mpr hUs, ?_, ⟨z₀, hz₀, sub_self z₀⟩⟩
  · obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : ℂ)
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := R + ‖z₀‖)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff]
    have htri := norm_sub_le z z₀
    have hzR := mem_closedBall_zero_iff.mp (hR hz)
    exact htri.trans (add_le_add hzR le_rfl)
  · rw [← e.image_frontier U]
    exact isRegularAnalyticCurve_translate hUa z₀

private lemma exactGrowthOrder_translate_conj_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z₀ : ℂ) :
    Complex.exactGrowthOrder (fun z : ℂ ↦ f (z - z₀) + z₀) ≤ Complex.exactGrowthOrder f := by
  let g : ℂ → ℂ := fun z ↦ f (z - z₀) + z₀
  have hg : Differentiable ℂ g := (hf.comp (differentiable_id.sub_const z₀)).add_const z₀
  rcases eq_or_ne (Complex.exactGrowthOrder f) ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  have hnonneg : 0 ≤ Complex.exactGrowthOrder f := Complex.exactGrowthOrder_nonneg hf
  have hne_bot : Complex.exactGrowthOrder f ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hnonneg; exact not_le_of_gt (EReal.bot_lt_zero) hnonneg
  let ρ : ℝ := (Complex.exactGrowthOrder f).toReal
  have hρ_eq : (ρ : EReal) = Complex.exactGrowthOrder f :=
    EReal.coe_toReal hne_top hne_bot
  have hρ_nn : 0 ≤ ρ := EReal.coe_nonneg.mp (hρ_eq.symm ▸ hnonneg)
  have hf_ord : TauCeti.OrderLE f ρ :=
    (Complex.orderLE_iff_exactGrowthOrder_le hf hρ_nn).mpr hρ_eq.symm.le
  rw [← hρ_eq, ← Complex.orderLE_iff_exactGrowthOrder_le hg hρ_nn, TauCeti.orderLE_def]
  intro A' hA'
  let B : ℝ := (ρ + A') / 2
  have hρB : ρ < B := by dsimp [B]; linarith
  have hBA' : B < A' := by dsimp [B]; linarith
  have hB_pos : 0 < B := lt_of_le_of_lt hρ_nn hρB
  obtain ⟨C, hC_ev⟩ := (hf_ord.isBigO hρB).bound
  obtain ⟨R₀, _, hR₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hC_ev
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hBA')).eventually_ge_atTop ((2 : ℝ) ^ B))
  refine Asymptotics.IsBigO.of_bound (max C 0 + ‖z₀‖) ?_
  filter_upwards [eventually_cobounded_le_norm
    (max (max R₀ 0 + ‖z₀‖) (max R₁ (max ‖z₀‖ 1)))] with z hz
  have hz_R₀ : max R₀ 0 + ‖z₀‖ ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hz_R₁ : R₁ ≤ ‖z‖ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hz
  have hz_z0 : ‖z₀‖ ≤ ‖z‖ :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hz
  have hz_1 : 1 ≤ ‖z‖ :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hz
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz_1
  have hsub_ge : R₀ ≤ ‖z - z₀‖ := by
    have htri := norm_sub_norm_le z z₀
    linarith [le_max_left R₀ 0]
  have hsub_le : ‖z - z₀‖ ≤ 2 * ‖z‖ := by
    have htri := norm_sub_le z z₀
    linarith
  have hf_bd : ‖f (z - z₀)‖ ≤ max C 0 * Real.exp (‖z - z₀‖ ^ B) := by
    have h := hR₀ hsub_ge
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
  have hpow_bd : ‖z - z₀‖ ^ B ≤ ‖z‖ ^ A' := by
    calc ‖z - z₀‖ ^ B ≤ (2 * ‖z‖) ^ B :=
          Real.rpow_le_rpow (norm_nonneg _) hsub_le hB_pos.le
      _ = (2 : ℝ) ^ B * ‖z‖ ^ B := Real.mul_rpow (by norm_num) (norm_nonneg _)
      _ ≤ ‖z‖ ^ (A' - B) * ‖z‖ ^ B :=
          mul_le_mul_of_nonneg_right (hR₁ ‖z‖ hz_R₁) (Real.rpow_nonneg (norm_nonneg _) B)
      _ = ‖z‖ ^ A' := by rw [← Real.rpow_add hz_pos, sub_add_cancel]
  have hexp_ge1 : 1 ≤ Real.exp (‖z‖ ^ A') :=
    Real.one_le_exp (Real.rpow_nonneg (norm_nonneg _) A')
  have hg_bd : ‖g z‖ ≤ (max C 0 + ‖z₀‖) * Real.exp (‖z‖ ^ A') := by
    calc ‖g z‖ ≤ ‖f (z - z₀)‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ max C 0 * Real.exp (‖z - z₀‖ ^ B) + ‖z₀‖ := add_le_add hf_bd le_rfl
      _ ≤ max C 0 * Real.exp (‖z‖ ^ A') + ‖z₀‖ * Real.exp (‖z‖ ^ A') :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow_bd) (le_max_right C 0))
            (by nlinarith [norm_nonneg z₀])
      _ = (max C 0 + ‖z₀‖) * Real.exp (‖z‖ ^ A') := by ring
  simpa [Real.norm_eq_abs, Real.abs_exp] using hg_bd

private lemma exactGrowthOrder_translate_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z₀ : ℂ) :
    Complex.exactGrowthOrder (fun z : ℂ ↦ f (z - z₀) + z₀) = Complex.exactGrowthOrder f := by
  let g : ℂ → ℂ := fun z ↦ f (z - z₀) + z₀
  have hg : Differentiable ℂ g := (hf.comp (differentiable_id.sub_const z₀)).add_const z₀
  refine le_antisymm (exactGrowthOrder_translate_conj_le hf z₀) ?_
  have hrev := exactGrowthOrder_translate_conj_le hg (-z₀)
  have heq : (fun z : ℂ ↦ g (z - -z₀) + -z₀) = f := by
    funext z; simp [g]
  rwa [heq] at hrev

/-- **Main Theorem (`arXiv:2511.23343v1`, Theorem 1.1 / `\label{thm:intro}`):**
for every `α ∈ (0, 1)` and every bounded simply connected domain `U ⊆ ℂ` with regular analytic
boundary, there exists an entire function `f` of exact growth order `α` for which `U` is a
wandering domain and every iterate `f^[n]` is univalent on `U`. -/
theorem theorem_1_1 {U : Set ℂ} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUs : IsSimplyConnected U) (hUa : Complex.IsRegularAnalyticCurve (frontier U))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Complex.exactGrowthOrder f = (α : EReal) ∧
      Dynamics.DisjointIterateWanderingDomain f U ∧ ∀ n : ℕ, Set.InjOn (f^[n]) U := by
  obtain ⟨z₀, hz₀⟩ := hUs.isPathConnected.nonempty
  let U₀ : Set ℂ := (fun z : ℂ ↦ z - z₀) '' U
  have hU₀ : IsNormalizedAnalyticDomain U₀ :=
    isNormalizedAnalyticDomain_translate hUo hUb hUs hUa hz₀
  obtain ⟨f, hf_hol, hf_ord, hf_wd, hf_inj⟩ := theorem_1_1_normalized hU₀ hα
  let g : ℂ → ℂ := fun z ↦ f (z - z₀) + z₀
  have hg_hol : Differentiable ℂ g := (hf_hol.comp (differentiable_id.sub_const z₀)).add_const z₀
  have hg_ord : Complex.exactGrowthOrder g = (α : EReal) := by
    rw [exactGrowthOrder_translate_conj hf_hol z₀, hf_ord]
  have hU_eq : (fun z : ℂ ↦ (1 : ℂ) * z + z₀) '' U₀ = U := by
    ext w; simp only [U₀, mem_image, one_mul]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    · intro hw; exact ⟨w - z₀, ⟨w, hw, rfl⟩, sub_add_cancel w z₀⟩
  have hg_wd : Dynamics.DisjointIterateWanderingDomain g U := by
    rw [← hU_eq]
    exact hf_wd.affine_conj one_ne_zero fun z ↦ by simp [g]
  have hg_iter : ∀ n : ℕ, ∀ z : ℂ, g^[n] z = f^[n] (z - z₀) + z₀ := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [g]
  have hg_inj : ∀ n : ℕ, Set.InjOn (g^[n]) U := by
    intro n z₁ hz₁ z₂ hz₂ heq
    rw [hg_iter n z₁, hg_iter n z₂, add_left_inj] at heq
    have h1 := hf_inj n ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ heq
    exact sub_left_inj.mp h1
  exact ⟨g, hg_hol, hg_ord, hg_wd, hg_inj⟩

/-- **Corollary (`arXiv:2511.23343v1`, lines 98–99):** for every extended real order
`ρ ∈ [0, ∞]`, there exists an entire function `f : ℂ → ℂ` of exact growth order `ρ` admitting a
bounded simply connected wandering domain `U ⊆ ℂ` on which all iterates `f^[n]` are univalent. -/
theorem corollary_all_orders {ρ : EReal} (hρ : (0 : EReal) ≤ ρ) :
    ∃ (f : ℂ → ℂ) (U : Set ℂ), Differentiable ℂ f ∧ Complex.exactGrowthOrder f = ρ ∧
      IsOpen U ∧ Bornology.IsBounded U ∧ IsSimplyConnected U ∧
      Dynamics.DisjointIterateWanderingDomain f U ∧ ∀ n : ℕ, Set.InjOn (f^[n]) U := by
  by_cases h_ext : ρ = 0 ∨ (1 : EReal) ≤ ρ
  · exact exists_wandering_domain_of_non_unit_order h_ext
  · push Not at h_ext
    have hρ_pos : (0 : EReal) < ρ := lt_of_le_of_ne hρ h_ext.1.symm
    induction ρ using EReal.rec with
    | bot => exact absurd hρ_pos (by simp)
    | top => exact absurd le_top (not_le_of_gt h_ext.2)
    | coe α =>
      have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hρ_pos, by exact_mod_cast h_ext.2⟩
      have hw := Complex.conformal_extension_ball_witness
      obtain ⟨f, hf_hol, hf_ord, hf_wd, hf_inj⟩ :=
        theorem_1_1 hw.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hα
      exact ⟨f, ball (0 : ℂ) 1, hf_hol, hf_ord, hw.1, hw.2.2.1, hw.2.2.2.1, hf_wd, hf_inj⟩

end Papers.arxiv_2511_23343

end
