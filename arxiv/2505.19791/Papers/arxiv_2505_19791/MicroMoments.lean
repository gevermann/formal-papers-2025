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
public import Papers.arxiv_2505_19791.PopulationGrowth

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Microscopic Moments and Variance Evolution

Moving-domain differentiation (`Lemma 2`), moment ODEs (`Proposition 1`), and variance /
boundary-variance Lyapunov identities (`Proposition 2`) for classical solutions of
`arXiv:2505.19791` (integral balance laws and `Corollary 1` live in `MicroMomentsBalance`).

## Main declarations

* `Papers.arxiv_2505_19791.hasDerivWithinAt_movingAvg`,
  `Papers.arxiv_2505_19791.hasDerivWithinAt_movingAvg_Ici`,
  `Papers.arxiv_2505_19791.hasDerivAt_movingAvg`: moving-domain Leibniz rule.
* `Papers.arxiv_2505_19791.microMomentZero_eq_one`,
  `Papers.arxiv_2505_19791.hasDerivWithinAt_microMomentZero`,
  `Papers.arxiv_2505_19791.integral_consensusKernelField_eq_zero`,
  `Papers.arxiv_2505_19791.inv_mul_integral_inner_consensusKernelField`,
  `Papers.arxiv_2505_19791.hasDerivWithinAt_microMomentOne`,
  `Papers.arxiv_2505_19791.hasDerivWithinAt_microMomentTwo` (and `[0, ∞)` variants):
  `\eqref{eq: Symm}` and moment ODEs `\eqref{eq: m_iDeriv}`.
* `Papers.arxiv_2505_19791.microVariance_eq_microVarianceCenter`,
  `Papers.arxiv_2505_19791.microVariance_eq_momentTwo_sub_norm_sq`,
  `Papers.arxiv_2505_19791.microVariance_nonneg`,
  `Papers.arxiv_2505_19791.hasDerivWithinAt_microAvgBoundaryDistSq`,
  `Papers.arxiv_2505_19791.hasDerivWithinAt_microVariance`,
  `Papers.arxiv_2505_19791.microBoundaryVariance_eq_add`,
  `Papers.arxiv_2505_19791.hasDerivWithinAt_microBoundaryVariance` (and `[0, ∞)` / constant-`X`
  variants): variance identities, `\eqref{eq: Distance_X-m_1}`,
  `\eqref{eq: Liapunov_m1_Derivative}`, and `\eqref{eq: Liapunov_X_Derivative}`.

## Source correspondence

* Section 4: `hasDerivWithinAt_movingAvg*`, `hasDerivAt_movingAvg`,
  `hasDerivWithinAt_integral_comp_movingBoundary`.
* Section 4 (`\label{proposition: moment_Deriv}`, `\eqref{eq: Moments}`, `\eqref{eq: m_iDeriv}`,
  `\eqref{eq: Symm}`): `microMomentZero_eq_one`, `hasDerivWithinAt_microMomentZero*`,
  `integral_consensusKernelField_eq_zero`, `inv_mul_integral_inner_consensusKernelField`,
  `hasDerivWithinAt_microMomentOne*`, `hasDerivWithinAt_microMomentTwo*`.
* Section 5 (`\label{proposition: V_deriv}`, `\eqref{eq: Liapunov_X1}`--`\eqref{eq: Liapunov_X}`,
  `\eqref{eq: Liapunov_X_Derivative}`): `microVariance*`, `microBoundaryVariance_eq_add*`,
  `hasDerivWithinAt_microAvgBoundaryDistSq*`, `hasDerivWithinAt_microVariance*`,
  `hasDerivWithinAt_microBoundaryVariance*`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2505_19791

section ClassicalSolutionHelpers

private lemma continuous_commWeight_max {ψ : ℝ → ℝ} {Lψ : ℝ}
    (hψ : IsLipschitzCommWeight ψ Lψ) : Continuous (fun r : ℝ ↦ ψ (max r 0)) := by
  rw [isLipschitzCommWeight_iff] at hψ
  have hcont : ContinuousOn ψ (Ici 0) := Metric.continuousOn_iff.2 fun r hr ε hε ↦
    ⟨ε / (Lψ + 1), div_pos hε (by linarith [hψ.1]), fun r' hr' hdr ↦ by
      rw [Real.dist_eq] at hdr ⊢
      calc |ψ r' - ψ r| ≤ Lψ * |r' - r| := hψ.2.2 r' hr' r hr
        _ ≤ (Lψ + 1) * |r' - r| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (Lψ + 1) * (ε / (Lψ + 1)) := mul_lt_mul_of_pos_left hdr (by linarith [hψ.1])
        _ = ε := mul_div_cancel₀ ε (by linarith [hψ.1])⟩
  exact hcont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0

private lemma commWeight_le_of_nonneg {ψ : ℝ → ℝ} {Lψ R r : ℝ}
    (hψ : IsLipschitzCommWeight ψ Lψ) (hr0 : 0 ≤ r) (hrR : r ≤ R) : ψ r ≤ ψ 0 + Lψ * R := by
  rw [isLipschitzCommWeight_iff] at hψ
  have h1 := hψ.2.2 r hr0 0 le_rfl; rw [sub_zero, abs_of_nonneg hr0] at h1
  linarith [(le_abs_self _).trans h1, mul_le_mul_of_nonneg_left hrR hψ.1]

/-- Intermediate-value inversion properties of `populationGrowthInv N` when `N t₁ < s < N t₂`
without monotonicity assumptions beyond `HasPopulationGrowth`. -/
theorem populationGrowthInv_props_of_lt {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    (hN : HasPopulationGrowth b N) {t₁ t₂ s : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hs1 : N t₁ < s) (hs2 : s < N t₂) :
    0 < populationGrowthInv N s ∧ t₁ ≤ populationGrowthInv N s ∧
      populationGrowthInv N s ≤ t₂ ∧ N (populationGrowthInv N s) = s := by
  let S : Set ℝ := {u : ℝ | 0 ≤ u ∧ s < N u}
  have hS_ne : S.Nonempty := ⟨t₂, ht₁.trans ht₁₂, hs2⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1⟩
  have hinv_ge : t₁ ≤ populationGrowthInv N s := by
    rw [populationGrowthInv_def]; refine le_csInf hS_ne fun u hu ↦ ?_
    by_contra hlt; push Not at hlt; exact (hs1.trans hu.2).not_ge (hN.monotoneOn hu.1 ht₁ hlt.le)
  have hpos : 0 < populationGrowthInv N s := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hN.continuousOn 0 (mem_Ici.2 le_rfl)) (s - N 0) (sub_pos.2 ((hN.le_self ht₁).trans_lt hs1))
    refine hδ_pos.trans_le (populationGrowthInv_def N s ▸ le_csInf hS_ne fun u hu ↦ ?_)
    by_contra hlt; push Not at hlt
    have hN_dist := hδ hu.1 (by simpa [Real.dist_eq, abs_of_nonneg hu.1] using hlt)
    rw [Real.dist_eq] at hN_dist; linarith [(le_abs_self (N u - N 0)).trans_lt hN_dist, hu.2]
  have hs_le : s ≤ N (populationGrowthInv N s) := by
    have hmem : ∀ n : ℕ, ∃ u ∈ S, u < populationGrowthInv N s + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [populationGrowthInv_def]; exact exists_lt_of_csInf_lt ⟨t₂, ht₁.trans ht₁₂, hs2⟩
        (lt_add_of_pos_right _ hn)
    choose u huS hult using hmem
    have hu_lim : Tendsto u atTop (𝓝 (populationGrowthInv N s)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun n ↦ populationGrowthInv_def N s ▸ csInf_le hS_bdd (huS n)) (fun n ↦ (hult n).le)
    exact ge_of_tendsto ((hN.continuousOn _ hpos.le).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Eventually.of_forall fun n ↦ (huS n).1))) (Eventually.of_forall fun n ↦ (huS n).2.le)
  have hle_s : N (populationGrowthInv N s) ≤ s := by
    let v : ℕ → ℝ := fun n ↦ max 0 (populationGrowthInv N s - 1 / ((n : ℝ) + 1))
    have hv_lim : Tendsto v atTop (𝓝 (populationGrowthInv N s)) := by
      have hsub : Tendsto (fun n : ℕ ↦ populationGrowthInv N s - 1 / ((n : ℝ) + 1)) atTop
          (𝓝 (populationGrowthInv N s)) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [v, max_eq_right hpos.le] using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
    refine le_of_tendsto ((hN.continuousOn _ hpos.le).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Eventually.of_forall fun _ ↦ le_max_left _ _))) (Eventually.of_forall fun n ↦ ?_)
    by_contra hgt; push Not at hgt
    exact (max_lt hpos (sub_lt_self _ (by positivity))).not_ge
      (populationGrowthInv_le_of_lt N (le_max_left _ _) hgt)
  exact ⟨hpos, hinv_ge, populationGrowthInv_le_of_lt N (ht₁.trans ht₁₂) hs2,
    le_antisymm hle_s hs_le⟩

/-- Interval integrability of bounded derivatives `g` of `f` on `[t₁, t₂] ⊆ [a, b]`. -/
theorem intervalIntegrable_of_hasDerivWithinAt_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} {a b t₁ t₂ : ℝ} (C : ℝ)
    (hab : a ≤ t₁) (h12 : t₁ ≤ t₂) (h2b : t₂ ≤ b)
    (hd : ∀ τ ∈ Icc a b, HasDerivWithinAt f (g τ) (Icc a b) τ) (hbd : ∀ τ ∈ Icc a b, ‖g τ‖ ≤ C) :
    IntervalIntegrable g volume t₁ t₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h12]
  have hae : deriv f =ᵐ[volume.restrict (Ioc t₁ t₂)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne t₂)]
      with τ hτ hne'
    have hτ' : τ ∈ Ioo a b := ⟨hab.trans_lt hτ.1, (lt_of_le_of_ne hτ.2 hne').trans_le h2b⟩
    exact ((hd τ (Ioo_subset_Icc_self hτ')).hasDerivAt (Icc_mem_nhds hτ'.1 hτ'.2)).deriv
  refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
    ((aestronglyMeasurable_deriv f (volume.restrict (Ioc t₁ t₂))).congr hae) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  exact hbd τ ⟨hab.trans hτ.1.le, hτ.2.trans h2b⟩

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t : ℝ} (hd : HasDerivWithinAt f f' (Icc 0 (t + 1)) t) :
    HasDerivWithinAt f f' (Ici 0) t :=
  hd.mono_of_mem_nhdsWithin <| mem_nhdsWithin.2
    ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ hu ↦ ⟨hu.2, hu.1.le⟩⟩

section SolutionProperties

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
  {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

/-- Any fixed-time slice `s ↦ x t s` of a classical consensus solution is measurable. -/
theorem IsClassicalConsensusSolution.measurable_slice
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) (t : ℝ) : Measurable (fun s ↦ x t s) := by
  rw [isClassicalConsensusSolution_def] at hx
  exact hx.1.comp (measurable_const.prodMk measurable_id)

/-- Uniform `L^∞` norm bound on `consensusDomain N T` for a classical consensus solution. -/
theorem IsClassicalConsensusSolution.norm_le_bound
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ {t s : ℝ}, t ∈ Icc 0 T → s ∈ Icc 0 (N t) → ‖x t s‖ ≤ M₀ := by
  rw [isClassicalConsensusSolution_def] at hx; obtain ⟨M, hM⟩ := hx.2.1
  exact ⟨max M 0, le_max_right M 0, fun {t s} ht hs ↦
    (hM (s, t) (by rw [mem_consensusDomain_iff]; exact ⟨ht.1, ht.2, hs.1, hs.2⟩)).trans
      (le_max_left M 0)⟩

/-- For `t ∈ [0, T]`, `s ↦ x t s` is interval-integrable on `[0, N t]`. -/
theorem IsClassicalConsensusSolution.intervalIntegrable_slice
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) (hN : HasPopulationGrowth b N)
    {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable (fun s ↦ x t s) volume 0 (N t) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hN.pos ht.1).le]
  obtain ⟨M₀, _, hM₀⟩ := hx.norm_le_bound
  refine (integrableOn_const (C := M₀) (hs := measure_Ioc_lt_top.ne)).mono'
    (hx.measurable_slice t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hM₀ ht ⟨hs.1.le, hs.2⟩

/-- For `t ∈ [0, T]`, `s ↦ ‖x t s‖ ^ 2` is interval-integrable on `[0, N t]`. -/
theorem IsClassicalConsensusSolution.intervalIntegrable_norm_sq
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) (hN : HasPopulationGrowth b N)
    {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable (fun s ↦ ‖x t s‖ ^ 2) volume 0 (N t) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hN.pos ht.1).le]
  obtain ⟨M₀, _, hM₀⟩ := hx.norm_le_bound
  refine (integrableOn_const (C := M₀ ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
    (((hx.measurable_slice t).norm).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [norm_nonneg (x t s)]) (hM₀ ht ⟨hs.1.le, hs.2⟩)

/-- Uniform bound on `consensusKernelField ψ N x t s` over `(s, t) ∈ consensusDomain N T`. -/
theorem IsClassicalConsensusSolution.norm_consensusKernelField_le
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t s : ℝ}, t ∈ Icc 0 T → s ∈ Icc 0 (N t) → ‖consensusKernelField ψ N x t s‖ ≤ C := by
  obtain ⟨M₀, hM₀, hM⟩ := hx.norm_le_bound
  have hψ0 : 0 ≤ ψ 0 := by rw [isLipschitzCommWeight_iff] at hψ; exact hψ.2.1 0 le_rfl
  have hLψ : 0 ≤ Lψ := by rw [isLipschitzCommWeight_iff] at hψ; exact hψ.1
  set Cψ : ℝ := ψ 0 + Lψ * (2 * M₀)
  refine ⟨Cψ * (2 * M₀), by positivity, fun {t s} ht hs ↦ ?_⟩
  have hNt_pos : 0 < N t := hN.pos ht.1
  rw [consensusKernelField_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNt_pos.le)]
  have hint_le : ‖∫ s' in (0 : ℝ)..N t, ψ ‖x t s' - x t s‖ • (x t s' - x t s)‖ ≤
      Cψ * (2 * M₀) * |N t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
    fun s' hs' ↦ by
      rw [uIoc_of_le hNt_pos.le] at hs'
      have hdiff : ‖x t s' - x t s‖ ≤ 2 * M₀ :=
        (norm_sub_le _ _).trans (by linarith [hM ht ⟨hs'.1.le, hs'.2⟩, hM ht hs])
      have hψ_nn : 0 ≤ ψ ‖x t s' - x t s‖ := by
        rw [isLipschitzCommWeight_iff] at hψ; exact hψ.2.1 _ (norm_nonneg _)
      rw [norm_smul, Real.norm_of_nonneg hψ_nn]
      exact mul_le_mul (commWeight_le_of_nonneg hψ (norm_nonneg _) hdiff) hdiff (norm_nonneg _)
        (by positivity)
  rw [sub_zero, abs_of_nonneg hNt_pos.le] at hint_le
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hNt_pos.le)).trans_eq
    (by rw [mul_comm (Cψ * (2 * M₀)), ← mul_assoc, inv_mul_cancel₀ hNt_pos.ne', one_mul])

/-- Trajectory time-derivative along `s < N t₁` on `[t₁, t₂] ⊆ [0, T]`. -/
theorem hasDerivWithinAt_slice_on_Icc (hN : HasPopulationGrowth b N)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t₁ t₂ s : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₂ : t₂ ≤ T) (hs0 : 0 ≤ s) (hs1 : s < N t₁) :
    ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt (fun u ↦ x u s) (consensusKernelField ψ N x τ s)
      (Icc t₁ t₂) τ := fun τ hτ ↦ by
  rw [isClassicalConsensusSolution_def] at hx
  rcases le_or_gt s (N 0) with hsN0 | hsN0
  · exact (hx.2.2.2.2.1 (s, τ) (by
      rw [mem_consensusDomain₁_iff]; exact ⟨hs0, hsN0, ht₁.trans hτ.1, hτ.2.trans ht₂⟩)).mono
      fun _ hu ↦ ⟨ht₁.trans hu.1, hu.2.trans ht₂⟩
  · have hinv_lt : populationGrowthInv N s < t₁ :=
      (hN.populationGrowthInv_lt_of_lt ht₁ hs1).resolve_right fun h0 ↦ hs1.not_gt (h0 ▸ hsN0)
    have hsNT : s ≤ N T := hs1.le.trans
      (hN.monotoneOn ht₁ (ht₁.trans (hτ.1.trans (hτ.2.trans ht₂))) (hτ.1.trans (hτ.2.trans ht₂)))
    have hp : (s, τ) ∈ consensusDomain₂ N T := by
      rw [mem_consensusDomain₂_iff]; exact ⟨hsN0, hsNT, hinv_lt.le.trans hτ.1, hτ.2.trans ht₂⟩
    exact (hx.2.2.2.2.2 (s, τ) hp).mono fun _ hu ↦ ⟨hinv_lt.le.trans hu.1, hu.2.trans ht₂⟩

private lemma hasDerivWithinAt_slice_Icc0T (hN : HasPopulationGrowth b N)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t s : ℝ} (ht : t ∈ Icc 0 T)
    (hs : s ∈ Ico 0 (N t)) :
    HasDerivWithinAt (fun u ↦ x u s) (consensusKernelField ψ N x t s) (Icc 0 T) t := by
  rw [isClassicalConsensusSolution_def] at hx
  rcases le_or_gt s (N 0) with hsN0 | hsN0
  · exact hx.2.2.2.2.1 (s, t) (by rw [mem_consensusDomain₁_iff]; exact ⟨hs.1, hsN0, ht.1, ht.2⟩)
  · have hinv_lt : populationGrowthInv N s < t :=
      (hN.populationGrowthInv_lt_of_lt ht.1 hs.2).resolve_right fun h0 ↦ hs.2.not_gt (h0 ▸ hsN0)
    have hp : (s, t) ∈ consensusDomain₂ N T := by
      rw [mem_consensusDomain₂_iff]
      exact ⟨hsN0, hs.2.le.trans (hN.monotoneOn ht.1 (ht.1.trans ht.2) ht.2), hinv_lt.le, ht.2⟩
    exact (hx.2.2.2.2.2 (s, t) hp).mono_of_mem_nhdsWithin <| mem_nhdsWithin.2
      ⟨Ioi (populationGrowthInv N s), isOpen_Ioi, hinv_lt, fun _ hu ↦ ⟨hu.1.le, hu.2.2⟩⟩

/-- Mild integral representation along incoming agent trajectories `s ∈ (N 0, N T)`:
`x t s = X (N⁻¹(s)) s + ∫ τ in N⁻¹(s)..t, consensusKernelField ψ N x τ s` for `t ∈ [N⁻¹(s), T]`. -/
theorem IsClassicalConsensusSolution.eq_add_integral_of_mem_Ioo
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {s t : ℝ} (hs : s ∈ Ioo (N 0) (N T))
    (ht : t ∈ Icc (populationGrowthInv N s) T) :
    x t s = X (populationGrowthInv N s) (N (populationGrowthInv N s)) +
      ∫ τ in (populationGrowthInv N s)..t, consensusKernelField ψ N x τ s := by
  have hT : 0 ≤ T := (populationGrowthInv_nonneg N s).trans (ht.1.trans ht.2)
  obtain ⟨hpos, _, hinv_leT, hNinv⟩ := populationGrowthInv_props_of_lt hN le_rfl hT hs.1 hs.2
  obtain ⟨C, _, hC⟩ := hx.norm_consensusKernelField_le hN hψ
  rw [isClassicalConsensusSolution_def] at hx
  have hd : ∀ τ ∈ Icc (populationGrowthInv N s) T,
      HasDerivWithinAt (fun u ↦ x u s) (consensusKernelField ψ N x τ s)
        (Icc (populationGrowthInv N s) T) τ := fun τ hτ ↦
    hx.2.2.2.2.2 (s, τ) (by rw [mem_consensusDomain₂_iff]; exact ⟨hs.1, hs.2.le, hτ.1, hτ.2⟩)
  have hint := intervalIntegrable_of_hasDerivWithinAt_bound C le_rfl ht.1 ht.2 hd fun τ hτ ↦
    hC ⟨hpos.le.trans hτ.1, hτ.2⟩ ⟨hN.zero_pos.le.trans hs.1.le,
      hNinv ▸ hN.monotoneOn hpos.le (hpos.le.trans hτ.1) hτ.1⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun τ hτ ↦ (hd τ ⟨hτ.1, hτ.2.trans ht.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right ht.2))
    (fun τ hτ ↦ (hd τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))) hint
  have hbdry : x (populationGrowthInv N s) s =
      X (populationGrowthInv N s) (N (populationGrowthInv N s)) := by
    have h0 := hx.2.2.2.1 (populationGrowthInv N s) ⟨hpos.le, hinv_leT⟩
    conv_lhs at h0 => rw [hNinv]
    exact h0
  rw [hftc, hbdry, add_sub_cancel]

/-- Nonnegativity of `microDissipation ψ N x t` for `t ≥ 0`. -/
theorem microDissipation_nonneg (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ microDissipation ψ N x t := by
  rw [microDissipation_def]; rw [isLipschitzCommWeight_iff] at hψ
  exact mul_nonneg (inv_nonneg.2 (sq_nonneg _))
    (intervalIntegral.integral_nonneg (hN.pos ht).le fun _ _ ↦
      intervalIntegral.integral_nonneg (hN.pos ht).le fun _ _ ↦
        mul_nonneg (hψ.2.1 _ (norm_nonneg _)) (sq_nonneg _))

end SolutionProperties

end ClassicalSolutionHelpers

section MovingDomainDifferentiation

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
  {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma fderiv_uncurry_pair_eq_add {G : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (t : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (Function.uncurry G) (t, y) (1, v) =
      deriv (fun τ ↦ G τ y) t + fderiv ℝ (G t) y v := by
  have hdiff := (hG.differentiable one_ne_zero (t, y)).hasFDerivAt
  have hdt : HasDerivAt (fun τ ↦ G τ y) (fderiv ℝ (Function.uncurry G) (t, y) (1, 0)) t := by
    simpa [Function.comp_def] using
      hdiff.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have hdx : HasFDerivAt (G t)
      ((fderiv ℝ (Function.uncurry G) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ _)) y :=
    hdiff.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  rw [hdt.deriv, hdx.fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.inr_apply, Function.comp_apply]
  rw [show ((1 : ℝ), v) = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) + ((0 : ℝ), v) by ext <;> simp,
    ContinuousLinearMap.map_add]

private lemma integral_comp_intervalIntegrable
    {G : ℝ → EuclideanSpace ℝ (Fin d) → F} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hN : HasPopulationGrowth b N) (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) : IntervalIntegrable (fun s ↦ G τ (x τ s)) volume 0 (N τ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hN.pos hτ.1).le]
  have hsm : StronglyMeasurable (fun s ↦ G τ (x τ s)) := hG.continuous.comp_stronglyMeasurable
    ((measurable_const (a := τ)).prodMk (hx.measurable_slice τ)).stronglyMeasurable
  obtain ⟨M₀, _, hM₀⟩ := hx.norm_le_bound
  have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M₀) :=
    isCompact_Icc.prod (isCompact_closedBall 0 M₀)
  obtain ⟨MG, hMG⟩ := hcomp.exists_bound_of_continuousOn hG.continuous.continuousOn
  refine (integrableOn_const (C := MG) (hs := measure_Ioc_lt_top.ne)).mono'
    hsm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hxs : ‖x τ s‖ ≤ M₀ := hM₀ hτ ⟨hs.1.le, hs.2⟩
  exact hMG (τ, x τ s) ⟨hτ, by simpa [Metric.mem_closedBall, dist_zero_right] using hxs⟩

private lemma comp_mvt_bound_of_mem
    {G : ℝ → EuclideanSpace ℝ (Fin d) → F} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hN : HasPopulationGrowth b N) (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {C_mvt : ℝ}
    (hC_mvt : ∀ ⦃τ s : ℝ⦄, τ ∈ Icc 0 T → s ∈ Icc 0 (N τ) →
      ‖fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, consensusKernelField ψ N x τ s)‖ ≤ C_mvt)
    {t₁ t₂ s : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T)
    (hs0 : 0 ≤ s) (hs1 : s < N t₁) : ‖G t₂ (x t₂ s) - G t₁ (x t₁ s)‖ ≤ C_mvt * (t₂ - t₁) := by
  have hd : ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt (fun u ↦ G u (x u s))
      (fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, consensusKernelField ψ N x τ s))
      (Icc t₁ t₂) τ := fun τ hτ ↦ by
    have hfG := (hG.differentiable one_ne_zero (τ, x τ s)).hasFDerivAt
    simpa [Function.comp_def] using hfG.comp_hasDerivWithinAt τ
      ((hasDerivWithinAt_id τ (Icc t₁ t₂)).prodMk
        (hasDerivWithinAt_slice_on_Icc hN hx ht₁ ht₂ hs0 hs1 τ hτ))
  have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun τ hτ ↦ hC_mvt ⟨ht₁.trans hτ.1, hτ.2.trans ht₂⟩
      ⟨hs0, hs1.le.trans (hN.monotoneOn ht₁ (ht₁.trans hτ.1) hτ.1)⟩)
    (convex_Icc t₁ t₂) (left_mem_Icc.2 ht₁₂) (right_mem_Icc.2 ht₁₂)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht₁₂), mul_comm] using hsub

private lemma boundary_oscillation_bound
    {G : ℝ → EuclideanSpace ℝ (Fin d) → F} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) {CK : ℝ}
    (hCK0 : 0 ≤ CK)
    (hCK : ∀ {τ s : ℝ}, τ ∈ Icc 0 T → s ∈ Icc 0 (N τ) → ‖consensusKernelField ψ N x τ s‖ ≤ CK)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T → t₁ ≤ t₂ →
      (t = t₁ ∨ t = t₂) → dist t₁ t < δ → dist t₂ t < δ →
      ∀ ⦃s : ℝ⦄, s ∈ Ioo (N t₁) (N t₂) → ‖G t₂ (x t₂ s) - G t (X t (N t))‖ ≤ ε := by
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.1
    (hG.continuous.continuousAt (x := (t, X t (N t)))) ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.1 (hX t ht) (η / 2) (half_pos hη_pos)
  refine ⟨min δ₁ (min (η / (2 * (CK + 1))) η),
    lt_min hδ₁_pos (lt_min (div_pos hη_pos (by linarith)) hη_pos),
    fun {t₁ t₂} ht₁ ht₂ ht₁₂ hteq hd₁ hd₂ {s} hs ↦ ?_⟩
  obtain ⟨hτ_pos, ht₁τ, hτt₂, hNτ⟩ := populationGrowthInv_props_of_lt hN ht₁.1 ht₁₂ hs.1 hs.2
  set τs : ℝ := populationGrowthInv N s
  have hs_Ioo : s ∈ Ioo (N 0) (N T) :=
    ⟨(hN.le_self ht₁.1).trans_lt hs.1,
      hs.2.trans_le (hN.monotoneOn ht₂.1 (ht₂.1.trans ht₂.2) ht₂.2)⟩
  have hmild := hx.eq_add_integral_of_mem_Ioo hN hψ hs_Ioo ⟨hτt₂, ht₂.2⟩
  have h_int_bd : ‖∫ τ in τs..t₂, consensusKernelField ψ N x τ s‖ ≤ CK * (t₂ - τs) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := CK)
      (f := fun τ ↦ consensusKernelField ψ N x τ s) (a := τs) (b := t₂) fun τ hτ ↦ by
        rw [uIoc_of_le hτt₂] at hτ
        exact hCK ⟨hτ_pos.le.trans hτ.1.le, hτ.2.trans ht₂.2⟩ ⟨(hN.pos ht₁.1).le.trans hs.1.le,
          hNτ ▸ hN.monotoneOn hτ_pos.le (hτ_pos.le.trans hτ.1.le) hτ.1.le⟩
    rwa [abs_of_nonneg (sub_nonneg.2 hτt₂)] at hle
  have hdt₁₂ : t₂ - t₁ < η / (2 * (CK + 1)) ∧ dist τs t < δ₁ := by
    rcases hteq with rfl | rfl
    · have h1 := lt_of_lt_of_le hd₂ (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 := lt_of_lt_of_le hd₂ (min_le_left _ _)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht₁₂)] at h1 h2
      exact ⟨h1, by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht₁τ)]; linarith⟩
    · have h1 := lt_of_lt_of_le hd₁ (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 := lt_of_lt_of_le hd₁ (min_le_left _ _)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht₁₂), neg_sub] at h1 h2
      exact ⟨h1, by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hτt₂), neg_sub]; linarith⟩
  have hx_τ : ‖x t₂ s - X τs (N τs)‖ < η / 2 := by
    have h0 : ‖x t₂ s - X τs (N τs)‖ ≤ CK * (t₂ - τs) := by
      rw [hmild, add_sub_cancel_left]; exact h_int_bd
    have hts : t₂ - τs ≤ t₂ - t₁ := by linarith
    have h1 : ‖x t₂ s - X τs (N τs)‖ ≤ CK * (t₂ - t₁) :=
      h0.trans (mul_le_mul_of_nonneg_left hts hCK0)
    have hpos_r : 0 < η / (2 * (CK + 1)) := div_pos hη_pos (by linarith)
    have h2 : CK * (t₂ - t₁) < (CK + 1) * (η / (2 * (CK + 1))) := by
      nlinarith [sub_nonneg.2 ht₁₂, hdt₁₂.1]
    exact h1.trans_lt (h2.trans_eq (by field_simp [show CK + 1 ≠ 0 by linarith]))
  have hX_τ : ‖X τs (N τs) - X t (N t)‖ < η / 2 := by
    simpa [dist_eq_norm] using hδ₁ ⟨hτ_pos.le, hτt₂.trans ht₂.2⟩ hdt₁₂.2
  have hx_dist : dist (t₂, x t₂ s) (t, X t (N t)) < η := by
    rw [Prod.dist_eq]
    refine max_lt (lt_of_lt_of_le hd₂ (le_trans (min_le_right _ _) (min_le_right _ _))) ?_
    rw [dist_eq_norm, show x t₂ s - X t (N t) = (x t₂ s - X τs (N τs)) + (X τs (N τs) - X t (N t))
      by abel]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hx_τ hX_τ).trans_eq (add_halves η))
  have hfin := hη hx_dist; rw [dist_eq_norm] at hfin; exact hfin.le

private lemma boundary_term_tendsto_zero
    {G : ℝ → EuclideanSpace ℝ (Fin d) → F} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) {CK : ℝ}
    (hCK0 : 0 ≤ CK)
    (hCK : ∀ {τ s : ℝ}, τ ∈ Icc 0 T → s ∈ Icc 0 (N τ) → ‖consensusKernelField ψ N x τ s‖ ≤ CK)
    (hN_slope : Tendsto (slope N t) (𝓝[Icc 0 T \ {t}] t) (𝓝 (b t (N t) * N t))) :
    Tendsto (fun y ↦ |y - t|⁻¹ • ∫ s in (N (min y t))..(N (max y t)),
        (G (max y t) (x (max y t) s) - G t (X t (N t)))) (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set B₁ : ℝ := b t (N t) * N t + 1
  have hB₁ : 0 < B₁ := by linarith [mul_nonneg (hN.rate_nonneg ht.1) (hN.pos ht.1).le]
  obtain ⟨δ, hδ_pos, hosc⟩ :=
    boundary_oscillation_bound hG hN hψ hx hX ht hCK0 hCK (div_pos hε (by positivity : 0 < 2 * B₁))
  filter_upwards [self_mem_nhdsWithin,
    hN_slope.eventually (gt_mem_nhds (by linarith : b t (N t) * N t < B₁)),
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds t hδ_pos)]
    with y hy hslope_lt hdist
  set a : ℝ := min y t; set b' : ℝ := max y t
  have haT : a ∈ Icc 0 T := ⟨le_min hy.1.1 ht.1, min_le_of_right_le ht.2⟩
  have hbT : b' ∈ Icc 0 T := ⟨le_max_of_le_right ht.1, max_le hy.1.2 ht.2⟩
  have hNab : N a ≤ N b' := hN.monotoneOn haT.1 hbT.1 min_le_max
  have h_ae_le : ∀ᵐ s ∂volume.restrict (Ioc (N a) (N b')),
      ‖G b' (x b' s) - G t (X t (N t))‖ ≤ ε / (2 * B₁) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne (N b'))]
      with s hs hne'
    exact hosc haT hbT min_le_max
      ((le_total y t).elim (fun h ↦ Or.inr (max_eq_right h).symm)
        (fun h ↦ Or.inl (min_eq_right h).symm))
      ((le_total y t).elim (fun h ↦ by simpa [a, min_eq_left h] using hdist)
        (fun h ↦ by simpa [a, min_eq_right h] using hδ_pos))
      ((le_total y t).elim (fun h ↦ by simpa [b', max_eq_right h] using hδ_pos)
        (fun h ↦ by simpa [b', max_eq_left h] using hdist))
      ⟨hs.1, lt_of_le_of_ne hs.2 hne'⟩
  have hnorm_int : ‖∫ s in (N a)..(N b'), (G b' (x b' s) - G t (X t (N t)))‖ ≤
      ε / (2 * B₁) * (N b' - N a) := by
    rw [intervalIntegral.integral_of_le hNab]
    simpa [Real.volume_real_Ioc_of_le hNab, mul_comm] using
      norm_setIntegral_le_of_norm_le_const_ae measure_Ioc_lt_top h_ae_le
  have hslope_eq : |y - t|⁻¹ * (N b' - N a) = slope N t y := by
    rw [slope_def_field, div_eq_inv_mul]
    rcases lt_or_gt_of_ne hy.2 with hlt | hgt
    · rw [show a = y from min_eq_left hlt.le, show b' = t from max_eq_right hlt.le,
        abs_of_neg (sub_neg.2 hlt), neg_sub]
      have h1 : y - t ≠ 0 := sub_ne_zero.2 hlt.ne
      have h2 : t - y ≠ 0 := sub_ne_zero.2 hlt.ne'
      field_simp [h1, h2]; ring
    · rw [show a = t from min_eq_right hgt.le, show b' = y from max_eq_left hgt.le,
        abs_of_pos (sub_pos.2 hgt)]
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (abs_nonneg _))]
  calc |y - t|⁻¹ * ‖∫ s in (N a)..(N b'), (G b' (x b' s) - G t (X t (N t)))‖
      ≤ |y - t|⁻¹ * (ε / (2 * B₁) * (N b' - N a)) :=
        mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.2 (abs_nonneg _))
    _ = ε / (2 * B₁) * slope N t y := by rw [← hslope_eq]; ring
    _ ≤ ε / (2 * B₁) * B₁ := mul_le_mul_of_nonneg_left hslope_lt.le (by positivity)
    _ = ε / 2 := by field_simp [hB₁.ne']
    _ < ε := half_lt_self hε

private lemma intervalIntegral_indicator_subset {a b : ℝ} {g : ℝ → F}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in (0 : ℝ)..a, g s = ∫ s in (0 : ℝ)..b, (Ioc (0 : ℝ) a).indicator g s := by
  rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le (ha.trans hab),
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1; ext s
  by_cases hsa : s ∈ Ioc 0 a
  · rw [indicator_of_mem hsa, indicator_of_mem (Ioc_subset_Ioc_right hab hsa), indicator_of_mem hsa]
  · by_cases hsb : s ∈ Ioc 0 b <;> simp [indicator_of_notMem hsa, indicator_of_mem, hsb]

section CompleteCodomain

variable [CompleteSpace F]

private lemma intervalIntegral_sub_const_right {a b : ℝ} {f : ℝ → F} {c : F}
    (hf : IntervalIntegrable f volume a b) :
    ∫ s in a..b, f s = (b - a) • c + ∫ s in a..b, (f s - c) := by
  rw [intervalIntegral.integral_sub hf (intervalIntegrable_const (c := c)),
    intervalIntegral.integral_const]; abel

private lemma hasDerivWithinAt_integral_comp_movingBoundary_uncurry
    {G : ℝ → EuclideanSpace ℝ (Fin d) → F} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..N τ, G τ (x τ s))
      ((b t (N t) * N t) • G t (X t (N t)) +
        ∫ s in (0 : ℝ)..N t,
          fderiv ℝ (Function.uncurry G) (t, x t s) (1, consensusKernelField ψ N x t s))
      (Icc 0 T) t := by
  obtain ⟨M₀, hM₀, hM⟩ := hx.norm_le_bound
  obtain ⟨CK, hCK0, hCK⟩ := hx.norm_consensusKernelField_le hN hψ
  obtain ⟨CG, hCG⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) M₀))
    (hG.continuous_fderiv one_ne_zero).continuousOn
  have hCG_nn : 0 ≤ CG := (norm_nonneg _).trans
    (hCG (t, 0) ⟨ht, Metric.mem_closedBall_self hM₀⟩)
  set C_mvt : ℝ := CG * (1 + CK)
  have hC_mvt_nn : 0 ≤ C_mvt := by positivity
  have hC_mvt : ∀ ⦃τ s : ℝ⦄, τ ∈ Icc 0 T → s ∈ Icc 0 (N τ) →
      ‖fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, consensusKernelField ψ N x τ s)‖ ≤ C_mvt := by
    intro τ s hτ hs
    have hfd_le : ‖fderiv ℝ (Function.uncurry G) (τ, x τ s)‖ ≤ CG :=
      hCG (τ, x τ s) ⟨hτ, by simpa [Metric.mem_closedBall, dist_zero_right] using hM hτ hs⟩
    have hdir_le : ‖((1 : ℝ), consensusKernelField ψ N x τ s)‖ ≤ 1 + CK := by
      rw [Prod.norm_mk, norm_one]; exact max_le (by linarith) (by linarith [hCK hτ hs])
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hfd_le hdir_le (norm_nonneg _) hCG_nn)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  set I : ℝ → F := fun τ ↦ ∫ s in (0 : ℝ)..N τ, G τ (x τ s)
  have hN_deriv : HasDerivWithinAt N (b t (N t) * N t) (Ici 0) t := by
    rw [hasPopulationGrowth_iff] at hN; exact hN.2.2.2 t ht.1
  have hN_slope : Tendsto (slope N t) (𝓝[Icc 0 T \ {t}] t) (𝓝 (b t (N t) * N t)) :=
    (hasDerivWithinAt_iff_tendsto_slope.1 hN_deriv).mono_left
      (nhdsWithin_mono t fun _ hy ↦ ⟨hy.1.1, hy.2⟩)
  have hbdry_lim := boundary_term_tendsto_zero hG hN hψ hx hX ht hCK0 hCK hN_slope
  have hbulk_lim : Tendsto
      (fun y ↦ ∫ s in (0 : ℝ)..N t, (Ioc (0 : ℝ) (N (min y t))).indicator
        (fun s ↦ (y - t)⁻¹ • (G y (x y s) - G t (x t s))) s) (𝓝[Icc 0 T \ {t}] t)
      (𝓝 (∫ s in (0 : ℝ)..N t,
        fderiv ℝ (Function.uncurry G) (t, x t s) (1, consensusKernelField ψ N x t s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ C_mvt) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with y _
      have hsm_y := hG.continuous.comp_stronglyMeasurable
        ((measurable_const (a := y)).prodMk (hx.measurable_slice y)).stronglyMeasurable
      have hsm_t := hG.continuous.comp_stronglyMeasurable
        ((measurable_const (a := t)).prodMk (hx.measurable_slice t)).stronglyMeasurable
      exact (((hsm_y.sub hsm_t).const_smul (y - t)⁻¹).indicator
        measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [uIoc_of_le (hN.pos ht.1).le]
      filter_upwards [volume.ae_ne (N (min y t))] with s hne' _
      by_cases hsy : s ∈ Ioc 0 (N (min y t))
      · set a := min y t; set b' := max y t
        have hsub : ‖G b' (x b' s) - G a (x a s)‖ ≤ C_mvt * (b' - a) :=
          comp_mvt_bound_of_mem hG hN hx hC_mvt (le_min hy.1.1 ht.1) min_le_max
            (max_le hy.1.2 ht.2) hsy.1.le (lt_of_le_of_ne hsy.2 hne')
        have hnorm_eq : ‖G y (x y s) - G t (x t s)‖ = ‖G b' (x b' s) - G a (x a s)‖ ∧
            |y - t| = b' - a := by
          rcases lt_or_gt_of_ne hy.2 with hlt | hgt
          · rw [norm_sub_rev (G y (x y s)), abs_of_neg (sub_neg.2 hlt), neg_sub]
            simp [a, b', min_eq_left hlt.le, max_eq_right hlt.le]
          · rw [abs_of_pos (sub_pos.2 hgt)]; simp [a, b', min_eq_right hgt.le, max_eq_left hgt.le]
        have hba_pos : 0 < b' - a := hnorm_eq.2 ▸ abs_pos.2 (sub_ne_zero.2 hy.2)
        rw [indicator_of_mem hsy, norm_smul, Real.norm_eq_abs, abs_inv, hnorm_eq.1, hnorm_eq.2]
        calc (b' - a)⁻¹ * ‖G b' (x b' s) - G a (x a s)‖
            ≤ (b' - a)⁻¹ * (C_mvt * (b' - a)) :=
              mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 hba_pos.le)
          _ = C_mvt := by field_simp [hba_pos.ne']
      · rw [indicator_of_notMem hsy, norm_zero]; exact hC_mvt_nn
    · rw [uIoc_of_le (hN.pos ht.1).le]
      filter_upwards [volume.ae_ne (N t)] with s hne' hs
      have hs_lt : s < N t := lt_of_le_of_ne hs.2 hne'
      have hfG := (hG.differentiable one_ne_zero (t, x t s)).hasFDerivAt
      have hd_comp : HasDerivWithinAt (fun u ↦ G u (x u s))
          (fderiv ℝ (Function.uncurry G) (t, x t s) (1, consensusKernelField ψ N x t s))
          (Icc 0 T) t := by
        simpa [Function.comp_def] using hfG.comp_hasDerivWithinAt t
          ((hasDerivWithinAt_id t (Icc 0 T)).prodMk
            (hasDerivWithinAt_slice_Icc0T hN hx ht ⟨hs.1.le, hs_lt⟩))
      have h_ev : ∀ᶠ y in 𝓝[Icc 0 T \ {t}] t, s ∈ Ioc 0 (N (min y t)) := by
        have hN_lim : Tendsto N (𝓝[Icc 0 T \ {t}] t) (𝓝 (N t)) :=
          (hN.continuousOn t ht.1).tendsto.mono_left (nhdsWithin_mono t fun _ hy ↦ hy.1.1)
        filter_upwards [hN_lim.eventually (lt_mem_nhds hs_lt)] with y hy
        exact ⟨hs.1, (le_total y t).elim (fun h ↦ by simpa [min_eq_left h] using hy.le)
          (fun h ↦ by simpa [min_eq_right h] using hs_lt.le)⟩
      refine (hasDerivWithinAt_iff_tendsto_slope.1 hd_comp).congr' ?_
      filter_upwards [h_ev] with y hy; rw [indicator_of_mem hy, slope_def_module]
  have hsplit : ∀ y ∈ Icc 0 T \ {t},
      (∫ s in (0 : ℝ)..N t, (Ioc (0 : ℝ) (N (min y t))).indicator
        (fun s ↦ (y - t)⁻¹ • (G y (x y s) - G t (x t s))) s) +
      slope N t y • G t (X t (N t)) +
      |y - t|⁻¹ • ∫ s in (N (min y t))..(N (max y t)),
        (G (max y t) (x (max y t) s) - G t (X t (N t))) = slope I t y := by
    intro y hy; symm
    have hNt0 : 0 ≤ N t := (hN.pos ht.1).le; have hNy0 : 0 ≤ N y := (hN.pos hy.1.1).le
    have hInt_t := integral_comp_intervalIntegrable hG hN hx ht
    have hInt_y := integral_comp_intervalIntegrable hG hN hx hy.1
    have hind_smul (r : ℝ) : (fun s ↦ (y - t)⁻¹ • (Ioc (0 : ℝ) r).indicator
        (fun s ↦ G y (x y s) - G t (x t s)) s) =
        (Ioc (0 : ℝ) r).indicator (fun s ↦ (y - t)⁻¹ • (G y (x y s) - G t (x t s))) := by
      ext s; by_cases hs : s ∈ Ioc 0 r <;> simp [hs]
    rcases lt_or_gt_of_ne hy.2 with hlt | hgt
    · have hNyt : N y ≤ N t := hN.monotoneOn hy.1.1 ht.1 hlt.le
      have hInt_t1 : IntervalIntegrable (fun s ↦ G t (x t s)) volume 0 (N y) :=
        hInt_t.mono_set (by rw [uIcc_of_le hNy0, uIcc_of_le hNt0]; exact Icc_subset_Icc_right hNyt)
      have hInt_t2 : IntervalIntegrable (fun s ↦ G t (x t s)) volume (N y) (N t) :=
        hInt_t.mono_set (by rw [uIcc_of_le hNyt, uIcc_of_le hNt0]; exact Icc_subset_Icc_left hNy0)
      have hdiff_int : I y - I t = (∫ s in (0 : ℝ)..N y, (G y (x y s) - G t (x t s))) -
          ∫ s in (N y)..(N t), G t (x t s) := by
        have hIt_eq : I t = (∫ s in (0 : ℝ)..N y, G t (x t s)) +
            ∫ s in (N y)..(N t), G t (x t s) :=
          (intervalIntegral.integral_add_adjacent_intervals hInt_t1 hInt_t2).symm
        have hs1 := intervalIntegral.integral_sub hInt_y hInt_t1
        change (∫ s in (0 : ℝ)..N y, G y (x y s)) - I t = _
        rw [hIt_eq, hs1]; abel
      have hslope_N : (y - t)⁻¹ • (N t - N y) • G t (X t (N t)) =
          -(slope N t y • G t (X t (N t))) := by
        rw [slope_def_field, smul_smul, ← neg_smul]; congr 1
        have hne : y - t ≠ 0 := sub_ne_zero.2 hlt.ne; field_simp [hne]; ring
      have hneg_inv : -((y - t)⁻¹ • ∫ s in (N y)..(N t), (G t (x t s) - G t (X t (N t)))) =
          |y - t|⁻¹ • ∫ s in (N y)..(N t), (G t (x t s) - G t (X t (N t))) := by
        rw [← neg_smul, abs_of_neg (sub_neg.2 hlt), ← inv_neg, neg_sub]
      rw [slope_def_module, hdiff_int, intervalIntegral_indicator_subset hNy0 hNyt,
        intervalIntegral_sub_const_right hInt_t2 (c := G t (X t (N t))), smul_sub, smul_add,
        ← intervalIntegral.integral_smul, hind_smul, hslope_N]
      simp only [min_eq_left hlt.le, max_eq_right hlt.le, ← hneg_inv]; abel
    · have hNty : N t ≤ N y := hN.monotoneOn ht.1 hy.1.1 hgt.le
      have hInt_y1 : IntervalIntegrable (fun s ↦ G y (x y s)) volume 0 (N t) :=
        hInt_y.mono_set (by rw [uIcc_of_le hNt0, uIcc_of_le hNy0]; exact Icc_subset_Icc_right hNty)
      have hInt_y2 : IntervalIntegrable (fun s ↦ G y (x y s)) volume (N t) (N y) :=
        hInt_y.mono_set (by rw [uIcc_of_le hNty, uIcc_of_le hNy0]; exact Icc_subset_Icc_left hNt0)
      have hdiff_int : I y - I t = (∫ s in (0 : ℝ)..N t, (G y (x y s) - G t (x t s))) +
          ∫ s in (N t)..(N y), G y (x y s) := by
        have hIy_eq : I y = (∫ s in (0 : ℝ)..N t, G y (x y s)) +
            ∫ s in (N t)..(N y), G y (x y s) :=
          (intervalIntegral.integral_add_adjacent_intervals hInt_y1 hInt_y2).symm
        have hs1 := intervalIntegral.integral_sub hInt_y1 hInt_t
        change I y - ∫ s in (0 : ℝ)..N t, G t (x t s) = _
        rw [hIy_eq, hs1]; abel
      have hslope_N : (y - t)⁻¹ • (N y - N t) • G t (X t (N t)) =
          slope N t y • G t (X t (N t)) := by rw [slope_def_field, smul_smul, div_eq_inv_mul]
      rw [slope_def_module, hdiff_int, intervalIntegral_indicator_subset hNt0 le_rfl,
        intervalIntegral_sub_const_right hInt_y2 (c := G t (X t (N t))), smul_add, smul_add,
        ← intervalIntegral.integral_smul, hind_smul, hslope_N]
      simp only [min_eq_right hgt.le, max_eq_left hgt.le, abs_of_pos (sub_pos.2 hgt)]; abel
  have hlim := (hbulk_lim.add (hN_slope.smul_const (G t (X t (N t))))).add hbdry_lim
  rw [add_zero, add_comm] at hlim
  exact hlim.congr' (eventually_mem_nhdsWithin.mono hsplit)

/-- Differentiation of `t ↦ ∫ s in 0..N t, G t (x t s)` on `[0, T]`. -/
theorem hasDerivWithinAt_integral_comp_movingBoundary
    {G : ℝ → EuclideanSpace ℝ (Fin d) → F} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..N τ, G τ (x τ s))
      ((b t (N t) * N t) • G t (X t (N t)) + ∫ s in (0 : ℝ)..N t, (deriv (fun τ ↦ G τ (x t s)) t +
        fderiv ℝ (G t) (x t s) (consensusKernelField ψ N x t s))) (Icc 0 T) t :=
  (hasDerivWithinAt_integral_comp_movingBoundary_uncurry hG hN hψ hx hX ht).congr_deriv <|
    congr_arg _ <| intervalIntegral.integral_congr fun s _ ↦
      fderiv_uncurry_pair_eq_add hG t (x t s) (consensusKernelField ψ N x t s)

/-- Differentiation of moving-domain averages (uncurried `fderiv` form) on `[0, T]`. -/
theorem hasDerivWithinAt_movingAvg_uncurry
    {G : ℝ → EuclideanSpace ℝ (Fin d) → F} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ (N τ)⁻¹ • ∫ s in (0 : ℝ)..N τ, G τ (x τ s))
      (-b t (N t) • ((N t)⁻¹ • ∫ s in (0 : ℝ)..N t, G t (x t s)) + b t (N t) • G t (X t (N t)) +
        (N t)⁻¹ • ∫ s in (0 : ℝ)..N t,
          fderiv ℝ (Function.uncurry G) (t, x t s) (1, consensusKernelField ψ N x t s))
      (Icc 0 T) t := by
  have hNt_pos : 0 < N t := hN.pos ht.1
  have hN_d : HasDerivWithinAt N (b t (N t) * N t) (Icc 0 T) t := by
    rw [hasPopulationGrowth_iff] at hN; exact (hN.2.2.2 t ht.1).mono Icc_subset_Ici_self
  have hNinv_d : HasDerivWithinAt (fun τ ↦ (N τ)⁻¹) (-(b t (N t) * (N t)⁻¹)) (Icc 0 T) t := by
    refine (hN_d.inv hNt_pos.ne').congr_deriv ?_; field_simp [hNt_pos.ne']
  refine (hNinv_d.smul
    (hasDerivWithinAt_integral_comp_movingBoundary_uncurry hG hN hψ hx hX ht)).congr_deriv ?_
  rw [smul_add, smul_smul, smul_smul, neg_smul, mul_left_comm, inv_mul_cancel₀ hNt_pos.ne', mul_one]
  module

/-- **Moving-domain Leibniz rule** on `[0, T]`. -/
theorem hasDerivWithinAt_movingAvg
    {G : ℝ → EuclideanSpace ℝ (Fin d) → F} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ (N τ)⁻¹ • ∫ s in (0 : ℝ)..N τ, G τ (x τ s))
      (-b t (N t) • ((N t)⁻¹ • ∫ s in (0 : ℝ)..N t, G t (x t s)) + b t (N t) • G t (X t (N t)) +
        (N t)⁻¹ • ∫ s in (0 : ℝ)..N t, (deriv (fun τ ↦ G τ (x t s)) t +
          fderiv ℝ (G t) (x t s) (consensusKernelField ψ N x t s))) (Icc 0 T) t :=
  (hasDerivWithinAt_movingAvg_uncurry hG hN hψ hx hX ht).congr_deriv <|
    congr_arg (_ + (N t)⁻¹ • ·) <| intervalIntegral.integral_congr fun s _ ↦
      fderiv_uncurry_pair_eq_add hG t (x t s) (consensusKernelField ψ N x t s)

/-- Global `[0, ∞)` moving-domain differentiation rule within `Ici 0`. -/
theorem hasDerivWithinAt_movingAvg_Ici
    {G : ℝ → EuclideanSpace ℝ (Fin d) → F} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ (N τ)⁻¹ • ∫ s in (0 : ℝ)..N τ, G τ (x τ s))
      (-b t (N t) • ((N t)⁻¹ • ∫ s in (0 : ℝ)..N t, G t (x t s)) + b t (N t) • G t (X t (N t)) +
        (N t)⁻¹ • ∫ s in (0 : ℝ)..N t, (deriv (fun τ ↦ G τ (x t s)) t +
          fderiv ℝ (G t) (x t s) (consensusKernelField ψ N x t s))) (Ici 0) t :=
  hasDerivWithinAt_Ici_of_Icc (hasDerivWithinAt_movingAvg hG hN hψ (hx (t + 1) (by linarith))
    (hX.mono Icc_subset_Ici_self) ⟨ht, by linarith⟩)

/-- Global `(0, ∞)` two-sided moving-domain differentiation rule. -/
theorem hasDerivAt_movingAvg
    {G : ℝ → EuclideanSpace ℝ (Fin d) → F} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ (N τ)⁻¹ • ∫ s in (0 : ℝ)..N τ, G τ (x τ s))
      (-b t (N t) • ((N t)⁻¹ • ∫ s in (0 : ℝ)..N t, G t (x t s)) + b t (N t) • G t (X t (N t)) +
        (N t)⁻¹ • ∫ s in (0 : ℝ)..N t, (deriv (fun τ ↦ G τ (x t s)) t +
          fderiv ℝ (G t) (x t s) (consensusKernelField ψ N x t s))) t :=
  (hasDerivWithinAt_movingAvg_Ici hG hN hψ hx hX ht.le).hasDerivAt (Ici_mem_nhds ht)
end CompleteCodomain
end MovingDomainDifferentiation

section SymmetrizationAndMoments

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
  {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

/-- The zeroth normalized microscopic moment equals `1` for all `t ≥ 0`. -/
theorem microMomentZero_eq_one (hN : HasPopulationGrowth b N) {t : ℝ} (ht : 0 ≤ t) :
    microMomentZero N t = 1 := by
  rw [microMomentZero_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (hN.pos ht).ne']

/-- The zeroth normalized microscopic moment has zero derivative within `[0, ∞)` for `t ≥ 0`. -/
theorem hasDerivWithinAt_microMomentZero (hN : HasPopulationGrowth b N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (microMomentZero N) 0 (Ici 0) t :=
  (hasDerivWithinAt_const t (Ici 0) (1 : ℝ)).congr (fun _ hu ↦ microMomentZero_eq_one hN hu)
    (microMomentZero_eq_one hN ht)

/-- The zeroth normalized microscopic moment has zero two-sided derivative for `t > 0`. -/
theorem hasDerivAt_microMomentZero (hN : HasPopulationGrowth b N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (microMomentZero N) 0 t :=
  (hasDerivWithinAt_microMomentZero hN ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma kernel_weight_diff_bound
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) (hψ : IsLipschitzCommWeight ψ Lψ) :
    ∃ M₀ Cψ : ℝ, 0 ≤ M₀ ∧ 0 ≤ Cψ ∧
      (∀ {t s : ℝ}, t ∈ Icc 0 T → s ∈ Icc 0 (N t) → ‖x t s‖ ≤ M₀) ∧
      ∀ {t s s' : ℝ}, t ∈ Icc 0 T → s ∈ Icc 0 (N t) → s' ∈ Icc 0 (N t) →
        ‖ψ ‖x t s' - x t s‖ • (x t s' - x t s)‖ ≤ Cψ * (2 * M₀) := by
  obtain ⟨M₀, hM₀, hM⟩ := hx.norm_le_bound
  have hψ0 : 0 ≤ ψ 0 := by rw [isLipschitzCommWeight_iff] at hψ; exact hψ.2.1 0 le_rfl
  have hLψ : 0 ≤ Lψ := by rw [isLipschitzCommWeight_iff] at hψ; exact hψ.1
  set Cψ : ℝ := ψ 0 + Lψ * (2 * M₀)
  refine ⟨M₀, Cψ, hM₀, by positivity, hM, fun {t s s'} ht hs hs' ↦ ?_⟩
  have hdiff : ‖x t s' - x t s‖ ≤ 2 * M₀ :=
    (norm_sub_le _ _).trans (by linarith [hM ht hs', hM ht hs])
  have hψ_nn : 0 ≤ ψ ‖x t s' - x t s‖ := by
    rw [isLipschitzCommWeight_iff] at hψ; exact hψ.2.1 _ (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg hψ_nn]
  exact mul_le_mul (commWeight_le_of_nonneg hψ (norm_nonneg _) hdiff) hdiff (norm_nonneg _)
    (by positivity)

private lemma integrable_kernel_prod
    (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun p : ℝ × ℝ ↦ ψ ‖x t p.2 - x t p.1‖ • (x t p.2 - x t p.1))
      ((volume.restrict (Ioc 0 (N t))).prod (volume.restrict (Ioc 0 (N t)))) := by
  obtain ⟨M₀, Cψ, _, _, _, hF_bd⟩ := kernel_weight_diff_bound hx hψ
  have hxm := hx.measurable_slice t
  have hdiff : Measurable (fun p : ℝ × ℝ ↦ x t p.2 - x t p.1) :=
    (hxm.comp measurable_snd).sub (hxm.comp measurable_fst)
  have hsm : StronglyMeasurable
      (fun p : ℝ × ℝ ↦ ψ (max ‖x t p.2 - x t p.1‖ 0) • (x t p.2 - x t p.1)) :=
    (((continuous_commWeight_max hψ).measurable.comp hdiff.norm).smul hdiff).stronglyMeasurable
  rw [show (fun p : ℝ × ℝ ↦ ψ (max ‖x t p.2 - x t p.1‖ 0) • (x t p.2 - x t p.1)) =
      fun p : ℝ × ℝ ↦ ψ ‖x t p.2 - x t p.1‖ • (x t p.2 - x t p.1) from
      funext fun _ ↦ by rw [max_eq_left (norm_nonneg _)]] at hsm
  refine (integrable_const (Cψ * (2 * M₀))).mono' hsm.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  exact hF_bd ht ⟨hp.1.1.le, hp.1.2⟩ ⟨hp.2.1.le, hp.2.2⟩

/-- Symmetry cancellation `\eqref{eq: Symm}`: the spatial average of the microscopic interaction
field vanishes at every `t ∈ [0, T]`. -/
theorem integral_consensusKernelField_eq_zero
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..N t, consensusKernelField ψ N x t s = 0 := by
  let F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun s s' ↦ ψ ‖x t s' - x t s‖ • (x t s' - x t s)
  have hF_int : IntegrableOn (Function.uncurry F) (uIoc 0 (N t) ×ˢ uIoc 0 (N t)) := by
    rw [uIoc_of_le (hN.pos ht.1).le, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integrable_kernel_prod hψ hx ht
  set J : EuclideanSpace ℝ (Fin d) := ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t, F s s'
  have hswap : J = -J := by
    calc J = ∫ s' in (0 : ℝ)..N t, ∫ s in (0 : ℝ)..N t, F s s' :=
          intervalIntegral_intervalIntegral_swap hF_int
      _ = ∫ s' in (0 : ℝ)..N t, ∫ s in (0 : ℝ)..N t, -F s' s :=
          intervalIntegral.integral_congr fun s' _ ↦ intervalIntegral.integral_congr fun s _ ↦ by
            dsimp only [F]; rw [norm_sub_rev, ← smul_neg, neg_sub]
      _ = -J := by simp_rw [intervalIntegral.integral_neg]; rfl
  have hJ0 : J = 0 := by
    simpa using congr_arg ((2 : ℝ)⁻¹ • ·)
      (show (2 : ℝ) • J = 0 by rw [two_smul]; nth_rw 2 [hswap]; exact add_neg_cancel J)
  calc ∫ s in (0 : ℝ)..N t, consensusKernelField ψ N x t s
      = ∫ s in (0 : ℝ)..N t, (N t)⁻¹ • ∫ s' in (0 : ℝ)..N t, F s s' :=
        intervalIntegral.integral_congr fun s _ ↦ consensusKernelField_def _ _ _ _ _
    _ = (N t)⁻¹ • J := intervalIntegral.integral_smul _ _
    _ = 0 := by rw [hJ0, smul_zero]

/-- Symmetrized energy identity `\eqref{eq: Symm}`:
`(N t)⁻¹ * ∫ s in 0..N t, ⟪x t s, consensusKernelField ψ N x t s⟫ =
-(1 / 2) * microDissipation ψ N x t`. -/
theorem inv_mul_integral_inner_consensusKernelField
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (N t)⁻¹ * ∫ s in (0 : ℝ)..N t, ⟪x t s, consensusKernelField ψ N x t s⟫ =
      -(1 / 2) * microDissipation ψ N x t := by
  have hNt : 0 ≤ N t := (hN.pos ht.1).le
  let G : ℝ → ℝ → ℝ := fun s s' ↦ ψ ‖x t s' - x t s‖ * ⟪x t s, x t s' - x t s⟫
  have hG_int_prod : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc 0 (N t))).prod (volume.restrict (Ioc 0 (N t)))) := by
    have hK := integrable_kernel_prod hψ hx ht
    have hx_fst : Integrable (fun p : ℝ × ℝ ↦ x t p.1)
        ((volume.restrict (Ioc 0 (N t))).prod (volume.restrict (Ioc 0 (N t)))) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hNt).1
        (hx.intervalIntegrable_slice hN ht)).comp_fst _
    obtain ⟨M₀, Cψ, hM₀, _, hM, hF_bd⟩ := kernel_weight_diff_bound hx hψ
    refine (integrable_const (M₀ * (Cψ * (2 * M₀)))).mono'
      ((continuous_inner.comp_aestronglyMeasurable₂ hx_fst.1 hK.1).congr (Eventually.of_forall
        fun p ↦ by dsimp [G, Function.uncurry]; rw [real_inner_smul_right])) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have heqG : Function.uncurry G p = ⟪x t p.1, ψ ‖x t p.2 - x t p.1‖ • (x t p.2 - x t p.1)⟫ := by
      dsimp only [Function.uncurry, G]; rw [real_inner_smul_right]
    rw [heqG, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hM ht ⟨hp.1.1.le, hp.1.2⟩)
      (hF_bd ht ⟨hp.1.1.le, hp.1.2⟩ ⟨hp.2.1.le, hp.2.2⟩) (norm_nonneg _) hM₀)
  have hG_int : IntegrableOn (Function.uncurry G) (uIoc 0 (N t) ×ˢ uIoc 0 (N t)) := by
    rwa [uIoc_of_le hNt, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  obtain ⟨M₀, Cψ, _, _, _, hF_bd⟩ := kernel_weight_diff_bound hx hψ
  have h_inner_eq (s : ℝ) (hs : s ∈ Icc 0 (N t)) :
      ⟪x t s, consensusKernelField ψ N x t s⟫ = (N t)⁻¹ * ∫ s' in (0 : ℝ)..N t, G s s' := by
    have hF_slice : IntervalIntegrable (fun s' ↦ ψ ‖x t s' - x t s‖ • (x t s' - x t s))
        volume 0 (N t) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hNt]
      have hdiff : Measurable (fun s' ↦ x t s' - x t s) :=
        (hx.measurable_slice t).sub measurable_const
      have hsm0 : StronglyMeasurable
          (fun s' ↦ ψ (max ‖x t s' - x t s‖ 0) • (x t s' - x t s)) :=
        (((continuous_commWeight_max hψ).measurable.comp hdiff.norm).smul hdiff).stronglyMeasurable
      rw [show (fun s' ↦ ψ (max ‖x t s' - x t s‖ 0) • (x t s' - x t s)) =
          fun s' ↦ ψ ‖x t s' - x t s‖ • (x t s' - x t s) from
          funext fun _ ↦ by rw [max_eq_left (norm_nonneg _)]] at hsm0
      refine (integrableOn_const (C := Cψ * (2 * M₀)) (hs := measure_Ioc_lt_top.ne)).mono'
        hsm0.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s' hs'
      exact hF_bd ht hs ⟨hs'.1.le, hs'.2⟩
    rw [consensusKernelField_def, real_inner_smul_right]; congr 1
    simpa [G, innerSL_apply_apply, real_inner_smul_right] using
      ((innerSL ℝ (x t s)).intervalIntegral_comp_comm hF_slice).symm
  set K : ℝ := ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t, G s s'
  have hK_swap : K = ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t, G s' s :=
    intervalIntegral_intervalIntegral_swap hG_int
  have h_pair_eq (s s' : ℝ) :
      G s s' + G s' s = -(ψ ‖x t s - x t s'‖ * ‖x t s - x t s'‖ ^ 2) := by
    dsimp only [G]; rw [norm_sub_rev (x t s') (x t s)]
    have hinner : ⟪x t s, x t s' - x t s⟫ + ⟪x t s', x t s - x t s'⟫ = -‖x t s - x t s'‖ ^ 2 :=
      calc ⟪x t s, x t s' - x t s⟫ + ⟪x t s', x t s - x t s'⟫
          = ⟪x t s, -(x t s - x t s')⟫ + ⟪x t s', x t s - x t s'⟫ := by rw [neg_sub]
        _ = ⟪x t s', x t s - x t s'⟫ - ⟪x t s, x t s - x t s'⟫ := by rw [inner_neg_right]; ring
        _ = ⟪x t s' - x t s, x t s - x t s'⟫ := (inner_sub_left _ _ _).symm
        _ = -‖x t s - x t s'‖ ^ 2 := by rw [← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    rw [← mul_add, hinner]; ring
  have hK_sum : 2 * K =
      - ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t, ψ ‖x t s - x t s'‖ * ‖x t s - x t s'‖ ^ 2 := by
    let G_swap : ℝ × ℝ → ℝ := Function.uncurry G ∘ Prod.swap
    calc 2 * K = (∫ s in Ioc 0 (N t), ∫ s' in Ioc 0 (N t), Function.uncurry G (s, s')) +
            ∫ s in Ioc 0 (N t), ∫ s' in Ioc 0 (N t), G_swap (s, s') := by
          rw [two_mul]
          nth_rw 1 [show K = ∫ s in Ioc 0 (N t), ∫ s' in Ioc 0 (N t), Function.uncurry G (s, s') by
            simp only [K, intervalIntegral.integral_of_le hNt, Function.uncurry]]
          rw [hK_swap]; congr 1
          simp only [intervalIntegral.integral_of_le hNt, G_swap, Function.comp_apply,
            Prod.swap_prod_mk, Function.uncurry]
      _ = ∫ s in Ioc 0 (N t), ∫ s' in Ioc 0 (N t),
            (Function.uncurry G (s, s') + G_swap (s, s')) :=
          (integral_integral_add hG_int_prod hG_int_prod.swap).symm
      _ = ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t,
            -(ψ ‖x t s - x t s'‖ * ‖x t s - x t s'‖ ^ 2) := by
          simp_rw [intervalIntegral.integral_of_le hNt]
          exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
            setIntegral_congr_fun measurableSet_Ioc fun s' _ ↦ by
              simpa [G_swap, Function.uncurry] using h_pair_eq s s'
      _ = _ := by simp_rw [intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_congr fun s hs ↦ h_inner_eq s (uIcc_of_le hNt ▸ hs),
    intervalIntegral.integral_const_mul, microDissipation_def]
  change (N t)⁻¹ * ((N t)⁻¹ * K) = _
  have h2K' : K = -(1 / 2) * ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t,
      ψ ‖x t s - x t s'‖ * ‖x t s - x t s'‖ ^ 2 := by linarith
  rw [h2K']; ring

/-- First-moment ODE `\eqref{eq: m_iDeriv}` (ii) on `[0, T]`:
`d/dt m₁(t) = -b(t, N_t) m₁(t) + b(t, N_t) X(t, N_t)`. -/
theorem hasDerivWithinAt_microMomentOne
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (microMomentOne N x)
      (-b t (N t) • microMomentOne N x t + b t (N t) • X t (N t)) (Icc 0 T) t := by
  let G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ y ↦ y
  have hd := hasDerivWithinAt_movingAvg (G := G) contDiff_snd hN hψ hx hX ht
  rw [show (fun τ ↦ (N τ)⁻¹ • ∫ s in (0 : ℝ)..N τ, G τ (x τ s)) = microMomentOne N x from
    funext fun τ ↦ (microMomentOne_def N x τ).symm] at hd
  refine hd.congr_deriv ?_
  have hcongr : ∫ s in (0 : ℝ)..N t, (deriv (fun τ ↦ G τ (x t s)) t +
      fderiv ℝ (G t) (x t s) (consensusKernelField ψ N x t s)) =
      ∫ s in (0 : ℝ)..N t, consensusKernelField ψ N x t s :=
    intervalIntegral.integral_congr fun s _ ↦ by simp [G, deriv_const']
  rw [hcongr, integral_consensusKernelField_eq_zero hN hψ hx ht, smul_zero, add_zero,
    ← microMomentOne_def]

/-- Global `[0, ∞)` first-moment ODE within `Ici 0`. -/
theorem hasDerivWithinAt_microMomentOne_Ici
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (microMomentOne N x)
      (-b t (N t) • microMomentOne N x t + b t (N t) • X t (N t)) (Ici 0) t :=
  hasDerivWithinAt_Ici_of_Icc (hasDerivWithinAt_microMomentOne hN hψ (hx (t + 1) (by linarith))
    (hX.mono Icc_subset_Ici_self) ⟨ht, by linarith⟩)

/-- Global `(0, ∞)` two-sided first-moment ODE. -/
theorem hasDerivAt_microMomentOne
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (microMomentOne N x) (-b t (N t) • microMomentOne N x t + b t (N t) • X t (N t)) t :=
  (hasDerivWithinAt_microMomentOne_Ici hN hψ hx hX ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Second-moment ODE `\eqref{eq: m_iDeriv}` (iii) on `[0, T]`. -/
theorem hasDerivWithinAt_microMomentTwo
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (microMomentTwo N x) (-b t (N t) * microMomentTwo N x t +
      b t (N t) * ‖X t (N t)‖ ^ 2 - microDissipation ψ N x t) (Icc 0 T) t := by
  let G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ y ↦ ‖y‖ ^ 2
  have hd := hasDerivWithinAt_movingAvg (G := G) (contDiff_snd.norm_sq ℝ) hN hψ hx hX ht
  rw [show (fun τ ↦ (N τ)⁻¹ • ∫ s in (0 : ℝ)..N τ, G τ (x τ s)) = microMomentTwo N x from
    funext fun τ ↦ by simp [G, microMomentTwo_def, smul_eq_mul]] at hd
  refine hd.congr_deriv ?_
  have hcongr : ∫ s in (0 : ℝ)..N t, (deriv (fun τ ↦ G τ (x t s)) t +
      fderiv ℝ (G t) (x t s) (consensusKernelField ψ N x t s)) =
      ∫ s in (0 : ℝ)..N t, 2 * ⟪x t s, consensusKernelField ψ N x t s⟫ :=
    intervalIntegral.integral_congr fun s _ ↦ by simp [G, deriv_const', fderiv_norm_sq_apply]
  have hdiss : (N t)⁻¹ • ∫ s in (0 : ℝ)..N t, (deriv (fun τ ↦ G τ (x t s)) t +
      fderiv ℝ (G t) (x t s) (consensusKernelField ψ N x t s)) = -microDissipation ψ N x t := by
    rw [smul_eq_mul, hcongr, intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm (N t)⁻¹ 2, mul_assoc, inv_mul_integral_inner_consensusKernelField hN hψ hx ht]; ring
  simp only [smul_eq_mul, ← microMomentTwo_def, G] at hdiss ⊢; rw [hdiss]; ring

/-- Global `[0, ∞)` second-moment ODE within `Ici 0`. -/
theorem hasDerivWithinAt_microMomentTwo_Ici
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (microMomentTwo N x) (-b t (N t) * microMomentTwo N x t +
      b t (N t) * ‖X t (N t)‖ ^ 2 - microDissipation ψ N x t) (Ici 0) t :=
  hasDerivWithinAt_Ici_of_Icc (hasDerivWithinAt_microMomentTwo hN hψ (hx (t + 1) (by linarith))
    (hX.mono Icc_subset_Ici_self) ⟨ht, by linarith⟩)

/-- Global `(0, ∞)` two-sided second-moment ODE. -/
theorem hasDerivAt_microMomentTwo
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (microMomentTwo N x) (-b t (N t) * microMomentTwo N x t +
      b t (N t) * ‖X t (N t)‖ ^ 2 - microDissipation ψ N x t) t :=
  (hasDerivWithinAt_microMomentTwo_Ici hN hψ hx hX ht.le).hasDerivAt (Ici_mem_nhds ht)
end SymmetrizationAndMoments
section VarianceEvolution

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
  {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma intervalIntegrable_inner_right {u : ℝ → EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hu : IntervalIntegrable u volume 0 R) (c : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable (fun s ↦ ⟪u s, c⟫) volume 0 R := by
  rw [show (fun s ↦ ⟪u s, c⟫) = fun s ↦ innerSL ℝ c (u s) from
    funext fun _ ↦ by rw [innerSL_apply_apply, real_inner_comm]]
  exact ⟨(innerSL ℝ c).integrable_comp hu.1, (innerSL ℝ c).integrable_comp hu.2⟩

private lemma integral_norm_sub_sq_eq {u : ℝ → EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hu1 : IntervalIntegrable u volume 0 R)
    (hu2 : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 R) (c : EuclideanSpace ℝ (Fin d)) :
    ∫ s in (0 : ℝ)..R, ‖u s - c‖ ^ 2 =
      (∫ s in (0 : ℝ)..R, ‖u s‖ ^ 2) - 2 * ⟪∫ s in (0 : ℝ)..R, u s, c⟫ + R * ‖c‖ ^ 2 := by
  have hi := intervalIntegrable_inner_right hu1 c
  have hcomm : ∫ s in (0 : ℝ)..R, ⟪u s, c⟫ = ⟪∫ s in (0 : ℝ)..R, u s, c⟫ := by
    simpa only [innerSL_apply_apply, real_inner_comm c, Function.comp_def] using
      (innerSL ℝ c).intervalIntegral_comp_comm hu1
  rw [intervalIntegral.integral_congr fun s _ ↦ norm_sub_sq_real (u s) c,
    intervalIntegral.integral_add (hu2.sub (hi.const_mul 2)) intervalIntegrable_const,
    intervalIntegral.integral_sub hu2 (hi.const_mul 2), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul, hcomm]

/-- Centered variance equals `m₂(t) - ‖m₁(t)‖²`. -/
theorem microVarianceCenter_eq_momentTwo_sub_norm_sq
    {t : ℝ} (hNt : 0 < N t) (hx1 : IntervalIntegrable (fun s ↦ x t s) volume 0 (N t))
    (hx2 : IntervalIntegrable (fun s ↦ ‖x t s‖ ^ 2) volume 0 (N t)) :
    microVarianceCenter N x t = microMomentTwo N x t - ‖microMomentOne N x t‖ ^ 2 := by
  rw [microVarianceCenter_def, integral_norm_sub_sq_eq hx1 hx2, microMomentOne_def,
    microMomentTwo_def, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNt.le), mul_pow]
  field_simp [hNt.ne']; ring

/-- Pairwise total variance equals `m₂(t) - ‖m₁(t)‖²`. -/
theorem microVariance_eq_momentTwo_sub_norm_sq
    {t : ℝ} (hNt : 0 < N t) (hx1 : IntervalIntegrable (fun s ↦ x t s) volume 0 (N t))
    (hx2 : IntervalIntegrable (fun s ↦ ‖x t s‖ ^ 2) volume 0 (N t)) :
    microVariance N x t = microMomentTwo N x t - ‖microMomentOne N x t‖ ^ 2 := by
  set I₁ := ∫ s in (0 : ℝ)..N t, x t s; set I₂ := ∫ s in (0 : ℝ)..N t, ‖x t s‖ ^ 2
  have hinner_int : IntervalIntegrable (fun s ↦ ⟪I₁, x t s⟫) volume 0 (N t) := by
    rw [show (fun s ↦ ⟪I₁, x t s⟫) = fun s ↦ ⟪x t s, I₁⟫ from funext fun _ ↦ real_inner_comm _ _]
    exact intervalIntegrable_inner_right hx1 I₁
  have hcomm : ∫ s in (0 : ℝ)..N t, ⟪I₁, x t s⟫ = ⟪I₁, I₁⟫ :=
    (innerSL ℝ I₁).intervalIntegral_comp_comm hx1
  have hdouble : ∫ s in (0 : ℝ)..N t, ∫ s' in (0 : ℝ)..N t, ‖x t s' - x t s‖ ^ 2 =
      2 * N t * I₂ - 2 * ‖I₁‖ ^ 2 := by
    rw [intervalIntegral.integral_congr fun s _ ↦ integral_norm_sub_sq_eq hx1 hx2 (x t s),
      intervalIntegral.integral_add
        (intervalIntegrable_const.sub (hinner_int.const_mul 2)) (hx2.const_mul _),
      intervalIntegral.integral_sub intervalIntegrable_const (hinner_int.const_mul 2),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcomm,
      real_inner_self_eq_norm_sq]
    ring
  rw [microVariance_def, hdouble, microMomentTwo_def, microMomentOne_def,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNt.le), mul_pow]
  field_simp [hNt.ne']; ring

/-- Equivalence of the double-integral and centered microscopic variance formulas. -/
theorem microVariance_eq_microVarianceCenter
    {t : ℝ} (hNt : 0 < N t) (hx1 : IntervalIntegrable (fun s ↦ x t s) volume 0 (N t))
    (hx2 : IntervalIntegrable (fun s ↦ ‖x t s‖ ^ 2) volume 0 (N t)) :
    microVariance N x t = microVarianceCenter N x t := by
  rw [microVariance_eq_momentTwo_sub_norm_sq hNt hx1 hx2,
    microVarianceCenter_eq_momentTwo_sub_norm_sq hNt hx1 hx2]

/-- Classical-solution specialization of `microVariance_eq_microVarianceCenter` on `[0, T]`. -/
theorem microVariance_eq_microVarianceCenter_of_sol
    (hN : HasPopulationGrowth b N) (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : microVariance N x t = microVarianceCenter N x t :=
  microVariance_eq_microVarianceCenter (hN.pos ht.1) (hx.intervalIntegrable_slice hN ht)
    (hx.intervalIntegrable_norm_sq hN ht)

/-- Classical-solution specialization of `microVariance_eq_momentTwo_sub_norm_sq` on `[0, T]`. -/
theorem microVariance_eq_momentTwo_sub_norm_sq_of_sol
    (hN : HasPopulationGrowth b N) (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    microVariance N x t = microMomentTwo N x t - ‖microMomentOne N x t‖ ^ 2 :=
  microVariance_eq_momentTwo_sub_norm_sq (hN.pos ht.1) (hx.intervalIntegrable_slice hN ht)
    (hx.intervalIntegrable_norm_sq hN ht)

/-- Nonnegativity of `microVariance N x t` whenever `0 ≤ N t`. -/
theorem microVariance_nonneg {t : ℝ} (hNt : 0 ≤ N t) : 0 ≤ microVariance N x t := by
  rw [microVariance_def]
  exact mul_nonneg (inv_nonneg.2 (mul_nonneg zero_le_two (sq_nonneg _)))
    (intervalIntegral.integral_nonneg hNt fun _ _ ↦
      intervalIntegral.integral_nonneg hNt fun _ _ ↦ sq_nonneg _)

/-- Decomposition `\pazocal{V}_X(x_t) = \pazocal{V}(x_t) + \pazocal{M}_1(t)` from Section 5. -/
theorem microBoundaryVariance_eq_add
    {t : ℝ} (hNt : 0 < N t) (hx1 : IntervalIntegrable (fun s ↦ x t s) volume 0 (N t))
    (hx2 : IntervalIntegrable (fun s ↦ ‖x t s‖ ^ 2) volume 0 (N t)) :
    microBoundaryVariance N X x t = microVariance N x t + microAvgBoundaryDistSq N X x t := by
  rw [microBoundaryVariance_def, integral_norm_sub_sq_eq hx1 hx2,
    microVariance_eq_momentTwo_sub_norm_sq hNt hx1 hx2, microAvgBoundaryDistSq_def,
    microMomentTwo_def, microMomentOne_def, norm_sub_sq_real, real_inner_smul_left]
  field_simp [hNt.ne']; ring

/-- Classical-solution specialization of `microBoundaryVariance_eq_add`. -/
theorem microBoundaryVariance_eq_add_of_sol
    (hN : HasPopulationGrowth b N) (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    microBoundaryVariance N X x t = microVariance N x t + microAvgBoundaryDistSq N X x t :=
  microBoundaryVariance_eq_add (hN.pos ht.1) (hx.intervalIntegrable_slice hN ht)
    (hx.intervalIntegrable_norm_sq hN ht)

/-- Evolution ODE `\eqref{eq: Distance_X-m_1}` on `[0, T]` for `‖m₁(t) - X(t, N_t)‖²`. -/
theorem hasDerivWithinAt_microAvgBoundaryDistSq
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX_cont : ContinuousOn (fun τ ↦ X τ (N τ)) (Icc 0 T))
    {X' : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hX_deriv : HasDerivWithinAt (fun τ ↦ X τ (N τ)) X' (Icc 0 T) t) :
    HasDerivWithinAt (microAvgBoundaryDistSq N X x)
      (-2 * b t (N t) * microAvgBoundaryDistSq N X x t -
        2 * ⟪X', microMomentOne N x t - X t (N t)⟫) (Icc 0 T) t := by
  refine (((((hasDerivWithinAt_microMomentOne hN hψ hx hX_cont ht).fun_sub hX_deriv).norm_sq).congr
    (fun τ _ ↦ microAvgBoundaryDistSq_def N X x τ)
    (microAvgBoundaryDistSq_def N X x t))).congr_deriv ?_
  rw [show (-b t (N t) • microMomentOne N x t + b t (N t) • X t (N t)) - X' =
      (-b t (N t)) • (microMomentOne N x t - X t (N t)) - X' by module,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (microMomentOne N x t - X t (N t)) X', ← microAvgBoundaryDistSq_def]; ring

/-- Global `[0, ∞)` evolution ODE for `microAvgBoundaryDistSq` within `Ici 0`. -/
theorem hasDerivWithinAt_microAvgBoundaryDistSq_Ici
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX_cont : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {X' : EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (ht : 0 ≤ t) (hX_deriv : HasDerivWithinAt (fun τ ↦ X τ (N τ)) X' (Ici 0) t) :
    HasDerivWithinAt (microAvgBoundaryDistSq N X x)
      (-2 * b t (N t) * microAvgBoundaryDistSq N X x t -
        2 * ⟪X', microMomentOne N x t - X t (N t)⟫) (Ici 0) t :=
  hasDerivWithinAt_Ici_of_Icc (hasDerivWithinAt_microAvgBoundaryDistSq hN hψ
    (hx (t + 1) (by linarith)) (hX_cont.mono Icc_subset_Ici_self) ⟨ht, by linarith⟩
    (hX_deriv.mono Icc_subset_Ici_self))

/-- **Lyapunov derivative for microscopic variance** `\eqref{eq: Liapunov_m1_Derivative}` on
`[0, T]`. -/
theorem hasDerivWithinAt_microVariance
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (microVariance N x)
      (-b t (N t) * microVariance N x t + b t (N t) * microAvgBoundaryDistSq N X x t -
        microDissipation ψ N x t) (Icc 0 T) t := by
  refine (((hasDerivWithinAt_microMomentTwo hN hψ hx hX ht).sub
    (hasDerivWithinAt_microMomentOne hN hψ hx hX ht).norm_sq).congr
    (fun τ hτ ↦ microVariance_eq_momentTwo_sub_norm_sq_of_sol hN hx hτ)
    (microVariance_eq_momentTwo_sub_norm_sq_of_sol hN hx ht)).congr_deriv ?_
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    microVariance_eq_momentTwo_sub_norm_sq_of_sol hN hx ht, microAvgBoundaryDistSq_def,
    norm_sub_sq_real]; ring

/-- Global `[0, ∞)` variance Lyapunov derivative within `Ici 0`. -/
theorem hasDerivWithinAt_microVariance_Ici
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (microVariance N x) (-b t (N t) * microVariance N x t +
      b t (N t) * microAvgBoundaryDistSq N X x t - microDissipation ψ N x t) (Ici 0) t :=
  hasDerivWithinAt_Ici_of_Icc (hasDerivWithinAt_microVariance hN hψ (hx (t + 1) (by linarith))
    (hX.mono Icc_subset_Ici_self) ⟨ht, by linarith⟩)

/-- Global `(0, ∞)` two-sided variance Lyapunov derivative. -/
theorem hasDerivAt_microVariance
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (microVariance N x) (-b t (N t) * microVariance N x t +
      b t (N t) * microAvgBoundaryDistSq N X x t - microDissipation ψ N x t) t :=
  (hasDerivWithinAt_microVariance_Ici hN hψ hx hX ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- **Lyapunov derivative for boundary-anchored variance** `\eqref{eq: Liapunov_X_Derivative}` on
`[0, T]`. -/
theorem hasDerivWithinAt_microBoundaryVariance
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX_cont : ContinuousOn (fun τ ↦ X τ (N τ)) (Icc 0 T)) {X' : EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (ht : t ∈ Icc 0 T) (hX_deriv : HasDerivWithinAt (fun τ ↦ X τ (N τ)) X' (Icc 0 T) t) :
    HasDerivWithinAt (microBoundaryVariance N X x) (-b t (N t) * microBoundaryVariance N X x t -
      2 * ⟪X', microMomentOne N x t - X t (N t)⟫ - microDissipation ψ N x t) (Icc 0 T) t := by
  refine (((hasDerivWithinAt_microVariance hN hψ hx hX_cont ht).add
    (hasDerivWithinAt_microAvgBoundaryDistSq hN hψ hx hX_cont ht hX_deriv)).congr
    (fun τ hτ ↦ microBoundaryVariance_eq_add_of_sol hN hx hτ)
    (microBoundaryVariance_eq_add_of_sol hN hx ht)).congr_deriv ?_
  rw [microBoundaryVariance_eq_add_of_sol hN hx ht]; ring

/-- Global `[0, ∞)` boundary-anchored variance Lyapunov derivative within `Ici 0`. -/
theorem hasDerivWithinAt_microBoundaryVariance_Ici
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX_cont : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {X' : EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (ht : 0 ≤ t) (hX_deriv : HasDerivWithinAt (fun τ ↦ X τ (N τ)) X' (Ici 0) t) :
    HasDerivWithinAt (microBoundaryVariance N X x) (-b t (N t) * microBoundaryVariance N X x t -
      2 * ⟪X', microMomentOne N x t - X t (N t)⟫ - microDissipation ψ N x t) (Ici 0) t :=
  hasDerivWithinAt_Ici_of_Icc (hasDerivWithinAt_microBoundaryVariance hN hψ
    (hx (t + 1) (by linarith)) (hX_cont.mono Icc_subset_Ici_self) ⟨ht, by linarith⟩
    (hX_deriv.mono Icc_subset_Ici_self))

/-- Global `(0, ∞)` two-sided boundary-anchored variance Lyapunov derivative. -/
theorem hasDerivAt_microBoundaryVariance
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hX_cont : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {X' : EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (ht : 0 < t) (hX_deriv : HasDerivWithinAt (fun τ ↦ X τ (N τ)) X' (Ici 0) t) :
    HasDerivAt (microBoundaryVariance N X x) (-b t (N t) * microBoundaryVariance N X x t -
      2 * ⟪X', microMomentOne N x t - X t (N t)⟫ - microDissipation ψ N x t) t :=
  (hasDerivWithinAt_microBoundaryVariance_Ici hN hψ hx hX_cont ht.le hX_deriv).hasDerivAt
    (Ici_mem_nhds ht)

/-- Dissipative specialization `\eqref{eq: X(t)_const}` when incoming opinion `X_c` is constant. -/
theorem hasDerivWithinAt_microBoundaryVariance_const
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (X_c : EuclideanSpace ℝ (Fin d))
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ (fun _ _ ↦ X_c) T x)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (microBoundaryVariance N (fun _ _ ↦ X_c) x)
      (-b t (N t) * microBoundaryVariance N (fun _ _ ↦ X_c) x t - microDissipation ψ N x t)
      (Ici 0) t := by
  simpa using hasDerivWithinAt_microBoundaryVariance_Ici hN hψ hx continuousOn_const ht
    (hasDerivWithinAt_const t (Ici 0) X_c)

end VarianceEvolution
end Papers.arxiv_2505_19791
