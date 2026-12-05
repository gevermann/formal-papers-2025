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

public import Papers.arxiv_2505_23273.WholeSequenceConvergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Kurdyka–Łojasiewicz Convergence Rates and Finite-Time Support Identification

This module formalizes the Attouch–Bolte KL convergence rate analysis (Theorem 2 of
Attouch–Bolte 2009, cited in lines 1369, 1394, and 1418 of `IP2025.tex`), the universal
sublinear/linear convergence rate part of Theorem 5.6 (`\label{conv-who}`, lines 1371–1372 and
1394), and the finite-time support identification property (line 1397):

1. **Attouch–Bolte KL tail-length convergence rates**:
   - `attouch_bolte_linear_rate`: for KL exponent $\varrho \in [0, 1/2]$, any sequence satisfying
     sufficient decrease and subgradient relative error converges R-linearly:
     $\|u^k - u^*\| \le C q^k$ with $q \in (0, 1)$.
   - `attouch_bolte_sublinear_rate`: for KL exponent $\varrho \in (1/2, 1)$, the sequence
     converges at rate $\|u^k - u^*\| \le C k^{-\frac{1 - \varrho}{2\varrho - 1}}$.
2. **Universal convergence rate of `Algorithm 1` (`Theorem 5.6`, first part)**:
   `mmSeq_sublinear_or_linear_rate_real` and `mmSeq_sublinear_or_linear_rate_complex`.
3. **Finite-time support identification (`eventually_signalSupport_mmSeq_eq`, line 1397)**:
   `norm_halfThresh_ge_of_ne_zero` and `eventually_signalSupport_mmSeq_eq`.

## Main declarations

* `Papers.«arxiv-2505.23273».klTailLength`
* `Papers.«arxiv-2505.23273».attouch_bolte_linear_rate`
* `Papers.«arxiv-2505.23273».attouch_bolte_sublinear_rate`
* `Papers.«arxiv-2505.23273».mmSeq_sublinear_or_linear_rate_real`
* `Papers.«arxiv-2505.23273».mmSeq_sublinear_or_linear_rate_complex`
* `Papers.«arxiv-2505.23273».norm_halfThresh_ge_of_ne_zero`
* `Papers.«arxiv-2505.23273».eventually_signalSupport_mmSeq_eq`

## Source correspondence

Anchored to `IP2025.tex` (Section 5.3, lines 1368–1398):

* Lines 1369, 1394, 1418: `klTailLength`, `attouch_bolte_linear_rate`,
  `attouch_bolte_sublinear_rate`.
* Theorem 5.6 (`\label{conv-who}`, lines 1371–1372, 1394):
  `mmSeq_sublinear_or_linear_rate_real`, `mmSeq_sublinear_or_linear_rate_complex`.
* Line 1397: `norm_halfThresh_ge_of_ne_zero`, `eventually_signalSupport_mmSeq_eq`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

namespace Papers.arxiv_2505_23273

/-! ### 1. Attouch–Bolte KL Tail-Length Convergence Rates -/

section KLConvergenceRates

/-- Tail length $S_k = \sum_{i=0}^\infty \|u^{k + i} - u^{k - 1 + i}\|$ for $k \ge 1$. -/
noncomputable def klTailLength {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  ∑' i : ℕ, ‖u (k + i) - u (k - 1 + i)‖

private lemma antitone_ge_limit_of_sufficient_decrease {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    {u_star : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ)
    (hdec : ∀ k : ℕ, ψ (u (k + 1)) + δ * ‖u (k + 1) - u k‖ ^ 2 ≤ ψ (u k))
    (hval_lim : Tendsto (fun k ↦ ψ (u k)) atTop (nhds (ψ u_star))) :
    Antitone (fun k ↦ ψ (u k)) ∧ ∀ k : ℕ, ψ u_star ≤ ψ (u k) := by
  have hant : Antitone (fun k ↦ ψ (u k)) := antitone_nat_of_succ_le fun k ↦ by
    have := hdec k
    have : 0 ≤ δ * ‖u (k + 1) - u k‖ ^ 2 := by positivity
    linarith
  have hge_star : ∀ k : ℕ, ψ u_star ≤ ψ (u k) := fun k ↦
    le_of_tendsto hval_lim (Filter.eventually_atTop.2 ⟨k, fun _ hkm ↦ hant hkm⟩)
  exact ⟨hant, hge_star⟩

private lemma deriv_const_mul_rpow_one_sub {c ϱ t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ c * s ^ (1 - ϱ)) t = c * (1 - ϱ) * t ^ (-ϱ) := by
  have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ (1 - ϱ)) (c * (1 - ϱ) * t ^ (-ϱ)) t := by
    refine ((Real.hasDerivAt_rpow_const (x := t) (p := 1 - ϱ)
      (Or.inl ht.ne')).const_mul c).congr_deriv ?_
    have hsub : 1 - ϱ - 1 = -ϱ := by ring
    rw [hsub]
    ring
  exact hd.deriv

private lemma summable_step_of_sufficient_decrease {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    {u_star : EuclideanSpace ℝ (Fin d)} {δ B η c : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hη : 0 < η) (hc : 0 < c) {ϱ : ℚ} (hϱ_mem : (ϱ : ℝ) ∈ Set.Ico 0 1)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : U ∈ 𝓝 u_star)
    (hdec : ∀ k : ℕ, ψ (u (k + 1)) + δ * ‖u (k + 1) - u k‖ ^ 2 ≤ ψ (u k))
    (hsubg : ∀ k : ℕ, ∃ ξ ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ (ψ z : EReal)) (u (k + 1)),
      ‖ξ‖ ≤ B * ‖u (k + 1) - u k‖)
    (hu_lim : Tendsto u atTop (nhds u_star))
    (hval_lim : Tendsto (fun k ↦ ψ (u k)) atTop (nhds (ψ u_star)))
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (fun z ↦ (ψ z : EReal)) U (ψ u_star) η
      (fun t ↦ c * t ^ (1 - (ϱ : ℝ)))) :
    Summable (fun k : ℕ ↦ ‖u (k + 1) - u k‖) := by
  obtain ⟨hant, hge_star⟩ := antitone_ge_limit_of_sufficient_decrease hδ hdec hval_lim
  by_cases hfin : ∃ k₀ : ℕ, ψ (u k₀) = ψ u_star
  · obtain ⟨k₀, hk₀⟩ := hfin
    have hzero : ∀ k ≥ k₀, ‖u (k + 1) - u k‖ = 0 := by
      intro k hk
      have hle_k : ψ (u k) ≤ ψ (u k₀) := hant hk
      have hge_k : ψ (u k₀) ≤ ψ (u k) := hk₀ ▸ hge_star k
      have hle_k1 : ψ (u (k + 1)) ≤ ψ (u k₀) := hant (hk.trans (Nat.le_succ k))
      have hge_k1 : ψ (u k₀) ≤ ψ (u (k + 1)) := hk₀ ▸ hge_star (k + 1)
      have hd := hdec k
      have hsq0 : ‖u (k + 1) - u k‖ ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
    exact summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk ↦
      hzero k (Nat.not_lt.1 (Finset.mem_range.not.1 hk))
  · push Not at hfin
    have hstrict : ∀ k : ℕ, ψ u_star < ψ (u k) := fun k ↦
      lt_of_le_of_ne (hge_star k) (Ne.symm (hfin k))
    set p_exp : ℝ := 1 - (ϱ : ℝ)
    have hp_pos : 0 < p_exp := sub_pos.2 hϱ_mem.2
    let Δ : ℕ → ℝ := fun k ↦ c * (ψ (u k) - ψ u_star) ^ p_exp
    have hev_U : ∀ᶠ k in atTop, u (k + 1) ∈ U :=
      (hu_lim.comp (tendsto_add_atTop_nat 1)).eventually hU
    have hev_η : ∀ᶠ k in atTop, ψ (u (k + 1)) < ψ u_star + η :=
      (hval_lim.comp (tendsto_add_atTop_nat 1)).eventually
        (gt_mem_nhds (lt_add_of_pos_right _ hη))
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hev_U.and hev_η)
    have hkl_diff : ∀ k ≥ K,
        2 * ‖u (k + 2) - u (k + 1)‖ ≤
          (B / δ) * (Δ (k + 1) - Δ (k + 2)) + ‖u (k + 1) - u k‖ := by
      intro k hk
      obtain ⟨hkU, hkη⟩ := hK k hk
      obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hsubg k
      have hkl_ineq := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).2
        (u (k + 1)) hkU (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (by simp only [EReal.toReal_coe]; exact ⟨hstrict (k + 1), hkη⟩)
        ξ hξ_mem
      simp only [EReal.toReal_coe] at hkl_ineq
      set tk : ℝ := ψ (u (k + 1)) - ψ u_star
      set tk1 : ℝ := ψ (u (k + 2)) - ψ u_star
      have htk_pos : 0 < tk := sub_pos.2 (hstrict (k + 1))
      have htk1_pos : 0 < tk1 := sub_pos.2 (hstrict (k + 2))
      have htk_ge : tk1 ≤ tk := sub_le_sub_right (hant (Nat.le_succ (k + 1))) _
      have hd_eq : deriv (fun t : ℝ ↦ c * t ^ p_exp) tk =
          c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ)) :=
        deriv_const_mul_rpow_one_sub htk_pos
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
        rw [sub_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, mul_assoc, ← Real.sqrt_mul ha_nn]
          at hsq
        linarith
      have hnorm_le_sqrt : ‖u (k + 2) - u (k + 1)‖ ≤ Real.sqrt (a_val * b_val) := by
        calc ‖u (k + 2) - u (k + 1)‖
            = Real.sqrt (‖u (k + 2) - u (k + 1)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (a_val * b_val) := Real.sqrt_le_sqrt hsq_le
      linarith
    have hΔ_nn_all : ∀ k : ℕ, 0 ≤ Δ k := fun k ↦
      mul_nonneg hc.le (Real.rpow_nonneg (sub_pos.2 (hstrict k)).le _)
    have htail_sum : Summable (fun i : ℕ ↦ ‖u (K + 1 + i + 1) - u (K + 1 + i)‖) := by
      refine summable_of_sum_range_le (c := ‖u (K + 1) - u K‖ + (B / δ) * Δ (K + 1))
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      cases m with
      | zero =>
        have hΔ_nn : 0 ≤ Δ (K + 1) := hΔ_nn_all (K + 1)
        simp only [Finset.range_zero, Finset.sum_empty]
        positivity
      | succ m =>
        have htel : ∑ i ∈ Finset.range (m + 1), ‖u (K + 1 + i + 1) - u (K + 1 + i)‖ +
            ‖u (K + 1 + m + 1) - u (K + 1 + m)‖ ≤
            ‖u (K + 1) - u K‖ + (B / δ) * (Δ (K + 1) - Δ (K + 1 + (m + 1))) := by
          induction m with
          | zero =>
            have h0 := hkl_diff K le_rfl
            have ha1 : K + 2 = K + 1 + 1 := by ring
            have ha2 : K + 1 + 0 + 1 = K + 1 + 1 := by ring
            have ha3 : K + 1 + 0 = K + 1 := by ring
            have ha4 : K + (0 + 1) = K + 1 := by ring
            rw [ha1] at h0
            rw [Finset.range_one, Finset.sum_singleton, ha2, ha3, ha4]
            linarith
          | succ m ihm =>
            rw [Finset.sum_range_succ]
            have h1 := hkl_diff (K + (m + 1)) (Nat.le_add_right K (m + 1))
            have ha1 : K + (m + 1) + 1 = K + 1 + (m + 1) := by ring
            have ha2 : K + (m + 1) + 2 = K + 1 + (m + 1) + 1 := by ring
            have ha3 : K + 1 + (m + 1 + 1) = K + 1 + (m + 1) + 1 := by ring
            have hadd_m : K + (m + 1) = K + 1 + m := by ring
            rw [ha1, ha2, hadd_m] at h1
            have h_eq1 : K + 1 + (m + 1) + 1 = K + 1 + (m + 1) + 1 := rfl
            have h_eq2 : K + 1 + m + 1 = K + 1 + (m + 1) := by ring
            rw [h_eq2] at ihm
            rw [ha3]
            have htel_rhs : (B / δ) * (Δ (K + 1) - Δ (K + 1 + (m + 1))) +
                (B / δ) * (Δ (K + 1 + (m + 1)) - Δ (K + 1 + (m + 1) + 1)) =
                (B / δ) * (Δ (K + 1) - Δ (K + 1 + (m + 1) + 1)) := by ring
            linarith
        have hlast_nn : 0 ≤ ‖u (K + 1 + m + 1) - u (K + 1 + m)‖ := norm_nonneg _
        have hΔ_nn2 : 0 ≤ Δ (K + 1 + (m + 1)) := hΔ_nn_all (K + 1 + (m + 1))
        have hBδ_nn : 0 ≤ (B / δ) * Δ (K + 1 + (m + 1)) :=
          mul_nonneg (div_nonneg hB.le hδ.le) hΔ_nn2
        have hexp_Δ : (B / δ) * (Δ (K + 1) - Δ (K + 1 + (m + 1))) =
            (B / δ) * Δ (K + 1) - (B / δ) * Δ (K + 1 + (m + 1)) := by ring
        linarith
    rw [← summable_nat_add_iff (K + 1)]
    exact htail_sum.congr fun i ↦ by
      rw [show i + (K + 1) + 1 = K + 1 + i + 1 by ring, show i + (K + 1) = K + 1 + i by ring]

private lemma norm_sub_lim_le_klTailLength {d : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin d)} {u_star : EuclideanSpace ℝ (Fin d)}
    (hsum : Summable (fun k : ℕ ↦ ‖u (k + 1) - u k‖))
    (hu_lim : Tendsto u atTop (nhds u_star)) (k : ℕ) :
    ‖u k - u_star‖ ≤ klTailLength u (k + 1) := by
  have hsum_k : Summable (fun i : ℕ ↦ u (k + 1 + i) - u (k + i)) := by
    refine Summable.of_norm ?_
    have hshift := (summable_nat_add_iff k).2 hsum
    exact hshift.congr fun i ↦ by
      rw [show i + k + 1 = k + 1 + i by ring, show i + k = k + i by ring]
  have htsum_eq : (∑' i : ℕ, (u (k + 1 + i) - u (k + i))) = u_star - u k := by
    have hpart : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (u (k + 1 + i) - u (k + i)))
        atTop (nhds (u_star - u k)) := by
      have htel : ∀ N : ℕ, ∑ i ∈ Finset.range N, (u (k + 1 + i) - u (k + i)) =
          u (k + N) - u k := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          have : k + (N + 1) = k + 1 + N := by ring
          rw [this]; abel
      simp_rw [htel]
      exact ((hu_lim.comp (tendsto_add_atTop_nat k)).congr (fun N ↦ by
        simp [Nat.add_comm])).sub (tendsto_const_nhds (x := u k))
    exact tendsto_nhds_unique hsum_k.hasSum.tendsto_sum_nat hpart
  have hnorm_le := norm_tsum_le_tsum_norm hsum_k.norm
  rw [htsum_eq, norm_sub_rev] at hnorm_le
  simpa [klTailLength, Nat.add_sub_cancel] using hnorm_le

private lemma klTailLength_sub_succ {d : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    (hsum : Summable (fun k : ℕ ↦ ‖u (k + 1) - u k‖)) {k : ℕ} (hk : 1 ≤ k) :
    klTailLength u k - klTailLength u (k + 1) = ‖u k - u (k - 1)‖ := by
  have hsum_k : Summable (fun i : ℕ ↦ ‖u (k + i) - u (k - 1 + i)‖) := by
    have hshift := (summable_nat_add_iff (k - 1)).2 hsum
    refine hshift.congr fun i ↦ ?_
    have h1 : i + (k - 1) + 1 = k + i := by omega
    have h2 : i + (k - 1) = k - 1 + i := by omega
    rw [h1, h2]
  have hsplit := hsum_k.tsum_eq_zero_add
  have h0 : ‖u (k + 0) - u (k - 1 + 0)‖ = ‖u k - u (k - 1)‖ := by simp
  have htail : (∑' i : ℕ, ‖u (k + (i + 1)) - u (k - 1 + (i + 1))‖) = klTailLength u (k + 1) := by
    unfold klTailLength
    refine tsum_congr fun i ↦ ?_
    have h1 : k + (i + 1) = k + 1 + i := by omega
    have h2 : k - 1 + (i + 1) = k + 1 - 1 + i := by omega
    rw [h1, h2]
  have hk_def : klTailLength u k = ∑' i : ℕ, ‖u (k + i) - u (k - 1 + i)‖ := rfl
  linarith

private lemma klTailLength_nonneg {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ klTailLength u k :=
  tsum_nonneg fun _ ↦ norm_nonneg _

private lemma klTailLength_antitone {d : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    (hsum : Summable (fun k : ℕ ↦ ‖u (k + 1) - u k‖)) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    klTailLength u m ≤ klTailLength u k := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d' with
  | zero => simp
  | succ d' ih =>
    have hstep := klTailLength_sub_succ hsum (by omega : 1 ≤ k + d')
    have hnn : 0 ≤ ‖u (k + d') - u (k + d' - 1)‖ := norm_nonneg _
    have h1 : klTailLength u (k + (d' + 1)) ≤ klTailLength u (k + d') := by
      have : k + (d' + 1) = k + d' + 1 := by ring
      rw [this]; linarith
    exact h1.trans (ih (by omega))

private lemma klTailLength_rec {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    {u_star : EuclideanSpace ℝ (Fin d)} {δ B η c : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (_hη : 0 < η) (hc : 0 < c) {ϱ : ℚ} (hϱ_mem : (ϱ : ℝ) ∈ Set.Ico 0 1)
    {U : Set (EuclideanSpace ℝ (Fin d))} (_hU : U ∈ 𝓝 u_star)
    (hdec : ∀ k : ℕ, ψ (u (k + 1)) + δ * ‖u (k + 1) - u k‖ ^ 2 ≤ ψ (u k))
    (hsubg : ∀ k : ℕ, ∃ ξ ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ (ψ z : EReal)) (u (k + 1)),
      ‖ξ‖ ≤ B * ‖u (k + 1) - u k‖)
    (hstrict : ∀ k : ℕ, ψ u_star < ψ (u k))
    (hsum : Summable (fun k : ℕ ↦ ‖u (k + 1) - u k‖))
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (fun z ↦ (ψ z : EReal)) U (ψ u_star) η
      (fun t ↦ c * t ^ (1 - (ϱ : ℝ))))
    {k : ℕ} (hk : 1 ≤ k) (hmem : ∀ m ≥ k, u m ∈ U ∧ ψ (u m) < ψ u_star + η) :
    klTailLength u (k + 1) ≤
      (klTailLength u k - klTailLength u (k + 1)) +
        (B / δ) * (c * (ψ (u k) - ψ u_star) ^ (1 - (ϱ : ℝ))) := by
  have hant : Antitone (fun m ↦ ψ (u m)) := antitone_nat_of_succ_le fun m ↦ by
    have := hdec m
    have : 0 ≤ δ * ‖u (m + 1) - u m‖ ^ 2 := by positivity
    linarith
  set p_exp : ℝ := 1 - (ϱ : ℝ)
  have hp_pos : 0 < p_exp := sub_pos.2 hϱ_mem.2
  let Δ : ℕ → ℝ := fun m ↦ c * (ψ (u m) - ψ u_star) ^ p_exp
  have hstep_ineq : ∀ m ≥ k - 1,
      2 * ‖u (m + 2) - u (m + 1)‖ ≤
        (B / δ) * (Δ (m + 1) - Δ (m + 2)) + ‖u (m + 1) - u m‖ := by
    intro m hm
    have hm1 : m + 1 ≥ k := by omega
    obtain ⟨hmU, hmη⟩ := hmem (m + 1) hm1
    obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hsubg m
    have hkl_ineq := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).2
      (u (m + 1)) hmU (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (by simp only [EReal.toReal_coe]; exact ⟨hstrict (m + 1), hmη⟩)
      ξ hξ_mem
    simp only [EReal.toReal_coe] at hkl_ineq
    set tm : ℝ := ψ (u (m + 1)) - ψ u_star
    set tm1 : ℝ := ψ (u (m + 2)) - ψ u_star
    have htm_pos : 0 < tm := sub_pos.2 (hstrict (m + 1))
    have htm1_pos : 0 < tm1 := sub_pos.2 (hstrict (m + 2))
    have htm_ge : tm1 ≤ tm := sub_le_sub_right (hant (Nat.le_succ (m + 1))) _
    have hd_eq : deriv (fun t : ℝ ↦ c * t ^ p_exp) tm =
        c * (1 - (ϱ : ℝ)) * tm ^ (-(ϱ : ℝ)) :=
      deriv_const_mul_rpow_one_sub htm_pos
    rw [hd_eq] at hkl_ineq
    have hφ'_pos : 0 < c * (1 - (ϱ : ℝ)) * tm ^ (-(ϱ : ℝ)) := by positivity
    have hprod_ge : 1 ≤ (c * (1 - (ϱ : ℝ)) * tm ^ (-(ϱ : ℝ))) * (B * ‖u (m + 1) - u m‖) :=
      hkl_ineq.trans (mul_le_mul_of_nonneg_left hξ_norm hφ'_pos.le)
    have hconc := rpow_one_sub_sub_ge_deriv_mul hc hϱ_mem.1 hϱ_mem.2 htm1_pos.le htm_pos htm_ge
    have hdiff_eq : tm - tm1 = ψ (u (m + 1)) - ψ (u (m + 2)) := by dsimp [tm, tm1]; ring
    rw [hdiff_eq] at hconc
    have hΔ_ge : (c * (1 - (ϱ : ℝ)) * tm ^ (-(ϱ : ℝ))) * (δ * ‖u (m + 2) - u (m + 1)‖ ^ 2) ≤
        Δ (m + 1) - Δ (m + 2) := by
      have hstep_dec : δ * ‖u (m + 2) - u (m + 1)‖ ^ 2 ≤ ψ (u (m + 1)) - ψ (u (m + 2)) := by
        linarith [hdec (m + 1)]
      exact (mul_le_mul_of_nonneg_left hstep_dec hφ'_pos.le).trans hconc
    have hsq_le : ‖u (m + 2) - u (m + 1)‖ ^ 2 ≤
        ((B / δ) * (Δ (m + 1) - Δ (m + 2))) * ‖u (m + 1) - u m‖ := by
      have h1 : δ * ‖u (m + 2) - u (m + 1)‖ ^ 2 ≤
          (δ * ‖u (m + 2) - u (m + 1)‖ ^ 2) *
            ((c * (1 - (ϱ : ℝ)) * tm ^ (-(ϱ : ℝ))) * (B * ‖u (m + 1) - u m‖)) :=
        le_mul_of_one_le_right (by positivity) hprod_ge
      have h2 : (δ * ‖u (m + 2) - u (m + 1)‖ ^ 2) *
          ((c * (1 - (ϱ : ℝ)) * tm ^ (-(ϱ : ℝ))) * (B * ‖u (m + 1) - u m‖)) =
          δ * (((c * (1 - (ϱ : ℝ)) * tm ^ (-(ϱ : ℝ))) * (δ * ‖u (m + 2) - u (m + 1)‖ ^ 2)) *
            ((B / δ) * ‖u (m + 1) - u m‖)) := by
        field_simp [hδ.ne']
      rw [h2] at h1
      have h3 := le_of_mul_le_mul_left h1 hδ
      have h4 : ((c * (1 - (ϱ : ℝ)) * tm ^ (-(ϱ : ℝ))) * (δ * ‖u (m + 2) - u (m + 1)‖ ^ 2)) *
          ((B / δ) * ‖u (m + 1) - u m‖) ≤
          (Δ (m + 1) - Δ (m + 2)) * ((B / δ) * ‖u (m + 1) - u m‖) :=
        mul_le_mul_of_nonneg_right hΔ_ge (by positivity)
      linarith [show (Δ (m + 1) - Δ (m + 2)) * ((B / δ) * ‖u (m + 1) - u m‖) =
        ((B / δ) * (Δ (m + 1) - Δ (m + 2))) * ‖u (m + 1) - u m‖ by ring]
    set a_val : ℝ := (B / δ) * (Δ (m + 1) - Δ (m + 2))
    set b_val : ℝ := ‖u (m + 1) - u m‖
    have ha_nn : 0 ≤ a_val := by
      have hΔ_mono : Δ (m + 2) ≤ Δ (m + 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow htm1_pos.le htm_ge hp_pos.le) hc.le
      dsimp [a_val]
      positivity
    have hb_nn : 0 ≤ b_val := norm_nonneg _
    have hamgm : 2 * Real.sqrt (a_val * b_val) ≤ a_val + b_val := by
      have hsq : 0 ≤ (Real.sqrt a_val - Real.sqrt b_val) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, mul_assoc, ← Real.sqrt_mul ha_nn] at hsq
      linarith
    have hnorm_le_sqrt : ‖u (m + 2) - u (m + 1)‖ ≤ Real.sqrt (a_val * b_val) := by
      calc ‖u (m + 2) - u (m + 1)‖
          = Real.sqrt (‖u (m + 2) - u (m + 1)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (a_val * b_val) := Real.sqrt_le_sqrt hsq_le
    linarith
  have hΔ_nn_all : ∀ m : ℕ, 0 ≤ Δ m := fun m ↦
    mul_nonneg hc.le (Real.rpow_nonneg (sub_pos.2 (hstrict m)).le _)
  have hpart_le : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, ‖u (k + 1 + i) - u (k + i)‖ ≤
        ‖u k - u (k - 1)‖ + (B / δ) * Δ k := by
    intro N
    cases N with
    | zero =>
      have hΔ_nn : 0 ≤ Δ k := hΔ_nn_all k
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ N =>
      have htel : ∑ i ∈ Finset.range (N + 1), ‖u (k + 1 + i) - u (k + i)‖ +
          ‖u (k + 1 + N) - u (k + N)‖ ≤
          ‖u k - u (k - 1)‖ + (B / δ) * (Δ k - Δ (k + (N + 1))) := by
        induction N with
        | zero =>
          have h0 := hstep_ineq (k - 1) le_rfl
          have ha1 : k - 1 + 1 = k := by omega
          have ha2 : k - 1 + 2 = k + 1 := by omega
          rw [ha1, ha2] at h0
          rw [Finset.range_one, Finset.sum_singleton,
            show k + 1 + 0 = k + 1 by ring, show k + 0 = k by ring,
            show k + (0 + 1) = k + 1 by ring]
          linarith
        | succ N ihN =>
          rw [Finset.sum_range_succ]
          have h1 := hstep_ineq (k + N) (by omega)
          have ha1 : k + N + 1 = k + 1 + N := by ring
          have ha2 : k + N + 2 = k + 1 + (N + 1) := by ring
          have ha3 : k + (N + 1 + 1) = k + 1 + (N + 1) := by ring
          have ha4 : k + (N + 1) = k + 1 + N := by ring
          rw [ha1, ha2] at h1
          rw [ha4] at ihN ⊢
          rw [ha3]
          have hexp_Δ : (B / δ) * (Δ k - Δ (k + 1 + N)) +
              (B / δ) * (Δ (k + 1 + N) - Δ (k + 1 + (N + 1))) =
              (B / δ) * (Δ k - Δ (k + 1 + (N + 1))) := by ring
          linarith
      have hlast_nn : 0 ≤ ‖u (k + 1 + N) - u (k + N)‖ := norm_nonneg _
      have hΔ_nn : 0 ≤ Δ (k + (N + 1)) := hΔ_nn_all (k + (N + 1))
      have hBδ_nn : 0 ≤ (B / δ) * Δ (k + (N + 1)) := mul_nonneg (div_nonneg hB.le hδ.le) hΔ_nn
      have hexp_Δ : (B / δ) * (Δ k - Δ (k + (N + 1))) =
          (B / δ) * Δ k - (B / δ) * Δ (k + (N + 1)) := by ring
      linarith
  have hsum_k1 : Summable (fun i : ℕ ↦ ‖u (k + 1 + i) - u (k + i)‖) := by
    have hshift := (summable_nat_add_iff k).2 hsum
    exact hshift.congr fun i ↦ by
      rw [show i + k + 1 = k + 1 + i by ring, show i + k = k + i by ring]
  have htsum_le := hsum_k1.tsum_le_of_sum_range_le hpart_le
  rw [klTailLength_sub_succ hsum hk]
  simpa [klTailLength, Nat.add_sub_cancel, Δ] using htsum_le

/-- **Attouch–Bolte R-linear rate (`ϱ ∈ [0, 1/2]`)**: under sufficient decrease, subgradient
relative error, and the KL property with exponent `ϱ ∈ [0, 1/2]`, there exist `C > 0` and
`q ∈ (0, 1)` such that `‖u k - u_star‖ ≤ C * q ^ k` for all `k`. -/
theorem attouch_bolte_linear_rate {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    {u_star : EuclideanSpace ℝ (Fin d)} {δ B η c : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hη : 0 < η) (hc : 0 < c) {ϱ : ℚ} (hϱ0 : 0 ≤ (ϱ : ℝ)) (hϱ_half : (ϱ : ℝ) ≤ 1 / 2)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : U ∈ 𝓝 u_star)
    (hdec : ∀ k : ℕ, ψ (u (k + 1)) + δ * ‖u (k + 1) - u k‖ ^ 2 ≤ ψ (u k))
    (hsubg : ∀ k : ℕ, ∃ ξ ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ (ψ z : EReal)) (u (k + 1)),
      ‖ξ‖ ≤ B * ‖u (k + 1) - u k‖)
    (hu_lim : Tendsto u atTop (nhds u_star))
    (hval_lim : Tendsto (fun k ↦ ψ (u k)) atTop (nhds (ψ u_star)))
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (fun z ↦ (ψ z : EReal)) U (ψ u_star) η
      (fun t ↦ c * t ^ (1 - (ϱ : ℝ)))) :
    ∃ C > (0 : ℝ), ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖u k - u_star‖ ≤ C * q ^ k := by
  have hϱ_mem : (ϱ : ℝ) ∈ Set.Ico 0 1 := ⟨hϱ0, by linarith⟩
  obtain ⟨hant, hge_star⟩ := antitone_ge_limit_of_sufficient_decrease hδ hdec hval_lim
  by_cases hfin : ∃ k₀ : ℕ, ψ (u k₀) = ψ u_star
  · obtain ⟨k₀, hk₀⟩ := hfin
    have hconst : ∀ k ≥ k₀, u k = u_star := by
      have hconst0 : ∀ k ≥ k₀, u k = u k₀ := by
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction m with
        | zero => rfl
        | succ m ih =>
          have hle_k : ψ (u (k₀ + m)) ≤ ψ (u k₀) := hant (Nat.le_add_right k₀ m)
          have hge_k : ψ (u k₀) ≤ ψ (u (k₀ + m)) := hk₀ ▸ hge_star (k₀ + m)
          have hle_k1 : ψ (u (k₀ + m + 1)) ≤ ψ (u k₀) := hant (Nat.le_add_right k₀ (m + 1))
          have hge_k1 : ψ (u k₀) ≤ ψ (u (k₀ + m + 1)) := hk₀ ▸ hge_star (k₀ + m + 1)
          have hd := hdec (k₀ + m)
          have hsq0 : ‖u (k₀ + m + 1) - u (k₀ + m)‖ ^ 2 ≤ 0 := by nlinarith
          have heq_step : u (k₀ + m + 1) = u (k₀ + m) :=
            sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))
          rw [← add_assoc, heq_step, ih (Nat.le_add_right k₀ m)]
      have huk₀ : u k₀ = u_star :=
        tendsto_nhds_unique
          (tendsto_const_nhds.congr'
            ((eventually_ge_atTop k₀).mono fun k hk ↦ (hconst0 k hk).symm))
          hu_lim
      exact fun k hk ↦ (hconst0 k hk).trans huk₀
    let C : ℝ := 1 + ∑ i ∈ Finset.range k₀, ‖u i - u_star‖ * (2 : ℝ) ^ i
    refine ⟨C, by positivity, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k ↦ ?_⟩
    by_cases hk : k < k₀
    · have hterm_le : ‖u k - u_star‖ * (2 : ℝ) ^ k ≤ C := by
        have hmem : k ∈ Finset.range k₀ := Finset.mem_range.2 hk
        have hsum_ge : ‖u k - u_star‖ * (2 : ℝ) ^ k ≤
            ∑ i ∈ Finset.range k₀, ‖u i - u_star‖ * (2 : ℝ) ^ i :=
          Finset.single_le_sum (f := fun i ↦ ‖u i - u_star‖ * (2 : ℝ) ^ i)
            (fun i _ ↦ by positivity) hmem
        dsimp [C]; linarith
      calc ‖u k - u_star‖ = (‖u k - u_star‖ * (2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k) := by
            rw [one_div, inv_pow, mul_inv_cancel_right₀ (by positivity)]
        _ ≤ C * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hterm_le (by positivity)
    · rw [hconst k (Nat.not_lt.1 hk), sub_self, norm_zero]
      positivity
  · push Not at hfin
    have hstrict : ∀ k : ℕ, ψ u_star < ψ (u k) := fun k ↦
      lt_of_le_of_ne (hge_star k) (Ne.symm (hfin k))
    have hsum := summable_step_of_sufficient_decrease hδ hB hη hc hϱ_mem hU hdec hsubg
      hu_lim hval_lim hkl
    have hev_U : ∀ᶠ k in atTop, u k ∈ U := hu_lim.eventually hU
    have hev_η : ∀ᶠ k in atTop, ψ (u k) < ψ u_star + η :=
      hval_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))
    have hev_step1 : ∀ᶠ k in atTop, ‖u (k + 1) - u k‖ ≤ 1 :=
      (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hev_U.and (hev_η.and hev_step1))
    set K : ℕ := K₀ + 1
    have hK_ge1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    have hmem_K : ∀ m ≥ K, u m ∈ U ∧ ψ (u m) < ψ u_star + η := fun m hm ↦
      ⟨(hK₀ m (by omega)).1, (hK₀ m (by omega)).2.1⟩
    set p_exp : ℝ := 1 - (ϱ : ℝ)
    have hp_pos : 0 < p_exp := sub_pos.2 hϱ_mem.2
    have hΔ_bound : ∃ C₁ > (0 : ℝ), ∀ k ≥ K,
        c * (ψ (u k) - ψ u_star) ^ p_exp ≤ C₁ * (klTailLength u k - klTailLength u (k + 1)) := by
      rcases eq_or_lt_of_le hϱ0 with hϱ_eq0 | hϱ_pos
      · refine ⟨c * η * (c * B), by positivity, fun k hk ↦ ?_⟩
        obtain ⟨hkU, hkη⟩ := hmem_K k hk
        obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hsubg (k - 1)
        have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (hK_ge1.trans hk)
        rw [hk_eq] at hξ_mem hξ_norm
        have hkl_ineq := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).2
          (u k) hkU (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
          (by simp only [EReal.toReal_coe]; exact ⟨hstrict k, hkη⟩)
          ξ hξ_mem
        simp only [EReal.toReal_coe] at hkl_ineq
        set tk : ℝ := ψ (u k) - ψ u_star
        have htk_pos : 0 < tk := sub_pos.2 (hstrict k)
        have hd_eq : deriv (fun t : ℝ ↦ c * t ^ p_exp) tk = c := by
          have hp1 : p_exp = 1 := by dsimp [p_exp]; linarith
          have hfn : (fun t : ℝ ↦ c * t ^ p_exp) = fun t : ℝ ↦ c * t := by
            funext t; rw [hp1, Real.rpow_one]
          rw [hfn]
          have hd := (hasDerivAt_id tk).const_mul c
          simpa only [Function.id_def, mul_one] using hd.deriv
        rw [hd_eq] at hkl_ineq
        rw [klTailLength_sub_succ hsum (hK_ge1.trans hk)]
        have hp1 : p_exp = 1 := by dsimp [p_exp]; linarith
        rw [hp1, Real.rpow_one]
        have h1 : 1 ≤ c * (B * ‖u k - u (k - 1)‖) :=
          hkl_ineq.trans (mul_le_mul_of_nonneg_left hξ_norm hc.le)
        have htk_le : tk ≤ η := by dsimp [tk]; linarith
        calc c * tk ≤ c * η := mul_le_mul_of_nonneg_left htk_le hc.le
          _ = (c * η) * 1 := (mul_one _).symm
          _ ≤ (c * η) * (c * (B * ‖u k - u (k - 1)‖)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = c * η * (c * B) * ‖u k - u (k - 1)‖ := by ring
      · set q_exp : ℝ := (1 - (ϱ : ℝ)) / (ϱ : ℝ)
        have hq_ge1 : 1 ≤ q_exp := by
          rw [le_div_iff₀ hϱ_pos]
          linarith
        set M₁ : ℝ := max 1 (c * (1 - (ϱ : ℝ)) * B)
        have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
        refine ⟨c * M₁ ^ (q_exp - 1) * (c * (1 - (ϱ : ℝ)) * B), by positivity, fun k hk ↦ ?_⟩
        obtain ⟨hkU, hkη⟩ := hmem_K k hk
        obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hsubg (k - 1)
        have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (hK_ge1.trans hk)
        rw [hk_eq] at hξ_mem hξ_norm
        have hkl_ineq := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).2
          (u k) hkU (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
          (by simp only [EReal.toReal_coe]; exact ⟨hstrict k, hkη⟩)
          ξ hξ_mem
        simp only [EReal.toReal_coe] at hkl_ineq
        set tk : ℝ := ψ (u k) - ψ u_star
        have htk_pos : 0 < tk := sub_pos.2 (hstrict k)
        have hd_eq : deriv (fun t : ℝ ↦ c * t ^ p_exp) tk =
            c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ)) :=
          deriv_const_mul_rpow_one_sub htk_pos
        rw [hd_eq] at hkl_ineq
        rw [klTailLength_sub_succ hsum (hK_ge1.trans hk)]
        have hφ'_pos : 0 < c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ)) := by positivity
        have hprod : 1 ≤ (c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ))) * (B * ‖u k - u (k - 1)‖) :=
          hkl_ineq.trans (mul_le_mul_of_nonneg_left hξ_norm hφ'_pos.le)
        have htk_rpow : tk ^ (ϱ : ℝ) ≤ c * (1 - (ϱ : ℝ)) * B * ‖u k - u (k - 1)‖ := by
          have hmul := mul_le_mul_of_nonneg_left hprod (Real.rpow_pos_of_pos htk_pos (ϱ : ℝ)).le
          have hcancel : tk ^ (ϱ : ℝ) * tk ^ (-(ϱ : ℝ)) = 1 := by
            rw [← Real.rpow_add htk_pos, add_neg_cancel, Real.rpow_zero]
          calc tk ^ (ϱ : ℝ) = tk ^ (ϱ : ℝ) * 1 := (mul_one _).symm
            _ ≤ tk ^ (ϱ : ℝ) * ((c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ))) *
                  (B * ‖u k - u (k - 1)‖)) := hmul
            _ = c * (1 - (ϱ : ℝ)) * B * ‖u k - u (k - 1)‖ *
                  (tk ^ (ϱ : ℝ) * tk ^ (-(ϱ : ℝ))) := by ring
            _ = c * (1 - (ϱ : ℝ)) * B * ‖u k - u (k - 1)‖ := by rw [hcancel, mul_one]
        have htk_p_eq : tk ^ p_exp = (tk ^ (ϱ : ℝ)) ^ q_exp := by
          rw [← Real.rpow_mul htk_pos.le]
          congr 1
          dsimp [p_exp, q_exp]
          field_simp [hϱ_pos.ne']
        set x_val : ℝ := c * (1 - (ϱ : ℝ)) * B * ‖u k - u (k - 1)‖
        have hx_nn : 0 ≤ x_val := by dsimp [x_val]; positivity
        have hstep_le1 : ‖u k - u (k - 1)‖ ≤ 1 := by
          have := (hK₀ (k - 1) (by omega)).2.2
          rwa [hk_eq] at this
        have hx_le_M₁ : x_val ≤ M₁ := by
          have hx1 : x_val ≤ c * (1 - (ϱ : ℝ)) * B * 1 :=
            mul_le_mul_of_nonneg_left hstep_le1 (by positivity)
          exact hx1.trans ((mul_one _).le.trans (le_max_right _ _))
        have hx_rpow_le : x_val ^ q_exp ≤ M₁ ^ (q_exp - 1) * x_val := by
          rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
          · rw [← hx0, Real.zero_rpow (by linarith), mul_zero]
          · have hsplit : x_val ^ q_exp = x_val ^ (q_exp - 1) * x_val := by
              conv_lhs => rw [show q_exp = (q_exp - 1) + 1 by ring, Real.rpow_add hx_pos,
                Real.rpow_one]
            rw [hsplit]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hx_nn hx_le_M₁ (by linarith)) hx_nn
        have hpow_le : tk ^ p_exp ≤ M₁ ^ (q_exp - 1) * x_val := by
          rw [htk_p_eq]
          exact (Real.rpow_le_rpow (Real.rpow_nonneg htk_pos.le _) htk_rpow (by linarith)).trans
            hx_rpow_le
        calc c * tk ^ p_exp ≤ c * (M₁ ^ (q_exp - 1) * x_val) :=
              mul_le_mul_of_nonneg_left hpow_le hc.le
          _ = c * M₁ ^ (q_exp - 1) * (c * (1 - (ϱ : ℝ)) * B) * ‖u k - u (k - 1)‖ := by
              dsimp [x_val]; ring
    obtain ⟨C₁, hC₁_pos, hΔ_le⟩ := hΔ_bound
    set A : ℝ := 1 + (B / δ) * C₁
    have hA_gt1 : 1 < A := by dsimp [A]; linarith [show 0 < (B / δ) * C₁ by positivity]
    set q : ℝ := A / (1 + A)
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have hq_lt1 : q < 1 := by dsimp [q]; rw [div_lt_one (by linarith)]; linarith
    have htail_q : ∀ k ≥ K, klTailLength u (k + 1) ≤ q * klTailLength u k := by
      intro k hk
      have hrec := klTailLength_rec hδ hB hη hc hϱ_mem hU hdec hsubg hstrict hsum hkl
        (hK_ge1.trans hk) (fun m hm ↦ hmem_K m (hk.trans hm))
      have hΔk := hΔ_le k hk
      have h1 : klTailLength u (k + 1) ≤ A * (klTailLength u k - klTailLength u (k + 1)) := by
        have hmul : (B / δ) * (c * (ψ (u k) - ψ u_star) ^ p_exp) ≤
            (B / δ) * (C₁ * (klTailLength u k - klTailLength u (k + 1))) :=
          mul_le_mul_of_nonneg_left hΔk (by positivity)
        dsimp [A, p_exp] at hmul ⊢
        linarith
      dsimp [q]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
    have htail_pow : ∀ m : ℕ, klTailLength u (K + m) ≤ q ^ m * klTailLength u K := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := htail_q (K + m) (Nat.le_add_right K m)
        have hidx : K + (m + 1) = K + m + 1 := by ring
        rw [hidx, pow_succ']
        calc klTailLength u (K + m + 1) ≤ q * klTailLength u (K + m) := hstep
          _ ≤ q * (q ^ m * klTailLength u K) := mul_le_mul_of_nonneg_left ih hq_pos.le
          _ = q * q ^ m * klTailLength u K := by ring
    let C : ℝ := 1 + klTailLength u K / q ^ K +
      ∑ i ∈ Finset.range K, ‖u i - u_star‖ / q ^ i
    have hC_pos : 0 < C := by
      have hnn1 : 0 ≤ klTailLength u K / q ^ K :=
        div_nonneg (klTailLength_nonneg u K) (pow_nonneg hq_pos.le K)
      have hnn2 : 0 ≤ ∑ i ∈ Finset.range K, ‖u i - u_star‖ / q ^ i :=
        Finset.sum_nonneg fun i _ ↦ by positivity
      dsimp [C]; linarith
    refine ⟨C, hC_pos, q, ⟨hq_pos, hq_lt1⟩, fun k ↦ ?_⟩
    by_cases hk : k < K
    · have hterm_le : ‖u k - u_star‖ / q ^ k ≤ C := by
        have hmem : k ∈ Finset.range K := Finset.mem_range.2 hk
        have hsum_ge : ‖u k - u_star‖ / q ^ k ≤
            ∑ i ∈ Finset.range K, ‖u i - u_star‖ / q ^ i :=
          Finset.single_le_sum (f := fun i ↦ ‖u i - u_star‖ / q ^ i)
            (fun i _ ↦ by positivity) hmem
        have hnn1 : 0 ≤ klTailLength u K / q ^ K :=
          div_nonneg (klTailLength_nonneg u K) (pow_nonneg hq_pos.le K)
        dsimp [C]; linarith
      calc ‖u k - u_star‖ = (‖u k - u_star‖ / q ^ k) * q ^ k :=
            (div_mul_cancel₀ _ (pow_ne_zero k hq_pos.ne')).symm
        _ ≤ C * q ^ k := mul_le_mul_of_nonneg_right hterm_le (pow_nonneg hq_pos.le k)
    · have hk_ge : K ≤ k := Nat.not_lt.1 hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
      have hnorm_le := norm_sub_lim_le_klTailLength hsum hu_lim (K + m)
      have htail_le1 : klTailLength u (K + m + 1) ≤ klTailLength u (K + m) := by
        have hsub := klTailLength_sub_succ hsum (by omega : 1 ≤ K + m)
        have hnn : 0 ≤ ‖u (K + m) - u (K + m - 1)‖ := norm_nonneg _
        linarith
      have hpow_le : klTailLength u (K + m) ≤ (klTailLength u K / q ^ K) * q ^ (K + m) := by
        have hqK_ne : q ^ K ≠ 0 := pow_ne_zero K hq_pos.ne'
        calc klTailLength u (K + m) ≤ q ^ m * klTailLength u K := htail_pow m
          _ = klTailLength u K * q ^ m := by ring
          _ = (klTailLength u K / q ^ K * q ^ K) * q ^ m := by rw [div_mul_cancel₀ _ hqK_ne]
          _ = (klTailLength u K / q ^ K) * (q ^ K * q ^ m) := by ring
          _ = (klTailLength u K / q ^ K) * q ^ (K + m) := by rw [← pow_add]
      have hC_ge : klTailLength u K / q ^ K ≤ C := by
        have hnn2 : 0 ≤ ∑ i ∈ Finset.range K, ‖u i - u_star‖ / q ^ i :=
          Finset.sum_nonneg fun i _ ↦ by positivity
        dsimp [C]; linarith
      calc ‖u (K + m) - u_star‖ ≤ klTailLength u (K + m + 1) := hnorm_le
        _ ≤ klTailLength u (K + m) := htail_le1
        _ ≤ (klTailLength u K / q ^ K) * q ^ (K + m) := hpow_le
        _ ≤ C * q ^ (K + m) := mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hq_pos.le _)

/-- **Attouch–Bolte sublinear rate (`ϱ ∈ (1/2, 1)`)**: under sufficient decrease, subgradient
relative error, and the KL property with exponent `ϱ ∈ (1/2, 1)`, there exists `C > 0` such that
`‖u k - u_star‖ ≤ C * (k : ℝ) ^ (-(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1))` for all `k ≥ 1`. -/
theorem attouch_bolte_sublinear_rate {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    {u_star : EuclideanSpace ℝ (Fin d)} {δ B η c : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hη : 0 < η) (hc : 0 < c) {ϱ : ℚ} (hϱ_half : 1 / 2 < (ϱ : ℝ)) (hϱ1 : (ϱ : ℝ) < 1)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : U ∈ 𝓝 u_star)
    (hdec : ∀ k : ℕ, ψ (u (k + 1)) + δ * ‖u (k + 1) - u k‖ ^ 2 ≤ ψ (u k))
    (hsubg : ∀ k : ℕ, ∃ ξ ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ (ψ z : EReal)) (u (k + 1)),
      ‖ξ‖ ≤ B * ‖u (k + 1) - u k‖)
    (hu_lim : Tendsto u atTop (nhds u_star))
    (hval_lim : Tendsto (fun k ↦ ψ (u k)) atTop (nhds (ψ u_star)))
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (fun z ↦ (ψ z : EReal)) U (ψ u_star) η
      (fun t ↦ c * t ^ (1 - (ϱ : ℝ)))) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      ‖u k - u_star‖ ≤ C * (k : ℝ) ^ (-(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) := by
  have hϱ_pos : 0 < (ϱ : ℝ) := by linarith
  have hϱ_mem : (ϱ : ℝ) ∈ Set.Ico 0 1 := ⟨hϱ_pos.le, hϱ1⟩
  obtain ⟨hant, hge_star⟩ := antitone_ge_limit_of_sufficient_decrease hδ hdec hval_lim
  by_cases hfin : ∃ k₀ : ℕ, ψ (u k₀) = ψ u_star
  · obtain ⟨k₀, hk₀⟩ := hfin
    have hconst : ∀ k ≥ k₀, u k = u_star := by
      have hconst0 : ∀ k ≥ k₀, u k = u k₀ := by
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction m with
        | zero => rfl
        | succ m ih =>
          have hle_k : ψ (u (k₀ + m)) ≤ ψ (u k₀) := hant (Nat.le_add_right k₀ m)
          have hge_k : ψ (u k₀) ≤ ψ (u (k₀ + m)) := hk₀ ▸ hge_star (k₀ + m)
          have hle_k1 : ψ (u (k₀ + m + 1)) ≤ ψ (u k₀) := hant (Nat.le_add_right k₀ (m + 1))
          have hge_k1 : ψ (u k₀) ≤ ψ (u (k₀ + m + 1)) := hk₀ ▸ hge_star (k₀ + m + 1)
          have hd := hdec (k₀ + m)
          have hsq0 : ‖u (k₀ + m + 1) - u (k₀ + m)‖ ^ 2 ≤ 0 := by nlinarith
          have heq_step : u (k₀ + m + 1) = u (k₀ + m) :=
            sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))
          rw [← add_assoc, heq_step, ih (Nat.le_add_right k₀ m)]
      have huk₀ : u k₀ = u_star :=
        tendsto_nhds_unique
          (tendsto_const_nhds.congr'
            ((eventually_ge_atTop k₀).mono fun k hk ↦ (hconst0 k hk).symm))
          hu_lim
      exact fun k hk ↦ (hconst0 k hk).trans huk₀
    let C : ℝ := 1 + ∑ i ∈ Finset.range k₀,
      ‖u i - u_star‖ * (i : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1))
    refine ⟨C, by positivity, fun k hk1 ↦ ?_⟩
    by_cases hk : k < k₀
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hterm_le : ‖u k - u_star‖ * (k : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) ≤ C := by
        have hmem : k ∈ Finset.range k₀ := Finset.mem_range.2 hk
        have hsum_ge : ‖u k - u_star‖ * (k : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) ≤
            ∑ i ∈ Finset.range k₀,
              ‖u i - u_star‖ * (i : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) :=
          Finset.single_le_sum
            (f := fun i ↦ ‖u i - u_star‖ * (i : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)))
            (fun i _ ↦ by positivity) hmem
        dsimp [C]; linarith
      have hpow_mul : (k : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) *
          (k : ℝ) ^ (-(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) = 1 := by
        rw [← Real.rpow_add hk_pos, show (1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1) +
          -(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1) = 0 by ring, Real.rpow_zero]
      calc ‖u k - u_star‖
          = (‖u k - u_star‖ * (k : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1))) *
              (k : ℝ) ^ (-(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) := by
            rw [mul_assoc, hpow_mul, mul_one]
        _ ≤ C * (k : ℝ) ^ (-(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hterm_le (Real.rpow_nonneg hk_pos.le _)
    · rw [hconst k (Nat.not_lt.1 hk), sub_self, norm_zero]
      positivity
  · push Not at hfin
    have hstrict : ∀ k : ℕ, ψ u_star < ψ (u k) := fun k ↦
      lt_of_le_of_ne (hge_star k) (Ne.symm (hfin k))
    have hsum := summable_step_of_sufficient_decrease hδ hB hη hc hϱ_mem hU hdec hsubg
      hu_lim hval_lim hkl
    have hev_U : ∀ᶠ k in atTop, u k ∈ U := hu_lim.eventually hU
    have hev_η : ∀ᶠ k in atTop, ψ (u k) < ψ u_star + η :=
      hval_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))
    have hev_step1 : ∀ᶠ k in atTop, ‖u (k + 1) - u k‖ ≤ 1 :=
      (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hev_U.and (hev_η.and hev_step1))
    set K : ℕ := K₀ + 1
    have hK_ge1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    have hmem_K : ∀ m ≥ K, u m ∈ U ∧ ψ (u m) < ψ u_star + η := fun m hm ↦
      ⟨(hK₀ m (by omega)).1, (hK₀ m (by omega)).2.1⟩
    set p_exp : ℝ := 1 - (ϱ : ℝ)
    have hp_pos : 0 < p_exp := sub_pos.2 hϱ1
    set α_exp : ℝ := (1 - (ϱ : ℝ)) / (ϱ : ℝ)
    have hα_pos : 0 < α_exp := div_pos hp_pos hϱ_pos
    have hα_lt1 : α_exp < 1 := by dsimp [α_exp]; rw [div_lt_one hϱ_pos]; linarith
    set γ_exp : ℝ := (2 * (ϱ : ℝ) - 1) / (1 - (ϱ : ℝ))
    have hγ_pos : 0 < γ_exp := div_pos (by linarith) hp_pos
    have hαγ : α_exp * (1 + γ_exp) = 1 := by
      dsimp [α_exp, γ_exp]
      field_simp [hϱ_pos.ne', hp_pos.ne']
      ring
    set C₁ : ℝ := c * (c * (1 - (ϱ : ℝ)) * B) ^ α_exp
    have hC₁_pos : 0 < C₁ := by positivity
    set C₂ : ℝ := 1 + (B / δ) * C₁
    have hC₂_pos : 0 < C₂ := by positivity
    set C₃ : ℝ := C₂ ^ (1 + γ_exp)
    have hC₃_pos : 0 < C₃ := Real.rpow_pos_of_pos hC₂_pos _
    have htail_pow_le : ∀ k ≥ K,
        klTailLength u (k + 1) ^ (1 + γ_exp) ≤
          C₃ * (klTailLength u k - klTailLength u (k + 1)) := by
      intro k hk
      obtain ⟨hkU, hkη⟩ := hmem_K k hk
      obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hsubg (k - 1)
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (hK_ge1.trans hk)
      rw [hk_eq] at hξ_mem hξ_norm
      have hkl_ineq := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).2
        (u k) hkU (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (by simp only [EReal.toReal_coe]; exact ⟨hstrict k, hkη⟩)
        ξ hξ_mem
      simp only [EReal.toReal_coe] at hkl_ineq
      set tk : ℝ := ψ (u k) - ψ u_star
      have htk_pos : 0 < tk := sub_pos.2 (hstrict k)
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
      have hprod : 1 ≤ (c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ))) * (B * ‖u k - u (k - 1)‖) :=
        hkl_ineq.trans (mul_le_mul_of_nonneg_left hξ_norm hφ'_pos.le)
      have htk_rpow : tk ^ (ϱ : ℝ) ≤ c * (1 - (ϱ : ℝ)) * B * ‖u k - u (k - 1)‖ := by
        have hmul := mul_le_mul_of_nonneg_left hprod (Real.rpow_pos_of_pos htk_pos (ϱ : ℝ)).le
        have hcancel : tk ^ (ϱ : ℝ) * tk ^ (-(ϱ : ℝ)) = 1 := by
          rw [← Real.rpow_add htk_pos, add_neg_cancel, Real.rpow_zero]
        calc tk ^ (ϱ : ℝ) = tk ^ (ϱ : ℝ) * 1 := (mul_one _).symm
          _ ≤ tk ^ (ϱ : ℝ) * ((c * (1 - (ϱ : ℝ)) * tk ^ (-(ϱ : ℝ))) *
                (B * ‖u k - u (k - 1)‖)) := hmul
          _ = c * (1 - (ϱ : ℝ)) * B * ‖u k - u (k - 1)‖ *
                (tk ^ (ϱ : ℝ) * tk ^ (-(ϱ : ℝ))) := by ring
          _ = c * (1 - (ϱ : ℝ)) * B * ‖u k - u (k - 1)‖ := by rw [hcancel, mul_one]
      have htk_p_eq : tk ^ p_exp = (tk ^ (ϱ : ℝ)) ^ α_exp := by
        rw [← Real.rpow_mul htk_pos.le]
        congr 1
        dsimp [p_exp, α_exp]
        field_simp [hϱ_pos.ne']
      have hΔ_le : c * tk ^ p_exp ≤ C₁ * ‖u k - u (k - 1)‖ ^ α_exp := by
        rw [htk_p_eq]
        have h1 : (tk ^ (ϱ : ℝ)) ^ α_exp ≤
            (c * (1 - (ϱ : ℝ)) * B * ‖u k - u (k - 1)‖) ^ α_exp :=
          Real.rpow_le_rpow (Real.rpow_nonneg htk_pos.le _) htk_rpow hα_pos.le
        rw [Real.mul_rpow (by positivity) (norm_nonneg _)] at h1
        calc c * (tk ^ (ϱ : ℝ)) ^ α_exp
            ≤ c * ((c * (1 - (ϱ : ℝ)) * B) ^ α_exp * ‖u k - u (k - 1)‖ ^ α_exp) :=
              mul_le_mul_of_nonneg_left h1 hc.le
          _ = C₁ * ‖u k - u (k - 1)‖ ^ α_exp := by dsimp [C₁]; ring
      have hstep_le1 : ‖u k - u (k - 1)‖ ≤ 1 := by
        have := (hK₀ (k - 1) (by omega)).2.2
        rwa [hk_eq] at this
      have hstep_le_rpow : ‖u k - u (k - 1)‖ ≤ ‖u k - u (k - 1)‖ ^ α_exp := by
        rcases eq_or_lt_of_le (norm_nonneg (u k - u (k - 1))) with h0 | hpos
        · rw [← h0, Real.zero_rpow hα_pos.ne']
        · conv_lhs => rw [← Real.rpow_one ‖u k - u (k - 1)‖]
          exact Real.rpow_le_rpow_of_exponent_ge hpos hstep_le1 hα_lt1.le
      have hrec := klTailLength_rec hδ hB hη hc hϱ_mem hU hdec hsubg hstrict hsum hkl
        (hK_ge1.trans hk) (fun m hm ↦ hmem_K m (hk.trans hm))
      rw [klTailLength_sub_succ hsum (hK_ge1.trans hk)] at hrec ⊢
      have htail_le_C₂ : klTailLength u (k + 1) ≤ C₂ * ‖u k - u (k - 1)‖ ^ α_exp := by
        have hmul : (B / δ) * (c * tk ^ p_exp) ≤ (B / δ) * (C₁ * ‖u k - u (k - 1)‖ ^ α_exp) :=
          mul_le_mul_of_nonneg_left hΔ_le (by positivity)
        dsimp [C₂, tk, p_exp] at hmul ⊢
        linarith
      calc klTailLength u (k + 1) ^ (1 + γ_exp)
          ≤ (C₂ * ‖u k - u (k - 1)‖ ^ α_exp) ^ (1 + γ_exp) :=
            Real.rpow_le_rpow (klTailLength_nonneg u (k + 1)) htail_le_C₂ (by linarith)
        _ = C₂ ^ (1 + γ_exp) * (‖u k - u (k - 1)‖ ^ α_exp) ^ (1 + γ_exp) :=
            Real.mul_rpow hC₂_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
        _ = C₃ * ‖u k - u (k - 1)‖ ^ (α_exp * (1 + γ_exp)) := by
            rw [← Real.rpow_mul (norm_nonneg _)]
        _ = C₃ * ‖u k - u (k - 1)‖ := by rw [hαγ, Real.rpow_one]
    have htail_pos : ∀ k ≥ K, 0 < klTailLength u k := by
      intro k hk
      by_contra hle0
      have h0 : klTailLength u k = 0 := le_antisymm (not_lt.1 hle0) (klTailLength_nonneg u k)
      have h1 : klTailLength u (k + 1) = 0 :=
        le_antisymm ((klTailLength_antitone hsum (hK_ge1.trans hk) (Nat.le_succ k)).trans h0.le)
          (klTailLength_nonneg u (k + 1))
      have hstep0 : ‖u k - u (k - 1)‖ = 0 := by
        have := klTailLength_sub_succ hsum (hK_ge1.trans hk)
        linarith
      obtain ⟨hkU, hkη⟩ := hmem_K k hk
      obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hsubg (k - 1)
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (hK_ge1.trans hk)
      rw [hk_eq] at hξ_mem hξ_norm
      rw [hstep0, mul_zero] at hξ_norm
      have hkl_ineq := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).2
        (u k) hkU (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (by simp only [EReal.toReal_coe]; exact ⟨hstrict k, hkη⟩)
        ξ hξ_mem
      have hξ0 : ‖ξ‖ = 0 := le_antisymm hξ_norm (norm_nonneg _)
      rw [hξ0, mul_zero] at hkl_ineq
      linarith
    set μ₀ : ℝ := min (γ_exp * (2 : ℝ) ^ (-(1 + γ_exp)) / C₃)
      ((1 - (2 : ℝ) ^ (-γ_exp)) * klTailLength u K ^ (-γ_exp))
    have hμ₀_pos : 0 < μ₀ := by
      have h2_lt1 : (2 : ℝ) ^ (-γ_exp) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hγ_pos)
      have hSK_pos : 0 < klTailLength u K := htail_pos K le_rfl
      dsimp [μ₀]
      positivity
    have hinv_step : ∀ k ≥ K,
        μ₀ ≤ klTailLength u (k + 1) ^ (-γ_exp) - klTailLength u k ^ (-γ_exp) := by
      intro k hk
      set s₀ : ℝ := klTailLength u k
      set s₁ : ℝ := klTailLength u (k + 1)
      have hs₀_pos : 0 < s₀ := htail_pos k hk
      have hs₁_pos : 0 < s₁ := htail_pos (k + 1) (hk.trans (Nat.le_succ k))
      have hs_le : s₁ ≤ s₀ := klTailLength_antitone hsum (hK_ge1.trans hk) (Nat.le_succ k)
      by_cases hratio : s₀ ≤ 2 * s₁
      · rcases eq_or_lt_of_le hs_le with heq | hlt
        · have hdiff0 : s₀ - s₁ = 0 := sub_eq_zero.2 heq.symm
          have hp := htail_pow_le k hk
          change s₁ ^ (1 + γ_exp) ≤ C₃ * (s₀ - s₁) at hp
          rw [hdiff0, mul_zero] at hp
          have : 0 < s₁ ^ (1 + γ_exp) := Real.rpow_pos_of_pos hs₁_pos _
          linarith
        · let hfn : ℝ → ℝ := fun t ↦ -t ^ (-γ_exp)
          have hh_deriv : ∀ t ∈ Set.Ioo s₁ s₀, HasDerivAt hfn (γ_exp * t ^ (-(1 + γ_exp))) t := by
            intro t ht
            have ht_pos : 0 < t := lt_trans hs₁_pos ht.1
            refine ((Real.hasDerivAt_rpow_const (x := t) (p := -γ_exp)
              (Or.inl ht_pos.ne')).neg).congr_deriv ?_
            have hsub : -γ_exp - 1 = -(1 + γ_exp) := by ring
            rw [hsub]
            ring
          have hh_cont : ContinuousOn hfn (Set.Icc s₁ s₀) := by
            refine ContinuousOn.neg ?_
            intro t ht
            exact (Real.continuousAt_rpow_const t (-γ_exp)
              (Or.inl (lt_of_lt_of_le hs₁_pos ht.1).ne')).continuousWithinAt
          obtain ⟨ξ, hξ_mem, hslope⟩ := exists_hasDerivAt_eq_slope hfn
            (fun t ↦ γ_exp * t ^ (-(1 + γ_exp))) hlt hh_cont hh_deriv
          have hξ_pos : 0 < ξ := lt_trans hs₁_pos hξ_mem.1
          have hξ_le : ξ ≤ 2 * s₁ := hξ_mem.2.le.trans hratio
          have hrpow_ge : (2 * s₁) ^ (-(1 + γ_exp)) ≤ ξ ^ (-(1 + γ_exp)) :=
            Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le (by linarith)
          have hslope_eq : s₁ ^ (-γ_exp) - s₀ ^ (-γ_exp) =
              (γ_exp * ξ ^ (-(1 + γ_exp))) * (s₀ - s₁) := by
            have := (div_eq_iff (sub_ne_zero.2 hlt.ne')).1 hslope.symm
            dsimp [hfn] at this
            linarith
          have hp := htail_pow_le k hk
          change s₁ ^ (1 + γ_exp) ≤ C₃ * (s₀ - s₁) at hp
          have h2pow : (2 * s₁) ^ (-(1 + γ_exp)) =
              (2 : ℝ) ^ (-(1 + γ_exp)) * s₁ ^ (-(1 + γ_exp)) :=
            Real.mul_rpow zero_le_two hs₁_pos.le
          have hcancel : s₁ ^ (-(1 + γ_exp)) * s₁ ^ (1 + γ_exp) = 1 := by
            rw [← Real.rpow_add hs₁_pos, neg_add_cancel, Real.rpow_zero]
          have hstep_lb : γ_exp * (2 : ℝ) ^ (-(1 + γ_exp)) / C₃ ≤
              (γ_exp * ξ ^ (-(1 + γ_exp))) * (s₀ - s₁) := by
            rw [div_le_iff₀ hC₃_pos]
            calc γ_exp * (2 : ℝ) ^ (-(1 + γ_exp))
                = γ_exp * (2 : ℝ) ^ (-(1 + γ_exp)) *
                    (s₁ ^ (-(1 + γ_exp)) * s₁ ^ (1 + γ_exp)) := by rw [hcancel, mul_one]
              _ ≤ γ_exp * (2 : ℝ) ^ (-(1 + γ_exp)) *
                    (s₁ ^ (-(1 + γ_exp)) * (C₃ * (s₀ - s₁))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hs₁_pos.le _)) (by positivity)
              _ = (γ_exp * ((2 * s₁) ^ (-(1 + γ_exp))) * (s₀ - s₁)) * C₃ := by
                  rw [h2pow]; ring
              _ ≤ ((γ_exp * ξ ^ (-(1 + γ_exp))) * (s₀ - s₁)) * C₃ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hrpow_ge hγ_pos.le) (sub_nonneg.2 hs_le))
                    hC₃_pos.le
          rw [hslope_eq]
          exact (min_le_left _ _).trans hstep_lb
      · push Not at hratio
        have hs₀_pow_le : s₀ ^ (-γ_exp) ≤ (2 * s₁) ^ (-γ_exp) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hratio.le (neg_nonpos.2 hγ_pos.le)
        have h2pow : (2 * s₁) ^ (-γ_exp) = (2 : ℝ) ^ (-γ_exp) * s₁ ^ (-γ_exp) :=
          Real.mul_rpow zero_le_two hs₁_pos.le
        have hs₁_le_SK : s₁ ≤ klTailLength u K :=
          klTailLength_antitone hsum hK_ge1 (hk.trans (Nat.le_succ k))
        have hSK_pow_le : klTailLength u K ^ (-γ_exp) ≤ s₁ ^ (-γ_exp) :=
          Real.rpow_le_rpow_of_nonpos hs₁_pos hs₁_le_SK (neg_nonpos.2 hγ_pos.le)
        have h2_lt1 : (2 : ℝ) ^ (-γ_exp) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hγ_pos)
        calc μ₀ ≤ (1 - (2 : ℝ) ^ (-γ_exp)) * klTailLength u K ^ (-γ_exp) := min_le_right _ _
          _ ≤ (1 - (2 : ℝ) ^ (-γ_exp)) * s₁ ^ (-γ_exp) :=
              mul_le_mul_of_nonneg_left hSK_pow_le (by linarith)
          _ = s₁ ^ (-γ_exp) - (2 * s₁) ^ (-γ_exp) := by rw [h2pow]; ring
          _ ≤ s₁ ^ (-γ_exp) - s₀ ^ (-γ_exp) := by linarith
    have hinv_lin : ∀ m : ℕ, (m : ℝ) * μ₀ ≤ klTailLength u (K + m) ^ (-γ_exp) := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact Real.rpow_nonneg (klTailLength_nonneg u K) _
      | succ m ih =>
        have hstep := hinv_step (K + m) (Nat.le_add_right K m)
        have hidx : K + (m + 1) = K + m + 1 := by ring
        rw [hidx, Nat.cast_add, Nat.cast_one]
        linarith
    set C_tail : ℝ := (μ₀ / (K + 1 : ℝ)) ^ (-(1 / γ_exp))
    have hC_tail_pos : 0 < C_tail := Real.rpow_pos_of_pos (by positivity) _
    let C : ℝ := 1 + C_tail + ∑ i ∈ Finset.range (K + 1),
      ‖u i - u_star‖ * (i : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1))
    have hC_pos : 0 < C := by
      have hnn : 0 ≤ ∑ i ∈ Finset.range (K + 1),
          ‖u i - u_star‖ * (i : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) :=
        Finset.sum_nonneg fun i _ ↦ by positivity
      dsimp [C]; linarith
    refine ⟨C, hC_pos, fun k hk1 ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hexp_eq : -(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1) = -(1 / γ_exp) := by
      dsimp [γ_exp]
      field_simp [hγ_pos.ne', hp_pos.ne', show 2 * (ϱ : ℝ) - 1 ≠ 0 by linarith]
    by_cases hk : k < K + 1
    · have hterm_le : ‖u k - u_star‖ * (k : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) ≤ C := by
        have hmem : k ∈ Finset.range (K + 1) := Finset.mem_range.2 hk
        have hsum_ge : ‖u k - u_star‖ * (k : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) ≤
            ∑ i ∈ Finset.range (K + 1),
              ‖u i - u_star‖ * (i : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) :=
          Finset.single_le_sum (f := fun i ↦
              ‖u i - u_star‖ * (i : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)))
            (fun i _ ↦ by positivity) hmem
        dsimp [C]; linarith
      have hpow_mul : (k : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) *
          (k : ℝ) ^ (-(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) = 1 := by
        rw [← Real.rpow_add hk_pos, show (1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1) +
          -(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1) = 0 by ring, Real.rpow_zero]
      calc ‖u k - u_star‖
          = (‖u k - u_star‖ * (k : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1))) *
              (k : ℝ) ^ (-(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) := by
            rw [mul_assoc, hpow_mul, mul_one]
        _ ≤ C * (k : ℝ) ^ (-(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hterm_le (Real.rpow_nonneg hk_pos.le _)
    · have hk_ge : K + 1 ≤ k := Nat.not_lt.1 hk
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hk_ge
      set m : ℕ := 1 + d'
      have hm_ge1 : 1 ≤ m := by omega
      have hidx_eq : K + 1 + d' = K + m := by ring
      rw [hidx_eq]
      have hSKm_pos : 0 < klTailLength u (K + m) := htail_pos (K + m) (Nat.le_add_right K m)
      have hm_ge_frac : (K + m : ℝ) / (K + 1 : ℝ) ≤ (m : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hK_le : (K : ℝ) ≤ (K : ℝ) * (m : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg K) (by exact_mod_cast hm_ge1)
        linarith
      have hinv_ge : (μ₀ / (K + 1 : ℝ)) * (K + m : ℝ) ≤ klTailLength u (K + m) ^ (-γ_exp) := by
        calc (μ₀ / (K + 1 : ℝ)) * (K + m : ℝ)
            = ((K + m : ℝ) / (K + 1 : ℝ)) * μ₀ := by ring
          _ ≤ (m : ℝ) * μ₀ := mul_le_mul_of_nonneg_right hm_ge_frac hμ₀_pos.le
          _ ≤ klTailLength u (K + m) ^ (-γ_exp) := hinv_lin m
      have hSKm_le : klTailLength u (K + m) ≤
          C_tail * ((K + m : ℝ)) ^ (-(1 / γ_exp)) := by
        have hneg_exp : -(1 / γ_exp) ≤ 0 := by
          have : 0 ≤ 1 / γ_exp := (div_pos one_pos hγ_pos).le
          linarith
        have h1 : (klTailLength u (K + m) ^ (-γ_exp)) ^ (-(1 / γ_exp)) ≤
            ((μ₀ / (K + 1 : ℝ)) * (K + m : ℝ)) ^ (-(1 / γ_exp)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hinv_ge hneg_exp
        have h2 : (klTailLength u (K + m) ^ (-γ_exp)) ^ (-(1 / γ_exp)) =
            klTailLength u (K + m) := by
          rw [← Real.rpow_mul hSKm_pos.le,
            show -γ_exp * -(1 / γ_exp) = 1 by field_simp [hγ_pos.ne'], Real.rpow_one]
        rw [h2, Real.mul_rpow (by positivity) (by positivity)] at h1
        exact h1
      have hC_ge : C_tail ≤ C := by
        have hnn : 0 ≤ ∑ i ∈ Finset.range (K + 1),
            ‖u i - u_star‖ * (i : ℝ) ^ ((1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)) :=
          Finset.sum_nonneg fun i _ ↦ by positivity
        dsimp [C]; linarith
      have hnorm_le := norm_sub_lim_le_klTailLength hsum hu_lim (K + m)
      have htail_step : klTailLength u (K + m + 1) ≤ klTailLength u (K + m) :=
        klTailLength_antitone hsum (by omega) (Nat.le_succ _)
      rw [hexp_eq]
      have hSKm_le' : klTailLength u (K + m) ≤ C_tail * ((K + m : ℕ) : ℝ) ^ (-(1 / γ_exp)) := by
        simpa [Nat.cast_add] using hSKm_le
      exact hnorm_le.trans (htail_step.trans (hSKm_le'.trans
        (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (Nat.cast_nonneg _) _))))

/-- **Theorem 5.6 (First part, `\label{conv-who}`, real case $\mathbb{H} = \mathbb{R}$)**:
the sequence $\{\mathbf{x}^k\}$ generated by `Algorithm 1` converges either R-linearly
($\|\mathbf{x}^k - \mathbf{x}^*\| \le C q^k$ for $q \in (0, 1)$, when the KL exponent
$\varrho \in [0, 1/2]$) or sublinearly ($\|\mathbf{x}^k - \mathbf{x}^*\| \le
C k^{-\frac{1-\varrho}{2\varrho-1}}$, when $\varrho \in (1/2, 1)$). -/
theorem mmSeq_sublinear_or_linear_rate_real {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ x_star ∈ sublevelSet α lam a b x₀,
      Tendsto (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀) atTop (nhds x_star) ∧
      ∃ ϱ : ℚ, (ϱ : ℝ) ∈ Set.Ico 0 1 ∧
        (((ϱ : ℝ) ≤ 1 / 2 ∧
            ∃ C > (0 : ℝ), ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
              ‖mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k - x_star‖ ≤ C * q ^ k) ∨
          (1 / 2 < (ϱ : ℝ) ∧
            ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
              ‖mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k - x_star‖ ≤
                C * (k : ℝ) ^ (-(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)))) := by
  obtain ⟨x_star, hx_star_mem, hx_lim, _⟩ :=
    tendsto_mmSeq_and_fixedPointInclusion_real hα hlam hδ hγ hβ0 hβ1 a b x₀
  set xseq := mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀
  have hval_lim : Tendsto (fun k ↦ huberPRObjective α lam a b (xseq k)) atTop
      (nhds (huberPRObjective α lam a b x_star)) :=
    ((continuous_huberPRObjective α lam a b).tendsto x_star).comp hx_lim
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
  have hdec : ∀ k : ℕ, huberPRObjective α lam a b (xseq (k + 1)) +
      δ * ‖xseq (k + 1) - xseq k‖ ^ 2 ≤ huberPRObjective α lam a b (xseq k) := fun k ↦ by
    linarith [huberPRObjective_mmSeq_succ_le hα hlam hδ hγ hβ0 hβ1 a b x₀ k]
  have hsubg : ∀ k : ℕ, ∃ ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun z : EuclideanSpace ℝ (Fin p) ↦ (huberPRObjective α lam a b z : EReal)) (xseq (k + 1)),
      ‖ξ‖ ≤ (τ_lo⁻¹ + L) * ‖xseq (k + 1) - xseq k‖ := fun k ↦ by
    have hxk_ball : xseq k ∈ Metric.closedBall 0 r :=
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
  refine ⟨x_star, hx_star_mem, hx_lim, ϱ, hϱ_mem, ?_⟩
  by_cases hle_half : (ϱ : ℝ) ≤ 1 / 2
  · left
    exact ⟨hle_half, attouch_bolte_linear_rate hδ hB_pos hη_pos hc_pos hϱ_mem.1 hle_half
      hU hdec hsubg hx_lim hval_lim hkl⟩
  · right
    have hgt_half : 1 / 2 < (ϱ : ℝ) := not_le.1 hle_half
    exact ⟨hgt_half, attouch_bolte_sublinear_rate hδ hB_pos hη_pos hc_pos hgt_half hϱ_mem.2
      hU hdec hsubg hx_lim hval_lim hkl⟩

/-- **Theorem 5.6 (First part, `\label{conv-who}`, complex case $\mathbb{H} = \mathbb{C}$)**:
the sequence $\{\mathbf{x}^k\}$ generated by `Algorithm 1` converges either R-linearly or
sublinearly with exponent $-\frac{1 - \varrho}{2\varrho - 1}$. -/
theorem mmSeq_sublinear_or_linear_rate_complex {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace ℂ (Fin p)) (b : Fin n → ℝ)
    (x₀ : EuclideanSpace ℂ (Fin p)) :
    ∃ x_star ∈ sublevelSet α lam a b x₀,
      Tendsto (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀) atTop (nhds x_star) ∧
      ∃ ϱ : ℚ, (ϱ : ℝ) ∈ Set.Ico 0 1 ∧
        (((ϱ : ℝ) ≤ 1 / 2 ∧
            ∃ C > (0 : ℝ), ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
              ‖mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k - x_star‖ ≤ C * q ^ k) ∨
          (1 / 2 < (ϱ : ℝ) ∧
            ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
              ‖mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k - x_star‖ ≤
                C * (k : ℝ) ^ (-(1 - (ϱ : ℝ)) / (2 * (ϱ : ℝ) - 1)))) := by
  obtain ⟨x_star, hx_star_mem, hx_lim, _⟩ :=
    tendsto_mmSeq_and_fixedPointInclusion_complex hα hlam hδ hγ hβ0 hβ1 a b x₀
  set xseq := mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀
  set useq : ℕ → EuclideanSpace ℝ (Fin (p + p)) := fun k ↦ complexToRealVec (xseq k)
  set u_star : EuclideanSpace ℝ (Fin (p + p)) := complexToRealVec x_star
  have hnorm_u_eq : ∀ k : ℕ, ‖useq k - u_star‖ = ‖xseq k - x_star‖ := fun k ↦ by
    rw [← norm_complexToRealVec (xseq k - x_star)]
    congr 1
    ext idx
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
    · simp [useq, u_star, complexToRealVec_castAdd, PiLp.sub_apply]
    · simp [useq, u_star, complexToRealVec_addNat, PiLp.sub_apply]
  have hu_lim : Tendsto useq atTop (nhds u_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hx_lim ⊢
    exact hx_lim.congr fun k ↦ (hnorm_u_eq k).symm
  have hval_lim : Tendsto (fun k ↦ huberPRObjective α lam a b (realToComplexVec (useq k)))
      atTop (nhds (huberPRObjective α lam a b (realToComplexVec u_star))) := by
    have hcomp : Tendsto (fun k ↦ huberPRObjective α lam a b (xseq k)) atTop
        (nhds (huberPRObjective α lam a b x_star)) :=
      ((continuous_huberPRObjective α lam a b).tendsto x_star).comp hx_lim
    simpa [useq, u_star, realToComplexVec_complexToRealVec] using hcomp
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
  have hdec : ∀ k : ℕ,
      huberPRObjective α lam a b (realToComplexVec (useq (k + 1))) +
        δ * ‖useq (k + 1) - useq k‖ ^ 2 ≤
      huberPRObjective α lam a b (realToComplexVec (useq k)) := fun k ↦ by
    have hnorm_eq : ‖useq (k + 1) - useq k‖ = ‖xseq (k + 1) - xseq k‖ := by
      rw [← norm_complexToRealVec (xseq (k + 1) - xseq k)]
      congr 1
      ext idx
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
      · simp [useq, complexToRealVec_castAdd, PiLp.sub_apply]
      · simp [useq, complexToRealVec_addNat, PiLp.sub_apply]
    simp only [useq, realToComplexVec_complexToRealVec, hnorm_eq]
    linarith [huberPRObjective_mmSeq_succ_le hα hlam hδ hγ hβ0 hβ1 a b x₀ k]
  have hsubg : ∀ k : ℕ, ∃ ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun u : EuclideanSpace ℝ (Fin (p + p)) ↦
        (huberPRObjective α lam a b (realToComplexVec u) : EReal)) (useq (k + 1)),
      ‖ξ‖ ≤ (τ_lo⁻¹ + L) * ‖useq (k + 1) - useq k‖ := fun k ↦ by
    have hxk_ball : xseq k ∈ Metric.closedBall 0 r :=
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
  refine ⟨x_star, hx_star_mem, hx_lim, ϱ, hϱ_mem, ?_⟩
  by_cases hle_half : (ϱ : ℝ) ≤ 1 / 2
  · left
    obtain ⟨C, hC, q, hq, hrate⟩ := attouch_bolte_linear_rate hδ hB_pos hη_pos hc_pos
      hϱ_mem.1 hle_half hU hdec hsubg hu_lim hval_lim hkl
    refine ⟨hle_half, C, hC, q, hq, fun k ↦ ?_⟩
    rw [← hnorm_u_eq k]
    exact hrate k
  · right
    have hgt_half : 1 / 2 < (ϱ : ℝ) := not_le.1 hle_half
    obtain ⟨C, hC, hrate⟩ := attouch_bolte_sublinear_rate hδ hB_pos hη_pos hc_pos
      hgt_half hϱ_mem.2 hU hdec hsubg hu_lim hval_lim hkl
    refine ⟨hgt_half, C, hC, fun k hk1 ↦ ?_⟩
    rw [← hnorm_u_eq k]
    exact hrate k hk1

end KLConvergenceRates

/-! ### 2. Finite-Time Support Identification (`line 1397`) -/

section SupportIdentification

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Uniform nonzero threshold lower bound for `halfThresh`: if `0 < μ` and `halfThresh μ t ≠ 0`,
then `(1 / 2) * (μ / 2) ^ ((2 : ℝ) / 3) ≤ ‖halfThresh μ t‖`. -/
theorem norm_halfThresh_ge_of_ne_zero {μ : ℝ} (hμ : 0 < μ) {t : 𝕜}
    (hne : halfThresh μ t ≠ 0) :
    (1 / 2 : ℝ) * (μ / 2) ^ ((2 : ℝ) / 3) ≤ ‖halfThresh μ t‖ := by
  rw [halfThresh_def] at hne ⊢
  split_ifs at hne ⊢ with hgt
  · have ha_pos : 0 < ‖t‖ := lt_trans (halfThreshCutoff_pos hμ) hgt
    have ha3_pos : 0 < ‖t‖ / 3 := by linarith
    have hcut_cube : (27 / 32 : ℝ) * μ ^ 2 < ‖t‖ ^ 3 := by
      rw [← halfThreshCutoff_pow_three hμ.le]
      exact pow_lt_pow_left₀ hgt (halfThreshCutoff_pos hμ).le (by norm_num)
    set z : ℝ := (μ / 8) * (‖t‖ / 3) ^ (-(3 / 2 : ℝ))
    have hz_pos : 0 < z := mul_pos (by positivity) (Real.rpow_pos_of_pos ha3_pos _)
    have hz_sq : z ^ 2 = (27 / 64 : ℝ) * μ ^ 2 / ‖t‖ ^ 3 := by
      dsimp [z]
      rw [mul_pow, ← Real.rpow_natCast ((‖t‖ / 3) ^ _), ← Real.rpow_mul ha3_pos.le]
      have hpow : (‖t‖ / 3) ^ (-(3 / 2 : ℝ) * (2 : ℕ)) = (‖t‖ / 3) ^ (-3 : ℝ) := by norm_num
      rw [hpow, Real.rpow_neg ha3_pos.le]
      norm_num
      field_simp [ha_pos.ne']
      ring
    have hz_le_one : z ≤ 1 := by
      have hz_sq_lt : z ^ 2 < 1 := by
        rw [hz_sq, div_lt_one (pow_pos ha_pos 3)]
        linarith [sq_nonneg μ]
      nlinarith
    set φ : ℝ := Real.arccos z
    have hφ_lt : φ < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) hz_pos hz_le_one
    set θ : ℝ := 2 * Real.pi / 3 - (2 / 3 : ℝ) * φ
    have hθ_nonneg : 0 ≤ θ := by
      have : 0 ≤ φ := Real.arccos_nonneg z
      dsimp [θ]; linarith [Real.pi_pos]
    have hθ_gt_pi3 : Real.pi / 3 < θ := by
      dsimp [θ]; linarith [Real.pi_pos]
    have hθ_le_2pi3 : θ ≤ 2 * Real.pi / 3 := by
      have : 0 ≤ φ := Real.arccos_nonneg z
      dsimp [θ]; linarith [Real.pi_pos]
    have hcos_gt : -(1 / 2 : ℝ) ≤ Real.cos θ := by
      have hle_pi : 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hθ_nonneg hle_pi hθ_le_2pi3
      have h2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
      linarith
    have hscale_gt : 1 / 3 ≤ (2 / 3 : ℝ) * (1 + Real.cos θ) := by linarith
    have hnorm_trig : ‖halfThreshTrigger μ t‖ = (2 / 3 : ℝ) * (1 + Real.cos θ) * ‖t‖ := by
      rw [halfThreshTrigger_def, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hscale_gt])]
    have hcut_ge : (3 / 2 : ℝ) * (μ / 2) ^ ((2 : ℝ) / 3) ≤ halfThreshCutoff μ := by
      rw [halfThreshCutoff_def, Real.div_rpow hμ.le zero_le_two]
      have h54 : (3 / 2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (54 : ℝ) ^ ((1 : ℝ) / 3) / 4 := by
        have hpos_l : 0 ≤ (3 / 2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
        have hpos_r : 0 ≤ (54 : ℝ) ^ ((1 : ℝ) / 3) / 4 := by positivity
        rw [← Real.rpow_le_rpow_iff hpos_l hpos_r (by norm_num : (0 : ℝ) < 3)]
        have hl : ((3 / 2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) = (27 : ℝ) / 32 := by
          rw [Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
          norm_num
        have hr : ((54 : ℝ) ^ ((1 : ℝ) / 3) / 4) ^ (3 : ℝ) = (27 : ℝ) / 32 := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      calc (3 / 2 : ℝ) * (μ ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((2 : ℝ) / 3))
          = ((3 / 2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) * μ ^ ((2 : ℝ) / 3) := by ring
        _ ≤ ((54 : ℝ) ^ ((1 : ℝ) / 3) / 4) * μ ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right h54 (Real.rpow_nonneg hμ.le _)
    rw [hnorm_trig]
    nlinarith
  · exact absurd rfl hne

/-- **Finite-time support identification (`line 1397`)**: for any `[RCLike 𝕜]`, if the MM
sequence $\{\mathbf{x}^k\}$ converges to $\mathbf{x}^*$, then there exists $\hat{j}_4 \in
\mathbb{N}$ such that $\mathrm{signalSupport}\;\mathbf{x}^k = \mathrm{signalSupport}\;
\mathbf{x}^*$ for all $k \ge \hat{j}_4$. -/
theorem eventually_signalSupport_mmSeq_eq {n p : ℕ}
    {α lam δ γ β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ)
    (x₀ x_star : EuclideanSpace 𝕜 (Fin p))
    (hx_lim : Tendsto (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀) atTop (nhds x_star)) :
    ∀ᶠ k in atTop,
      signalSupport (mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀ k) = signalSupport x_star := by
  set xseq := mmSeq hα hlam hδ hγ hβ0 hβ1 a b x₀
  set r := levelSetRadius α a (sublevelSet α lam a b x₀)
  set L := unifiedLipConst α r a
  set τ_lo := γ * β ^ armijoMaxIndex δ γ β L
  have hτ_lo_pos : 0 < τ_lo := mul_pos hγ (pow_pos hβ0 _)
  set eps_supp : ℝ := (1 / 2 : ℝ) * (lam * τ_lo) ^ ((2 : ℝ) / 3)
  have heps_pos : 0 < eps_supp := by positivity
  have hev_supp : ∀ j ∈ signalSupport x_star, ∀ᶠ k in atTop, j ∈ signalSupport (xseq k) := by
    intro j hj
    have hxj_ne : x_star j ≠ 0 := mem_signalSupport.1 hj
    have hcoord_lim : Tendsto (fun k ↦ xseq k j) atTop (nhds (x_star j)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin p ↦ 𝕜) j).continuousAt.tendsto.comp hx_lim
    have hev_ne : ∀ᶠ k in atTop, xseq k j ≠ 0 :=
      hcoord_lim.eventually (isOpen_ne.mem_nhds hxj_ne)
    exact hev_ne.mono fun k hk ↦ mem_signalSupport.2 hk
  have hev_off : ∀ j ∈ Finset.univ \ signalSupport x_star,
      ∀ᶠ k in atTop, j ∉ signalSupport (xseq k) := by
    intro j hj
    have hxj_zero : x_star j = 0 := by
      have hnot : j ∉ signalSupport x_star := (Finset.mem_sdiff.1 hj).2
      by_contra hne
      exact hnot (mem_signalSupport.2 hne)
    have hcoord_lim : Tendsto (fun k ↦ xseq (k + 1) j) atTop (nhds 0) := by
      rw [← hxj_zero]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ 𝕜) j).continuousAt.tendsto.comp hx_lim).comp
        (tendsto_add_atTop_nat 1)
    have hev_small : ∀ᶠ k in atTop, ‖xseq (k + 1) j‖ < eps_supp :=
      (tendsto_zero_iff_norm_tendsto_zero.1 hcoord_lim).eventually (gt_mem_nhds heps_pos)
    have hev_zero1 : ∀ᶠ k in atTop, xseq (k + 1) j = 0 := by
      refine hev_small.mono fun k hk ↦ ?_
      by_contra hne
      have hτk_mem := mmStepSize_mem_Icc hα hlam hδ hγ hβ0 hβ1 a b x₀ k
      have hτk_pos : 0 < mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k :=
        lt_of_lt_of_le hτ_lo_pos hτk_mem.1
      have hμ_pos : 0 < 2 * lam * mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k := by positivity
      have hcoord_eq : xseq (k + 1) j =
          halfThresh (2 * lam * mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k)
            ((xseq k - (2 * mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k : 𝕜) •
              huberPRGrad α a b (xseq k)) j) := rfl
      rw [hcoord_eq] at hne hk
      have hlb := norm_halfThresh_ge_of_ne_zero hμ_pos hne
      have hμ_ge : lam * τ_lo ≤ (2 * lam * mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k) / 2 := by
        have := hτk_mem.1
        nlinarith
      have heps_le : eps_supp ≤
          (1 / 2 : ℝ) * ((2 * lam * mmStepSize hα hlam hδ hγ hβ0 hβ1 a b x₀ k) / 2) ^
            ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hμ_ge (by norm_num)) (by norm_num)
      linarith
    rw [eventually_atTop] at hev_zero1 ⊢
    obtain ⟨K, hK⟩ := hev_zero1
    refine ⟨K + 1, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hidx : K + 1 + m = (K + m) + 1 := by ring
    rw [hidx, mem_signalSupport]
    exact not_not.2 (hK (K + m) (Nat.le_add_right K m))
  have hall_finset : ∀ {P : Fin p → ℕ → Prop} (S : Finset (Fin p)),
      (∀ j ∈ S, ∀ᶠ k in atTop, P j k) → ∀ᶠ k in atTop, ∀ j ∈ S, P j k := by
    intro P S hS
    induction S using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ (Finset.notMem_empty _ h).elim
    | @insert a s ha ih =>
      refine ((hS a (Finset.mem_insert_self a s)).and
        (ih (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)))).mono fun k ⟨ha', hs'⟩ j hj ↦ ?_
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · exact ha'
      · exact hs' j hjs
  have hall_on : ∀ᶠ k in atTop, ∀ j ∈ signalSupport x_star, j ∈ signalSupport (xseq k) :=
    hall_finset (signalSupport x_star) hev_supp
  have hall_off : ∀ᶠ k in atTop, ∀ j ∈ Finset.univ \ signalSupport x_star,
      j ∉ signalSupport (xseq k) :=
    hall_finset (Finset.univ \ signalSupport x_star) hev_off
  refine (hall_on.and hall_off).mono fun k ⟨hon, hoff⟩ ↦ ?_
  ext j
  constructor
  · intro hj
    by_contra hnot
    exact hoff j (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hnot⟩) hj
  · intro hj
    exact hon j hj

end SupportIdentification

end Papers.arxiv_2505_23273
