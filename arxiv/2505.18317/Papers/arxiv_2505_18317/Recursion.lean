/-
Copyright (c) 2025 Jacob Kewarth (source paper, CC BY 4.0).
Adapted from "On the Rigidity of the Roots of Power Series with Constrained Coefficients"
(https://arxiv.org/abs/2505.18317), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/).
Modifications: Formalized in Lean 4; provided without warranties of any kind;
no endorsement by the original author is implied.
-/

module

public import PaperLib.Analysis.Complex.ConstrainedSeries.Basic
public import Papers.arxiv_2505_18317.CoeffSet
public import Papers.arxiv_2505_18317.Defs

/-!
# 1-Step and 2-Step Recursive Criteria, Escape Thresholds, and Containment Regions

Recursive criteria for membership in constrained power series root sets on the open unit disc,
explicit escape thresholds, real intervals, and complex annuli.

## Main declarations

* `Papers.«arxiv-2505.18317».oneStepSeq_eq_neg_tsum_tail`,
  `Papers.«arxiv-2505.18317».one_sub_mul_tsum_oneStepSeq_eq`,
  `Papers.«arxiv-2505.18317».tsum_inv_eq_zero_iff_isBounded_oneStepSeq`,
  `Papers.«arxiv-2505.18317».oneStepSeq_exponential_growth`,
  `Papers.«arxiv-2505.18317».one_div_mem_sigmaSet_iff_exists_isBounded_oneStepSeq`,
  `Papers.«arxiv-2505.18317».one_div_mem_unitSigmaSet_iff_exists_isBounded_oneStepSeq`:
  1-step recursion equivalence, quotient series identity, and exponential escape growth.
* `Papers.«arxiv-2505.18317».oneStepThreshold`, `Papers.«arxiv-2505.18317».oneStepThreshold_def`,
  `Papers.«arxiv-2505.18317».tsum_ne_zero_of_oneStepThreshold_lt`,
  `Papers.«arxiv-2505.18317».norm_oneStepSeq_le_oneStepThreshold_of_tsum_eq_zero`,
  `Papers.«arxiv-2505.18317».norm_oneStepSeq_eq_and_norm_coeff_eq_of_eq_oneStepThreshold`:
  1-step escape threshold, vanishing obstruction, and boundary-equality forcing.
* `Papers.«arxiv-2505.18317».real_Ico_subset_unitSigmaSet_of_totalGap_le_two`,
  `Papers.«arxiv-2505.18317».real_Ico_subset_sigmaSet_of_totalGap_le_two`,
  `Papers.«arxiv-2505.18317».real_Ico_subset_unitSigmaSet_of_int_step`,
  `Papers.«arxiv-2505.18317».real_Ico_subset_sigmaSet_of_int_step`:
  real root intervals for normalized sets with total gap at most `2`.
* `Papers.«arxiv-2505.18317».twoStepSeq`, `Papers.«arxiv-2505.18317».twoStepSeq_zero`,
  `Papers.«arxiv-2505.18317».twoStepSeq_one`, `Papers.«arxiv-2505.18317».twoStepSeq_succ_succ`,
  `Papers.«arxiv-2505.18317».oneStepSeq_oneStepSeq_eq_twoStepSeq`,
  `Papers.«arxiv-2505.18317».polar_mem_sigmaSet_ofReal_iff_exists_isBounded_twoStepSeq`,
  `Papers.«arxiv-2505.18317».polar_mem_unitSigmaSet_ofReal_iff_exists_isBounded_twoStepSeq`,
  `Papers.«arxiv-2505.18317».mem_sigmaSet_ofReal_iff_exists_isBounded_twoStepSeq`,
  `Papers.«arxiv-2505.18317».mem_unitSigmaSet_ofReal_iff_exists_isBounded_twoStepSeq`:
  2-step recursion sequence, algebraic factorization into two 1-step recursions, and
  non-real root criteria for real coefficient alphabets.
* `Papers.«arxiv-2505.18317».twoStepThreshold`, `Papers.«arxiv-2505.18317».twoStepThreshold_def`,
  `Papers.«arxiv-2505.18317».abs_twoStepSeq_le_twoStepThreshold_of_tsum_eq_zero`,
  `Papers.«arxiv-2505.18317».tsum_ofReal_ne_zero_of_twoStepThreshold_lt`,
  `Papers.«arxiv-2505.18317».abs_twoStepSeq_eq_and_abs_coeff_eq_of_eq_twoStepThreshold`:
  2-step escape threshold, vanishing obstruction, and boundary-equality forcing.
* `Papers.«arxiv-2505.18317».annulus_inv_sqrt_subset_unitSigmaSet_of_totalGap_le_one`,
  `Papers.«arxiv-2505.18317».annulus_inv_sqrt_subset_unitSigmaSet`,
  `Papers.«arxiv-2505.18317».annulus_inv_sqrt_subset_sigmaSet`,
  `Papers.«arxiv-2505.18317».innerRadius_le_inv_sqrt`,
  `Papers.«arxiv-2505.18317».counterexample_thm39_unnormalized`:
  outer annulus containment and inner-radius bound for symmetric normalized sets with total
  gap `1`, and a counterexample showing the normalization hypothesis cannot be omitted.

## Source correspondence

Corresponds to Section 3 (`lines 223–466`) of `Sigma_Sets.tex`
(`arXiv:2505.18317v1`):
* `\label{1-step}` (1-step recursion, lines 227–269):
  `Papers.«arxiv-2505.18317».one_div_mem_sigmaSet_iff_exists_isBounded_oneStepSeq` and
  `Papers.«arxiv-2505.18317».one_div_mem_unitSigmaSet_iff_exists_isBounded_oneStepSeq`.
* 1-step escape threshold, corollary, and boundary forcing (lines 274–288):
  `Papers.«arxiv-2505.18317».oneStepThreshold`,
  `Papers.«arxiv-2505.18317».tsum_ne_zero_of_oneStepThreshold_lt`,
  `Papers.«arxiv-2505.18317».norm_oneStepSeq_eq_and_norm_coeff_eq_of_eq_oneStepThreshold`.
* `\label{real-strip}` and integer-gap corollary (lines 311–326):
  `Papers.«arxiv-2505.18317».real_Ico_subset_sigmaSet_of_totalGap_le_two`,
  `Papers.«arxiv-2505.18317».real_Ico_subset_unitSigmaSet_of_totalGap_le_two`,
  `Papers.«arxiv-2505.18317».real_Ico_subset_sigmaSet_of_int_step`.
* `\label{2-step}`, 2-step escape threshold, and corollary (lines 354–387):
  `Papers.«arxiv-2505.18317».twoStepSeq`,
  `Papers.«arxiv-2505.18317».polar_mem_sigmaSet_ofReal_iff_exists_isBounded_twoStepSeq`,
  `Papers.«arxiv-2505.18317».twoStepThreshold`,
  `Papers.«arxiv-2505.18317».tsum_ofReal_ne_zero_of_twoStepThreshold_lt`.
* `\label{annulus}` (lines 86–89, 404–438):
  `Papers.«arxiv-2505.18317».annulus_inv_sqrt_subset_unitSigmaSet`,
  `Papers.«arxiv-2505.18317».annulus_inv_sqrt_subset_sigmaSet`, and
  `Papers.«arxiv-2505.18317».innerRadius_le_inv_sqrt`.
* Polynomial specialization (Section 3.3, lines 454–466): formalized as
  `Papers.«arxiv-2505.18317».poly_eval_inv_eq_zero_iff_oneStepSeq_eq_zero` and
  `Papers.«arxiv-2505.18317».polynomial_eval_inv_eq_zero_iff_oneStepSeq_eq_zero` in
  `Papers/arxiv-2505.18317/CoeffSet.lean`.

For statement notes and counterexamples, see `Papers/arxiv-2505.18317/README.md` (`##
Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2505_18317

open Complex Filter Metric Set Topology ConstrainedPowerSeries
open scoped Pointwise

section OneStepRecursion

private theorem exists_nonneg_bound_of_isBounded_range {α : Type*} [SeminormedAddGroup α]
    {f : ℕ → α} (hf : Bornology.IsBounded (Set.range f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖f j‖ ≤ C := by
  obtain ⟨r, hr⟩ := Metric.isBounded_iff_subset_closedBall (0 : α) |>.mp hf
  refine ⟨max r 0, le_max_right r 0, fun j ↦ ?_⟩
  exact (mem_closedBall_zero_iff.mp (hr ⟨j, rfl⟩)).trans (le_max_left r 0)

private theorem isBounded_range_of_norm_le {α : Type*} [SeminormedAddGroup α]
    {f : ℕ → α} {C : ℝ} (hC : ∀ j, ‖f j‖ ≤ C) :
    Bornology.IsBounded (Set.range f) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : α)]
  refine ⟨C, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact mem_closedBall_zero_iff.mpr (hC j)

private theorem isBounded_range_of_isBounded_oneStepSeq {p : ℕ → ℂ} {r : ℂ}
    (hq : Bornology.IsBounded (Set.range (oneStepSeq p r))) :
    Bornology.IsBounded (Set.range p) := by
  obtain ⟨C, _, hC⟩ := exists_nonneg_bound_of_isBounded_range hq
  refine isBounded_range_of_norm_le (C := max C (C + ‖r‖ * C)) fun j ↦ ?_
  cases j with
  | zero =>
      calc
        ‖p 0‖ = ‖oneStepSeq p r 0‖ := by rw [oneStepSeq_zero]
        _ ≤ C := hC 0
        _ ≤ max C (C + ‖r‖ * C) := le_max_left _ _
  | succ j =>
      rw [eq_sub_mul_oneStepSeq p r j]
      calc
        ‖oneStepSeq p r (j + 1) - r * oneStepSeq p r j‖
            ≤ ‖oneStepSeq p r (j + 1)‖ + ‖r * oneStepSeq p r j‖ := norm_sub_le _ _
        _ = ‖oneStepSeq p r (j + 1)‖ + ‖r‖ * ‖oneStepSeq p r j‖ := by rw [norm_mul]
        _ ≤ C + ‖r‖ * C :=
            add_le_add (hC (j + 1)) (mul_le_mul_of_nonneg_left (hC j) (norm_nonneg r))
        _ ≤ max C (C + ‖r‖ * C) := le_max_right _ _

/-- Exact tail formula for the 1-step recursion sequence when `∑' j, p j * r⁻¹ ^ j = 0`:
for every `n`, `oneStepSeq p r n = -∑' k, p (n + 1 + k) * r⁻¹ ^ (k + 1)`. -/
theorem oneStepSeq_eq_neg_tsum_tail {p : ℕ → ℂ} {r : ℂ} (hr : r ≠ 0)
    (hsum : Summable (fun j ↦ p j * r⁻¹ ^ j)) (hroot : ∑' j, p j * r⁻¹ ^ j = 0) (n : ℕ) :
    oneStepSeq p r n = -∑' k : ℕ, p (n + 1 + k) * r⁻¹ ^ (k + 1) := by
  have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
  rw [hroot, sum_mul_inv_pow_eq_oneStepSeq_mul_inv_pow p hr n] at hsplit
  have hshift : Summable (fun k : ℕ ↦ p (k + (n + 1)) * r⁻¹ ^ (k + (n + 1))) :=
    (summable_nat_add_iff (n + 1)).mpr hsum
  have htail : Summable (fun k : ℕ ↦ p (n + 1 + k) * r⁻¹ ^ (k + 1)) := by
    refine (hshift.mul_left (r ^ n)).congr fun k ↦ ?_
    have hk : k + (n + 1) = n + (k + 1) := by omega
    have hk' : n + 1 + k = k + (n + 1) := by omega
    rw [hk', hk, pow_add]
    calc
      r ^ n * (p (n + (k + 1)) * (r⁻¹ ^ n * r⁻¹ ^ (k + 1)))
          = p (n + (k + 1)) * ((r * r⁻¹) ^ n * r⁻¹ ^ (k + 1)) := by
              rw [mul_pow]
              ring
      _ = p (n + (k + 1)) * r⁻¹ ^ (k + 1) := by
            rw [mul_inv_cancel₀ hr, one_pow, one_mul]
  have hfactor : ∑' k : ℕ, p (k + (n + 1)) * r⁻¹ ^ (k + (n + 1)) =
      r⁻¹ ^ n * ∑' k : ℕ, p (n + 1 + k) * r⁻¹ ^ (k + 1) := by
    rw [← htail.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk : k + (n + 1) = n + (k + 1) := by omega
    have hk' : n + 1 + k = k + (n + 1) := by omega
    rw [hk', hk, pow_add]
    ring
  rw [hfactor] at hsplit
  have heq : (oneStepSeq p r n + ∑' k : ℕ, p (n + 1 + k) * r⁻¹ ^ (k + 1)) * r⁻¹ ^ n = 0 := by
    linear_combination hsplit
  have hpow_ne : r⁻¹ ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hr)
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp heq).resolve_right hpow_ne)

/-- If `∀ j, ‖p j‖ ≤ M`, `1 < ‖r‖`, and `∑' j, p j * (1 / r) ^ j = 0`, then
`‖oneStepSeq p r n‖ ≤ M / (‖r‖ - 1)` for every `n`. -/
theorem norm_oneStepSeq_le_div_of_tsum_inv_eq_zero {p : ℕ → ℂ} {M : ℝ}
    (hM : ∀ j, ‖p j‖ ≤ M) {r : ℂ} (hr : 1 < ‖r‖) (hroot : ∑' j, p j * (1 / r) ^ j = 0)
    (n : ℕ) :
    ‖oneStepSeq p r n‖ ≤ M / (‖r‖ - 1) := by
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hinv_lt : ‖r⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hr
  have hsum : Summable (fun j ↦ p j * r⁻¹ ^ j) := summable_powerSeries_of_norm_le hM hinv_lt
  have hroot' : ∑' j, p j * r⁻¹ ^ j = 0 := by simpa only [one_div] using hroot
  rw [oneStepSeq_eq_neg_tsum_tail hr0 hsum hroot' n, norm_neg]
  have hgeom : Summable (fun k : ℕ ↦ M * ‖r‖⁻¹ ^ (k + 1)) := by
    have h0 : Summable (fun k : ℕ ↦ (M * ‖r‖⁻¹) * ‖r‖⁻¹ ^ k) :=
      (summable_geometric_of_lt_one (inv_nonneg.mpr (norm_nonneg r))
        (inv_lt_one_of_one_lt₀ hr)).mul_left (M * ‖r‖⁻¹)
    refine h0.congr fun k ↦ ?_
    rw [pow_succ']
    ring
  have htail_norm : Summable (fun k : ℕ ↦ ‖p (n + 1 + k) * r⁻¹ ^ (k + 1)‖) := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul, norm_pow, norm_inv]
    exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (inv_nonneg.mpr (norm_nonneg r)) _)
  have hle_tsum : ‖∑' k : ℕ, p (n + 1 + k) * r⁻¹ ^ (k + 1)‖ ≤
      ∑' k : ℕ, M * ‖r‖⁻¹ ^ (k + 1) := by
    refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
    refine htail_norm.tsum_le_tsum (fun k ↦ ?_) hgeom
    rw [norm_mul, norm_pow, norm_inv]
    exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (inv_nonneg.mpr (norm_nonneg r)) _)
  have htsum_eq : ∑' k : ℕ, M * ‖r‖⁻¹ ^ (k + 1) = M / (‖r‖ - 1) := by
    have hshift : (fun k : ℕ ↦ M * ‖r‖⁻¹ ^ (k + 1)) = fun k : ℕ ↦ (M * ‖r‖⁻¹) * ‖r‖⁻¹ ^ k := by
      ext k
      rw [pow_succ']
      ring
    rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr (norm_nonneg r))
      (inv_lt_one_of_one_lt₀ hr)]
    have hnorm_pos : 0 < ‖r‖ := by linarith
    have hsub_ne : ‖r‖ - 1 ≠ 0 := by linarith
    field_simp [hnorm_pos.ne', hsub_ne]
  exact hle_tsum.trans_eq htsum_eq

/-- Power series quotient identity on `Metric.ball (0 : ℂ) 1` when `oneStepSeq p r` is
bounded: `(1 - r * z) * (∑' j, oneStepSeq p r j * z ^ j) = ∑' j, p j * z ^ j`. -/
theorem one_sub_mul_tsum_oneStepSeq_eq {p : ℕ → ℂ} {r z : ℂ}
    (hq : Bornology.IsBounded (Set.range (oneStepSeq p r))) (hz : ‖z‖ < 1) :
    (1 - r * z) * ∑' j, oneStepSeq p r j * z ^ j = ∑' j, p j * z ^ j := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_bound_of_isBounded_range hq
  have hp_bdd := isBounded_range_of_isBounded_oneStepSeq hq
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_of_isBounded_range hp_bdd
  have hsum_q : Summable (fun j ↦ oneStepSeq p r j * z ^ j) :=
    summable_powerSeries_of_norm_le hC hz
  have hsum_p : Summable (fun j ↦ p j * z ^ j) :=
    summable_powerSeries_of_norm_le hM hz
  have hlim_lhs : Tendsto (fun n : ℕ ↦ (1 - r * z) * ∑ j ∈ Finset.range (n + 1),
      oneStepSeq p r j * z ^ j) atTop (𝓝 ((1 - r * z) * ∑' j, oneStepSeq p r j * z ^ j)) :=
    tendsto_const_nhds.mul ((hsum_q.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
  have hlim_p : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), p j * z ^ j) atTop
      (𝓝 (∑' j, p j * z ^ j)) :=
    (hsum_p.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hlim_rem : Tendsto (fun n : ℕ ↦ r * oneStepSeq p r n * z ^ (n + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ ↦ (‖r‖ * C * ‖z‖) * ‖z‖ ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
    rw [norm_mul, norm_mul, norm_pow, pow_succ]
    calc
      ‖r‖ * ‖oneStepSeq p r n‖ * (‖z‖ ^ n * ‖z‖)
          ≤ ‖r‖ * C * (‖z‖ ^ n * ‖z‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg r)
      _ = ‖r‖ * C * ‖z‖ * ‖z‖ ^ n := by ring
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), p j * z ^ j) -
      r * oneStepSeq p r n * z ^ (n + 1)) atTop (𝓝 (∑' j, p j * z ^ j)) := by
    simpa only [sub_zero] using hlim_p.sub hlim_rem
  have hfun : (fun n : ℕ ↦ (1 - r * z) * ∑ j ∈ Finset.range (n + 1), oneStepSeq p r j * z ^ j) =
      fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), p j * z ^ j) -
        r * oneStepSeq p r n * z ^ (n + 1) :=
    funext fun n ↦ mul_sum_oneStepSeq_eq p r z n
  rw [hfun] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Sequence-level 1-step recursion criterion: for a bounded sequence `p : ℕ → ℂ` and `1 < ‖r‖`,
`∑' j, p j * (1 / r) ^ j = 0` if and only if `oneStepSeq p r` is bounded. -/
theorem tsum_inv_eq_zero_iff_isBounded_oneStepSeq {p : ℕ → ℂ}
    (hp : Bornology.IsBounded (Set.range p)) {r : ℂ} (hr : 1 < ‖r‖) :
    (∑' j, p j * (1 / r) ^ j = 0) ↔ Bornology.IsBounded (Set.range (oneStepSeq p r)) := by
  constructor
  · intro hroot
    obtain ⟨M, _, hM⟩ := exists_nonneg_bound_of_isBounded_range hp
    exact isBounded_range_of_norm_le (norm_oneStepSeq_le_div_of_tsum_inv_eq_zero hM hr hroot)
  · intro hq
    have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hinv_lt : ‖1 / r‖ < 1 := by
      rw [one_div, norm_inv]
      exact inv_lt_one_of_one_lt₀ hr
    have hident := one_sub_mul_tsum_oneStepSeq_eq hq hinv_lt
    have hfac : 1 - r * (1 / r) = 0 := by
      rw [mul_one_div_cancel hr0, sub_self]
    rw [hfac, zero_mul] at hident
    exact hident.symm

/-- Exponential growth of `oneStepSeq p r` once it strictly exceeds `M / (‖r‖ - 1)`. -/
theorem oneStepSeq_exponential_growth {p : ℕ → ℂ} {M η : ℝ} (hM : ∀ k, ‖p k‖ ≤ M)
    {r : ℂ} (hr : 1 < ‖r‖) {j : ℕ} (hη : 0 < η)
    (hj : M / (‖r‖ - 1) + η ≤ ‖oneStepSeq p r j‖) (k : ℕ) :
    ‖oneStepSeq p r j‖ + ‖r‖ ^ k * (‖r‖ - 1) * η ≤ ‖oneStepSeq p r (j + k + 1)‖ := by
  have heps : 0 < ‖r‖ - 1 := sub_pos.mpr hr
  have hr_eq : ‖r‖ = 1 + (‖r‖ - 1) := by ring
  induction k with
  | zero =>
      rw [add_zero, pow_zero, one_mul, oneStepSeq_succ]
      have htri : ‖r‖ * ‖oneStepSeq p r j‖ - ‖p (j + 1)‖ ≤
          ‖p (j + 1) + r * oneStepSeq p r j‖ := by
        have h := norm_sub_le (p (j + 1) + r * oneStepSeq p r j) (p (j + 1))
        simp only [add_sub_cancel_left, norm_mul] at h
        linarith
      have h1 : (‖r‖ - 1) * (M / (‖r‖ - 1) + η) = M + (‖r‖ - 1) * η := by
        field_simp [heps.ne']
      have h2 : ‖r‖ * ‖oneStepSeq p r j‖ =
          ‖oneStepSeq p r j‖ + (‖r‖ - 1) * ‖oneStepSeq p r j‖ := by ring
      have h3 : (‖r‖ - 1) * (M / (‖r‖ - 1) + η) ≤ (‖r‖ - 1) * ‖oneStepSeq p r j‖ :=
        mul_le_mul_of_nonneg_left hj heps.le
      linarith [hM (j + 1)]
  | succ k ih =>
      have hidx : j + (k + 1) + 1 = (j + k + 1) + 1 := by omega
      rw [hidx, oneStepSeq_succ]
      have htri : ‖r‖ * ‖oneStepSeq p r (j + k + 1)‖ - ‖p (j + k + 1 + 1)‖ ≤
          ‖p (j + k + 1 + 1) + r * oneStepSeq p r (j + k + 1)‖ := by
        have h := norm_sub_le (p (j + k + 1 + 1) + r * oneStepSeq p r (j + k + 1))
          (p (j + k + 1 + 1))
        simp only [add_sub_cancel_left, norm_mul] at h
        linarith
      have hM_le : M ≤ (‖r‖ - 1) * ‖oneStepSeq p r j‖ := by
        have h1 : M + (‖r‖ - 1) * η = (‖r‖ - 1) * (M / (‖r‖ - 1) + η) := by
          field_simp [heps.ne']
        have h2 : (‖r‖ - 1) * (M / (‖r‖ - 1) + η) ≤ (‖r‖ - 1) * ‖oneStepSeq p r j‖ :=
          mul_le_mul_of_nonneg_left hj heps.le
        linarith [mul_pos heps hη]
      calc
        ‖oneStepSeq p r j‖ + ‖r‖ ^ (k + 1) * (‖r‖ - 1) * η
            = ‖oneStepSeq p r j‖ + (‖r‖ - 1) * ‖oneStepSeq p r j‖ +
                ‖r‖ * (‖r‖ ^ k * (‖r‖ - 1) * η) - (‖r‖ - 1) * ‖oneStepSeq p r j‖ := by
              rw [pow_succ']
              ring
        _ ≤ ‖r‖ * (‖oneStepSeq p r j‖ + ‖r‖ ^ k * (‖r‖ - 1) * η) - M := by
              have h4 : ‖r‖ * ‖oneStepSeq p r j‖ =
                  ‖oneStepSeq p r j‖ + (‖r‖ - 1) * ‖oneStepSeq p r j‖ := by ring
              linarith
        _ ≤ ‖r‖ * ‖oneStepSeq p r (j + k + 1)‖ - ‖p (j + k + 1 + 1)‖ := by
              gcongr
              exact hM _
        _ ≤ ‖p (j + k + 1 + 1) + r * oneStepSeq p r (j + k + 1)‖ := htri

/-- **1-step recursion criterion** for `sigmaSet`: for a bounded set `S : Set ℂ` and `1 < ‖r‖`,
`1 / r ∈ sigmaSet S` if and only if there exists a sequence `p : ℕ → ℂ` in `S` with `p 0 ≠ 0`
such that `oneStepSeq p r` is bounded. -/
theorem one_div_mem_sigmaSet_iff_exists_isBounded_oneStepSeq {S : Set ℂ}
    (hS : Bornology.IsBounded S) {r : ℂ} (hr : 1 < ‖r‖) :
    1 / r ∈ sigmaSet S ↔
      ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧ p 0 ≠ 0 ∧ Bornology.IsBounded (Set.range (oneStepSeq p r)) := by
  have hinv_lt : ‖1 / r‖ < 1 := by
    rw [one_div, norm_inv]
    exact inv_lt_one_of_one_lt₀ hr
  rw [mem_sigmaSet_iff_of_isBounded hS]
  refine ⟨fun ⟨_, p, hp, hp0, hroot⟩ ↦ ?_, fun ⟨p, hp, hp0, hq⟩ ↦ ?_⟩
  · have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hp)
    exact ⟨p, hp, hp0, (tsum_inv_eq_zero_iff_isBounded_oneStepSeq hp_bdd hr).mp hroot⟩
  · have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hp)
    exact ⟨hinv_lt, p, hp, hp0, (tsum_inv_eq_zero_iff_isBounded_oneStepSeq hp_bdd hr).mpr hq⟩

/-- **1-step recursion criterion** for `unitSigmaSet`: for a bounded set `S : Set ℂ` and
`1 < ‖r‖`, `1 / r ∈ unitSigmaSet S` if and only if there exists a sequence `p : ℕ → ℂ` in `S`
with `p 0 = 1` such that `oneStepSeq p r` is bounded. -/
theorem one_div_mem_unitSigmaSet_iff_exists_isBounded_oneStepSeq {S : Set ℂ}
    (hS : Bornology.IsBounded S) {r : ℂ} (hr : 1 < ‖r‖) :
    1 / r ∈ unitSigmaSet S ↔
      ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧ p 0 = 1 ∧ Bornology.IsBounded (Set.range (oneStepSeq p r)) := by
  have hinv_lt : ‖1 / r‖ < 1 := by
    rw [one_div, norm_inv]
    exact inv_lt_one_of_one_lt₀ hr
  rw [mem_unitSigmaSet_iff_of_isBounded hS]
  refine ⟨fun ⟨_, p, hp, hp0, hroot⟩ ↦ ?_, fun ⟨p, hp, hp0, hq⟩ ↦ ?_⟩
  · have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hp)
    exact ⟨p, hp, hp0, (tsum_inv_eq_zero_iff_isBounded_oneStepSeq hp_bdd hr).mp hroot⟩
  · have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hp)
    exact ⟨hinv_lt, p, hp, hp0, (tsum_inv_eq_zero_iff_isBounded_oneStepSeq hp_bdd hr).mpr hq⟩

end OneStepRecursion

section OneStepThreshold

/-- The 1-step escape threshold `E₁(S, λ) = maxAbsCoeff S / (‖λ‖⁻¹ - 1)`. -/
noncomputable def oneStepThreshold (S : Set ℂ) (lam : ℂ) : ℝ :=
  maxAbsCoeff S / (‖lam‖⁻¹ - 1)

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».oneStepThreshold`. -/
theorem oneStepThreshold_def (S : Set ℂ) (lam : ℂ) :
    oneStepThreshold S lam = maxAbsCoeff S / (‖lam‖⁻¹ - 1) :=
  rfl

/-- Evaluation of `oneStepThreshold` at `r⁻¹`. -/
@[simp, grind =]
theorem oneStepThreshold_inv (S : Set ℂ) (r : ℂ) :
    oneStepThreshold S r⁻¹ = maxAbsCoeff S / (‖r‖ - 1) := by
  rw [oneStepThreshold_def, norm_inv, inv_inv]

/-- Evaluation of `oneStepThreshold` at `1 / r`. -/
theorem oneStepThreshold_one_div (S : Set ℂ) (r : ℂ) :
    oneStepThreshold S (1 / r) = maxAbsCoeff S / (‖r‖ - 1) := by
  rw [one_div, oneStepThreshold_inv]

/-- Nonnegativity of `oneStepThreshold S lam` for `0 < ‖lam‖ < 1`. -/
theorem oneStepThreshold_nonneg (S : Set ℂ) {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : ‖lam‖ < 1) :
    0 ≤ oneStepThreshold S lam := by
  rw [oneStepThreshold_def]
  have hinv : 1 < ‖lam‖⁻¹ := one_lt_inv₀ (norm_pos_iff.mpr hlam0) |>.mpr hlam1
  exact div_nonneg (maxAbsCoeff_nonneg S) (sub_nonneg.mpr hinv.le)

/-- Necessary 1-step bound: if `S : Set ℂ` is bounded, every `p k ∈ S`, `lam ∈ ball 0 1` with
`lam ≠ 0`, and `∑' k, p k * lam ^ k = 0`, then `‖oneStepSeq p lam⁻¹ j‖ ≤ oneStepThreshold S lam`
for all `j`. -/
theorem norm_oneStepSeq_le_oneStepThreshold_of_tsum_eq_zero {S : Set ℂ}
    (hS : Bornology.IsBounded S) {p : ℕ → ℂ} (hp : ∀ k, p k ∈ S) {lam : ℂ}
    (hlam0 : lam ≠ 0) (hlam1 : ‖lam‖ < 1) (hroot : ∑' k, p k * lam ^ k = 0) (j : ℕ) :
    ‖oneStepSeq p lam⁻¹ j‖ ≤ oneStepThreshold S lam := by
  have hr : 1 < ‖lam⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hlam0)).mpr hlam1
  have hroot' : ∑' k, p k * (1 / lam⁻¹) ^ k = 0 := by
    simpa only [one_div, inv_inv] using hroot
  have hle := norm_oneStepSeq_le_div_of_tsum_inv_eq_zero
    (fun k ↦ norm_le_maxAbsCoeff hS (hp k)) hr hroot' j
  simpa only [oneStepThreshold_def, norm_inv] using hle

/-- **1-step escape obstruction**: if `S : Set ℂ` is bounded, `p : ℕ → ℂ` takes values in `S`,
`lam ∈ Metric.ball (0 : ℂ) 1` is nonzero, and `oneStepThreshold S lam < ‖oneStepSeq p lam⁻¹ j‖`
for some `j`, then `∑' k, p k * lam ^ k ≠ 0`. -/
theorem tsum_ne_zero_of_oneStepThreshold_lt {S : Set ℂ} (hS : Bornology.IsBounded S)
    {p : ℕ → ℂ} (hp : ∀ k, p k ∈ S) {lam : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) 1)
    (hlam0 : lam ≠ 0) {j : ℕ} (hj : oneStepThreshold S lam < ‖oneStepSeq p lam⁻¹ j‖) :
    ∑' k, p k * lam ^ k ≠ 0 := by
  intro hroot
  have hle := norm_oneStepSeq_le_oneStepThreshold_of_tsum_eq_zero hS hp hlam0
    (mem_ball_zero_iff.mp hlam) hroot j
  linarith

/-- Boundary-equality forcing for the 1-step recursion at norm bound `M`: if `∀ k, ‖p k‖ ≤ M`,
`1 < ‖r‖`, `∑' k, p k * (1 / r) ^ k = 0`, and `‖oneStepSeq p r j‖ = M / (‖r‖ - 1)`, then
`‖oneStepSeq p r k‖ = M / (‖r‖ - 1)` and `‖p k‖ = M` for every `k > j`. -/
theorem norm_oneStepSeq_eq_and_norm_coeff_eq_of_eq_div {p : ℕ → ℂ} {M : ℝ}
    (hM : ∀ k, ‖p k‖ ≤ M) {r : ℂ} (hr : 1 < ‖r‖) (hroot : ∑' k, p k * (1 / r) ^ k = 0)
    {j : ℕ} (hj : ‖oneStepSeq p r j‖ = M / (‖r‖ - 1)) :
    ∀ k, j < k → ‖oneStepSeq p r k‖ = M / (‖r‖ - 1) ∧ ‖p k‖ = M := by
  have hstep : ∀ m : ℕ, ‖oneStepSeq p r m‖ = M / (‖r‖ - 1) →
      ‖oneStepSeq p r (m + 1)‖ = M / (‖r‖ - 1) ∧ ‖p (m + 1)‖ = M := by
    intro m hm
    have hle_next : ‖oneStepSeq p r (m + 1)‖ ≤ M / (‖r‖ - 1) :=
      norm_oneStepSeq_le_div_of_tsum_inv_eq_zero hM hr hroot (m + 1)
    have hpm : ‖p (m + 1)‖ ≤ M := hM (m + 1)
    have hr1 : ‖r‖ - 1 ≠ 0 := by linarith
    have hrE : ‖r‖ * (M / (‖r‖ - 1)) = M / (‖r‖ - 1) + M := by
      field_simp [hr1]
      ring
    have htri : ‖r‖ * ‖oneStepSeq p r m‖ - ‖p (m + 1)‖ ≤ ‖oneStepSeq p r (m + 1)‖ := by
      rw [oneStepSeq_succ]
      have h := norm_sub_le (p (m + 1) + r * oneStepSeq p r m) (p (m + 1))
      simp only [add_sub_cancel_left, norm_mul] at h
      linarith
    rw [hm, hrE] at htri
    exact ⟨by linarith, by linarith⟩
  have hshift : ∀ t : ℕ,
      ‖oneStepSeq p r (j + 1 + t)‖ = M / (‖r‖ - 1) ∧ ‖p (j + 1 + t)‖ = M := by
    intro t
    induction t with
    | zero => simpa only [add_zero] using hstep j hj
    | succ t ih =>
        have hidx : j + 1 + (t + 1) = (j + 1 + t) + 1 := by omega
        rw [hidx]
        exact hstep (j + 1 + t) ih.1
  intro k hk
  have hk_eq : j + 1 + (k - (j + 1)) = k := by omega
  simpa only [hk_eq] using hshift (k - (j + 1))

/-- Boundary-equality forcing for `oneStepThreshold`: if `S : Set ℂ` is bounded, `∀ k, p k ∈ S`,
`1 < ‖r‖`, `∑' k, p k * (1 / r) ^ k = 0`, and `‖oneStepSeq p r j‖ = oneStepThreshold S (1 / r)`,
then `‖oneStepSeq p r k‖ = oneStepThreshold S (1 / r)` and `‖p k‖ = maxAbsCoeff S` for all
`k > j`. -/
theorem norm_oneStepSeq_eq_and_norm_coeff_eq_of_eq_oneStepThreshold {S : Set ℂ}
    (hS : Bornology.IsBounded S) {p : ℕ → ℂ} (hp : ∀ k, p k ∈ S) {r : ℂ} (hr : 1 < ‖r‖)
    (hroot : ∑' k, p k * (1 / r) ^ k = 0) {j : ℕ}
    (hj : ‖oneStepSeq p r j‖ = oneStepThreshold S (1 / r)) :
    ∀ k, j < k →
      ‖oneStepSeq p r k‖ = oneStepThreshold S (1 / r) ∧ ‖p k‖ = maxAbsCoeff S := by
  rw [oneStepThreshold_one_div S r] at hj ⊢
  exact norm_oneStepSeq_eq_and_norm_coeff_eq_of_eq_div
    (fun k ↦ norm_le_maxAbsCoeff hS (hp k)) hr hroot hj

end OneStepThreshold

section RealInterval

/-- Real interval containment in `unitSigmaSet`: if `S : Set ℝ` is normalized with
`-maxAbsCoeff S ∈ S`, `maxAbsCoeff S ∈ S`, and `totalGap S ≤ 2`, then
`[(maxAbsCoeff S + 1)⁻¹, 1)` embeds into `unitSigmaSet (Complex.ofReal '' S)`. -/
theorem real_Ico_subset_unitSigmaSet_of_totalGap_le_two {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hneg : -maxAbsCoeff S ∈ S) (hpos : maxAbsCoeff S ∈ S)
    (hgap : totalGap S ≤ 2) :
    Complex.ofReal '' Set.Ico (maxAbsCoeff S + 1)⁻¹ 1 ⊆ unitSigmaSet (Complex.ofReal '' S) := by
  classical
  rintro z ⟨x, ⟨hx_lo, hx_hi⟩, rfl⟩
  have hM1 : 1 ≤ maxAbsCoeff S := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hx_pos : 0 < x := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hx_lo
  let r : ℝ := x⁻¹
  have hr1 : 1 < r := (one_lt_inv₀ hx_pos).mpr hx_hi
  have hr_le : r ≤ maxAbsCoeff S + 1 := (inv_le_comm₀ (by linarith) hx_pos).mp hx_lo
  let step : ℕ → {pq : ℝ × ℝ // pq.1 ∈ S ∧ |pq.2| ≤ 1} :=
    Nat.rec ⟨(1, 1), hS.one_mem, by norm_num⟩ fun _ prev ↦
      let hx_abs : |r * prev.1.2| ≤ maxAbsCoeff S + 1 := by
        rw [abs_mul, abs_of_pos (by linarith)]
        calc
          r * |prev.1.2| ≤ (maxAbsCoeff S + 1) * 1 :=
            mul_le_mul hr_le prev.2.2 (abs_nonneg _) (by linarith)
          _ = maxAbsCoeff S + 1 := mul_one _
      let hchoose := exists_mem_abs_add_le_one_of_totalGap_le_two hS hneg hpos hgap hx_abs
      ⟨(Classical.choose hchoose, Classical.choose hchoose + r * prev.1.2),
        (Classical.choose_spec hchoose).1, (Classical.choose_spec hchoose).2⟩
  let p : ℕ → ℝ := fun j ↦ (step j).1.1
  let q : ℕ → ℝ := fun j ↦ (step j).1.2
  have hp_mem : ∀ j, p j ∈ S := fun j ↦ (step j).2.1
  have hq_le : ∀ j, |q j| ≤ 1 := fun j ↦ (step j).2.2
  have hp0 : p 0 = 1 := rfl
  have hq_eq : ∀ j, oneStepSeq p r j = q j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
        change p (j + 1) + r * oneStepSeq p r j = (step (j + 1)).1.2
        rw [ih]
  have hbdd_img : Bornology.IsBounded (Complex.ofReal '' S) :=
    (hS.finite.image Complex.ofReal).isBounded
  have hr_norm : 1 < ‖(r : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ r)] using hr1
  have hq_bdd : Bornology.IsBounded (Set.range (oneStepSeq (fun j ↦ (p j : ℂ)) (r : ℂ))) := by
    refine isBounded_range_of_norm_le (C := 1) fun j ↦ ?_
    have hmap : oneStepSeq (fun k ↦ (p k : ℂ)) (r : ℂ) j = Complex.ofReal (oneStepSeq p r j) :=
      oneStepSeq_map Complex.ofRealHom p r j
    rw [hmap, hq_eq j, Complex.norm_real, Real.norm_eq_abs]
    exact hq_le j
  have hmem := (one_div_mem_unitSigmaSet_iff_exists_isBounded_oneStepSeq hbdd_img hr_norm).mpr
    ⟨fun j ↦ (p j : ℂ), fun j ↦ ⟨p j, hp_mem j, rfl⟩, by simp [hp0], hq_bdd⟩
  have hinv_eq : (1 / (r : ℂ)) = (x : ℂ) := by
    dsimp only [r]
    rw [Complex.ofReal_inv, one_div, inv_inv]
  rwa [hinv_eq] at hmem

/-- Real interval containment in `sigmaSet`: if `S : Set ℝ` is normalized with
`-maxAbsCoeff S ∈ S`, `maxAbsCoeff S ∈ S`, and `totalGap S ≤ 2`, then
`[(maxAbsCoeff S + 1)⁻¹, 1)` embeds into `sigmaSet (Complex.ofReal '' S)`. -/
theorem real_Ico_subset_sigmaSet_of_totalGap_le_two {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hneg : -maxAbsCoeff S ∈ S) (hpos : maxAbsCoeff S ∈ S)
    (hgap : totalGap S ≤ 2) :
    Complex.ofReal '' Set.Ico (maxAbsCoeff S + 1)⁻¹ 1 ⊆ sigmaSet (Complex.ofReal '' S) :=
  (real_Ico_subset_unitSigmaSet_of_totalGap_le_two hS hneg hpos hgap).trans
    (unitSigmaSet_subset_sigmaSet _)

/-- Real interval containment in `unitSigmaSet` for symmetric normalized integer sets missing no
two consecutive integers below `maxAbsCoeff S`. -/
theorem real_Ico_subset_unitSigmaSet_of_int_step {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (hstep : ∀ k : ℤ, |(k : ℝ)| < maxAbsCoeff S → (k : ℝ) ∈ S ∨ ((k + 1 : ℤ) : ℝ) ∈ S) :
    Complex.ofReal '' Set.Ico (maxAbsCoeff S + 1)⁻¹ 1 ⊆ unitSigmaSet (Complex.ofReal '' S) :=
  real_Ico_subset_unitSigmaSet_of_totalGap_le_two hS
    (neg_maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym)
    (maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym)
    (totalGap_le_two_of_forall_mem_or_add_one_mem hS hsym hInt hstep)

/-- Real interval containment in `sigmaSet` for symmetric normalized integer sets missing no two
consecutive integers below `maxAbsCoeff S`. -/
theorem real_Ico_subset_sigmaSet_of_int_step {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hInt : IsIntCoeffSet S)
    (hstep : ∀ k : ℤ, |(k : ℝ)| < maxAbsCoeff S → (k : ℝ) ∈ S ∨ ((k + 1 : ℤ) : ℝ) ∈ S) :
    Complex.ofReal '' Set.Ico (maxAbsCoeff S + 1)⁻¹ 1 ⊆ sigmaSet (Complex.ofReal '' S) :=
  (real_Ico_subset_unitSigmaSet_of_int_step hS hsym hInt hstep).trans
    (unitSigmaSet_subset_sigmaSet _)

end RealInterval

section TwoStepRecursion

/-- The 2-step recursion sequence defined by `q₀ = p₀`, `q₁ = p₁ + a * p₀`, and
`q_{j+2} = p_{j+2} + a * q_{j+1} - b * q_j`. -/
def twoStepSeq {R : Type*} [Ring R] (p : ℕ → R) (a b : R) : ℕ → R
  | 0 => p 0
  | 1 => p 1 + a * p 0
  | j + 2 => p (j + 2) + a * twoStepSeq p a b (j + 1) - b * twoStepSeq p a b j

@[simp, grind =]
theorem twoStepSeq_zero {R : Type*} [Ring R] (p : ℕ → R) (a b : R) :
    twoStepSeq p a b 0 = p 0 :=
  rfl

@[simp, grind =]
theorem twoStepSeq_one {R : Type*} [Ring R] (p : ℕ → R) (a b : R) :
    twoStepSeq p a b 1 = p 1 + a * p 0 :=
  rfl

@[simp, grind =]
theorem twoStepSeq_succ_succ {R : Type*} [Ring R] (p : ℕ → R) (a b : R) (j : ℕ) :
    twoStepSeq p a b (j + 2) =
      p (j + 2) + a * twoStepSeq p a b (j + 1) - b * twoStepSeq p a b j :=
  rfl

/-- Ring homomorphisms commute with `twoStepSeq`. -/
theorem twoStepSeq_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (p : ℕ → R) (a b : R) (j : ℕ) :
    twoStepSeq (fun k ↦ f (p k)) (f a) (f b) j = f (twoStepSeq p a b j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      match j with
      | 0 => simp
      | 1 => simp
      | k + 2 =>
          rw [twoStepSeq_succ_succ, twoStepSeq_succ_succ, ih (k + 1) (by omega),
            ih k (by omega), map_sub, map_add, map_mul, map_mul]

/-- Left multiplication by a constant commutes with `twoStepSeq`. -/
theorem twoStepSeq_const_mul {R : Type*} [CommRing R] (c : R) (p : ℕ → R) (a b : R) (j : ℕ) :
    twoStepSeq (fun k ↦ c * p k) a b j = c * twoStepSeq p a b j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      match j with
      | 0 => simp
      | 1 =>
          simp only [twoStepSeq_one]
          ring
      | k + 2 =>
          rw [twoStepSeq_succ_succ, twoStepSeq_succ_succ, ih (k + 1) (by omega),
            ih k (by omega)]
          ring

/-- Negating the coefficient sequence negates `twoStepSeq`. -/
theorem twoStepSeq_neg {R : Type*} [Ring R] (p : ℕ → R) (a b : R) (j : ℕ) :
    twoStepSeq (fun k ↦ -p k) a b j = -twoStepSeq p a b j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      match j with
      | 0 => simp
      | 1 =>
          simp only [twoStepSeq_one, mul_neg]
          abel
      | k + 2 =>
          rw [twoStepSeq_succ_succ, twoStepSeq_succ_succ, ih (k + 1) (by omega),
            ih k (by omega)]
          simp only [mul_neg]
          abel

/-- Exact algebraic factorization of `twoStepSeq p (r₁ + r₂) (r₁ * r₂)` as two iterated
applications of `oneStepSeq`. -/
theorem oneStepSeq_oneStepSeq_eq_twoStepSeq {R : Type*} [CommRing R]
    (p : ℕ → R) (r₁ r₂ : R) (j : ℕ) :
    oneStepSeq (oneStepSeq p r₁) r₂ j = twoStepSeq p (r₁ + r₂) (r₁ * r₂) j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      match j with
      | 0 => simp
      | 1 =>
          simp only [oneStepSeq_succ, oneStepSeq_zero, twoStepSeq_one]
          ring
      | k + 2 =>
          have h1 : oneStepSeq (oneStepSeq p r₁) r₂ (k + 1) =
              twoStepSeq p (r₁ + r₂) (r₁ * r₂) (k + 1) := ih (k + 1) (by omega)
          have h0 : oneStepSeq (oneStepSeq p r₁) r₂ k =
              twoStepSeq p (r₁ + r₂) (r₁ * r₂) k := ih k (by omega)
          have hstep : oneStepSeq p r₁ (k + 1) =
              oneStepSeq (oneStepSeq p r₁) r₂ (k + 1) - r₂ * oneStepSeq (oneStepSeq p r₁) r₂ k :=
            eq_sub_mul_oneStepSeq (oneStepSeq p r₁) r₂ k
          rw [oneStepSeq_succ, oneStepSeq_succ (p := p), hstep, h1, h0, twoStepSeq_succ_succ]
          ring

private lemma inv_add_conj_inv_eq (lam : ℂ) :
    lam⁻¹ + (starRingEnd ℂ lam)⁻¹ = ((2 * (lam⁻¹).re : ℝ) : ℂ) := by
  rw [← map_inv₀ (starRingEnd ℂ), Complex.add_conj]

private lemma inv_mul_conj_inv_eq (lam : ℂ) :
    lam⁻¹ * (starRingEnd ℂ lam)⁻¹ = ((‖lam‖⁻¹ ^ 2 : ℝ) : ℂ) := by
  rw [← map_inv₀ (starRingEnd ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv]

private lemma twoStepSeq_ofReal_eq_oneStepSeq_oneStepSeq (p : ℕ → ℝ) (lam : ℂ) (j : ℕ) :
    ((twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j : ℝ) : ℂ) =
      oneStepSeq (oneStepSeq (fun k ↦ (p k : ℂ)) lam⁻¹) (starRingEnd ℂ lam)⁻¹ j := by
  have hmap : ((twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j : ℝ) : ℂ) =
      twoStepSeq (fun k ↦ (p k : ℂ)) ((2 * (lam⁻¹).re : ℝ) : ℂ)
        ((‖lam‖⁻¹ ^ 2 : ℝ) : ℂ) j :=
    (twoStepSeq_map Complex.ofRealHom p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j).symm
  rw [hmap, ← inv_add_conj_inv_eq lam, ← inv_mul_conj_inv_eq lam]
  exact (oneStepSeq_oneStepSeq_eq_twoStepSeq (fun k ↦ (p k : ℂ)) lam⁻¹
    (starRingEnd ℂ lam)⁻¹ j).symm

private lemma polar_inv_re (r θ : ℝ) :
    (((1 / (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹).re) = r * Real.cos θ := by
  have hinv : (1 / (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      (r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_inv, one_div, inv_inv, ← Complex.exp_neg]
    congr 2
    push_cast
    ring
  rw [hinv, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma polar_norm_inv_sq (r θ : ℝ) :
    ‖1 / (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹ ^ 2 = r ^ 2 := by
  rw [norm_mul, one_div, norm_inv, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    inv_inv, Real.norm_eq_abs, sq_abs]

private lemma isBounded_image_ofReal {S : Set ℝ} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (Complex.ofReal '' S) := by
  obtain ⟨M, hM⟩ := hS.exists_norm_le
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨M, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_closedBall_zero_iff, Complex.norm_real]
  exact hM s hs

private lemma norm_oneStepSeq_conj_le_of_tsum_eq_zero {p : ℕ → ℝ} {M : ℝ}
    (hM : ∀ k, |p k| ≤ M) {lam : ℂ} (hlam1 : ‖lam‖ < 1) (him : lam.im ≠ 0)
    (hroot : ∑' k, (p k : ℂ) * lam ^ k = 0) :
    (∀ k, ‖oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹ k‖ ≤ M / (‖lam‖⁻¹ - 1)) ∧
      ∑' k, oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹ k * (1 / (starRingEnd ℂ lam)⁻¹) ^ k = 0 ∧
      ∀ j, ‖oneStepSeq (oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹) (starRingEnd ℂ lam)⁻¹ j‖ ≤
        M / (‖lam‖⁻¹ - 1) ^ 2 := by
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply him
    simp [h0]
  have hr1 : 1 < ‖lam⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hlam0)).mpr hlam1
  have hr2 : 1 < ‖(starRingEnd ℂ lam)⁻¹‖ := by
    simpa only [norm_inv, Complex.norm_conj] using hr1
  have hM_c : ∀ k, ‖(p k : ℂ)‖ ≤ M := fun k ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM k
  have hroot1 : ∑' k, (p k : ℂ) * (1 / lam⁻¹) ^ k = 0 := by
    simpa only [one_div, inv_inv] using hroot
  have hq1_le : ∀ k, ‖oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹ k‖ ≤ M / (‖lam‖⁻¹ - 1) := by
    intro k
    simpa only [norm_inv] using norm_oneStepSeq_le_div_of_tsum_inv_eq_zero hM_c hr1 hroot1 k
  have hq1_bdd : Bornology.IsBounded (Set.range (oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹)) :=
    isBounded_range_of_norm_le hq1_le
  have hconj_root : ∑' k, (p k : ℂ) * (starRingEnd ℂ lam) ^ k = 0 := by
    rw [tsum_ofReal_mul_conj p lam, hroot, map_zero]
  have hident := one_sub_mul_tsum_oneStepSeq_eq hq1_bdd (z := starRingEnd ℂ lam)
    (by simpa only [Complex.norm_conj] using hlam1)
  rw [hconj_root] at hident
  have hfac : 1 - lam⁻¹ * starRingEnd ℂ lam ≠ 0 := by
    intro h0
    have hmul : lam⁻¹ * starRingEnd ℂ lam = 1 := (sub_eq_zero.mp h0).symm
    have hconj_eq : starRingEnd ℂ lam = lam := by
      calc
        starRingEnd ℂ lam = lam * (lam⁻¹ * starRingEnd ℂ lam) := by
          rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul]
        _ = lam := by rw [hmul, mul_one]
    exact him (Complex.conj_eq_iff_im.mp hconj_eq)
  have hq1_root : ∑' k, oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹ k *
      (1 / (starRingEnd ℂ lam)⁻¹) ^ k = 0 := by
    have htsum0 : ∑' k, oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹ k * (starRingEnd ℂ lam) ^ k = 0 :=
      (mul_eq_zero.mp hident).resolve_left hfac
    simpa only [one_div, inv_inv] using htsum0
  have hq2_le : ∀ j, ‖oneStepSeq (oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹)
      (starRingEnd ℂ lam)⁻¹ j‖ ≤ M / (‖lam‖⁻¹ - 1) ^ 2 := by
    intro j
    have hbound := norm_oneStepSeq_le_div_of_tsum_inv_eq_zero hq1_le hr2 hq1_root j
    have hnorm2 : ‖(starRingEnd ℂ lam)⁻¹‖ = ‖lam‖⁻¹ := by
      rw [norm_inv, Complex.norm_conj]
    rw [hnorm2, div_div, ← sq] at hbound
    exact hbound
  exact ⟨hq1_le, hq1_root, hq2_le⟩

/-- Boundedness of the 2-step sequence for `lam ∈ ball 0 1` with `lam.im ≠ 0` characterizes
vanishing of the real-coefficient power series at `lam`. -/
theorem tsum_ofReal_eq_zero_iff_isBounded_twoStepSeq {p : ℕ → ℝ}
    (hp : Bornology.IsBounded (Set.range p)) {lam : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) 1)
    (him : lam.im ≠ 0) :
    (∑' j, (p j : ℂ) * lam ^ j = 0) ↔
      Bornology.IsBounded (Set.range (twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2))) := by
  have hlam1 : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply him
    simp [h0]
  constructor
  · intro hroot
    obtain ⟨M, _, hM⟩ := exists_nonneg_bound_of_isBounded_range hp
    have hM_abs : ∀ k, |p k| ≤ M := fun k ↦ by
      simpa only [Real.norm_eq_abs] using hM k
    have hq2_le := (norm_oneStepSeq_conj_le_of_tsum_eq_zero hM_abs hlam1 him hroot).2.2
    refine isBounded_range_of_norm_le (C := M / (‖lam‖⁻¹ - 1) ^ 2) fun j ↦ ?_
    have heq := twoStepSeq_ofReal_eq_oneStepSeq_oneStepSeq p lam j
    rw [Real.norm_eq_abs, ← Real.norm_eq_abs (twoStepSeq p _ _ j), ← Complex.norm_real, heq]
    exact hq2_le j
  · intro hq2_bdd
    obtain ⟨C, _, hC⟩ := exists_nonneg_bound_of_isBounded_range hq2_bdd
    have hq2_c_bdd : Bornology.IsBounded (Set.range (oneStepSeq
        (oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹) (starRingEnd ℂ lam)⁻¹)) := by
      refine isBounded_range_of_norm_le (C := C) fun j ↦ ?_
      rw [← twoStepSeq_ofReal_eq_oneStepSeq_oneStepSeq p lam j, Complex.norm_real]
      exact hC j
    have hq1_bdd := isBounded_range_of_isBounded_oneStepSeq hq2_c_bdd
    have hp_c_bdd : Bornology.IsBounded (Set.range (fun m : ℕ ↦ (p m : ℂ))) :=
      isBounded_range_of_isBounded_oneStepSeq hq1_bdd
    have hr1 : 1 < ‖lam⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hlam0)).mpr hlam1
    have hroot1 := (tsum_inv_eq_zero_iff_isBounded_oneStepSeq hp_c_bdd hr1).mpr hq1_bdd
    simpa only [one_div, inv_inv] using hroot1

/-- **2-step recursion criterion** for `sigmaSet` on a real alphabet `S` in polar form
`lam = (1 / r) * exp (i * θ) ∈ ball 0 1 \ ℝ`. -/
theorem polar_mem_sigmaSet_ofReal_iff_exists_isBounded_twoStepSeq {S : Set ℝ}
    (hS : Bornology.IsBounded S) {r θ : ℝ} (hr : 1 < |r|)
    (him : ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).im ≠ 0) :
    (1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) ∈ sigmaSet (Complex.ofReal '' S) ↔
      ∃ p : ℕ → ℝ, (∀ j, p j ∈ S) ∧ p 0 ≠ 0 ∧
        Bornology.IsBounded (Set.range (twoStepSeq p (2 * r * Real.cos θ) (r ^ 2))) := by
  let lam : ℂ := (1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)
  have hr0 : r ≠ 0 := abs_pos.mp (by linarith)
  have hnorm_lam : ‖lam‖ = |r|⁻¹ := by
    dsimp only [lam]
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs]
  have hlam1 : ‖lam‖ < 1 := by
    rw [hnorm_lam]
    exact inv_lt_one_of_one_lt₀ hr
  rw [mem_sigmaSet_iff_of_isBounded (isBounded_image_ofReal hS)]
  have hre : 2 * (lam⁻¹).re = 2 * r * Real.cos θ := by
    dsimp only [lam]
    rw [polar_inv_re r θ]
    ring
  have hsq : ‖lam‖⁻¹ ^ 2 = r ^ 2 := by
    dsimp only [lam]
    exact polar_norm_inv_sq r θ
  constructor
  · rintro ⟨_, pC, hpC, hpC0, hroot⟩
    choose p hpS hp_eq using hpC
    have hpC_eq : pC = fun j ↦ (p j : ℂ) := funext fun j ↦ (hp_eq j).symm
    subst hpC_eq
    have hp0 : p 0 ≠ 0 := fun h0 ↦ hpC0 (by simp [h0])
    have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hpS)
    have hq_bdd := (tsum_ofReal_eq_zero_iff_isBounded_twoStepSeq hp_bdd
      (mem_ball_zero_iff.mpr hlam1) him).mp hroot
    rw [hre, hsq] at hq_bdd
    exact ⟨p, hpS, hp0, hq_bdd⟩
  · rintro ⟨p, hpS, hp0, hq_bdd⟩
    have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hpS)
    rw [← hre, ← hsq] at hq_bdd
    have hroot := (tsum_ofReal_eq_zero_iff_isBounded_twoStepSeq hp_bdd
      (mem_ball_zero_iff.mpr hlam1) him).mpr hq_bdd
    exact ⟨hlam1, fun j ↦ (p j : ℂ), fun j ↦ ⟨p j, hpS j, rfl⟩,
      Complex.ofReal_ne_zero.mpr hp0, hroot⟩

/-- **2-step recursion criterion** for `unitSigmaSet` on a real alphabet `S` in polar form
`lam = (1 / r) * exp (i * θ) ∈ ball 0 1 \ ℝ`. -/
theorem polar_mem_unitSigmaSet_ofReal_iff_exists_isBounded_twoStepSeq {S : Set ℝ}
    (hS : Bornology.IsBounded S) {r θ : ℝ} (hr : 1 < |r|)
    (him : ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).im ≠ 0) :
    (1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) ∈ unitSigmaSet (Complex.ofReal '' S) ↔
      ∃ p : ℕ → ℝ, (∀ j, p j ∈ S) ∧ p 0 = 1 ∧
        Bornology.IsBounded (Set.range (twoStepSeq p (2 * r * Real.cos θ) (r ^ 2))) := by
  let lam : ℂ := (1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm_lam : ‖lam‖ = |r|⁻¹ := by
    dsimp only [lam]
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs]
  have hlam1 : ‖lam‖ < 1 := by
    rw [hnorm_lam]
    exact inv_lt_one_of_one_lt₀ hr
  rw [mem_unitSigmaSet_iff_of_isBounded (isBounded_image_ofReal hS)]
  have hre : 2 * (lam⁻¹).re = 2 * r * Real.cos θ := by
    dsimp only [lam]
    rw [polar_inv_re r θ]
    ring
  have hsq : ‖lam‖⁻¹ ^ 2 = r ^ 2 := by
    dsimp only [lam]
    exact polar_norm_inv_sq r θ
  constructor
  · rintro ⟨_, pC, hpC, hpC0, hroot⟩
    choose p hpS hp_eq using hpC
    have hpC_eq : pC = fun j ↦ (p j : ℂ) := funext fun j ↦ (hp_eq j).symm
    subst hpC_eq
    have hp0 : p 0 = 1 := Complex.ofReal_injective (by simpa using hpC0)
    have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hpS)
    have hq_bdd := (tsum_ofReal_eq_zero_iff_isBounded_twoStepSeq hp_bdd
      (mem_ball_zero_iff.mpr hlam1) him).mp hroot
    rw [hre, hsq] at hq_bdd
    exact ⟨p, hpS, hp0, hq_bdd⟩
  · rintro ⟨p, hpS, hp0, hq_bdd⟩
    have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hpS)
    rw [← hre, ← hsq] at hq_bdd
    have hroot := (tsum_ofReal_eq_zero_iff_isBounded_twoStepSeq hp_bdd
      (mem_ball_zero_iff.mpr hlam1) him).mpr hq_bdd
    exact ⟨hlam1, fun j ↦ (p j : ℂ), fun j ↦ ⟨p j, hpS j, rfl⟩, by simp [hp0], hroot⟩

/-- **2-step recursion criterion** for `sigmaSet` on a real alphabet `S` in coordinate-free form
for `lam ∈ Metric.ball (0 : ℂ) 1` with `lam.im ≠ 0`. -/
theorem mem_sigmaSet_ofReal_iff_exists_isBounded_twoStepSeq {S : Set ℝ}
    (hS : Bornology.IsBounded S) {lam : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) 1)
    (him : lam.im ≠ 0) :
    lam ∈ sigmaSet (Complex.ofReal '' S) ↔
      ∃ p : ℕ → ℝ, (∀ j, p j ∈ S) ∧ p 0 ≠ 0 ∧
        Bornology.IsBounded (Set.range (twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2))) := by
  rw [mem_sigmaSet_iff_of_isBounded (isBounded_image_ofReal hS)]
  constructor
  · rintro ⟨_, pC, hpC, hpC0, hroot⟩
    choose p hpS hp_eq using hpC
    have hpC_eq : pC = fun j ↦ (p j : ℂ) := funext fun j ↦ (hp_eq j).symm
    subst hpC_eq
    have hp0 : p 0 ≠ 0 := fun h0 ↦ hpC0 (by simp [h0])
    have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hpS)
    exact ⟨p, hpS, hp0,
      (tsum_ofReal_eq_zero_iff_isBounded_twoStepSeq hp_bdd hlam him).mp hroot⟩
  · rintro ⟨p, hpS, hp0, hq_bdd⟩
    have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hpS)
    exact ⟨mem_ball_zero_iff.mp hlam, fun j ↦ (p j : ℂ), fun j ↦ ⟨p j, hpS j, rfl⟩,
      Complex.ofReal_ne_zero.mpr hp0,
      (tsum_ofReal_eq_zero_iff_isBounded_twoStepSeq hp_bdd hlam him).mpr hq_bdd⟩

/-- **2-step recursion criterion** for `unitSigmaSet` on a real alphabet `S` in coordinate-free
form for `lam ∈ Metric.ball (0 : ℂ) 1` with `lam.im ≠ 0`. -/
theorem mem_unitSigmaSet_ofReal_iff_exists_isBounded_twoStepSeq {S : Set ℝ}
    (hS : Bornology.IsBounded S) {lam : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) 1)
    (him : lam.im ≠ 0) :
    lam ∈ unitSigmaSet (Complex.ofReal '' S) ↔
      ∃ p : ℕ → ℝ, (∀ j, p j ∈ S) ∧ p 0 = 1 ∧
        Bornology.IsBounded (Set.range (twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2))) := by
  rw [mem_unitSigmaSet_iff_of_isBounded (isBounded_image_ofReal hS)]
  constructor
  · rintro ⟨_, pC, hpC, hpC0, hroot⟩
    choose p hpS hp_eq using hpC
    have hpC_eq : pC = fun j ↦ (p j : ℂ) := funext fun j ↦ (hp_eq j).symm
    subst hpC_eq
    have hp0 : p 0 = 1 := Complex.ofReal_injective (by simpa using hpC0)
    have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hpS)
    exact ⟨p, hpS, hp0,
      (tsum_ofReal_eq_zero_iff_isBounded_twoStepSeq hp_bdd hlam him).mp hroot⟩
  · rintro ⟨p, hpS, hp0, hq_bdd⟩
    have hp_bdd : Bornology.IsBounded (Set.range p) :=
      hS.subset (Set.range_subset_iff.mpr hpS)
    exact ⟨mem_ball_zero_iff.mp hlam, fun j ↦ (p j : ℂ), fun j ↦ ⟨p j, hpS j, rfl⟩,
      by simp [hp0],
      (tsum_ofReal_eq_zero_iff_isBounded_twoStepSeq hp_bdd hlam him).mpr hq_bdd⟩

end TwoStepRecursion

section TwoStepThreshold

/-- The 2-step escape threshold `E₂(S, λ) = maxAbsCoeff S / (‖λ‖⁻¹ - 1) ^ 2`. -/
noncomputable def twoStepThreshold (S : Set ℝ) (lam : ℂ) : ℝ :=
  maxAbsCoeff S / (‖lam‖⁻¹ - 1) ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».twoStepThreshold`. -/
theorem twoStepThreshold_def (S : Set ℝ) (lam : ℂ) :
    twoStepThreshold S lam = maxAbsCoeff S / (‖lam‖⁻¹ - 1) ^ 2 :=
  rfl

/-- Nonnegativity of `twoStepThreshold S lam`. -/
theorem twoStepThreshold_nonneg (S : Set ℝ) (lam : ℂ) : 0 ≤ twoStepThreshold S lam := by
  rw [twoStepThreshold_def]
  exact div_nonneg (maxAbsCoeff_nonneg S) (sq_nonneg _)

/-- Necessary 2-step bound: if `S : Set ℝ` is bounded, `∀ k, p k ∈ S`,
`lam ∈ Metric.ball (0 : ℂ) 1` with `lam.im ≠ 0`, and `∑' k, (p k : ℂ) * lam ^ k = 0`, then
`|twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j| ≤ twoStepThreshold S lam` for all `j`. -/
theorem abs_twoStepSeq_le_twoStepThreshold_of_tsum_eq_zero {S : Set ℝ}
    (hS : Bornology.IsBounded S) {p : ℕ → ℝ} (hp : ∀ k, p k ∈ S) {lam : ℂ}
    (hlam : lam ∈ Metric.ball (0 : ℂ) 1) (him : lam.im ≠ 0)
    (hroot : ∑' k, (p k : ℂ) * lam ^ k = 0) (j : ℕ) :
    |twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j| ≤ twoStepThreshold S lam := by
  have hM : ∀ k, |p k| ≤ maxAbsCoeff S := fun k ↦ by
    simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff hS (hp k)
  have hq2 := (norm_oneStepSeq_conj_le_of_tsum_eq_zero hM (mem_ball_zero_iff.mp hlam) him
    hroot).2.2 j
  rw [twoStepThreshold_def, ← Real.norm_eq_abs, ← Complex.norm_real,
    twoStepSeq_ofReal_eq_oneStepSeq_oneStepSeq]
  exact hq2

/-- **2-step escape obstruction**: if `S : Set ℝ` is bounded, `p : ℕ → ℝ` takes values in `S`,
`lam ∈ Metric.ball (0 : ℂ) 1` with `lam.im ≠ 0`, and
`twoStepThreshold S lam < |twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j|` for some `j`, then
`∑' k, (p k : ℂ) * lam ^ k ≠ 0`. -/
theorem tsum_ofReal_ne_zero_of_twoStepThreshold_lt {S : Set ℝ} (hS : Bornology.IsBounded S)
    {p : ℕ → ℝ} (hp : ∀ k, p k ∈ S) {lam : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) 1)
    (him : lam.im ≠ 0) {j : ℕ}
    (hj : twoStepThreshold S lam < |twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j|) :
    ∑' k, (p k : ℂ) * lam ^ k ≠ 0 := by
  intro hroot
  have hle := abs_twoStepSeq_le_twoStepThreshold_of_tsum_eq_zero hS hp hlam him hroot j
  linarith

/-- Boundary-equality forcing for the 2-step recursion: if `S : Set ℝ` is bounded, `∀ k, p k ∈ S`,
`lam ∈ Metric.ball (0 : ℂ) 1` with `lam.im ≠ 0`, `∑' k, (p k : ℂ) * lam ^ k = 0`, and
`|twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j| = twoStepThreshold S lam`, then
`|twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) k| = twoStepThreshold S lam` for all `k ≥ j` and
`|p k| = maxAbsCoeff S` for all `k ≥ j + 2`. -/
theorem abs_twoStepSeq_eq_and_abs_coeff_eq_of_eq_twoStepThreshold {S : Set ℝ}
    (hS : Bornology.IsBounded S) {p : ℕ → ℝ} (hp : ∀ k, p k ∈ S) {lam : ℂ}
    (hlam : lam ∈ Metric.ball (0 : ℂ) 1) (him : lam.im ≠ 0)
    (hroot : ∑' k, (p k : ℂ) * lam ^ k = 0) {j : ℕ}
    (hj : |twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j| = twoStepThreshold S lam) :
    (∀ k, j ≤ k →
        |twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) k| = twoStepThreshold S lam) ∧
      (∀ k, j + 2 ≤ k → |p k| = maxAbsCoeff S) := by
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply him
    simp [h0]
  have hlam1 : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
  have hM : ∀ k, |p k| ≤ maxAbsCoeff S := fun k ↦ by
    simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff hS (hp k)
  obtain ⟨hq1_le, hq1_root, _⟩ := norm_oneStepSeq_conj_le_of_tsum_eq_zero hM hlam1 him hroot
  have hr1 : 1 < ‖lam⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hlam0)).mpr hlam1
  have hr2 : 1 < ‖(starRingEnd ℂ lam)⁻¹‖ := by
    simpa only [norm_inv, Complex.norm_conj] using hr1
  have hnorm2 : ‖(starRingEnd ℂ lam)⁻¹‖ = ‖lam‖⁻¹ := by
    rw [norm_inv, Complex.norm_conj]
  have hj2 : ‖oneStepSeq (oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹) (starRingEnd ℂ lam)⁻¹ j‖ =
      (maxAbsCoeff S / (‖lam‖⁻¹ - 1)) / (‖(starRingEnd ℂ lam)⁻¹‖ - 1) := by
    rw [← twoStepSeq_ofReal_eq_oneStepSeq_oneStepSeq, Complex.norm_real, Real.norm_eq_abs,
      hj, twoStepThreshold_def, hnorm2, div_div, ← sq]
  have hforce2 := norm_oneStepSeq_eq_and_norm_coeff_eq_of_eq_div hq1_le hr2 hq1_root hj2
  have hM_c : ∀ k, ‖(p k : ℂ)‖ ≤ maxAbsCoeff S := fun k ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM k
  have hroot1 : ∑' k, (p k : ℂ) * (1 / lam⁻¹) ^ k = 0 := by
    simpa only [one_div, inv_inv] using hroot
  have hq1_eq : ‖oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹ (j + 1)‖ =
      maxAbsCoeff S / (‖lam⁻¹‖ - 1) := by
    simpa only [norm_inv] using (hforce2 (j + 1) (Nat.lt_succ_self j)).2
  have hforce1 := norm_oneStepSeq_eq_and_norm_coeff_eq_of_eq_div hM_c hr1 hroot1 hq1_eq
  constructor
  · intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hj
    · have hk2 := (hforce2 k hlt).1
      rw [← twoStepSeq_ofReal_eq_oneStepSeq_oneStepSeq, Complex.norm_real, Real.norm_eq_abs,
        hnorm2, div_div, ← sq] at hk2
      exact hk2.trans (twoStepThreshold_def S lam).symm
  · intro k hk
    have hlt : j + 1 < k := by omega
    have hk1 := (hforce1 k hlt).2
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hk1

end TwoStepThreshold

section OuterAnnulus

private lemma mem_unitSigmaSet_of_annulus_nonreal_re_nonneg {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hgap : totalGap S ≤ 1)
    {z : ℂ} (him : z.im ≠ 0) (hre : 0 ≤ z.re)
    (hzlo : (Real.sqrt (maxAbsCoeff S))⁻¹ ≤ ‖z‖) (hzhi : ‖z‖ < 1) :
    z ∈ unitSigmaSet (Complex.ofReal '' S) := by
  classical
  let M : ℝ := maxAbsCoeff S
  have hM1 : 1 ≤ M := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith)
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le (inv_pos.mpr hsqrt_pos) hzlo
  have hneg_M : -M ∈ S := neg_maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym
  have hpos_M : M ∈ S := maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym
  let r : ℝ := ‖z‖⁻¹
  have hr_le_sqrt : r ≤ Real.sqrt M := (inv_le_comm₀ hsqrt_pos hnorm_pos).mp hzlo
  have hr_pos : 0 < r := inv_pos.mpr hnorm_pos
  have hr_sq : r ^ 2 ≤ M := by
    have hsq : r ^ 2 ≤ (Real.sqrt M) ^ 2 := sq_le_sq' (by linarith) hr_le_sqrt
    rwa [Real.sq_sqrt (by linarith)] at hsq
  have h2sqrt : 2 * Real.sqrt M ≤ M + 1 := by
    have hsq : 0 ≤ (Real.sqrt M - 1) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (by linarith)] at hsq
    linarith
  let a : ℝ := 2 * (z⁻¹).re
  let b : ℝ := ‖z‖⁻¹ ^ 2
  have ha_nonneg : 0 ≤ a := by
    dsimp only [a]
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact mul_nonneg zero_le_two (div_nonneg hre (sq_nonneg ‖z‖))
  have ha_le : a ≤ M + 1 := by
    dsimp only [a]
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    have hre_le : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
    have hdiv : z.re / ‖z‖ ^ 2 ≤ r := by
      rw [div_le_iff₀ (sq_pos_of_pos hnorm_pos)]
      calc
        z.re ≤ ‖z‖ := hre_le
        _ = ‖z‖⁻¹ * ‖z‖ ^ 2 := by
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
    calc
      2 * (z.re / ‖z‖ ^ 2) ≤ 2 * r := mul_le_mul_of_nonneg_left hdiv zero_le_two
      _ ≤ 2 * Real.sqrt M := mul_le_mul_of_nonneg_left hr_le_sqrt zero_le_two
      _ ≤ M + 1 := h2sqrt
  have hb_nonneg : 0 ≤ b := sq_nonneg _
  have hb_le : b ≤ M := hr_sq
  let step : ℕ → {st : (ℝ × ℝ) × ℝ // st.1.1 ∈ S ∧ 0 ≤ st.1.2 ∧ st.1.2 ≤ 1 ∧
      0 ≤ st.2 ∧ st.2 ≤ 1} :=
    Nat.rec ⟨((1, 1), 0), hS.one_mem, zero_le_one, le_rfl, le_rfl, zero_le_one⟩
      fun _ prev ↦
        let x : ℝ := a * prev.1.1.2 - b * prev.1.2
        have hx_lo : -M ≤ x := by
          dsimp only [x]
          have h1 : 0 ≤ a * prev.1.1.2 := mul_nonneg ha_nonneg prev.2.2.1
          have h2 : b * prev.1.2 ≤ M := by
            calc
              b * prev.1.2 ≤ M * 1 := mul_le_mul hb_le prev.2.2.2.2.2 prev.2.2.2.2.1 (by linarith)
              _ = M := mul_one M
          linarith
        have hx_hi : x ≤ M + 1 := by
          dsimp only [x]
          have h1 : a * prev.1.1.2 ≤ M + 1 := by
            calc
              a * prev.1.1.2 ≤ (M + 1) * 1 :=
                mul_le_mul ha_le prev.2.2.2.1 prev.2.2.1 (by linarith)
              _ = M + 1 := mul_one _
          have h2 : 0 ≤ b * prev.1.2 := mul_nonneg hb_nonneg prev.2.2.2.2.1
          linarith
        let hchoose := exists_mem_add_mem_Icc_zero_one_of_totalGap_le_one hS hneg_M hpos_M hgap
          hx_lo hx_hi
        let s : ℝ := Classical.choose hchoose
        have hs := Classical.choose_spec hchoose
        ⟨((s, s + x), prev.1.1.2), hs.1, hs.2.1, hs.2.2, prev.2.2.1, prev.2.2.2.1⟩
  let p : ℕ → ℝ := fun j ↦ (step j).1.1.1
  let q : ℕ → ℝ := fun j ↦ (step j).1.1.2
  have hprev_eq : ∀ j, (step (j + 1)).1.2 = q j := fun _ ↦ rfl
  have hq_eq : ∀ j, twoStepSeq p a b j = q j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
        match j with
        | 0 => rfl
        | 1 =>
            rw [twoStepSeq_one]
            change p 1 + a * p 0 = p 1 + (a * 1 - b * 0)
            have hp0 : p 0 = 1 := rfl
            rw [hp0]
            ring
        | k + 2 =>
            rw [twoStepSeq_succ_succ, ih (k + 1) (by omega), ih k (by omega)]
            change p (k + 2) + a * q (k + 1) - b * q k =
              p (k + 2) + (a * q (k + 1) - b * (step (k + 1)).1.2)
            rw [hprev_eq k]
            ring
  have hq_bdd : Bornology.IsBounded (Set.range (twoStepSeq p a b)) := by
    refine isBounded_range_of_norm_le (C := 1) fun j ↦ ?_
    rw [hq_eq j, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(step j).2.2.1], (step j).2.2.2.1⟩
  exact (mem_unitSigmaSet_ofReal_iff_exists_isBounded_twoStepSeq hS.finite.isBounded
    (mem_ball_zero_iff.mpr hzhi) him).mpr
    ⟨p, fun j ↦ (step j).2.1, rfl, hq_bdd⟩

/-- **Annulus containment** (`totalGap S ≤ 1` generalization): if `S : Set ℝ` is normalized,
symmetric, and satisfies `totalGap S ≤ 1`, then `unitSigmaSet (Complex.ofReal '' S)` contains
the annulus `{z : ℂ | (Real.sqrt (maxAbsCoeff S))⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1}`. -/
theorem annulus_inv_sqrt_subset_unitSigmaSet_of_totalGap_le_one {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hgap : totalGap S ≤ 1) :
    {z : ℂ | (Real.sqrt (maxAbsCoeff S))⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆
      unitSigmaSet (Complex.ofReal '' S) := by
  intro z ⟨hzlo, hzhi⟩
  let M : ℝ := maxAbsCoeff S
  have hM1 : 1 ≤ M := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hneg_img : -(Complex.ofReal '' S) = Complex.ofReal '' S :=
    isSymmetricCoeffSet_def _ |>.mp (isSymmetricCoeffSet_image_ofReal hsym)
  by_cases him : z.im = 0
  · have hsqrt_le : Real.sqrt M ≤ M := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith)
    have hinv_le : (M + 1)⁻¹ ≤ (Real.sqrt M)⁻¹ :=
      (inv_le_inv₀ (by linarith) hsqrt_pos).mpr (by linarith)
    have hnorm_eq : ‖z‖ = |z.re| := by
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
      conv_lhs => rw [hz_eq, Complex.norm_real, Real.norm_eq_abs]
    have hneg_M : -M ∈ S := neg_maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym
    have hpos_M : M ∈ S := maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym
    have hsub := real_Ico_subset_unitSigmaSet_of_totalGap_le_two hS hneg_M hpos_M
      (by linarith : totalGap S ≤ 2)
    rcases le_or_gt 0 z.re with hre | hre
    · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
      rw [hz_eq]
      refine hsub ⟨z.re, ⟨hinv_le.trans (hzlo.trans_eq ?_), ?_⟩, rfl⟩
      · rw [hnorm_eq, abs_of_nonneg hre]
      · rw [hnorm_eq, abs_of_nonneg hre] at hzhi
        exact hzhi
    · have hnz_eq : -z = ((-z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      have hnz_mem : -z ∈ unitSigmaSet (Complex.ofReal '' S) := by
        rw [hnz_eq]
        refine hsub ⟨-z.re, ⟨hinv_le.trans (hzlo.trans_eq ?_), ?_⟩, rfl⟩
        · rw [hnorm_eq, abs_of_neg hre]
        · rw [hnorm_eq, abs_of_neg hre] at hzhi
          exact hzhi
      exact (neg_mem_unitSigmaSet_iff hneg_img).mp hnz_mem
  · rcases le_or_gt 0 z.re with hre | hre
    · exact mem_unitSigmaSet_of_annulus_nonreal_re_nonneg hS hsym hgap him hre hzlo hzhi
    · have hnz_im : (-z).im ≠ 0 := by simp [him]
      have hnz_re : 0 ≤ (-z).re := by simp [hre.le]
      have hnz_lo : (Real.sqrt M)⁻¹ ≤ ‖-z‖ := by simpa only [norm_neg] using hzlo
      have hnz_hi : ‖-z‖ < 1 := by simpa only [norm_neg] using hzhi
      exact (neg_mem_unitSigmaSet_iff hneg_img).mp
        (mem_unitSigmaSet_of_annulus_nonreal_re_nonneg hS hsym hgap hnz_im hnz_re hnz_lo hnz_hi)

/-- **Annulus containment** (`unitSigmaSet`): if `S : Set ℝ` is normalized, symmetric, and has
`totalGap S = 1`, then `unitSigmaSet (Complex.ofReal '' S)` contains the annulus
`{z : ℂ | (Real.sqrt (maxAbsCoeff S))⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1}`. -/
theorem annulus_inv_sqrt_subset_unitSigmaSet {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hgap : totalGap S = 1) :
    {z : ℂ | (Real.sqrt (maxAbsCoeff S))⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆
      unitSigmaSet (Complex.ofReal '' S) :=
  annulus_inv_sqrt_subset_unitSigmaSet_of_totalGap_le_one hS hsym hgap.le

/-- **Annulus containment** (`sigmaSet`): if `S : Set ℝ` is normalized, symmetric, and has
`totalGap S = 1`, then `sigmaSet (Complex.ofReal '' S)` contains the annulus
`{z : ℂ | (Real.sqrt (maxAbsCoeff S))⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1}`. -/
theorem annulus_inv_sqrt_subset_sigmaSet {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hgap : totalGap S = 1) :
    {z : ℂ | (Real.sqrt (maxAbsCoeff S))⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆
      sigmaSet (Complex.ofReal '' S) :=
  (annulus_inv_sqrt_subset_unitSigmaSet hS hsym hgap).trans (unitSigmaSet_subset_sigmaSet _)

/-- **Inner radius bound.** If `S : Set ℝ` is normalized, symmetric, and has `totalGap S = 1`,
then `innerRadius S ≤ (Real.sqrt (maxAbsCoeff S))⁻¹`. -/
theorem innerRadius_le_inv_sqrt {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hgap : totalGap S = 1) :
    innerRadius S ≤ (Real.sqrt (maxAbsCoeff S))⁻¹ := by
  have hM1 : 1 ≤ maxAbsCoeff S := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hsqrt_pos : 0 < Real.sqrt (maxAbsCoeff S) := Real.sqrt_pos.mpr (by linarith)
  exact innerRadius_le_of_annulus_subset (inv_pos.mpr hsqrt_pos)
    (annulus_inv_sqrt_subset_sigmaSet hS hsym hgap)

/-- **Counterexample showing the normalization hypothesis in the annulus containment theorem
cannot be omitted**: `S = {-10, 0, 10}` is finite, nonempty, symmetric, has `totalGap S = 1`,
and `maxAbsCoeff S = 10`, yet `unitSigmaSet (Complex.ofReal '' S) = ∅` and `(2 / 5 : ℂ)` lies
in `{z : ℂ | (Real.sqrt (maxAbsCoeff S))⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1}` without belonging to
`sigmaSet (Complex.ofReal '' S)`. -/
theorem counterexample_thm39_unnormalized :
    let S : Set ℝ := {-10, 0, 10}
    S.Finite ∧ S.Nonempty ∧ IsSymmetricCoeffSet S ∧ totalGap S = 1 ∧ maxAbsCoeff S = 10 ∧
      ((Real.sqrt (maxAbsCoeff S))⁻¹ ≤ ‖(2 / 5 : ℂ)‖ ∧ ‖(2 / 5 : ℂ)‖ < 1) ∧
      unitSigmaSet (Complex.ofReal '' S) = ∅ ∧
      (2 / 5 : ℂ) ∉ sigmaSet (Complex.ofReal '' S) := by
  let S : Set ℝ := {-10, 0, 10}
  have hfin : S.Finite := ((Set.finite_singleton (10 : ℝ)).insert 0).insert (-10)
  have hne : S.Nonempty := ⟨0, by simp [S]⟩
  have hsym : IsSymmetricCoeffSet S := by
    rw [isSymmetricCoeffSet_iff]
    intro x
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h)
      · right; right; linarith
      · right; left; linarith
      · left; linarith
    · rintro (h | h | h)
      · right; right; linarith
      · right; left; linarith
      · left; linarith
  have hmin : minPosNorm S = 10 := by
    apply le_antisymm
    · simpa only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 10)] using
        minPosNorm_le_norm (by simp [S] : (10 : ℝ) ∈ S) (by norm_num)
    · rw [minPosNorm_def]
      refine le_csInf ⟨‖(10 : ℝ)‖, 10, ⟨by simp [S], by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨s, ⟨hs, hs0⟩, rfl⟩
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · norm_num
      · exact absurd rfl hs0
      · norm_num
  have hmax : maxAbsCoeff S = 10 := by
    apply le_antisymm
    · refine (maxAbsCoeff_le_iff hfin.isBounded (by norm_num)).mpr fun s hs ↦ ?_
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl <;> norm_num
    · simpa only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 10)] using
        norm_le_maxAbsCoeff_of_finite hfin (by simp [S] : (10 : ℝ) ∈ S)
  have h010 : IsConsecutiveIn S 0 10 := by
    rw [isConsecutiveIn_def]
    refine ⟨by simp [S], by simp [S], by norm_num, fun x hxS ⟨h0x, hx10⟩ ↦ ?_⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
    rcases hxS with rfl | rfl | rfl <;> linarith
  have hgap : totalGap S = 1 := by
    apply le_antisymm
    · rw [totalGap_def]
      refine csSup_le ⟨1, 0, 10, h010, by rw [relativeGap_def, hmin]; norm_num⟩ ?_
      rintro g ⟨a, b, hab, rfl⟩
      rw [isConsecutiveIn_def] at hab
      rcases hab with ⟨ha, hb, hab_lt, hno⟩
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rw [relativeGap_def, hmin]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd hab_lt (lt_irrefl _)
      · norm_num
      · exact absurd ⟨by norm_num, by norm_num⟩ (hno 0 (by simp [S]))
      · linarith
      · exact absurd hab_lt (lt_irrefl _)
      · norm_num
      · linarith
      · linarith
      · exact absurd hab_lt (lt_irrefl _)
    · have hrel := relativeGap_le_totalGap_of_isConsecutiveIn hfin h010
      rw [relativeGap_def, hmin] at hrel
      simpa using hrel
  have hann : (Real.sqrt (maxAbsCoeff S))⁻¹ ≤ ‖(2 / 5 : ℂ)‖ ∧ ‖(2 / 5 : ℂ)‖ < 1 := by
    have hnorm : ‖(2 / 5 : ℂ)‖ = 2 / 5 := by norm_num
    rw [hmax, hnorm]
    refine ⟨?_, by norm_num⟩
    have hsqrt : (5 / 2 : ℝ) ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le (by norm_num)
    calc
      (Real.sqrt 10)⁻¹ ≤ (5 / 2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hsqrt
      _ = 2 / 5 := by norm_num
  have hunit : unitSigmaSet (Complex.ofReal '' S) = ∅ := by
    ext z
    simp only [mem_unitSigmaSet, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, p, hp, hp0, _, _⟩
    have h1 : (1 : ℂ) ∈ Complex.ofReal '' S := hp0 ▸ hp 0
    rcases h1 with ⟨s, hs, hs1⟩
    have hs_eq : s = 1 := Complex.ofReal_injective (by simpa using hs1)
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, hs_eq] at hs
    norm_num at hs
  have hnot : (2 / 5 : ℂ) ∉ sigmaSet (Complex.ofReal '' S) := by
    intro hmem
    rcases mem_sigmaSet.mp hmem with ⟨_, p, hp, hp0, hsum, hroot⟩
    have hp_norm : ∀ j, ‖p j‖ ≤ 10 := fun j ↦ by
      rcases hp j with ⟨s, hs, hsj⟩
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rw [← hsj, Complex.norm_real, Real.norm_eq_abs]
      rcases hs with rfl | rfl | rfl <;> norm_num
    have hp0_norm : ‖p 0‖ = 10 := by
      rcases hp 0 with ⟨s, hs, hs0⟩
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rw [← hs0, Complex.norm_real, Real.norm_eq_abs]
      rcases hs with rfl | rfl | rfl
      · norm_num
      · exact absurd (by simpa using hs0.symm) hp0
      · norm_num
    have hsplit : p 0 + ∑' j : ℕ, p (j + 1) * (2 / 5 : ℂ) ^ (j + 1) = 0 := by
      have h := hsum.tsum_eq_zero_add
      simpa only [pow_zero, mul_one] using h.symm.trans hroot
    have hp0_eq : ‖p 0‖ = ‖∑' j : ℕ, p (j + 1) * (2 / 5 : ℂ) ^ (j + 1)‖ := by
      have heq : p 0 = -∑' j : ℕ, p (j + 1) * (2 / 5 : ℂ) ^ (j + 1) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [heq, norm_neg]
    have hgeom : Summable (fun j : ℕ ↦ (10 : ℝ) * (2 / 5 : ℝ) ^ (j + 1)) := by
      have h0 : Summable (fun j : ℕ ↦ ((10 : ℝ) * (2 / 5)) * (2 / 5 : ℝ) ^ j) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine h0.congr fun j ↦ ?_
      rw [pow_succ']
      ring
    have htail_norm : Summable (fun j : ℕ ↦ ‖p (j + 1) * (2 / 5 : ℂ) ^ (j + 1)‖) := by
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
      rw [norm_mul, norm_pow]
      have h25 : ‖(2 / 5 : ℂ)‖ = 2 / 5 := by norm_num
      rw [h25]
      exact mul_le_mul_of_nonneg_right (hp_norm _) (by positivity)
    have hle_tail : ‖∑' j : ℕ, p (j + 1) * (2 / 5 : ℂ) ^ (j + 1)‖ ≤
        ∑' j : ℕ, (10 : ℝ) * (2 / 5 : ℝ) ^ (j + 1) := by
      refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
      refine htail_norm.tsum_le_tsum (fun j ↦ ?_) hgeom
      rw [norm_mul, norm_pow]
      have h25 : ‖(2 / 5 : ℂ)‖ = 2 / 5 := by norm_num
      rw [h25]
      exact mul_le_mul_of_nonneg_right (hp_norm _) (by positivity)
    have htsum_eq : ∑' j : ℕ, (10 : ℝ) * (2 / 5 : ℝ) ^ (j + 1) = 20 / 3 := by
      have hshift : (fun j : ℕ ↦ (10 : ℝ) * (2 / 5 : ℝ) ^ (j + 1)) =
          fun j : ℕ ↦ ((10 : ℝ) * (2 / 5)) * (2 / 5 : ℝ) ^ j := by
        ext j
        rw [pow_succ']
        ring
      rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith
  exact ⟨hfin, hne, hsym, hgap, hmax, hann, hunit, hnot⟩

end OuterAnnulus

end Papers.arxiv_2505_18317
