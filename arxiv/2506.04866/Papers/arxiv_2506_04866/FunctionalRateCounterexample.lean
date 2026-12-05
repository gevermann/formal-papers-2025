module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. V. Pletnev, "On the construction of a
   gradient method of quadratic optimization, optimal from the point of view of minimizing the
   distance to the exact solution", arXiv:2506.04866 (v1), https://arxiv.org/abs/2506.04866.
   Original paper copyright (c) 2025 N. V. Pletnev (© 2025 г. Н.В. Плетнев), licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2506_04866.DiagonalLpModels
public import Papers.arxiv_2506_04866.KrylovOptimality

/-!
# Counterexample to Unconditional Pointwise `o(1 / k)` Functional Decay for `m ≥ 1`

This module constructs an explicit compact injective upper-bidiagonal continuous affine operator
`bidiagRateAffine` on `ℓ²(ℕ, ℝ)` with exact solution `q_star = 0` (`A q_star = 0`) and initial
point `q₀ ∈ ℓ²(ℕ, ℝ)` on which neither `infMomentIter` nor `mMomentIter` (`1 ≤ m`) satisfies the
pointwise functional rate `k * J(q_k) → 0`. By contrast, running-minimum `o(1 / k)` decay,
summability `∑' k, J(q_k) < ∞`, and pointwise `o(1 / k)` decay at `m = 0` hold unconditionally.

## Main declarations

* `shiftLeftLpOp`, `bidiagRateOp`, `bidiagRateAffine`: compact injective upper-bidiagonal
  operator on `ℓ²(ℕ, ℝ)`.
* `exists_compact_injective_not_tendsto_mul_quadMisfit_infMomentIter`: failure of pointwise
  `k * J(infMomentIter A f q₀ k) → 0` for compact injective `A`.
* `exists_compact_injective_not_tendsto_mul_quadMisfit_mMomentIter`: simultaneous failure of
  pointwise `k * J(q_k) → 0` for `infMomentIter` and for `mMomentIter A f m q₀` (`1 ≤ m`).

## Source correspondence

* Section 4, Theorem 4 (`arXiv:2506.04866v1`, `main.tex` lines 460–481): counterexample showing that
  the pointwise rate `J(q_k) = o(1 / k)` does not hold unconditionally for `m ≥ 1` or `m = ∞`,
  complementing the running-minimum, infinitely-often, and monotonicity-conditional theorems in
  `Papers/arxiv_2506_04866/KrylovOptimality.lean`.

## Formalization Notes

* Discrepancy 3 (`main.tex` lines 471, 479): summability `∑' k, J(q_k) < ∞` does not imply
  pointwise `k * J(q_k) → 0` without monotonicity when `m ≥ 1` or `m = ∞`.
-/

public section

namespace Papers.arxiv_2506_04866

open Filter Topology
open scoped InnerProductSpace lp NNReal

section DyadicSequences

/-- Block ceiling sequence `2 ^ (-4 * m)` in the dyadic counterexample. -/
noncomputable def sTop (m : ℕ) : ℝ :=
  ((2 : ℝ) ^ (4 * m))⁻¹

/-- Definitional expansion of `sTop`. -/
theorem sTop_def (m : ℕ) : sTop m = ((2 : ℝ) ^ (4 * m))⁻¹ := by rfl

/-- Block floor sequence `2 ^ (-4 * (m + 1)) + (m + 1) ^ 3 * 2 ^ (-8 * (m + 1))`. -/
noncomputable def sBot (m : ℕ) : ℝ :=
  ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ + (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹

/-- Definitional expansion of `sBot`. -/
theorem sBot_def (m : ℕ) :
    sBot m =
      ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ + (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ :=
  by rfl

/-- Piecewise-linear dyadic tail sequence `S_k` for the counterexample initial vector. -/
noncomputable def rateS (k : ℕ) : ℝ :=
  if k = 0 then 1
  else if k = 1 then 1 / 2
  else
    let m := Nat.log 2 k
    let t := k - 2 ^ m
    let L := 2 ^ m - 1
    sTop m - (t : ℝ) * ((sTop m - sBot m) / (L : ℝ))

/-- Definitional expansion of `rateS`. -/
theorem rateS_def (k : ℕ) :
    rateS k =
      if k = 0 then 1
      else if k = 1 then 1 / 2
      else
        let m := Nat.log 2 k
        let t := k - 2 ^ m
        let L := 2 ^ m - 1
        sTop m - (t : ℝ) * ((sTop m - sBot m) / (L : ℝ)) := by
  rfl

/-- Dyadic normalizing weight sequence `R_k` guaranteeing `q₀ ∈ ℓ²(ℕ, ℝ)` and `R_k → 0`. -/
noncomputable def rateR (k : ℕ) : ℝ :=
  if k = 0 then 1
  else if k = 1 then ((2 : ℝ) ^ 3)⁻¹
  else
    let m := Nat.log 2 k
    if k = 2 ^ m then (m : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹
    else if k = 2 ^ (m + 1) - 1 then ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹
    else ((2 : ℝ) ^ (3 * m))⁻¹

/-- Definitional expansion of `rateR`. -/
theorem rateR_def (k : ℕ) :
    rateR k =
      if k = 0 then 1
      else if k = 1 then ((2 : ℝ) ^ 3)⁻¹
      else
        let m := Nat.log 2 k
        if k = 2 ^ m then (m : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹
        else if k = 2 ^ (m + 1) - 1 then ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹
        else ((2 : ℝ) ^ (3 * m))⁻¹ := by
  rfl

/-- Positive step increment `u_k = S_k - S_{k + 1}` of `rateS`. -/
noncomputable def rateU (k : ℕ) : ℝ := rateS k - rateS (k + 1)

/-- Definitional expansion of `rateU`. -/
theorem rateU_def (k : ℕ) : rateU k = rateS k - rateS (k + 1) := by rfl

private lemma nat_log_two_eq_of_mem {k m : ℕ} (hlo : 2 ^ m ≤ k) (hhi : k < 2 ^ (m + 1)) :
    Nat.log 2 k = m := by
  have hk0 : k ≠ 0 := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 hk0).trans_lt hhi)))
    (Nat.le_log_of_pow_le (by decide) hlo)

private lemma nat_cube_le_two_pow (m : ℕ) : (m + 1) ^ 3 ≤ 2 ^ (2 * m + 2) := by
  induction m with
  | zero => decide
  | succ k ih =>
    rcases k with _ | k
    · decide
    · have h4 : 4 * (k + 2) ^ 3 ≤ 2 ^ (2 * (k + 2) + 2) := by
        rw [show 2 * (k + 2) + 2 = (2 * (k + 1) + 2) + 2 by ring, pow_add,
          show 2 ^ 2 = 4 by rfl]
        linarith
      have hstep : (k + 3) ^ 3 ≤ 4 * (k + 2) ^ 3 := by
        have hdiff : (4 * ((k : ℤ) + 2) ^ 3) - ((k : ℤ) + 3) ^ 3 =
            3 * (k : ℤ) ^ 3 + 15 * (k : ℤ) ^ 2 + 21 * (k : ℤ) + 5 := by ring
        zify
        nlinarith [sq_nonneg (k : ℤ), show (0 : ℤ) ≤ (k : ℤ) ^ 3 by positivity]
      exact hstep.trans h4

private lemma sTop_pos (m : ℕ) : 0 < sTop m := by
  rw [sTop]; positivity

private lemma sBot_pos (m : ℕ) : 0 < sBot m := by
  rw [sBot]; positivity

private lemma sTop_sub_sBot_ge (m : ℕ) :
    (1 / 2 : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹ ≤ sTop m - sBot m := by
  have h1 : (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ ≤
      (2 : ℝ) ^ (2 * m + 2) * ((2 : ℝ) ^ (8 * m + 8))⁻¹ := by
    have hcube : (((m + 1 : ℕ) : ℝ) ^ 3) ≤ (2 : ℝ) ^ (2 * m + 2) := by
      exact_mod_cast nat_cube_le_two_pow m
    rw [show 8 * (m + 1) = 8 * m + 8 by ring]
    exact mul_le_mul_of_nonneg_right hcube (by positivity)
  have h2 : (2 : ℝ) ^ (2 * m + 2) * ((2 : ℝ) ^ (8 * m + 8))⁻¹ =
      ((2 : ℝ) ^ (6 * m + 6))⁻¹ := by
    have hmul : (2 : ℝ) ^ (8 * m + 8) = (2 : ℝ) ^ (2 * m + 2) * (2 : ℝ) ^ (6 * m + 6) := by
      rw [← pow_add, show 2 * m + 2 + (6 * m + 6) = 8 * m + 8 by ring]
    rw [hmul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have h3 : ((2 : ℝ) ^ (6 * m + 6))⁻¹ ≤ ((2 : ℝ) ^ (4 * m + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h4 : ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ + ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ =
      (1 / 8 : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹ := by
    rw [show 4 * (m + 1) = 4 * m + 4 by ring, pow_add, mul_inv]
    ring
  rw [sTop, sBot]
  have ha : ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ = ((2 : ℝ) ^ (4 * m + 4))⁻¹ := by
    rw [show 4 * (m + 1) = 4 * m + 4 by ring]
  have hb : (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ ≤
      ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ :=
    (h1.trans_eq h2).trans (h3.trans_eq ha.symm)
  have hpos : 0 ≤ ((2 : ℝ) ^ (4 * m))⁻¹ := by positivity
  linarith

private lemma sBot_lt_sTop (m : ℕ) : sBot m < sTop m := by
  have hp : 0 < (1 / 2 : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹ := by positivity
  linarith [sTop_sub_sBot_ge m]

private lemma sBot_sub_sTop_succ (m : ℕ) :
    sBot m - sTop (m + 1) = (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ := by
  rw [sBot, sTop]; ring

private lemma rateS_zero : rateS 0 = 1 := by simp [rateS]
private lemma rateS_one : rateS 1 = 1 / 2 := by simp [rateS]

private lemma rateS_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    rateS k =
      sTop (Nat.log 2 k) - ((k - 2 ^ Nat.log 2 k : ℕ) : ℝ) *
        ((sTop (Nat.log 2 k) - sBot (Nat.log 2 k)) / ((2 ^ Nat.log 2 k - 1 : ℕ) : ℝ)) := by
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  simp [rateS, h0, h1]

private lemma rateS_two_pow {m : ℕ} (hm : 1 ≤ m) : rateS (2 ^ m) = sTop m := by
  have hm0 : m ≠ 0 := by omega
  have hk2 : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
  have hlog : Nat.log 2 (2 ^ m) = m := nat_log_two_eq_of_mem le_rfl
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))
  rw [rateS_of_two_le hk2, hlog, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]

private lemma rateS_pow_succ_sub_one {m : ℕ} (hm : 1 ≤ m) :
    rateS (2 ^ (m + 1) - 1) = sBot m := by
  have hm0 : m ≠ 0 := by omega
  have hm_pow : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
  have hk2 : 2 ≤ 2 ^ (m + 1) - 1 := by rw [pow_succ]; omega
  have hlo : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by rw [pow_succ]; omega
  have hhi : 2 ^ (m + 1) - 1 < 2 ^ (m + 1) := by omega
  have hlog : Nat.log 2 (2 ^ (m + 1) - 1) = m := nat_log_two_eq_of_mem hlo hhi
  have hLpos : ((2 ^ m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ m - 1 ≠ 0)
  have hsub : 2 ^ (m + 1) - 1 - 2 ^ m = 2 ^ m - 1 := by rw [pow_succ]; omega
  rw [rateS_of_two_le hk2, hlog, hsub, mul_div_cancel₀ _ hLpos]
  ring

private lemma rateS_of_mem_block {k m : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m ≤ k)
    (hhi : k < 2 ^ (m + 1)) :
    rateS k = sTop m - ((k - 2 ^ m : ℕ) : ℝ) *
      ((sTop m - sBot m) / ((2 ^ m - 1 : ℕ) : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pow : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
  have hk2 : 2 ≤ k := hm_pow.trans hlo
  have hlog : Nat.log 2 k = m := nat_log_two_eq_of_mem hlo hhi
  rw [rateS_of_two_le hk2, hlog]

private lemma rateU_zero : rateU 0 = 1 / 2 := by
  rw [rateU, rateS_zero, rateS_one]; norm_num

private lemma rateU_one : rateU 1 = 7 / 16 := by
  rw [rateU, rateS_one, show (1 + 1 : ℕ) = 2 ^ 1 by norm_num, rateS_two_pow le_rfl, sTop]
  norm_num

private lemma rateU_interior {k m : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m ≤ k)
    (hhi : k < 2 ^ (m + 1) - 1) :
    rateU k = (sTop m - sBot m) / ((2 ^ m - 1 : ℕ) : ℝ) := by
  have hhi1 : k < 2 ^ (m + 1) := lt_of_lt_of_le hhi (Nat.sub_le _ _)
  have hhi2 : k + 1 < 2 ^ (m + 1) := by omega
  have hlo2 : 2 ^ m ≤ k + 1 := by omega
  rw [rateU, rateS_of_mem_block hm hlo hhi1, rateS_of_mem_block hm hlo2 hhi2]
  have hk_sub : k + 1 - 2 ^ m = (k - 2 ^ m) + 1 := by omega
  rw [hk_sub, Nat.cast_add, Nat.cast_one]
  ring

private lemma rateU_boundary {m : ℕ} (hm : 1 ≤ m) :
    rateU (2 ^ (m + 1) - 1) = (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ := by
  have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  rw [rateU, Nat.sub_add_cancel h1, rateS_pow_succ_sub_one hm,
    rateS_two_pow (hm.trans (Nat.le_succ m)), sBot_sub_sTop_succ]

private lemma rateU_interior_ge {k m : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m ≤ k)
    (hhi : k < 2 ^ (m + 1) - 1) :
    ((2 : ℝ) ^ (5 * m + 1))⁻¹ ≤ rateU k := by
  rw [rateU_interior hm hlo hhi]
  have hm0 : m ≠ 0 := by omega
  have hm_pow : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
  have hLpos : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ m - 1)
  have hLle : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    have : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
    exact_mod_cast this
  have hnum := sTop_sub_sBot_ge m
  have hstep : (1 / 2 : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹ / (2 : ℝ) ^ m ≤
      (sTop m - sBot m) / ((2 ^ m - 1 : ℕ) : ℝ) := by
    calc (1 / 2 : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹ / (2 : ℝ) ^ m
        ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹ / ((2 ^ m - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hLpos hLle
      _ ≤ (sTop m - sBot m) / ((2 ^ m - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hLpos.le
  refine hstep.trans_eq' ?_
  rw [show 5 * m + 1 = 4 * m + m + 1 by ring, pow_add, pow_add, pow_one]
  ring

private lemma rateU_interior_le {k m : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m ≤ k)
    (hhi : k < 2 ^ (m + 1) - 1) :
    rateU k ≤ ((2 : ℝ) ^ (5 * m - 1))⁻¹ := by
  rw [rateU_interior hm hlo hhi]
  have hm0 : m ≠ 0 := by omega
  have hm_pow : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
  have hLge : (2 : ℝ) ^ (m - 1) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by
    have hnat : 2 ^ (m - 1) ≤ 2 ^ m - 1 := by
      have h1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      have h2 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      omega
    exact_mod_cast hnat
  have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have hnum_le : sTop m - sBot m ≤ ((2 : ℝ) ^ (4 * m))⁻¹ := by
    have hsbot := sBot_pos m
    rw [sTop]
    linarith
  have hstep : (sTop m - sBot m) / ((2 ^ m - 1 : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ (4 * m))⁻¹ / (2 : ℝ) ^ (m - 1) := by
    calc (sTop m - sBot m) / ((2 ^ m - 1 : ℕ) : ℝ)
        ≤ ((2 : ℝ) ^ (4 * m))⁻¹ / ((2 ^ m - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ ((2 : ℝ) ^ (4 * m))⁻¹ / (2 : ℝ) ^ (m - 1) :=
          div_le_div_of_nonneg_left (by positivity) hL_pos hLge
  refine hstep.trans_eq ?_
  rw [div_eq_mul_inv, ← mul_inv, ← pow_add, show 4 * m + (m - 1) = 5 * m - 1 by omega]

private lemma rateU_pos (k : ℕ) : 0 < rateU k := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    rw [rateU_zero]; norm_num
  · rw [rateU_one]; norm_num
  · have hk0 : k ≠ 0 := by omega
    let m := Nat.log 2 k
    have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) hk2
    have hlo : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hk0
    have hhi : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
    rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hhi) with hlt | heq
    · exact lt_of_lt_of_le (by positivity) (rateU_interior_ge hm hlo hlt)
    · rw [heq, Nat.pred_eq_sub_one, rateU_boundary hm]; positivity

private lemma rateS_pos (k : ℕ) : 0 < rateS k := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    rw [rateS_zero]; norm_num
  · rw [rateS_one]; norm_num
  · have hk0 : k ≠ 0 := by omega
    let m := Nat.log 2 k
    have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) hk2
    have hm0 : m ≠ 0 := by omega
    have hlo : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hk0
    have hhi : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
    rw [rateS_of_mem_block hm hlo hhi]
    have hm_pow : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
    have htle : ((k - 2 ^ m : ℕ) : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k - 2 ^ m ≤ 2 ^ m - 1)
    have hLpos : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ m - 1)
    have hq_nn : 0 ≤ (sTop m - sBot m) / ((2 ^ m - 1 : ℕ) : ℝ) :=
      div_nonneg (sub_nonneg.mpr (sBot_lt_sTop m).le) hLpos.le
    have hmul : ((k - 2 ^ m : ℕ) : ℝ) * ((sTop m - sBot m) / ((2 ^ m - 1 : ℕ) : ℝ)) ≤
        ((2 ^ m - 1 : ℕ) : ℝ) * ((sTop m - sBot m) / ((2 ^ m - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right htle hq_nn
    rw [mul_div_cancel₀ _ hLpos.ne'] at hmul
    linarith [sBot_pos m]

private lemma rateS_strictAnti : StrictAnti rateS :=
  strictAnti_nat_of_succ_lt fun k ↦ sub_pos.mp (rateU_pos k)

private lemma rateS_le_of_mem_block {k m : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m ≤ k) :
    rateS k ≤ sTop m := by
  rw [← rateS_two_pow hm]
  exact rateS_strictAnti.antitone hlo

private lemma tendsto_rateS_zero : Tendsto rateS atTop (𝓝 0) := by
  have hbound : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun k ↦ (rateS_pos k).le) fun k ↦ ?_
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    rw [rateS_zero]; norm_num
  · rw [rateS_one]; norm_num
  · have hk0 : k ≠ 0 := by omega
    let m := Nat.log 2 k
    have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) hk2
    have hlo : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hk0
    have hhi : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
    refine (rateS_le_of_mem_block hm hlo).trans ?_
    rw [sTop, one_div]
    refine inv_anti₀ (by positivity) ?_
    have hk_le : k + 1 ≤ 2 ^ (m + 1) := hhi
    have hpow_le : (2 : ℕ) ^ (m + 1) ≤ 2 ^ (4 * m) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hk_le.trans hpow_le

private lemma sum_range_rateU (N : ℕ) :
    ∑ k ∈ Finset.range N, rateU k = 1 - rateS N := by
  induction N with
  | zero => simp [rateS_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, rateU]
    ring

private lemma summable_rateU : Summable rateU :=
  summable_of_sum_range_le (fun k ↦ (rateU_pos k).le) (c := 1) fun N ↦ by
    rw [sum_range_rateU]; linarith [(rateS_pos N).le]

private lemma tsum_rateU_add (k : ℕ) : ∑' j, rateU (j + k) = rateS k := by
  have hsum : Summable (fun j ↦ rateU (j + k)) := (summable_nat_add_iff k).mpr summable_rateU
  have hpart (N : ℕ) : ∑ j ∈ Finset.range N, rateU (j + k) = rateS k - rateS (N + k) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, rateU]
      ring_nf
  have htend : Tendsto (fun N : ℕ ↦ rateS k - rateS (N + k)) atTop (𝓝 (rateS k)) := by
    have h : Tendsto (fun N : ℕ ↦ rateS k - rateS (N + k)) atTop (𝓝 (rateS k - 0)) :=
      tendsto_const_nhds.sub (tendsto_rateS_zero.comp (tendsto_add_atTop_nat k))
    rwa [sub_zero] at h
  have hpart' : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, rateU (j + k)) atTop (𝓝 (rateS k)) := by
    simpa only [hpart] using htend
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hpart'

private lemma rateR_zero : rateR 0 = 1 := by simp [rateR]
private lemma rateR_one : rateR 1 = ((2 : ℝ) ^ 3)⁻¹ := by simp [rateR]

private lemma rateR_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    rateR k =
      let m := Nat.log 2 k
      if k = 2 ^ m then (m : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹
      else if k = 2 ^ (m + 1) - 1 then ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹
      else ((2 : ℝ) ^ (3 * m))⁻¹ := by
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  simp [rateR, h0, h1]

private lemma rateR_of_mem_block {k m : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m ≤ k)
    (hhi : k < 2 ^ (m + 1)) :
    rateR k = if k = 2 ^ m then (m : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹
      else if k = 2 ^ (m + 1) - 1 then ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹
      else ((2 : ℝ) ^ (3 * m))⁻¹ := by
  have hm0 : m ≠ 0 := by omega
  have hm_pow : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
  have hk2 : 2 ≤ k := hm_pow.trans hlo
  have hlog : Nat.log 2 k = m := nat_log_two_eq_of_mem hlo hhi
  rw [rateR_of_two_le hk2, hlog]

private lemma rateR_two_pow {m : ℕ} (hm : 1 ≤ m) :
    rateR (2 ^ m) = (m : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹ := by
  rw [rateR_of_mem_block hm le_rfl (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))]
  simp

private lemma rateR_pow_succ_sub_one {m : ℕ} (hm : 1 ≤ m) :
    rateR (2 ^ (m + 1) - 1) = ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ := by
  have hm0 : m ≠ 0 := by omega
  have hm_pow : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
  have hlo : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by rw [pow_succ]; omega
  have hhi : 2 ^ (m + 1) - 1 < 2 ^ (m + 1) := by omega
  have hne : 2 ^ (m + 1) - 1 ≠ 2 ^ m := by rw [pow_succ]; omega
  rw [rateR_of_mem_block hm hlo hhi]
  simp [hne]

private lemma rateR_interior {k m : ℕ} (hm : 1 ≤ m) (hgt : 2 ^ m < k)
    (hhi : k < 2 ^ (m + 1) - 1) : rateR k = ((2 : ℝ) ^ (3 * m))⁻¹ := by
  have hlo : 2 ^ m ≤ k := hgt.le
  have hhi' : k < 2 ^ (m + 1) := lt_of_lt_of_le hhi (Nat.sub_le _ _)
  rw [rateR_of_mem_block hm hlo hhi']
  simp [hgt.ne', hhi.ne]

private lemma rateR_pos (k : ℕ) : 0 < rateR k := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    rw [rateR_zero]; norm_num
  · rw [rateR_one]; norm_num
  · have hk0 : k ≠ 0 := by omega
    let m := Nat.log 2 k
    have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) hk2
    have hlo : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hk0
    have hhi : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
    rw [rateR_of_mem_block hm hlo hhi]
    split_ifs
    · exact mul_pos (Nat.cast_pos.mpr hm) (by positivity)
    · positivity
    · positivity

private lemma rateR_le_one (k : ℕ) : rateR k ≤ 1 := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    rw [rateR_zero]
  · rw [rateR_one]; norm_num
  · have hk0 : k ≠ 0 := by omega
    let m := Nat.log 2 k
    have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) hk2
    have hlo : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hk0
    have hhi : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
    rw [rateR_of_mem_block hm hlo hhi]
    have hm_le (j : ℕ) : (j : ℝ) ≤ (2 : ℝ) ^ (4 * j) := by
      have hj : j ≤ 2 ^ (4 * j) := by
        calc j ≤ 2 ^ j := (Nat.lt_two_pow_self).le
          _ ≤ 2 ^ (4 * j) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast hj
    split_ifs
    · rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).mpr (hm_le m)
    · rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hm_le (m + 1))
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

private lemma rateR_le_pow {k m : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m ≤ k) (hhi : k < 2 ^ (m + 1)) :
    rateR k ≤ ((2 : ℝ) ^ (3 * m))⁻¹ := by
  rw [rateR_of_mem_block hm hlo hhi]
  split_ifs
  · have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc (m : ℝ) * ((2 : ℝ) ^ (4 * m))⁻¹
        ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ (4 * m))⁻¹ := mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = ((2 : ℝ) ^ (3 * m))⁻¹ := by
          rw [show 4 * m = m + 3 * m by ring, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (by positivity), one_mul]
  · have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    have hstep : ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ ≤
        ((2 : ℝ) ^ (3 * (m + 1)))⁻¹ := by
      calc ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹
          ≤ (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ :=
            mul_le_mul_of_nonneg_right hm1_le (by positivity)
        _ = ((2 : ℝ) ^ (3 * (m + 1)))⁻¹ := by
            have hmul : (2 : ℝ) ^ (4 * (m + 1)) =
                (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (3 * (m + 1)) := by
              rw [← pow_add, show (m + 1) + 3 * (m + 1) = 4 * (m + 1) by ring]
            rw [hmul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact hstep.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  · exact le_rfl

private lemma rate_q0_sq_two_pow {m : ℕ} (hm : 1 ≤ m) :
    (rateS (2 ^ m) / rateR (2 ^ m)) ^ 2 = ((m : ℝ) ^ 2)⁻¹ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : ((2 : ℝ) ^ (4 * m))⁻¹ ≠ 0 := by positivity
  rw [rateS_two_pow hm, sTop, rateR_two_pow hm]
  field_simp

private lemma rate_q0_sq_pow_succ_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (rateS (2 ^ (m + 1) - 1) / rateR (2 ^ (m + 1) - 1)) ^ 2 ≤ 4 * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  rw [rateS_pow_succ_sub_one hm, rateR_pow_succ_sub_one hm, sBot]
  have h1 : (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ ≤
      ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ := by
    have hcube : (((m + 1 : ℕ) : ℝ) ^ 3) ≤ (2 : ℝ) ^ (4 * (m + 1)) := by
      calc (((m + 1 : ℕ) : ℝ) ^ 3) ≤ (2 : ℝ) ^ (2 * m + 2) := by
            exact_mod_cast nat_cube_le_two_pow m
        _ ≤ (2 : ℝ) ^ (4 * (m + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹
        ≤ (2 : ℝ) ^ (4 * (m + 1)) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_right hcube (by positivity)
      _ = ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ := by
          rw [show 8 * (m + 1) = 4 * (m + 1) + 4 * (m + 1) by ring, pow_add, mul_inv,
            ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hnum : ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ + (((m + 1 : ℕ) : ℝ) ^ 3) *
      ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ ≤ 2 * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ := by linarith
  have hquot : (((2 : ℝ) ^ (4 * (m + 1)))⁻¹ + (((m + 1 : ℕ) : ℝ) ^ 3) *
      ((2 : ℝ) ^ (8 * (m + 1)))⁻¹) / (((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹) ≤
      2 / ((m + 1 : ℕ) : ℝ) := by
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h2pos : (0 : ℝ) < ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ := by positivity
    rw [div_le_div_iff₀ (mul_pos hm1pos h2pos) hm1pos]
    calc (((2 : ℝ) ^ (4 * (m + 1)))⁻¹ +
          (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹) * ((m + 1 : ℕ) : ℝ)
        ≤ (2 * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹) * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hnum hm1pos.le
      _ = 2 * (((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹) := by ring
  have hsq := pow_le_pow_left₀ (div_nonneg (by positivity) (by positivity)) hquot 2
  refine hsq.trans_eq ?_
  rw [div_pow, inv_eq_one_div]
  ring

private lemma rate_q0_sq_interior {k m : ℕ} (hm : 1 ≤ m) (hgt : 2 ^ m < k)
    (hhi : k < 2 ^ (m + 1) - 1) :
    (rateS k / rateR k) ^ 2 ≤ ((2 : ℝ) ^ (2 * m))⁻¹ := by
  have hlo : 2 ^ m ≤ k := hgt.le
  rw [rateR_interior hm hgt hhi]
  have hS : rateS k ≤ ((2 : ℝ) ^ (4 * m))⁻¹ := (rateS_le_of_mem_block hm hlo).trans_eq rfl
  have hq : rateS k / ((2 : ℝ) ^ (3 * m))⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ := by
    rw [div_inv_eq_mul]
    calc rateS k * (2 : ℝ) ^ (3 * m)
        ≤ ((2 : ℝ) ^ (4 * m))⁻¹ * (2 : ℝ) ^ (3 * m) :=
          mul_le_mul_of_nonneg_right hS (by positivity)
      _ = ((2 : ℝ) ^ m)⁻¹ := by
          rw [show 4 * m = 3 * m + m by ring, pow_add, mul_inv, mul_comm ((2 : ℝ) ^ (3 * m))⁻¹,
            mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have hsq := pow_le_pow_left₀ (div_nonneg (rateS_pos k).le (by positivity)) hq 2
  refine hsq.trans_eq ?_
  rw [inv_pow, ← pow_mul, mul_comm m 2]

private lemma sum_block_rate_q0_sq {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (rateS k / rateR k) ^ 2 ≤
      ((m : ℝ) ^ 2)⁻¹ + 4 * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 : ℝ) ^ m)⁻¹ := by
  have hm0 : m ≠ 0 := by omega
  have h2m_lt : 2 ^ m < 2 ^ (m + 1) - 1 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow hm0 2
    rw [pow_succ]; omega
  have hlast : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  have hIco_split : ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (rateS k / rateR k) ^ 2 =
      ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1) - 1), (rateS k / rateR k) ^ 2 +
        ∑ k ∈ Finset.Ico (2 ^ (m + 1) - 1) (2 ^ (m + 1)), (rateS k / rateR k) ^ 2 :=
    (Finset.sum_Ico_consecutive (fun k ↦ (rateS k / rateR k) ^ 2)
      h2m_lt.le (Nat.sub_le _ _)).symm
  have hsplit1 : ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1) - 1), (rateS k / rateR k) ^ 2 =
      (rateS (2 ^ m) / rateR (2 ^ m)) ^ 2 +
        ∑ k ∈ Finset.Ico (2 ^ m + 1) (2 ^ (m + 1) - 1), (rateS k / rateR k) ^ 2 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot h2m_lt]
  have hsplit2 : ∑ k ∈ Finset.Ico (2 ^ (m + 1) - 1) (2 ^ (m + 1)), (rateS k / rateR k) ^ 2 =
      (rateS (2 ^ (m + 1) - 1) / rateR (2 ^ (m + 1) - 1)) ^ 2 := by
    have hset : Finset.Ico (2 ^ (m + 1) - 1) (2 ^ (m + 1)) = {2 ^ (m + 1) - 1} := by
      conv_lhs => rw [← hlast]
      exact Nat.Ico_succ_singleton _
    rw [hset, Finset.sum_singleton]
  have hint_sum : ∑ k ∈ Finset.Ico (2 ^ m + 1) (2 ^ (m + 1) - 1), (rateS k / rateR k) ^ 2 ≤
      ((2 : ℝ) ^ m)⁻¹ := by
    calc ∑ k ∈ Finset.Ico (2 ^ m + 1) (2 ^ (m + 1) - 1), (rateS k / rateR k) ^ 2
        ≤ ∑ _k ∈ Finset.Ico (2 ^ m + 1) (2 ^ (m + 1) - 1), ((2 : ℝ) ^ (2 * m))⁻¹ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨_, hhi⟩ := Finset.mem_Ico.mp hk
          exact rate_q0_sq_interior hm (by omega) hhi
      _ = ((2 ^ (m + 1) - 1 - (2 ^ m + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * m))⁻¹ := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ (2 * m))⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by rw [pow_succ]; omega : 2 ^ (m + 1) - 1 - (2 ^ m + 1) ≤ 2 ^ m)
      _ = ((2 : ℝ) ^ m)⁻¹ := by
          rw [show 2 * m = m + m by ring, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (by positivity), one_mul]
  rw [hIco_split, hsplit1, hsplit2]
  linarith [rate_q0_sq_two_pow hm, hint_sum, rate_q0_sq_pow_succ_sub_one hm]

private lemma sum_range_inv_succ_sq_rate_le (M : ℕ) :
    ∑ m ∈ Finset.range M, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have htele : ∀ N : ℕ, ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
      2 - 2 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => norm_num
    | succ k ihk =>
      rw [Finset.sum_range_succ]
      have hstepk : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          (2 : ℝ) / ((k + 1 : ℕ) : ℝ) - 2 / ((k + 2 : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        rw [div_sub_div _ _ h1.ne' h2.ne', inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos h1)
          (mul_pos h1 h2)]
        push_cast; nlinarith
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      linarith
  exact (htele M).trans (sub_le_self 2 (by positivity))

private lemma sum_range_inv_two_pow_le (M : ℕ) :
    ∑ m ∈ Finset.range M, ((2 : ℝ) ^ (m + 1))⁻¹ ≤ 1 := by
  have hpow : ∀ N : ℕ, ∑ m ∈ Finset.range N, ((2 : ℝ) ^ (m + 1))⁻¹ =
      1 - ((2 : ℝ) ^ N)⁻¹ := by
    intro N
    induction N with
    | zero => norm_num
    | succ k ihk =>
      rw [Finset.sum_range_succ, ihk, pow_succ]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      field_simp
      ring
  rw [hpow M]
  exact sub_le_self 1 (by positivity)

private lemma summable_rate_q0_sq :
    Summable (fun k : ℕ ↦ (rateS k / rateR k) ^ 2) := by
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := 29) fun N ↦ ?_
  have hpow : N ≤ 2 ^ (N + 1) := (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide)
    (Nat.lt_succ_self N))).le
  have hleN : ∑ k ∈ Finset.range N, (rateS k / rateR k) ^ 2 ≤
      ∑ k ∈ Finset.range (2 ^ (N + 1)), (rateS k / rateR k) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hpow) fun _ _ _ ↦ sq_nonneg _
  have hbase : ∑ k ∈ Finset.range 2, (rateS k / rateR k) ^ 2 = 17 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, rateS_zero, rateS_one, rateR_zero, rateR_one]
    norm_num
  have hdecomp : ∑ k ∈ Finset.range (2 ^ (N + 1)), (rateS k / rateR k) ^ 2 =
      ∑ k ∈ Finset.range 2, (rateS k / rateR k) ^ 2 +
        ∑ m ∈ Finset.range N, ∑ k ∈ Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 2)),
          (rateS k / rateR k) ^ 2 := by
    clear hpow hleN hbase
    induction N with
    | zero => simp
    | succ M ih =>
      have hle_pow : 2 ^ (M + 1) ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have hIco := Finset.sum_range_add_sum_Ico (fun k ↦ (rateS k / rateR k) ^ 2) hle_pow
      rw [show 2 ^ (M + 1 + 1) = 2 ^ (M + 2) by ring, ← hIco, ih, add_assoc]
      have hsr : ∑ m ∈ Finset.range (M + 1),
          ∑ k ∈ Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 2)), (rateS k / rateR k) ^ 2 =
          ∑ m ∈ Finset.range M,
            ∑ k ∈ Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 2)), (rateS k / rateR k) ^ 2 +
            ∑ k ∈ Finset.Ico (2 ^ (M + 1)) (2 ^ (M + 2)), (rateS k / rateR k) ^ 2 :=
        Finset.sum_range_succ _ M
      rw [hsr]
  have hblocks : ∑ m ∈ Finset.range N, ∑ k ∈ Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 2)),
      (rateS k / rateR k) ^ 2 ≤ 12 := by
    calc ∑ m ∈ Finset.range N, ∑ k ∈ Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 2)),
          (rateS k / rateR k) ^ 2
        ≤ ∑ m ∈ Finset.range N, ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ +
            4 * (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 : ℝ) ^ (m + 1))⁻¹) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          simpa only [show m + 1 + 1 = m + 2 by ring] using
            sum_block_rate_q0_sq (Nat.le_add_left 1 m)
      _ = (∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) +
          4 * (∑ m ∈ Finset.range N, (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹) +
          (∑ m ∈ Finset.range N, ((2 : ℝ) ^ (m + 1))⁻¹) := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 + 4 * 2 + 1 := by
          have h1 := sum_range_inv_succ_sq_rate_le N
          have h2 : ∑ m ∈ Finset.range N, (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
            have hshift : ∑ m ∈ Finset.range N, (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
                ∑ m ∈ Finset.range (N + 1), (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
              rw [Finset.sum_range_succ']
              exact le_add_of_nonneg_right (by positivity)
            exact hshift.trans (sum_range_inv_succ_sq_rate_le (N + 1))
          have h3 := sum_range_inv_two_pow_le N
          linarith
      _ = 11 := by norm_num
      _ ≤ 12 := by norm_num
  linarith

/-- Diagonal entry `rateC k = rateR k / √(rateU k)` of `bidiagRateOp`. -/
noncomputable def rateC (k : ℕ) : ℝ := rateR k / Real.sqrt (rateU k)

/-- Definitional expansion of `rateC`. -/
theorem rateC_def (k : ℕ) : rateC k = rateR k / Real.sqrt (rateU k) := by rfl

/-- Superdiagonal entry `rateD k = rateR (k + 1) / √(rateU k)` of `bidiagRateOp`. -/
noncomputable def rateD (k : ℕ) : ℝ := rateR (k + 1) / Real.sqrt (rateU k)

/-- Definitional expansion of `rateD`. -/
theorem rateD_def (k : ℕ) : rateD k = rateR (k + 1) / Real.sqrt (rateU k) := by rfl

private lemma rateC_pos (k : ℕ) : 0 < rateC k :=
  div_pos (rateR_pos k) (Real.sqrt_pos.mpr (rateU_pos k))

private lemma rateD_pos (k : ℕ) : 0 < rateD k :=
  div_pos (rateR_pos (k + 1)) (Real.sqrt_pos.mpr (rateU_pos k))

private lemma rateR_block_le {k m : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m ≤ k) (hhi : k < 2 ^ (m + 1)) :
    rateR k ≤ ((2 : ℝ) ^ (3 * m))⁻¹ := rateR_le_pow hm hlo hhi

private lemma tendsto_one_div_sqrt_log :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / Real.sqrt ((Nat.log 2 k : ℝ) + 1)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h1
    exact hsqrt.congr fun n ↦ by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hlog : Tendsto (Nat.log 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨2 ^ b, fun k hk ↦ Nat.le_log_of_pow_le (by decide) hk⟩
  exact hinv.comp hlog

private lemma sqrt_succ_le_sqrt_two_pow {m : ℕ} (hm : 3 ≤ m) :
    Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((2 : ℝ) ^ (m - 1)) := by
  refine Real.sqrt_le_sqrt ?_
  have hnat : m + 1 ≤ 2 ^ (m - 1) := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ r hr ihr =>
      rw [Nat.add_sub_cancel]
      have hr1 : 1 ≤ r := by omega
      have h2r : 4 ≤ 2 ^ (r - 1) := by
        have hle : 2 ^ 2 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact (by decide : 4 ≤ 2 ^ 2).trans hle
      have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
      omega
  exact_mod_cast hnat

private lemma rateC_le_inv_sqrt_log {k : ℕ} (hk : 8 ≤ k) :
    rateC k ≤ 1 / Real.sqrt ((Nat.log 2 k : ℝ) + 1) := by
  let m := Nat.log 2 k
  have hm3 : 3 ≤ m := Nat.le_log_of_pow_le (by decide) hk
  have hm1 : 1 ≤ m := by omega
  have hlo : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hhi : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
  rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hhi) with hlt | heq
  · have hR : rateR k ≤ ((2 : ℝ) ^ (3 * m))⁻¹ := rateR_block_le hm1 hlo hhi
    have hU : ((2 : ℝ) ^ (5 * m + 1))⁻¹ ≤ rateU k := rateU_interior_ge hm1 hlo hlt
    have hle : rateC k ≤ ((2 : ℝ) ^ (3 * m))⁻¹ / Real.sqrt (((2 : ℝ) ^ (5 * m + 1))⁻¹) := by
      rw [rateC_def]
      exact div_le_div₀ (by positivity) hR (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt hU)
    have hsq : (((2 : ℝ) ^ (3 * m))⁻¹ / Real.sqrt (((2 : ℝ) ^ (5 * m + 1))⁻¹)) ^ 2 =
        ((2 : ℝ) ^ (m - 1))⁻¹ := by
      rw [div_pow, inv_pow, Real.sq_sqrt (by positivity), div_inv_eq_mul, ← pow_mul,
        mul_comm (3 * m) 2, show 2 * (3 * m) = (5 * m + 1) + (m - 1) by omega, pow_add, mul_inv,
        mul_comm ((2 : ℝ) ^ (5 * m + 1))⁻¹, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    have h1 : rateC k ≤ 1 / Real.sqrt ((2 : ℝ) ^ (m - 1)) := by
      have hsq_le : rateC k ^ 2 ≤ ((2 : ℝ) ^ (m - 1))⁻¹ :=
        (pow_le_pow_left₀ (rateC_pos k).le hle 2).trans_eq hsq
      have hsr : rateC k ≤ Real.sqrt (((2 : ℝ) ^ (m - 1))⁻¹) := by
        rw [← Real.sqrt_sq (rateC_pos k).le]
        exact Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_inv, ← one_div] at hsr
    exact h1.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (sqrt_succ_le_sqrt_two_pow hm3))
  · have hk_eq : k = 2 ^ (m + 1) - 1 := by omega
    have hlog_eq : Nat.log 2 (2 ^ (m + 1) - 1) = m := hk_eq ▸ rfl
    rw [rateC_def, hk_eq, rateR_pow_succ_sub_one hm1, rateU_boundary hm1, hlog_eq]
    have hsqrt_eq : Real.sqrt ((((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹) =
        Real.sqrt ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ := by
      rw [show (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ =
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹) ^ 2 by
            rw [mul_pow, inv_pow, ← pow_mul, mul_comm (4 * (m + 1)) 2]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring
    rw [hsqrt_eq]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h2_pos : (0 : ℝ) < ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ := by positivity
    have hsimpl : ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ /
        (Real.sqrt ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (4 * (m + 1)))⁻¹) = 1 / Real.sqrt ((m : ℝ) + 1) := by
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [hm1_pos.ne', h2_pos.ne']
    exact hsimpl.le

private lemma rateD_le_inv_sqrt_log {k : ℕ} (hk : 8 ≤ k) :
    rateD k ≤ 1 / Real.sqrt ((Nat.log 2 k : ℝ) + 1) := by
  let m := Nat.log 2 k
  have hm3 : 3 ≤ m := Nat.le_log_of_pow_le (by decide) hk
  have hm1 : 1 ≤ m := by omega
  have hlo : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hhi : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
  rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hhi) with hlt | heq
  · have hlt' : k < 2 ^ (m + 1) - 1 := by simpa [Nat.pred_eq_sub_one] using hlt
    have hlo1 : 2 ^ m ≤ k + 1 := by omega
    have hhi1 : k + 1 < 2 ^ (m + 1) := by omega
    have hR : rateR (k + 1) ≤ ((2 : ℝ) ^ (3 * m))⁻¹ := rateR_block_le hm1 hlo1 hhi1
    have hU : ((2 : ℝ) ^ (5 * m + 1))⁻¹ ≤ rateU k := rateU_interior_ge hm1 hlo hlt'
    have hle : rateD k ≤ ((2 : ℝ) ^ (3 * m))⁻¹ / Real.sqrt (((2 : ℝ) ^ (5 * m + 1))⁻¹) := by
      rw [rateD_def]
      exact div_le_div₀ (by positivity) hR (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt hU)
    have hsq : (((2 : ℝ) ^ (3 * m))⁻¹ / Real.sqrt (((2 : ℝ) ^ (5 * m + 1))⁻¹)) ^ 2 =
        ((2 : ℝ) ^ (m - 1))⁻¹ := by
      rw [div_pow, inv_pow, Real.sq_sqrt (by positivity), div_inv_eq_mul, ← pow_mul,
        mul_comm (3 * m) 2, show 2 * (3 * m) = (5 * m + 1) + (m - 1) by omega, pow_add, mul_inv,
        mul_comm ((2 : ℝ) ^ (5 * m + 1))⁻¹, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    have h1 : rateD k ≤ 1 / Real.sqrt ((2 : ℝ) ^ (m - 1)) := by
      have hsq_le : rateD k ^ 2 ≤ ((2 : ℝ) ^ (m - 1))⁻¹ :=
        (pow_le_pow_left₀ (rateD_pos k).le hle 2).trans_eq hsq
      have hsr : rateD k ≤ Real.sqrt (((2 : ℝ) ^ (m - 1))⁻¹) := by
        rw [← Real.sqrt_sq (rateD_pos k).le]
        exact Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_inv, ← one_div] at hsr
    exact h1.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (sqrt_succ_le_sqrt_two_pow hm3))
  · have hk_eq : k = 2 ^ (m + 1) - 1 := by omega
    have hlog_eq : Nat.log 2 (2 ^ (m + 1) - 1) = m := hk_eq ▸ rfl
    have hk1_eq : k + 1 = 2 ^ (m + 1) := by
      rw [hk_eq, Nat.sub_add_cancel Nat.one_le_two_pow]
    rw [rateD_def, hk1_eq, rateR_two_pow (hm1.trans (Nat.le_succ m)), hk_eq, rateU_boundary hm1,
      hlog_eq]
    have hsqrt_eq : Real.sqrt ((((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹) =
        Real.sqrt ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ := by
      rw [show (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ =
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹) ^ 2 by
            rw [mul_pow, inv_pow, ← pow_mul, mul_comm (4 * (m + 1)) 2]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring
    rw [hsqrt_eq]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h2_pos : (0 : ℝ) < ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ := by positivity
    have hsimpl : ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ /
        (Real.sqrt ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (4 * (m + 1)))⁻¹) = 1 / Real.sqrt ((m : ℝ) + 1) := by
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [hm1_pos.ne', h2_pos.ne']
    exact hsimpl.le

private lemma tendsto_rateC_zero : Tendsto rateC atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_one_div_sqrt_log
    (Eventually.of_forall fun k ↦ (rateC_pos k).le)
    (eventually_atTop.mpr ⟨8, fun _ hk ↦ rateC_le_inv_sqrt_log hk⟩)

private lemma tendsto_rateD_zero : Tendsto rateD atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_one_div_sqrt_log
    (Eventually.of_forall fun k ↦ (rateD_pos k).le)
    (eventually_atTop.mpr ⟨8, fun _ hk ↦ rateD_le_inv_sqrt_log hk⟩)

private lemma bddAbove_abs_of_tendsto_zero {d : ℕ → ℝ} (htend : Tendsto d atTop (𝓝 0)) :
    BddAbove (Set.range fun k ↦ |d k|) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun k ↦ |d k|)), ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rcases le_or_gt N k with hk | hk
  · refine le_trans ?_ (le_max_left _ _)
    simpa [Real.dist_eq] using (hN k hk).le
  · exact (Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_range.mpr (by omega))).trans
      (le_max_right _ _)

/-- Boundedness of the diagonal weights `|rateC k|`. -/
theorem bddAbove_abs_rateC : BddAbove (Set.range fun k ↦ |rateC k|) :=
  bddAbove_abs_of_tendsto_zero tendsto_rateC_zero

/-- Boundedness of the superdiagonal weights `|rateD k|`. -/
theorem bddAbove_abs_rateD : BddAbove (Set.range fun k ↦ |rateD k|) :=
  bddAbove_abs_of_tendsto_zero tendsto_rateD_zero

end DyadicSequences

section BidiagonalOperator

private lemma memℓp_shiftLeft (x : ℓ²(ℕ, ℝ)) : Memℓp (fun n : ℕ ↦ x (n + 1)) 2 := by
  refine memℓp_gen ?_
  have hsum : Summable (fun n : ℕ ↦ ‖x (n + 1)‖ ^ (2 : ℝ)) :=
    (summable_nat_add_iff 1).mpr ((lp.memℓp x).summable (by norm_num))
  simpa using hsum

private noncomputable def shiftLeftLpLinear : ℓ²(ℕ, ℝ) →ₗ[ℝ] ℓ²(ℕ, ℝ) where
  toFun x := ⟨fun n ↦ x (n + 1), memℓp_shiftLeft x⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private lemma norm_shiftLeftLpLinear_le (x : ℓ²(ℕ, ℝ)) :
    ‖shiftLeftLpLinear x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
  have hsum : ∑' n : ℕ, (x n) ^ 2 = (x 0) ^ 2 + ∑' b : ℕ, (x (b + 1)) ^ 2 :=
    (summable_lp_sq x).tsum_eq_zero_add
  have hnn : 0 ≤ (x 0) ^ 2 := sq_nonneg _
  change ∑' n : ℕ, (x (n + 1)) ^ 2 ≤ ∑' n : ℕ, (x n) ^ 2
  rw [hsum]
  exact le_add_of_nonneg_left hnn

/-- Bounded left-shift operator on `ℓ²(ℕ, ℝ)` mapping `(x₀, x₁, x₂, ...)` to
`(x₁, x₂, x₃, ...)`. -/
noncomputable def shiftLeftLpOp : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
  shiftLeftLpLinear.mkContinuous 1 norm_shiftLeftLpLinear_le

theorem shiftLeftLpOp_def (x : ℓ²(ℕ, ℝ)) :
    ⇑(shiftLeftLpOp x) = fun n ↦ x (n + 1) := by rfl

@[simp, grind =]
theorem shiftLeftLpOp_apply (x : ℓ²(ℕ, ℝ)) (n : ℕ) : (shiftLeftLpOp x) n = x (n + 1) := by rfl

@[simp, grind =]
theorem shiftLeftLpOp_single_zero (c : ℝ) : shiftLeftLpOp (lp.single 2 0 c) = 0 := by
  ext n; simp [lp.single_apply]

@[simp, grind =]
theorem shiftLeftLpOp_single_succ (n : ℕ) (c : ℝ) :
    shiftLeftLpOp (lp.single 2 (n + 1) c) = lp.single 2 n c := by
  ext k
  simp only [shiftLeftLpOp_apply, lp.single_apply, Pi.single_apply]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

private lemma lp_single_apply_eq (j n : ℕ) (c : ℝ) :
    (lp.single 2 j c : ℓ²(ℕ, ℝ)) n = if n = j then c else 0 := by
  simp only [lp.single_apply, Pi.single_apply, eq_comm]

/-- Compact upper-bidiagonal operator on `ℓ²(ℕ, ℝ)` acting coordinatewise by
`rateC k * x k + rateD k * x (k + 1)`. -/
noncomputable def bidiagRateOp : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
  diagLpOp rateC bddAbove_abs_rateC + (diagLpOp rateD bddAbove_abs_rateD).comp shiftLeftLpOp

theorem bidiagRateOp_def : bidiagRateOp =
    diagLpOp rateC bddAbove_abs_rateC + (diagLpOp rateD bddAbove_abs_rateD).comp shiftLeftLpOp :=
  by rfl

@[simp, grind =]
theorem bidiagRateOp_apply (x : ℓ²(ℕ, ℝ)) (k : ℕ) :
    (bidiagRateOp x) k = rateC k * x k + rateD k * x (k + 1) := by
  rw [bidiagRateOp_def, add_apply, lp.coeFn_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, diagLpOp_apply, diagLpOp_apply, shiftLeftLpOp_apply]

/-- Continuous affine upper-bidiagonal operator `bidiagRateOp` on `ℓ²(ℕ, ℝ)` with exact solution
`0` for target `0`. -/
noncomputable def bidiagRateAffine : ℓ²(ℕ, ℝ) →ᴬ[ℝ] ℓ²(ℕ, ℝ) :=
  bidiagRateOp.toContinuousAffineMap

theorem bidiagRateAffine_def : bidiagRateAffine = bidiagRateOp.toContinuousAffineMap := by rfl

@[simp, grind =]
theorem bidiagRateAffine_apply (x : ℓ²(ℕ, ℝ)) : bidiagRateAffine x = bidiagRateOp x := by rfl

@[simp, grind =]
theorem contLinear_bidiagRateAffine : bidiagRateAffine.contLinear = bidiagRateOp := by
  ext x k; rfl

/-- Compactness of `bidiagRateOp` via norm-limit approximation by finite-rank diagonal truncations
composed with `shiftLeftLpOp`. -/
theorem isCompactOperator_bidiagRateOp : IsCompactOperator bidiagRateOp := by
  have hc : IsCompactOperator (diagLpOp rateC bddAbove_abs_rateC) :=
    isCompactOperator_diagLpOp_of_tendsto_zero tendsto_rateC_zero
  have hd : IsCompactOperator (diagLpOp rateD bddAbove_abs_rateD) :=
    isCompactOperator_diagLpOp_of_tendsto_zero tendsto_rateD_zero
  exact hc.add (hd.comp_clm shiftLeftLpOp)

private lemma abs_bidiagRateOp_ker {v : ℓ²(ℕ, ℝ)} (hv : bidiagRateOp v = 0) (k : ℕ) :
    |v k| = |v 0| / rateR k := by
  induction k with
  | zero => rw [rateR_zero, div_one]
  | succ k ih =>
    have hk : rateC k * v k + rateD k * v (k + 1) = 0 := by
      simpa [bidiagRateOp_apply] using congrArg (fun z : ℓ²(ℕ, ℝ) ↦ z k) hv
    have hmul : rateR (k + 1) * v (k + 1) = -(rateR k * v k) := by
      have hsq : Real.sqrt (rateU k) ≠ 0 := (Real.sqrt_pos.mpr (rateU_pos k)).ne'
      rw [rateC_def, rateD_def, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_zero_iff] at hk
      linarith [hk.resolve_right hsq]
    have habs := congrArg abs hmul
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (rateR_pos (k + 1)), abs_of_pos (rateR_pos k),
      ih] at habs
    have hrk_ne : rateR k ≠ 0 := (rateR_pos k).ne'
    have hrk1_ne : rateR (k + 1) ≠ 0 := (rateR_pos (k + 1)).ne'
    rw [mul_div_cancel₀ _ hrk_ne] at habs
    exact (eq_div_iff hrk1_ne).mpr (by linarith)

/-- Injectivity of `bidiagRateOp` on `ℓ²(ℕ, ℝ)`. -/
theorem injective_bidiagRateOp : Function.Injective bidiagRateOp := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hpos : 0 < |v 0| := abs_pos.mpr hne
    have hge (k : ℕ) : |v 0| ≤ |v k| := by
      rw [abs_bidiagRateOp_ker hv k]
      exact le_div_iff₀ (rateR_pos k) |>.mpr
        (mul_le_of_le_one_right hpos.le (rateR_le_one k))
    have htend : Tendsto (fun k : ℕ ↦ (v k) ^ 2) atTop (𝓝 0) :=
      (summable_lp_sq v).tendsto_atTop_zero
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend (|v 0| ^ 2) (sq_pos_of_pos hpos)
    have hsq1 : (v k) ^ 2 < |v 0| ^ 2 := by
      simpa [Real.dist_eq, sq_nonneg] using hk k le_rfl
    have hsq2 : |v 0| ^ 2 ≤ (v k) ^ 2 := by
      rw [← sq_abs (v k)]
      exact pow_le_pow_left₀ hpos.le (hge k) 2
    linarith
  ext k
  have hk := abs_bidiagRateOp_ker hv k
  rw [hv0, abs_zero, zero_div, abs_eq_zero] at hk
  simpa using hk

private lemma memℓp_rateQ0 : Memℓp (fun k : ℕ ↦ (-1 : ℝ) ^ k * (rateS k / rateR k)) 2 := by
  refine memℓp_gen ?_
  refine summable_rate_q0_sq.congr fun k ↦ ?_
  rw [Real.norm_eq_abs, ENNReal.toReal_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl,
    Real.rpow_natCast, sq_abs, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]

private noncomputable def rateQ0 : ℓ²(ℕ, ℝ) := ⟨_, memℓp_rateQ0⟩

private lemma rateQ0_apply (k : ℕ) : rateQ0 k = (-1 : ℝ) ^ k * (rateS k / rateR k) := rfl

private lemma memℓp_rateY : Memℓp (fun k : ℕ ↦ (-1 : ℝ) ^ k * Real.sqrt (rateU k)) 2 := by
  refine memℓp_gen ?_
  refine summable_rateU.congr fun k ↦ ?_
  rw [Real.norm_eq_abs, ENNReal.toReal_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl,
    Real.rpow_natCast, sq_abs, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, Real.sq_sqrt (rateU_pos k).le]

private noncomputable def rateY : ℓ²(ℕ, ℝ) := ⟨_, memℓp_rateY⟩

private lemma rateY_apply (k : ℕ) : rateY k = (-1 : ℝ) ^ k * Real.sqrt (rateU k) := rfl

private lemma bidiagRateOp_rateQ0 : bidiagRateOp rateQ0 = rateY := by
  ext k
  rw [bidiagRateOp_apply, rateQ0_apply, rateQ0_apply, rateY_apply, rateC_def, rateD_def]
  have hS : rateS k - rateS (k + 1) = rateU k := rfl
  have hRk : rateR k ≠ 0 := (rateR_pos k).ne'
  have hRk1 : rateR (k + 1) ≠ 0 := (rateR_pos (k + 1)).ne'
  have hUpos : 0 < rateU k := rateU_pos k
  have hsqU : Real.sqrt (rateU k) ≠ 0 := (Real.sqrt_pos.mpr hUpos).ne'
  calc (rateR k / Real.sqrt (rateU k)) * ((-1 : ℝ) ^ k * (rateS k / rateR k)) +
        (rateR (k + 1) / Real.sqrt (rateU k)) *
          ((-1 : ℝ) ^ (k + 1) * (rateS (k + 1) / rateR (k + 1)))
      = (-1 : ℝ) ^ k * ((rateS k - rateS (k + 1)) / Real.sqrt (rateU k)) := by
          rw [pow_succ']; field_simp [hRk, hRk1, hsqU]; ring
    _ = (-1 : ℝ) ^ k * (rateU k / Real.sqrt (rateU k)) := by rw [hS]
    _ = (-1 : ℝ) ^ k * Real.sqrt (rateU k) := by
          congr 1; exact div_eq_iff hsqU |>.mpr (Real.sq_sqrt hUpos.le |>.symm.trans (sq _))

private lemma inner_lp_single_one (z : ℓ²(ℕ, ℝ)) (j : ℕ) :
    ⟪z, (lp.single 2 j (1 : ℝ) : ℓ²(ℕ, ℝ))⟫_ℝ = z j := by
  rw [lp.inner_eq_tsum, tsum_eq_single j]
  · simp [lp.single_apply]
  · intro n hn; simp [lp.single_apply, hn]

private lemma bidiagRateOp_single (j : ℕ) :
    bidiagRateOp (lp.single 2 j (1 : ℝ)) =
      rateC j • lp.single 2 j (1 : ℝ) +
        (if j = 0 then 0 else rateD (j - 1) • lp.single 2 (j - 1) (1 : ℝ)) := by
  ext n
  rw [bidiagRateOp_apply, lp_single_apply_eq, lp_single_apply_eq]
  rcases j with _ | j
  · simp only [↓reduceIte, add_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp_single_apply_eq]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [hn0]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp_single_apply_eq]
    rcases eq_or_ne n j with rfl | hnj
    · simp
    · rcases eq_or_ne n (j + 1) with rfl | hnj1
      · simp
      · simp [hnj, hnj1]

private lemma adjoint_bidiagRateOp_apply (y : ℓ²(ℕ, ℝ)) (j : ℕ) :
    (bidiagRateOp.adjoint y) j =
      rateC j * y j + (if j = 0 then 0 else rateD (j - 1) * y (j - 1)) := by
  rw [← inner_lp_single_one (bidiagRateOp.adjoint y) j, ContinuousLinearMap.adjoint_inner_left,
    bidiagRateOp_single j]
  rcases j with _ | j
  · simp only [↓reduceIte, add_zero, inner_smul_right, inner_lp_single_one]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, inner_add_right,
      inner_smul_right, inner_lp_single_one]

private lemma adjoint_bidiagRateOp_rateY :
    bidiagRateOp.adjoint rateY = lp.single 2 0 (1 : ℝ) := by
  ext j
  rw [adjoint_bidiagRateOp_apply, rateY_apply, lp_single_apply_eq]
  rcases j with _ | j
  · simp only [↓reduceIte, add_zero, pow_zero, one_mul, rateC_def, rateR_zero, rateU_zero]
    rw [div_mul_cancel₀ 1 (Real.sqrt_pos.mpr (by norm_num)).ne']
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, rateY_apply, rateC_def, rateD_def]
    have hU1 : Real.sqrt (rateU (j + 1)) ≠ 0 := (Real.sqrt_pos.mpr (rateU_pos (j + 1))).ne'
    have hU0 : Real.sqrt (rateU j) ≠ 0 := (Real.sqrt_pos.mpr (rateU_pos j)).ne'
    calc (rateR (j + 1) / Real.sqrt (rateU (j + 1))) *
            ((-1 : ℝ) ^ (j + 1) * Real.sqrt (rateU (j + 1))) +
          (rateR (j + 1) / Real.sqrt (rateU j)) * ((-1 : ℝ) ^ j * Real.sqrt (rateU j))
        = (-1 : ℝ) ^ (j + 1) * rateR (j + 1) + (-1 : ℝ) ^ j * rateR (j + 1) := by
            field_simp [hU1, hU0]
      _ = 0 := by rw [pow_succ']; ring

private lemma gramOp_bidiagRateOp_rateQ0 :
    bidiagRateOp.gramOp rateQ0 = lp.single 2 0 (1 : ℝ) := by
  rw [ContinuousLinearMap.gramOp_apply, bidiagRateOp_rateQ0, adjoint_bidiagRateOp_rateY]

private lemma gramOp_bidiagRateOp_single (j : ℕ) :
    bidiagRateOp.gramOp (lp.single 2 j (1 : ℝ)) =
      (rateC j ^ 2 + (if j = 0 then 0 else rateD (j - 1) ^ 2)) • lp.single 2 j (1 : ℝ) +
        (rateC j * rateD j) • lp.single 2 (j + 1) (1 : ℝ) +
        (if j = 0 then 0 else (rateC (j - 1) * rateD (j - 1)) • lp.single 2 (j - 1) (1 : ℝ)) := by
  ext n
  rw [ContinuousLinearMap.gramOp_apply, adjoint_bidiagRateOp_apply, bidiagRateOp_single]
  rcases j with _ | j
  · simp only [↓reduceIte, add_zero, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp_single_apply_eq]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp; ring
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp; ring
      · have hn1' : n - 1 ≠ 0 := by omega
        simp [hn0, hn1, hn1']
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp_single_apply_eq]
    rcases n with _ | n
    · simp only [Nat.zero_ne_add_one, ↓reduceIte, mul_zero, add_zero]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · simp [hj0.symm]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      rcases eq_or_ne (n + 1) j with heq | hnj
      · obtain rfl : j = n + 1 := heq.symm
        simp only [show n + 1 ≠ n + 1 + 1 by omega, show n + 1 ≠ n + 1 + 1 + 1 by omega,
          show n ≠ n + 1 + 1 by omega, show n ≠ n + 1 by omega, ↓reduceIte]
        ring
      · rcases eq_or_ne (n + 1) (j + 1) with heq1 | hnj1
        · have hnj_eq : n = j := by omega
          rw [hnj_eq]
          simp only [show j + 1 ≠ j by omega, show j + 1 ≠ j + 1 + 1 by omega,
            show j ≠ j + 1 by omega, ↓reduceIte]
          ring
        · rcases eq_or_ne (n + 1) (j + 1 + 1) with heq2 | hnj2
          · obtain rfl : n = j + 1 := by omega
            simp only [show j + 1 + 1 ≠ j by omega, show j + 1 + 1 ≠ j + 1 by omega,
              show j + 1 ≠ j by omega, ↓reduceIte]
            ring
          · simp [hnj, show n ≠ j + 1 by omega, show n ≠ j by omega]

private lemma quadKrylovSubspace_bidiagRateAffine (k : ℕ) :
    quadKrylovSubspace bidiagRateAffine 0 rateQ0 k =
      Submodule.span ℝ ((fun j : ℕ ↦ (lp.single 2 j (1 : ℝ) : ℓ²(ℕ, ℝ))) '' Set.Iio k) := by
  have hq0 : bidiagRateAffine (0 : ℓ²(ℕ, ℝ)) = (0 : ℓ²(ℕ, ℝ)) := by
    ext n; simp [bidiagRateAffine_apply]
  let S (k : ℕ) : Submodule ℝ ℓ²(ℕ, ℝ) :=
    Submodule.span ℝ ((fun j : ℕ ↦ (lp.single 2 j (1 : ℝ) : ℓ²(ℕ, ℝ))) '' Set.Iio k)
  have hsingle_mem {j m : ℕ} (hjm : j < m) : lp.single 2 j (1 : ℝ) ∈ S m :=
    Submodule.subset_span ⟨j, Set.mem_Iio.mpr hjm, rfl⟩
  have hgram_single (j : ℕ) :
      bidiagRateOp.gramOp (lp.single 2 j (1 : ℝ)) ∈ S (j + 2) := by
    rw [gramOp_bidiagRateOp_single j]
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hsingle_mem (by omega)))
      (Submodule.smul_mem _ _ (hsingle_mem (by omega)))) ?_
    split_ifs with hj0
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hsingle_mem (by omega))
  have hgram_S (m : ℕ) {v : ℓ²(ℕ, ℝ)} (hv : v ∈ S m) :
      bidiagRateOp.gramOp v ∈ S (m + 1) := by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hv
    rintro _ ⟨j, hj, rfl⟩
    have hjm : j < m := Set.mem_Iio.mp hj
    exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega))) (hgram_single j)
  have hK_le (m : ℕ) : quadKrylovSubspace bidiagRateAffine 0 rateQ0 m ≤ S m := by
    rw [quadKrylovSubspace_def, Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj_mem : ∀ r : ℕ, (((bidiagRateAffine.contLinear.gramOp : Module.End ℝ ℓ²(ℕ, ℝ)) ^ r)
        (gradient (quadMisfit bidiagRateAffine 0) rateQ0)) ∈ S (r + 1) := by
      intro r
      induction r with
      | zero =>
        rw [pow_zero, Module.End.one_eq_id, LinearMap.id_apply,
          gradient_quadMisfit_eq_gramOp_sub hq0 rateQ0, sub_zero,
          contLinear_bidiagRateAffine, gramOp_bidiagRateOp_rateQ0]
        exact hsingle_mem (Nat.zero_lt_succ 0)
      | succ r ihr =>
        have hstep : (((bidiagRateAffine.contLinear.gramOp : Module.End ℝ ℓ²(ℕ, ℝ)) ^ (r + 1))
            (gradient (quadMisfit bidiagRateAffine 0) rateQ0)) =
            bidiagRateOp.gramOp
              ((((bidiagRateAffine.contLinear.gramOp : Module.End ℝ ℓ²(ℕ, ℝ)) ^ r)
                (gradient (quadMisfit bidiagRateAffine 0) rateQ0))) := by
          rw [pow_succ']; rfl
        rw [hstep]
        exact hgram_S (r + 1) ihr
    exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hj)) (hj_mem j)
  have hS_le : ∀ m : ℕ, S m ≤ quadKrylovSubspace bidiagRateAffine 0 rateQ0 m := by
    intro m
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hrec : ∀ r : ℕ,
        lp.single 2 r (1 : ℝ) ∈ quadKrylovSubspace bidiagRateAffine 0 rateQ0 (r + 1) := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ihr =>
        rcases r with _ | r
        · have h0 : lp.single 2 0 (1 : ℝ) = gradient (quadMisfit bidiagRateAffine 0) rateQ0 := by
            rw [gradient_quadMisfit_eq_gramOp_sub hq0 rateQ0, sub_zero,
              contLinear_bidiagRateAffine, gramOp_bidiagRateOp_rateQ0]
          rw [h0]
          simpa using pow_gramOp_gradient_mem_quadKrylovSubspace bidiagRateAffine 0 rateQ0
            (Nat.zero_lt_succ 0)
        · have hmem_r :
              lp.single 2 r (1 : ℝ) ∈ quadKrylovSubspace bidiagRateAffine 0 rateQ0 (r + 1) :=
            ihr r (Nat.lt_succ_self r)
          have hgram_mem : bidiagRateOp.gramOp (lp.single 2 r (1 : ℝ)) ∈
              quadKrylovSubspace bidiagRateAffine 0 rateQ0 (r + 2) := by
            simpa only [contLinear_bidiagRateAffine] using
              gramOp_mem_quadKrylovSubspace_succ hmem_r
          let α := rateC r ^ 2 + (if r = 0 then 0 else rateD (r - 1) ^ 2)
          let β := rateC r * rateD r
          let γ := if r = 0 then 0 else rateC (r - 1) * rateD (r - 1)
          have hdecomp : bidiagRateOp.gramOp (lp.single 2 r (1 : ℝ)) =
              α • lp.single 2 r (1 : ℝ) + β • lp.single 2 (r + 1) (1 : ℝ) +
                (if r = 0 then 0 else γ • lp.single 2 (r - 1) (1 : ℝ)) := by
            rw [gramOp_bidiagRateOp_single r]
            split_ifs with hr0 <;> simp [α, β, γ, hr0]
          have hmem_a : α • lp.single 2 r (1 : ℝ) ∈
              quadKrylovSubspace bidiagRateAffine 0 rateQ0 (r + 2) :=
            Submodule.smul_mem _ _ (quadKrylovSubspace_mono _ _ _ (Nat.le_succ _) hmem_r)
          have hmem_g : (if r = 0 then 0 else γ • lp.single 2 (r - 1) (1 : ℝ)) ∈
              quadKrylovSubspace bidiagRateAffine 0 rateQ0 (r + 2) := by
            split_ifs with hr0
            · exact Submodule.zero_mem _
            · exact Submodule.smul_mem _ _ (quadKrylovSubspace_mono _ _ _ (by omega)
                (ihr (r - 1) (by omega)))
          have hbeta_mem : β • lp.single 2 (r + 1) (1 : ℝ) ∈
              quadKrylovSubspace bidiagRateAffine 0 rateQ0 (r + 2) := by
            have heq : β • lp.single 2 (r + 1) (1 : ℝ) =
                bidiagRateOp.gramOp (lp.single 2 r (1 : ℝ)) - α • lp.single 2 r (1 : ℝ) -
                  (if r = 0 then 0 else γ • lp.single 2 (r - 1) (1 : ℝ)) := by
              rw [hdecomp]; abel
            rw [heq]
            exact Submodule.sub_mem _ (Submodule.sub_mem _ hgram_mem hmem_a) hmem_g
          have hbeta_ne : β ≠ 0 := mul_ne_zero (rateC_pos r).ne' (rateD_pos r).ne'
          simpa only [smul_smul, inv_mul_cancel₀ hbeta_ne, one_smul] using
            Submodule.smul_mem _ β⁻¹ hbeta_mem
    exact quadKrylovSubspace_mono _ _ _ hj (hrec j)
  exact le_antisymm (hK_le k) (hS_le k)

private lemma infMomentIter_bidiagRateAffine_apply (k j : ℕ) :
    (infMomentIter bidiagRateAffine 0 rateQ0 k) j = if k ≤ j then rateQ0 j else 0 := by
  have hmem := infMomentIter_sub_mem_quadKrylovSubspace bidiagRateAffine 0 rateQ0 k
  rw [quadKrylovSubspace_bidiagRateAffine k] at hmem
  have horth : ∀ i < k, (infMomentIter bidiagRateAffine 0 rateQ0 k) i = 0 := by
    intro i hi
    have hi_mem : (lp.single 2 i (1 : ℝ) : ℓ²(ℕ, ℝ)) ∈
        quadKrylovSubspace bidiagRateAffine 0 rateQ0 k := by
      rw [quadKrylovSubspace_bidiagRateAffine k]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    have hq0 : bidiagRateAffine (0 : ℓ²(ℕ, ℝ)) = (0 : ℓ²(ℕ, ℝ)) := by
      ext n; simp [bidiagRateAffine_apply]
    have hinner := inner_infMomentIter_sub_eq_zero_of_mem_quadKrylovSubspace hq0 hi_mem
    rw [sub_zero, inner_lp_single_one] at hinner
    exact hinner
  have htail : ∀ i, k ≤ i → (infMomentIter bidiagRateAffine 0 rateQ0 k) i = rateQ0 i := by
    intro i hi
    have hcoeff0 : (infMomentIter bidiagRateAffine 0 rateQ0 k - rateQ0) i = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [lp.coeFn_add, Pi.add_apply, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hx, mul_zero]) hmem
      rintro _ ⟨r, hr, rfl⟩
      have hne : i ≠ r := by
        have hlt : r < k := Set.mem_Iio.mp hr
        omega
      rw [lp_single_apply_eq]; simp [hne]
    rw [lp.coeFn_sub, Pi.sub_apply, sub_eq_zero] at hcoeff0
    exact hcoeff0
  split_ifs with hkj
  · exact htail j hkj
  · exact horth j (Nat.lt_of_not_ge hkj)

private lemma quadMisfit_bidiagRateAffine_ge {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) * (rateS k ^ 2 / rateU (k - 1)) ≤
      quadMisfit bidiagRateAffine 0 (infMomentIter bidiagRateAffine 0 rateQ0 k) := by
  let qk := infMomentIter bidiagRateAffine 0 rateQ0 k
  rw [quadMisfit_apply, sub_zero, bidiagRateAffine_apply, lp_norm_sq_eq_tsum]
  have hsum : Summable (fun n : ℕ ↦ ((bidiagRateOp qk) n) ^ 2) := summable_lp_sq _
  have hterm : ((bidiagRateOp qk) (k - 1)) ^ 2 = rateS k ^ 2 / rateU (k - 1) := by
    have hq_k1 : qk (k - 1) = 0 := by
      rw [infMomentIter_bidiagRateAffine_apply]
      simp [show ¬ k ≤ k - 1 by omega]
    have hq_k : qk k = rateQ0 k := by
      rw [infMomentIter_bidiagRateAffine_apply]
      simp
    rw [bidiagRateOp_apply, Nat.sub_add_cancel hk, hq_k1, hq_k, mul_zero, zero_add,
      rateQ0_apply, rateD_def, Nat.sub_add_cancel hk, mul_pow, mul_pow, div_pow, div_pow,
      show ((-1 : ℝ) ^ k) ^ 2 = 1 by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num,
      one_mul, Real.sq_sqrt (rateU_pos (k - 1)).le]
    have hRk : rateR k ≠ 0 := (rateR_pos k).ne'
    field_simp [hRk]
  have hle := hsum.le_tsum (k - 1) fun _ _ ↦ sq_nonneg _
  rw [hterm] at hle
  linarith

private lemma mul_quadMisfit_bidiagRateAffine_two_pow {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ) ^ 3) ≤
      ((2 ^ (m + 1) : ℕ) : ℝ) *
        quadMisfit bidiagRateAffine 0 (infMomentIter bidiagRateAffine 0 rateQ0 (2 ^ (m + 1))) := by
  have hk1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hmis := quadMisfit_bidiagRateAffine_ge hk1
  have hS : rateS (2 ^ (m + 1)) = ((2 : ℝ) ^ (4 * (m + 1)))⁻¹ := by
    rw [rateS_two_pow (hm.trans (Nat.le_succ m)), sTop]
  have hU : rateU (2 ^ (m + 1) - 1) = (((m + 1 : ℕ) : ℝ) ^ 3) * ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ :=
    rateU_boundary hm
  have hquot : rateS (2 ^ (m + 1)) ^ 2 / rateU (2 ^ (m + 1) - 1) =
      (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
    rw [hS, hU]
    have hpow2 : (((2 : ℝ) ^ (4 * (m + 1)))⁻¹) ^ 2 = ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ := by
      rw [inv_pow, ← pow_mul, show 4 * (m + 1) * 2 = 8 * (m + 1) by ring]
    rw [hpow2]
    have hne1 : ((m + 1 : ℕ) : ℝ) ^ 3 ≠ 0 := by positivity
    have hne2 : ((2 : ℝ) ^ (8 * (m + 1)))⁻¹ ≠ 0 := by positivity
    field_simp
  rw [hquot] at hmis
  have hcast : ((2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) := by push_cast; rfl
  rw [hcast]
  have hmul : (2 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹) ≤
      (2 : ℝ) ^ (m + 1) *
        quadMisfit bidiagRateAffine 0 (infMomentIter bidiagRateAffine 0 rateQ0 (2 ^ (m + 1))) :=
    mul_le_mul_of_nonneg_left hmis (by positivity)
  refine hmul.trans_eq' ?_
  ring

private lemma pow_ge_cube_div (m : ℕ) (hm : 9 ≤ m) :
    (m + 1) ^ 3 ≤ 2 ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
      have hge9 : (9 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hdiff : 2 * ((k : ℤ) + 1) ^ 3 - ((k : ℤ) + 2) ^ 3 =
          (k : ℤ) * ((k : ℤ) ^ 2 - 6) - 6 := by ring
      have hsq : (6 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
      zify
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) by linarith)
        (show (0 : ℤ) ≤ (k : ℤ) ^ 2 - 6 by linarith)]
    calc (k + 1 + 1) ^ 3 = (k + 2) ^ 3 := by ring
      _ ≤ 2 * (k + 1) ^ 3 := hstep
      _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 + 1) := (pow_succ' 2 (k + 1)).symm

/-- Explicit compact injective counterexample on `ℓ²(ℕ, ℝ)` showing that unconditional pointwise
`o(1 / k)` functional decay `k * J(infMomentIter A f q₀ k) → 0` fails for the `∞`-moment
minimal-error method, even though `∑' k, J(q_k) < ∞` and `k * min_{j ≤ k} J(q_j) → 0` hold. -/
theorem exists_compact_injective_not_tendsto_mul_quadMisfit_infMomentIter :
    ∃ (A : ℓ²(ℕ, ℝ) →ᴬ[ℝ] ℓ²(ℕ, ℝ)) (f q_star q₀ : ℓ²(ℕ, ℝ)),
      A q_star = f ∧ Function.Injective A.contLinear ∧ IsCompactOperator A.contLinear ∧
      ¬ Tendsto (fun k : ℕ ↦ (k : ℝ) * quadMisfit A f (infMomentIter A f q₀ k)) atTop (𝓝 0) := by
  have hq0 : bidiagRateAffine (0 : ℓ²(ℕ, ℝ)) = (0 : ℓ²(ℕ, ℝ)) := by
    ext n; simp [bidiagRateAffine_apply]
  refine ⟨bidiagRateAffine, 0, 0, rateQ0, hq0,
    (contLinear_bidiagRateAffine.symm ▸ injective_bidiagRateOp),
    (contLinear_bidiagRateAffine.symm ▸ isCompactOperator_bidiagRateOp), fun htend ↦ ?_⟩
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (1 / 4) (by norm_num)
  let m : ℕ := max K 9
  have hm9 : 9 ≤ m := le_max_right _ _
  have hm1 : 1 ≤ m := by omega
  have hkm : K ≤ 2 ^ (m + 1) :=
    (le_max_left K 9).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)))
  have hge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ) ^ 3) := by
    have hcube : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast pow_ge_cube_div m hm9
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlow : (1 / 2 : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) *
      quadMisfit bidiagRateAffine 0 (infMomentIter bidiagRateAffine 0 rateQ0 (2 ^ (m + 1))) :=
    hge.trans (mul_quadMisfit_bidiagRateAffine_two_pow hm1)
  have hlt := hK (2 ^ (m + 1)) hkm
  rw [dist_zero_right, Real.norm_of_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (quadMisfit_nonneg _ _ _))] at hlt
  linarith

/-- Explicit compact injective counterexample on `ℓ²(ℕ, ℝ)` showing that unconditional pointwise
`o(1 / k)` functional decay `k * J(q_k) → 0` fails simultaneously for `infMomentIter` and for
every `m`-moment minimal-error method (`1 ≤ m`). -/
theorem exists_compact_injective_not_tendsto_mul_quadMisfit_mMomentIter :
    ∃ (A : ℓ²(ℕ, ℝ) →ᴬ[ℝ] ℓ²(ℕ, ℝ)) (f q_star q₀ : ℓ²(ℕ, ℝ)),
      A q_star = f ∧ Function.Injective A.contLinear ∧ IsCompactOperator A.contLinear ∧
      (¬ Tendsto (fun k : ℕ ↦ (k : ℝ) * quadMisfit A f (infMomentIter A f q₀ k)) atTop (𝓝 0)) ∧
      (∀ m : ℕ, 1 ≤ m →
        ¬ Tendsto (fun k : ℕ ↦ (k : ℝ) * quadMisfit A f (mMomentIter A f m q₀ k)) atTop (𝓝 0)) := by
  obtain ⟨A, f, q_star, q₀, hq_star, hinj, hcomp, hinf⟩ :=
    exists_compact_injective_not_tendsto_mul_quadMisfit_infMomentIter
  refine ⟨A, f, q_star, q₀, hq_star, hinj, hcomp, hinf, fun m hm htend ↦ hinf ?_⟩
  simpa only [← mMomentIter_eq_infMomentIter hq_star hm q₀] using htend

end BidiagonalOperator

end Papers.arxiv_2506_04866
