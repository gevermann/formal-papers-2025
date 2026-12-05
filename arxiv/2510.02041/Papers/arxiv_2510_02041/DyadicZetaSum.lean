module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Liu, Jinjin Ma, Binjie Chang, Xinhua
   Xiong, "Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums",
   arXiv:2510.02041v1, https://arxiv.org/abs/2510.02041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_02041/README.md.
-/

public import Papers.arxiv_2510_02041.SecondDerivSum
public import Papers.arxiv_2510_02041.Theorem1
public import Papers.arxiv_2510_02041.ZetaRepresentation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dyadic Exponential-Sum Estimate on `(t^{2/3}, t]` (Lemma 4.2)

This module formalizes Lemma 4.2 (`riemann-zeta.tex` lines 410–465) of Liu, Ma, Chang, and Xiong
(`arXiv:2510.02041v1`):

- `Papers.arxiv_2510_02041.constC1` .. `Papers.arxiv_2510_02041.constC11`: explicit
  parameter-dependent constants `C₁(k), ..., C₁₁(k, t₁)`.
- `Papers.arxiv_2510_02041.lemma4_2`: for `1 < k`, `exp 3 ≤ t₁`, and `exp 3 ≤ t`,
  `‖∑_{t^{2/3} < n ≤ t} (log n) / n^{1/2 + i t}‖` satisfies Lemma `\label{lemma4.2}`.

## Source correspondence

- `riemann-zeta.tex` Section 4.1, Lemma `\label{lemma4.2}`
  (Eqs. `\label{100}`, `\label{12}`–`\label{15}`, lines 410–465): `constC1`..`constC11`, `lemma4_2`.
-/

@[expose] public section

open Complex Real Filter Topology Set MeasureTheory Finset
open scoped Interval

namespace Papers.arxiv_2510_02041

/-! ### Explicit Constants `C₁(k)` through `C₁₁(k)` -/

/-- Constant `C₁(k)` in Lemma 4.2 (`riemann-zeta.tex` line 413). -/
noncomputable def constC1 (k : ℝ) : ℝ :=
  (8 * Real.sqrt 2 * k ^ (3 / 2 : ℝ) * (k - 1)) /
    (15 * Real.sqrt Real.pi * (k ^ (1 / 2 : ℝ) - 1))

/-- Constant `C₂(k)` in Lemma 4.2 (`riemann-zeta.tex` line 413). -/
noncomputable def constC2 (k : ℝ) : ℝ :=
  (4 * Real.sqrt 2 * k ^ (3 / 2 : ℝ) * (k - 1) * Real.log k) /
    (5 * Real.sqrt Real.pi * (k ^ (1 / 2 : ℝ) - 1) ^ 2)

/-- Constant `C₃(k)` in Lemma 4.2 (`riemann-zeta.tex` line 413). -/
noncomputable def constC3 (k : ℝ) : ℝ :=
  (8 * Real.sqrt (2 * Real.pi) * k ^ (3 / 2 : ℝ)) / (5 * (k ^ (1 / 2 : ℝ) - 1)) +
    ((k - 1) * k ^ (3 / 2 : ℝ)) / (Real.pi * (k ^ (3 / 2 : ℝ) - 1))

/-- Constant `C₄(k, t₁)` in Lemma 4.2 (`riemann-zeta.tex` lines 414 & 422). -/
noncomputable def constC4 (k t₁ : ℝ) : ℝ :=
  (3 * (k - 1) * k ^ (3 / 2 : ℝ) * Real.log k) / (2 * Real.pi * (k ^ (3 / 2 : ℝ) - 1) ^ 2) +
    max 0 (2 * t₁ ^ (1 / 2 : ℝ) * (Real.log t₁ - 2) + 4.499)

/-- Constant `C₅(k)` in Lemma 4.2 (`riemann-zeta.tex` line 414). -/
noncomputable def constC5 (_k : ℝ) : ℝ := 0

/-- Constant `C₆(k)` in Lemma 4.2 (`riemann-zeta.tex` line 414). -/
noncomputable def constC6 (k : ℝ) : ℝ :=
  (4 * Real.sqrt 2 * k ^ (5 / 2 : ℝ) * Real.log k) /
    (5 * Real.sqrt Real.pi * (k ^ (3 / 2 : ℝ) - 1) ^ 2)

/-- Constant `C₇(k)` in Lemma 4.2 (`riemann-zeta.tex` line 414). -/
noncomputable def constC7 (k : ℝ) : ℝ :=
  (3 * k ^ (1 / 2 : ℝ) * Real.log k) / (k ^ (1 / 2 : ℝ) - 1) ^ 2

/-- Constant `C₈(k)` in Lemma 4.2 (`riemann-zeta.tex` line 414). -/
noncomputable def constC8 (k : ℝ) : ℝ :=
  (3 * k ^ (5 / 2 : ℝ) * Real.log k) / (2 * Real.pi * (k ^ (5 / 2 : ℝ) - 1) ^ 2)

/-- Constant `C₉(k)` in Lemma 4.2 (`riemann-zeta.tex` line 414). -/
noncomputable def constC9 (k : ℝ) : ℝ :=
  k ^ (5 / 2 : ℝ) / (Real.pi * (k ^ (5 / 2 : ℝ) - 1))

/-- Constant `C₁₀(k)` in Lemma 4.2 (`riemann-zeta.tex` line 414). -/
noncomputable def constC10 (k : ℝ) : ℝ :=
  (8 * Real.sqrt 2 * k ^ (5 / 2 : ℝ)) / (15 * Real.sqrt Real.pi * (k ^ (3 / 2 : ℝ) - 1))

/-- Constant `C₁₁(k)` in Lemma 4.2 (`riemann-zeta.tex` line 414). -/
noncomputable def constC11 (k : ℝ) : ℝ :=
  (2 * k ^ (1 / 2 : ℝ)) / (k ^ (1 / 2 : ℝ) - 1)

/-! ### Geometric Series and Monotonicity Helpers -/

private lemma geom_sum_rpow_neg_le {k α : ℝ} (hk : 1 < k) (hα : 0 < α) (J : ℕ) :
    (∑ m ∈ Finset.range J, (k ^ (-α)) ^ m) ≤ k ^ α / (k ^ α - 1) := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hka_gt1 : 1 < k ^ α := Real.one_lt_rpow hk hα
  have hka_pos : 0 < k ^ α := zero_lt_one.trans hka_gt1
  have hr_eq : k ^ (-α) = (k ^ α)⁻¹ := Real.rpow_neg hk_pos.le α
  have hr_nn : 0 ≤ k ^ (-α) := Real.rpow_nonneg hk_pos.le _
  have hr_lt1 : k ^ (-α) < 1 := by
    rw [hr_eq]; exact inv_lt_one_of_one_lt₀ hka_gt1
  rw [geom_sum_eq hr_lt1.ne]
  have h1r_pos : 0 < 1 - k ^ (-α) := by linarith
  have hpow_nn : 0 ≤ (k ^ (-α)) ^ J := pow_nonneg hr_nn J
  have hgeom : ((k ^ (-α)) ^ J - 1) / (k ^ (-α) - 1) ≤ 1 / (1 - k ^ (-α)) := by
    have heq : ((k ^ (-α)) ^ J - 1) / (k ^ (-α) - 1) = (1 - (k ^ (-α)) ^ J) / (1 - k ^ (-α)) := by
      rw [div_eq_div_iff (by linarith) h1r_pos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) h1r_pos.le
  refine hgeom.trans_eq ?_
  rw [hr_eq]
  have hne1 : k ^ α ≠ 0 := hka_pos.ne'
  have hne2 : k ^ α - 1 ≠ 0 := by linarith
  field_simp [hne1, hne2]

private lemma one_sub_sq_mul_sum_mul_pow_eq (r : ℝ) (J : ℕ) :
    (1 - r) ^ 2 * (∑ m ∈ Finset.range J, (m : ℝ) * r ^ m) =
      r - (J : ℝ) * r ^ J + ((J : ℝ) - 1) * r ^ (J + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ r J, pow_succ r (J + 1)]
    ring

private lemma geom_sum_mul_rpow_neg_le {k α : ℝ} (hk : 1 < k) (hα : 0 < α) (J : ℕ) :
    (∑ m ∈ Finset.range J, (m : ℝ) * (k ^ (-α)) ^ m) ≤ k ^ α / (k ^ α - 1) ^ 2 := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hka_gt1 : 1 < k ^ α := Real.one_lt_rpow hk hα
  have hka_pos : 0 < k ^ α := zero_lt_one.trans hka_gt1
  set r : ℝ := k ^ (-α)
  have hr_eq : r = (k ^ α)⁻¹ := Real.rpow_neg hk_pos.le α
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hk_pos.le _
  have hr_lt1 : r < 1 := by
    rw [hr_eq]; exact inv_lt_one_of_one_lt₀ hka_gt1
  have h1r_pos : 0 < 1 - r := by linarith
  have hid := one_sub_sq_mul_sum_mul_pow_eq r J
  have htail_nn : 0 ≤ (J : ℝ) * r ^ J - ((J : ℝ) - 1) * r ^ (J + 1) := by
    have heq : (J : ℝ) * r ^ J - ((J : ℝ) - 1) * r ^ (J + 1) =
        (J : ℝ) * r ^ J * (1 - r) + r ^ (J + 1) := by
      rw [pow_succ r J]; ring
    rw [heq]; positivity
  have hmul_le : (1 - r) ^ 2 * (∑ m ∈ Finset.range J, (m : ℝ) * r ^ m) ≤ r := by linarith
  have hdiv : (∑ m ∈ Finset.range J, (m : ℝ) * r ^ m) ≤ r / (1 - r) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1r_pos)]; linarith
  refine hdiv.trans_eq ?_
  rw [hr_eq]
  have hne1 : k ^ α ≠ 0 := hka_pos.ne'
  have hne2 : k ^ α - 1 ≠ 0 := by linarith
  field_simp [hne1, hne2]

private lemma sum_dyadic_log_div_rpow_le {k t α : ℝ} (hk : 1 < k) (ht : 1 ≤ t) (hα : 0 < α)
    (J : ℕ) :
    (∑ j ∈ Finset.Icc 1 J,
      Real.log (k ^ (j - 1) * t ^ (2 / 3 : ℝ)) / (k ^ (j - 1) * t ^ (2 / 3 : ℝ)) ^ α) ≤
      t ^ (-(2 / 3 : ℝ) * α) *
        ((2 / 3 : ℝ) * (k ^ α / (k ^ α - 1)) * Real.log t +
          Real.log k * (k ^ α / (k ^ α - 1) ^ 2)) := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hlogk_nn : 0 ≤ Real.log k := Real.log_nonneg hk.le
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have hreindex : (∑ j ∈ Finset.Icc 1 J,
      Real.log (k ^ (j - 1) * t ^ (2 / 3 : ℝ)) / (k ^ (j - 1) * t ^ (2 / 3 : ℝ)) ^ α) =
      ∑ m ∈ Finset.range J,
        Real.log (k ^ m * t ^ (2 / 3 : ℝ)) / (k ^ m * t ^ (2 / 3 : ℝ)) ^ α := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel m 1⟩
    · intro _ _; rfl
  rw [hreindex]
  have hterm : ∀ m : ℕ,
      Real.log (k ^ m * t ^ (2 / 3 : ℝ)) / (k ^ m * t ^ (2 / 3 : ℝ)) ^ α =
        t ^ (-(2 / 3 : ℝ) * α) *
          ((2 / 3 : ℝ) * Real.log t * (k ^ (-α)) ^ m +
            Real.log k * ((m : ℝ) * (k ^ (-α)) ^ m)) := by
    intro m
    have hlog_eq : Real.log (k ^ m * t ^ (2 / 3 : ℝ)) =
        (m : ℝ) * Real.log k + (2 / 3 : ℝ) * Real.log t := by
      rw [Real.log_mul (pow_pos hk_pos m).ne' (Real.rpow_pos_of_pos ht_pos _).ne',
        Real.log_pow, Real.log_rpow ht_pos]
    have hden_eq : ((k ^ m * t ^ (2 / 3 : ℝ)) ^ α)⁻¹ =
        t ^ (-(2 / 3 : ℝ) * α) * (k ^ (-α)) ^ m := by
      rw [Real.mul_rpow (pow_nonneg hk_pos.le m) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_natCast k m, ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul ht_pos.le,
        mul_inv, ← Real.rpow_neg hk_pos.le, ← Real.rpow_neg ht_pos.le,
        ← Real.rpow_natCast (k ^ (-α)) m, ← Real.rpow_mul hk_pos.le]
      have ha1 : -((m : ℝ) * α) = -α * (m : ℝ) := by ring
      have ha2 : -(2 / 3 * α) = -(2 / 3) * α := by ring
      rw [ha1, ha2, mul_comm]
    rw [div_eq_mul_inv, hlog_eq, hden_eq]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht_pos.le _)
  have hg1 := geom_sum_rpow_neg_le hk hα J
  have hg2 := geom_sum_mul_rpow_neg_le hk hα J
  have hb1 : (2 / 3 : ℝ) * Real.log t * (∑ m ∈ Finset.range J, (k ^ (-α)) ^ m) ≤
      (2 / 3 : ℝ) * (k ^ α / (k ^ α - 1)) * Real.log t := by
    have h1 := mul_le_mul_of_nonneg_left hg1 (by positivity : 0 ≤ (2 / 3 : ℝ) * Real.log t)
    linarith [show (2 / 3 : ℝ) * Real.log t * (k ^ α / (k ^ α - 1)) =
      (2 / 3 : ℝ) * (k ^ α / (k ^ α - 1)) * Real.log t by ring]
  have hb2 : Real.log k * (∑ m ∈ Finset.range J, (m : ℝ) * (k ^ (-α)) ^ m) ≤
      Real.log k * (k ^ α / (k ^ α - 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hg2 hlogk_nn
  linarith

private lemma sum_dyadic_rpow_half_mul_log_le {k t : ℝ} (hk : 1 < k) (ht : 1 ≤ t) (J : ℕ)
    (hXJ : k ^ (J - 1) * t ^ (2 / 3 : ℝ) ≤ t) :
    (∑ j ∈ Finset.Icc 1 J,
      (k ^ (j - 1) * t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) * Real.log (k ^ (j - 1) * t ^ (2 / 3 : ℝ))) ≤
      (k ^ (1 / 2 : ℝ) / (k ^ (1 / 2 : ℝ) - 1)) * t ^ (1 / 2 : ℝ) * Real.log t := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have hk12_gt1 : 1 < k ^ (1 / 2 : ℝ) := Real.one_lt_rpow hk (by norm_num)
  have hk12_sub_pos : 0 < k ^ (1 / 2 : ℝ) - 1 := by linarith
  have hreindex : (∑ j ∈ Finset.Icc 1 J,
      (k ^ (j - 1) * t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) * Real.log (k ^ (j - 1) * t ^ (2 / 3 : ℝ))) =
      ∑ m ∈ Finset.range J,
        (k ^ m * t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) * Real.log (k ^ m * t ^ (2 / 3 : ℝ)) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel m 1⟩
    · intro _ _; rfl
  rw [hreindex]
  have hterm_le : ∀ m ∈ Finset.range J,
      (k ^ m * t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) * Real.log (k ^ m * t ^ (2 / 3 : ℝ)) ≤
        (t ^ (1 / 3 : ℝ) * Real.log t) * (k ^ (1 / 2 : ℝ)) ^ m := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hXm_pos : 0 < k ^ m * t ^ (2 / 3 : ℝ) := by positivity
    have hXm_le_t : k ^ m * t ^ (2 / 3 : ℝ) ≤ t :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk.le (by omega : m ≤ J - 1))
        (Real.rpow_nonneg ht_pos.le _)).trans hXJ
    have hlog_le : Real.log (k ^ m * t ^ (2 / 3 : ℝ)) ≤ Real.log t :=
      Real.log_le_log hXm_pos hXm_le_t
    have hpow_eq : (k ^ m * t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) =
        t ^ (1 / 3 : ℝ) * (k ^ (1 / 2 : ℝ)) ^ m := by
      rw [Real.mul_rpow (pow_nonneg hk_pos.le m) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_natCast k m, ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (k ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_mul ht_pos.le]
      have ha1 : (m : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ) * (m : ℝ) := by ring
      have ha2 : (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 := by norm_num
      rw [ha1, ha2, mul_comm]
    rw [hpow_eq]
    calc (t ^ (1 / 3 : ℝ) * (k ^ (1 / 2 : ℝ)) ^ m) * Real.log (k ^ m * t ^ (2 / 3 : ℝ))
        ≤ (t ^ (1 / 3 : ℝ) * (k ^ (1 / 2 : ℝ)) ^ m) * Real.log t :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (t ^ (1 / 3 : ℝ) * Real.log t) * (k ^ (1 / 2 : ℝ)) ^ m := by ring
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq hk12_gt1.ne']
  have hnum_le : (k ^ (1 / 2 : ℝ)) ^ J - 1 ≤ k ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
    rcases Nat.eq_zero_or_pos J with rfl | hJ_pos
    · simp only [one_div, pow_zero, sub_self]
      positivity
    · have hJ_eq : J = (J - 1) + 1 := by omega
      have hk_jm1 : (k ^ (1 / 2 : ℝ)) ^ (J - 1) ≤ t ^ (1 / 6 : ℝ) := by
        have hk_div : k ^ (J - 1) ≤ t ^ (1 / 3 : ℝ) := by
          have hd : k ^ (J - 1) ≤ t / t ^ (2 / 3 : ℝ) :=
            (le_div_iff₀ (Real.rpow_pos_of_pos ht_pos _)).mpr hXJ
          refine hd.trans_eq ?_
          conv_lhs => arg 1; rw [← Real.rpow_one t]
          rw [← Real.rpow_sub ht_pos]; norm_num
        have h1 : (k ^ (J - 1)) ^ (1 / 2 : ℝ) ≤ (t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (pow_nonneg hk_pos.le _) hk_div (by norm_num)
        have h2 : (k ^ (1 / 2 : ℝ)) ^ (J - 1) = (k ^ (J - 1)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (k ^ (1 / 2 : ℝ)) (J - 1), ← Real.rpow_mul hk_pos.le,
            ← Real.rpow_natCast k (J - 1), ← Real.rpow_mul hk_pos.le]
          congr 1; ring
        have h3 : (t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) = t ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_mul ht_pos.le]; norm_num
        rwa [← h2, h3] at h1
      calc (k ^ (1 / 2 : ℝ)) ^ J - 1
          ≤ (k ^ (1 / 2 : ℝ)) ^ J := by linarith
        _ = k ^ (1 / 2 : ℝ) * (k ^ (1 / 2 : ℝ)) ^ (J - 1) := by
            conv_lhs => rw [hJ_eq, pow_succ']
        _ ≤ k ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_left hk_jm1 (by positivity)
  have hfrac_le : ((k ^ (1 / 2 : ℝ)) ^ J - 1) / (k ^ (1 / 2 : ℝ) - 1) ≤
      (k ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) / (k ^ (1 / 2 : ℝ) - 1) :=
    div_le_div_of_nonneg_right hnum_le hk12_sub_pos.le
  refine (mul_le_mul_of_nonneg_left hfrac_le (by positivity)).trans_eq ?_
  have ht12 : t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ) = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add ht_pos]; norm_num
  calc (t ^ (1 / 3 : ℝ) * Real.log t) *
        ((k ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) / (k ^ (1 / 2 : ℝ) - 1))
      = (k ^ (1 / 2 : ℝ) / (k ^ (1 / 2 : ℝ) - 1)) *
          (t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ)) * Real.log t := by ring
    _ = (k ^ (1 / 2 : ℝ) / (k ^ (1 / 2 : ℝ) - 1)) * t ^ (1 / 2 : ℝ) * Real.log t := by rw [ht12]

private lemma log_div_rpow_half_antitone {u v : ℝ} (hu : Real.exp 2 ≤ u) (huv : u ≤ v) :
    Real.log v / v ^ (1 / 2 : ℝ) ≤ Real.log u / u ^ (1 / 2 : ℝ) := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 2) hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hd_sqrt : ∀ x : ℝ, 0 < x → HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
    intro x hx
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hfn : (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) = Real.sqrt := by
      ext z; exact (Real.sqrt_eq_rpow z).symm
    rw [hfn] at hd
    refine hd.congr_deriv ?_
    have hpow : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le,
        ← Real.sqrt_eq_rpow]
    rw [hpow]; ring
  have hanti : AntitoneOn (fun x : ℝ ↦ Real.log x / Real.sqrt x) (Ici (Real.exp 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
      exact ((Real.continuousAt_log hx_pos.ne').div Real.continuous_sqrt.continuousAt
        (Real.sqrt_pos.mpr hx_pos).ne').continuousWithinAt
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) (interior_subset hx)
      exact ((Real.differentiableAt_log hx_pos.ne').div
        (hd_sqrt x hx_pos).differentiableAt
        (Real.sqrt_pos.mpr hx_pos).ne').differentiableWithinAt
    · intro x hx
      have hx_ge : Real.exp 2 ≤ x := interior_subset hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_ge
      have hlog_ge2 : 2 ≤ Real.log x := by
        have h1 := Real.log_le_log (Real.exp_pos 2) hx_ge
        rwa [Real.log_exp] at h1
      have hd_log : HasDerivAt Real.log (1 / x) x := by
        simpa [one_div] using Real.hasDerivAt_log hx_pos.ne'
      have hdiv : HasDerivAt (fun z : ℝ ↦ Real.log z / Real.sqrt z)
          (((1 / x) * Real.sqrt x - Real.log x * (1 / (2 * Real.sqrt x))) / Real.sqrt x ^ 2) x :=
        hd_log.div (hd_sqrt x hx_pos) (Real.sqrt_pos.mpr hx_pos).ne'
      rw [hdiv.deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have hnum_eq : (1 / x) * Real.sqrt x - Real.log x * (1 / (2 * Real.sqrt x)) =
          (2 - Real.log x) / (2 * Real.sqrt x) := by
        set r := Real.sqrt x
        have hr : 0 < r := Real.sqrt_pos.mpr hx_pos
        have hx_eq : x = r ^ 2 := (Real.sq_sqrt hx_pos.le).symm
        rw [hx_eq]
        field_simp [hr.ne']
      rw [hnum_eq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact hanti hu (hu.trans huv) huv

/-- Nonnegativity of the Lemma 4.2 constants `C₁(k)` through `C₁₁(k, t₁)` for `1 < k`. -/
theorem constC_nonneg {k t₁ : ℝ} (hk : 1 < k) :
    0 ≤ constC1 k ∧ 0 ≤ constC2 k ∧ 0 ≤ constC3 k ∧ 0 ≤ constC4 k t₁ ∧
    0 ≤ constC5 k ∧ 0 ≤ constC6 k ∧ 0 ≤ constC7 k ∧ 0 ≤ constC8 k ∧
    0 ≤ constC9 k ∧ 0 ≤ constC10 k ∧ 0 ≤ constC11 k := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk.le
  have hk12 : 0 < k ^ (1 / 2 : ℝ) - 1 := by
    linarith [Real.one_lt_rpow hk (by norm_num : (0 : ℝ) < 1 / 2)]
  have hk32 : 0 < k ^ (3 / 2 : ℝ) - 1 := by
    linarith [Real.one_lt_rpow hk (by norm_num : (0 : ℝ) < 3 / 2)]
  have hk52 : 0 < k ^ (5 / 2 : ℝ) - 1 := by
    linarith [Real.one_lt_rpow hk (by norm_num : (0 : ℝ) < 5 / 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk1 : 0 < k - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [constC1]; positivity
  · dsimp [constC2]; positivity
  · dsimp [constC3]; positivity
  · dsimp [constC4]
    have h1 : 0 ≤ (3 * (k - 1) * k ^ (3 / 2 : ℝ) * Real.log k) /
        (2 * Real.pi * (k ^ (3 / 2 : ℝ) - 1) ^ 2) := by positivity
    have h2 : 0 ≤ max 0 (2 * t₁ ^ (1 / 2 : ℝ) * (Real.log t₁ - 2) + 4.499) := le_max_left 0 _
    linarith
  · dsimp [constC5]; exact le_rfl
  · dsimp [constC6]; positivity
  · dsimp [constC7]; positivity
  · dsimp [constC8]; positivity
  · dsimp [constC9]; positivity
  · dsimp [constC10]; positivity
  · dsimp [constC11]; positivity

/-! ### Inner Dyadic Block Bound (Eqs. `\label{13}`–`\label{15}`) -/

private lemma dyadic_block_bound_lemma4_2 {t k X : ℝ} (hk : 1 < k) (ht : Real.exp 3 ≤ t)
    (hX_lo : t ^ (2 / 3 : ℝ) ≤ X) {N₀ N₁ : ℕ} (hN₀_lt : X < (N₀ : ℝ) + 1)
    (hN₁_le : (N₁ : ℝ) ≤ k * X) (hN₀_lt_N₁ : N₀ < N₁) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖∑ n ∈ Finset.Ioc N₀ N₁, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      (1 / 5 : ℝ) *
        ((4 * Real.sqrt 2 * k * (k - 1) * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
            (Real.log X / X ^ (1 / 2 : ℝ)) +
          (4 * Real.sqrt 2 * k * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
            (Real.log X / X ^ (3 / 2 : ℝ)) +
          (8 * Real.sqrt (2 * Real.pi) * k) / t ^ (1 / 2 : ℝ) *
            (X ^ (1 / 2 : ℝ) * Real.log X) +
          (15 * (k - 1) * t) / (2 * Real.pi) * (Real.log X / X ^ (3 / 2 : ℝ)) +
          (15 * t) / (2 * Real.pi) * (Real.log X / X ^ (5 / 2 : ℝ)) +
          15 * (Real.log X / X ^ (1 / 2 : ℝ))) := by
  intro s
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he3_gt : (20 : ℝ) < Real.exp 3 := by
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (2.718 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith [show (20 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]
  have ht_gt : (20 : ℝ) < t := lt_of_lt_of_le he3_gt ht
  have ht_pos : 0 < t := by linarith
  have he2_le_t23 : Real.exp 2 ≤ t ^ (2 / 3 : ℝ) := by
    have h1 : (Real.exp 3) ^ (2 / 3 : ℝ) ≤ t ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (Real.exp_pos 3).le ht (by norm_num)
    have h2 : (Real.exp 3) ^ (2 / 3 : ℝ) = Real.exp 2 := by
      rw [← Real.exp_mul]; norm_num
    rwa [h2] at h1
  have hX_ge_e2 : Real.exp 2 ≤ X := he2_le_t23.trans hX_lo
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 2) hX_ge_e2
  let L : ℕ := N₁ - N₀
  have hL : 1 ≤ L := by omega
  have hL_le : (L : ℝ) ≤ (k - 1) * X + 1 := by
    have hL_eq : (L : ℝ) = (N₁ : ℝ) - (N₀ : ℝ) := Nat.cast_sub (le_of_lt hN₀_lt_N₁)
    linarith
  have hreindex : (∑ n ∈ Finset.Ioc N₀ N₁, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ m ∈ Finset.Icc 1 L,
        ((Real.log ((N₀ + m : ℕ) : ℝ) / ((N₀ + m : ℕ) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (-(t * Real.log ((N₀ + m : ℕ) : ℝ)) : ℝ)) := by
    refine Finset.sum_bij (fun n _ ↦ n - N₀) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega
    · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Ioc] at hn₁ hn₂; omega
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨N₀ + m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left N₀ m⟩
    · intro n hn
      rw [Finset.mem_Ioc] at hn
      have hadd : N₀ + (n - N₀) = n := Nat.add_sub_cancel' (le_of_lt hn.1)
      rw [hadd]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcpow : ((n : ℕ) : ℂ) ^ (-s) =
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (-(t * Real.log (n : ℝ)) : ℝ)) := by
        rw [← Complex.ofReal_natCast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.ofReal_log hn_pos.le]
        have hexp_eq : (Real.log (n : ℝ) : ℂ) * (-s) =
            ((Real.log (n : ℝ) * (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
              Complex.I * (-(t * Real.log (n : ℝ)) : ℝ) := by
          dsimp [s]; push_cast; ring
        rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hn_pos]
      rw [hcpow, Real.rpow_neg hn_pos.le, Complex.ofReal_inv, ← mul_assoc, ← div_eq_mul_inv,
        ← Complex.ofReal_div]
  rw [hreindex]
  have habel := norm_sum_mul_le_of_antitone_pos hL
    (fun m ↦ Real.log ((N₀ + m : ℕ) : ℝ) / ((N₀ + m : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (fun m ↦ -(t * Real.log ((N₀ + m : ℕ) : ℝ)))
    (by
      have hm1 : (8 : ℝ) ≤ ((N₀ + L : ℕ) : ℝ) := by
        have he2_gt : (7.389 : ℝ) < Real.exp 2 := by
          have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h1]; nlinarith
        have hlt_real : (7 : ℝ) < ((N₀ + L : ℕ) : ℝ) := by
          push_cast
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          linarith [hN₀_lt, hX_ge_e2, hL1]
        have hlt_nat : 7 < N₀ + L := by exact_mod_cast hlt_real
        exact_mod_cast (by omega : 8 ≤ N₀ + L)
      exact div_pos (Real.log_pos (by linarith)) (Real.rpow_pos_of_pos (by linarith) _))
    (fun i j hi hij _hjL ↦ by
      have hi_ge : Real.exp 2 ≤ ((N₀ + i : ℕ) : ℝ) := by
        push_cast
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
        linarith [hN₀_lt]
      have hij_le : ((N₀ + i : ℕ) : ℝ) ≤ ((N₀ + j : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      exact log_div_rpow_half_antitone hi_ge hij_le)
  have hw1_le : Real.log ((N₀ + 1 : ℕ) : ℝ) / ((N₀ + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
      Real.log X / X ^ (1 / 2 : ℝ) := by
    push_cast
    exact log_div_rpow_half_antitone hX_ge_e2 hN₀_lt.le
  let f : ℝ → ℝ := fun x ↦ -(t / (2 * Real.pi)) * Real.log x
  let f' : ℝ → ℝ := fun x ↦ -(t / (2 * Real.pi * x))
  let f'' : ℝ → ℝ := fun x ↦ t / (2 * Real.pi * x ^ 2)
  let V : ℝ := 2 * Real.pi * X ^ 2 / t
  let W : ℝ := 2 * Real.pi * k ^ 2 * X ^ 2 / t
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hV : 0 < V := by dsimp [V]; positivity
  have hVW : V < W := by
    dsimp [V, W]
    refine div_lt_div_of_pos_right ?_ ht_pos
    have hk2 : (1 : ℝ) < k ^ 2 := one_lt_pow₀ hk (by norm_num)
    have h1 : 2 * Real.pi * X ^ 2 < 2 * Real.pi * (k ^ 2 * X ^ 2) :=
      mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (sq_pos_of_pos hX_pos) hk2) (by positivity)
    linarith
  have hsup_le : Finset.sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
      (fun K ↦ ‖∑ m ∈ Finset.Icc 1 K,
        Complex.exp (Complex.I * (-(t * Real.log ((N₀ + m : ℕ) : ℝ)) : ℝ))‖) ≤
      (1 / 5 : ℝ) * (((k - 1) * X + 1) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
    refine Finset.sup'_le _ _ fun K hK ↦ ?_
    rw [Finset.mem_Icc] at hK
    have hsum_congr : (∑ m ∈ Finset.Icc 1 K,
        Complex.exp (Complex.I * (-(t * Real.log ((N₀ + m : ℕ) : ℝ)) : ℝ))) =
        ∑ n ∈ Finset.Ioc N₀ (N₀ + K),
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)) := by
      refine Finset.sum_bij (fun m _ ↦ N₀ + m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ioc]; omega
      · intro m₁ _ m₂ _ h; omega
      · intro n hn; rw [Finset.mem_Ioc] at hn
        exact ⟨n - N₀, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel' (le_of_lt hn.1)⟩
      · intro m _
        dsimp [f]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
    rw [hsum_congr]
    have hK_range : ∀ x ∈ Icc ((N₀ + 1 : ℕ) : ℝ) ((N₀ + K : ℕ) : ℝ), X < x ∧ x ≤ k * X := by
      intro x hx
      have h1 : X < ((N₀ + 1 : ℕ) : ℝ) := by push_cast; exact hN₀_lt
      have h2 : ((N₀ + K : ℕ) : ℝ) ≤ (N₁ : ℝ) := Nat.cast_le.mpr (by omega)
      exact ⟨h1.trans_le hx.1, (hx.2.trans h2).trans hN₁_le⟩
    have h41 := lemma4_1 N₀ K hV hVW
      (f := f) (f' := f') (f'' := f'')
      (fun x hx ↦ by
        have hx_pos : 0 < x := hX_pos.trans (hK_range x hx).1
        refine ((Real.hasDerivAt_log hx_pos.ne').const_mul (-(t / (2 * Real.pi)))).congr_deriv ?_
        dsimp [f']; ring)
      (fun x hx ↦ by
        have hx_pos : 0 < x := hX_pos.trans (hK_range x hx).1
        have hd : HasDerivAt (fun z : ℝ ↦ z⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx_pos.ne'
        have hd2 : HasDerivAt f' (-(t / (2 * Real.pi)) * (-(x ^ 2)⁻¹)) x := by
          convert hd.const_mul (-(t / (2 * Real.pi))) using 1
          ext z; dsimp [f']; ring
        refine hd2.congr_deriv ?_
        dsimp [f'']; field_simp [Real.pi_ne_zero, hx_pos.ne'])
      (fun x hx ↦ by
        have hx_pos : 0 < x := hX_pos.trans (hK_range x hx).1
        have hden_ne : 2 * Real.pi * x ^ 2 ≠ 0 := by positivity
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          hden_ne).continuousWithinAt)
      (fun x hx ↦ by
        have hx_pos : 0 < x := hX_pos.trans (hK_range x hx).1
        have hx_le : x ≤ k * X := (hK_range x hx).2
        have hf_pos : 0 < f'' x := by dsimp [f'']; positivity
        rw [abs_of_pos hf_pos]
        dsimp [W, f'']
        rw [one_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hx2_le : x ^ 2 ≤ (k * X) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_pos hx_pos, abs_of_pos (by positivity)]; exact hx_le)
        calc t * (2 * Real.pi * k ^ 2 * X ^ 2)
            = 2 * Real.pi * t * (k * X) ^ 2 := by ring
          _ ≥ 2 * Real.pi * t * x ^ 2 :=
              mul_le_mul_of_nonneg_left hx2_le (by positivity)
          _ = t * (2 * Real.pi * x ^ 2) := by ring)
      (fun x hx ↦ by
        have hx_pos : 0 < x := hX_pos.trans (hK_range x hx).1
        have hx_gt : X < x := (hK_range x hx).1
        have hf_pos : 0 < f'' x := by dsimp [f'']; positivity
        rw [abs_of_pos hf_pos]
        dsimp [V, f'']
        rw [one_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hX2_le : X ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_pos hX_pos, abs_of_pos hx_pos]; exact hx_gt.le)
        calc t * (2 * Real.pi * X ^ 2)
            = 2 * Real.pi * t * X ^ 2 := by ring
          _ ≤ 2 * Real.pi * t * x ^ 2 :=
              mul_le_mul_of_nonneg_left hX2_le (by positivity)
          _ = t * (2 * Real.pi * x ^ 2) := by ring)
    refine h41.trans ?_
    have hK_le : (K : ℝ) ≤ (k - 1) * X + 1 := (Nat.cast_le.mpr hK.2).trans hL_le
    have hKV : (K : ℝ) / V + 1 ≤ ((k - 1) * X + 1) / V + 1 :=
      add_le_add (div_le_div_of_nonneg_right hK_le hV.le) le_rfl
    have hW_nn : 0 ≤ 8 * W ^ (1 / 2 : ℝ) + 15 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKV (by norm_num)) hW_nn
  have hmax_le : max 1 (Finset.sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
      (fun K ↦ ‖∑ m ∈ Finset.Icc 1 K,
        Complex.exp (Complex.I * (-(t * Real.log ((N₀ + m : ℕ) : ℝ)) : ℝ))‖)) ≤
      (1 / 5 : ℝ) * (((k - 1) * X + 1) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
    refine max_le ?_ hsup_le
    have h1 : (0 : ℝ) ≤ ((k - 1) * X + 1) / V := by
      have : 0 ≤ (k - 1) * X + 1 := by
        have : 0 ≤ (k - 1) * X := mul_nonneg (by linarith) hX_pos.le
        linarith
      positivity
    have h2 : (0 : ℝ) ≤ 8 * W ^ (1 / 2 : ℝ) := by positivity
    calc (1 : ℝ) ≤ (1 / 5 : ℝ) * (0 + 1) * (0 + 15) := by norm_num
      _ ≤ (1 / 5 : ℝ) * (((k - 1) * X + 1) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
            (by linarith) (by norm_num) (by linarith)
  have hw1_nn : 0 ≤ Real.log ((N₀ + 1 : ℕ) : ℝ) / ((N₀ + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    push_cast
    have h1 : (1 : ℝ) ≤ (N₀ : ℝ) + 1 := by linarith
    exact div_nonneg (Real.log_nonneg h1) (Real.rpow_nonneg (by linarith) _)
  have hmax_nn : 0 ≤ (1 / 5 : ℝ) * (((k - 1) * X + 1) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
    have : 0 ≤ (k - 1) * X + 1 := by
      have : 0 ≤ (k - 1) * X := mul_nonneg (by linarith) hX_pos.le
      linarith
    positivity
  refine habel.trans ((mul_le_mul hw1_le hmax_le (by positivity) (hw1_nn.trans hw1_le)).trans_eq ?_)
  have hW_sqrt : W ^ (1 / 2 : ℝ) =
      (Real.sqrt 2 * Real.sqrt Real.pi * k * X) / t ^ (1 / 2 : ℝ) := by
    dsimp [W]
    rw [Real.div_rpow (by positivity) ht_pos.le,
      Real.mul_rpow (by positivity) (sq_nonneg X),
      Real.mul_rpow (by positivity) (sq_nonneg k),
      Real.mul_rpow (by norm_num) hpi_pos.le,
      ← Real.sqrt_eq_rpow 2, ← Real.sqrt_eq_rpow Real.pi,
      ← Real.rpow_natCast k 2, ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast X 2, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hsqpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
  have hsq2pi : Real.sqrt 2 * Real.sqrt Real.pi = Real.sqrt (2 * Real.pi) :=
    (Real.sqrt_mul (by norm_num) Real.pi).symm
  have ht_sq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
    rw [← Real.rpow_add ht_pos]; norm_num
  have hX12 : X = X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hX_pos]; norm_num
  have hX32 : X ^ (3 / 2 : ℝ) = X * X ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hX_pos, Real.rpow_one]
  have hX52 : X ^ (5 / 2 : ℝ) = X ^ 2 * X ^ (1 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 2 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hX_pos,
      Real.rpow_two]
  have hX_ne : X ≠ 0 := hX_pos.ne'
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  have ht12_ne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
  have hX12_ne : X ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
  have hX32_ne : X ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
  have hX52_ne : X ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
  have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  dsimp [V]
  rw [hW_sqrt]
  have heq1 : (Real.log X / X ^ (1 / 2 : ℝ)) *
      (((k - 1) * X * t / (2 * Real.pi * X ^ 2)) *
        (8 * (Real.sqrt 2 * Real.sqrt Real.pi * k * X) / t ^ (1 / 2 : ℝ))) =
      (4 * Real.sqrt 2 * k * (k - 1) * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
        (Real.log X / X ^ (1 / 2 : ℝ)) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]
    calc (Real.log X * (((k - 1) * X * t) *
            (8 * (Real.sqrt 2 * Real.sqrt Real.pi * k * X)))) *
          (Real.sqrt Real.pi * X ^ (1 / 2 : ℝ))
        = 8 * Real.sqrt 2 * k * (k - 1) * Real.log X * X ^ 2 * t *
            (Real.sqrt Real.pi * Real.sqrt Real.pi) * X ^ (1 / 2 : ℝ) := by ring
      _ = 8 * Real.sqrt 2 * k * (k - 1) * Real.log X * X ^ 2 *
            (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.pi * X ^ (1 / 2 : ℝ) := by
            rw [hsqpi_sq, ht_sq]
      _ = (4 * Real.sqrt 2 * k * (k - 1) * t ^ (1 / 2 : ℝ) * Real.log X) *
            (X ^ (1 / 2 : ℝ) * (2 * Real.pi * X ^ 2 * t ^ (1 / 2 : ℝ))) := by ring
  have heq2 : (Real.log X / X ^ (1 / 2 : ℝ)) *
      ((t / (2 * Real.pi * X ^ 2)) *
        (8 * (Real.sqrt 2 * Real.sqrt Real.pi * k * X) / t ^ (1 / 2 : ℝ))) =
      (4 * Real.sqrt 2 * k * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
        (Real.log X / X ^ (3 / 2 : ℝ)) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity), hX32]
    calc (Real.log X * (t * (8 * (Real.sqrt 2 * Real.sqrt Real.pi * k * X)))) *
          (Real.sqrt Real.pi * (X * X ^ (1 / 2 : ℝ)))
        = 8 * Real.sqrt 2 * k * Real.log X * X ^ 2 *
            (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) *
            (Real.sqrt Real.pi * Real.sqrt Real.pi) * X ^ (1 / 2 : ℝ) := by
            rw [ht_sq]; ring
      _ = 8 * Real.sqrt 2 * k * Real.log X * X ^ 2 *
            (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.pi * X ^ (1 / 2 : ℝ) := by
            rw [hsqpi_sq]
      _ = (4 * Real.sqrt 2 * k * t ^ (1 / 2 : ℝ) * Real.log X) *
            (X ^ (1 / 2 : ℝ) * (2 * Real.pi * X ^ 2 * t ^ (1 / 2 : ℝ))) := by ring
  have heq3 : (Real.log X / X ^ (1 / 2 : ℝ)) *
      ((8 * (Real.sqrt 2 * Real.sqrt Real.pi * k * X)) / t ^ (1 / 2 : ℝ)) =
      (8 * Real.sqrt (2 * Real.pi) * k) / t ^ (1 / 2 : ℝ) *
        (X ^ (1 / 2 : ℝ) * Real.log X) := by
    rw [← hsq2pi]
    have hX12_div : X / X ^ (1 / 2 : ℝ) = X ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [hX12]
      field_simp [hX12_ne]
    calc (Real.log X / X ^ (1 / 2 : ℝ)) *
          ((8 * (Real.sqrt 2 * Real.sqrt Real.pi * k * X)) / t ^ (1 / 2 : ℝ))
        = (8 * (Real.sqrt 2 * Real.sqrt Real.pi) * k) / t ^ (1 / 2 : ℝ) *
            ((X / X ^ (1 / 2 : ℝ)) * Real.log X) := by ring
      _ = (8 * (Real.sqrt 2 * Real.sqrt Real.pi) * k) / t ^ (1 / 2 : ℝ) *
            (X ^ (1 / 2 : ℝ) * Real.log X) := by rw [hX12_div]
  have heq4 : (Real.log X / X ^ (1 / 2 : ℝ)) *
      (15 * ((k - 1) * X * t / (2 * Real.pi * X ^ 2))) =
      (15 * (k - 1) * t) / (2 * Real.pi) * (Real.log X / X ^ (3 / 2 : ℝ)) := by
    rw [hX32]
    field_simp [hX12_ne, hpi_ne, hX_ne]
  have heq5 : (Real.log X / X ^ (1 / 2 : ℝ)) *
      (15 * (t / (2 * Real.pi * X ^ 2))) =
      (15 * t) / (2 * Real.pi) * (Real.log X / X ^ (5 / 2 : ℝ)) := by
    rw [hX52]
    field_simp [hX12_ne, hpi_ne, hX_ne]
  calc (Real.log X / X ^ (1 / 2 : ℝ)) *
        ((1 / 5 : ℝ) * (((k - 1) * X + 1) / (2 * Real.pi * X ^ 2 / t) + 1) *
          (8 * ((Real.sqrt 2 * Real.sqrt Real.pi * k * X) / t ^ (1 / 2 : ℝ)) + 15))
      = (1 / 5 : ℝ) *
          ((Real.log X / X ^ (1 / 2 : ℝ)) *
              (((k - 1) * X * t / (2 * Real.pi * X ^ 2)) *
                (8 * (Real.sqrt 2 * Real.sqrt Real.pi * k * X) / t ^ (1 / 2 : ℝ))) +
            (Real.log X / X ^ (1 / 2 : ℝ)) *
              ((t / (2 * Real.pi * X ^ 2)) *
                (8 * (Real.sqrt 2 * Real.sqrt Real.pi * k * X) / t ^ (1 / 2 : ℝ))) +
            (Real.log X / X ^ (1 / 2 : ℝ)) *
              ((8 * (Real.sqrt 2 * Real.sqrt Real.pi * k * X)) / t ^ (1 / 2 : ℝ)) +
            (Real.log X / X ^ (1 / 2 : ℝ)) *
              (15 * ((k - 1) * X * t / (2 * Real.pi * X ^ 2))) +
            (Real.log X / X ^ (1 / 2 : ℝ)) *
              (15 * (t / (2 * Real.pi * X ^ 2))) +
            15 * (Real.log X / X ^ (1 / 2 : ℝ))) := by
          field_simp [hX12_ne, hpi_ne, hX_ne, ht_ne, ht12_ne]
          ring
    _ = (1 / 5 : ℝ) *
          ((4 * Real.sqrt 2 * k * (k - 1) * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
              (Real.log X / X ^ (1 / 2 : ℝ)) +
            (4 * Real.sqrt 2 * k * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
              (Real.log X / X ^ (3 / 2 : ℝ)) +
            (8 * Real.sqrt (2 * Real.pi) * k) / t ^ (1 / 2 : ℝ) *
              (X ^ (1 / 2 : ℝ) * Real.log X) +
            (15 * (k - 1) * t) / (2 * Real.pi) * (Real.log X / X ^ (3 / 2 : ℝ)) +
            (15 * t) / (2 * Real.pi) * (Real.log X / X ^ (5 / 2 : ℝ)) +
            15 * (Real.log X / X ^ (1 / 2 : ℝ))) := by
          rw [heq1, heq2, heq3, heq4, heq5]

/-! ### Main Theorem of Section 4.1 (Lemma 4.2) -/

/-- **Lemma 4.2** (`\label{lemma4.2}`, Eqs. `\label{100}`, `\label{12}`–`\label{15}`,
lines 410–465): for `1 < k`, `exp 3 ≤ t₁`, and `exp 3 ≤ t`,
`‖∑_{t^{2/3} < n ≤ t} (log n) / n^{1/2 + i t}‖` satisfies the 11-term bound in
`constC1`..`constC11`. -/
theorem lemma4_2 {t k t₁ : ℝ} (hk : 1 < k) (ht₁ : Real.exp 3 ≤ t₁) (ht : Real.exp 3 ≤ t) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      constC1 k * t ^ (1 / 6 : ℝ) * Real.log t +
      constC2 k * t ^ (1 / 6 : ℝ) +
      constC3 k * Real.log t +
      constC4 k t₁ +
      constC5 k * t ^ (-(1 / 6 : ℝ)) +
      constC6 k * t ^ (-(1 / 2 : ℝ)) +
      constC7 k * t ^ (-(1 / 3 : ℝ)) +
      constC8 k * t ^ (-(2 / 3 : ℝ)) +
      constC9 k * t ^ (-(2 / 3 : ℝ)) * Real.log t +
      constC10 k * t ^ (-(1 / 2 : ℝ)) * Real.log t +
      constC11 k * t ^ (-(1 / 3 : ℝ)) * Real.log t := by
  intro s
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 3) ht
  have ht_ge1 : 1 ≤ t := (Real.one_le_exp (by norm_num)).trans ht
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht_ge1
  have hlogk_pos : 0 < Real.log k := Real.log_pos hk
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11⟩ :=
    constC_nonneg (t₁ := t₁) hk
  by_cases ht_small : t ≤ t₁
  · have ht₁_ge_e2 : Real.exp 2 ≤ t₁ :=
      (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 3)).trans ht₁
    have hsub : Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊ ⊆ Finset.Icc 1 ⌊t₁⌋₊ := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [Finset.mem_Icc]
      exact ⟨by omega, hn.2.trans (Nat.floor_le_floor ht_small)⟩
    have htri : ‖∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        ∑ n ∈ Finset.Icc 1 ⌊t₁⌋₊, Real.log n / Real.sqrt n := by
      calc ‖∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖
          ≤ ∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊,
              ‖(Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, Real.log n / Real.sqrt n := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              rw [Finset.mem_Ioc] at hn
              have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
              have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Real.log_nonneg hn1),
                ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
              have hre : (-s).re = -(1 / 2 : ℝ) := by simp [s]
              rw [hre, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊t₁⌋₊, Real.log n / Real.sqrt n :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦
                div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hn).1))
                  (Real.sqrt_nonneg _)
    have hlow_sum : ∑ n ∈ Finset.Icc 1 ⌊t₁⌋₊, Real.log n / Real.sqrt n ≤
        2 * t₁ ^ (1 / 2 : ℝ) * Real.log t₁ - 4 * t₁ ^ (1 / 2 : ℝ) + 4.499 := by
      have h0 := norm_sum_Icc_one_floor_le ht₁_ge_e2 0
      dsimp only at h0
      have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊t₁⌋₊,
          (Real.log n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) =
          ((∑ n ∈ Finset.Icc 1 ⌊t₁⌋₊, Real.log n / Real.sqrt n : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
        rw [← Complex.ofReal_natCast,
          show -((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by simp,
          ← Complex.ofReal_cpow hn_pos.le, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow,
          div_eq_mul_inv, Complex.ofReal_mul]
      have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊t₁⌋₊, Real.log n / Real.sqrt n :=
        Finset.sum_nonneg fun n hn ↦
          div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hn).1))
            (Real.sqrt_nonneg _)
      rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at h0
      exact h0
    have hc4_ge : 2 * t₁ ^ (1 / 2 : ℝ) * Real.log t₁ - 4 * t₁ ^ (1 / 2 : ℝ) + 4.499 ≤
        constC4 k t₁ := by
      dsimp [constC4]
      have hk1 : 0 < k - 1 := by linarith
      have h1 : 0 ≤ (3 * (k - 1) * k ^ (3 / 2 : ℝ) * Real.log k) /
          (2 * Real.pi * (k ^ (3 / 2 : ℝ) - 1) ^ 2) := by
        have : 0 < k ^ (3 / 2 : ℝ) - 1 := by
          linarith [Real.one_lt_rpow hk (by norm_num : (0 : ℝ) < 3 / 2)]
        positivity
      have h2 : 2 * t₁ ^ (1 / 2 : ℝ) * Real.log t₁ - 4 * t₁ ^ (1 / 2 : ℝ) + 4.499 ≤
          max 0 (2 * t₁ ^ (1 / 2 : ℝ) * (Real.log t₁ - 2) + 4.499) := by
        have heq : 2 * t₁ ^ (1 / 2 : ℝ) * Real.log t₁ - 4 * t₁ ^ (1 / 2 : ℝ) + 4.499 =
            2 * t₁ ^ (1 / 2 : ℝ) * (Real.log t₁ - 2) + 4.499 := by ring
        rw [heq]
        exact le_max_right 0 _
      linarith
    have hother_nn : 0 ≤
        constC1 k * t ^ (1 / 6 : ℝ) * Real.log t +
        constC2 k * t ^ (1 / 6 : ℝ) +
        constC3 k * Real.log t +
        constC5 k * t ^ (-(1 / 6 : ℝ)) +
        constC6 k * t ^ (-(1 / 2 : ℝ)) +
        constC7 k * t ^ (-(1 / 3 : ℝ)) +
        constC8 k * t ^ (-(2 / 3 : ℝ)) +
        constC9 k * t ^ (-(2 / 3 : ℝ)) * Real.log t +
        constC10 k * t ^ (-(1 / 2 : ℝ)) * Real.log t +
        constC11 k * t ^ (-(1 / 3 : ℝ)) * Real.log t := by
      have t1 := mul_nonneg (mul_nonneg hc1 (Real.rpow_nonneg ht_pos.le (1 / 6 : ℝ))) hlogt_nn
      have t2 := mul_nonneg hc2 (Real.rpow_nonneg ht_pos.le (1 / 6 : ℝ))
      have t3 := mul_nonneg hc3 hlogt_nn
      have t5 := mul_nonneg hc5 (Real.rpow_nonneg ht_pos.le (-(1 / 6 : ℝ)))
      have t6 := mul_nonneg hc6 (Real.rpow_nonneg ht_pos.le (-(1 / 2 : ℝ)))
      have t7 := mul_nonneg hc7 (Real.rpow_nonneg ht_pos.le (-(1 / 3 : ℝ)))
      have t8 := mul_nonneg hc8 (Real.rpow_nonneg ht_pos.le (-(2 / 3 : ℝ)))
      have t9 := mul_nonneg (mul_nonneg hc9 (Real.rpow_nonneg ht_pos.le (-(2 / 3 : ℝ)))) hlogt_nn
      have t10 := mul_nonneg (mul_nonneg hc10 (Real.rpow_nonneg ht_pos.le (-(1 / 2 : ℝ)))) hlogt_nn
      have t11 := mul_nonneg (mul_nonneg hc11 (Real.rpow_nonneg ht_pos.le (-(1 / 3 : ℝ)))) hlogt_nn
      linarith
    linarith
  push Not at ht_small
  let J : ℕ := ⌊Real.log t / (3 * Real.log k)⌋₊ + 1
  have hJ_pos : 1 ≤ J := Nat.succ_pos _
  let X : ℕ → ℝ := fun j ↦ k ^ j * t ^ (2 / 3 : ℝ)
  have hX_mono : Monotone X := fun i j hij ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk.le hij) (Real.rpow_nonneg ht_pos.le _)
  have hX_Jm1_le : X (J - 1) ≤ t := by
    dsimp [X]
    have hsub : J - 1 = ⌊Real.log t / (3 * Real.log k)⌋₊ := Nat.add_sub_cancel _ 1
    rw [hsub]
    have hfl_le : (⌊Real.log t / (3 * Real.log k)⌋₊ : ℝ) ≤ Real.log t / (3 * Real.log k) :=
      Nat.floor_le (by positivity)
    rw [← Real.rpow_natCast k, Real.rpow_def_of_pos hk_pos, Real.rpow_def_of_pos ht_pos,
      ← Real.exp_add]
    calc Real.exp (Real.log k * (⌊Real.log t / (3 * Real.log k)⌋₊ : ℝ) + Real.log t * (2 / 3 : ℝ))
        ≤ Real.exp (Real.log k * (Real.log t / (3 * Real.log k)) + Real.log t * (2 / 3 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hfl_le hlogk_pos.le
            linarith
      _ = Real.exp (Real.log t) := by
            congr 1; field_simp [hlogk_pos.ne']; ring
      _ = t := Real.exp_log ht_pos
  have ht_lt_XJ : t < X J := by
    dsimp [X]
    have hJ_gt : Real.log t / (3 * Real.log k) < (J : ℝ) := by
      dsimp [J]; push_cast; exact Nat.lt_floor_add_one _
    rw [← Real.rpow_natCast k, Real.rpow_def_of_pos hk_pos, Real.rpow_def_of_pos ht_pos,
      ← Real.exp_add]
    calc t = Real.exp (Real.log t) := (Real.exp_log ht_pos).symm
      _ < Real.exp (Real.log k * (J : ℝ) + Real.log t * (2 / 3 : ℝ)) := by
            refine Real.exp_lt_exp.mpr ?_
            have h1 := mul_lt_mul_of_pos_left hJ_gt hlogk_pos
            have h2 : Real.log k * (Real.log t / (3 * Real.log k)) = (1 / 3 : ℝ) * Real.log t := by
              field_simp [hlogk_pos.ne']
            linarith
  let N : ℕ → ℕ := fun j ↦ if j < J then ⌊X j⌋₊ else ⌊t⌋₊
  have hN0_eq : N 0 = ⌊t ^ (2 / 3 : ℝ)⌋₊ := by
    simp [N, X]
  have hNJ_eq : N J = ⌊t⌋₊ := by simp [N]
  have hN_mono : Monotone N := by
    intro i j hij
    dsimp [N]
    split_ifs with hi hj hj
    · exact Nat.floor_le_floor (hX_mono hij)
    · exact Nat.floor_le_floor ((hX_mono (by omega : i ≤ J - 1)).trans hX_Jm1_le)
    · omega
    · exact le_rfl
  have hpart : ∀ M : ℕ,
      (∑ n ∈ Finset.Ioc (N 0) (N M), (Real.log n : ℂ) * (n : ℂ) ^ (-s)) =
        ∑ j ∈ Finset.Icc 1 M,
          ∑ n ∈ Finset.Ioc (N (j - 1)) (N j), (Real.log n : ℂ) * (n : ℂ) ^ (-s) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : M + 1 ∉ Finset.Icc 1 M := by simp [Finset.mem_Icc]
      have hIoc : Finset.Ioc (N 0) (N (M + 1)) =
          Finset.Ioc (N 0) (N M) ∪ Finset.Ioc (N M) (N (M + 1)) := by
        have h0M : N 0 ≤ N M := hN_mono (Nat.zero_le M)
        have hMM1 : N M ≤ N (M + 1) := hN_mono (Nat.le_succ M)
        ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc (N 0) (N M)) (Finset.Ioc (N M) (N (M + 1))) := by
        rw [Finset.disjoint_left]; intro n hn1 hn2
        simp only [Finset.mem_Ioc] at hn1 hn2; omega
      rw [hIcc, Finset.sum_insert hnotmem, Nat.add_sub_cancel, hIoc,
        Finset.sum_union hdisj, ih, add_comm]
  have hblock_bound : ∀ j ∈ Finset.Icc 1 J,
      ‖∑ n ∈ Finset.Ioc (N (j - 1)) (N j), (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        (1 / 5 : ℝ) *
          ((4 * Real.sqrt 2 * k * (k - 1) * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
              (Real.log (X (j - 1)) / (X (j - 1)) ^ (1 / 2 : ℝ)) +
            (4 * Real.sqrt 2 * k * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
              (Real.log (X (j - 1)) / (X (j - 1)) ^ (3 / 2 : ℝ)) +
            (8 * Real.sqrt (2 * Real.pi) * k) / t ^ (1 / 2 : ℝ) *
              ((X (j - 1)) ^ (1 / 2 : ℝ) * Real.log (X (j - 1))) +
            (15 * (k - 1) * t) / (2 * Real.pi) *
              (Real.log (X (j - 1)) / (X (j - 1)) ^ (3 / 2 : ℝ)) +
            (15 * t) / (2 * Real.pi) *
              (Real.log (X (j - 1)) / (X (j - 1)) ^ (5 / 2 : ℝ)) +
            15 * (Real.log (X (j - 1)) / (X (j - 1)) ^ (1 / 2 : ℝ))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hX_lo : t ^ (2 / 3 : ℝ) ≤ X (j - 1) := by
      have h0 := hX_mono (Nat.zero_le (j - 1))
      simpa [X] using h0
    have hX_pos : 0 < X (j - 1) := lt_of_lt_of_le (Real.rpow_pos_of_pos ht_pos _) hX_lo
    have hX_ge1 : 1 ≤ X (j - 1) := (Real.one_le_rpow ht_ge1 (by norm_num)).trans hX_lo
    have hXj_eq : X j = k * X (j - 1) := by
      dsimp [X]
      have hj_eq : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj_eq, pow_succ']
      ring
    have hN_le : N (j - 1) ≤ N j := hN_mono (by omega)
    rcases eq_or_lt_of_le hN_le with hN_eq | hN_lt
    · rw [hN_eq, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      have hlogX_nn : 0 ≤ Real.log (X (j - 1)) := Real.log_nonneg hX_ge1
      have hk1 : 0 < k - 1 := by linarith
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    · rcases hj with ⟨hj1, hjJ⟩
      have hN_jm1 : N (j - 1) = ⌊X (j - 1)⌋₊ := by
        dsimp [N]
        split_ifs with h
        · rfl
        · exact False.elim (h (by omega))
      have hN_jm1_lt : X (j - 1) < (N (j - 1) : ℝ) + 1 := by
        rw [hN_jm1]; exact Nat.lt_floor_add_one _
      have hN_j_le : (N j : ℝ) ≤ k * X (j - 1) := by
        dsimp [N]
        split_ifs with hlt
        · exact (Nat.floor_le (by positivity)).trans hXj_eq.le
        · have hj_eq : j = J := by omega
          subst hj_eq
          exact (Nat.floor_le ht_pos.le).trans (ht_lt_XJ.le.trans hXj_eq.le)
      exact dyadic_block_bound_lemma4_2 hk ht hX_lo hN_jm1_lt hN_j_le hN_lt
  have hsum_J : ‖∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      (1 / 5 : ℝ) *
        ((4 * Real.sqrt 2 * k * (k - 1) * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
            (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (1 / 2 : ℝ)) +
          (4 * Real.sqrt 2 * k * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
            (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (3 / 2 : ℝ)) +
          (8 * Real.sqrt (2 * Real.pi) * k) / t ^ (1 / 2 : ℝ) *
            (∑ j ∈ Finset.Icc 1 J, (X (j - 1)) ^ (1 / 2 : ℝ) * Real.log (X (j - 1))) +
          (15 * (k - 1) * t) / (2 * Real.pi) *
            (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (3 / 2 : ℝ)) +
          (15 * t) / (2 * Real.pi) *
            (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (5 / 2 : ℝ)) +
          15 * (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (1 / 2 : ℝ))) := by
    rw [← hN0_eq, ← hNJ_eq, hpart J]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hblock_bound).trans_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs12 := sum_dyadic_log_div_rpow_le hk ht_ge1 (by norm_num : (0 : ℝ) < 1 / 2) J
  have hs32 := sum_dyadic_log_div_rpow_le hk ht_ge1 (by norm_num : (0 : ℝ) < 3 / 2) J
  have hs52 := sum_dyadic_log_div_rpow_le hk ht_ge1 (by norm_num : (0 : ℝ) < 5 / 2) J
  have hm1 := sum_dyadic_rpow_half_mul_log_le hk ht_ge1 J hX_Jm1_le
  have hk1_pos : 0 < k - 1 := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk12_ne : k ^ (1 / 2 : ℝ) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow hk (by norm_num))).ne'
  have hk32_ne : k ^ (3 / 2 : ℝ) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow hk (by norm_num))).ne'
  have hk52_ne : k ^ (5 / 2 : ℝ) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow hk (by norm_num))).ne'
  have hp1 : (1 / 5 : ℝ) * ((4 * Real.sqrt 2 * k * (k - 1) * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
      (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (1 / 2 : ℝ))) ≤
      constC1 k * t ^ (1 / 6 : ℝ) * Real.log t + constC2 k * t ^ (1 / 6 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs12 (by positivity)) (by norm_num)).trans_eq ?_
    have ht_exp : t ^ (1 / 2 : ℝ) * t ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ)) = t ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have hk_exp : k * k ^ (1 / 2 : ℝ) = k ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one k]
      rw [← Real.rpow_add hk_pos]; norm_num
    dsimp [constC1, constC2]
    calc (1 / 5 : ℝ) * ((4 * Real.sqrt 2 * k * (k - 1) * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
          (t ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ)) *
            ((2 / 3 : ℝ) * (k ^ (1 / 2 : ℝ) / (k ^ (1 / 2 : ℝ) - 1)) * Real.log t +
              Real.log k * (k ^ (1 / 2 : ℝ) / (k ^ (1 / 2 : ℝ) - 1) ^ 2))))
        = (t ^ (1 / 2 : ℝ) * t ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ))) *
            ((8 * Real.sqrt 2 * (k * k ^ (1 / 2 : ℝ)) * (k - 1)) /
              (15 * Real.sqrt Real.pi * (k ^ (1 / 2 : ℝ) - 1)) * Real.log t +
            (4 * Real.sqrt 2 * (k * k ^ (1 / 2 : ℝ)) * (k - 1) * Real.log k) /
              (5 * Real.sqrt Real.pi * (k ^ (1 / 2 : ℝ) - 1) ^ 2)) := by
            field_simp [hpi_pos.ne', hk12_ne]
            ring
      _ = (8 * Real.sqrt 2 * k ^ (3 / 2 : ℝ) * (k - 1)) /
            (15 * Real.sqrt Real.pi * (k ^ (1 / 2 : ℝ) - 1)) * t ^ (1 / 6 : ℝ) * Real.log t +
          (4 * Real.sqrt 2 * k ^ (3 / 2 : ℝ) * (k - 1) * Real.log k) /
            (5 * Real.sqrt Real.pi * (k ^ (1 / 2 : ℝ) - 1) ^ 2) * t ^ (1 / 6 : ℝ) := by
          rw [ht_exp, hk_exp]; ring
  have hp2 : (1 / 5 : ℝ) * ((4 * Real.sqrt 2 * k * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
      (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (3 / 2 : ℝ))) ≤
      constC10 k * t ^ (-(1 / 2 : ℝ)) * Real.log t + constC6 k * t ^ (-(1 / 2 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs32 (by positivity)) (by norm_num)).trans_eq ?_
    have ht_exp : t ^ (1 / 2 : ℝ) * t ^ (-(2 / 3 : ℝ) * (3 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have hk_exp : k * k ^ (3 / 2 : ℝ) = k ^ (5 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one k]
      rw [← Real.rpow_add hk_pos]; norm_num
    dsimp [constC10, constC6]
    calc (1 / 5 : ℝ) * ((4 * Real.sqrt 2 * k * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
          (t ^ (-(2 / 3 : ℝ) * (3 / 2 : ℝ)) *
            ((2 / 3 : ℝ) * (k ^ (3 / 2 : ℝ) / (k ^ (3 / 2 : ℝ) - 1)) * Real.log t +
              Real.log k * (k ^ (3 / 2 : ℝ) / (k ^ (3 / 2 : ℝ) - 1) ^ 2))))
        = (t ^ (1 / 2 : ℝ) * t ^ (-(2 / 3 : ℝ) * (3 / 2 : ℝ))) *
            ((8 * Real.sqrt 2 * (k * k ^ (3 / 2 : ℝ))) /
              (15 * Real.sqrt Real.pi * (k ^ (3 / 2 : ℝ) - 1)) * Real.log t +
            (4 * Real.sqrt 2 * (k * k ^ (3 / 2 : ℝ)) * Real.log k) /
              (5 * Real.sqrt Real.pi * (k ^ (3 / 2 : ℝ) - 1) ^ 2)) := by
            field_simp [hpi_pos.ne', hk32_ne]
            ring
      _ = (8 * Real.sqrt 2 * k ^ (5 / 2 : ℝ)) /
            (15 * Real.sqrt Real.pi * (k ^ (3 / 2 : ℝ) - 1)) * t ^ (-(1 / 2 : ℝ)) * Real.log t +
          (4 * Real.sqrt 2 * k ^ (5 / 2 : ℝ) * Real.log k) /
            (5 * Real.sqrt Real.pi * (k ^ (3 / 2 : ℝ) - 1) ^ 2) * t ^ (-(1 / 2 : ℝ)) := by
          rw [ht_exp, hk_exp]; ring
  have hp3 : (1 / 5 : ℝ) * ((8 * Real.sqrt (2 * Real.pi) * k) / t ^ (1 / 2 : ℝ) *
      (∑ j ∈ Finset.Icc 1 J, (X (j - 1)) ^ (1 / 2 : ℝ) * Real.log (X (j - 1)))) ≤
      (8 * Real.sqrt (2 * Real.pi) * k ^ (3 / 2 : ℝ)) / (5 * (k ^ (1 / 2 : ℝ) - 1)) *
        Real.log t := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm1 (by positivity)) (by norm_num)).trans_eq ?_
    have hk_exp : k * k ^ (1 / 2 : ℝ) = k ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one k]
      rw [← Real.rpow_add hk_pos]; norm_num
    have ht12_ne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    calc (1 / 5 : ℝ) * ((8 * Real.sqrt (2 * Real.pi) * k) / t ^ (1 / 2 : ℝ) *
          ((k ^ (1 / 2 : ℝ) / (k ^ (1 / 2 : ℝ) - 1)) * t ^ (1 / 2 : ℝ) * Real.log t))
        = (8 * Real.sqrt (2 * Real.pi) * (k * k ^ (1 / 2 : ℝ))) /
            (5 * (k ^ (1 / 2 : ℝ) - 1)) *
            (t ^ (1 / 2 : ℝ) / t ^ (1 / 2 : ℝ)) * Real.log t := by
            field_simp [hk12_ne]
      _ = (8 * Real.sqrt (2 * Real.pi) * k ^ (3 / 2 : ℝ)) / (5 * (k ^ (1 / 2 : ℝ) - 1)) *
            Real.log t := by rw [hk_exp, div_self ht12_ne, mul_one]
  have hp4 : (1 / 5 : ℝ) * ((15 * (k - 1) * t) / (2 * Real.pi) *
      (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (3 / 2 : ℝ))) ≤
      ((k - 1) * k ^ (3 / 2 : ℝ)) / (Real.pi * (k ^ (3 / 2 : ℝ) - 1)) * Real.log t +
      (3 * (k - 1) * k ^ (3 / 2 : ℝ) * Real.log k) /
        (2 * Real.pi * (k ^ (3 / 2 : ℝ) - 1) ^ 2) := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs32 (by positivity)) (by norm_num)).trans_eq ?_
    have ht_exp : t * t ^ (-(2 / 3 : ℝ) * (3 / 2 : ℝ)) = 1 := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos]; norm_num
    calc (1 / 5 : ℝ) * ((15 * (k - 1) * t) / (2 * Real.pi) *
          (t ^ (-(2 / 3 : ℝ) * (3 / 2 : ℝ)) *
            ((2 / 3 : ℝ) * (k ^ (3 / 2 : ℝ) / (k ^ (3 / 2 : ℝ) - 1)) * Real.log t +
              Real.log k * (k ^ (3 / 2 : ℝ) / (k ^ (3 / 2 : ℝ) - 1) ^ 2))))
        = (t * t ^ (-(2 / 3 : ℝ) * (3 / 2 : ℝ))) *
            (((k - 1) * k ^ (3 / 2 : ℝ)) / (Real.pi * (k ^ (3 / 2 : ℝ) - 1)) * Real.log t +
            (3 * (k - 1) * k ^ (3 / 2 : ℝ) * Real.log k) /
              (2 * Real.pi * (k ^ (3 / 2 : ℝ) - 1) ^ 2)) := by
            field_simp [hpi_pos.ne', hk32_ne]
            ring
      _ = ((k - 1) * k ^ (3 / 2 : ℝ)) / (Real.pi * (k ^ (3 / 2 : ℝ) - 1)) * Real.log t +
          (3 * (k - 1) * k ^ (3 / 2 : ℝ) * Real.log k) /
            (2 * Real.pi * (k ^ (3 / 2 : ℝ) - 1) ^ 2) := by rw [ht_exp, one_mul]
  have hp5 : (1 / 5 : ℝ) * ((15 * t) / (2 * Real.pi) *
      (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (5 / 2 : ℝ))) ≤
      constC9 k * t ^ (-(2 / 3 : ℝ)) * Real.log t + constC8 k * t ^ (-(2 / 3 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs52 (by positivity)) (by norm_num)).trans_eq ?_
    have ht_exp : t * t ^ (-(2 / 3 : ℝ) * (5 / 2 : ℝ)) = t ^ (-(2 / 3 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos]; norm_num
    dsimp [constC9, constC8]
    calc (1 / 5 : ℝ) * ((15 * t) / (2 * Real.pi) *
          (t ^ (-(2 / 3 : ℝ) * (5 / 2 : ℝ)) *
            ((2 / 3 : ℝ) * (k ^ (5 / 2 : ℝ) / (k ^ (5 / 2 : ℝ) - 1)) * Real.log t +
              Real.log k * (k ^ (5 / 2 : ℝ) / (k ^ (5 / 2 : ℝ) - 1) ^ 2))))
        = (t * t ^ (-(2 / 3 : ℝ) * (5 / 2 : ℝ))) *
            (k ^ (5 / 2 : ℝ) / (Real.pi * (k ^ (5 / 2 : ℝ) - 1)) * Real.log t +
            (3 * k ^ (5 / 2 : ℝ) * Real.log k) /
              (2 * Real.pi * (k ^ (5 / 2 : ℝ) - 1) ^ 2)) := by
            field_simp [hpi_pos.ne', hk52_ne]
            ring
      _ = k ^ (5 / 2 : ℝ) / (Real.pi * (k ^ (5 / 2 : ℝ) - 1)) * t ^ (-(2 / 3 : ℝ)) * Real.log t +
          (3 * k ^ (5 / 2 : ℝ) * Real.log k) /
            (2 * Real.pi * (k ^ (5 / 2 : ℝ) - 1) ^ 2) * t ^ (-(2 / 3 : ℝ)) := by
          rw [ht_exp]; ring
  have hp6 : (1 / 5 : ℝ) * (15 *
      (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (1 / 2 : ℝ))) ≤
      constC11 k * t ^ (-(1 / 3 : ℝ)) * Real.log t + constC7 k * t ^ (-(1 / 3 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs12 (by norm_num)) (by norm_num)).trans_eq ?_
    have ht_exp : t ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ)) = t ^ (-(1 / 3 : ℝ)) := by norm_num
    dsimp [constC11, constC7]
    calc (1 / 5 : ℝ) * (15 * (t ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ)) *
          ((2 / 3 : ℝ) * (k ^ (1 / 2 : ℝ) / (k ^ (1 / 2 : ℝ) - 1)) * Real.log t +
            Real.log k * (k ^ (1 / 2 : ℝ) / (k ^ (1 / 2 : ℝ) - 1) ^ 2))))
        = t ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ)) *
            ((2 * k ^ (1 / 2 : ℝ)) / (k ^ (1 / 2 : ℝ) - 1) * Real.log t +
            (3 * k ^ (1 / 2 : ℝ) * Real.log k) / (k ^ (1 / 2 : ℝ) - 1) ^ 2) := by ring
      _ = (2 * k ^ (1 / 2 : ℝ)) / (k ^ (1 / 2 : ℝ) - 1) * t ^ (-(1 / 3 : ℝ)) * Real.log t +
          (3 * k ^ (1 / 2 : ℝ) * Real.log k) / (k ^ (1 / 2 : ℝ) - 1) ^ 2 *
            t ^ (-(1 / 3 : ℝ)) := by rw [ht_exp]; ring
  have hc4_extra : (3 * (k - 1) * k ^ (3 / 2 : ℝ) * Real.log k) /
      (2 * Real.pi * (k ^ (3 / 2 : ℝ) - 1) ^ 2) ≤ constC4 k t₁ := by
    dsimp [constC4]
    linarith [le_max_left (0 : ℝ) (2 * t₁ ^ (1 / 2 : ℝ) * (Real.log t₁ - 2) + 4.499)]
  have hc5_eq : constC5 k * t ^ (-(1 / 6 : ℝ)) = 0 := by simp [constC5]
  have hc3_split : constC3 k * Real.log t =
      (8 * Real.sqrt (2 * Real.pi) * k ^ (3 / 2 : ℝ)) / (5 * (k ^ (1 / 2 : ℝ) - 1)) * Real.log t +
      ((k - 1) * k ^ (3 / 2 : ℝ)) / (Real.pi * (k ^ (3 / 2 : ℝ) - 1)) * Real.log t := by
    dsimp [constC3]; ring
  have hdist : (1 / 5 : ℝ) *
      ((4 * Real.sqrt 2 * k * (k - 1) * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
          (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (1 / 2 : ℝ)) +
        (4 * Real.sqrt 2 * k * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
          (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (3 / 2 : ℝ)) +
        (8 * Real.sqrt (2 * Real.pi) * k) / t ^ (1 / 2 : ℝ) *
          (∑ j ∈ Finset.Icc 1 J, (X (j - 1)) ^ (1 / 2 : ℝ) * Real.log (X (j - 1))) +
        (15 * (k - 1) * t) / (2 * Real.pi) *
          (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (3 / 2 : ℝ)) +
        (15 * t) / (2 * Real.pi) *
          (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (5 / 2 : ℝ)) +
        15 * (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (1 / 2 : ℝ))) =
      (1 / 5 : ℝ) * ((4 * Real.sqrt 2 * k * (k - 1) * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
          (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (1 / 2 : ℝ))) +
      (1 / 5 : ℝ) * ((4 * Real.sqrt 2 * k * t ^ (1 / 2 : ℝ)) / Real.sqrt Real.pi *
          (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (3 / 2 : ℝ))) +
      (1 / 5 : ℝ) * ((8 * Real.sqrt (2 * Real.pi) * k) / t ^ (1 / 2 : ℝ) *
          (∑ j ∈ Finset.Icc 1 J, (X (j - 1)) ^ (1 / 2 : ℝ) * Real.log (X (j - 1)))) +
      (1 / 5 : ℝ) * ((15 * (k - 1) * t) / (2 * Real.pi) *
          (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (3 / 2 : ℝ))) +
      (1 / 5 : ℝ) * ((15 * t) / (2 * Real.pi) *
          (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (5 / 2 : ℝ))) +
      (1 / 5 : ℝ) * (15 *
          (∑ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) / (X (j - 1)) ^ (1 / 2 : ℝ))) := by ring
  linarith

end Papers.arxiv_2510_02041
