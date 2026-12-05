module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Mark Schmidt, Christos
   Thrampoulidis, "Implicit Bias of Spectral Descent and Muon on Multiclass Separable Data",
   arXiv:2502.04664 (v1), https://arxiv.org/abs/2502.04664v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04664.NSD

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Implicit Bias of Normalized Momentum Steepest Descent (`arXiv:2502.04664v1`)

Formalizes `AssLR2` verification for polynomial step sizes (`powerLR_satisfies_assLR2`),
Section 5 (`main.tex:436-471`), and Appendix E (`main.tex:1475-1618`) for Normalized Momentum
Steepest Descent (NMD):

## Main declarations

* `powerLR_satisfies_assLR2`: verifies repaired `AssLR2` for `powerLR c a` (`0 < c`, `0 < a ≤ 1`).
* `nmd_first_order_bound_dual`, `nmd_first_order_bound`: first-order alignment bounds.
* `nmd_momentum_entry_bound`: entrywise momentum-to-gradient error bound.
* `nmd_omega_entryL1Norm_bound`: sum-norm momentum discrepancy bound (`t ≥ t₀`).
* `nmd_descent_add`, `nmd_descent`, `nmd_unnormMargin`: NMD loss descent and margin lower bound.
* `nmd_marginGap_general`, `nmd_marginGap_rate`: general and `O((d log t + d n) / t^(1/2))`
  NMD margin-gap convergence theorems.

## Source correspondence

* `main.tex:285-287`: `powerLR_satisfies_assLR2`.
* `lem:first_order_muon` (`main.tex:440-444, 1478-1483`): `nmd_first_order_bound_dual`,
  `nmd_first_order_bound`.
* `lem:first_G_main` (`main.tex:454-458, 1502-1507`): `nmd_momentum_entry_bound`.
* `main.tex:461, 1551`: `nmd_omega_entryL1Norm_bound` (repaired to hold for `t ≥ t₀`).
* `main.tex:1592-1595`: `nmd_descent_add`, `nmd_descent`.
* `lem:NMD_unnormalized_margin` (`main.tex:1580-1587`): `nmd_unnormMargin`.
* `main.tex:466-471, 1601-1618`: `nmd_marginGap_general`, `nmd_marginGap_rate`.

## Formalization Notes

* `AssLR2` uses `η_{t - τ}` rather than the typo `η_{s - τ}` at `main.tex:286`.
* `nmd_omega_entryL1Norm_bound` holds for `t ≥ t₀` rather than all `t ≥ 0` (`main.tex:461, 1551`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_04664

/-! ### 1. Verification of `AssLR2` for Polynomial Schedules (`powerLR`) -/

section PowerLR2

private lemma pow_mul_le_inv_neg_log {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (s : ℕ) :
    (s : ℝ) * q ^ s ≤ 1 / (-Real.log q) := by
  have hL : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have h1 := Real.add_one_le_exp ((s : ℝ) * (-Real.log q))
  have hq_exp : q ^ s = Real.exp (-((s : ℝ) * (-Real.log q))) := by
    rw [show -((s : ℝ) * (-Real.log q)) = (s : ℝ) * Real.log q by ring, mul_comm,
      ← Real.rpow_natCast q s, Real.rpow_def_of_pos hq0]
  have hmul := mul_le_mul_of_nonneg_right (by linarith : (s : ℝ) * (-Real.log q) ≤
    Real.exp ((s : ℝ) * (-Real.log q))) (Real.exp_nonneg (-((s : ℝ) * (-Real.log q))))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hq_exp] at hmul
  exact (le_div_iff₀ hL).mpr (hmul.trans_eq' (by ring))

private lemma sum_Ico_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N M : ℕ) :
    ∑ s ∈ Finset.Ico N M, q ^ s ≤ q ^ N / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  by_cases hNM : N ≤ M
  · have htele : (1 - q) * ∑ s ∈ Finset.Ico N M, q ^ s = q ^ N - q ^ M := by
      rw [Finset.mul_sum]
      have hsub : ∀ s, (1 - q) * q ^ s = q ^ s - q ^ (s + 1) := fun s ↦ by
        rw [pow_succ]; ring
      simp_rw [hsub]
      exact Nat.le_induction (by simp) (fun m hm ih ↦ by
        rw [Finset.sum_Ico_succ_top hm, ih]; ring) M hNM
    exact (le_div_iff₀' h1q).mpr (htele ▸ sub_le_self _ (pow_nonneg hq0 M))
  · rw [Finset.Ico_eq_empty_of_le (not_le.mp hNM).le, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hq0 N) h1q.le

private lemma powerLR_tail_exp_le {c a β c₁ : ℝ} (hc : 0 < c) (ha0 : 0 < a) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc₁ : 0 < c₁) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {t s : ℕ}, s ≤ t →
      β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, powerLR c a (t - τ)) - 1) ≤
        C_K * (Real.sqrt β) ^ s := by
  let η := powerLR c a
  have hη_anti : Antitone η := powerLR_antitone hc.le ha0.le
  have hη_nn : ∀ u, 0 ≤ η u := fun u ↦ powerLR_nonneg hc.le a u
  have hL : (0 : ℝ) < (-Real.log β) / 2 := div_pos (neg_pos.mpr (Real.log_neg hβ0 hβ1)) zero_lt_two
  have htend : Filter.Tendsto (fun u ↦ c₁ * η u) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (powerLR_tendsto c ha0).const_mul c₁
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hL)).exists_forall_of_atTop
  refine ⟨Real.exp (c₁ * (K : ℝ) * η 0), Real.exp_pos _, fun {t s} hst ↦ ?_⟩
  let q := Real.sqrt β
  have hq0 : 0 < q := Real.sqrt_pos.mpr hβ0
  have hsum_bd : c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ) ≤
      c₁ * (K : ℝ) * η 0 + (s : ℝ) * ((-Real.log β) / 2) := by
    let A := (Finset.Icc 1 s).filter fun τ ↦ t - τ < K
    let B := (Finset.Icc 1 s).filter fun τ ↦ ¬ t - τ < K
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 s)
      (fun τ ↦ t - τ < K) (fun τ ↦ η (t - τ))).symm
    have hA_card : A.card ≤ K := by
      simpa only [Finset.card_range] using Finset.card_le_card_of_injOn (fun τ ↦ t - τ)
        (fun τ hτ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hτ).2)
        (fun τ₁ hτ₁ τ₂ hτ₂ h_eq ↦ by
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hτ₁).1).2
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hτ₂).1).2
          dsimp only at h_eq; omega)
    have hA_sum : ∑ τ ∈ A, η (t - τ) ≤ (K : ℝ) * η 0 :=
      (Finset.sum_le_sum fun τ _ ↦ hη_anti (Nat.zero_le _)).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA_card) (hη_nn 0))
    have hB_card : B.card ≤ s :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    have hB_sum : ∑ τ ∈ B, η (t - τ) ≤ (s : ℝ) * η K :=
      (Finset.sum_le_sum fun τ hτ ↦ hη_anti (not_lt.mp (Finset.mem_filter.mp hτ).2)).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB_card) (hη_nn K))
    have hK_bd : c₁ * η K ≤ (-Real.log β) / 2 := (hK K le_rfl).le
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hA_sum hc₁.le)
      (mul_le_mul_of_nonneg_left hB_sum hc₁.le)
    rw [← mul_add, ← hsplit] at hcomb
    exact hcomb.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) s])
  have hβ_exp : β ^ s * Real.exp ((s : ℝ) * ((-Real.log β) / 2)) = q ^ s := by
    have h1 : Real.exp ((-Real.log β) / 2) = q⁻¹ := by
      have hsq : Real.exp ((-Real.log β) / 2) ^ 2 = (q⁻¹) ^ 2 := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
          Real.exp_neg, Real.exp_log hβ0, inv_pow, Real.sq_sqrt hβ0.le]
      exact (sq_eq_sq₀ (Real.exp_pos _).le (inv_pos.mpr hq0).le).mp hsq
    have h2 : Real.exp ((s : ℝ) * ((-Real.log β) / 2)) = (q⁻¹) ^ s := by
      rw [← h1, ← Real.exp_nat_mul]
    rw [h2, ← mul_pow, show β * q⁻¹ = q by
      have hqq : β = q * q := (Real.mul_self_sqrt hβ0.le).symm
      rw [hqq, mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one]]
  calc β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1)
      ≤ β ^ s * Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (pow_nonneg hβ0.le s)
    _ ≤ β ^ s * Real.exp (c₁ * (K : ℝ) * η 0 + (s : ℝ) * ((-Real.log β) / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_bd) (pow_nonneg hβ0.le s)
    _ = Real.exp (c₁ * (K : ℝ) * η 0) * (β ^ s * Real.exp ((s : ℝ) * ((-Real.log β) / 2))) := by
        rw [Real.exp_add]; ring
    _ = Real.exp (c₁ * (K : ℝ) * η 0) * q ^ s := by rw [hβ_exp]

/-- Polynomial learning rates `powerLR c a` (`0 < c`, `0 < a ≤ 1`) satisfy the repaired
exponential-weighted sum condition `AssLR2` (Zhang Lemma C.1, `main.tex:285-287`). -/
theorem powerLR_satisfies_assLR2 {c a : ℝ} (hc : 0 < c) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    AssLR2 (powerLR c a) := by
  classical
  rw [assLR2_iff]
  intro β c₁ hβ0 hβ1 hc₁
  let η := powerLR c a; let q := Real.sqrt β
  have hq0 : 0 < q := Real.sqrt_pos.mpr hβ0
  have hq1 : q < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ1)
  have hLq : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  obtain ⟨C_K, hCK, htail⟩ := powerLR_tail_exp_le hc ha0 hβ0 hβ1 hc₁
  let M₀ := max (3 : ℝ) (4 * c₁ * c)
  have hM₀ : 0 < M₀ := by positivity
  refine ⟨1, 4 * c₁ / ((-Real.log q) * (1 - q)) +
    (C_K / (1 - q)) * (M₀ / (c * (-Real.log q))), Nat.one_pos, by positivity, fun t ht ↦ ?_⟩
  let S_good := (Finset.range (t + 1)).filter fun s ↦ s ≤ t / 2 ∧ 4 * c₁ * (s : ℝ) * η t ≤ 1
  let S_bad := (Finset.range (t + 1)).filter fun s ↦ ¬ (s ≤ t / 2 ∧ 4 * c₁ * (s : ℝ) * η t ≤ 1)
  have hgood_bd : ∑ s ∈ S_good, β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1) ≤
      (4 * c₁ / ((-Real.log q) * (1 - q))) * η t := by
    have hterm : ∀ s ∈ S_good,
        β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1) ≤
          (4 * c₁ / (-Real.log q)) * η t * q ^ s := fun s hs ↦ by
      obtain ⟨_, hs_half, hs_sm⟩ := Finset.mem_filter.mp hs
      have hτ_bd : ∀ τ ∈ Finset.Icc 1 s, η (t - τ) ≤ 2 * η t := fun τ hτ ↦ by
        have hτs := (Finset.mem_Icc.mp hτ).2
        have hbase : (t : ℝ) + 2 ≤ 2 * (((t - τ : ℕ) : ℝ) + 2) := by
          exact_mod_cast (by omega : t + 2 ≤ 2 * (t - τ + 2))
        have hpow : ((t : ℝ) + 2) ^ a ≤ 2 * (((t - τ : ℕ) : ℝ) + 2) ^ a := by
          refine (Real.rpow_le_rpow (by positivity) hbase ha0.le).trans ?_
          rw [Real.mul_rpow zero_le_two (by positivity)]
          exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two ha1).trans
            (by rw [Real.rpow_one])) (by positivity)
        have hd1 : 0 < (((t - τ : ℕ) : ℝ) + 2) ^ a := Real.rpow_pos_of_pos (by positivity) a
        have hd2 : 0 < ((t : ℝ) + 2) ^ a := Real.rpow_pos_of_pos (by positivity) a
        dsimp only [η]
        rw [powerLR_def, powerLR_def, div_le_iff₀ hd1, show 2 * (c / ((t : ℝ) + 2) ^ a) *
          (((t - τ : ℕ) : ℝ) + 2) ^ a = c * (2 * (((t - τ : ℕ) : ℝ) + 2) ^ a /
          ((t : ℝ) + 2) ^ a) by ring]
        exact le_mul_of_one_le_right hc.le ((one_le_div hd2).mpr hpow)
      let x := c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)
      have hx_nn : 0 ≤ x := mul_nonneg hc₁.le (Finset.sum_nonneg fun τ _ ↦
        powerLR_nonneg hc.le a _)
      have hx_le : x ≤ 2 * c₁ * (s : ℝ) * η t := by
        have hsum := (Finset.sum_le_sum hτ_bd).trans_eq (by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
        exact (mul_le_mul_of_nonneg_left hsum hc₁.le).trans_eq (by ring)
      have hx_half : x ≤ 1 / 2 := hx_le.trans (by linarith)
      have hexp_inv : Real.exp x ≤ 1 / (1 - x) := by
        have h1 : 1 - x ≤ (Real.exp x)⁻¹ := by
          rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
        rw [mul_inv_cancel₀ (Real.exp_ne_zero x)] at hmul
        exact (le_div_iff₀ (by linarith : 0 < 1 - x)).mpr hmul
      have hexp_lin : Real.exp x - 1 ≤ 2 * x := by
        have hpos : 0 < 1 - x := by linarith
        have h1 : Real.exp x - 1 ≤ x / (1 - x) := by
          linarith [hexp_inv, show 1 / (1 - x) - 1 = x / (1 - x) by
            field_simp [hpos.ne']; ring]
        exact h1.trans ((div_le_div_of_nonneg_left hx_nn (by norm_num)
          (by linarith : 1 / 2 ≤ 1 - x)).trans_eq (by ring))
      have hβq : β ^ s = q ^ s * q ^ s := by
        rw [← mul_pow, Real.mul_self_sqrt hβ0.le]
      calc β ^ s * (Real.exp x - 1)
          ≤ β ^ s * (4 * c₁ * (s : ℝ) * η t) :=
            mul_le_mul_of_nonneg_left (hexp_lin.trans (by linarith)) (pow_nonneg hβ0.le s)
        _ = 4 * c₁ * η t * ((s : ℝ) * q ^ s) * q ^ s := by rw [hβq]; ring
        _ ≤ 4 * c₁ * η t * (1 / (-Real.log q)) * q ^ s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_mul_le_inv_neg_log hq0 hq1 s) (mul_nonneg (mul_nonneg (by norm_num) hc₁.le)
              (powerLR_nonneg hc.le a t))) (pow_nonneg hq0.le s)
        _ = (4 * c₁ / (-Real.log q)) * η t * q ^ s := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsum_q : ∑ s ∈ S_good, q ^ s ≤ 1 / (1 - q) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦
        Finset.mem_Ico.mpr ⟨Nat.zero_le s, Finset.mem_range.mp (Finset.mem_filter.mp hs).1⟩)
        fun _ _ _ ↦ pow_nonneg hq0.le _).trans (sum_Ico_pow_le hq0.le hq1 0 (t + 1))).trans_eq
        (by rw [pow_zero])
    exact (mul_le_mul_of_nonneg_left hsum_q (mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
      hc₁.le) hLq.le) (powerLR_nonneg hc.le a t))).trans_eq (by
        dsimp only [η]; field_simp [hLq.ne', h1q.ne'])
  let N := Nat.ceil (((t : ℝ) + 2) ^ a / M₀)
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos (by positivity) a) hM₀)
  have hbad_sub : S_bad ⊆ Finset.Ico N (t + 1) := fun s hs ↦ by
    obtain ⟨hs_rg, hs_not⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr ((div_le_iff₀' hM₀).mpr ?_),
      Finset.mem_range.mp hs_rg⟩
    by_cases hs_half : s ≤ t / 2
    · have hgt : 1 < 4 * c₁ * (s : ℝ) * η t := lt_of_not_ge fun hle ↦ hs_not ⟨hs_half, hle⟩
      dsimp only [η] at hgt; rw [powerLR_def] at hgt
      have ht_pos : 0 < ((t : ℝ) + 2) ^ a := Real.rpow_pos_of_pos (by positivity) a
      rw [show 4 * c₁ * (s : ℝ) * (c / ((t : ℝ) + 2) ^ a) =
        (4 * c₁ * c * (s : ℝ)) / ((t : ℝ) + 2) ^ a by ring, one_lt_div ht_pos] at hgt
      exact hgt.le.trans (mul_le_mul_of_nonneg_right (le_max_right 3 _) (Nat.cast_nonneg s))
    · have ht2_le : (t : ℝ) + 2 ≤ 3 * (s : ℝ) := by
        exact_mod_cast (by omega : t + 2 ≤ 3 * s)
      have hpow_le : ((t : ℝ) + 2) ^ a ≤ (t : ℝ) + 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) t]) ha1).trans_eq
          (Real.rpow_one _)
      exact (hpow_le.trans ht2_le).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ (4 * c₁ * c)) (Nat.cast_nonneg s))
  have hbad_bd : ∑ s ∈ S_bad, β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1) ≤
      ((C_K / (1 - q)) * (M₀ / (c * (-Real.log q)))) * η t := by
    have h1 : ∑ s ∈ S_bad, β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1) ≤
        C_K * ∑ s ∈ Finset.Ico N (t + 1), q ^ s := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun s hs ↦ htail (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_filter.mp hs).1))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun _ _ _ ↦
          mul_nonneg hCK.le (pow_nonneg hq0.le _))
    have hqN : q ^ N ≤ (M₀ / (c * (-Real.log q))) * η t := by
      have hNq := pow_mul_le_inv_neg_log hq0 hq1 N
      have hN_cast : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hprod : q ^ N * ((-Real.log q) * (N : ℝ)) ≤ 1 := by
        calc q ^ N * ((-Real.log q) * (N : ℝ)) = ((N : ℝ) * q ^ N) * (-Real.log q) := by ring
          _ ≤ (1 / (-Real.log q)) * (-Real.log q) := mul_le_mul_of_nonneg_right hNq hLq.le
          _ = 1 := div_mul_cancel₀ 1 hLq.ne'
      have hqN1 : q ^ N ≤ 1 / ((-Real.log q) * (N : ℝ)) :=
        (le_div_iff₀ (mul_pos hLq hN_cast)).mpr hprod
      have hceil := Nat.le_ceil (((t : ℝ) + 2) ^ a / M₀)
      have hdiv_le : 1 / ((-Real.log q) * (N : ℝ)) ≤
          1 / ((-Real.log q) * (((t : ℝ) + 2) ^ a / M₀)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos hLq
          (div_pos (Real.rpow_pos_of_pos (by positivity) a) hM₀))
          (mul_le_mul_of_nonneg_left hceil hLq.le)
      refine hqN1.trans (hdiv_le.trans_eq ?_)
      dsimp only [η]; rw [powerLR_def]
      field_simp [hc.ne', hLq.ne', hM₀.ne',
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (t : ℝ) + 2) a).ne']
    calc ∑ s ∈ S_bad, β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1)
        ≤ C_K * ∑ s ∈ Finset.Ico N (t + 1), q ^ s := h1
      _ ≤ C_K * (q ^ N / (1 - q)) :=
          mul_le_mul_of_nonneg_left (sum_Ico_pow_le hq0.le hq1 N (t + 1)) hCK.le
      _ = (C_K / (1 - q)) * q ^ N := by ring
      _ ≤ (C_K / (1 - q)) * ((M₀ / (c * (-Real.log q))) * η t) :=
          mul_le_mul_of_nonneg_left hqN (div_nonneg hCK.le h1q.le)
      _ = ((C_K / (1 - q)) * (M₀ / (c * (-Real.log q)))) * η t := by ring
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (t + 1))
    (fun s ↦ s ≤ t / 2 ∧ 4 * c₁ * (s : ℝ) * η t ≤ 1)
    (fun s ↦ β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1))
  rw [← hpart]
  linarith [hgood_bd, hbad_bd]

end PowerLR2

/-! ### 2. NMD First-Order Bound, Momentum Error, and Sum-Norm Bound -/

section NMDCore

variable {n k d : ℕ}

/-- First-order NMD dual-norm bound (`lem:first_order_muon`, `main.tex:440-444`). -/
theorem nmd_first_order_bound_dual {data : Dataset n k d} {nk : MatrixNormKind}
    {M Δ W W' : Matrix (Fin k) (Fin d) ℝ} {η : ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hη : 0 ≤ η)
    (hstep : IsSteepestStep nk M Δ) (hup : W' = W - η • Δ) :
    Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data W) (W' - W) ≤
      2 * η * nk.dual.eval (M - ceGrad data W) - η * maxMargin data nk * ceProxy data W := by
  open scoped Matrix.Norms.Frobenius in
  let Ω := M - ceGrad data W
  have hstep_eq : W' - W = -(η • Δ) := by rw [hup]; abel
  have hlin : Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data W) (W' - W) =
      η * Matrix.frobeniusBilin (Fin k) (Fin d) Ω Δ - η * nk.dual.eval M := by
    rw [hstep_eq, show ceGrad data W = M - Ω by dsimp [Ω]; abel, map_neg, map_smul, smul_eq_mul,
      map_sub, LinearMap.sub_apply, isSteepestStep_inner_eq hstep]
    ring
  have hΩΔ : Matrix.frobeniusBilin (Fin k) (Fin d) Ω Δ ≤ nk.dual.eval Ω := by
    rw [← Matrix.matInner_eq_frobeniusBilin]
    exact (nk.isDualNormPair.symm.inner_le Ω Δ).trans (mul_le_of_le_one_right
      (nk.dual.eval_nonneg Ω) (isSteepestStep_norm_le hstep))
  have htri : nk.dual.eval (ceGrad data W) ≤ nk.dual.eval M + nk.dual.eval Ω := by
    have heq : ceGrad data W = M + (-Ω) := by dsimp [Ω]; abel
    rw [heq]
    exact (nk.dual.eval_add_le M (-Ω)).trans (add_le_add le_rfl (nk.dual.eval_neg Ω).le)
  have hmar := mul_le_mul_of_nonneg_left
    (maxMargin_mul_ceProxy_le_dual_ceGrad data nk W hn hk) hη
  nlinarith [mul_le_mul_of_nonneg_left hΩΔ hη, mul_le_mul_of_nonneg_left htri hη]

/-- First-order NMD sum-norm bound (`lem:first_order_muon`, `main.tex:1478-1483`). -/
theorem nmd_first_order_bound {data : Dataset n k d} {nk : MatrixNormKind}
    {M Δ W W' : Matrix (Fin k) (Fin d) ℝ} {η : ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hη : 0 ≤ η)
    (hstep : IsSteepestStep nk M Δ) (hup : W' = W - η • Δ) :
    Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data W) (W' - W) ≤
      2 * η * Matrix.entryL1Norm (M - ceGrad data W) -
        η * maxMargin data nk * ceProxy data W :=
  (nmd_first_order_bound_dual hn hk hη hstep hup).trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (nk.dual_eval_le_entryL1Norm _) (mul_nonneg zero_le_two hη)) _)

private lemma nmdTraj_M_eq_sum {nk : MatrixNormKind}
    {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ} {β₁ : ℝ} {η : ℕ → ℝ}
    {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hW : IsNMDTraj nk gradFn β₁ η W M Δ) (t : ℕ) :
    M t = ∑ τ ∈ Finset.range (t + 1), ((1 - β₁) * β₁ ^ τ) • gradFn (W (t - τ)) := by
  induction t with
  | zero => simp [isNMDTraj_m0 hW]
  | succ t ih =>
    rw [isNMDTraj_m_succ hW t, ih, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun τ _ ↦ by
      rw [smul_smul, pow_succ', Nat.succ_sub_succ_eq_sub]; congr 1; ring) (by simp)

private lemma nmdTraj_M_apply {nk : MatrixNormKind}
    {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ} {β₁ : ℝ} {η : ℕ → ℝ}
    {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hW : IsNMDTraj nk gradFn β₁ η W M Δ)
    (t : ℕ) (c : Fin k) (j : Fin d) :
    M t c j = ∑ τ ∈ Finset.range (t + 1), (1 - β₁) * β₁ ^ τ * gradFn (W (t - τ)) c j := by
  simp [nmdTraj_M_eq_sum hW t, Matrix.sum_apply, smul_eq_mul]

private lemma exists_ne_of_two_le (hk : 2 ≤ k) (c : Fin k) : ∃ c₀ : Fin k, c₀ ≠ c :=
  if h : c.1 = 0 then ⟨⟨1, by omega⟩, fun he ↦ by simp [Fin.ext_iff] at he; omega⟩
  else ⟨⟨0, by omega⟩, fun he ↦ h (congrArg Fin.val he.symm)⟩

private lemma one_sub_ceProb_pos (hk : 2 ≤ k) (data : Dataset n k d)
    (W : Matrix (Fin k) (Fin d) ℝ) (i : Fin n) (c : Fin k) : 0 < 1 - ceProb data W i c := by
  obtain ⟨c₀, hc₀⟩ := exists_ne_of_two_le hk c
  have heq : 1 - ceProb data W i c = ∑ c' ∈ Finset.univ.erase c, ceProb data W i c' := by
    linarith [@sum_ceProb n k d ⟨by omega⟩ data W i, Finset.add_sum_erase Finset.univ
      (ceProb data W i) (Finset.mem_univ c)]
  exact heq ▸ Finset.sum_pos (fun _ _ ↦ ceProb_pos data W i _) ⟨c₀, by simp [hc₀]⟩

private lemma abs_data_h_le {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (i : Fin n) (j : Fin d) : |data.h i j| ≤ B :=
  (Finset.single_le_sum (fun r _ ↦ abs_nonneg (data.h i r)) (Finset.mem_univ j)).trans (by
    simpa only [PiLp.norm_eq_sum (ENNReal.toReal_one ▸ zero_lt_one), ENNReal.toReal_one,
      Real.norm_eq_abs, Real.rpow_one, div_one] using assDataBound_le hB i)

private lemma nmdTraj_logit_sub_norm_le {data : Dataset n k d} {nk : MatrixNormKind} {B β₁ : ℝ}
    {η : ℕ → ℝ} {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hB : AssDataBound data B)
    (hη0 : ∀ u, 0 ≤ η u) (hW : IsNMDTraj nk (ceGrad data) β₁ η W M Δ) {t s : ℕ} (hs : s ≤ t)
    (i : Fin n) :
    ‖logit data (W (t - s)) i - logit data (W t) i‖ ≤ B * ∑ τ ∈ Finset.Icc 1 s, η (t - τ) := by
  have hmax : Matrix.entryMaxNorm (W (t - s) - W t) ≤ ∑ τ ∈ Finset.Icc 1 s, η (t - τ) := by
    induction s with
    | zero => simp [Matrix.entryMaxNorm_zero]
    | succ s ih =>
      have hup : W (t - (s + 1)) - W t = η (t - (s + 1)) • Δ (t - (s + 1)) +
          (W (t - s) - W t) := by
        have h := isNMDTraj_update hW (t - (s + 1))
        rw [show t - (s + 1) + 1 = t - s by omega] at h; rw [h]; abel
      have hicc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by ext; simp; omega
      rw [hup, hicc, Finset.sum_insert (by simp)]
      refine (Matrix.entryMaxNorm_add_le _ _).trans (add_le_add ?_ (ih (Nat.le_of_succ_le hs)))
      rw [Matrix.entryMaxNorm_smul, abs_of_nonneg (hη0 _)]
      exact mul_le_of_le_one_right (hη0 _) ((nk.entryMaxNorm_le_eval _).trans
        (isSteepestStep_norm_le (isNMDTraj_step hW _)))
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (assDataBound_pos hB).le
    (Finset.sum_nonneg fun _ _ ↦ hη0 _))]
  intro c
  have hmv := abs_mulVec_le_eval_mul hB MatrixNormKind.signGDNorm (W (t - s) - W t) i c
  rw [MatrixNormKind.signGDNorm_eval] at hmv
  simpa only [Real.norm_eq_abs, logit_apply, Pi.sub_apply, Matrix.sub_mulVec] using
    hmv.trans ((mul_le_mul_of_nonneg_right hmax (assDataBound_pos hB).le).trans_eq (mul_comm _ _))

private def ceProbWeight (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k) (i : Fin n) : ℝ :=
  if data.y i = c then 1 - ceProb data W i c else ceProb data W i c

private lemma sum_ceProbWeight_eq (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k) : (1 / (n : ℝ)) * ∑ i : Fin n, ceProbWeight data W c i = cePairClass data W c := by
  classical
  rw [cePairClass_def, ceProxyClass_def, ceWrongClass_def, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin n)) (fun i ↦ data.y i = c) (ceProbWeight data W c), mul_add]
  congr 1 <;> [congr 1; congr 1] <;> exact Finset.sum_congr rfl fun i hi ↦ by
    simp [ceProbWeight, (Finset.mem_filter.mp hi).2]

private lemma ratio_diff_le {a b d e : ℝ} (hb : 0 < b) (h : |a / b - 1| ≤ Real.exp d - 1)
    (hd : d ≤ e) : |a - b| ≤ b * (Real.exp e - 1) :=
  ((mul_le_mul_of_nonneg_left h hb.le).trans_eq' (by rw [div_sub_one hb.ne', abs_div,
    abs_of_pos hb, mul_div_cancel₀ _ hb.ne'])).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr hd) 1) hb.le)

private lemma ceGrad_sub_le {data : Dataset n k d} {B D : ℝ} (hk : 2 ≤ k)
    (hB : AssDataBound data B) (hD0 : 0 ≤ D) {W' W : Matrix (Fin k) (Fin d) ℝ}
    (hD : ∀ i : Fin n, ‖logit data W' i - logit data W i‖ ≤ D) (c : Fin k) (j : Fin d) :
    |ceGrad data W' c j - ceGrad data W c j| ≤
      B * cePairClass data W c * (Real.exp (2 * D) - 1) := by
  have heq : ceGrad data W' c j - ceGrad data W c j =
      (1 / (n : ℝ)) * ∑ i : Fin n, (ceProb data W' i c - ceProb data W i c) * data.h i j := by
    simp only [ceGrad_apply, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← mul_sub,
      ← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hwt : ∀ i : Fin n, |ceProb data W' i c - ceProb data W i c| ≤
      ceProbWeight data W c i * (Real.exp (2 * D) - 1) := fun i ↦ by
    have hn : ‖logit data W i - logit data W' i‖ ≤ D := (norm_sub_rev _ _).trans_le (hD i)
    by_cases hy : data.y i = c <;> simp only [ceProbWeight, hy, ↓reduceIte]
    · have hr := abs_one_sub_softmax_ratio_sub_one_le hk (logit data W i) (logit data W' i) c
      simp only [← ceProb_def] at hr
      rw [show |ceProb data W' i c - ceProb data W i c| =
        |(1 - ceProb data W' i c) - (1 - ceProb data W i c)| by rw [← abs_neg]; ring_nf]
      exact ratio_diff_le (one_sub_ceProb_pos hk data W i c) hr (by linarith)
    · have hr := abs_softmax_ratio_sub_one_le (logit data W i) (logit data W' i) c
      simp only [← ceProb_def] at hr; exact ratio_diff_le (ceProb_pos data W i c) hr (by linarith)
  have hw_nn : ∀ i : Fin n, 0 ≤ ceProbWeight data W c i := fun i ↦ by
    by_cases hy : data.y i = c <;>
      simp [ceProbWeight, hy, sub_nonneg.mpr (ceProb_le_one ..), ceProb_nonneg data W i c]
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i _ ↦ (abs_mul _ _).trans_le (mul_le_mul (hwt i) (abs_data_h_le hB i j) (abs_nonneg _)
      (mul_nonneg (hw_nn i) (sub_nonneg.mpr (Real.one_le_exp (by linarith)))))))
    (by positivity)).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc (∑ i, ceProbWeight data W c i),
    ← mul_assoc (1 / (n : ℝ)), sum_ceProbWeight_eq]; ring

/-- NMD entrywise momentum-to-gradient approximation (`lem:first_G_main`,
`main.tex:454-458, 1502-1507`). -/
theorem nmd_momentum_entry_bound {data : Dataset n k d} {nk : MatrixNormKind} {B β₁ : ℝ}
    {η : ℕ → ℝ} {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hk : 2 ≤ k)
    (hB : AssDataBound data B) (hη0 : ∀ s, 0 ≤ η s) (hLR2 : AssLR2 η) (hβ₁0 : 0 ≤ β₁)
    (hβ₁1 : β₁ < 1) (hW : IsNMDTraj nk (ceGrad data) β₁ η W M Δ) :
    ∃ (t₀ : ℕ) (c₂ : ℝ), 0 < t₀ ∧ 0 < c₂ ∧ ∀ t ≥ t₀, ∀ (c : Fin k) (j : Fin d),
      |M t c j - (1 - β₁ ^ (t + 1)) * ceGrad data (W t) c j| ≤
        B * (1 - β₁) * c₂ * η t * cePairClass data (W t) c := by
  by_cases hβ₁ : β₁ = 0
  · subst hβ₁; refine ⟨1, 1, Nat.one_pos, one_pos, fun t _ c j ↦ ?_⟩
    have hM0 : M t c j = ceGrad data (W t) c j := by
      rw [nmdTraj_M_apply hW t c j, Finset.sum_range_succ']; simp [pow_succ]
    rw [hM0, zero_pow (Nat.succ_ne_zero t)]
    simpa only [sub_zero, one_mul, sub_self, abs_zero] using mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (assDataBound_pos hB).le one_pos.le) one_pos.le) (hη0 t))
      (cePairClass_nonneg data (W t) c)
  · have hβ₁_pos : 0 < β₁ := lt_of_le_of_ne hβ₁0 (Ne.symm hβ₁)
    obtain ⟨t₀, c₂, ht₀, hc₂, hηbd⟩ :=
      assLR2_spec hLR2 hβ₁_pos hβ₁1 (mul_pos two_pos (assDataBound_pos hB))
    refine ⟨t₀, c₂, ht₀, hc₂, fun t ht c j ↦ ?_⟩
    have hgeom : ∑ s ∈ Finset.range (t + 1), (1 - β₁) * β₁ ^ s = 1 - β₁ ^ (t + 1) := by
      rw [← Finset.mul_sum, geom_sum_eq hβ₁1.ne]; field_simp [sub_ne_zero.mpr hβ₁1.ne]; ring
    have hdiff : M t c j - (1 - β₁ ^ (t + 1)) * ceGrad data (W t) c j =
        ∑ s ∈ Finset.range (t + 1),
          (1 - β₁) * β₁ ^ s * (ceGrad data (W (t - s)) c j - ceGrad data (W t) c j) := by
      rw [nmdTraj_M_apply hW t c j, ← hgeom, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum : |M t c j - (1 - β₁ ^ (t + 1)) * ceGrad data (W t) c j| ≤
        B * (1 - β₁) * cePairClass data (W t) c * ∑ s ∈ Finset.range (t + 1),
          β₁ ^ s * (Real.exp ((2 * B) * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1) := by
      rw [hdiff, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
      have hbd := ceGrad_sub_le hk hB (mul_nonneg (assDataBound_pos hB).le
        (Finset.sum_nonneg fun _ _ ↦ hη0 _)) (nmdTraj_logit_sub_norm_le hB hη0 hW
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))) c j
      have hβs := mul_nonneg (sub_nonneg.mpr hβ₁1.le) (pow_nonneg hβ₁0 s)
      rw [abs_mul, abs_of_nonneg hβs, mul_assoc (2 : ℝ) B _]
      exact (mul_le_mul_of_nonneg_left hbd hβs).trans_eq (by ring)
    exact (hsum.trans (mul_le_mul_of_nonneg_left (hηbd t ht) (mul_nonneg (mul_nonneg
      (assDataBound_pos hB).le (sub_nonneg.mpr hβ₁1.le))
      (cePairClass_nonneg data (W t) c)))).trans_eq (by ring)

private lemma pow_succ_le_rpow_half {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {t : ℕ} (ht : 0 < t) :
    β ^ (t + 1) ≤ β ^ ((t : ℝ) / 2) := by
  rcases hβ0.eq_or_lt with rfl | hpos
  · rw [zero_pow (Nat.succ_ne_zero t), Real.zero_rpow (by positivity)]
  · rw [← Real.rpow_natCast β (t + 1), Nat.cast_succ]
    exact Real.rpow_le_rpow_of_exponent_ge hpos hβ1 (by linarith [Nat.cast_nonneg (α := ℝ) t])

/-- Repaired NMD discrepancy sum-norm bound (`main.tex:461, 1551`, holding for `t ≥ t₀`). -/
theorem nmd_omega_entryL1Norm_bound {data : Dataset n k d} {nk : MatrixNormKind} {B β₁ : ℝ}
    {η : ℕ → ℝ} {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hk : 2 ≤ k)
    (hB : AssDataBound data B) (hη0 : ∀ s, 0 ≤ η s) (hLR2 : AssLR2 η) (hβ₁0 : 0 ≤ β₁)
    (hβ₁1 : β₁ < 1) (hW : IsNMDTraj nk (ceGrad data) β₁ η W M Δ) :
    ∃ (t₀ : ℕ) (c₂ : ℝ), 0 < t₀ ∧ 0 < c₂ ∧ ∀ t ≥ t₀,
      Matrix.entryL1Norm (M t - ceGrad data (W t)) ≤
        2 * B * β₁ ^ ((t : ℝ) / 2) * ceProxy data (W t) +
          2 * (B * (1 - β₁) * c₂) * (d : ℝ) * η t * ceProxy data (W t) := by
  obtain ⟨t₀, c₂, ht₀, hc₂, hM⟩ := nmd_momentum_entry_bound hk hB hη0 hLR2 hβ₁0 hβ₁1 hW
  refine ⟨t₀, c₂, ht₀, hc₂, fun t ht ↦ ?_⟩
  let α_M := B * (1 - β₁) * c₂
  have hpt : ∀ (c : Fin k) (j : Fin d), |M t c j - ceGrad data (W t) c j| ≤
      β₁ ^ (t + 1) * |ceGrad data (W t) c j| + α_M * η t * cePairClass data (W t) c := fun c j ↦ by
    have heq : M t c j - ceGrad data (W t) c j =
        (M t c j - (1 - β₁ ^ (t + 1)) * ceGrad data (W t) c j) -
          β₁ ^ (t + 1) * ceGrad data (W t) c j := by ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hβ₁0 (t + 1))]
    linarith [hM t ht c j]
  have hsum : Matrix.entryL1Norm (M t - ceGrad data (W t)) ≤
      β₁ ^ (t + 1) * Matrix.entryL1Norm (ceGrad data (W t)) +
        2 * α_M * (d : ℝ) * η t * ceProxy data (W t) := by
    rw [Matrix.entryL1Norm_def, Matrix.entryL1Norm_def (ceGrad data (W t))]
    calc ∑ c : Fin k, ∑ j : Fin d, |M t c j - ceGrad data (W t) c j|
        ≤ ∑ c : Fin k, ∑ j : Fin d,
            (β₁ ^ (t + 1) * |ceGrad data (W t) c j| + α_M * η t * cePairClass data (W t) c) :=
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun j _ ↦ hpt c j
      _ = β₁ ^ (t + 1) * (∑ c : Fin k, ∑ j : Fin d, |ceGrad data (W t) c j|) +
            α_M * η t * (∑ c : Fin k, ∑ _j : Fin d, cePairClass data (W t) c) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = β₁ ^ (t + 1) * (∑ c : Fin k, ∑ j : Fin d, |ceGrad data (W t) c j|) +
            2 * α_M * (d : ℝ) * η t * ceProxy data (W t) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, sum_cePairClass]; ring
  have hgrad : Matrix.entryL1Norm (ceGrad data (W t)) ≤ 2 * B * ceProxy data (W t) := by
    simpa only [MatrixNormKind.signGDNorm_dual_eval] using
      dual_ceGrad_le_two_mul_ceProxy hB MatrixNormKind.signGDNorm (W t)
  have h1 := mul_le_mul_of_nonneg_left hgrad (pow_nonneg hβ₁0 (t + 1))
  have h2 := mul_le_mul_of_nonneg_right (pow_succ_le_rpow_half hβ₁0 hβ₁1.le
    (lt_of_lt_of_le ht₀ ht)) (mul_nonneg (mul_nonneg zero_le_two (assDataBound_pos hB).le)
    (ceProxy_nonneg data (W t)))
  have h12 : β₁ ^ (t + 1) * Matrix.entryL1Norm (ceGrad data (W t)) ≤
      2 * B * β₁ ^ ((t : ℝ) / 2) * ceProxy data (W t) :=
    (h1.trans h2).trans_eq (by ring)
  linarith

end NMDCore

/-! ### 3. NMD Loss Descent and Unnormalized Margin (`lem:NMD_unnormalized_margin`) -/

section NMDDescent

variable {n k d : ℕ}

private lemma one_le_dim_of_assSep {data : Dataset n k d} (hn : 0 < n) (hk : 2 ≤ k)
    (hsep : AssSep data) : (1 : ℝ) ≤ d := by
  by_contra hlt; have hd0 : d = 0 := Nat.lt_one_iff.mp (by exact_mod_cast not_le.mp hlt)
  subst hd0; obtain ⟨W, hW⟩ := (assSep_iff data).mp hsep
  obtain ⟨c₀, hc₀⟩ := exists_ne_of_two_le hk (data.y ⟨0, hn⟩)
  linarith [hW ⟨0, hn⟩ c₀ hc₀,
    show logitDiff data W ⟨0, hn⟩ c₀ = 0 by simp [logitDiff_def, Matrix.mulVec, dotProduct]]

/-- Unfactored one-step NMD CE descent bound (`main.tex:1592-1595`). -/
theorem nmd_descent_add {data : Dataset n k d} {nk : MatrixNormKind} {B β₁ : ℝ} {η : ℕ → ℝ}
    {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη0 : ∀ s, 0 ≤ η s) (hLR2 : AssLR2 η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hW : IsNMDTraj nk (ceGrad data) β₁ η W M Δ) :
    ∃ (t₀ : ℕ) (c₂ : ℝ), 0 < t₀ ∧ 0 < c₂ ∧ ∀ t ≥ t₀,
      let α_M := B * (1 - β₁) * c₂
      ceLoss data (W (t + 1)) ≤ ceLoss data (W t) - maxMargin data nk * η t * ceProxy data (W t) +
        4 * B * β₁ ^ ((t : ℝ) / 2) * η t * ceProxy data (W t) +
        (4 * α_M + 2 * B ^ 2 * Real.exp (2 * B * η 0)) * (d : ℝ) * (η t) ^ 2 *
          ceProxy data (W t) := by
  have _ : NeZero k := ⟨by omega⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos := assDataBound_pos hB; have hd1 := one_le_dim_of_assSep hn hk hsep
  obtain ⟨t₀, c₂, ht₀, hc₂, hΩ⟩ := nmd_omega_entryL1Norm_bound hk hB hη0 hLR2 hβ₁0 hβ₁1 hW
  refine ⟨t₀, c₂, ht₀, hc₂, fun t ht ↦ ?_⟩; intro α_M
  have hηt := hη0 t; let step := -(η t • Δ t)
  obtain ⟨ζ, hζ, hrem⟩ := ceLoss_taylor_lagrange data (W t) step
  rw [← show W (t + 1) = W t + step by rw [isNMDTraj_update hW t, sub_eq_add_neg]] at hrem
  have hfo1 := nmd_first_order_bound (data := data) hn hk hηt (isNMDTraj_step hW t)
    (isNMDTraj_update hW t)
  rw [show W (t + 1) - W t = step by rw [isNMDTraj_update hW t, sub_sub_cancel_left]] at hfo1
  have hΩt := mul_le_mul_of_nonneg_left (hΩ t ht) (mul_nonneg zero_le_two hηt)
  have hfo : Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W t)) step ≤
      -(maxMargin data nk * η t * ceProxy data (W t)) +
        4 * B * β₁ ^ ((t : ℝ) / 2) * η t * ceProxy data (W t) +
        4 * α_M * (d : ℝ) * (η t) ^ 2 * ceProxy data (W t) := by
    have hlin : 2 * η t * (M t - ceGrad data (W t)).entryL1Norm ≤
        4 * B * β₁ ^ ((t : ℝ) / 2) * η t * ceProxy data (W t) +
          4 * α_M * (d : ℝ) * (η t) ^ 2 * ceProxy data (W t) :=
      hΩt.trans_eq (by dsimp only [α_M]; ring)
    linarith
  have hsn : nk.eval step ≤ η t := by
    rw [show step = (-η t) • Δ t by simp [step], nk.eval_smul, abs_neg, abs_of_nonneg hηt]
    exact mul_le_of_le_one_right hηt (isSteepestStep_norm_le (isNMDTraj_step hW t))
  have hso_sum : (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (step *ᵥ data.h i) ⬝ᵥ
        (softmaxCov (ceProb data (W t + ζ • step) i) *ᵥ (step *ᵥ data.h i)) ≤
      2 * (η t) ^ 2 * B ^ 2 * ceProxy data (W t + ζ • step) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (quadratic_mulVec_softmaxCov_le nk hB (fun _ ↦ ceProb_nonneg data _ i _)
        (sum_ceProb data _ i) (data.y i) step i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nk.eval_nonneg step) hsn 2)
          (by positivity)) (sub_nonneg.mpr (ceProb_le_one data _ i _)))) (by positivity)).trans_eq
      (by rw [ceProxy_def, ← Finset.mul_sum]; field_simp [hn_pos.ne']; ring)
  have hratio : ceProxy data (W t + ζ • step) ≤ Real.exp (2 * B * η 0) * ceProxy data (W t) := by
    rw [show W t + ζ • step = W t - (ζ * η t) • Δ t by simp [step, smul_smul, sub_eq_add_neg]]
    refine (ceProxy_sub_smul_le hB nk hk (W t) (Δ t) hζ.1.le hηt).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (ceProxy_nonneg data (W t)))
    nlinarith [mul_le_of_le_one_right (mul_nonneg hζ.1.le hηt)
      (isSteepestStep_norm_le (isNMDTraj_step hW t)),
      (mul_le_of_le_one_left hηt hζ.2.le).trans (hη_anti (Nat.zero_le t)), hB_pos.le]
  have hso : 2 * (η t) ^ 2 * B ^ 2 * ceProxy data (W t + ζ • step) ≤
      2 * B ^ 2 * Real.exp (2 * B * η 0) * (d : ℝ) * (η t) ^ 2 * ceProxy data (W t) :=
    ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans (le_mul_of_one_le_right
      (mul_nonneg (by positivity) (mul_nonneg (Real.exp_nonneg _) (ceProxy_nonneg data (W t))))
      hd1)).trans_eq (by ring)
  linarith

/-- Factored one-step NMD CE descent lemma (`main.tex:1592-1595`). -/
theorem nmd_descent {data : Dataset n k d} {nk : MatrixNormKind} {B β₁ : ℝ} {η : ℕ → ℝ}
    {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη0 : ∀ s, 0 ≤ η s) (hLR2 : AssLR2 η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hW : IsNMDTraj nk (ceGrad data) β₁ η W M Δ) :
    ∃ (t₀ : ℕ) (c₂ : ℝ), 0 < t₀ ∧ 0 < c₂ ∧ ∀ t ≥ t₀,
      let γ := maxMargin data nk; let α_M := B * (1 - β₁) * c₂
      ceLoss data (W (t + 1)) ≤ ceLoss data (W t) - γ * η t *
        (1 - (4 * B / γ) * β₁ ^ ((t : ℝ) / 2) -
          ((4 * α_M + 2 * B ^ 2 * Real.exp (2 * B * η 0)) / γ) * (d : ℝ) * η t) *
        ceProxy data (W t) := by
  have hγ := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  obtain ⟨t₀, c₂, ht₀, hc₂, hadd⟩ := nmd_descent_add hn hk hsep hB hη_anti hη0 hLR2 hβ₁0 hβ₁1 hW
  exact ⟨t₀, c₂, ht₀, hc₂, fun t ht ↦ (hadd t ht).trans_eq (by field_simp [hγ.ne']; ring)⟩

private lemma exp_neg_mul_log_two_le {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) * Real.log 2 ≤ Real.log (1 + Real.exp (-z)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2)) (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))) (Real.exp_nonneg _) (sub_add_cancel 1 _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log zero_lt_two] at hconv
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (Real.exp (-z) * Real.log 2))
    (hconv.trans_eq (by ring) : Real.exp (Real.exp (-z) * Real.log 2) ≤ 1 + Real.exp (-z))

/-- NMD unnormalized margin lower bound (`lem:NMD_unnormalized_margin`, `main.tex:1580-1587`). -/
theorem nmd_unnormMargin {data : Dataset n k d} {nk : MatrixNormKind} {B β₁ α_M : ℝ}
    {η : ℕ → ℝ} {W : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη0 : ∀ s, 0 ≤ η s)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) {t₀ t₂ : ℕ} (ht₀₂ : t₀ ≤ t₂) (hαM : 0 ≤ α_M)
    (hdec : ∀ t, t₀ ≤ t →
      ceLoss data (W (t + 1)) ≤ ceLoss data (W t) - maxMargin data nk * η t * ceProxy data (W t) +
        4 * B * β₁ ^ ((t : ℝ) / 2) * η t * ceProxy data (W t) +
        (4 * α_M + 2 * B ^ 2 * Real.exp (2 * B * η 0)) * (d : ℝ) * (η t) ^ 2 *
          ceProxy data (W t))
    (hL : ∀ t, t₂ ≤ t → ceLoss data (W t) ≤ Real.log 2 / (n : ℝ)) {t : ℕ} (ht : t₂ ≤ t) :
    maxMargin data nk * ∑ s ∈ Finset.Ico t₂ t, η s * (ceProxy data (W s) / ceLoss data (W s)) -
        (4 * α_M + 2 * B ^ 2 * Real.exp (2 * B * η 0)) * (d : ℝ) *
          ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2 -
        4 * B * η 0 / (1 - Real.sqrt β₁) ≤
      unnormMargin data (W t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos := assDataBound_pos hB
  let γ := maxMargin data nk; let a₂ := 4 * α_M + 2 * B ^ 2 * Real.exp (2 * B * η 0)
  have ha₂ : 0 ≤ a₂ := by positivity
  have hL_bound : ∀ m, t₂ ≤ m → ceLoss data (W m) ≤ (Real.log 2 / (n : ℝ)) *
      Real.exp (-γ * ∑ s ∈ Finset.Ico t₂ m, η s * (ceProxy data (W s) / ceLoss data (W s)) +
        a₂ * (d : ℝ) * ∑ s ∈ Finset.Ico t₂ m, (η s) ^ 2 +
        4 * B * ∑ s ∈ Finset.Ico t₂ m, β₁ ^ ((s : ℝ) / 2) * η s) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with | base => simp [hL t₂ le_rfl] | succ m hm ih =>
      have hL_pos := lt_of_lt_of_le (ceProxy_pos data (W m) hn hk) (ceProxy_le_ceLoss data (W m))
      let r := ceProxy data (W m) / ceLoss data (W m)
      have hr1 : r ≤ 1 := (div_le_one hL_pos).mpr (ceProxy_le_ceLoss data (W m))
      have hfac : ceLoss data (W (m + 1)) ≤ ceLoss data (W m) * (1 - γ * η m * r +
          4 * B * β₁ ^ ((m : ℝ) / 2) * η m * r + a₂ * (d : ℝ) * (η m) ^ 2 * r) :=
        (hdec m (ht₀₂.trans hm)).trans_eq (by dsimp only [γ, a₂, r]; field_simp [hL_pos.ne'])
      have hq₁ : 4 * B * β₁ ^ ((m : ℝ) / 2) * η m * r ≤
          4 * B * (β₁ ^ ((m : ℝ) / 2) * η m) :=
        (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_pos.le)
          (Real.rpow_nonneg hβ₁0 _)) (hη0 m)) hr1).trans_eq (by ring)
      have hq₂ : a₂ * (d : ℝ) * (η m) ^ 2 * r ≤ a₂ * (d : ℝ) * (η m) ^ 2 :=
        mul_le_of_le_one_right (mul_nonneg (mul_nonneg ha₂ (Nat.cast_nonneg d))
          (sq_nonneg (η m))) hr1
      have harg : 1 - γ * η m * r + 4 * B * β₁ ^ ((m : ℝ) / 2) * η m * r +
          a₂ * (d : ℝ) * (η m) ^ 2 * r ≤
          Real.exp (-γ * (η m * r) + a₂ * (d : ℝ) * (η m) ^ 2 +
            4 * B * (β₁ ^ ((m : ℝ) / 2) * η m)) := by
        linarith [Real.add_one_le_exp
          (-γ * (η m * r) + a₂ * (d : ℝ) * (η m) ^ 2 + 4 * B * (β₁ ^ ((m : ℝ) / 2) * η m))]
      refine ((hfac.trans (mul_le_mul_of_nonneg_left harg hL_pos.le)).trans
        (mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _))).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm,
        Finset.sum_Ico_succ_top hm]
      dsimp only [r]; ring_nf
  have hsq1 : Real.sqrt β₁ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ₁1)
  have hQ_bd : 4 * B * ∑ s ∈ Finset.Ico t₂ t, β₁ ^ ((s : ℝ) / 2) * η s ≤
      4 * B * η 0 / (1 - Real.sqrt β₁) := by
    have hpow_eq : ∀ s : ℕ, β₁ ^ ((s : ℝ) / 2) = (Real.sqrt β₁) ^ s := fun s ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (β₁ ^ (1 / 2 : ℝ)) s, ← Real.rpow_mul hβ₁0]
      congr 1; ring
    have hsum1 : ∑ s ∈ Finset.Ico t₂ t, β₁ ^ ((s : ℝ) / 2) * η s ≤
        η 0 * ∑ s ∈ Finset.Ico t₂ t, (Real.sqrt β₁) ^ s := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [hpow_eq s, mul_comm]; exact mul_le_mul_of_nonneg_right (hη_anti (Nat.zero_le s))
        (pow_nonneg (Real.sqrt_nonneg _) s)
    have hsum2 : ∑ s ∈ Finset.Ico t₂ t, (Real.sqrt β₁) ^ s ≤ 1 / (1 - Real.sqrt β₁) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ Finset.mem_Ico.mpr
        ⟨Nat.zero_le s, (Finset.mem_Ico.mp hs).2⟩) fun _ _ _ ↦
        pow_nonneg (Real.sqrt_nonneg _) _).trans
        (sum_Ico_pow_le (Real.sqrt_nonneg _) hsq1 0 t)).trans_eq (by rw [pow_zero])
    exact (mul_le_mul_of_nonneg_left (hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (hη0 0)))
      (by positivity)).trans_eq (by ring)
  have hL_bd2 : ceLoss data (W t) ≤ (Real.log 2 / (n : ℝ)) *
      Real.exp (-γ * ∑ s ∈ Finset.Ico t₂ t, η s * (ceProxy data (W s) / ceLoss data (W s)) +
        a₂ * (d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2 + 4 * B * η 0 / (1 - Real.sqrt β₁)) :=
    (hL_bound t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (by positivity))
  obtain ⟨i, c, hc, hmargin⟩ := exists_eq_unnormMargin data (W t) hn hk
  have h1 := exp_neg_mul_log_two_le (hmargin ▸ logitDiff_nonneg_of_ceLoss_le hn (hL t ht) i c hc)
  have h2 : Real.log (1 + Real.exp (-unnormMargin data (W t))) ≤ (n : ℝ) * ceLoss data (W t) := by
    rw [ceLoss_eq_log_one_add_sum_exp, one_div, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    refine (Real.log_le_log (by positivity) (add_le_add le_rfl (hmargin ▸ Finset.single_le_sum
      (fun c' _ ↦ Real.exp_nonneg (-logitDiff data (W t) i c'))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)))).trans (Finset.single_le_sum (fun _ _ ↦
      Real.log_nonneg (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦
      Real.exp_nonneg _))) (Finset.mem_univ i))
  have hlin := Real.exp_le_exp.mp (le_of_mul_le_mul_right ((h1.trans (h2.trans
    ((mul_le_mul_of_nonneg_left hL_bd2 hn_pos.le).trans_eq
      (by rw [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne'])))).trans_eq (mul_comm _ _))
    (Real.log_pos one_lt_two))
  dsimp only [γ, a₂] at hlin; linarith

end NMDDescent

/-! ### 4. NMD Margin Convergence and `O((d log t + d n) / t^(1/2))` Rate -/

section NMDConvergence

variable {n k d : ℕ}

private theorem abstract_nmd_marginGap {data : Dataset n k d} {nk : MatrixNormKind} {η : ℕ → ℝ}
    {W : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hη : AssLR1 η) {t₂ : ℕ} (ht₂ : 0 < t₂) {c_decay C_err Q_add : ℝ}
    (hc_decay : 0 < c_decay) (hC_err : 0 ≤ C_err) (hQ_add : 0 ≤ Q_add)
    (hnorm : ∀ t, nk.eval (W t) ≤ nk.eval (W 0) + ∑ s ∈ Finset.range t, η s)
    (hloss_le : ∀ t, t₂ ≤ t → ceLoss data (W t) ≤ Real.log 2 / (n : ℝ))
    (hloss_exp : ∀ t, t₂ ≤ t → ceLoss data (W t) ≤
      (Real.log 2 / (n : ℝ)) * Real.exp (-c_decay * ∑ s ∈ Finset.Ico t₂ t, η s))
    (hmargin_lb : ∀ t, t₂ ≤ t →
      maxMargin data nk * ∑ s ∈ Finset.Ico t₂ t, η s * (ceProxy data (W s) / ceLoss data (W s)) -
          C_err * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2 - Q_add ≤ unnormMargin data (W t))
    (hsmall : ∀ s, t₂ ≤ s → C_err * η s ≤ maxMargin data nk / 4) :
    ∀ t, t₂ < t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        16 * max 1 (max (2 * maxMargin data nk) (maxMargin data nk * (nk.eval (W 0) / η 0 + 1))) *
          ((∑ s ∈ Finset.Ico t₂ t, η s * Real.exp (-c_decay * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
            ∑ s ∈ Finset.range t₂, η s + Q_add) / ∑ s ∈ Finset.range t, η s +
          16 * (C_err * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) / ∑ s ∈ Finset.range t, η s := by
  intro t ht
  have hγ : 0 < maxMargin data nk := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  let γ := maxMargin data nk; let B₁ := ∑ s ∈ Finset.range t₂, η s
  let A := ∑ s ∈ Finset.Ico t₂ t, η s * Real.exp (-c_decay * ∑ τ ∈ Finset.Ico t₂ s, η τ)
  let Q_sq := ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2; let S₂ := ∑ s ∈ Finset.Ico t₂ t, η s
  let S := ∑ s ∈ Finset.range t, η s; have hη_pos := assLR1_pos hη
  have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (hη_pos s).le
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le (hη_pos 0)
    (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr ht₂))
  have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (hη_pos t₂)
    (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_Ico.mpr ⟨le_rfl, ht⟩))
  have hS_split : S = B₁ + S₂ := (Finset.sum_range_add_sum_Ico η ht.le).symm
  have hS_pos : 0 < S := hS_split ▸ add_pos hB₁_pos hS₂_pos
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun s _ ↦ mul_nonneg (hη_nn s) (Real.exp_nonneg _)
  have hQ_nn : 0 ≤ Q_sq := Finset.sum_nonneg fun s _ ↦ sq_nonneg (η s)
  have hnorm_pos : 0 < nk.eval (W t) := lt_of_le_of_ne (nk.eval_nonneg _) fun h0 ↦ by
    have hL_lt : ceLoss data (W t) < Real.log 2 / (n : ℝ) := (hloss_exp t ht.le).trans_lt
      (mul_lt_of_lt_one_right (by positivity) (Real.exp_lt_one_iff.mpr (by nlinarith)))
    linarith [ceLoss_zero_ge_log_two data hn hk, (nk.eval_eq_zero_iff _).mp h0.symm ▸ hL_lt]
  let M₀ := max (1 : ℝ) (max (2 * γ) (γ * (nk.eval (W 0) / η 0 + 1)))
  have hM₀_1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_2γ : 2 * γ ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hM₀_W0 : γ * (nk.eval (W 0) / η 0 + 1) ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hnorm_pos, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hnorm_pos).mpr
    (unnormMargin_le_maxMargin_mul data nk (W t) hn hk))), neg_sub]
  rcases le_or_gt S₂ (B₁ + 8 * Q_add / γ) with hcase | hcase
  · obtain ⟨i, c, hc, heq⟩ := exists_eq_unnormMargin data (W t) hn hk
    have h1 : γ - unnormMargin data (W t) / nk.eval (W t) ≤ γ := by
      linarith [div_nonneg (heq ▸ logitDiff_nonneg_of_ceLoss_le hn (hloss_le t ht.le) i c hc)
        hnorm_pos.le]
    have hS_le : γ * S ≤ 2 * γ * B₁ + 8 * Q_add := by
      nlinarith [mul_div_cancel₀ (8 * Q_add) hγ.ne']
    have hnum_le : γ * S ≤ 16 * M₀ * (A + B₁ + Q_add) + 16 * (C_err * Q_sq) := by
      nlinarith [mul_nonneg hC_err hQ_nn,
        mul_nonneg (zero_le_one.trans hM₀_1) (add_nonneg hA_nn hB₁_pos.le),
        mul_nonneg (zero_le_one.trans hM₀_1) hQ_add]
    rw [← add_div]
    exact h1.trans ((le_div_iff₀ hS_pos).mpr hnum_le)
  · have hL_pos : ∀ s, 0 < ceLoss data (W s) := fun s ↦
      lt_of_lt_of_le (ceProxy_pos data (W s) hn hk) (ceProxy_le_ceLoss data (W s))
    have hrat1 : ∀ s, t₂ ≤ s → 1 / 2 ≤ ceProxy data (W s) / ceLoss data (W s) := fun s hs ↦
      (le_div_iff₀ (hL_pos s)).mpr
        (by linarith [ceLoss_le_two_mul_ceProxy_of_ceLoss_le hn (hloss_le s hs)])
    have hrat2 : ∀ s, t₂ ≤ s → 1 - Real.exp (-c_decay * ∑ τ ∈ Finset.Ico t₂ s, η τ) ≤
        ceProxy data (W s) / ceLoss data (W s) := fun s hs ↦ by
      have h1 := (mul_le_mul_of_nonneg_left (hloss_exp s hs) (Nat.cast_nonneg n)).trans_eq
        (by rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'])
      have h2 := mul_le_of_le_one_left (Real.exp_nonneg (-c_decay * ∑ τ ∈ Finset.Ico t₂ s, η τ))
        (by linarith [Real.log_le_sub_one_of_pos zero_lt_two] : Real.log 2 / 2 ≤ 1)
      linarith [(ceProxy_div_ceLoss_bounds (hL_pos s)).1]
    have hnorm_ge : S / 16 ≤ nk.eval (W t) := by
      have hsum : (γ / 4) * S₂ ≤ γ * ∑ s ∈ Finset.Ico t₂ t, η s *
          (ceProxy data (W s) / ceLoss data (W s)) - C_err * Q_sq := by
        dsimp only [S₂, Q_sq]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hg := (Finset.mem_Ico.mp hs).1
        linarith [mul_le_mul_of_nonneg_left (hrat1 s hg) (mul_nonneg hγ.le (hη_nn s)),
          mul_le_mul_of_nonneg_right (hsmall s hg) (hη_nn s),
          show C_err * (η s) ^ 2 = C_err * η s * η s by ring]
      have hQ8 : Q_add < (γ / 8) * (S₂ - B₁) := by
        have h1 : 8 * Q_add / γ < S₂ - B₁ := by linarith
        nlinarith [mul_div_cancel₀ (8 * Q_add) hγ.ne']
      have hB1_lt : B₁ < S₂ := by
        have h8Q : 0 ≤ 8 * Q_add / γ := div_nonneg (mul_nonneg (by norm_num) hQ_add) hγ.le
        nlinarith
      have hS2_ge : S < 2 * S₂ := by linarith
      have hq : (γ / 8) * S₂ ≤ unnormMargin data (W t) := by
        dsimp only [S₂, Q_sq] at hsum ⊢; nlinarith [hmargin_lb t ht.le, hB₁_pos]
      nlinarith [unnormMargin_le_maxMargin_mul data nk (W t) hn hk]
    have hmargin_sharp : γ * S₂ - γ * A - C_err * Q_sq - Q_add ≤ unnormMargin data (W t) := by
      have hsum : S₂ - A ≤
          ∑ s ∈ Finset.Ico t₂ t, η s * (ceProxy data (W s) / ceLoss data (W s)) := by
        dsimp only [S₂, A]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun s hs ↦ ?_
        linarith [mul_le_mul_of_nonneg_left (hrat2 s (Finset.mem_Ico.mp hs).1) (hη_nn s)]
      dsimp only [S₂, A, Q_sq] at hsum ⊢; nlinarith [hmargin_lb t ht.le]
    have hW0_le : nk.eval (W 0) ≤ (nk.eval (W 0) / η 0) * B₁ :=
      (le_of_eq (by field_simp [(hη_pos 0).ne'])).trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr ht₂))
        (div_nonneg (nk.eval_nonneg (W 0)) (hη_pos 0).le))
    have hnum_le : γ * nk.eval (W t) - unnormMargin data (W t) ≤
        M₀ * (A + B₁ + Q_add) + C_err * Q_sq := by
      nlinarith [hnorm t, hM₀_1, hM₀_2γ, hM₀_W0, hA_nn, hB₁_pos.le, hQ_add]
    rw [show γ - unnormMargin data (W t) / nk.eval (W t) =
        (γ * nk.eval (W t) - unnormMargin data (W t)) / nk.eval (W t) by field_simp [hnorm_pos.ne']]
    refine (div_le_div₀ (by positivity) hnum_le (by positivity) hnorm_ge).trans_eq ?_
    dsimp only [γ, M₀, A, B₁, Q_sq, S]; field_simp [hS_pos.ne']

private lemma exists_t_beta_small {β₁ γ : ℝ} (B : ℝ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hγ : 0 < γ) : ∃ t_β : ℕ, ∀ t, t_β ≤ t → 4 * B * β₁ ^ ((t : ℝ) / 2) ≤ γ / 4 := by
  by_cases hβ : β₁ = 0
  · subst hβ; refine ⟨1, fun t ht ↦ ?_⟩
    rw [Real.zero_rpow (by positivity), mul_zero]; positivity
  · have htend : Filter.Tendsto (fun t : ℕ ↦ 4 * B * β₁ ^ ((t : ℝ) / 2)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℕ ↦ β₁ ^ ((t : ℝ) / 2)) Filter.atTop (nhds 0) := by
        simpa only [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ₁0,
          show ∀ t : ℕ, (1 / 2 : ℝ) * (t : ℝ) = (t : ℝ) / 2 from fun _ ↦ by ring] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg β₁)
            ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ₁1))
      simpa only [mul_zero] using h1.const_mul (4 * B)
    obtain ⟨t_β, ht_β⟩ := (htend.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < γ / 4))).exists_forall_of_atTop
    exact ⟨t_β, fun t ht ↦ (ht_β t ht).le⟩

/-- General NMD margin-gap convergence theorem (`main.tex:1609-1612`) for `AssLR1 η ∧ AssLR2 η`. -/
theorem nmd_marginGap_general {data : Dataset n k d} {nk : MatrixNormKind} {B β₁ : ℝ}
    {η : ℕ → ℝ} {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k)
    (hsep : AssSep data) (hB : AssDataBound data B) (hη1 : AssLR1 η) (hη2 : AssLR2 η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hW : IsNMDTraj nk (ceGrad data) β₁ η W M Δ) :
    ∃ (t₂ : ℕ) (C : ℝ), 0 < C ∧ ∀ t, t₂ < t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        C * ((∑ s ∈ Finset.Ico t₂ t,
            η s * Real.exp (-(maxMargin data nk / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
          ∑ s ∈ Finset.range t₂, η s + (d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) /
          ∑ s ∈ Finset.range t, η s := by
  have hγ := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  have hη_anti := assLR1_antitone hη1; have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (assLR1_pos hη1 s).le
  obtain ⟨t₀, c₂, ht₀, hc₂, hadd⟩ := nmd_descent_add hn hk hsep hB hη_anti hη_nn hη2 hβ₁0 hβ₁1 hW
  let γ := maxMargin data nk; let α_M := B * (1 - β₁) * c₂
  let a₂ := 4 * α_M + 2 * B ^ 2 * Real.exp (2 * B * η 0)
  have hαM : 0 ≤ α_M := mul_nonneg (mul_nonneg (assDataBound_pos hB).le (sub_nonneg.mpr hβ₁1.le))
    hc₂.le
  have hB_pos := assDataBound_pos hB
  have ha₂ : 0 < a₂ := add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hαM) (by positivity)
  obtain ⟨t_β, ht_β⟩ := exists_t_beta_small B hβ₁0 hβ₁1 hγ
  have htend_d : Filter.Tendsto (fun s ↦ a₂ * (d : ℝ) * η s) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (assLR1_tendsto hη1).const_mul (a₂ * (d : ℝ))
  obtain ⟨t_d, ht_d⟩ := (htend_d.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < γ / 4))).exists_forall_of_atTop
  let t₁ := max t₀ (max t_β t_d)
  have hdec_t₁ : ∀ t, t₁ ≤ t → ceLoss data (W (t + 1)) ≤
      ceLoss data (W t) - (γ / 2) * η t * ceProxy data (W t) := fun t ht ↦ by
    have h1 := hadd t ((le_max_left _ _).trans ht)
    have h2 := ht_β t ((le_trans (le_max_left _ _) (le_max_right _ _)).trans ht)
    have h3 := (ht_d t ((le_trans (le_max_right _ _) (le_max_right _ _)).trans ht)).le
    have hG := ceProxy_nonneg data (W t); have hηt := hη_nn t
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hηt hG),
      mul_le_mul_of_nonneg_right h3 (mul_nonneg hηt hG)]
  obtain ⟨t₂, ht₁₂, _, hloss_le⟩ :=
    exists_time_ceLoss_le_of_descent hn hη1 t₁ (by positivity : 0 < γ / 2) hdec_t₁
  have hloss_exp : ∀ t, t₂ ≤ t → ceLoss data (W t) ≤
      (Real.log 2 / (n : ℝ)) * Real.exp (-(γ / 4) * ∑ s ∈ Finset.Ico t₂ t, η s) := fun t ht ↦
    (ceLoss_le_exp_of_descent hn (by positivity : 0 ≤ γ / 2) hη_nn hloss_le
      (fun s hs ↦ hdec_t₁ s (ht₁₂.le.trans hs)) ht).trans_eq (by ring_nf)
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt (Nat.zero_le t₁) ht₁₂
  have ht₀₂ : t₀ ≤ t₂ := (le_max_left _ _).trans ht₁₂.le
  let Q_add := 4 * B * η 0 / (1 - Real.sqrt β₁)
  have hsq1 : Real.sqrt β₁ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ₁1)
  have hQ_nn : 0 ≤ Q_add :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (assDataBound_pos hB).le) (hη_nn 0))
      (sub_pos.mpr hsq1).le
  have hgap := abstract_nmd_marginGap hn hk hsep hη1 ht₂_pos (by positivity : 0 < γ / 4)
    (mul_nonneg ha₂.le (Nat.cast_nonneg d)) hQ_nn
    (fun t ↦ eval_le_of_step_le nk hη_nn (fun s ↦ isSteepestStep_norm_le (isNMDTraj_step hW s))
      (fun s ↦ isNMDTraj_update hW s) t)
    hloss_le hloss_exp (fun t ht ↦ nmd_unnormMargin hn hk hB hη_anti hη_nn hβ₁0 hβ₁1 ht₀₂ hαM
      (fun s hs ↦ hadd s hs) hloss_le ht)
    (fun s hs ↦ (ht_d s ((le_trans (le_max_right _ _) (le_max_right _ _)).trans
      (ht₁₂.le.trans hs))).le)
  let M_b := 16 * max 1 (max (2 * γ) (γ * (nk.eval (W 0) / η 0 + 1)))
  let C_fin := max (M_b * (1 + 4 * B / (1 - Real.sqrt β₁))) (16 * a₂)
  refine ⟨t₂, C_fin, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨hnorm_pos, hbd⟩ := hgap t ht
  refine ⟨hnorm_pos, hbd.trans ?_⟩
  have hη0_le : η 0 ≤ ∑ s ∈ Finset.range t₂, η s :=
    Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr ht₂_pos)
  have hc_nn : 0 ≤ 4 * B / (1 - Real.sqrt β₁) :=
    div_nonneg (mul_nonneg (by norm_num) (assDataBound_pos hB).le) (sub_pos.mpr hsq1).le
  have hQ_le : Q_add ≤ (4 * B / (1 - Real.sqrt β₁)) * ∑ s ∈ Finset.range t₂, η s :=
    (mul_le_mul_of_nonneg_left hη0_le hc_nn).trans_eq' (by dsimp [Q_add]; ring)
  have hS_pos : 0 < ∑ s ∈ Finset.range t, η s := lt_of_lt_of_le (assLR1_pos hη1 0)
    (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr (ht₂_pos.trans ht)))
  have hA_nn : 0 ≤ ∑ s ∈ Finset.Ico t₂ t,
      η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hη_nn _) (Real.exp_nonneg _)
  have hB₁_nn : 0 ≤ ∑ s ∈ Finset.range t₂, η s := Finset.sum_nonneg fun _ _ ↦ hη_nn _
  have hQsq_nn : 0 ≤ (d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hnum_le : M_b * ((∑ s ∈ Finset.Ico t₂ t,
        η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
        ∑ s ∈ Finset.range t₂, η s + Q_add) +
        16 * (a₂ * (d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) ≤
      C_fin * ((∑ s ∈ Finset.Ico t₂ t,
        η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
        ∑ s ∈ Finset.range t₂, η s + (d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) := by
    have hM1 : M_b * (1 + 4 * B / (1 - Real.sqrt β₁)) ≤ C_fin := le_max_left _ _
    have hM2 : M_b ≤ M_b * (1 + 4 * B / (1 - Real.sqrt β₁)) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have hM_le : M_b ≤ C_fin := hM2.trans hM1
    have hMb_nn : 0 ≤ M_b := by positivity
    have hMB : M_b * (∑ s ∈ Finset.range t₂, η s + Q_add) ≤
        C_fin * ∑ s ∈ Finset.range t₂, η s := calc
      M_b * (∑ s ∈ Finset.range t₂, η s + Q_add)
          ≤ M_b * (∑ s ∈ Finset.range t₂, η s +
              (4 * B / (1 - Real.sqrt β₁)) * ∑ s ∈ Finset.range t₂, η s) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hQ_le) hMb_nn
      _ = M_b * (1 + 4 * B / (1 - Real.sqrt β₁)) * ∑ s ∈ Finset.range t₂, η s := by ring
      _ ≤ C_fin * ∑ s ∈ Finset.range t₂, η s := mul_le_mul_of_nonneg_right hM1 hB₁_nn
    have ha1 : 16 * a₂ ≤ C_fin := le_max_right _ _
    calc M_b * ((∑ s ∈ Finset.Ico t₂ t,
            η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
            ∑ s ∈ Finset.range t₂, η s + Q_add) +
            16 * (a₂ * (d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2)
        = M_b * ∑ s ∈ Finset.Ico t₂ t,
            η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ) +
            M_b * (∑ s ∈ Finset.range t₂, η s + Q_add) +
            (16 * a₂) * ((d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) := by ring
      _ ≤ C_fin * ∑ s ∈ Finset.Ico t₂ t,
            η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ) +
            C_fin * ∑ s ∈ Finset.range t₂, η s +
            C_fin * ((d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hM_le hA_nn) hMB)
            (mul_le_mul_of_nonneg_right ha1 hQsq_nn)
      _ = C_fin * ((∑ s ∈ Finset.Ico t₂ t,
            η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
            ∑ s ∈ Finset.range t₂, η s + (d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) := by ring
  rw [← add_div]; exact div_le_div_of_nonneg_right hnum_le hS_pos.le

/-- NMD margin-gap convergence rate `O((d * log t + d * n) / t ^ (1 / 2))` for
`η_t = c / (t + 2) ^ (1 / 2)` (`main.tex:466-471, 1601-1618`), tracking `d` and `n` explicitly
so `C` depends only on `B, γ, β₁, c, W₀`. -/
theorem nmd_marginGap_rate {data : Dataset n k d} {nk : MatrixNormKind} {B β₁ c : ℝ}
    {W M Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hc : 0 < c)
    (hW : IsNMDTraj nk (ceGrad data) β₁ (powerLR c (1 / 2)) W M Δ) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        C * ((d : ℝ) * Real.log (t : ℝ) + (d : ℝ) * (n : ℝ)) / (t : ℝ) ^ (1 / 2 : ℝ) := by
  let η := powerLR c (1 / 2)
  have hη1 := powerLR_satisfies_assLR1 (a := 1 / 2) hc (by norm_num) (by norm_num)
  have hη2 := powerLR_satisfies_assLR2 (a := 1 / 2) hc (by norm_num) (by norm_num)
  have hη_anti := assLR1_antitone hη1; have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (assLR1_pos hη1 s).le
  have hγ := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  have hB_pos := assDataBound_pos hB; have hd1 := one_le_dim_of_assSep hn hk hsep
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  obtain ⟨t₀, c₂, ht₀, hc₂, hadd⟩ := nmd_descent_add hn hk hsep hB hη_anti hη_nn hη2 hβ₁0 hβ₁1 hW
  let γ := maxMargin data nk; let α_M := B * (1 - β₁) * c₂
  let a₂ := 4 * α_M + 2 * B ^ 2 * Real.exp (2 * B * η 0)
  have hαM : 0 ≤ α_M := mul_nonneg (mul_nonneg hB_pos.le (sub_nonneg.mpr hβ₁1.le)) hc₂.le
  have ha₂ : 0 < a₂ := add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hαM) (by positivity)
  obtain ⟨t_β, ht_β⟩ := exists_t_beta_small B hβ₁0 hβ₁1 hγ
  let K_d := 4 * a₂ * c / γ
  let t₁ := max t₀ (max t_β (Nat.ceil (K_d ^ 2 * (d : ℝ) ^ 2)))
  have ht_d_bd : ∀ t, t₁ ≤ t → a₂ * (d : ℝ) * η t ≤ γ / 4 := fun t ht ↦ by
    have hceil : K_d ^ 2 * (d : ℝ) ^ 2 ≤ t := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_trans (le_max_right _ _) (le_max_right _ _)).trans ht))
    have hsq : (K_d * (d : ℝ)) ^ 2 ≤ (t : ℝ) + 2 := by linarith
    have hsqrt : K_d * (d : ℝ) ≤ ((t : ℝ) + 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_sq (mul_nonneg (by positivity) (Nat.cast_nonneg d))).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    have ht_pos : 0 < ((t : ℝ) + 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    dsimp only [η]; rw [powerLR_def]
    calc a₂ * (d : ℝ) * (c / ((t : ℝ) + 2) ^ (1 / 2 : ℝ))
        ≤ a₂ * (d : ℝ) * (c / (K_d * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc.le
            (mul_pos (by positivity) (by linarith)) hsqrt) (mul_nonneg ha₂.le (Nat.cast_nonneg d))
      _ = γ / 4 := by dsimp [K_d]; field_simp [ha₂.ne', hγ.ne', hc.ne', (by linarith : (d : ℝ) ≠ 0)]
  have hdec_t₁ : ∀ t, t₁ ≤ t → ceLoss data (W (t + 1)) ≤
      ceLoss data (W t) - (γ / 2) * η t * ceProxy data (W t) := fun t ht ↦ by
    have h1 := hadd t ((le_max_left _ _).trans ht)
    have h2 := ht_β t ((le_trans (le_max_left _ _) (le_max_right _ _)).trans ht)
    have h3 := ht_d_bd t ht; have hG := ceProxy_nonneg data (W t); have hηt := hη_nn t
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hηt hG),
      mul_le_mul_of_nonneg_right h3 (mul_nonneg hηt hG)]
  obtain ⟨t₂, ht₁₂, hsum_t₂, hloss_le⟩ :=
    exists_time_ceLoss_le_of_descent hn hη1 t₁ (by positivity : 0 < γ / 2) hdec_t₁
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt (Nat.zero_le t₁) ht₁₂
  have hloss_exp : ∀ t, t₂ ≤ t → ceLoss data (W t) ≤
      (Real.log 2 / (n : ℝ)) * Real.exp (-(γ / 4) * ∑ s ∈ Finset.Ico t₂ t, η s) := fun t ht ↦
    (ceLoss_le_exp_of_descent hn (by positivity : 0 ≤ γ / 2) hη_nn hloss_le
      (fun s hs ↦ hdec_t₁ s (ht₁₂.le.trans hs)) ht).trans_eq (by ring_nf)
  let C₁ := 2 * c * Real.sqrt ((t₀ : ℝ) + (t_β : ℝ) + K_d ^ 2 + 2)
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hS₀_bd : ∑ s ∈ Finset.range t₁, η s ≤ C₁ * (d : ℝ) := by
    have ht1_le : (t₁ : ℝ) + 1 ≤ ((t₀ : ℝ) + (t_β : ℝ) + K_d ^ 2 + 2) * (d : ℝ) ^ 2 := by
      have hceil_le : (Nat.ceil (K_d ^ 2 * (d : ℝ) ^ 2) : ℝ) < K_d ^ 2 * (d : ℝ) ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmax_nat : t₁ ≤ t₀ + t_β + Nat.ceil (K_d ^ 2 * (d : ℝ) ^ 2) := by
        dsimp [t₁]; omega
      have hmax : (t₁ : ℝ) ≤ (t₀ : ℝ) + (t_β : ℝ) + (Nat.ceil (K_d ^ 2 * (d : ℝ) ^ 2) : ℝ) := by
        exact_mod_cast hmax_nat
      have hd_sq : 1 ≤ (d : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hsum1 := sum_powerLR_le_of_lt_one hc.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) t₁
    have hsum2 : c * (((t₁ : ℝ) + 1) ^ (1 - (1 / 2 : ℝ)) - 1) / (1 - (1 / 2 : ℝ)) ≤
        2 * c * Real.sqrt ((t₁ : ℝ) + 1) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]; linarith
    have hrt : Real.sqrt ((t₁ : ℝ) + 1) ≤
        Real.sqrt ((t₀ : ℝ) + (t_β : ℝ) + K_d ^ 2 + 2) * (d : ℝ) :=
      (Real.sqrt_le_sqrt ht1_le).trans_eq (by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)])
    exact hsum1.trans (hsum2.trans (by dsimp [C₁]; nlinarith))
  have hWt₁_le : ceLoss data (W t₁) ≤ ceLoss data (W 0) + 2 * B * (C₁ * (d : ℝ)) := by
    have hsub := abs_ceLoss_sub_le hB nk (W t₁) (W 0)
    have hnorm := eval_sub_init_le_sum nk hη_nn
      (fun s ↦ isSteepestStep_norm_le (isNMDTraj_step hW s))
      (fun s ↦ isNMDTraj_update hW s) t₁
    nlinarith [le_abs_self (ceLoss data (W t₁) - ceLoss data (W 0))]
  let C_B := C₁ + η 0 + (4 * ceLoss data (W 0) + 8 * B * C₁) / (γ * Real.log 2)
  have hB₁_bd : ∑ s ∈ Finset.range t₂, η s ≤ C_B * (d : ℝ) * (n : ℝ) := by
    have hfrac : (2 * ceLoss data (W t₁)) / ((γ / 2) * (Real.log 2 / (n : ℝ))) ≤
        ((4 * ceLoss data (W 0) + 8 * B * C₁) / (γ * Real.log 2)) * (d : ℝ) * (n : ℝ) := by
      have hce0 := ceLoss_nonneg data (W 0)
      have hnum : 4 * (n : ℝ) * ceLoss data (W t₁) ≤
          (4 * ceLoss data (W 0) + 8 * B * C₁) * (d : ℝ) * (n : ℝ) := by
        have hstep1 : ceLoss data (W t₁) ≤ (ceLoss data (W 0) + 2 * B * C₁) * (d : ℝ) := by
          nlinarith [hd1, hce0]
        calc 4 * (n : ℝ) * ceLoss data (W t₁)
            ≤ 4 * (n : ℝ) * ((ceLoss data (W 0) + 2 * B * C₁) * (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep1 (by positivity)
          _ = (4 * ceLoss data (W 0) + 8 * B * C₁) * (d : ℝ) * (n : ℝ) := by ring
      have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hγ (Real.log_pos one_lt_two)).le
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      exact (le_of_eq (by dsimp only [γ]; field_simp [hn_ne, hγ.ne', hlog2.ne']; ring)).trans
        (hdiv.trans_eq (by ring))
    have hC1_dn : ∑ s ∈ Finset.range t₁, η s + η 0 ≤ (C₁ + η 0) * (d : ℝ) * (n : ℝ) := by
      have hstep : C₁ * (d : ℝ) + η 0 ≤ (C₁ + η 0) * (d : ℝ) := by nlinarith [hd1, hη_nn 0]
      exact (add_le_add hS₀_bd le_rfl).trans (hstep.trans
        (le_mul_of_one_le_right (mul_nonneg (add_nonneg hC₁_nn (hη_nn 0)) (Nat.cast_nonneg d))
          hn1))
    have hCB_eq : C_B * (d : ℝ) * (n : ℝ) = (C₁ + η 0) * (d : ℝ) * (n : ℝ) +
        ((4 * ceLoss data (W 0) + 8 * B * C₁) / (γ * Real.log 2)) * (d : ℝ) * (n : ℝ) := by
      dsimp [C_B]; ring
    linarith
  let Q_add := 4 * B * η 0 / (1 - Real.sqrt β₁)
  have hsq1 : Real.sqrt β₁ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ₁1)
  have hQ_nn : 0 ≤ Q_add :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_pos.le) (hη_nn 0)) (sub_pos.mpr hsq1).le
  have hgap := abstract_nmd_marginGap hn hk hsep hη1 ht₂_pos (by positivity : 0 < γ / 4)
    (mul_nonneg ha₂.le (Nat.cast_nonneg d)) hQ_nn
    (fun t ↦ eval_le_of_step_le nk hη_nn (fun s ↦ isSteepestStep_norm_le (isNMDTraj_step hW s))
      (fun s ↦ isNMDTraj_update hW s) t)
    hloss_le hloss_exp (fun t ht ↦ nmd_unnormMargin hn hk hB hη_anti hη_nn hβ₁0 hβ₁1
      ((le_max_left _ _).trans ht₁₂.le) hαM (fun s hs ↦ hadd s hs) hloss_le ht)
    (fun s hs ↦ ht_d_bd s (ht₁₂.le.trans hs))
  obtain ⟨T_sum, hT_sum, hsum_lb⟩ :=
    sum_powerLR_ge_rpow hc (a := 1 / 2) (by norm_num) (by norm_num)
  let C_A := Real.exp ((γ / 4) * η 0) / (γ / 4)
  let M_b := 16 * max 1 (max (2 * γ) (γ * (nk.eval (W 0) / η 0 + 1)))
  let C_fin := max (M_b * (C_A + C_B + Q_add) / c) (32 * a₂ * c)
  have hCA_nn : 0 ≤ C_A := by dsimp [C_A]; positivity
  have hCB_nn : 0 ≤ C_B := by
    dsimp [C_B]
    exact add_nonneg (add_nonneg hC₁_nn (hη_nn 0)) (div_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (ceLoss_nonneg data (W 0)))
      (mul_nonneg (mul_nonneg (by norm_num) hB_pos.le) hC₁_nn))
      (mul_pos hγ (Real.log_pos one_lt_two)).le)
  have hMb_nn : 0 ≤ M_b := by dsimp [M_b]; positivity
  have hCfin_pos : 0 < C_fin := by
    dsimp [C_fin]; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C_fin, max (t₂ + 1) (max T_sum 2), hCfin_pos, fun t ht ↦ ?_⟩
  have ht_gt : t₂ < t := Nat.lt_of_succ_le ((le_max_left _ _).trans ht)
  have htT : T_sum ≤ t := (le_trans (le_max_left _ _) (le_max_right _ _)).trans ht
  have ht2 : 2 ≤ t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans ht
  obtain ⟨hnorm_pos, hbd⟩ := hgap t ht_gt
  refine ⟨hnorm_pos, hbd.trans ?_⟩
  have hA := sum_mul_exp_neg_sum_le (by positivity : 0 < γ / 4) hη_anti hη_nn ht_gt.le
  have hQsq := sum_powerLR_sq_le_eq_half c t₂ ht2
  have hden : c * (t : ℝ) ^ (1 / 2 : ℝ) ≤ ∑ s ∈ Finset.range t, η s :=
    (hsum_lb t htT).trans_eq' (by norm_num)
  have ht_pos : (0 : ℝ) < (t : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < t)) _
  have hdn : (1 : ℝ) ≤ (d : ℝ) * (n : ℝ) := by nlinarith
  have hnum1 : M_b * ((∑ s ∈ Finset.Ico t₂ t,
        η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
        ∑ s ∈ Finset.range t₂, η s + Q_add) ≤
      M_b * (C_A + C_B + Q_add) * ((d : ℝ) * (n : ℝ)) := by
    have hA' : ∑ s ∈ Finset.Ico t₂ t, η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ) ≤
        C_A := hA
    have h1 : (∑ s ∈ Finset.Ico t₂ t, η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
        ∑ s ∈ Finset.range t₂, η s + Q_add ≤ (C_A + C_B + Q_add) * ((d : ℝ) * (n : ℝ)) := by
      have hCA_dn : C_A ≤ C_A * ((d : ℝ) * (n : ℝ)) := le_mul_of_one_le_right hCA_nn hdn
      have hQ_dn : Q_add ≤ Q_add * ((d : ℝ) * (n : ℝ)) := le_mul_of_one_le_right hQ_nn hdn
      dsimp only [η] at hB₁_bd ⊢; linarith
    exact (mul_le_mul_of_nonneg_left h1 hMb_nn).trans_eq (by ring)
  have hnum2 : 16 * (a₂ * (d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) ≤
      32 * a₂ * c ^ 2 * ((d : ℝ) * Real.log (t : ℝ)) := by
    have h1 : a₂ * (d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2 ≤
        2 * a₂ * c ^ 2 * ((d : ℝ) * Real.log (t : ℝ)) := by
      dsimp only [η]
      exact (mul_le_mul_of_nonneg_left hQsq (mul_nonneg ha₂.le (Nat.cast_nonneg d))).trans_eq
        (by ring)
    linarith
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have hup_nn : 0 ≤ M_b * (C_A + C_B + Q_add) * ((d : ℝ) * (n : ℝ)) +
      32 * a₂ * c ^ 2 * ((d : ℝ) * Real.log (t : ℝ)) :=
    add_nonneg (mul_nonneg (mul_nonneg hMb_nn (add_nonneg (add_nonneg hCA_nn hCB_nn) hQ_nn))
      (by positivity)) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha₂.le) (sq_nonneg c))
      (mul_nonneg (Nat.cast_nonneg d) hlog_nn))
  calc M_b * ((∑ s ∈ Finset.Ico t₂ t, η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
          ∑ s ∈ Finset.range t₂, η s + Q_add) / ∑ s ∈ Finset.range t, η s +
        16 * (a₂ * (d : ℝ) * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) / ∑ s ∈ Finset.range t, η s
      ≤ (M_b * (C_A + C_B + Q_add) * ((d : ℝ) * (n : ℝ)) +
          32 * a₂ * c ^ 2 * ((d : ℝ) * Real.log (t : ℝ))) / (c * (t : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [← add_div]
          exact div_le_div₀ hup_nn (add_le_add hnum1 hnum2) (mul_pos hc ht_pos) hden
    _ ≤ C_fin * ((d : ℝ) * Real.log (t : ℝ) + (d : ℝ) * (n : ℝ)) / (t : ℝ) ^ (1 / 2 : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hc ht_pos) ht_pos]
          have hC1 : M_b * (C_A + C_B + Q_add) ≤ C_fin * c :=
            (div_le_iff₀ hc).mp (le_max_left _ _)
          have hC2 : 32 * a₂ * c ≤ C_fin := le_max_right _ _
          have hC2' : 32 * a₂ * c ^ 2 ≤ C_fin * c := by
            calc 32 * a₂ * c ^ 2 = (32 * a₂ * c) * c := by ring
              _ ≤ C_fin * c := mul_le_mul_of_nonneg_right hC2 hc.le
          have hdn_nn : 0 ≤ (d : ℝ) * (n : ℝ) := by positivity
          have hdlog_nn : 0 ≤ (d : ℝ) * Real.log (t : ℝ) := mul_nonneg (Nat.cast_nonneg d) hlog_nn
          have hl1 := mul_le_mul_of_nonneg_right hC1 hdn_nn
          have hl2 := mul_le_mul_of_nonneg_right hC2' hdlog_nn
          calc (M_b * (C_A + C_B + Q_add) * ((d : ℝ) * (n : ℝ)) +
                32 * a₂ * c ^ 2 * ((d : ℝ) * Real.log (t : ℝ))) * (t : ℝ) ^ (1 / 2 : ℝ)
              ≤ (C_fin * c * ((d : ℝ) * (n : ℝ)) +
                  C_fin * c * ((d : ℝ) * Real.log (t : ℝ))) * (t : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right (add_le_add hl1 hl2) ht_pos.le
            _ = C_fin * ((d : ℝ) * Real.log (t : ℝ) + (d : ℝ) * (n : ℝ)) *
                  (c * (t : ℝ) ^ (1 / 2 : ℝ)) := by ring

end NMDConvergence

end Papers.arxiv_2502_04664
