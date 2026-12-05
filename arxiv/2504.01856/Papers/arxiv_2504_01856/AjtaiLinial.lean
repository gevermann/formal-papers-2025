module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Mohit Gurumukhani,
   Noam Ringach, Rocco A. Servedio, "Improved Bounds for Coin Flipping, Leader Election, and
   Random Selection", arXiv:2504.01856, https://arxiv.org/abs/2504.01856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Resilience
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.CoalitionalInfluence
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_01856.AjtaiLinialClauses
import Papers.arxiv_2504_01856.AjtaiLinialMoments

/-!
# Ajtai–Linial Optimal Resilient Boolean Function

This module gives a self-contained proof, under standard Lean axioms, of the Ajtai–Linial (1993)
existence theorem for nearly balanced Boolean functions with optimal coalitional resilience
`O(q * (log₂ n)^2 / n)` against coalitions of size `q` (used as `lem: resilient function` in
Section 5 of `arXiv:2504.01856`), assembling the moment/tail lemmas from `AjtaiLinialMoments.lean`
and the permuted-`Tribes` influence estimates from `AjtaiLinialClauses.lean`.

## Main results

* `Papers.arxiv_2504_01856.exists_ajtai_linial_resilient`: for every `n ≥ 1`, there exists
  `f : (Fin n → Bool) → Bool` with `|Pr[f = true] - 1/2| ≤ 2^60 * n^(-0.99)` and
  `coalitionInfluence uniform Q f ≤ 3 * 10^6 * #Q * (log₂ n)^2 / n` for all coalitions `Q`.
* `Papers.arxiv_2504_01856.abs_expect_adv_sub_half_le_of_coalitionInfluence`: translates
  balance and coalitional influence bounds into closeness to a fair coin flip against any
  adversarial coalition strategy.
-/

public section

namespace Papers.arxiv_2504_01856

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Balance expectation for random conjunctions of permuted `Tribes` clauses -/

private theorem al_balance_expect_lt {n w T K : ℕ} (hsmall : 2 ^ 60 ≤ n)
    (hw_pos : 1 ≤ w) (hTw : T * w ≤ n) (hfree : n ≤ 4 * (n - T * w))
    (hK : (K : ℝ) = 20000 * (n : ℝ) ^ 2)
    (hq_hi : (1 - (2⁻¹ : ℝ) ^ w) ^ T ≤ 1 / (n : ℝ) ^ 2)
    (hq_lo : 1 / (2 * (n : ℝ) ^ 2) < (1 - (2⁻¹ : ℝ) ^ w) ^ T)
    (hD_bound : (T : ℝ) * (w : ℝ) / (2 * ((2 : ℝ) ^ w - 1)) ≤ √(n : ℝ) / 200)
    (hTw4_bound : (T : ℝ) * (w : ℝ) ^ 4 + (n : ℝ) ≤ (n : ℝ) ^ 2 / 256) :
    (𝔼 Ps : Fin K → Equiv.Perm (Fin n),
      𝔼 x : Fin n → Bool, if alConjTribes n w T hTw K Ps K x = true then (1 : ℝ) else 0) <
      1 / 2 - 1 / 2000 := by
  set q : ℝ := (1 - (2⁻¹ : ℝ) ^ w) ^ T
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hq_pos : 0 < q := lt_trans (by positivity) hq_lo
  set m_plus : ℕ := n / 2 + Nat.floor (√(n : ℝ) / 200)
  let q_wt (m : ℕ) : ℝ :=
    𝔼 π : Equiv.Perm (Fin n), if alClause n w T hTw π (stdVec n m) = false then (1 : ℝ) else 0
  have hq_wt_eq (x : Fin n → Bool) :
      (𝔼 π : Equiv.Perm (Fin n), if alClause n w T hTw π x = false then (1 : ℝ) else 0) =
        q_wt (hammingWt x) := by
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_stdVec x
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulLeft σ
    symm
    refine Fintype.expect_equiv e _ _ fun π => ?_
    have heq : (stdVec n (hammingWt x)) ∘ π = x ∘ (σ * π) := by rw [← hσ]; rfl
    simp only [alClause_eq_tribesN_comp, e, Equiv.coe_mulLeft, heq]
  have hq_wt_anti {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : q_wt m₂ ≤ q_wt m₁ := by
    refine expect_le_expect fun π _ => ?_
    have hle : stdVec n m₁ ≤ stdVec n m₂ := stdVec_mono hm
    by_cases h2 : alClause n w T hTw π (stdVec n m₂) = false
    · have h1 : alClause n w T hTw π (stdVec n m₁) = false :=
        le_bot_iff.mp ((alClause_monotone n w T hTw π hle).trans_eq h2)
      rw [ite_eq_left h2, ite_eq_left h1]
    · rw [ite_eq_right h2]; split_ifs <;> norm_num
  have hq_mplus_ge : q / 64 ≤ q_wt m_plus := by
    have h1 := prob_wt_ge_and_tribesN_false_ge hsmall hw_pos hTw hfree hD_bound hTw4_bound
    have h2 :
        (𝔼 y : Fin n → Bool, if m_plus ≤ hammingWt y ∧ tribesN n w T hTw y = false
          then (1 : ℝ) else 0) =
        𝔼 y : Fin n → Bool, (if m_plus ≤ hammingWt y then (1 : ℝ) else 0) * q_wt (hammingWt y) := by
      have hinv (π : Equiv.Perm (Fin n)) :
          (𝔼 y : Fin n → Bool, if m_plus ≤ hammingWt y ∧ tribesN n w T hTw y = false
            then (1 : ℝ) else 0) =
          𝔼 x : Fin n → Bool, if m_plus ≤ hammingWt x ∧ alClause n w T hTw π x = false
            then (1 : ℝ) else 0 := by
        let e : (Fin n → Bool) ≃ (Fin n → Bool) := π.arrowCongr (Equiv.refl Bool)
        symm
        refine Fintype.expect_equiv e.symm _ _ fun x => ?_
        have hwt : hammingWt (x ∘ π) = hammingWt x := by
          refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
          · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact π.injective h
          · intro j hj
            exact ⟨π.symm j, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hj).2⟩,
              π.apply_symm_apply j⟩
        have heq : (e.symm x) = x ∘ π := rfl
        simp only [alClause_eq_tribesN_comp, heq, hwt]
      calc (𝔼 y : Fin n → Bool, if m_plus ≤ hammingWt y ∧ tribesN n w T hTw y = false
            then (1 : ℝ) else 0)
          = 𝔼 π : Equiv.Perm (Fin n),
              𝔼 x : Fin n → Bool, if m_plus ≤ hammingWt x ∧ alClause n w T hTw π x = false
                then (1 : ℝ) else 0 := by simp_rw [← hinv, Fintype.expect_const]
        _ = 𝔼 x : Fin n → Bool,
              𝔼 π : Equiv.Perm (Fin n), if m_plus ≤ hammingWt x ∧ alClause n w T hTw π x = false
                then (1 : ℝ) else 0 := expect_comm _ _ _
        _ = 𝔼 x : Fin n → Bool,
              (if m_plus ≤ hammingWt x then (1 : ℝ) else 0) * q_wt (hammingWt x) := by
              refine expect_congr rfl fun x _ => ?_
              by_cases hx : m_plus ≤ hammingWt x
              · simp [hx, hq_wt_eq x]
              · simp [hx]
    have h3 : (𝔼 y : Fin n → Bool, (if m_plus ≤ hammingWt y then (1 : ℝ) else 0) *
          q_wt (hammingWt y)) ≤ q_wt m_plus := by
      refine (expect_le_expect fun y _ => ?_).trans_eq (Fintype.expect_const _)
      by_cases hy : m_plus ≤ hammingWt y
      · rw [ite_eq_left hy, one_mul]; exact hq_wt_anti hy
      · rw [ite_eq_right hy, zero_mul]
        exact expect_nonneg fun _ _ => by split_ifs <;> norm_num
    have h1' : q / 64 ≤
        𝔼 y : Fin n → Bool, if m_plus ≤ hammingWt y ∧ tribesN n w T hTw y = false
          then (1 : ℝ) else 0 := h1
    linarith only [h1', h2, h3]
  have hfub :
      (𝔼 Ps : Fin K → Equiv.Perm (Fin n),
        𝔼 x : Fin n → Bool, if alConjTribes n w T hTw K Ps K x = true then (1 : ℝ) else 0) =
      𝔼 x : Fin n → Bool, (1 - q_wt (hammingWt x)) ^ K := by
    rw [expect_comm]
    refine expect_congr rfl fun x _ => ?_
    have hpt (Ps : Fin K → Equiv.Perm (Fin n)) :
        (if alConjTribes n w T hTw K Ps K x = true then (1 : ℝ) else 0) =
          ∏ r : Fin K, if alClause n w T hTw (Ps r) x = true then (1 : ℝ) else 0 := by
      have hiff : alConjTribes n w T hTw K Ps K x = true ↔
          ∀ r : Fin K, alClause n w T hTw (Ps r) x = true := by
        simp [alConjTribes_eq_true_iff]
      rw [if_congr hiff rfl rfl]
      by_cases h : ∀ r : Fin K, alClause n w T hTw (Ps r) x = true
      · rw [ite_eq_left h]
        symm
        exact prod_eq_one fun r _ => ite_eq_left (h r)
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨r, hr⟩ := h
        symm
        exact prod_eq_zero (mem_univ r) (ite_eq_right hr)
    simp_rw [hpt]
    rw [← Fintype.prod_expect (g := fun (_ : Fin K) (π : Equiv.Perm (Fin n)) =>
      if alClause n w T hTw π x = true then (1 : ℝ) else 0)]
    have hcoord : (𝔼 π : Equiv.Perm (Fin n), if alClause n w T hTw π x = true then (1 : ℝ) else 0) =
        1 - q_wt (hammingWt x) := by
      rw [← hq_wt_eq x]
      have h1 (π : Equiv.Perm (Fin n)) :
          (if alClause n w T hTw π x = true then (1 : ℝ) else 0) =
            1 - if alClause n w T hTw π x = false then (1 : ℝ) else 0 := by
        cases alClause n w T hTw π x <;> norm_num
      simp_rw [h1, expect_sub_distrib, Fintype.expect_const]
    simp [hcoord]
  rw [hfub]
  have hsmall_pow : (1 - q / 64) ^ K ≤ 1 / 10000 := by
    have hKq : (100 : ℝ) ≤ (K : ℝ) * (q / 64) := by
      rw [hK]
      calc (100 : ℝ) ≤ (20000 * (n : ℝ) ^ 2) * (1 / (2 * (n : ℝ) ^ 2) / 64) := by
            field_simp [hn_pos.ne']; norm_num
        _ ≤ (20000 * (n : ℝ) ^ 2) * (q / 64) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq_lo.le (by norm_num))
              (by positivity)
    have hq64 : q / 64 ≤ 1 := by
      have : 1 / (n : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith only [hn_ge1]) (by positivity)
      linarith only [hq_hi, this]
    calc (1 - q / 64) ^ K ≤ Real.exp (-(q / 64)) ^ K :=
          pow_le_pow_left₀ (by linarith only [hq64]) (Real.one_sub_le_exp_neg _) K
      _ = Real.exp (-((K : ℝ) * (q / 64))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith only [hKq])
      _ ≤ 1 / 10000 := by
          rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 100) (by norm_num)]
          have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100) 4
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
          norm_num at hsum; linarith only [hsum]
  have hpt (x : Fin n → Bool) :
      (1 - q_wt (hammingWt x)) ^ K ≤
        1 / 10000 + if m_plus < hammingWt x then (1 : ℝ) else 0 := by
    have hq01 : 0 ≤ q_wt (hammingWt x) ∧ q_wt (hammingWt x) ≤ 1 :=
      ⟨expect_nonneg fun _ _ => by split_ifs <;> norm_num,
       expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num⟩
    by_cases hx : hammingWt x ≤ m_plus
    · rw [ite_eq_right (not_lt.mpr hx), add_zero]
      have hqge : q / 64 ≤ q_wt (hammingWt x) := hq_mplus_ge.trans (hq_wt_anti hx)
      exact (pow_le_pow_left₀ (by linarith only [hq01.2]) (by linarith only [hqge]) K).trans
        hsmall_pow
    · rw [ite_eq_left (not_le.mp hx)]
      have h1 : (1 - q_wt (hammingWt x)) ^ K ≤ 1 :=
        pow_le_one₀ (by linarith only [hq01.2]) (by linarith only [hq01.1])
      linarith only [h1]
  have hslice := prob_hammingWt_le_middle_slice hsmall
  have hcomp :
      (𝔼 x : Fin n → Bool, if hammingWt x ≤ m_plus then (1 : ℝ) else 0) +
      (𝔼 x : Fin n → Bool, if m_plus < hammingWt x then (1 : ℝ) else 0) = 1 := by
    rw [← expect_add_distrib]
    refine (expect_congr rfl fun x _ => ?_).trans (Fintype.expect_const 1)
    by_cases h : hammingWt x ≤ m_plus
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (not_le.mp h), zero_add]
  have hexp := expect_le_expect fun x (_ : x ∈ univ) => hpt x
  rw [expect_add_distrib, Fintype.expect_const] at hexp
  linarith only [hslice, hcomp, hexp]

/-! ### Main Ajtai–Linial (1993) resilient function theorem -/

/-- **Ajtai–Linial (1993) optimal resilient Boolean function** (proved unconditionally under
standard Lean axioms): for every `n ≥ 1`, there exists `f : (Fin n → Bool) → Bool` such that:
1. `|Pr[f = true] - 1 / 2| ≤ 2 ^ 60 * n ^ (-0.99)`; and
2. for every coalition `Q ⊆ Fin n`,
   `coalitionInfluence uniform Q f ≤ 3 * 10 ^ 6 * #Q * (log₂ n) ^ 2 / n`. -/
theorem exists_ajtai_linial_resilient {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      |(𝔼 x : Fin n → Bool, if f x = true then (1 : ℝ) else 0) - 1 / 2| ≤
        (2 ^ 60 : ℝ) * (n : ℝ) ^ (-(0.99 : ℝ)) ∧
      ∀ Q : Finset (Fin n),
        coalitionInfluence (uniformOfFintype (Fin n → Bool)) Q f ≤
          (3 * 10 ^ 6 : ℝ) * (#Q : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) := by
  by_cases hsmall : n < 2 ^ 60
  · refine ⟨fun _ => false, ?_, fun Q => ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, expect_const_zero, zero_sub, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hpow : (n : ℝ) ^ (0.99 : ℝ) ≤ (2 ^ 60 : ℝ) :=
        (Real.rpow_le_self_of_one_le hn_ge1 (by norm_num)).trans (by exact_mod_cast hsmall.le)
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      linarith
    · rw [coalitionInfluence_eq_zero_of_forall_not _ fun _ => not_isUndetermined_const false]
      positivity
  · push Not at hsmall
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
    set L : ℝ := Real.log (n : ℝ)
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_lt : Real.log 2 < (0.70 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hL_ge40 : (40 : ℝ) ≤ L := by
      have h260 : (2 : ℝ) ^ (60 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hsmall
      have hlog : Real.log ((2 : ℝ) ^ (60 : ℕ)) ≤ L := Real.log_le_log (by positivity) h260
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog, hlog2_gt]
    have hL_le_logb : L ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
      nlinarith only [hL_ge40, hlog2_lt]
    have hL_rpow : L ≤ 12 * (n : ℝ) ^ ((1 : ℝ) / 12) := log_le_mul_rpow_inv hn_pos (by norm_num)
    have hLsq_rpow : L ^ 2 ≤ 144 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
      have h1 := pow_le_pow_left₀ (by linarith only [hL_ge40]) hL_rpow 2
      have h2 : (12 * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 2 = 144 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
      linarith only [h1, h2]
    have hn13_ge : (2 : ℝ) ^ (20 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : ((2 : ℝ) ^ (20 : ℕ)) ^ (3 : ℕ) ≤ (n : ℝ) := by
        have : (2 ^ 20) ^ 3 ≤ n := by norm_num at hsmall ⊢; omega
        exact_mod_cast this
      calc (2 : ℝ) ^ (20 : ℕ) = (((2 : ℝ) ^ (20 : ℕ)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (20 : ℕ)), ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hn56_ge : (2 : ℝ) ^ (50 : ℕ) ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := by
      have h1 : ((2 : ℝ) ^ (50 : ℕ)) ^ (6 : ℕ) ≤ (n : ℝ) ^ (5 : ℕ) := by
        have h2 : (2 : ℝ) ^ (60 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hsmall
        have h3 := pow_le_pow_left₀ (by positivity) h2 5
        calc ((2 : ℝ) ^ (50 : ℕ)) ^ (6 : ℕ) = ((2 : ℝ) ^ (60 : ℕ)) ^ (5 : ℕ) := by ring
          _ ≤ (n : ℝ) ^ (5 : ℕ) := h3
      calc (2 : ℝ) ^ (50 : ℕ) = (((2 : ℝ) ^ (50 : ℕ)) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (50 : ℕ)), ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ ((n : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (n : ℝ) ^ ((5 : ℝ) / 6) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    set w : ℕ := Nat.floor (Real.logb 2 ((n : ℝ) / (6 * L ^ 2)))
    have harg_ge : (2 : ℝ) ^ (40 : ℕ) ≤ (n : ℝ) / (6 * L ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hsplit : (n : ℝ) = (n : ℝ) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h40 : (2 : ℝ) ^ (40 : ℕ) * (6 * 144) ≤ (2 : ℝ) ^ (50 : ℕ) := by norm_num
      calc (2 : ℝ) ^ (40 : ℕ) * (6 * L ^ 2)
          ≤ (2 : ℝ) ^ (40 : ℕ) * (6 * (144 * (n : ℝ) ^ ((1 : ℝ) / 6))) := by
            linarith only [hLsq_rpow]
        _ = ((2 : ℝ) ^ (40 : ℕ) * (6 * 144)) * (n : ℝ) ^ ((1 : ℝ) / 6) := by ring
        _ ≤ (n : ℝ) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_right (h40.trans hn56_ge) (by positivity)
        _ = (n : ℝ) := hsplit.symm
    have hlog_arg_ge40 : (40 : ℝ) ≤ Real.logb 2 ((n : ℝ) / (6 * L ^ 2)) := by
      calc (40 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (40 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
        _ ≤ Real.logb 2 ((n : ℝ) / (6 * L ^ 2)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ge
    have hw40 : 40 ≤ w := Nat.le_floor hlog_arg_ge40
    have hw_pos : 1 ≤ w := by omega
    have hw_le_log : (w : ℝ) ≤ Real.logb 2 ((n : ℝ) / (6 * L ^ 2)) :=
      Nat.floor_le (by linarith only [hlog_arg_ge40])
    have hw_lt : (w : ℝ) < 1.5 * L := by
      have hlt1 : Real.logb 2 ((n : ℝ) / (6 * L ^ 2)) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity)
          (div_le_self hn_pos.le (by nlinarith only [hL_ge40]))
      have hlt2 : Real.logb 2 (n : ℝ) < 1.5 * L := by
        rw [Real.logb, div_lt_iff₀ (Real.log_pos one_lt_two)]
        nlinarith only [hL_ge40, hlog2_gt]
      linarith only [hw_le_log, hlt1, hlt2]
    set pt : ℝ := (2⁻¹ : ℝ) ^ w
    have hpt_pos : 0 < pt := by positivity
    have hpt_lo : 6 * L ^ 2 / (n : ℝ) ≤ pt := by
      have h2w : (2 : ℝ) ^ w ≤ (n : ℝ) / (6 * L ^ 2) := by
        calc (2 : ℝ) ^ w = (2 : ℝ) ^ (w : ℝ) := (Real.rpow_natCast 2 w).symm
          _ ≤ (2 : ℝ) ^ Real.logb 2 ((n : ℝ) / (6 * L ^ 2)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hw_le_log
          _ = (n : ℝ) / (6 * L ^ 2) := Real.rpow_logb two_pos one_lt_two.ne' (by positivity)
      dsimp [pt]
      rw [inv_pow, div_le_iff₀ hn_pos, mul_comm ((2 : ℝ) ^ w)⁻¹, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at h2w
      linarith only [h2w]
    have hpt_hi : pt < 12 * L ^ 2 / (n : ℝ) := by
      have h2w : (n : ℝ) / (6 * L ^ 2) < 2 * (2 : ℝ) ^ w := by
        have hfl := Nat.lt_floor_add_one (Real.logb 2 ((n : ℝ) / (6 * L ^ 2)))
        calc (n : ℝ) / (6 * L ^ 2) = (2 : ℝ) ^ Real.logb 2 ((n : ℝ) / (6 * L ^ 2)) :=
              (Real.rpow_logb two_pos one_lt_two.ne' (by positivity)).symm
          _ < (2 : ℝ) ^ ((w : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hfl
          _ = 2 * (2 : ℝ) ^ w := by
              rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one, mul_comm]
      dsimp [pt]
      rw [inv_pow, inv_eq_one_div, div_lt_div_iff₀ (by positivity) hn_pos, one_mul]
      rw [div_lt_iff₀ (by positivity)] at h2w
      linarith only [h2w]
    have hpt_le_half : pt ≤ 1 / 2 := by
      dsimp [pt]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hw_pos).trans (by norm_num)
    set T_max : ℕ := 3 * n / (4 * w)
    have hTmax_spec : (1 - pt) ^ T_max ≤ 1 / (n : ℝ) ^ 2 := by
      have hTmax_ge : (n : ℝ) / (2 * L) - 1 ≤ (T_max : ℝ) := by
        have h1 : 3 * n - 4 * w < 4 * w * T_max + 1 := by
          have hdiv : 4 * w * T_max + 3 * n % (4 * w) = 3 * n := by
            dsimp [T_max]; exact Nat.div_add_mod (3 * n) (4 * w)
          have hmod := Nat.mod_lt (3 * n) (by omega : 0 < 4 * w)
          omega
        have h2 : 3 * (n : ℝ) - 4 * (w : ℝ) ≤ 4 * (w : ℝ) * (T_max : ℝ) := by
          have : 3 * n - 4 * w ≤ 4 * w * T_max := by omega
          have hsub : 4 * w ≤ 3 * n := by
            have hsplit : (n : ℝ) = (n : ℝ) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            have hL_le_n : L ≤ (n : ℝ) / 4 := by
              have h1' : 40 * L ≤ 144 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
                nlinarith only [hLsq_rpow, hL_ge40]
              have h2' : (2 : ℝ) ^ (50 : ℕ) * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (n : ℝ) := by
                conv_rhs => rw [hsplit]
                exact mul_le_mul_of_nonneg_right hn56_ge (by positivity)
              have h3' : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by positivity
              nlinarith only [h1', h2', h3']
            have : 4 * (w : ℝ) ≤ 3 * (n : ℝ) := by nlinarith only [hw_lt, hL_le_n]
            exact_mod_cast this
          have hcast : ((3 * n - 4 * w : ℕ) : ℝ) ≤ ((4 * w * T_max : ℕ) : ℝ) := by
            exact_mod_cast this
          rw [Nat.cast_sub hsub] at hcast
          push_cast at hcast; linarith only [hcast]
        have h3 : (3 * (n : ℝ)) / (4 * (w : ℝ)) - 1 ≤ (T_max : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [h2]
        have h4 : (n : ℝ) / (2 * L) ≤ 3 * (n : ℝ) / (4 * (w : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hw_lt, hn_pos]
        linarith only [h3, h4]
      have hprod : 2 * L ≤ (T_max : ℝ) * pt := by
        have h1 : ((n : ℝ) / (2 * L) - 1) * (6 * L ^ 2 / (n : ℝ)) ≤ (T_max : ℝ) * pt :=
          mul_le_mul hTmax_ge hpt_lo (by positivity) (Nat.cast_nonneg _)
        have h2 : ((n : ℝ) / (2 * L) - 1) * (6 * L ^ 2 / (n : ℝ)) =
            3 * L - 6 * L ^ 2 / (n : ℝ) := by
          field_simp [hn_pos.ne', (by linarith only [hL_ge40] : L ≠ 0)]; ring
        have h3 : 6 * L ^ 2 / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]
          have : (2 : ℝ) ^ (40 : ℕ) * (6 * L ^ 2) ≤ (n : ℝ) := by
            rwa [le_div_iff₀ (by positivity)] at harg_ge
          nlinarith only [this, show (1 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) by norm_num,
            show 0 ≤ 6 * L ^ 2 by positivity]
        linarith only [h1, h2, h3, hL_ge40]
      calc (1 - pt) ^ T_max ≤ Real.exp (-pt) ^ T_max :=
            pow_le_pow_left₀ (by linarith only [hpt_le_half]) (Real.one_sub_le_exp_neg pt) T_max
        _ = Real.exp (-((T_max : ℝ) * pt)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.mpr (by linarith only [hprod])
        _ = 1 / (n : ℝ) ^ 2 := by
            rw [Real.exp_neg, show 2 * L = (2 : ℕ) * Real.log (n : ℝ) by push_cast; rfl,
              Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
    have hT_ex : ∃ t : ℕ, (1 - pt) ^ t ≤ 1 / (n : ℝ) ^ 2 := ⟨T_max, hTmax_spec⟩
    set T : ℕ := Nat.find hT_ex
    have hT_le_max : T ≤ T_max := Nat.find_min' hT_ex hTmax_spec
    have hT_spec : (1 - pt) ^ T ≤ 1 / (n : ℝ) ^ 2 := Nat.find_spec hT_ex
    have hT_pos : 1 ≤ T := by
      by_contra h0
      have : T = 0 := by omega
      rw [this, pow_zero, one_le_div (pow_pos hn_pos 2)] at hT_spec
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (by norm_num) hsmall : 2 ≤ n)
      nlinarith only [hT_spec, hn2]
    have hTmax_mul : 4 * (T_max * w) ≤ 3 * n := by
      calc 4 * (T_max * w) = T_max * (4 * w) := by ring
        _ ≤ 3 * n := Nat.div_mul_le_self (3 * n) (4 * w)
    have hTw : T * w ≤ n := by
      have h1 : T_max * w ≤ 3 * n / 4 := by omega
      calc T * w ≤ T_max * w := Nat.mul_le_mul_right w hT_le_max
        _ ≤ 3 * n / 4 := h1
        _ ≤ n := by omega
    have hfree : n ≤ 4 * (n - T * w) := by
      have h1 : T_max * w ≤ 3 * n / 4 := by omega
      have : T * w ≤ 3 * n / 4 := (Nat.mul_le_mul_right w hT_le_max).trans h1
      omega
    set q : ℝ := (1 - pt) ^ T
    have hq_hi : q ≤ 1 / (n : ℝ) ^ 2 := hT_spec
    have hq_lo : 1 / (2 * (n : ℝ) ^ 2) < q := by
      have hprev : 1 / (n : ℝ) ^ 2 < (1 - pt) ^ (T - 1) :=
        not_le.mp (Nat.find_min hT_ex (by omega : T - 1 < T))
      have hq_eq : q = (1 - pt) * (1 - pt) ^ (T - 1) := by
        dsimp [q]; rw [← pow_succ', Nat.sub_add_cancel hT_pos]
      rw [hq_eq]
      have h12 : (1 / 2 : ℝ) ≤ 1 - pt := by linarith only [hpt_le_half]
      calc 1 / (2 * (n : ℝ) ^ 2) = (1 / 2) * (1 / (n : ℝ) ^ 2) := by ring
        _ < (1 / 2) * (1 - pt) ^ (T - 1) := mul_lt_mul_of_pos_left hprev (by norm_num)
        _ ≤ (1 - pt) * (1 - pt) ^ (T - 1) :=
            mul_le_mul_of_nonneg_right h12 (pow_nonneg (by linarith only [hpt_le_half]) _)
    have hq_pos : 0 < q := lt_trans (by positivity) hq_lo
    have hD_bound : (T : ℝ) * (w : ℝ) / (2 * ((2 : ℝ) ^ w - 1)) ≤ √(n : ℝ) / 200 := by
      have hTw_le : (T : ℝ) * (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTw
      have h2w_sub : (2 : ℝ) ^ w / 2 ≤ (2 : ℝ) ^ w - 1 := by
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast (Nat.pow_le_pow_right two_pos hw_pos)
        linarith only [h2]
      have h1 : (T : ℝ) * (w : ℝ) / (2 * ((2 : ℝ) ^ w - 1)) ≤ (n : ℝ) * pt := by
        calc (T : ℝ) * (w : ℝ) / (2 * ((2 : ℝ) ^ w - 1))
            ≤ (n : ℝ) / (2 * ((2 : ℝ) ^ w / 2)) :=
              div_le_div₀ hn_pos.le hTw_le (by positivity) (by linarith only [h2w_sub])
          _ = (n : ℝ) * pt := by dsimp [pt]; rw [inv_pow]; field_simp
      have h2 : (n : ℝ) * pt ≤ 12 * L ^ 2 := by
        have := mul_le_mul_of_nonneg_left hpt_hi.le hn_pos.le
        rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
      have h3 : 12 * L ^ 2 ≤ √(n : ℝ) / 200 := by
        have hsplit : √(n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
        have hc : (200 : ℝ) * 12 * 144 ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
        rw [le_div_iff₀ (by norm_num), hsplit]
        calc 12 * L ^ 2 * 200 ≤ 12 * (144 * (n : ℝ) ^ ((1 : ℝ) / 6)) * 200 := by
              linarith only [hLsq_rpow]
          _ = ((200 : ℝ) * 12 * 144) * (n : ℝ) ^ ((1 : ℝ) / 6) := by ring
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) :=
              mul_le_mul_of_nonneg_right (hc.trans hn13_ge) (by positivity)
      linarith only [h1, h2, h3]
    have hTw4_bound : (T : ℝ) * (w : ℝ) ^ 4 + (n : ℝ) ≤ (n : ℝ) ^ 2 / 256 := by
      have hTw_le : (T : ℝ) * (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTw
      have hw3 : (w : ℝ) ^ 3 ≤ 4 * L ^ 3 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg w) hw_lt.le 3
        have hL3pos : 0 ≤ L ^ 3 := pow_nonneg (by linarith only [hL_ge40]) 3
        have hpow : (1.5 * L) ^ 3 = 3.375 * L ^ 3 := by ring
        linarith only [h1, hpow, hL3pos]
      have hL3 : L ^ 3 ≤ 1728 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 := pow_le_pow_left₀ (by linarith only [hL_ge40]) hL_rpow 3
        have h2 : (12 * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 = 1728 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h1, h2]
      have h1 : (T : ℝ) * (w : ℝ) ^ 4 ≤ (n : ℝ) * (w : ℝ) ^ 3 := by
        have : (T : ℝ) * (w : ℝ) ^ 4 = ((T : ℝ) * (w : ℝ)) * (w : ℝ) ^ 3 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hTw_le (by positivity)
      have hn34 : (2 : ℝ) ^ (45 : ℕ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
        have h2 : ((2 : ℝ) ^ (45 : ℕ)) ^ (4 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) := by
          have h3 : (2 : ℝ) ^ (60 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hsmall
          have h4 := pow_le_pow_left₀ (by positivity) h3 3
          calc ((2 : ℝ) ^ (45 : ℕ)) ^ (4 : ℕ) = ((2 : ℝ) ^ (60 : ℕ)) ^ (3 : ℕ) := by ring
            _ ≤ (n : ℝ) ^ (3 : ℕ) := h4
        calc (2 : ℝ) ^ (45 : ℕ) = (((2 : ℝ) ^ (45 : ℕ)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (45 : ℕ)), ← Real.rpow_mul (by positivity)]
              norm_num
          _ ≤ ((n : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) h2 (by norm_num)
          _ = (n : ℝ) ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hsplit : (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsmall_c : (256 : ℝ) * (4 * 1728 + 1) ≤ (2 : ℝ) ^ (45 : ℕ) := by norm_num
      have h14_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hn_ge1 (by norm_num)
      have h2 : (w : ℝ) ^ 3 + 1 ≤ (4 * 1728 + 1) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        linarith only [hw3, hL3, h14_ge1]
      have h3 : (256 : ℝ) * ((w : ℝ) ^ 3 + 1) ≤ (n : ℝ) := by
        calc (256 : ℝ) * ((w : ℝ) ^ 3 + 1)
            ≤ ((256 : ℝ) * (4 * 1728 + 1)) * (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith only [h2]
          _ ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right (hsmall_c.trans hn34) (by positivity)
          _ = (n : ℝ) := hsplit.symm
      nlinarith only [h1, h3, hn_pos]
    set K : ℕ := 20000 * n ^ 2
    have hKcast : (K : ℝ) = 20000 * (n : ℝ) ^ 2 := by dsimp [K]; push_cast; ring
    set b_max : ℕ := Nat.floor ((n : ℝ) / (1000 * L ^ 2))
    have hb_max_le : (b_max : ℝ) ≤ (n : ℝ) / (1000 * L ^ 2) := Nat.floor_le (by positivity)
    let BadInf (Ps : Fin K → Equiv.Perm (Fin n)) : Prop :=
      ∃ Q : Finset (Fin n), 1 ≤ #Q ∧ #Q ≤ b_max ∧
        8 * (K : ℝ) * (#Q : ℝ) * pt ≤ ∑ r : Fin K, alScore1 n w T hTw Q (Ps r)
    classical
    have hBadInf_prob :
        (𝔼 Ps : Fin K → Equiv.Perm (Fin n), if BadInf Ps then (1 : ℝ) else 0) < 1 / 10000 := by
      simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using
        al_one_inf_bad_prob_lt hsmall hT_pos hTw hKcast hb_max_le hL_ge40 hw_lt hpt_lo hpt_le_half
          hq_pos
    have hbal_exp :
        (𝔼 Ps : Fin K → Equiv.Perm (Fin n),
          𝔼 x : Fin n → Bool, if alConjTribes n w T hTw K Ps K x = true then (1 : ℝ) else 0) <
          1 / 2 - 1 / 2000 :=
      al_balance_expect_lt hsmall hw_pos hTw hfree hKcast hq_hi hq_lo hD_bound hTw4_bound
    have hex_good : ∃ Ps : Fin K → Equiv.Perm (Fin n),
        ¬BadInf Ps ∧
        (𝔼 x : Fin n → Bool, if alConjTribes n w T hTw K Ps K x = true then (1 : ℝ) else 0) ≤
          1 / 2 := by
      by_contra hall
      push Not at hall
      have hpt (Ps : Fin K → Equiv.Perm (Fin n)) :
          (1 / 2 : ℝ) ≤
            (𝔼 x : Fin n → Bool, if alConjTribes n w T hTw K Ps K x = true then (1 : ℝ) else 0) +
            (1 / 2) * if BadInf Ps then (1 : ℝ) else 0 := by
        by_cases hb : BadInf Ps
        · rw [ite_eq_left hb, mul_one]
          have hnn : 0 ≤ 𝔼 x : Fin n → Bool,
              if alConjTribes n w T hTw K Ps K x = true then (1 : ℝ) else 0 :=
            expect_nonneg fun _ _ => by split_ifs <;> norm_num
          linarith only [hnn]
        · rw [ite_eq_right hb, mul_zero, add_zero]
          exact (hall Ps hb).le
      have hexp := (Fintype.expect_const (1 / 2 : ℝ)).symm.trans_le
        (expect_le_expect fun Ps (_ : Ps ∈ univ) => hpt Ps)
      rw [expect_add_distrib, ← mul_expect] at hexp
      linarith only [hexp, hbal_exp, hBadInf_prob]
    obtain ⟨Ps, hPs_inf, hPs_bal⟩ := hex_good
    have hk_ex : ∃ k : ℕ,
        (𝔼 x : Fin n → Bool, if alConjTribes n w T hTw K Ps k x = true then (1 : ℝ) else 0) ≤
          1 / 2 := ⟨K, hPs_bal⟩
    set kstar : ℕ := Nat.find hk_ex
    have hkstar_le : kstar ≤ K := Nat.find_min' hk_ex hPs_bal
    have hkstar_hi : (𝔼 x : Fin n → Bool,
        if alConjTribes n w T hTw K Ps kstar x = true then (1 : ℝ) else 0) ≤ 1 / 2 :=
      Nat.find_spec hk_ex
    have hkstar_pos : 1 ≤ kstar := by
      by_contra h0
      have : kstar = 0 := by omega
      have h1 : (𝔼 x : Fin n → Bool,
          if alConjTribes n w T hTw K Ps 0 x = true then (1 : ℝ) else 0) = 1 := by
        have htrue (x : Fin n → Bool) : alConjTribes n w T hTw K Ps 0 x = true := by
          simp [alConjTribes_eq_true_iff]
        simp [htrue]
      rw [this, h1] at hkstar_hi
      norm_num at hkstar_hi
    have hkstar_lo : 1 / 2 - 1 / (n : ℝ) ^ 2 ≤
        𝔼 x : Fin n → Bool, if alConjTribes n w T hTw K Ps kstar x = true then (1 : ℝ) else 0 := by
      have hprev : 1 / 2 <
          𝔼 x : Fin n → Bool,
            if alConjTribes n w T hTw K Ps (kstar - 1) x = true then (1 : ℝ) else 0 :=
        not_le.mp (Nat.find_min hk_ex (by omega : kstar - 1 < kstar))
      let r0 : Fin K := ⟨kstar - 1, by omega⟩
      have hdrop :
          (𝔼 x : Fin n → Bool,
            if alConjTribes n w T hTw K Ps (kstar - 1) x = true then (1 : ℝ) else 0) -
          (𝔼 x : Fin n → Bool,
            if alConjTribes n w T hTw K Ps kstar x = true then (1 : ℝ) else 0) ≤
            𝔼 x : Fin n → Bool, if alClause n w T hTw (Ps r0) x = false then (1 : ℝ) else 0 := by
        rw [← expect_sub_distrib]
        refine expect_le_expect fun x _ => ?_
        by_cases h1 : alConjTribes n w T hTw K Ps (kstar - 1) x = true
        · by_cases h2 : alConjTribes n w T hTw K Ps kstar x = true
          · rw [ite_eq_left h1, ite_eq_left h2, sub_self]; split_ifs <;> norm_num
          · rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
            have hf : alClause n w T hTw (Ps r0) x = false := by
              rw [alConjTribes_eq_true_iff] at h1 h2
              push Not at h2
              obtain ⟨r, hrk, hrf⟩ := h2
              have hreq : r = r0 := Fin.ext (by
                dsimp only [r0]
                by_contra hne
                exact hrf (h1 r (by omega)))
              exact Bool.eq_false_iff.mpr (hreq ▸ hrf)
            rw [ite_eq_left hf]
        · have h2 : alConjTribes n w T hTw K Ps kstar x ≠ true := fun ht => h1 (by
            rw [alConjTribes_eq_true_iff] at ht ⊢
            exact fun r hr => ht r (by omega))
          rw [ite_eq_right h1, ite_eq_right h2, sub_self]; split_ifs <;> norm_num
      rw [alClause_false_expect] at hdrop
      have hdrop' :
          (𝔼 x : Fin n → Bool,
            if alConjTribes n w T hTw K Ps (kstar - 1) x = true then (1 : ℝ) else 0) -
          (𝔼 x : Fin n → Bool,
            if alConjTribes n w T hTw K Ps kstar x = true then (1 : ℝ) else 0) ≤ q := hdrop
      linarith only [hprev, hdrop', hq_hi]
    refine ⟨alConjTribes n w T hTw K Ps kstar, ?_, fun Q => ?_⟩
    · have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
      have habs : |(𝔼 x : Fin n → Bool,
          if alConjTribes n w T hTw K Ps kstar x = true then (1 : ℝ) else 0) - 1 / 2| ≤
          1 / (n : ℝ) ^ 2 :=
        abs_le.mpr ⟨by linarith only [hkstar_lo], by linarith only [hkstar_hi, hinv_nn]⟩
      refine habs.trans ?_
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
        div_le_div_iff₀ (pow_pos hn_pos 2) (Real.rpow_pos_of_pos hn_pos _)]
      have h1 : (n : ℝ) ^ (0.99 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
        calc (n : ℝ) ^ (0.99 : ℝ) ≤ (n : ℝ) := Real.rpow_le_self_of_one_le hn_ge1 (by norm_num)
          _ ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith only [hn_ge1]
      have h2 : (1 : ℝ) ≤ (2 ^ 60 : ℝ) := by norm_num
      nlinarith only [h1, h2, show 0 ≤ (n : ℝ) ^ (2 : ℕ) by positivity]
    · by_cases hQ0 : #Q = 0
      · have hQe : Q = ∅ := card_eq_zero.mp hQ0
        subst hQe
        rw [coalitionInfluence_eq_zero_of_forall_not _ fun x ⟨y, z, hy, hz, hne⟩ =>
          hne (congrArg _ (funext fun i =>
            (hy i (notMem_empty i)).trans (hz i (notMem_empty i)).symm))]
        positivity
      · by_cases hQb : #Q ≤ b_max
        · rw [coalitionInfluence_eq_add]
          have hQb_real : (#Q : ℝ) ≤ (n : ℝ) / (1000 * L ^ 2) :=
            (Nat.cast_le.mpr hQb).trans hb_max_le
          have h0 := al_zero_inf_bound hn hTw hKcast (by linarith only [hL_ge40]) hpt_hi hpt_le_half
            hq_hi hq_pos Ps kstar Q hQb_real
          have h1_sum : ∑ r : Fin K, alScore1 n w T hTw Q (Ps r) < 8 * (K : ℝ) * (#Q : ℝ) * pt := by
            by_contra hge
            push Not at hge
            exact hPs_inf ⟨Q, Nat.pos_of_ne_zero hQ0, hQb, hge⟩
          have h1inf : coalitionInfluenceToward true Q (alConjTribes n w T hTw K Ps kstar) ≤
              q * ∑ r : Fin K, alScore1 n w T hTw Q (Ps r) := by
            rw [coalitionInfluenceToward_eq_of_monotone
              (alConjTribes_monotone n w T hTw K Ps kstar) true Q]
            have hstep :
                (𝔼 x : Fin n → Bool,
                  if alConjTribes n w T hTw K Ps kstar (Q.piecewise (fun _ => true) x) = true
                  then (1 : ℝ) else 0) -
                (𝔼 x : Fin n → Bool,
                  if alConjTribes n w T hTw K Ps kstar x = true then (1 : ℝ) else 0) ≤
                ∑ r : Fin K,
                  ((𝔼 x : Fin n →
                    Bool, if alClause n w T hTw (Ps r) x = false then (1 : ℝ) else 0) -
                   (𝔼 x : Fin n → Bool,
                     if alClause n w T hTw (Ps r) (Q.piecewise (fun _ => true) x) = false
                     then (1 : ℝ) else 0)) := by
              simp_rw [← expect_sub_distrib]
              rw [← expect_sum_comm]
              refine expect_le_expect fun x _ => ?_
              have hle_x : x ≤ Q.piecewise (fun _ => true) x := fun i => by
                by_cases hi : i ∈ Q <;> simp [hi]
              by_cases h1 : alConjTribes n w T hTw K Ps kstar x = true
              · have h2 : alConjTribes n w T hTw K Ps kstar (Q.piecewise (fun _ => true) x) =
                    true :=
                  top_le_iff.mp
                    (h1.symm.trans_le (alConjTribes_monotone n w T hTw K Ps kstar hle_x))
                rw [ite_eq_left h2, ite_eq_left h1, sub_self]
                exact sum_nonneg fun r _ => by
                  by_cases hr : alClause n w T hTw (Ps r) (Q.piecewise (fun _ => true) x) = false
                  · have hr2 : alClause n w T hTw (Ps r) x = false :=
                      le_bot_iff.mp ((alClause_monotone n w T hTw (Ps r) hle_x).trans_eq hr)
                    rw [ite_eq_left hr2, ite_eq_left hr, sub_self]
                  · rw [ite_eq_right hr, sub_zero]; split_ifs <;> norm_num
              · by_cases h2 :
                    alConjTribes n w T hTw K Ps kstar (Q.piecewise (fun _ => true) x) = true
                · rw [ite_eq_left h2, ite_eq_right h1, sub_zero]
                  rw [alConjTribes_eq_true_iff] at h1 h2
                  push Not at h1
                  obtain ⟨r₀, hr₀k, hr₀f⟩ := h1
                  have hr₀_eq_f : alClause n w T hTw (Ps r₀) x = false := Bool.eq_false_iff.mpr hr₀f
                  have hr₀_eq_t :
                      alClause n w T hTw (Ps r₀) (Q.piecewise (fun _ => true) x) = true :=
                    h2 r₀ hr₀k
                  refine (single_le_sum (f := fun r : Fin K =>
                    (if alClause n w T hTw (Ps r) x = false then (1 : ℝ) else 0) -
                    (if alClause n w T hTw (Ps r) (Q.piecewise (fun _ => true) x) = false
                      then (1 : ℝ) else 0))
                    (fun r _ => ?_) (mem_univ r₀)).trans' (by simp [hr₀_eq_f, hr₀_eq_t])
                  by_cases hr : alClause n w T hTw (Ps r) (Q.piecewise (fun _ => true) x) = false
                  · have hr2 : alClause n w T hTw (Ps r) x = false :=
                      le_bot_iff.mp ((alClause_monotone n w T hTw (Ps r) hle_x).trans_eq hr)
                    rw [ite_eq_left hr2, ite_eq_left hr, sub_self]
                  · rw [ite_eq_right hr, sub_zero]; split_ifs <;> norm_num
                · rw [ite_eq_right h2, ite_eq_right h1, sub_self]
                  exact sum_nonneg fun r _ => by
                    by_cases hr : alClause n w T hTw (Ps r) (Q.piecewise (fun _ => true) x) = false
                    · have hr2 : alClause n w T hTw (Ps r) x = false :=
                        le_bot_iff.mp ((alClause_monotone n w T hTw (Ps r) hle_x).trans_eq hr)
                      rw [ite_eq_left hr2, ite_eq_left hr, sub_self]
                    · rw [ite_eq_right hr, sub_zero]; split_ifs <;> norm_num
            refine hstep.trans_eq ?_
            rw [mul_sum]
            refine sum_congr rfl fun r _ => (mul_alScore1 hTw hq_pos Q (Ps r)).symm
          have h1_bound : coalitionInfluenceToward true Q (alConjTribes n w T hTw K Ps kstar) ≤
              1920000 * (#Q : ℝ) * L ^ 2 / (n : ℝ) := by
            calc coalitionInfluenceToward true Q (alConjTribes n w T hTw K Ps kstar)
                ≤ q * (8 * (K : ℝ) * (#Q : ℝ) * pt) :=
                  h1inf.trans (mul_le_mul_of_nonneg_left h1_sum.le hq_pos.le)
              _ ≤ (1 / (n : ℝ) ^ 2) *
                    (8 * (20000 * (n : ℝ) ^ 2) * (#Q : ℝ) * (12 * L ^ 2 / (n : ℝ))) := by
                  rw [hKcast]
                  have ha := mul_le_mul_of_nonneg_right hq_hi (by positivity :
                    (0 : ℝ) ≤ 8 * (20000 * (n : ℝ) ^ 2) * (#Q : ℝ))
                  have hb : q * (8 * (20000 * (n : ℝ) ^ 2) * (#Q : ℝ) * pt) =
                      (q * (8 * (20000 * (n : ℝ) ^ 2) * (#Q : ℝ))) * pt := by ring
                  have hc : (1 / (n : ℝ) ^ 2) * (8 * (20000 * (n : ℝ) ^ 2) * (#Q : ℝ) *
                      (12 * L ^ 2 / (n : ℝ))) =
                      ((1 / (n : ℝ) ^ 2) * (8 * (20000 * (n : ℝ) ^ 2) * (#Q : ℝ))) *
                        (12 * L ^ 2 / (n : ℝ)) := by ring
                  rw [hb, hc]
                  exact mul_le_mul ha hpt_hi.le hpt_pos.le (by positivity)
              _ = 1920000 * (#Q : ℝ) * L ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
          have hL2_le : L ^ 2 ≤ (Real.logb 2 (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hL_ge40]) hL_le_logb 2
          have hsum_eq :
              1920000 * (#Q : ℝ) * L ^ 2 / (n : ℝ) + 480000 * (#Q : ℝ) * L ^ 2 / (n : ℝ) =
                2400000 * (#Q : ℝ) * L ^ 2 / (n : ℝ) := by ring
          calc coalitionInfluenceToward true Q (alConjTribes n w T hTw K Ps kstar) +
                coalitionInfluenceToward false Q (alConjTribes n w T hTw K Ps kstar)
              ≤ 2400000 * (#Q : ℝ) * L ^ 2 / (n : ℝ) := by linarith only [h0, h1_bound, hsum_eq]
            _ ≤ (3 * 10 ^ 6 : ℝ) * (#Q : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ hn_pos.le
                have hnn : 0 ≤ (#Q : ℝ) * L ^ 2 := by positivity
                nlinarith only [hnn, mul_le_mul_of_nonneg_left hL2_le (Nat.cast_nonneg #Q)]
        · push Not at hQb
          have hgt : (n : ℝ) / (1000 * L ^ 2) < (#Q : ℝ) :=
            (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hQb)
          have h1le : (1 : ℝ) ≤ 1000 * (#Q : ℝ) * L ^ 2 / (n : ℝ) := by
            rw [one_le_div hn_pos]
            rw [div_lt_iff₀ (by positivity)] at hgt
            linarith only [hgt]
          have hL2_le : L ^ 2 ≤ (Real.logb 2 (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hL_ge40]) hL_le_logb 2
          refine (coalitionInfluence_le_one _ Q _).trans (h1le.trans ?_)
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          have hnn : 0 ≤ (#Q : ℝ) * L ^ 2 := by positivity
          nlinarith only [hnn, mul_le_mul_of_nonneg_left hL2_le (Nat.cast_nonneg #Q)]

/-- Translates balance and coalitional influence bounds into closeness to a fair coin flip against
any adversarial strategy controlling a coalition `Q`. -/
theorem abs_expect_adv_sub_half_le_of_coalitionInfluence {n : ℕ}
    (f : (Fin n → Bool) → Bool) (Q : Finset (Fin n))
    (A : (↥Qᶜ → Bool) → (↥Q → Bool)) :
    |(𝔼 y : ↥Qᶜ → Bool,
        if f (fun i => if h : i ∈ Q then A y ⟨i, h⟩ else y ⟨i, mem_compl.mpr h⟩) = true
        then (1 : ℝ) else 0) - 1 / 2| ≤
      |(𝔼 x : Fin n → Bool, if f x = true then (1 : ℝ) else 0) - 1 / 2| +
      coalitionInfluence (uniformOfFintype (Fin n → Bool)) Q f := by
  classical
  let xA (x : Fin n → Bool) : Fin n → Bool :=
    fun i => if h : i ∈ Q then A (fun j => x j.1) ⟨i, h⟩ else x i
  have hadv_eq :
      (𝔼 y : ↥Qᶜ → Bool,
        if f (fun i => if h : i ∈ Q then A y ⟨i, h⟩ else y ⟨i, mem_compl.mpr h⟩) = true
        then (1 : ℝ) else 0) =
      𝔼 x : Fin n → Bool, if f (xA x) = true then (1 : ℝ) else 0 := by
    let e : (Fin n → Bool) ≃ (↥Q → Bool) × (↥Qᶜ → Bool) :=
      { toFun := fun x => (fun i => x i.1, fun j => x j.1)
        invFun := fun p i => if h : i ∈ Q then p.1 ⟨i, h⟩ else p.2 ⟨i, mem_compl.mpr h⟩
        left_inv := fun x => funext fun i => by by_cases h : i ∈ Q <;> simp [h]
        right_inv := fun ⟨p₁, p₂⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
          (funext fun ⟨j, hj⟩ => by have hnot : j ∉ Q := mem_compl.mp hj; simp [hnot]) }
    symm
    rw [Fintype.expect_equiv e _
      (fun p => if f (fun i => if h : i ∈ Q then A p.2 ⟨i, h⟩ else p.2 ⟨i, mem_compl.mpr h⟩) = true
        then (1 : ℝ) else 0)
      (fun x => by
        have hx : xA x =
          fun i => if h : i ∈ Q then A (e x).2 ⟨i, h⟩ else (e x).2 ⟨i, mem_compl.mpr h⟩ := by
          funext i; by_cases h : i ∈ Q <;> simp [xA, e, h]
        rw [hx]),
      Fintype.expect_prod_type]
    simp
  have hdiff :
      |(𝔼 x : Fin n → Bool, if f (xA x) = true then (1 : ℝ) else 0) -
       (𝔼 x : Fin n → Bool, if f x = true then (1 : ℝ) else 0)| ≤
        coalitionInfluence (uniformOfFintype (Fin n → Bool)) Q f := by
    rw [coalitionInfluence_uniformOfFintype, ← expect_sub_distrib, expect_eq_sum_div_card,
      expect_eq_sum_div_card, card_univ, abs_div,
      abs_of_pos (show (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) from
        Nat.cast_pos.mpr Fintype.card_pos)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    by_cases hfx : f (xA x) = f x
    · rw [hfx, sub_self, abs_zero]; split_ifs <;> norm_num
    · have hund : IsUndetermined Q f x :=
        ⟨xA x, x, fun i hi => by simp [xA, hi], fun _ _ => rfl, hfx⟩
      rw [ite_eq_left hund]
      cases f (xA x) <;> cases f x <;> norm_num
  rw [hadv_eq]
  have htri := abs_sub_le
    (𝔼 x : Fin n → Bool, if f (xA x) = true then (1 : ℝ) else 0)
    (𝔼 x : Fin n → Bool, if f x = true then (1 : ℝ) else 0) (1 / 2)
  linarith

end Papers.arxiv_2504_01856
