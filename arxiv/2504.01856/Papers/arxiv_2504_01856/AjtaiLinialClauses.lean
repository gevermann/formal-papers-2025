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

public import CslibFrontier.Foundations.BooleanAnalysis.CoalitionalInfluence
public import Mathlib.Algebra.Group.Indicator
public import Papers.arxiv_2504_01856.AjtaiLinialMoments
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permuted-Tribes Clauses and Coalitional Influence Bounds for Ajtai–Linial

This module provides the binomial middle-slice bound and the permuted-`Tribes` conjunction
definitions and coalitional-influence estimates (`al_zero_inf_bound`, `al_score1_mean_le`,
`al_one_inf_bad_prob_lt`) used to prove the Ajtai–Linial (1993) resilient Boolean function
theorem in `AjtaiLinial.lean`.

## Main definitions

* `Papers.arxiv_2504_01856.alClause`: a single coordinate-permuted `tribesN` clause.
* `Papers.arxiv_2504_01856.alConjTribes`: conjunction of the first `k` permuted clauses.
* `Papers.arxiv_2504_01856.alScore1`: normalized `1`-influence score of a clause on a coalition.

## Main results

* `Papers.arxiv_2504_01856.prob_hammingWt_le_middle_slice`: middle-slice binomial weight lower
  bound `Pr[hammingWt x ≤ n / 2 + ⌊√n / 200⌋] ≥ 1 / 2 + 1 / 1500` for `n ≥ 2 ^ 60`.
* `Papers.arxiv_2504_01856.al_zero_inf_bound`: deterministic `0`-influence bound for every
  conjunction of permuted `tribesN` clauses.
* `Papers.arxiv_2504_01856.al_one_inf_bad_prob_lt`: Chernoff + union-bound estimate showing
  a random `K`-tuple of permutations has small `1`-influence simultaneously for all small
  coalitions with probability `> 1 - 1 / 10000`.
-/

public section

namespace Papers.arxiv_2504_01856

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Binomial middle-slice lower bound -/

/-- For `n ≥ 2 ^ 60`, `Pr[hammingWt x ≤ n / 2 + ⌊√n / 200⌋] ≥ 1 / 2 + 1 / 1500`. -/
theorem prob_hammingWt_le_middle_slice {n : ℕ} (hn : 2 ^ 60 ≤ n) :
    (1 / 2 + 1 / 1500 : ℝ) ≤
      𝔼 x : Fin n → Bool,
        if hammingWt x ≤ n / 2 + Nat.floor (√(n : ℝ) / 200) then (1 : ℝ) else 0 := by
  set s : ℕ := Nat.floor (√(n : ℝ) / 200)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_ge : (2 : ℝ) ^ (30 : ℕ) ≤ √(n : ℝ) := by
    have h1 : ((2 : ℝ) ^ (30 : ℕ)) ^ 2 ≤ (n : ℝ) := by
      have : (2 ^ 30) ^ 2 ≤ n := by norm_num at hn ⊢; omega
      exact_mod_cast this
    calc (2 : ℝ) ^ (30 : ℕ) = √(((2 : ℝ) ^ (30 : ℕ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt h1
  have hhalf_ge : (1 / 2 : ℝ) ≤ 𝔼 x : Fin n → Bool, if hammingWt x ≤ n / 2 then (1 : ℝ) else 0 := by
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x i => !x i
        invFun := fun x i => !x i
        left_inv := fun x => funext fun i => Bool.not_not _
        right_inv := fun x => funext fun i => Bool.not_not _ }
    have hwt_flip (x : Fin n → Bool) : hammingWt (flip x) = n - hammingWt x :=
      hammingWt_not x
    have hsymm : (𝔼 x : Fin n → Bool, if hammingWt x ≤ n / 2 then (1 : ℝ) else 0) =
        𝔼 x : Fin n → Bool, if n - n / 2 ≤ hammingWt x then (1 : ℝ) else 0 := by
      refine Fintype.expect_equiv flip _ _ fun x => ?_
      have hle : hammingWt x ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
      have hiff : hammingWt x ≤ n / 2 ↔ n - n / 2 ≤ hammingWt (flip x) := by
        rw [hwt_flip]; omega
      exact if_congr hiff rfl rfl
    have hsum1 : (1 : ℝ) ≤
        (𝔼 x : Fin n → Bool, if hammingWt x ≤ n / 2 then (1 : ℝ) else 0) +
        (𝔼 x : Fin n → Bool, if n - n / 2 ≤ hammingWt x then (1 : ℝ) else 0) := by
      rw [← expect_add_distrib]
      refine (Fintype.expect_const (1 : ℝ)).symm.trans_le (expect_le_expect fun x _ => ?_)
      by_cases h1 : hammingWt x ≤ n / 2
      · rw [ite_eq_left h1]; split_ifs <;> norm_num
      · have h2 : n - n / 2 ≤ hammingWt x := by omega
        rw [ite_eq_right h1, ite_eq_left h2]; norm_num
    linarith
  have hmid_lb : 1 / (3 * √(n : ℝ)) ≤ (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n := by
    let Y : Fin n → Bool → ℝ := fun _ b => (if b = true then (1 : ℝ) else 0) - 1 / 2
    have hY0 (i : Fin n) : 𝔼 b : Bool, Y i b = 0 := by
      simp [Y, expect_eq_sum_div_card]
    have hvar : (𝔼 x : Fin n → Bool, ((hammingWt x : ℝ) - (n : ℝ) / 2) ^ 2) = (n : ℝ) / 4 := by
      have heq (x : Fin n → Bool) : (hammingWt x : ℝ) - (n : ℝ) / 2 = ∑ i : Fin n, Y i (x i) := by
        rw [hammingWt_cast_eq_sum]
        simp only [Y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      simp_rw [heq]
      rw [expect_pi_sum_sq Y hY0]
      have h1 (i : Fin n) : (𝔼 b : Bool, Y i b ^ 2) = 1 / 4 := by
        simp only [Y, expect_eq_sum_div_card, Fintype.sum_bool]
        norm_num
      have hsum : ∑ i : Fin n, 𝔼 b : Bool, Y i b ^ 2 = ∑ _i : Fin n, (1 / 4 : ℝ) :=
        sum_congr rfl fun i _ => h1 i
      rw [hsum]; simp; ring
    have hcheb : (3 / 4 : ℝ) ≤
        𝔼 x : Fin n → Bool, if |(hammingWt x : ℝ) - (n : ℝ) / 2| ≤
          √(n : ℝ) then (1 : ℝ) else 0 := by
      have hpt (x : Fin n → Bool) :
          (if √(n : ℝ) < |(hammingWt x : ℝ) - (n : ℝ) / 2| then (1 : ℝ) else 0) ≤
            ((hammingWt x : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ) := by
        by_cases hgt : √(n : ℝ) < |(hammingWt x : ℝ) - (n : ℝ) / 2|
        · rw [ite_eq_left hgt, one_le_div hn_pos]
          have hsq : (√(n : ℝ)) ^ 2 ≤ |(hammingWt x : ℝ) - (n : ℝ) / 2| ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt.le 2
          rwa [Real.sq_sqrt hn_pos.le, sq_abs] at hsq
        · rw [ite_eq_right hgt]; positivity
      have hexp := expect_le_expect fun x (_ : x ∈ univ) => hpt x
      rw [← expect_div, hvar] at hexp
      have hcomp :
          (𝔼 x : Fin n →
            Bool, if |(hammingWt x : ℝ) - (n : ℝ) / 2| ≤ √(n : ℝ) then (1 : ℝ) else 0) +
          (𝔼 x : Fin n →
            Bool, if √(n : ℝ) < |(hammingWt x : ℝ) - (n : ℝ) / 2| then (1 : ℝ) else 0) =
            1 := by
        rw [← expect_add_distrib]
        refine (expect_congr rfl fun x _ => ?_).trans (Fintype.expect_const 1)
        by_cases h : |(hammingWt x : ℝ) - (n : ℝ) / 2| ≤ √(n : ℝ)
        · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
        · rw [ite_eq_right h, ite_eq_left (not_le.mp h), zero_add]
      have hdiv : (n : ℝ) / 4 / (n : ℝ) = 1 / 4 := by field_simp [hn_pos.ne']
      linarith
    set Kset : Finset ℕ := (Finset.range (n + 1)).filter fun k => |(k : ℝ) - (n : ℝ) / 2| ≤ √(n : ℝ)
    have hK_card : (#Kset : ℝ) ≤ 2.1 * √(n : ℝ) := by
      set lo : ℕ := Nat.floor ((n : ℝ) / 2 - √(n : ℝ))
      set hi : ℕ := Nat.floor ((n : ℝ) / 2 + √(n : ℝ))
      have hsub : Kset ⊆ Finset.Icc lo hi := by
        intro k hk
        have h2 := (mem_filter.mp hk).2
        rw [abs_le] at h2
        refine mem_Icc.mpr ⟨?_, ?_⟩
        · exact Nat.floor_le_of_le (by linarith)
        · exact Nat.le_floor (by linarith)
      have hcard_le : #Kset ≤ hi + 1 - lo := by
        have := card_le_card hsub
        rwa [Nat.card_Icc] at this
      have hlo_gt : (n : ℝ) / 2 - √(n : ℝ) - 1 < (lo : ℝ) := Nat.sub_one_lt_floor _
      have hhi_le : (hi : ℝ) ≤ (n : ℝ) / 2 + √(n : ℝ) := Nat.floor_le (by positivity)
      have hlo_le : lo ≤ hi + 1 := by
        have hhi_gt : (n : ℝ) / 2 + √(n : ℝ) - 1 < (hi : ℝ) := Nat.sub_one_lt_floor _
        have hlo_le' : (lo : ℝ) ≤ (n : ℝ) / 2 - √(n : ℝ) := Nat.floor_le (by
          have : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          nlinarith only [this, hsqrt_ge])
        have : (lo : ℝ) ≤ (hi : ℝ) + 1 := by linarith only [hlo_le', hhi_gt, hsqrt_ge]
        exact_mod_cast this
      have hreal : (#Kset : ℝ) ≤ (hi : ℝ) + 1 - (lo : ℝ) := by
        have h1 : (#Kset : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hcard_le
        rwa [Nat.cast_sub hlo_le, Nat.cast_add, Nat.cast_one] at h1
      linarith
    have hupper :
        (𝔼 x : Fin n → Bool, if |(hammingWt x : ℝ) - (n : ℝ) / 2| ≤ √(n : ℝ) then (1 : ℝ) else 0) ≤
          (#Kset : ℝ) * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) := by
      rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
      have hsum_eq :
          (∑ x : Fin n →
            Bool, if |(hammingWt x : ℝ) - (n : ℝ) / 2| ≤ √(n : ℝ) then (1 : ℝ) else 0) =
            ∑ k ∈ Kset, (n.choose k : ℝ) := by
        have h1 : (∑ x : Fin n → Bool,
            if |(hammingWt x : ℝ) - (n : ℝ) / 2| ≤ √(n : ℝ) then (1 : ℝ) else 0) =
            ∑ x : Fin n → Bool, ∑ k ∈ Kset, if hammingWt x = k then (1 : ℝ) else 0 := by
          refine sum_congr rfl fun x _ => ?_
          have hwt_lt : hammingWt x < n + 1 :=
            Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))
          by_cases hx : |(hammingWt x : ℝ) - (n : ℝ) / 2| ≤ √(n : ℝ)
          · rw [ite_eq_left hx, sum_eq_single (hammingWt x)]
            · simp
            · intro k _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd (mem_filter.mpr ⟨mem_range.mpr hwt_lt, hx⟩) hnot
          · rw [ite_eq_right hx]
            symm
            exact sum_eq_zero fun k hk => by
              have hne : hammingWt x ≠ k := fun h => hx (h ▸ (mem_filter.mp hk).2)
              simp [hne]
        rw [h1, sum_comm]
        refine sum_congr rfl fun k _ => ?_
        have : (∑ x : Fin n → Bool, if hammingWt x = k then (1 : ℝ) else 0) =
            (#{x : Fin n → Bool | hammingWt x = k} : ℝ) := by simp
        rw [this, card_hammingWt_eq]
      rw [hsum_eq, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc ∑ k ∈ Kset, (n.choose k : ℝ)
          ≤ ∑ _k ∈ Kset, (n.choose (n / 2) : ℝ) :=
            sum_le_sum fun k _ => by exact_mod_cast choose_le_choose_half n k
        _ = (#Kset : ℝ) * (n.choose (n / 2) : ℝ) := by simp
    have hmid_nn : 0 ≤ (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n := by positivity
    have h1 : (3 / 4 : ℝ) ≤ (2.1 * √(n : ℝ)) * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) :=
      hcheb.trans (hupper.trans (mul_le_mul_of_nonneg_right hK_card hmid_nn))
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hratio (r : ℕ) (hr : r ≤ s) :
      (1 / 2 : ℝ) * (n.choose (n / 2) : ℝ) ≤ (n.choose (n / 2 + r) : ℝ) := by
    have hs_le : (s : ℝ) ≤ √(n : ℝ) / 200 := Nat.floor_le (by positivity)
    set δ : ℝ := (4 * (s : ℝ) + 2) / (n : ℝ)
    have hδ0 : 0 ≤ δ := by positivity
    have hδ_small : (s : ℝ) * δ ≤ 1 / 2 := by
      dsimp [δ]
      rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have hsq : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      nlinarith only [hsq, hs_le, hsqrt_ge]
    have hδ_le1 : δ ≤ 1 := by
      have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by
        have hfl := Nat.sub_one_lt_floor (√(n : ℝ) / 200)
        linarith only [hfl, hsqrt_ge]
      nlinarith only [hs_ge1, hδ_small, hδ0]
    have hpow : ∀ j, j ≤ s → (1 - δ) ^ j * (n.choose (n / 2) : ℝ) ≤ (n.choose (n / 2 + j) : ℝ) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        set m := n / 2 + j
        have hrec : (n.choose (m + 1) : ℝ) * ((m : ℝ) + 1) =
            (n.choose m : ℝ) * ((n : ℝ) - (m : ℝ)) := by
          have hmn : m ≤ n := by
            have : (s : ℝ) ≤ (n : ℝ) / 4 := by
              have hsq : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              nlinarith only [hsq, hs_le, hsqrt_ge]
            have : s ≤ n / 4 := by
              have h2 : 4 * s ≤ n := by
                have : (4 * s : ℝ) ≤ (n : ℝ) := by linarith
                exact_mod_cast this
              omega
            omega
          have hcast : ((n.choose (m + 1) * (m + 1) : ℕ) : ℝ) =
            ((n.choose m * (n - m) : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_succ_right_eq n m
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hmn] at hcast
          exact hcast
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hstep : (1 - δ) * (n.choose m : ℝ) ≤ (n.choose (m + 1) : ℝ) := by
          rw [← mul_le_mul_iff_left₀ hm_pos, mul_comm _ ((m : ℝ) + 1), hrec]
          have hcoeff : (1 - δ) * ((m : ℝ) + 1) ≤ (n : ℝ) - (m : ℝ) := by
            have hm_ge : (n : ℝ) / 2 - 1 ≤ (m : ℝ) := by
              have h1 : n ≤ 2 * (n / 2) + 1 := by omega
              have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
              have h3 : ((n / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_right (n / 2) j
              linarith only [h2, h3]
            have hm_le : (m : ℝ) ≤ (n : ℝ) / 2 + (s : ℝ) := by
              have h1 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
                have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
                have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
                linarith
              have h2 : (j : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : j ≤ s)
              dsimp [m]; push_cast; linarith only [h1, h2]
            have hδm : 2 * (m : ℝ) + 1 - (n : ℝ) ≤ δ * ((m : ℝ) + 1) := by
              dsimp [δ]
              rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
              have hsq : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              nlinarith only [hm_ge, hm_le, hs_le, hsqrt_ge, hsq]
            linarith only [hδm]
          have hnn : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
          nlinarith only [hcoeff, hnn]
        calc (1 - δ) ^ (j + 1) * (n.choose (n / 2) : ℝ)
            = (1 - δ) * ((1 - δ) ^ j * (n.choose (n / 2) : ℝ)) := by rw [pow_succ]; ring
          _ ≤ (1 - δ) * (n.choose m : ℝ) :=
            mul_le_mul_of_nonneg_left hprev (by linarith only [hδ_le1])
          _ ≤ (n.choose (m + 1) : ℝ) := hstep
    have hbern : 1 - (r : ℝ) * δ ≤ (1 - δ) ^ r := by
      have h := one_add_mul_le_pow (a := -δ) (by linarith only [hδ_le1]) r
      simpa [sub_eq_add_neg, mul_neg] using h
    have hr_le : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hr
    have h12 : (1 / 2 : ℝ) ≤ (1 - δ) ^ r := by nlinarith only [hbern, hr_le, hδ_small, hδ0]
    calc (1 / 2 : ℝ) * (n.choose (n / 2) : ℝ)
        ≤ (1 - δ) ^ r * (n.choose (n / 2) : ℝ) := mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg _)
      _ ≤ (n.choose (n / 2 + r) : ℝ) := hpow r hr
  have hsplit_exp :
      (𝔼 x : Fin n → Bool, if hammingWt x ≤ n / 2 + s then (1 : ℝ) else 0) =
        (𝔼 x : Fin n → Bool, if hammingWt x ≤ n / 2 then (1 : ℝ) else 0) +
        ∑ r ∈ Icc 1 s, (n.choose (n / 2 + r) : ℝ) / (2 : ℝ) ^ n := by
    have hpt (x : Fin n → Bool) :
        (if hammingWt x ≤ n / 2 + s then (1 : ℝ) else 0) =
          (if hammingWt x ≤ n / 2 then (1 : ℝ) else 0) +
          ∑ r ∈ Icc 1 s, if hammingWt x = n / 2 + r then (1 : ℝ) else 0 := by
      by_cases h1 : hammingWt x ≤ n / 2
      · have h2 : hammingWt x ≤ n / 2 + s := by omega
        rw [ite_eq_left h2, ite_eq_left h1]
        have h0 : ∑ r ∈ Icc 1 s, (if hammingWt x = n / 2 + r then (1 : ℝ) else 0) = 0 :=
          sum_eq_zero fun r hr => by have := (mem_Icc.mp hr).1; rw [ite_eq_right (by omega)]
        rw [h0, add_zero]
      · by_cases h2 : hammingWt x ≤ n / 2 + s
        · rw [ite_eq_left h2, ite_eq_right h1, zero_add]
          symm
          rw [sum_eq_single (hammingWt x - n / 2)]
          · rw [ite_eq_left (by omega)]
          · intro r _ hne; rw [ite_eq_right (by omega)]
          · intro hnot; exact absurd (mem_Icc.mpr ⟨by omega, by omega⟩) hnot
        · rw [ite_eq_right h2, ite_eq_right h1, zero_add]
          symm
          exact sum_eq_zero fun r hr => by have := (mem_Icc.mp hr).2; rw [ite_eq_right (by omega)]
    simp_rw [hpt, expect_add_distrib, expect_sum_comm]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    have : (∑ x : Fin n → Bool, if hammingWt x = n / 2 + r then (1 : ℝ) else 0) =
        (#{x : Fin n → Bool | hammingWt x = n / 2 + r} : ℝ) := by simp
    rw [this, card_hammingWt_eq]
  have hslice_ge : (1 / 1500 : ℝ) ≤ ∑ r ∈ Icc 1 s, (n.choose (n / 2 + r) : ℝ) / (2 : ℝ) ^ n := by
    have hterm (r : ℕ) (hr : r ∈ Icc 1 s) :
        1 / (6 * √(n : ℝ)) ≤ (n.choose (n / 2 + r) : ℝ) / (2 : ℝ) ^ n := by
      calc 1 / (6 * √(n : ℝ)) = (1 / 2) * (1 / (3 * √(n : ℝ))) := by ring
        _ ≤ (1 / 2) * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hmid_lb (by norm_num)
        _ = ((1 / 2) * (n.choose (n / 2) : ℝ)) / (2 : ℝ) ^ n := by ring
        _ ≤ (n.choose (n / 2 + r) : ℝ) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right (hratio r (mem_Icc.mp hr).2) (by positivity)
    calc (1 / 1500 : ℝ) ≤ (s : ℝ) * (1 / (6 * √(n : ℝ))) := by
          have hs_lo : √(n : ℝ) / 250 ≤ (s : ℝ) := by
            have hfl := Nat.sub_one_lt_floor (√(n : ℝ) / 200)
            linarith only [hfl, hsqrt_ge]
          have : (s : ℝ) * (1 / (6 * √(n : ℝ))) = (s : ℝ) / (6 * √(n : ℝ)) := by ring
          rw [this, le_div_iff₀ (by positivity)]
          linarith only [hs_lo]
      _ = ∑ _r ∈ Icc 1 s, 1 / (6 * √(n : ℝ)) := by simp [Nat.card_Icc]
      _ ≤ ∑ r ∈ Icc 1 s, (n.choose (n / 2 + r) : ℝ) / (2 : ℝ) ^ n := sum_le_sum hterm
  linarith only [hhalf_ge, hsplit_exp, hslice_ge]

/-! ### Permuted-`Tribes` conjunctions and coalitional influence bounds -/

/-- A single coordinate-permuted `tribesN` clause. -/
def alClause (n w T : ℕ) (hTw : T * w ≤ n) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) : Bool :=
  tribesN n w T hTw (x ∘ π)

/-- Evaluating a permuted clause `alClause` composes the input with the permutation `π`. -/
theorem alClause_eq_tribesN_comp (n w T : ℕ) (hTw : T * w ≤ n) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) : alClause n w T hTw π x = tribesN n w T hTw (x ∘ π) := by rfl

/-- Conjunction of the first `k` permuted `tribesN` clauses in a `K`-tuple `Ps`. -/
def alConjTribes (n w T : ℕ) (hTw : T * w ≤ n) (K : ℕ)
    (Ps : Fin K → Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∀ r : Fin K, r.1 < k → alClause n w T hTw (Ps r) x = true)

/-- A conjunction of `k` permuted clauses evaluates to `true` iff each of the first `k` clauses
evaluates to `true`. -/
theorem alConjTribes_eq_true_iff (n w T : ℕ) (hTw : T * w ≤ n) (K : ℕ)
    (Ps : Fin K → Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n → Bool) :
    alConjTribes n w T hTw K Ps k x = true ↔
      ∀ r : Fin K, r.1 < k → alClause n w T hTw (Ps r) x = true := by
  simp [alConjTribes]

theorem alClause_monotone (n w T : ℕ) (hTw : T * w ≤ n) (π : Equiv.Perm (Fin n)) :
    Monotone (alClause n w T hTw π) := fun _ _ hxy =>
  monotone_tribesN n w T hTw (fun i => hxy (π i))

theorem alConjTribes_monotone (n w T : ℕ) (hTw : T * w ≤ n) (K : ℕ)
    (Ps : Fin K → Equiv.Perm (Fin n)) (k : ℕ) :
    Monotone (alConjTribes n w T hTw K Ps k) := by
  intro x y hxy
  cases hx : alConjTribes n w T hTw K Ps k x
  · exact Bool.false_le _
  · simp only [alConjTribes, decide_eq_true_eq] at hx ⊢
    exact (decide_eq_true fun r hr =>
      le_antisymm (Bool.le_true _) (hx r hr ▸ alClause_monotone n w T hTw (Ps r) hxy)).ge

theorem alClause_false_expect (n w T : ℕ) (hTw : T * w ≤ n) (π : Equiv.Perm (Fin n)) :
    (𝔼 x : Fin n → Bool, if alClause n w T hTw π x = false then (1 : ℝ) else 0) =
      (1 - (2⁻¹ : ℝ) ^ w) ^ T := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := π.arrowCongr (Equiv.refl Bool)
  refine (Fintype.expect_equiv e.symm _
    (fun y => if tribesN n w T hTw y = false then (1 : ℝ) else 0)
    fun _ => rfl).trans (expect_tribesN_false n w T hTw)

/-- Deterministic `0`-influence bound for every conjunction of `k` permuted `tribesN` clauses. -/
theorem al_zero_inf_bound {n w T K : ℕ} (hn : 1 ≤ n) (hTw : T * w ≤ n)
    (hK : (K : ℝ) = 20000 * (n : ℝ) ^ 2) {L : ℝ} (hLpos : 0 < L)
    (hpt_hi : (2⁻¹ : ℝ) ^ w < 12 * L ^ 2 / (n : ℝ))
    (hpt_le_half : (2⁻¹ : ℝ) ^ w ≤ 1 / 2)
    (hq_hi : (1 - (2⁻¹ : ℝ) ^ w) ^ T ≤ 1 / (n : ℝ) ^ 2)
    (hq_pos : 0 < (1 - (2⁻¹ : ℝ) ^ w) ^ T)
    (Ps : Fin K → Equiv.Perm (Fin n)) (k : ℕ) (Q : Finset (Fin n))
    (hQb : (#Q : ℝ) ≤ (n : ℝ) / (1000 * L ^ 2)) :
    coalitionInfluenceToward false Q (alConjTribes n w T hTw K Ps k) ≤
      480000 * (#Q : ℝ) * L ^ 2 / (n : ℝ) := by
  set pt : ℝ := (2⁻¹ : ℝ) ^ w
  set q : ℝ := (1 - pt) ^ T
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpt_pos : 0 < pt := by positivity
  rw [coalitionInfluenceToward_eq_of_monotone (alConjTribes_monotone n w T hTw K Ps k) false Q]
  have hdiff_le :
      (𝔼 x : Fin n → Bool, if alConjTribes n w T hTw K Ps k (Q.piecewise (fun _ => false) x) = false
        then (1 : ℝ) else 0) -
      (𝔼 x : Fin n → Bool, if alConjTribes n w T hTw K Ps k x = false then (1 : ℝ) else 0) ≤
      ∑ r : Fin K,
        ((𝔼 x : Fin n → Bool, if alClause n w T hTw (Ps r) (Q.piecewise (fun _ => false) x) = false
          then (1 : ℝ) else 0) -
         (𝔼 x : Fin n → Bool, if alClause n w T hTw (Ps r) x = false then (1 : ℝ) else 0)) := by
    simp_rw [← expect_sub_distrib]
    rw [← expect_sum_comm]
    refine expect_le_expect fun x _ => ?_
    have hle_x : Q.piecewise (fun _ => false) x ≤ x := fun i => by
      by_cases hi : i ∈ Q <;> simp [hi]
    by_cases h1 : alConjTribes n w T hTw K Ps k x = false
    · have h2 : alConjTribes n w T hTw K Ps k (Q.piecewise (fun _ => false) x) = false :=
        le_bot_iff.mp ((alConjTribes_monotone n w T hTw K Ps k hle_x).trans_eq h1)
      rw [ite_eq_left h2, ite_eq_left h1, sub_self]
      exact sum_nonneg fun r _ => by
        by_cases hr : alClause n w T hTw (Ps r) x = false
        · have hr2 : alClause n w T hTw (Ps r) (Q.piecewise (fun _ => false) x) = false :=
            le_bot_iff.mp ((alClause_monotone n w T hTw (Ps r) hle_x).trans_eq hr)
          rw [ite_eq_left hr2, ite_eq_left hr, sub_self]
        · rw [ite_eq_right hr, sub_zero]; split_ifs <;> norm_num
    · by_cases h2 : alConjTribes n w T hTw K Ps k (Q.piecewise (fun _ => false) x) = false
      · rw [ite_eq_left h2, ite_eq_right h1, sub_zero]
        have hx_true : ∀ r : Fin K, r.1 < k → alClause n w T hTw (Ps r) x = true := by
          have h1' : alConjTribes n w T hTw K Ps k x = true := Bool.eq_true_of_not_eq_false h1
          simpa [alConjTribes] using h1'
        simp only [alConjTribes, decide_eq_false_iff_not, not_forall] at h2
        obtain ⟨r₀, hr₀k, hr₀f⟩ := h2
        have hr₀_eq_f : alClause n w T hTw (Ps r₀) (Q.piecewise (fun _ => false) x) = false :=
          Bool.eq_false_iff.mpr hr₀f
        have hr₀_eq_t : alClause n w T hTw (Ps r₀) x = true := hx_true r₀ hr₀k
        refine (single_le_sum (f := fun r : Fin K =>
          (if alClause n w T hTw (Ps r) (Q.piecewise (fun _ => false) x) =
            false then (1 : ℝ) else 0) -
          (if alClause n w T hTw (Ps r) x = false then (1 : ℝ) else 0)) (fun r _ => ?_)
          (mem_univ r₀)).trans' (by simp [hr₀_eq_f, hr₀_eq_t])
        by_cases hr : alClause n w T hTw (Ps r) x = false
        · have hr2 : alClause n w T hTw (Ps r) (Q.piecewise (fun _ => false) x) = false :=
            le_bot_iff.mp ((alClause_monotone n w T hTw (Ps r) hle_x).trans_eq hr)
          rw [ite_eq_left hr2, ite_eq_left hr, sub_self]
        · rw [ite_eq_right hr, sub_zero]; split_ifs <;> norm_num
      · rw [ite_eq_right h2, ite_eq_right h1, sub_self]
        exact sum_nonneg fun r _ => by
          by_cases hr : alClause n w T hTw (Ps r) x = false
          · have hr2 : alClause n w T hTw (Ps r) (Q.piecewise (fun _ => false) x) = false :=
              le_bot_iff.mp ((alClause_monotone n w T hTw (Ps r) hle_x).trans_eq hr)
            rw [ite_eq_left hr2, ite_eq_left hr, sub_self]
          · rw [ite_eq_right hr, sub_zero]; split_ifs <;> norm_num
  have hsingle (π : Equiv.Perm (Fin n)) :
      (𝔼 x : Fin n → Bool, if alClause n w T hTw π (Q.piecewise (fun _ => false) x) = false
        then (1 : ℝ) else 0) -
      (𝔼 x : Fin n → Bool, if alClause n w T hTw π x = false then (1 : ℝ) else 0) ≤
        2 * q * (#Q : ℝ) * pt := by
    rw [alClause_false_expect]
    let Q' : Finset (Fin n) := Q.map π.symm.toEmbedding
    have hQ'_card : #Q' = #Q := card_map _
    have hpw (x : Fin n → Bool) :
        (Q.piecewise (fun _ => false) x) ∘ π = Q'.piecewise (fun _ => false) (x ∘ π) := by
      funext i
      by_cases h : π i ∈ Q
      · have h' : i ∈ Q' := mem_map.mpr ⟨π i, h, by simp⟩
        simp [Function.comp_apply, piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h']
      · have h' : i ∉ Q' := fun hm => by
          obtain ⟨z, hz, heq⟩ := mem_map.mp hm
          have : π i = z := by simpa using congrArg π heq.symm
          exact h (this ▸ hz)
        simp [Function.comp_apply, piecewise_eq_of_notMem _ _ _ h,
          piecewise_eq_of_notMem _ _ _ h']
    let e : (Fin n → Bool) ≃ (Fin n → Bool) := π.arrowCongr (Equiv.refl Bool)
    have h1 : (𝔼 x : Fin n → Bool, if alClause n w T hTw π (Q.piecewise (fun _ => false) x) = false
        then (1 : ℝ) else 0) =
        (1 - pt) ^ #{j : Fin T | Disjoint (tribeSet n w T hTw j) Q'} :=
      (Fintype.expect_equiv e.symm _
        (fun y => if tribesN n w T hTw (Q'.piecewise (fun _ => false) y) = false
          then (1 : ℝ) else 0)
        (fun x => by simp only [alClause, hpw]; rfl)).trans
        (expect_tribesN_piecewise_false_false n w T hTw Q')
    rw [h1]
    set d := #{j : Fin T | Disjoint (tribeSet n w T hTw j) Q'}
    set S : Finset (Fin T) := univ.filter fun j => ¬Disjoint (tribeSet n w T hTw j) Q'
    set m := #S
    have hdm : d + m = T := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin T)))
        (fun j => Disjoint (tribeSet n w T hTw j) Q')
      rwa [card_univ, Fintype.card_fin] at this
    have hm_le : m ≤ #Q := by
      rw [← hQ'_card]
      have hhit (j : Fin T) (hj : j ∈ S) : ∃ x ∈ Q', x ∈ tribeSet n w T hTw j := by
        obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hj).2
        exact ⟨x, hx2, hx1⟩
      choose pick hpickQ hpickT using hhit
      let g : Fin T → Fin n := fun j => if h : j ∈ S then pick j h else ⟨0, hn⟩
      have hinj : Set.InjOn g S := by
        intro j₁ hj₁ j₂ hj₂ heq
        have hj₁' : j₁ ∈ S := hj₁
        have hj₂' : j₂ ∈ S := hj₂
        simp only [g, hj₁', hj₂', ↓reduceDIte] at heq
        by_contra hne
        exact disjoint_left.mp (disjoint_tribeSet n w T hTw hne) (hpickT j₁ hj₁')
          (heq ▸ hpickT j₂ hj₂')
      have hsub : S.image g ⊆ Q' := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        simp only [g, hj, ↓reduceDIte]
        exact hpickQ j hj
      calc m = #(S.image g) := (card_image_of_injOn hinj).symm
        _ ≤ #Q' := card_le_card hsub
    have hQpt : (#Q : ℝ) * pt ≤ 1 / 4 := by
      calc (#Q : ℝ) * pt ≤ ((n : ℝ) / (1000 * L ^ 2)) * (12 * L ^ 2 / (n : ℝ)) :=
            mul_le_mul hQb hpt_hi.le hpt_pos.le (by positivity)
        _ = 12 / 1000 := by field_simp [hn_pos.ne', hLpos.ne']
        _ ≤ 1 / 4 := by norm_num
    have hbern : 1 - (m : ℝ) * pt ≤ (1 - pt) ^ m := by
      have h := one_add_mul_le_pow (a := -pt) (by linarith only [hpt_le_half]) m
      simpa [sub_eq_add_neg, mul_neg] using h
    have hmpt : (m : ℝ) * pt ≤ 1 / 4 := by
      have : (m : ℝ) ≤ (#Q : ℝ) := by exact_mod_cast hm_le
      nlinarith only [this, hQpt, hpt_pos]
    have hpow_m_pos : (3 / 4 : ℝ) ≤ (1 - pt) ^ m := by linarith only [hbern, hmpt]
    have hq_split : q = (1 - pt) ^ d * (1 - pt) ^ m := by
      dsimp [q]; rw [← pow_add, hdm]
    have hdiv : (1 - pt) ^ d = q / (1 - pt) ^ m := by
      rw [hq_split, mul_div_cancel_right₀ _ (by linarith only [hpow_m_pos])]
    rw [hdiv]
    have hgoal : q / (1 - pt) ^ m - q = q * (1 - (1 - pt) ^ m) / (1 - pt) ^ m := by
      field_simp [(by linarith only [hpow_m_pos] : (1 - pt) ^ m ≠ 0)]
    rw [hgoal, div_le_iff₀ (by linarith only [hpow_m_pos] : 0 < (1 - pt) ^ m)]
    have h1' : 1 - (1 - pt) ^ m ≤ (#Q : ℝ) * pt := by
      have : (m : ℝ) ≤ (#Q : ℝ) := by exact_mod_cast hm_le
      nlinarith only [hbern, this, hpt_pos]
    have hq_mul := mul_le_mul_of_nonneg_left h1' hq_pos.le
    have hqQ : 0 ≤ q * ((#Q : ℝ) * pt) :=
      mul_nonneg hq_pos.le (mul_nonneg (Nat.cast_nonneg _) hpt_pos.le)
    nlinarith only [hq_mul, hpow_m_pos, hqQ]
  calc (𝔼 x : Fin n → Bool,
          if alConjTribes n w T hTw K Ps k (Q.piecewise (fun _ => false) x) = false
          then (1 : ℝ) else 0) -
        (𝔼 x : Fin n → Bool,
          if alConjTribes n w T hTw K Ps k x = false then (1 : ℝ) else 0)
      ≤ ∑ _r : Fin K, (2 * q * (#Q : ℝ) * pt) :=
        hdiff_le.trans (sum_le_sum fun r _ => hsingle (Ps r))
    _ = (K : ℝ) * (2 * q * (#Q : ℝ) * pt) := by simp
    _ ≤ (20000 * (n : ℝ) ^ 2) * (2 * (1 / (n : ℝ) ^ 2) * (#Q : ℝ) * (12 * L ^ 2 / (n : ℝ))) := by
        rw [hK]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha : 2 * q * (#Q : ℝ) ≤ 2 * (1 / (n : ℝ) ^ 2) * (#Q : ℝ) := by
          have := mul_le_mul_of_nonneg_left hq_hi (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
        exact mul_le_mul ha hpt_hi.le hpt_pos.le (by positivity)
    _ = 480000 * (#Q : ℝ) * L ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring

/-- Normalized `1`-influence score of a single permuted `tribesN` clause on coalition `Q`. -/
noncomputable def alScore1 (n w T : ℕ) (hTw : T * w ≤ n)
    (Q : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : ℝ :=
  ((𝔼 x : Fin n → Bool, if alClause n w T hTw π x = false then (1 : ℝ) else 0) -
   (𝔼 x : Fin n → Bool, if alClause n w T hTw π (Q.piecewise (fun _ => true) x) = false
     then (1 : ℝ) else 0)) / (1 - (2⁻¹ : ℝ) ^ w) ^ T

/-- Unscaling `alScore1` by `(1 - 2⁻ʷ) ^ T` recovers the clause's `1`-influence difference. -/
theorem mul_alScore1 {n w T : ℕ} (hTw : T * w ≤ n)
    (hq_pos : 0 < (1 - (2⁻¹ : ℝ) ^ w) ^ T)
    (Q : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    (1 - (2⁻¹ : ℝ) ^ w) ^ T * alScore1 n w T hTw Q π =
      (𝔼 x : Fin n → Bool, if alClause n w T hTw π x = false then (1 : ℝ) else 0) -
      (𝔼 x : Fin n → Bool, if alClause n w T hTw π (Q.piecewise (fun _ => true) x) = false
        then (1 : ℝ) else 0) := by
  dsimp [alScore1]
  exact mul_div_cancel₀ _ hq_pos.ne'

theorem alScore1_mem_Icc {n w T : ℕ} (hTw : T * w ≤ n)
    (hq_pos : 0 < (1 - (2⁻¹ : ℝ) ^ w) ^ T)
    (Q : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    alScore1 n w T hTw Q π ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [alScore1]
  rw [alClause_false_expect]
  have hnonneg : 0 ≤ 𝔼 x : Fin n → Bool,
      if alClause n w T hTw π (Q.piecewise (fun _ => true) x) = false then (1 : ℝ) else 0 :=
    expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hle : (𝔼 x : Fin n → Bool,
      if alClause n w T hTw π (Q.piecewise (fun _ => true) x) = false then (1 : ℝ) else 0) ≤
      (1 - (2⁻¹ : ℝ) ^ w) ^ T := by
    rw [← alClause_false_expect n w T hTw π]
    refine expect_le_expect fun x _ => ?_
    have hle_x : x ≤ Q.piecewise (fun _ => true) x := fun i => by
      by_cases hi : i ∈ Q <;> simp [hi]
    by_cases h1 : alClause n w T hTw π (Q.piecewise (fun _ => true) x) = false
    · have h2 : alClause n w T hTw π x = false :=
        le_bot_iff.mp ((alClause_monotone n w T hTw π hle_x).trans_eq h1)
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num
  exact ⟨div_nonneg (by linarith only [hle]) hq_pos.le,
    (div_le_one hq_pos).mpr (by linarith only [hnonneg])⟩

/-- Mean `1`-influence score over a uniformly random permutation `π` is at most `4 * #Q * 2⁻ʷ`. -/
theorem al_score1_mean_le {n w T : ℕ} (hn : 1 ≤ n) (hT_pos : 1 ≤ T) (hTw : T * w ≤ n)
    {L : ℝ} (hL_ge40 : 40 ≤ L) (hw_lt : (w : ℝ) < 1.5 * L)
    (hpt_le_half : (2⁻¹ : ℝ) ^ w ≤ 1 / 2)
    (hq_pos : 0 < (1 - (2⁻¹ : ℝ) ^ w) ^ T)
    (Q : Finset (Fin n)) (hQb : (#Q : ℝ) ≤ (n : ℝ) / (1000 * L ^ 2)) :
    (𝔼 π : Equiv.Perm (Fin n), alScore1 n w T hTw Q π) ≤ 4 * (#Q : ℝ) * (2⁻¹ : ℝ) ^ w := by
  set pt : ℝ := (2⁻¹ : ℝ) ^ w
  set q : ℝ := (1 - pt) ^ T
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpt_pos : 0 < pt := by positivity
  have hpt_le (π : Equiv.Perm (Fin n)) :
      alScore1 n w T hTw Q π ≤ 2 * pt * ∑ j : Fin T,
        ((2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q.map π.symm.toEmbedding) - 1) := by
    dsimp [alScore1]
    rw [alClause_false_expect]
    let Q' : Finset (Fin n) := Q.map π.symm.toEmbedding
    have hpw (x : Fin n → Bool) :
        (Q.piecewise (fun _ => true) x) ∘ π = Q'.piecewise (fun _ => true) (x ∘ π) := by
      funext i
      by_cases h : π i ∈ Q
      · have h' : i ∈ Q' := mem_map.mpr ⟨π i, h, by simp⟩
        simp [Function.comp_apply, piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h']
      · have h' : i ∉ Q' := fun hm => by
          obtain ⟨z, hz, heq⟩ := mem_map.mp hm
          have : π i = z := by simpa using congrArg π heq.symm
          exact h (this ▸ hz)
        simp [Function.comp_apply, piecewise_eq_of_notMem _ _ _ h,
          piecewise_eq_of_notMem _ _ _ h']
    let e : (Fin n → Bool) ≃ (Fin n → Bool) := π.arrowCongr (Equiv.refl Bool)
    have h1 : (𝔼 x : Fin n → Bool, if alClause n w T hTw π (Q.piecewise (fun _ => true) x) = false
        then (1 : ℝ) else 0) =
        ∏ j : Fin T, (1 - (2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q') * pt) :=
      (Fintype.expect_equiv e.symm _
        (fun y => if tribesN n w T hTw (Q'.piecewise (fun _ => true) y) = false
          then (1 : ℝ) else 0)
        (fun x => by simp only [alClause, hpw]; rfl)).trans
        (expect_tribesN_piecewise_true_false n w T hTw Q')
    rw [h1]
    have hq_prod : q = ∏ _j : Fin T, (1 - pt) := by simp [q]
    change (q - _) / q ≤ _
    rw [div_le_iff₀ hq_pos]
    conv_lhs => rw [hq_prod]
    have htele := prod_sub_prod_le_sum (univ : Finset (Fin T))
      (fun _ => 1 - pt) (fun j => 1 - (2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q') * pt)
      (fun j _ => by
        have hle : #(tribeSet n w T hTw j ∩ Q') ≤ w :=
          (card_le_card inter_subset_left).trans_eq (card_tribeSet n w T hTw j)
        have h2le : (2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q') * pt ≤ 1 := by
          dsimp [pt]
          rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
          exact_mod_cast (Nat.pow_le_pow_right two_pos hle)
        linarith only [h2le])
      (fun j _ => by
        have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q') := one_le_pow₀ (by norm_num)
        nlinarith only [h1le, hpt_pos])
    refine htele.trans ?_
    have herase (j : Fin T) : ∏ _i ∈ univ.erase j, (1 - pt) ≤ 2 * q := by
      rw [prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
      have hq_eq : q = (1 - pt) * (1 - pt) ^ (T - 1) := by
        dsimp [q]; rw [← pow_succ', Nat.sub_add_cancel hT_pos]
      nlinarith only [hq_eq, hpt_le_half,
        show (0 : ℝ) ≤ (1 - pt) ^ (T - 1) by exact pow_nonneg (by linarith only [hpt_le_half]) _]
    calc ∑ j : Fin T,
          ((1 - pt) - (1 - (2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q') * pt)) *
            ∏ _i ∈ univ.erase j, (1 - pt)
        ≤ ∑ j : Fin T,
          (((2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q') - 1) * pt) * (2 * q) := by
          refine sum_le_sum fun j _ => ?_
          have heq : (1 - pt) - (1 - (2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q') * pt) =
              ((2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q') - 1) * pt := by ring
          rw [heq]
          have hnn : 0 ≤ ((2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q') - 1) * pt :=
            mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hpt_pos.le
          exact mul_le_mul_of_nonneg_left (herase j) hnn
      _ = 2 * pt * (∑ j : Fin T, ((2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q') - 1)) * q := by
          rw [← sum_mul, ← sum_mul]; ring
  have hexp := expect_le_expect fun π (_ : π ∈ univ) => hpt_le π
  rw [← mul_expect, expect_sum_comm] at hexp
  have htribe_exp (j : Fin T) :
      (𝔼 π : Equiv.Perm (Fin n),
        ((2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q.map π.symm.toEmbedding) - 1)) ≤
        2 * (w : ℝ) * (#Q : ℝ) / (n : ℝ) := by
    set Sj := tribeSet n w T hTw j
    have hpow_eq (π : Equiv.Perm (Fin n)) :
        (2 : ℝ) ^ #(Sj ∩ Q.map π.symm.toEmbedding) - 1 =
          ∑ A ∈ Sj.powerset.erase ∅, if ∀ x ∈ A, π x ∈ Q then (1 : ℝ) else 0 := by
      have hsub_eq : (Sj ∩ Q.map π.symm.toEmbedding).powerset =
          Sj.powerset.filter fun A => ∀ x ∈ A, π x ∈ Q := by
        ext A
        simp only [mem_powerset, mem_filter, subset_iff, mem_inter, mem_map]
        constructor
        · intro h
          refine ⟨fun x hx => (h hx).1, fun x hx => ?_⟩
          obtain ⟨z, hz, heq⟩ := (h hx).2
          have : π x = z := by simpa using congrArg π heq.symm
          exact this ▸ hz
        · rintro ⟨h1, h2⟩ x hx
          exact ⟨h1 hx, ⟨π x, h2 x hx, by simp⟩⟩
      have hcard2 : (2 : ℝ) ^ #(Sj ∩ Q.map π.symm.toEmbedding) =
          ∑ A ∈ Sj.powerset, if ∀ x ∈ A, π x ∈ Q then (1 : ℝ) else 0 := by
        rw [← sum_filter, ← hsub_eq, sum_const, card_powerset, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [hcard2]
      have hadd := add_sum_erase Sj.powerset (fun A => if ∀ x ∈ A, π x ∈ Q then (1 : ℝ) else 0)
        (empty_mem_powerset Sj)
      simp only [notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte] at hadd
      linarith
    simp_rw [hpow_eq, expect_sum_comm]
    have hsum_le :
        (∑ A ∈ Sj.powerset.erase ∅,
          𝔼 π : Equiv.Perm (Fin n), if ∀ x ∈ A, π x ∈ Q then (1 : ℝ) else 0) ≤
          (1 + (#Q : ℝ) / (n : ℝ)) ^ w - 1 := by
      have h1 := sum_le_sum fun A (_ : A ∈ Sj.powerset.erase ∅) =>
        prob_perm_mapsTo_le hn Q A
      have hbinom : ∑ A ∈ Sj.powerset, ((#Q : ℝ) / (n : ℝ)) ^ #A =
          (1 + (#Q : ℝ) / (n : ℝ)) ^ w := by
        have := Finset.prod_one_add (s := Sj) (f := fun _ => (#Q : ℝ) / (n : ℝ))
        have hSj : #Sj = w := card_tribeSet n w T hTw j
        simp only [prod_const, hSj] at this
        exact this.symm
      have hadd := add_sum_erase Sj.powerset (fun A => ((#Q : ℝ) / (n : ℝ)) ^ #A)
        (empty_mem_powerset Sj)
      simp only [card_empty, pow_zero] at hadd
      linarith
    have hwb_le : (w : ℝ) * ((#Q : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
      calc (w : ℝ) * ((#Q : ℝ) / (n : ℝ))
          ≤ (1.5 * L) * (((n : ℝ) / (1000 * L ^ 2)) / (n : ℝ)) :=
            mul_le_mul hw_lt.le (div_le_div_of_nonneg_right hQb hn_pos.le)
              (by positivity) (by positivity)
        _ = 1.5 / (1000 * L) := by
            field_simp [hn_pos.ne', (by linarith only [hL_ge40] : L ≠ 0)]
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ (by linarith only [hL_ge40] : (0 : ℝ) < 1000 * L)]
            linarith only [hL_ge40]
    calc (∑ A ∈ Sj.powerset.erase ∅,
          𝔼 π : Equiv.Perm (Fin n), if ∀ x ∈ A, π x ∈ Q then (1 : ℝ) else 0)
        ≤ (1 + (#Q : ℝ) / (n : ℝ)) ^ w - 1 := hsum_le
      _ ≤ Real.exp ((#Q : ℝ) / (n : ℝ)) ^ w - 1 := by
          have h := Real.add_one_le_exp ((#Q : ℝ) / (n : ℝ))
          linarith [pow_le_pow_left₀ (by positivity) (by linarith : 1 + (#Q : ℝ) / (n : ℝ) ≤
            Real.exp ((#Q : ℝ) / (n : ℝ))) w]
      _ = Real.exp ((w : ℝ) * ((#Q : ℝ) / (n : ℝ))) - 1 := by rw [← Real.exp_nat_mul]
      _ ≤ 2 * ((w : ℝ) * ((#Q : ℝ) / (n : ℝ))) :=
          exp_sub_one_le_two_mul (by positivity) hwb_le
      _ = 2 * (w : ℝ) * (#Q : ℝ) / (n : ℝ) := by ring
  calc (𝔼 π : Equiv.Perm (Fin n), alScore1 n w T hTw Q π)
      ≤ 2 * pt * ∑ j : Fin T, (2 * (w : ℝ) * (#Q : ℝ) / (n : ℝ)) :=
        hexp.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => htribe_exp j) (by positivity))
    _ = 4 * (#Q : ℝ) * pt * (((T : ℝ) * (w : ℝ)) / (n : ℝ)) := by simp; ring
    _ ≤ 4 * (#Q : ℝ) * pt * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one hn_pos]; exact_mod_cast hTw
    _ = 4 * (#Q : ℝ) * pt := mul_one _

private theorem sum_uniformOfFintype_toReal_mul {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) :
    ∑ a : α, ((uniformOfFintype α) a).toReal * f a = 𝔼 a : α, f a := by
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    expect_eq_sum_div_card, card_univ, inv_mul_eq_div, sum_div]

/-- Chernoff + union bound over all coalitions of size `1 ≤ #Q ≤ b_max`: the probability that
a random `K`-tuple of permutations exceeds `8 * K * #Q * 2⁻ʷ` total `1`-influence score for some
coalition is strictly less than `1 / 10000`. -/
theorem al_one_inf_bad_prob_lt {n w T K b_max : ℕ} (hsmall : 2 ^ 60 ≤ n)
    (hT_pos : 1 ≤ T) (hTw : T * w ≤ n)
    (hK : (K : ℝ) = 20000 * (n : ℝ) ^ 2)
    (hb_max : (b_max : ℝ) ≤ (n : ℝ) / (1000 * (Real.log (n : ℝ)) ^ 2))
    (hL_ge40 : 40 ≤ Real.log (n : ℝ)) (hw_lt : (w : ℝ) < 1.5 * Real.log (n : ℝ))
    (hpt_lo : 6 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (2⁻¹ : ℝ) ^ w)
    (hpt_le_half : (2⁻¹ : ℝ) ^ w ≤ 1 / 2)
    (hq_pos : 0 < (1 - (2⁻¹ : ℝ) ^ w) ^ T) :
    let BadInf (Ps : Fin K → Equiv.Perm (Fin n)) : Prop :=
      ∃ Q : Finset (Fin n), 1 ≤ #Q ∧ #Q ≤ b_max ∧
        8 * (K : ℝ) * (#Q : ℝ) * (2⁻¹ : ℝ) ^ w ≤ ∑ r : Fin K, alScore1 n w T hTw Q (Ps r)
    (𝔼 Ps : Fin K → Equiv.Perm (Fin n),
      Set.indicator {Ps | BadInf Ps} (fun _ => (1 : ℝ)) Ps) < 1 / 10000 := by
  intro BadInf
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  set L : ℝ := Real.log (n : ℝ)
  set pt : ℝ := (2⁻¹ : ℝ) ^ w
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Qs : Finset (Finset (Fin n)) := univ.filter fun Q => 1 ≤ #Q ∧ #Q ≤ b_max
  have hunion :
      (𝔼 Ps : Fin K → Equiv.Perm (Fin n), if BadInf Ps then (1 : ℝ) else 0) ≤
        ∑ Q ∈ Qs, 𝔼 Ps : Fin K → Equiv.Perm (Fin n),
          if 8 * (K : ℝ) * (#Q : ℝ) * pt ≤
            ∑ r : Fin K, alScore1 n w T hTw Q (Ps r) then (1 : ℝ) else 0 := by
    rw [← expect_sum_comm]
    refine expect_le_expect fun Ps _ => ?_
    by_cases h : BadInf Ps
    · rw [ite_eq_left h]
      obtain ⟨Q, hQ1, hQb, hQge⟩ := h
      refine (single_le_sum (f := fun Q : Finset (Fin n) =>
        if 8 * (K : ℝ) * (#Q : ℝ) * pt ≤ ∑ r : Fin K, alScore1 n w T hTw Q (Ps r)
        then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num)
        (mem_filter.mpr ⟨mem_univ Q, hQ1, hQb⟩)).trans' (by rw [ite_eq_left hQge])
    · rw [ite_eq_right h]
      exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hchernoff (Q : Finset (Fin n)) (hQ : Q ∈ Qs) :
      (𝔼 Ps : Fin K → Equiv.Perm (Fin n),
        if 8 * (K : ℝ) * (#Q : ℝ) * pt ≤ ∑ r : Fin K, alScore1 n w T hTw Q (Ps r)
        then (1 : ℝ) else 0) ≤
        Real.exp (-(160000 * (#Q : ℝ) * (n : ℝ) * L ^ 2)) := by
    have hQb : (#Q : ℝ) ≤ (n : ℝ) / (1000 * L ^ 2) :=
      (Nat.cast_le.mpr (mem_filter.mp hQ).2.2).trans hb_max
    set μQ : ℝ := 4 * (K : ℝ) * (#Q : ℝ) * pt
    have hμ_le : ∑ _r : Fin K, ∑ π : Equiv.Perm (Fin n),
        ((uniformOfFintype (Equiv.Perm (Fin n))) π).toReal * alScore1 n w T hTw Q π ≤ μQ := by
      have h1 : ∀ _r : Fin K, ∑ π : Equiv.Perm (Fin n),
          ((uniformOfFintype (Equiv.Perm (Fin n))) π).toReal * alScore1 n w T hTw Q π ≤
            4 * (#Q : ℝ) * pt := by
        intro _
        rw [sum_uniformOfFintype_toReal_mul]
        exact al_score1_mean_le hn hT_pos hTw hL_ge40 hw_lt hpt_le_half hq_pos Q hQb
      calc ∑ _r : Fin K, ∑ π : Equiv.Perm (Fin n),
            ((uniformOfFintype (Equiv.Perm (Fin n))) π).toReal * alScore1 n w T hTw Q π
          ≤ ∑ _r : Fin K, (4 * (#Q : ℝ) * pt) := sum_le_sum fun r _ => h1 r
        _ = μQ := by simp [μQ]; ring
    have hcb := pi_sum_ge_one_add_mul_of_le_one
      (p := fun _ : Fin K => uniformOfFintype (Equiv.Perm (Fin n)))
      (score := fun _ π => alScore1 n w T hTw Q π)
      (fun _ π _ => alScore1_mem_Icc hTw hq_pos Q π) hμ_le zero_le_one le_rfl
    rw [pi_uniformOfFintype, toOuterMeasure_toReal_eq_sum_ite,
      sum_uniformOfFintype_toReal_mul] at hcb
    simp only [Set.mem_ofPred_eq] at hcb
    have h2μ : (1 + (1 : ℝ)) * μQ = 8 * (K : ℝ) * (#Q : ℝ) * pt := by dsimp [μQ]; ring
    rw [h2μ] at hcb
    refine hcb.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff, one_pow, one_mul, le_div_iff₀ (by norm_num)]
    have h1 : 480000 * (#Q : ℝ) * (n : ℝ) * L ^ 2 ≤ μQ := by
      dsimp [μQ]
      rw [hK]
      calc 480000 * (#Q : ℝ) * (n : ℝ) * L ^ 2
          = 4 * (20000 * (n : ℝ) ^ 2) * (#Q : ℝ) * (6 * L ^ 2 / (n : ℝ)) := by
            field_simp [hn_pos.ne']; ring
        _ ≤ 4 * (20000 * (n : ℝ) ^ 2) * (#Q : ℝ) * pt :=
            mul_le_mul_of_nonneg_left hpt_lo (by positivity)
    linarith only [h1]
  have hgroup :
      ∑ Q ∈ Qs, Real.exp (-(160000 * (#Q : ℝ) * (n : ℝ) * L ^ 2)) ≤
        ∑ b ∈ Icc 1 b_max,
          (n.choose b : ℝ) * Real.exp (-(160000 * (b : ℝ) * (n : ℝ) * L ^ 2)) := by
    have hfib : Qs =
        (Icc 1 b_max).biUnion (fun b => powersetCard b (univ : Finset (Fin n))) := by
      ext Q
      simp only [Qs, mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc, mem_powersetCard,
        subset_univ]
      exact ⟨fun ⟨h1, h2⟩ => ⟨#Q, ⟨h1, h2⟩, rfl⟩, fun ⟨b, ⟨h1, h2⟩, hb⟩ => hb ▸ ⟨h1, h2⟩⟩
    rw [hfib, sum_biUnion]
    · refine le_of_eq (sum_congr rfl fun b _ => ?_)
      have hconst : ∀ Q ∈ powersetCard b (univ : Finset (Fin n)),
          Real.exp (-(160000 * (#Q : ℝ) * (n : ℝ) * L ^ 2)) =
            Real.exp (-(160000 * (b : ℝ) * (n : ℝ) * L ^ 2)) := by
        intro Q hQ; rw [(mem_powersetCard.mp hQ).2]
      rw [sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    · intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro Q h1 h2
      exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  have hterm_b (b : ℕ) (hb : b ∈ Icc 1 b_max) :
      (n.choose b : ℝ) * Real.exp (-(160000 * (b : ℝ) * (n : ℝ) * L ^ 2)) ≤
        Real.exp (-(n : ℝ)) := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_Icc.mp hb).1
    have hch : (n.choose b : ℝ) ≤ Real.exp ((b : ℝ) * L) := by
      have h1 : (n.choose b : ℝ) ≤ (n : ℝ) ^ b := by exact_mod_cast choose_le_pow_nat n b
      calc (n.choose b : ℝ) ≤ (n : ℝ) ^ b := h1
        _ = (Real.exp L) ^ b := by rw [Real.exp_log hn_pos]
        _ = Real.exp ((b : ℝ) * L) := (Real.exp_nat_mul L b).symm
    calc (n.choose b : ℝ) * Real.exp (-(160000 * (b : ℝ) * (n : ℝ) * L ^ 2))
        ≤ Real.exp ((b : ℝ) * L) * Real.exp (-(160000 * (b : ℝ) * (n : ℝ) * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le
      _ = Real.exp ((b : ℝ) * L - 160000 * (b : ℝ) * (n : ℝ) * L ^ 2) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hL2 : 40 * L ≤ L ^ 2 := by nlinarith only [hL_ge40]
          have hbn : (n : ℝ) ≤ (b : ℝ) * (n : ℝ) := by nlinarith only [hb1, hn_pos]
          have h1 : (b : ℝ) * L ≤ (b : ℝ) * (n : ℝ) * L ^ 2 := by
            have ha : (b : ℝ) * L ≤ (b : ℝ) * L ^ 2 := by nlinarith only [hL2, hb1, hL_ge40]
            have hb' : (b : ℝ) * L ^ 2 ≤ (b : ℝ) * (n : ℝ) * L ^ 2 := by
              rw [mul_right_comm]
              exact le_mul_of_one_le_right (by positivity) hn1
            linarith only [ha, hb']
          have h2 : (n : ℝ) ≤ (b : ℝ) * (n : ℝ) * L ^ 2 := by
            have hLsq1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_ge40]
            exact hbn.trans (le_mul_of_one_le_right (by positivity) hLsq1)
          linarith only [h1, h2])
  have hbmax_le : (b_max : ℝ) ≤ (n : ℝ) :=
    hb_max.trans (div_le_self hn_pos.le (by nlinarith only [hL_ge40]))
  have hfinal_lt : (n : ℝ) * Real.exp (-(n : ℝ)) < 1 / 10000 := by
    have hexp_ge : 10000 * (n : ℝ) < Real.exp (n : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg hn_pos.le 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      have hn_big : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by
        have : 10 ^ 6 ≤ n := le_trans (by norm_num) hsmall
        exact_mod_cast this
      nlinarith only [hsum, hn_big]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith only [hexp_ge]
  calc (𝔼 Ps : Fin K → Equiv.Perm (Fin n), if BadInf Ps then (1 : ℝ) else 0)
      ≤ ∑ Q ∈ Qs, Real.exp (-(160000 * (#Q : ℝ) * (n : ℝ) * L ^ 2)) :=
        hunion.trans (sum_le_sum hchernoff)
    _ ≤ ∑ b ∈ Icc 1 b_max,
          (n.choose b : ℝ) * Real.exp (-(160000 * (b : ℝ) * (n : ℝ) * L ^ 2)) := hgroup
    _ ≤ ∑ _b ∈ Icc 1 b_max, Real.exp (-(n : ℝ)) := sum_le_sum hterm_b
    _ = (b_max : ℝ) * Real.exp (-(n : ℝ)) := by simp [Nat.card_Icc]
    _ ≤ (n : ℝ) * Real.exp (-(n : ℝ)) := mul_le_mul_of_nonneg_right hbmax_le (Real.exp_pos _).le
    _ < 1 / 10000 := hfinal_lt

end Papers.arxiv_2504_01856
