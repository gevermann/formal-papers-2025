module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14127.Defs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.Anticoncentration
import Papers.arxiv_2511_14127.Binomial
import Papers.arxiv_2511_14127.Hypergraph
import Papers.arxiv_2511_14127.Prelim

/-!
# Neighborhood Weight Anticoncentration and Block Projections (Section 3.3)

This module proves Claim 3.10 (`clm:X_i_weight_fixed`) along with the KL-domination, uniform
weight-continuity, binary mixture decomposition, and disjoint-block product projection lemmas used
in Propositions 3.1 and 3.8.

## Main results

- `biasedProduct_dom_symmetric_weight_band`: exponential KL lower bound on the `γ n ± n^(2/3)` band.
- `uniform_weight_continuity`: smoothness of the uniform weight distribution.
- `uniform_bind_eq_biasedBit_split`: splitting a uniform mixture by a `Finset`.
- `clm_X_i_weight_fixed`: Claim 3.10 (`clm:X_i_weight_fixed`).
- `map_blocks_outputDist_isProduct`: product law for pairwise non-adjacent blocks of `outputDist`.
- `map_blocks_biasedProduct_eq_pi`: product law for pairwise disjoint blocks of `biasedProduct`.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-! ### Helper lemmas: domination on the weight band, uniform continuity, and mixtures -/

/-- Elementary KL-divergence lower bound (`eq:eta_LB`): if `D` is symmetric and every
`x ∈ D.support` has `|weight x - γ * n| ≤ n^(2/3)`, where `γ ∈ (0, 1)` and
`n^(1/3) ≥ 2 / min(γ, 1 - γ)`, then
`exp (-(n^(1/3) / (γ * (1 - γ)))) / √(8 * n) * D(x) ≤ biasedProduct n γ (x)` for every `x`. -/
theorem biasedProduct_dom_symmetric_weight_band {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hn_band : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (min γ (1 - γ) / 2) * (n : ℝ))
    (D : PMF (BitString n)) (hD : IsSymmetric D)
    (hsupp : ∀ x : BitString n, x ∈ D.support →
      |(weight x : ℝ) - γ * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ))
    (x : BitString n) :
    (Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ)))) / Real.sqrt (8 * (n : ℝ))) *
        (D x).toReal ≤ (biasedProduct n γ hγ0.le hγ1.le x).toReal := by
  by_cases hx : x ∈ D.support
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    set k : ℕ := weight x
    have hk_band : |(k : ℝ) - γ * (n : ℝ)| ≤ (n : ℝ) ^ (2 / 3 : ℝ) := hsupp x hx
    have hmin_le1 : min γ (1 - γ) ≤ γ := min_le_left _ _
    have hmin_le2 : min γ (1 - γ) ≤ 1 - γ := min_le_right _ _
    have hk_lo_r : (γ / 2) * (n : ℝ) ≤ (k : ℝ) := by
      have h1 := (abs_le.mp hk_band).1
      nlinarith
    have hk_hi_r : (k : ℝ) ≤ (1 - (1 - γ) / 2) * (n : ℝ) := by
      have h2 := (abs_le.mp hk_band).2
      nlinarith
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hkeq : k = 0 := by omega
      have hpos : 0 < (γ / 2) * (n : ℝ) := by positivity
      rw [hkeq, Nat.cast_zero] at hk_lo_r
      linarith
    have hkn : k + 1 ≤ n := by
      by_contra hge
      have hkeq : k = n := by have := weight_le_length x; omega
      have hpos : 0 < ((1 - γ) / 2) * (n : ℝ) := by positivity
      rw [hkeq] at hk_hi_r
      nlinarith
    -- Symmetry gives `(D x).toReal ≤ 1 / n.choose k`.
    have hDx_le : (D x).toReal ≤ 1 / (n.choose k : ℝ) := by
      let S_k : Finset (BitString n) := Finset.univ.filter (fun y : BitString n => weight y = k)
      have hsum : ∑ y ∈ S_k, (D y).toReal ≤ 1 := by
        calc
          ∑ y ∈ S_k, (D y).toReal
              ≤ ∑ y : BitString n, (D y).toReal :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => ENNReal.toReal_nonneg)
          _ = 1 := by
                have h := _root_.PMF.tsum_coe D
                rw [tsum_fintype] at h
                have h' := congrArg ENNReal.toReal h
                rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _),
                  ENNReal.toReal_one] at h'
      have hconst : ∀ y ∈ S_k, (D y).toReal = (D x).toReal := fun y hy =>
        congrArg ENNReal.toReal
          ((isSymmetric_iff_apply_eq_of_weight_eq D).mp hD y x (Finset.mem_filter.mp hy).2)
      have hcard_Sk : S_k.card = n.choose k := by
        simpa [S_k, Fintype.card_fin] using card_filter_weight_eq (ι := Fin n) k
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_Sk, nsmul_eq_mul] at hsum
      have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by
        exact_mod_cast Nat.choose_pos (show k ≤ n by omega)
      rw [le_div_iff₀ hch_pos, mul_comm]
      linarith
    -- Meanwhile `(biasedProduct n γ x).toReal = γ^k * (1 - γ)^(n - k)`.
    have hbp : (biasedProduct n γ hγ0.le hγ1.le x).toReal =
        γ ^ k * (1 - γ) ^ (n - k) := by
      have h1 := biasedProduct_apply hγ0.le hγ1.le x
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hγ0.le, ENNReal.toReal_ofReal h1γ.le] at h2
      exact h2
    -- It suffices to lower-bound `(n.choose k : ℝ) * γ^k * (1 - γ)^(n - k)`.
    have hbin_lb : Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ)))) / Real.sqrt (8 * (n : ℝ)) ≤
        (n.choose k : ℝ) * (γ ^ k * (1 - γ) ^ (n - k)) := by
      have hch := choose_ge_two_pow_binEntropy_div_sqrt hk1 hkn
      set p : ℝ := (k : ℝ) / (n : ℝ)
      have hp0 : 0 < p := by positivity
      have h1p0 : 0 < 1 - p := by
        have hlt : (k : ℝ) < (n : ℝ) := by exact_mod_cast (show k < n by omega)
        simp only [p]; rw [sub_pos, div_lt_one hn_pos]; exact hlt
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - p) := by
        rw [Nat.cast_sub (show k ≤ n by omega)]; simp only [p]; field_simp
      have hk_cast : (k : ℝ) = (n : ℝ) * p := by simp only [p]; field_simp
      -- `2^(n * H(p)) = (1/p)^k * (1/(1-p))^(n - k)`.
      have hpow_ent : (2 : ℝ) ^ ((n : ℝ) * binEntropy2 p) =
          (1 / p) ^ k * (1 / (1 - p)) ^ (n - k) := by
        have hlog : (n : ℝ) * binEntropy2 p =
            Real.logb 2 ((1 / p) ^ k * (1 / (1 - p)) ^ (n - k)) := by
          simp only [binEntropy2_eq]
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← hk_cast, ← hnk_cast]
        rw [hlog, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      -- Lower-bound `(γ / p)^k * ((1 - γ) / (1 - p))^(n - k)` via `log t ≤ t - 1`.
      have hkl : Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ)))) ≤
          (γ / p) ^ k * ((1 - γ) / (1 - p)) ^ (n - k) := by
        rw [← Real.exp_log (by positivity : 0 < (γ / p) ^ k * ((1 - γ) / (1 - p)) ^ (n - k))]
        refine Real.exp_le_exp.mpr ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        have hlog1 : -(p / γ - 1) ≤ Real.log (γ / p) := by
          have h := Real.log_le_sub_one_of_pos (show 0 < p / γ by positivity)
          rw [show γ / p = (p / γ)⁻¹ by rw [inv_div], Real.log_inv]
          linarith
        have hlog2 : -((1 - p) / (1 - γ) - 1) ≤ Real.log ((1 - γ) / (1 - p)) := by
          have h := Real.log_le_sub_one_of_pos (show 0 < (1 - p) / (1 - γ) by positivity)
          rw [show (1 - γ) / (1 - p) = ((1 - p) / (1 - γ))⁻¹ by rw [inv_div], Real.log_inv]
          linarith
        have hcomb : -((n : ℝ) * (p - γ) ^ 2 / (γ * (1 - γ))) ≤
            (k : ℝ) * Real.log (γ / p) + ((n - k : ℕ) : ℝ) * Real.log ((1 - γ) / (1 - p)) := by
          have hm1 := mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg (α := ℝ) k)
          have hm2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (n - k))
          have halg : (k : ℝ) * -(p / γ - 1) + ((n - k : ℕ) : ℝ) * -((1 - p) / (1 - γ) - 1) =
              -((n : ℝ) * (p - γ) ^ 2 / (γ * (1 - γ))) := by
            rw [hk_cast, hnk_cast]; field_simp; ring
          linarith
        have hδ_sq : (n : ℝ) * (p - γ) ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          have habs_p : |p - γ| ≤ (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) := by
            have h1 : p - γ = ((k : ℝ) - γ * (n : ℝ)) / (n : ℝ) := by simp only [p]; field_simp
            rw [h1, abs_div, abs_of_pos hn_pos]
            exact div_le_div_of_nonneg_right hk_band hn_pos.le
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_p 2
          rw [sq_abs] at hsq
          have hmul := mul_le_mul_of_nonneg_left hsq hn_pos.le
          have hrpow : (n : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) := by
            rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)),
              ← Real.rpow_mul hn_pos.le, show (2 / 3 : ℝ) * (2 : ℕ) = 4 / 3 by norm_num]
            have h1 : (n : ℝ) * ((n : ℝ) ^ (4 / 3 : ℝ) / (n : ℝ) ^ 2) =
                (n : ℝ) ^ (4 / 3 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]; field_simp
            rw [h1, ← Real.rpow_sub hn_pos]
            norm_num
          linarith
        have hdiv_le : (n : ℝ) * (p - γ) ^ 2 / (γ * (1 - γ)) ≤
            (n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ)) :=
          div_le_div_of_nonneg_right hδ_sq (by positivity)
        linarith
      -- Bound denominator `√(8 * k * (1 - k/n)) ≤ √(8 * n)`.
      have hsqrt_le : Real.sqrt (8 * (k : ℝ) * (1 - p)) ≤ Real.sqrt (8 * (n : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
        have h1p_le : 1 - p ≤ 1 := by linarith
        nlinarith [show (0 : ℝ) ≤ 8 * (k : ℝ) by positivity]
      have hprod_eq : (2 : ℝ) ^ ((n : ℝ) * binEntropy2 p) * (γ ^ k * (1 - γ) ^ (n - k)) =
          (γ / p) ^ k * ((1 - γ) / (1 - p)) ^ (n - k) := by
        rw [hpow_ent, mul_mul_mul_comm, ← mul_pow, ← mul_pow]
        simp only [one_div_mul_eq_div]
      calc
        Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ)))) / Real.sqrt (8 * (n : ℝ))
            ≤ ((γ / p) ^ k * ((1 - γ) / (1 - p)) ^ (n - k)) /
                Real.sqrt (8 * (k : ℝ) * (1 - p)) :=
              div_le_div₀ (by positivity) hkl (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
        _ = ((2 : ℝ) ^ ((n : ℝ) * binEntropy2 p) / Real.sqrt (8 * (k : ℝ) * (1 - p))) *
              (γ ^ k * (1 - γ) ^ (n - k)) := by rw [← hprod_eq, div_mul_eq_mul_div]
        _ ≤ (n.choose k : ℝ) * (γ ^ k * (1 - γ) ^ (n - k)) :=
              mul_le_mul_of_nonneg_right hch (by positivity)
    rw [hbp]
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (show k ≤ n by omega)
    calc
      (Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ)))) / Real.sqrt (8 * (n : ℝ))) *
          (D x).toReal
          ≤ (Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / (γ * (1 - γ)))) / Real.sqrt (8 * (n : ℝ))) *
              (1 / (n.choose k : ℝ)) :=
            mul_le_mul_of_nonneg_left hDx_le (by positivity)
      _ ≤ ((n.choose k : ℝ) * (γ ^ k * (1 - γ) ^ (n - k))) * (1 / (n.choose k : ℝ)) :=
            mul_le_mul_of_nonneg_right hbin_lb (by positivity)
      _ = γ ^ k * (1 - γ) ^ (n - k) := by field_simp
  · have hzero : D x = 0 := by
      by_contra hne; exact hx ((_root_.PMF.mem_support_iff D x).mpr hne)
    rw [hzero, ENNReal.toReal_zero, mul_zero]
    exact ENNReal.toReal_nonneg

/-- Smoothness of the uniform distribution `uniformOfFintype (BitString n)` (used as the fallback
distribution `W` when no good conditioning `ρ` exists). -/
theorem uniform_weight_continuity {n : ℕ} (hn : 1 ≤ n) (w Δ : ℤ) :
    |((uniformOfFintype (BitString n)).toOuterMeasure {x | (weight x : ℤ) = w}).toReal -
      ((uniformOfFintype (BitString n)).toOuterMeasure {x | (weight x : ℤ) = w + Δ}).toReal| ≤
      129 * (|(Δ : ℝ)| / (n : ℝ)) := by
  by_cases hΔ : Δ = 0
  · subst hΔ; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hhalf0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hunif_eq_bp : uniformOfFintype (BitString n) =
      biasedProduct n (1 / 2) hhalf0.le hhalf1.le := by
    ext x
    rw [uniformOfFintype_apply, biasedProduct_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, ← pow_add, Nat.add_sub_of_le (weight_le_length x), ← ENNReal.ofReal_pow (by norm_num),
      one_div_pow, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hprob : ∀ z : ℤ,
      ((uniformOfFintype (BitString n)).toOuterMeasure {x | (weight x : ℤ) = z}).toReal =
      if h : 0 ≤ z ∧ z ≤ (n : ℤ) then
        (binPMF n (1 / 2) hhalf0.le hhalf1.le ⟨z.toNat, by omega⟩).toReal
      else 0 := by
    intro z
    by_cases hz : 0 ≤ z ∧ z ≤ (n : ℤ)
    · simp only [hz, and_self, ↓reduceDIte]
      have hset : {x : BitString n | (weight x : ℤ) = z} =
          weightFin ⁻¹' {⟨z.toNat, by omega⟩} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, weightFin_val,
          Fin.ext_iff]
        omega
      rw [hset, hunif_eq_bp, ← _root_.PMF.toOuterMeasure_map_apply,
        show (biasedProduct n (1 / 2) hhalf0.le hhalf1.le).map weightFin =
          weightDist (biasedProduct n (1 / 2) hhalf0.le hhalf1.le) from rfl,
        weightDist_biasedProduct, _root_.PMF.toOuterMeasure_apply_singleton]
    · simp only [hz, ↓reduceDIte]
      have hempty : {x : BitString n | (weight x : ℤ) = z} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := weight_le_length x; omega
      simp [hempty]
  have hpt_end : (binPMF n (1 / 2) hhalf0.le hhalf1.le ⟨0, Nat.succ_pos n⟩).toReal ≤ 1 / (n : ℝ) ∧
      (binPMF n (1 / 2) hhalf0.le hhalf1.le ⟨n, Nat.lt_succ_self n⟩).toReal ≤ 1 / (n : ℝ) := by
    have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hinv : (1 / 2 : ℝ) ^ n ≤ 1 / (n : ℝ) := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le hn_pos h2n
    constructor <;> (rw [binPMF_apply_toReal]; norm_num; simpa [one_div] using hinv)
  have hstep_le : ∀ a b : Fin (n + 1),
      |(binPMF n (1 / 2) hhalf0.le hhalf1.le a).toReal -
        (binPMF n (1 / 2) hhalf0.le hhalf1.le b).toReal| ≤
      128 * |(b : ℝ) - (a : ℝ)| / (n : ℝ) := by
    intro a b
    have h := abs_binPMF_sub_le hn hhalf0 hhalf1 a b
    have hrew : 32 * |(b : ℝ) - (a : ℝ)| / (1 / 2 * (1 - 1 / 2) * (n : ℝ)) =
        128 * |(b : ℝ) - (a : ℝ)| / (n : ℝ) := by field_simp; ring
    linarith
  have hΔ_ge1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by exact_mod_cast Int.one_le_abs hΔ
  rw [hprob w, hprob (w + Δ)]
  split_ifs with hw hwd hwd
  · have h := hstep_le ⟨w.toNat, by omega⟩ ⟨(w + Δ).toNat, by omega⟩
    have hdiff : ((w + Δ).toNat : ℝ) - (w.toNat : ℝ) = (Δ : ℝ) := by
      have h1 : (w.toNat : ℝ) = (w : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hw.1]
      have h2 : ((w + Δ).toNat : ℝ) = (w : ℝ) + (Δ : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hwd.1, Int.cast_add]
      linarith
    simp only [hdiff] at h
    have : 128 * |(Δ : ℝ)| / (n : ℝ) ≤ 129 * (|(Δ : ℝ)| / (n : ℝ)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact le_trans h this
  · rw [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    rcases lt_or_ge (w + Δ) 0 with hlt | hge
    · have h1 := hstep_le ⟨0, Nat.succ_pos n⟩ ⟨w.toNat, by omega⟩
      have h2 : (binPMF n (1 / 2) hhalf0.le hhalf1.le ⟨w.toNat, by omega⟩).toReal ≤
          1 / (n : ℝ) + 128 * (w.toNat : ℝ) / (n : ℝ) := by
        have habs := abs_sub_le (binPMF n (1 / 2) hhalf0.le hhalf1.le ⟨w.toNat, by omega⟩).toReal
          (binPMF n (1 / 2) hhalf0.le hhalf1.le ⟨0, Nat.succ_pos n⟩).toReal 0
        rw [abs_sub_comm] at h1
        have hrew : |((w.toNat : ℕ) : ℝ) - ((0 : ℕ) : ℝ)| = (w.toNat : ℝ) := by
          simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) w.toNat)]
        simp only [hrew] at h1
        linarith [abs_le.mp h1, hpt_end.1]
      have hw_le : (w.toNat : ℝ) ≤ |(Δ : ℝ)| := by
        have : (w.toNat : ℤ) ≤ -Δ := by omega
        have hr : (w.toNat : ℝ) ≤ -(Δ : ℝ) := by exact_mod_cast this
        linarith [neg_le_abs (Δ : ℝ)]
      have h3 : 1 / (n : ℝ) + 128 * (w.toNat : ℝ) / (n : ℝ) ≤ 129 * (|(Δ : ℝ)| / (n : ℝ)) := by
        have hm := div_le_div_of_nonneg_right (show 1 + 128 * (w.toNat : ℝ) ≤ 129 * |(Δ : ℝ)| by
          linarith) hn_pos.le
        have hl : (1 + 128 * (w.toNat : ℝ)) / (n : ℝ) =
            1 / (n : ℝ) + 128 * (w.toNat : ℝ) / (n : ℝ) := by ring
        have hr : 129 * |(Δ : ℝ)| / (n : ℝ) = 129 * (|(Δ : ℝ)| / (n : ℝ)) := by ring
        linarith
      exact le_trans h2 h3
    · have hgt : (n : ℤ) < w + Δ := by omega
      have h1 := hstep_le ⟨w.toNat, by omega⟩ ⟨n, Nat.lt_succ_self n⟩
      have h2 : (binPMF n (1 / 2) hhalf0.le hhalf1.le ⟨w.toNat, by omega⟩).toReal ≤
          1 / (n : ℝ) + 128 * ((n : ℝ) - (w.toNat : ℝ)) / (n : ℝ) := by
        have hrew : |(n : ℝ) - (w.toNat : ℝ)| = (n : ℝ) - (w.toNat : ℝ) := by
          rw [abs_of_nonneg]; exact sub_nonneg.mpr (by exact_mod_cast (show w.toNat ≤ n by omega))
        simp only [hrew] at h1
        linarith [abs_le.mp h1, hpt_end.2]
      have hnw_le : (n : ℝ) - (w.toNat : ℝ) ≤ |(Δ : ℝ)| := by
        have : (n : ℤ) - (w.toNat : ℤ) ≤ Δ := by omega
        have hr : (n : ℝ) - (w.toNat : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast this
        linarith [le_abs_self (Δ : ℝ)]
      have h3 : 1 / (n : ℝ) + 128 * ((n : ℝ) - (w.toNat : ℝ)) / (n : ℝ) ≤
          129 * (|(Δ : ℝ)| / (n : ℝ)) := by
        have hm := div_le_div_of_nonneg_right
          (show 1 + 128 * ((n : ℝ) - (w.toNat : ℝ)) ≤ 129 * |(Δ : ℝ)| by linarith) hn_pos.le
        have hl : (1 + 128 * ((n : ℝ) - (w.toNat : ℝ))) / (n : ℝ) =
            1 / (n : ℝ) + 128 * ((n : ℝ) - (w.toNat : ℝ)) / (n : ℝ) := by ring
        have hr : 129 * |(Δ : ℝ)| / (n : ℝ) = 129 * (|(Δ : ℝ)| / (n : ℝ)) := by ring
        linarith
      exact le_trans h2 h3
  · rw [zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    rcases lt_or_ge w 0 with hlt | hge
    · have h1 := hstep_le ⟨0, Nat.succ_pos n⟩ ⟨(w + Δ).toNat, by omega⟩
      have h2 : (binPMF n (1 / 2) hhalf0.le hhalf1.le ⟨(w + Δ).toNat, by omega⟩).toReal ≤
          1 / (n : ℝ) + 128 * ((w + Δ).toNat : ℝ) / (n : ℝ) := by
        rw [abs_sub_comm] at h1
        have hrew : |(((w + Δ).toNat : ℕ) : ℝ) - ((0 : ℕ) : ℝ)| = ((w + Δ).toNat : ℝ) := by
          simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (w + Δ).toNat)]
        simp only [hrew] at h1
        linarith [abs_le.mp h1, hpt_end.1]
      have hw_le : ((w + Δ).toNat : ℝ) ≤ |(Δ : ℝ)| := by
        have : ((w + Δ).toNat : ℤ) ≤ Δ := by omega
        have hr : ((w + Δ).toNat : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast this
        linarith [le_abs_self (Δ : ℝ)]
      have h3 : 1 / (n : ℝ) + 128 * ((w + Δ).toNat : ℝ) / (n : ℝ) ≤
          129 * (|(Δ : ℝ)| / (n : ℝ)) := by
        have hm := div_le_div_of_nonneg_right
          (show 1 + 128 * ((w + Δ).toNat : ℝ) ≤ 129 * |(Δ : ℝ)| by linarith) hn_pos.le
        have hl : (1 + 128 * ((w + Δ).toNat : ℝ)) / (n : ℝ) =
            1 / (n : ℝ) + 128 * ((w + Δ).toNat : ℝ) / (n : ℝ) := by ring
        have hr : 129 * |(Δ : ℝ)| / (n : ℝ) = 129 * (|(Δ : ℝ)| / (n : ℝ)) := by ring
        linarith
      exact le_trans h2 h3
    · have hgt : (n : ℤ) < w := by omega
      have h1 := hstep_le ⟨(w + Δ).toNat, by omega⟩ ⟨n, Nat.lt_succ_self n⟩
      have h2 : (binPMF n (1 / 2) hhalf0.le hhalf1.le ⟨(w + Δ).toNat, by omega⟩).toReal ≤
          1 / (n : ℝ) + 128 * ((n : ℝ) - ((w + Δ).toNat : ℝ)) / (n : ℝ) := by
        have hrew : |(n : ℝ) - ((w + Δ).toNat : ℝ)| = (n : ℝ) - ((w + Δ).toNat : ℝ) := by
          rw [abs_of_nonneg]
          exact sub_nonneg.mpr (by exact_mod_cast (show (w + Δ).toNat ≤ n by omega))
        simp only [hrew] at h1
        linarith [abs_le.mp h1, hpt_end.2]
      have hnw_le : (n : ℝ) - ((w + Δ).toNat : ℝ) ≤ |(Δ : ℝ)| := by
        have : (n : ℤ) - ((w + Δ).toNat : ℤ) ≤ -Δ := by omega
        have hr : (n : ℝ) - ((w + Δ).toNat : ℝ) ≤ -(Δ : ℝ) := by exact_mod_cast this
        linarith [neg_le_abs (Δ : ℝ)]
      have h3 : 1 / (n : ℝ) + 128 * ((n : ℝ) - ((w + Δ).toNat : ℝ)) / (n : ℝ) ≤
          129 * (|(Δ : ℝ)| / (n : ℝ)) := by
        have hm := div_le_div_of_nonneg_right
          (show 1 + 128 * ((n : ℝ) - ((w + Δ).toNat : ℝ)) ≤ 129 * |(Δ : ℝ)| by linarith) hn_pos.le
        have hl : (1 + 128 * ((n : ℝ) - ((w + Δ).toNat : ℝ))) / (n : ℝ) =
            1 / (n : ℝ) + 128 * ((n : ℝ) - ((w + Δ).toNat : ℝ)) / (n : ℝ) := by ring
        have hr : 129 * |(Δ : ℝ)| / (n : ℝ) = 129 * (|(Δ : ℝ)| / (n : ℝ)) := by ring
        linarith
      exact le_trans h2 h3
  · simp only [sub_self, abs_zero]; positivity

/-- Binary mixture decomposition of a uniform mixture over a finite type `α` split by a `Finset B`.
-/
theorem uniform_bind_eq_biasedBit_split {α β : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (B : Finset α) (P : α → PMF β) (E₀ W₀ : PMF β) :
    let ν : ℝ := (B.card : ℝ) / (Fintype.card α : ℝ)
    have hν0 : 0 ≤ ν := by positivity
    have hν1 : ν ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Finset.card_le_univ B)
    let E : PMF β := if hB : B.Nonempty then
      have : Nonempty B := hB.to_subtype
      (uniformOfFintype B).bind (fun a => P a.1) else E₀
    let W : PMF β := if hG : Bᶜ.Nonempty then
      have : Nonempty (Bᶜ : Finset α) := hG.to_subtype
      (uniformOfFintype (Bᶜ : Finset α)).bind (fun a => P a.1) else W₀
    (uniformOfFintype α).bind P = (biasedBit ν hν0 hν1).bind (fun b => if b then E else W) := by
  classical
  intro ν hν0 hν1 E W
  ext y
  have hApos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
  have hA_ne : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := α)).ne'
  have hA_top : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcompl_card : (Bᶜ : Finset α).card + B.card = Fintype.card α := by
    rw [Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ B)]
  have h1mν : 1 - ν = ((Bᶜ : Finset α).card : ℝ) / (Fintype.card α : ℝ) := by
    simp only [ν]
    have hc : ((Bᶜ : Finset α).card : ℝ) + (B.card : ℝ) = (Fintype.card α : ℝ) := by
      exact_mod_cast hcompl_card
    field_simp; linarith
  rw [_root_.PMF.bind_apply, tsum_fintype, _root_.PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, uniformOfFintype_apply, ← Finset.mul_sum]
  rw [← Finset.sum_add_sum_compl B (fun a => P a y)]
  have htermB : biasedBit ν hν0 hν1 true * E y =
      ((Fintype.card α : ℝ≥0∞))⁻¹ * ∑ a ∈ B, P a y := by
    rw [biasedBit_apply]; simp only [↓reduceIte]
    by_cases hB : B.Nonempty
    · have hBpos : 0 < B.card := hB.card_pos
      have hBne : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hBpos.ne'
      have hBtop : (B.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      simp only [E, hB, ↓reduceDIte, _root_.PMF.bind_apply, tsum_fintype, uniformOfFintype_apply,
        Fintype.card_coe, ← Finset.mul_sum]
      rw [show ENNReal.ofReal ν = (B.card : ℝ≥0∞) * ((Fintype.card α : ℝ≥0∞))⁻¹ by
        simp only [ν, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos hApos]]
      rw [← mul_assoc, mul_comm ((B.card : ℝ≥0∞) * _), ← mul_assoc,
        ENNReal.inv_mul_cancel hBne hBtop, one_mul, Finset.sum_coe_sort B (fun a => P a y)]
    · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      simp [ν, hBe]
  have htermG : biasedBit ν hν0 hν1 false * W y =
      ((Fintype.card α : ℝ≥0∞))⁻¹ * ∑ a ∈ Bᶜ, P a y := by
    rw [biasedBit_apply]; simp only [Bool.false_eq_true, ↓reduceIte, h1mν]
    by_cases hG : (Bᶜ : Finset α).Nonempty
    · have hGpos : 0 < (Bᶜ : Finset α).card := hG.card_pos
      have hGne : ((Bᶜ : Finset α).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hGpos.ne'
      have hGtop : ((Bᶜ : Finset α).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      simp only [W, hG, ↓reduceDIte, _root_.PMF.bind_apply, tsum_fintype, uniformOfFintype_apply,
        Fintype.card_coe, ← Finset.mul_sum]
      rw [show ENNReal.ofReal (((Bᶜ : Finset α).card : ℝ) / (Fintype.card α : ℝ)) =
          ((Bᶜ : Finset α).card : ℝ≥0∞) * ((Fintype.card α : ℝ≥0∞))⁻¹ by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_inv_of_pos hApos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]]
      rw [← mul_assoc, mul_comm (((Bᶜ : Finset α).card : ℝ≥0∞) * _), ← mul_assoc,
        ENNReal.inv_mul_cancel hGne hGtop, one_mul,
        Finset.sum_coe_sort (Bᶜ : Finset α) (fun a => P a y)]
    · have hGe : (Bᶜ : Finset α) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
      simp [hGe]
  rw [htermB, htermG, mul_add]

/-! ### Claim 3.10 (`clm:X_i_weight_fixed`): Non-constancy modulo `s` of neighborhood weight -/

/-- Claim 3.10 (`clm:X_i_weight_fixed`): for a restricted function `g : BitString m → BitString n`,
a central output bit `v ∈ N` with `I = depInputs g v` disjoint from extraneous inputs `B` such that
every `w ∈ N` has `depInputs g w ⊆ B ∪ I` and `marginal (outputDist g) N = pi (biasedBit γ)` for
`γ ∈ (0, 1)`, for every `s ≥ 2` (with `s ≥ 3` or `γ ≠ 1/2`) there exists `σ : B → Bool` such that
the restricted neighborhood weight `X_{σ}(λ) = ∑_{w ∈ N} g(σ, λ)_w` is NOT constant modulo `s`
(in fact there exist `λ, λ' : I → Bool` whose neighborhood weights are incongruent modulo `s`). -/
theorem clm_X_i_weight_fixed {m n : ℕ} (g : BitString m → BitString n)
    (v : Fin n) (N : Finset (Fin n)) (hvN : v ∈ N)
    (B : Finset (Fin m)) (hBI : Disjoint B (depInputs g v))
    (hdepN : ∀ w ∈ N, depInputs g w ⊆ B ∪ depInputs g v)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hmarg : marginal (outputDist g) N = pi (fun _ : N => biasedBit γ hγ0.le hγ1.le))
    {s : ℕ} (hs : 3 ≤ s ∨ (2 ≤ s ∧ γ ≠ 1 / 2)) :
    ∃ (σ : B → Bool) (lam lam' : depInputs g v → Bool),
      (∑ w ∈ N, (g (fun j => if hB : j ∈ B then σ ⟨j, hB⟩ else
          if hI : j ∈ depInputs g v then lam ⟨j, hI⟩ else false) w).toNat) % s ≠
      (∑ w ∈ N, (g (fun j => if hB : j ∈ B then σ ⟨j, hB⟩ else
          if hI : j ∈ depInputs g v then lam' ⟨j, hI⟩ else false) w).toNat) % s := by
  classical
  let I := depInputs g v
  let t : ℕ := N.card
  have ht1 : 1 ≤ t := Finset.card_pos.mpr ⟨v, hvN⟩
  let N' : Finset (Fin n) := N.erase v
  have hN'card : N'.card = t - 1 := by simp [N', t, Finset.card_erase_of_mem hvN]
  let eN : Fin (t - 1) ≃ N' := Fintype.equivOfCardEq (by simp [hN'card])
  -- Helper to assemble a full input from `(σ : B → Bool, lam : I → Bool)`.
  let combine : (B → Bool) → (I → Bool) → BitString m := fun σ lam j =>
    if hB : j ∈ B then σ ⟨j, hB⟩ else if hI : j ∈ I then lam ⟨j, hI⟩ else false
  -- Coupling map from `(σ, lam, lam')` to `((V, Z), (V', Z'))`.
  let evalPair : (B → Bool) → (I → Bool) → Bool × BitString (t - 1) := fun σ lam =>
    (g (combine σ lam) v, fun k => g (combine σ lam) (eN k).1)
  let P : PMF ((Bool × BitString (t - 1)) × (Bool × BitString (t - 1))) :=
    (uniformOfFintype ((B → Bool) × (I → Bool) × (I → Bool))).map
      (fun u => (evalPair u.1 u.2.1, evalPair u.1 u.2.2))
  -- Equivalence between `BitString m` and `(B → Bool) × (I → Bool) × (Rest → Bool)`.
  let Rest : Finset (Fin m) := Finset.univ \ (B ∪ I)
  let eIn : BitString m ≃ ((B → Bool) × (I → Bool)) × (Rest → Bool) :=
    { toFun := fun x => ((fun j => x j.1, fun j => x j.1), fun j => x j.1)
      invFun := fun p j =>
        if hB : j ∈ B then p.1.1 ⟨j, hB⟩
        else if hI : j ∈ I then p.1.2 ⟨j, hI⟩
        else p.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simp [hB, hI]⟩⟩
      left_inv := fun x => by
        ext j; by_cases hB : j ∈ B <;> by_cases hI : j ∈ I <;> simp [hB, hI]
      right_inv := fun ⟨⟨σ, lam⟩, r⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext j; simp [j.2]
        · funext j
          have hnotB : j.1 ∉ B := Finset.disjoint_right.mp hBI j.2
          simp [hnotB, j.2]
        · funext j
          have hnot : j.1 ∉ B ∧ j.1 ∉ I := by
            have := (Finset.mem_sdiff.mp j.2).2
            simpa [Finset.mem_union] using this
          simp [hnot.1, hnot.2] }
  -- Equivalence between `(N → Bool)` and `Bool × BitString (t - 1)`.
  let eOut : (N → Bool) ≃ Bool × BitString (t - 1) :=
    { toFun := fun y => (y ⟨v, hvN⟩, fun k => y ⟨(eN k).1, Finset.mem_of_mem_erase (eN k).2⟩)
      invFun := fun p w =>
        if hw : w.1 = v then p.1
        else p.2 (eN.symm ⟨w.1, Finset.mem_erase.mpr ⟨hw, w.2⟩⟩)
      left_inv := fun y => by
        ext ⟨w, hw⟩
        by_cases hwv : w = v
        · subst hwv; simp
        · simp [hwv]
      right_inv := fun ⟨b, z⟩ => by
        refine Prod.ext (by simp) ?_
        funext k
        have hne : (eN k).1 ≠ v := (Finset.mem_erase.mp (eN k).2).1
        simp [hne] }
  -- Key property 1: `(uniformOfFintype ((B → Bool) × (I → Bool))).map (fun p => evalPair p.1 p.2)`
  -- equals `(marginal (outputDist g) N).map eOut`, which equals `biasedBit γ ⊗ biasedProduct
  -- (t-1)`.
  have heval_eq_out : ∀ x : BitString m,
      evalPair (fun j => x j.1) (fun j => x j.1) = eOut (N.restrict (g x)) := by
    intro x
    refine Prod.ext ?_ ?_
    · exact eq_of_eq_on_depInputs g (fun j hj => by
        have hnotB : j ∉ B := Finset.disjoint_right.mp hBI hj
        simp [combine, I, hnotB, hj])
    · funext k
      have hwN : (eN k).1 ∈ N := Finset.mem_of_mem_erase (eN k).2
      exact eq_of_eq_on_depInputs g (fun j hj => by
        rcases Finset.mem_union.mp (hdepN _ hwN hj) with hB | hI
        · simp [combine, hB]
        · have hnotB : j ∉ B := Finset.disjoint_right.mp hBI hI
          simp [combine, I, hnotB, hI])
  have hmarg_pair : (uniformOfFintype ((B → Bool) × (I → Bool))).map
      (fun p => evalPair p.1 p.2) =
      (biasedBit γ hγ0.le hγ1.le).bind (fun x =>
        (biasedProduct (t - 1) γ hγ0.le hγ1.le).map (fun y => (x, y))) := by
    -- First identify with `(marginal (outputDist g) N).map eOut`.
    have h1 : (uniformOfFintype ((B → Bool) × (I → Bool))).map (fun p => evalPair p.1 p.2) =
        (marginal (outputDist g) N).map eOut := by
      have hproj : (uniformOfFintype (BitString m)).map (fun x => (eIn x).1) =
          uniformOfFintype ((B → Bool) × (I → Bool)) := by
        ext p
        rw [_root_.PMF.map_apply, tsum_fintype, uniformOfFintype_apply]
        have hsum := Fintype.sum_equiv eIn
          (fun x => @ite ℝ≥0∞ (p = (eIn x).1) (Classical.propDecidable _)
            (uniformOfFintype (BitString m) x) 0)
          (fun q => if p = q.1 then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0)
          (fun x => by simp [uniformOfFintype_apply])
        rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single p]
        · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : Fintype.card (BitString m) =
              Fintype.card ((B → Bool) × (I → Bool)) * Fintype.card (Rest → Bool) := by
            rw [Fintype.card_congr eIn, Fintype.card_prod]
          rw [hcard, Nat.cast_mul,
            ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α :=
              (B → Bool) × (I → Bool))).ne')) (Or.inl (ENNReal.natCast_ne_top _)),
            mul_comm ((Fintype.card ((B → Bool) × (I → Bool)) : ℝ≥0∞)⁻¹), ← mul_assoc,
            ENNReal.mul_inv_cancel (by exact_mod_cast (Fintype.card_pos (α := Rest → Bool)).ne')
              (ENNReal.natCast_ne_top _), one_mul]
        · intro q _ hq; simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hproj, _root_.PMF.map_comp, marginal_outputDist,
        _root_.PMF.map_comp]
      congr 1; funext x
      exact heval_eq_out x
    rw [h1, hmarg]
    ext ⟨b, z⟩
    rw [_root_.PMF.map_apply, tsum_eq_single (eOut.symm (b, z)), Equiv.apply_symm_apply]
    · simp only [↓reduceIte, _root_.PMF.bind_apply, tsum_fintype]
      rw [Finset.sum_eq_single b]
      · rw [_root_.PMF.map_apply, tsum_eq_single z]
        · simp only [↓reduceIte, pi_apply, biasedProduct_apply_prod]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨v, hvN⟩ : N))]
          congr 1
          · simp [eOut]
          · refine Finset.prod_bij
              (fun w hw => eN.symm ⟨w.1, Finset.mem_erase.mpr
                ⟨fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h), w.2⟩⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun w₁ hw₁ w₂ hw₂ h => by
                have h' := eN.symm.injective h
                exact Subtype.ext (congrArg (fun x : N' => x.1) h'))
              (fun k _ => ⟨⟨(eN k).1, Finset.mem_of_mem_erase (eN k).2⟩,
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (eN k).2).1
                  (congrArg Subtype.val h), Finset.mem_univ _⟩,
                by simp⟩)
              (fun w hw => by
                have hne : w.1 ≠ v := fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h)
                simp [eOut, hne])
        · intro z' hz'; simp [Ne.symm hz']
      · intro b' _ hb'
        rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_zero (fun z' _ => by
          have : (b, z) ≠ (b', z') := fun h => hb' (congrArg Prod.fst h).symm
          simp [this]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y hy
      have hne : (b, z) ≠ eOut y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
  -- Marginal of `P` on `Prod.fst` and `Prod.snd`.
  have hP_fst : P.map Prod.fst =
      (biasedBit γ hγ0.le hγ1.le).bind (fun x =>
        (biasedProduct (t - 1) γ hγ0.le hγ1.le).map (fun y => (x, y))) := by
    rw [← hmarg_pair, show P.map Prod.fst =
      ((uniformOfFintype ((B → Bool) × (I → Bool) × (I → Bool))).map
        (fun u => (u.1, u.2.1))).map (fun p => evalPair p.1 p.2) by
      simp [P, _root_.PMF.map_comp, Function.comp_def]]
    congr 1
    ext ⟨σ, lam⟩
    rw [_root_.PMF.map_apply, tsum_fintype, uniformOfFintype_apply,
      Fintype.sum_prod_type, Finset.sum_eq_single σ]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single lam]
      · simp only [↓reduceIte, uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
        rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := B → Bool)).ne'))
            (Or.inl (ENNReal.natCast_ne_top _)),
          ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := I → Bool)).ne'))
            (Or.inl (ENNReal.natCast_ne_top _)),
          ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := B → Bool)).ne'))
            (Or.inl (ENNReal.natCast_ne_top _))]
        have hne0 : (Fintype.card (I → Bool) : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Fintype.card_pos (α := I → Bool)).ne'
        have htop : (Fintype.card (I → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        calc
          (Fintype.card (I → Bool) : ℝ≥0∞) *
              ((Fintype.card (B → Bool) : ℝ≥0∞)⁻¹ *
                ((Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹))
              = ((Fintype.card (I → Bool) : ℝ≥0∞) * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹) *
                ((Fintype.card (B → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹) := by
                ring
          _ = (Fintype.card (B → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ := by
                rw [ENNReal.mul_inv_cancel hne0 htop, one_mul]
      · intro lam' _ hlam'; refine Finset.sum_eq_zero (fun _ _ => by
          have : (σ, lam) ≠ (σ, lam') := fun h => hlam' (congrArg Prod.snd h).symm
          simp [this])
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro σ' _ hσ'; refine Finset.sum_eq_zero (fun p _ => by
        have : (σ, lam) ≠ (σ', p.1) := fun h => hσ' (congrArg Prod.fst h).symm
        simp [this])
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_snd : P.map Prod.snd =
      (biasedBit γ hγ0.le hγ1.le).bind (fun z =>
        (biasedProduct (t - 1) γ hγ0.le hγ1.le).map (fun w => (z, w))) := by
    rw [← hmarg_pair, show P.map Prod.snd =
      ((uniformOfFintype ((B → Bool) × (I → Bool) × (I → Bool))).map
        (fun u => (u.1, u.2.2))).map (fun p => evalPair p.1 p.2) by
      simp [P, _root_.PMF.map_comp, Function.comp_def]]
    congr 1
    ext ⟨σ, lam'⟩
    rw [_root_.PMF.map_apply, tsum_fintype, uniformOfFintype_apply,
      Fintype.sum_prod_type, Finset.sum_eq_single σ]
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ lam : I → Bool,
          (∑ lam2 : I → Bool,
            @ite ℝ≥0∞ ((σ, lam') = (σ, lam2)) (Classical.propDecidable _)
              (uniformOfFintype ((B → Bool) × (I → Bool) × (I → Bool)) (σ, lam, lam2)) 0) =
          ((Fintype.card ((B → Bool) × (I → Bool) × (I → Bool)) : ℝ≥0∞))⁻¹ := by
        intro lam
        rw [Finset.sum_eq_single lam']
        · simp [uniformOfFintype_apply]
        · intro lam2 _ hlam2
          have : (σ, lam') ≠ (σ, lam2) := fun h => hlam2 (congrArg Prod.snd h).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
        Nat.cast_mul]
      rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := B → Bool)).ne'))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := I → Bool)).ne'))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := B → Bool)).ne'))
          (Or.inl (ENNReal.natCast_ne_top _))]
      have hne0 : (Fintype.card (I → Bool) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := I → Bool)).ne'
      have htop : (Fintype.card (I → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      calc
        (Fintype.card (I → Bool) : ℝ≥0∞) *
            ((Fintype.card (B → Bool) : ℝ≥0∞)⁻¹ *
              ((Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹))
            = ((Fintype.card (I → Bool) : ℝ≥0∞) * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹) *
              ((Fintype.card (B → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹) := by
              ring
        _ = (Fintype.card (B → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.mul_inv_cancel hne0 htop, one_mul]
    · intro σ' _ hσ'; refine Finset.sum_eq_zero (fun p _ => by
        have : (σ, lam') ≠ (σ', p.2) := fun h => hσ' (congrArg Prod.fst h).symm
        simp [this])
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Central bit `g (combine σ lam) v` depends ONLY on `lam`!
  let centerEval : (I → Bool) → Bool := fun lam =>
    g (fun j => if hI : j ∈ I then lam ⟨j, hI⟩ else false) v
  have hcenter_eq : ∀ (σ : B → Bool) (lam : I → Bool),
      (evalPair σ lam).1 = centerEval lam := fun σ lam =>
    eq_of_eq_on_depInputs g (fun j hj => by
      have hnotB : j ∉ B := Finset.disjoint_right.mp hBI hj
      simp [combine, I, hnotB, hj])
  have hcenter_dist : (uniformOfFintype (I → Bool)).map centerEval =
      biasedBit γ hγ0.le hγ1.le := by
    have hmap_const : ∀ b' : Bool,
        (biasedProduct (t - 1) γ hγ0.le hγ1.le).map (fun _ => b') = _root_.PMF.pure b' := by
      intro b'; ext c
      rw [_root_.PMF.map_apply, _root_.PMF.pure_apply]
      by_cases hcb : c = b'
      · simp only [hcb, ↓reduceIte, _root_.PMF.tsum_coe]
      · simp [hcb]
    have h1 : (P.map Prod.fst).map Prod.fst = biasedBit γ hγ0.le hγ1.le := by
      rw [hP_fst, _root_.PMF.map_bind]
      ext b
      rw [_root_.PMF.bind_apply, tsum_fintype, Finset.sum_eq_single b]
      · simp only [_root_.PMF.map_comp, Function.comp_def, hmap_const,
          _root_.PMF.pure_apply_self, mul_one]
      · intro b' _ hb'
        simp [_root_.PMF.map_comp, Function.comp_def, hmap_const,
          _root_.PMF.pure_apply_of_ne _ _ (Ne.symm hb')]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← h1]
    ext b
    rw [_root_.PMF.map_comp, _root_.PMF.map_comp, _root_.PMF.map_apply, _root_.PMF.map_apply,
      tsum_fintype, tsum_fintype]
    simp only [Function.comp_apply, hcenter_eq]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ σ : B → Bool,
        (∑ p : (I → Bool) × (I → Bool),
          if b = centerEval p.1 then
            uniformOfFintype ((B → Bool) × (I → Bool) × (I → Bool)) (σ, p) else 0) =
        ((Fintype.card (B → Bool) : ℝ≥0∞))⁻¹ *
          ∑ lam : I → Bool,
            if b = centerEval lam then uniformOfFintype (I → Bool) lam else 0 := by
      intro σ
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun lam _ => ?_)
      simp only [uniformOfFintype_apply]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases hb : b = centerEval lam
      · simp only [hb, ↓reduceIte, Fintype.card_prod, Nat.cast_mul]
        rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := B → Bool)).ne'))
            (Or.inl (ENNReal.natCast_ne_top _)),
          ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := I → Bool)).ne'))
            (Or.inl (ENNReal.natCast_ne_top _))]
        have hne0 : (Fintype.card (I → Bool) : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Fintype.card_pos (α := I → Bool)).ne'
        have htop : (Fintype.card (I → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        calc
          (Fintype.card (I → Bool) : ℝ≥0∞) *
              ((Fintype.card (B → Bool) : ℝ≥0∞)⁻¹ *
                ((Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹))
              = ((Fintype.card (I → Bool) : ℝ≥0∞) * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹) *
                ((Fintype.card (B → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹) := by
                ring
          _ = (Fintype.card (B → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ := by
                rw [ENNReal.mul_inv_cancel hne0 htop, one_mul]
      · simp [hb]
    symm
    trans (∑ _σ : B → Bool, ((Fintype.card (B → Bool) : ℝ≥0∞))⁻¹ *
        ∑ lam : I → Bool,
          if b = centerEval lam then uniformOfFintype (I → Bool) lam else 0)
    · exact Finset.sum_congr rfl (fun σ _ => hinner σ)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by exact_mod_cast (Fintype.card_pos (α := B → Bool)).ne')
          (ENNReal.natCast_ne_top _), one_mul]
      exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
  -- Independence of `X = centerEval lam` from `(Z, W) = evalPair σ lam'` (and symmetrically).
  have hX_indep : ∀ (x : Bool) (zw : Bool × BitString (t - 1)),
      (P.map (fun p => (p.1.1, p.2)) (x, zw)).toReal =
        (biasedBit γ hγ0.le hγ1.le x).toReal * (P.map Prod.snd zw).toReal := by
    intro x zw
    rw [← hcenter_dist]
    have hprod_eq : P.map (fun p => (p.1.1, p.2)) (x, zw) =
        ((uniformOfFintype (I → Bool)).map centerEval x) * (P.map Prod.snd zw) := by
      have h1 : P.map (fun p => (p.1.1, p.2)) =
          (uniformOfFintype ((B → Bool) × (I → Bool) × (I → Bool))).map
            (fun u => (centerEval u.2.1, evalPair u.1 u.2.2)) := by
        rw [show P = _ from rfl, _root_.PMF.map_comp]
        congr 1; funext u; exact Prod.ext (hcenter_eq u.1 u.2.1) rfl
      rw [h1, _root_.PMF.map_apply, _root_.PMF.map_apply, show P.map Prod.snd =
        (uniformOfFintype ((B → Bool) × (I → Bool))).map (fun p => evalPair p.1 p.2) by
        rw [hP_snd, ← hmarg_pair], _root_.PMF.map_apply, tsum_fintype, tsum_fintype, tsum_fintype]
      rw [Fintype.sum_prod_type]
      have hfactor : ∀ σ : B → Bool,
          (∑ p : (I → Bool) × (I → Bool),
            @ite ℝ≥0∞ ((x, zw) = (centerEval p.1, evalPair σ p.2)) (Classical.propDecidable _)
              (uniformOfFintype ((B → Bool) × (I → Bool) × (I → Bool)) (σ, p)) 0) =
          (∑ lam : I → Bool,
            @ite ℝ≥0∞ (x = centerEval lam) (Classical.propDecidable _)
              (uniformOfFintype (I → Bool) lam) 0) *
          (∑ lam' : I → Bool,
            @ite ℝ≥0∞ (zw = evalPair σ lam') (Classical.propDecidable _)
              (uniformOfFintype ((B → Bool) × (I → Bool)) (σ, lam')) 0) := by
        intro σ
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun lam _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun lam' _ => ?_)
        by_cases hx : x = centerEval lam
        · by_cases hzw : zw = evalPair σ lam'
          · simp only [hx, hzw, ↓reduceIte, uniformOfFintype_apply, Fintype.card_prod,
              Nat.cast_mul]
            rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := B → Bool)).ne'))
                (Or.inl (ENNReal.natCast_ne_top _)),
              ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := I → Bool)).ne'))
                (Or.inl (ENNReal.natCast_ne_top _)),
              ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := B → Bool)).ne'))
                (Or.inl (ENNReal.natCast_ne_top _))]
            ring
          · simp [hx, hzw]
        · have hne : (x, zw) ≠ (centerEval lam, evalPair σ lam') :=
            fun h => hx (congrArg Prod.fst h)
          simp [hx, hne]
      simp_rw [hfactor, ← Finset.mul_sum, Fintype.sum_prod_type]
    rw [hprod_eq, ENNReal.toReal_mul]
  have hZ_indep : ∀ (z : Bool) (xy : Bool × BitString (t - 1)),
      (P.map (fun p => (p.2.1, p.1)) (z, xy)).toReal =
        (biasedBit γ hγ0.le hγ1.le z).toReal * (P.map Prod.fst xy).toReal := by
    intro z xy
    rw [← hcenter_dist]
    have hprod_eq : P.map (fun p => (p.2.1, p.1)) (z, xy) =
        ((uniformOfFintype (I → Bool)).map centerEval z) * (P.map Prod.fst xy) := by
      have h1 : P.map (fun p => (p.2.1, p.1)) =
          (uniformOfFintype ((B → Bool) × (I → Bool) × (I → Bool))).map
            (fun u => (centerEval u.2.2, evalPair u.1 u.2.1)) := by
        rw [show P = _ from rfl, _root_.PMF.map_comp]
        congr 1; funext u; exact Prod.ext (hcenter_eq u.1 u.2.2) rfl
      rw [h1, _root_.PMF.map_apply, _root_.PMF.map_apply, show P.map Prod.fst =
        (uniformOfFintype ((B → Bool) × (I → Bool))).map (fun p => evalPair p.1 p.2) by
        rw [hP_fst, ← hmarg_pair], _root_.PMF.map_apply, tsum_fintype, tsum_fintype, tsum_fintype]
      rw [Fintype.sum_prod_type]
      have hfactor : ∀ σ : B → Bool,
          (∑ p : (I → Bool) × (I → Bool),
            @ite ℝ≥0∞ ((z, xy) = (centerEval p.2, evalPair σ p.1)) (Classical.propDecidable _)
              (uniformOfFintype ((B → Bool) × (I → Bool) × (I → Bool)) (σ, p)) 0) =
          (∑ lam' : I → Bool,
            @ite ℝ≥0∞ (z = centerEval lam') (Classical.propDecidable _)
              (uniformOfFintype (I → Bool) lam') 0) *
          (∑ lam : I → Bool,
            @ite ℝ≥0∞ (xy = evalPair σ lam) (Classical.propDecidable _)
              (uniformOfFintype ((B → Bool) × (I → Bool)) (σ, lam)) 0) := by
        intro σ
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun lam' _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun lam _ => ?_)
        by_cases hz : z = centerEval lam'
        · by_cases hxy : xy = evalPair σ lam
          · simp only [hz, hxy, ↓reduceIte, uniformOfFintype_apply, Fintype.card_prod,
              Nat.cast_mul]
            rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := B → Bool)).ne'))
                (Or.inl (ENNReal.natCast_ne_top _)),
              ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := I → Bool)).ne'))
                (Or.inl (ENNReal.natCast_ne_top _)),
              ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := B → Bool)).ne'))
                (Or.inl (ENNReal.natCast_ne_top _))]
            ring
          · simp [hz, hxy]
        · have hne : (z, xy) ≠ (centerEval lam', evalPair σ lam) :=
            fun h => hz (congrArg Prod.fst h)
          simp [hz, hne]
      simp_rw [hfactor, ← Finset.mul_sum, Fintype.sum_prod_type]
    rw [hprod_eq, ENNReal.toReal_mul]
  -- Apply Lemma 3.7 (`anticoncentration_after_coupling_all`)!
  have hq : min 3 (t + 1) ≤ s ∨ (2 ≤ s ∧ γ ≠ 1 / 2) := by
    rcases hs with h3 | ⟨h2, hne⟩
    · exact Or.inl (le_trans (min_le_left _ _) h3)
    · exact Or.inr ⟨h2, hne⟩
  have hlt1 := anticoncentration_after_coupling_all ht1 hγ0 hγ1 hq P hP_fst hP_snd hX_indep hZ_indep
  -- Therefore some `(σ, lam, lam')` has incongruent neighborhood weights mod `s`!
  have hwt_eq : ∀ (σ : B → Bool) (lam : I → Bool),
      (evalPair σ lam).1.toNat + weight (evalPair σ lam).2 =
      ∑ w ∈ N, (g (combine σ lam) w).toNat := by
    intro σ lam
    simp only [evalPair, weight_eq_sum_toNat]
    rw [← Finset.add_sum_erase N _ hvN]
    congr 1
    refine Finset.sum_bij (fun k _ => (eN k).1) (fun k _ => (eN k).2)
      (fun k₁ _ k₂ _ h => eN.injective (Subtype.ext h))
      (fun w hw => ⟨eN.symm ⟨w, hw⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  by_contra hall
  push Not at hall
  have hprob1 : (P.toOuterMeasure {p | (p.1.1.toNat + weight p.1.2) % s =
      (p.2.1.toNat + weight p.2.2) % s}).toReal = 1 := by
    rw [show P = _ from rfl, _root_.PMF.toOuterMeasure_map_apply]
    have huniv : ((fun u : (B → Bool) × (I → Bool) × (I → Bool) =>
        (evalPair u.1 u.2.1, evalPair u.1 u.2.2)) ⁻¹'
        {p | (p.1.1.toNat + weight p.1.2) % s = (p.2.1.toNat + weight p.2.2) % s}) = Set.univ := by
      ext ⟨σ, lam, lam'⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hwt_eq σ lam, hwt_eq σ lam']
      exact hall σ lam lam'
    rw [huniv, toOuterMeasure_apply_toReal]
    have hsum1 := _root_.PMF.tsum_coe
      (uniformOfFintype ((B → Bool) × (I → Bool) × (I → Bool)))
    rw [tsum_fintype] at hsum1
    have h' := congrArg ENNReal.toReal hsum1
    rw [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
    simpa using h'
  linarith

/-! ### Proposition 3.8 (`prop:continuity`): Mixture decomposition into `E` and `W` -/

/-- Helper: for a function `g` and pairwise non-adjacent neighborhoods `{N v : v ∈ R}`, the
projection `x ↦ (fun v : R => (N v).restrict (g x))` has a product distribution under
`outputDist g`. -/
theorem map_blocks_outputDist_isProduct {m n : ℕ}
    (g : BitString m → BitString n) (R : Finset (Fin n)) (N : Fin n → Finset (Fin n))
    (hdisj_in : ∀ u ∈ R, ∀ v ∈ R, u ≠ v →
      Disjoint ((N u).biUnion (depInputs g)) ((N v).biUnion (depInputs g))) :
    IsProductDist ((outputDist g).map (fun y (v : R) => (N v.1).restrict y)) := by
  classical
  let D : R → Finset (Fin m) := fun v => (N v.1).biUnion (depInputs g)
  let Rest : Finset (Fin m) := Finset.univ \ Finset.univ.biUnion D
  let e : BitString m ≃ (∀ v : R, D v → Bool) × (Rest → Bool) :=
    { toFun := fun x => (fun v j => x j.1, fun j => x j.1)
      invFun := fun p j =>
        if h : ∃ v : R, j ∈ D v then p.1 (Classical.choose h) ⟨j, Classical.choose_spec h⟩
        else p.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by
          rw [Finset.mem_biUnion]; rintro ⟨v, _, hjv⟩; exact h ⟨v, hjv⟩⟩⟩
      left_inv := fun x => by
        ext j; by_cases h : ∃ v : R, j ∈ D v <;> simp [h]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · funext v j
          have hex : ∃ u : R, j.1 ∈ D u := ⟨v, j.2⟩
          have hch : Classical.choose hex = v := by
            by_contra hne
            have hne1 : (Classical.choose hex).1 ≠ v.1 := fun h => hne (Subtype.ext h)
            exact Finset.disjoint_left.mp
              (hdisj_in _ (Classical.choose hex).2 _ v.2 hne1) (Classical.choose_spec hex) j.2
          simp only [hex, ↓reduceDIte]
          have hdep : ∀ (u : R) (hu : j.1 ∈ D u), u = v → a u ⟨j.1, hu⟩ = a v j := by
            rintro u hu rfl; rfl
          exact hdep (Classical.choose hex) (Classical.choose_spec hex) hch
        · funext j
          have hnot : ¬∃ u : R, j.1 ∈ D u := by
            rintro ⟨u, hu⟩
            exact (Finset.mem_sdiff.mp j.2).2 (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩)
          simp [hnot] }
  let evalV : ∀ v : R, (D v → Bool) → (N v.1 → Bool) := fun v a w =>
    g (fun j => if h : j ∈ D v then a ⟨j, h⟩ else false) w.1
  have heval_eq : ∀ (x : BitString m) (v : R),
      (N v.1).restrict (g x) = evalV v (fun j => x j.1) := fun x v => by
    ext w
    exact eq_of_eq_on_depInputs g (fun j hj => by
      have hjD : j ∈ D v := Finset.mem_biUnion.mpr ⟨w.1, w.2, hj⟩
      simp [hjD])
  have hcoord : ∀ (v : R) (z : N v.1 → Bool),
      coordMarginal ((outputDist g).map (fun y (u : R) => (N u.1).restrict y)) v z =
        ((Finset.univ.filter (fun a : D v → Bool => evalV v a = z)).card : ℝ≥0∞) *
          ((Fintype.card (D v → Bool) : ℝ≥0∞))⁻¹ := by
    intro v z
    have hcomp : coordMarginal ((outputDist g).map (fun y (u : R) => (N u.1).restrict y)) v =
        (uniformOfFintype (BitString m)).map (fun x => evalV v (fun j => x j.1)) := by
      rw [coordMarginal_map, outputDist_map]
      congr 1; funext x; exact heval_eq x v
    rw [hcomp, _root_.PMF.map_apply, tsum_fintype]
    let eV : BitString m ≃ (D v → Bool) × ({j : Fin m // j ∉ D v} → Bool) :=
      { toFun := fun x => (fun j => x j.1, fun j => x j.1)
        invFun := fun p j => if h : j ∈ D v then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
        left_inv := fun x => by ext j; by_cases h : j ∈ D v <;> simp [h]
        right_inv := fun ⟨a, c⟩ => by refine Prod.ext ?_ ?_ <;> (funext j; simp [j.2]) }
    have hsum := Fintype.sum_equiv eV
      (fun x => @ite ℝ≥0∞ (z = evalV v (fun j => x j.1)) (Classical.propDecidable _)
        (uniformOfFintype (BitString m) x) 0)
      (fun p => if z = evalV v p.1 then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0)
      (fun x => by simp [eV, uniformOfFintype_apply])
    rw [hsum, Fintype.sum_prod_type]
    have hcard_prod : Fintype.card (BitString m) =
        Fintype.card (D v → Bool) * Fintype.card ({j : Fin m // j ∉ D v} → Bool) := by
      rw [Fintype.card_congr eV, Fintype.card_prod]
    have hinner : ∀ a : D v → Bool,
        (∑ _c : {j : Fin m // j ∉ D v} → Bool,
          if z = evalV v a then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0) =
        if evalV v a = z then ((Fintype.card (D v → Bool) : ℝ≥0∞))⁻¹ else 0 := by
      intro a
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases h : evalV v a = z
      · simp only [h, ↓reduceIte, hcard_prod, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := D v → Bool)).ne'))
            (Or.inl (ENNReal.natCast_ne_top _))]
        rw [mul_comm ((Fintype.card (D v → Bool) : ℝ≥0∞)⁻¹), ← mul_assoc,
          ENNReal.mul_inv_cancel
            (by exact_mod_cast (Fintype.card_pos (α := {j : Fin m // j ∉ D v} → Bool)).ne')
            (ENNReal.natCast_ne_top _), one_mul]
      · simp [h, Ne.symm h]
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [isProductDist_iff]
  ext z
  rw [pi_apply]
  simp_rw [hcoord, Finset.prod_mul_distrib]
  rw [outputDist_map, _root_.PMF.map_apply, tsum_fintype]
  have hsum : (∑ x : BitString m,
        @ite ℝ≥0∞ (z = fun v : R => (N v.1).restrict (g x)) (Classical.propDecidable _)
          (uniformOfFintype (BitString m) x) 0) =
      ∑ p : (∀ v : R, D v → Bool) × (Rest → Bool),
        if z = fun v => evalV v (p.1 v) then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0 := by
    refine Fintype.sum_equiv e _ _ (fun x => ?_)
    have hres : (fun v : R => (N v.1).restrict (g x)) = fun v => evalV v (fun j => x j.1) :=
      funext (heval_eq x)
    simp only [e, Equiv.coe_fn_mk, uniformOfFintype_apply, hres]
  simp only [Function.comp_apply]
  rw [hsum, Fintype.sum_prod_type]
  have hcard_e : Fintype.card (BitString m) =
      (∏ v : R, Fintype.card (D v → Bool)) * Fintype.card (Rest → Bool) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi]
  have hinner : ∀ a : ∀ v : R, D v → Bool,
      (∑ _b : Rest → Bool,
        if z = fun v => evalV v (a v) then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0) =
      (∏ v : R, if evalV v (a v) = z v then (1 : ℝ≥0∞) else 0) *
        (∏ v : R, ((Fintype.card (D v → Bool) : ℝ≥0∞))⁻¹) := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hiff : (z = fun v => evalV v (a v)) ↔ ∀ v : R, evalV v (a v) = z v := by
      simp [funext_iff, eq_comm]
    by_cases h : ∀ v : R, evalV v (a v) = z v
    · have hprod1 : (∏ v : R, if evalV v (a v) = z v then (1 : ℝ≥0∞) else 0) = 1 :=
        Finset.prod_eq_one (fun v _ => by simp [h v])
      rw [ite_eq_left_iff.mpr (fun hc => absurd (hiff.mpr h) hc), hprod1, one_mul, hcard_e,
        Nat.cast_mul, Nat.cast_prod]
      have hne0_p : (∏ v : R, (Fintype.card (D v → Bool) : ℝ≥0∞)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro v _; exact_mod_cast (Fintype.card_pos (α := D v → Bool)).ne'
      have htop_p : (∏ v : R, (Fintype.card (D v → Bool) : ℝ≥0∞)) ≠ ⊤ :=
        ENNReal.prod_ne_top (fun v _ => ENNReal.natCast_ne_top _)
      rw [ENNReal.mul_inv (Or.inl hne0_p) (Or.inl htop_p),
        mul_comm ((∏ v : R, (Fintype.card (D v → Bool) : ℝ≥0∞))⁻¹), ← mul_assoc,
        ENNReal.mul_inv_cancel (by exact_mod_cast (Fintype.card_pos (α := Rest → Bool)).ne')
          (ENNReal.natCast_ne_top _), one_mul, ENNReal.prod_inv_distrib]
      intro _ _ _ _ _; exact Or.inr (ENNReal.natCast_ne_top _)
    · have hprod0 : (∏ v : R, if evalV v (a v) = z v then (1 : ℝ≥0∞) else 0) = 0 := by
        push Not at h; obtain ⟨v₀, hv₀⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])
      rw [ite_eq_right_iff.mpr (fun hc => absurd (hiff.mp hc) h), hprod0, zero_mul, mul_zero]
  simp_rw [hinner, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun v a => if evalV v a = z v then (1 : ℝ≥0∞) else 0)]
  congr 1
  refine Finset.prod_congr rfl (fun v _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Helper: block projection of `biasedProduct n γ` onto pairwise disjoint blocks `{N v : v ∈ R}`
is a product distribution `pi (fun v => pi (fun _ : N v => biasedBit γ))`. -/
theorem map_blocks_biasedProduct_eq_pi {ι : Type*} {n : ℕ}
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (R : Finset ι) (N : ι → Finset (Fin n))
    (hdisj : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → Disjoint (N u) (N v)) :
    (biasedProduct n γ h0 h1).map (fun y (v : R) => (N v.1).restrict y) =
      pi (fun v : R => pi (fun _ : N v.1 => biasedBit γ h0 h1)) := by
  classical
  let U : Finset (Fin n) := R.biUnion N
  let e : BitString n ≃ (∀ v : R, N v.1 → Bool) × ({j : Fin n // j ∉ U} → Bool) :=
    { toFun := fun y => (fun v w => y w.1, fun j => y j.1)
      invFun := fun p j =>
        if h : ∃ v : R, j ∈ N v.1 then p.1 (Classical.choose h) ⟨j, Classical.choose_spec h⟩
        else p.2 ⟨j, fun hjU => by
          obtain ⟨v, hvR, hjv⟩ := Finset.mem_biUnion.mp hjU
          exact h ⟨⟨v, hvR⟩, hjv⟩⟩
      left_inv := fun y => by ext j; by_cases h : ∃ v : R, j ∈ N v.1 <;> simp [h]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · funext v w
          have hex : ∃ u : R, w.1 ∈ N u.1 := ⟨v, w.2⟩
          have hch : Classical.choose hex = v := by
            by_contra hne
            have hne1 : (Classical.choose hex).1 ≠ v.1 := fun h => hne (Subtype.ext h)
            exact Finset.disjoint_left.mp (hdisj _ (Classical.choose hex).2 _ v.2 hne1)
              (Classical.choose_spec hex) w.2
          simp only [hex, ↓reduceDIte]
          have hdep : ∀ (u : R) (hu : w.1 ∈ N u.1), u = v → a u ⟨w.1, hu⟩ = a v w := by
            rintro u hu rfl; rfl
          exact hdep (Classical.choose hex) (Classical.choose_spec hex) hch
        · funext j
          have hnot : ¬∃ u : R, j.1 ∈ N u.1 := by
            rintro ⟨u, hu⟩; exact j.2 (Finset.mem_biUnion.mpr ⟨u.1, u.2, hu⟩)
          simp [hnot] }
  ext z
  rw [_root_.PMF.map_apply, tsum_fintype, pi_apply]
  have hsum : (∑ y : BitString n,
        @ite ℝ≥0∞ (z = fun v : R => (N v.1).restrict y) (Classical.propDecidable _)
          (biasedProduct n γ h0 h1 y) 0) =
      ∑ p : (∀ v : R, N v.1 → Bool) × ({j : Fin n // j ∉ U} → Bool),
        if z = p.1 then biasedProduct n γ h0 h1 (e.symm p) else 0 := by
    refine Fintype.sum_equiv e _ _ (fun y => ?_)
    rw [Equiv.symm_apply_apply]
    have heq : (fun v : R => (N v.1).restrict y) = (e y).1 := rfl
    rw [heq]
    split_ifs <;> rfl
  rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single z]
  · simp only [↓reduceIte]
    have hsplit : ∀ b : {j : Fin n // j ∉ U} → Bool,
        biasedProduct n γ h0 h1 (e.symm (z, b)) =
        (∏ v : R, pi (fun _ : N v.1 => biasedBit γ h0 h1) (z v)) *
        (∏ j : {j : Fin n // j ∉ U}, biasedBit γ h0 h1 (b j)) := by
      intro b
      rw [biasedProduct_apply_prod,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j ∈ U)]
      congr 1
      · have hfiltU : Finset.univ.filter (fun j : Fin n => j ∈ U) = U := by ext j; simp
        rw [hfiltU]
        have hprod_U : ∏ j ∈ U, biasedBit γ h0 h1 (e.symm (z, b) j) =
            ∏ v ∈ R, ∏ j ∈ N v, biasedBit γ h0 h1 (e.symm (z, b) j) :=
          Finset.prod_biUnion (fun u hu v hv hne => hdisj u hu v hv hne)
        rw [hprod_U, ← Finset.prod_attach (s := R)]
        refine Finset.prod_congr rfl (fun v _ => ?_)
        rw [pi_apply]
        refine Finset.prod_bij (fun j hj => ⟨j, hj⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ => ⟨j, hj, rfl⟩) (fun j hj => ?_)
        have hex : ∃ u : R, j ∈ N u.1 := ⟨v, hj⟩
        have hch : Classical.choose hex = v := by
          by_contra hne
          have hne1 : (Classical.choose hex).1 ≠ v.1 := fun h => hne (Subtype.ext h)
          exact Finset.disjoint_left.mp (hdisj _ (Classical.choose hex).2 _ v.2 hne1)
            (Classical.choose_spec hex) hj
        simp only [e, Equiv.coe_fn_symm_mk, hex, ↓reduceDIte]
        have hdep : ∀ (u : R) (hu : j ∈ N u.1), u = v →
            biasedBit γ h0 h1 (z u ⟨j, hu⟩) = biasedBit γ h0 h1 (z v ⟨j, hj⟩) := by
          rintro u hu rfl; rfl
        exact hdep (Classical.choose hex) (Classical.choose_spec hex) hch
      · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
          (fun j hj => ?_)
        have hnot : ¬∃ u : R, j ∈ N u.1 := by
          rintro ⟨u, hu⟩
          exact (Finset.mem_filter.mp hj).2 (Finset.mem_biUnion.mpr ⟨u.1, u.2, hu⟩)
        simp only [e, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
    simp_rw [hsplit, ← Finset.mul_sum, ← Fintype.prod_sum]
    have hone : ∀ _ : {j : Fin n // j ∉ U}, ∑ a : Bool, biasedBit γ h0 h1 a = 1 :=
      fun _ => by simpa [tsum_fintype] using _root_.PMF.tsum_coe (biasedBit γ h0 h1)
    rw [Finset.prod_eq_one (fun j _ => hone j), mul_one]
  · intro z' _ hz'; simp [Ne.symm hz']
  · intro h; exact absurd (Finset.mem_univ _) h


end

end Papers.arxiv_2511_14127
