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

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Papers.arxiv_2511_14127.Defs
public import Papers.arxiv_2511_14127.Hypergraph
public import Papers.arxiv_2511_14127.RemovingInfluences

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.Prelim
import Papers.arxiv_2511_14127.WeightCoupling

/-!
# Dyadic Weight Concentration After Conditioning and Slice Marginals (Section 3.1)

This module formalizes Lemma 3.5 (`lem:dyadic_weight_after_cond`) together with the low-degree
membership, slice-uniform to biased-product marginal TVD, and granularity lower-bound lemmas needed
for Proposition 3.1 (`prop:independence_after_cond`), unconditionally under standard Lean axioms.

## Main results

- `dyadic_weight_after_cond`: Lemma 3.5 (`lem:dyadic_weight_after_cond`), sharp non-asymptotic form,
  plus `dyadic_weight_after_cond_needs_n_dep_eps` witnessing that a pure `poly(ε)` bound requires
  either the `+ 2^(O(d A)) e^(-n^0.9)` term or `n` large in terms of `ε`.
- `mem_lowDegree_of_depends_on`: functions of `≤ k` coordinates lie in `lowDegree ℝ (Fin m) k`.
- `dist_marginal_sliceUniform_biasedProduct_le`: TVD bound between the `T`-marginal of
  `sliceUniform n w` and `U_γ^|T|`.
- `dist_marginal_ge_granularity`: `2^(-k d)` granularity lower bound on TVD of `d`-local marginals.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-- Lemma 3.5 (`lem:dyadic_weight_after_cond`), sharp non-asymptotic form:
conditioning on `S = highDegInputs f A` (`A ≥ 2^(100 d)`), for every `ρ : S → Bool` there exists
`a_ρ : Fin (2^d + 1)` such that
`Pr[||f(x, ρ)| / n - a_ρ / 2^d| ≥ n^(-1/(800 d))] ≤ (1 + 2^(20 d)) * 2^|S| * C₀ * (ε + e^(-n^0.9))`.
Whenever `e^(-n^0.9) ≤ ε` and `ε < 2^(-c d A)`, the RHS is `≤ √ε` (`poly(ε)`). -/
theorem dyadic_weight_after_cond {m n d : ℕ} (hd : 1 ≤ d)
    {A : ℝ} (hA : (2 : ℝ) ^ (100 * d) ≤ A)
    {f : BitString m → BitString n} (hf : IsLocal d f)
    {D : PMF (BitString n)} (hD : IsSymmetric D) {ε : ℝ} (hε : dist (outputDist f) D ≤ ε)
    (hn : 2 ^ (40000 * d ^ 2) ≤ n)
    (hε_small : 4 * dyadicWeightEpsConst * (2 : ℝ) ^ (d * Nat.ceil A) *
        (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) < 1)
    (ρ : highDegInputs f A → Bool) :
    ∃ a : Fin (2 ^ d + 1),
      ((outputDist (restrictFuncSub f (highDegInputs f A) ρ)).toOuterMeasure
        {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}).toReal ≤
      (1 + (2 : ℝ) ^ (20 * d)) * (2 : ℝ) ^ (highDegInputs f A).card *
        dyadicWeightEpsConst * (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) := by
  classical
  let S := highDegInputs f A
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hS_card : (S.card : ℝ) ≤ (d : ℝ) * A := card_highDegInputs_le hn1 hf hA_pos
  have hS_le_ceil : S.card ≤ d * Nat.ceil A := by
    have h1 : (S.card : ℝ) ≤ ((d * Nat.ceil A : ℕ) : ℝ) := by
      push_cast
      exact le_trans hS_card (mul_le_mul_of_nonneg_left (Nat.le_ceil A) (Nat.cast_nonneg _))
    exact_mod_cast h1
  let fρ : BitString m → BitString n := restrictFuncSub f S ρ
  have hfρ_local : IsLocal d fρ := isLocal_restrictFuncSub hf S ρ
  have hfρ_deg : ∀ j : Fin m, ((depOutputs fρ j).card : ℝ) ≤ (n : ℝ) / A := by
    intro j
    by_cases hj : j ∈ S
    · have hempty : depOutputs fρ j = ∅ := by
        rw [show fρ = restrictFunc f S _ from restrictFuncSub_eq_restrictFunc f S ρ]
        exact depOutputs_restrictFunc_eq_empty f S _ hj
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hlt : ((depOutputs f j).card : ℝ) < (n : ℝ) / A := by
        simp only [S, mem_highDegInputs_iff, not_le] at hj
        exact hj
      have hsub : depOutputs fρ j ⊆ depOutputs f j := by
        rw [show fρ = restrictFunc f S _ from restrictFuncSub_eq_restrictFunc f S ρ]
        exact depOutputs_restrictFunc_subset f S _ j
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hlt.le
  -- Factor `fρ` onto the `m' = |Sᶜ|` active inputs so Claim 5 applies cleanly.
  have hdeg_100 : ∀ j : Fin m, ((depOutputs fρ j).card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (100 * d) :=
    fun j => le_trans (hfρ_deg j) (div_le_div_of_nonneg_left hn_pos.le (by positivity) hA)
  -- `n^(-1/(800 d)) ≤ 2^(-50 d)` from `n ≥ 2^(40000 d^2)`.
  have hthresh_le : ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤ 1 / (2 : ℝ) ^ (50 * d) := by
    rw [← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hbase : (2 : ℝ) ^ (50 * d) = ((2 : ℝ) ^ (40000 * d ^ 2)) ^ (1 / (800 * (d : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      have hdne : (d : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hbase]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by positivity)
  -- Chebyshev (`eq:lem:dyadic_weight_after_cond_2`) around `p = E[|fρ(x)|] / n`.
  let p : ℝ := (𝔼 x : BitString m, (weight (fρ x) : ℝ)) / (n : ℝ)
  have hcheb : ((uniformOfFintype (BitString m)).toOuterMeasure
      {x | 1 / (2 : ℝ) ^ (30 * d) < |(weight (fρ x) : ℝ) / (n : ℝ) - p|}).toReal ≤ 1 / 4 :=
    weight_mean_dev_le_quarter hd hn1 hfρ_local hA hfρ_deg
  -- Claim 2 (`clm:lem:dyadic_weight_after_cond_2`).
  have hclaim2 : ((outputDist fρ).toOuterMeasure
      {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
        binRepErr ((weight y : ℝ) / (n : ℝ)) d}).toReal ≤
      (2 : ℝ) ^ S.card * dyadicWeightEpsConst *
        (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) := by
    have h1 := toOuterMeasure_restrictFuncSub_le f S ρ
      {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤ binRepErr ((weight y : ℝ) / (n : ℝ)) d}
    have h2 := dyadic_weight_eps hd hn1 hf hD hε
    calc
      _ ≤ (2 : ℝ) ^ S.card * (dyadicWeightEpsConst * (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))))) :=
            le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  -- Claim 1 (`clm:lem:dyadic_weight_after_cond_1`): `binRepErr p d ≤ 2 / 2^(30 d)`.
  have hclaim1 : binRepErr p d ≤ 2 / (2 : ℝ) ^ (30 * d) := by
    by_contra hgt
    push Not at hgt
    have hsub : {x : BitString m | |(weight (fρ x) : ℝ) / (n : ℝ) - p| ≤ 1 / (2 : ℝ) ^ (30 * d)} ⊆
        fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          binRepErr ((weight y : ℝ) / (n : ℝ)) d} := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨b, hb⟩ := exists_binRepErr_eq ((weight (fρ x) : ℝ) / (n : ℝ)) d
      have hp_le := binRepErr_le p d b
      have htri : |p - (b : ℝ) / (2 : ℝ) ^ d| ≤
          |(weight (fρ x) : ℝ) / (n : ℝ) - p| +
          |(weight (fρ x) : ℝ) / (n : ℝ) - (b : ℝ) / (2 : ℝ) ^ d| := by
        rw [abs_sub_comm ((weight (fρ x) : ℝ) / (n : ℝ)) p]
        exact abs_sub_le _ _ _
      have herr_ge : 1 / (2 : ℝ) ^ (30 * d) < binRepErr ((weight (fρ x) : ℝ) / (n : ℝ)) d := by
        have h2 : (2 : ℝ) / (2 : ℝ) ^ (30 * d) =
            1 / (2 : ℝ) ^ (30 * d) + 1 / (2 : ℝ) ^ (30 * d) := by ring
        linarith
      have hpow : (1 / (2 : ℝ) ^ (50 * d)) ≤ 1 / (2 : ℝ) ^ (30 * d) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith
    have hgood_p : (3 / 4 : ℝ) ≤ ((uniformOfFintype (BitString m)).toOuterMeasure
        {x | |(weight (fρ x) : ℝ) / (n : ℝ) - p| ≤ 1 / (2 : ℝ) ^ (30 * d)}).toReal := by
      have hadd : ((uniformOfFintype (BitString m)).toOuterMeasure
            {x | |(weight (fρ x) : ℝ) / (n : ℝ) - p| ≤ 1 / (2 : ℝ) ^ (30 * d)}).toReal +
          ((uniformOfFintype (BitString m)).toOuterMeasure
            {x | 1 / (2 : ℝ) ^ (30 * d) < |(weight (fρ x) : ℝ) / (n : ℝ) - p|}).toReal = 1 := by
        rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
        have h1 : ∀ x : BitString m,
            (if x ∈ ({x | |(weight (fρ x) : ℝ) / (n : ℝ) - p| ≤ 1 / (2 : ℝ) ^ (30 * d)} : Set _)
              then (uniformOfFintype (BitString m) x).toReal else 0) +
            (if x ∈ ({x | 1 / (2 : ℝ) ^ (30 * d) < |(weight (fρ x) : ℝ) / (n : ℝ) - p|} : Set _)
              then (uniformOfFintype (BitString m) x).toReal else 0) =
            (uniformOfFintype (BitString m) x).toReal := fun x => by
          simp only [Set.mem_ofPred_eq]
          by_cases h : |(weight (fρ x) : ℝ) / (n : ℝ) - p| ≤ 1 / (2 : ℝ) ^ (30 * d)
          · simp only [h, not_lt.mpr h, ↓reduceIte, add_zero]
          · simp only [h, lt_of_not_ge h, ↓reduceIte, zero_add]
        simp_rw [h1]
        have h := _root_.PMF.tsum_coe (uniformOfFintype (BitString m))
        rw [tsum_fintype] at h
        have h' := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
      linarith
    have hmap_eq : ((outputDist fρ).toOuterMeasure
        {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          binRepErr ((weight y : ℝ) / (n : ℝ)) d}).toReal =
        ((uniformOfFintype (BitString m)).toOuterMeasure
          (fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
            binRepErr ((weight y : ℝ) / (n : ℝ)) d})).toReal := by
      rw [outputDist_toOuterMeasure]
    have hmono : ((uniformOfFintype (BitString m)).toOuterMeasure
          {x | |(weight (fρ x) : ℝ) / (n : ℝ) - p| ≤ 1 / (2 : ℝ) ^ (30 * d)}).toReal ≤
        ((uniformOfFintype (BitString m)).toOuterMeasure
          (fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
            binRepErr ((weight y : ℝ) / (n : ℝ)) d})).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((uniformOfFintype (BitString m)).toOuterMeasure.mono hsub)
    have h2S_le : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ (d * Nat.ceil A) :=
      pow_le_pow_right₀ (by norm_num) hS_le_ceil
    have hε0 : 0 ≤ ε := le_trans dist_nonneg hε
    have hC0 : 0 ≤ dyadicWeightEpsConst := by linarith [dyadicWeightEpsConst_ge]
    have hbound : (2 : ℝ) ^ S.card * dyadicWeightEpsConst *
        (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) < 1 / 4 := by
      have : (2 : ℝ) ^ S.card * dyadicWeightEpsConst *
          (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) ≤
          (2 : ℝ) ^ (d * Nat.ceil A) * dyadicWeightEpsConst *
          (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) := by gcongr
      linarith
    linarith
  obtain ⟨a, ha⟩ := exists_binRepErr_eq p d
  refine ⟨a, ?_⟩
  -- Claim 3 (`clm:lem:dyadic_weight_after_cond_3`): `Pr[||fρ(x)|/n - a/2^d| > 3 / 2^(30 d)] ≤ 1/4`.
  have hclaim3 : ((uniformOfFintype (BitString m)).toOuterMeasure
      {x | 3 / (2 : ℝ) ^ (30 * d) <
        |(weight (fρ x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}).toReal ≤ 1 / 4 := by
    refine le_trans ?_ hcheb
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((uniformOfFintype (BitString m)).toOuterMeasure.mono (fun x hx => ?_))
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have htri := abs_sub_le ((weight (fρ x) : ℝ) / (n : ℝ)) p ((a : ℝ) / (2 : ℝ) ^ d)
    have h3 : (3 : ℝ) / (2 : ℝ) ^ (30 * d) =
        1 / (2 : ℝ) ^ (30 * d) + 2 / (2 : ℝ) ^ (30 * d) := by ring
    linarith
  -- Claim 5 (`clm:lem:dyadic_weight_after_cond_5`) applied to `fρ`!
  have hclaim5 := dyadic_weight_after_cond_claim5 hd hn1 hfρ_local hdeg_100 a hclaim3
  -- Notice `8^(-d) ≤ ||fρ(x)|/n - a/2^d| ≤ 4^(-d)` implies `binRepErr (|fρ(x)|/n) d ≥ 8^(-d) ≥
  -- thresh`.
  have hann_sub : {x : BitString m |
        1 / (8 : ℝ) ^ d ≤ |(weight (fρ x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ∧
        |(weight (fρ x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ 1 / (4 : ℝ) ^ d} ⊆
      fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
        binRepErr ((weight y : ℝ) / (n : ℝ)) d} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨b, hb⟩ := exists_binRepErr_eq ((weight (fρ x) : ℝ) / (n : ℝ)) d
    rw [hb]
    have h8_ge : ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤ 1 / (8 : ℝ) ^ d := by
      refine le_trans hthresh_le ?_
      have h8 : (8 : ℝ) ^ d ≤ (2 : ℝ) ^ (50 * d) := by
        have : 8 ^ d = 2 ^ (3 * d) := by rw [show 8 = 2 ^ 3 by norm_num, ← pow_mul]
        exact_mod_cast (by rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
      exact one_div_le_one_div_of_le (by positivity) h8
    by_cases hba : b = a
    · subst hba; linarith [hx.1]
    · have hsep_ab : 1 / (2 : ℝ) ^ d ≤ |(a : ℝ) / (2 : ℝ) ^ d - (b : ℝ) / (2 : ℝ) ^ d| := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hne : (a : ℕ) ≠ (b : ℕ) := fun h => hba (Fin.ext h.symm)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((a : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((b : ℕ) : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have htri := abs_sub_le ((a : ℝ) / (2 : ℝ) ^ d) ((weight (fρ x) : ℝ) / (n : ℝ))
        ((b : ℝ) / (2 : ℝ) ^ d)
      rw [abs_sub_comm ((a : ℝ) / (2 : ℝ) ^ d) ((weight (fρ x) : ℝ) / (n : ℝ))] at htri
      have h148 : 1 / (8 : ℝ) ^ d + 1 / (4 : ℝ) ^ d ≤ 1 / (2 : ℝ) ^ d := by
        have h4 : 1 / (4 : ℝ) ^ d ≤ 1 / (2 * (2 : ℝ) ^ d) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h1 : 2 * 2 ^ d ≤ 4 ^ d := by
            have : 4 ^ d = 2 ^ (2 * d) := by rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
            rw [this, show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ, mul_comm]]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast h1
        have h8 : 1 / (8 : ℝ) ^ d ≤ 1 / (2 * (2 : ℝ) ^ d) :=
          le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num)
            (by norm_num) d)) h4
        have hsum : 1 / (2 * (2 : ℝ) ^ d) + 1 / (2 * (2 : ℝ) ^ d) = 1 / (2 : ℝ) ^ d := by ring
        linarith
      linarith [hx.2]
  have hδ_le : ((uniformOfFintype (BitString m)).toOuterMeasure
      {x | 1 / (4 : ℝ) ^ d <
        |(weight (fρ x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}).toReal ≤
      (2 : ℝ) ^ (20 * d) * (2 : ℝ) ^ S.card * dyadicWeightEpsConst *
        (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) := by
    have hmap_eq : ((outputDist fρ).toOuterMeasure
        {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          binRepErr ((weight y : ℝ) / (n : ℝ)) d}).toReal =
        ((uniformOfFintype (BitString m)).toOuterMeasure
          (fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
            binRepErr ((weight y : ℝ) / (n : ℝ)) d})).toReal := by
      rw [outputDist_toOuterMeasure]
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((uniformOfFintype (BitString m)).toOuterMeasure.mono hann_sub)
    rw [← hmap_eq] at hmono
    have h1 : ((uniformOfFintype (BitString m)).toOuterMeasure
        {x | 1 / (4 : ℝ) ^ d <
          |(weight (fρ x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}).toReal /
        (2 : ℝ) ^ (20 * d) ≤
        (2 : ℝ) ^ S.card * dyadicWeightEpsConst *
          (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ)))) :=
      le_trans hclaim5 (le_trans hmono hclaim2)
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (20 * d))).mp h1
    linarith
  -- Claim 4 (`clm:lem:dyadic_weight_after_cond_4`): combine `hδ_le` and `hclaim2`.
  have hfinal_sub :
      fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
        |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|} ⊆
      fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
        binRepErr ((weight y : ℝ) / (n : ℝ)) d} ∪
      {x | 1 / (4 : ℝ) ^ d < |(weight (fρ x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    by_cases herr : ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
        binRepErr ((weight (fρ x) : ℝ) / (n : ℝ)) d
    · exact Or.inl herr
    · right
      push Not at herr
      obtain ⟨b, hb⟩ := exists_binRepErr_eq ((weight (fρ x) : ℝ) / (n : ℝ)) d
      have hba : b ≠ a := by
        intro hEq; subst hEq; linarith
      have hsep_ab : 1 / (2 : ℝ) ^ d ≤ |(a : ℝ) / (2 : ℝ) ^ d - (b : ℝ) / (2 : ℝ) ^ d| := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hne : (a : ℕ) ≠ (b : ℕ) := fun h => hba (Fin.ext h.symm)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((a : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((b : ℕ) : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have htri := abs_sub_le ((a : ℝ) / (2 : ℝ) ^ d) ((weight (fρ x) : ℝ) / (n : ℝ))
        ((b : ℝ) / (2 : ℝ) ^ d)
      rw [abs_sub_comm ((a : ℝ) / (2 : ℝ) ^ d) ((weight (fρ x) : ℝ) / (n : ℝ))] at htri
      have hgap : 1 / (4 : ℝ) ^ d + 1 / (2 : ℝ) ^ (50 * d) < 1 / (2 : ℝ) ^ d := by
        have h4 : 1 / (4 : ℝ) ^ d ≤ 1 / (2 * (2 : ℝ) ^ d) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have : 2 * 2 ^ d ≤ 4 ^ d := by
            rw [show 4 ^ d = 2 ^ (2 * d) by rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul],
              show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ, mul_comm]]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have h50 : 1 / (2 : ℝ) ^ (50 * d) < 1 / (2 * (2 : ℝ) ^ d) := by
          refine one_div_lt_one_div_of_lt (by positivity) ?_
          have : 2 * 2 ^ d < 2 ^ (50 * d) := by
            rw [show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ, mul_comm]]
            exact Nat.pow_lt_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have hsum : 1 / (2 * (2 : ℝ) ^ d) + 1 / (2 * (2 : ℝ) ^ d) = 1 / (2 : ℝ) ^ d := by ring
        linarith
      linarith
  have hunion :
      ((uniformOfFintype (BitString m)).toOuterMeasure
        (fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|})).toReal ≤
      ((uniformOfFintype (BitString m)).toOuterMeasure
        (fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          binRepErr ((weight y : ℝ) / (n : ℝ)) d})).toReal +
      ((uniformOfFintype (BitString m)).toOuterMeasure
        {x | 1 / (4 : ℝ) ^ d <
          |(weight (fρ x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}).toReal := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun x _ => ?_)
    have hnn : 0 ≤ (uniformOfFintype (BitString m) x).toReal := ENNReal.toReal_nonneg
    by_cases hx : x ∈ fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
        |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}
    · rcases hfinal_sub hx with h1 | h2
      · simp only [hx, h1, ↓reduceIte]; split_ifs <;> linarith
      · simp only [hx, h2, ↓reduceIte]; split_ifs <;> linarith
    · simp only [hx, ↓reduceIte]; split_ifs <;> linarith
  have hmap1 : ((outputDist fρ).toOuterMeasure
      {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
        |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}).toReal =
      ((uniformOfFintype (BitString m)).toOuterMeasure
        (fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|})).toReal := by
    rw [outputDist_toOuterMeasure]
  have hmap2 : ((outputDist fρ).toOuterMeasure
      {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
        binRepErr ((weight y : ℝ) / (n : ℝ)) d}).toReal =
      ((uniformOfFintype (BitString m)).toOuterMeasure
        (fρ ⁻¹' {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
          binRepErr ((weight y : ℝ) / (n : ℝ)) d})).toReal := by
    rw [outputDist_toOuterMeasure]
  change ((outputDist fρ).toOuterMeasure
      {y | ((n : ℝ) ^ (1 / (800 * (d : ℝ))))⁻¹ ≤
        |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}).toReal ≤
      (1 + (2 : ℝ) ^ (20 * d)) * (2 : ℝ) ^ S.card * dyadicWeightEpsConst *
        (ε + Real.exp (-((n : ℝ) ^ (9 / 10 : ℝ))))
  rw [hmap1]
  rw [← hmap2] at hunion
  linarith

/-- Witness for `## Formalization Notes`: for the `1`-local identity map `f = id` (`S = ∅`),
`outputDist f = U^n` is exactly symmetric (`dist = 0 ≤ ε` for arbitrarily small `ε`), yet for any
fixed `n ≥ 1` and `a ∈ {0, 1, 2}`, `Pr[||f(x)|/n - a/2| ≥ n^(-1/800)] ≥ 2^(-n)`, showing that
a pure `poly(ε)` bound in Lemma 3.5 (`lem:dyadic_weight_after_cond`) requires either adding the
`2^(O(d A)) e^(-n^0.9)` term (as in `dyadic_weight_after_cond`) or taking `n` large in `ε`. -/
theorem dyadic_weight_after_cond_needs_n_dep_eps {n : ℕ} (hn : 2 ^ 800 ≤ n) (a : Fin 3) :
    (1 : ℝ) / (2 : ℝ) ^ n ≤
      ((outputDist (id : BitString n → BitString n)).toOuterMeasure
        {y | ((n : ℝ) ^ (1 / (800 * (1 : ℝ))))⁻¹ ≤
          |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ 1|}).toReal := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hthresh : ((n : ℝ) ^ (1 / (800 * (1 : ℝ))))⁻¹ ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / (800 * (1 : ℝ))) := by
      have hpow : (2 : ℝ) = ((2 : ℝ) ^ (800 : ℕ)) ^ (1 / (800 * (1 : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hpow]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
  have hpt : ∃ x : BitString n,
      1 / 2 ≤ |(weight x : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ 1| := by
    fin_cases a
    · refine ⟨fun _ => true, ?_⟩
      have hw : weight (fun _ : Fin n => true) = n := by simp [weight_eq_sum_toNat]
      simp [hw, div_self hn_pos.ne']; norm_num
    · refine ⟨fun _ => false, ?_⟩
      have hw : weight (fun _ : Fin n => false) = 0 := by simp [weight_eq_sum_toNat]
      simp [hw]
    · refine ⟨fun _ => false, ?_⟩
      have hw : weight (fun _ : Fin n => false) = 0 := by simp [weight_eq_sum_toNat]
      simp [hw]; norm_num
  obtain ⟨x, hx⟩ := hpt
  let E : Set (BitString n) :=
    {y | ((n : ℝ) ^ (1 / (800 * (1 : ℝ))))⁻¹ ≤
      |(weight y : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ 1|}
  have hx_mem : x ∈ E := le_trans hthresh hx
  have hid : outputDist (id : BitString n → BitString n) = uniformOfFintype (BitString n) := by
    exact outputDist_id n
  rw [hid, toOuterMeasure_apply_toReal]
  have hsingle := Finset.single_le_sum
    (f := fun y : BitString n =>
      if y ∈ E then (uniformOfFintype (BitString n) y).toReal else 0)
    (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (Finset.mem_univ x)
  rw [ite_eq_left_iff.mpr (fun h => absurd hx_mem h)] at hsingle
  have hval : (uniformOfFintype (BitString n) x).toReal = (1 : ℝ) / (2 : ℝ) ^ n := by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div]
  rw [hval] at hsingle
  exact hsingle

/-! ### Proposition 3.1 (`prop:independence_after_cond`) -/

/-- Any real-valued function on `BitString m` depending only on a coordinate set `D` belongs to
`lowDegree ℝ (Fin m) D.card`. -/
theorem mem_lowDegree_of_depends_on {m : ℕ} (D : Finset (Fin m)) (h : BitString m → ℝ)
    (hdep : ∀ x y : BitString m, (∀ j ∈ D, x j = y j) → h x = h y) :
    h ∈ lowDegree ℝ (Fin m) D.card := by
  classical
  -- Express `h x = ∑ a : D → Bool, h(ext a) * ∏ j : D, (if a j then bitVal j else 1 - bitVal j)`.
  let extA : (D → Bool) → BitString m := fun a j => if hj : j ∈ D then a ⟨j, hj⟩ else false
  let indA : (D → Bool) → BitString m → ℝ := fun a x =>
    ∏ j : D, if a j then bitVal ℝ (x j.1) else 1 - bitVal ℝ (x j.1)
  have hind_eval : ∀ (a : D → Bool) (x : BitString m),
      indA a x = if (∀ j : D, x j.1 = a j) then 1 else 0 := by
    intro a x
    by_cases hall : ∀ j : D, x j.1 = a j
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
      refine Finset.prod_eq_one (fun j _ => ?_)
      rw [hall j]; cases a j <;> simp [bitVal]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
      push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      cases ha : a j₀ <;> cases hx : x j₀.1 <;> simp_all [bitVal]
  have hh_eq : h = ∑ a : D → Bool, h (extA a) • indA a := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hind_eval]
    rw [Finset.sum_eq_single (fun j : D => x j.1)]
    · have htr : ∀ j : D, x j.1 = (fun j : D => x j.1) j := fun _ => rfl
      rw [ite_eq_left_iff.mpr (fun h => absurd htr h), mul_one]
      exact hdep x (extA (fun j => x j.1)) (fun j hj => by simp [extA, hj])
    · intro a _ ha
      have hne : ¬∀ j : D, x j.1 = a j := fun hall => ha (funext (fun j => (hall j).symm))
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hh_eq]
  refine Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ ?_)
  have hprod : (∏ j : D, fun x : BitString m =>
      if a j then bitVal ℝ (x j.1) else 1 - bitVal ℝ (x j.1)) ∈
      lowDegree ℝ (Fin m) ((Finset.univ : Finset D).card * 1) := by
    refine prod_mem_lowDegree (ι := Fin m) (R := ℝ) (s := (Finset.univ : Finset D)) (a := 1)
      (f := fun j : D => fun x : BitString m =>
        if a j then bitVal ℝ (x j.1) else 1 - bitVal ℝ (x j.1)) (fun j _ => by
      cases a j
      · simpa using (show (fun x : BitString m => 1 - bitVal ℝ (x j.1)) ∈ lowDegree ℝ (Fin m) 1 from
          one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) j.1))
      · simpa using bitVal_mem_lowDegree (R := ℝ) j.1)
  have heq_ind : indA a = ∏ j : D, fun x : BitString m =>
      if a j then bitVal ℝ (x j.1) else 1 - bitVal ℝ (x j.1) := by
    ext x; simp [indA, Finset.prod_apply]
  rw [heq_ind]
  simpa [Finset.card_univ] using hprod

/-- Sequential-coupling TVD bound between the `T`-marginal of `sliceUniform n w` and the product
distribution `pi (fun _ : T => biasedBit γ)`:
`dist (marginal (sliceUniform n w) T) (pi ...) ≤ t * |w/n - γ| + t^2 / (n - t + 1)`. -/
theorem dist_marginal_sliceUniform_biasedProduct_le {n w : ℕ} (hw : w ≤ n)
    (T : Finset (Fin n)) (hTn : T.card < n)
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    dist (marginal (sliceUniform n w hw) T) (pi (fun _ : T => biasedBit γ h0 h1)) ≤
      (T.card : ℝ) * |(w : ℝ) / (n : ℝ) - γ| +
        ((T.card : ℝ) ^ 2) / ((n - T.card + 1 : ℕ) : ℝ) := by
  classical
  -- Direct pointwise comparison of hypergeometric vs binomial probabilities via induction on `T`.
  have key : ∀ (t : ℕ) {m : ℕ} (hm : t < m) (v : ℕ) (hv : v ≤ m) (U : Finset (Fin m)),
      U.card = t →
      dist (marginal (sliceUniform m v hv) U) (pi (fun _ : U => biasedBit γ h0 h1)) ≤
        (t : ℝ) * |(v : ℝ) / (m : ℝ) - γ| + (t : ℝ) ^ 2 / ((m - t + 1 : ℕ) : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro m _ v hv U hU
      have hEmpty : U = ∅ := Finset.card_eq_zero.mp hU
      subst hEmpty
      have hEq : marginal (sliceUniform m v hv) ∅ =
        pi (fun _ : (∅ : Finset (Fin m)) => biasedBit γ h0 h1) := by
        ext y
        have huniq : ∀ z : (∅ : Finset (Fin m)) → Bool, z = y :=
          fun z => funext (fun i => False.elim (Finset.notMem_empty i.1 i.2))
        have hsum1 : ∑ z : (∅ : Finset (Fin m)) → Bool, marginal (sliceUniform m v hv) ∅ z = 1 := by
          simpa [tsum_fintype] using _root_.PMF.tsum_coe (marginal (sliceUniform m v hv) ∅)
        have hsum2 : ∑ z : (∅ : Finset (Fin m)) →
          Bool, pi (fun _ : (∅ : Finset (Fin m)) => biasedBit γ h0 h1) z = 1 := by
          simp
        rw [Finset.sum_eq_single y (fun z _ hz => absurd (huniq z) hz)
          (fun h => absurd (Finset.mem_univ _) h)] at hsum1 hsum2
        rw [hsum1, hsum2]
      rw [hEq, dist_self]; simp
    | succ t ih =>
      intro m hm v hv U hU
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hUne
      let U' : Finset (Fin m) := U.erase i₀
      have hU'card : U'.card = t := by rw [Finset.card_erase_of_mem hi₀, hU]; omega
      -- Reindex `Fin m \ {i₀}` to `Fin (m - 1)` via `Fin.succAbove` or equivalence!
      let eRest : {j : Fin m // j ≠ i₀} ≃ Fin (m - 1) :=
        Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, Fintype.card_fin])
      let U_sub : Finset (Fin (m - 1)) :=
        U'.attach.image (fun j => eRest ⟨j.1, (Finset.mem_erase.mp j.2).1⟩)
      have hU_sub_card : U_sub.card = t := by
        have hinj : Function.Injective (fun j : U' => eRest ⟨j.1, (Finset.mem_erase.mp j.2).1⟩) :=
          fun a b h => Subtype.ext (congrArg (fun x : {j : Fin m // j ≠ i₀} => x.1)
            (eRest.injective h))
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hU'card]
      -- Compute the exact mixture decomposition of `marginal (sliceUniform m v hv) U` by bit `i₀`!
      have hpmf_pt : ∀ y : U → Bool,
          (marginal (sliceUniform m v hv) U y).toReal =
          if y ⟨i₀, hi₀⟩ then
            ((v : ℝ) / (m : ℝ)) *
              (if hvp : 1 ≤ v then
                (marginal (sliceUniform (m - 1) (v - 1) (by omega)) U_sub
                  (fun k => y ⟨(eRest.symm k.1).1, by
                    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp k.2
                    have : (eRest.symm k.1).1 = j.1 := by rw [← hj, Equiv.symm_apply_apply]
                    rw [this]; exact Finset.mem_of_mem_erase j.2⟩)).toReal
               else 0)
          else
            (1 - (v : ℝ) / (m : ℝ)) *
              (if hvm : v ≤ m - 1 then
                (marginal (sliceUniform (m - 1) v hvm) U_sub
                  (fun k => y ⟨(eRest.symm k.1).1, by
                    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp k.2
                    have : (eRest.symm k.1).1 = j.1 := by rw [← hj, Equiv.symm_apply_apply]
                    rw [this]; exact Finset.mem_of_mem_erase j.2⟩)).toReal
               else 0) := by
        intro y
        -- Exact hypergeometric ratio on `weightSlice m v`!
        let m_pos : 0 < m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        -- Count strings `x ∈ weightSlice m v` agreeing with `y` on `U`.
        have hm_slice : ∀ (M V : ℕ) (hV : V ≤ M) (W : Finset (Fin M)) (z : W → Bool),
            (marginal (sliceUniform M V hV) W z).toReal =
            ((Finset.univ.filter (fun x : BitString M => weight x = V ∧
              W.restrict x = z)).card : ℝ) /
              (M.choose V : ℝ) := by
          intro M V hV W z
          rw [marginal_apply,
            ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top])]
          have h1 : ∀ x : BitString M,
              (@ite ℝ≥0∞ (z = W.restrict x) (Classical.propDecidable _)
                (sliceUniform M V hV x) 0).toReal =
              if weight x = V ∧ W.restrict x = z then 1 / (M.choose V : ℝ) else 0 := by
            intro x
            by_cases h1 : W.restrict x = z
            · by_cases h2 : weight x = V
              · simp [h1, h2, sliceUniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
                one_div]
              · simp [h1, h2, sliceUniform_apply]
            · have h1' : z ≠ W.restrict x := Ne.symm h1
              simp [h1, h1']
          simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        rw [hm_slice m v hv U y]
        let y_sub : U_sub → Bool := fun k => y ⟨(eRest.symm k.1).1, by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp k.2
          have : (eRest.symm k.1).1 = j.1 := by rw [← hj, Equiv.symm_apply_apply]
          rw [this]; exact Finset.mem_of_mem_erase j.2⟩
        let splitEquiv : BitString m ≃ Bool × BitString (m - 1) :=
          { toFun := fun x => (x i₀, fun k => x (eRest.symm k).1)
            invFun := fun p j => if hj : j = i₀ then p.1 else p.2 (eRest ⟨j, hj⟩)
            left_inv := fun x => by
              ext j; by_cases hj : j = i₀
              · subst hj; simp
              · simp [hj]
            right_inv := fun ⟨b, r⟩ => by
              refine Prod.ext ?_ ?_
              · simp
              · funext k; simp [(eRest.symm k).2] }
        have hweight_split : ∀ x : BitString m,
            weight x = (x i₀).toNat + weight (fun k : Fin (m - 1) => x (eRest.symm k).1) := by
          intro x
          rw [weight_eq_sum_toNat, weight_eq_sum_toNat,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          congr 1
          refine Finset.sum_bij (fun j hj => eRest ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ hj₁ j₂ hj₂ h; exact congrArg Subtype.val (eRest.injective h)
          · intro k _
            exact ⟨(eRest.symm k).1, Finset.mem_erase.mpr ⟨(eRest.symm k).2, Finset.mem_univ _⟩,
              by simp⟩
          · intro j hj; simp
        cases hy0 : y ⟨i₀, hi₀⟩
        · -- `y i₀ = false`
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hvm : v ≤ m - 1
          · simp only [hvm, ↓reduceDIte]
            rw [hm_slice (m - 1) v hvm U_sub y_sub]
            have hcnt : (Finset.univ.filter (fun x : BitString m => weight x = v ∧
              U.restrict x = y)).card =
                (Finset.univ.filter (fun r : BitString (m - 1) =>
                  weight r = v ∧ U_sub.restrict r = y_sub)).card := by
              refine Finset.card_bij (fun x _ => (splitEquiv x).2) ?_ ?_ ?_
              · intro x hx
                obtain ⟨hwx, hres⟩ := (Finset.mem_filter.mp hx).2
                have hxi₀ : x i₀ = false := by
                  have := congrFun hres ⟨i₀, hi₀⟩
                  simpa [Finset.restrict, hy0] using this
                have hwr : weight (splitEquiv x).2 = v := by
                  have := hweight_split x; simp [splitEquiv, hxi₀] at this ⊢; omega
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr, ?_⟩
                ext k
                have := congrFun hres ⟨(eRest.symm k.1).1, by
                  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp k.2
                  have : (eRest.symm k.1).1 = j.1 := by rw [← hj, Equiv.symm_apply_apply]
                  rw [this]; exact Finset.mem_of_mem_erase j.2⟩
                simpa [Finset.restrict, splitEquiv, y_sub] using this
              · intro x₁ hx₁ x₂ hx₂ heq
                have h1 : x₁ i₀ = false := by
                  have := congrFun (Finset.mem_filter.mp hx₁).2.2 ⟨i₀, hi₀⟩
                  simpa [Finset.restrict, hy0] using this
                have h2 : x₂ i₀ = false := by
                  have := congrFun (Finset.mem_filter.mp hx₂).2.2 ⟨i₀, hi₀⟩
                  simpa [Finset.restrict, hy0] using this
                apply splitEquiv.injective
                exact Prod.ext (by simp [splitEquiv, h1, h2]) heq
              · intro r hr
                obtain ⟨hwr, hres⟩ := (Finset.mem_filter.mp hr).2
                let x : BitString m := splitEquiv.symm (false, r)
                refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp [x]⟩
                · have hx0 : x i₀ = false := by simp [x, splitEquiv]
                  have hxr : (fun k : Fin (m - 1) => x (eRest.symm k).1) = r := by
                    ext k; simp [x, splitEquiv, (eRest.symm k).2]
                  have := hweight_split x; rw [hx0, hxr, hwr] at this; simpa using this
                · ext ⟨j, hj⟩
                  by_cases hji : j = i₀
                  · subst hji; simp [x, splitEquiv, Finset.restrict, hy0]
                  · have hk_mem : eRest ⟨j, hji⟩ ∈ U_sub :=
                      Finset.mem_image.mpr ⟨⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩,
                        Finset.mem_attach _ _, rfl⟩
                    have := congrFun hres ⟨eRest ⟨j, hji⟩, hk_mem⟩
                    simpa [x, splitEquiv, Finset.restrict, y_sub, hji] using this
            rw [hcnt]
            have hch : ((m : ℝ) - (v : ℝ)) * (m.choose v : ℝ) =
                (m : ℝ) * ((m - 1).choose v : ℝ) := by
              have hnat : (m - v) * m.choose v = m * (m - 1).choose v := by
                have hstep : ∀ a b : ℕ, b ≤ a →
                    (a + 1).choose (b + 1) * (b + 1) = a.choose b * (a + 1) := by
                  intro a b hba
                  rw [Nat.choose_succ_succ, add_mul, Nat.choose_succ_right_eq]
                  have hsub : b + 1 + (a - b) = a + 1 := by omega
                  calc
                    a.choose b * (b + 1) + a.choose b * (a - b)
                        = a.choose b * (b + 1 + (a - b)) := by rw [← mul_add]
                    _ = a.choose b * (a + 1) := by rw [hsub]
                have h4 := hstep (m - 1) (m - 1 - v) (by omega)
                have hm_eq : m - 1 + 1 = m := by omega
                have hmv_eq : m - 1 - v + 1 = m - v := by omega
                rw [hm_eq, hmv_eq, Nat.choose_symm hv, Nat.choose_symm hvm] at h4
                linarith
              have hr : ((m - v : ℕ) : ℝ) * (m.choose v : ℝ) =
                (m : ℝ) * ((m - 1).choose v : ℝ) := by
                exact_mod_cast hnat
              rwa [Nat.cast_sub hv] at hr
            have hch1_pos : (0 : ℝ) < (m.choose v : ℝ) := by exact_mod_cast Nat.choose_pos hv
            have hch2_pos : (0 : ℝ) < ((m - 1).choose v : ℝ) := by exact_mod_cast Nat.choose_pos hvm
            have h1sub : 1 - (v : ℝ) / (m : ℝ) = ((m : ℝ) - (v : ℝ)) / (m : ℝ) := by field_simp
            rw [h1sub]
            field_simp
            calc
              _ = ((Finset.univ.filter (fun r : BitString (m - 1) =>
                    weight r = v ∧ U_sub.restrict r = y_sub)).card : ℝ) *
                  ((m : ℝ) * ((m - 1).choose v : ℝ)) := by ring
              _ = ((Finset.univ.filter (fun r : BitString (m - 1) =>
                    weight r = v ∧ U_sub.restrict r = y_sub)).card : ℝ) *
                  (((m : ℝ) - (v : ℝ)) * (m.choose v : ℝ)) := by rw [hch]
              _ = _ := by ring
          · -- `v = m`, so no string of weight `m` can have `x i₀ = false`!
            have hveq : v = m := by omega
            have hempty : Finset.univ.filter (fun x : BitString m => weight x = v ∧
              U.restrict x = y) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro x _ ⟨hwx, hres⟩
              have hxi₀ : x i₀ = false := by
                have := congrFun hres ⟨i₀, hi₀⟩
                simpa [Finset.restrict, hy0] using this
              have hle := hweight_split x
              have hle2 : weight (fun k : Fin (m - 1) => x (eRest.symm k).1) ≤ m - 1 :=
                weight_le_length _
              simp [hxi₀] at hle
              omega
            simp only [hvm, ↓reduceDIte, mul_zero]
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
        · -- `y i₀ = true`
          simp only [↓reduceIte]
          by_cases hvp : 1 ≤ v
          · simp only [hvp, ↓reduceDIte]
            rw [hm_slice (m - 1) (v - 1) (by omega) U_sub y_sub]
            have hcnt : (Finset.univ.filter (fun x : BitString m => weight x = v ∧
              U.restrict x = y)).card =
                (Finset.univ.filter (fun r : BitString (m - 1) =>
                  weight r = v - 1 ∧ U_sub.restrict r = y_sub)).card := by
              refine Finset.card_bij (fun x _ => (splitEquiv x).2) ?_ ?_ ?_
              · intro x hx
                obtain ⟨hwx, hres⟩ := (Finset.mem_filter.mp hx).2
                have hxi₀ : x i₀ = true := by
                  have := congrFun hres ⟨i₀, hi₀⟩
                  simpa [Finset.restrict, hy0] using this
                have hwr : weight (splitEquiv x).2 = v - 1 := by
                  have := hweight_split x; simp [splitEquiv, hxi₀] at this ⊢; omega
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr, ?_⟩
                ext k
                have := congrFun hres ⟨(eRest.symm k.1).1, by
                  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp k.2
                  have : (eRest.symm k.1).1 = j.1 := by rw [← hj, Equiv.symm_apply_apply]
                  rw [this]; exact Finset.mem_of_mem_erase j.2⟩
                simpa [Finset.restrict, splitEquiv, y_sub] using this
              · intro x₁ hx₁ x₂ hx₂ heq
                have h1 : x₁ i₀ = true := by
                  have := congrFun (Finset.mem_filter.mp hx₁).2.2 ⟨i₀, hi₀⟩
                  simpa [Finset.restrict, hy0] using this
                have h2 : x₂ i₀ = true := by
                  have := congrFun (Finset.mem_filter.mp hx₂).2.2 ⟨i₀, hi₀⟩
                  simpa [Finset.restrict, hy0] using this
                apply splitEquiv.injective
                exact Prod.ext (by simp [splitEquiv, h1, h2]) heq
              · intro r hr
                obtain ⟨hwr, hres⟩ := (Finset.mem_filter.mp hr).2
                let x : BitString m := splitEquiv.symm (true, r)
                refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp [x]⟩
                · have hx0 : x i₀ = true := by simp [x, splitEquiv]
                  have hxr : (fun k : Fin (m - 1) => x (eRest.symm k).1) = r := by
                    ext k; simp [x, splitEquiv, (eRest.symm k).2]
                  have := hweight_split x; rw [hx0, hxr, hwr] at this; simp at this; omega
                · ext ⟨j, hj⟩
                  by_cases hji : j = i₀
                  · subst hji; simp [x, splitEquiv, Finset.restrict, hy0]
                  · have hk_mem : eRest ⟨j, hji⟩ ∈ U_sub :=
                      Finset.mem_image.mpr ⟨⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩,
                        Finset.mem_attach _ _, rfl⟩
                    have := congrFun hres ⟨eRest ⟨j, hji⟩, hk_mem⟩
                    simpa [x, splitEquiv, Finset.restrict, y_sub, hji] using this
            rw [hcnt]
            have hch : (v : ℝ) * (m.choose v : ℝ) = (m : ℝ) * ((m - 1).choose (v - 1) : ℝ) := by
              have hnat : v * m.choose v = m * (m - 1).choose (v - 1) := by
                have hstep : ∀ a b : ℕ, b ≤ a →
                    (a + 1).choose (b + 1) * (b + 1) = a.choose b * (a + 1) := by
                  intro a b hba
                  rw [Nat.choose_succ_succ, add_mul, Nat.choose_succ_right_eq]
                  have hsub : b + 1 + (a - b) = a + 1 := by omega
                  calc
                    a.choose b * (b + 1) + a.choose b * (a - b)
                        = a.choose b * (b + 1 + (a - b)) := by rw [← mul_add]
                    _ = a.choose b * (a + 1) := by rw [hsub]
                have h4 := hstep (m - 1) (v - 1) (by omega)
                have hm_eq : m - 1 + 1 = m := by omega
                have hv_eq : v - 1 + 1 = v := by omega
                rw [hm_eq, hv_eq] at h4
                linarith
              exact_mod_cast hnat
            have hch1_pos : (0 : ℝ) < (m.choose v : ℝ) := by exact_mod_cast Nat.choose_pos hv
            have hch2_pos : (0 : ℝ) < ((m - 1).choose (v - 1) : ℝ) := by
              exact_mod_cast Nat.choose_pos (by omega)
            field_simp
            calc
              _ = ((Finset.univ.filter (fun r : BitString (m - 1) =>
                    weight r = v - 1 ∧ U_sub.restrict r = y_sub)).card : ℝ) *
                  ((m : ℝ) * ((m - 1).choose (v - 1) : ℝ)) := by ring
              _ = ((Finset.univ.filter (fun r : BitString (m - 1) =>
                    weight r = v - 1 ∧ U_sub.restrict r = y_sub)).card : ℝ) *
                  ((v : ℝ) * (m.choose v : ℝ)) := by rw [hch]
              _ = _ := by ring
          · -- `v = 0`, so no string of weight `0` can have `x i₀ = true`!
            have hv0 : v = 0 := by omega
            have hempty : Finset.univ.filter (fun x : BitString m => weight x = v ∧
              U.restrict x = y) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro x _ ⟨hwx, hres⟩
              have hxi₀ : x i₀ = true := by
                have := congrFun hres ⟨i₀, hi₀⟩
                simpa [Finset.restrict, hy0] using this
              have := hweight_split x; simp [hxi₀] at this; omega
            simp only [hvp, ↓reduceDIte, mul_zero]
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      -- Now split `dist` via `dist_eq` into `y i₀ = true` and `y i₀ = false`!
      rw [dist_eq]
      let eU : (U → Bool) ≃ Bool × (U_sub → Bool) :=
        { toFun := fun y => (y ⟨i₀, hi₀⟩, fun k => y ⟨(eRest.symm k.1).1, by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp k.2
            have : (eRest.symm k.1).1 = j.1 := by rw [← hj, Equiv.symm_apply_apply]
            rw [this]; exact Finset.mem_of_mem_erase j.2⟩)
          invFun := fun p j => if hj : j.1 = i₀ then p.1 else
            p.2 ⟨eRest ⟨j.1, hj⟩, Finset.mem_image.mpr ⟨⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩,
              Finset.mem_attach _ _, rfl⟩⟩
          left_inv := fun y => by
            ext ⟨j, hj⟩
            by_cases hji : j = i₀
            · subst hji; simp
            · simp [hji]
          right_inv := fun ⟨b, z⟩ => by
            refine Prod.ext ?_ ?_
            · simp
            · funext ⟨k, hk⟩
              simp [(eRest.symm k).2] }
      have hpi_pt : ∀ y : U → Bool,
          (pi (fun _ : U => biasedBit γ h0 h1) y).toReal =
          (if (eU y).1 then γ else 1 - γ) *
            (pi (fun _ : U_sub => biasedBit γ h0 h1) (eU y).2).toReal := by
        intro y
        rw [pi_apply, ENNReal.toReal_prod, pi_apply, ENNReal.toReal_prod,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨i₀, hi₀⟩ : U)), biasedBit_apply_toReal]
        congr 1
        refine Finset.prod_bij (fun j hj => ⟨eRest ⟨j.1,
          fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)⟩,
          Finset.mem_image.mpr ⟨⟨j.1,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩⟩,
            Finset.mem_attach _ _, rfl⟩⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          exact Subtype.ext (congrArg (fun x : {j : Fin m // j ≠ i₀} => x.1)
            (eRest.injective (congrArg (fun x : U_sub => x.1) h)))
        · intro ⟨k, hk⟩ _
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk
          have hjU : j.1 ∈ U := Finset.mem_of_mem_erase j.2
          have hjne : j.1 ≠ i₀ := (Finset.mem_erase.mp j.2).1
          refine ⟨⟨j.1, hjU⟩, Finset.mem_erase.mpr ⟨fun h => hjne (congrArg Subtype.val h),
            Finset.mem_univ _⟩, ?_⟩
          exact Subtype.ext hj
        · intro j hj
          have hjne : j.1 ≠ i₀ := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
          simp [eU]
      have hsum_e :
          ∑ y : U → Bool, |(marginal (sliceUniform m v hv) U y).toReal -
              (pi (fun _ : U => biasedBit γ h0 h1) y).toReal| =
          (∑ z : U_sub → Bool,
            |((v : ℝ) / (m : ℝ)) * (if hvp : 1 ≤ v then
                (marginal (sliceUniform (m - 1) (v - 1) (by omega)) U_sub z).toReal else 0) -
              γ * (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal|) +
          (∑ z : U_sub → Bool,
            |(1 - (v : ℝ) / (m : ℝ)) * (if hvm : v ≤ m - 1 then
                (marginal (sliceUniform (m - 1) v hvm) U_sub z).toReal else 0) -
              (1 - γ) * (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal|) := by
        have h1 := (Fintype.sum_equiv eU
          (fun y => |(marginal (sliceUniform m v hv) U y).toReal -
              (pi (fun _ : U => biasedBit γ h0 h1) y).toReal|)
          (fun p => |((if p.1 then ((v : ℝ) / (m : ℝ)) * (if hvp : 1 ≤ v then
                (marginal (sliceUniform (m - 1) (v - 1) (by omega)) U_sub p.2).toReal else 0)
              else (1 - (v : ℝ) / (m : ℝ)) * (if hvm : v ≤ m - 1 then
                (marginal (sliceUniform (m - 1) v hvm) U_sub p.2).toReal else 0)) -
              (if p.1 then γ else 1 - γ) * (pi (fun _ : U_sub => biasedBit γ h0 h1) p.2).toReal)|)
          (fun y => by rw [hpmf_pt y, hpi_pt y]; rfl))
        rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
      rw [hsum_e]
      -- Bound each branch using `|p₁ a - p₂ b| ≤ |p₁ - p₂| * b + p₁ * |a - b|`.
      have hsum_pi : ∑ z : U_sub →
        Bool, (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal = 1 := by
        have h := _root_.PMF.tsum_coe (pi (fun _ : U_sub => biasedBit γ h0 h1))
        rw [tsum_fintype] at h
        have h' := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have hbranch1 :
          ∑ z : U_sub → Bool,
            |((v : ℝ) / (m : ℝ)) * (if hvp : 1 ≤ v then
                (marginal (sliceUniform (m - 1) (v - 1) (by omega)) U_sub z).toReal else 0) -
              γ * (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal| ≤
          |(v : ℝ) / (m : ℝ) - γ| +
            ((v : ℝ) / (m : ℝ)) * (2 * ((t : ℝ) * |(v : ℝ) / (m : ℝ) - γ| +
              (t : ℝ) / ((m - 1 : ℕ) : ℝ) + (t : ℝ) ^ 2 / (((m - 1) - t + 1 : ℕ) : ℝ))) := by
        by_cases hvp : 1 ≤ v
        · simp only [hvp, ↓reduceDIte]
          have hih := ih (show t < m - 1 by omega) (v - 1) (by omega) U_sub hU_sub_card
          rw [dist_eq] at hih
          have hshift : |((v - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) - γ| ≤
              |(v : ℝ) / (m : ℝ) - γ| + 1 / ((m - 1 : ℕ) : ℝ) := by
            have hstep : |((v - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) - (v : ℝ) / (m : ℝ)| ≤
                1 / ((m - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub hvp, Nat.cast_sub (by omega), Nat.cast_one]
              have hm1' : (0 : ℝ) < (m : ℝ) - 1 := by
                have hgt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
                linarith
              have hvmr : (v : ℝ) ≤ (m : ℝ) := by exact_mod_cast hv
              have hdiff : ((v : ℝ) - 1) / ((m : ℝ) - 1) - (v : ℝ) / (m : ℝ) =
                  -((m : ℝ) - (v : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1)) := by
                field_simp; ring
              rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by linarith),
                abs_of_pos (mul_pos hm_pos hm1'), div_le_div_iff₀ (mul_pos hm_pos hm1') hm1']
              nlinarith [Nat.cast_nonneg (α := ℝ) v]
            have htri := abs_sub_le (((v - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ))
              ((v : ℝ) / (m : ℝ)) γ
            linarith
          have htri_sum :
              ∑ z : U_sub → Bool,
                |((v : ℝ) / (m : ℝ)) * (marginal (sliceUniform (m - 1) (v -
                  1) (by omega)) U_sub z).toReal -
                  γ * (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal| ≤
              |(v : ℝ) / (m : ℝ) - γ| *
                (∑ z : U_sub → Bool, (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal) +
              ((v : ℝ) / (m : ℝ)) *
                (∑ z : U_sub → Bool,
                  |(marginal (sliceUniform (m - 1) (v - 1) (by omega)) U_sub z).toReal -
                    (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal|) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum (fun z _ => ?_)
            have hrew : ((v : ℝ) / (m : ℝ)) * (marginal (sliceUniform (m - 1) (v -
              1) (by omega)) U_sub z).toReal -
                γ * (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal =
                ((v : ℝ) / (m : ℝ) - γ) * (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal +
                ((v : ℝ) / (m : ℝ)) * ((marginal (sliceUniform (m - 1) (v -
                  1) (by omega)) U_sub z).toReal -
                  (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal) := by ring
            rw [hrew]
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (v : ℝ) / (m : ℝ))]
          rw [hsum_pi, mul_one] at htri_sum
          refine le_trans htri_sum ?_
          have h2 : ∑ z : U_sub → Bool,
              |(marginal (sliceUniform (m - 1) (v - 1) (by omega)) U_sub z).toReal -
                (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal| ≤
              2 * ((t : ℝ) * |(v : ℝ) / (m : ℝ) - γ| + (t : ℝ) / ((m - 1 : ℕ) : ℝ) +
                (t : ℝ) ^ 2 / (((m - 1) - t + 1 : ℕ) : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_left hshift (Nat.cast_nonneg (α := ℝ) t)
            have hdist : (t : ℝ) * (|(v : ℝ) / (m : ℝ) - γ| + 1 / ((m - 1 : ℕ) : ℝ)) =
                (t : ℝ) * |(v : ℝ) / (m : ℝ) - γ| + (t : ℝ) / ((m - 1 : ℕ) : ℝ) := by ring
            linarith
          have hv0 : 0 ≤ (v : ℝ) / (m : ℝ) := by positivity
          nlinarith
        · have hv0 : v = 0 := by omega
          simp only [hv0, Nat.cast_zero, zero_div, zero_mul, zero_sub, abs_neg, abs_mul,
            abs_of_nonneg h0, abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.mul_sum, hsum_pi,
            mul_one, add_zero, le_refl]
      have hbranch2 :
          ∑ z : U_sub → Bool,
            |(1 - (v : ℝ) / (m : ℝ)) * (if hvm : v ≤ m - 1 then
                (marginal (sliceUniform (m - 1) v hvm) U_sub z).toReal else 0) -
              (1 - γ) * (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal| ≤
          |(v : ℝ) / (m : ℝ) - γ| +
            (1 - (v : ℝ) / (m : ℝ)) * (2 * ((t : ℝ) * |(v : ℝ) / (m : ℝ) - γ| +
              (t : ℝ) / ((m - 1 : ℕ) : ℝ) + (t : ℝ) ^ 2 / (((m - 1) - t + 1 : ℕ) : ℝ))) := by
        by_cases hvm : v ≤ m - 1
        · simp only [hvm, ↓reduceDIte]
          have hih := ih (show t < m - 1 by omega) v hvm U_sub hU_sub_card
          rw [dist_eq] at hih
          have hshift : |(v : ℝ) / ((m - 1 : ℕ) : ℝ) - γ| ≤
              |(v : ℝ) / (m : ℝ) - γ| + 1 / ((m - 1 : ℕ) : ℝ) := by
            have hstep : |(v : ℝ) / ((m - 1 : ℕ) : ℝ) - (v : ℝ) / (m : ℝ)| ≤
                1 / ((m - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
              have hm1' : (0 : ℝ) < (m : ℝ) - 1 := by
                have hgt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
                linarith
              have hdiff : (v : ℝ) / ((m : ℝ) - 1) - (v : ℝ) / (m : ℝ) =
                  (v : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by field_simp; ring
              rw [hdiff, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hm1']
              have hvmr : (v : ℝ) ≤ (m : ℝ) := by exact_mod_cast hv
              nlinarith
            have htri := abs_sub_le ((v : ℝ) / ((m - 1 : ℕ) : ℝ)) ((v : ℝ) / (m : ℝ)) γ
            linarith
          have h1mv0 : 0 ≤ 1 - (v : ℝ) / (m : ℝ) := by
            rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hv
          have htri_sum :
              ∑ z : U_sub → Bool,
                |(1 - (v : ℝ) / (m : ℝ)) * (marginal (sliceUniform (m - 1) v hvm) U_sub z).toReal -
                  (1 - γ) * (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal| ≤
              |(v : ℝ) / (m : ℝ) - γ| *
                (∑ z : U_sub → Bool, (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal) +
              (1 - (v : ℝ) / (m : ℝ)) *
                (∑ z : U_sub → Bool,
                  |(marginal (sliceUniform (m - 1) v hvm) U_sub z).toReal -
                    (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal|) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum (fun z _ => ?_)
            have hrew : (1 - (v : ℝ) / (m : ℝ)) * (marginal (sliceUniform (m -
              1) v hvm) U_sub z).toReal -
                (1 - γ) * (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal =
                (γ - (v : ℝ) / (m : ℝ)) * (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal +
                (1 - (v : ℝ) / (m : ℝ)) * ((marginal (sliceUniform (m - 1) v hvm) U_sub z).toReal -
                  (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal) := by ring
            rw [hrew]
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_mul, abs_sub_comm γ, abs_of_nonneg ENNReal.toReal_nonneg,
              abs_of_nonneg h1mv0]
          rw [hsum_pi, mul_one] at htri_sum
          refine le_trans htri_sum ?_
          have h2 : ∑ z : U_sub → Bool,
              |(marginal (sliceUniform (m - 1) v hvm) U_sub z).toReal -
                (pi (fun _ : U_sub => biasedBit γ h0 h1) z).toReal| ≤
              2 * ((t : ℝ) * |(v : ℝ) / (m : ℝ) - γ| + (t : ℝ) / ((m - 1 : ℕ) : ℝ) +
                (t : ℝ) ^ 2 / (((m - 1) - t + 1 : ℕ) : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_left hshift (Nat.cast_nonneg (α := ℝ) t)
            have hdist : (t : ℝ) * (|(v : ℝ) / (m : ℝ) - γ| + 1 / ((m - 1 : ℕ) : ℝ)) =
                (t : ℝ) * |(v : ℝ) / (m : ℝ) - γ| + (t : ℝ) / ((m - 1 : ℕ) : ℝ) := by ring
            linarith
          nlinarith
        · have hveq : v = m := by omega
          simp only [hveq, div_self hm_pos.ne', sub_self, zero_mul, zero_sub, abs_neg, abs_mul,
            abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg ENNReal.toReal_nonneg,
            ← Finset.mul_sum, hsum_pi, mul_one, add_zero, le_refl]
      -- Combine the two branches!
      have hden_eq : (m - 1) - t + 1 = m - (t + 1) + 1 := by omega
      have hcomb := add_le_add hbranch1 hbranch2
      have hhalf : (1 / 2 : ℝ) * ((|(v : ℝ) / (m : ℝ) - γ| +
          ((v : ℝ) / (m : ℝ)) * (2 * ((t : ℝ) * |(v : ℝ) / (m : ℝ) - γ| +
            (t : ℝ) / ((m - 1 : ℕ) : ℝ) + (t : ℝ) ^ 2 / (((m - 1) - t + 1 : ℕ) : ℝ)))) +
          (|(v : ℝ) / (m : ℝ) - γ| +
          (1 - (v : ℝ) / (m : ℝ)) * (2 * ((t : ℝ) * |(v : ℝ) / (m : ℝ) - γ| +
            (t : ℝ) / ((m - 1 : ℕ) : ℝ) + (t : ℝ) ^ 2 / (((m - 1) - t + 1 : ℕ) : ℝ))))) =
          ((t + 1 : ℕ) : ℝ) * |(v : ℝ) / (m : ℝ) - γ| +
            (t : ℝ) / ((m - 1 : ℕ) : ℝ) + (t : ℝ) ^ 2 / ((m - (t + 1) + 1 : ℕ) : ℝ) := by
        rw [hden_eq]; push_cast; ring
      have hquad : (t : ℝ) / ((m - 1 : ℕ) : ℝ) + (t : ℝ) ^ 2 / ((m - (t + 1) + 1 : ℕ) : ℝ) ≤
          ((t + 1 : ℕ) : ℝ) ^ 2 / ((m - (t + 1) + 1 : ℕ) : ℝ) := by
        by_cases ht0 : t = 0
        · subst ht0
          rw [Nat.cast_zero, zero_div, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]
          positivity
        · have hden_le : ((m - (t + 1) + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show m - (t + 1) + 1 ≤ m - 1 by omega)
          have h1 : (t : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ (t : ℝ) / ((m - (t + 1) + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden_le
          have h2 : (t : ℝ) + (t : ℝ) ^ 2 ≤ ((t + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) t]
          have h3 : ((t : ℝ) + (t : ℝ) ^ 2) / ((m - (t + 1) + 1 : ℕ) : ℝ) ≤
              ((t + 1 : ℕ) : ℝ) ^ 2 / ((m - (t + 1) + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right h2 (by positivity)
          rw [add_div] at h3
          linarith
      linarith
  exact key T.card hTn w hw T rfl

/-- Granularity lower bound: if a `d`-local function `g`'s marginal on `I` (`|I| ≤ k`) differs
from `pi (fun _ : I => biasedBit (a / 2^d))`, then their TVD is at least `2^(-k * d)`. -/
theorem dist_marginal_ge_granularity {m n d k : ℕ}
    {g : BitString m → BitString n} (hg : IsLocal d g)
    (I : Finset (Fin n)) (hIk : I.card ≤ k) (a : Fin (2 ^ d + 1))
    (hne : marginal (outputDist g) I ≠
      pi (fun _ : I => biasedBit ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt)))) :
    (1 : ℝ) / (2 : ℝ) ^ (k * d) ≤
      dist (marginal (outputDist g) I)
        (pi (fun _ : I => biasedBit ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
          ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt)))) := by
  classical
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / (2 : ℝ) ^ d := by positivity
  have ha1 : (a : ℝ) / (2 : ℝ) ^ d ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp a.isLt)
  let P := marginal (outputDist g) I
  let Q := pi (fun _ : I => biasedBit ((a : ℝ) / (2 : ℝ) ^ d) ha0 ha1)
  -- Every point mass of `P` and `Q` is an integer multiple of `2^(-k * d)`.
  have hP_int : ∀ y : I → Bool, ∃ z : ℤ, (P y).toReal = (z : ℝ) / (2 : ℝ) ^ (k * d) := by
    intro y
    let D : Finset (Fin m) := I.biUnion (depInputs g)
    have hDcard : D.card ≤ k * d := by
      calc
        D.card ≤ ∑ i ∈ I, (depInputs g i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ I, d := Finset.sum_le_sum (fun i _ => hg i)
        _ = I.card * d := by simp
        _ ≤ k * d := Nat.mul_le_mul_right d hIk
    let evalI : (D → Bool) → (I → Bool) := fun u i =>
      g (fun j => if hj : j ∈ D then u ⟨j, hj⟩ else false) i.1
    have heval : ∀ x : BitString m, I.restrict (g x) = evalI (fun j => x j.1) := fun x => by
      ext i
      exact eq_of_eq_on_depInputs g (fun j hj => by
        have hjD : j ∈ D := Finset.mem_biUnion.mpr ⟨i.1, i.2, hj⟩
        simp [hjD])
    let cnt : ℕ := (Finset.univ.filter (fun u : D → Bool => evalI u = y)).card
    refine ⟨(cnt * 2 ^ (k * d - D.card) : ℕ), ?_⟩
    have hPy : P y = (cnt : ℝ≥0∞) * ((Fintype.card (D → Bool) : ℝ≥0∞))⁻¹ := by
      rw [show P = marginal (outputDist g) I from rfl, marginal_outputDist,
        _root_.PMF.map_apply, tsum_fintype]
      let eD : BitString m ≃ (D → Bool) × ({j : Fin m // j ∉ D} → Bool) :=
        { toFun := fun x => (fun j => x j.1, fun j => x j.1)
          invFun := fun p j => if h : j ∈ D then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
          left_inv := fun x => by ext j; by_cases h : j ∈ D <;> simp [h]
          right_inv := fun ⟨p₁, p₂⟩ => by refine Prod.ext ?_ ?_ <;> (funext j; simp [j.2]) }
      have hsum : (∑ x : BitString m,
            @ite ℝ≥0∞ (y = I.restrict (g x)) (Classical.propDecidable _)
              (uniformOfFintype (BitString m) x) 0) =
          ∑ p : (D → Bool) × ({j : Fin m // j ∉ D} → Bool),
            if y = evalI p.1 then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0 := by
        refine Fintype.sum_equiv eD _ _ (fun x => ?_)
        simp only [eD, Equiv.coe_fn_mk, uniformOfFintype_apply, heval x]
      simp only [Function.comp_apply]
      rw [hsum, Fintype.sum_prod_type]
      have hcard_prod : Fintype.card (BitString m) =
          Fintype.card (D → Bool) * Fintype.card ({j : Fin m // j ∉ D} → Bool) := by
        rw [Fintype.card_congr eD, Fintype.card_prod]
      have hinner : ∀ u : D → Bool,
          (∑ _v : {j : Fin m // j ∉ D} → Bool,
            if y = evalI u then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0) =
          if evalI u = y then ((Fintype.card (D → Bool) : ℝ≥0∞))⁻¹ else 0 := by
        intro u
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        by_cases h : evalI u = y
        · simp only [h, ↓reduceIte, hcard_prod, Nat.cast_mul,
            ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := D → Bool)).ne'))
              (Or.inl (ENNReal.natCast_ne_top _))]
          have hne0 : (Fintype.card ({j : Fin m // j ∉ D} → Bool) : ℝ≥0∞) ≠ 0 := by
            exact_mod_cast (Fintype.card_pos (α := {j : Fin m // j ∉ D} → Bool)).ne'
          have htop : (Fintype.card ({j : Fin m // j ∉ D} → Bool) : ℝ≥0∞) ≠ ⊤ :=
            ENNReal.natCast_ne_top _
          rw [mul_comm ((Fintype.card (D → Bool) : ℝ≥0∞)⁻¹), ← mul_assoc,
            ENNReal.mul_inv_cancel hne0 htop, one_mul]
        · have h' : y ≠ evalI u := Ne.symm h
          simp [h, h']
      simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hPy, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hcardD : Fintype.card (D → Bool) = 2 ^ D.card := by simp
    rw [hcardD]; push_cast
    have hpow : (2 : ℝ) ^ (k * d) = (2 : ℝ) ^ D.card * (2 : ℝ) ^ (k * d - D.card) := by
      rw [← pow_add, Nat.add_sub_of_le hDcard]
    rw [hpow]; field_simp
  have hQ_int : ∀ y : I → Bool, ∃ z : ℤ, (Q y).toReal = (z : ℝ) / (2 : ℝ) ^ (k * d) := by
    intro y
    let prodN : ℕ := ∏ i : I, if y i then (a : ℕ) else 2 ^ d - (a : ℕ)
    refine ⟨(prodN * 2 ^ ((k - I.card) * d) : ℕ), ?_⟩
    rw [show Q = pi (fun _ : I => biasedBit ((a : ℝ) / (2 : ℝ) ^ d) ha0 ha1) from rfl,
      pi_apply, ENNReal.toReal_prod]
    have hterm : ∀ i : I,
        (biasedBit ((a : ℝ) / (2 : ℝ) ^ d) ha0 ha1 (y i)).toReal =
        ((if y i then (a : ℕ) else 2 ^ d - (a : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ d := by
      intro i
      rw [biasedBit_apply_toReal]
      cases y i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp a.isLt), Nat.cast_pow, Nat.cast_ofNat]
        field_simp
      · simp
    simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hprod_cast : (∏ i : I, ((if y i then (a : ℕ) else 2 ^ d - (a : ℕ) : ℕ) : ℝ)) =
        (prodN : ℝ) := by simp [prodN]
    rw [hprod_cast, ← pow_mul]; push_cast
    have hpow : (2 : ℝ) ^ (k * d) = (2 : ℝ) ^ (d * I.card) * (2 : ℝ) ^ ((k - I.card) * d) := by
      rw [← pow_add]; congr 1
      have : I.card * d + (k - I.card) * d = k * d := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hIk]
      linarith [Nat.mul_comm d I.card]
    rw [hpow]; field_simp
  -- Since `P ≠ Q`, `dist P Q = ∑_{Q y < P y} (P y - Q y)` is a positive integer multiple of
  -- `2^(-k*d)`.
  have hpos : 0 < dist P Q := dist_pos.mpr hne
  rw [dist_eq_sum_filter_lt] at hpos ⊢
  choose zP hzP using hP_int
  choose zQ hzQ using hQ_int
  have hsum_int :
      ∑ y ∈ Finset.univ.filter (fun y => (Q y).toReal < (P y).toReal), ((P y).toReal -
        (Q y).toReal) =
      ((∑ y ∈ Finset.univ.filter (fun y => (Q y).toReal < (P y).toReal), (zP y - zQ y) : ℤ) : ℝ) /
        (2 : ℝ) ^ (k * d) := by
    simp_rw [hzP, hzQ, ← sub_div, ← Finset.sum_div]
    push_cast; rfl
  rw [hsum_int] at hpos ⊢
  have hz_pos : (0 : ℤ) < ∑ y ∈ Finset.univ.filter (fun y => (Q y).toReal < (P y).toReal), (zP y -
    zQ y) := by
    have hr : (0 : ℝ) < ((∑ y ∈ Finset.univ.filter (fun y => (Q y).toReal < (P y).toReal),
        (zP y - zQ y) : ℤ) : ℝ) := by
      by_contra hle; push Not at hle
      have := div_nonpos_of_nonpos_of_nonneg hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k * d))
      linarith
    exact_mod_cast hr
  have hz_ge1 : (1 : ℝ) ≤ ((∑ y ∈ Finset.univ.filter (fun y => (Q y).toReal < (P y).toReal),
      (zP y - zQ y) : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
  exact div_le_div_of_nonneg_right hz_ge1 (by positivity)


end

end Papers.arxiv_2511_14127
