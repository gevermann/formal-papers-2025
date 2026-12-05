module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.AdaptiveBitProbeHelpers

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Bit-Probe Lower Bounds (Section 5.2: Theorems 11 and 3)

Formalizes:
- **Theorem 11 (`thm:adaptive-bit-probe`, `main.tex:729-747`)**: for every `t ≥ 3`, `n ≥ 2`,
  every `t`-query adaptive Boolean circuit `C : {0,1}^n → {0,1}^m` with
  `m ≥ cAdaptive t * n ^ (t / 2 - (t - 2) / (2 * (t + 2 + 4 * 1{Even t}))) * (log n) ^ 5`,
  and every `η`-biased distribution `D` with `η ≤ adaptiveBias t n` (the quasi-polynomial bias
  required by `main.tex:818`), `Pr_{b ~ D}[b ∈ Set.range C.eval] ≤ 1 / n`.
- **Theorem 3 (`thm: adaptive-ds-lb`, `main.tex:162-169`)**: static adaptive bit-probe space
  lower bound `S ≥ (m / (cAdaptive t * (log m) ^ 5)) ^ (1 / adaptiveStretchExp t)` covering both
  odd (`t + 2`) and even (`t + 6`) denominator exponents.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Private Helpers for Theorem 11 (`thm:adaptive-bit-probe`, `main.tex:729-747`) -/

/-- Binary union bound for `PMF.toOuterMeasure` on `Fin m → Bool`. -/
private theorem pmf_toReal_union_le {m : ℕ} (D : PMF (Fin m → Bool))
    (A B : Set (Fin m → Bool)) :
    (D.toOuterMeasure (A ∪ B)).toReal ≤
      (D.toOuterMeasure A).toReal + (D.toOuterMeasure B).toReal := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite,
    toOuterMeasure_toReal_eq_sum_ite, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp [hA, hB, ENNReal.toReal_nonneg]

/-- Top-arity (`#α = t`) weak-refutation certificate on the dense/sparse subsets of `Fin m'`. -/
private theorem adaptive_top_cert {t n m' : ℕ}
    (ht : 3 ≤ t) (hn_big : 32 * t ≤ n) (hm'_pos : 0 < m')
    {η : ℝ} (hη : 0 ≤ η) (hη_small : η ≤ (cBias * (n : ℝ)) ^ (-(t : ℤ)))
    {D' : PMF (Fin m' → Bool)} (hD' : IsSmallBias η D')
    (hm'_ge : (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t *
      (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 ≤ m')
    (vmap : Fin m' → Fin (2 ^ t - 1) → Fin n) (α : Finset (Fin (2 ^ t - 1))) :
    let r : ℕ := adaptiveLevelR t n
    let L : ℕ := 4 * ⌈(r : ℝ) * Real.log n⌉₊
    let topSub : Finset (Fin m') := univ.filter (fun j : Fin m' ↦ #(oddImage (vmap j) α) = t)
    ∃ cert : (Fin m' → Bool) → Prop,
      (∀ y, cert y → ∀ x : Fin n → Bool,
        |(∑ j ∈ topSub, signVal (y j) * chi ℝ (oddImage (vmap j) α) x) / m'| ≤
          1 - 1 / (8 * (L : ℝ))) ∧
      (D'.toOuterMeasure {y | ¬cert y}).toReal ≤
        1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
  classical
  intro r L topSub
  have hn : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hm'R : (0 : ℝ) < m' := by exact_mod_cast hm'_pos
  have hd_ge5 : 5 ≤ adaptiveDenom t := by rw [adaptiveDenom_eq]; split_ifs <;> omega
  have hd_pos : (0 : ℝ) < adaptiveDenom t := by
    exact_mod_cast (show 0 < adaptiveDenom t by omega)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log n := by
    have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he
      _ ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ n by omega))
  have hr_ge_t : t ≤ r := by dsimp only [r]; rw [adaptiveLevelR_eq]; exact le_max_left _ _
  have h8r_le_n : 8 * r ≤ n := eight_mul_adaptiveLevelR_le ht hn_big
  have hr_le : (r : ℝ) ≤ 2 * (t : ℝ) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) :=
    adaptiveLevelR_le_two_mul (by omega) (by omega)
  have hL_pos : 0 < L := by
    have : 0 < ⌈(r : ℝ) * Real.log n⌉₊ :=
      Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast (show 0 < r by omega))
        (by linarith only [hlogn_ge1]))
    dsimp only [L]; omega
  have hL_posR : (0 : ℝ) < L := by exact_mod_cast hL_pos
  by_cases hdense : (m' : ℝ) / 2 ≤ (#topSub : ℝ)
  · let mα := #topSub
    have hmα_pos : 0 < mα := by
      have : (0 : ℝ) < mα := lt_of_lt_of_le (by positivity) hdense
      exact_mod_cast this
    let eα : Fin mα ≃ topSub := (Finset.equivFin topSub).symm
    let Hα : UniformMultiHypergraph t n mα :=
      { edges := fun u ↦ oddImage (vmap (eα u).1) α
        card_eq := fun u ↦ (mem_filter.mp (eα u).2).2 }
    let projα (y : Fin m' → Bool) : Fin mα → Bool := fun u ↦ y (eα u).1
    let Dα : PMF (Fin mα → Bool) := D'.map projα
    have hDα : IsSmallBias η Dα := isSmallBias_marginal hD' topSub
    have hmα_ge : cWeak t * (n : ℝ) * ((n : ℝ) / r) ^ ((t : ℝ) / 2 - 1) * Real.log n ≤ mα := by
      have hr_ge_rpow : (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) ≤ r := by
        dsimp only [r]; rw [adaptiveLevelR_eq]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right t _)
      have hnr_le : (n : ℝ) * ((n : ℝ) / r) ^ ((t : ℝ) / 2 - 1) ≤
          (n : ℝ) ^ (adaptiveStretchExp t) := by
        have h1 : (n : ℝ) / r ≤ (n : ℝ) ^ (1 - 1 / (adaptiveDenom t : ℝ)) := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one]
          exact div_le_div_of_nonneg_left hn_pos.le (by positivity) hr_ge_rpow
        have hexp_nn : (0 : ℝ) ≤ (t : ℝ) / 2 - 1 := by
          have : (3 : ℝ) ≤ t := by exact_mod_cast ht
          linarith only [this]
        calc (n : ℝ) * ((n : ℝ) / r) ^ ((t : ℝ) / 2 - 1)
            ≤ (n : ℝ) * ((n : ℝ) ^ (1 - 1 / (adaptiveDenom t : ℝ))) ^ ((t : ℝ) / 2 - 1) := by
              gcongr
          _ = (n : ℝ) ^ (1 + (1 - 1 / (adaptiveDenom t : ℝ)) * ((t : ℝ) / 2 - 1)) := by
              rw [← Real.rpow_mul hn_pos.le]
              conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos]
          _ = (n : ℝ) ^ (adaptiveStretchExp t) := by
              rw [adaptiveStretchExp_eq]; congr 1; field_simp; ring
      have hlog15 : Real.log n ≤ (Real.log n) ^ 5 := le_self_pow₀ hlogn_ge1 (by norm_num)
      have hcR_nn : 0 ≤ cRefute ^ t := by rw [cRefute_eq]; positivity
      have h64 : 2 * cWeak t ≤ (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t := by
        rw [cWeak_eq]
        have h64_le : (64 : ℝ) ≤ (2 : ℝ) ^ (1000 * t + 500) := by
          calc (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (1000 * t + 500) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc 2 * (32 * cRefute ^ t) = 64 * cRefute ^ t := by ring
          _ ≤ (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t :=
              mul_le_mul_of_nonneg_right h64_le hcR_nn
      have hhalf : cWeak t * (n : ℝ) * ((n : ℝ) / r) ^ ((t : ℝ) / 2 - 1) * Real.log n ≤
          (m' : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        calc cWeak t * (n : ℝ) * ((n : ℝ) / r) ^ ((t : ℝ) / 2 - 1) * Real.log n * 2
            = (2 * cWeak t) * ((n : ℝ) * ((n : ℝ) / r) ^ ((t : ℝ) / 2 - 1)) * Real.log n := by
              ring
          _ ≤ ((2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t) *
                (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by gcongr
          _ ≤ m' := hm'_ge
      exact hhalf.trans hdense
    have hweak := thm_weak_refutation hn (by omega) hr_ge_t h8r_le_n hη hDα Hα hmα_ge
    refine ⟨fun y ↦ Hα.xorVal (projα y) ≤ 1 - 1 / (8 * (L : ℝ)), ?_, ?_⟩
    · intro y hy x
      rw [UniformMultiHypergraph.xorVal_eq, WeightedKXORScheme.val_le_iff] at hy
      have hx := hy x
      rw [WeightedKXORScheme.eval_eq_sum_div, abs_div,
        abs_of_pos (by exact_mod_cast hmα_pos : (0 : ℝ) < mα),
        div_le_iff₀ (by exact_mod_cast hmα_pos : (0 : ℝ) < mα)] at hx
      have hsum_eq : (∑ j ∈ topSub, signVal (y j) * chi ℝ (oddImage (vmap j) α) x) =
          ∑ u : Fin mα, Hα.toKXORScheme.weights u * signVal (projα y u) *
            chi ℝ (Hα.toKXORScheme.hypergraph.edges u) x := by
        rw [← Finset.sum_coe_sort topSub, ← eα.sum_comp]
        refine sum_congr rfl fun u _ ↦ ?_
        simp [Hα, projα]
      have hmα_le : (mα : ℝ) ≤ m' := by
        have : #topSub ≤ m' := (card_filter_le _ _).trans_eq (by simp)
        exact_mod_cast this
      have h18_nn : (0 : ℝ) ≤ 1 - 1 / (8 * (L : ℝ)) := by
        have : (1 : ℝ) ≤ 8 * (L : ℝ) := by
          linarith only [show (1 : ℝ) ≤ L by exact_mod_cast hL_pos]
        have : 1 / (8 * (L : ℝ)) ≤ 1 := div_le_one_of_le₀ this (by positivity)
        linarith only [this]
      rw [hsum_eq, abs_div, abs_of_pos hm'R, div_le_iff₀ hm'R]
      calc |∑ u : Fin mα, _| ≤ (1 - 1 / (8 * (L : ℝ))) * mα := hx
        _ ≤ (1 - 1 / (8 * (L : ℝ))) * m' := by gcongr
    · have hmap_eq :
          (D'.toOuterMeasure {y | ¬(Hα.xorVal (projα y) ≤ 1 - 1 / (8 * (L : ℝ)))}).toReal =
          (Dα.toOuterMeasure {z | ¬(Hα.xorVal z ≤ 1 - 1 / (8 * (L : ℝ)))}).toReal := by
        rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite]
        exact (sum_map_mul D' projα
          (fun z ↦ if z ∈ {z | ¬(Hα.xorVal z ≤ 1 - 1 / (8 * (L : ℝ)))} then (1 : ℝ) else 0)).symm
      rw [hmap_eq]
      have hcomp := toOuterMeasure_toReal_add_compl Dα
        {z : Fin mα → Bool | Hα.xorVal z ≤ 1 - 1 / (8 * (L : ℝ))}
      have hfail : (Dα.toOuterMeasure {z | ¬(Hα.xorVal z ≤ 1 - 1 / (8 * (L : ℝ)))}).toReal ≤
          2 * η + 4 * (L : ℝ) / mα := by
        have heq : {z : Fin mα → Bool | ¬(Hα.xorVal z ≤ 1 - 1 / (8 * (L : ℝ)))} =
            {z | Hα.xorVal z ≤ 1 - 1 / (8 * (L : ℝ))}ᶜ := rfl
        rw [heq]
        linarith only [hcomp, hweak]
      have hterm1 : 2 * η ≤ 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
        have hη' : η ≤ ((2 : ℝ) ^ (100 * t))⁻¹ * ((n : ℝ) ^ t)⁻¹ := by
          rw [cBias_eq, _root_.zpow_neg, zpow_natCast, mul_pow, ← pow_mul, mul_inv] at hη_small
          exact hη_small
        have h2mul : 2 * (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t) ≤ (2 : ℝ) ^ (100 * t) := by
          have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * t) := by
            have : t + 1 ≤ 2 ^ (2 * t) :=
              (show t + 1 ≤ 2 * t by omega).trans Nat.lt_two_pow_self.le
            exact_mod_cast this
          calc 2 * (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t)
              = (2 : ℝ) ^ (4 : ℕ) * ((t + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 : ℕ)) ^ t := by
                rw [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num,
                  show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]; ring
            _ ≤ (2 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ (2 * t) := by
                rw [← pow_mul]; gcongr
            _ = (2 : ℝ) ^ (4 + 4 * t) := by rw [← pow_add, ← pow_add]; congr 1; ring
            _ ≤ (2 : ℝ) ^ (100 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hnt_ge : (n : ℝ) ≤ (n : ℝ) ^ t := le_self_pow₀ hn_ge1 (by omega)
        calc 2 * η ≤ 2 * (((2 : ℝ) ^ (100 * t))⁻¹ * ((n : ℝ) ^ t)⁻¹) := by gcongr
          _ ≤ 2 * (((2 : ℝ) ^ (100 * t))⁻¹ * (n : ℝ)⁻¹) := by gcongr
          _ = 2 / ((2 : ℝ) ^ (100 * t) * n) := by field_simp
          _ ≤ 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
              nlinarith only [h2mul, hn_pos]
      have hterm2 : 4 * (L : ℝ) / mα ≤ 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
        have ht_le_2t : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
        have hL_le : (L : ℝ) ≤
            (2 : ℝ) ^ (t + 4) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n := by
          have h1 : (1 : ℝ) ≤ (r : ℝ) * Real.log n := by
            have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
            nlinarith only [hr1, hlogn_ge1]
          have hceil : (⌈(r : ℝ) * Real.log n⌉₊ : ℝ) ≤ 2 * ((r : ℝ) * Real.log n) := by
            have h0 : (0 : ℝ) ≤ (r : ℝ) * Real.log n := by linarith only [h1]
            have hlt := Nat.ceil_lt_add_one h0
            linarith only [hlt, h1]
          have hL1 : (L : ℝ) ≤
              16 * (t : ℝ) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n := by
            dsimp only [L]; push_cast
            nlinarith only [hceil, hr_le, show 0 < Real.log n by linarith only [hlogn_ge1]]
          calc (L : ℝ) ≤ 16 * (t : ℝ) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n := hL1
            _ ≤ (2 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ t * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) *
                  Real.log n := by gcongr; norm_num
            _ = (2 : ℝ) ^ (t + 4) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n := by
                rw [pow_add]; ring
        have h8L_le : 4 * (L : ℝ) / mα ≤ 8 * (L : ℝ) / m' := by
          have hmα_posR : (0 : ℝ) < mα := by exact_mod_cast hmα_pos
          rw [div_le_div_iff₀ hmα_posR hm'R]
          nlinarith only [hdense, hL_posR]
        have hbound : 8 * (L : ℝ) * (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) ≤ m' := by
          have h1 : (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * n ≤
              (n : ℝ) ^ (adaptiveStretchExp t) := by
            conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]
            apply Real.rpow_le_rpow_of_exponent_le hn_ge1
            have := one_add_two_div_le_adaptiveStretchExp ht
            have hpos : (0 : ℝ) < 1 / (adaptiveDenom t : ℝ) := by positivity
            have h2 : 2 / (adaptiveDenom t : ℝ) = 2 * (1 / (adaptiveDenom t : ℝ)) := by ring
            linarith only [this, hpos, h2]
          have hlog15 : Real.log n ≤ (Real.log n) ^ 5 := le_self_pow₀ hlogn_ge1 (by norm_num)
          have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * t) := by
            have : t + 1 ≤ 2 ^ (2 * t) :=
              (show t + 1 ≤ 2 * t by omega).trans Nat.lt_two_pow_self.le
            exact_mod_cast this
          have hcR1 : (1 : ℝ) ≤ cRefute ^ t := by
            rw [cRefute_eq]; exact one_le_pow₀ (by norm_num)
          calc 8 * (L : ℝ) * (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n)
              ≤ 8 * ((2 : ℝ) ^ (t + 4) * (n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * Real.log n) *
                  (8 * (2 : ℝ) ^ (2 * t) * ((2 : ℝ) ^ (2 : ℕ)) ^ t * n) := by
                  rw [show ((2 : ℝ) ^ (2 : ℕ)) = 4 by norm_num]; gcongr
            _ = (2 : ℝ) ^ (6 : ℕ) * (2 : ℝ) ^ (t + 4) * (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ (2 * t) *
                  ((n : ℝ) ^ (1 / (adaptiveDenom t : ℝ)) * n) * Real.log n := by
                  rw [← pow_mul, show (2 : ℝ) ^ (6 : ℕ) = 8 * 8 by norm_num]; ring
            _ ≤ (2 : ℝ) ^ (5 * t + 10) * (n : ℝ) ^ (adaptiveStretchExp t) *
                  (Real.log n) ^ 5 := by
                  rw [← pow_add, ← pow_add, ← pow_add,
                    show 6 + (t + 4) + 2 * t + 2 * t = 5 * t + 10 by ring]
                  gcongr
            _ ≤ (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t *
                  (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
                  have hpow : (2 : ℝ) ^ (5 * t + 10) ≤
                      (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t :=
                    (pow_le_pow_right₀ (by norm_num) (by omega)).trans
                      (le_mul_of_one_le_right (by positivity) hcR1)
                  gcongr
            _ ≤ m' := hm'_ge
        have hdiv : 8 * (L : ℝ) / m' ≤ 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by
          rw [div_le_div_iff₀ hm'R (by positivity), one_mul]
          exact hbound
        exact h8L_le.trans hdiv
      have hsum : 1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) +
          1 / (8 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) =
          1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) := by ring
      linarith only [hfail, hterm1, hterm2, hsum]
  · push Not at hdense
    refine ⟨fun _ ↦ True, fun y _ x ↦ ?_, ?_⟩
    · rw [abs_div, abs_of_pos hm'R, div_le_iff₀ hm'R]
      have habs : |∑ j ∈ topSub, signVal (y j) * chi ℝ (oddImage (vmap j) α) x| ≤
          (#topSub : ℝ) := by
        calc _ ≤ ∑ j ∈ topSub, |signVal (y j) * chi ℝ (oddImage (vmap j) α) x| :=
              abs_sum_le_sum_abs _ _
          _ = (#topSub : ℝ) := by
              simp only [abs_mul, abs_signVal, abs_chi, mul_one, sum_const, nsmul_eq_mul]
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (8 * (L : ℝ)) := by
        have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL_pos
        have : 1 / (8 * (L : ℝ)) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith only [hL1])
        linarith only [this]
      have h1 : (#topSub : ℝ) ≤ (1 / 2 : ℝ) * m' := by linarith only [hdense]
      exact habs.trans (h1.trans (mul_le_mul_of_nonneg_right hhalf hm'R.le))
    · have hempty : {y : Fin m' → Bool | ¬True} = ∅ := by ext; simp
      have h0 : D'.toOuterMeasure ∅ = 0 := D'.toOuterMeasure.empty
      rw [hempty, h0, ENNReal.toReal_zero]
      positivity

/-- Small-`n` regime (`2 ≤ n < 32 * t`) of Theorem 11 via the direct `2 ^ n` union bound. -/
private theorem adaptive_bit_probe_small_n {t n m : ℕ}
    (ht : 3 ≤ t) (hn : 2 ≤ n) (hn_lt : n < 32 * t)
    {η : ℝ} (hη : 0 ≤ η) (hη_small : η ≤ (cBias * (n : ℝ)) ^ (-(t : ℤ)))
    {D : PMF (Fin m → Bool)} (hD : IsSmallBias η D)
    (C : AdaptiveDTCircuit t n m Bool)
    (hm_ge : cAdaptive t * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 ≤ m) :
    (D.toOuterMeasure {b | b ∈ Set.range C.eval}).toReal ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_ge_half : (1 / 2 : ℝ) ≤ Real.log n :=
    (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hrange := prob_mem_range_le_two_pow_mul C.eval hη hD
  have hm_ge_big : 2 * n + 10 ≤ m := by
    have h1 : (2 * (n : ℝ) + 10) ≤ cAdaptive t * (n : ℝ) ^ (adaptiveStretchExp t) *
        (Real.log n) ^ 5 := by
      have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (adaptiveStretchExp t) := by
        apply Real.one_le_rpow hn_ge1
        have := one_add_two_div_le_adaptiveStretchExp ht
        have hpos : (0 : ℝ) < 2 / (adaptiveDenom t : ℝ) := by
          rw [adaptiveDenom_eq]; split_ifs <;> positivity
        linarith only [this, hpos]
      have hlog5 : (1 / 32 : ℝ) ≤ (Real.log n) ^ 5 := by
        calc (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ (5 : ℕ) := by norm_num
          _ ≤ (Real.log n) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hlogn_ge_half 5
      have hcR1 : (1 : ℝ) ≤ cRefute ^ t := by rw [cRefute_eq]; exact one_le_pow₀ (by norm_num)
      have h2n10 : (2 * (n : ℝ) + 10) ≤ (2 : ℝ) ^ (2 ^ t + 1000 * t + 495) := by
        have hnat : 2 * n + 10 ≤ 2 ^ (2 ^ t + 1000 * t + 495) := by
          have hlt : 2 * n + 10 ≤ 2 ^ t + 1000 * t + 495 := by
            have := Nat.zero_le (2 ^ t); omega
          exact hlt.trans Nat.lt_two_pow_self.le
        exact_mod_cast hnat
      calc (2 * (n : ℝ) + 10)
          ≤ (2 : ℝ) ^ (2 ^ t + 1000 * t + 495) := h2n10
        _ = (2 : ℝ) ^ (2 ^ t + 1000 * t + 500) * 1 * 1 * (1 / 32 : ℝ) := by
            have hpow : (2 : ℝ) ^ (2 ^ t + 1000 * t + 500) =
                (2 : ℝ) ^ (2 ^ t + 1000 * t + 495) * (2 : ℝ) ^ (5 : ℕ) := by
              rw [show 2 ^ t + 1000 * t + 500 = (2 ^ t + 1000 * t + 495) + 5 by omega, pow_add]
            rw [hpow, mul_one, mul_one, mul_assoc,
              show (2 : ℝ) ^ (5 : ℕ) * (1 / 32 : ℝ) = 1 by norm_num, mul_one]
        _ ≤ (2 : ℝ) ^ (2 ^ t + 1000 * t + 500) * cRefute ^ t *
              (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by gcongr
        _ = cAdaptive t * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 := by
            rw [cAdaptive_eq]
    exact_mod_cast h1.trans hm_ge
  have hterm1 : (2 : ℝ) ^ n * ((2 : ℝ) ^ m)⁻¹ ≤ 1 / (2 * (n : ℝ)) := by
    have h2m : ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ (2 * n + 10))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hm_ge_big)
    calc (2 : ℝ) ^ n * ((2 : ℝ) ^ m)⁻¹
        ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ (2 * n + 10))⁻¹ :=
          mul_le_mul_of_nonneg_left h2m (by positivity)
      _ = 1 / (2 : ℝ) ^ (n + 10) := by
          rw [show 2 * n + 10 = n + (n + 10) by ring, pow_add, mul_inv]; field_simp
      _ ≤ 1 / (2 * (n : ℝ)) := by
          apply div_le_div_of_nonneg_left zero_le_one (by positivity)
          have hnat : 2 * n ≤ 2 ^ (n + 10) := by
            calc 2 * n ≤ 2 * (2 ^ n) := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
              _ = 2 ^ (n + 1) := by rw [pow_succ']
              _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast hnat
  have hterm2 : (2 : ℝ) ^ n * η ≤ 1 / (2 * (n : ℝ)) := by
    have hη' : η ≤ ((2 : ℝ) ^ (100 * t))⁻¹ * ((n : ℝ) ^ t)⁻¹ := by
      rw [cBias_eq, _root_.zpow_neg, zpow_natCast, mul_pow, ← pow_mul, mul_inv] at hη_small
      exact hη_small
    have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (32 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnt : (n : ℝ) ≤ (n : ℝ) ^ t := le_self_pow₀ hn_ge1 (by omega)
    calc (2 : ℝ) ^ n * η
        ≤ (2 : ℝ) ^ (32 * t) * (((2 : ℝ) ^ (100 * t))⁻¹ * ((n : ℝ) ^ t)⁻¹) :=
          mul_le_mul h2n hη' hη (by positivity)
      _ ≤ (2 : ℝ) ^ (32 * t) * (((2 : ℝ) ^ (100 * t))⁻¹ * (n : ℝ)⁻¹) := by gcongr
      _ = 1 / ((2 : ℝ) ^ (68 * t) * (n : ℝ)) := by
          rw [show 100 * t = 32 * t + 68 * t by ring, pow_add, mul_inv]; field_simp
      _ ≤ 1 / (2 * (n : ℝ)) := by
          apply div_le_div_of_nonneg_left zero_le_one (by positivity)
          have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (68 * t) := le_self_pow₀ (by norm_num) (by omega)
          nlinarith only [h2ge, hn_pos]
  have hsum : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by ring
  rw [mul_add] at hrange
  linarith only [hrange, hterm1, hterm2, hsum]

/-! ### Theorem 11 (`thm:adaptive-bit-probe`, `main.tex:729-747`) -/

/-- **Theorem 11 (`thm:adaptive-bit-probe`, `main.tex:729-747`)**:
For every `t ≥ 3`, `n ≥ 2`, any `η`-biased distribution `D` over `Fin m → Bool` with
`η ≤ adaptiveBias t n`, and any `t`-query adaptive decision-tree circuit
`C : AdaptiveDTCircuit t n m Bool`, whenever
`m ≥ cAdaptive t * n ^ (adaptiveStretchExp t) * (log n) ^ 5`, we have
`Pr_{b ~ D}[b ∈ Set.range C.eval] ≤ 1 / n`. -/
theorem thm_adaptive_bit_probe {t n m : ℕ}
    (ht : 3 ≤ t) (hn : 2 ≤ n)
    {η : ℝ} (hη : 0 ≤ η) (hη_le : η ≤ adaptiveBias t n)
    {D : PMF (Fin m → Bool)} (hD : IsSmallBias η D)
    (C : AdaptiveDTCircuit t n m Bool)
    (hm_ge : cAdaptive t * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 ≤ m) :
    (D.toOuterMeasure {b | b ∈ Set.range C.eval}).toReal ≤ 1 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hη_small : η ≤ (cBias * (n : ℝ)) ^ (-(t : ℤ)) := by
    rw [adaptiveBias_eq] at hη_le
    exact hη_le.trans (min_le_left _ _)
  by_cases hn_big : 32 * t ≤ n
  · -- Large-`n` Kikuchi + Weak-Refutation regime (`n ≥ 32 * t`)
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log n := by
      have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he
        _ ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ n by omega))
    -- Step 1: Canonical tree normalization + pigeonhole over `2 ^ (2 ^ t)` leaf tables
    have hnorm : ∀ i : Fin m, ∃ (leaf : (Fin t → Bool) → Bool) (vars : Fin (2 ^ t - 1) → Fin n),
        ∀ x : Fin n → Bool, (C.tree i).eval x = (canonTree t leaf).eval (fun j ↦ x (vars j)) :=
      fun i ↦ exists_canonTree_repr (by omega) (C.tree i) (C.depth_le i)
    choose leaf_i vars_i heval_i using hnorm
    have hpig : ∃ leaf₀ : (Fin t → Bool) → Bool,
        (m : ℝ) / (2 : ℝ) ^ (2 ^ t) ≤ (#(univ.filter (fun i : Fin m ↦ leaf_i i = leaf₀)) : ℝ) := by
      have hsum : ∑ leaf : (Fin t → Bool) → Bool,
            (#(univ.filter (fun i : Fin m ↦ leaf_i i = leaf)) : ℝ) = (m : ℝ) := by
        have hnat : ∑ leaf : (Fin t → Bool) → Bool,
            #(univ.filter (fun i : Fin m ↦ leaf_i i = leaf)) = m := by
          have h1 := card_eq_sum_card_fiberwise (f := leaf_i) (s := (univ : Finset (Fin m)))
            (t := univ) (fun _ _ ↦ mem_univ _)
          simpa using h1.symm
        exact_mod_cast hnat
      by_contra hnone
      push Not at hnone
      have hlt : (m : ℝ) < (m : ℝ) := by
        calc (m : ℝ) = ∑ leaf : (Fin t → Bool) → Bool,
              (#(univ.filter (fun i : Fin m ↦ leaf_i i = leaf)) : ℝ) := hsum.symm
          _ < ∑ _leaf : (Fin t → Bool) → Bool, (m : ℝ) / (2 : ℝ) ^ (2 ^ t) :=
              sum_lt_sum_of_nonempty univ_nonempty (fun leaf _ ↦ hnone leaf)
          _ = (2 : ℝ) ^ (2 ^ t) * ((m : ℝ) / (2 : ℝ) ^ (2 ^ t)) := by simp [sum_const]
          _ = (m : ℝ) := mul_div_cancel₀ _ (by positivity)
      exact lt_irrefl _ hlt
    obtain ⟨leaf₀, hI_ge⟩ := hpig
    let I : Finset (Fin m) := univ.filter (fun i : Fin m ↦ leaf_i i = leaf₀)
    let m' : ℕ := #I
    have hm'_ge : (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t *
        (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 ≤ m' := by
      have h1 : (2 : ℝ) ^ (1000 * t + 500) * cRefute ^ t *
          (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 =
          (cAdaptive t * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5) /
            (2 : ℝ) ^ (2 ^ t) := by
        have hpow : (2 : ℝ) ^ (2 ^ t + 1000 * t + 500) =
            (2 : ℝ) ^ (1000 * t + 500) * (2 : ℝ) ^ (2 ^ t) := by
          rw [show 2 ^ t + 1000 * t + 500 = (1000 * t + 500) + 2 ^ t by omega, pow_add]
        rw [cAdaptive_eq, hpow, eq_div_iff (by positivity)]
        ac_rfl
      rw [h1]
      exact (div_le_div_of_nonneg_right hm_ge (by positivity)).trans hI_ge
    have hm'_pos : 0 < m' := by
      have hc_pos : 0 < cRefute ^ t := by rw [cRefute_eq]; positivity
      have hpos : (0 : ℝ) < m' := lt_of_lt_of_le (by positivity) hm'_ge
      exact_mod_cast hpos
    have hm'R : (0 : ℝ) < m' := by exact_mod_cast hm'_pos
    let eI : Fin m' ≃ I := (Finset.equivFin I).symm
    let proj (b : Fin m → Bool) : Fin m' → Bool := fun j ↦ b (eI j).1
    let D' : PMF (Fin m' → Bool) := D.map proj
    have hD' : IsSmallBias η D' := isSmallBias_marginal hD I
    let T₀ : DecisionTree (Fin (2 ^ t - 1)) Bool := canonTree t leaf₀
    have hT₀_dep : T₀.depth ≤ t := depth_canonTree_le t leaf₀
    let g : (Fin (2 ^ t - 1) → Bool) → ℝ := fun z ↦ signVal (T₀.eval z)
    let supp : Finset (Finset (Fin (2 ^ t - 1))) := univ.filter (fun α ↦ fourierCoeff g α ≠ 0)
    have hsupp_card : #supp ≤ 4 ^ t := card_fourierSupport_decisionTree_le T₀ hT₀_dep
    have hdeg_le : ∀ α ∈ supp, #α ≤ t := by
      intro α hα
      by_contra hgt
      push Not at hgt
      exact (mem_filter.mp hα).2 (fourierCoeff_decisionTree_eq_zero_of_gt T₀ hT₀_dep α hgt)
    have hL1_top : (∑ α ∈ supp with #α = t, |fourierCoeff g α|) ≤ 1 := by
      have hsub : supp.filter (fun α ↦ #α = t) ⊆ univ.filter (fun α ↦ #α = t) :=
        filter_subset_filter _ (subset_univ _)
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans
        (lemma_dt_fourier_weight T₀ hT₀_dep)
    -- Step 2: Set Kikuchi level `r` and thresholds `L`, `ε'`
    let r : ℕ := adaptiveLevelR t n
    let L : ℕ := 4 * ⌈(r : ℝ) * Real.log n⌉₊
    let ε' : ℝ := 1 / ((2 : ℝ) ^ (3 * t + 1) * (8 * (L : ℝ)))
    have hr_ge_t : t ≤ r := by
      dsimp only [r]; rw [adaptiveLevelR_eq]; exact le_max_left _ _
    have hL_pos : 0 < L := by
      have : 0 < ⌈(r : ℝ) * Real.log n⌉₊ :=
        Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast (show 0 < r by omega))
          (by linarith only [hlogn_ge1]))
      dsimp only [L]; omega
    -- Step 3: Lower-arity schemes `schemesLower s α` for `s < t`, `α ∈ supp`
    have htn : t ≤ n := by omega
    let dummyEdge (s : Fin t) : Finset (Fin n) :=
      (Finset.range s.val).attach.image (fun j ↦ ⟨j.val, by
        have hj := Finset.mem_range.mp j.2; omega⟩)
    have hdummy_card : ∀ s : Fin t, #(dummyEdge s) = s.val := fun s ↦ by
      rw [card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h))]
      simp
    let schemesLower (s : Fin t) (α : Finset (Fin (2 ^ t - 1))) : WeightedKXORScheme s.val n m' :=
      { hypergraph :=
          { edges := fun j ↦
              if #(oddImage (vars_i (eI j).1) α) = s.val then oddImage (vars_i (eI j).1) α
              else dummyEdge s
            card_eq := fun j ↦ by
              split_ifs with hc
              · exact hc
              · exact hdummy_card s }
        weights := fun j ↦ if #(oddImage (vars_i (eI j).1) α) = s.val then 1 else 0
        abs_weight_le_one := fun j ↦ by split_ifs <;> norm_num }
    have hex_lo : ∀ (s : Fin t) (α : Finset (Fin (2 ^ t - 1))),
        ∃ cert : (Fin m' → Bool) → Prop,
          (∀ y, cert y → (schemesLower s α).val y ≤ ε') ∧
          (D'.toOuterMeasure {y | ¬cert y}).toReal ≤
            1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) :=
      fun s α ↦ refute_adaptive_lower_scheme ht hn_big s.isLt hm'_pos hη hη_le hD'
        (schemesLower s α) hm'_ge
    choose certLo hsoundLo hfailLo using hex_lo
    -- Step 4: Top-arity (`#α = t`) weak-refutation certificates on `I_α = {j | #(oddImage) = t}`
    let topSub (α : Finset (Fin (2 ^ t - 1))) : Finset (Fin m') :=
      univ.filter (fun j : Fin m' ↦ #(oddImage (vars_i (eI j).1) α) = t)
    let topVal (α : Finset (Fin (2 ^ t - 1))) (y : Fin m' → Bool) (x : Fin n → Bool) : ℝ :=
      (∑ j ∈ topSub α, signVal (y j) * chi ℝ (oddImage (vars_i (eI j).1) α) x) / m'
    have hex_hi : ∀ α : Finset (Fin (2 ^ t - 1)),
        ∃ cert : (Fin m' → Bool) → Prop,
          (∀ y, cert y → ∀ x : Fin n → Bool, |topVal α y x| ≤ 1 - 1 / (8 * (L : ℝ))) ∧
          (D'.toOuterMeasure {y | ¬cert y}).toReal ≤
            1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n) :=
      fun α ↦ adaptive_top_cert ht hn_big hm'_pos hη hη_small hD' hm'_ge
        (fun j ↦ vars_i (eI j).1) α
    choose certHi hsoundHi hfailHi using hex_hi
    -- Step 5: Combine certificates and prove soundness (`cert b → b ∉ Set.range C.eval`)
    let cert (b : Fin m → Bool) : Prop :=
      (∀ s : Fin t, ∀ α ∈ supp, certLo s α (proj b)) ∧
        (∀ α ∈ supp, #α = t → certHi α (proj b))
    have hsound : ∀ b, cert b → b ∉ Set.range C.eval := by
      intro b ⟨hlo, hhi⟩ ⟨x, hx⟩
      let y : Fin m' → Bool := proj b
      have hcorr1 : (∑ j : Fin m', signVal (C.eval x (eI j).1) * signVal (y j)) / m' = 1 := by
        have hterm : ∀ j : Fin m', signVal (C.eval x (eI j).1) * signVal (y j) = 1 := fun j ↦ by
          dsimp only [y, proj]
          rw [hx, signVal_mul_self]
        simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact div_self hm'R.ne'
      have hbit : ∀ j : Fin m',
          signVal (C.eval x (eI j).1) * signVal (y j) =
            ∑ α ∈ supp, fourierCoeff g α *
              ((∑ s : Fin t, (schemesLower s α).weights j * signVal (y j) *
                chi ℝ ((schemesLower s α).hypergraph.edges j) x) +
               (if j ∈ topSub α then signVal (y j) * chi ℝ (oddImage (vars_i (eI j).1) α) x
                else 0)) := by
        intro j
        have hleaf_eq : leaf_i (eI j).1 = leaf₀ := (mem_filter.mp (eI j).2).2
        have hev : signVal (C.eval x (eI j).1) = g (fun u ↦ x (vars_i (eI j).1 u)) := by
          rw [AdaptiveDTCircuit.eval_apply, heval_i (eI j).1 x, hleaf_eq]
        rw [hev, ← sum_fourierCoeff_mul_chi g (fun u ↦ x (vars_i (eI j).1 u))]
        have hsupp_eq : (∑ α : Finset (Fin (2 ^ t - 1)),
              fourierCoeff g α * chi ℝ α (fun u ↦ x (vars_i (eI j).1 u))) =
            ∑ α ∈ supp, fourierCoeff g α * chi ℝ α (fun u ↦ x (vars_i (eI j).1 u)) := by
          symm
          refine sum_subset (subset_univ _) fun α _ hα ↦ ?_
          have h0 : fourierCoeff g α = 0 := by
            by_contra hne; exact hα (mem_filter.mpr ⟨mem_univ _, hne⟩)
          rw [h0, zero_mul]
        rw [hsupp_eq, sum_mul]
        refine sum_congr rfl fun α hα ↦ ?_
        have hchi_odd : chi ℝ α (fun u ↦ x (vars_i (eI j).1 u)) =
            chi ℝ (oddImage (vars_i (eI j).1) α) x := by
          rw [chi_eq_prod_signVal, prod_signVal_eq_chi_oddImage]
        rw [hchi_odd, mul_assoc]
        congr 1
        have hcard_le : #(oddImage (vars_i (eI j).1) α) ≤ t :=
          (card_oddImage_le _ _).trans (hdeg_le α hα)
        by_cases htop : #(oddImage (vars_i (eI j).1) α) = t
        · have hmem : j ∈ topSub α := mem_filter.mpr ⟨mem_univ _, htop⟩
          have hlo0 : (∑ s : Fin t, (schemesLower s α).weights j * signVal (y j) *
              chi ℝ ((schemesLower s α).hypergraph.edges j) x) = 0 := by
            refine sum_eq_zero fun s _ ↦ ?_
            have hne : #(oddImage (vars_i (eI j).1) α) ≠ s.val := by omega
            dsimp only [schemesLower]
            rw [ite_eq_right hne, zero_mul, zero_mul]
          rw [hlo0, zero_add, ite_eq_left hmem]; ring
        · have hlt : #(oddImage (vars_i (eI j).1) α) < t := by omega
          have hnotmem : j ∉ topSub α := fun h ↦ htop (mem_filter.mp h).2
          rw [ite_eq_right hnotmem, add_zero]
          let s₀ : Fin t := ⟨#(oddImage (vars_i (eI j).1) α), hlt⟩
          rw [sum_eq_single s₀]
          · dsimp only [schemesLower, s₀]; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
          · intro s _ hs
            have hne : #(oddImage (vars_i (eI j).1) α) ≠ s.val := fun h ↦ hs (Fin.ext h.symm)
            dsimp only [schemesLower]; rw [ite_eq_right hne, zero_mul, zero_mul]
          · intro h; exact absurd (mem_univ _) h
      have hwHat_le1 : ∀ α : Finset (Fin (2 ^ t - 1)), |fourierCoeff g α| ≤ 1 := fun α ↦ by
        rw [fourierCoeff_eq_sum, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card (Fin (2 ^ t - 1)))]
        have h1 : |∑ z : Fin (2 ^ t - 1) → Bool, g z * chi ℝ α z| ≤
            (2 : ℝ) ^ Fintype.card (Fin (2 ^ t - 1)) := by
          calc _ ≤ ∑ z : Fin (2 ^ t - 1) → Bool, |g z * chi ℝ α z| := abs_sum_le_sum_abs _ _
            _ = ∑ _z : Fin (2 ^ t - 1) → Bool, (1 : ℝ) := by
                refine sum_congr rfl fun z _ ↦ by
                  dsimp only [g]; rw [abs_mul, abs_signVal, abs_chi, mul_one]
            _ = (2 : ℝ) ^ Fintype.card (Fin (2 ^ t - 1)) := by simp
        exact (div_le_one (by positivity)).mpr h1
      have hcorr_eq : (∑ j : Fin m', signVal (C.eval x (eI j).1) * signVal (y j)) / m' =
          (∑ α ∈ supp, fourierCoeff g α * ∑ s : Fin t, (schemesLower s α).eval y x) +
            (∑ α ∈ supp, fourierCoeff g α * topVal α y x) := by
        simp_rw [hbit, mul_add, sum_add_distrib, add_div]
        congr 1
        · rw [sum_comm, sum_div]
          refine sum_congr rfl fun α _ ↦ ?_
          rw [← mul_sum, mul_div_assoc, sum_comm, sum_div]
          congr 1
          refine sum_congr rfl fun s _ ↦ ?_
          rw [WeightedKXORScheme.eval_eq_sum_div]
        · rw [sum_comm, sum_div]
          refine sum_congr rfl fun α _ ↦ ?_
          rw [← mul_sum, mul_div_assoc]
          congr 1
          dsimp only [topVal]
          congr 1
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      have htop_zero : ∀ α ∈ supp, #α ≠ t → topVal α y x = 0 := by
        intro α hα hne
        have hlt : #α < t := lt_of_le_of_ne (hdeg_le α hα) hne
        have hempty : topSub α = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro j hj
          have h1 := (mem_filter.mp hj).2
          have h2 := card_oddImage_le (vars_i (eI j).1) α
          omega
        dsimp only [topVal]; rw [hempty, sum_empty, zero_div]
      have hlo_sum : (∑ α ∈ supp, fourierCoeff g α * ∑ s : Fin t, (schemesLower s α).eval y x) ≤
          1 / (16 * (L : ℝ)) := by
        have ht_le_2t : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
        have hε'_nn : 0 ≤ ε' := by dsimp only [ε']; positivity
        calc _ ≤ ∑ α ∈ supp, |fourierCoeff g α * ∑ s : Fin t, (schemesLower s α).eval y x| :=
              sum_le_sum fun α _ ↦ le_abs_self _
          _ ≤ ∑ α ∈ supp, (1 * ∑ _s : Fin t, ε') := by
              refine sum_le_sum fun α hα ↦ ?_
              rw [abs_mul]
              refine mul_le_mul (hwHat_le1 α) ?_ (abs_nonneg _) zero_le_one
              calc |∑ s : Fin t, (schemesLower s α).eval y x|
                  ≤ ∑ s : Fin t, |(schemesLower s α).eval y x| := abs_sum_le_sum_abs _ _
                _ ≤ ∑ s : Fin t, (schemesLower s α).val y :=
                    sum_le_sum fun s _ ↦ (schemesLower s α).abs_eval_le_val y x
                _ ≤ ∑ _s : Fin t, ε' := sum_le_sum fun s _ ↦ hsoundLo s α y (hlo s α hα)
          _ = (#supp : ℝ) * (t : ℝ) * ε' := by
              simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ (4 : ℝ) ^ t * (2 : ℝ) ^ t * ε' := by gcongr; exact_mod_cast hsupp_card
          _ = (2 : ℝ) ^ (3 * t) * (1 / ((2 : ℝ) ^ (3 * t + 1) * (8 * (L : ℝ)))) := by
              have h42 : (4 : ℝ) ^ t * (2 : ℝ) ^ t = (2 : ℝ) ^ (3 * t) := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_add]
                congr 1; ring
              rw [h42]
          _ = 1 / (16 * (L : ℝ)) := by
              rw [pow_succ]
              have h2pos : (2 : ℝ) ^ (3 * t) ≠ 0 := by positivity
              field_simp; ring
      have hhi_sum : (∑ α ∈ supp, fourierCoeff g α * topVal α y x) ≤ 1 - 1 / (8 * (L : ℝ)) := by
        have hfilt : (∑ α ∈ supp, fourierCoeff g α * topVal α y x) =
            ∑ α ∈ supp with #α = t, fourierCoeff g α * topVal α y x := by
          symm
          refine sum_subset (filter_subset _ _) fun α hα hnot ↦ ?_
          have hne : #α ≠ t := fun heq ↦ hnot (mem_filter.mpr ⟨hα, heq⟩)
          rw [htop_zero α hα hne, mul_zero]
        rw [hfilt]
        have h18_nn : (0 : ℝ) ≤ 1 - 1 / (8 * (L : ℝ)) := by
          have h1 : (1 : ℝ) ≤ 8 * (L : ℝ) := by
            linarith only [show (1 : ℝ) ≤ L by exact_mod_cast hL_pos]
          have h2 : 1 / (8 * (L : ℝ)) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
          linarith only [h2]
        calc ∑ α ∈ supp with #α = t, fourierCoeff g α * topVal α y x
            ≤ ∑ α ∈ supp with #α = t, |fourierCoeff g α * topVal α y x| :=
                sum_le_sum fun α _ ↦ le_abs_self _
          _ ≤ ∑ α ∈ supp with #α = t, |fourierCoeff g α| * (1 - 1 / (8 * (L : ℝ))) := by
                refine sum_le_sum fun α hα ↦ ?_
                rw [abs_mul]
                have hαs := (mem_filter.mp hα).1
                have hαt := (mem_filter.mp hα).2
                exact mul_le_mul_of_nonneg_left (hsoundHi α y (hhi α hαs hαt) x) (abs_nonneg _)
          _ = (∑ α ∈ supp with #α = t, |fourierCoeff g α|) * (1 - 1 / (8 * (L : ℝ))) :=
                (sum_mul _ _ _).symm
          _ ≤ 1 * (1 - 1 / (8 * (L : ℝ))) := mul_le_mul_of_nonneg_right hL1_top h18_nn
          _ = 1 - 1 / (8 * (L : ℝ)) := one_mul _
      have hpos16 : (0 : ℝ) < 1 / (16 * (L : ℝ)) := by positivity
      have h8eq : 1 / (8 * (L : ℝ)) = 2 * (1 / (16 * (L : ℝ))) := by ring
      linarith only [hcorr1, hcorr_eq, hlo_sum, hhi_sum, hpos16, h8eq]
    -- Step 6: Union bound over `(s, α) ∈ univ ×ˢ supp` and `α ∈ supp`
    let badLo : Set (Fin m → Bool) :=
      ⋃ p ∈ (univ : Finset (Fin t)) ×ˢ supp, {b : Fin m → Bool | ¬certLo p.1 p.2 (proj b)}
    let badHi : Set (Fin m → Bool) :=
      ⋃ α ∈ supp, {b : Fin m → Bool | ¬certHi α (proj b)}
    have hsub : {b : Fin m → Bool | b ∈ Set.range C.eval} ⊆ badLo ∪ badHi := by
      intro b hb
      have hnc : ¬cert b := fun hc ↦ hsound b hc hb
      dsimp only [cert] at hnc
      rw [not_and_or] at hnc
      rcases hnc with h1 | h2
      · push Not at h1
        obtain ⟨s, α, hα, hf⟩ := h1
        exact Or.inl (Set.mem_biUnion (mem_product.mpr ⟨mem_univ s, hα⟩)
          (show b ∈ {b | ¬certLo (s, α).1 (s, α).2 (proj b)} from hf))
      · push Not at h2
        obtain ⟨α, hα, _, hf⟩ := h2
        exact Or.inr (Set.mem_biUnion hα hf)
    have hmap_prob : ∀ P : (Fin m' → Bool) → Prop,
        (D.toOuterMeasure {b : Fin m → Bool | P (proj b)}).toReal =
          (D'.toOuterMeasure {y : Fin m' → Bool | P y}).toReal := fun P ↦ by
      rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite]
      exact (sum_map_mul D proj (fun y ↦ if y ∈ {y | P y} then (1 : ℝ) else 0)).symm
    have hbadLo_le : (D.toOuterMeasure badLo).toReal ≤
        ((t : ℝ) * (#supp : ℝ)) * (1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n)) := by
      calc (D.toOuterMeasure badLo).toReal
          ≤ ∑ p ∈ (univ : Finset (Fin t)) ×ˢ supp,
              (D.toOuterMeasure {b | ¬certLo p.1 p.2 (proj b)}).toReal :=
            pmf_prob_biUnion_le D ((univ : Finset (Fin t)) ×ˢ supp)
              (fun p ↦ {b | ¬certLo p.1 p.2 (proj b)})
        _ = ∑ p ∈ (univ : Finset (Fin t)) ×ˢ supp,
              (D'.toOuterMeasure {y | ¬certLo p.1 p.2 y}).toReal :=
            sum_congr rfl fun p _ ↦ hmap_prob (fun y ↦ ¬certLo p.1 p.2 y)
        _ ≤ ∑ _p ∈ (univ : Finset (Fin t)) ×ˢ supp,
              (1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n)) :=
            sum_le_sum fun p _ ↦ hfailLo p.1 p.2
        _ = ((t : ℝ) * (#supp : ℝ)) * (1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n)) := by
            simp only [sum_const, card_product, card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul]
    have hbadHi_le : (D.toOuterMeasure badHi).toReal ≤
        (#supp : ℝ) * (1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n)) := by
      calc (D.toOuterMeasure badHi).toReal
          ≤ ∑ α ∈ supp, (D.toOuterMeasure {b | ¬certHi α (proj b)}).toReal :=
            pmf_prob_biUnion_le D supp (fun α ↦ {b | ¬certHi α (proj b)})
        _ = ∑ α ∈ supp, (D'.toOuterMeasure {y | ¬certHi α y}).toReal :=
            sum_congr rfl fun α _ ↦ hmap_prob (fun y ↦ ¬certHi α y)
        _ ≤ ∑ _α ∈ supp, (1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n)) :=
            sum_le_sum fun α _ ↦ hfailHi α
        _ = (#supp : ℝ) * (1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n)) := by
            simp only [sum_const, nsmul_eq_mul]
    have hmono : (D.toOuterMeasure {b | b ∈ Set.range C.eval}).toReal ≤
        (D.toOuterMeasure badLo).toReal + (D.toOuterMeasure badHi).toReal :=
      (ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)).trans
        (pmf_toReal_union_le D badLo badHi)
    have htot : ((t : ℝ) * (#supp : ℝ)) * (1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n)) +
        (#supp : ℝ) * (1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n)) ≤ 1 / (n : ℝ) := by
      have hsuppR : (#supp : ℝ) ≤ (4 : ℝ) ^ t := by exact_mod_cast hsupp_card
      calc _ = (((t + 1 : ℕ) : ℝ) * (#supp : ℝ)) *
              (1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n)) := by push_cast; ring
        _ ≤ (((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t) *
              (1 / (4 * ((t + 1 : ℕ) : ℝ) * (4 : ℝ) ^ t * n)) := by gcongr
        _ = 1 / (4 * (n : ℝ)) := by
            have h1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have h2 : (4 : ℝ) ^ t ≠ 0 := by positivity
            field_simp
        _ ≤ 1 / (n : ℝ) := by
            apply div_le_div_of_nonneg_left zero_le_one hn_pos
            linarith only [hn_pos]
    linarith only [hmono, hbadLo_le, hbadHi_le, htot]
  · -- Small-`n` regime (`2 ≤ n < 32 * t`): pointwise range bound `2 ^ n * (2 ^ (-m) + η) ≤ 1 / n`
    push Not at hn_big
    exact adaptive_bit_probe_small_n ht hn hn_big hη hη_small hD C hm_ge

/-! ### Theorem 3 (`thm: adaptive-ds-lb`, `main.tex:162-169`) -/

/-- **Theorem 3 (`thm: adaptive-ds-lb`, `main.tex:162-169`)**:
If a static adaptive bit-probe data structure `DS` with time `t ≥ 3` and space `S` solves a
problem `f : Fin N → Fin m → Bool` whose rows cover the support of an `η`-biased distribution `D`
over `Fin m → Bool` (`m ≥ 2`, `η ≤ adaptiveBias t (max 2 S)`), then
`S ≥ (m / (cAdaptive t * (log m) ^ 5)) ^ (1 / adaptiveStretchExp t)`, where
`adaptiveStretchExp t = t / 2 - (t - 2) / (2 * (t + 2 + 4 * 1{Even t}))`. -/
theorem thm_adaptive_ds_lb {N m S t : ℕ} {f : Fin N → Fin m → Bool}
    (ht : 3 ≤ t) (hm : 2 ≤ m)
    {η : ℝ} (hη : 0 ≤ η) (hη_le : η ≤ adaptiveBias t (max 2 S))
    {D : PMF (Fin m → Bool)} (hD : IsSmallBias η D)
    (DS : StaticAdaptiveBitProbeDS f S t)
    (hcov : ∀ b ∈ D.support, ∃ i : Fin N, f i = b) :
    ((m : ℝ) / (cAdaptive t * (Real.log m) ^ 5)) ^ (1 / adaptiveStretchExp t) ≤ S := by
  have hlogm_ge_half : (1 / 2 : ℝ) ≤ Real.log m :=
    (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
  have hlogm_pos : 0 < Real.log m := by linarith only [hlogm_ge_half]
  have hc_pos : 0 < cAdaptive t := by rw [cAdaptive_eq, cRefute_eq]; positivity
  have hexp_gt1 : (1 : ℝ) < adaptiveStretchExp t := by
    have h1 := one_add_two_div_le_adaptiveStretchExp ht
    have hpos : (0 : ℝ) < 2 / (adaptiveDenom t : ℝ) := by
      rw [adaptiveDenom_eq]; split_ifs <;> positivity
    linarith only [h1, hpos]
  have hexp_pos : 0 < adaptiveStretchExp t := by linarith only [hexp_gt1]
  have hmem_range : ∀ b ∈ D.support, b ∈ Set.range DS.query.eval := by
    intro b hb
    obtain ⟨i, rfl⟩ := hcov b hb
    exact ⟨DS.init i, funext fun j ↦ DS.correct i j⟩
  have hprob1 : (D.toOuterMeasure {b | b ∈ Set.range DS.query.eval}).toReal = 1 := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    have h1 : ∀ b : Fin m → Bool,
        (D b).toReal * (if b ∈ {b | b ∈ Set.range DS.query.eval} then (1 : ℝ) else 0) =
          (D b).toReal := by
      intro b
      by_cases hmem : b ∈ D.support
      · rw [ite_eq_left (show b ∈ {b | b ∈ Set.range DS.query.eval} from hmem_range b hmem),
          mul_one]
      · have h0 : D b = 0 := by simpa [PMF.mem_support_iff] using hmem
        simp [h0]
    simp_rw [h1, sum_toReal]
  have hS2 : 2 ≤ S := by
    by_contra hlt
    push Not at hlt
    have hS1 : S ≤ 1 := by omega
    have hmax2 : (max 2 S : ℕ) = 2 := by omega
    rw [hmax2] at hη_le
    have hη_le16 : η ≤ 1 / 16 := by
      rw [adaptiveBias_eq] at hη_le
      have h1 : η ≤ (cBias * ((2 : ℕ) : ℝ)) ^ (-(t : ℤ)) := hη_le.trans (min_le_left _ _)
      refine h1.trans ?_
      rw [_root_.zpow_neg, zpow_natCast]
      have hbase : (2 : ℝ) ^ (100 : ℕ) ≤ cBias * ((2 : ℕ) : ℝ) := by rw [cBias_eq]; norm_num
      have h16 : (16 : ℝ) ≤ (cBias * ((2 : ℕ) : ℝ)) ^ t := by
        calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (100 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = ((2 : ℝ) ^ (100 : ℕ)) ^ t := by rw [pow_mul]
          _ ≤ (cBias * ((2 : ℕ) : ℝ)) ^ t := pow_le_pow_left₀ (by positivity) hbase t
      exact (inv_anti₀ (by norm_num) h16).trans (by norm_num)
    have hrange := prob_mem_range_le_two_pow_mul DS.query.eval hη hD
    have h2S : (2 : ℝ) ^ S ≤ 2 := by
      calc (2 : ℝ) ^ S ≤ (2 : ℝ) ^ (1 : ℕ) := pow_le_pow_right₀ (by norm_num) hS1
        _ = 2 := by norm_num
    have h2m : ((2 : ℝ) ^ m)⁻¹ ≤ 1 / 4 := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
    have hlt1 : (2 : ℝ) ^ S * (((2 : ℝ) ^ m)⁻¹ + η) < 1 := by
      calc (2 : ℝ) ^ S * (((2 : ℝ) ^ m)⁻¹ + η)
          ≤ 2 * (1 / 4 + 1 / 16) := mul_le_mul h2S (by linarith only [h2m, hη_le16])
            (by positivity) (by norm_num)
        _ < 1 := by norm_num
    linarith only [hprob1, hrange, hlt1]
  by_contra hlt
  push Not at hlt
  have hS_pos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hmaxS : (max 2 S : ℕ) = S := max_eq_right hS2
  rw [hmaxS] at hη_le
  have hpow_lt : (S : ℝ) ^ (adaptiveStretchExp t) <
      (m : ℝ) / (cAdaptive t * (Real.log m) ^ 5) := by
    have h1 := Real.rpow_lt_rpow hS_pos.le hlt hexp_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h1
    exact h1
  have hm_gt : cAdaptive t * (S : ℝ) ^ (adaptiveStretchExp t) * (Real.log m) ^ 5 < m := by
    have h1 := (lt_div_iff₀ (mul_pos hc_pos (pow_pos hlogm_pos 5))).mp hpow_lt
    linarith only [h1]
  have hSm : (S : ℝ) ≤ m := by
    have hS_ge1 : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
    have hS_le_rpow : (S : ℝ) ≤ (S : ℝ) ^ (adaptiveStretchExp t) := by
      calc (S : ℝ) = (S : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (S : ℝ) ^ (adaptiveStretchExp t) :=
            Real.rpow_le_rpow_of_exponent_le hS_ge1 hexp_gt1.le
    have hcl_ge1 : (1 : ℝ) ≤ cAdaptive t * (Real.log m) ^ 5 := by
      have hlog5 : (1 / 32 : ℝ) ≤ (Real.log m) ^ 5 := by
        calc (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ (5 : ℕ) := by norm_num
          _ ≤ (Real.log m) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hlogm_ge_half 5
      have hc32 : (32 : ℝ) ≤ cAdaptive t := by
        rw [cAdaptive_eq]
        have hcR1 : (1 : ℝ) ≤ cRefute ^ t := by rw [cRefute_eq]; exact one_le_pow₀ (by norm_num)
        calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (2 ^ t + 1000 * t + 500) :=
              pow_le_pow_right₀ (by norm_num) (by have := Nat.zero_le (2 ^ t); omega)
          _ ≤ (2 : ℝ) ^ (2 ^ t + 1000 * t + 500) * cRefute ^ t :=
              le_mul_of_one_le_right (by positivity) hcR1
      nlinarith only [hlog5, hc32]
    have h1 : (S : ℝ) ≤ cAdaptive t * (S : ℝ) ^ (adaptiveStretchExp t) * (Real.log m) ^ 5 := by
      calc (S : ℝ) ≤ (S : ℝ) ^ (adaptiveStretchExp t) := hS_le_rpow
        _ = 1 * (S : ℝ) ^ (adaptiveStretchExp t) := (one_mul _).symm
        _ ≤ (cAdaptive t * (Real.log m) ^ 5) * (S : ℝ) ^ (adaptiveStretchExp t) :=
            mul_le_mul_of_nonneg_right hcl_ge1 (by positivity)
        _ = cAdaptive t * (S : ℝ) ^ (adaptiveStretchExp t) * (Real.log m) ^ 5 := by ring
    linarith only [h1, hm_gt]
  have hm_ge : cAdaptive t * (S : ℝ) ^ (adaptiveStretchExp t) * (Real.log S) ^ 5 ≤ m := by
    have hlogS_nn : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast (show 1 ≤ S by omega))
    have hlog_le : Real.log S ≤ Real.log m := Real.log_le_log hS_pos hSm
    have h1 : cAdaptive t * (S : ℝ) ^ (adaptiveStretchExp t) * (Real.log S) ^ 5 ≤
        cAdaptive t * (S : ℝ) ^ (adaptiveStretchExp t) * (Real.log m) ^ 5 := by gcongr
    linarith only [h1, hm_gt]
  have hle_inv := thm_adaptive_bit_probe ht hS2 hη hη_le hD DS.query hm_ge
  have hinv_le : 1 / (S : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hS2)
  linarith only [hprob1, hle_inv, hinv_le]

end Papers.arxiv_2507_22265
