module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Raphael Steiner, "Proof of
   the KAMAK tree conjecture", arXiv:2505.21367, https://arxiv.org/abs/2505.21367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2505_21367.BroomPruning

import Mathlib.Tactic

/-!
# Numerical and Combinatorial Helpers for the Section 2 Clean-Up Lemma

This module provides real-exponent numerical estimates (`lll_exp_term_le_one`,
`lll_pair_term_le_one`, `m_le_ceil_div_k`, `leaf_extension_bound`, `cleanup_max_le`,
`cleanup_degree_bound`) and combinatorial broom-extension lemmas
(`isOutArborescence_of_isSource_of_inNeighborSet_subsingleton`, `sum_outDegree_eq_sum_inDegree`,
`exists_pairwiseDisjoint_subsets_card_eq`, `extendBroomAtSinks`) used in the proofs of
**Lemmas 2.6 and 2.11** in `HighInDegreeCleanup.lean`.

## Main declarations

- `Papers.arxiv_2505_21367.isOutArborescence_of_isSource_of_inNeighborSet_subsingleton`
- `Papers.arxiv_2505_21367.sum_outDegree_eq_sum_inDegree`
- `Papers.arxiv_2505_21367.exists_pairwiseDisjoint_subsets_card_eq`
- `Papers.arxiv_2505_21367.extendBroomAtSinks`

## Source correspondence

- `main.tex` (`arXiv:2505.21367`):
  - Supporting estimates and leaf-extension step for Lemma `\label{lem: lovasz trick}` (L186–L214)
    and Lemma `\label{Clean-up}` (L248–L253).

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2505_21367

section NumericalBounds

lemma rpow_inv_nat_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ (1 / (n : ℝ))) ^ n = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hn), Real.rpow_one]

private lemma rpow_div_nat_eq_pow {x : ℝ} (hx : 0 ≤ x) (a b : ℕ) :
    x ^ ((a : ℝ) / (b : ℝ)) = (x ^ (1 / (b : ℝ))) ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; ring

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    have h := Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)
    linarith
  have h2 : (5 / 6 : ℝ) ^ 6 < (Real.exp (-1 / 6)) ^ 6 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h2
  have h6 : ((6 : ℕ) : ℝ) * (-1 / 6 : ℝ) = -1 := by norm_num
  rw [h6] at h2
  have hmul := mul_lt_mul_of_pos_right h2 (Real.exp_pos 1)
  rw [← Real.exp_add] at hmul
  have h0 : (-1 : ℝ) + 1 = 0 := by ring
  rw [h0, Real.exp_zero] at hmul
  norm_num at hmul
  linarith

lemma lll_exp_term_le_one {d : ℕ} (hd : 5 * 10 ^ 12 ≤ d) :
    Real.exp 1 * Real.exp (-(d : ℝ) ^ (1 / 3 : ℝ) / 8) * (d : ℝ) ≤ 1 := by
  let z : ℝ := (d : ℝ) ^ (1 / 3 : ℝ)
  have hz_nonneg : 0 ≤ z := by positivity
  have hz3 : z ^ 3 = (d : ℝ) := rpow_inv_nat_pow (by positivity) (by norm_num)
  have hz1 : z / 48 ≤ Real.exp (z / 48) := by
    have h := Real.add_one_le_exp (z / 48); linarith
  have hz6 : (z / 48) ^ 6 ≤ (Real.exp (z / 48)) ^ 6 :=
    pow_le_pow_left₀ (by positivity) hz1 6
  rw [← Real.exp_nat_mul] at hz6
  have h6 : ((6 : ℕ) : ℝ) * (z / 48) = z / 8 := by ring
  rw [h6] at hz6
  have hz6_eq : (z / 48) ^ 6 = (d : ℝ) * (d : ℝ) / (48 ^ 6 : ℝ) := by
    have hp : (z / 48) ^ 6 = (z ^ 3) * (z ^ 3) / (48 ^ 6 : ℝ) := by ring
    rw [hp, hz3]
  rw [hz6_eq] at hz6
  have hd_real : (3 * 48 ^ 6 : ℝ) ≤ (d : ℝ) := by
    have hnat : 3 * 48 ^ 6 ≤ 5 * 10 ^ 12 := by norm_num
    exact_mod_cast hnat.trans hd
  have h3d : 3 * (d : ℝ) ≤ (d : ℝ) * (d : ℝ) / (48 ^ 6 : ℝ) := by
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hmul : (3 * 48 ^ 6 : ℝ) * (d : ℝ) ≤ (d : ℝ) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right hd_real hd_nonneg
    linarith
  have hexp_le : Real.exp 1 * (d : ℝ) ≤ Real.exp (z / 8) := by
    have he3 := exp_one_lt_three
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hexp_le (le_of_lt (Real.exp_pos (-z / 8)))
  rw [← Real.exp_add] at hmul
  have hzero : z / 8 + (-z / 8) = 0 := by ring
  rw [hzero, Real.exp_zero] at hmul
  have hgoal : Real.exp 1 * Real.exp (-z / 8) * (d : ℝ) =
      Real.exp 1 * (d : ℝ) * Real.exp (-z / 8) := by ring
  change Real.exp 1 * Real.exp (-z / 8) * (d : ℝ) ≤ 1
  linarith

lemma lll_pair_term_le_one {d m : ℕ} (hd : 5 * 10 ^ 12 ≤ d)
    (hm : (m : ℝ) < (d : ℝ) ^ (1 / 10 : ℝ)) :
    Real.exp 1 * ((m.choose 2 : ℝ) * ((d : ℝ) ^ (-2 / 3 : ℝ)) ^ 2) * (d : ℝ) ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have h1 : 0 < 5 * 10 ^ 12 := by norm_num
    exact_mod_cast h1.trans_le hd
  have hchoose_le : (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
    have hnat : 2 * m.choose 2 ≤ m ^ 2 := by
      rw [Nat.choose_two_right]
      have h1 : 2 * (m * (m - 1) / 2) ≤ m * (m - 1) := Nat.mul_div_le _ 2
      have h2 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      simpa [sq] using h1.trans h2
    have hreal : (2 : ℝ) * (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have hm2_le : (m : ℝ) ^ 2 ≤ (d : ℝ) ^ (1 / 5 : ℝ) := by
    have h1 : (m : ℝ) ^ 2 ≤ ((d : ℝ) ^ (1 / 10 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_of_lt hm) 2
    rw [← Real.rpow_natCast ((d : ℝ) ^ (1 / 10 : ℝ)) 2,
      ← Real.rpow_mul (le_of_lt hd_pos)] at h1
    have hexp : (1 / 10 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 5 := by norm_num
    rwa [hexp] at h1
  have hq2 : (((d : ℝ) ^ (-2 / 3 : ℝ)) ^ 2) = (d : ℝ) ^ (-4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]
    congr 1; norm_num
  have hprod_rpow : (d : ℝ) ^ (1 / 5 : ℝ) * (d : ℝ) ^ (-4 / 3 : ℝ) * (d : ℝ) =
      (d : ℝ) ^ (-2 / 15 : ℝ) := by
    rw [← Real.rpow_add hd_pos]
    nth_rw 2 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos]
    congr 1; norm_num
  have hd_2_15 : (4 : ℝ) ≤ (d : ℝ) ^ (2 / 15 : ℝ) := by
    have h215 : ((2 : ℝ) ^ 15) ≤ (d : ℝ) := by
      have hnat : 2 ^ 15 ≤ 5 * 10 ^ 12 := by norm_num
      exact_mod_cast hnat.trans hd
    have hr := Real.rpow_le_rpow (by positivity) h215 (by norm_num : (0 : ℝ) ≤ 2 / 15)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hr
    have hexp : ((15 : ℕ) : ℝ) * (2 / 15 : ℝ) = 2 := by norm_num
    rw [hexp] at hr
    norm_num at hr
    exact hr
  have hd_neg : (d : ℝ) ^ (-2 / 15 : ℝ) ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hd_2_15
      (by positivity : 0 ≤ (d : ℝ) ^ (-2 / 15 : ℝ))
    rw [← Real.rpow_add hd_pos] at hmul
    have h0 : (2 / 15 : ℝ) + (-2 / 15 : ℝ) = 0 := by ring
    rw [h0, Real.rpow_zero] at hmul
    linarith
  have hterm_le : (m.choose 2 : ℝ) * (((d : ℝ) ^ (-2 / 3 : ℝ)) ^ 2) * (d : ℝ) ≤ 1 / 8 := by
    rw [hq2]
    calc (m.choose 2 : ℝ) * (d : ℝ) ^ (-4 / 3 : ℝ) * (d : ℝ)
        ≤ ((m : ℝ) ^ 2 / 2) * (d : ℝ) ^ (-4 / 3 : ℝ) * (d : ℝ) := by
          gcongr
      _ ≤ ((d : ℝ) ^ (1 / 5 : ℝ) / 2) * (d : ℝ) ^ (-4 / 3 : ℝ) * (d : ℝ) := by
          gcongr
      _ = ((d : ℝ) ^ (1 / 5 : ℝ) * (d : ℝ) ^ (-4 / 3 : ℝ) * (d : ℝ)) / 2 := by ring
      _ = (d : ℝ) ^ (-2 / 15 : ℝ) / 2 := by rw [hprod_rpow]
      _ ≤ (1 / 4 : ℝ) / 2 := by linarith
      _ = 1 / 8 := by norm_num
  have he3 := exp_one_lt_three
  have hexp_pos := Real.exp_pos 1
  nlinarith

lemma m_le_ceil_div_k {k d : ℕ} (hk : 1 ≤ k)
    (hd : max ((4 * k) ^ 6) (5 * 10 ^ 12) ≤ d) :
    ⌊(d : ℝ) ^ (1 / (7 * k : ℝ))⌋₊ ≤
      ⌈(⌈(d : ℝ) ^ (1 / 3 : ℝ) / 4⌉₊ : ℝ) / (k : ℝ)⌉₊ := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
    have h1 : 1 ≤ 5 * 10 ^ 12 := by norm_num
    exact_mod_cast h1.trans (le_trans (le_max_right _ _) hd)
  have h4k_6 : ((4 * k : ℕ) : ℝ) ^ 6 ≤ (d : ℝ) := by
    exact_mod_cast (le_max_left _ _).trans hd
  have h4k_le : ((4 * k : ℕ) : ℝ) ≤ (d : ℝ) ^ (1 / 6 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hp := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 6 ≠ 0)
    have h6 : ((d : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = (d : ℝ) := by
      simpa using rpow_inv_nat_pow (x := (d : ℝ)) (by positivity) (n := 6) (by norm_num)
    rw [h6] at hp
    linarith
  have h7k_le : (d : ℝ) ^ (1 / (7 * k : ℝ)) ≤ (d : ℝ) ^ (1 / 6 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hd_ge1
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hprod : (d : ℝ) ^ (1 / (7 * k : ℝ)) * ((4 * k : ℕ) : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) := by
    calc (d : ℝ) ^ (1 / (7 * k : ℝ)) * ((4 * k : ℕ) : ℝ)
        ≤ (d : ℝ) ^ (1 / 6 : ℝ) * (d : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul h7k_le h4k_le (by positivity) (by positivity)
      _ = (d : ℝ) ^ ((1 / 6 : ℝ) + (1 / 6 : ℝ)) :=
          (Real.rpow_add (by linarith) (1 / 6) (1 / 6)).symm
      _ = (d : ℝ) ^ (1 / 3 : ℝ) := by congr 1; norm_num
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hdiv1 : (d : ℝ) ^ (1 / (7 * k : ℝ)) ≤ ((d : ℝ) ^ (1 / 3 : ℝ) / 4) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    push_cast at hprod
    linarith
  have hdiv2 : ((d : ℝ) ^ (1 / 3 : ℝ) / 4) / (k : ℝ) ≤
      (⌈(d : ℝ) ^ (1 / 3 : ℝ) / 4⌉₊ : ℝ) / (k : ℝ) :=
    div_le_div_of_nonneg_right (Nat.le_ceil _) (le_of_lt hk_pos)
  have hreal : (⌊(d : ℝ) ^ (1 / (7 * k : ℝ))⌋₊ : ℝ) ≤
      (⌈(⌈(d : ℝ) ^ (1 / 3 : ℝ) / 4⌉₊ : ℝ) / (k : ℝ)⌉₊ : ℝ) :=
    (Nat.floor_le (by positivity)).trans ((hdiv1.trans hdiv2).trans (Nat.le_ceil _))
  exact_mod_cast hreal

lemma leaf_extension_bound {k d : ℕ} (hk : 1 ≤ k) (hd : 5 * 10 ^ 12 ≤ d) :
    ((⌊(d : ℝ) ^ (1 / (7 * k : ℝ))⌋₊ ^ (k + 1) : ℕ) : ℝ) ≤
      (d : ℝ) ^ (1 / 3 : ℝ) / 4 - 1 := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
    have h1 : 1 ≤ 5 * 10 ^ 12 := by norm_num
    exact_mod_cast h1.trans hd
  have hm_le : (⌊(d : ℝ) ^ (1 / (7 * k : ℝ))⌋₊ : ℝ) ≤ (d : ℝ) ^ (1 / (7 * k : ℝ)) :=
    Nat.floor_le (by positivity)
  have hpow_le : ((⌊(d : ℝ) ^ (1 / (7 * k : ℝ))⌋₊ ^ (k + 1) : ℕ) : ℝ) ≤
      (d : ℝ) ^ (2 / 7 : ℝ) := by
    push_cast
    calc (⌊(d : ℝ) ^ (1 / (7 * k : ℝ))⌋₊ : ℝ) ^ (k + 1)
        ≤ ((d : ℝ) ^ (1 / (7 * k : ℝ))) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) hm_le (k + 1)
      _ = (d : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (7 * k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
      _ ≤ (d : ℝ) ^ (2 / 7 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hd_ge1
          have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hk_pos : (0 : ℝ) < 7 * (k : ℝ) := by positivity
          rw [div_le_iff₀ hk_pos]
          push_cast; linarith
  let u : ℝ := (d : ℝ) ^ (1 / 21 : ℝ)
  have hu_nonneg : 0 ≤ u := by positivity
  have hu21 : u ^ 21 = (d : ℝ) := rpow_inv_nat_pow (by positivity) (by norm_num)
  have hu_ge : (401 / 100 : ℝ) ≤ u := by
    by_contra hlt
    push Not at hlt
    have hp := pow_lt_pow_left₀ hlt hu_nonneg (by norm_num : 21 ≠ 0)
    rw [hu21] at hp
    have hd_real : (5 * 10 ^ 12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hnum : (401 / 100 : ℝ) ^ 21 < (5 * 10 ^ 12 : ℝ) := by norm_num
    linarith
  have hu6 : u ^ 6 = (d : ℝ) ^ (2 / 7 : ℝ) := by
    have h := rpow_div_nat_eq_pow (x := (d : ℝ)) (by positivity) 6 21
    push_cast at h
    have hfrac : (6 : ℝ) / (21 : ℝ) = 2 / 7 := by norm_num
    rw [hfrac] at h; exact h.symm
  have hu7 : u ^ 7 = (d : ℝ) ^ (1 / 3 : ℝ) := by
    have h := rpow_div_nat_eq_pow (x := (d : ℝ)) (by positivity) 7 21
    push_cast at h
    have hfrac : (7 : ℝ) / (21 : ℝ) = 1 / 3 := by norm_num
    rw [hfrac] at h; exact h.symm
  have hu6_ge : (4 : ℝ) ^ 6 ≤ u ^ 6 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 6
  have hgap : 1 ≤ u ^ 7 / 4 - u ^ 6 := by
    have hfac : u ^ 7 / 4 - u ^ 6 = u ^ 6 * (u / 4 - 1) := by ring
    rw [hfac]
    have h1 : (1 / 400 : ℝ) ≤ u / 4 - 1 := by linarith
    have h2 : (4 : ℝ) ^ 6 * (1 / 400 : ℝ) ≤ u ^ 6 * (u / 4 - 1) :=
      mul_le_mul hu6_ge h1 (by norm_num) (by positivity)
    have h3 : (1 : ℝ) ≤ (4 : ℝ) ^ 6 * (1 / 400 : ℝ) := by norm_num
    linarith
  rw [← hu6] at hpow_le
  rw [← hu7]
  linarith

private lemma four_mul_le_ten_pow : ∀ k : ℕ, 1 ≤ k → 4 * k ≤ 10 ^ k
  | 0, hk => by omega
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih := four_mul_le_ten_pow (k + 1) (by omega)
    have h1 : 4 * (k + 2) ≤ 10 * (4 * (k + 1)) := by omega
    calc 4 * (k + 2) ≤ 10 * (4 * (k + 1)) := h1
      _ ≤ 10 * 10 ^ (k + 1) := Nat.mul_le_mul_left 10 ih
      _ = 10 ^ (k + 2) := (pow_succ' 10 (k + 1)).symm

lemma cleanup_max_le {k d : ℕ} (hk : 1 ≤ k) (hd : 10 ^ (13 * k ^ 3) ≤ d) :
    max ((4 * k) ^ 6) (5 * 10 ^ 12) ≤ d := by
  refine max_le ?_ ?_
  · have h1 : (4 * k) ^ 6 ≤ (10 ^ k) ^ 6 :=
      Nat.pow_le_pow_left (four_mul_le_ten_pow k hk) 6
    rw [← pow_mul] at h1
    have hk3 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
    have hk_exp : k * 6 ≤ 13 * k ^ 3 := by omega
    exact (h1.trans (Nat.pow_le_pow_right (by omega) hk_exp)).trans hd
  · have h1 : 5 * 10 ^ 12 ≤ 10 ^ 13 := by norm_num
    have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
    have hk_exp : 13 ≤ 13 * k ^ 3 := by omega
    exact (h1.trans (Nat.pow_le_pow_right (by omega) hk_exp)).trans hd

lemma cleanup_degree_bound {k d : ℕ} (hk : 1 ≤ k) (hd : 10 ^ (13 * k ^ 3) ≤ d) :
    ⌈(d : ℝ) ^ (1 / (8 * k : ℝ))⌉₊ ≤
      ⌈(⌊(d : ℝ) ^ (1 / (7 * k : ℝ))⌋₊ : ℝ) / ((2 ^ (k * (k - 1) / 2) : ℕ) : ℝ)⌉₊ := by
  apply Nat.ceil_mono
  have hden_pos : (0 : ℝ) < ((2 ^ (k * (k - 1) / 2) : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hfloor_gt : (d : ℝ) ^ (1 / (7 * k : ℝ)) - 1 < (⌊(d : ℝ) ^ (1 / (7 * k : ℝ))⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one ((d : ℝ) ^ (1 / (7 * k : ℝ)))
    linarith
  suffices hmain : (d : ℝ) ^ (1 / (8 * k : ℝ)) * ((2 ^ (k * (k - 1) / 2) : ℕ) : ℝ) + 1 ≤
      (d : ℝ) ^ (1 / (7 * k : ℝ)) by linarith
  let x : ℝ := (d : ℝ) ^ (1 / (56 * k : ℝ))
  have hx_nonneg : 0 ≤ x := by positivity
  have hx56k : x ^ (56 * k) = (d : ℝ) := by
    have h := rpow_inv_nat_pow (x := (d : ℝ)) (by positivity) (n := 56 * k) (by omega)
    push_cast at h
    exact h
  have hx7 : x ^ 7 = (d : ℝ) ^ (1 / (8 * k : ℝ)) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; field_simp; ring
  have hx8 : x ^ 8 = (d : ℝ) ^ (1 / (7 * k : ℝ)) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; field_simp; ring
  rw [← hx7, ← hx8]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, pow_zero, Nat.cast_one, mul_one]
    have hx_ge : (3 / 2 : ℝ) ≤ x := by
      by_contra hlt
      push Not at hlt
      have hp := pow_lt_pow_left₀ hlt hx_nonneg (by norm_num : 56 ≠ 0)
      have hx56 : x ^ 56 = (d : ℝ) := by simpa using hx56k
      rw [hx56] at hp
      have hd_real : (10 ^ 13 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hnum : (3 / 2 : ℝ) ^ 56 < (10 ^ 13 : ℝ) := by norm_num
      linarith
    have hx7_ge : (3 / 2 : ℝ) ^ 7 ≤ x ^ 7 :=
      pow_le_pow_left₀ (by norm_num) hx_ge 7
    have hgap : (1 : ℝ) ≤ x ^ 8 - x ^ 7 := by
      have hfac : x ^ 8 - x ^ 7 = x ^ 7 * (x - 1) := by ring
      rw [hfac]
      have h1 : (3 / 2 : ℝ) ^ 7 * (1 / 2 : ℝ) ≤ x ^ 7 * (x - 1) :=
        mul_le_mul hx7_ge (by linarith) (by norm_num) (by positivity)
      have h2 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ 7 * (1 / 2 : ℝ) := by norm_num
      linarith
    linarith
  · let E : ℕ := k * (k - 1) / 2 + 1
    have hE_exp : E * (56 * k) ≤ 43 * k ^ 3 := by
      have hdiv : 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := Nat.mul_div_le _ 2
      have h1 : 2 * E ≤ k * (k - 1) + 2 := by dsimp [E]; omega
      have h2 : 56 * k * E = 28 * k * (2 * E) := by ring
      have h3 : 28 * k * (2 * E) ≤ 28 * k * (k * (k - 1) + 2) :=
        Nat.mul_le_mul_left (28 * k) h1
      have h4 : 28 * k * (k * (k - 1) + 2) ≤ 43 * k ^ 3 := by
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
        change 28 * (m + 2) * ((m + 2) * (m + 1) + 2) ≤ 43 * (m + 2) ^ 3
        have hid : 43 * (m + 2) ^ 3 =
            28 * (m + 2) * ((m + 2) * (m + 1) + 2) +
              (15 * m ^ 3 + 118 * m ^ 2 + 236 * m + 120) := by ring
        omega
      linarith
    have hpow_nat : (2 ^ E) ^ (56 * k) ≤ d := by
      rw [← pow_mul]
      have h1 : 2 ^ (E * (56 * k)) ≤ 2 ^ (43 * k ^ 3) :=
        Nat.pow_le_pow_right (by omega) hE_exp
      have h243 : 2 ^ 43 ≤ 10 ^ 13 := by norm_num
      have h2 : 2 ^ (43 * k ^ 3) ≤ 10 ^ (13 * k ^ 3) := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left h243 (k ^ 3)
      exact (h1.trans h2).trans hd
    have hx_ge : ((2 ^ E : ℕ) : ℝ) ≤ x := by
      by_contra hlt
      push Not at hlt
      have hp := pow_lt_pow_left₀ hlt hx_nonneg (by omega : 56 * k ≠ 0)
      rw [hx56k] at hp
      have hreal : (((2 ^ E) ^ (56 * k) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hpow_nat
      push_cast at hp hreal
      linarith
    have h2E_eq : ((2 ^ E : ℕ) : ℝ) = 2 * ((2 ^ (k * (k - 1) / 2) : ℕ) : ℝ) := by
      dsimp [E]; rw [pow_succ']; push_cast; ring
    rw [h2E_eq] at hx_ge
    have hc_ge1 : (1 : ℝ) ≤ ((2 ^ (k * (k - 1) / 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (by omega)
    have hx_ge1 : (1 : ℝ) ≤ x := by linarith
    have hx7_ge1 : (1 : ℝ) ≤ x ^ 7 := one_le_pow₀ hx_ge1
    have hfac : x ^ 8 - x ^ 7 * ((2 ^ (k * (k - 1) / 2) : ℕ) : ℝ) =
        x ^ 7 * (x - ((2 ^ (k * (k - 1) / 2) : ℕ) : ℝ)) := by ring
    have hdiff_ge1 : (1 : ℝ) ≤ x - ((2 ^ (k * (k - 1) / 2) : ℕ) : ℝ) := by linarith
    have hprod_ge1 : (1 : ℝ) ≤ x ^ 7 * (x - ((2 ^ (k * (k - 1) / 2) : ℕ) : ℝ)) := by nlinarith
    linarith

end NumericalBounds

section CombinatorialHelpers

/-- Any digraph `F` containing a source `r` from which every vertex is reachable and in
which every vertex has at most one in-neighbor is an out-arborescence rooted at `r`. -/
theorem isOutArborescence_of_isSource_of_inNeighborSet_subsingleton {W : Type*}
    {F : Digraph W} {r : W} (hSrc : F.IsSource r)
    (hSub : ∀ v : W, (F.inNeighborSet v).Subsingleton)
    (hReach : ∀ v : W, ReflTransGen F.Adj r v) : IsOutArborescence F r := by
  rw [isOutArborescence_iff]
  let _ : Nonempty W := ⟨r⟩
  have hno_cycle : ∀ v : W, ReflTransGen F.Adj r v → ¬ TransGen F.Adj v v := by
    intro v hrv
    induction hrv with
    | refl =>
      intro hrr
      obtain ⟨z, _, hzr⟩ := TransGen.tail'_iff.mp hrr
      exact hSrc z hzr
    | @tail a b _ hab ih =>
      intro hbb
      obtain ⟨z, hbz, hzb⟩ := TransGen.tail'_iff.mp hbb
      have hza : z = a := hSub b hzb hab
      subst z
      exact ih (TransGen.head' hab hbz)
  have hAcyc_dir : F.IsAcyclic := fun v hvv ↦ hno_cycle v (hReach v) hvv
  have hOr : F.IsOriented := fun a b hab hba ↦ hAcyc_dir a ((TransGen.single hab).tail hba)
  have hOF : F.IsOutForest := ⟨hAcyc_dir, fun _ _ v h₁ h₂ ↦ hSub v h₁ h₂⟩
  have hConn : F.toSimpleGraphInclusive.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have hreach_sg : ∀ x : W, F.toSimpleGraphInclusive.Reachable r x := by
      intro x
      induction hReach x with
      | refl => rfl
      | @tail u v _ huv ih =>
        exact ih.trans (SimpleGraph.Adj.reachable ⟨hOr.isLoopless.ne_of_adj huv, .inl huv⟩)
    exact (hreach_sg a).symm.trans (hreach_sg b)
  exact ⟨⟨⟨hOr, hConn, hOF.isAcyclic_toSimpleGraphInclusive⟩, hSub⟩, hSrc, hReach⟩

/-- Handshaking identity on any finite digraph `H`: `∑ v, H.outDegree v = ∑ v, H.inDegree v`. -/
lemma sum_outDegree_eq_sum_inDegree {V : Type*} [Fintype V] (H : Digraph V) :
    ∑ v : V, H.outDegree v = ∑ v : V, H.inDegree v := by
  classical
  have hout : ∀ v : V, H.outDegree v = (Finset.univ.filter fun w : V ↦ H.Adj v w).card := by
    intro v
    rw [Digraph.outDegree_def, ← Set.ncard_coe_finset]
    congr 1; ext w; simp [Digraph.mem_outNeighborSet_iff]
  have hin : ∀ w : V, H.inDegree w = (Finset.univ.filter fun v : V ↦ H.Adj v w).card := by
    intro w
    rw [Digraph.inDegree_def, ← Set.ncard_coe_finset]
    congr 1; ext v; simp [Digraph.mem_inNeighborSet_iff]
  simp_rw [hout, hin, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- Greedy selection of pairwise-disjoint `m`-element subsets from pools of size at least
`|ι| * m`. -/
lemma exists_pairwiseDisjoint_subsets_card_eq {α ι : Type*} [Fintype ι]
    (m : ℕ) (pool : ι → Finset α)
    (hcard : ∀ i : ι, Fintype.card ι * m ≤ (pool i).card) :
    ∃ M : ι → Finset α, (∀ i : ι, M i ⊆ pool i ∧ (M i).card = m) ∧
      Pairwise fun i₁ i₂ ↦ Disjoint (M i₁) (M i₂) := by
  classical
  have hind : ∀ S : Finset ι, (∀ i ∈ S, S.card * m ≤ (pool i).card) →
      ∃ M : ι → Finset α, (∀ i ∈ S, M i ⊆ pool i ∧ (M i).card = m) ∧
        (S : Set ι).PairwiseDisjoint M := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ ↦ ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun _ h _ _ _ ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert i₀ S₀ hi₀ ih =>
      intro hS
      have hS₀ : ∀ i ∈ S₀, S₀.card * m ≤ (pool i).card := by
        intro i hi
        have h1 : S₀.card * m ≤ (insert i₀ S₀).card * m :=
          Nat.mul_le_mul_right m (Finset.card_le_card (Finset.subset_insert i₀ S₀))
        exact h1.trans (hS i (Finset.mem_insert_of_mem hi))
      obtain ⟨M₀, hM₀_card, hM₀_disj⟩ := ih hS₀
      let used : Finset α := S₀.biUnion M₀
      have hused_le : used.card ≤ S₀.card * m := by
        calc used.card ≤ ∑ i ∈ S₀, (M₀ i).card := Finset.card_biUnion_le
          _ = ∑ _ ∈ S₀, m := Finset.sum_congr rfl fun i hi ↦ (hM₀_card i hi).2
          _ = S₀.card * m := by rw [Finset.sum_const, smul_eq_mul]
      have hi₀_pool : (S₀.card + 1) * m ≤ (pool i₀).card := by
        rw [← Finset.card_insert_of_notMem hi₀]
        exact hS i₀ (Finset.mem_insert_self i₀ S₀)
      have havail : m ≤ (pool i₀ \ used).card := by
        have hsdiff := Finset.le_card_sdiff used (pool i₀)
        have hcalc : (S₀.card + 1) * m = S₀.card * m + m := by ring
        omega
      obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq havail
      let M : ι → Finset α := fun i ↦ if i = i₀ then A else M₀ i
      refine ⟨M, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS₀
        · simp only [M, ↓reduceIte]
          exact ⟨hA_sub.trans Finset.sdiff_subset, hA_card⟩
        · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hiS₀)
          simp only [M, hne, ↓reduceIte]
          exact hM₀_card i hiS₀
      · intro i₁ hi₁ i₂ hi₂ hne
        rw [Function.onFun]
        rcases Finset.mem_coe.mp hi₁ |> Finset.mem_insert.mp with rfl | h1S
        · have hne2 : i₂ ≠ i₁ := hne.symm
          have h2S : i₂ ∈ S₀ := (Finset.mem_insert.mp (Finset.mem_coe.mp hi₂)).resolve_left hne2
          simp only [M, hne2, ↓reduceIte, Finset.disjoint_left]
          intro a haA haM₂
          exact (Finset.mem_sdiff.mp (hA_sub haA)).2 (Finset.mem_biUnion.mpr ⟨i₂, h2S, haM₂⟩)
        · have hne1 : i₁ ≠ i₀ := fun h ↦ hi₀ (h ▸ h1S)
          rcases Finset.mem_coe.mp hi₂ |> Finset.mem_insert.mp with rfl | h2S
          · simp only [M, hne1, ↓reduceIte, Finset.disjoint_right]
            intro a haA haM₁
            exact (Finset.mem_sdiff.mp (hA_sub haA)).2 (Finset.mem_biUnion.mpr ⟨i₁, h1S, haM₁⟩)
          · have hne2 : i₂ ≠ i₀ := fun h ↦ hi₀ (h ▸ h2S)
            simp only [M, hne1, hne2, ↓reduceIte]
            exact hM₀_disj h1S h2S hne
  obtain ⟨M, hM_card, hM_disj⟩ := hind Finset.univ (fun i _ ↦ by simpa using hcard i)
  exact ⟨M, fun i ↦ hM_card i (Finset.mem_univ i),
    fun i₁ i₂ hne ↦ hM_disj (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne⟩

/-- Extend a `(k - 1, m)`-broom `G : H.Subgraph` (`1 ≤ k`, `1 ≤ m`) rooted at `r` into a
`(k, m)`-broom
`T : H.Subgraph` by attaching `m` pairwise-disjoint fresh out-neighbors `M s ⊆ N_H^+(s) \ G.verts`
to each sink `s` of `G.coe`. -/
theorem extendBroomAtSinks {V : Type*} {H : Digraph V}
    {G : H.Subgraph} {r : V} (hr : r ∈ G.verts) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hB : IsBroom G.coe ⟨r, hr⟩ (k - 1) m)
    (M : {s : G.verts // G.coe.IsSink s} → Set V)
    (hM_adj : ∀ s, M s ⊆ H.outNeighborSet s.1.1)
    (hM_disjG : ∀ s, Disjoint (M s) G.verts)
    (hM_ncard : ∀ s, (M s).ncard = m)
    (hM_fin : ∀ s, (M s).Finite)
    (hM_pair : Pairwise fun s₁ s₂ ↦ Disjoint (M s₁) (M s₂)) :
    ∃ (T : H.Subgraph) (hrT : r ∈ T.verts),
      T.verts = G.verts ∪ ⋃ s, M s ∧
      IsBroom T.coe ⟨r, hrT⟩ k m ∧
      (∀ x : V, ∀ hx : x ∈ T.verts, T.coe.IsSink ⟨x, hx⟩ ↔ x ∈ ⋃ s, M s) := by
  let T : H.Subgraph :=
    { verts := G.verts ∪ ⋃ s, M s
      Adj := fun x y ↦ G.Adj x y ∨ ∃ s : {s : G.verts // G.coe.IsSink s}, x = s.1.1 ∧ y ∈ M s
      adj_sub := by
        rintro x y (hG | ⟨s, rfl, hy⟩)
        · exact G.adj_sub hG
        · exact hM_adj s hy
      head_vert := by
        rintro x y (hG | ⟨s, rfl, _⟩)
        · exact .inl (G.head_vert hG)
        · exact .inl s.1.2
      tail_vert := by
        rintro x y (hG | ⟨s, _, hy⟩)
        · exact .inl (G.tail_vert hG)
        · exact .inr (Set.mem_iUnion.mpr ⟨s, hy⟩) }
  have hrT : r ∈ T.verts := .inl hr
  rw [isBroom_iff] at hB
  obtain ⟨_, hG_arb, hG_cases⟩ := hB
  have hnot_G_of_M : ∀ {s} {y : V}, y ∈ M s → y ∉ G.verts :=
    fun {s} {_} hy hyG ↦ Set.disjoint_left.mp (hM_disjG s) hy hyG
  -- Characterization of sinks of `T.coe`!
  have hsink_T_iff : ∀ x : V, ∀ hx : x ∈ T.verts,
      T.coe.IsSink ⟨x, hx⟩ ↔ x ∈ ⋃ s, M s := by
    intro x hx
    constructor
    · intro hsT
      rcases hx with hxG | hxM
      · exfalso
        by_cases hsG : G.coe.IsSink ⟨x, hxG⟩
        · let s₀ : {s : G.verts // G.coe.IsSink s} := ⟨⟨x, hxG⟩, hsG⟩
          have hne_M : (M s₀).Nonempty :=
            (Set.ncard_pos (hM_fin s₀)).mp (by rw [hM_ncard s₀]; exact hm)
          obtain ⟨y, hyM⟩ := hne_M
          exact hsT ⟨y, .inr (Set.mem_iUnion.mpr ⟨s₀, hyM⟩)⟩ (.inr ⟨s₀, rfl, hyM⟩)
        · rw [Digraph.isSink_iff] at hsG; push Not at hsG
          obtain ⟨y, hxyG⟩ := hsG
          exact hsT ⟨y.1, .inl y.2⟩ (.inl hxyG)
      · exact hxM
    · intro hxM y hxyT
      rcases hxyT with hG | ⟨s, rfl, _⟩
      · obtain ⟨s, hxs⟩ := Set.mem_iUnion.mp hxM
        exact hnot_G_of_M hxs (G.head_vert hG)
      · obtain ⟨s', hxs'⟩ := Set.mem_iUnion.mp hxM
        exact hnot_G_of_M hxs' s.1.2
  -- Out-arborescence structure of `T.coe`!
  have hT_arb : IsOutArborescence T.coe ⟨r, hrT⟩ := by
    apply isOutArborescence_of_isSource_of_inNeighborSet_subsingleton
    · intro a har
      rcases har with harG | ⟨s, _, hrM⟩
      · exact hG_arb.isSource ⟨a.1, G.head_vert harG⟩ harG
      · exact hnot_G_of_M hrM hr
    · intro v a₁ ha₁ a₂ ha₂
      rcases ha₁ with h₁G | ⟨s₁, ha₁_eq, hvM₁⟩
      · rcases ha₂ with h₂G | ⟨s₂, _, hvM₂⟩
        · have heq := hG_arb.isOutForest.eq_of_adj_right
            (u₁ := ⟨a₁.1, G.head_vert h₁G⟩) (u₂ := ⟨a₂.1, G.head_vert h₂G⟩)
            (v := ⟨v.1, G.tail_vert h₁G⟩) h₁G h₂G
          exact Subtype.ext (congrArg (fun z : G.verts ↦ z.1) heq)
        · exact (hnot_G_of_M hvM₂ (G.tail_vert h₁G)).elim
      · rcases ha₂ with h₂G | ⟨s₂, ha₂_eq, hvM₂⟩
        · exact (hnot_G_of_M hvM₁ (G.tail_vert h₂G)).elim
        · have hs_eq : s₁ = s₂ := by
            by_contra hne
            exact Set.disjoint_left.mp (hM_pair hne) hvM₁ hvM₂
          subst hs_eq
          exact Subtype.ext (ha₁_eq.trans ha₂_eq.symm)
    · have hliftG : ∀ z : G.verts, ReflTransGen T.coe.Adj ⟨r, hrT⟩ ⟨z.1, .inl z.2⟩ := by
        intro z
        induction hG_arb.reflTransGen z with
        | refl => exact .refl
        | @tail a b _ hab ih => exact ih.tail (.inl hab)
      rintro ⟨v, hvG | hvM⟩
      · exact hliftG ⟨v, hvG⟩
      · obtain ⟨s, hvs⟩ := Set.mem_iUnion.mp hvM
        exact (hliftG s.1).tail (.inr ⟨s, rfl, hvs⟩)
  -- Depth comparison between `G.coe` and `T.coe`!
  have hdepth_G : ∀ z : G.verts,
      arborDepth T.coe ⟨r, hrT⟩ ⟨z.1, .inl z.2⟩ = arborDepth G.coe ⟨r, hr⟩ z := by
    intro z
    obtain ⟨w⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hG_arb.reflTransGen z)
    let liftW : ∀ {a b : G.verts},
        TauCeti.ArrowWalk G.coe.AdjHom a b →
          TauCeti.ArrowWalk T.coe.AdjHom ⟨a.1, .inl a.2⟩ ⟨b.1, .inl b.2⟩ := by
      intro a b p; induction p with
      | nil => exact TauCeti.ArrowWalk.nil _
      | cons p' e ih => exact TauCeti.ArrowWalk.cons ih ⟨.inl e.down⟩
    have hlen : ∀ {a b : G.verts} (p : TauCeti.ArrowWalk G.coe.AdjHom a b),
        TauCeti.ArrowWalk.length (liftW p) = TauCeti.ArrowWalk.length p := by
      intro a b p; induction p with
      | nil => rfl
      | cons _ _ ih => exact congrArg Nat.succ ih
    rw [hT_arb.arborDepth_eq_length (liftW w), hG_arb.arborDepth_eq_length w, hlen]
  -- Out-neighborhoods of `z : G.verts` in `T.coe`!
  have hout_nonSink : ∀ z : G.verts, ¬ G.coe.IsSink z →
      Subtype.val '' (T.coe.outNeighborSet ⟨z.1, .inl z.2⟩) =
        Subtype.val '' (G.coe.outNeighborSet z) := by
    intro z hnsz
    ext y
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Subtype.exists,
      Digraph.Subgraph.coe_adj]
    constructor
    · rintro ⟨y', _, hG | ⟨s, hzs, _⟩, rfl⟩
      · exact ⟨y', G.tail_vert hG, hG, rfl⟩
      · exfalso
        have hzeq : z = s.1 := Subtype.ext hzs
        exact hnsz (hzeq ▸ s.2)
    · rintro ⟨y', hy'G, hG, rfl⟩
      exact ⟨y', .inl hy'G, .inl hG, rfl⟩
  have hout_sink : ∀ s : {s : G.verts // G.coe.IsSink s},
      Subtype.val '' (T.coe.outNeighborSet ⟨s.1.1, .inl s.1.2⟩) = M s := by
    intro s
    ext y
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Subtype.exists,
      Digraph.Subgraph.coe_adj]
    constructor
    · rintro ⟨y', _, hG | ⟨s', hss', hyM⟩, rfl⟩
      · exact (s.2 ⟨y', G.tail_vert hG⟩ hG).elim
      · have heq : s' = s := Subtype.ext (Subtype.ext hss'.symm)
        rwa [heq] at hyM
    · intro hyM
      exact ⟨y, .inr (Set.mem_iUnion.mpr ⟨s, hyM⟩), .inr ⟨s, rfl, hyM⟩, rfl⟩
  refine ⟨T, hrT, rfl, ?_, hsink_T_iff⟩
  rw [isBroom_iff]
  refine ⟨hm, hT_arb, ?_⟩
  rcases hG_cases with ⟨ℓ, hℓ1, hℓk, hBalG⟩ | ⟨hrdegG, hsubG⟩
  · -- Disjunct 1: `G.coe` is `(ℓ, m)`-balanced (`1 ≤ ℓ ≤ k - 1`), hence `(ℓ + 1, m)`-balanced!
    rw [isBalancedOutArborescence_iff] at hBalG
    obtain ⟨_, hsink_depthG, hdegG⟩ := hBalG
    refine .inl ⟨ℓ + 1, by omega, by omega, ?_⟩
    rw [isBalancedOutArborescence_iff]
    refine ⟨hT_arb, fun v hsv ↦ ?_, fun v hnsv ↦ ?_⟩
    · have hvM := (hsink_T_iff v.1 v.2).mp hsv
      obtain ⟨s, hvs⟩ := Set.mem_iUnion.mp hvM
      have hadj : T.coe.Adj ⟨s.1.1, .inl s.1.2⟩ v := .inr ⟨s, rfl, hvs⟩
      rw [hT_arb.arborDepth_of_adj hadj, hdepth_G s.1, hsink_depthG s.1 s.2]
    · have hvG : v.1 ∈ G.verts := by
        rcases v.2 with hvG | hvM
        · exact hvG
        · exact (hnsv ((hsink_T_iff v.1 v.2).mpr hvM)).elim
      have hv_eq : v = ⟨v.1, .inl hvG⟩ := rfl
      rw [hv_eq]
      by_cases hsG : G.coe.IsSink ⟨v.1, hvG⟩
      · have himg := hout_sink ⟨⟨v.1, hvG⟩, hsG⟩
        have hnc1 : (Subtype.val '' (T.coe.outNeighborSet ⟨v.1, .inl hvG⟩)).ncard =
            (T.coe.outNeighborSet ⟨v.1, .inl hvG⟩).ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
        rw [← hnc1, himg, hM_ncard]
      · have himg := hout_nonSink ⟨v.1, hvG⟩ hsG
        have hnc1 : (Subtype.val '' (T.coe.outNeighborSet ⟨v.1, .inl hvG⟩)).ncard =
            (T.coe.outNeighborSet ⟨v.1, .inl hvG⟩).ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
        rw [← hnc1, himg, Set.ncard_image_of_injective _ Subtype.val_injective]
        exact hdegG ⟨v.1, hvG⟩ hsG
  · -- Disjunct 2: `G.coe` has `m` children `c` with unit-degree stems `c →* u_c` and
    -- `(k - 1, m)`-balanced subtrees at `u_c`!
    have hnsrG : ¬ G.coe.IsSink ⟨r, hr⟩ := by
      intro hsrG
      have hemp : G.coe.outNeighborSet ⟨r, hr⟩ = ∅ := by
        ext z; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
        exact fun hz ↦ hsrG z hz
      rw [hemp, Set.ncard_empty] at hrdegG; omega
    refine .inr ⟨?_, ?_⟩
    · have himg := hout_nonSink ⟨r, hr⟩ hnsrG
      have hnc1 : (Subtype.val '' (T.coe.outNeighborSet ⟨r, hrT⟩)).ncard =
          (T.coe.outNeighborSet ⟨r, hrT⟩).ncard :=
        Set.ncard_image_of_injective _ Subtype.val_injective
      rw [← hnc1, himg, Set.ncard_image_of_injective _ Subtype.val_injective, hrdegG]
    · intro c hrcT
      have hcG : c.1 ∈ G.verts := by
        rcases hrcT with hG | ⟨s, hrs, _⟩
        · exact G.tail_vert hG
        · have hrs' : (⟨r, hr⟩ : G.verts) = s.1 := Subtype.ext hrs
          exact (hnsrG (hrs' ▸ s.2)).elim
      have hrcG : G.coe.Adj ⟨r, hr⟩ ⟨c.1, hcG⟩ := by
        rcases hrcT with hG | ⟨s, hrs, _⟩
        · exact hG
        · have hrs' : (⟨r, hr⟩ : G.verts) = s.1 := Subtype.ext hrs
          exact (hnsrG (hrs' ▸ s.2)).elim
      obtain ⟨uc, hcucG, hw1G, hBal_ucG⟩ := hsubG ⟨c.1, hcG⟩ hrcG
      let ucT : T.verts := ⟨uc.1, .inl uc.2⟩
      have hlift_step : ∀ a b : G.verts, ReflTransGen G.coe.Adj a b →
          ReflTransGen T.coe.Adj ⟨a.1, .inl a.2⟩ ⟨b.1, .inl b.2⟩ := by
        intro a b hab; induction hab with
        | refl => rfl
        | @tail x y _ hxy ih => exact ih.tail (.inl hxy)
      have hcucT : ReflTransGen T.coe.Adj c ucT := hlift_step ⟨c.1, hcG⟩ uc hcucG
      -- Helper: any walk in `T.coe` ending at a vertex in `G.verts` stays entirely in `G.verts`!
      have hpull_rt : ∀ (a b : G.verts),
          ReflTransGen T.coe.Adj ⟨a.1, .inl a.2⟩ ⟨b.1, .inl b.2⟩ →
          ReflTransGen G.coe.Adj a b := by
        intro a b habT
        have hgen : ∀ (x : T.verts), ReflTransGen T.coe.Adj ⟨a.1, .inl a.2⟩ x →
            ∀ hxG : x.1 ∈ G.verts, ReflTransGen G.coe.Adj a ⟨x.1, hxG⟩ := by
          intro x hax
          induction hax with
          | refl => intro _; exact .refl
          | @tail p q _ hpq ih =>
            intro hqG
            rcases hpq with hG | ⟨s, _, hqM⟩
            · exact (ih (G.head_vert hG)).tail hG
            · exact (hnot_G_of_M hqM hqG).elim
        exact hgen ⟨b.1, .inl b.2⟩ habT b.2
      have hpull_tr : ∀ (a : T.verts) (b : G.verts),
          TransGen T.coe.Adj a ⟨b.1, .inl b.2⟩ →
          ∃ haG : a.1 ∈ G.verts, TransGen G.coe.Adj ⟨a.1, haG⟩ b := by
        intro a b habT
        obtain ⟨z, haz, hzb⟩ := TransGen.tail'_iff.mp habT
        rcases hzb with hzbG | ⟨s, _, hbM⟩
        · have hzG : z.1 ∈ G.verts := G.head_vert hzbG
          -- Walk backwards along `haz` to see `a.1 ∈ G.verts`!
          have haG : a.1 ∈ G.verts := by
            rcases ReflTransGen.cases_head haz with rfl | ⟨w, haw, _⟩
            · exact hzG
            · rcases haw with hG | ⟨s, has_eq, _⟩
              · exact G.head_vert hG
              · exact has_eq.symm ▸ s.1.2
          have hazG : ReflTransGen G.coe.Adj ⟨a.1, haG⟩ ⟨z.1, hzG⟩ :=
            hpull_rt ⟨a.1, haG⟩ ⟨z.1, hzG⟩ haz
          exact ⟨haG, TransGen.tail' hazG hzbG⟩
        · exact (hnot_G_of_M hbM b.2).elim
      refine ⟨ucT, hcucT, ?_, ?_⟩
      · intro w hcwT hwucT
        obtain ⟨hwG, hwucG⟩ := hpull_tr w uc hwucT
        have hcwG : ReflTransGen G.coe.Adj ⟨c.1, hcG⟩ ⟨w.1, hwG⟩ :=
          hpull_rt ⟨c.1, hcG⟩ ⟨w.1, hwG⟩ hcwT
        have h1G := hw1G ⟨w.1, hwG⟩ hcwG hwucG
        have hnswG : ¬ G.coe.IsSink ⟨w.1, hwG⟩ := by
          obtain ⟨z, hwz, _⟩ := TransGen.head'_iff.mp hwucG
          exact fun hs ↦ hs z hwz
        have himg := hout_nonSink ⟨w.1, hwG⟩ hnswG
        have hnc1 : (Subtype.val '' (T.coe.outNeighborSet ⟨w.1, .inl hwG⟩)).ncard =
            (T.coe.outNeighborSet ⟨w.1, .inl hwG⟩).ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
        have hw_eq : w = ⟨w.1, .inl hwG⟩ := rfl
        rw [hw_eq, ← hnc1, himg, Set.ncard_image_of_injective _ Subtype.val_injective, h1G]
      · -- `T.coe.induce {v | ReflTransGen T.coe.Adj ucT v}` is `(k, m)`-balanced!
        rw [isBalancedOutArborescence_iff] at hBal_ucG ⊢
        obtain ⟨hTucG_arb, hsink_ucG, hdeg_ucG⟩ := hBal_ucG
        have hTucT_arb := hT_arb.induce_reflTransGen ucT
        refine ⟨hTucT_arb, fun z hsz ↦ ?_, fun z hnsz ↦ ?_⟩
        · have hszT : T.coe.IsSink z.1 := (isSink_induce_reflTransGen_iff ucT z).mp hsz
          have hzM := (hsink_T_iff z.1.1 z.1.2).mp hszT
          obtain ⟨s, hzs⟩ := Set.mem_iUnion.mp hzM
          have hs_adj : T.coe.Adj ⟨s.1.1, .inl s.1.2⟩ z.1 := .inr ⟨s, rfl, hzs⟩
          -- Since `ucT →* z.1` and `s` is the unique in-neighbor of `z.1` (`z.1 ≠ ucT`),
          -- we have `ucT →* ⟨s.1.1, .inl s.1.2⟩`, hence `uc →* s.1` in `G.coe`!
          have hz_ne_uc : z.1 ≠ ucT := fun heq ↦
            hnot_G_of_M hzs (congrArg Subtype.val heq ▸ uc.2)
          rcases ReflTransGen.cases_tail z.2 with heq | ⟨p, huc_p, hpz⟩
          · exact (hz_ne_uc heq).elim
          · have hps : p = ⟨s.1.1, .inl s.1.2⟩ :=
              hT_arb.isOutForest.eq_of_adj_right hpz hs_adj
            subst p
            have huc_sG : ReflTransGen G.coe.Adj uc s.1 := hpull_rt uc s.1 huc_p
            have hs_indG : (G.coe.induce {v : G.verts | ReflTransGen G.coe.Adj uc v}).IsSink
                ⟨s.1, huc_sG⟩ :=
              (isSink_induce_reflTransGen_iff uc ⟨s.1, huc_sG⟩).mpr s.2
            have hd1 := arborDepth_induce_reflTransGen hT_arb ucT z
            have hd2 := hT_arb.arborDepth_of_adj hs_adj
            have hd3 := hdepth_G s.1
            have hd4 := hdepth_G uc
            have hd5 := arborDepth_induce_reflTransGen hG_arb uc ⟨s.1, huc_sG⟩
            have hd6 := hsink_ucG ⟨s.1, huc_sG⟩ hs_indG
            dsimp only [ucT] at hd1 hd2 hd3 hd4 hd5 hd6 ⊢
            omega
        · rw [outNeighborSet_ncard_induce_reflTransGen]
          have hnszT : ¬ T.coe.IsSink z.1 :=
            fun hs ↦ hnsz ((isSink_induce_reflTransGen_iff ucT z).mpr hs)
          have hzG : z.1.1 ∈ G.verts := by
            rcases z.1.2 with hzG | hzM
            · exact hzG
            · exact (hnszT ((hsink_T_iff z.1.1 z.1.2).mpr hzM)).elim
          have hz_eq : z.1 = ⟨z.1.1, .inl hzG⟩ := rfl
          rw [hz_eq]
          by_cases hsG : G.coe.IsSink ⟨z.1.1, hzG⟩
          · have himg := hout_sink ⟨⟨z.1.1, hzG⟩, hsG⟩
            have hnc1 : (Subtype.val '' (T.coe.outNeighborSet ⟨z.1.1, .inl hzG⟩)).ncard =
                (T.coe.outNeighborSet ⟨z.1.1, .inl hzG⟩).ncard :=
              Set.ncard_image_of_injective _ Subtype.val_injective
            rw [← hnc1, himg, hM_ncard]
          · have huc_zG : ReflTransGen G.coe.Adj uc ⟨z.1.1, hzG⟩ := hpull_rt uc ⟨z.1.1, hzG⟩ z.2
            have hns_indG :
                ¬ (G.coe.induce {v : G.verts | ReflTransGen G.coe.Adj uc v}).IsSink
                  ⟨⟨z.1.1, hzG⟩, huc_zG⟩ :=
              fun hs ↦ hsG ((isSink_induce_reflTransGen_iff uc ⟨⟨z.1.1, hzG⟩, huc_zG⟩).mp hs)
            have himg := hout_nonSink ⟨z.1.1, hzG⟩ hsG
            have hnc1 : (Subtype.val '' (T.coe.outNeighborSet ⟨z.1.1, .inl hzG⟩)).ncard =
                (T.coe.outNeighborSet ⟨z.1.1, .inl hzG⟩).ncard :=
              Set.ncard_image_of_injective _ Subtype.val_injective
            rw [← hnc1, himg, Set.ncard_image_of_injective _ Subtype.val_injective,
              ← outNeighborSet_ncard_induce_reflTransGen uc ⟨⟨z.1.1, hzG⟩, huc_zG⟩]
            exact hdeg_ucG ⟨⟨z.1.1, hzG⟩, huc_zG⟩ hns_indG

end CombinatorialHelpers

end Papers.arxiv_2505_21367
