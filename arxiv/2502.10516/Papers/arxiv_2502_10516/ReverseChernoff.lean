module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Kasper Green Larsen,
   Sudarshan Shyam, "A new lower bound for multi-color discrepancy with applications to fair
   division", arXiv:2502.10516, https://arxiv.org/abs/2502.10516. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reverse Chernoff Bound and Uniform Boolean Probability Helpers

This module proves Lemma 1 (`lem:reverse-Chernoff`, `main.tex:287-296`, originally due to
Klein–Young 2015) unconditionally under standard Lean axioms using Mathlib's Stirling bounds
(`Mathlib.Analysis.SpecialFunctions.Stirling`) and `ProbabilityTheory.binomial`, together with
uniform Boolean product-space probability lemmas built on `Cslib.Probability.PMF.uniformOfFintype`
and `CslibFrontier.Probability.PMF.{Uniform,Event}`.

## Main results

- `Papers.arxiv_2502_10516.reverseChernoff_lt`, `reverseChernoff_le`, `reverseChernoff_gt`,
  `reverseChernoff_ge`: lower bounds on lower and upper tails of `Bin(t, 1/2)` (Lemma 1).
- `Papers.arxiv_2502_10516.reverseChernoff_le_of_hasLaw`, `reverseChernoff_ge_of_hasLaw`:
  general `HasLaw` statements for any random variable `X ~ Bin(t, 1/2)`.
- `Papers.arxiv_2502_10516.binomial_half_ge_half`: `Pr[X ≥ t / 2] ≥ 1 / 2` for
  `X ~ Bin(t, 1/2)`.
- `Papers.arxiv_2502_10516.uniformProb_countTrue_eq_binomial`: connects counting `true` bits
  on a subset under `uniformOfFintype (α → Bool)` to `ProbabilityTheory.binomial`.
- `Papers.arxiv_2502_10516.uniformProb_disjoint_family_iInter`,
  `uniformProb_pi_iInter`, `exists_not_mem_of_prob_union_lt_one`: independence and
  probabilistic-method helpers used across Sections 3 and 4.
-/

public section

namespace Papers.arxiv_2502_10516

open MeasureTheory ProbabilityTheory Cslib.Probability.PMF
open scoped unitInterval

/-- The fair coin success probability `1/2` in the unit interval `[0, 1]`. -/
noncomputable def halfUnit : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
theorem halfUnit_val : (halfUnit : ℝ) = 1 / 2 := by
  simp [halfUnit]

/-! ### Exact formula and symmetry for `Bin(t, 1/2)` -/

/-- For `Bin(t, 1/2)`, the probability of any set `S : Set ℕ` equals the sum of
`(t.choose k) * (1 / 2) ^ t` over `k ∈ Finset.Iic t` with `k ∈ S`. -/
theorem binomial_half_real_eq_sum (t : ℕ) (S : Set ℕ) :
    (ProbabilityTheory.binomial t halfUnit).real S =
      ∑ k ∈ Finset.Iic t, S.indicator (fun k ↦ (t.choose k : ℝ) * (1 / 2 : ℝ) ^ t) k := by
  have hmeas : MeasurableSet S := MeasurableSpace.measurableSet_top
  rw [← MeasureTheory.integral_indicator_one hmeas, ProbabilityTheory.integral_binomial]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k ≤ t := Finset.mem_Iic.mp hk
  have hpow : (t.choose k : ℝ) * (halfUnit : ℝ) ^ k * (1 - (halfUnit : ℝ)) ^ (t - k) =
      (t.choose k : ℝ) * (1 / 2 : ℝ) ^ t := by
    rw [halfUnit_val]
    have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h1, mul_assoc, ← pow_add, Nat.add_sub_of_le hkt]
  rw [smul_eq_mul, hpow]
  by_cases hmem : k ∈ S
  · simp [Set.indicator_of_mem hmem]
  · simp [Set.indicator_of_notMem hmem]

/-- Symmetry of `Bin(t, 1/2)` under reflection `k ↦ t - k`. -/
theorem binomial_half_real_reflect (t : ℕ) (S : Set ℕ) :
    (ProbabilityTheory.binomial t halfUnit).real {k | k ≤ t ∧ t - k ∈ S} =
      (ProbabilityTheory.binomial t halfUnit).real S := by
  rw [binomial_half_real_eq_sum, binomial_half_real_eq_sum]
  refine Finset.sum_bij (fun k _ ↦ t - k) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_Iic.mpr (Nat.sub_le t k)
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ ≤ t := Finset.mem_Iic.mp hk₁
    have h2 : k₂ ≤ t := Finset.mem_Iic.mp hk₂
    omega
  · intro k hk
    have hkt : k ≤ t := Finset.mem_Iic.mp hk
    exact ⟨t - k, Finset.mem_Iic.mpr (Nat.sub_le t k), Nat.sub_sub_self hkt⟩
  · intro k hk
    have hkt : k ≤ t := Finset.mem_Iic.mp hk
    by_cases hmem : t - k ∈ S
    · rw [Set.indicator_of_mem (⟨hkt, hmem⟩ : k ∈ {k | k ≤ t ∧ t - k ∈ S}),
        Set.indicator_of_mem hmem, Nat.choose_symm hkt]
    · rw [Set.indicator_of_notMem (by simp [hkt, hmem]), Set.indicator_of_notMem hmem]

/-- For `X ~ Bin(t, 1/2)`, the probability that `X ≥ t / 2` is at least `1 / 2`
(`main.tex:521, 602, 708`). -/
theorem binomial_half_ge_half (t : ℕ) :
    (1 / 2 : ℝ) ≤ (ProbabilityTheory.binomial t halfUnit).real {k : ℕ | (t : ℝ) / 2 ≤ (k : ℝ)} := by
  set μ := ProbabilityTheory.binomial t halfUnit
  have hsym : μ.real {k : ℕ | (k : ℝ) ≤ (t : ℝ) / 2} = μ.real {k : ℕ | (t : ℝ) / 2 ≤ (k : ℝ)} := by
    rw [← binomial_half_real_reflect t {k : ℕ | (t : ℝ) / 2 ≤ (k : ℝ)}]
    have h1 : μ.real {k : ℕ | (k : ℝ) ≤ (t : ℝ) / 2} =
        μ.real {k : ℕ | k ≤ t ∧ (k : ℝ) ≤ (t : ℝ) / 2} := by
      rw [binomial_half_real_eq_sum, binomial_half_real_eq_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k ≤ t := Finset.mem_Iic.mp hk
      by_cases hle : (k : ℝ) ≤ (t : ℝ) / 2
      · simp [Set.indicator, hle, hkt]
      · simp [Set.indicator, hle]
    rw [h1]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hkt, hk⟩ <;> refine ⟨hkt, ?_⟩
    · rw [Nat.cast_sub hkt]; linarith
    · rw [Nat.cast_sub hkt] at hk; linarith
  have hunion :
      ({k : ℕ | (k : ℝ) ≤ (t : ℝ) / 2} ∪ {k : ℕ | (t : ℝ) / 2 ≤ (k : ℝ)}) = Set.univ := by
    ext k
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total (k : ℝ) ((t : ℝ) / 2)
  have hprob : (1 : ℝ) = μ.real Set.univ := by
    rw [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one]
  have hsub : μ.real Set.univ ≤
      μ.real {k : ℕ | (k : ℝ) ≤ (t : ℝ) / 2} + μ.real {k : ℕ | (t : ℝ) / 2 ≤ (k : ℝ)} := by
    rw [← hunion]
    exact MeasureTheory.measureReal_union_le _ _
  linarith

/-! ### Stirling and binomial coefficient bounds for the Reverse Chernoff bound -/

private lemma choose_mono_left_half {t : ℕ} :
    ∀ {a k : ℕ}, a ≤ k → 2 * k ≤ t → t.choose a ≤ t.choose k := by
  intro a k hak hkt
  induction k, hak using Nat.le_induction with
  | base => exact le_rfl
  | succ m ham ih =>
    have hm : 2 * m ≤ t := by omega
    have hstep : t.choose m ≤ t.choose (m + 1) := by
      have hmul : (m + 1) * t.choose (m + 1) = (t - m) * t.choose m := by
        have := Nat.choose_succ_right_eq t m
        linarith
      have hle : m + 1 ≤ t - m := by omega
      nlinarith
    exact (ih hm).trans hstep

private lemma factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hant : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one] at hant
  simp only [Stirling.stirlingSeq] at hant
  have hpos1 : (0 : ℝ) < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
  have hpos2 : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  have hden : (0 : ℝ) < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := mul_pos hpos1 hpos2
  have hle := (div_le_iff₀ hden).mp hant
  have hsq : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  calc (((m + 1).factorial : ℕ) : ℝ)
      ≤ Real.exp 1 / Real.sqrt 2 *
          (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := hle
    _ = Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        rw [hsq]; field_simp

private lemma binary_kl_le_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 - x) / 2 * Real.log (1 - x) + (1 + x) / 2 * Real.log (1 + x) ≤ x ^ 2 := by
  have h1 : Real.log (1 - x) ≤ -x := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - x)
    linarith
  have h2 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
    linarith
  have hm1 : (1 - x) / 2 * Real.log (1 - x) ≤ (1 - x) / 2 * (-x) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hm2 : (1 + x) / 2 * Real.log (1 + x) ≤ (1 + x) / 2 * x :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

private lemma choose_mul_half_pow_ge {t a : ℕ} (ha1 : 1 ≤ a) (hat : 2 * a ≤ t) :
    2 / (Real.exp 2 * Real.sqrt (t : ℝ)) *
        Real.exp (-((1 - 2 * (a : ℝ) / (t : ℝ)) ^ 2 * (t : ℝ))) ≤
      (t.choose a : ℝ) * (1 / 2 : ℝ) ^ t := by
  have hta1 : 1 ≤ t - a := by omega
  have ht1 : 1 ≤ t := by omega
  have ha_le_t : a ≤ t := by omega
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hapos : (0 : ℝ) < (a : ℝ) := by positivity
  have htapos : (0 : ℝ) < ((t - a : ℕ) : ℝ) := by positivity
  have hta_cast : ((t - a : ℕ) : ℝ) = (t : ℝ) - (a : ℝ) := Nat.cast_sub ha_le_t
  -- Stirling lower bound for t! and upper bounds for a! and (t-a)!
  have htlb : Real.sqrt (t : ℝ) * ((t : ℝ) / Real.exp 1) ^ t ≤ (t.factorial : ℝ) := by
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hsq : Real.sqrt (t : ℝ) ≤ Real.sqrt (2 * Real.pi * (t : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans (Stirling.le_factorial_stirling t)
  have haub := factorial_le_stirling_upper ha1
  have htaub := factorial_le_stirling_upper hta1
  -- AM-GM: √a * √(t - a) ≤ t / 2
  have hamgm : Real.sqrt (a : ℝ) * Real.sqrt ((t - a : ℕ) : ℝ) ≤ (t : ℝ) / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : (a : ℝ) * ((t - a : ℕ) : ℝ) ≤ ((t : ℝ) / 2) ^ 2 := by
      rw [hta_cast]
      nlinarith [sq_nonneg ((a : ℝ) - (t : ℝ) / 2)]
    calc Real.sqrt ((a : ℝ) * ((t - a : ℕ) : ℝ))
        ≤ Real.sqrt (((t : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (t : ℝ) / 2 := Real.sqrt_sq (by positivity)
  -- Express binomial coefficient as factorial ratio
  have hchoose_eq : (t.choose a : ℝ) =
      (t.factorial : ℝ) / ((a.factorial : ℝ) * ((t - a).factorial : ℝ)) := by
    have hmul : (t.choose a : ℝ) * (a.factorial : ℝ) * ((t - a).factorial : ℝ) =
        (t.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha_le_t
    have hden : (a.factorial : ℝ) * ((t - a).factorial : ℝ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hden (by linarith)
  -- Bound the denominator a! * (t-a)!
  have hden_ub : (a.factorial : ℝ) * ((t - a).factorial : ℝ) ≤
      Real.exp 2 * ((t : ℝ) / 2) *
        (((a : ℝ) / Real.exp 1) ^ a * (((t - a : ℕ) : ℝ) / Real.exp 1) ^ (t - a)) := by
    have hprod := mul_le_mul haub htaub (by positivity) (by positivity)
    have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
      rw [← Real.exp_add]; norm_num
    have hrearr : Real.exp 1 * Real.sqrt (a : ℝ) * ((a : ℝ) / Real.exp 1) ^ a *
        (Real.exp 1 * Real.sqrt ((t - a : ℕ) : ℝ) * (((t - a : ℕ) : ℝ) / Real.exp 1) ^ (t - a)) =
        Real.exp 2 * (Real.sqrt (a : ℝ) * Real.sqrt ((t - a : ℕ) : ℝ)) *
          (((a : ℝ) / Real.exp 1) ^ a * (((t - a : ℕ) : ℝ) / Real.exp 1) ^ (t - a)) := by
      rw [← hexp2]; ring
    rw [hrearr] at hprod
    refine hprod.trans ?_
    gcongr
  -- Divide Stirling lower bound by upper bound on denominator
  have hratio :
      Real.sqrt (t : ℝ) * ((t : ℝ) / Real.exp 1) ^ t /
        (Real.exp 2 * ((t : ℝ) / 2) *
          (((a : ℝ) / Real.exp 1) ^ a * (((t - a : ℕ) : ℝ) / Real.exp 1) ^ (t - a))) ≤
        (t.choose a : ℝ) := by
    rw [hchoose_eq]
    exact div_le_div₀ (by positivity) htlb (by positivity) hden_ub
  -- Simplify powers of e and 1/2
  set x : ℝ := 1 - 2 * (a : ℝ) / (t : ℝ)
  have hx0 : 0 ≤ x := by
    change 0 ≤ 1 - 2 * (a : ℝ) / (t : ℝ)
    have h2at : 2 * (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast hat
    rw [sub_nonneg, div_le_one htpos]
    linarith
  have hx1 : x < 1 := by
    change 1 - 2 * (a : ℝ) / (t : ℝ) < 1
    have : (0 : ℝ) < 2 * (a : ℝ) / (t : ℝ) := by positivity
    linarith
  have h1mx : 1 - x = 2 * (a : ℝ) / (t : ℝ) := by simp [x]
  have h1px : 1 + x = 2 * ((t - a : ℕ) : ℝ) / (t : ℝ) := by
    simp only [x, hta_cast]; field_simp; ring
  have hpow_id :
      Real.sqrt (t : ℝ) * ((t : ℝ) / Real.exp 1) ^ t /
        (Real.exp 2 * ((t : ℝ) / 2) *
          (((a : ℝ) / Real.exp 1) ^ a * (((t - a : ℕ) : ℝ) / Real.exp 1) ^ (t - a))) *
        (1 / 2 : ℝ) ^ t =
      2 / (Real.exp 2 * Real.sqrt (t : ℝ)) * ((1 - x) ^ a * (1 + x) ^ (t - a))⁻¹ := by
    have hsqt : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) := Real.mul_self_sqrt htpos.le
    have hpow_e : (Real.exp 1) ^ a * (Real.exp 1) ^ (t - a) = (Real.exp 1) ^ t := by
      rw [← pow_add, Nat.add_sub_of_le ha_le_t]
    have hpow_t : (t : ℝ) ^ a * (t : ℝ) ^ (t - a) = (t : ℝ) ^ t := by
      rw [← pow_add, Nat.add_sub_of_le ha_le_t]
    have hpow_2 : (2 : ℝ) ^ a * (2 : ℝ) ^ (t - a) = (2 : ℝ) ^ t := by
      rw [← pow_add, Nat.add_sub_of_le ha_le_t]
    rw [h1mx, h1px]
    simp only [div_pow, mul_pow, one_pow]
    have h2ne : (2 : ℝ) ^ t ≠ 0 := by positivity
    have hene : (Real.exp 1) ^ t ≠ 0 := by positivity
    have htne : (t : ℝ) ^ t ≠ 0 := by positivity
    have hsqne : Real.sqrt (t : ℝ) ≠ 0 := by positivity
    have he2ne : Real.exp 2 ≠ 0 := by positivity
    have hane : (a : ℝ) ^ a ≠ 0 := by positivity
    have htane : ((t - a : ℕ) : ℝ) ^ (t - a) ≠ 0 := by positivity
    have hprod_den :
        ((2 : ℝ) ^ a * (a : ℝ) ^ a / (t : ℝ) ^ a *
          ((2 : ℝ) ^ (t - a) * ((t - a : ℕ) : ℝ) ^ (t - a) / (t : ℝ) ^ (t - a))) =
        (2 : ℝ) ^ t * ((a : ℝ) ^ a * ((t - a : ℕ) : ℝ) ^ (t - a)) / (t : ℝ) ^ t := by
      calc (2 : ℝ) ^ a * (a : ℝ) ^ a / (t : ℝ) ^ a *
            ((2 : ℝ) ^ (t - a) * ((t - a : ℕ) : ℝ) ^ (t - a) / (t : ℝ) ^ (t - a))
          = ((2 : ℝ) ^ a * (2 : ℝ) ^ (t - a)) * ((a : ℝ) ^ a * ((t - a : ℕ) : ℝ) ^ (t - a)) /
              ((t : ℝ) ^ a * (t : ℝ) ^ (t - a)) := by ring
        _ = (2 : ℝ) ^ t * ((a : ℝ) ^ a * ((t - a : ℕ) : ℝ) ^ (t - a)) / (t : ℝ) ^ t := by
            rw [hpow_2, hpow_t]
    rw [hprod_den]
    have hprod_e :
        (a : ℝ) ^ a / (Real.exp 1) ^ a * (((t - a : ℕ) : ℝ) ^ (t - a) / (Real.exp 1) ^ (t - a)) =
        (a : ℝ) ^ a * ((t - a : ℕ) : ℝ) ^ (t - a) / (Real.exp 1) ^ t := by
      rw [div_mul_div_comm, hpow_e]
    rw [hprod_e]
    field_simp
    nlinarith [hsqt]
  -- Lower bound ((1 - x)^a * (1 + x)^(t - a))⁻¹ ≥ exp(-x^2 * t) via binary_kl_le_sq
  have hkl : Real.exp (-(x ^ 2 * (t : ℝ))) ≤ ((1 - x) ^ a * (1 + x) ^ (t - a))⁻¹ := by
    have hpos : (0 : ℝ) < (1 - x) ^ a * (1 + x) ^ (t - a) := by
      have h1 : 0 < 1 - x := by linarith
      have h2 : 0 < 1 + x := by linarith
      positivity
    rw [← Real.exp_log hpos, ← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hkl_step := binary_kl_le_sq hx0 hx1
    have hmul_t := mul_le_mul_of_nonneg_right hkl_step htpos.le
    have ha_eq : (1 - x) / 2 * (t : ℝ) = (a : ℝ) := by
      rw [h1mx]; field_simp
    have hta_eq : (1 + x) / 2 * (t : ℝ) = ((t - a : ℕ) : ℝ) := by
      rw [h1px]; field_simp
    have hlhs : ((1 - x) / 2 * Real.log (1 - x) + (1 + x) / 2 * Real.log (1 + x)) * (t : ℝ) =
        (a : ℝ) * Real.log (1 - x) + ((t - a : ℕ) : ℝ) * Real.log (1 + x) := by
      calc ((1 - x) / 2 * Real.log (1 - x) + (1 + x) / 2 * Real.log (1 + x)) * (t : ℝ)
          = ((1 - x) / 2 * (t : ℝ)) * Real.log (1 - x) +
              ((1 + x) / 2 * (t : ℝ)) * Real.log (1 + x) := by ring
        _ = (a : ℝ) * Real.log (1 - x) + ((t - a : ℕ) : ℝ) * Real.log (1 + x) := by
            rw [ha_eq, hta_eq]
    rw [hlhs] at hmul_t
    linarith
  calc 2 / (Real.exp 2 * Real.sqrt (t : ℝ)) * Real.exp (-(x ^ 2 * (t : ℝ)))
      ≤ 2 / (Real.exp 2 * Real.sqrt (t : ℝ)) * ((1 - x) ^ a * (1 + x) ^ (t - a))⁻¹ := by
        gcongr
    _ = Real.sqrt (t : ℝ) * ((t : ℝ) / Real.exp 1) ^ t /
          (Real.exp 2 * ((t : ℝ) / 2) *
            (((a : ℝ) / Real.exp 1) ^ a * (((t - a : ℕ) : ℝ) / Real.exp 1) ^ (t - a))) *
          (1 / 2 : ℝ) ^ t := hpow_id.symm
    _ ≤ (t.choose a : ℝ) * (1 / 2 : ℝ) ^ t := by gcongr

/-! ### Lemma 1: Reverse Chernoff bound (`lem:reverse-Chernoff`, `main.tex:287-296`) -/

/-- Strict lower-tail Reverse Chernoff bound for `Bin(t, 1/2)`:
for `ε ∈ (0, 1/2]` with `ε² t ≥ 6`, `Pr[X < (t/2)(1 - ε)] ≥ exp(-9 ε² t / 2)`. -/
theorem reverseChernoff_lt {t : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hεt : 6 ≤ ε ^ 2 * (t : ℝ)) :
    Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2)) ≤
      (ProbabilityTheory.binomial t halfUnit).real {k : ℕ | (k : ℝ) < (t : ℝ) / 2 * (1 - ε)} := by
  -- Step 1: Parameter bounds
  have ht24 : (24 : ℝ) ≤ (t : ℝ) := by
    have hsq : ε ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have htpos : (0 : ℝ) < (t : ℝ) := by linarith
  have hεt_lin : 12 ≤ ε * (t : ℝ) := by nlinarith
  have hsqrt_le : 2 * Real.sqrt (t : ℝ) ≤ ε * (t : ℝ) := by
    have hsq : (2 * Real.sqrt (t : ℝ)) ^ 2 ≤ (ε * (t : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htpos.le]
      nlinarith
    nlinarith [Real.sqrt_nonneg (t : ℝ), mul_pos hε0 htpos]
  -- Step 2: Construct the summation interval [a, k₀] of length L ≈ √t / 2
  set thresh : ℝ := (t : ℝ) / 2 * (1 - ε)
  have hthresh_ge : (6 : ℝ) ≤ thresh := by
    simp only [thresh]; nlinarith
  set c : ℕ := Nat.ceil thresh
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (c : ℝ) := (by linarith : (1 : ℝ) ≤ thresh).trans (Nat.le_ceil thresh)
    exact_mod_cast this
  set k₀ : ℕ := c - 1
  have hk₀_lt : (k₀ : ℝ) < thresh := by
    have hc_lt : (c : ℝ) < thresh + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith
  have hk₀_ge : thresh - 1 ≤ (k₀ : ℝ) := by
    have hc_ge : thresh ≤ (c : ℝ) := Nat.le_ceil thresh
    rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith
  have hk₀_half : 2 * k₀ ≤ t := by
    have : (2 * k₀ : ℝ) < (t : ℝ) := by
      have : thresh < (t : ℝ) / 2 := by simp only [thresh]; nlinarith
      linarith
    exact_mod_cast this.le
  set L : ℕ := Nat.floor (Real.sqrt (t : ℝ) / 2) + 1
  have hL_gt : Real.sqrt (t : ℝ) / 2 < (L : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one (Real.sqrt (t : ℝ) / 2)
  have hL_le : (L : ℝ) ≤ Real.sqrt (t : ℝ) / 2 + 1 := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ Real.sqrt (t : ℝ) / 2)
    simp only [L, Nat.cast_add, Nat.cast_one]
    linarith
  have hL_le_k₀ : L ≤ k₀ + 1 := by
    have : (L : ℝ) ≤ (k₀ : ℝ) + 1 := by
      have h1 : Real.sqrt (t : ℝ) / 2 + 1 ≤ ε * (t : ℝ) / 3 := by linarith
      have h2 : (t : ℝ) / 2 * (1 - (5 / 3) * ε) ≤ thresh - (Real.sqrt (t : ℝ) / 2 + 1) := by
        simp only [thresh]; linarith
      have h3 : (2 : ℝ) ≤ (t : ℝ) / 2 * (1 - (5 / 3) * ε) := by nlinarith
      linarith
    exact_mod_cast this
  set a : ℕ := k₀ + 1 - L
  have ha_cast : (a : ℝ) = (k₀ : ℝ) + 1 - (L : ℝ) := by
    have := Nat.cast_sub (R := ℝ) hL_le_k₀
    simpa [a] using this
  have ha_ge_real : (t : ℝ) / 2 * (1 - (5 / 3) * ε) ≤ (a : ℝ) := by
    rw [ha_cast]
    simp only [thresh] at hk₀_ge
    linarith
  have ha1 : 1 ≤ a := by
    have : (2 : ℝ) ≤ (a : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (a : ℝ))
  have ha_le_k₀ : a ≤ k₀ := by omega
  have hat : 2 * a ≤ t := by omega
  -- Step 3: Sum over Finset.Icc a k₀
  rw [binomial_half_real_eq_sum]
  have hsub : Finset.Icc a k₀ ⊆ Finset.Iic t := by
    intro k hk
    exact Finset.mem_Iic.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hsum_ge :
      ∑ k ∈ Finset.Icc a k₀, (t.choose k : ℝ) * (1 / 2 : ℝ) ^ t ≤
        ∑ k ∈ Finset.Iic t, ({k : ℕ | (k : ℝ) < thresh}).indicator
          (fun k ↦ (t.choose k : ℝ) * (1 / 2 : ℝ) ^ t) k := by
    calc ∑ k ∈ Finset.Icc a k₀, (t.choose k : ℝ) * (1 / 2 : ℝ) ^ t
        = ∑ k ∈ Finset.Icc a k₀,
            ({k : ℕ | (k : ℝ) < thresh}).indicator
              (fun k ↦ (t.choose k : ℝ) * (1 / 2 : ℝ) ^ t) k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkle : (k : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          rw [Set.indicator_of_mem (lt_of_le_of_lt hkle hk₀_lt)]
      _ ≤ ∑ k ∈ Finset.Iic t,
            ({k : ℕ | (k : ℝ) < thresh}).indicator
              (fun k ↦ (t.choose k : ℝ) * (1 / 2 : ℝ) ^ t) k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            Set.indicator_nonneg (fun _ _ ↦ by positivity) k
  have hterm_ge :
      (L : ℝ) * ((t.choose a : ℝ) * (1 / 2 : ℝ) ^ t) ≤
        ∑ k ∈ Finset.Icc a k₀, (t.choose k : ℝ) * (1 / 2 : ℝ) ^ t := by
    have hcard : (Finset.Icc a k₀).card = L := by
      rw [Nat.card_Icc]; omega
    calc (L : ℝ) * ((t.choose a : ℝ) * (1 / 2 : ℝ) ^ t)
        = ∑ _k ∈ Finset.Icc a k₀, (t.choose a : ℝ) * (1 / 2 : ℝ) ^ t := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc a k₀, (t.choose k : ℝ) * (1 / 2 : ℝ) ^ t := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hmem := Finset.mem_Icc.mp hk
          have hch : t.choose a ≤ t.choose k := choose_mono_left_half hmem.1 (by omega)
          gcongr
  -- Step 4: Combine with choose_mul_half_pow_ge
  set x : ℝ := 1 - 2 * (a : ℝ) / (t : ℝ)
  have hx_nonneg : 0 ≤ x := by
    change 0 ≤ 1 - 2 * (a : ℝ) / (t : ℝ)
    have : 2 * (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast hat
    rw [sub_nonneg, div_le_one htpos]; linarith
  have hx_le : x ≤ (5 / 3) * ε := by
    change 1 - 2 * (a : ℝ) / (t : ℝ) ≤ (5 / 3) * ε
    have hmul : (t : ℝ) * (1 - (5 / 3) * ε) ≤ 2 * (a : ℝ) := by linarith
    have hdiv : 1 - (5 / 3) * ε ≤ 2 * (a : ℝ) / (t : ℝ) :=
      (le_div_iff₀ htpos).mpr (by linarith)
    linarith
  have hsingle := choose_mul_half_pow_ge ha1 hat
  have hpref : Real.exp (-2) ≤ (L : ℝ) * (2 / (Real.exp 2 * Real.sqrt (t : ℝ))) := by
    rw [Real.exp_neg]
    have hsqne : Real.sqrt (t : ℝ) ≠ 0 := by positivity
    have hene : Real.exp 2 ≠ 0 := by positivity
    calc (Real.exp 2)⁻¹
        = (Real.sqrt (t : ℝ) / 2) * (2 / (Real.exp 2 * Real.sqrt (t : ℝ))) := by field_simp
      _ ≤ (L : ℝ) * (2 / (Real.exp 2 * Real.sqrt (t : ℝ))) := by gcongr
  have hexp_cmp : -(9 * ε ^ 2 * (t : ℝ) / 2) ≤ -2 + -(x ^ 2 * (t : ℝ)) := by
    have hxsq : x ^ 2 ≤ ((5 / 3) * ε) ^ 2 :=
      pow_le_pow_left₀ hx_nonneg hx_le 2
    have hxsqt : x ^ 2 * (t : ℝ) ≤ (25 / 9) * (ε ^ 2 * (t : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hxsq htpos.le
      linarith
    linarith
  calc Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2))
      ≤ Real.exp (-2 + -(x ^ 2 * (t : ℝ))) := Real.exp_le_exp.mpr hexp_cmp
    _ = Real.exp (-2) * Real.exp (-(x ^ 2 * (t : ℝ))) := Real.exp_add _ _
    _ ≤ (L : ℝ) * (2 / (Real.exp 2 * Real.sqrt (t : ℝ))) * Real.exp (-(x ^ 2 * (t : ℝ))) := by
        gcongr
    _ = (L : ℝ) * (2 / (Real.exp 2 * Real.sqrt (t : ℝ)) * Real.exp (-(x ^ 2 * (t : ℝ)))) := by
        ring
    _ ≤ (L : ℝ) * ((t.choose a : ℝ) * (1 / 2 : ℝ) ^ t) := by gcongr
    _ ≤ ∑ k ∈ Finset.Icc a k₀, (t.choose k : ℝ) * (1 / 2 : ℝ) ^ t := hterm_ge
    _ ≤ ∑ k ∈ Finset.Iic t,
          ({k : ℕ | (k : ℝ) < thresh}).indicator (fun k ↦ (t.choose k : ℝ) * (1 / 2 : ℝ) ^ t) k :=
        hsum_ge

/-- Lemma 1 (lower tail, `lem:reverse-Chernoff`, `main.tex:287-291`):
for `X ~ Bin(t, 1/2)` and `ε ∈ (0, 1/2]` with `ε² t ≥ 6`,
`Pr[X ≤ (t/2)(1 - ε)] ≥ exp(-9 ε² t / 2)`. -/
theorem reverseChernoff_le {t : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hεt : 6 ≤ ε ^ 2 * (t : ℝ)) :
    Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2)) ≤
      (ProbabilityTheory.binomial t halfUnit).real {k : ℕ | (k : ℝ) ≤ (t : ℝ) / 2 * (1 - ε)} :=
  (reverseChernoff_lt hε0 hε1 hεt).trans
    (MeasureTheory.measureReal_mono fun _ hk ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hk)))

/-- Strict upper-tail Reverse Chernoff bound for `Bin(t, 1/2)`:
for `ε ∈ (0, 1/2]` with `ε² t ≥ 6`, `Pr[X > (t/2)(1 + ε)] ≥ exp(-9 ε² t / 2)`. -/
theorem reverseChernoff_gt {t : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hεt : 6 ≤ ε ^ 2 * (t : ℝ)) :
    Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2)) ≤
      (ProbabilityTheory.binomial t halfUnit).real {k : ℕ | (t : ℝ) / 2 * (1 + ε) < (k : ℝ)} := by
  rw [← binomial_half_real_reflect t {k : ℕ | (t : ℝ) / 2 * (1 + ε) < (k : ℝ)}]
  have heq :
      (ProbabilityTheory.binomial t halfUnit).real
        {k : ℕ | k ≤ t ∧ (t : ℝ) / 2 * (1 + ε) < ((t - k : ℕ) : ℝ)} =
      (ProbabilityTheory.binomial t halfUnit).real {k : ℕ | (k : ℝ) < (t : ℝ) / 2 * (1 - ε)} := by
    rw [binomial_half_real_eq_sum, binomial_half_real_eq_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkt : k ≤ t := Finset.mem_Iic.mp hk
    have hiff : (k ≤ t ∧ (t : ℝ) / 2 * (1 + ε) < ((t - k : ℕ) : ℝ)) ↔
        (k : ℝ) < (t : ℝ) / 2 * (1 - ε) := by
      rw [Nat.cast_sub hkt]
      constructor
      · intro h; linarith
      · intro h; exact ⟨hkt, by linarith⟩
    by_cases hmem : (k : ℝ) < (t : ℝ) / 2 * (1 - ε)
    · simp [Set.indicator, hiff, hmem]
    · simp [Set.indicator, hiff, hmem]
  simp only [Set.mem_ofPred_eq]
  rw [heq]
  exact reverseChernoff_lt hε0 hε1 hεt

/-- Lemma 1 (upper tail, `lem:reverse-Chernoff`, `main.tex:293-295`):
for `X ~ Bin(t, 1/2)` and `ε ∈ (0, 1/2]` with `ε² t ≥ 6`,
`Pr[X ≥ (t/2)(1 + ε)] ≥ exp(-9 ε² t / 2)`. -/
theorem reverseChernoff_ge {t : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hεt : 6 ≤ ε ^ 2 * (t : ℝ)) :
    Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2)) ≤
      (ProbabilityTheory.binomial t halfUnit).real {k : ℕ | (t : ℝ) / 2 * (1 + ε) ≤ (k : ℝ)} :=
  (reverseChernoff_gt hε0 hε1 hεt).trans
    (MeasureTheory.measureReal_mono fun _ hk ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hk)))

/-- Lemma 1 (lower tail, `HasLaw` form, `lem:reverse-Chernoff`, `main.tex:287-291`):
for any random variable `X : Ω → ℕ` with law `Bin(t, 1/2)` under `P`,
`P.real {ω | X ω ≤ (t/2)(1 - ε)} ≥ exp(-9 ε² t / 2)`. -/
theorem reverseChernoff_le_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {t : ℕ} (hX : HasLaw X (ProbabilityTheory.binomial t halfUnit) P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hεt : 6 ≤ ε ^ 2 * (t : ℝ)) :
    Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2)) ≤
      P.real {ω | (X ω : ℝ) ≤ (t : ℝ) / 2 * (1 - ε)} := by
  have hmap : P.real (X ⁻¹' {k : ℕ | (k : ℝ) ≤ (t : ℝ) / 2 * (1 - ε)}) =
      (ProbabilityTheory.binomial t halfUnit).real {k : ℕ | (k : ℝ) ≤ (t : ℝ) / 2 * (1 - ε)} := by
    rw [← hX.map_eq, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSpace.measurableSet_top]
  simpa only [Set.preimage_ofPred_eq] using (reverseChernoff_le hε0 hε1 hεt).trans hmap.symm.le

/-- Lemma 1 (upper tail, `HasLaw` form, `lem:reverse-Chernoff`, `main.tex:293-295`):
for any random variable `X : Ω → ℕ` with law `Bin(t, 1/2)` under `P`,
`P.real {ω | X ω ≥ (t/2)(1 + ε)} ≥ exp(-9 ε² t / 2)`. -/
theorem reverseChernoff_ge_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {t : ℕ} (hX : HasLaw X (ProbabilityTheory.binomial t halfUnit) P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hεt : 6 ≤ ε ^ 2 * (t : ℝ)) :
    Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2)) ≤
      P.real {ω | (t : ℝ) / 2 * (1 + ε) ≤ (X ω : ℝ)} := by
  have hmap : P.real (X ⁻¹' {k : ℕ | (t : ℝ) / 2 * (1 + ε) ≤ (k : ℝ)}) =
      (ProbabilityTheory.binomial t halfUnit).real {k : ℕ | (t : ℝ) / 2 * (1 + ε) ≤ (k : ℝ)} := by
    rw [← hX.map_eq, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSpace.measurableSet_top]
  simpa only [Set.preimage_ofPred_eq] using (reverseChernoff_ge hε0 hε1 hεt).trans hmap.symm.le

/-! ### Uniform Boolean probability space helpers -/

/-- Real-valued probability of an event `E : Set Ω` under the uniform distribution on a finite
nonempty type `Ω`. -/
noncomputable def uniformProb {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Set Ω) : ℝ :=
  ((uniformOfFintype Ω).toOuterMeasure E).toReal

/-- `uniformProb E` equals the fraction `|{ω | ω ∈ E}| / |Ω|`. -/
theorem uniformProb_eq_card_div {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Set Ω)
    [DecidablePred (· ∈ E)] :
    uniformProb E = ((Finset.univ.filter fun ω : Ω ↦ ω ∈ E).card : ℝ) / (Fintype.card Ω : ℝ) :=
  toOuterMeasure_uniformOfFintype_toReal E

/-- `uniformProb E` is nonnegative. -/
theorem uniformProb_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Set Ω) :
    0 ≤ uniformProb E :=
  ENNReal.toReal_nonneg

/-- `uniformProb` is monotone with respect to set inclusion. -/
theorem uniformProb_mono {Ω : Type*} [Fintype Ω] [Nonempty Ω] {E F : Set Ω} (h : E ⊆ F) :
    uniformProb E ≤ uniformProb F := by
  classical
  rw [uniformProb_eq_card_div, uniformProb_eq_card_div]
  gcongr

/-- `uniformProb Eᶜ = 1 - uniformProb E`. -/
theorem uniformProb_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Set Ω) :
    uniformProb Eᶜ = 1 - uniformProb E := by
  have h := toOuterMeasure_toReal_add_compl (uniformOfFintype Ω) E
  simp only [uniformProb]
  linarith

/-- Binary union bound for `uniformProb`. -/
theorem uniformProb_union_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E F : Set Ω) :
    uniformProb (E ∪ F) ≤ uniformProb E + uniformProb F := by
  classical
  rw [uniformProb_eq_card_div, uniformProb_eq_card_div, uniformProb_eq_card_div, ← add_div]
  gcongr
  have hsub : (Finset.univ.filter fun ω : Ω ↦ ω ∈ E ∪ F) ⊆
      (Finset.univ.filter fun ω : Ω ↦ ω ∈ E) ∪ (Finset.univ.filter fun ω : Ω ↦ ω ∈ F) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_union, true_and,
      Finset.mem_union] at hω ⊢
    exact hω
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Finite union bound for `uniformProb`. -/
theorem uniformProb_biUnion_le {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    (s : Finset ι) (E : ι → Set Ω) :
    uniformProb (⋃ a ∈ s, E a) ≤ ∑ a ∈ s, uniformProb (E a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    rw [uniformProb_eq_card_div]
    simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    have hun : (⋃ b ∈ insert a s, E b) = E a ∪ ⋃ b ∈ s, E b := by
      ext ω; simp [Finset.mem_insert]
    rw [hun]
    exact (uniformProb_union_le _ _).trans (add_le_add_right ih _)

/-- Probabilistic method existence principle: if the sum of probabilities of bad events over a
finite set `s` is strictly less than `1`, there exists `ω : Ω` avoiding every bad event in `s`. -/
theorem exists_not_mem_of_prob_union_lt_one {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    (s : Finset ι) (bad : ι → Set Ω) (hlt : ∑ a ∈ s, uniformProb (bad a) < 1) :
    ∃ ω : Ω, ∀ a ∈ s, ω ∉ bad a := by
  classical
  have hprob : uniformProb (⋃ a ∈ s, bad a) < 1 :=
    (uniformProb_biUnion_le s bad).trans_lt hlt
  by_contra hall
  push Not at hall
  have huniv : (⋃ a ∈ s, bad a) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    exact hall ω
  rw [huniv, uniformProb_eq_card_div] at hprob
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := by positivity
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, div_self hcard.ne'] at hprob
  linarith

/-- Product independence for uniform distributions on function spaces `∀ i, α i`. -/
theorem uniformProb_pi_iInter {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] (E : ∀ i, Set (α i)) :
    uniformProb {f : ∀ i, α i | ∀ i, f i ∈ E i} = ∏ i, uniformProb (E i) := by
  classical
  simp only [uniformProb_eq_card_div]
  rw [Finset.prod_div_distrib, Fintype.card_pi, Nat.cast_prod]
  congr 1
  have hcard :
      (Finset.univ.filter fun f : ∀ i, α i ↦ ∀ i, f i ∈ E i).card =
        ∏ i, (Finset.univ.filter fun x : α i ↦ x ∈ E i).card := by
    rw [← Fintype.card_piFinset]
    congr 1
    ext f
    simp [Fintype.mem_piFinset]
  exact_mod_cast hcard

/-- Splitting a uniform function space `β → γ` along a subset `S : Finset β`: an event depending
on `S` and an event depending on `Sᶜ` are independent. -/
private lemma uniformProb_split_subset {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [Nonempty γ] (S : Finset β)
    (E₁ : Set ((j : S) → γ)) (E₂ : Set ({j : β // j ∉ S} → γ)) :
    uniformProb {ω : β → γ | (fun j : S ↦ ω j.1) ∈ E₁ ∧ (fun j : {j // j ∉ S} ↦ ω j.1) ∈ E₂} =
      uniformProb E₁ * uniformProb E₂ := by
  classical
  let e : (β → γ) ≃ ((j : S) → γ) × ({j : β // j ∉ S} → γ) :=
    { toFun := fun ω ↦ (fun j ↦ ω j.1, fun j ↦ ω j.1)
      invFun := fun p j ↦ if hj : j ∈ S then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩
      left_inv := fun ω ↦ by funext j; by_cases hj : j ∈ S <;> simp [hj]
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext (funext fun j ↦ by simp [j.2])
        (funext fun j ↦ by simp [j.2]) }
  have hcard :
      (Finset.univ.filter fun ω : β → γ ↦
        (fun j : S ↦ ω j.1) ∈ E₁ ∧ (fun j : {j // j ∉ S} ↦ ω j.1) ∈ E₂).card =
      (Finset.univ.filter fun f : (j : S) → γ ↦ f ∈ E₁).card *
        (Finset.univ.filter fun g : {j : β // j ∉ S} → γ ↦ g ∈ E₂).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun ω _ ↦ e ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, e] at hω ⊢
      exact hω
    · intro ω₁ _ ω₂ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have happ := e.apply_symm_apply p
      have h1 : (fun j : S ↦ e.symm p j.1) = (e (e.symm p)).1 := rfl
      have h2 : (fun j : {j // j ∉ S} ↦ e.symm p j.1) = (e (e.symm p)).2 := rfl
      rw [h1, h2, happ]
      exact hp
  have htot : Fintype.card (β → γ) =
      Fintype.card ((j : S) → γ) * Fintype.card ({j : β // j ∉ S} → γ) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  simp only [uniformProb_eq_card_div, Set.mem_ofPred_eq]
  rw [hcard, htot]
  push_cast
  ring

private lemma uniformProb_disjoint_finset_iInter {β γ κ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [Nonempty γ] (s : Finset κ)
    (S : κ → Finset β) (hdisj : Set.PairwiseDisjoint (s : Set κ) S)
    (E : ∀ c : κ, Set ((j : S c) → γ)) :
    uniformProb {ω : β → γ | ∀ c ∈ s, (fun j : S c ↦ ω j.1) ∈ E c} =
      ∏ c ∈ s, uniformProb (E c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, Finset.prod_empty]
    rw [uniformProb_eq_card_div]
    simp
  | insert c₀ s hc₀ ih =>
    have hdisj_s : Set.PairwiseDisjoint (s : Set κ) S :=
      hdisj.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    have hdisj_c₀ : ∀ c ∈ s, Disjoint (S c₀) (S c) := fun c hc ↦
      hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hc))
        (fun h ↦ hc₀ (h ▸ hc))
    let E₂ : Set ({j : β // j ∉ S c₀} → γ) :=
      {g | ∀ c (hc : c ∈ s),
        (fun j : S c ↦ g ⟨j.1, Finset.disjoint_left.mp (hdisj_c₀ c hc).symm j.2⟩) ∈ E c}
    have hsplit := uniformProb_split_subset (S c₀) (E c₀) E₂
    have hlhs : {ω : β → γ | ∀ c ∈ insert c₀ s, (fun j : S c ↦ ω j.1) ∈ E c} =
        {ω : β → γ | (fun j : S c₀ ↦ ω j.1) ∈ E c₀ ∧ (fun j : {j // j ∉ S c₀} ↦ ω j.1) ∈ E₂} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, E₂]
    have hrem : uniformProb E₂ =
        uniformProb {ω : β → γ | ∀ c ∈ s, (fun j : S c ↦ ω j.1) ∈ E c} := by
      have h2 := uniformProb_split_subset (S c₀) (Set.univ : Set ((j : S c₀) → γ)) E₂
      have huniv : uniformProb (Set.univ : Set ((j : S c₀) → γ)) = 1 := by
        rw [uniformProb_eq_card_div]
        simp
      rw [huniv, one_mul] at h2
      rw [← h2]
      congr 1
      ext ω
      simp [E₂]
    rw [hlhs, hsplit, hrem, ih hdisj_s, Finset.prod_insert hc₀]

/-- Product independence for a uniform distribution on `β → γ` over a pairwise disjoint family of
subsets `S : κ → Finset β`, when each event `E c` depends only on the restriction of `ω` to
`S c`. -/
theorem uniformProb_disjoint_family_iInter {β γ κ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [Nonempty γ] [Fintype κ]
    (S : κ → Finset β) (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (S c₁) (S c₂))
    (E : ∀ c : κ, Set ((j : S c) → γ)) :
    uniformProb {ω : β → γ | ∀ c : κ, (fun j : S c ↦ ω j.1) ∈ E c} =
      ∏ c : κ, uniformProb (E c) := by
  have h := uniformProb_disjoint_finset_iInter (Finset.univ : Finset κ) S
    (fun _ _ _ _ hne ↦ hdisj hne) E
  simpa only [Finset.mem_univ, forall_const] using h

/-- Binary disjoint-subset independence for `uniformProb` on `β → γ`. -/
theorem uniformProb_disjoint_pair_inter {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [Nonempty γ] (S₁ S₂ : Finset β) (hdisj : Disjoint S₁ S₂)
    (E₁ : Set ((j : S₁) → γ)) (E₂ : Set ((j : S₂) → γ)) :
    uniformProb {ω : β → γ | (fun j : S₁ ↦ ω j.1) ∈ E₁ ∧ (fun j : S₂ ↦ ω j.1) ∈ E₂} =
      uniformProb E₁ * uniformProb E₂ := by
  let S : Fin 2 → Finset β := ![S₁, S₂]
  have hpair : Pairwise fun c₁ c₂ : Fin 2 ↦ Disjoint (S c₁) (S c₂) := by
    intro c₁ c₂ hne
    fin_cases c₁ <;> fin_cases c₂ <;> simp_all [S, Disjoint.symm]
  let E : ∀ c : Fin 2, Set ((j : S c) → γ) := fun c ↦
    match c with
    | ⟨0, _⟩ => E₁
    | ⟨1, _⟩ => E₂
  have h := uniformProb_disjoint_family_iInter S hpair E
  have hlhs : {ω : β → γ | (fun j : S₁ ↦ ω j.1) ∈ E₁ ∧ (fun j : S₂ ↦ ω j.1) ∈ E₂} =
      {ω : β → γ | ∀ c : Fin 2, (fun j : S c ↦ ω j.1) ∈ E c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two]
    rfl
  rw [hlhs, h, Fin.prod_univ_two]
  rfl

/-- Number of `true` entries of a Boolean function `ω : α → Bool` restricted to a subset `S`. -/
def countTrue {α : Type*} (S : Finset α) (ω : α → Bool) : ℕ :=
  (S.filter fun j ↦ ω j = true).card

/-- `countTrue S ω` equals `(S.filter fun j ↦ ω j = true).card`. -/
theorem countTrue_eq_card_filter {α : Type*} (S : Finset α) (ω : α → Bool) :
    countTrue S ω = (S.filter fun j ↦ ω j = true).card := by
  rfl

/-- `countTrue` is additive over pairwise disjoint finite families of subsets. -/
theorem countTrue_biUnion {α ι : Type*} [DecidableEq α] (s : Finset ι) (S : ι → Finset α)
    (hdisj : Set.PairwiseDisjoint (s : Set ι) S) (ω : α → Bool) :
    countTrue (s.biUnion S) ω = ∑ c ∈ s, countTrue (S c) ω := by
  simp only [countTrue, Finset.filter_biUnion]
  refine Finset.card_biUnion fun a ha b hb hab ↦ ?_
  exact (hdisj ha hb hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- `uniformProb Set.univ = 1`. -/
theorem uniformProb_univ {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    uniformProb (Set.univ : Set Ω) = 1 := by
  rw [uniformProb_eq_card_div]
  simp

/-- Strict product inequality over a nonempty finset of nonnegative reals. -/
theorem prod_lt_prod_of_nonneg_of_lt {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have hlta : f a < g a := hlt a (Finset.mem_insert_self _ _)
    have hga : 0 < g a := lt_of_le_of_lt hfa hlta
    by_cases ht : t.Nonempty
    · have hih := ih ht (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
      have hprod_nonneg : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      calc f a * ∏ i ∈ t, f i
          ≤ g a * ∏ i ∈ t, f i := mul_le_mul_of_nonneg_right hlta.le hprod_nonneg
        _ < g a * ∏ i ∈ t, g i := mul_lt_mul_of_pos_left hih hga
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simpa using hlta

/-- Counting `true` bits on a subset `S` under the uniform distribution on `α → Bool` has exact
law `Bin(|S|, 1/2)`. -/
theorem uniformProb_countTrue_eq_binomial {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (P : Set ℕ) :
    uniformProb {ω : α → Bool | countTrue S ω ∈ P} =
      (ProbabilityTheory.binomial S.card halfUnit).real P := by
  classical
  have hred : uniformProb {ω : α → Bool | countTrue S ω ∈ P} =
      uniformProb {f : (j : S) → Bool | (Finset.univ.filter fun j : S ↦ f j = true).card ∈ P} := by
    let Sfam : Fin 1 → Finset α := fun _ ↦ S
    have hpair : Pairwise fun c₁ c₂ : Fin 1 ↦ Disjoint (Sfam c₁) (Sfam c₂) := by
      intro c₁ c₂ hne; exact absurd (Subsingleton.elim c₁ c₂) hne
    let Efam : ∀ c : Fin 1, Set ((j : Sfam c) → Bool) :=
      fun _ ↦ {f | (Finset.univ.filter fun j : S ↦ f j = true).card ∈ P}
    have h := uniformProb_disjoint_family_iInter Sfam hpair Efam
    rw [Fin.prod_univ_one] at h
    convert h using 2
    ext ω
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Efam, countTrue]
    have hcard : (S.filter fun j ↦ ω j = true).card =
        (Finset.univ.filter fun j : S ↦ ω j.1 = true).card := by
      refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
      · intro j hj; simp [(Finset.mem_filter.mp hj).2]
      · intro j₁ _ j₂ _ heq; exact congrArg Subtype.val heq
      · intro j hj; exact ⟨j.1, Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩
    rw [hcard]
  rw [hred, uniformProb_eq_card_div, binomial_half_real_eq_sum]
  have htot : Fintype.card ((j : S) → Bool) = 2 ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [htot]
  have hfiber :
      (Finset.univ.filter fun f : (j : S) → Bool ↦
        (Finset.univ.filter fun j : S ↦ f j = true).card ∈ P).card =
      ∑ k ∈ Finset.Iic S.card, if k ∈ P then S.card.choose k else 0 := by
    have hmap : ∀ f : (j : S) → Bool,
        (Finset.univ.filter fun j : S ↦ f j = true).card ∈ Finset.Iic S.card := fun f ↦
      Finset.mem_Iic.mpr ((Finset.card_filter_le _ _).trans (by simp))
    rw [Finset.card_eq_sum_card_fiberwise (f := fun f : (j : S) → Bool ↦
        (Finset.univ.filter fun j : S ↦ f j = true).card) (t := Finset.Iic S.card)
        (fun f _ ↦ hmap f)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkP : k ∈ P
    · simp only [hkP, ↓reduceIte]
      have hcard_k :
          ((Finset.univ.filter fun f : (j : S) → Bool ↦
            (Finset.univ.filter fun j : S ↦ f j = true).card ∈ P).filter fun f ↦
            (Finset.univ.filter fun j : S ↦ f j = true).card = k).card =
          (Finset.powersetCard k (Finset.univ : Finset S)).card := by
        refine Finset.card_bij (fun f _ ↦ Finset.univ.filter fun j : S ↦ f j = true) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf.2⟩
        · intro f₁ _ f₂ _ heq
          funext j
          have hiff : f₁ j = true ↔ f₂ j = true := by
            simpa using Finset.ext_iff.mp heq j
          cases h1 : f₁ j <;> cases h2 : f₂ j <;> simp_all
        · intro T hT
          obtain ⟨-, hTcard⟩ := Finset.mem_powersetCard.mp hT
          refine ⟨fun j ↦ decide (j ∈ T), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hfilt : (Finset.univ.filter fun j : S ↦ decide (j ∈ T) = true) = T := by
              ext j; simp
            rw [hfilt, hTcard]
            exact ⟨hkP, rfl⟩
          · ext j; simp
      rw [hcard_k, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
    · simp only [hkP, ↓reduceIte]
      apply Finset.card_eq_zero.mpr
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hfP, rfl⟩
      exact hkP hfP
  simp only [Set.mem_ofPred_eq]
  rw [hfiber, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkP : k ∈ P
  · rw [Set.indicator_of_mem hkP]
    simp only [hkP, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    rw [one_div, inv_pow, div_eq_mul_inv]
  · rw [Set.indicator_of_notMem hkP]
    simp only [hkP, ↓reduceIte, Nat.cast_zero, zero_div]

/-- Convenience specialization of `uniformProb_countTrue_eq_binomial` for a direct function
`f : (j : S) → Bool`. -/
theorem uniformProb_sub_countTrue_eq_binomial {α : Type*} [DecidableEq α]
    (S : Finset α) (P : Set ℕ) :
    uniformProb {f : (j : S) → Bool | (Finset.univ.filter fun j : S ↦ f j = true).card ∈ P} =
      (ProbabilityTheory.binomial S.card halfUnit).real P := by
  classical
  have h := uniformProb_countTrue_eq_binomial (α := S) Finset.univ P
  simpa only [countTrue, Finset.card_univ, Fintype.card_coe] using h

end Papers.arxiv_2502_10516
