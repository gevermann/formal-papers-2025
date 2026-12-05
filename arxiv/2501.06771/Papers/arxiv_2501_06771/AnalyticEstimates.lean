module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Rybarczyk, Małgorzata Sulkowska,
   "Modularity of preferential attachment graphs", arXiv:2501.06771,
   https://arxiv.org/abs/2501.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2501_06771.MeasureDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Stirling, Harmonic, Arrival-Measure, and Weighted Indicator Sum Estimates

Robbins' two-sided Stirling bounds, two-sided `1 / √(π j)` bounds for `coeffC`, prefix, global,
full-set, and consecutive-pair bounds for `muMeasure`, the Boas–Wrench Euler–Mascheroni harmonic
approximation, and uniform finite-horizon and `IsBigO` bounds for weighted indicator sums, proved in
Lean with standard Lean axioms.

## Main declarations

* `stirling_approximation`, `coeffC_bounds`, `harmonic_approximation`, `sum_Icc_inv_le_log_div_add`.
* `muMeasure_prefixSet_le`, `muMeasure_le_sqrt_add_half`, `abs_muMeasure_univ_sub_sqrt_le`,
  `abs_muMeasure_sub_of_pair_partition`.
* `abs_sum_indDelta_div_sub_le`, `sum_indDelta_div_sub_isBigO`, `sum_indDelta_mul_sub_one_div_le`,
  `abs_sum_indDelta_sqrt_muMeasure_sub_le_pair`, `abs_sum_indDelta_sqrt_muMeasure_sub_le`,
  `sum_indDelta_sqrt_muMeasure_sub_isBigO_pair`, `sum_indDelta_sqrt_muMeasure_sub_isBigO`.

## Source correspondence

* `modularity_PA.tex`, `\label{lemma:Stirling}`, `\label{lemma:ct}`,
  `\label{lemma:mu}`, `\label{lemma:harmonic}`, `\label{lemma:only_delta}`,
  `\label{lemma:Zi_first_part}`, `\label{lemma:Zi_second_part}`.
-/

public section

open Filter Finset Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2501_06771

/-! ### Robbins' Stirling bounds, `c_j` and `μ` bounds, and Boas–Wrench harmonic estimate -/

private lemma sum_Icc_succ_shift (F : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (k + 1), F i = F 1 + ∑ m ∈ Finset.Icc 1 k, F (m + 1) := by
  induction k with
  | zero => simp
  | succ r ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      add_assoc]

private lemma sum_Icc_split {t₀ M : ℕ} (hle : t₀ ≤ M) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 M, F i =
      ∑ i ∈ Finset.Icc 1 t₀, F i + ∑ i ∈ Finset.Icc (t₀ + 1) M, F i := by
  rw [← Finset.sum_sdiff (Finset.Icc_subset_Icc_right hle), add_comm]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega

private lemma sqrt_succ_sub_mul_add (m : ℕ) :
    (Real.sqrt (m + 1 : ℕ) - Real.sqrt m) * (Real.sqrt (m + 1 : ℕ) + Real.sqrt m) = 1 := by
  have h1 : Real.sqrt (m + 1 : ℕ) ^ 2 = (m : ℝ) + 1 := by
    rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg m)]

/-- Robbins' two-sided Stirling bounds for `n ≥ 1`:
`√(2πn) (n/e)^n exp(1 / (12n + 1)) < n! < √(2πn) (n/e)^n exp(1 / (12n))`. -/
theorem stirling_approximation {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
        Real.exp (1 / (12 * (n : ℝ) + 1)) < (n.factorial : ℝ) ∧
      (n.factorial : ℝ) < Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
        Real.exp (1 / (12 * (n : ℝ))) := by
  let f : ℕ → ℝ := fun j ↦ Real.log (Stirling.stirlingSeq (j + 1))
  let L : ℕ → ℝ := fun j ↦ f j - 1 / (12 * ((j : ℝ) + 1) + 1)
  let U : ℕ → ℝ := fun j ↦ f j - 1 / (12 * ((j : ℝ) + 1))
  have hf_tendsto : Tendsto f atTop (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have hinv := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hL_tendsto : Tendsto L atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have h0 : Tendsto (fun j : ℕ ↦ 1 / (12 * ((j : ℝ) + 1) + 1)) atTop (𝓝 0) := squeeze_zero
      (fun _ ↦ by positivity) (fun _ ↦ one_div_le_one_div_of_le (by positivity)
        (by push_cast; linarith)) hinv
    simpa [L] using hf_tendsto.sub h0
  have hU_tendsto : Tendsto U atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have h0 : Tendsto (fun j : ℕ ↦ 1 / (12 * ((j : ℝ) + 1))) atTop (𝓝 0) := squeeze_zero
      (fun _ ↦ by positivity) (fun _ ↦ one_div_le_one_div_of_le (by positivity)
        (by push_cast; linarith)) hinv
    simpa [U] using hf_tendsto.sub h0
  have hL_anti : StrictAnti L := strictAnti_nat_of_succ_lt fun j ↦ by
    have hsum := Stirling.log_stirlingSeq_sdiff_hasSum j
    set a : ℕ → ℝ := fun k ↦
      (1 : ℝ) / (2 * ↑(k + 1) + 1) * ((1 / (2 * ↑(j + 1) + 1)) ^ 2) ^ ↑(k + 1)
    have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp [a]; positivity
    have hshift : HasSum (fun k ↦ a (k + 2)) (f j - f (j + 1) - (a 0 + a 1)) := by
      simpa [Finset.sum_range_succ, f] using (hasSum_nat_add_iff' 2).mpr hsum
    have hrat : 1 / (12 * ((j : ℝ) + 1) + 1) - 1 / (12 * ((j : ℝ) + 2) + 1) < a 0 := by
      dsimp [a]; push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_lt_iff₀ (mul_pos (by positivity) (by positivity))]
      field_simp [(by positivity : 2 * ((j : ℝ) + 1) + 1 ≠ 0)]; nlinarith
    dsimp only [L]; rw [show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
    linarith [hshift.nonneg fun k ↦ (ha_pos (k + 2)).le, ha_pos 1]
  have hU_mono : StrictMono U := strictMono_nat_of_lt_succ fun j ↦ by
    have hsum := Stirling.log_stirlingSeq_sdiff_hasSum j
    set u : ℝ := (j : ℝ) + 1; set r : ℝ := (1 / (2 * u + 1)) ^ 2
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_lt1 : r < 1 := by
      dsimp [r]; have hdiv : 1 / (2 * u + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith [div_pos zero_lt_one (by positivity : 0 < 2 * u + 1)]
    have hgeo : HasSum (fun k : ℕ ↦ r ^ (k + 1) / 3) (1 / (12 * u) - 1 / (12 * (u + 1))) := by
      have hfn : (fun k : ℕ ↦ r ^ (k + 1) / 3) = fun k : ℕ ↦ r ^ k * r / 3 := by
        ext k; rw [pow_succ]
      have h1r : 1 - r = 4 * u * (u + 1) / (2 * u + 1) ^ 2 := by
        dsimp [r]; field_simp [(by positivity : 2 * u + 1 ≠ 0)]; ring
      have hval : 1 / (12 * u) - 1 / (12 * (u + 1)) = (1 - r)⁻¹ * r / 3 := by
        rw [h1r]; dsimp [r]
        field_simp [hu_pos.ne', (by positivity : u + 1 ≠ 0), (by positivity : 2 * u + 1 ≠ 0)]; ring
      rw [hfn, hval]; exact ((hasSum_geometric_of_lt_one hr_pos.le hr_lt1).mul_right r).div_const 3
    set d : ℕ → ℝ := fun k ↦ r ^ (k + 1) / 3 - (1 : ℝ) / (2 * ↑(k + 1) + 1) * r ^ (k + 1)
    have hd_hasSum : HasSum d ((1 / (12 * u) - 1 / (12 * (u + 1))) - (f j - f (j + 1))) :=
      hgeo.sub (by simpa [r, u, f] using hsum)
    have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ by
      dsimp [d]; nlinarith [pow_nonneg hr_pos.le (k + 1),
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3)
          (by push_cast; linarith : (3 : ℝ) ≤ 2 * ↑(k + 1) + 1)]
    have hd1_pos : 0 < d 1 := by dsimp [d]; linarith [pow_pos hr_pos 2]
    have hshift : HasSum (fun k ↦ d (k + 2))
        (((1 / (12 * u) - 1 / (12 * (u + 1))) - (f j - f (j + 1))) - (d 0 + d 1)) := by
      simpa [Finset.sum_range_succ] using (hasSum_nat_add_iff' 2).mpr hd_hasSum
    have hpos := hshift.nonneg fun k ↦ hd_nn (k + 2)
    dsimp only [U]; rw [show ((j + 1 : ℕ) : ℝ) + 1 = u + 1 by dsimp [u]; push_cast; ring]
    change f j - 1 / (12 * u) < f (j + 1) - 1 / (12 * (u + 1)); linarith [hd_nn 0]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hL_gt := lt_of_le_of_lt (hL_anti.antitone.le_of_tendsto hL_tendsto (m + 1))
    (hL_anti (Nat.lt_succ_self m))
  have hU_lt := lt_of_lt_of_le (hU_mono (Nat.lt_succ_self m))
    (hU_mono.monotone.ge_of_tendsto hU_tendsto (m + 1))
  have hs_pos : 0 < Stirling.stirlingSeq (m + 1) := Stirling.stirlingSeq'_pos m
  have hbase_pos : 0 < Real.sqrt (2 * (m + 1 : ℕ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) :=
    by positivity
  have hsqrt_split : Real.sqrt (2 * Real.pi * (m + 1 : ℕ)) =
      Real.sqrt Real.pi * Real.sqrt (2 * (m + 1 : ℕ)) := by
    rw [show 2 * Real.pi * (m + 1 : ℕ) = Real.pi * (2 * (m + 1 : ℕ)) by ring,
      Real.sqrt_mul Real.pi_pos.le]
  constructor
  · have hexp_lt : Real.sqrt Real.pi * Real.exp (1 / (12 * ((m + 1 : ℕ) : ℝ) + 1)) <
        Stirling.stirlingSeq (m + 1) := by
      rw [← Real.log_lt_log_iff (by positivity) hs_pos,
        Real.log_mul (by positivity) (by positivity), Real.log_exp]
      dsimp [L, f] at hL_gt; push_cast at hL_gt ⊢; linarith
    rw [Stirling.stirlingSeq, lt_div_iff₀ hbase_pos] at hexp_lt; rw [hsqrt_split]; linarith
  · have hexp_gt : Stirling.stirlingSeq (m + 1) <
        Real.sqrt Real.pi * Real.exp (1 / (12 * ((m + 1 : ℕ) : ℝ))) := by
      rw [← Real.log_lt_log_iff hs_pos (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp]
      dsimp [U, f] at hU_lt; push_cast at hU_lt ⊢; linarith
    rw [Stirling.stirlingSeq, div_lt_iff₀ hbase_pos] at hexp_gt; rw [hsqrt_split]; linarith

/-- Two-sided Gaussian-type bounds for `coeffC j` (`j ≥ 1`):
`exp(-1 / (8j) - 1 / (4 * 144 * j^2)) / √(π j) ≤ c_j ≤ 1 / √(π j)`. -/
theorem coeffC_bounds {j : ℕ} (hj : 1 ≤ j) :
    Real.exp (-1 / (8 * (j : ℝ)) - 1 / (4 * 144 * (j : ℝ) ^ 2)) *
        (1 / Real.sqrt (Real.pi * j)) ≤ coeffC j ∧ coeffC j ≤ 1 / Real.sqrt (Real.pi * j) := by
  obtain ⟨h2_lo, h2_hi⟩ := stirling_approximation (by omega : 1 ≤ 2 * j)
  obtain ⟨hj_lo, hj_hi⟩ := stirling_approximation hj
  have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set A := Real.sqrt (2 * Real.pi * (2 * j : ℕ)) * (((2 * j : ℕ) : ℝ) / Real.exp 1) ^ (2 * j)
  set B := Real.sqrt (2 * Real.pi * j) * ((j : ℝ) / Real.exp 1) ^ j
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hratio : A / ((2 : ℝ) ^ (2 * j) * B ^ 2) = 1 / Real.sqrt (Real.pi * j) := by
    dsimp only [A, B]; push_cast
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm j 2,
      show 2 * Real.pi * (2 * (j : ℝ)) = (2 : ℝ) ^ 2 * (Real.pi * j) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hsq := (Real.sq_sqrt (by positivity : 0 ≤ Real.pi * (j : ℝ))).symm
    rw [show 2 * Real.pi * (j : ℝ) = 2 * (Real.sqrt (Real.pi * j)) ^ 2 by rw [← hsq]; ring,
      mul_div_assoc 2 (j : ℝ), mul_pow 2 ((j : ℝ) / Real.exp 1) (2 * j)]
    field_simp [(by positivity : Real.sqrt (Real.pi * j) ≠ 0),
      (by positivity : ((j : ℝ) / Real.exp 1) ^ (2 * j) ≠ 0),
      (by positivity : (2 : ℝ) ^ (2 * j) ≠ 0)]
  have hexp_div : ∀ u v : ℝ, A * Real.exp u / ((2 : ℝ) ^ (2 * j) * (B ^ 2 * Real.exp v)) =
      Real.exp (u - v) * (1 / Real.sqrt (Real.pi * j)) := fun u v ↦ by
    rw [← hratio, Real.exp_sub]; field_simp
  rw [coeffC_eq_factorial]
  have hden_pos : 0 < (2 : ℝ) ^ (2 * j) * (j.factorial : ℝ) ^ 2 := by positivity
  constructor
  · have hfac_sq_hi : (j.factorial : ℝ) ^ 2 < B ^ 2 * Real.exp (2 / (12 * (j : ℝ))) := by
      have hsq := pow_lt_pow_left₀ hj_hi (by positivity) two_ne_zero
      rw [mul_pow, ← Real.exp_nat_mul] at hsq; convert hsq using 2; ring
    refine le_trans ?_ (div_le_div₀ (by positivity) h2_lo.le hden_pos
      (mul_le_mul_of_nonneg_left hfac_sq_hi.le (by positivity)))
    rw [hexp_div]; refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    push_cast
    have hfrac : 1 / (24 * (j : ℝ)) - 1 / (4 * 144 * (j : ℝ) ^ 2) ≤
        1 / (12 * (2 * (j : ℝ)) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith [show 1 / (24 * (j : ℝ)) - 2 / (12 * (j : ℝ)) = -1 / (8 * (j : ℝ)) by
      field_simp [(by positivity : (j : ℝ) ≠ 0)]; ring]
  · have hfac_sq_lo : B ^ 2 * Real.exp (2 / (12 * (j : ℝ) + 1)) < (j.factorial : ℝ) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hj_lo (by positivity) two_ne_zero
      rw [mul_pow, ← Real.exp_nat_mul] at hsq; convert hsq using 2; ring
    refine (div_le_div₀ (by positivity) h2_hi.le (by positivity)
      (mul_le_mul_of_nonneg_left hfac_sq_lo.le (by positivity))).trans ?_
    rw [hexp_div]; refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr ?_)
    push_cast; rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]; linarith

private lemma sqrt_pi_mul_coeffC_bounds {m : ℕ} (hm : 1 ≤ m) :
    (1 - 1 / (4 * (m : ℝ))) * (1 / Real.sqrt m) ≤ Real.sqrt Real.pi * coeffC m ∧
      Real.sqrt Real.pi * coeffC m ≤ 1 / Real.sqrt m := by
  obtain ⟨hcb_lo, hcb_hi⟩ := coeffC_bounds hm
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
  constructor
  · have hexp_ge : 1 - 1 / (4 * (m : ℝ)) ≤
        Real.exp (-1 / (8 * (m : ℝ)) - 1 / (4 * 144 * (m : ℝ) ^ 2)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have hsq : 1 / (4 * 144 * (m : ℝ) ^ 2) ≤ 1 / (8 * (m : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith [show (-1 / (8 * (m : ℝ)) - 1 / (4 * 144 * (m : ℝ) ^ 2)) + 1 -
          (1 - 1 / (4 * (m : ℝ))) = 1 / (8 * (m : ℝ)) - 1 / (4 * 144 * (m : ℝ) ^ 2) by
        field_simp [(by positivity : (m : ℝ) ≠ 0)]; ring]
    exact (mul_le_mul_of_nonneg_right hexp_ge (by positivity)).trans
      ((by rw [Real.sqrt_mul Real.pi_pos.le]; field_simp [hsp] : _ =
        Real.sqrt Real.pi * (Real.exp (-1 / (8 * (m : ℝ)) - 1 / (4 * 144 * (m : ℝ) ^ 2)) *
          (1 / Real.sqrt (Real.pi * m)))).trans_le
        (mul_le_mul_of_nonneg_left hcb_lo (by positivity)))
  · exact (mul_le_mul_of_nonneg_left hcb_hi (by positivity)).trans_eq
      (by rw [Real.sqrt_mul Real.pi_pos.le]; field_simp [hsp])

private lemma sum_Icc_one_div_two_sqrt_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 k, (1 / (2 * Real.sqrt m)) ≤ Real.sqrt k - 1 / 2 := by
  induction k, hk using Nat.le_induction with
  | base => simp; norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : 1 / (2 * Real.sqrt (m + 1 : ℕ)) ≤ Real.sqrt (m + 1 : ℕ) - Real.sqrt m := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sqrt_succ_sub_mul_add m,
        Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ m) : (m : ℝ) ≤ (m + 1 : ℕ))]
    linarith

/-- Upper bound `μ(S_t) ≤ √t + 1/2` for every `t ∈ {1, …, M}` and `S : Set ℕ`. -/
theorem muMeasure_prefixSet_le {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ) :
    muMeasure M (prefixSet S t) ≤ Real.sqrt t + 1 / 2 := by
  rcases ht with ⟨ht1, htM⟩; rw [muMeasure_prefixSet_eq htM]
  have hs_pi : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hle_sum : (Real.sqrt Real.pi / 2) * ∑ j ∈ Finset.Icc 1 t, indDelta S j * coeffC (j - 1) ≤
      (Real.sqrt Real.pi / 2) * ∑ j ∈ Finset.Icc 1 t, coeffC (j - 1) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_left (coeffC_nonneg _) (indDelta_le_one S j)) (by positivity)
  rcases eq_or_lt_of_le ht1 with rfl | ht2
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, coeffC_zero, mul_one,
      Nat.cast_one, Real.sqrt_one] at hle_sum ⊢; linarith
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [sum_Icc_succ_shift (fun j ↦ coeffC (j - 1)) k] at hle_sum
    simp only [Nat.sub_self, coeffC_zero, Nat.add_sub_cancel] at hle_sum
    rw [mul_add, mul_one] at hle_sum
    have htail : (Real.sqrt Real.pi / 2) * ∑ m ∈ Finset.Icc 1 k, coeffC m ≤
        ∑ m ∈ Finset.Icc 1 k, (1 / (2 * Real.sqrt m)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m hm ↦ by
        have hhi := (sqrt_pi_mul_coeffC_bounds (Finset.mem_Icc.mp hm).1).2
        linarith [show (Real.sqrt Real.pi / 2) * coeffC m = (1 / 2) * (Real.sqrt Real.pi * coeffC m)
          by ring, show 1 / (2 * Real.sqrt m) = (1 / 2) * (1 / Real.sqrt m) by ring]
    linarith [sum_Icc_one_div_two_sqrt_le (by omega : 1 ≤ k),
      Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ k) : (k : ℝ) ≤ (k + 1 : ℕ))]

/-- Global upper bound `μ(S) ≤ √M + 1/2` for `M ≥ 1`. -/
theorem muMeasure_le_sqrt_add_half {M : ℕ} (hM : 1 ≤ M) (S : Set ℕ) :
    muMeasure M S ≤ Real.sqrt M + 1 / 2 := by
  rw [← muMeasure_prefixSet_eq_muMeasure le_rfl S]; exact muMeasure_prefixSet_le ⟨hM, le_rfl⟩ S

/-- Full-set asymptotic accuracy `|μ({1, …, M}) - √M| ≤ 2` for all `M ≥ 1`. -/
theorem abs_muMeasure_univ_sub_sqrt_le {M : ℕ} (hM : 1 ≤ M) :
    |muMeasure M (Set.Icc 1 M) - Real.sqrt M| ≤ 2 := by
  rw [abs_sub_le_iff]; refine ⟨by linarith [muMeasure_le_sqrt_add_half hM (Set.Icc 1 M)], ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM; rw [muMeasure_def]
  have hind : ∑ j ∈ Finset.Icc 1 (k + 1), indDelta (Set.Icc 1 (k + 1)) j * coeffC (j - 1) =
      1 + ∑ m ∈ Finset.Icc 1 k, coeffC m := by
    rw [show ∑ j ∈ Finset.Icc 1 (k + 1), indDelta (Set.Icc 1 (k + 1)) j * coeffC (j - 1) =
        ∑ j ∈ Finset.Icc 1 (k + 1), coeffC (j - 1) from
      Finset.sum_congr rfl fun j hj ↦ by rw [indDelta_of_mem (Finset.mem_Icc.mp hj), one_mul],
      sum_Icc_succ_shift (fun j ↦ coeffC (j - 1)) k]; simp
  rw [hind, mul_add, mul_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_add, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero,
      add_zero, Nat.cast_one, Real.sqrt_one]; linarith [show 0 < Real.sqrt Real.pi by positivity]
  · have hsum_lo : ∑ m ∈ Finset.Icc 1 k, (1 / (2 * Real.sqrt m) - 1 / (8 * (m : ℝ) * Real.sqrt m)) ≤
        (Real.sqrt Real.pi / 2) * ∑ m ∈ Finset.Icc 1 k, coeffC m := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hlo := (sqrt_pi_mul_coeffC_bounds hm1).1
      have heq : 1 / (2 * Real.sqrt m) - 1 / (8 * (m : ℝ) * Real.sqrt m) =
          (1 / 2) * ((1 - 1 / (4 * (m : ℝ))) * (1 / Real.sqrt m)) := by
        field_simp [hm_pos.ne']; ring
      linarith [show (Real.sqrt Real.pi / 2) * coeffC m = (1 / 2) * (Real.sqrt Real.pi * coeffC m)
        by ring]
    rw [Finset.sum_sub_distrib] at hsum_lo
    have hmain_lo : Real.sqrt (k + 1 : ℕ) - 1 ≤ ∑ m ∈ Finset.Icc 1 k, (1 / (2 * Real.sqrt m)) := by
      have htel : ∀ r : ℕ, Real.sqrt (r + 1 : ℕ) - 1 ≤
          ∑ m ∈ Finset.Icc 1 r, (1 / (2 * Real.sqrt m)) := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ihr =>
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · simp only [zero_add, Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
              Real.sqrt_one, mul_one, Nat.cast_ofNat]
            linarith [Real.sqrt_le_iff.mpr ⟨by norm_num, (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)⟩]
          · rw [Finset.sum_Icc_succ_top (by omega)]
            have hstep : Real.sqrt (r + 1 + 1 : ℕ) - Real.sqrt (r + 1 : ℕ) ≤
                1 / (2 * Real.sqrt (r + 1 : ℕ)) := by
              rw [le_div_iff₀ (by positivity)]; nlinarith [sqrt_succ_sub_mul_add (r + 1),
                Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ (r + 1)) :
                  ((r + 1 : ℕ) : ℝ) ≤ (r + 1 + 1 : ℕ))]
            linarith
      exact htel k
    have herr_hi : ∑ m ∈ Finset.Icc 1 k, (1 / (8 * (m : ℝ) * Real.sqrt m)) ≤ 1 / 2 := by
      have htel : ∀ r : ℕ, 1 ≤ r → ∑ m ∈ Finset.Icc 1 r, (1 / (8 * (m : ℝ) * Real.sqrt m)) ≤
          3 / 8 - 1 / (4 * Real.sqrt r) := fun r hr ↦ by
        induction r, hr using Nat.le_induction with
        | base => simp; norm_num
        | succ r hr ihr =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
          have hr1_pos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
          have hstep : 1 / (8 * ((r + 1 : ℕ) : ℝ) * Real.sqrt (r + 1 : ℕ)) ≤
              1 / (4 * Real.sqrt r) - 1 / (4 * Real.sqrt (r + 1 : ℕ)) := by
            rw [div_sub_div _ _ (by positivity) (by positivity),
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hdiff_ge : 1 ≤ 2 * Real.sqrt (r + 1 : ℕ) * (Real.sqrt (r + 1 : ℕ) - Real.sqrt r) :=
              by nlinarith [sqrt_succ_sub_mul_add r,
                Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ r) : (r : ℝ) ≤ (r + 1 : ℕ))]
            nlinarith [Real.mul_self_sqrt hr1_pos.le,
              mul_le_mul_of_nonneg_left hdiff_ge (Real.sqrt_pos.mpr hr_pos).le]
          linarith
      linarith [htel k hk, show 0 ≤ 1 / (4 * Real.sqrt k) by positivity]
    linarith [show 0 < Real.sqrt Real.pi / 2 by positivity]

/-- Consecutive-pair balance estimate for `muMeasure`: if `mA` and `mB` are block lifts of vertex
sets `A` and `B` on blocks `I_v = {h(v - 1) + 1, …, hv}` (`1 ≤ v ≤ n`) such that each consecutive
pair `{2k - 1, 2k}` (`2k ≤ n`) has swapped `A`/`B` membership, then
`|μ(mA) - μ(mB)| ≤ 2 * (√h + 1)`. -/
theorem abs_muMeasure_sub_of_pair_partition {h n : ℕ} (hh : 1 ≤ h) {A B mA mB : Set ℕ}
    (hmA : ∀ v ∈ Set.Icc 1 n, ∀ j ∈ Set.Icc (h * (v - 1) + 1) (h * v), j ∈ mA ↔ v ∈ A)
    (hmB : ∀ v ∈ Set.Icc 1 n, ∀ j ∈ Set.Icc (h * (v - 1) + 1) (h * v), j ∈ mB ↔ v ∈ B)
    (hpair : ∀ k, 1 ≤ k → 2 * k ≤ n →
      (2 * k - 1 ∈ A ↔ 2 * k ∈ B) ∧ (2 * k ∈ A ↔ 2 * k - 1 ∈ B)) :
    |muMeasure (h * n) mA - muMeasure (h * n) mB| ≤ 2 * (Real.sqrt h + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mul_zero, muMeasure_zero, sub_self, abs_zero]; positivity
  let w : ℕ → ℝ := fun v ↦
    (Real.sqrt Real.pi / 2) * ∑ r ∈ Finset.Icc 1 h, coeffC (h * (v - 1) + r - 1)
  have hw_nn : ∀ v, 0 ≤ w v := fun v ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ coeffC_nonneg _)
  have hw_anti : ∀ {u v}, 1 ≤ u → u ≤ v → w v ≤ w u := fun {_ _} _ huv ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ coeffC_antitone (by
      have := Nat.mul_le_mul_left h (Nat.sub_le_sub_right huv 1); omega)) (by positivity)
  have hw1_le : w 1 ≤ Real.sqrt h + 1 / 2 := by
    have hle_M : h ≤ h * n := Nat.le_mul_of_pos_right h hn
    have heq : muMeasure (h * n) (prefixSet Set.univ h) = w 1 := by
      rw [muMeasure_prefixSet_eq hle_M Set.univ]; dsimp only [w]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by simp)
    rw [← heq]; exact muMeasure_prefixSet_le ⟨hh, hle_M⟩ Set.univ
  have hblock_sum : ∀ (S mS : Set ℕ),
      (∀ v ∈ Set.Icc 1 n, ∀ j ∈ Set.Icc (h * (v - 1) + 1) (h * v), j ∈ mS ↔ v ∈ S) →
      ∀ m ≤ n, muMeasure (h * m) mS = ∑ v ∈ Finset.Icc 1 m, indDelta S v * w v := by
    intro S mS hmS m hm; rw [muMeasure_def]
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [sum_Icc_split (Nat.mul_le_mul_left h (Nat.le_succ m)), mul_add, ihm (by omega),
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]; congr 1
      have hbij : ∑ j ∈ Finset.Icc (h * m + 1) (h * (m + 1)), indDelta mS j * coeffC (j - 1) =
          ∑ r ∈ Finset.Icc 1 h, indDelta S (m + 1) * coeffC (h * m + r - 1) := by
        refine Finset.sum_bij (fun j _ ↦ j - h * m) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; have : h * (m + 1) = h * m + h := by ring
          omega
        · intro j₁ hj₁ j₂ hj₂ _; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro r hr; rw [Finset.mem_Icc] at hr
          exact ⟨h * m + r, Finset.mem_Icc.mpr ⟨by omega, by linarith⟩, by omega⟩
        · intro j hj; have hj' := Finset.mem_Icc.mp hj
          have hmem_iff := hmS (m + 1) ⟨by omega, hm⟩ j (by simpa using hj')
          have hind : indDelta mS j = indDelta S (m + 1) := by
            by_cases hv : m + 1 ∈ S <;> simp [hv, hmem_iff]
          rw [hind, show h * m + (j - h * m) = j by omega]
      rw [hbij, ← Finset.mul_sum]; dsimp only [w]; simp only [Nat.add_sub_cancel]; ring
  rw [hblock_sum A mA hmA n le_rfl, hblock_sum B mB hmB n le_rfl, ← Finset.sum_sub_distrib,
    show ∑ v ∈ Finset.Icc 1 n, (indDelta A v * w v - indDelta B v * w v) =
      ∑ v ∈ Finset.Icc 1 n, (indDelta A v - indDelta B v) * w v from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hpair_abs : ∀ q, 2 * q ≤ n →
      |∑ v ∈ Finset.Icc 1 (2 * q), (indDelta A v - indDelta B v) * w v| ≤ w 1 := fun q hq ↦ by
    have hstep_sum : |∑ v ∈ Finset.Icc 1 (2 * q), (indDelta A v - indDelta B v) * w v| ≤
        ∑ k ∈ Finset.Icc 1 q, (w (2 * k - 1) - w (2 * k)) := by
      induction q with
      | zero => simp
      | succ r ihr =>
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_Icc_succ_top (by omega),
          Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1),
          add_assoc]
        refine (abs_add_le _ _).trans (add_le_add (ihr (by omega)) ?_)
        obtain ⟨hp1, hp2⟩ := hpair (r + 1) (by omega) hq
        rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
          show 2 * (r + 1) = 2 * r + 2 by omega] at hp1 hp2 ⊢
        rw [show 2 * r + 1 + 1 = 2 * r + 2 by omega, abs_le]
        have hw_ord : w (2 * r + 2) ≤ w (2 * r + 1) := hw_anti (by omega) (by omega)
        by_cases h1 : 2 * r + 1 ∈ A <;> by_cases h2 : 2 * r + 2 ∈ A
        · simp only [indDelta_of_mem h1, indDelta_of_mem h2, indDelta_of_mem (hp1.mp h1),
            indDelta_of_mem (hp2.mp h2)]; constructor <;> linarith
        · simp only [indDelta_of_mem h1, indDelta_of_notMem h2, indDelta_of_mem (hp1.mp h1),
            indDelta_of_notMem (mt hp2.mpr h2)]; constructor <;> linarith
        · simp only [indDelta_of_notMem h1, indDelta_of_mem h2, indDelta_of_notMem (mt hp1.mpr h1),
            indDelta_of_mem (hp2.mp h2)]; constructor <;> linarith
        · simp only [indDelta_of_notMem h1, indDelta_of_notMem h2,
            indDelta_of_notMem (mt hp1.mpr h1), indDelta_of_notMem (mt hp2.mpr h2)]
          constructor <;> linarith
    refine hstep_sum.trans ?_
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp [hw_nn 1]
    · have htel : ∀ m, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, (w (2 * k - 1) - w (2 * k)) ≤
          w 1 - w (2 * m) := fun m hm ↦ by
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ihm =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          linarith [hw_anti (u := 2 * m) (v := 2 * (m + 1) - 1) (by omega) (by omega)]
      linarith [htel q hq_pos, hw_nn (2 * q)]
  have hsh_nn : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · linarith [hpair_abs q le_rfl]
  · rw [Finset.sum_Icc_succ_top (by omega)]
    have hlast : |(indDelta A (2 * q + 1) - indDelta B (2 * q + 1)) * w (2 * q + 1)| ≤ w 1 := by
      rw [abs_mul, abs_of_nonneg (hw_nn _)]
      have hd : |indDelta A (2 * q + 1) - indDelta B (2 * q + 1)| ≤ 1 := abs_le.mpr
        ⟨by linarith [indDelta_nonneg A (2 * q + 1), indDelta_le_one B (2 * q + 1)],
         by linarith [indDelta_le_one A (2 * q + 1), indDelta_nonneg B (2 * q + 1)]⟩
      exact (mul_le_of_le_one_left (hw_nn _) hd).trans (hw_anti (by omega) (by omega))
    linarith [(abs_add_le _ _).trans (add_le_add (hpair_abs q (by omega)) hlast)]

/-- Boas–Wrench Euler–Mascheroni asymptotic approximation for harmonic numbers (`n ≥ 1`):
`∑_{k=1}^n 1/k = ln n + γ + 1/(2n) - α_n` with `0 ≤ α_n ≤ 1/(8n^2)`. -/
theorem harmonic_approximation {n : ℕ} (hn : 1 ≤ n) :
    ∃ α_n : ℝ, 0 ≤ α_n ∧ α_n ≤ 1 / (8 * (n : ℝ) ^ 2) ∧ (∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ))) =
      Real.log n + Real.eulerMascheroniConstant + 1 / (2 * (n : ℝ)) - α_n := by
  let α : ℕ → ℝ := fun m ↦ Real.log (m + 1 : ℕ) + Real.eulerMascheroniConstant +
    1 / (2 * ((m + 1 : ℕ) : ℝ)) - (harmonic (m + 1) : ℝ)
  have hinv := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hα_tendsto : Tendsto α atTop (𝓝 0) := by
    have h1 := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m : ℕ ↦ 1 / (2 * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity)
        (fun _ ↦ one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)) hinv
    have h3 := h2.sub (h1.sub_const Real.eulerMascheroniConstant); rw [sub_self, sub_zero] at h3
    refine h3.congr' ?_; filter_upwards with m; simp only [α, Function.comp_apply]; ring
  have hstep : ∀ m : ℕ, 0 ≤ α m - α (m + 1) ∧
      α m - α (m + 1) ≤ 1 / (8 * ((m + 1 : ℕ) : ℝ) ^ 2) - 1 / (8 * ((m + 2 : ℕ) : ℝ) ^ 2) := by
    intro m; set a : ℝ := ((m + 1 : ℕ) : ℝ)
    have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast Nat.le_add_left 1 m
    have ha_pos : 0 < a := by linarith
    set x : ℝ := 1 / (2 * a + 1)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x < 1 := by dsimp [x]; rw [div_lt_one (by positivity)]; linarith
    have hdiv_eq : (a + 1) / a = (1 + x) / (1 - x) := by
      dsimp [x]; field_simp [ha_pos.ne', (by positivity : 2 * a + 1 ≠ 0)]; ring
    have hm2 : ((m + 2 : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
    have hharm : (harmonic (m + 2) : ℝ) = (harmonic (m + 1) : ℝ) + 1 / (a + 1) := by
      rw [show m + 2 = (m + 1) + 1 by omega, harmonic_succ]; dsimp [a]; push_cast; ring
    rw [show α m - α (m + 1) = (2 * a + 1) / (2 * a * (a + 1)) - Real.log ((a + 1) / a) by
      dsimp only [α]; rw [hm2, hharm, Real.log_div (by positivity) ha_pos.ne']
      field_simp [ha_pos.ne', (by positivity : a + 1 ≠ 0)]; ring]; constructor
    · have hub := Real.log_div_le_sum_range_add hx0 hx1 1; rw [← hdiv_eq] at hub
      simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at hub
      have h1x : 1 - x ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
        dsimp [x]; field_simp [(by positivity : 2 * a + 1 ≠ 0)]; ring
      linarith [show 2 * (x + x ^ 3 / (1 - x ^ 2)) = (2 * a + 1) / (2 * a * (a + 1)) by
        rw [h1x]; dsimp [x]
        field_simp [ha_pos.ne', (by positivity : a + 1 ≠ 0), (by positivity : 2 * a + 1 ≠ 0)]; ring]
    · have hlb := Real.sum_range_le_log_div hx0 hx1 1; rw [← hdiv_eq] at hlb
      simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at hlb
      rw [hm2]
      have hrem : (2 * a + 1) / (2 * a * (a + 1)) - 2 * x ≤
          1 / (8 * a ^ 2) - 1 / (8 * (a + 1) ^ 2) := by
        dsimp [x]
        rw [show (2 * a + 1) / (2 * a * (a + 1)) - 2 * (1 / (2 * a + 1)) =
            1 / (2 * a * (a + 1) * (2 * a + 1)) by
            field_simp [ha_pos.ne', (by positivity : 2 * a + 1 ≠ 0), (by positivity : a + 1 ≠ 0)]
            ring,
          show 1 / (8 * a ^ 2) - 1 / (8 * (a + 1) ^ 2) = (2 * a + 1) / (8 * a ^ 2 * (a + 1) ^ 2) by
            field_simp [ha_pos.ne', (by positivity : a + 1 ≠ 0)]; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
  have hα_anti : Antitone α := antitone_nat_of_succ_le fun m ↦ by linarith [(hstep m).1]
  let β : ℕ → ℝ := fun m ↦ 1 / (8 * ((m + 1 : ℕ) : ℝ) ^ 2) - α m
  have hβ_anti : Antitone β := antitone_nat_of_succ_le fun m ↦ by dsimp [β]; linarith [(hstep m).2]
  have hβ_tendsto : Tendsto β atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 / (8 * ((m + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity) (fun m ↦ one_div_le_one_div_of_le (by positivity) (by
        have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 m
        nlinarith)) hinv
    simpa [β] using h1.sub hα_tendsto
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨α m, hα_anti.le_of_tendsto hα_tendsto m, ?_, ?_⟩
  · have hβ0 : 0 ≤ β m := hβ_anti.le_of_tendsto hβ_tendsto m; dsimp [β] at hβ0; linarith
  · simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div, α]; ring

/-- Harmonic tail bound `∑_{j=t₀+1}^t 1/j ≤ ln(t / t₀) + 1 / (8 t₀^2)` for `1 ≤ t₀ ≤ t`. -/
theorem sum_Icc_inv_le_log_div_add {t₀ t : ℕ} (ht₀ : 1 ≤ t₀) (hle : t₀ ≤ t) :
    ∑ j ∈ Finset.Icc (t₀ + 1) t, (1 / (j : ℝ)) ≤
      Real.log ((t : ℝ) / (t₀ : ℝ)) + 1 / (8 * (t₀ : ℝ) ^ 2) := by
  obtain ⟨α_t, hα_t_nn, _, hHt⟩ := harmonic_approximation (ht₀.trans hle)
  obtain ⟨α_0, _, hα_0_le, hH0⟩ := harmonic_approximation ht₀
  have hsplit := sum_Icc_split hle (fun k : ℕ ↦ 1 / (k : ℝ))
  have ht0_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (ht₀.trans hle)
  rw [Real.log_div ht_pos.ne' ht0_pos.ne']
  linarith [one_div_le_one_div_of_le (by positivity : 0 < 2 * (t₀ : ℝ))
    (by exact_mod_cast Nat.mul_le_mul_left 2 hle : 2 * (t₀ : ℝ) ≤ 2 * (t : ℝ))]

/-! ### Uniform and asymptotic weighted indicator sum estimates -/

private lemma sum_Icc_inv_le_one_add_log (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log n := by
  simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log n

/-- Uniform finite-horizon error bound for `∑_{i=t₀+1}^M δ_i / (2i - 1)` against
`(π / 2) ∑_{i=1}^M (δ_i c_{i-1})^2`, with constant `8` independent of `S` and `M`. -/
theorem abs_sum_indDelta_div_sub_le {M t₀ : ℕ} (ht₀ : t₀ ∈ Set.Icc 1 M) (S : Set ℕ) :
    |(∑ i ∈ Finset.Icc (t₀ + 1) M, indDelta S i / (2 * (i : ℝ) - 1)) -
        (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 M, (indDelta S i * coeffC (i - 1)) ^ 2| ≤
      8 * (Real.log M + Real.log t₀ + 1) := by
  rcases ht₀ with ⟨ht0_ge1, ht0_leM⟩; have hM_ge1 : 1 ≤ M := ht0_ge1.trans ht0_leM
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM_ge1)
  have hlogt0_nn : 0 ≤ Real.log t₀ := Real.log_nonneg (by exact_mod_cast ht0_ge1)
  let term : ℕ → ℝ := fun i ↦ indDelta S i / (2 * (i : ℝ) - 1)
  set P : ℝ := (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 M, (indDelta S i * coeffC (i - 1)) ^ 2
  have hsplit := sum_Icc_split ht0_leM term
  have hhead : |∑ i ∈ Finset.Icc 1 t₀, term i| ≤ 2 + Real.log t₀ := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i hi ↦ div_nonneg (indDelta_nonneg S i)
      (by linarith [show (1 : ℝ) ≤ i by exact_mod_cast (Finset.mem_Icc.mp hi).1]))]
    have hle : ∑ i ∈ Finset.Icc 1 t₀, term i ≤ ∑ i ∈ Finset.Icc 1 t₀, (1 / (i : ℝ)) :=
      Finset.sum_le_sum fun i hi ↦ by
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
        exact (div_le_div_of_nonneg_right (indDelta_le_one S i) (by linarith)).trans
          (one_div_le_one_div_of_le (by linarith) (by linarith))
    linarith [sum_Icc_inv_le_one_add_log t₀]
  have hfull : |(∑ i ∈ Finset.Icc 1 M, term i) - P| ≤ 2 + Real.log M := by
    dsimp only [term, P]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM_ge1
    have hs1 : ∑ i ∈ Finset.Icc 1 (k + 1), indDelta S i / (2 * (i : ℝ) - 1) =
        indDelta S 1 + ∑ m ∈ Finset.Icc 1 k, indDelta S (m + 1) / (2 * (m : ℝ) + 1) := by
      rw [sum_Icc_succ_shift (fun i ↦ indDelta S i / (2 * (i : ℝ) - 1)) k]
      exact congrArg₂ (· + ·) (by norm_num) (Finset.sum_congr rfl fun _ _ ↦ by
        congr 1; push_cast; ring)
    have hs2 : ∑ i ∈ Finset.Icc 1 (k + 1), (indDelta S i * coeffC (i - 1)) ^ 2 =
        indDelta S 1 + ∑ m ∈ Finset.Icc 1 k, indDelta S (m + 1) * coeffC m ^ 2 := by
      rw [show ∑ i ∈ Finset.Icc 1 (k + 1), (indDelta S i * coeffC (i - 1)) ^ 2 =
          ∑ i ∈ Finset.Icc 1 (k + 1), indDelta S i * coeffC (i - 1) ^ 2 from
        Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, indDelta_sq],
        sum_Icc_succ_shift (fun i ↦ indDelta S i * coeffC (i - 1) ^ 2) k]; simp
    rw [hs1, hs2, mul_add, Finset.mul_sum, show
      (indDelta S 1 + ∑ m ∈ Finset.Icc 1 k, indDelta S (m + 1) / (2 * (m : ℝ) + 1)) -
        (Real.pi / 2 * indDelta S 1 +
          ∑ m ∈ Finset.Icc 1 k, Real.pi / 2 * (indDelta S (m + 1) * coeffC m ^ 2)) =
      (1 - Real.pi / 2) * indDelta S 1 + ∑ m ∈ Finset.Icc 1 k, indDelta S (m + 1) *
        (1 / (2 * (m : ℝ) + 1) - Real.pi / 2 * coeffC m ^ 2) by
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)]
    have h1_abs : |(1 - Real.pi / 2) * indDelta S 1| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (indDelta_nonneg S 1)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (indDelta_le_one S 1)).trans
        (abs_le.mpr ⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_gt_three]⟩)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero, zero_add,
        Nat.cast_one, Real.log_one]; linarith
    · refine (abs_add_le _ _).trans ?_
      have hterm : ∀ m ∈ Finset.Icc 1 k,
          |indDelta S (m + 1) * (1 / (2 * (m : ℝ) + 1) - Real.pi / 2 * coeffC m ^ 2)| ≤
            1 / (m : ℝ) := fun m hm ↦ by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (coeffC_nonneg m))
          (sqrt_pi_mul_coeffC_bounds hm1).2 2
        rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, one_div_pow, Real.sq_sqrt hm_pos.le] at hsq
        have hpi_c_hi : Real.pi / 2 * coeffC m ^ 2 ≤ 1 / (2 * (m : ℝ)) := by
          linarith [show 1 / (2 * (m : ℝ)) = (1 / 2) * (1 / (m : ℝ)) by ring]
        rw [abs_mul, abs_of_nonneg (indDelta_nonneg S (m + 1))]
        refine (mul_le_of_le_one_left (abs_nonneg _) (indDelta_le_one S (m + 1))).trans
          (abs_le.mpr ⟨?_, ?_⟩) <;> linarith [show 0 ≤ 1 / (2 * (m : ℝ) + 1) by positivity,
          one_div_le_one_div_of_le hm_pos (by linarith : (m : ℝ) ≤ 2 * m + 1),
          show 0 ≤ Real.pi / 2 * coeffC m ^ 2 by positivity,
          one_div_le_one_div_of_le hm_pos (by linarith : (m : ℝ) ≤ 2 * m)]
      linarith [(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm),
        sum_Icc_inv_le_one_add_log k, Real.log_le_log (by exact_mod_cast hk : (0 : ℝ) < k)
          (by exact_mod_cast (Nat.le_succ k) : (k : ℝ) ≤ (k + 1 : ℕ))]
  change |(∑ i ∈ Finset.Icc (t₀ + 1) M, term i) - P| ≤ _
  rw [show (∑ i ∈ Finset.Icc (t₀ + 1) M, term i) - P =
    ((∑ i ∈ Finset.Icc 1 M, term i) - P) - ∑ i ∈ Finset.Icc 1 t₀, term i by linarith [hsplit]]
  linarith [abs_sub ((∑ i ∈ Finset.Icc 1 M, term i) - P) (∑ i ∈ Finset.Icc 1 t₀, term i)]

/-- Bilinear uniform finite-horizon error bound for `∑_{i=t₀+1}^M δ_i^A * (2 √(i - 1) μ(B_{i-1}) /
(2i - 1))` against `(π / 2) ∑_{i=1}^M δ_i^A c_{i-1} ∑_{j=1}^{i-1} δ_j^B c_{j-1}` (constant `8`). -/
theorem abs_sum_indDelta_sqrt_muMeasure_sub_le_pair {M t₀ : ℕ} (ht₀ : t₀ ∈ Set.Icc 1 M)
    (A B : Set ℕ) :
    |(∑ i ∈ Finset.Icc (t₀ + 1) M, indDelta A i * (2 * Real.sqrt ((i - 1 : ℕ) : ℝ) *
        muMeasure M (prefixSet B (i - 1)) / (2 * (i : ℝ) - 1))) -
      (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 M, indDelta A i * coeffC (i - 1) *
        ∑ j ∈ Finset.Icc 1 (i - 1), indDelta B j * coeffC (j - 1)| ≤
      8 * (Real.log M + (t₀ : ℝ) + 1) := by
  rcases ht₀ with ⟨ht0_ge1, ht0_leM⟩; have hM_ge1 : 1 ≤ M := ht0_ge1.trans ht0_leM
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM_ge1)
  let term : ℕ → ℝ := fun i ↦ indDelta A i * (2 * Real.sqrt ((i - 1 : ℕ) : ℝ) *
    muMeasure M (prefixSet B (i - 1)) / (2 * (i : ℝ) - 1))
  set P : ℝ := (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 M, indDelta A i * coeffC (i - 1) *
    ∑ j ∈ Finset.Icc 1 (i - 1), indDelta B j * coeffC (j - 1)
  have hsplit := sum_Icc_split ht0_leM term
  have hhead : |∑ i ∈ Finset.Icc 1 t₀, term i| ≤ 2 * (t₀ : ℝ) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (indDelta_nonneg A i)
      (div_nonneg (mul_nonneg (by positivity) (muMeasure_nonneg _ _))
        (by linarith [show (1 : ℝ) ≤ i by exact_mod_cast (Finset.mem_Icc.mp hi).1])))]
    have hle : ∑ i ∈ Finset.Icc 1 t₀, term i ≤ ∑ _i ∈ Finset.Icc 1 t₀, (2 : ℝ) :=
      Finset.sum_le_sum fun i hi ↦ by
        dsimp [term]; have hi_mem := Finset.mem_Icc.mp hi
        rcases eq_or_lt_of_le hi_mem.1 with rfl | hi2
        · simp
        · have hmu := muMeasure_prefixSet_le (M := M) (t := i - 1) ⟨by omega, by omega⟩ B
          have hs_sq := Real.mul_self_sqrt (Nat.cast_nonneg (i - 1))
          have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hs_ge1 : 1 ≤ Real.sqrt ((i - 1 : ℕ) : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ i - 1))
          have hi_real : (2 : ℝ) ≤ i := by exact_mod_cast hi2
          refine (mul_le_of_le_one_left
            (div_nonneg (mul_nonneg (by positivity) (muMeasure_nonneg _ _)) (by linarith))
            (indDelta_le_one A i)).trans ((div_le_iff₀ (by linarith)).mpr ?_)
          nlinarith [mul_le_mul_of_nonneg_left hmu (by positivity :
            0 ≤ 2 * Real.sqrt ((i - 1 : ℕ) : ℝ))]
    exact hle.trans_eq (by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel_right, mul_comm])
  have hfull : |(∑ i ∈ Finset.Icc 1 M, term i) - P| ≤ 2 * (1 + Real.log M) := by
    dsimp only [P]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM_ge1
    have hs1 : ∑ i ∈ Finset.Icc 1 (k + 1), term i = ∑ m ∈ Finset.Icc 1 k, term (m + 1) := by
      rw [sum_Icc_succ_shift term k, show term 1 = 0 by simp [term], zero_add]
    have hs2 : (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 (k + 1), indDelta A i * coeffC (i - 1) *
          ∑ j ∈ Finset.Icc 1 (i - 1), indDelta B j * coeffC (j - 1) =
        ∑ m ∈ Finset.Icc 1 k, indDelta A (m + 1) *
          (Real.sqrt Real.pi * coeffC m * muMeasure (k + 1) (prefixSet B m)) := by
      rw [Finset.mul_sum]
      let g : ℕ → ℝ := fun i ↦ (Real.pi / 2) * (indDelta A i * coeffC (i - 1) *
        ∑ j ∈ Finset.Icc 1 (i - 1), indDelta B j * coeffC (j - 1))
      change ∑ i ∈ Finset.Icc 1 (k + 1), g i = _
      rw [sum_Icc_succ_shift g k, show g 1 = 0 by simp [g], zero_add]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [muMeasure_prefixSet_eq (by linarith [(Finset.mem_Icc.mp hm).2]) B]
      simp only [g, Nat.add_sub_cancel]
      rw [← show Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = Real.pi / 2 by
        rw [show Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = (Real.sqrt Real.pi) ^ 2 / 2 by ring,
          Real.sq_sqrt Real.pi_pos.le]]; ring
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ m ∈ Finset.Icc 1 k, |term (m + 1) - indDelta A (m + 1) *
          (Real.sqrt Real.pi * coeffC m * muMeasure (k + 1) (prefixSet B m))| ≤
            2 / (m : ℝ) := fun m hm ↦ by
        rcases Finset.mem_Icc.mp hm with ⟨hm1, _⟩
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
        rw [show term (m + 1) - indDelta A (m + 1) *
              (Real.sqrt Real.pi * coeffC m * muMeasure (k + 1) (prefixSet B m)) =
            indDelta A (m + 1) * muMeasure (k + 1) (prefixSet B m) *
              (2 * Real.sqrt m / (2 * (m : ℝ) + 1) - Real.sqrt Real.pi * coeffC m) by
          simp only [term, Nat.add_sub_cancel]; push_cast; ring,
          abs_mul, abs_mul, abs_of_nonneg (indDelta_nonneg A (m + 1)),
          abs_of_nonneg (muMeasure_nonneg _ _)]
        obtain ⟨hsc_lo, hsc_hi⟩ := sqrt_pi_mul_coeffC_bounds hm1
        have hrat_hi : 2 * Real.sqrt m / (2 * (m : ℝ) + 1) ≤ 1 / Real.sqrt m := by
          rw [div_le_div_iff₀ (by positivity) hsm_pos, mul_assoc,
            Real.mul_self_sqrt hm_pos.le]; linarith
        have hrat_lo : (1 - 1 / (2 * (m : ℝ))) * (1 / Real.sqrt m) ≤
            2 * Real.sqrt m / (2 * (m : ℝ) + 1) := by
          have h1 : 1 - 1 / (2 * (m : ℝ)) ≤ 2 * (m : ℝ) / (2 * (m : ℝ) + 1) := by
            linarith [show 1 - 2 * (m : ℝ) / (2 * (m : ℝ) + 1) = 1 / (2 * (m : ℝ) + 1) by
              field_simp [(by positivity : 2 * (m : ℝ) + 1 ≠ 0)]; ring,
              one_div_le_one_div_of_le (by positivity : 0 < 2 * (m : ℝ))
                (by linarith : 2 * (m : ℝ) ≤ 2 * (m : ℝ) + 1)]
          refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
          rw [div_mul_div_comm, mul_one, div_eq_div_iff (by positivity) (by positivity)]
          nlinarith [Real.mul_self_sqrt hm_pos.le]
        have hker_abs : |2 * Real.sqrt m / (2 * (m : ℝ) + 1) - Real.sqrt Real.pi * coeffC m| ≤
            1 / (2 * (m : ℝ) * Real.sqrt m) := by
          rw [sub_mul, one_mul, one_div_mul_one_div] at hsc_lo hrat_lo
          have hq_le := one_div_le_one_div_of_le (by positivity : 0 < 2 * (m : ℝ) * Real.sqrt m)
            (by nlinarith : 2 * (m : ℝ) * Real.sqrt m ≤ 4 * (m : ℝ) * Real.sqrt m)
          rw [abs_le]; constructor <;> linarith
        have hmu_le : muMeasure (k + 1) (prefixSet B m) ≤ 2 * Real.sqrt m := by
          have : 1 ≤ Real.sqrt m := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm1)
          linarith [muMeasure_prefixSet_le (M := k + 1) (t := m) ⟨hm1, by omega⟩ B]
        exact (mul_le_mul (mul_le_mul (indDelta_le_one A (m + 1)) hmu_le (muMeasure_nonneg _ _)
          zero_le_one) hker_abs (abs_nonneg _) (by positivity)).trans
          ((by field_simp [hm_pos.ne', hsm_pos.ne'] : _ = 1 / (m : ℝ)).trans_le
            (div_le_div_of_nonneg_right (by norm_num) hm_pos.le))
      have h2sum : ∑ m ∈ Finset.Icc 1 k, (2 / (m : ℝ)) = 2 * ∑ m ∈ Finset.Icc 1 k, (1 / (m : ℝ)) :=
        by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [Finset.sum_le_sum hterm, sum_Icc_inv_le_one_add_log k,
        Real.log_le_log (by exact_mod_cast hk : (0 : ℝ) < k)
          (by exact_mod_cast (Nat.le_succ k) : (k : ℝ) ≤ (k + 1 : ℕ))]
  change |(∑ i ∈ Finset.Icc (t₀ + 1) M, term i) - P| ≤ _
  rw [show (∑ i ∈ Finset.Icc (t₀ + 1) M, term i) - P =
    ((∑ i ∈ Finset.Icc 1 M, term i) - P) - ∑ i ∈ Finset.Icc 1 t₀, term i by linarith [hsplit]]
  linarith [abs_sub ((∑ i ∈ Finset.Icc 1 M, term i) - P) (∑ i ∈ Finset.Icc 1 t₀, term i)]

/-- Single-subset specialization of `abs_sum_indDelta_sqrt_muMeasure_sub_le_pair`. -/
theorem abs_sum_indDelta_sqrt_muMeasure_sub_le {M t₀ : ℕ} (ht₀ : t₀ ∈ Set.Icc 1 M) (S : Set ℕ) :
    |(∑ i ∈ Finset.Icc (t₀ + 1) M, indDelta S i * (2 * Real.sqrt ((i - 1 : ℕ) : ℝ) *
        muMeasure M (prefixSet S (i - 1)) / (2 * (i : ℝ) - 1))) -
      (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 M, indDelta S i * coeffC (i - 1) *
        ∑ j ∈ Finset.Icc 1 (i - 1), indDelta S j * coeffC (j - 1)| ≤
      8 * (Real.log M + (t₀ : ℝ) + 1) := abs_sum_indDelta_sqrt_muMeasure_sub_le_pair ht₀ S S

/-- Linear drift upper bound `∑_{i=t₀+1}^M δ_i * C(i - 1) / (2i - 1) ≤ (C / 2) * (M - t₀)`. -/
theorem sum_indDelta_mul_sub_one_div_le {M t₀ : ℕ} (ht₀ : t₀ ∈ Set.Icc 1 M) (S : Set ℕ)
    {C : ℝ} (hC : 0 < C) :
    ∑ i ∈ Finset.Icc (t₀ + 1) M, indDelta S i * (C * ((i : ℝ) - 1) / (2 * (i : ℝ) - 1)) ≤
      (C / 2) * ((M : ℝ) - (t₀ : ℝ)) := by
  rcases ht₀ with ⟨ht0_ge1, ht0_leM⟩
  refine (Finset.sum_le_sum fun i hi ↦ (?_ : _ ≤ C / 2)).trans_eq ?_
  · have hi_ge : t₀ + 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi_real : (2 : ℝ) ≤ i := by exact_mod_cast (by omega : 2 ≤ i)
    exact (mul_le_of_le_one_left (div_nonneg (mul_nonneg hC.le (by linarith)) (by linarith))
      (indDelta_le_one S i)).trans ((div_le_div_iff₀ (by linarith) two_pos).mpr (by nlinarith))
  · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show M + 1 - (t₀ + 1) = M - t₀ by omega,
      Nat.cast_sub ht0_leM, mul_comm]

/-- `O(ln(hn) + ln(t₀(n)))` asymptotic form of `abs_sum_indDelta_div_sub_le` as `n → ∞`. -/
theorem sum_indDelta_div_sub_isBigO {h : ℕ} (hh : 1 ≤ h) {t₀ : ℕ → ℕ}
    (ht₀_top : Tendsto t₀ atTop atTop) (ht₀_mem : ∀ᶠ n in atTop, t₀ n ∈ Set.Icc 1 (h * n))
    (S : ℕ → Set ℕ) :
    (fun n : ℕ ↦ (∑ i ∈ Finset.Icc (t₀ n + 1) (h * n), indDelta (S n) i / (2 * (i : ℝ) - 1)) -
      (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 (h * n), (indDelta (S n) i * coeffC (i - 1)) ^ 2) =O[atTop]
      fun n : ℕ ↦ Real.log ((h * n : ℕ) : ℝ) + Real.log (t₀ n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 24 ?_
  filter_upwards [ht₀_mem, ht₀_top.eventually_ge_atTop 3, eventually_ge_atTop 1] with n hmem ht3 hn1
  have hlogM_nn : 0 ≤ Real.log ((h * n : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_le_mul hh hn1)
  have hlogt0_ge1 : 1 ≤ Real.log (t₀ n : ℝ) := le_of_lt
    ((Real.lt_log_iff_exp_lt (by positivity)).mpr
      (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast ht3)))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  linarith [abs_sum_indDelta_div_sub_le hmem (S n)]

/-- Bilinear `O(ln(hn) + t₀(n))` asymptotic form for weighted `μ`-prefix sums as `n → ∞`. -/
theorem sum_indDelta_sqrt_muMeasure_sub_isBigO_pair {h : ℕ} (hh : 1 ≤ h) {t₀ : ℕ → ℕ}
    (ht₀_top : Tendsto t₀ atTop atTop) (ht₀_mem : ∀ᶠ n in atTop, t₀ n ∈ Set.Icc 1 (h * n))
    (A B : ℕ → Set ℕ) :
    (fun n : ℕ ↦ (∑ i ∈ Finset.Icc (t₀ n + 1) (h * n), indDelta (A n) i *
        (2 * Real.sqrt ((i - 1 : ℕ) : ℝ) * muMeasure (h * n) (prefixSet (B n) (i - 1)) /
          (2 * (i : ℝ) - 1))) -
      (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 (h * n), indDelta (A n) i * coeffC (i - 1) *
        ∑ j ∈ Finset.Icc 1 (i - 1), indDelta (B n) j * coeffC (j - 1)) =O[atTop]
      fun n : ℕ ↦ Real.log ((h * n : ℕ) : ℝ) + (t₀ n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 16 ?_
  filter_upwards [ht₀_mem, ht₀_top.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hmem ht1 hn1
  have hlogM_nn : 0 ≤ Real.log ((h * n : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_le_mul hh hn1)
  have ht_ge1 : (1 : ℝ) ≤ t₀ n := by exact_mod_cast ht1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  linarith [abs_sum_indDelta_sqrt_muMeasure_sub_le_pair hmem (A n) (B n)]

/-- Single-subset `O(ln(hn) + t₀(n))` asymptotic form for weighted `μ`-prefix sums as `n → ∞`. -/
theorem sum_indDelta_sqrt_muMeasure_sub_isBigO {h : ℕ} (hh : 1 ≤ h) {t₀ : ℕ → ℕ}
    (ht₀_top : Tendsto t₀ atTop atTop) (ht₀_mem : ∀ᶠ n in atTop, t₀ n ∈ Set.Icc 1 (h * n))
    (S : ℕ → Set ℕ) :
    (fun n : ℕ ↦ (∑ i ∈ Finset.Icc (t₀ n + 1) (h * n), indDelta (S n) i *
        (2 * Real.sqrt ((i - 1 : ℕ) : ℝ) * muMeasure (h * n) (prefixSet (S n) (i - 1)) /
          (2 * (i : ℝ) - 1))) -
      (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 (h * n), indDelta (S n) i * coeffC (i - 1) *
        ∑ j ∈ Finset.Icc 1 (i - 1), indDelta (S n) j * coeffC (j - 1)) =O[atTop]
      fun n : ℕ ↦ Real.log ((h * n : ℕ) : ℝ) + (t₀ n : ℝ) :=
  sum_indDelta_sqrt_muMeasure_sub_isBigO_pair hh ht₀_top ht₀_mem S S

end Papers.arxiv_2501_06771
