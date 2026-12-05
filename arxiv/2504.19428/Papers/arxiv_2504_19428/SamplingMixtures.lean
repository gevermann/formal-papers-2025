/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Papers.arxiv_2504_19428.SamplingKernel
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

/-!
# Sampling Kernel Mixture Identities for the Single-Founder Feller Diffusion

This module establishes the three analytic mixture evaluations of the finite-sample ancestor
sampling kernel `samplingAncestorProb` under standard Lean axioms:

1. **Shifted Poisson mixture (Kummer `₁F₁`)**: `hasSum_samplingAncestorProb_shiftedPoisson` and
   `tsum_samplingAncestorProb_shiftedPoisson`, evaluating the shifted-Poisson mixture in terms of
   `Real.kummerM`.
2. **Geometric mixture (Gauss `₂F₁` and `n = 2` closed form)**:
   `summable_samplingAncestorProb_geom`, `hasSum_samplingAncestorProb_geom_one` (and `tsum` and
   unshifted forms) expressing the `k = 1` MRCA mixture via `ordinaryHypergeometric`, the `n = 2`
   logarithmic closed form `hasSum_samplingAncestorProb_geom_two` and ratio specialization
   `samplingAncestorProb_geom_two_ratio`, the left-hand boundary limit
   `tendsto_mrcaTwo_nhdsLT_one`, and the `r = 1` boundary evaluation
   `tsum_samplingAncestorProb_geom_two_one`.
3. **Modified Bessel mixture**: `hasSum_samplingAncestorProb_bessel` and
   `tsum_samplingAncestorProb_bessel`, evaluating the Bessel-weighted mixture in terms of
   `Real.besselI`.

## Main declarations

* `Papers.«arxiv-2504.19428».hasSum_samplingAncestorProb_shiftedPoisson`,
  `Papers.«arxiv-2504.19428».tsum_samplingAncestorProb_shiftedPoisson`.
* `Papers.«arxiv-2504.19428».summable_samplingAncestorProb_geom`,
  `Papers.«arxiv-2504.19428».hasSum_samplingAncestorProb_geom_one`,
  `Papers.«arxiv-2504.19428».tsum_samplingAncestorProb_geom_one`,
  `Papers.«arxiv-2504.19428».hasSum_samplingAncestorProb_geom_one_ite`,
  `Papers.«arxiv-2504.19428».tsum_samplingAncestorProb_geom_one_ite`,
  `Papers.«arxiv-2504.19428».hasSum_samplingAncestorProb_geom_two`,
  `Papers.«arxiv-2504.19428».tsum_samplingAncestorProb_geom_two`,
  `Papers.«arxiv-2504.19428».samplingAncestorProb_geom_two_ratio`,
  `Papers.«arxiv-2504.19428».tendsto_mrcaTwo_nhdsLT_one`,
  `Papers.«arxiv-2504.19428».tsum_samplingAncestorProb_geom_two_one`.
* `Papers.«arxiv-2504.19428».hasSum_samplingAncestorProb_bessel`,
  `Papers.«arxiv-2504.19428».tsum_samplingAncestorProb_bessel`.

## Source correspondence

* `paper_SingleFounder_v56_arxiv.tex` (arXiv:2504.19428):
  - `\label{theorem:AnSample}` (core series identity):
    `hasSum_samplingAncestorProb_shiftedPoisson`, `tsum_samplingAncestorProb_shiftedPoisson`.
  - `\label{sampledAncestors}`, `\label{MRCAnEquals2}` (core series identities):
    `summable_samplingAncestorProb_geom`, `hasSum_samplingAncestorProb_geom_one`,
    `tsum_samplingAncestorProb_geom_one`, `hasSum_samplingAncestorProb_geom_one_ite`,
    `tsum_samplingAncestorProb_geom_one_ite`, `hasSum_samplingAncestorProb_geom_two`,
    `tsum_samplingAncestorProb_geom_two`, `samplingAncestorProb_geom_two_ratio`,
    `tendsto_mrcaTwo_nhdsLT_one`, `tsum_samplingAncestorProb_geom_two_one`.
  - `\label{sampleGivenX0X}` (core Bessel series identity):
    `hasSum_samplingAncestorProb_bessel`, `tsum_samplingAncestorProb_bessel`.

-/

public section

noncomputable section

open Filter Finset Polynomial Topology
open scoped Nat

namespace Papers.arxiv_2504_19428

/-! ### Private factorial, Pochhammer, and Kummer helpers -/

private lemma ascPochhammer_real_natCast (l n : ℕ) :
    (ascPochhammer ℝ n).eval (l : ℝ) = (l.ascFactorial n : ℝ) := by
  exact ascPochhammer_nat_eq_natCast_ascFactorial ℝ l n

private lemma ascPochhammer_real_pos {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval (l : ℝ) :=
  ascPochhammer_pos n (l : ℝ) (by exact_mod_cast hl)

private lemma ascPochhammer_real_ne_zero {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    (ascPochhammer ℝ n).eval (l : ℝ) ≠ 0 :=
  (ascPochhammer_real_pos hl n).ne'

private lemma factorial_mul_ascPochhammer_real {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    ((l - 1)! : ℝ) * (ascPochhammer ℝ n).eval (l : ℝ) = ((l + n - 1)! : ℝ) := by
  rw [ascPochhammer_real_natCast]
  exact_mod_cast Nat.factorial_mul_ascFactorial' l n hl

private lemma factorial_mul_ascPochhammer_real_succ (l n : ℕ) :
    (l ! : ℝ) * (ascPochhammer ℝ n).eval ((l + 1 : ℕ) : ℝ) = ((l + n)! : ℝ) := by
  rw [ascPochhammer_real_natCast]
  exact_mod_cast Nat.factorial_mul_ascFactorial l n

private lemma choose_mul_factorial_real {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn

private lemma factorial_mul_descFactorial_real {n k : ℕ} (hkn : k ≤ n) :
    ((n - k)! : ℝ) * (n.descFactorial k : ℝ) = (n ! : ℝ) := by
  exact_mod_cast Nat.factorial_mul_descFactorial hkn

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma hasSum_real_kummerM (a : ℝ) {b : ℝ} (hb : ∀ j : ℕ, b + j ≠ 0) (x : ℝ) :
    HasSum (fun j : ℕ ↦ (ascPochhammer ℝ j).eval a /
      ((ascPochhammer ℝ j).eval b * (j ! : ℝ)) * x ^ j) (Real.kummerM a b x) := by
  have hbC : ∀ j : ℕ, (b : ℂ) + j ≠ 0 := fun j ↦ by exact_mod_cast hb j
  have hC := Complex.reCLM.hasSum (Complex.hasSum_kummerM (a : ℂ) hbC (x : ℂ))
  rw [Complex.reCLM_apply, ← Real.kummerM_def] at hC
  refine hC.congr_fun fun j ↦ ?_
  rw [Complex.reCLM_apply, ← ofReal_ascPochhammer_eval, ← ofReal_ascPochhammer_eval]
  norm_cast

/-! ### Shifted Poisson mixture and Kummer `₁F₁` evaluation -/

/-- Shifted Poisson mixture of `samplingAncestorProb`: for `1 ≤ k ≤ n` and any `y : ℝ`, mixing
the sampling kernel against the shifted Poisson weights `y ^ (l - 1) / (l - 1)! * exp (-y)`
(`l ≥ 1`) yields the Kummer confluent hypergeometric expression in terms of `Real.kummerM`. -/
theorem hasSum_samplingAncestorProb_shiftedPoisson {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (y : ℝ) :
    HasSum
      (fun l : ℕ ↦ samplingAncestorProb n l k *
        (if 1 ≤ l then y ^ (l - 1) / ((l - 1)! : ℝ) * Real.exp (-y) else 0))
      ((n.descFactorial k : ℝ) / ((ascPochhammer ℝ k).eval (n : ℝ) * ((k - 1)! : ℝ)) *
        y ^ (k - 1) * Real.exp (-y) * Real.kummerM (k + 1 : ℝ) (k + n : ℝ) y) := by
  have hn : 1 ≤ n := le_trans hk1 hkn
  have hzero : ∀ l ∈ range k,
      samplingAncestorProb n l k *
        (if 1 ≤ l then y ^ (l - 1) / ((l - 1)! : ℝ) * Real.exp (-y) else 0) = 0 := by
    intro l hl
    rw [samplingAncestorProb_eq_zero_of_not_mem (by rw [mem_range] at hl; omega), zero_mul]
  rw [← hasSum_nat_add_iff' k, sum_eq_zero hzero, sub_zero]
  have hb : ∀ j : ℕ, ((k : ℝ) + n) + j ≠ 0 := fun j ↦ by positivity
  have hM := (hasSum_real_kummerM (k + 1 : ℝ) hb y).mul_left
    ((n.descFactorial k : ℝ) / ((ascPochhammer ℝ k).eval (n : ℝ) * ((k - 1)! : ℝ)) *
      y ^ (k - 1) * Real.exp (-y))
  refine hM.congr_fun fun j ↦ ?_
  have h1 : 1 ≤ j + k := by omega
  have hkl : k ≤ j + k := by omega
  rw [samplingAncestorProb_of_mem hk1 hkl hkn, ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
  have hpoch_jk : ((j + k - 1)! : ℝ) * (ascPochhammer ℝ n).eval ((j + k : ℕ) : ℝ) =
      ((j + k + n - 1)! : ℝ) := factorial_mul_ascPochhammer_real h1 n
  have hpoch_n : ((n - 1)! : ℝ) * (ascPochhammer ℝ k).eval (n : ℝ) = ((n + k - 1)! : ℝ) :=
    factorial_mul_ascPochhammer_real hn k
  have hpoch_k1 : (k ! : ℝ) * (ascPochhammer ℝ j).eval ((k : ℝ) + 1) = ((k + j)! : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using factorial_mul_ascPochhammer_real_succ k j
  have hpoch_kn : ((k + n - 1)! : ℝ) * (ascPochhammer ℝ j).eval ((k : ℝ) + n) =
      ((k + n + j - 1)! : ℝ) := by
    simpa [Nat.cast_add] using factorial_mul_ascPochhammer_real (show 1 ≤ k + n by omega) j
  have hch_jk : ((j + k).choose k : ℝ) * (k ! : ℝ) * (j ! : ℝ) = ((j + k)! : ℝ) := by
    simpa only [Nat.add_sub_cancel] using choose_mul_factorial_real hkl
  have hch_nk : ((n - 1).choose (k - 1) : ℝ) * ((k - 1)! : ℝ) * ((n - k)! : ℝ) =
      ((n - 1)! : ℝ) := by
    have hsub : (n - 1) - (k - 1) = n - k := by omega
    simpa only [hsub] using choose_mul_factorial_real (show k - 1 ≤ n - 1 by omega)
  have hdesc : ((n - k)! : ℝ) * (n.descFactorial k : ℝ) = (n ! : ℝ) :=
    factorial_mul_descFactorial_real hkn
  have hpow : y ^ (j + k - 1) = y ^ (k - 1) * y ^ j := by
    rw [← pow_add]
    congr 1
    omega
  have hfac_eq1 : ((j + k)! : ℝ) = ((k + j)! : ℝ) := by rw [Nat.add_comm]
  have hfac_eq2 : ((j + k + n - 1)! : ℝ) = ((k + n + j - 1)! : ℝ) := by
    exact_mod_cast congrArg Nat.factorial (show j + k + n - 1 = k + n + j - 1 by omega)
  have hfac_eq3 : ((n + k - 1)! : ℝ) = ((k + n - 1)! : ℝ) := by
    exact_mod_cast congrArg Nat.factorial (show n + k - 1 = k + n - 1 by omega)
  have hne1 : (ascPochhammer ℝ n).eval ((j + k : ℕ) : ℝ) ≠ 0 :=
    ascPochhammer_real_ne_zero h1 n
  have hne2 : ((j + k - 1)! : ℝ) ≠ 0 := by positivity
  have hne3 : (ascPochhammer ℝ k).eval (n : ℝ) ≠ 0 := ascPochhammer_real_ne_zero hn k
  have hne4 : ((k - 1)! : ℝ) ≠ 0 := by positivity
  have hne5 : (ascPochhammer ℝ j).eval ((k : ℝ) + n) ≠ 0 := by
    simpa [Nat.cast_add] using ascPochhammer_real_ne_zero (show 1 ≤ k + n by omega) j
  have hne6 : (j ! : ℝ) ≠ 0 := by positivity
  have hne7 : (k ! : ℝ) ≠ 0 := by positivity
  have hne8 : ((n - k)! : ℝ) ≠ 0 := by positivity
  have hne9 : ((k + n - 1)! : ℝ) ≠ 0 := by positivity
  have hne10 : ((k + n + j - 1)! : ℝ) ≠ 0 := by positivity
  have hval_ch_jk : ((j + k).choose k : ℝ) = ((k + j)! : ℝ) / ((k ! : ℝ) * (j ! : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hne7 hne6), ← hfac_eq1, ← mul_assoc]; exact hch_jk
  have hval_ch_nk : ((n - 1).choose (k - 1) : ℝ) =
      ((n - 1)! : ℝ) / (((k - 1)! : ℝ) * ((n - k)! : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hne4 hne8), ← mul_assoc]; exact hch_nk
  have hval_desc : (n.descFactorial k : ℝ) = (n ! : ℝ) / ((n - k)! : ℝ) := by
    rw [eq_div_iff hne8, mul_comm]; exact hdesc
  have hval_p1 : (ascPochhammer ℝ n).eval ((j + k : ℕ) : ℝ) =
      ((k + n + j - 1)! : ℝ) / ((j + k - 1)! : ℝ) := by
    rw [eq_div_iff hne2, mul_comm, ← hfac_eq2]; exact hpoch_jk
  have hval_p2 : (ascPochhammer ℝ k).eval (n : ℝ) = ((k + n - 1)! : ℝ) / ((n - 1)! : ℝ) := by
    rw [eq_div_iff (by positivity : ((n - 1)! : ℝ) ≠ 0), mul_comm, ← hfac_eq3]; exact hpoch_n
  have hval_p3 : (ascPochhammer ℝ j).eval ((k : ℝ) + 1) = ((k + j)! : ℝ) / (k ! : ℝ) := by
    rw [eq_div_iff hne7, mul_comm]; exact hpoch_k1
  have hval_p4 : (ascPochhammer ℝ j).eval ((k : ℝ) + n) =
      ((k + n + j - 1)! : ℝ) / ((k + n - 1)! : ℝ) := by
    rw [eq_div_iff hne9, mul_comm]; exact hpoch_kn
  rw [hpow, hval_ch_jk, hval_ch_nk, hval_desc, hval_p1, hval_p2, hval_p3, hval_p4]
  field_simp [hne2, hne4, hne6, hne7, hne8, hne9, hne10]

/-- `tsum` form of `hasSum_samplingAncestorProb_shiftedPoisson`. -/
theorem tsum_samplingAncestorProb_shiftedPoisson {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (y : ℝ) :
    ∑' l : ℕ, samplingAncestorProb n l k *
        (if 1 ≤ l then y ^ (l - 1) / ((l - 1)! : ℝ) * Real.exp (-y) else 0) =
      (n.descFactorial k : ℝ) / ((ascPochhammer ℝ k).eval (n : ℝ) * ((k - 1)! : ℝ)) *
        y ^ (k - 1) * Real.exp (-y) * Real.kummerM (k + 1 : ℝ) (k + n : ℝ) y :=
  (hasSum_samplingAncestorProb_shiftedPoisson hk1 hkn y).tsum_eq

/-! ### Geometric mixture, Gauss `₂F₁`, and the `n = 2` MRCA closed form -/

/-- Summability of the geometric mixture of `samplingAncestorProb` for `0 < r ≤ 1` and
`1 ≤ k ≤ n`. -/
theorem summable_samplingAncestorProb_geom {n k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Summable (fun l : ℕ ↦ samplingAncestorProb n l k *
      (if 1 ≤ l then r * (1 - r) ^ (l - 1) else 0)) := by
  have hgeom : Summable (fun l : ℕ ↦ if 1 ≤ l then r * (1 - r) ^ (l - 1) else 0) := by
    rw [← summable_nat_add_iff 1]
    simpa only [show ∀ l : ℕ, 1 ≤ l + 1 from fun _ ↦ Nat.succ_le_succ (Nat.zero_le _), ↓reduceIte,
      Nat.add_sub_cancel] using
      (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left r
  refine Summable.of_nonneg_of_le (fun l ↦ ?_) (fun l ↦ ?_) hgeom
  · have h1 := samplingAncestorProb_nonneg n l k
    split_ifs <;> positivity
  · split_ifs with hl
    · have hle : samplingAncestorProb n l k ≤ 1 := by
        by_cases hkl : k ≤ l
        · have hmem : k ∈ Finset.Icc 1 (min l n) := mem_Icc.mpr ⟨hk1, le_min hkl hkn⟩
          calc
            samplingAncestorProb n l k
                ≤ ∑ j ∈ Finset.Icc 1 (min l n), samplingAncestorProb n l j :=
                Finset.single_le_sum (fun j _ ↦ samplingAncestorProb_nonneg n l j) hmem
            _ = 1 := sum_samplingAncestorProb (le_trans hk1 hkn) hl
        · rw [samplingAncestorProb_eq_zero_of_not_mem (by omega)]
          exact zero_le_one
      exact mul_le_of_le_one_left (by positivity) hle
    · simp

private lemma samplingAncestorProb_one_eq_hypergeometricCoeff {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    samplingAncestorProb n (l + 1) 1 =
      ordinaryHypergeometricCoefficient (2 : ℝ) (1 : ℝ) ((n + 1 : ℕ) : ℝ) l := by
  rw [samplingAncestorProb_of_mem le_rfl (Nat.succ_le_succ (Nat.zero_le l)) hn]
  simp only [Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
    ordinaryHypergeometricCoefficient]
  have hpoch_n : (l ! : ℝ) * (ascPochhammer ℝ n).eval ((l + 1 : ℕ) : ℝ) = ((l + n)! : ℝ) :=
    factorial_mul_ascPochhammer_real_succ l n
  have hpoch_2 : (1 ! : ℝ) * (ascPochhammer ℝ l).eval ((2 : ℕ) : ℝ) = ((1 + l)! : ℝ) :=
    factorial_mul_ascPochhammer_real_succ 1 l
  have hpoch_1 : (ascPochhammer ℝ l).eval (1 : ℝ) = (l ! : ℝ) := by
    simpa only [Nat.cast_one, Nat.one_ascFactorial] using ascPochhammer_real_natCast 1 l
  have hpoch_n1 : (n ! : ℝ) * (ascPochhammer ℝ l).eval ((n + 1 : ℕ) : ℝ) = ((n + l)! : ℝ) :=
    factorial_mul_ascPochhammer_real_succ n l
  have hne1 : (l ! : ℝ) ≠ 0 := by positivity
  have hne2 : (n ! : ℝ) ≠ 0 := by positivity
  have hne3 : ((l + n)! : ℝ) ≠ 0 := by positivity
  have hval_n : (ascPochhammer ℝ n).eval ((l + 1 : ℕ) : ℝ) = ((l + n)! : ℝ) / (l ! : ℝ) := by
    rw [eq_div_iff hne1, mul_comm]; exact hpoch_n
  have hval_2 : (ascPochhammer ℝ l).eval (2 : ℝ) = ((l + 1 : ℕ) : ℝ) * (l ! : ℝ) := by
    have h2 : (ascPochhammer ℝ l).eval (2 : ℝ) = ((l + 1)! : ℝ) := by
      simpa only [Nat.factorial_one, Nat.cast_one, one_mul, Nat.cast_ofNat, Nat.add_comm 1 l]
        using hpoch_2
    rw [h2, Nat.factorial_succ]
    push_cast
    ring
  have hval_n1 : (ascPochhammer ℝ l).eval ((n + 1 : ℕ) : ℝ) = ((l + n)! : ℝ) / (n ! : ℝ) := by
    rw [eq_div_iff hne2, mul_comm, Nat.add_comm l n]; exact hpoch_n1
  rw [hval_n, hval_2, hpoch_1, hval_n1]
  field_simp [hne1, hne2, hne3]

/-- Geometric mixture of `samplingAncestorProb` at `k = 1` (`HasSum` form on shifted index
`l + 1`): for `1 ≤ n` and `0 < r ≤ 1`, the mixture evaluates to Gauss's hypergeometric function
`r * ₂F₁(2, 1; n + 1; 1 - r)`. -/
theorem hasSum_samplingAncestorProb_geom_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    HasSum (fun l : ℕ ↦ samplingAncestorProb n (l + 1) 1 * (r * (1 - r) ^ l))
      (r * ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((n + 1 : ℕ) : ℝ) (1 - r)) := by
  have hz : ‖(1 - r : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have h2F1 := (hasSum_ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((n + 1 : ℕ) : ℝ) hz).mul_left r
  refine h2F1.congr_fun fun l ↦ ?_
  rw [samplingAncestorProb_one_eq_hypergeometricCoeff hn l]
  ring

/-- `tsum` form of `hasSum_samplingAncestorProb_geom_one`. -/
theorem tsum_samplingAncestorProb_geom_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∑' l : ℕ, samplingAncestorProb n (l + 1) 1 * (r * (1 - r) ^ l) =
      r * ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((n + 1 : ℕ) : ℝ) (1 - r) :=
  (hasSum_samplingAncestorProb_geom_one hn hr0 hr1).tsum_eq

/-- Unshifted `HasSum` form of the `k = 1` geometric mixture over all `l : ℕ`. -/
theorem hasSum_samplingAncestorProb_geom_one_ite {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    HasSum (fun l : ℕ ↦ samplingAncestorProb n l 1 * (if 1 ≤ l then r * (1 - r) ^ (l - 1) else 0))
      (r * ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((n + 1 : ℕ) : ℝ) (1 - r)) := by
  rw [← hasSum_nat_add_iff' 1]
  have hzero : samplingAncestorProb n 0 1 * (if 1 ≤ (0 : ℕ) then r * (1 - r) ^ (0 - 1) else 0) =
      0 := by simp
  simp only [range_one, sum_singleton, hzero, sub_zero,
    Nat.succ_le_succ (Nat.zero_le _), ↓reduceIte, Nat.add_sub_cancel]
  exact hasSum_samplingAncestorProb_geom_one hn hr0 hr1

/-- Unshifted `tsum` form of the `k = 1` geometric mixture over all `l : ℕ`. -/
theorem tsum_samplingAncestorProb_geom_one_ite {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∑' l : ℕ, samplingAncestorProb n l 1 * (if 1 ≤ l then r * (1 - r) ^ (l - 1) else 0) =
      r * ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((n + 1 : ℕ) : ℝ) (1 - r) :=
  (hasSum_samplingAncestorProb_geom_one_ite hn hr0 hr1).tsum_eq

/-- Closed-form logarithmic evaluation of the `n = 2`, `k = 1` geometric mixture: for `0 < r < 1`,
`∑_{l ≥ 0} samplingAncestorProb 2 (l + 1) 1 * (r * (1 - r) ^ l) =
2 * r / (r - 1) + 2 * r / (r - 1) ^ 2 * Real.log (1 / r)`. -/
theorem hasSum_samplingAncestorProb_geom_two {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun l : ℕ ↦ samplingAncestorProb 2 (l + 1) 1 * (r * (1 - r) ^ l))
      (2 * r / (r - 1) + 2 * r / (r - 1) ^ 2 * Real.log (1 / r)) := by
  have habs : |1 - r| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hshift : HasSum (fun l : ℕ ↦ (1 - r) ^ (l + 2) / ((l + 2 : ℕ) : ℝ))
      (Real.log (1 / r) - (1 - r)) := by
    rw [← hasSum_nat_add_iff' 1] at hlog
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_add, pow_one, div_one,
      sub_sub_cancel] at hlog
    have hneg : -Real.log r = Real.log (1 / r) := by rw [one_div, Real.log_inv]
    rw [hneg] at hlog
    refine hlog.congr_fun fun l ↦ ?_
    congr 1
    push_cast
    ring
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
  have hmul := hshift.mul_left (2 * r / (r - 1) ^ 2)
  have hrhs : 2 * r / (r - 1) ^ 2 * (Real.log (1 / r) - (1 - r)) =
      2 * r / (r - 1) + 2 * r / (r - 1) ^ 2 * Real.log (1 / r) := by
    field_simp [hne]
    ring
  rw [hrhs] at hmul
  refine hmul.congr_fun fun l ↦ ?_
  rw [samplingAncestorProb_of_mem le_rfl (Nat.succ_le_succ (Nat.zero_le l)) (by norm_num)]
  simp only [Nat.choose_one_right, Nat.factorial_two, Nat.sub_self, Nat.choose_zero_right,
    Nat.cast_one, mul_one, ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_ofNat]
  have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hl2 : ((l + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hl2_eq : ((l + 1 : ℕ) : ℝ) + 1 = ((l + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hl2_eq, show (1 - r) ^ (l + 2) = (r - 1) ^ 2 * (1 - r) ^ l by
    rw [pow_add]; ring]
  field_simp [hne, hl1, hl2]

/-- `tsum` form of `hasSum_samplingAncestorProb_geom_two`. -/
theorem tsum_samplingAncestorProb_geom_two {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑' l : ℕ, samplingAncestorProb 2 (l + 1) 1 * (r * (1 - r) ^ l) =
      2 * r / (r - 1) + 2 * r / (r - 1) ^ 2 * Real.log (1 / r) :=
  (hasSum_samplingAncestorProb_geom_two hr0 hr1).tsum_eq

/-- Ratio specialization of `tsum_samplingAncestorProb_geom_two` for `r = b_s / b_t` with
`0 < b_s < b_t`, matching the `n = 2` MRCA cumulative distribution function formula. -/
theorem samplingAncestorProb_geom_two_ratio {b_s b_t : ℝ} (hbs : 0 < b_s) (hst : b_s < b_t) :
    ∑' l : ℕ, samplingAncestorProb 2 (l + 1) 1 * ((b_s / b_t) * (1 - b_s / b_t) ^ l) =
      2 * b_s / (b_s - b_t) + 2 * b_s * b_t / (b_s - b_t) ^ 2 * Real.log (b_t / b_s) := by
  have hbt : 0 < b_t := lt_trans hbs hst
  have hr0 : 0 < b_s / b_t := div_pos hbs hbt
  have hr1 : b_s / b_t < 1 := (div_lt_one hbt).mpr hst
  rw [tsum_samplingAncestorProb_geom_two hr0 hr1, one_div_div]
  have hsub : b_s - b_t ≠ 0 := sub_ne_zero.mpr hst.ne
  have hsub' : b_s / b_t - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
  have hbt_ne : b_t ≠ 0 := hbt.ne'
  field_simp [hsub, hsub', hbt_ne]

/-- Left-hand boundary limit at `r → 1⁻` of the `n = 2` MRCA closed-form expression. -/
theorem tendsto_mrcaTwo_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ 2 * r / (r - 1) + 2 * r / (r - 1) ^ 2 * Real.log (1 / r))
      (𝓝[<] 1) (𝓝 1) := by
  have hcont : ContinuousAt
      (fun r : ℝ ↦ r * ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((2 + 1 : ℕ) : ℝ) (1 - r)) 1 := by
    have hF : ContinuousAt
        (ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((2 + 1 : ℕ) : ℝ) : ℝ → ℝ) (1 - 1) := by
      rw [sub_self]
      exact (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (2 : ℝ) (1 : ℝ) ((2 + 1 : ℕ) : ℝ) 0
        (by simp [Metric.mem_ball])).continuousAt
    have hsub : ContinuousAt (fun r : ℝ ↦ (1 : ℝ) - r) 1 := continuousAt_const.sub continuousAt_id
    exact continuousAt_id.mul (hF.comp hsub)
  have htend : Tendsto
      (fun r : ℝ ↦ r * ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((2 + 1 : ℕ) : ℝ) (1 - r))
      (𝓝[<] 1) (𝓝 1) := by
    have hval : (1 : ℝ) * ordinaryHypergeometric (2 : ℝ) (1 : ℝ) ((2 + 1 : ℕ) : ℝ) (1 - 1) = 1 :=
      by simp
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa only [hval] using h
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (hasSum_samplingAncestorProb_geom_one (n := 2) (by norm_num) hr.1 hr.2.le).unique
    (hasSum_samplingAncestorProb_geom_two hr.1 hr.2)

/-- Boundary evaluation at `r = 1` of the `n = 2`, `k = 1` geometric mixture. -/
theorem tsum_samplingAncestorProb_geom_two_one :
    ∑' l : ℕ, samplingAncestorProb 2 (l + 1) 1 * (1 * (1 - 1 : ℝ) ^ l) = 1 := by
  rw [tsum_samplingAncestorProb_geom_one (n := 2) (by norm_num) zero_lt_one le_rfl]
  simp

/-! ### Modified Bessel mixture evaluation -/

/-- Modified Bessel mixture of `samplingAncestorProb`: for `1 ≤ k ≤ n` and `0 < w`, mixing the
sampling kernel against `w ^ (2 * l - 1) / (l! * (l - 1)! * I_1(2w))` (`l ≥ 1`) evaluates to
`(n! / k!) * (n - 1).choose (k - 1) * (1 / w ^ (n - k)) * (I_{k + n - 1}(2w) / I_1(2w))`. -/
theorem hasSum_samplingAncestorProb_bessel {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {w : ℝ} (hw : 0 < w) :
    HasSum
      (fun l : ℕ ↦ samplingAncestorProb n l k *
        (if 1 ≤ l then w ^ (2 * l - 1) / ((l ! : ℝ) * ((l - 1)! : ℝ) * Real.besselI 1 (2 * w))
          else 0))
      ((n ! : ℝ) / (k ! : ℝ) * ((n - 1).choose (k - 1) : ℝ) * (1 / w ^ (n - k)) *
        (Real.besselI (k + n - 1 : ℕ) (2 * w) / Real.besselI 1 (2 * w))) := by
  have hzero : ∀ l ∈ range k,
      samplingAncestorProb n l k *
        (if 1 ≤ l then w ^ (2 * l - 1) / ((l ! : ℝ) * ((l - 1)! : ℝ) * Real.besselI 1 (2 * w))
          else 0) = 0 := by
    intro l hl
    rw [samplingAncestorProb_eq_zero_of_not_mem (by rw [mem_range] at hl; omega), zero_mul]
  rw [← hasSum_nat_add_iff' k, sum_eq_zero hzero, sub_zero]
  have hI1 : Real.besselI 1 (2 * w) ≠ 0 :=
    (Real.besselI_pos (by norm_num : (-1 : ℝ) < 1) (by positivity : 0 < 2 * w)).ne'
  have hB := (Real.hasSum_besselI_natCast (k + n - 1) (2 * w)).mul_left
    ((n ! : ℝ) / (k ! : ℝ) * ((n - 1).choose (k - 1) : ℝ) * (1 / w ^ (n - k)) /
      Real.besselI 1 (2 * w))
  have hrhs :
      (n ! : ℝ) / (k ! : ℝ) * ((n - 1).choose (k - 1) : ℝ) * (1 / w ^ (n - k)) /
        Real.besselI 1 (2 * w) * Real.besselI (k + n - 1 : ℕ) (2 * w) =
      (n ! : ℝ) / (k ! : ℝ) * ((n - 1).choose (k - 1) : ℝ) * (1 / w ^ (n - k)) *
        (Real.besselI (k + n - 1 : ℕ) (2 * w) / Real.besselI 1 (2 * w)) := by
    ring
  rw [hrhs] at hB
  refine hB.congr_fun fun j ↦ ?_
  have h1 : 1 ≤ j + k := by omega
  have hkl : k ≤ j + k := by omega
  rw [samplingAncestorProb_of_mem hk1 hkl hkn, ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
  have hpoch_jk : ((j + k - 1)! : ℝ) * (ascPochhammer ℝ n).eval ((j + k : ℕ) : ℝ) =
      ((j + k + n - 1)! : ℝ) := factorial_mul_ascPochhammer_real h1 n
  have hch_jk : ((j + k).choose k : ℝ) * (k ! : ℝ) * (j ! : ℝ) = ((j + k)! : ℝ) := by
    simpa only [Nat.add_sub_cancel] using choose_mul_factorial_real hkl
  have hfac_eq : ((j + k + n - 1)! : ℝ) = ((j + (k + n - 1))! : ℝ) := by
    exact_mod_cast congrArg Nat.factorial (show j + k + n - 1 = j + (k + n - 1) by omega)
  have hpow : w ^ (2 * j + (k + n - 1)) = w ^ (n - k) * w ^ (2 * (j + k) - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hne1 : ((j + k - 1)! : ℝ) ≠ 0 := by positivity
  have hne2 : ((j + k)! : ℝ) ≠ 0 := by positivity
  have hne3 : (k ! : ℝ) ≠ 0 := by positivity
  have hne4 : (j ! : ℝ) ≠ 0 := by positivity
  have hne5 : ((j + (k + n - 1))! : ℝ) ≠ 0 := by positivity
  have hne6 : w ^ (n - k) ≠ 0 := pow_ne_zero _ hw.ne'
  have hval_ch : ((j + k).choose k : ℝ) = ((j + k)! : ℝ) / ((k ! : ℝ) * (j ! : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hne3 hne4), ← mul_assoc]; exact hch_jk
  have hval_p : (ascPochhammer ℝ n).eval ((j + k : ℕ) : ℝ) =
      ((j + (k + n - 1))! : ℝ) / ((j + k - 1)! : ℝ) := by
    rw [eq_div_iff hne1, mul_comm, ← hfac_eq]; exact hpoch_jk
  rw [show 2 * w / 2 = w by ring, hpow, hval_ch, hval_p]
  field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hI1]

/-- `tsum` form of `hasSum_samplingAncestorProb_bessel`. -/
theorem tsum_samplingAncestorProb_bessel {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {w : ℝ} (hw : 0 < w) :
    ∑' l : ℕ, samplingAncestorProb n l k *
        (if 1 ≤ l then w ^ (2 * l - 1) / ((l ! : ℝ) * ((l - 1)! : ℝ) * Real.besselI 1 (2 * w))
          else 0) =
      (n ! : ℝ) / (k ! : ℝ) * ((n - 1).choose (k - 1) : ℝ) * (1 / w ^ (n - k)) *
        (Real.besselI (k + n - 1 : ℕ) (2 * w) / Real.besselI 1 (2 * w)) :=
  (hasSum_samplingAncestorProb_bessel hk1 hkn hw).tsum_eq

end Papers.arxiv_2504_19428

end
