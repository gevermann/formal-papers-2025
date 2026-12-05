module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Matteo Bertuzzo, Alberto Ravagnani, Eitan Yaakobi,
  "The Coverage Depth Problem in DNA Storage Over Small Alphabets",
  arXiv:2507.20639 (v1), https://arxiv.org/abs/2507.20639.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2507.20639/README.md.
-/

public import Papers.arxiv_2507_20639.Asymptotics

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Asymptotic Estimates and Comparisons for Hamming Codes

This module formalizes the large-alphabet ($q \to \infty$, fixed redundancy $r$) and binary
large-redundancy ($q = 2$, $r \to \infty$) asymptotic comparisons between the closed-form expected
number of reads for Hamming codes and the MDS coverage-depth lower bound from Section VI of
Bertuzzo, Ravagnani, and Yaakobi, *"The Coverage Depth Problem in DNA Storage Over Small Alphabets"*
(`arXiv:2507.20639v1`). Code-level theorems on `TauCeti.projectiveHammingCode` and
`TauCeti.binaryHammingCode` are assembled in `Papers.«arxiv-2507.20639».CodeAsymptotics`.

## Main declarations

* `Papers.«arxiv-2507.20639».mdsLowerBound_le_hammingExpectedReadsFormula`: non-asymptotic lower
  bound showing $\widehat{\mathbb{E}}[n, n - r]_q \le \mathbb{E}[\mathcal{C}]$ for the $q$-ary
  Hamming code of length $n = (q^r - 1)/(q - 1)$.
* `Papers.«arxiv-2507.20639».exists_isBigO_hammingExpectedReadsFormula_sub_mdsLowerBound_le`:
  Proposition 4 upper bound
  $\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, n - r]_q \le
    \left(H_r - \frac{r - 1}{r}\right) q^{r - 2} + O(q^{r - 3})$ as $q \to \infty$.
* `Papers.«arxiv-2507.20639».isBigO_hammingExpectedReadsFormula_sub_mdsLowerBound`:
  $\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, n - r]_q = O(q^{r - 2})$ as $q \to \infty$
  for fixed redundancy $r \ge 2$.
* `Papers.«arxiv-2507.20639».tendsto_hammingExpectedReadsFormula_div_mdsLowerBound`:
  Proposition 4 asymptotic ratio limit
  $\lim_{q \to \infty} \mathbb{E}[\mathcal{C}] / \widehat{\mathbb{E}}[n, n - r]_q = 1$ for fixed
  redundancy $r \ge 2$.
* `Papers.«arxiv-2507.20639».hammingExpectedReadsFormula_two_sub_mdsLowerBound_le`:
  non-asymptotic binary Hamming code upper bound
  $\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[2^r - 1, 2^r - 1 - r]_2 \le
    (H_r - 1)(2^r - 1)$ for $r \ge 1$.
* `Papers.«arxiv-2507.20639».exists_isBigO_hammingExpectedReadsFormula_two_sub_mdsLowerBound_le`:
  Proposition 6 binary Hamming code upper bound
  $\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, n - r]_2 \le
    (H_{2^r - 1} - H_r - 1) 2^r + O(2^{r - 1})$ as $r \to \infty$.
* `Papers.«arxiv-2507.20639».tendsto_hammingExpectedReadsFormula_two_div_mdsLowerBound`:
  exact binary Hamming code ratio limit
  $\lim_{r \to \infty} \mathbb{E}[\mathcal{C}] / \widehat{\mathbb{E}}[2^r - 1, 2^r - 1 - r]_2 = 1$.
* `Papers.«arxiv-2507.20639».one_le_harmonic_two_pow_sub_one_sub_harmonic`:
  $1 \le H_{2^r - 1} - H_r$ for all $r \ge 4$.
* `Papers.«arxiv-2507.20639».harmonic_two_pow_three_sub_one_sub_harmonic_three_lt_one`:
  counterexample at $r = 3$ ($[7, 4]_2$ binary Hamming code parameters) to the unguarded inequality
  $1 \le H_{2^r - 1} - H_r$.
* `Papers.«arxiv-2507.20639».tendsto_hammingExpectedReadsFormula_two_div_mdsLowerBound_and_one_le`:
  repaired second display of Proposition 6 for $r \ge 4$.

## Source correspondence

* Section VI, Proposition 4 (`final_version_isit.tex:620-649`):
  `exists_isBigO_hammingExpectedReadsFormula_sub_mdsLowerBound_le`,
  `isBigO_hammingExpectedReadsFormula_sub_mdsLowerBound`,
  `tendsto_hammingExpectedReadsFormula_div_mdsLowerBound`.
* Section VI, Proposition 6 (`final_version_isit.tex:669-678`):
  `hammingExpectedReadsFormula_two_sub_mdsLowerBound_le`,
  `exists_isBigO_hammingExpectedReadsFormula_two_sub_mdsLowerBound_le`,
  `tendsto_hammingExpectedReadsFormula_two_div_mdsLowerBound`,
  `one_le_harmonic_two_pow_sub_one_sub_harmonic`,
  `harmonic_two_pow_three_sub_one_sub_harmonic_three_lt_one`,
  `tendsto_hammingExpectedReadsFormula_two_div_mdsLowerBound_and_one_le` (see
  `README.md#formalization-notes` for the free-variable $r$ and $r = 3$ note).
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2507_20639

/-! ### Product simplification for the Hamming code expectation formula -/

private lemma harmonic_eq_sum_Icc (r : ℕ) :
    (harmonic r : ℝ) = ∑ l ∈ Finset.Icc 1 r, 1 / (l : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, harmonic_succ]
    push_cast
    ring

private lemma harmonic_nonneg (r : ℕ) : (0 : ℝ) ≤ (harmonic r : ℝ) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
    linarith

private lemma one_le_harmonic {r : ℕ} (hr : 1 ≤ r) : (1 : ℝ) ≤ (harmonic r : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [harmonic]
  | succ m _ ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
    linarith

private lemma descFactorial_pred_cast_eq_prod {n m : ℕ} (hmn : m < n) :
    (((n - 1).descFactorial m : ℕ) : ℝ) =
      ∏ i ∈ Finset.range m, ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_lt hmn
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih hm, Finset.prod_range_succ, mul_comm]
    congr 1
    have hle : m + 1 ≤ n := hmn.le
    have hsub : n - 1 - m = n - (m + 1) := by omega
    rw [hsub, Nat.cast_sub hle]

private lemma choose_pred_mul_factorial_eq {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (((n - 1).choose (n - l) : ℕ) : ℝ) * (l.factorial : ℝ) =
      (l : ℝ) * ∏ i ∈ Finset.range (l - 1), ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) := by
  have hsymm : (n - 1).choose (n - l) = (n - 1).choose (l - 1) := by
    have hle : l - 1 ≤ n - 1 := by omega
    have hsub : (n - 1) - (l - 1) = n - l := by omega
    rw [← hsub, Nat.choose_symm hle]
  have hfact : l.factorial = l * (l - 1).factorial := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.factorial_succ]
    simp [show (l - 1) + 1 = l by omega]
  have hdesc : (l - 1).factorial * (n - 1).choose (l - 1) = (n - 1).descFactorial (l - 1) :=
    (Nat.descFactorial_eq_factorial_mul_choose (n - 1) (l - 1)).symm
  have hlt : l - 1 < n := by omega
  calc
    (((n - 1).choose (n - l) : ℕ) : ℝ) * (l.factorial : ℝ)
        = (l : ℝ) * (((l - 1).factorial * (n - 1).choose (l - 1) : ℕ) : ℝ) := by
          rw [hsymm, hfact]
          push_cast
          ring
    _ = (l : ℝ) * (((n - 1).descFactorial (l - 1) : ℕ) : ℝ) := by rw [hdesc]
    _ = (l : ℝ) * ∏ i ∈ Finset.range (l - 1), ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) := by
          rw [descFactorial_pred_cast_eq_prod hlt]

private lemma prod_range_pow_sub_div_eq {q r l : ℕ} (hq : 2 ≤ q) (hl1 : 1 ≤ l) :
    (∏ i ∈ Finset.range l, (((q : ℝ) ^ r - (q : ℝ) ^ i) / ((q : ℝ) - 1))) =
      (projectiveLength q r : ℝ) *
        ∏ i ∈ Finset.range (l - 1),
          ((projectiveLength q r : ℝ) - (projectiveLength q (i + 1) : ℝ)) := by
  conv_lhs => rw [show l = (l - 1) + 1 by omega, Finset.prod_range_succ']
  rw [pow_zero, ← projectiveLength_cast hq r, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [projectiveLength_cast hq r, projectiveLength_cast hq (i + 1)]
  ring

private lemma hammingSummand_eq {q r l : ℕ} (hq : 2 ≤ q) (hl1 : 1 ≤ l) (hlr : l ≤ r) :
    (1 / ((projectiveLength q r - 1).choose (projectiveLength q r - l) : ℝ)) *
      ((∏ i ∈ Finset.range l, (((q : ℝ) ^ r - (q : ℝ) ^ i) / ((q : ℝ) - 1))) /
        (l.factorial : ℝ)) =
    ((projectiveLength q r : ℝ) / (l : ℝ)) *
      ∏ i ∈ Finset.range (l - 1),
        (1 - ((projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) /
          ((projectiveLength q r : ℝ) - ((i + 1 : ℕ) : ℝ))) := by
  set n := projectiveLength q r
  have hrn : r ≤ n := le_projectiveLength hq r
  have hln : l ≤ n := hlr.trans hrn
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
  have hprod_pos : 0 < ∏ i ∈ Finset.range (l - 1), ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hil : i + 1 < n := by
      have : i < l - 1 := Finset.mem_range.mp hi
      omega
    have : ((i + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hil
    linarith
  have hfactor : ∀ i ∈ Finset.range (l - 1),
      ((n : ℝ) - (projectiveLength q (i + 1) : ℝ)) / ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) =
        1 - ((projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) /
          ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) := by
    intro i hi
    have hil : i + 1 < n := by
      have : i < l - 1 := Finset.mem_range.mp hi
      omega
    have hlt : ((i + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hil
    have hne : (n : ℝ) - ((i + 1 : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [one_sub_div hne]
    ring
  calc
    (1 / ((n - 1).choose (n - l) : ℝ)) *
        ((∏ i ∈ Finset.range l, (((q : ℝ) ^ r - (q : ℝ) ^ i) / ((q : ℝ) - 1))) /
          (l.factorial : ℝ))
        = (∏ i ∈ Finset.range l, (((q : ℝ) ^ r - (q : ℝ) ^ i) / ((q : ℝ) - 1))) /
            ((((n - 1).choose (n - l) : ℕ) : ℝ) * (l.factorial : ℝ)) := by
          ring
    _ = ((n : ℝ) * ∏ i ∈ Finset.range (l - 1), ((n : ℝ) - (projectiveLength q (i + 1) : ℝ))) /
          ((l : ℝ) * ∏ i ∈ Finset.range (l - 1), ((n : ℝ) - ((i + 1 : ℕ) : ℝ))) := by
          rw [prod_range_pow_sub_div_eq hq hl1, choose_pred_mul_factorial_eq hl1 hln]
    _ = ((n : ℝ) / (l : ℝ)) *
          ∏ i ∈ Finset.range (l - 1),
            (((n : ℝ) - (projectiveLength q (i + 1) : ℝ)) / ((n : ℝ) - ((i + 1 : ℕ) : ℝ))) := by
          rw [mul_div_mul_comm, Finset.prod_div_distrib]
    _ = ((n : ℝ) / (l : ℝ)) *
          ∏ i ∈ Finset.range (l - 1),
            (1 - ((projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) /
              ((n : ℝ) - ((i + 1 : ℕ) : ℝ))) := by
          rw [Finset.prod_congr rfl hfactor]

private lemma hammingExpectedReadsFormula_sub_mdsLowerBound_eq_sum {q r : ℕ} (hq : 2 ≤ q) :
    hammingExpectedReadsFormula q r -
      mdsLowerBound (projectiveLength q r) (projectiveLength q r - r) =
    ∑ l ∈ Finset.Icc 1 r,
      ((projectiveLength q r : ℝ) / (l : ℝ)) *
        (1 - ∏ i ∈ Finset.range (l - 1),
          (1 - ((projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) /
            ((projectiveLength q r : ℝ) - ((i + 1 : ℕ) : ℝ)))) := by
  rw [hammingExpectedReadsFormula_sub_mdsLowerBound hq, harmonic_eq_sum_Icc, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rcases Finset.mem_Icc.mp hl with ⟨hl1, hlr⟩
  rw [hammingSummand_eq hq hl1 hlr]
  ring

private lemma prod_one_sub_bounds {m : ℕ} {a : ℕ → ℝ}
    (ha0 : ∀ i ∈ Finset.range m, 0 ≤ a i) (ha1 : ∀ i ∈ Finset.range m, a i ≤ 1) :
    0 ≤ ∏ i ∈ Finset.range m, (1 - a i) ∧ ∏ i ∈ Finset.range m, (1 - a i) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha0' : ∀ i ∈ Finset.range m, 0 ≤ a i := fun i hi ↦
      ha0 i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have ha1' : ∀ i ∈ Finset.range m, a i ≤ 1 := fun i hi ↦
      ha1 i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    rcases ih ha0' ha1' with ⟨hP0, hP1⟩
    have hm_mem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hm0 : 0 ≤ a m := ha0 m hm_mem
    have hm1 : a m ≤ 1 := ha1 m hm_mem
    rw [Finset.prod_range_succ]
    refine ⟨mul_nonneg hP0 (by linarith), ?_⟩
    nlinarith

private lemma one_sub_prod_one_sub_bounds {m : ℕ} {a : ℕ → ℝ}
    (ha0 : ∀ i ∈ Finset.range m, 0 ≤ a i) (ha1 : ∀ i ∈ Finset.range m, a i ≤ 1) :
    (0 ≤ 1 - ∏ i ∈ Finset.range m, (1 - a i) ∧
      1 - ∏ i ∈ Finset.range m, (1 - a i) ≤ 1) ∧
    1 - ∏ i ∈ Finset.range m, (1 - a i) ≤ ∑ i ∈ Finset.range m, a i := by
  refine ⟨by
    rcases prod_one_sub_bounds ha0 ha1 with ⟨hprod0, hprod1⟩
    exact ⟨by linarith, by linarith⟩, ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have ha0' : ∀ i ∈ Finset.range m, 0 ≤ a i := fun i hi ↦
      ha0 i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have ha1' : ∀ i ∈ Finset.range m, a i ≤ 1 := fun i hi ↦
      ha1 i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hP1 : ∏ i ∈ Finset.range m, (1 - a i) ≤ 1 := (prod_one_sub_bounds ha0' ha1').2
    have ham0 : 0 ≤ a m := ha0 m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hih := ih ha0' ha1'
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    nlinarith

private lemma projectiveLength_mono_right {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (hab : a ≤ b) :
    projectiveLength q a ≤ projectiveLength q b := by
  rw [projectiveLength_eq_sum hq a, projectiveLength_eq_sum hq b]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ ↦ Nat.zero_le _)

private lemma hammingFactor_bounds {q r i : ℕ} (hq : 2 ≤ q) (hi : i < r - 1) :
    0 ≤ ((projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) /
        ((projectiveLength q r : ℝ) - ((i + 1 : ℕ) : ℝ)) ∧
      ((projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) /
        ((projectiveLength q r : ℝ) - ((i + 1 : ℕ) : ℝ)) ≤ 1 := by
  have h1 : i + 1 ≤ projectiveLength q (i + 1) := le_projectiveLength hq (i + 1)
  have h2 : projectiveLength q (i + 1) ≤ projectiveLength q r :=
    projectiveLength_mono_right hq (by omega)
  have h3 : i + 1 < projectiveLength q r := by
    have hr : r ≤ projectiveLength q r := le_projectiveLength hq r
    omega
  have h1' : ((i + 1 : ℕ) : ℝ) ≤ (projectiveLength q (i + 1) : ℝ) := by exact_mod_cast h1
  have h2' : (projectiveLength q (i + 1) : ℝ) ≤ (projectiveLength q r : ℝ) := by exact_mod_cast h2
  have h3' : ((i + 1 : ℕ) : ℝ) < (projectiveLength q r : ℝ) := by exact_mod_cast h3
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- For any alphabet size $q \ge 2$ and redundancy $r$, the expected number of reads for the
$q$-ary Hamming code is at least the MDS lower bound $\widehat{\mathbb{E}}[n, n - r]_q$. -/
theorem mdsLowerBound_le_hammingExpectedReadsFormula
    {q r : ℕ} (hq : 2 ≤ q) :
    mdsLowerBound (projectiveLength q r) (projectiveLength q r - r) ≤
      hammingExpectedReadsFormula q r := by
  rw [← sub_nonneg, hammingExpectedReadsFormula_sub_mdsLowerBound_eq_sum hq]
  refine Finset.sum_nonneg fun l hl ↦ ?_
  rcases Finset.mem_Icc.mp hl with ⟨hl1, hlr⟩
  have hbounds := one_sub_prod_one_sub_bounds (m := l - 1)
    (a := fun i ↦ ((projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) /
      ((projectiveLength q r : ℝ) - ((i + 1 : ℕ) : ℝ)))
    (fun i hi ↦ (hammingFactor_bounds hq (by have := Finset.mem_range.mp hi; omega)).1)
    (fun i hi ↦ (hammingFactor_bounds hq (by have := Finset.mem_range.mp hi; omega)).2)
  exact mul_nonneg (by positivity) hbounds.1.1

/-! ### Section VI, Proposition 4: large-alphabet asymptotics ($q \to \infty$, fixed $r$) -/

private lemma projectiveLength_le_mul_pow {q m d : ℕ} (hq : 2 ≤ q) (hmd : m ≤ d + 1) :
    (projectiveLength q m : ℝ) ≤ (m : ℝ) * (q : ℝ) ^ d := by
  rw [projectiveLength_eq_sum hq, Nat.cast_sum]
  calc
    ∑ i ∈ Finset.range m, ((q ^ i : ℕ) : ℝ)
        ≤ ∑ _i ∈ Finset.range m, (q : ℝ) ^ d := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Nat.cast_pow]
          have hil : i ≤ d := by
            have := Finset.mem_range.mp hi
            omega
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
            have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            linarith
          exact pow_le_pow_right₀ hq1 hil
    _ = (m : ℝ) * (q : ℝ) ^ d := by simp

private lemma mul_div_projectiveLength_sub_le {q r m : ℕ} (hq : 2 ≤ q) (hm : m ≤ r - 1) :
    (projectiveLength q r : ℝ) / ((projectiveLength q r : ℝ) - (m : ℝ)) ≤
      1 + ((r : ℝ) / (q : ℝ) ^ (r - 1)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have rfl : m = 0 := by omega
    simp
  · have hlen : ((r - 1 : ℕ) : ℝ) + (q : ℝ) ^ (r - 1) ≤ (projectiveLength q r : ℝ) := by
      exact_mod_cast add_pow_pred_le_projectiveLength hq hr
    have hm' : (m : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hm
    have hmr : (m : ℝ) ≤ (r : ℝ) := by
      have : m ≤ r := hm.trans (Nat.sub_le r 1)
      exact_mod_cast this
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ (r - 1) := by positivity
    have hden : (q : ℝ) ^ (r - 1) ≤ (projectiveLength q r : ℝ) - (m : ℝ) := by linarith
    have hden_pos : 0 < (projectiveLength q r : ℝ) - (m : ℝ) := by linarith
    have hsplit : (projectiveLength q r : ℝ) / ((projectiveLength q r : ℝ) - (m : ℝ)) =
        1 + (m : ℝ) / ((projectiveLength q r : ℝ) - (m : ℝ)) := by
      rw [one_add_div hden_pos.ne', sub_add_cancel]
    rw [hsplit]
    gcongr

private lemma hammingExpectedReadsFormula_sub_mdsLowerBound_le_of_three_le {q r : ℕ}
    (hq : 2 ≤ q) (hr : 3 ≤ r) :
    hammingExpectedReadsFormula q r -
      mdsLowerBound (projectiveLength q r) (projectiveLength q r - r) ≤
    ((harmonic r : ℝ) - ((r : ℝ) - 1) / (r : ℝ)) * (((q : ℝ) ^ r) / ((q : ℝ) ^ 2)) +
      ((2 * (r : ℝ) ^ 4 + 2 * (r : ℝ) ^ 3 + (r : ℝ) + 2) *
        (((q : ℝ) ^ r) / ((q : ℝ) ^ 3))) := by
  set n := projectiveLength q r
  set a : ℕ → ℝ := fun i ↦
    ((projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) / ((n : ℝ) - ((i + 1 : ℕ) : ℝ))
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hpow2 : ((q : ℝ) ^ r) / ((q : ℝ) ^ 2) = (q : ℝ) ^ (r - 2) := by
    have h : (q : ℝ) ^ r = (q : ℝ) ^ (r - 2) * (q : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h, mul_div_cancel_right₀ _ (by positivity)]
  have hpow3 : ((q : ℝ) ^ r) / ((q : ℝ) ^ 3) = (q : ℝ) ^ (r - 3) := by
    have h : (q : ℝ) ^ r = (q : ℝ) ^ (r - 3) * (q : ℝ) ^ 3 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h, mul_div_cancel_right₀ _ (by positivity)]
  rw [hpow2, hpow3]
  have hratio_le : ∀ m ≤ r - 1, (n : ℝ) / ((n : ℝ) - (m : ℝ)) ≤ 2 * (r : ℝ) := by
    intro m hm
    have h1 := mul_div_projectiveLength_sub_le hq hm
    have hq_pow1 : (1 : ℝ) ≤ (q : ℝ) ^ (r - 1) := one_le_pow₀ (by linarith)
    have hdiv : (r : ℝ) / (q : ℝ) ^ (r - 1) ≤ (r : ℝ) := div_le_self (by positivity) hq_pow1
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    linarith
  have hlow_term : ∀ i < r - 2, (n : ℝ) * a i ≤ 2 * ((r : ℝ) ^ 2) * (q : ℝ) ^ (r - 3) := by
    intro i hi
    have hrat : (n : ℝ) / ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) ≤ 2 * (r : ℝ) :=
      hratio_le (i + 1) (by omega)
    have hproj : (projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ) ≤
        (r : ℝ) * (q : ℝ) ^ (r - 3) := by
      have h1 : (projectiveLength q (i + 1) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * (q : ℝ) ^ (r - 3) :=
        projectiveLength_le_mul_pow hq (by omega)
      have h2 : ((i + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
        have : i + 1 ≤ r := by omega
        exact_mod_cast this
      have h3 : ((i + 1 : ℕ) : ℝ) * (q : ℝ) ^ (r - 3) ≤ (r : ℝ) * (q : ℝ) ^ (r - 3) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hproj_nonneg : 0 ≤ (projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ) := by
      have : i + 1 ≤ projectiveLength q (i + 1) := le_projectiveLength hq (i + 1)
      have : ((i + 1 : ℕ) : ℝ) ≤ (projectiveLength q (i + 1) : ℝ) := by exact_mod_cast this
      linarith
    have hden_pos : 0 < (n : ℝ) - ((i + 1 : ℕ) : ℝ) := by
      have : i + 1 < n := lt_of_lt_of_le (by omega) (le_projectiveLength hq r)
      have : ((i + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast this
      linarith
    calc (n : ℝ) * a i
        = ((n : ℝ) / ((n : ℝ) - ((i + 1 : ℕ) : ℝ))) *
            ((projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) := by dsimp [a]; ring
      _ ≤ (2 * (r : ℝ)) * ((r : ℝ) * (q : ℝ) ^ (r - 3)) :=
          mul_le_mul hrat hproj hproj_nonneg (by positivity)
      _ = 2 * ((r : ℝ) ^ 2) * (q : ℝ) ^ (r - 3) := by ring
  have hsum_low : ∀ m ≤ r - 2,
      ∑ i ∈ Finset.range m, ((n : ℝ) * a i) ≤ 2 * ((r : ℝ) ^ 3) * (q : ℝ) ^ (r - 3) := by
    intro m hm
    calc ∑ i ∈ Finset.range m, ((n : ℝ) * a i)
        ≤ ∑ _i ∈ Finset.range m, 2 * ((r : ℝ) ^ 2) * (q : ℝ) ^ (r - 3) :=
          Finset.sum_le_sum fun i hi ↦ hlow_term i (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)
      _ = (m : ℝ) * (2 * ((r : ℝ) ^ 2) * (q : ℝ) ^ (r - 3)) := by simp
      _ ≤ (r : ℝ) * (2 * ((r : ℝ) ^ 2) * (q : ℝ) ^ (r - 3)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm.trans (Nat.sub_le r 2)) (by positivity)
      _ = 2 * ((r : ℝ) ^ 3) * (q : ℝ) ^ (r - 3) := by ring
  have htop_term :
      ((n : ℝ) / (r : ℝ)) * a (r - 2) ≤
        (1 / (r : ℝ)) * (q : ℝ) ^ (r - 2) + ((r : ℝ) + 2) * (q : ℝ) ^ (r - 3) := by
    have hidx : r - 2 + 1 = r - 1 := by omega
    have hrat := mul_div_projectiveLength_sub_le hq (le_rfl : r - 1 ≤ r - 1)
    have hproj : (projectiveLength q (r - 1) : ℝ) - ((r - 1 : ℕ) : ℝ) ≤
        (q : ℝ) ^ (r - 2) + (r : ℝ) * (q : ℝ) ^ (r - 3) := by
      have hsplit : projectiveLength q (r - 1) = projectiveLength q (r - 2) + q ^ (r - 2) := by
        rw [projectiveLength_eq_sum hq (r - 1), projectiveLength_eq_sum hq (r - 2)]
        conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, Finset.sum_range_succ]
      have h1 : (projectiveLength q (r - 2) : ℝ) ≤ ((r - 2 : ℕ) : ℝ) * (q : ℝ) ^ (r - 3) :=
        projectiveLength_le_mul_pow hq (by omega)
      have h2 : ((r - 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 2
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (r - 3))
      have hcast : (projectiveLength q (r - 1) : ℝ) =
          (projectiveLength q (r - 2) : ℝ) + (q : ℝ) ^ (r - 2) := by exact_mod_cast hsplit
      have h4 : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by positivity
      linarith
    have hproj_nonneg : 0 ≤ (projectiveLength q (r - 1) : ℝ) - ((r - 1 : ℕ) : ℝ) := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (projectiveLength q (r - 1) : ℝ) := by
        exact_mod_cast le_projectiveLength hq (r - 1)
      linarith
    have hmul : (n : ℝ) * a (r - 2) ≤
        (1 + (r : ℝ) / (q : ℝ) ^ (r - 1)) *
          ((q : ℝ) ^ (r - 2) + (r : ℝ) * (q : ℝ) ^ (r - 3)) := by
      have hrew : (n : ℝ) * a (r - 2) =
          ((n : ℝ) / ((n : ℝ) - ((r - 1 : ℕ) : ℝ))) *
            ((projectiveLength q (r - 1) : ℝ) - ((r - 1 : ℕ) : ℝ)) := by
        dsimp [a]; rw [hidx]; ring
      rw [hrew]
      exact mul_le_mul hrat hproj hproj_nonneg (by positivity)
    have hexp :
        (1 + (r : ℝ) / (q : ℝ) ^ (r - 1)) *
          ((q : ℝ) ^ (r - 2) + (r : ℝ) * (q : ℝ) ^ (r - 3)) ≤
        (q : ℝ) ^ (r - 2) + (2 * (r : ℝ) + (r : ℝ) ^ 2) * (q : ℝ) ^ (r - 3) := by
      have hpow_le : (q : ℝ) ≤ (q : ℝ) ^ (r - 1) := by
        conv_lhs => rw [← pow_one (q : ℝ)]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      have hdiv1 : (r : ℝ) / (q : ℝ) ^ (r - 1) ≤ (r : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hq_pos hpow_le
      have hdiv2 : (r : ℝ) / (q : ℝ) ^ (r - 1) ≤ (r : ℝ) :=
        div_le_self (by positivity) (one_le_pow₀ (by linarith))
      have hq_split : (q : ℝ) ^ (r - 2) = (q : ℝ) * (q : ℝ) ^ (r - 3) := by
        conv_lhs => rw [show r - 2 = (r - 3) + 1 by omega, pow_succ']
      have hterm1 :
          ((r : ℝ) / (q : ℝ) ^ (r - 1)) * (q : ℝ) ^ (r - 2) ≤ (r : ℝ) * (q : ℝ) ^ (r - 3) := by
        calc ((r : ℝ) / (q : ℝ) ^ (r - 1)) * (q : ℝ) ^ (r - 2)
            ≤ ((r : ℝ) / (q : ℝ)) * ((q : ℝ) * (q : ℝ) ^ (r - 3)) := by
              rw [← hq_split]; exact mul_le_mul_of_nonneg_right hdiv1 (by positivity)
          _ = (r : ℝ) * (q : ℝ) ^ (r - 3) := by rw [← mul_assoc, div_mul_cancel₀ _ hq_pos.ne']
      have hterm2 :
          ((r : ℝ) / (q : ℝ) ^ (r - 1)) * ((r : ℝ) * (q : ℝ) ^ (r - 3)) ≤
            ((r : ℝ) ^ 2) * (q : ℝ) ^ (r - 3) := by
        calc ((r : ℝ) / (q : ℝ) ^ (r - 1)) * ((r : ℝ) * (q : ℝ) ^ (r - 3))
            ≤ (r : ℝ) * ((r : ℝ) * (q : ℝ) ^ (r - 3)) :=
              mul_le_mul_of_nonneg_right hdiv2 (by positivity)
          _ = ((r : ℝ) ^ 2) * (q : ℝ) ^ (r - 3) := by ring
      linarith
    rw [show ((n : ℝ) / (r : ℝ)) * a (r - 2) = ((n : ℝ) * a (r - 2)) / (r : ℝ) by ring]
    calc ((n : ℝ) * a (r - 2)) / (r : ℝ)
        ≤ ((q : ℝ) ^ (r - 2) + (2 * (r : ℝ) + (r : ℝ) ^ 2) * (q : ℝ) ^ (r - 3)) / (r : ℝ) :=
          div_le_div_of_nonneg_right (hmul.trans hexp) hr_pos.le
      _ = (1 / (r : ℝ)) * (q : ℝ) ^ (r - 2) + ((r : ℝ) + 2) * (q : ℝ) ^ (r - 3) := by
          field_simp; ring
  have hsum_step :
      hammingExpectedReadsFormula q r - mdsLowerBound n (n - r) ≤
        ∑ l ∈ Finset.Icc 1 r, (((n : ℝ) / (l : ℝ)) * ∑ i ∈ Finset.range (l - 1), a i) := by
    rw [hammingExpectedReadsFormula_sub_mdsLowerBound_eq_sum hq]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hlr⟩
    have hbounds := one_sub_prod_one_sub_bounds (m := l - 1) (a := a)
      (fun i hi ↦ (hammingFactor_bounds hq (by have := Finset.mem_range.mp hi; omega)).1)
      (fun i hi ↦ (hammingFactor_bounds hq (by have := Finset.mem_range.mp hi; omega)).2)
    exact mul_le_mul_of_nonneg_left hbounds.2 (by positivity)
  have hsplit_Icc :
      ∑ l ∈ Finset.Icc 1 r, (((n : ℝ) / (l : ℝ)) * ∑ i ∈ Finset.range (l - 1), a i) =
        (∑ l ∈ Finset.Icc 1 (r - 1), (((n : ℝ) / (l : ℝ)) * ∑ i ∈ Finset.range (l - 1), a i)) +
          (((n : ℝ) / (r : ℝ)) * ∑ i ∈ Finset.range (r - 1), a i) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    simp [show (r - 1) + 1 = r by omega]
  have hfirst_part :
      ∑ l ∈ Finset.Icc 1 (r - 1), (((n : ℝ) / (l : ℝ)) * ∑ i ∈ Finset.range (l - 1), a i) ≤
        2 * ((r : ℝ) ^ 4) * (q : ℝ) ^ (r - 3) := by
    calc ∑ l ∈ Finset.Icc 1 (r - 1), (((n : ℝ) / (l : ℝ)) * ∑ i ∈ Finset.range (l - 1), a i)
        ≤ ∑ _l ∈ Finset.Icc 1 (r - 1), 2 * ((r : ℝ) ^ 3) * (q : ℝ) ^ (r - 3) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          rcases Finset.mem_Icc.mp hl with ⟨hl1, hlr1⟩
          have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
          have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (l - 1), a i :=
            Finset.sum_nonneg fun i hi ↦
              (hammingFactor_bounds hq (by have := Finset.mem_range.mp hi; omega)).1
          have hdiv_l : ((n : ℝ) / (l : ℝ)) * ∑ i ∈ Finset.range (l - 1), a i ≤
              ∑ i ∈ Finset.range (l - 1), ((n : ℝ) * a i) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hl_ge1) hsum_nonneg
          exact hdiv_l.trans (hsum_low (l - 1) (by omega))
      _ ≤ (r : ℝ) * (2 * ((r : ℝ) ^ 3) * (q : ℝ) ^ (r - 3)) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : (r - 1) + 1 - 1 ≤ r)
      _ = 2 * ((r : ℝ) ^ 4) * (q : ℝ) ^ (r - 3) := by ring
  have hsecond_part :
      ((n : ℝ) / (r : ℝ)) * ∑ i ∈ Finset.range (r - 1), a i ≤
        (1 / (r : ℝ)) * (q : ℝ) ^ (r - 2) +
          (2 * (r : ℝ) ^ 3 + (r : ℝ) + 2) * (q : ℝ) ^ (r - 3) := by
    have hrange :
        ((n : ℝ) / (r : ℝ)) * ∑ i ∈ Finset.range (r - 1), a i =
          (((n : ℝ) / (r : ℝ)) * ∑ i ∈ Finset.range (r - 2), a i) +
            ((n : ℝ) / (r : ℝ)) * a (r - 2) := by
      conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, Finset.sum_range_succ, mul_add]
    have hlow_r :
        ((n : ℝ) / (r : ℝ)) * ∑ i ∈ Finset.range (r - 2), a i ≤
          2 * ((r : ℝ) ^ 3) * (q : ℝ) ^ (r - 3) := by
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by
        have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (r - 2), a i :=
        Finset.sum_nonneg fun i hi ↦
          (hammingFactor_bounds hq (by have := Finset.mem_range.mp hi; omega)).1
      calc ((n : ℝ) / (r : ℝ)) * ∑ i ∈ Finset.range (r - 2), a i
          ≤ (n : ℝ) * ∑ i ∈ Finset.range (r - 2), a i :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) hr_ge1) hsum_nonneg
        _ = ∑ i ∈ Finset.range (r - 2), ((n : ℝ) * a i) := Finset.mul_sum _ _ _
        _ ≤ 2 * ((r : ℝ) ^ 3) * (q : ℝ) ^ (r - 3) := hsum_low (r - 2) le_rfl
    rw [hrange]
    linarith
  have hharm_ge_one : (1 : ℝ) ≤ (harmonic r : ℝ) := one_le_harmonic (by omega)
  have hcoeff : 1 / (r : ℝ) ≤ (harmonic r : ℝ) - ((r : ℝ) - 1) / (r : ℝ) := by
    have hsplit : ((r : ℝ) - 1) / (r : ℝ) = 1 - 1 / (r : ℝ) := by rw [sub_div, div_self hr_pos.ne']
    linarith
  have hlead :
      (1 / (r : ℝ)) * (q : ℝ) ^ (r - 2) ≤
        ((harmonic r : ℝ) - ((r : ℝ) - 1) / (r : ℝ)) * (q : ℝ) ^ (r - 2) :=
    mul_le_mul_of_nonneg_right hcoeff (by positivity)
  linarith

/-- For fixed redundancy
$r \ge 2$, there exists an $O(q^{r-3})$ remainder $E(q)$ as $q \to \infty$ such that for all
$q \ge 2$,
$\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, n - r]_q \le
  \left(H_r - \frac{r - 1}{r}\right) q^{r - 2} + E(q)$. -/
theorem exists_isBigO_hammingExpectedReadsFormula_sub_mdsLowerBound_le
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ E : ℕ → ℝ,
      (E =O[atTop] (fun q : ℕ ↦ ((q : ℝ) ^ r) / ((q : ℝ) ^ 3))) ∧
      ∀ ⦃q : ℕ⦄, 2 ≤ q →
        hammingExpectedReadsFormula q r -
          mdsLowerBound (projectiveLength q r) (projectiveLength q r - r) ≤
        ((harmonic r : ℝ) - ((r : ℝ) - 1) / (r : ℝ)) * (((q : ℝ) ^ r) / ((q : ℝ) ^ 2)) + E q := by
  refine ⟨fun q ↦ (2 * (r : ℝ) ^ 4 + 2 * (r : ℝ) ^ 3 + (r : ℝ) + 2) *
      (((q : ℝ) ^ r) / ((q : ℝ) ^ 3)),
    (isBigO_refl _ _).const_mul_left _, fun q hq ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr3
  · rw [hammingExpectedReadsFormula_sub_mdsLowerBound_eq_sum hq]
    have hsum_zero : ∑ l ∈ Finset.Icc (1 : ℕ) 2, ((projectiveLength q 2 : ℝ) / (l : ℝ)) *
        (1 - ∏ i ∈ Finset.range (l - 1),
          (1 - ((projectiveLength q (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) /
            ((projectiveLength q 2 : ℝ) - ((i + 1 : ℕ) : ℝ)))) = 0 := by
      rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
      simp [projectiveLength_one q hq]
    have hharm2 : (harmonic 2 : ℝ) - (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = 1 := by
      norm_num [harmonic, Finset.sum_range_succ]
    rw [hsum_zero, hharm2]; positivity
  · exact hammingExpectedReadsFormula_sub_mdsLowerBound_le_of_three_le hq hr3

/-- For fixed redundancy $r \ge 2$, the difference between the $q$-ary Hamming code expected reads
formula and the MDS lower bound is $O(q^{r - 2})$ as $q \to \infty$. -/
theorem isBigO_hammingExpectedReadsFormula_sub_mdsLowerBound
    {r : ℕ} (hr : 2 ≤ r) :
    (fun q : ℕ ↦
      hammingExpectedReadsFormula q r -
        mdsLowerBound (projectiveLength q r) (projectiveLength q r - r)) =O[atTop]
      (fun q : ℕ ↦ (q : ℝ) ^ (r - 2)) := by
  rcases exists_isBigO_hammingExpectedReadsFormula_sub_mdsLowerBound_le hr with ⟨E, hE, hle⟩
  have hpow : (fun q : ℕ ↦ ((q : ℝ) ^ r) / ((q : ℝ) ^ 3)) =O[atTop]
      (fun q : ℕ ↦ (q : ℝ) ^ (r - 2)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hsplit : (q : ℝ) ^ r = (q : ℝ) ^ (r - 2) * (q : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hr]
    have hpow3 : (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) ^ 2 := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), one_mul, hsplit, hpow3,
      mul_div_mul_right _ _ (by positivity)]
    exact div_le_self (by positivity) (by linarith)
  have hE' : E =O[atTop] (fun q : ℕ ↦ (q : ℝ) ^ (r - 2)) := hE.trans hpow
  have hlead :
      (fun q : ℕ ↦ ((harmonic r : ℝ) - ((r : ℝ) - 1) / (r : ℝ)) *
        (((q : ℝ) ^ r) / ((q : ℝ) ^ 2))) =O[atTop]
      (fun q : ℕ ↦ (q : ℝ) ^ (r - 2)) := by
    refine (IsBigO.of_bound 1 ?_).const_mul_left _
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hsplit : (q : ℝ) ^ r = (q : ℝ) ^ (r - 2) * (q : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hr]
    rw [hsplit, mul_div_cancel_right₀ _ (by positivity), one_mul]
  have hR := hlead.add hE'
  have hle_bigO :
      (fun q : ℕ ↦
        hammingExpectedReadsFormula q r -
          mdsLowerBound (projectiveLength q r) (projectiveLength q r - r)) =O[atTop]
      (fun q : ℕ ↦
        ((harmonic r : ℝ) - ((r : ℝ) - 1) / (r : ℝ)) *
          (((q : ℝ) ^ r) / ((q : ℝ) ^ 2)) + E q) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    have h0 : 0 ≤ hammingExpectedReadsFormula q r -
        mdsLowerBound (projectiveLength q r) (projectiveLength q r - r) :=
      sub_nonneg.mpr (mdsLowerBound_le_hammingExpectedReadsFormula hq)
    have h1 := hle hq
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1.trans (le_abs_self _)
  exact hle_bigO.trans hR

private lemma pow_pred_div_two_le_mdsLowerBound {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    (q : ℝ) ^ (r - 1) / 2 ≤
      mdsLowerBound (projectiveLength q r) (projectiveLength q r - r) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlen : (r - 1) + q ^ (r - 1) ≤ projectiveLength q r :=
    add_pow_pred_le_projectiveLength hq (by omega)
  have hpow_ge2 : (2 : ℝ) ≤ (q : ℝ) ^ (r - 1) := by
    calc (2 : ℝ) ≤ (q : ℝ) ^ 1 := by simp [hq_real]
      _ ≤ (q : ℝ) ^ (r - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h1 : q ^ (r - 1) - 1 ≤ projectiveLength q r - r := by omega
  have h2 : ((q ^ (r - 1) - 1 : ℕ) : ℝ) ≤ ((projectiveLength q r - r : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h3 : ((q ^ (r - 1) - 1 : ℕ) : ℝ) = (q : ℝ) ^ (r - 1) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one]
  rw [mdsLowerBound_eq_add_sum (Nat.sub_le _ _)]
  have hsum : 0 ≤ ∑ i ∈ Finset.range (projectiveLength q r - r),
      (i : ℝ) / ((projectiveLength q r : ℝ) - (i : ℝ)) := by
    refine Finset.sum_nonneg fun i hi ↦ div_nonneg (Nat.cast_nonneg i) ?_
    have : i < projectiveLength q r := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.sub_le _ _)
    have : (i : ℝ) < (projectiveLength q r : ℝ) := by exact_mod_cast this
    linarith
  linarith

/-- For fixed redundancy $r \ge 2$,
the ratio of the $q$-ary Hamming code expected reads formula to the MDS lower bound converges to
$1$ as $q \to \infty$. -/
theorem tendsto_hammingExpectedReadsFormula_div_mdsLowerBound
    {r : ℕ} (hr : 2 ≤ r) :
    Tendsto
      (fun q : ℕ ↦
        hammingExpectedReadsFormula q r /
          mdsLowerBound (projectiveLength q r) (projectiveLength q r - r))
      atTop (𝓝 1) := by
  have h_inv_mds :
      (fun q : ℕ ↦ 1 / mdsLowerBound (projectiveLength q r) (projectiveLength q r - r)) =O[atTop]
        (fun q : ℕ ↦ 1 / ((q : ℝ) ^ (r - 1))) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hmds := pow_pred_div_two_le_mdsLowerBound hq hr
    have hq_pos : 0 < (q : ℝ) ^ (r - 1) / 2 := by positivity
    have hmds_pos : 0 < mdsLowerBound (projectiveLength q r) (projectiveLength q r - r) :=
      hq_pos.trans_le hmds
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hmds_pos),
      abs_of_pos (by positivity)]
    calc 1 / mdsLowerBound (projectiveLength q r) (projectiveLength q r - r)
        ≤ 1 / ((q : ℝ) ^ (r - 1) / 2) := div_le_div_of_nonneg_left zero_le_one hq_pos hmds
      _ = 2 * (1 / (q : ℝ) ^ (r - 1)) := by ring
  have h_prod :
      (fun q : ℕ ↦
        (hammingExpectedReadsFormula q r -
          mdsLowerBound (projectiveLength q r) (projectiveLength q r - r)) *
        (1 / mdsLowerBound (projectiveLength q r) (projectiveLength q r - r))) =O[atTop]
      (fun q : ℕ ↦ 1 / (q : ℝ)) := by
    refine ((isBigO_hammingExpectedReadsFormula_sub_mdsLowerBound hr).mul h_inv_mds).trans
      (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hpow : (q : ℝ) ^ (r - 1) = (q : ℝ) ^ (r - 2) * (q : ℝ) := by
      conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
    rw [hpow, one_mul, show (q : ℝ) ^ (r - 2) * (1 / ((q : ℝ) ^ (r - 2) * (q : ℝ))) =
      1 / (q : ℝ) by field_simp]
  have h_zero := h_prod.trans_tendsto tendsto_one_div_atTop_nhds_zero_nat
  have h_one : Tendsto
      (fun q : ℕ ↦ 1 + (hammingExpectedReadsFormula q r -
        mdsLowerBound (projectiveLength q r) (projectiveLength q r - r)) *
        (1 / mdsLowerBound (projectiveLength q r) (projectiveLength q r - r)))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.add h_zero
  refine h_one.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hmds := pow_pred_div_two_le_mdsLowerBound hq hr
  have hq_pos : 0 < (q : ℝ) ^ (r - 1) / 2 := by positivity
  have hne : mdsLowerBound (projectiveLength q r) (projectiveLength q r - r) ≠ 0 := by linarith
  field_simp; ring

/-! ### Section VI, Proposition 6: binary Hamming codes ($q = 2$, $r \to \infty$) and erratum -/

private lemma sum_Icc_one_eq_add_Icc_two {r : ℕ} (hr : 1 ≤ r) (f : ℕ → ℝ) :
    ∑ l ∈ Finset.Icc 1 r, f l = f 1 + ∑ l ∈ Finset.Icc 2 r, f l := by
  have h1 : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
  rw [← Finset.add_sum_erase _ _ h1, add_right_inj]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext l; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

/-- For the binary Hamming code of redundancy $r \ge 1$ and length $n = 2^r - 1$, the difference
between the expected number of reads and the MDS lower bound is at most $(H_r - 1) n$. -/
theorem hammingExpectedReadsFormula_two_sub_mdsLowerBound_le
    {r : ℕ} (hr : 1 ≤ r) :
    hammingExpectedReadsFormula 2 r -
      mdsLowerBound (projectiveLength 2 r) (projectiveLength 2 r - r) ≤
    ((harmonic r : ℝ) - 1) * (projectiveLength 2 r : ℝ) := by
  rw [hammingExpectedReadsFormula_sub_mdsLowerBound_eq_sum le_rfl, harmonic_eq_sum_Icc,
    sum_Icc_one_eq_add_Icc_two hr, sum_Icc_one_eq_add_Icc_two hr]
  simp only [Nat.cast_one, div_one, Nat.sub_self, Finset.range_zero, Finset.prod_empty,
    sub_self, mul_zero, zero_add, add_sub_cancel_left, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  rcases Finset.mem_Icc.mp hl with ⟨hl2, hlr⟩
  have hbounds := one_sub_prod_one_sub_bounds (m := l - 1)
    (a := fun i ↦ ((projectiveLength 2 (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) /
      ((projectiveLength 2 r : ℝ) - ((i + 1 : ℕ) : ℝ)))
    (fun i hi ↦ (hammingFactor_bounds le_rfl (by have := Finset.mem_range.mp hi; omega)).1)
    (fun i hi ↦ (hammingFactor_bounds le_rfl (by have := Finset.mem_range.mp hi; omega)).2)
  calc ((projectiveLength 2 r : ℝ) / (l : ℝ)) *
      (1 - ∏ i ∈ Finset.range (l - 1),
        (1 - ((projectiveLength 2 (i + 1) : ℝ) - ((i + 1 : ℕ) : ℝ)) /
          ((projectiveLength 2 r : ℝ) - ((i + 1 : ℕ) : ℝ))))
      ≤ ((projectiveLength 2 r : ℝ) / (l : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hbounds.1.2 (by positivity)
    _ = (1 / (l : ℝ)) * (projectiveLength 2 r : ℝ) := by ring

private lemma harmonic_add_sub_harmonic (a d : ℕ) :
    (harmonic (a + d) : ℝ) - (harmonic a : ℝ) =
      ∑ i ∈ Finset.range d, 1 / (((a + i + 1 : ℕ) : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Finset.sum_range_succ, ← ih, one_div]; ring

private lemma one_half_le_harmonic_two_pow_succ_sub_one_sub (m : ℕ) :
    (1 / 2 : ℝ) ≤ (harmonic (2 ^ (m + 1) - 1) : ℝ) - (harmonic (2 ^ m - 1) : ℝ) := by
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have hadd : (2 ^ m - 1) + 2 ^ m = 2 ^ (m + 1) - 1 := by rw [pow_succ]; omega
  rw [← hadd, harmonic_add_sub_harmonic (2 ^ m - 1) (2 ^ m)]
  calc (1 / 2 : ℝ) = ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
        push_cast; rw [pow_succ]; have : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
    _ = ∑ _i ∈ Finset.range (2 ^ m), (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by simp
    _ ≤ ∑ i ∈ Finset.range (2 ^ m), (1 / (((2 ^ m - 1 + i + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hil : i < 2 ^ m := Finset.mem_range.mp hi
      have hle : (2 ^ m - 1) + i + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)

private lemma add_one_div_two_le_harmonic_two_pow_sub_one {r : ℕ} (hr : 1 ≤ r) :
    ((r : ℝ) + 1) / 2 ≤ (harmonic (2 ^ r - 1) : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [harmonic]
  | succ m _hm ih =>
    have hstep := one_half_le_harmonic_two_pow_succ_sub_one_sub m
    push_cast; linarith

private lemma harmonic_le_div_five_add {r : ℕ} (hr : 4 ≤ r) :
    (harmonic r : ℝ) ≤ (r : ℝ) / 5 + 3 / 2 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [harmonic, Finset.sum_range_succ]
  | succ m hm ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have hm5 : (5 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
    have hinv : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ 1 / 5 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hm5
    push_cast at hinv ⊢; linarith

/-- For all $r \ge 4$, the harmonic difference $H_{2^r - 1} - H_r$ is at least $1$. -/
theorem one_le_harmonic_two_pow_sub_one_sub_harmonic
    {r : ℕ} (hr : 4 ≤ r) :
    1 ≤ (harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [harmonic, Finset.sum_range_succ]
  | succ m _hm ih =>
    have hstep := one_half_le_harmonic_two_pow_succ_sub_one_sub m
    have hsucc : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
    have hinv : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ m + 1))
    rw [hsucc]; linarith

/-- There exists an $O(2^{r-1})$
remainder $E(r)$ as $r \to \infty$ such that for all $r \ge 1$, the binary Hamming code of
redundancy $r$ and length $n = 2^r - 1$ satisfies
$\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, n - r]_2 \le
  (H_{2^r - 1} - H_r - 1) 2^r + E(r)$. -/
theorem exists_isBigO_hammingExpectedReadsFormula_two_sub_mdsLowerBound_le :
    ∃ E : ℕ → ℝ,
      (E =O[atTop] (fun r : ℕ ↦ (2 : ℝ) ^ (r - 1))) ∧
      ∀ ⦃r : ℕ⦄, 1 ≤ r →
        hammingExpectedReadsFormula 2 r -
          mdsLowerBound (projectiveLength 2 r) (projectiveLength 2 r - r) ≤
        ((harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ) - 1) * (2 : ℝ) ^ r + E r := by
  refine ⟨fun r ↦ max 0 ((2 * (harmonic r : ℝ) - (harmonic (2 ^ r - 1) : ℝ)) * (2 : ℝ) ^ r),
    ?_, fun r hr ↦ ?_⟩
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 25] with r hr
    have hlow := add_one_div_two_le_harmonic_two_pow_sub_one (by omega : 1 ≤ r)
    have hup := harmonic_le_div_five_add (by omega : 4 ≤ r)
    have hr_real : (25 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hle : (2 * (harmonic r : ℝ) - (harmonic (2 ^ r - 1) : ℝ)) * (2 : ℝ) ^ r ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [max_eq_left hle, norm_zero]
    positivity
  · have hbound := hammingExpectedReadsFormula_two_sub_mdsLowerBound_le hr
    have hharm_ge1 : (1 : ℝ) ≤ (harmonic r : ℝ) := one_le_harmonic hr
    have hlen_le : (projectiveLength 2 r : ℝ) ≤ (2 : ℝ) ^ r := by
      rw [projectiveLength_two]
      exact_mod_cast Nat.sub_le (2 ^ r) 1
    have hmul : ((harmonic r : ℝ) - 1) * (projectiveLength 2 r : ℝ) ≤
        ((harmonic r : ℝ) - 1) * (2 : ℝ) ^ r :=
      mul_le_mul_of_nonneg_left hlen_le (by linarith)
    have hmax := le_max_right 0
      ((2 * (harmonic r : ℝ) - (harmonic (2 ^ r - 1) : ℝ)) * (2 : ℝ) ^ r)
    linarith

private lemma harmonic_le_harmonic_add_div (m r : ℕ) (hm : 1 ≤ m) (hmr : m ≤ r) :
    (harmonic r : ℝ) ≤ (harmonic m : ℝ) + (r : ℝ) / (m : ℝ) := by
  have hadd : m + (r - m) = r := Nat.add_sub_of_le hmr
  have hdiff := harmonic_add_sub_harmonic m (r - m)
  rw [hadd] at hdiff
  have hsum : ∑ i ∈ Finset.range (r - m), 1 / (((m + i + 1 : ℕ) : ℝ)) ≤ (r : ℝ) / (m : ℝ) := by
    calc ∑ i ∈ Finset.range (r - m), 1 / (((m + i + 1 : ℕ) : ℝ))
        ≤ ∑ _i ∈ Finset.range (r - m), 1 / (m : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hle : (m : ℝ) ≤ ((m + i + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m ≤ m + i + 1)
          exact one_div_le_one_div_of_le hm_pos hle
      _ = ((r - m : ℕ) : ℝ) * (1 / (m : ℝ)) := by simp
      _ ≤ (r : ℝ) * (1 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le r m) (by positivity)
      _ = (r : ℝ) / (m : ℝ) := by ring
  linarith

private lemma tendsto_harmonic_div_id :
    Tendsto (fun r : ℕ ↦ (harmonic r : ℝ) / (r : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set m := ⌈2 / ε⌉₊ + 1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_gt : 2 / ε < (m : ℝ) := by
    refine (Nat.le_ceil (2 / ε)).trans_lt ?_
    dsimp [m]; push_cast; linarith
  have h1m : 1 / (m : ℝ) < ε / 2 := by
    have := (div_lt_iff₀ hε).mp hm_gt
    rw [div_lt_iff₀ hm_pos]; linarith
  set N := max m (⌈2 * (harmonic m : ℝ) / ε⌉₊ + 1)
  refine ⟨N, fun r hr ↦ ?_⟩
  have hmr : m ≤ r := (le_max_left _ _).trans hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hm_pos (by exact_mod_cast hmr)
  have hr_gt : 2 * (harmonic m : ℝ) / ε < (r : ℝ) := by
    have hN : ⌈2 * (harmonic m : ℝ) / ε⌉₊ + 1 ≤ r := (le_max_right _ _).trans hr
    have : ((⌈2 * (harmonic m : ℝ) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hN
    push_cast at this
    exact (Nat.le_ceil _).trans_lt (by linarith)
  have hhm_div : (harmonic m : ℝ) / (r : ℝ) < ε / 2 := by
    have := (div_lt_iff₀ hε).mp hr_gt
    rw [div_lt_iff₀ hr_pos]; linarith
  have hbound := harmonic_le_harmonic_add_div m r hm1 hmr
  have hdiv : (harmonic r : ℝ) / (r : ℝ) ≤ (harmonic m : ℝ) / (r : ℝ) + 1 / (m : ℝ) := by
    calc (harmonic r : ℝ) / (r : ℝ)
        ≤ ((harmonic m : ℝ) + (r : ℝ) / (m : ℝ)) / (r : ℝ) :=
          div_le_div_of_nonneg_right hbound hr_pos.le
      _ = (harmonic m : ℝ) / (r : ℝ) + 1 / (m : ℝ) := by
          rw [add_div, div_right_comm, div_self hr_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (harmonic_nonneg r) hr_pos.le)]
  linarith

/-- For the binary Hamming code ($q = 2$, length $n = 2^r - 1$), the ratio of the expected number
of reads to the MDS lower bound $\widehat{\mathbb{E}}[2^r - 1, 2^r - 1 - r]_2$ converges to $1$
as $r \to \infty$. -/
theorem tendsto_hammingExpectedReadsFormula_two_div_mdsLowerBound :
    Tendsto
      (fun r : ℕ ↦
        hammingExpectedReadsFormula 2 r /
          mdsLowerBound (projectiveLength 2 r) (projectiveLength 2 r - r))
      atTop (𝓝 1) := by
  have hmds_eq : ∀ r : ℕ,
      mdsLowerBound (projectiveLength 2 r) (projectiveLength 2 r - r) =
        (projectiveLength 2 r : ℝ) * ((harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ)) := fun r ↦ by
    rw [mdsLowerBound_def, Nat.sub_sub_self (le_projectiveLength le_rfl r), projectiveLength_two]
  have h_up : Tendsto (fun r : ℕ ↦ 1 + 4 * ((harmonic r : ℝ) / (r : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_harmonic_div_id.const_mul 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with r hr
    have hdiff := one_le_harmonic_two_pow_sub_one_sub_harmonic hr
    have hn_pos : (0 : ℝ) < (projectiveLength 2 r : ℝ) := by
      have : 1 ≤ projectiveLength 2 r := (by omega : 1 ≤ r).trans (le_projectiveLength le_rfl r)
      exact_mod_cast this
    have hmds_pos : 0 < mdsLowerBound (projectiveLength 2 r) (projectiveLength 2 r - r) := by
      rw [hmds_eq r]; exact mul_pos hn_pos (by linarith)
    rw [one_le_div hmds_pos]
    exact mdsLowerBound_le_hammingExpectedReadsFormula le_rfl
  · filter_upwards [eventually_ge_atTop 20] with r hr
    have hr1 : 1 ≤ r := by omega
    have hr4 : 4 ≤ r := by omega
    have hr_real : (20 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hlow := add_one_div_two_le_harmonic_two_pow_sub_one hr1
    have hup_harm := harmonic_le_div_five_add hr4
    have hden_ge : (r : ℝ) / 4 ≤ (harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ) := by linarith
    have hden_pos : 0 < (harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (projectiveLength 2 r : ℝ) := by
      have : 1 ≤ projectiveLength 2 r := hr1.trans (le_projectiveLength le_rfl r)
      exact_mod_cast this
    have hmds_pos : 0 < mdsLowerBound (projectiveLength 2 r) (projectiveLength 2 r - r) := by
      rw [hmds_eq r]; exact mul_pos hn_pos hden_pos
    have hbound := hammingExpectedReadsFormula_two_sub_mdsLowerBound_le hr1
    have hdiv_le :
        hammingExpectedReadsFormula 2 r /
          mdsLowerBound (projectiveLength 2 r) (projectiveLength 2 r - r) ≤
        1 + ((harmonic r : ℝ) - 1) / ((harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ)) := by
      rw [div_le_iff₀ hmds_pos, add_mul, one_mul]
      have hcancel :
          (((harmonic r : ℝ) - 1) / ((harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ))) *
            mdsLowerBound (projectiveLength 2 r) (projectiveLength 2 r - r) =
          ((harmonic r : ℝ) - 1) * (projectiveLength 2 r : ℝ) := by
        rw [hmds_eq r]
        field_simp
      linarith
    have hfrac_le :
        ((harmonic r : ℝ) - 1) / ((harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ)) ≤
          4 * ((harmonic r : ℝ) / (r : ℝ)) := by
      calc ((harmonic r : ℝ) - 1) / ((harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ))
          ≤ (harmonic r : ℝ) / ((harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) hden_pos.le
        _ ≤ (harmonic r : ℝ) / ((r : ℝ) / 4) :=
            div_le_div_of_nonneg_left (harmonic_nonneg r) (by linarith) hden_ge
        _ = 4 * ((harmonic r : ℝ) / (r : ℝ)) := by ring
    linarith

/-- At $r = 3$ (the $[7, 4]_2$ binary Hamming code, which satisfies the paper's standing assumption
$2 \le k \le n$), $H_{2^3 - 1} - H_3 = 319 / 420 < 1$, and
$H_{2^3 - 1} - H_3 < \mathbb{E}[\mathcal{C}] / \widehat{\mathbb{E}}[7, 4]_2$. -/
theorem harmonic_two_pow_three_sub_one_sub_harmonic_three_lt_one :
    (harmonic (2 ^ 3 - 1) : ℝ) - (harmonic 3 : ℝ) = 319 / 420 ∧
      (319 / 420 : ℝ) < 1 ∧
      (harmonic (2 ^ 3 - 1) : ℝ) - (harmonic 3 : ℝ) <
        hammingExpectedReadsFormula 2 3 /
          mdsLowerBound (projectiveLength 2 3) (projectiveLength 2 3 - 3) := by
  have h1 : (harmonic (2 ^ 3 - 1) : ℝ) - (harmonic 3 : ℝ) = 319 / 420 := by
    norm_num [harmonic, Finset.sum_range_succ]
  refine ⟨h1, by norm_num, ?_⟩
  rw [h1, hammingExpectedReadsFormula_def, mdsLowerBound_def, projectiveLength_def]
  norm_num [harmonic, Finset.sum_range_succ, Finset.sum_Icc_succ_top,
    Finset.prod_range_succ, Nat.factorial, Nat.choose]

/-- The asymptotic ratio $\lim_{m \to \infty} \mathbb{E}[\mathcal{C}_m] /
\widehat{\mathbb{E}}[2^m - 1, 2^m - 1 - m]_2$ equals $1$, and for all $r \ge 4$,
$1 \le H_{2^r - 1} - H_r$. -/
theorem tendsto_hammingExpectedReadsFormula_two_div_mdsLowerBound_and_one_le :
    Tendsto
      (fun m : ℕ ↦
        hammingExpectedReadsFormula 2 m /
          mdsLowerBound (projectiveLength 2 m) (projectiveLength 2 m - m))
      atTop (𝓝 1) ∧
    ∀ ⦃r : ℕ⦄, 4 ≤ r →
      1 ≤ (harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ) :=
  ⟨tendsto_hammingExpectedReadsFormula_two_div_mdsLowerBound,
    fun _ hr ↦ one_le_harmonic_two_pow_sub_one_sub_harmonic hr⟩

end Papers.arxiv_2507_20639
