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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Asymptotic Estimates and Comparisons for the Coverage Depth Problem

This module formalizes the closed-form expectation formulas, the asymptotic limits of the MDS
coverage-depth lower bound, and the asymptotic comparisons for simplex codes from Section II and
Section VI of Bertuzzo, Ravagnani, and Yaakobi, *"The Coverage Depth Problem in DNA Storage Over
Small Alphabets"* (`arXiv:2507.20639v1`).

## Main declarations

* `Papers.«arxiv-2507.20639».mdsLowerBound`: the coupon-collector / MDS lower bound
  $\widehat{\mathbb{E}}[n, k]_q = n (H_n - H_{n-k})$.
* `Papers.«arxiv-2507.20639».projectiveLength`: the projective length
  $n = (q^m - 1) / (q - 1)$ of a $q$-ary simplex or Hamming code.
* `Papers.«arxiv-2507.20639».simplexExpectedReadsFormula`: the closed-form expected number of
  reads $k + \sum_{i=1}^k \frac{q^{i-1} - 1}{q^k - q^{i-1}}$ for the $q$-ary simplex code of
  dimension $k$.
* `Papers.«arxiv-2507.20639».hammingExpectedReadsFormula`: the closed-form expected number of
  reads for the $q$-ary Hamming code of redundancy $r$.
* `Papers.«arxiv-2507.20639».tendsto_mdsLowerBound_div_floor_rate`: constant-rate asymptotic
  limit $\lim_{n \to \infty} \widehat{\mathbb{E}}[n, \lfloor n R \rfloor] / \lfloor n R \rfloor
  = \frac{1}{R} \log\left(\frac{1}{1 - R}\right)$ for $0 < R < 1$.
* `Papers.«arxiv-2507.20639».tendsto_mdsLowerBound_div_of_tendsto_zero`: vanishing-rate
  asymptotic limit $\lim_{i \to \infty} \widehat{\mathbb{E}}[n_i, k_i] / k_i = 1$ when
  $k_i / n_i \to 0$.
* `Papers.«arxiv-2507.20639».simplexExpectedReadsFormula_div_mdsLowerBound`,
  `Papers.«arxiv-2507.20639».isBigO_simplexExpectedReadsFormula_sub_mdsLowerBound`,
  `Papers.«arxiv-2507.20639».tendsto_simplexExpectedReadsFormula_sub_mdsLowerBound`,
  `Papers.«arxiv-2507.20639».tendsto_simplexExpectedReadsFormula_div_mdsLowerBound`:
  fixed-dimension large-alphabet comparison and limits for simplex codes as $q \to \infty$.
* `Papers.«arxiv-2507.20639».summable_one_div_pow_succ_sub_one`,
  `Papers.«arxiv-2507.20639».tendsto_simplexExpectedReadsFormula_sub_mdsLowerBound_atTop_dim`,
  `Papers.«arxiv-2507.20639».tendsto_simplexExpectedReadsFormula_div_mdsLowerBound_atTop_dim`:
  fixed-alphabet large-dimension limits for simplex codes as $k \to \infty$.

## Source correspondence

* Section II, Theorem 2 (`\label{thm_asintotic_MDS}`, `final_version_isit.tex:146-155`):
  `tendsto_mdsLowerBound_div_floor_rate`, `tendsto_mdsLowerBound_div_of_tendsto_zero`.
* Section III, Theorem 3 (`\label{thm_E_k_simplex}`, `final_version_isit.tex:174-179`):
  `projectiveLength`, `simplexExpectedReadsFormula`.
* Section V, Theorem 4 (`\label{thm_E_k_Hamming}`, `final_version_isit.tex:332-336`):
  `hammingExpectedReadsFormula`, `hammingExpectedReadsFormula_sub_mdsLowerBound`.
* Section VI, Notation 2 (`\label{MDS_bound_formula}`, `final_version_isit.tex:365-372`):
  `mdsLowerBound`, `mdsLowerBound_eq_sum`, `mdsLowerBound_eq_add_sum`.
* Section VI, Proposition 3 (`\label{prop3}`, `final_version_isit.tex:376-433`):
  `simplexExpectedReadsFormula_eq_add_sum_sub_sum`,
  `simplexExpectedReadsFormula_div_mdsLowerBound`,
  `isBigO_simplexExpectedReadsFormula_sub_mdsLowerBound`,
  `tendsto_simplexExpectedReadsFormula_sub_mdsLowerBound`,
  `tendsto_simplexExpectedReadsFormula_div_mdsLowerBound`.
* Section VI, Proposition 5 (`final_version_isit.tex:655-665`):
  `summable_one_div_pow_succ_sub_one`,
  `tendsto_simplexExpectedReadsFormula_sub_mdsLowerBound_atTop_dim`,
  `tendsto_simplexExpectedReadsFormula_div_mdsLowerBound_atTop_dim`.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2507_20639

/-! ### Closed-form formula definitions and algebraic identities -/

/-- The MDS lower bound $\widehat{\mathbb{E}}[n, k]_q = n (H_n - H_{n-k})$ for the expected number
of reads required to recover $k$ information strands from $n$ encoded strands. -/
noncomputable def mdsLowerBound (n k : ℕ) : ℝ :=
  (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ))

/-- Definitional expansion of `mdsLowerBound`. -/
lemma mdsLowerBound_def (n k : ℕ) :
    mdsLowerBound n k = (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  unfold mdsLowerBound
  rfl

@[simp]
lemma mdsLowerBound_zero_right (n : ℕ) : mdsLowerBound n 0 = 0 := by
  simp [mdsLowerBound]

@[simp]
lemma mdsLowerBound_zero_left (k : ℕ) : mdsLowerBound 0 k = 0 := by
  simp [mdsLowerBound]

private lemma harmonic_sub_eq_sum_range {n k : ℕ} (hkn : k ≤ n) :
    (harmonic n : ℝ) - (harmonic (n - k) : ℝ) =
      ∑ i ∈ Finset.range k, 1 / ((n : ℝ) - (i : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hharm : (harmonic (n - k) : ℝ) =
        (harmonic (n - (k + 1)) : ℝ) + 1 / ((n : ℝ) - (k : ℝ)) := by
      rw [hsub, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
      have hcast : (((n - (k + 1)) + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
        have hk1 : k + 1 ≤ n := hkn
        push_cast [Nat.cast_sub hk1]
        ring
      rw [hcast]
    rw [Finset.sum_range_succ, ← ih hkn', hharm]
    ring

/-- The MDS lower bound $n (H_n - H_{n-k})$ equals $\sum_{i=0}^{k-1} \frac{n}{n - i}$ for
$k \le n$. -/
theorem mdsLowerBound_eq_sum {n k : ℕ} (hkn : k ≤ n) :
    mdsLowerBound n k = ∑ i ∈ Finset.range k, (n : ℝ) / ((n : ℝ) - (i : ℝ)) := by
  rw [mdsLowerBound, harmonic_sub_eq_sum_range hkn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The MDS lower bound $n (H_n - H_{n-k})$ equals $k + \sum_{i=0}^{k-1} \frac{i}{n - i}$ for
$k \le n$. -/
theorem mdsLowerBound_eq_add_sum {n k : ℕ} (hkn : k ≤ n) :
    mdsLowerBound n k = (k : ℝ) + ∑ i ∈ Finset.range k, (i : ℝ) / ((n : ℝ) - (i : ℝ)) := by
  rw [mdsLowerBound_eq_sum hkn]
  have hterm : ∀ i ∈ Finset.range k,
      (n : ℝ) / ((n : ℝ) - (i : ℝ)) = 1 + (i : ℝ) / ((n : ℝ) - (i : ℝ)) := by
    intro i hi
    have hil : i < k := Finset.mem_range.mp hi
    have hin : (i : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hil hkn
    have hne : (n : ℝ) - (i : ℝ) ≠ 0 := sub_ne_zero.mpr hin.ne'
    rw [one_add_div hne, sub_add_cancel]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  simp

/-- The projective length $n = (q^m - 1) / (q - 1)$ of the $q$-ary simplex code of dimension $m$
or the $q$-ary Hamming code of redundancy $m$. -/
def projectiveLength (q m : ℕ) : ℕ :=
  (q ^ m - 1) / (q - 1)

/-- Definitional expansion of `projectiveLength`. -/
lemma projectiveLength_def (q m : ℕ) :
    projectiveLength q m = (q ^ m - 1) / (q - 1) := by
  unfold projectiveLength
  rfl

@[simp]
lemma projectiveLength_zero (q : ℕ) : projectiveLength q 0 = 0 := by
  simp [projectiveLength]

@[simp]
lemma projectiveLength_one (q : ℕ) (hq : 2 ≤ q) : projectiveLength q 1 = 1 := by
  rw [projectiveLength, pow_one]
  exact Nat.div_self (by omega)

@[simp]
lemma projectiveLength_two (m : ℕ) : projectiveLength 2 m = 2 ^ m - 1 := by
  simp [projectiveLength]

/-- For $q \ge 2$, `projectiveLength q m` equals the geometric sum $\sum_{i=0}^{m-1} q^i$. -/
lemma projectiveLength_eq_sum {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    projectiveLength q m = ∑ i ∈ Finset.range m, q ^ i := by
  have hmul : (∑ i ∈ Finset.range m, q ^ i) * (q - 1) = q ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        (∑ i ∈ Finset.range (m + 1), q ^ i) * (q - 1)
            = (∑ i ∈ Finset.range m, q ^ i) * (q - 1) + q ^ m * (q - 1) := by
              rw [Finset.sum_range_succ, add_mul]
        _ = (q ^ m - 1) + (q ^ (m + 1) - q ^ m) := by
              rw [ih, Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
        _ = q ^ (m + 1) - 1 := by
              have hq1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
              have hle : q ^ m ≤ q ^ (m + 1) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              omega
  rw [projectiveLength, ← hmul, Nat.mul_div_cancel _ (by omega)]

/-- Real-cast closed form `(projectiveLength q m : ℝ) = ((q : ℝ) ^ m - 1) / ((q : ℝ) - 1)` for
$q \ge 2$. -/
lemma projectiveLength_cast {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (projectiveLength q m : ℝ) = ((q : ℝ) ^ m - 1) / ((q : ℝ) - 1) := by
  rw [projectiveLength_eq_sum hq, Nat.cast_sum]
  simp only [Nat.cast_pow]
  have hne : (q : ℝ) ≠ 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  exact geom_sum_eq hne m

/-- Lower bound `m ≤ projectiveLength q m` for $q \ge 2$. -/
lemma le_projectiveLength {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    m ≤ projectiveLength q m := by
  rw [projectiveLength_eq_sum hq]
  calc
    m = ∑ _i ∈ Finset.range m, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range m, q ^ i := by
      refine Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i q (by omega)

/-- Lower bound `q ^ (m - 1) ≤ projectiveLength q m` for $q \ge 2$ and $m \ge 1$. -/
lemma pow_pred_le_projectiveLength {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    q ^ (m - 1) ≤ projectiveLength q m := by
  rw [projectiveLength_eq_sum hq]
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (q ^ i)) hmem

/-- Lower bound `(m - 1) + q ^ (m - 1) ≤ projectiveLength q m` for $q \ge 2$ and $m \ge 1$. -/
lemma add_pow_pred_le_projectiveLength {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    (m - 1) + q ^ (m - 1) ≤ projectiveLength q m := by
  have hlen : projectiveLength q m = projectiveLength q (m - 1) + q ^ (m - 1) := by
    rw [projectiveLength_eq_sum hq m, projectiveLength_eq_sum hq (m - 1)]
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
  rw [hlen]
  exact Nat.add_le_add_right (le_projectiveLength hq (m - 1)) _

/-- The closed-form expected number of reads $k + \sum_{i=1}^k \frac{q^{i-1} - 1}{q^k - q^{i-1}}$
for the $q$-ary simplex code of dimension $k$. -/
noncomputable def simplexExpectedReadsFormula (q k : ℕ) : ℝ :=
  (k : ℝ) + ∑ i ∈ Finset.Icc 1 k, ((q : ℝ) ^ (i - 1) - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1))

/-- Definitional expansion of `simplexExpectedReadsFormula`. -/
lemma simplexExpectedReadsFormula_def (q k : ℕ) :
    simplexExpectedReadsFormula q k =
      (k : ℝ) +
        ∑ i ∈ Finset.Icc 1 k, ((q : ℝ) ^ (i - 1) - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1)) := by
  unfold simplexExpectedReadsFormula
  rfl

@[simp]
lemma simplexExpectedReadsFormula_zero (q : ℕ) : simplexExpectedReadsFormula q 0 = 0 := by
  simp [simplexExpectedReadsFormula]

/-- Algebraic decomposition of the simplex code expectation formula into
$k + \sum_{i=1}^k \frac{1}{q^i - 1} - \sum_{i=1}^k \frac{1}{q^k - q^{i-1}}$ for $q \ge 2$. -/
theorem simplexExpectedReadsFormula_eq_add_sum_sub_sum {q k : ℕ} (hq : 2 ≤ q) :
    simplexExpectedReadsFormula q k =
      (k : ℝ) + (∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ i - 1)) -
        ∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1)) := by
  rw [simplexExpectedReadsFormula]
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      ((q : ℝ) ^ (i - 1) - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1)) =
        1 / ((q : ℝ) ^ (k + 1 - i) - 1) - 1 / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1)) := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    have hpow : (q : ℝ) ^ k = (q : ℝ) ^ (i - 1) * (q : ℝ) ^ (k + 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    have hqi : 0 < (q : ℝ) ^ (i - 1) := by positivity
    have hSub : (q : ℝ) ^ k - (q : ℝ) ^ (i - 1) =
        (q : ℝ) ^ (i - 1) * ((q : ℝ) ^ (k + 1 - i) - 1) := by
      rw [hpow]
      ring
    rw [hSub, sub_div]
    congr 1
    rw [← mul_div_mul_left 1 ((q : ℝ) ^ (k + 1 - i) - 1) hqi.ne', mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, add_sub_assoc]
  congr 2
  refine Finset.sum_bij (fun i _ ↦ k + 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ h
    rcases Finset.mem_Icc.mp hi₁ with ⟨_, hik₁⟩
    rcases Finset.mem_Icc.mp hi₂ with ⟨_, hik₂⟩
    omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    exact ⟨k + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i _
    rfl

/-- The closed-form expected number of reads
$n H_n - \sum_{\ell=1}^r \frac{1}{\binom{n-1}{n-\ell}}
  \frac{\prod_{i=0}^{\ell-1} (q^r - q^i)/(q-1)}{\ell!}$
for the $q$-ary Hamming code of redundancy $r$ and length $n = (q^r - 1)/(q - 1)$. -/
noncomputable def hammingExpectedReadsFormula (q r : ℕ) : ℝ :=
  (projectiveLength q r : ℝ) * (harmonic (projectiveLength q r) : ℝ) -
    ∑ l ∈ Finset.Icc 1 r,
      (1 / ((projectiveLength q r - 1).choose (projectiveLength q r - l) : ℝ)) *
        ((∏ i ∈ Finset.range l, (((q : ℝ) ^ r - (q : ℝ) ^ i) / ((q : ℝ) - 1))) /
          (l.factorial : ℝ))

/-- Definitional expansion of `hammingExpectedReadsFormula`. -/
lemma hammingExpectedReadsFormula_def (q r : ℕ) :
    hammingExpectedReadsFormula q r =
      (projectiveLength q r : ℝ) * (harmonic (projectiveLength q r) : ℝ) -
        ∑ l ∈ Finset.Icc 1 r,
          (1 / ((projectiveLength q r - 1).choose (projectiveLength q r - l) : ℝ)) *
            ((∏ i ∈ Finset.range l, (((q : ℝ) ^ r - (q : ℝ) ^ i) / ((q : ℝ) - 1))) /
              (l.factorial : ℝ)) := by
  unfold hammingExpectedReadsFormula
  rfl

@[simp]
lemma hammingExpectedReadsFormula_zero (q : ℕ) : hammingExpectedReadsFormula q 0 = 0 := by
  simp [hammingExpectedReadsFormula]

/-- Exact formula for the difference between the Hamming code expected reads formula and the MDS
lower bound $\widehat{\mathbb{E}}[n, n - r]_q$ where $n = (q^r - 1)/(q - 1)$. -/
theorem hammingExpectedReadsFormula_sub_mdsLowerBound {q r : ℕ} (hq : 2 ≤ q) :
    hammingExpectedReadsFormula q r -
      mdsLowerBound (projectiveLength q r) (projectiveLength q r - r) =
    (projectiveLength q r : ℝ) * (harmonic r : ℝ) -
      ∑ l ∈ Finset.Icc 1 r,
        (1 / ((projectiveLength q r - 1).choose (projectiveLength q r - l) : ℝ)) *
          ((∏ i ∈ Finset.range l, (((q : ℝ) ^ r - (q : ℝ) ^ i) / ((q : ℝ) - 1))) /
            (l.factorial : ℝ)) := by
  have hrn : r ≤ projectiveLength q r := le_projectiveLength hq r
  have hsub : projectiveLength q r - (projectiveLength q r - r) = r := Nat.sub_sub_self hrn
  rw [hammingExpectedReadsFormula, mdsLowerBound, hsub]
  ring

/-! ### Asymptotics of the MDS lower bound -/

private lemma tendsto_floor_mul_div {R : ℝ} (hR0 : 0 ≤ R) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * R⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 R) := by
  have hlow : Tendsto (fun n : ℕ ↦ R - 1 / (n : ℝ)) atTop (𝓝 R) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt : (n : ℝ) * R - 1 < (⌊(n : ℝ) * R⌋₊ : ℝ) := Nat.sub_one_lt_floor ((n : ℝ) * R)
    calc
      R - 1 / (n : ℝ) = ((n : ℝ) * R - 1) / (n : ℝ) := by
        rw [sub_div, mul_div_cancel_left₀ R hn_pos.ne']
      _ ≤ (⌊(n : ℝ) * R⌋₊ : ℝ) / (n : ℝ) := by gcongr
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : (⌊(n : ℝ) * R⌋₊ : ℝ) ≤ (n : ℝ) * R := Nat.floor_le (by positivity)
    exact (div_le_iff₀' hn_pos).mpr hle

private lemma floor_mul_le {R : ℝ} (hR1 : R ≤ 1) (n : ℕ) : ⌊(n : ℝ) * R⌋₊ ≤ n :=
  Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private lemma tendsto_sub_floor_mul_atTop {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Tendsto (fun n : ℕ ↦ n - ⌊(n : ℝ) * R⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨⌈(b : ℝ) / (1 - R)⌉₊, fun n hn ↦ ?_⟩
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have hn_ge : (b : ℝ) / (1 - R) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hmul : (b : ℝ) ≤ (n : ℝ) * (1 - R) := (div_le_iff₀ h1R).mp hn_ge
  have hfl : (⌊(n : ℝ) * R⌋₊ : ℝ) ≤ (n : ℝ) * R := Nat.floor_le (by positivity)
  have hsub : ((n - ⌊(n : ℝ) * R⌋₊ : ℕ) : ℝ) = (n : ℝ) - (⌊(n : ℝ) * R⌋₊ : ℝ) :=
    Nat.cast_sub (floor_mul_le hR1.le n)
  have hle : (b : ℝ) ≤ ((n - ⌊(n : ℝ) * R⌋₊ : ℕ) : ℝ) := by linarith
  exact_mod_cast hle

/-- For a constant rate $0 < R < 1$, the normalized MDS lower bound
$\widehat{\mathbb{E}}[n, \lfloor n R \rfloor] / \lfloor n R \rfloor$ converges to
$\frac{1}{R} \log\left(\frac{1}{1 - R}\right)$ as $n \to \infty$. -/
theorem tendsto_mdsLowerBound_div_floor_rate {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    Tendsto (fun n : ℕ ↦ mdsLowerBound n ⌊(n : ℝ) * R⌋₊ / (⌊(n : ℝ) * R⌋₊ : ℝ))
      atTop (𝓝 ((1 / R) * Real.log (1 / (1 - R)))) := by
  have h_rat : Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * R⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 R) :=
    tendsto_floor_mul_div hR0.le
  have h_inv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (⌊(n : ℝ) * R⌋₊ : ℝ)) atTop (𝓝 (1 / R)) := by
    simpa only [inv_div, one_div] using h_rat.inv₀ hR0.ne'
  have h_sub_atTop := tendsto_sub_floor_mul_atTop hR0.le hR1
  have h_diff : Tendsto
      (fun n : ℕ ↦ ((harmonic n : ℝ) - (harmonic (n - ⌊(n : ℝ) * R⌋₊) : ℝ)) -
        (Real.log (n : ℝ) - Real.log ((n - ⌊(n : ℝ) * R⌋₊ : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have hsub := Real.tendsto_harmonic_sub_log.sub
      (Real.tendsto_harmonic_sub_log.comp h_sub_atTop)
    rw [sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    ring
  have h_log : Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) - Real.log ((n - ⌊(n : ℝ) * R⌋₊ : ℕ) : ℝ))
      atTop (𝓝 (Real.log (1 / (1 - R)))) := by
    have h1R : 0 < 1 - R := sub_pos.mpr hR1
    have h_div : Tendsto (fun n : ℕ ↦ 1 / (1 - (⌊(n : ℝ) * R⌋₊ : ℝ) / (n : ℝ)))
        atTop (𝓝 (1 / (1 - R))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub h_rat) h1R.ne'
    have h_log_div : Tendsto
        (fun n : ℕ ↦ Real.log (1 / (1 - (⌊(n : ℝ) * R⌋₊ : ℝ) / (n : ℝ))))
        atTop (𝓝 (Real.log (1 / (1 - R)))) :=
      (Real.continuousAt_log (by positivity)).tendsto.comp h_div
    refine h_log_div.congr' ?_
    filter_upwards [eventually_ge_atTop 1, h_sub_atTop.eventually (eventually_ge_atTop 1)]
      with n hn hnsub
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnsub_pos : (0 : ℝ) < ((n - ⌊(n : ℝ) * R⌋₊ : ℕ) : ℝ) := by exact_mod_cast hnsub
    have hcast_sub : ((n - ⌊(n : ℝ) * R⌋₊ : ℕ) : ℝ) = (n : ℝ) - (⌊(n : ℝ) * R⌋₊ : ℝ) :=
      Nat.cast_sub (floor_mul_le hR1.le n)
    have h_eq : 1 / (1 - (⌊(n : ℝ) * R⌋₊ : ℝ) / (n : ℝ)) =
        (n : ℝ) / ((n - ⌊(n : ℝ) * R⌋₊ : ℕ) : ℝ) := by
      rw [hcast_sub, one_sub_div hn_pos.ne', one_div_div]
    simp only [h_eq, Real.log_div hn_pos.ne' hnsub_pos.ne']
  have h_harm : Tendsto
      (fun n : ℕ ↦ (harmonic n : ℝ) - (harmonic (n - ⌊(n : ℝ) * R⌋₊) : ℝ))
      atTop (𝓝 (Real.log (1 / (1 - R)))) := by
    simpa using h_diff.add h_log
  refine (h_inv.mul h_harm).congr fun n ↦ ?_
  rw [mdsLowerBound, mul_div_right_comm]

/-- For any sequence of code parameters $(n_i, k_i)$ with $1 \le k_i \le n_i$ eventually and
$k_i / n_i \to 0$, the normalized MDS lower bound $\widehat{\mathbb{E}}[n_i, k_i] / k_i$
converges to $1$ as $i \to \infty$. -/
theorem tendsto_mdsLowerBound_div_of_tendsto_zero {n k : ℕ → ℕ}
    (hkn : ∀ᶠ i in atTop, 1 ≤ k i ∧ k i ≤ n i)
    (hratio : Tendsto (fun i ↦ (k i : ℝ) / (n i : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ mdsLowerBound (n i) (k i) / (k i : ℝ)) atTop (𝓝 1) := by
  have hup : Tendsto (fun i ↦ 1 / (1 - (k i : ℝ) / (n i : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun i ↦ 1 - (k i : ℝ) / (n i : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hratio
    rw [sub_zero] at h1
    simpa only [one_div, inv_one] using h1.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hkn] with i ⟨hk1, hkle⟩
    have hk_pos : (0 : ℝ) < (k i : ℝ) := by exact_mod_cast hk1
    have hn_pos : (0 : ℝ) < (n i : ℝ) := by exact_mod_cast lt_of_lt_of_le hk1 hkle
    rw [mdsLowerBound_eq_sum hkle, le_div_iff₀ hk_pos]
    calc
      1 * (k i : ℝ) = ∑ _j ∈ Finset.range (k i), (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ Finset.range (k i), (n i : ℝ) / ((n i : ℝ) - (j : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjn : (j : ℝ) < (n i : ℝ) := by
          exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hj) hkle
        have hsub_pos : 0 < (n i : ℝ) - (j : ℝ) := sub_pos.mpr hjn
        rw [one_le_div hsub_pos]
        linarith [Nat.cast_nonneg (α := ℝ) j]
  · filter_upwards [hkn, hratio.eventually (gt_mem_nhds zero_lt_one)] with i ⟨hk1, hkle⟩ hlt
    have hk_pos : (0 : ℝ) < (k i : ℝ) := by exact_mod_cast hk1
    have hn_pos : (0 : ℝ) < (n i : ℝ) := by exact_mod_cast lt_of_lt_of_le hk1 hkle
    have hkn_lt : (k i : ℝ) < (n i : ℝ) := (div_lt_one hn_pos).mp hlt
    have hsub_pos : 0 < (n i : ℝ) - (k i : ℝ) := sub_pos.mpr hkn_lt
    rw [mdsLowerBound_eq_sum hkle, div_le_iff₀ hk_pos]
    calc
      ∑ j ∈ Finset.range (k i), (n i : ℝ) / ((n i : ℝ) - (j : ℝ))
          ≤ ∑ _j ∈ Finset.range (k i), (n i : ℝ) / ((n i : ℝ) - (k i : ℝ)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjk : (j : ℝ) ≤ (k i : ℝ) := by
              exact_mod_cast (Finset.mem_range.mp hj).le
            exact div_le_div_of_nonneg_left hn_pos.le hsub_pos (by linarith)
      _ = (1 / (1 - (k i : ℝ) / (n i : ℝ))) * (k i : ℝ) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [one_sub_div hn_pos.ne', one_div_div, mul_comm]

/-! ### Fixed-dimension large-alphabet asymptotics for simplex codes ($q \to \infty$) -/

/-- Ratio identity expressing the simplex code expected reads relative to the MDS lower bound
for $q \ge 2$. -/
theorem simplexExpectedReadsFormula_div_mdsLowerBound {q k : ℕ} (hq : 2 ≤ q) :
    simplexExpectedReadsFormula q k / mdsLowerBound (projectiveLength q k) k =
      ((k : ℝ) + (∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ i - 1)) -
        ∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1))) /
      ((k : ℝ) + ∑ i ∈ Finset.range k, (i : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ))) := by
  rw [simplexExpectedReadsFormula_eq_add_sum_sub_sum hq,
    mdsLowerBound_eq_add_sum (le_projectiveLength hq k)]

private lemma sum_Icc_one_eq_add_sum_Icc_two {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 k, f i = f 1 + ∑ i ∈ Finset.Icc 2 k, f i := by
  have h1 : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  rw [← Finset.add_sum_erase _ _ h1]
  congr 2
  refine Finset.ext fun i ↦ ?_
  simp only [Finset.mem_erase, Finset.mem_Icc]
  omega

private lemma sum_Icc_two_one_div_pow_sub_one_bounds {q k : ℕ} (hq : 2 ≤ q) :
    0 ≤ ∑ i ∈ Finset.Icc 2 k, 1 / ((q : ℝ) ^ i - 1) ∧
      ∑ i ∈ Finset.Icc 2 k, 1 / ((q : ℝ) ^ i - 1) ≤ (2 * (k : ℝ)) * (1 / (q : ℝ) ^ 2) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  refine ⟨Finset.sum_nonneg fun i hi ↦ ?_, ?_⟩
  · rcases Finset.mem_Icc.mp hi with ⟨hi2, _⟩
    have hpow : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ i := pow_le_pow_right₀ (by linarith) hi2
    exact div_nonneg zero_le_one (by linarith)
  · calc
      ∑ i ∈ Finset.Icc 2 k, 1 / ((q : ℝ) ^ i - 1)
          ≤ ∑ _i ∈ Finset.Icc 2 k, 2 * (1 / (q : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rcases Finset.mem_Icc.mp hi with ⟨hi2, _⟩
            have hpow : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ i := pow_le_pow_right₀ (by linarith) hi2
            have hden : (q : ℝ) ^ 2 / 2 ≤ (q : ℝ) ^ i - 1 := by linarith
            have hpos : 0 < (q : ℝ) ^ 2 / 2 := by linarith
            calc
              1 / ((q : ℝ) ^ i - 1) ≤ 1 / ((q : ℝ) ^ 2 / 2) :=
                div_le_div_of_nonneg_left zero_le_one hpos hden
              _ = 2 * (1 / (q : ℝ) ^ 2) := by ring
      _ ≤ (2 * (k : ℝ)) * (1 / (q : ℝ) ^ 2) := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcard : ((k + 1 - 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
            have hpos : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
            nlinarith

private lemma sum_Icc_one_div_pow_sub_pow_bounds {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    0 ≤ ∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1)) ∧
      ∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1)) ≤
        (k : ℝ) * (1 / (q : ℝ) ^ (k - 1)) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqk1_pos : (0 : ℝ) < (q : ℝ) ^ (k - 1) := by positivity
  have hqk_eq : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * (q : ℝ) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  refine ⟨Finset.sum_nonneg fun i hi ↦ ?_, ?_⟩
  · rcases Finset.mem_Icc.mp hi with ⟨_, hik⟩
    have hpow : (q : ℝ) ^ (i - 1) ≤ (q : ℝ) ^ (k - 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hden : (q : ℝ) ^ (k - 1) ≤ (q : ℝ) ^ k - (q : ℝ) ^ (i - 1) := by nlinarith
    exact div_nonneg zero_le_one (by linarith)
  · calc
      ∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1))
          ≤ ∑ _i ∈ Finset.Icc 1 k, 1 / (q : ℝ) ^ (k - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rcases Finset.mem_Icc.mp hi with ⟨_, hik⟩
            have hpow : (q : ℝ) ^ (i - 1) ≤ (q : ℝ) ^ (k - 1) :=
              pow_le_pow_right₀ (by linarith) (by omega)
            have hden : (q : ℝ) ^ (k - 1) ≤ (q : ℝ) ^ k - (q : ℝ) ^ (i - 1) := by nlinarith
            exact div_le_div_of_nonneg_left zero_le_one hqk1_pos hden
      _ = (k : ℝ) * (1 / (q : ℝ) ^ (k - 1)) := by
            simp

private lemma sum_range_div_projectiveLength_sub_bounds {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    0 ≤ ∑ i ∈ Finset.range k, (i : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ)) ∧
      ∑ i ∈ Finset.range k, (i : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ)) ≤
        ((k : ℝ) ^ 2) * (1 / (q : ℝ) ^ (k - 1)) := by
  have hqk1_pos : (0 : ℝ) < (q : ℝ) ^ (k - 1) := by positivity
  have hlen : ((k - 1 : ℕ) : ℝ) + (q : ℝ) ^ (k - 1) ≤ (projectiveLength q k : ℝ) := by
    exact_mod_cast add_pow_pred_le_projectiveLength hq hk
  refine ⟨Finset.sum_nonneg fun i hi ↦ ?_, ?_⟩
  · have hik : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
    exact div_nonneg (Nat.cast_nonneg i) (by linarith)
  · calc
      ∑ i ∈ Finset.range k, (i : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ))
          ≤ ∑ _i ∈ Finset.range k, (k : ℝ) * (1 / (q : ℝ) ^ (k - 1)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik1 : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
            have hik : (i : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast (Finset.mem_range.mp hi).le
            have hden : (q : ℝ) ^ (k - 1) ≤ (projectiveLength q k : ℝ) - (i : ℝ) := by linarith
            calc
              (i : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ))
                  ≤ (k : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ)) :=
                    div_le_div_of_nonneg_right hik (by linarith)
              _ ≤ (k : ℝ) / (q : ℝ) ^ (k - 1) :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg k) hqk1_pos hden
              _ = (k : ℝ) * (1 / (q : ℝ) ^ (k - 1)) := by ring
      _ = ((k : ℝ) ^ 2) * (1 / (q : ℝ) ^ (k - 1)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring

/-- For fixed dimension $k \ge 3$, the difference between the $q$-ary simplex code expected reads
formula and the MDS lower bound satisfies
$\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, k]_q = \frac{1}{q - 1} + O(1 / q^2)$ as
$q \to \infty$. -/
theorem isBigO_simplexExpectedReadsFormula_sub_mdsLowerBound {k : ℕ} (hk : 3 ≤ k) :
    ((fun q : ℕ ↦
        (simplexExpectedReadsFormula q k - mdsLowerBound (projectiveLength q k) k) -
          1 / ((q : ℝ) - 1)) =O[atTop]
      (fun q : ℕ ↦ 1 / ((q : ℝ) ^ 2))) := by
  refine IsBigO.of_bound (3 * (k : ℝ) + (k : ℝ) ^ 2) ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hk1 : 1 ≤ k := by omega
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpow_le : 1 / (q : ℝ) ^ (k - 1) ≤ 1 / (q : ℝ) ^ 2 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact pow_le_pow_right₀ (by linarith) (by omega)
  rcases sum_Icc_two_one_div_pow_sub_one_bounds (k := k) hq with ⟨hA0, hA⟩
  rcases sum_Icc_one_div_pow_sub_pow_bounds hq hk1 with ⟨hB0, hB⟩
  rcases sum_range_div_projectiveLength_sub_bounds hq hk1 with ⟨hC0, hC⟩
  have hB' : ∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1)) ≤
      (k : ℝ) * (1 / (q : ℝ) ^ 2) :=
    hB.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg k))
  have hC' : ∑ i ∈ Finset.range k, (i : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ)) ≤
      ((k : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) :=
    hC.trans (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg (k : ℝ)))
  have hdecomp :
      (simplexExpectedReadsFormula q k - mdsLowerBound (projectiveLength q k) k) -
          1 / ((q : ℝ) - 1) =
        (∑ i ∈ Finset.Icc 2 k, 1 / ((q : ℝ) ^ i - 1)) -
          (∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1))) -
          (∑ i ∈ Finset.range k, (i : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ))) := by
    rw [simplexExpectedReadsFormula_eq_add_sum_sub_sum hq,
      mdsLowerBound_eq_add_sum (le_projectiveLength hq k),
      sum_Icc_one_eq_add_sum_Icc_two hk1, pow_one]
    ring
  rw [hdecomp, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (q : ℝ) ^ 2), abs_le]
  constructor <;> linarith

/-- For fixed dimension $k \ge 3$, the difference between the $q$-ary simplex code expected reads
formula and the MDS lower bound converges to $0$ as $q \to \infty$. -/
theorem tendsto_simplexExpectedReadsFormula_sub_mdsLowerBound {k : ℕ} (hk : 3 ≤ k) :
    Tendsto
      (fun q : ℕ ↦ simplexExpectedReadsFormula q k - mdsLowerBound (projectiveLength q k) k)
      atTop (𝓝 0) := by
  have h_inv_sq : Tendsto (fun q : ℕ ↦ 1 / ((q : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hq : Tendsto (fun q : ℕ ↦ 1 / (q : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa [div_pow] using hq.pow 2
  have h_rem : Tendsto
      (fun q : ℕ ↦
        (simplexExpectedReadsFormula q k - mdsLowerBound (projectiveLength q k) k) -
          1 / ((q : ℝ) - 1))
      atTop (𝓝 0) :=
    (isBigO_simplexExpectedReadsFormula_sub_mdsLowerBound hk).trans_tendsto h_inv_sq
  have h_lead : Tendsto (fun q : ℕ ↦ 1 / ((q : ℝ) - 1)) atTop (𝓝 0) := by
    have h_two_div : Tendsto (fun q : ℕ ↦ 2 * (1 / (q : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_two_div ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with q hq
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact div_nonneg zero_le_one (by linarith)
    · filter_upwards [eventually_ge_atTop 2] with q hq
      have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      calc
        1 / ((q : ℝ) - 1) ≤ 1 / ((q : ℝ) / 2) :=
          div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
        _ = 2 * (1 / (q : ℝ)) := by ring
  simpa using h_rem.add h_lead

/-- For fixed dimension $k \ge 3$, the ratio of the $q$-ary simplex code expected reads formula to
the MDS lower bound converges to $1$ as $q \to \infty$. -/
theorem tendsto_simplexExpectedReadsFormula_div_mdsLowerBound {k : ℕ} (hk : 3 ≤ k) :
    Tendsto
      (fun q : ℕ ↦ simplexExpectedReadsFormula q k / mdsLowerBound (projectiveLength q k) k)
      atTop (𝓝 1) := by
  have hk_ne : (k : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h_mds : Tendsto (fun q : ℕ ↦ mdsLowerBound (projectiveLength q k) k) atTop (𝓝 (k : ℝ)) := by
    have h_inv_sq : Tendsto (fun q : ℕ ↦ ((k : ℝ) ^ 2) * (1 / ((q : ℝ) ^ 2))) atTop (𝓝 0) := by
      have hq : Tendsto (fun q : ℕ ↦ 1 / (q : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa [div_pow] using (hq.pow 2).const_mul ((k : ℝ) ^ 2)
    have h_sum : Tendsto
        (fun q : ℕ ↦ ∑ i ∈ Finset.range k, (i : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ)))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_inv_sq ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with q hq
        exact (sum_range_div_projectiveLength_sub_bounds hq (by omega)).1
      · filter_upwards [eventually_ge_atTop 2] with q hq
        have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hpow_le : 1 / (q : ℝ) ^ (k - 1) ≤ 1 / (q : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
        exact (sum_range_div_projectiveLength_sub_bounds hq (by omega)).2.trans
          (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg (k : ℝ)))
    have h_add : Tendsto
        (fun q : ℕ ↦
          (k : ℝ) + ∑ i ∈ Finset.range k, (i : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ)))
        atTop (𝓝 (k : ℝ)) := by
      simpa using tendsto_const_nhds.add h_sum
    refine h_add.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    exact (mdsLowerBound_eq_add_sum (le_projectiveLength hq k)).symm
  have h_sim : Tendsto (fun q : ℕ ↦ simplexExpectedReadsFormula q k) atTop (𝓝 (k : ℝ)) := by
    have := (tendsto_simplexExpectedReadsFormula_sub_mdsLowerBound hk).add h_mds
    simpa using this
  have h_div := h_sim.div h_mds hk_ne
  rwa [div_self hk_ne] at h_div

/-! ### Fixed-alphabet large-dimension asymptotics for simplex codes ($k \to \infty$) -/

/-- For any alphabet size $q \ge 2$, the series $\sum_{n=0}^\infty \frac{1}{q^{n+1} - 1}$ is
summable. -/
theorem summable_one_div_pow_succ_sub_one {q : ℕ} (hq : 2 ≤ q) :
    Summable (fun n : ℕ ↦ 1 / ((q : ℝ) ^ (n + 1) - 1)) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hgeom : Summable (fun n : ℕ ↦ ((q : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
  · have h1 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by linarith)
    have h2 : (q : ℝ) ^ (n + 1) = (q : ℝ) ^ n * (q : ℝ) := pow_succ (q : ℝ) n
    exact div_nonneg zero_le_one (by nlinarith)
  · have h1 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by linarith)
    have h2 : (q : ℝ) ^ (n + 1) = (q : ℝ) ^ n * (q : ℝ) := pow_succ (q : ℝ) n
    have hden : (q : ℝ) ^ n ≤ (q : ℝ) ^ (n + 1) - 1 := by nlinarith
    calc
      1 / ((q : ℝ) ^ (n + 1) - 1) ≤ 1 / (q : ℝ) ^ n :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hden
      _ = ((q : ℝ)⁻¹) ^ n := by rw [one_div, inv_pow]

private lemma sum_Icc_one_eq_sum_range_succ (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 k, f i = ∑ n ∈ Finset.range k, f (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- For fixed alphabet size $q \ge 2$, the difference between the $q$-ary simplex code expected
reads formula and the MDS lower bound converges to $\sum_{n=0}^\infty \frac{1}{q^{n+1} - 1}$
as the dimension $k \to \infty$. -/
theorem tendsto_simplexExpectedReadsFormula_sub_mdsLowerBound_atTop_dim {q : ℕ} (hq : 2 ≤ q) :
    Tendsto
      (fun k : ℕ ↦ simplexExpectedReadsFormula q k - mdsLowerBound (projectiveLength q k) k)
      atTop (𝓝 (∑' n : ℕ, 1 / ((q : ℝ) ^ (n + 1) - 1))) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have h_sum1 : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ i - 1))
      atTop (𝓝 (∑' n : ℕ, 1 / ((q : ℝ) ^ (n + 1) - 1))) := by
    have htsum := (summable_one_div_pow_succ_sub_one hq).hasSum.tendsto_sum_nat
    refine htsum.congr fun k ↦ ?_
    exact (sum_Icc_one_eq_sum_range_succ k (fun i ↦ 1 / ((q : ℝ) ^ i - 1))).symm
  have h_sum2 : Tendsto
      (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1)))
      atTop (𝓝 0) := by
    have h_up : Tendsto (fun k : ℕ ↦ (q : ℝ) * ((k : ℝ) ^ 1 / (q : ℝ) ^ k)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hq1).const_mul (q : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact (sum_Icc_one_div_pow_sub_pow_bounds hq hk).1
    · filter_upwards [eventually_ge_atTop 1] with k hk
      refine (sum_Icc_one_div_pow_sub_pow_bounds hq hk).2.trans (le_of_eq ?_)
      have hpow : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * (q : ℝ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [hpow, pow_one]
      field_simp
  have h_sum3 : Tendsto
      (fun k : ℕ ↦ ∑ i ∈ Finset.range k, (i : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ)))
      atTop (𝓝 0) := by
    have h_up : Tendsto (fun k : ℕ ↦ (q : ℝ) * ((k : ℝ) ^ 2 / (q : ℝ) ^ k)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_div_const_pow_of_one_lt 2 hq1).const_mul (q : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact (sum_range_div_projectiveLength_sub_bounds hq hk).1
    · filter_upwards [eventually_ge_atTop 1] with k hk
      refine (sum_range_div_projectiveLength_sub_bounds hq hk).2.trans (le_of_eq ?_)
      have hpow : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * (q : ℝ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [hpow]
      field_simp
  have h_comb : Tendsto
      (fun k : ℕ ↦
        (∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ i - 1)) -
          (∑ i ∈ Finset.Icc 1 k, 1 / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1))) -
          (∑ i ∈ Finset.range k, (i : ℝ) / ((projectiveLength q k : ℝ) - (i : ℝ))))
      atTop (𝓝 (∑' n : ℕ, 1 / ((q : ℝ) ^ (n + 1) - 1))) := by
    simpa using (h_sum1.sub h_sum2).sub h_sum3
  refine h_comb.congr fun k ↦ ?_
  rw [simplexExpectedReadsFormula_eq_add_sum_sub_sum hq,
    mdsLowerBound_eq_add_sum (le_projectiveLength hq k)]
  ring

/-- For fixed alphabet size $q \ge 2$, the ratio of the $q$-ary simplex code expected reads formula
to the MDS lower bound converges to $1$ as the dimension $k \to \infty$. -/
theorem tendsto_simplexExpectedReadsFormula_div_mdsLowerBound_atTop_dim {q : ℕ} (hq : 2 ≤ q) :
    Tendsto
      (fun k : ℕ ↦ simplexExpectedReadsFormula q k / mdsLowerBound (projectiveLength q k) k)
      atTop (𝓝 1) := by
  have h_inv_mds : Tendsto
      (fun k : ℕ ↦ 1 / mdsLowerBound (projectiveLength q k) k)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hsum := (sum_range_div_projectiveLength_sub_bounds hq hk).1
      have hle : (k : ℝ) ≤ mdsLowerBound (projectiveLength q k) k := by
        rw [mdsLowerBound_eq_add_sum (le_projectiveLength hq k)]
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      exact div_nonneg zero_le_one (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hsum := (sum_range_div_projectiveLength_sub_bounds hq hk).1
      have hle : (k : ℝ) ≤ mdsLowerBound (projectiveLength q k) k := by
        rw [mdsLowerBound_eq_add_sum (le_projectiveLength hq k)]
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      exact div_le_div_of_nonneg_left zero_le_one hk_pos hle
  have h_diff := tendsto_simplexExpectedReadsFormula_sub_mdsLowerBound_atTop_dim hq
  have h_one_add : Tendsto
      (fun k : ℕ ↦
        1 + (simplexExpectedReadsFormula q k - mdsLowerBound (projectiveLength q k) k) *
          (1 / mdsLowerBound (projectiveLength q k) k))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (h_diff.mul h_inv_mds)
  refine h_one_add.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hsum := (sum_range_div_projectiveLength_sub_bounds hq hk).1
  have hle : (k : ℝ) ≤ mdsLowerBound (projectiveLength q k) k := by
    rw [mdsLowerBound_eq_add_sum (le_projectiveLength hq k)]
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hne : mdsLowerBound (projectiveLength q k) k ≠ 0 := by linarith
  field_simp
  ring

end Papers.arxiv_2507_20639
