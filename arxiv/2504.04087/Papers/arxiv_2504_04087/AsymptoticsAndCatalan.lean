module

/- Source paper attribution (adapted work):
Duaa Abdullah, Jasem Hamoud, "Dynamic and Programmatic Analysis of Fibonacci Word Density",
arXiv:2504.04087 (2025-04-09), https://arxiv.org/abs/2504.04087.
Copyright © 2025 Duaa Abdullah and Jasem Hamoud.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Combinatorics.Words.FibonacciWord
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Fibonacci
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Asymptotics, Integral Representations, Catalan Ratios, and Fuzzy Fibonacci Words

This module formalizes the asymptotic, geometric, integral, Catalan-number, and fuzzy-word
results of Sections 3.1, 4, and 4.1 of Duaa Abdullah and Jasem Hamoud, *Dynamic and Programmatic
Analysis of Fibonacci Word Density* (`arXiv:2504.04087`, dated `2025-04-09`).

## Main declarations

* `Papers.arxiv_2504_04087.kFib`, `Papers.arxiv_2504_04087.kFibRootPos`,
  `Papers.arxiv_2504_04087.kFibRootNeg`, `Papers.arxiv_2504_04087.kFib_binet`,
  `Papers.arxiv_2504_04087.tendsto_kFib_div_pred`: $k$-Fibonacci numbers defined via
  `LinearRecurrence.lucasU`, characteristic roots of $a^2 - k a - 1 = 0$, Binet's formula, and
  ratio convergence to `kFibRootPos k` for `0 < k` (together with the `k = 0` divergence witness
  `Papers.arxiv_2504_04087.not_tendsto_kFib_zero_div_pred`).
* `Papers.arxiv_2504_04087.fib_binet_formula`, `Papers.arxiv_2504_04087.tendsto_fib_atTop`,
  `Papers.arxiv_2504_04087.tendsto_fib_div_fib_succ_eq_goldenRatio_sub_one`,
  `Papers.arxiv_2504_04087.tendsto_fib_div_fib_pred_eq_goldenRatio`: Fibonacci Binet formula,
  divergence to `+∞`, and ratio limits `φ - 1` and `φ`, together with proof-body disproofs
  `Papers.arxiv_2504_04087.goldenRatio_ne_goldenRatio_sub_one`,
  `Papers.arxiv_2504_04087.one_add_goldenRatio_div_two_ne_goldenRatio_sub_one`, and
  `Papers.arxiv_2504_04087.fibWord_binary_ones_mod_three_false`.
* `Papers.arxiv_2504_04087.fib_sqrt_pythagorean`,
  `Papers.arxiv_2504_04087.tendsto_sqrt_fib_add_two_div_fib`,
  `Papers.arxiv_2504_04087.not_tendsto_sqrt_fib_add_two_div_fib_sqrt_goldenRatio`,
  `Papers.arxiv_2504_04087.tendsto_sqrt_fib_add_two_div_fib_succ`: Fibonacci right-triangle
  Pythagorean identity, refutation of the misstated limit `√(F_{n+2}/F_n) → √φ`, and the repaired
  hypotenuse-to-adjacent limit `√(F_{n+2}/F_{n+1}) → √φ`.
* `Papers.arxiv_2504_04087.densityIntegrand`,
  `Papers.arxiv_2504_04087.integral_densityIntegrand_le_zero_of_lt`,
  `Papers.arxiv_2504_04087.not_tendsto_integral_densityIntegrand_of_lt`,
  `Papers.arxiv_2504_04087.exists_pos_tau_integral_densityIntegrand_eq_goldenRatio_sub_one`,
  `tendsto_exp_neg_sum_goldenRatio_sub_one`: integral representation analysis
  (nonpositivity when `b < a`, existence of `0 < τ` achieving `φ - 1` on `[0, 1]` at `k = 1`) and
  vanishing of the exponential-sum approximation.
* `Papers.arxiv_2504_04087.catalanFormula_eq`, `Papers.arxiv_2504_04087.fib_catalan_recurrence`,
  `Papers.arxiv_2504_04087.table_one_squared_denom_witness`,
  `Papers.arxiv_2504_04087.tendsto_catalan_atTop`,
  `Papers.arxiv_2504_04087.tendsto_fib_catalan_succ_div_fib_catalan`,
  `Papers.arxiv_2504_04087.not_tendsto_fib_catalan_succ_div_fib_catalan_one`,
  `Papers.arxiv_2504_04087.catalanAux`,
  `Papers.arxiv_2504_04087.catalanAux_eq_one_add_inv_catalan`,
  `Papers.arxiv_2504_04087.tendsto_catalanAux_catalan_ratio_one`: Catalan-indexed Fibonacci
  recurrence, Table 2 denominator discrepancy, refutation of `F(C_n + 1)/F(C_n) → 1`, and limit
  `1` of the auxiliary proof-body function.
* `Papers.arxiv_2504_04087.fuzzyWordMembership`, `Papers.arxiv_2504_04087.fuzzyFibWord`:
  min-conjunction fuzzy word membership, Fibonacci concatenation sequence, and exact evaluation on
  `a ↦ 0.8`, `b ↦ 0.5`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2504.04087`, `2025-04-09`), Sections 3.1, 4, and 4.1:
* Proposition 3.4 (lines 335–344) — `kFib`, `kFibRootPos`, `kFibRootNeg`, `kFib_binet`,
  `tendsto_kFib_div_pred`, `not_tendsto_kFib_zero_div_pred`.
* Proposition 3.5 (lines 345–369) — `fib_binet_formula`, `tendsto_fib_atTop`.
* Theorem 3.6 (lines 371–376) — `fib_sqrt_pythagorean`,
  `tendsto_sqrt_fib_add_two_div_fib`, `not_tendsto_sqrt_fib_add_two_div_fib_sqrt_goldenRatio`,
  `tendsto_sqrt_fib_add_two_div_fib_succ`.
* Theorem 3.7 (lines 378–449, 491–501) — `tendsto_fib_div_fib_succ_eq_goldenRatio_sub_one`,
  `tendsto_fib_div_fib_pred_eq_goldenRatio`, `goldenRatio_ne_goldenRatio_sub_one`,
  `one_add_goldenRatio_div_two_ne_goldenRatio_sub_one`, `fibWord_binary_ones_mod_three_false`.
* Lemma 3.8 (lines 467–490) — `densityIntegrand`,
  `integral_densityIntegrand_le_zero_of_lt`, `not_tendsto_integral_densityIntegrand_of_lt`,
  `exists_pos_tau_integral_densityIntegrand_eq_goldenRatio_sub_one`.
* Observation 3.10 (lines 502–520) — `tendsto_exp_neg_sum_goldenRatio_sub_one`,
  `zero_ne_goldenRatio_sub_one`, `not_tendsto_exp_neg_sum_goldenRatio_sub_one`.
* Section 4, Proposition 4.1, Table 2 & Theorem 4.2 (lines 601–723) — `catalanFormula_eq`,
  `five_le_catalan_of_three_le`, `fib_catalan_recurrence`, `table_one_catalan_sub_one_one`,
  `table_one_catalan_sub_one_two`, `table_one_squared_denom_witness`, `tendsto_catalan_atTop`,
  `tendsto_fib_catalan_succ_div_fib_catalan`, `not_tendsto_fib_catalan_succ_div_fib_catalan_one`,
  `tendsto_fib_catalan_div_fib_catalan_succ`, `not_tendsto_fib_catalan_div_fib_catalan_succ_one`,
  `catalanAux`, `catalanAux_eq_one_add_inv_catalan`, `tendsto_catalanAux_one`,
  `tendsto_catalanAux_catalan_ratio_one`.
* Section 4.1 (lines 725–747) — `fuzzyWordMembership`, `fuzzyFibWord`,
  `exampleFuzzyMembership`, `fuzzyWordMembership_example_fib`.
-/

@[expose] public section

namespace Papers.arxiv_2504_04087

section KFibonacci

/-! ### $k$-Fibonacci numbers and Binet's formula -/

/-- The `n`-th `k`-Fibonacci number `F_{k,n}`, defined recursively by `F_{k,0} = 0`,
`F_{k,1} = 1`, and `F_{k,n+2} = k * F_{k,n+1} + F_{k,n}` via `LinearRecurrence.lucasU k (-1)`. -/
def kFib (k : ℝ) (n : ℕ) : ℝ :=
  LinearRecurrence.lucasU k (-1) n

/-- Definitional unfolding of `kFib`. -/
theorem kFib_def (k : ℝ) (n : ℕ) : kFib k n = LinearRecurrence.lucasU k (-1) n :=
  rfl

/-- Base value `kFib k 0 = 0`. -/
@[simp, grind =]
theorem kFib_zero (k : ℝ) : kFib k 0 = 0 :=
  rfl

/-- Base value `kFib k 1 = 1`. -/
@[simp, grind =]
theorem kFib_one (k : ℝ) : kFib k 1 = 1 :=
  rfl

/-- Second-order recurrence `kFib k (n + 2) = k * kFib k (n + 1) + kFib k n`. -/
@[simp, grind =]
theorem kFib_add_two (k : ℝ) (n : ℕ) : kFib k (n + 2) = k * kFib k (n + 1) + kFib k n := by
  rw [kFib_def, kFib_def, kFib_def, LinearRecurrence.lucasU_add_two]
  ring

/-- At `k = 1`, `kFib 1 n` coincides with the standard Fibonacci number `(Nat.fib n : ℝ)`. -/
theorem kFib_one_eq_fib (n : ℕ) : kFib 1 n = (Nat.fib n : ℝ) := by
  rw [kFib_def, LinearRecurrence.lucasU_one_neg_one_eq_fib]

/-- Positive characteristic root `(k + √(k ^ 2 + 4)) / 2` of `a ^ 2 - k * a - 1 = 0`. -/
noncomputable def kFibRootPos (k : ℝ) : ℝ :=
  (k + Real.sqrt (k ^ 2 + 4)) / 2

/-- Definitional unfolding of `kFibRootPos`. -/
theorem kFibRootPos_def (k : ℝ) : kFibRootPos k = (k + Real.sqrt (k ^ 2 + 4)) / 2 :=
  rfl

/-- Negative characteristic root `(k - √(k ^ 2 + 4)) / 2` of `a ^ 2 - k * a - 1 = 0`. -/
noncomputable def kFibRootNeg (k : ℝ) : ℝ :=
  (k - Real.sqrt (k ^ 2 + 4)) / 2

/-- Definitional unfolding of `kFibRootNeg`. -/
theorem kFibRootNeg_def (k : ℝ) : kFibRootNeg k = (k - Real.sqrt (k ^ 2 + 4)) / 2 :=
  rfl

/-- Strict separation of the two characteristic roots: `kFibRootNeg k < kFibRootPos k`. -/
theorem kFibRootNeg_lt_kFibRootPos (k : ℝ) : kFibRootNeg k < kFibRootPos k := by
  have hsqrt : 0 < Real.sqrt (k ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  rw [kFibRootNeg_def, kFibRootPos_def]
  linarith

/-- Sum of the characteristic roots equals `k`. -/
theorem kFibRootPos_add_kFibRootNeg (k : ℝ) : kFibRootPos k + kFibRootNeg k = k := by
  rw [kFibRootPos_def, kFibRootNeg_def]
  ring

/-- Product of the characteristic roots equals `-1`. -/
theorem kFibRootPos_mul_kFibRootNeg (k : ℝ) : kFibRootPos k * kFibRootNeg k = -1 := by
  rw [kFibRootPos_def, kFibRootNeg_def]
  have hsq : Real.sqrt (k ^ 2 + 4) ^ 2 = k ^ 2 + 4 := Real.sq_sqrt (by positivity)
  nlinarith

/-- `kFibRootPos k` solves the characteristic equation `a ^ 2 = k * a + 1`. -/
theorem kFibRootPos_sq (k : ℝ) : kFibRootPos k ^ 2 = k * kFibRootPos k + 1 := by
  have hsum := kFibRootPos_add_kFibRootNeg k
  have hmul := kFibRootPos_mul_kFibRootNeg k
  linear_combination kFibRootPos k * hsum - hmul

/-- `kFibRootNeg k` solves the characteristic equation `a ^ 2 = k * a + 1`. -/
theorem kFibRootNeg_sq (k : ℝ) : kFibRootNeg k ^ 2 = k * kFibRootNeg k + 1 := by
  have hsum := kFibRootPos_add_kFibRootNeg k
  have hmul := kFibRootPos_mul_kFibRootNeg k
  linear_combination kFibRootNeg k * hsum - hmul

/-- **Binet's formula for `k`-Fibonacci numbers**: for every `k : ℝ` and `n : ℕ`,
`kFib k n = (kFibRootPos k ^ n - kFibRootNeg k ^ n) / (kFibRootPos k - kFibRootNeg k)`. -/
theorem kFib_binet (k : ℝ) (n : ℕ) :
    kFib k n = (kFibRootPos k ^ n - kFibRootNeg k ^ n) / (kFibRootPos k - kFibRootNeg k) := by
  have hdiff : kFibRootPos k - kFibRootNeg k ≠ 0 :=
    sub_ne_zero.mpr (kFibRootNeg_lt_kFibRootPos k).ne'
  have hsub := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (kFibRootPos k) (kFibRootNeg k) n
  rw [kFibRootPos_add_kFibRootNeg, kFibRootPos_mul_kFibRootNeg, ← kFib_def] at hsub
  rw [eq_div_iff hdiff, mul_comm]
  exact hsub

private lemma kFibRootPos_pos_of_pos {k : ℝ} (hk : 0 < k) : 0 < kFibRootPos k := by
  have hsqrt : 0 < Real.sqrt (k ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  rw [kFibRootPos_def]
  linarith

private lemma kFibRootNeg_neg (k : ℝ) : kFibRootNeg k < 0 := by
  have hlt : k < Real.sqrt (k ^ 2 + 4) := Real.lt_sqrt_of_sq_lt (by linarith)
  rw [kFibRootNeg_def]
  linarith

private lemma abs_kFibRootNeg_div_kFibRootPos_lt_one {k : ℝ} (hk : 0 < k) :
    |kFibRootNeg k / kFibRootPos k| < 1 := by
  have hpos : 0 < kFibRootPos k := kFibRootPos_pos_of_pos hk
  have hneg : kFibRootNeg k < 0 := kFibRootNeg_neg k
  have hsum : kFibRootPos k + kFibRootNeg k = k := kFibRootPos_add_kFibRootNeg k
  rw [abs_div, abs_of_pos hpos, abs_of_neg hneg, div_lt_one hpos]
  linarith

/-- For `0 < k`, consecutive `k`-Fibonacci ratios `kFib k (n + 1) / kFib k n` converge to
`kFibRootPos k`. -/
theorem tendsto_kFib_succ_div_kFib {k : ℝ} (hk : 0 < k) :
    Filter.Tendsto (fun n : ℕ ↦ kFib k (n + 1) / kFib k n) Filter.atTop
      (nhds (kFibRootPos k)) := by
  set a₁ : ℝ := kFibRootPos k
  set a₂ : ℝ := kFibRootNeg k
  set r : ℝ := a₂ / a₁
  have ha₁_pos : 0 < a₁ := kFibRootPos_pos_of_pos hk
  have ha₁_ne : a₁ ≠ 0 := ha₁_pos.ne'
  have hr_abs : |r| < 1 := abs_kFibRootNeg_div_kFibRootPos_lt_one hk
  have hdiff : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr (kFibRootNeg_lt_kFibRootPos k).ne'
  have hr_pow_lim : Filter.Tendsto (fun n : ℕ ↦ r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_abs
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (a₁ - a₂ * r ^ n) / (1 - r ^ n)) Filter.atTop
      (nhds a₁) := by
    have hnum : Filter.Tendsto (fun n : ℕ ↦ a₁ - a₂ * r ^ n) Filter.atTop (nhds (a₁ - a₂ * 0)) :=
      tendsto_const_nhds.sub (hr_pow_lim.const_mul a₂)
    have hden : Filter.Tendsto (fun n : ℕ ↦ 1 - r ^ n) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hr_pow_lim
    simpa [Pi.div_def] using hnum.div hden (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hr_ne_one : r ^ n ≠ 1 := by
    intro heq
    have h1 : |r ^ n| = 1 := by rw [heq, abs_one]
    rw [abs_pow] at h1
    have hlt : |r| ^ n < 1 := pow_lt_one₀ (abs_nonneg r) hr_abs (by omega)
    linarith
  have hden_ne : a₁ ^ n - a₂ ^ n ≠ 0 := by
    intro heq
    apply hr_ne_one
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero n ha₁_ne)]
    exact (sub_eq_zero.mp heq).symm
  have ha₁_pow_ne : a₁ ^ n ≠ 0 := pow_ne_zero n ha₁_ne
  rw [kFib_binet, kFib_binet, div_div_div_cancel_right₀ hdiff]
  calc
    (a₁ - a₂ * r ^ n) / (1 - r ^ n)
      = ((a₁ - a₂ * (a₂ / a₁) ^ n) * a₁ ^ n) / ((1 - (a₂ / a₁) ^ n) * a₁ ^ n) := by
        rw [mul_div_mul_right _ _ ha₁_pow_ne]
    _ = (a₁ ^ (n + 1) - a₂ ^ (n + 1)) / (a₁ ^ n - a₂ ^ n) := by
        rw [div_pow]
        field_simp [ha₁_ne, ha₁_pow_ne]
        rw [← pow_succ', ← pow_succ']

/-- For `0 < k`, the ratio `kFib k n / kFib k (n - 1)` converges to `kFibRootPos k`. -/
theorem tendsto_kFib_div_pred {k : ℝ} (hk : 0 < k) :
    Filter.Tendsto (fun n : ℕ ↦ kFib k n / kFib k (n - 1)) Filter.atTop
      (nhds (kFibRootPos k)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  simpa using tendsto_kFib_succ_div_kFib hk

/-- Specialization of `tendsto_kFib_div_pred` to positive natural parameters `1 ≤ k`. -/
theorem tendsto_kFib_natCast_div_pred {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ kFib (k : ℝ) n / kFib (k : ℝ) (n - 1)) Filter.atTop
      (nhds (kFibRootPos (k : ℝ))) :=
  tendsto_kFib_div_pred (Nat.cast_pos.mpr hk)

/-- At `k = 0`, even-indexed `kFib 0 (2 * m)` terms vanish identically. -/
theorem kFib_zero_two_mul (m : ℕ) : kFib 0 (2 * m) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, kFib_add_two]
    simp [ih]

/-- At `k = 0`, odd-indexed `kFib 0 (2 * m + 1)` terms equal `1`. -/
theorem kFib_zero_two_mul_add_one (m : ℕ) : kFib 0 (2 * m + 1) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, kFib_add_two]
    simp [ih]

/-- Counterexample for `k = 0`: `kFib 0 n / kFib 0 (n - 1)` is `0` for all `n ≥ 1`, whereas
`kFibRootPos 0 = 1`, so the ratio limit fails when the `0 < k` hypothesis is omitted. -/
theorem not_tendsto_kFib_zero_div_pred :
    ¬ Filter.Tendsto (fun n : ℕ ↦ kFib 0 n / kFib 0 (n - 1)) Filter.atTop
      (nhds (kFibRootPos 0)) := by
  intro hlim
  have hroot : kFibRootPos 0 = 1 := by
    rw [kFibRootPos_def, show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hzero : Filter.Tendsto (fun n : ℕ ↦ kFib 0 n / kFib 0 (n - 1)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, kFib_zero_two_mul, zero_div]
    · rw [Nat.add_sub_cancel, kFib_zero_two_mul, div_zero]
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero (hroot ▸ hlim)
  norm_num at h01

end KFibonacci

section FibonacciAsymptotics

/-! ### Fibonacci Binet formula, divergence, and ratio limits -/

/-- Binet's formula for Fibonacci numbers: `(Nat.fib n : ℝ) = (φ ^ n - ψ ^ n) / √5`. -/
theorem fib_binet_formula (n : ℕ) :
    (Nat.fib n : ℝ) = (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 :=
  Real.coe_fib_eq n

/-- The Fibonacci sequence diverges to `+∞` in `ℝ`. -/
theorem tendsto_fib_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.fib n : ℝ)) Filter.atTop Filter.atTop := by
  have hφ : Filter.Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio
  have hψ_abs : |Real.goldenConj| ≤ 1 := by
    rw [abs_le]
    exact ⟨Real.neg_one_lt_goldenConj.le, (Real.goldenConj_neg.trans zero_lt_one).le⟩
  have hψ_le : ∀ n : ℕ, Real.goldenConj ^ n ≤ 1 := fun n ↦
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hψ_abs)
  have hshift : Filter.Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ n + (-1))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1) hφ
  have hsub : Filter.Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ n - Real.goldenConj ^ n)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ by linarith [hψ_le n]) hshift
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (Real.goldenRatio ^ n - Real.goldenConj ^ n) / √5)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (Real.sqrt_pos.mpr (by norm_num)) hsub
  exact hdiv.congr fun n ↦ (fib_binet_formula n).symm

/-- The consecutive ratio `Nat.fib n / Nat.fib (n + 1)` converges to `Real.goldenRatio - 1`. -/
theorem tendsto_fib_div_fib_succ_eq_goldenRatio_sub_one :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.fib n : ℝ) / Nat.fib (n + 1)) Filter.atTop
      (nhds (Real.goldenRatio - 1)) := by
  have heq : -Real.goldenConj = Real.goldenRatio - 1 := by
    linarith [Real.goldenRatio_add_goldenConj]
  rw [← heq]
  exact tendsto_fib_div_fib_succ_atTop

/-- The consecutive ratio `Nat.fib n / Nat.fib (n - 1)` converges to `Real.goldenRatio`. -/
theorem tendsto_fib_div_fib_pred_eq_goldenRatio :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.fib n : ℝ) / Nat.fib (n - 1)) Filter.atTop
      (nhds Real.goldenRatio) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  simpa using tendsto_fib_succ_div_fib_atTop

/-- Proof-body discrepancy witness: `φ ≠ φ - 1`. -/
theorem goldenRatio_ne_goldenRatio_sub_one : Real.goldenRatio ≠ Real.goldenRatio - 1 := by
  linarith

/-- Proof-body discrepancy witness: `(1 + φ) / 2 ≠ φ - 1`. -/
theorem one_add_goldenRatio_div_two_ne_goldenRatio_sub_one :
    (1 + Real.goldenRatio) / 2 ≠ Real.goldenRatio - 1 := by
  intro heq
  have hlt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  linarith

/-- Counterexample refuting the binary-expansion claim in the proof of Theorem 3.7:
at `n = 2`, `(Nat.digits 2 2).count 1 % 3 = 1` whereas `List.fibonacciWord 2 = false`. -/
theorem fibWord_binary_ones_mod_three_false :
    ¬ ∀ n : ℕ, List.fibonacciWord n = decide ((Nat.digits 2 n).count 1 % 3 = 1) := by
  intro h
  have h2 := h 2
  rw [List.fibonacciWord_two] at h2
  have hdig : decide ((Nat.digits 2 2).count 1 % 3 = 1) = true := by decide
  rw [hdig] at h2
  exact Bool.false_ne_true h2

end FibonacciAsymptotics

section RightTriangle

/-! ### Fibonacci right-triangle theorem -/

/-- Pythagorean relation for the right triangle with legs `√(Nat.fib n)`, `√(Nat.fib (n + 1))`
and hypotenuse `√(Nat.fib (n + 2))`. -/
theorem fib_sqrt_pythagorean (n : ℕ) :
    (Real.sqrt (Nat.fib n : ℝ)) ^ 2 + (Real.sqrt (Nat.fib (n + 1) : ℝ)) ^ 2 =
      (Real.sqrt (Nat.fib (n + 2) : ℝ)) ^ 2 := by
  rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), Nat.fib_add_two]
  push_cast
  ring

/-- The limit of `√(Nat.fib (n + 2) / Nat.fib n)` as `n → ∞` equals `Real.goldenRatio`, not
`√Real.goldenRatio`. -/
theorem tendsto_sqrt_fib_add_two_div_fib :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((Nat.fib (n + 2) : ℝ) / Nat.fib n)) Filter.atTop
      (nhds Real.goldenRatio) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (n + 2) : ℝ) / Nat.fib (n + 1)) Filter.atTop
      (nhds Real.goldenRatio) :=
    tendsto_fib_succ_div_fib_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / Nat.fib n) Filter.atTop
      (nhds Real.goldenRatio) :=
    tendsto_fib_succ_div_fib_atTop
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ ((Nat.fib (n + 2) : ℝ) / Nat.fib (n + 1)) *
        ((Nat.fib (n + 1) : ℝ) / Nat.fib n))
      Filter.atTop (nhds (Real.goldenRatio * Real.goldenRatio)) :=
    h1.mul h2
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (n + 2) : ℝ) / Nat.fib n) Filter.atTop
      (nhds (Real.goldenRatio * Real.goldenRatio)) := by
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    exact div_mul_div_cancel₀ hpos.ne'
  have hsqrt := (Real.continuous_sqrt.tendsto (Real.goldenRatio * Real.goldenRatio)).comp hratio
  simpa [Function.comp_def, Real.sqrt_mul_self Real.goldenRatio_pos.le] using hsqrt

/-- `Real.goldenRatio ≠ √Real.goldenRatio` because `1 < Real.goldenRatio`. -/
theorem goldenRatio_ne_sqrt_goldenRatio : Real.goldenRatio ≠ Real.sqrt Real.goldenRatio := by
  intro heq
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio := by
    calc
      Real.goldenRatio ^ 2 = (Real.sqrt Real.goldenRatio) ^ 2 := by rw [← heq]
      _ = Real.goldenRatio := Real.sq_sqrt Real.goldenRatio_pos.le
  nlinarith [Real.one_lt_goldenRatio]

/-- Literal refutation of Theorem 3.6: `√(Nat.fib (n + 2) / Nat.fib n)` does not converge
to `√Real.goldenRatio`. -/
theorem not_tendsto_sqrt_fib_add_two_div_fib_sqrt_goldenRatio :
    ¬ Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((Nat.fib (n + 2) : ℝ) / Nat.fib n)) Filter.atTop
      (nhds (Real.sqrt Real.goldenRatio)) := by
  intro h
  exact goldenRatio_ne_sqrt_goldenRatio
    (tendsto_nhds_unique tendsto_sqrt_fib_add_two_div_fib h)

/-- Repaired hypotenuse-to-adjacent theorem: `√(Nat.fib (n + 2) / Nat.fib (n + 1))` converges
to `√Real.goldenRatio`. -/
theorem tendsto_sqrt_fib_add_two_div_fib_succ :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((Nat.fib (n + 2) : ℝ) / Nat.fib (n + 1))) Filter.atTop
      (nhds (Real.sqrt Real.goldenRatio)) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (n + 2) : ℝ) / Nat.fib (n + 1)) Filter.atTop
      (nhds Real.goldenRatio) :=
    tendsto_fib_succ_div_fib_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  exact (Real.continuous_sqrt.tendsto Real.goldenRatio).comp h1

end RightTriangle

section IntegralRepresentation

/-! ### Integral representation and exponential-sum observation -/

/-- Integrand `exp (-x * (1 + 1 / τ)) * x ^ (k - 1)` from the integral representation of
Fibonacci word density. -/
noncomputable def densityIntegrand (k τ x : ℝ) : ℝ :=
  Real.exp (-x * (1 + 1 / τ)) * x ^ (k - 1)

/-- Definitional unfolding of `densityIntegrand`. -/
theorem densityIntegrand_def (k τ x : ℝ) :
    densityIntegrand k τ x = Real.exp (-x * (1 + 1 / τ)) * x ^ (k - 1) :=
  rfl

/-- Disproof of the `a > b` (`b < a`) condition in the integral representation: because `0 ≤ b < a`
for `a, b : ℕ`, reversing endpoints makes the integral nonpositive. -/
theorem integral_densityIntegrand_le_zero_of_lt {a b : ℕ} (hab : b < a) (k τ : ℝ) :
    (∫ x in (a : ℝ)..(b : ℝ), densityIntegrand k τ x) ≤ 0 := by
  rw [intervalIntegral.integral_symm (b : ℝ) (a : ℝ), neg_nonpos]
  refine intervalIntegral.integral_nonneg (Nat.cast_le.mpr hab.le) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg b) hx.1
  rw [densityIntegrand_def]
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0 _)

/-- When `b < a` in `ℕ`, the integral `∫ x in a..b, densityIntegrand k τ x` cannot equal
`Real.goldenRatio - 1`. -/
theorem not_tendsto_integral_densityIntegrand_of_lt {a b : ℕ} (hab : b < a) (k τ : ℝ) :
    (∫ x in (a : ℝ)..(b : ℝ), densityIntegrand k τ x) ≠ Real.goldenRatio - 1 := by
  have hle := integral_densityIntegrand_le_zero_of_lt hab k τ
  have hpos : (0 : ℝ) < Real.goldenRatio - 1 := sub_pos.mpr Real.one_lt_goldenRatio
  linarith

/-- Consequently, the constant sequence `n ↦ ∫ x in a..b, densityIntegrand k τ x` does not
converge to `Real.goldenRatio - 1` when `b < a`. -/
theorem not_tendsto_const_integral_densityIntegrand_of_lt {a b : ℕ} (hab : b < a) (k τ : ℝ) :
    ¬ Filter.Tendsto (fun _ : ℕ ↦ ∫ x in (a : ℝ)..(b : ℝ), densityIntegrand k τ x)
      Filter.atTop (nhds (Real.goldenRatio - 1)) := by
  rw [tendsto_const_nhds_iff]
  exact not_tendsto_integral_densityIntegrand_of_lt hab k τ

private lemma integral_exp_neg_mul_zero_one {c : ℝ} (hc : c ≠ 0) :
    (∫ x in (0 : ℝ)..(1 : ℝ), Real.exp (-c * x)) = (1 - Real.exp (-c)) / c := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ Real.exp (-c * y) / (-c)) (Real.exp (-c * x)) x := by
    intro x _
    have hid : HasDerivAt (fun y : ℝ ↦ -c * y) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-c * y)) (Real.exp (-c * x) * (-c)) x :=
      (Real.hasDerivAt_exp _).comp x hid
    convert hexp.div_const (-c) using 1
    field_simp [hc]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-c * x)) MeasureTheory.volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.exp_zero]
  field_simp [hc]
  ring

/-- Repaired integral representation for `a = 0 < b = 1` and `k = 1`: there exists `0 < τ` such
that `∫ x in 0..1, densityIntegrand 1 τ x = Real.goldenRatio - 1`. -/
theorem exists_pos_tau_integral_densityIntegrand_eq_goldenRatio_sub_one :
    ∃ τ : ℝ, 0 < τ ∧
      (∫ x in (0 : ℝ)..(1 : ℝ), densityIntegrand 1 τ x) = Real.goldenRatio - 1 := by
  let g : ℝ → ℝ := fun c ↦ (1 - Real.exp (-c)) / c
  have hcont : ContinuousOn g (Set.Icc (1 : ℝ) 2) := by
    refine ContinuousOn.div
      (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
      continuousOn_id fun c hc ↦ ?_
    linarith [hc.1]
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt5_lt : Real.sqrt 5 < 2.24 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hφ_gt : (1 : ℝ) / 2 < Real.goldenRatio - 1 := by
    rw [Real.goldenRatio]
    linarith
  have hφ_lt : Real.goldenRatio - 1 < 0.62 := by
    rw [Real.goldenRatio]
    linarith
  have hg2_lt : g 2 < Real.goldenRatio - 1 := by
    have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
    have hg2 : g 2 < 1 / 2 := by
      dsimp only [g]
      linarith
    exact hg2.trans hφ_gt
  have hg1_gt : Real.goldenRatio - 1 < g 1 := by
    have hexp1 : Real.exp (-1) < 1 / 2.7182818283 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num), one_div, inv_inv]
      exact Real.exp_one_gt_d9
    have hg1 : 0.63 < g 1 := by
      dsimp only [g]
      rw [div_one]
      linarith
    exact hφ_lt.trans (by linarith)
  have hmem : Real.goldenRatio - 1 ∈ Set.Icc (g 2) (g 1) :=
    ⟨hg2_lt.le, hg1_gt.le⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont hmem
  have hc_ne_one : c ≠ 1 := by
    intro hc1
    rw [hc1] at hc_eq
    linarith
  have hc_gt_one : 1 < c := lt_of_le_of_ne hc_mem.1 hc_ne_one.symm
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
  refine ⟨1 / (c - 1), div_pos zero_lt_one (sub_pos.mpr hc_gt_one), ?_⟩
  have hc_τ : 1 + 1 / (1 / (c - 1)) = c := by
    field_simp [sub_ne_zero.mpr hc_gt_one.ne']
    ring
  have hint_eq : (∫ x in (0 : ℝ)..(1 : ℝ), densityIntegrand 1 (1 / (c - 1)) x) =
      ∫ x in (0 : ℝ)..(1 : ℝ), Real.exp (-c * x) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [densityIntegrand_def, sub_self, Real.rpow_zero, mul_one, hc_τ, mul_comm (-x) c]
    ring_nf
  rw [hint_eq, integral_exp_neg_mul_zero_one hc_pos.ne']
  exact hc_eq

/-- The exponential-sum approximation `exp (- ∑ k ∈ Icc 1 n, (φ - 1))` converges to `0`. -/
theorem tendsto_exp_neg_sum_goldenRatio_sub_one :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (- ∑ _k ∈ Finset.Icc 1 n, (Real.goldenRatio - 1)))
      Filter.atTop (nhds 0) := by
  have hpos : 0 < Real.goldenRatio - 1 := sub_pos.mpr Real.one_lt_goldenRatio
  have hmul : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.goldenRatio - 1))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hpos tendsto_natCast_atTop_atTop
  have hneg : Filter.Tendsto (fun n : ℕ ↦ -((n : ℝ) * (Real.goldenRatio - 1)))
      Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hmul
  have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * (Real.goldenRatio - 1))))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  refine hexp.congr fun n ↦ ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- The limiting value `0` of the exponential-sum approximation differs from `φ - 1`. -/
theorem zero_ne_goldenRatio_sub_one : (0 : ℝ) ≠ Real.goldenRatio - 1 := by
  linarith [Real.one_lt_goldenRatio]

/-- Consequently, `exp (- ∑ k ∈ Icc 1 n, (φ - 1))` does not converge to `φ - 1`. -/
theorem not_tendsto_exp_neg_sum_goldenRatio_sub_one :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (- ∑ _k ∈ Finset.Icc 1 n, (Real.goldenRatio - 1)))
      Filter.atTop (nhds (Real.goldenRatio - 1)) := by
  intro h
  exact zero_ne_goldenRatio_sub_one
    (tendsto_nhds_unique tendsto_exp_neg_sum_goldenRatio_sub_one h)

end IntegralRepresentation

section CatalanRatios

/-! ### Catalan numbers and Fibonacci ratios -/

/-- Real-valued closed form `(catalan n : ℝ) = (Nat.centralBinom n : ℝ) / ((n : ℝ) + 1)`. -/
theorem catalanFormula_eq (n : ℕ) :
    (catalan n : ℝ) = (Nat.centralBinom n : ℝ) / ((n : ℝ) + 1) := by
  have hmul : ((n : ℝ) + 1) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  rw [eq_div_iff (by positivity), mul_comm]
  exact hmul

private lemma catalan_mono : Monotone catalan := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  have hrec := Nat.add_two_mul_catalan_succ m
  have hle : (m + 2) * catalan m ≤ (m + 2) * catalan (m + 1) := by
    rw [hrec]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left hle (by omega)

/-- For `3 ≤ n`, `5 ≤ catalan n`. -/
theorem five_le_catalan_of_three_le {n : ℕ} (hn : 3 ≤ n) : 5 ≤ catalan n := by
  calc
    5 = catalan 3 := catalan_three.symm
    _ ≤ catalan n := catalan_mono hn

/-- For `3 ≤ n`, `Nat.fib (catalan n) = Nat.fib (catalan n - 1) + Nat.fib (catalan n - 2)`. -/
theorem fib_catalan_recurrence {n : ℕ} (hn : 3 ≤ n) :
    Nat.fib (catalan n) = Nat.fib (catalan n - 1) + Nat.fib (catalan n - 2) := by
  have h5 : 5 ≤ catalan n := five_le_catalan_of_three_le hn
  have hsplit : catalan n = (catalan n - 2) + 2 := by omega
  have hprev : catalan n - 1 = (catalan n - 2) + 1 := by omega
  nth_rw 1 [hsplit]
  rw [Nat.fib_add_two, ← hprev, add_comm]

/-- Table 1 discrepancy at `n = 1`: `(Nat.centralBinom 1 : ℝ) / 2 - 1 = 0 ≠ -1 / 2`. -/
theorem table_one_catalan_sub_one_one :
    (Nat.centralBinom 1 : ℝ) / 2 - 1 = 0 ∧ (Nat.centralBinom 1 : ℝ) / 2 - 1 ≠ -1 / 2 := by
  norm_num [Nat.centralBinom, Nat.choose]

/-- Table 1 discrepancy at `n = 2`: `(Nat.centralBinom 2 : ℝ) / 3 - 1 = 1 ≠ -1 / 3`. -/
theorem table_one_catalan_sub_one_two :
    (Nat.centralBinom 2 : ℝ) / 3 - 1 = 1 ∧ (Nat.centralBinom 2 : ℝ) / 3 - 1 ≠ -1 / 3 := by
  norm_num [Nat.centralBinom, Nat.choose]

/-- The entries `-1/2, -1/3, 1/4, 9/5` in Table 1 match `(Nat.centralBinom n : ℝ) / (n + 1)^2 - 1`
at `n = 1, 2, 3, 4`. -/
theorem table_one_squared_denom_witness :
    ((Nat.centralBinom 1 : ℝ) / ((1 + 1 : ℝ) ^ 2) - 1 = -1 / 2) ∧
      ((Nat.centralBinom 2 : ℝ) / ((2 + 1 : ℝ) ^ 2) - 1 = -1 / 3) ∧
      ((Nat.centralBinom 3 : ℝ) / ((3 + 1 : ℝ) ^ 2) - 1 = 1 / 4) ∧
      ((Nat.centralBinom 4 : ℝ) / ((4 + 1 : ℝ) ^ 2) - 1 = 9 / 5) := by
  norm_num [Nat.centralBinom, Nat.choose]

private lemma le_catalan (n : ℕ) : n ≤ catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hpos : 0 < catalan (m + 1) := Nat.lt_of_lt_of_le (Nat.succ_pos m) ih
      have hrec := Nat.add_two_mul_catalan_succ (m + 1)
      have hlt : (m + 3) * catalan (m + 1) < (m + 3) * catalan (m + 2) := by
        rw [show m + 3 = (m + 1) + 2 by omega, hrec]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
      have hcat_lt : catalan (m + 1) < catalan (m + 2) :=
        Nat.lt_of_mul_lt_mul_left hlt
      rw [show m + 1 + 1 = m + 2 by omega]
      omega

/-- The Catalan sequence `catalan` tends to `+∞`. -/
theorem tendsto_catalan_atTop : Filter.Tendsto catalan Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono le_catalan Filter.tendsto_id

/-- The Catalan-indexed ratio `Nat.fib (catalan n + 1) / Nat.fib (catalan n)` converges to
`Real.goldenRatio`. -/
theorem tendsto_fib_catalan_succ_div_fib_catalan :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (catalan n + 1) : ℝ) / Nat.fib (catalan n))
      Filter.atTop (nhds Real.goldenRatio) :=
  tendsto_fib_succ_div_fib_atTop.comp tendsto_catalan_atTop

/-- Literal refutation of the Section 4 limit theorem:
`Nat.fib (catalan n + 1) / Nat.fib (catalan n)` does not converge to `1` because
`1 < Real.goldenRatio`. -/
theorem not_tendsto_fib_catalan_succ_div_fib_catalan_one :
    ¬ Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (catalan n + 1) : ℝ) / Nat.fib (catalan n))
      Filter.atTop (nhds 1) := by
  intro h
  have heq : Real.goldenRatio = 1 :=
    tendsto_nhds_unique tendsto_fib_catalan_succ_div_fib_catalan h
  linarith [Real.one_lt_goldenRatio]

/-- The reciprocal Catalan-indexed ratio `Nat.fib (catalan n) / Nat.fib (catalan n + 1)`
converges to `Real.goldenRatio - 1`. -/
theorem tendsto_fib_catalan_div_fib_catalan_succ :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (catalan n) : ℝ) / Nat.fib (catalan n + 1))
      Filter.atTop (nhds (Real.goldenRatio - 1)) :=
  tendsto_fib_div_fib_succ_eq_goldenRatio_sub_one.comp tendsto_catalan_atTop

/-- Consequently, `Nat.fib (catalan n) / Nat.fib (catalan n + 1)` also does not converge to `1`. -/
theorem not_tendsto_fib_catalan_div_fib_catalan_succ_one :
    ¬ Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (catalan n) : ℝ) / Nat.fib (catalan n + 1))
      Filter.atTop (nhds 1) := by
  intro h
  have heq : Real.goldenRatio - 1 = 1 :=
    tendsto_nhds_unique tendsto_fib_catalan_div_fib_catalan_succ h
  linarith [Real.goldenRatio_lt_two]

/-- Auxiliary factorial-ratio function `(((n + 1) * (n!) ^ 2) + (2 * n)!) / (2 * n)!` used in
the proof of Section 4. -/
noncomputable def catalanAux (n : ℕ) : ℝ :=
  (((n + 1 : ℝ) * (Nat.factorial n : ℝ) ^ 2) + (Nat.factorial (2 * n) : ℝ)) /
    (Nat.factorial (2 * n) : ℝ)

/-- Definitional unfolding of `catalanAux`. -/
theorem catalanAux_def (n : ℕ) :
    catalanAux n =
      (((n + 1 : ℝ) * (Nat.factorial n : ℝ) ^ 2) + (Nat.factorial (2 * n) : ℝ)) /
        (Nat.factorial (2 * n) : ℝ) :=
  rfl

/-- Exact algebraic identity `catalanAux n = 1 + 1 / (catalan n : ℝ)`. -/
theorem catalanAux_eq_one_add_inv_catalan (n : ℕ) :
    catalanAux n = 1 + 1 / (catalan n : ℝ) := by
  have hchoose :
      Nat.centralBinom n * Nat.factorial n * Nat.factorial n = Nat.factorial (2 * n) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    simpa [Nat.centralBinom_eq_two_mul_choose, show 2 * n - n = n by omega] using h
  have hcat_nat :
      (n + 1) * catalan n * Nat.factorial n * Nat.factorial n = Nat.factorial (2 * n) := by
    rw [succ_mul_catalan_eq_centralBinom]
    exact hchoose
  have hcat_real : ((n + 1 : ℝ) * (catalan n : ℝ)) * (Nat.factorial n : ℝ) ^ 2 =
      (Nat.factorial (2 * n) : ℝ) := by
    have hcast : (((n + 1) * catalan n * Nat.factorial n * Nat.factorial n : ℕ) : ℝ) =
        (Nat.factorial (2 * n) : ℝ) := by
      exact_mod_cast hcat_nat
    push_cast at hcast
    linear_combination hcast
  have hcat_nat_pos : 0 < catalan n := match n with
    | 0 => by simp
    | m + 1 => Nat.lt_of_lt_of_le (Nat.succ_pos m) (le_catalan (m + 1))
  have hcat_pos : (0 : ℝ) < (catalan n : ℝ) := Nat.cast_pos.mpr hcat_nat_pos
  rw [catalanAux_def, ← hcat_real]
  field_simp [hcat_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity),
    (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne']
  ring

/-- `catalanAux n` converges to `1` as `n → ∞`. -/
theorem tendsto_catalanAux_one :
    Filter.Tendsto catalanAux Filter.atTop (nhds 1) := by
  have hcast : Filter.Tendsto (fun n : ℕ ↦ (catalan n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_catalan_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (catalan n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hcast
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 + 1 / (catalan n : ℝ)) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hinv
  rw [add_zero] at hlim
  exact hlim.congr fun n ↦ (catalanAux_eq_one_add_inv_catalan n).symm

/-- Consequently, the ratio `catalanAux (catalan n + 1) / catalanAux (catalan n)` converges to
`1`, explaining the intended value `1` obtained in the proof of Section 4. -/
theorem tendsto_catalanAux_catalan_ratio_one :
    Filter.Tendsto (fun n : ℕ ↦ catalanAux (catalan n + 1) / catalanAux (catalan n))
      Filter.atTop (nhds 1) := by
  have hsucc : Filter.Tendsto (fun n : ℕ ↦ catalan n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.le_succ (catalan n)) tendsto_catalan_atTop
  have hnum : Filter.Tendsto (fun n : ℕ ↦ catalanAux (catalan n + 1)) Filter.atTop (nhds 1) :=
    tendsto_catalanAux_one.comp hsucc
  have hden : Filter.Tendsto (fun n : ℕ ↦ catalanAux (catalan n)) Filter.atTop (nhds 1) :=
    tendsto_catalanAux_one.comp tendsto_catalan_atTop
  simpa [Pi.div_def] using hnum.div hden one_ne_zero

end CatalanRatios

section FuzzyFibonacciWord

/-! ### Fuzzy Fibonacci word -/

/-- Minimum-conjunction fuzzy membership degree of a finite word `w : List α` under a character
membership assignment `μ : α → Set.Icc (0 : ℝ) 1`. -/
def fuzzyWordMembership {α : Type*} (μ : α → Set.Icc (0 : ℝ) 1) (w : List α) : ℝ :=
  w.foldl (fun acc x ↦ min acc (μ x : ℝ)) 1

/-- Definitional unfolding of `fuzzyWordMembership`. -/
theorem fuzzyWordMembership_def {α : Type*} (μ : α → Set.Icc (0 : ℝ) 1) (w : List α) :
    fuzzyWordMembership μ w = w.foldl (fun acc x ↦ min acc (μ x : ℝ)) 1 :=
  rfl

private lemma foldl_min_eq_min_foldl {α : Type*} (μ : α → Set.Icc (0 : ℝ) 1)
    (w : List α) {c : ℝ} (hc : c ≤ 1) :
    w.foldl (fun acc x ↦ min acc (μ x : ℝ)) c =
      min c (w.foldl (fun acc x ↦ min acc (μ x : ℝ)) 1) := by
  induction w generalizing c with
  | nil =>
    simp [min_eq_left hc]
  | cons x xs ih =>
    have hx_le : (μ x : ℝ) ≤ 1 := (μ x).2.2
    have hcx_le : min c (μ x : ℝ) ≤ 1 := (min_le_right _ _).trans hx_le
    have h1x : min 1 (μ x : ℝ) = (μ x : ℝ) := min_eq_right hx_le
    simp only [List.foldl_cons]
    rw [ih hcx_le, h1x, ih hx_le, min_assoc]

/-- Membership of any finite word under `fuzzyWordMembership` lies in `[0, 1]`. -/
theorem fuzzyWordMembership_nonneg {α : Type*} (μ : α → Set.Icc (0 : ℝ) 1) (w : List α) :
    0 ≤ fuzzyWordMembership μ w := by
  have haux : ∀ (c : ℝ), 0 ≤ c →
      0 ≤ w.foldl (fun acc x ↦ min acc (μ x : ℝ)) c := by
    induction w with
    | nil => intro c hc; exact hc
    | cons x xs ih =>
      intro c hc
      simp only [List.foldl_cons]
      exact ih _ (le_min hc (μ x).2.1)
  exact haux 1 zero_le_one

/-- Membership of any finite word under `fuzzyWordMembership` is at most `1`. -/
theorem fuzzyWordMembership_le_one {α : Type*} (μ : α → Set.Icc (0 : ℝ) 1) (w : List α) :
    fuzzyWordMembership μ w ≤ 1 := by
  have haux : ∀ (c : ℝ), c ≤ 1 →
      w.foldl (fun acc x ↦ min acc (μ x : ℝ)) c ≤ 1 := by
    induction w with
    | nil => intro c hc; exact hc
    | cons x xs ih =>
      intro c hc
      simp only [List.foldl_cons]
      exact ih _ ((min_le_left _ _).trans hc)
  exact haux 1 le_rfl

/-- Fuzzy membership of the empty word is `1`. -/
@[simp, grind =]
theorem fuzzyWordMembership_nil {α : Type*} (μ : α → Set.Icc (0 : ℝ) 1) :
    fuzzyWordMembership μ [] = 1 :=
  rfl

/-- Fuzzy membership of a prepended word `x :: w` equals
`min (μ x : ℝ) (fuzzyWordMembership μ w)`. -/
@[simp, grind =]
theorem fuzzyWordMembership_cons {α : Type*} (μ : α → Set.Icc (0 : ℝ) 1) (x : α) (w : List α) :
    fuzzyWordMembership μ (x :: w) = min (μ x : ℝ) (fuzzyWordMembership μ w) := by
  rw [fuzzyWordMembership_def, List.foldl_cons, min_eq_right (μ x).2.2]
  exact foldl_min_eq_min_foldl μ w (μ x).2.2

/-- Fuzzy membership distributes over list concatenation as `min`. -/
@[simp, grind =]
theorem fuzzyWordMembership_append {α : Type*} (μ : α → Set.Icc (0 : ℝ) 1) (w₁ w₂ : List α) :
    fuzzyWordMembership μ (w₁ ++ w₂) =
      min (fuzzyWordMembership μ w₁) (fuzzyWordMembership μ w₂) := by
  rw [fuzzyWordMembership_def, List.foldl_append]
  exact foldl_min_eq_min_foldl μ w₂ (fuzzyWordMembership_le_one μ w₁)

/-- Symbolic Fibonacci concatenation sequence `F(0) = [b]`, `F(1) = [a]`,
`F(n + 2) = F(n + 1) ++ F(n)`. -/
def fuzzyFibWord {α : Type*} (a b : α) : ℕ → List α
  | 0 => [b]
  | 1 => [a]
  | n + 2 => fuzzyFibWord a b (n + 1) ++ fuzzyFibWord a b n

/-- Definitional unfolding of `fuzzyFibWord`. -/
theorem fuzzyFibWord_def {α : Type*} (a b : α) (n : ℕ) :
    fuzzyFibWord a b n = match n with
      | 0 => [b]
      | 1 => [a]
      | n + 2 => fuzzyFibWord a b (n + 1) ++ fuzzyFibWord a b n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Base word `fuzzyFibWord a b 0 = [b]`. -/
@[simp, grind =]
theorem fuzzyFibWord_zero {α : Type*} (a b : α) : fuzzyFibWord a b 0 = [b] :=
  rfl

/-- Base word `fuzzyFibWord a b 1 = [a]`. -/
@[simp, grind =]
theorem fuzzyFibWord_one {α : Type*} (a b : α) : fuzzyFibWord a b 1 = [a] :=
  rfl

/-- Concatenation recurrence
`fuzzyFibWord a b (n + 2) = fuzzyFibWord a b (n + 1) ++ fuzzyFibWord a b n`. -/
@[simp, grind =]
theorem fuzzyFibWord_add_two {α : Type*} (a b : α) (n : ℕ) :
    fuzzyFibWord a b (n + 2) = fuzzyFibWord a b (n + 1) ++ fuzzyFibWord a b n :=
  rfl

/-- Evaluation `fuzzyFibWord a b 2 = [a, b]`. -/
theorem fuzzyFibWord_two {α : Type*} (a b : α) : fuzzyFibWord a b 2 = [a, b] :=
  rfl

/-- Evaluation `fuzzyFibWord a b 3 = [a, b, a]`. -/
theorem fuzzyFibWord_three {α : Type*} (a b : α) : fuzzyFibWord a b 3 = [a, b, a] :=
  rfl

/-- Evaluation `fuzzyFibWord a b 4 = [a, b, a, a, b]`. -/
theorem fuzzyFibWord_four {α : Type*} (a b : α) : fuzzyFibWord a b 4 = [a, b, a, a, b] :=
  rfl

/-- Example fuzzy membership assignment from Section 4.1 (`a = false` with degree `0.8`,
`b = true` with degree `0.5`). -/
def exampleFuzzyMembership : Bool → Set.Icc (0 : ℝ) 1
  | false => ⟨0.8, by norm_num⟩
  | true => ⟨0.5, by norm_num⟩

/-- Exact evaluation of `fuzzyWordMembership exampleFuzzyMembership` on `F(0), F(1), F(2), F(3)`,
`F(4)`, and per-letter pairs for `F(2)` and `F(3)`, matching Section 4.1
(`min 0.5 0.8 = 0.5`). -/
theorem fuzzyWordMembership_example_fib :
    fuzzyWordMembership exampleFuzzyMembership (fuzzyFibWord false true 0) = 0.5 ∧
      fuzzyWordMembership exampleFuzzyMembership (fuzzyFibWord false true 1) = 0.8 ∧
      fuzzyWordMembership exampleFuzzyMembership (fuzzyFibWord false true 2) = 0.5 ∧
      fuzzyWordMembership exampleFuzzyMembership (fuzzyFibWord false true 3) = 0.5 ∧
      fuzzyWordMembership exampleFuzzyMembership (fuzzyFibWord false true 4) = 0.5 ∧
      (fuzzyFibWord false true 2).map (fun x ↦ (x, (exampleFuzzyMembership x : ℝ))) =
        [(false, 0.8), (true, 0.5)] ∧
      (fuzzyFibWord false true 3).map (fun x ↦ (x, (exampleFuzzyMembership x : ℝ))) =
        [(false, 0.8), (true, 0.5), (false, 0.8)] := by
  simp only [fuzzyFibWord_zero, fuzzyFibWord_one, fuzzyFibWord_two, fuzzyFibWord_three,
    fuzzyFibWord_four, fuzzyWordMembership_cons, fuzzyWordMembership_nil, List.map_cons,
    List.map_nil, exampleFuzzyMembership]
  norm_num

/-- For all `n : ℕ`, `fuzzyWordMembership exampleFuzzyMembership (fuzzyFibWord false true (n + 2))`
stabilizes at `0.5 = min 0.5 0.8`. -/
theorem fuzzyWordMembership_example_add_two (n : ℕ) :
    fuzzyWordMembership exampleFuzzyMembership (fuzzyFibWord false true (n + 2)) = 0.5 := by
  induction n using Nat.twoStepInduction with
  | zero => exact fuzzyWordMembership_example_fib.2.2.1
  | one => exact fuzzyWordMembership_example_fib.2.2.2.1
  | more k ih0 ih1 =>
    rw [show k + 2 + 2 = (k + 2) + 2 by omega, fuzzyFibWord_add_two,
      fuzzyWordMembership_append, ih1, ih0, min_self]

end FuzzyFibonacciWord

end Papers.arxiv_2504_04087
