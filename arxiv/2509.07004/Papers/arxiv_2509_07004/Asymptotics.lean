module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "Arithmetic and
   Asymptotic Properties of Restricted Totient Sums", arXiv:2509.07004 (v1),
   https://arxiv.org/abs/2509.07004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07004.Defs
public import Papers.arxiv_2509_07004.Identities

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Asymptotic Expansions for Restricted Totient Sums and Their Averages

This module formalizes Section 5 (*Asymptotic Expansions*) of Es-said En-naoui,
*Arithmetic and Asymptotic Properties of Restricted Totient Sums* (`arXiv:2509.07004v1`).

## Main declarations

- `exists_abs_divisibleTotientSum_sub_le`, `exists_abs_divisibleTotientSumReal_sub_le`:
  uniform (absolute-constant) asymptotic bounds for $\Delta(n, p)$ and $\Delta(x, p)$:
  $\Delta(x, p) = \frac{3}{\pi^2 (p + 1)} x^2 + O(x \log x)$ with an implied constant
  independent of both the prime $p$ and $x \ge 2$.
- `divisibleTotientSum_isBigO`, `divisibleTotientSumReal_isBigO`:
  `Asymptotics.IsBigO Filter.atTop` formulations of the main asymptotic expansion.
- `exists_abs_sum_divisibleTotientSum_sub_le`, `sum_divisibleTotientSum_isBigO`:
  cumulative sum asymptotic
  $\sum_{k=1}^n \Delta(k, p) = \frac{1}{\pi^2 (p + 1)} n^3 + O(n^2 \log n)$.
- `exists_abs_avg_divisibleTotientSum_sub_le`, `avg_divisibleTotientSum_isBigO`:
  average-order asymptotic
  $\frac{1}{n} \sum_{k=1}^n \Delta(k, p) = \frac{1}{\pi^2 (p + 1)} n^2 + O(n \log n)$.

## Source correspondence

- `Totient_Sums.tex` (`arXiv:2509.07004v1`):
  - Section 5 Theorem `\label{the_princ}` (`Totient_Sums.tex:362-408`):
    `exists_abs_divisibleTotientSum_sub_le`, `exists_abs_divisibleTotientSumReal_sub_le`,
    `divisibleTotientSum_isBigO`, `divisibleTotientSumReal_isBigO`.
  - Section 5 Theorem `\label{thm:sum-and-average}`, Eq. `\label{eq:sumDelta}` and
    Eq. `\label{eq:avgDelta}` (`Totient_Sums.tex:410-473`):
    `exists_abs_sum_divisibleTotientSum_sub_le`, `sum_divisibleTotientSum_isBigO`,
    `exists_abs_avg_divisibleTotientSum_sub_le`, `avg_divisibleTotientSum_isBigO`.
-/

public section

namespace Papers.arxiv_2509_07004

section MainAsymptotic

private lemma geom_sum_Icc_real {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, r ^ j = r * (1 - r ^ n) / (1 - r) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [eq_div_iff h1r]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), add_mul, ih]
    ring

private lemma geom_tail_factor_le_one {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 n, ((p : ℝ)⁻¹) ^ j ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hr_ne : (p : ℝ)⁻¹ ≠ 1 := inv_ne_one.mpr (by linarith)
  rw [geom_sum_Icc_real hr_ne n]
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hfactor : ((p : ℝ) - 1) * ((p : ℝ)⁻¹ * (1 - ((p : ℝ)⁻¹) ^ n) / (1 - (p : ℝ)⁻¹)) =
      1 - ((p : ℝ)⁻¹) ^ n := by
    field_simp [hp_ne, hp1_ne]
  rw [hfactor]
  have hnonneg : 0 ≤ ((p : ℝ)⁻¹) ^ n := by positivity
  linarith

private lemma geom_sq_identity {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 n, 3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2 =
      3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2 * (1 - (((p : ℝ) ^ 2)⁻¹) ^ n) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp_sub1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp_add1 : (p : ℝ) + 1 ≠ 0 := by linarith
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  have hsum_rewrite : (∑ j ∈ Finset.Icc 1 n, 3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2) =
      (3 / Real.pi ^ 2 * (n : ℝ) ^ 2) * ∑ j ∈ Finset.Icc 1 n, (((p : ℝ) ^ 2)⁻¹) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, ← pow_mul, mul_comm j 2, pow_mul, inv_pow]
    ring
  have hr_ne : ((p : ℝ) ^ 2)⁻¹ ≠ 1 := inv_ne_one.mpr (by nlinarith)
  rw [hsum_rewrite, geom_sum_Icc_real hr_ne n]
  have h1r : 1 - ((p : ℝ) ^ 2)⁻¹ = ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 := by
    rw [inv_eq_one_div]
    field_simp [hp_ne]
  rw [h1r, inv_eq_one_div ((p : ℝ) ^ 2)]
  have hpsq_eq : (p : ℝ) ^ 2 - 1 = ((p : ℝ) - 1) * ((p : ℝ) + 1) := by ring
  rw [hpsq_eq]
  field_simp [hp_ne, hp_sub1, hp_add1, hpi]

private lemma abs_totientPartialSum_div_pow_sub_le (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hbound : ∀ M : ℕ, 2 ≤ M →
      |(Nat.totientPartialSum M : ℝ) - 3 / Real.pi ^ 2 * (M : ℝ) ^ 2| ≤
        C₀ * (M : ℝ) * Real.log M)
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    |(Nat.totientPartialSum (n / p ^ j) : ℝ) -
        3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2| ≤
      (C₀ + (1 + 9 / Real.pi ^ 2) / Real.log 2) *
        ((n : ℝ) / (p : ℝ) ^ j) * Real.log n := by
  set M : ℕ := n / p ^ j
  set y : ℝ := (n : ℝ) / (p : ℝ) ^ j
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpj_pos : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hp_pos j
  have hy_nonneg : 0 ≤ y := by positivity
  have hMy : (M : ℝ) ≤ y := by
    rw [le_div_iff₀ hpj_pos]
    exact_mod_cast Nat.div_mul_le_self n (p ^ j)
  have hyM : y < (M : ℝ) + 1 := by
    rw [div_lt_iff₀ hpj_pos]
    have hlt : n < (M + 1) * p ^ j := by
      rw [Nat.add_one_mul]
      exact Nat.lt_div_mul_add (pow_pos hp.pos j)
    exact_mod_cast hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h1_le : 1 ≤ Real.log n / Real.log 2 := (one_le_div hlog2).mpr hlogn_ge
  have hpi_pos : 0 < 3 / Real.pi ^ 2 := by positivity [Real.pi_pos]
  rcases eq_or_ne M 0 with hM0 | hM_ne0
  · have hy1 : y < 1 := by
      rw [hM0, Nat.cast_zero, zero_add] at hyM
      exact hyM
    rw [hM0, Nat.totientPartialSum_zero, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
    have hysq_le_y : y ^ 2 ≤ y := by nlinarith
    have hcoeff1 : 3 / Real.pi ^ 2 ≤ 1 + 9 / Real.pi ^ 2 := by
      have h39 : 3 / Real.pi ^ 2 ≤ 9 / Real.pi ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    calc 3 / Real.pi ^ 2 * y ^ 2
        ≤ 3 / Real.pi ^ 2 * y := mul_le_mul_of_nonneg_left hysq_le_y hpi_pos.le
      _ ≤ (1 + 9 / Real.pi ^ 2) * y * 1 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hcoeff1 hy_nonneg
      _ ≤ (1 + 9 / Real.pi ^ 2) * y * (Real.log n / Real.log 2) := by gcongr
      _ = ((1 + 9 / Real.pi ^ 2) / Real.log 2) * y * Real.log n := by ring
      _ ≤ (C₀ + (1 + 9 / Real.pi ^ 2) / Real.log 2) * y * Real.log n := by
          have hlog_nonneg : 0 ≤ Real.log n := by linarith
          gcongr
          linarith
  · rcases eq_or_ne M 1 with hM1 | hM_ne1
    · have hy_ge1 : (1 : ℝ) ≤ y := by
        rw [hM1, Nat.cast_one] at hMy
        exact hMy
      have hy_lt2 : y < 2 := by
        rw [hM1, Nat.cast_one] at hyM
        linarith
      rw [hM1, Nat.totientPartialSum_one, Nat.cast_one]
      have hsplit : (1 : ℝ) - 3 / Real.pi ^ 2 * y ^ 2 =
          (1 - 3 / Real.pi ^ 2) - 3 / Real.pi ^ 2 * (y ^ 2 - 1) := by ring
      have hpi_lt1 : 3 / Real.pi ^ 2 ≤ 1 := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
        rw [div_le_one (by positivity [Real.pi_pos])]
        linarith
      have hysq : 0 ≤ y ^ 2 - 1 ∧ y ^ 2 - 1 ≤ 3 * y := ⟨by nlinarith, by nlinarith⟩
      rw [hsplit]
      calc |(1 - 3 / Real.pi ^ 2) - 3 / Real.pi ^ 2 * (y ^ 2 - 1)|
          ≤ |1 - 3 / Real.pi ^ 2| + |3 / Real.pi ^ 2 * (y ^ 2 - 1)| := abs_sub _ _
        _ = (1 - 3 / Real.pi ^ 2) + 3 / Real.pi ^ 2 * (y ^ 2 - 1) := by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (mul_nonneg hpi_pos.le hysq.1)]
        _ ≤ 1 + 3 / Real.pi ^ 2 * (3 * y) := by
            linarith [mul_le_mul_of_nonneg_left hysq.2 hpi_pos.le]
        _ ≤ (1 + 9 / Real.pi ^ 2) * y * 1 := by
            rw [mul_one, add_mul, one_mul]
            have h9_eq : 3 / Real.pi ^ 2 * (3 * y) = 9 / Real.pi ^ 2 * y := by ring
            linarith
        _ ≤ (1 + 9 / Real.pi ^ 2) * y * (Real.log n / Real.log 2) := by gcongr
        _ = ((1 + 9 / Real.pi ^ 2) / Real.log 2) * y * Real.log n := by ring
        _ ≤ (C₀ + (1 + 9 / Real.pi ^ 2) / Real.log 2) * y * Real.log n := by
            have hlog_nonneg : 0 ≤ Real.log n := by linarith
            gcongr
            linarith
    · have hM2 : 2 ≤ M := by
        rcases M with _ | _ | k
        · exact absurd rfl hM_ne0
        · exact absurd rfl hM_ne1
        · exact Nat.le_add_left 2 k
      have hMn : M ≤ n := Nat.div_le_self n (p ^ j)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hlogM_le : Real.log M ≤ Real.log n :=
        Real.log_le_log hM_pos (by exact_mod_cast hMn)
      have h1 : |(Nat.totientPartialSum M : ℝ) - 3 / Real.pi ^ 2 * (M : ℝ) ^ 2| ≤
          C₀ * y * Real.log n := by
        calc |(Nat.totientPartialSum M : ℝ) - 3 / Real.pi ^ 2 * (M : ℝ) ^ 2|
            ≤ C₀ * (M : ℝ) * Real.log M := hbound M hM2
          _ ≤ C₀ * y * Real.log n := by gcongr
      have hysq : 0 ≤ y ^ 2 - (M : ℝ) ^ 2 ∧ y ^ 2 - (M : ℝ) ^ 2 ≤ 2 * y := by
        refine ⟨by nlinarith, ?_⟩
        have hdiff1 : y - (M : ℝ) ≤ 1 := by linarith
        have hsum1 : y + (M : ℝ) ≤ 2 * y := by linarith
        nlinarith
      have h2 : |3 / Real.pi ^ 2 * (M : ℝ) ^ 2 - 3 / Real.pi ^ 2 * y ^ 2| ≤
          ((1 + 9 / Real.pi ^ 2) / Real.log 2) * y * Real.log n := by
        have habs : |3 / Real.pi ^ 2 * (M : ℝ) ^ 2 - 3 / Real.pi ^ 2 * y ^ 2| =
            3 / Real.pi ^ 2 * (y ^ 2 - (M : ℝ) ^ 2) := by
          rw [← mul_sub, abs_mul, abs_of_pos hpi_pos, abs_sub_comm, abs_of_nonneg hysq.1]
        rw [habs]
        have hcoeff2 : 6 / Real.pi ^ 2 ≤ 1 + 9 / Real.pi ^ 2 := by
          have h69 : 6 / Real.pi ^ 2 ≤ 9 / Real.pi ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith
        calc 3 / Real.pi ^ 2 * (y ^ 2 - (M : ℝ) ^ 2)
            ≤ 3 / Real.pi ^ 2 * (2 * y) := mul_le_mul_of_nonneg_left hysq.2 hpi_pos.le
          _ = (6 / Real.pi ^ 2) * y := by ring
          _ ≤ (1 + 9 / Real.pi ^ 2) * y * 1 := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right hcoeff2 hy_nonneg
          _ ≤ (1 + 9 / Real.pi ^ 2) * y * (Real.log n / Real.log 2) := by gcongr
          _ = ((1 + 9 / Real.pi ^ 2) / Real.log 2) * y * Real.log n := by ring
      have htri : (Nat.totientPartialSum M : ℝ) - 3 / Real.pi ^ 2 * y ^ 2 =
          ((Nat.totientPartialSum M : ℝ) - 3 / Real.pi ^ 2 * (M : ℝ) ^ 2) +
            (3 / Real.pi ^ 2 * (M : ℝ) ^ 2 - 3 / Real.pi ^ 2 * y ^ 2) := by ring
      rw [htri]
      calc |((Nat.totientPartialSum M : ℝ) - 3 / Real.pi ^ 2 * (M : ℝ) ^ 2) +
              (3 / Real.pi ^ 2 * (M : ℝ) ^ 2 - 3 / Real.pi ^ 2 * y ^ 2)|
          ≤ |(Nat.totientPartialSum M : ℝ) - 3 / Real.pi ^ 2 * (M : ℝ) ^ 2| +
              |3 / Real.pi ^ 2 * (M : ℝ) ^ 2 - 3 / Real.pi ^ 2 * y ^ 2| := abs_add_le _ _
        _ ≤ C₀ * y * Real.log n +
              ((1 + 9 / Real.pi ^ 2) / Real.log 2) * y * Real.log n := add_le_add h1 h2
        _ = (C₀ + (1 + 9 / Real.pi ^ 2) / Real.log 2) * y * Real.log n := by ring

/-- Theorem `\label{the_princ}` on `ℕ` with an absolute implied constant:
there exists an absolute constant `C > 0` such that for every prime `p` and every `n ≥ 2`,
$$\left|\Delta(n, p) - \frac{3}{\pi^2 (p + 1)}\,n^2\right| \le C n \log n.$$ -/
theorem exists_abs_divisibleTotientSum_sub_le :
    ∃ C > 0, ∀ p : ℕ, p.Prime → ∀ n : ℕ, 2 ≤ n →
      |(divisibleTotientSum n p : ℝ) -
          3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2| ≤
        C * (n : ℝ) * Real.log n := by
  obtain ⟨C₀, hC₀, hbound⟩ := Nat.exists_abs_totientPartialSum_sub_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₁ : ℝ := C₀ + (1 + 9 / Real.pi ^ 2) / Real.log 2
  have hC₁ : 0 < C₁ := by positivity [Real.pi_pos]
  refine ⟨C₁ + 1 / (Real.pi ^ 2 * Real.log 2), by positivity [Real.pi_pos], fun p hp n hn ↦ ?_⟩
  have hn_lt_pow : n < p ^ (n + 1) := by
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.two_le (n + 1)
  have hrec := congrArg (Nat.cast : ℕ → ℝ) (divisibleTotientSum_eq_mul_sum_of_lt_pow hp hn_lt_pow)
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one, Nat.cast_sum] at hrec
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h1_le : 1 ≤ Real.log n / Real.log 2 := (one_le_div hlog2).mpr hlogn_ge
  have hN_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have herr1 : |((p : ℝ) - 1) *
        ∑ j ∈ Finset.Icc 1 n, (Nat.totientPartialSum (n / p ^ j) : ℝ) -
      ((p : ℝ) - 1) *
        ∑ j ∈ Finset.Icc 1 n, 3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2| ≤
      C₁ * (n : ℝ) * Real.log n := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
    calc ((p : ℝ) - 1) *
          |∑ j ∈ Finset.Icc 1 n, (Nat.totientPartialSum (n / p ^ j) : ℝ) -
            ∑ j ∈ Finset.Icc 1 n, 3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2|
        ≤ ((p : ℝ) - 1) *
            ∑ j ∈ Finset.Icc 1 n,
              |(Nat.totientPartialSum (n / p ^ j) : ℝ) -
                3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2| := by
          rw [← Finset.sum_sub_distrib]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by linarith)
      _ ≤ ((p : ℝ) - 1) *
            ∑ j ∈ Finset.Icc 1 n, C₁ * ((n : ℝ) / (p : ℝ) ^ j) * Real.log n := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by linarith)
          exact abs_totientPartialSum_div_pow_sub_le C₀ hC₀ hbound hp hn j
      _ = (C₁ * (n : ℝ) * Real.log n) *
            (((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 n, ((p : ℝ)⁻¹) ^ j) := by
          have hsum_eq : (∑ j ∈ Finset.Icc 1 n, C₁ * ((n : ℝ) / (p : ℝ) ^ j) * Real.log n) =
              (C₁ * (n : ℝ) * Real.log n) * ∑ j ∈ Finset.Icc 1 n, ((p : ℝ)⁻¹) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [div_eq_mul_inv, inv_pow]
            ring
          rw [hsum_eq]
          ring
      _ ≤ (C₁ * (n : ℝ) * Real.log n) * 1 := by
          have hlog_nonneg : 0 ≤ Real.log n := by linarith
          exact mul_le_mul_of_nonneg_left (geom_tail_factor_le_one hp n) (by positivity)
      _ = C₁ * (n : ℝ) * Real.log n := mul_one _
  have herr2 : |((p : ℝ) - 1) *
        ∑ j ∈ Finset.Icc 1 n, 3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2 -
      3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2| ≤
      (1 / (Real.pi ^ 2 * Real.log 2)) * (n : ℝ) * Real.log n := by
    rw [geom_sq_identity hp n]
    have hdiff_eq : 3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2 *
          (1 - (((p : ℝ) ^ 2)⁻¹) ^ n) -
        3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2 =
        -(3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * ((n : ℝ) ^ 2 * (((p : ℝ) ^ 2)⁻¹) ^ n)) := by
      ring
    rw [hdiff_eq, abs_neg, abs_of_nonneg (by positivity [Real.pi_pos])]
    have hnsq_le : (n : ℝ) ^ 2 * (((p : ℝ) ^ 2)⁻¹) ^ n ≤ 1 := by
      have hpow_nat : n ^ 2 ≤ (p ^ 2) ^ n := by
        calc n ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
          _ = (2 ^ 2) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]
          _ ≤ (p ^ 2) ^ n := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp.two_le 2) n
      have hpow_real : (n : ℝ) ^ 2 ≤ ((p : ℝ) ^ 2) ^ n := by exact_mod_cast hpow_nat
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact hpow_real
    have hcoeff_le : 3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) ≤ 1 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])]
      nlinarith [sq_pos_of_pos Real.pi_pos]
    have hpi_inv_pos : 0 < 1 / Real.pi ^ 2 := by positivity [Real.pi_pos]
    calc 3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * ((n : ℝ) ^ 2 * (((p : ℝ) ^ 2)⁻¹) ^ n)
        ≤ (1 / Real.pi ^ 2) * 1 := mul_le_mul hcoeff_le hnsq_le (by positivity) (by positivity)
      _ = 1 / Real.pi ^ 2 := mul_one _
      _ ≤ (1 / Real.pi ^ 2) * (n : ℝ) * 1 := by
          rw [mul_one]
          simpa using mul_le_mul_of_nonneg_left hN_ge1 hpi_inv_pos.le
      _ ≤ (1 / Real.pi ^ 2) * (n : ℝ) * (Real.log n / Real.log 2) := by gcongr
      _ = (1 / (Real.pi ^ 2 * Real.log 2)) * (n : ℝ) * Real.log n := by ring
  rw [hrec]
  have htri : ((p : ℝ) - 1) *
        ∑ j ∈ Finset.Icc 1 n, (Nat.totientPartialSum (n / p ^ j) : ℝ) -
      3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2 =
      (((p : ℝ) - 1) *
          ∑ j ∈ Finset.Icc 1 n, (Nat.totientPartialSum (n / p ^ j) : ℝ) -
        ((p : ℝ) - 1) *
          ∑ j ∈ Finset.Icc 1 n, 3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2) +
      (((p : ℝ) - 1) *
          ∑ j ∈ Finset.Icc 1 n, 3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2 -
        3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2) := by ring
  rw [htri]
  calc |(((p : ℝ) - 1) *
            ∑ j ∈ Finset.Icc 1 n, (Nat.totientPartialSum (n / p ^ j) : ℝ) -
          ((p : ℝ) - 1) *
            ∑ j ∈ Finset.Icc 1 n, 3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2) +
        (((p : ℝ) - 1) *
            ∑ j ∈ Finset.Icc 1 n, 3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2 -
          3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2)|
      ≤ |((p : ℝ) - 1) *
            ∑ j ∈ Finset.Icc 1 n, (Nat.totientPartialSum (n / p ^ j) : ℝ) -
          ((p : ℝ) - 1) *
            ∑ j ∈ Finset.Icc 1 n, 3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2| +
        |((p : ℝ) - 1) *
            ∑ j ∈ Finset.Icc 1 n, 3 / Real.pi ^ 2 * ((n : ℝ) / (p : ℝ) ^ j) ^ 2 -
          3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2| := abs_add_le _ _
    _ ≤ C₁ * (n : ℝ) * Real.log n +
          (1 / (Real.pi ^ 2 * Real.log 2)) * (n : ℝ) * Real.log n := add_le_add herr1 herr2
    _ = (C₁ + 1 / (Real.pi ^ 2 * Real.log 2)) * (n : ℝ) * Real.log n := by ring

/-- Theorem `\label{the_princ}` on `ℝ` with an absolute implied constant:
there exists an absolute constant `C > 0` such that for every prime `p` and every real `x ≥ 2`,
$$\left|\Delta(x, p) - \frac{3}{\pi^2 (p + 1)}\,x^2\right| \le C x \log x.$$ -/
theorem exists_abs_divisibleTotientSumReal_sub_le :
    ∃ C > 0, ∀ p : ℕ, p.Prime → ∀ x : ℝ, 2 ≤ x →
      |(divisibleTotientSumReal x p : ℝ) -
          3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * x ^ 2| ≤
        C * x * Real.log x := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_abs_divisibleTotientSum_sub_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₀ + 2 / (Real.pi ^ 2 * Real.log 2), by positivity [Real.pi_pos], fun p hp x hx ↦ ?_⟩
  set N : ℕ := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hN2 : 2 ≤ N := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_le : Real.log N ≤ Real.log x := Real.log_le_log hN_pos hNx
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h1_le : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  let A : ℝ := 3 / (Real.pi ^ 2 * ((p : ℝ) + 1))
  have hA_pos : 0 < A := by positivity [Real.pi_pos]
  have hA_le : A ≤ 1 / Real.pi ^ 2 := by
    dsimp [A]
    rw [div_le_div_iff₀ (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have h1 : |(divisibleTotientSum N p : ℝ) - A * (N : ℝ) ^ 2| ≤ C₀ * x * Real.log x := by
    calc |(divisibleTotientSum N p : ℝ) - A * (N : ℝ) ^ 2|
        ≤ C₀ * (N : ℝ) * Real.log N := hbound p hp N hN2
      _ ≤ C₀ * x * Real.log x := by gcongr
  have hsq : 0 ≤ x ^ 2 - (N : ℝ) ^ 2 ∧ x ^ 2 - (N : ℝ) ^ 2 ≤ 2 * x := ⟨by nlinarith, by nlinarith⟩
  have h2 : |A * (N : ℝ) ^ 2 - A * x ^ 2| ≤ (2 / (Real.pi ^ 2 * Real.log 2)) * x * Real.log x := by
    have habs : |A * (N : ℝ) ^ 2 - A * x ^ 2| = A * (x ^ 2 - (N : ℝ) ^ 2) := by
      rw [← mul_sub, abs_mul, abs_of_pos hA_pos, abs_sub_comm, abs_of_nonneg hsq.1]
    rw [habs]
    calc A * (x ^ 2 - (N : ℝ) ^ 2)
        ≤ (1 / Real.pi ^ 2) * (2 * x) := mul_le_mul hA_le hsq.2 hsq.1 (by positivity)
      _ = (2 / Real.pi ^ 2) * x * 1 := by ring
      _ ≤ (2 / Real.pi ^ 2) * x * (Real.log x / Real.log 2) := by gcongr
      _ = (2 / (Real.pi ^ 2 * Real.log 2)) * x * Real.log x := by ring
  rw [divisibleTotientSumReal_def]
  have htri : (divisibleTotientSum N p : ℝ) - A * x ^ 2 =
      ((divisibleTotientSum N p : ℝ) - A * (N : ℝ) ^ 2) + (A * (N : ℝ) ^ 2 - A * x ^ 2) := by ring
  change |(divisibleTotientSum N p : ℝ) - A * x ^ 2| ≤ _
  rw [htri]
  calc |((divisibleTotientSum N p : ℝ) - A * (N : ℝ) ^ 2) + (A * (N : ℝ) ^ 2 - A * x ^ 2)|
      ≤ |(divisibleTotientSum N p : ℝ) - A * (N : ℝ) ^ 2| + |A * (N : ℝ) ^ 2 - A * x ^ 2| :=
        abs_add_le _ _
    _ ≤ C₀ * x * Real.log x + (2 / (Real.pi ^ 2 * Real.log 2)) * x * Real.log x :=
        add_le_add h1 h2
    _ = (C₀ + 2 / (Real.pi ^ 2 * Real.log 2)) * x * Real.log x := by ring

/-- Big-O formulation of Theorem `\label{the_princ}` on `ℝ`:
$\Delta(x, p) = \frac{3}{\pi^2 (p + 1)}\,x^2 + O(x \log x)$ as $x \to \infty$. -/
theorem divisibleTotientSumReal_isBigO {p : ℕ} (hp : p.Prime) :
    (fun x : ℝ ↦ (divisibleTotientSumReal x p : ℝ) -
        3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * x ^ 2) =O[Filter.atTop]
      fun x : ℝ ↦ x * Real.log x := by
  obtain ⟨C, _, hbound⟩ := exists_abs_divisibleTotientSumReal_sub_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun x hx ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx0 hlog), ← mul_assoc]
  exact hbound p hp x hx

/-- Big-O formulation of Theorem `\label{the_princ}` on `ℕ`:
$\Delta(n, p) = \frac{3}{\pi^2 (p + 1)}\,n^2 + O(n \log n)$ as $n \to \infty$. -/
theorem divisibleTotientSum_isBigO {p : ℕ} (hp : p.Prime) :
    (fun n : ℕ ↦ (divisibleTotientSum n p : ℝ) -
        3 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  obtain ⟨C, _, hbound⟩ := exists_abs_divisibleTotientSum_sub_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog),
    ← mul_assoc]
  exact hbound p hp n hn

end MainAsymptotic

section CumulativeAndAverage

private lemma sum_Icc_sq_real (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast
    ring

/-- Theorem `\label{thm:sum-and-average}`, Eq. `\label{eq:sumDelta}`:
there exists an absolute constant `C > 0` such that for every prime `p` and every `n ≥ 2`,
$$\left|\sum_{k=1}^n \Delta(k, p) - \frac{1}{\pi^2 (p + 1)}\,n^3\right| \le C n^2 \log n.$$ -/
theorem exists_abs_sum_divisibleTotientSum_sub_le :
    ∃ C > 0, ∀ p : ℕ, p.Prime → ∀ n : ℕ, 2 ≤ n →
      |(∑ k ∈ Finset.Icc 1 n, (divisibleTotientSum k p : ℝ)) -
          1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 3| ≤
        C * (n : ℝ) ^ 2 * Real.log n := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_abs_divisibleTotientSum_sub_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 1 / (Real.pi ^ 2 * Real.log 2) + C₀
  refine ⟨C, by positivity [Real.pi_pos], fun p hp n hn ↦ ?_⟩
  let A : ℝ := 3 / (Real.pi ^ 2 * ((p : ℝ) + 1))
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hA_pos : 0 < A := by positivity [Real.pi_pos]
  have hA_le : A ≤ 1 / Real.pi ^ 2 := by
    dsimp [A]
    rw [div_le_div_iff₀ (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h1_le : 1 ≤ Real.log n / Real.log 2 := (one_le_div hlog2).mpr hlogn_ge
  have hN_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hstep1 : |A * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 -
        1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 3| ≤
      (2 / (3 * Real.pi ^ 2 * Real.log 2)) * (n : ℝ) ^ 2 * Real.log n := by
    rw [sum_Icc_sq_real n]
    have hdiff : A * ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6) -
          1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 3 =
        A * ((3 * (n : ℝ) ^ 2 + (n : ℝ)) / 6) := by
      dsimp [A]
      ring
    rw [hdiff, abs_mul, abs_of_pos hA_pos, abs_of_nonneg (by positivity)]
    have hquad : (3 * (n : ℝ) ^ 2 + (n : ℝ)) / 6 ≤ (2 / 3) * (n : ℝ) ^ 2 := by
      have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      linarith
    calc A * ((3 * (n : ℝ) ^ 2 + (n : ℝ)) / 6)
        ≤ (1 / Real.pi ^ 2) * ((2 / 3) * (n : ℝ) ^ 2) :=
          mul_le_mul hA_le hquad (by positivity) (by positivity)
      _ = (2 / (3 * Real.pi ^ 2)) * (n : ℝ) ^ 2 * 1 := by ring
      _ ≤ (2 / (3 * Real.pi ^ 2)) * (n : ℝ) ^ 2 * (Real.log n / Real.log 2) := by gcongr
      _ = (2 / (3 * Real.pi ^ 2 * Real.log 2)) * (n : ℝ) ^ 2 * Real.log n := by ring
  have hstep2 : |∑ k ∈ Finset.Icc 1 n, ((divisibleTotientSum k p : ℝ) - A * (k : ℝ) ^ 2)| ≤
      (1 / (3 * Real.pi ^ 2 * Real.log 2) + C₀) * (n : ℝ) ^ 2 * Real.log n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hset : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    have hk1 : |(divisibleTotientSum 1 p : ℝ) - A * ((1 : ℕ) : ℝ) ^ 2| ≤ 1 / Real.pi ^ 2 := by
      rw [divisibleTotientSum_of_lt hp.pos hp.one_lt, Nat.cast_zero, Nat.cast_one, one_pow, mul_one,
        zero_sub, abs_neg, abs_of_pos hA_pos]
      exact hA_le
    have htail : ∑ k ∈ Finset.Icc 2 n, |(divisibleTotientSum k p : ℝ) - A * (k : ℝ) ^ 2| ≤
        C₀ * (n : ℝ) ^ 2 * Real.log n := by
      calc ∑ k ∈ Finset.Icc 2 n, |(divisibleTotientSum k p : ℝ) - A * (k : ℝ) ^ 2|
          ≤ ∑ _k ∈ Finset.Icc 2 n, C₀ * (n : ℝ) * Real.log n := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_mem := Finset.mem_Icc.mp hk
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hlogk : Real.log k ≤ Real.log n :=
              Real.log_le_log hk_pos (by exact_mod_cast hk_mem.2)
            calc |(divisibleTotientSum k p : ℝ) - A * (k : ℝ) ^ 2|
                ≤ C₀ * (k : ℝ) * Real.log k := hbound p hp k hk_mem.1
              _ ≤ C₀ * (n : ℝ) * Real.log n := by gcongr; exact_mod_cast hk_mem.2
        _ ≤ ∑ _k ∈ Finset.Icc 1 n, C₀ * (n : ℝ) * Real.log n := by
            have hlog_nonneg : 0 ≤ Real.log n := by linarith
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
              fun _ _ _ ↦ by positivity
        _ = C₀ * (n : ℝ) ^ 2 * Real.log n := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]
            ring
    have h1_term : 1 / Real.pi ^ 2 ≤
        (1 / (3 * Real.pi ^ 2 * Real.log 2)) * (n : ℝ) ^ 2 * Real.log n := by
      have hn2_ge3 : (3 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hpi : 0 < 1 / Real.pi ^ 2 := by positivity [Real.pi_pos]
      have hthird : 1 / Real.pi ^ 2 ≤ (1 / (3 * Real.pi ^ 2)) * (n : ℝ) ^ 2 := by
        calc 1 / Real.pi ^ 2 = (1 / (3 * Real.pi ^ 2)) * 3 := by ring
          _ ≤ (1 / (3 * Real.pi ^ 2)) * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hn2_ge3 (by positivity)
      calc 1 / Real.pi ^ 2
          ≤ (1 / (3 * Real.pi ^ 2)) * (n : ℝ) ^ 2 * 1 := by simpa using hthird
        _ ≤ (1 / (3 * Real.pi ^ 2)) * (n : ℝ) ^ 2 * (Real.log n / Real.log 2) := by gcongr
        _ = (1 / (3 * Real.pi ^ 2 * Real.log 2)) * (n : ℝ) ^ 2 * Real.log n := by ring
    linarith
  have htri : (∑ k ∈ Finset.Icc 1 n, (divisibleTotientSum k p : ℝ)) -
        1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 3 =
      (∑ k ∈ Finset.Icc 1 n, ((divisibleTotientSum k p : ℝ) - A * (k : ℝ) ^ 2)) +
        (A * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 -
          1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 3) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [htri]
  calc |(∑ k ∈ Finset.Icc 1 n, ((divisibleTotientSum k p : ℝ) - A * (k : ℝ) ^ 2)) +
          (A * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 -
            1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 3)|
      ≤ |∑ k ∈ Finset.Icc 1 n, ((divisibleTotientSum k p : ℝ) - A * (k : ℝ) ^ 2)| +
          |A * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 -
            1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 3| := abs_add_le _ _
    _ ≤ (1 / (3 * Real.pi ^ 2 * Real.log 2) + C₀) * (n : ℝ) ^ 2 * Real.log n +
          (2 / (3 * Real.pi ^ 2 * Real.log 2)) * (n : ℝ) ^ 2 * Real.log n :=
        add_le_add hstep2 hstep1
    _ = C * (n : ℝ) ^ 2 * Real.log n := by dsimp [C]; ring

/-- Big-O formulation of Eq. `\label{eq:sumDelta}`:
$\sum_{k=1}^n \Delta(k, p) = \frac{1}{\pi^2 (p + 1)}\,n^3 + O(n^2 \log n)$ as $n \to \infty$. -/
theorem sum_divisibleTotientSum_isBigO {p : ℕ} (hp : p.Prime) :
    (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (divisibleTotientSum k p : ℝ)) -
        1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 3) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log n := by
  obtain ⟨C, _, hbound⟩ := exists_abs_sum_divisibleTotientSum_sub_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hlog),
    ← mul_assoc]
  exact hbound p hp n hn

/-- Theorem `\label{thm:sum-and-average}`, Eq. `\label{eq:avgDelta}`:
there exists an absolute constant `C > 0` such that for every prime `p` and every `n ≥ 2`,
$\left|\frac{1}{n}\sum_{k=1}^n \Delta(k, p) - \frac{1}{\pi^2 (p + 1)}\,n^2\right|
\le C n \log n$. -/
theorem exists_abs_avg_divisibleTotientSum_sub_le :
    ∃ C > 0, ∀ p : ℕ, p.Prime → ∀ n : ℕ, 2 ≤ n →
      |(1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 n, (divisibleTotientSum k p : ℝ)) -
          1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2| ≤
        C * (n : ℝ) * Real.log n := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_sum_divisibleTotientSum_sub_le
  refine ⟨C, hC, fun p hp n hn ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_ne : (n : ℝ) ≠ 0 := hN_pos.ne'
  have hdiv : (1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 n, (divisibleTotientSum k p : ℝ)) -
        1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2 =
      ((∑ k ∈ Finset.Icc 1 n, (divisibleTotientSum k p : ℝ)) -
        1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 3) / (n : ℝ) := by
    field_simp [hN_ne]
  rw [hdiv, abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
  calc |(∑ k ∈ Finset.Icc 1 n, (divisibleTotientSum k p : ℝ)) -
          1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 3|
      ≤ C * (n : ℝ) ^ 2 * Real.log n := hbound p hp n hn
    _ = C * (n : ℝ) * Real.log n * (n : ℝ) := by ring

/-- Big-O formulation of Eq. `\label{eq:avgDelta}`:
$\frac{1}{n} \sum_{k=1}^n \Delta(k, p) = \frac{1}{\pi^2 (p + 1)}\,n^2 + O(n \log n)$
as $n \to \infty$. -/
theorem avg_divisibleTotientSum_isBigO {p : ℕ} (hp : p.Prime) :
    (fun n : ℕ ↦ (1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 n, (divisibleTotientSum k p : ℝ)) -
        1 / (Real.pi ^ 2 * ((p : ℝ) + 1)) * (n : ℝ) ^ 2) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  obtain ⟨C, _, hbound⟩ := exists_abs_avg_divisibleTotientSum_sub_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog),
    ← mul_assoc]
  exact hbound p hp n hn

end CumulativeAndAverage

end Papers.arxiv_2509_07004
