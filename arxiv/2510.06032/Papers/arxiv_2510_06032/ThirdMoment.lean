module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "A Generalisation on Erdős
   Distinct Subset Sums Problem", arXiv:2510.06032, https://arxiv.org/abs/2510.06032. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06032.CoordinateMoments

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Third Moment Method Lower Bound

This module formalizes the third-moment method (`p = 3`) from Zijie Gu's "A Generalisation on
Erdős Distinct Subset Sums Problem" (`arXiv:2510.06032`):

## Main declarations

* `pNormBallUnitCoeff_three`: closed form $C_{k,3} = (2 \Gamma(4/3))^k / \Gamma((k+3)/3)$.
* `sum_choose_mul_sub_two_mul_cube`, `sum_choose_abs_sub_half_cube_even`,
  `sum_choose_abs_sub_half_cube_odd`: exact telescoping binomial identities and parity closed
  forms for $\sum_{i=0}^n \binom{n}{i} |n/2 - i|^3$.
* `expectation_abs_sign_sum_cube_even`, `expectation_abs_sign_sum_cube_odd`,
  `expectation_pNormVec_three_le_even`, `expectation_pNormVec_three_le_odd`,
  `expectation_pNormVec_three_le`: exact centered third moments of the uniform $\pm 1/2$ sign sum
  and the resulting parity-split upper bounds on $\mathbb{E}[\|X\|_3^3]$.
* `expectation_abs_sign_sum_cube_asymp_le`: sharp Wallis/Elkies asymptotic upper bound
  $\mathbb{E}[|\sum_{i=1}^n \epsilon_i|^3] \le (1 + o(1)) n^{3/2} / \sqrt{8\pi}$.
* `thirdMomentConst`, `third_moment_bound`, `third_moment_min_bound`: asymptotic lower bound on
  $M$ for $M$-bounded distinct subset sum sequences in $\mathbb{Z}^k$.

## Source correspondence

* `main.tex:205-214` (Theorem `\ref{thm:third}`): `thirdMomentConst`, `third_moment_bound`,
  `third_moment_min_bound`.
* `main.tex:216-229` (Upper bound on $\mathbb{E}[\|X\|_3^3]$): `sum_choose_abs_sub_half_cube_even`,
  `sum_choose_abs_sub_half_cube_odd`, `expectation_pNormVec_three_le`.
* `main.tex:231-241` (Lower bound and comparison): `pNormBallUnitCoeff_three`,
  `third_moment_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_06032

open MeasureTheory Real Filter

/-! ### $\ell^3$-Ball Volume Constant and Exact Binomial Cube Sums -/

/-- Exact closed form for the $k$-dimensional $\ell^3$-ball unit volume constant:
$C_{k,3} = (2 \Gamma(4/3))^k / \Gamma((k+3)/3)$. -/
theorem pNormBallUnitCoeff_three (k : ℕ) :
    pNormBallUnitCoeff k 3 = (2 * Real.Gamma (4 / 3)) ^ k / Real.Gamma (((k : ℝ) + 3) / 3) := by
  rw [pNormBallUnitCoeff_def]
  have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
  have hk3 : (1 : ℝ) + (k : ℝ) / 3 = ((k : ℝ) + 3) / 3 := by ring
  rw [h43, hk3]

/-- Exact telescoping identity for the signed cubic binomial partial sum:
for `1 ≤ n`, $\sum_{i=0}^k \binom{n}{i} (n - 2i)^3 = n(n^2 - 4k(n - k - 1))\binom{n-1}{k}$. -/
theorem sum_choose_mul_sub_two_mul_cube {n k : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * ((n : ℝ) - 2 * i) ^ 3 =
      (n : ℝ) * ((n : ℝ) ^ 2 - 4 * (k : ℝ) * ((n : ℝ) - k - 1)) * ((n - 1).choose k : ℝ) := by
  induction k with
  | zero =>
    simp
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih ⊢
    have h1 : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
        ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m k
    have h2 : ((m + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) =
        ((m + 1).choose (k + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
      have hpas : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) :=
        Nat.choose_succ_succ m k
      have hpas_r : ((m + 1).choose (k + 1) : ℝ) =
          (m.choose k : ℝ) + (m.choose (k + 1) : ℝ) := by
        exact_mod_cast hpas
      calc ((m + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ)
          = ((m + 1 : ℕ) : ℝ) * (((m + 1).choose (k + 1) : ℝ) - (m.choose k : ℝ)) := by
            rw [hpas_r]; ring
        _ = ((m + 1 : ℕ) : ℝ) * ((m + 1).choose (k + 1) : ℝ) -
              ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by ring
        _ = ((m + 1).choose (k + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
            rw [h1]; ring
    have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn_ne
    have hL :
        ((m + 1 : ℕ) : ℝ) *
            (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 -
              4 * (k : ℝ) * (((m + 1 : ℕ) : ℝ) - k - 1)) * (m.choose k : ℝ) +
              ((m + 1).choose (k + 1) : ℝ) *
                (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) ^ 3) =
          ((m + 1).choose (k + 1) : ℝ) *
            (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 -
              4 * (k : ℝ) * (((m + 1 : ℕ) : ℝ) - k - 1)) * ((k + 1 : ℕ) : ℝ) +
              ((m + 1 : ℕ) : ℝ) *
                (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) ^ 3) := by
      calc ((m + 1 : ℕ) : ℝ) *
              (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 -
                4 * (k : ℝ) * (((m + 1 : ℕ) : ℝ) - k - 1)) * (m.choose k : ℝ) +
                ((m + 1).choose (k + 1) : ℝ) *
                  (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) ^ 3)
          = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 -
              4 * (k : ℝ) * (((m + 1 : ℕ) : ℝ) - k - 1)) *
              (((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) +
            ((m + 1).choose (k + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) *
              (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) ^ 3) := by ring
        _ = ((m + 1).choose (k + 1) : ℝ) *
              (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 -
                4 * (k : ℝ) * (((m + 1 : ℕ) : ℝ) - k - 1)) * ((k + 1 : ℕ) : ℝ) +
                ((m + 1 : ℕ) : ℝ) *
                  (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) ^ 3) := by
            rw [h1]; ring
    have hR :
        ((m + 1 : ℕ) : ℝ) *
            (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 -
              4 * ((k + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) - 1)) *
              (m.choose (k + 1) : ℝ)) =
          ((m + 1).choose (k + 1) : ℝ) *
            (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 -
              4 * ((k + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) - 1)) *
              (((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ))) := by
      calc ((m + 1 : ℕ) : ℝ) *
              (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 -
                4 * ((k + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) - 1)) *
                (m.choose (k + 1) : ℝ))
          = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 -
              4 * ((k + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) - 1)) *
              (((m + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ)) := by ring
        _ = ((m + 1).choose (k + 1) : ℝ) *
              (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 -
                4 * ((k + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) - 1)) *
                (((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ))) := by
            rw [h2]; ring
    rw [hL, hR]
    congr 1
    push_cast
    ring

private lemma even_factorial_ratio_eq {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m).factorial : ℝ) / ((m - 1).factorial : ℝ) ^ 2 =
      (m : ℝ) ^ 2 * ((2 * m).choose m : ℝ) := by
  have hfac_nat : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rwa [show 2 * m - m = m by omega] at hc
  have hm_fac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
  have hden_ne : ((m - 1).factorial : ℝ) ^ 2 ≠ 0 := by
    have : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    positivity
  rw [div_eq_iff hden_ne]
  have hcast_fac :
      ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
        ((2 * m).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  rw [← hcast_fac, hm_fac]
  ring

private lemma odd_factorial_ratio_eq (m : ℕ) :
    ((2 * m + 1).factorial : ℝ) * (2 * (2 * m + 1 : ℝ) - 1) / (4 * (m.factorial : ℝ) ^ 2) =
      ((2 * m + 1 : ℝ) * (4 * m + 1) / 4) * ((2 * m).choose m : ℝ) := by
  have hchoose_fac : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 = ((2 * m).factorial : ℝ) := by
    have hnat : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
      rwa [show 2 * m - m = m by omega] at hc
    have hcast : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
        ((2 * m).factorial : ℝ) := by
      exact_mod_cast hnat
    linarith [show ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
      ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 by ring]
  have hfac_succ : ((2 * m + 1).factorial : ℝ) = (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
    have hnat : (2 * m + 1).factorial = (2 * m + 1) * (2 * m).factorial :=
      Nat.factorial_succ (2 * m)
    have hcast : ((2 * m + 1).factorial : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hden_ne : 4 * (m.factorial : ℝ) ^ 2 ≠ 0 := by
    have : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    positivity
  rw [div_eq_iff hden_ne, hfac_succ, ← hchoose_fac]
  ring

/-- Exact closed form for $\sum_{i=0}^{2m} \binom{2m}{i} |m - i|^3$ ($m \ge 1$). -/
theorem sum_choose_abs_sub_half_cube_even {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range (2 * m + 1), ((2 * m).choose i : ℝ) * |(m : ℝ) - i| ^ (3 : ℝ) =
      ((2 * m).factorial : ℝ) / ((m - 1).factorial : ℝ) ^ 2 := by
  let g : ℕ → ℝ := fun i ↦ ((2 * m).choose i : ℝ) * |(m : ℝ) - i| ^ (3 : ℝ)
  have hsymm : ∀ j < m, g (2 * m - j) = g j := by
    intro j hj
    dsimp only [g]
    have hch : (2 * m).choose (2 * m - j) = (2 * m).choose j :=
      Nat.choose_symm (by omega)
    have hj_le : j ≤ 2 * m := by omega
    have habs : |(m : ℝ) - ((2 * m - j : ℕ) : ℝ)| = |(m : ℝ) - j| := by
      rw [Nat.cast_sub hj_le, Nat.cast_mul, Nat.cast_ofNat]
      rw [show (m : ℝ) - (2 * (m : ℝ) - (j : ℝ)) = -((m : ℝ) - (j : ℝ)) by ring, abs_neg]
    rw [hch, habs]
  have hsplit : ∑ i ∈ Finset.range (2 * m + 1), g i = 2 * ∑ i ∈ Finset.range m, g i := by
    have hadd : 2 * m + 1 = (m + 1) + m := by omega
    rw [hadd, Finset.sum_range_add, Finset.sum_range_succ]
    have hm0 : g m = 0 := by simp [g]
    have href : ∑ j ∈ Finset.range m, g (m + 1 + j) = ∑ j ∈ Finset.range m, g j := by
      rw [← Finset.sum_range_reflect (fun j ↦ g (m + 1 + j)) m]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < m := Finset.mem_range.mp hj
      have hidx : m + 1 + (m - 1 - j) = 2 * m - j := by omega
      rw [hidx]
      exact hsymm j hj'
    rw [hm0, add_zero, href]
    ring
  have hhalf :
      ∑ i ∈ Finset.range m, g i =
        (1 / 8 : ℝ) * ∑ i ∈ Finset.range ((m - 1) + 1),
          ((2 * m).choose i : ℝ) * ((2 * m : ℝ) - 2 * i) ^ 3 := by
    rw [show (m - 1) + 1 = m by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < m := Finset.mem_range.mp hi
    have hnonneg : (0 : ℝ) ≤ (m : ℝ) - i := by
      have : (i : ℝ) ≤ m := by exact_mod_cast hi'.le
      linarith
    dsimp only [g]
    rw [abs_of_nonneg hnonneg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : (m : ℝ) - i = ((2 * m : ℝ) - 2 * i) / 2 := by ring
    rw [h2]
    ring
  have htele := sum_choose_mul_sub_two_mul_cube (n := 2 * m) (k := m - 1) (by omega)
  push_cast at htele
  have hval :
      (2 * m : ℝ) * ((2 * m : ℝ) ^ 2 - 4 * ((m - 1 : ℕ) : ℝ) * ((2 * m : ℝ) - (m - 1 : ℕ) - 1)) =
        8 * (m : ℝ) ^ 2 := by
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hm_cast]
    ring
  have hprod :
      ((2 * m - 1).choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ) * (m.factorial : ℝ) =
        ((2 * m - 1).factorial : ℝ) := by
    have hnat : (2 * m - 1).choose (m - 1) * (m - 1).factorial * m.factorial =
        (2 * m - 1).factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (n := 2 * m - 1) (k := m - 1) (by omega)
      rwa [show 2 * m - 1 - (m - 1) = m by omega] at hc
    exact_mod_cast hnat
  have hm_fac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
  have h2m_fac : ((2 * m).factorial : ℝ) = (2 * (m : ℝ)) * ((2 * m - 1).factorial : ℝ) := by
    have hnat := Nat.mul_factorial_pred (by omega : 2 * m ≠ 0)
    have hcast : ((2 * m).factorial : ℝ) = ((2 * m : ℕ) : ℝ) * ((2 * m - 1).factorial : ℝ) := by
      exact_mod_cast hnat.symm
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hden_ne : ((m - 1).factorial : ℝ) ^ 2 ≠ 0 := by
    have : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    positivity
  change ∑ i ∈ Finset.range (2 * m + 1), g i = _
  rw [hsplit, hhalf, htele]
  rw [hval, eq_div_iff hden_ne]
  calc 2 * ((1 / 8 : ℝ) * (8 * (m : ℝ) ^ 2 * ((2 * m - 1).choose (m - 1) : ℝ))) *
          ((m - 1).factorial : ℝ) ^ 2
      = (2 * (m : ℝ)) * (((2 * m - 1).choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ) *
          ((m : ℝ) * ((m - 1).factorial : ℝ))) := by ring
    _ = (2 * (m : ℝ)) * ((2 * m - 1).factorial : ℝ) := by rw [← hm_fac, hprod]
    _ = ((2 * m).factorial : ℝ) := h2m_fac.symm

/-- Exact closed form for $\sum_{i=0}^{2m+1} \binom{2m+1}{i} |(2m+1)/2 - i|^3$. -/
theorem sum_choose_abs_sub_half_cube_odd (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 2),
        ((2 * m + 1).choose i : ℝ) * |((2 * m + 1 : ℕ) : ℝ) / 2 - i| ^ (3 : ℝ) =
      ((2 * m + 1).factorial : ℝ) * (2 * (2 * m + 1 : ℝ) - 1) / (4 * (m.factorial : ℝ) ^ 2) := by
  let g : ℕ → ℝ := fun i ↦
    ((2 * m + 1).choose i : ℝ) * |((2 * m + 1 : ℕ) : ℝ) / 2 - i| ^ (3 : ℝ)
  have hsymm : ∀ j < m + 1, g (2 * m + 1 - j) = g j := by
    intro j hj
    dsimp only [g]
    have hj_le : j ≤ 2 * m + 1 := by omega
    have hch : (2 * m + 1).choose (2 * m + 1 - j) = (2 * m + 1).choose j :=
      Nat.choose_symm hj_le
    have habs : |((2 * m + 1 : ℕ) : ℝ) / 2 - ((2 * m + 1 - j : ℕ) : ℝ)| =
        |((2 * m + 1 : ℕ) : ℝ) / 2 - j| := by
      rw [Nat.cast_sub hj_le]
      rw [show ((2 * m + 1 : ℕ) : ℝ) / 2 - (((2 * m + 1 : ℕ) : ℝ) - (j : ℝ)) =
        -(((2 * m + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) by ring, abs_neg]
    rw [hch, habs]
  have hsplit : ∑ i ∈ Finset.range (2 * m + 2), g i = 2 * ∑ i ∈ Finset.range (m + 1), g i := by
    have hadd : 2 * m + 2 = (m + 1) + (m + 1) := by omega
    rw [hadd, Finset.sum_range_add]
    have href : ∑ j ∈ Finset.range (m + 1), g (m + 1 + j) = ∑ j ∈ Finset.range (m + 1), g j := by
      rw [← Finset.sum_range_reflect (fun j ↦ g (m + 1 + j)) (m + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < m + 1 := Finset.mem_range.mp hj
      have hidx : m + 1 + (m + 1 - 1 - j) = 2 * m + 1 - j := by omega
      rw [hidx]
      exact hsymm j hj'
    rw [href]
    ring
  have hhalf :
      ∑ i ∈ Finset.range (m + 1), g i =
        (1 / 8 : ℝ) * ∑ i ∈ Finset.range (m + 1),
          ((2 * m + 1).choose i : ℝ) * (((2 * m + 1 : ℕ) : ℝ) - 2 * i) ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    have hnonneg : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) / 2 - i := by
      have : (i : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hi'
      push_cast
      linarith
    dsimp only [g]
    rw [abs_of_nonneg hnonneg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : ((2 * m + 1 : ℕ) : ℝ) / 2 - i = (((2 * m + 1 : ℕ) : ℝ) - 2 * i) / 2 := by ring
    rw [h2]
    ring
  have htele := sum_choose_mul_sub_two_mul_cube (n := 2 * m + 1) (k := m) (by omega)
  simp only [Nat.add_sub_cancel] at htele
  change ∑ i ∈ Finset.range (2 * m + 2), g i = _
  rw [hsplit, hhalf, htele, odd_factorial_ratio_eq m]
  push_cast
  ring

/-! ### Exact and Asymptotic Third Moments of Uniform Sign Sums -/

/-- Exact centered third moment of the uniform $\pm 1/2$ sign sum for even length `2 * m`
(`m ≥ 1`): $\mathbb{E}[|\sum_{i=1}^{2m} \epsilon_i|^3] = m^2 \binom{2m}{m} / 2^{2m}$. -/
theorem expectation_abs_sign_sum_cube_even {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, |∑ i : Fin (2 * m), signWeight (ω i)| ^ (3 : ℝ) ∂(uniformSignMeasure (2 * m)) =
      (m : ℝ) ^ 2 * ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) := by
  rw [integral_uniformSignMeasure_real, sum_abs_sign_sum_rpow_eq_binom]
  have hcast :
      ∑ j ∈ Finset.range (2 * m + 1),
          ((2 * m).choose j : ℝ) * |((2 * m : ℕ) : ℝ) / 2 - j| ^ (3 : ℝ) =
        ∑ j ∈ Finset.range (2 * m + 1), ((2 * m).choose j : ℝ) * |(m : ℝ) - j| ^ (3 : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiv : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by
      push_cast
      ring
    rw [hdiv]
  rw [hcast, sum_choose_abs_sub_half_cube_even hm, even_factorial_ratio_eq hm, inv_pow,
    inv_mul_eq_div]

/-- Exact centered third moment of the uniform $\pm 1/2$ sign sum for odd length `2 * m + 1`:
$\mathbb{E}[|\sum_{i=1}^{2m+1} \epsilon_i|^3] =
\frac{(2m+1)(4m+1)}{4} \binom{2m}{m} / 2^{2m+1}$. -/
theorem expectation_abs_sign_sum_cube_odd (m : ℕ) :
    ∫ ω, |∑ i : Fin (2 * m + 1), signWeight (ω i)| ^ (3 : ℝ) ∂(uniformSignMeasure (2 * m + 1)) =
      ((2 * m + 1 : ℝ) * (4 * m + 1) / 4) * ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by
  rw [integral_uniformSignMeasure_real, sum_abs_sign_sum_rpow_eq_binom,
    sum_choose_abs_sub_half_cube_odd m, odd_factorial_ratio_eq m, inv_pow, inv_mul_eq_div]

/-- Parity-specific upper bound on $\mathbb{E}[\|X\|_3^3]$ for even `n = 2 * m` (`m ≥ 1`). -/
theorem expectation_pNormVec_three_le_even {m k M : ℕ} (hm : 1 ≤ m)
    {a : Fin (2 * m) → Fin k → ℤ} (ha : IsBoundedDistinctSubsetSum M a) :
    ∫ ω, ‖pNormVec a 3 ω‖ ^ (3 : ℝ) ∂(uniformSignMeasure (2 * m)) ≤
      (k : ℝ) * (M : ℝ) ^ 3 / (2 : ℝ) ^ (2 * m) *
        (((2 * m).factorial : ℝ) / ((m - 1).factorial : ℝ) ^ 2) := by
  have hup := expectation_pNormVec_rpow_le (p := (3 : ℝ)) (by norm_num) ha
  rw [expectation_abs_sign_sum_cube_even hm, ← even_factorial_ratio_eq hm] at hup
  have hpow3 : (M : ℝ) ^ (3 : ℝ) = (M : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow3] at hup
  refine hup.trans_eq ?_
  ring

/-- Parity-specific upper bound on $\mathbb{E}[\|X\|_3^3]$ for odd `n = 2 * m + 1`. -/
theorem expectation_pNormVec_three_le_odd {m k M : ℕ}
    {a : Fin (2 * m + 1) → Fin k → ℤ} (ha : IsBoundedDistinctSubsetSum M a) :
    ∫ ω, ‖pNormVec a 3 ω‖ ^ (3 : ℝ) ∂(uniformSignMeasure (2 * m + 1)) ≤
      (k : ℝ) * (M : ℝ) ^ 3 / (2 : ℝ) ^ (2 * m + 1) *
        (((2 * m + 1).factorial : ℝ) * (2 * (2 * m + 1 : ℝ) - 1) /
          (4 * (m.factorial : ℝ) ^ 2)) := by
  have hup := expectation_pNormVec_rpow_le (p := (3 : ℝ)) (by norm_num) ha
  rw [expectation_abs_sign_sum_cube_odd m, ← odd_factorial_ratio_eq m] at hup
  have hpow3 : (M : ℝ) ^ (3 : ℝ) = (M : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow3] at hup
  refine hup.trans_eq ?_
  ring

/-- Upper statistical-bridge bound for `p = 3` (`1 ≤ n`), giving the exact parity-split closed
form for $\mathbb{E}[\|X\|_3^3]$. -/
theorem expectation_pNormVec_three_le {n k M : ℕ} (hn : 1 ≤ n)
    {a : Fin n → Fin k → ℤ} (ha : IsBoundedDistinctSubsetSum M a) :
    ∫ ω, ‖pNormVec a 3 ω‖ ^ (3 : ℝ) ∂(uniformSignMeasure n) ≤
      if Even n then
        (k : ℝ) * (M : ℝ) ^ 3 / (2 : ℝ) ^ n *
          ((n.factorial : ℝ) / ((n / 2 - 1).factorial : ℝ) ^ 2)
      else
        (k : ℝ) * (M : ℝ) ^ 3 / (2 : ℝ) ^ n *
          ((n.factorial : ℝ) * (2 * (n : ℝ) - 1) /
            (4 * (((n - 1) / 2).factorial : ℝ) ^ 2)) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    simp only [even_two_mul, ↓reduceIte]
    have hdiv : (2 * m) / 2 - 1 = m - 1 := by omega
    rw [hdiv]
    exact expectation_pNormVec_three_le_even hm ha
  · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]
    have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hdiv]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      expectation_pNormVec_three_le_odd (m := m) ha

private lemma even_moment_bound_eq (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ 2 / Real.sqrt (Real.pi * m) =
      ((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (8 * Real.pi) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrpow : ((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) =
      (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) := by
    have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [h2m, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hlhs_pos : 0 < (m : ℝ) ^ 2 / Real.sqrt (Real.pi * m) := by positivity
  have hrhs_pos : 0 < 2 * (m : ℝ) * Real.sqrt (2 * (m : ℝ)) / Real.sqrt (8 * Real.pi) := by
    positivity
  refine (sq_eq_sq₀ hlhs_pos.le hrhs_pos.le).mp ?_
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hpi_pos.ne', hm_pos.ne']
  ring

private lemma odd_moment_rpow_eq (m : ℕ) :
    ((2 * m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) =
      (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1) := by
  have h2m1 : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  rw [h2m1, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Sharp Wallis/Elkies asymptotic upper bound on the centered third moment of the uniform
$\pm 1/2$ sign sum:
$\mathbb{E}[|\sum_{i=1}^n \epsilon_i|^3] \le (1 + \varepsilon) n^{3/2} / \sqrt{8\pi}$
for all sufficiently large $n$. -/
theorem expectation_abs_sign_sum_cube_asymp_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∫ ω, |∑ i : Fin n, signWeight (ω i)| ^ (3 : ℝ) ∂(uniformSignMeasure n) ≤
        (1 + ε) * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (8 * Real.pi)) := by
  let M₀ : ℕ := max 1 (Nat.ceil (1 / ε))
  refine ⟨2 * M₀, fun n hn ↦ ?_⟩
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [expectation_abs_sign_sum_cube_even hm]
    have hwallis := Nat.two_mul_choose_le_four_pow_div_sqrt_pi_mul hm
    have h4pow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4pow] at hwallis
    have hstep :
        (m : ℝ) ^ 2 * ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) ≤
          (m : ℝ) ^ 2 / Real.sqrt (Real.pi * m) := by
      have h1 : (m : ℝ) ^ 2 * ((2 * m).choose m : ℝ) ≤
          (m : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * m) / Real.sqrt (Real.pi * m)) :=
        mul_le_mul_of_nonneg_left hwallis (sq_nonneg _)
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m))
      have h2pow_ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      have hsimp : (m : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * m) / Real.sqrt (Real.pi * m)) / (2 : ℝ) ^ (2 * m) =
          (m : ℝ) ^ 2 / Real.sqrt (Real.pi * m) := by
        field_simp [h2pow_ne]
      linarith
    rw [even_moment_bound_eq m hm] at hstep
    have hrhs_nonneg : 0 ≤ ((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (8 * Real.pi) := by
      positivity
    nlinarith
  · have hm_ge : M₀ ≤ m := by omega
    have hm : 1 ≤ m := le_trans (le_max_left 1 _) hm_ge
    have hm_eps : 1 ≤ (m : ℝ) * ε := by
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hM0_le : (Nat.ceil (1 / ε) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_max_right 1 _
      have hm_le : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      have h1 : 1 / ε ≤ (m : ℝ) := hceil.trans (hM0_le.trans hm_le)
      exact (div_le_iff₀ hε).mp h1
    rw [expectation_abs_sign_sum_cube_odd m]
    have hwallis := Nat.two_mul_choose_le_four_pow_div_sqrt_pi_mul hm
    have h4pow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4pow] at hwallis
    have hstep :
        ((2 * m + 1 : ℝ) * (4 * m + 1) / 4) * ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) ≤
          (2 * (m : ℝ) + 1) * (4 * (m : ℝ) + 1) / (8 * Real.sqrt (Real.pi * m)) := by
      have hcoef_nonneg : 0 ≤ (2 * (m : ℝ) + 1) * (4 * (m : ℝ) + 1) / 4 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hwallis hcoef_nonneg
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1))
      have h2pow_ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      have hsimp :
          ((2 * (m : ℝ) + 1) * (4 * (m : ℝ) + 1) / 4) *
              ((2 : ℝ) ^ (2 * m) / Real.sqrt (Real.pi * m)) / (2 : ℝ) ^ (2 * m + 1) =
            (2 * (m : ℝ) + 1) * (4 * (m : ℝ) + 1) / (8 * Real.sqrt (Real.pi * m)) := by
        rw [pow_succ]
        field_simp [h2pow_ne]
        ring
      linarith
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hpoly :
        (4 * (m : ℝ) + 1) ^ 2 ≤ (1 + ε) ^ 2 * (8 * (m : ℝ) * (2 * (m : ℝ) + 1)) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h2 : 16 ≤ 16 * (m : ℝ) * ((m : ℝ) * ε) := by nlinarith
      have h1 : 1 ≤ (2 * ε + ε ^ 2) * (8 * (m : ℝ) * (2 * (m : ℝ) + 1)) := by
        nlinarith [sq_nonneg ε]
      nlinarith
    have hcmp_sq :
        ((2 * (m : ℝ) + 1) * (4 * (m : ℝ) + 1) / (8 * Real.sqrt (Real.pi * m))) ^ 2 ≤
          ((1 + ε) * (((2 * m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (8 * Real.pi))) ^ 2 := by
      rw [odd_moment_rpow_eq m]
      simp only [div_pow, mul_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hdiff :
          (1 + ε) ^ 2 * ((2 * (m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 1) / (8 * Real.pi)) -
            (2 * (m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 1) ^ 2 / (8 ^ 2 * (Real.pi * (m : ℝ))) =
          ((2 * (m : ℝ) + 1) ^ 2 / (64 * Real.pi * (m : ℝ))) *
            ((1 + ε) ^ 2 * (8 * (m : ℝ) * (2 * (m : ℝ) + 1)) - (4 * (m : ℝ) + 1) ^ 2) := by
        field_simp [hpi_ne, hm_ne]
        ring
      have hnonneg :
          0 ≤ (1 + ε) ^ 2 * ((2 * (m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 1) / (8 * Real.pi)) -
            (2 * (m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 1) ^ 2 / (8 ^ 2 * (Real.pi * (m : ℝ))) := by
        rw [hdiff]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hpoly)
      linarith
    have hcmp :
        (2 * (m : ℝ) + 1) * (4 * (m : ℝ) + 1) / (8 * Real.sqrt (Real.pi * m)) ≤
          (1 + ε) * (((2 * m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (8 * Real.pi)) := by
      have hpos :
          0 ≤ (1 + ε) * (((2 * m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (8 * Real.pi)) := by
        positivity
      exact le_of_pow_le_pow_left₀ (by norm_num) hpos hcmp_sq
    exact hstep.trans hcmp

/-! ### Asymptotic Third Moment Bound -/

/-- The dimension-dependent constant in the third-moment lower bound:
`thirdMomentConst k = (k + 3)^(-1/3) * (π / 8)^(1/6) * Γ((k + 3) / 3)^(1/k) / Γ(4 / 3)`. -/
@[expose]
noncomputable def thirdMomentConst (k : ℕ) : ℝ :=
  (1 / ((k : ℝ) + 3) ^ (1 / 3 : ℝ)) * (Real.pi / 8) ^ (1 / 6 : ℝ) *
    ((Real.Gamma (((k : ℝ) + 3) / 3)) ^ (1 / (k : ℝ)) / Real.Gamma (4 / 3))

theorem thirdMomentConst_def (k : ℕ) :
    thirdMomentConst k =
      (1 / ((k : ℝ) + 3) ^ (1 / 3 : ℝ)) * (Real.pi / 8) ^ (1 / 6 : ℝ) *
        ((Real.Gamma (((k : ℝ) + 3) / 3)) ^ (1 / (k : ℝ)) / Real.Gamma (4 / 3)) :=
  rfl

/-- Positivity of `thirdMomentConst k` for every positive dimension `k > 0`. -/
theorem thirdMomentConst_pos {k : ℕ} (hk : 0 < k) : 0 < thirdMomentConst k := by
  rw [thirdMomentConst_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : 0 < ((k : ℝ) + 3) / 3 := by linarith
  have h2 : (0 : ℝ) < 4 / 3 := by norm_num
  have hg1 : 0 < Real.Gamma (((k : ℝ) + 3) / 3) := Real.Gamma_pos_of_pos h1
  have hg2 : 0 < Real.Gamma (4 / 3) := Real.Gamma_pos_of_pos h2
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma thirdMomentConst_cube_eq {k n : ℕ} (hk : 0 < k) (hn : 1 ≤ n) :
    (thirdMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n)) ^ 3 =
      (1 / ((k : ℝ) + 3)) * (Real.sqrt (8 * Real.pi) / (n : ℝ) ^ ((3 : ℝ) / 2)) *
        (((2 : ℝ) ^ n / pNormBallUnitCoeff k 3) ^ (1 / (k : ℝ))) ^ (3 : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hg1 : 0 < Real.Gamma (((k : ℝ) + 3) / 3) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (4 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hC3 :
      ((2 : ℝ) ^ n / pNormBallUnitCoeff k 3) ^ (1 / (k : ℝ)) =
        (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) *
          ((Real.Gamma (((k : ℝ) + 3) / 3)) ^ (1 / (k : ℝ)) / (2 * Real.Gamma (4 / 3))) := by
    rw [pNormBallUnitCoeff_three k, div_div_eq_mul_div]
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hg1.le]
    have h2n : ((2 : ℝ) ^ n) ^ (1 / (k : ℝ)) = (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity), mul_one_div]
    have hden : ((2 * Real.Gamma (4 / 3)) ^ k) ^ (1 / (k : ℝ)) = 2 * Real.Gamma (4 / 3) := by
      rw [← Real.rpow_natCast (2 * Real.Gamma (4 / 3)) k, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    rw [h2n, hden]
    ring
  have hcube1 : (((k : ℝ) + 3) ^ (1 / 3 : ℝ)) ^ 3 = (k : ℝ) + 3 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hcube2 : ((Real.pi / 8) ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt (8 * Real.pi) / 8 := by
    have hrpow : ((Real.pi / 8) ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt (Real.pi / 8) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      norm_num [Real.sqrt_eq_rpow]
    rw [hrpow]
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hcube3 : (Real.sqrt n) ^ 3 = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hrpow3 :
      (((2 : ℝ) ^ n / pNormBallUnitCoeff k 3) ^ (1 / (k : ℝ))) ^ (3 : ℝ) =
        (((2 : ℝ) ^ n / pNormBallUnitCoeff k 3) ^ (1 / (k : ℝ))) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow3, hC3, thirdMomentConst_def]
  rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, div_pow, one_pow, hcube1, hcube2, hcube3]
  ring

/-- Third-moment asymptotic lower bound: for fixed `k > 0` and `ε > 0`, for all sufficiently
large `n`, any `M`-bounded distinct subset sum sequence in `ℤ^k` satisfies
$M \ge (1 - \varepsilon) C_3(k) 2^{n/k} / \sqrt{n}$. -/
theorem third_moment_bound {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (M : ℕ) (a : Fin n → Fin k → ℤ),
      IsBoundedDistinctSubsetSum M a →
      (1 - ε) * thirdMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤ (M : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, fun n _ M a _ ↦ ?_⟩
    have hnonpos :
        (1 - ε) * thirdMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤ 0 := by
      have hc : 0 ≤ thirdMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) :=
        mul_nonneg (thirdMomentConst_pos hk).le (by positivity)
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hc
    exact hnonpos.trans (Nat.cast_nonneg M)
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    have h1me_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
    have h1me_lt : 1 - ε < 1 := by linarith
    have hcube_lt : (1 - ε) ^ 3 < 1 := by
      have : (1 - ε) ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ h1me_lt h1me_pos.le (by norm_num)
      linarith
    let δ : ℝ := (1 - (1 - ε) ^ 3) / 4
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hδ_ratio : (1 - ε) ^ 3 ≤ (1 - δ) / (1 + δ) := by
      rw [le_div_iff₀ (by positivity)]
      dsimp only [δ]
      nlinarith [sq_nonneg (1 - (1 - ε) ^ 3)]
    obtain ⟨N₁, hN₁⟩ := expectation_pNormVec_rpow_ge hk (p := (3 : ℝ)) (by norm_num) hδ_pos
    obtain ⟨N₂, hN₂⟩ := expectation_abs_sign_sum_cube_asymp_le hδ_pos
    refine ⟨max 1 (max N₁ N₂), fun n hn M a ha ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
    have hN₁n : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hn
    have hN₂n : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hn
    have hlow := hN₁ n hN₁n M a ha
    have hup := expectation_pNormVec_rpow_le (p := (3 : ℝ)) (by norm_num) ha
    have hasymp := hN₂ n hN₂n
    have hcomb :
        (1 - δ) * ((k : ℝ) / ((k : ℝ) + 3)) *
            (((2 : ℝ) ^ n / pNormBallUnitCoeff k 3) ^ (1 / (k : ℝ))) ^ (3 : ℝ) ≤
          (k : ℝ) * (M : ℝ) ^ (3 : ℝ) *
            ((1 + δ) * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (8 * Real.pi))) := by
      have hkm_nonneg : 0 ≤ (k : ℝ) * (M : ℝ) ^ (3 : ℝ) := by positivity
      exact hlow.trans (hup.trans (mul_le_mul_of_nonneg_left hasymp hkm_nonneg))
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hsqrt_pos : 0 < Real.sqrt (8 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hnrpow_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hM3 : (M : ℝ) ^ (3 : ℝ) = (M : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hM3] at hcomb
    have hM3_ge :
        ((1 - δ) / (1 + δ)) * ((1 / ((k : ℝ) + 3)) *
            (Real.sqrt (8 * Real.pi) / (n : ℝ) ^ ((3 : ℝ) / 2)) *
            (((2 : ℝ) ^ n / pNormBallUnitCoeff k 3) ^ (1 / (k : ℝ))) ^ (3 : ℝ)) ≤
          (M : ℝ) ^ 3 := by
      have hscale :
          0 ≤ Real.sqrt (8 * Real.pi) / ((k : ℝ) * (1 + δ) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left hcomb hscale
      have hL_eq :
          (Real.sqrt (8 * Real.pi) / ((k : ℝ) * (1 + δ) * (n : ℝ) ^ ((3 : ℝ) / 2))) *
              ((1 - δ) * ((k : ℝ) / ((k : ℝ) + 3)) *
                (((2 : ℝ) ^ n / pNormBallUnitCoeff k 3) ^ (1 / (k : ℝ))) ^ (3 : ℝ)) =
            ((1 - δ) / (1 + δ)) * ((1 / ((k : ℝ) + 3)) *
              (Real.sqrt (8 * Real.pi) / (n : ℝ) ^ ((3 : ℝ) / 2)) *
              (((2 : ℝ) ^ n / pNormBallUnitCoeff k 3) ^ (1 / (k : ℝ))) ^ (3 : ℝ)) := by
        field_simp [hk_pos.ne', (by positivity : (1 + δ) ≠ 0), hnrpow_pos.ne']
      have hR_eq :
          (Real.sqrt (8 * Real.pi) / ((k : ℝ) * (1 + δ) * (n : ℝ) ^ ((3 : ℝ) / 2))) *
              ((k : ℝ) * (M : ℝ) ^ 3 *
                ((1 + δ) * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (8 * Real.pi)))) =
            (M : ℝ) ^ 3 := by
        field_simp [hk_pos.ne', (by positivity : (1 + δ) ≠ 0), hnrpow_pos.ne', hsqrt_pos.ne']
      linarith [hmul, hL_eq, hR_eq]
    have hC_pos : 0 < pNormBallUnitCoeff k 3 := pNormBallUnitCoeff_pos (by norm_num)
    have hcube_rhs_nonneg :
        0 ≤ (1 / ((k : ℝ) + 3)) * (Real.sqrt (8 * Real.pi) / (n : ℝ) ^ ((3 : ℝ) / 2)) *
          (((2 : ℝ) ^ n / pNormBallUnitCoeff k 3) ^ (1 / (k : ℝ))) ^ (3 : ℝ) := by
      positivity
    have hcube_bound :
        ((1 - ε) * thirdMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n)) ^ 3 ≤
          (M : ℝ) ^ 3 := by
      have hpow_eq :
          ((1 - ε) * thirdMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n)) ^ 3 =
            (1 - ε) ^ 3 *
              (thirdMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n)) ^ 3 := by
        ring
      rw [hpow_eq, thirdMomentConst_cube_eq hk hn1]
      exact (mul_le_mul_of_nonneg_right hδ_ratio hcube_rhs_nonneg).trans hM3_ge
    exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg M) hcube_bound

/-- Asymptotic lower bound on the minimal distinct subset sum bound `minDistinctSubsetSumBound`
via the third-moment method. -/
theorem third_moment_min_bound {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 - ε) * thirdMomentConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤
        (minDistinctSubsetSumBound n k : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := third_moment_bound hk hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨a, ha⟩ := minDistinctSubsetSumBound_spec n hk
  exact hN₀ n hn (minDistinctSubsetSumBound n k) a ha

end Papers.arxiv_2510_06032
