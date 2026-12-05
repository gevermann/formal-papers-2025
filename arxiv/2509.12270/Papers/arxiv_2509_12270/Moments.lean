module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Octavian Agratini, Radu
   Paltanea, "A complete asymptotic expansion for the semi-exponential Post-Widder operators",
   arXiv:2509.12270, https://arxiv.org/abs/2509.12270. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.AssociatedStirlingSeries
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2509_12270.Defs

import PaperLib.Combinatorics.Enumerative.Stirling
import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Moments and Central Moments of Semi-Exponential Post--Widder Operators

Combinatorial identities, explicit monomial moments, central moment expansion, asymptotic
orders, and low-order explicit formulas for $(P_n^\beta e_r)(x)$ and $(P_n^\beta \psi_x^s)(x)$
for the semi-exponential Post--Widder operators, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_12270.binomial_reflection_convolution`: binomial identity
  $\binom{a + b - 1}{m} = \sum_{i=0}^m \binom{a - 1 - i}{m - i} \binom{b - 1 + i}{i}$.
- `Papers.arxiv_2509_12270.descPochhammer_eq_sum_signed_stirlingFirst`,
  `Papers.arxiv_2509_12270.ascPochhammer_eq_sum_stirlingFirst`,
  `Papers.arxiv_2509_12270.stirlingFirst_sub_eq_sum_assoc2`,
  `Papers.arxiv_2509_12270.signed_vs_unsigned_assoc_stirling_gf`: Stirling and $2$-associated
  Stirling generating identities.
- `Papers.arxiv_2509_12270.semiExpPW_monom`, `Papers.arxiv_2509_12270.semiExpPW_one`,
  `Papers.arxiv_2509_12270.semiExpPW_monom_one`: explicit formula for $(P_n^\beta e_r)(x)$.
- `Papers.arxiv_2509_12270.semiExpPW_psi_pow_zero`,
  `Papers.arxiv_2509_12270.semiExpPW_psi_pow`,
  `Papers.arxiv_2509_12270.semiExpPW_psi_pow_isBigO`,
  `Papers.arxiv_2509_12270.semiExpPW_psi_pow_one`,
  `Papers.arxiv_2509_12270.semiExpPW_psi_pow_two`,
  `Papers.arxiv_2509_12270.semiExpPW_psi_pow_three`,
  `Papers.arxiv_2509_12270.semiExpPW_psi_pow_four`: explicit central moments, asymptotic
  decay $O(n^{-\lfloor (s+1)/2 \rfloor})$, and formulas for $s = 1, \dots, 4$.

## Source correspondence

Source: `semi-exp-type-PW-V12-arXiv.tex` (`arXiv:2509.12270`):

- Section 2 (lines 290--333): Eq. (5), Eq. (6), Eq. (7), and Eq. (8).
- Section 3 (lines 446--580): Lemma 3, Lemma 4, Lemma 5, Eq. (10), Eq. (11), and explicit
  central moments for
  $s = 0, 1, 2, 3, 4$.

## Formalization Notes

In Eq. (8) (`\label{associated Stirling number-GF}`, line 330), the closed form
$e^{-tu}(1 + t)^u$ is the bivariate generating function of $(-1)^{i+j} s_2(i, j)$, whereas the
unsigned numbers $s_2(i, j)$ introduced in Eq. (7) have bivariate generating function
$e^{-tu}(1 - t)^{-u}$ (`signed_vs_unsigned_assoc_stirling_gf`; see
`README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Set
open scoped Asymptotics

namespace Papers.arxiv_2509_12270

section CombinatorialIdentities

/-- Binomial reflection-convolution identity:
$$\binom{a + b - 1}{m} =
  \sum_{i = 0}^{m} \binom{a - 1 - i}{m - i} \binom{b - 1 + i}{i}.$$ -/
theorem binomial_reflection_convolution (a b : ℝ) (m : ℕ) :
    Ring.choose (a + b - 1) m =
      ∑ i ∈ Finset.range (m + 1),
        Ring.choose (a - 1 - i) (m - i) * Ring.choose (b - 1 + i) i :=
  Ring.choose_add_sub_one_eq a b m

/-- Falling factorial expansion in signed Stirling numbers of the first kind:
$$z^{\underline{r}} =
  \sum_{\ell = 0}^{r} (-1)^{r - \ell} \genfrac{[}{]}{0pt}{}{r}{\ell} z^\ell.$$ -/
theorem descPochhammer_eq_sum_signed_stirlingFirst (z : ℝ) (r : ℕ) :
    (descPochhammer ℝ r).eval z =
      ∑ l ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (r - l) * (Nat.stirlingFirst r l : ℝ) * z ^ l := by
  rw [_root_.descPochhammer_eq_sum_C_signedStirlingFirst ℝ r, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [Nat.signedStirlingFirst_def]

/-- Rising factorial / generating function for unsigned Stirling numbers of the first kind:
$$(z + r - 1)^{\underline{r}} = \sum_{\ell = 0}^{r} \genfrac{[}{]}{0pt}{}{r}{\ell} z^\ell.$$ -/
theorem ascPochhammer_eq_sum_stirlingFirst (z : ℝ) (r : ℕ) :
    (descPochhammer ℝ r).eval (z + r - 1) =
      ∑ l ∈ Finset.range (r + 1), (Nat.stirlingFirst r l : ℝ) * z ^ l := by
  rw [descPochhammer_eval_eq_ascPochhammer,
    show z + (r : ℝ) - 1 - (r : ℝ) + 1 = z by ring,
    _root_.ascPochhammer_eq_sum_C_stirlingFirst ℝ r, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

/-- Expansion of Stirling numbers of the first kind into $2$-associated Stirling numbers of the
first kind:
$$\genfrac{[}{]}{0pt}{}{r}{r - m} = \sum_{\ell = 0}^{m} \binom{r}{\ell + m} s_2(\ell + m, \ell)$$
for $0 \le m \le r$. -/
theorem stirlingFirst_sub_eq_sum_assoc2 {r m : ℕ} (hm : m ≤ r) :
    Nat.stirlingFirst r (r - m) =
      ∑ l ∈ Finset.range (m + 1), r.choose (l + m) * Nat.stirlingFirstAssoc2 (l + m) l := by
  rw [Nat.stirlingFirst_sub_eq_sum hm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.add_comm l m]

/-- Double exponential generating functions for signed vs. unsigned $2$-associated Stirling
numbers of the first kind on $|t| < 1$ and $u \in \mathbb{R}$: the alternating series with sign
$(-1)^{i+j}$ sums to $e^{-tu}(1 + t)^u$, whereas the unsigned series sums to
$e^{-tu}(1 - t)^{-u}$. -/
theorem signed_vs_unsigned_assoc_stirling_gf (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun p : ℕ × ℕ ↦
        (-1 : ℝ) ^ (p.1 + p.2) * (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * t ^ p.1 /
          (p.1.factorial : ℝ) * u ^ p.2)
      (Real.exp (-t * u) * (1 + t) ^ u) ∧
    HasSum (fun p : ℕ × ℕ ↦
        (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * t ^ p.1 / (p.1.factorial : ℝ) * u ^ p.2)
      (Real.exp (-t * u) * (1 - t) ^ (-u)) :=
  ⟨Real.hasSum_signedStirlingFirstAssoc2_double u ht,
    Real.hasSum_stirlingFirstAssoc2_double u ht⟩

end CombinatorialIdentities

section MonomialMoments

private lemma factorial_add_div_factorial_eq_descPochhammer (M r : ℕ) :
    ((M + r).factorial : ℝ) / (M.factorial : ℝ) =
      (descPochhammer ℝ r).eval ((M + r : ℕ) : ℝ) := by
  induction r with
  | zero =>
    have hM : (M.factorial : ℝ) ≠ 0 := by positivity
    simp [div_self hM]
  | succ r ih =>
    rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    have hsub : ((M + (r + 1) : ℕ) : ℝ) - 1 = ((M + r : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hsub, ← ih, ← add_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_add,
      Nat.cast_one]
    ring

private lemma descPochhammer_eval_nat_div_factorial (ν j : ℕ) :
    (descPochhammer ℝ j).eval (ν : ℝ) / (ν.factorial : ℝ) =
      if j ≤ ν then 1 / ((ν - j).factorial : ℝ) else 0 := by
  rw [descPochhammer_eval_eq_descFactorial]
  split_ifs with hj
  · rw [Nat.descFactorial_eq_factorial_mul_choose]
    have hfac := Nat.choose_mul_factorial_mul_factorial hj
    have h1 : (ν.choose j : ℝ) * (j.factorial : ℝ) * ((ν - j).factorial : ℝ) =
        (ν.factorial : ℝ) := by exact_mod_cast hfac
    have hpos1 : (ν.factorial : ℝ) ≠ 0 := by positivity
    have hpos2 : ((ν - j).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpos1, hpos2]
    linarith
  · have hlt : ν < j := Nat.lt_of_not_le hj
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp

private lemma ring_choose_sub_one_add (j i : ℕ) :
    Ring.choose ((j : ℝ) - 1 + i) i = ((j + i - 1).choose i : ℝ) := by
  rcases eq_or_ne j 0 with rfl | hj
  · rcases eq_or_ne i 0 with rfl | hi
    · simp
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi
      rw [Nat.cast_zero, zero_sub, add_comm, ← sub_eq_add_neg,
        Ring.choose_natCast_sub_one_self hi1,
        Nat.choose_eq_zero_of_lt (by omega : 0 + i - 1 < i), Nat.cast_zero]
  · have hge : 1 ≤ j + i := by omega
    have harg : (j : ℝ) - 1 + i = ((j + i - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_one]
      ring
    rw [harg, Ring.choose_natCast]

private lemma ring_choose_add_sub_one_eq_stirling (n d : ℕ) :
    Ring.choose ((n : ℝ) + d - 1) d =
      (1 / (d.factorial : ℝ)) *
        ∑ l ∈ Finset.range (d + 1), (Nat.stirlingFirst d l : ℝ) * (n : ℝ) ^ l := by
  have hmul := Ring.factorial_mul_choose_add_sub_one (n : ℝ) d
  rw [_root_.ascPochhammer_eq_sum_C_stirlingFirst ℝ d, Polynomial.eval_finsetSum] at hmul
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hmul
  have hpos : (d.factorial : ℝ) ≠ 0 := by positivity
  calc
    Ring.choose ((n : ℝ) + d - 1) d =
        ((d.factorial : ℝ) * Ring.choose ((n : ℝ) + d - 1) d) / (d.factorial : ℝ) := by
      field_simp [hpos]
    _ = (1 / (d.factorial : ℝ)) *
          ∑ l ∈ Finset.range (d + 1), (Nat.stirlingFirst d l : ℝ) * (n : ℝ) ^ l := by
      rw [hmul, one_div, div_eq_mul_inv, mul_comm]

private lemma hasSum_semiExpPW_monom_series (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (x : ℝ) :
    HasSum
      (fun ν : ℕ ↦
        ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * monom r (x * t / n))
      (Real.exp (β * x) * (x / n) ^ r *
        ∑ j ∈ Finset.range (r + 1),
          (r.choose j : ℝ) * (descPochhammer ℝ (r - j)).eval ((n : ℝ) + r - 1) * (β * x) ^ j) := by
  have hterm : ∀ ν : ℕ,
      ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          (∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * monom r (x * t / n)) =
        ∑ j ∈ Finset.range (r + 1),
          ((x / n) ^ r * (r.choose j : ℝ) *
            (descPochhammer ℝ (r - j)).eval ((n : ℝ) + r - 1)) *
            ((β * x) ^ ν * ((descPochhammer ℝ j).eval (ν : ℝ) / (ν.factorial : ℝ))) := by
    intro ν
    have hint : (∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * monom r (x * t / n)) =
        (x / n) ^ r * ((n - 1 + ν + r).factorial : ℝ) := by
      have heq : (fun t : ℝ ↦ t ^ (n - 1 + ν) * Real.exp (-t) * monom r (x * t / n)) =
          fun t : ℝ ↦ (x / n) ^ r * (t ^ (n - 1 + ν + r) * Real.exp (-(1 * t))) := by
        ext t
        rw [monom_apply, show x * t / n = (x / n) * t by ring, mul_pow, pow_add, one_mul]
        ring
      rw [heq, MeasureTheory.integral_const_mul]
      have hI := TauCeti.integral_pow_mul_exp_neg_mul_Ioi (n - 1 + ν + r) one_pos
      simp only [one_pow, div_one] at hI
      rw [hI]
    have hgamma : Real.Gamma (n + ν) = ((n - 1 + ν).factorial : ℝ) := by
      have hn1 : (n : ℝ) + (ν : ℝ) = ((n - 1 + ν : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
        ring
      rw [hn1, Real.Gamma_nat_eq_factorial]
    have hpoch : ((n - 1 + ν + r).factorial : ℝ) / ((n - 1 + ν).factorial : ℝ) =
        (descPochhammer ℝ r).eval ((ν : ℝ) + ((n : ℝ) + r - 1)) := by
      rw [factorial_add_div_factorial_eq_descPochhammer (n - 1 + ν) r]
      congr 1
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
      ring
    rw [hint, hgamma]
    have hsplit :
        ((β * x) ^ ν / ((ν.factorial : ℝ) * ((n - 1 + ν).factorial : ℝ))) *
            ((x / n) ^ r * ((n - 1 + ν + r).factorial : ℝ)) =
          (x / n) ^ r * ((β * x) ^ ν / (ν.factorial : ℝ)) *
            (((n - 1 + ν + r).factorial : ℝ) / ((n - 1 + ν).factorial : ℝ)) := by
      ring
    rw [hsplit, hpoch, Polynomial.descPochhammer_eval_add (ν : ℝ) ((n : ℝ) + r - 1) r,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hterm]
  have hsum_j : ∀ j ∈ Finset.range (r + 1),
      HasSum
        (fun ν : ℕ ↦
          ((x / n) ^ r * (r.choose j : ℝ) *
            (descPochhammer ℝ (r - j)).eval ((n : ℝ) + r - 1)) *
            ((β * x) ^ ν * ((descPochhammer ℝ j).eval (ν : ℝ) / (ν.factorial : ℝ))))
        (((x / n) ^ r * (r.choose j : ℝ) *
            (descPochhammer ℝ (r - j)).eval ((n : ℝ) + r - 1)) *
          ((β * x) ^ j * Real.exp (β * x))) := by
    intro j _
    have hexp : HasSum (fun m : ℕ ↦ (β * x) ^ m / (m.factorial : ℝ)) (Real.exp (β * x)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (β * x)
    have hshift : HasSum
        (fun ν : ℕ ↦ (β * x) ^ ν * ((descPochhammer ℝ j).eval (ν : ℝ) / (ν.factorial : ℝ)))
        ((β * x) ^ j * Real.exp (β * x)) := by
      rw [← hasSum_nat_add_iff' j]
      have hzero : (∑ i ∈ Finset.range j,
          (β * x) ^ i * ((descPochhammer ℝ j).eval (i : ℝ) / (i.factorial : ℝ))) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hij : ¬ j ≤ i := by
          have := Finset.mem_range.mp hi
          omega
        simp [descPochhammer_eval_nat_div_factorial, hij]
      rw [hzero, sub_zero]
      have hcongr : (fun m : ℕ ↦
          (β * x) ^ (m + j) *
            ((descPochhammer ℝ j).eval ((m + j : ℕ) : ℝ) / ((m + j).factorial : ℝ))) =
          fun m : ℕ ↦ (β * x) ^ j * ((β * x) ^ m / (m.factorial : ℝ)) := by
        ext m
        rw [descPochhammer_eval_nat_div_factorial,
          ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left j m) h,
          Nat.add_sub_cancel, pow_add]
        ring
      rw [hcongr]
      exact hexp.mul_left ((β * x) ^ j)
    exact hshift.mul_left _
  have hsum := hasSum_sum hsum_j
  have hlim :
      (∑ j ∈ Finset.range (r + 1),
          ((x / n) ^ r * (r.choose j : ℝ) *
              (descPochhammer ℝ (r - j)).eval ((n : ℝ) + r - 1)) *
            ((β * x) ^ j * Real.exp (β * x))) =
        Real.exp (β * x) * (x / n) ^ r *
          ∑ j ∈ Finset.range (r + 1),
            (r.choose j : ℝ) * (descPochhammer ℝ (r - j)).eval ((n : ℝ) + r - 1) * (β * x) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact hlim ▸ hsum

private lemma monom_sum_reindex (r : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.range (r + 1),
        ∑ i ∈ Finset.range (r - j + 1),
          ∑ l ∈ Finset.range (r - j - i + 1), f j i (r - l)) =
      ∑ k ∈ Finset.range (r + 1),
        ∑ j ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.range (k - j + 1), f j i k := by
  have hite_subset : ∀ {N M : ℕ} (hMN : M ≤ N) (g : ℕ → ℝ),
      (∑ x ∈ Finset.range (N + 1), if x ≤ M then g x else 0) =
        ∑ x ∈ Finset.range (M + 1), g x := by
    intro N M hMN g
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (N + 1)).filter (fun x ↦ x ≤ M) = Finset.range (M + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
  have hL :
      (∑ j ∈ Finset.range (r + 1),
          ∑ i ∈ Finset.range (r - j + 1),
            ∑ l ∈ Finset.range (r - j - i + 1), f j i (r - l)) =
        ∑ l ∈ Finset.range (r + 1),
          ∑ j ∈ Finset.range (r + 1),
            ∑ i ∈ Finset.range (r + 1),
              if j + i + l ≤ r then f j i (r - l) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_comm, ← hite_subset (by omega : r - j ≤ r)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i ≤ r - j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, ← hite_subset (by omega : r - j - i ≤ r)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with h1 h2 h2 <;> try rfl
      · omega
      · omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      symm
      refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hij
  have hR :
      (∑ k ∈ Finset.range (r + 1),
          ∑ j ∈ Finset.range (k + 1),
            ∑ i ∈ Finset.range (k - j + 1), f j i k) =
        ∑ k ∈ Finset.range (r + 1),
          ∑ j ∈ Finset.range (r + 1),
            ∑ i ∈ Finset.range (r + 1),
              if j + i + (r - k) ≤ r then f j i (r - (r - k)) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← hite_subset hkr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h, ← hite_subset (by omega : k - j ≤ r)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrr : r - (r - k) = k := by omega
      split_ifs with h1 h2 h2
      · rw [hrr]
      · omega
      · omega
      · rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hjk
  rw [hL, hR]
  exact (Finset.sum_range_reflect (fun l ↦ ∑ j ∈ Finset.range (r + 1),
    ∑ i ∈ Finset.range (r + 1), if j + i + l ≤ r then f j i (r - l) else 0) (r + 1)).symm.trans
    (Finset.sum_congr rfl fun k hk ↦ by
      have hkr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkr])

/-- Explicit formula for the monomial moments of the semi-exponential Post--Widder operators:
$$(P_n^\beta e_r)(x) = \sum_{k=0}^r \frac{1}{n^k} \sum_{j=0}^k \frac{\beta^j}{j!} e_{r+j}(x)
  \sum_{i=0}^{k-j} \binom{j+i-1}{i} \frac{r!}{(r-j-i)!} \genfrac{[}{]}{0pt}{}{r-j-i}{r-k}.$$ -/
theorem semiExpPW_monom (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (x : ℝ) :
    semiExpPW β n (monom r) x =
      ∑ k ∈ Finset.range (r + 1), (1 / (n : ℝ) ^ k) *
        ∑ j ∈ Finset.range (k + 1), (β ^ j / (j.factorial : ℝ)) * monom (r + j) x *
          ∑ i ∈ Finset.range (k - j + 1),
            (((j + i - 1).choose i : ℝ) * ((r.factorial : ℝ) / ((r - j - i).factorial : ℝ)) *
              (Nat.stirlingFirst (r - j - i) (r - k) : ℝ)) := by
  rw [semiExpPW_eq_of_pos β hn, (hasSum_semiExpPW_monom_series β hn r x).tsum_eq]
  have hexp : Real.exp (-β * x) * Real.exp (β * x) = 1 := by
    rw [← Real.exp_add, show -β * x + β * x = 0 by ring, Real.exp_zero]
  have hstep1 :
      Real.exp (-β * x) *
          (Real.exp (β * x) * (x / n) ^ r *
            ∑ j ∈ Finset.range (r + 1),
              (r.choose j : ℝ) * (descPochhammer ℝ (r - j)).eval ((n : ℝ) + r - 1) *
                (β * x) ^ j) =
        ∑ j ∈ Finset.range (r + 1),
          (x / n) ^ r * ((β * x) ^ j * ((r.factorial : ℝ) / (j.factorial : ℝ))) *
            Ring.choose ((n : ℝ) + r - 1) (r - j) := by
    calc
      Real.exp (-β * x) *
          (Real.exp (β * x) * (x / n) ^ r *
            ∑ j ∈ Finset.range (r + 1),
              (r.choose j : ℝ) * (descPochhammer ℝ (r - j)).eval ((n : ℝ) + r - 1) *
                (β * x) ^ j)
          = (Real.exp (-β * x) * Real.exp (β * x)) * (x / n) ^ r *
              ∑ j ∈ Finset.range (r + 1),
                (r.choose j : ℝ) * (descPochhammer ℝ (r - j)).eval ((n : ℝ) + r - 1) *
                  (β * x) ^ j := by ring
      _ = (x / n) ^ r *
            ∑ j ∈ Finset.range (r + 1),
              (r.choose j : ℝ) * (descPochhammer ℝ (r - j)).eval ((n : ℝ) + r - 1) *
                (β * x) ^ j := by rw [hexp, one_mul]
      _ = ∑ j ∈ Finset.range (r + 1),
            (x / n) ^ r * ((β * x) ^ j * ((r.factorial : ℝ) / (j.factorial : ℝ))) *
              Ring.choose ((n : ℝ) + r - 1) (r - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpoch : (descPochhammer ℝ (r - j)).eval ((n : ℝ) + r - 1) =
            ((r - j).factorial : ℝ) * Ring.choose ((n : ℝ) + r - 1) (r - j) := by
          rw [descPochhammer_eval_eq_ascPochhammer,
            show ((n : ℝ) + r - 1) - ((r - j : ℕ) : ℝ) + 1 = (n : ℝ) + j by
              rw [Nat.cast_sub hjr]; ring]
          have hfm := Ring.factorial_mul_choose_add_sub_one ((n : ℝ) + j) (r - j)
          rw [show ((n : ℝ) + j) + ((r - j : ℕ) : ℝ) - 1 = (n : ℝ) + r - 1 by
            rw [Nat.cast_sub hjr]; ring] at hfm
          exact hfm.symm
        have hfac : (r.choose j : ℝ) * ((r - j).factorial : ℝ) =
            (r.factorial : ℝ) / (j.factorial : ℝ) := by
          have h0 : (r.choose j : ℝ) * (j.factorial : ℝ) * ((r - j).factorial : ℝ) =
              (r.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjr
          have hj0 : (j.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hj0]
          linarith
        rw [hpoch]
        calc
          (x / n) ^ r *
              ((r.choose j : ℝ) *
                (((r - j).factorial : ℝ) * Ring.choose ((n : ℝ) + r - 1) (r - j)) *
                (β * x) ^ j)
              = (x / n) ^ r * ((β * x) ^ j * ((r.choose j : ℝ) * ((r - j).factorial : ℝ))) *
                  Ring.choose ((n : ℝ) + r - 1) (r - j) := by ring
          _ = (x / n) ^ r * ((β * x) ^ j * ((r.factorial : ℝ) / (j.factorial : ℝ))) *
                Ring.choose ((n : ℝ) + r - 1) (r - j) := by rw [hfac]
  rw [hstep1]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hstep2 :
      (∑ j ∈ Finset.range (r + 1),
          (x / n) ^ r * ((β * x) ^ j * ((r.factorial : ℝ) / (j.factorial : ℝ))) *
            Ring.choose ((n : ℝ) + r - 1) (r - j)) =
        ∑ j ∈ Finset.range (r + 1),
          ∑ i ∈ Finset.range (r - j + 1),
            ∑ l ∈ Finset.range (r - j - i + 1),
              (1 / (n : ℝ) ^ (r - l)) *
                ((β ^ j / (j.factorial : ℝ)) * monom (r + j) x *
                  (((j + i - 1).choose i : ℝ) *
                    ((r.factorial : ℝ) / ((r - j - i).factorial : ℝ)) *
                    (Nat.stirlingFirst (r - j - i) l : ℝ))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbin := binomial_reflection_convolution ((n : ℝ) + r - j) (j : ℝ) (r - j)
    have harg : (n : ℝ) + r - j + j - 1 = (n : ℝ) + r - 1 := by ring
    rw [harg] at hbin
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ r - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub1 : ((n : ℝ) + r - j) - 1 - i = (n : ℝ) + ((r - j - i : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub hij, Nat.cast_sub hjr]
      ring
    rw [hsub1, show r - j - i = (r - j) - i from rfl]
    have hring : Ring.choose ((n : ℝ) + ((r - j - i : ℕ) : ℝ) - 1) (r - j - i) =
        (1 / ((r - j - i).factorial : ℝ)) *
          ∑ l ∈ Finset.range (r - j - i + 1),
            (Nat.stirlingFirst (r - j - i) l : ℝ) * (n : ℝ) ^ l :=
      ring_choose_add_sub_one_eq_stirling n (r - j - i)
    rw [ring_choose_sub_one_add j i, hring, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlr : l ≤ r - j - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hnpow : (n : ℝ) ^ l / (n : ℝ) ^ r = 1 / (n : ℝ) ^ (r - l) := by
      have hrl : l ≤ r := by omega
      rw [← Nat.add_sub_of_le hrl, pow_add]
      field_simp [hn0]
      rw [Nat.add_sub_cancel' hrl]
    rw [monom_apply, div_pow, mul_pow, pow_add x r j]
    calc
      (x ^ r / (n : ℝ) ^ r) * (β ^ j * x ^ j * ((r.factorial : ℝ) / (j.factorial : ℝ))) *
          ((1 / ((r - j - i).factorial : ℝ)) *
            ((Nat.stirlingFirst (r - j - i) l : ℝ) * (n : ℝ) ^ l) *
            ((j + i - 1).choose i : ℝ))
          = ((n : ℝ) ^ l / (n : ℝ) ^ r) *
              ((β ^ j / (j.factorial : ℝ)) * (x ^ r * x ^ j) *
                (((j + i - 1).choose i : ℝ) *
                  ((r.factorial : ℝ) / ((r - j - i).factorial : ℝ)) *
                  (Nat.stirlingFirst (r - j - i) l : ℝ))) := by
        ring
      _ = (1 / (n : ℝ) ^ (r - l)) *
            ((β ^ j / (j.factorial : ℝ)) * (x ^ r * x ^ j) *
              (((j + i - 1).choose i : ℝ) *
                ((r.factorial : ℝ) / ((r - j - i).factorial : ℝ)) *
                (Nat.stirlingFirst (r - j - i) l : ℝ))) := by
        rw [hnpow]
  rw [hstep2]
  have hreidx := monom_sum_reindex r fun j i k ↦
    (1 / (n : ℝ) ^ k) *
      ((β ^ j / (j.factorial : ℝ)) * monom (r + j) x *
        (((j + i - 1).choose i : ℝ) * ((r.factorial : ℝ) / ((r - j - i).factorial : ℝ)) *
          (Nat.stirlingFirst (r - j - i) (r - k) : ℝ)))
  have heq_lhs :
      (∑ j ∈ Finset.range (r + 1),
          ∑ i ∈ Finset.range (r - j + 1),
            ∑ l ∈ Finset.range (r - j - i + 1),
              (1 / (n : ℝ) ^ (r - l)) *
                ((β ^ j / (j.factorial : ℝ)) * monom (r + j) x *
                  (((j + i - 1).choose i : ℝ) *
                    ((r.factorial : ℝ) / ((r - j - i).factorial : ℝ)) *
                    (Nat.stirlingFirst (r - j - i) l : ℝ)))) =
        ∑ j ∈ Finset.range (r + 1),
          ∑ i ∈ Finset.range (r - j + 1),
            ∑ l ∈ Finset.range (r - j - i + 1),
              (1 / (n : ℝ) ^ (r - l)) *
                ((β ^ j / (j.factorial : ℝ)) * monom (r + j) x *
                  (((j + i - 1).choose i : ℝ) *
                    ((r.factorial : ℝ) / ((r - j - i).factorial : ℝ)) *
                    (Nat.stirlingFirst (r - j - i) (r - (r - l)) : ℝ))) := by
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦
      Finset.sum_congr rfl fun l hl ↦ ?_
    have hjr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [show r - (r - l) = l by omega]
  rw [heq_lhs, hreidx]
  simp_rw [← Finset.mul_sum]

/-- Preservation of constants: $(P_n^\beta e_0)(x) = 1$ for all $n \ge 1$ and $x \in \mathbb{R}$. -/
@[simp]
theorem semiExpPW_one (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    semiExpPW β n (monom 0) x = 1 := by
  simp [semiExpPW_monom β hn 0 x]

/-- Explicit first moment $(P_n^\beta e_1)(x) = x + \frac{\beta x^2}{n}$ for $n \ge 1$. -/
theorem semiExpPW_monom_one (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    semiExpPW β n (monom 1) x = x + β * x ^ 2 / n := by
  rw [semiExpPW_monom β hn 1 x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.stirlingFirst, Nat.factorial]
  ring

end MonomialMoments

section CentralMoments

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi (0 : ℝ))) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Ioi (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : IntegrableOn (f a) (Set.Ioi (0 : ℝ)) := hf a (Finset.mem_insert_self a s)
    have hfs : IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Ioi (0 : ℝ)) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_ins : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t
      exact Finset.sum_insert ha
    rw [hsum_ins]
    exact hfa.add hfs

private lemma setIntegral_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi (0 : ℝ))) :
    (∫ t in Set.Ioi (0 : ℝ), ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in Set.Ioi (0 : ℝ), f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : IntegrableOn (f a) (Set.Ioi (0 : ℝ)) := hf a (Finset.mem_insert_self a s)
    have hfs : IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Ioi (0 : ℝ)) :=
      integrableOn_finset_sum_Ioi s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma semiExpPW_sum_monom (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    semiExpPW β n (fun t ↦ ∑ r ∈ Finset.range (s + 1), c r * monom r t) x =
      ∑ r ∈ Finset.range (s + 1), c r * semiExpPW β n (monom r) x := by
  have hint_eq : ∀ ν : ℕ,
      (∫ t in Set.Ioi (0 : ℝ),
          t ^ (n - 1 + ν) * Real.exp (-t) * ∑ r ∈ Finset.range (s + 1), c r * monom r (x * t / n)) =
        ∑ r ∈ Finset.range (s + 1), c r *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * monom r (x * t / n) := by
    intro ν
    have hsplit :
        (fun t : ℝ ↦
            t ^ (n - 1 + ν) * Real.exp (-t) *
              ∑ r ∈ Finset.range (s + 1), c r * monom r (x * t / n)) =
          fun t : ℝ ↦ ∑ r ∈ Finset.range (s + 1),
            c r * (t ^ (n - 1 + ν) * Real.exp (-t) * monom r (x * t / n)) := by
      ext t
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hsplit, setIntegral_finset_sum_Ioi]
    · refine Finset.sum_congr rfl fun r _ ↦ MeasureTheory.integral_const_mul _ _
    · intro r _
      have hint_r : IntegrableOn
          (fun t : ℝ ↦
            (c r * (x / n) ^ r) * (t ^ (n - 1 + ν + r) * Real.exp (-(1 * t))))
          (Set.Ioi (0 : ℝ)) :=
        (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1 + ν + r) one_pos).const_mul _
      have hcongr : (fun t : ℝ ↦
          c r * (t ^ (n - 1 + ν) * Real.exp (-t) * monom r (x * t / n))) =
          fun t : ℝ ↦ (c r * (x / n) ^ r) * (t ^ (n - 1 + ν + r) * Real.exp (-(1 * t))) := by
        ext t
        rw [monom_apply, show x * t / n = (x / n) * t by ring, mul_pow, pow_add, one_mul]
        ring
      rw [hcongr]
      exact hint_r
  rw [semiExpPW_eq_of_pos β hn]
  simp_rw [semiExpPW_eq_of_pos β hn, hint_eq]
  have hsum := hasSum_sum fun r (_ : r ∈ Finset.range (s + 1)) ↦
    (hasSum_semiExpPW_monom_series β hn r x).mul_left (c r)
  have htsum :
      (∑' ν : ℕ, ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          ∑ r ∈ Finset.range (s + 1), c r *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * monom r (x * t / n)) =
        ∑ r ∈ Finset.range (s + 1), c r *
          ∑' ν : ℕ, ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * monom r (x * t / n) := by
    have hfun :
        (fun ν : ℕ ↦ ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
            ∑ r ∈ Finset.range (s + 1), c r *
              ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * monom r (x * t / n)) =
          fun ν : ℕ ↦ ∑ r ∈ Finset.range (s + 1), c r *
            (((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
              ∫ t in Set.Ioi (0 : ℝ),
                t ^ (n - 1 + ν) * Real.exp (-t) * monom r (x * t / n)) := by
      ext ν
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hfun, hsum.tsum_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [(hasSum_semiExpPW_monom_series β hn r x).tsum_eq]
  rw [htsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma alternating_choose_sum (N : ℕ) :
    ∑ u ∈ Finset.range (N + 1), (-1 : ℝ) ^ (N - u) * (N.choose u : ℝ) =
      if N = 0 then 1 else 0 := by
  have h := add_pow (1 : ℝ) (-1 : ℝ) N
  simp only [one_pow, one_mul] at h
  rw [show (1 : ℝ) + (-1 : ℝ) = 0 by ring, zero_pow_eq] at h
  rw [← h]

private lemma central_moment_inner_sum (k s j i : ℕ) (hks : k ≤ s) (hjk : j ≤ k)
    (hik : i ≤ k - j) :
    (∑ r ∈ Finset.Icc k s,
        (-1 : ℝ) ^ (s - r) * (((s - (j + i)).choose (r - (j + i)) : ℝ) *
          (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ))) =
      if s - k ≤ k - j - i then (Nat.stirlingFirstAssoc2 (s - (j + i)) (s - k) : ℝ) else 0 := by
  set m := j + i
  have hmk : m ≤ k := by omega
  have hst : ∀ r ∈ Finset.Icc k s,
      (Nat.stirlingFirst (r - m) (r - k) : ℝ) =
        ∑ l ∈ Finset.range (k - m + 1),
          ((r - m).choose (l + (k - m)) : ℝ) *
            (Nat.stirlingFirstAssoc2 (l + (k - m)) l : ℝ) := by
    intro r hr
    have hkr := (Finset.mem_Icc.mp hr).1
    have hsub := stirlingFirst_sub_eq_sum_assoc2 (r := r - m) (m := k - m) (by omega)
    rw [show r - m - (k - m) = r - k by omega] at hsub
    exact_mod_cast hsub
  calc
    (∑ r ∈ Finset.Icc k s,
        (-1 : ℝ) ^ (s - r) * (((s - m).choose (r - m) : ℝ) *
          (Nat.stirlingFirst (r - m) (r - k) : ℝ)))
        = ∑ r ∈ Finset.Icc k s, ∑ l ∈ Finset.range (k - m + 1),
            (-1 : ℝ) ^ (s - r) * ((s - m).choose (r - m) : ℝ) *
              (((r - m).choose (l + (k - m)) : ℝ) *
                (Nat.stirlingFirstAssoc2 (l + (k - m)) l : ℝ)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hst r hr, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    _ = ∑ l ∈ Finset.range (k - m + 1),
          (Nat.stirlingFirstAssoc2 (l + (k - m)) l : ℝ) *
            ∑ r ∈ Finset.Icc k s,
              (-1 : ℝ) ^ (s - r) *
                (((s - m).choose (r - m) * (r - m).choose (l + (k - m)) : ℕ) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      push_cast
      ring
    _ = ∑ l ∈ Finset.range (k - m + 1),
          if l = s - k then
            ((s - m).choose (l + (k - m)) : ℝ) *
              (Nat.stirlingFirstAssoc2 (l + (k - m)) l : ℝ)
          else 0 := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      by_cases hsl : k + l ≤ s
      · have hsplit :
            (∑ r ∈ Finset.Icc k s,
                (-1 : ℝ) ^ (s - r) *
                  (((s - m).choose (r - m) * (r - m).choose (l + (k - m)) : ℕ) : ℝ)) =
              ((s - m).choose (l + (k - m)) : ℝ) *
                ∑ r ∈ Finset.Icc (k + l) s,
                  (-1 : ℝ) ^ (s - r) * ((s - (k + l)).choose (r - (k + l)) : ℝ) := by
          have hsub : Finset.Icc (k + l) s ⊆ Finset.Icc k s := by
            intro r hr
            rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
            exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
          rw [Finset.mul_sum, ← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun r hr ↦ ?_
            rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
            have hmul := Nat.choose_mul (n := s - m) (k := r - m) (s := l + (k - m))
              (by omega)
            rw [show s - m - (l + (k - m)) = s - (k + l) by omega,
              show r - m - (l + (k - m)) = r - (k + l) by omega] at hmul
            rw [hmul, Nat.cast_mul]
            ring
          · intro r hr hnot
            rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
            rw [Finset.mem_Icc, not_and_or] at hnot
            have hlt : r - m < l + (k - m) := by omega
            simp [Nat.choose_eq_zero_of_lt hlt]
        have hshift :
            (∑ r ∈ Finset.Icc (k + l) s,
                (-1 : ℝ) ^ (s - r) * ((s - (k + l)).choose (r - (k + l)) : ℝ)) =
              ∑ u ∈ Finset.range (s - (k + l) + 1),
                (-1 : ℝ) ^ (s - (k + l) - u) * ((s - (k + l)).choose u : ℝ) := by
          refine Finset.sum_bij (fun r _ ↦ r - (k + l)) ?_ ?_ ?_ ?_
          · intro r hr
            rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
            exact Finset.mem_range.mpr (by omega)
          · intro r₁ hr₁ r₂ hr₂ h
            rcases Finset.mem_Icc.mp hr₁ with ⟨h1, _⟩
            rcases Finset.mem_Icc.mp hr₂ with ⟨h2, _⟩
            omega
          · intro u hu
            have hu' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            exact ⟨k + l + u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr
            rcases Finset.mem_Icc.mp hr with ⟨h1, _⟩
            rw [show s - r = s - (k + l) - (r - (k + l)) by omega]
        rw [hsplit, hshift, alternating_choose_sum]
        split_ifs with h0 h1 h1
        · ring
        · omega
        · omega
        · ring
      · have hzero :
            (∑ r ∈ Finset.Icc k s,
                (-1 : ℝ) ^ (s - r) *
                  (((s - m).choose (r - m) * (r - m).choose (l + (k - m)) : ℕ) : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
          have hlt : r - m < l + (k - m) := by omega
          simp [Nat.choose_eq_zero_of_lt hlt]
        rw [hzero, mul_zero]
        symm
        exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hsl
    _ = if s - k ≤ k - j - i then (Nat.stirlingFirstAssoc2 (s - m) (s - k) : ℝ) else 0 := by
      rw [Finset.sum_ite_eq']
      by_cases hcond : s - k ≤ k - j - i
      · have hmem : s - k ∈ Finset.range (k - m + 1) := Finset.mem_range.mpr (by omega)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
          ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
          show s - k + (k - m) = s - m by omega, Nat.choose_self, Nat.cast_one, one_mul]
      · have hnot : s - k ∉ Finset.range (k - m + 1) := by
          rw [Finset.mem_range]
          omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
          ite_eq_right_iff.mpr fun h ↦ absurd h hcond]

/-- Constant central moment $P_n^\beta \psi_x^0 = e_0$ for all $n \ge 1$. -/
theorem semiExpPW_psi_pow_zero (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    semiExpPW β n (fun t ↦ psi x t ^ 0) = monom 0 := by
  ext y
  have hfn : (fun t : ℝ ↦ psi x t ^ 0) = monom 0 := by
    ext t
    simp
  rw [hfn, semiExpPW_one β hn y, monom_apply, pow_zero]

/-- Explicit formula for the central moments $(P_n^\beta \psi_x^s)(x)$:
$$(P_n^\beta \psi_x^s)(x) =
  x^s \sum_{k = \lfloor (s+1)/2 \rfloor}^s \frac{1}{n^k}
    \sum_{j=0}^k \frac{(\beta x)^j}{j!} a(k, s, j)$$
for all $n \ge 1$, $s \ge 1$, and $\beta, x \in \mathbb{R}$. -/
theorem semiExpPW_psi_pow (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {s : ℕ} (hs : 1 ≤ s) (x : ℝ) :
    semiExpPW β n (fun t ↦ psi x t ^ s) x =
      x ^ s * ∑ k ∈ Finset.Icc ((s + 1) / 2) s, (1 / (n : ℝ) ^ k) *
        ∑ j ∈ Finset.range (k + 1), ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ) := by
  have hpsi : (fun t : ℝ ↦ psi x t ^ s) =
      fun t : ℝ ↦ ∑ r ∈ Finset.range (s + 1), ((-x) ^ (s - r) * (s.choose r : ℝ)) * monom r t := by
    ext t
    rw [psi_apply, sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [monom_apply]
    ring
  rw [hpsi, semiExpPW_sum_monom β hn]
  simp_rw [semiExpPW_monom β hn]
  have hswap :
      (∑ r ∈ Finset.range (s + 1),
          ((-x) ^ (s - r) * (s.choose r : ℝ)) *
            ∑ k ∈ Finset.range (r + 1), (1 / (n : ℝ) ^ k) *
              ∑ j ∈ Finset.range (k + 1), (β ^ j / (j.factorial : ℝ)) * monom (r + j) x *
                ∑ i ∈ Finset.range (k - j + 1),
                  (((j + i - 1).choose i : ℝ) * ((r.factorial : ℝ) / ((r - j - i).factorial : ℝ)) *
                    (Nat.stirlingFirst (r - j - i) (r - k) : ℝ))) =
        ∑ k ∈ Finset.range (s + 1), (1 / (n : ℝ) ^ k) *
          ∑ j ∈ Finset.range (k + 1), ((β * x) ^ j / (j.factorial : ℝ)) *
            ∑ i ∈ Finset.range (k - j + 1),
              (((j + i - 1).choose i : ℝ) * ((s.factorial : ℝ) / ((s - (j + i)).factorial : ℝ)) *
                ∑ r ∈ Finset.Icc k s,
                  (-1 : ℝ) ^ (s - r) * (((s - (j + i)).choose (r - (j + i)) : ℝ) *
                    (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ))) * x ^ s := by
    have hite_rk :
        (∑ r ∈ Finset.range (s + 1),
            ((-x) ^ (s - r) * (s.choose r : ℝ)) *
              ∑ k ∈ Finset.range (r + 1), (1 / (n : ℝ) ^ k) *
                ∑ j ∈ Finset.range (k + 1), (β ^ j / (j.factorial : ℝ)) * monom (r + j) x *
                  ∑ i ∈ Finset.range (k - j + 1),
                    (((j + i - 1).choose i : ℝ) *
                      ((r.factorial : ℝ) / ((r - j - i).factorial : ℝ)) *
                      (Nat.stirlingFirst (r - j - i) (r - k) : ℝ))) =
          ∑ r ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (s + 1),
            if k ≤ r then
              ((-x) ^ (s - r) * (s.choose r : ℝ)) * (1 / (n : ℝ) ^ k) *
                ∑ j ∈ Finset.range (k + 1), (β ^ j / (j.factorial : ℝ)) * monom (r + j) x *
                  ∑ i ∈ Finset.range (k - j + 1),
                    (((j + i - 1).choose i : ℝ) *
                      ((r.factorial : ℝ) / ((r - j - i).factorial : ℝ)) *
                      (Nat.stirlingFirst (r - j - i) (r - k) : ℝ))
            else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrs := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.range (s + 1)).filter (fun k ↦ k ≤ r) = Finset.range (r + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hite_rk, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hks := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (s + 1)).filter (fun r ↦ k ≤ r) = Finset.Icc k s := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hfilt]
    have hpull :
        (∑ r ∈ Finset.Icc k s,
            ((-x) ^ (s - r) * (s.choose r : ℝ)) * (1 / (n : ℝ) ^ k) *
              ∑ j ∈ Finset.range (k + 1), (β ^ j / (j.factorial : ℝ)) * monom (r + j) x *
                ∑ i ∈ Finset.range (k - j + 1),
                  (((j + i - 1).choose i : ℝ) *
                    ((r.factorial : ℝ) / ((r - j - i).factorial : ℝ)) *
                    (Nat.stirlingFirst (r - j - i) (r - k) : ℝ))) =
          ∑ r ∈ Finset.Icc k s, ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - j + 1),
            (1 / (n : ℝ) ^ k) * (((β * x) ^ j / (j.factorial : ℝ)) *
              (((j + i - 1).choose i : ℝ) *
                ((s.factorial : ℝ) / ((s - (j + i)).factorial : ℝ)) *
                ((-1 : ℝ) ^ (s - r) * (((s - (j + i)).choose (r - (j + i)) : ℝ) *
                  (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ)))) * x ^ s) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rcases Finset.mem_Icc.mp hr with ⟨hkr, hrs⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmr : j + i ≤ r := by omega
      have hms : j + i ≤ s := by omega
      have hfac : (s.choose r : ℝ) * ((r.factorial : ℝ) / ((r - (j + i)).factorial : ℝ)) =
          ((s.factorial : ℝ) / ((s - (j + i)).factorial : ℝ)) *
            ((s - (j + i)).choose (r - (j + i)) : ℝ) := by
        have h1 : (s.choose r : ℝ) * (r.factorial : ℝ) * ((s - r).factorial : ℝ) =
            (s.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrs
        have h2 : ((s - (j + i)).choose (r - (j + i)) : ℝ) * ((r - (j + i)).factorial : ℝ) *
            ((s - r).factorial : ℝ) = ((s - (j + i)).factorial : ℝ) := by
          have h2n := Nat.choose_mul_factorial_mul_factorial (by omega : r - (j + i) ≤ s - (j + i))
          rw [show s - (j + i) - (r - (j + i)) = s - r by omega] at h2n
          exact_mod_cast h2n
        have hp1 : ((r - (j + i)).factorial : ℝ) ≠ 0 := by positivity
        have hp2 : ((s - (j + i)).factorial : ℝ) ≠ 0 := by positivity
        have hp3 : ((s - r).factorial : ℝ) ≠ 0 := by positivity
        calc
          (s.choose r : ℝ) * ((r.factorial : ℝ) / ((r - (j + i)).factorial : ℝ))
              = ((s.choose r : ℝ) * (r.factorial : ℝ) * ((s - r).factorial : ℝ)) /
                  (((r - (j + i)).factorial : ℝ) * ((s - r).factorial : ℝ)) := by
                field_simp [hp1, hp3]
          _ = (s.factorial : ℝ) / (((r - (j + i)).factorial : ℝ) * ((s - r).factorial : ℝ)) := by
                rw [h1]
          _ = ((s.factorial : ℝ) * ((s - (j + i)).choose (r - (j + i)) : ℝ)) /
                (((s - (j + i)).choose (r - (j + i)) : ℝ) * ((r - (j + i)).factorial : ℝ) *
                  ((s - r).factorial : ℝ)) := by
                have hch : ((s - (j + i)).choose (r - (j + i)) : ℝ) ≠ 0 := by
                  have hpos_ch : 0 < (s - (j + i)).choose (r - (j + i)) :=
                    Nat.choose_pos (by omega)
                  exact_mod_cast hpos_ch.ne'
                field_simp [hp1, hp3, hch]
          _ = ((s.factorial : ℝ) * ((s - (j + i)).choose (r - (j + i)) : ℝ)) /
                ((s - (j + i)).factorial : ℝ) := by
                rw [h2]
          _ = ((s.factorial : ℝ) / ((s - (j + i)).factorial : ℝ)) *
                ((s - (j + i)).choose (r - (j + i)) : ℝ) := by
                ring
      have hpowx : (-x) ^ (s - r) * monom (r + j) x * β ^ j =
          (-1 : ℝ) ^ (s - r) * (β * x) ^ j * x ^ s := by
        rw [monom_apply, neg_eq_neg_one_mul, mul_pow, mul_pow]
        have hsum_exp : (s - r) + (r + j) = j + s := by omega
        calc
          (-1 : ℝ) ^ (s - r) * x ^ (s - r) * x ^ (r + j) * β ^ j =
              (-1 : ℝ) ^ (s - r) * x ^ ((s - r) + (r + j)) * β ^ j := by rw [pow_add]; ring
          _ = (-1 : ℝ) ^ (s - r) * x ^ (j + s) * β ^ j := by rw [hsum_exp]
          _ = (-1 : ℝ) ^ (s - r) * (β ^ j * x ^ j) * x ^ s := by rw [pow_add]; ring
      rw [show r - j - i = r - (j + i) by omega]
      calc
        ((-x) ^ (s - r) * (s.choose r : ℝ)) * (1 / (n : ℝ) ^ k) *
            ((β ^ j / (j.factorial : ℝ)) * monom (r + j) x *
              (((j + i - 1).choose i : ℝ) *
                ((r.factorial : ℝ) / ((r - (j + i)).factorial : ℝ)) *
                (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ)))
            = (1 / (n : ℝ) ^ k) * (((-x) ^ (s - r) * monom (r + j) x * β ^ j) / (j.factorial : ℝ)) *
                ((j + i - 1).choose i : ℝ) *
                ((s.choose r : ℝ) * ((r.factorial : ℝ) / ((r - (j + i)).factorial : ℝ))) *
                (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ) := by ring
        _ = (1 / (n : ℝ) ^ k) * (((-1 : ℝ) ^ (s - r) * (β * x) ^ j * x ^ s) / (j.factorial : ℝ)) *
              ((j + i - 1).choose i : ℝ) *
              (((s.factorial : ℝ) / ((s - (j + i)).factorial : ℝ)) *
                ((s - (j + i)).choose (r - (j + i)) : ℝ)) *
              (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ) := by rw [hpowx, hfac]
        _ = (1 / (n : ℝ) ^ k) * (((β * x) ^ j / (j.factorial : ℝ)) *
              (((j + i - 1).choose i : ℝ) *
                ((s.factorial : ℝ) / ((s - (j + i)).factorial : ℝ)) *
                ((-1 : ℝ) ^ (s - r) * (((s - (j + i)).choose (r - (j + i)) : ℝ) *
                  (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ)))) * x ^ s) := by ring
    rw [hpull, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hswap, Finset.mul_sum]
  have hreduce :
      (∑ k ∈ Finset.range (s + 1), (1 / (n : ℝ) ^ k) *
          ∑ j ∈ Finset.range (k + 1), ((β * x) ^ j / (j.factorial : ℝ)) *
            ∑ i ∈ Finset.range (k - j + 1),
              ((j + i - 1).choose i : ℝ) * ((s.factorial : ℝ) / ((s - (j + i)).factorial : ℝ)) *
                (∑ r ∈ Finset.Icc k s,
                  (-1 : ℝ) ^ (s - r) * (((s - (j + i)).choose (r - (j + i)) : ℝ) *
                    (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ))) * x ^ s) =
        ∑ k ∈ Finset.Icc ((s + 1) / 2) s,
          x ^ s * ((1 / (n : ℝ) ^ k) *
            ∑ j ∈ Finset.range (k + 1),
              ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)) := by
    have hcoeff : ∀ k ∈ Finset.range (s + 1),
        (1 / (n : ℝ) ^ k) *
          ∑ j ∈ Finset.range (k + 1), ((β * x) ^ j / (j.factorial : ℝ)) *
            ∑ i ∈ Finset.range (k - j + 1),
              ((j + i - 1).choose i : ℝ) * ((s.factorial : ℝ) / ((s - (j + i)).factorial : ℝ)) *
                (∑ r ∈ Finset.Icc k s,
                  (-1 : ℝ) ^ (s - r) * (((s - (j + i)).choose (r - (j + i)) : ℝ) *
                    (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ))) * x ^ s =
          if s ≤ 2 * k then
            x ^ s * ((1 / (n : ℝ) ^ k) *
              ∑ j ∈ Finset.range (k + 1), ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ))
          else 0 := by
      intro k hk
      have hks := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases h2k : s ≤ 2 * k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2k h]
        have hxs :
            (∑ j ∈ Finset.range (k + 1), ((β * x) ^ j / (j.factorial : ℝ)) *
                ∑ i ∈ Finset.range (k - j + 1),
                  ((j + i - 1).choose i : ℝ) * ((s.factorial : ℝ) / ((s - (j + i)).factorial : ℝ)) *
                    (∑ r ∈ Finset.Icc k s,
                      (-1 : ℝ) ^ (s - r) * (((s - (j + i)).choose (r - (j + i)) : ℝ) *
                        (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ))) * x ^ s) =
              x ^ s * ∑ j ∈ Finset.range (k + 1),
                ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hisum :
              (∑ i ∈ Finset.range (k - j + 1),
                  ((j + i - 1).choose i : ℝ) * ((s.factorial : ℝ) / ((s - (j + i)).factorial : ℝ)) *
                    ∑ r ∈ Finset.Icc k s,
                      (-1 : ℝ) ^ (s - r) * (((s - (j + i)).choose (r - (j + i)) : ℝ) *
                        (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ))) =
                (coeffA k s j : ℝ) := by
            rw [coeffA_eq_sum_shift hks h2k j, Nat.cast_sum]
            have hsub_rng : Finset.range (min (k - j) (2 * k - s - j) + 1) ⊆
                Finset.range (k - j + 1) := by
              intro i hi
              exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
            symm
            rw [← Finset.sum_subset hsub_rng]
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hik : i ≤ k - j := by omega
              rw [central_moment_inner_sum k s j i hks hjk hik]
              by_cases hjmin : j ≤ min k (2 * k - s)
              · have hcond : s - k ≤ k - j - i := by omega
                have hdiv : (s - (j + i)).factorial ∣ s.factorial :=
                  Nat.factorial_dvd_factorial (by omega)
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hjmin h,
                  ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
                  Nat.cast_mul, Nat.cast_mul, Nat.cast_div hdiv (by positivity)]
              · have hcond : ¬ (s - k ≤ k - j - i) := by omega
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjmin,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
                  Nat.cast_zero, mul_zero]
            · intro i hi hnot
              have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [Finset.mem_range] at hnot
              rw [central_moment_inner_sum k s j i hks hjk hi']
              have hcond : ¬ (s - k ≤ k - j - i) := by omega
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, mul_zero]
          have hisum_x :
              (∑ i ∈ Finset.range (k - j + 1),
                  ((j + i - 1).choose i : ℝ) * ((s.factorial : ℝ) / ((s - (j + i)).factorial : ℝ)) *
                    (∑ r ∈ Finset.Icc k s,
                      (-1 : ℝ) ^ (s - r) * (((s - (j + i)).choose (r - (j + i)) : ℝ) *
                        (Nat.stirlingFirst (r - (j + i)) (r - k) : ℝ))) * x ^ s) =
                (coeffA k s j : ℝ) * x ^ s := by
            rw [← Finset.sum_mul, hisum]
          rw [hisum_x]
          ring
        rw [hxs]
        ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2k]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj ↦ ?_)
        have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi ↦ ?_)
        have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [central_moment_inner_sum k s j i hks hjk hik,
          ite_eq_right_iff.mpr fun h ↦ absurd (by omega) h2k, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_filter]
    have hfilt : (Finset.range (s + 1)).filter (fun k ↦ s ≤ 2 * k) =
        Finset.Icc ((s + 1) / 2) s := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hfilt]
  exact hreduce

/-- Asymptotic decay of central moments:
$$(P_n^\beta \psi_x^s)(x) = O\bigl(n^{-\lfloor (s + 1) / 2 \rfloor}\bigr)
  \qquad (n \to \infty)$$
for all $\beta, x \in \mathbb{R}$ and $s \in \mathbb{N}$. -/
theorem semiExpPW_psi_pow_isBigO (β x : ℝ) (s : ℕ) :
    (fun n : ℕ ↦ semiExpPW β n (fun t ↦ psi x t ^ s) x) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(((s + 1) / 2 : ℕ) : ℝ)) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have h0 : semiExpPW β n (fun t ↦ psi x t ^ 0) x = 1 := by
      rw [semiExpPW_psi_pow_zero β hn x, monom_apply, pow_zero]
    simp only [Real.norm_eq_abs, Nat.zero_add, Nat.reduceDiv, Nat.cast_zero, neg_zero,
      Real.rpow_zero, abs_one, mul_one]
    rw [h0, abs_one]
  · have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
    set m := (s + 1) / 2
    set C : ℝ := |x ^ s| * ∑ k ∈ Finset.Icc m s,
      |∑ j ∈ Finset.range (k + 1), ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)|
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [semiExpPW_psi_pow β hn hs x, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.rpow_neg hn_pos.le, Real.rpow_natCast, abs_inv, abs_pow,
      abs_of_pos hn_pos, abs_mul]
    have hsum_le :
        |∑ k ∈ Finset.Icc m s, (1 / (n : ℝ) ^ k) *
            ∑ j ∈ Finset.range (k + 1),
              ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)| ≤
          (∑ k ∈ Finset.Icc m s,
            |∑ j ∈ Finset.range (k + 1),
              ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)|) * ((n : ℝ) ^ m)⁻¹ := by
      calc
        |∑ k ∈ Finset.Icc m s, (1 / (n : ℝ) ^ k) *
            ∑ j ∈ Finset.range (k + 1),
              ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)|
            ≤ ∑ k ∈ Finset.Icc m s,
                |(1 / (n : ℝ) ^ k) *
                  ∑ j ∈ Finset.range (k + 1),
                    ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc m s,
              |∑ j ∈ Finset.range (k + 1),
                ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)| *
                ((n : ℝ) ^ m)⁻¹ := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
              have hnpow : (1 : ℝ) / (n : ℝ) ^ k ≤ ((n : ℝ) ^ m)⁻¹ := by
                rw [one_div, inv_le_inv₀ (pow_pos hn_pos k) (pow_pos hn_pos m)]
                exact pow_le_pow_right₀ (by exact_mod_cast hn) hmk
              rw [abs_mul, abs_of_pos (div_pos one_pos (pow_pos hn_pos k)), mul_comm]
              exact mul_le_mul_of_nonneg_left hnpow (abs_nonneg _)
        _ = (∑ k ∈ Finset.Icc m s,
              |∑ j ∈ Finset.range (k + 1),
                ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)|) *
              ((n : ℝ) ^ m)⁻¹ := (Finset.sum_mul _ _ _).symm
    calc
      |x ^ s| * |∑ k ∈ Finset.Icc m s, (1 / (n : ℝ) ^ k) *
            ∑ j ∈ Finset.range (k + 1),
              ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)|
          ≤ |x ^ s| * ((∑ k ∈ Finset.Icc m s,
              |∑ j ∈ Finset.range (k + 1),
                ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)|) *
              ((n : ℝ) ^ m)⁻¹) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = C * ((n : ℝ) ^ m)⁻¹ := by ring

/-- Even-order central-moment asymptotic bound
$(P_n^\beta \psi_x^{2q})(x) = O(n^{-q})$ as $n \to \infty$. -/
theorem semiExpPW_psi_pow_two_mul_isBigO (β x : ℝ) (q : ℕ) :
    (fun n : ℕ ↦ semiExpPW β n (fun t ↦ psi x t ^ (2 * q)) x) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
  have h := semiExpPW_psi_pow_isBigO β x (2 * q)
  have hdiv : (2 * q + 1) / 2 = q := by omega
  simpa only [hdiv] using h

/-- Even-order central-moment asymptotic bound
$(P_n^\beta \psi_x^{2q+2})(x) = O(n^{-(q+1)})$ as $n \to \infty$. -/
theorem semiExpPW_psi_pow_two_mul_add_two_isBigO (β x : ℝ) (q : ℕ) :
    (fun n : ℕ ↦ semiExpPW β n (fun t ↦ psi x t ^ (2 * q + 2)) x) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-((q + 1 : ℕ) : ℝ)) := by
  have h := semiExpPW_psi_pow_isBigO β x (2 * q + 2)
  have hdiv : (2 * q + 2 + 1) / 2 = q + 1 := by omega
  simpa only [hdiv] using h

private lemma coeffA_central_vals :
    coeffA 1 1 0 = 0 ∧ coeffA 1 1 1 = 1 ∧
    coeffA 1 2 0 = 1 ∧ coeffA 1 2 1 = 0 ∧
    coeffA 2 2 0 = 0 ∧ coeffA 2 2 1 = 2 ∧ coeffA 2 2 2 = 2 ∧
    coeffA 2 3 0 = 2 ∧ coeffA 2 3 1 = 3 ∧ coeffA 2 3 2 = 0 ∧
    coeffA 3 3 0 = 0 ∧ coeffA 3 3 1 = 6 ∧ coeffA 3 3 2 = 12 ∧ coeffA 3 3 3 = 6 ∧
    coeffA 2 4 0 = 3 ∧ coeffA 2 4 1 = 0 ∧ coeffA 2 4 2 = 0 ∧
    coeffA 3 4 0 = 6 ∧ coeffA 3 4 1 = 20 ∧ coeffA 3 4 2 = 12 ∧ coeffA 3 4 3 = 0 ∧
    coeffA 4 4 0 = 0 ∧ coeffA 4 4 1 = 24 ∧ coeffA 4 4 2 = 72 ∧ coeffA 4 4 3 = 72 ∧
    coeffA 4 4 4 = 24 := by
  simp only [coeffA_def]
  decide

/-- Explicit first central moment $(P_n^\beta \psi_x^1)(x) = \frac{\beta x^2}{n}$ for $n \ge 1$. -/
theorem semiExpPW_psi_pow_one (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    semiExpPW β n (fun t ↦ psi x t ^ 1) x = β * x ^ 2 / n := by
  rcases coeffA_central_vals with ⟨h10, h11, _⟩
  rw [semiExpPW_psi_pow β hn (by omega : 1 ≤ 1) x]
  norm_num [Finset.Icc_self, Finset.sum_range_succ, h10, h11, Nat.factorial]
  ring

/-- Explicit second central moment
$(P_n^\beta \psi_x^2)(x) = \frac{x^2}{n} + \frac{\beta x^3(2 + \beta x)}{n^2}$ for $n \ge 1$. -/
theorem semiExpPW_psi_pow_two (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    semiExpPW β n (fun t ↦ psi x t ^ 2) x =
      x ^ 2 / n + β * x ^ 3 * (2 + β * x) / (n : ℝ) ^ 2 := by
  rcases coeffA_central_vals with ⟨_, _, h120, h121, h220, h221, h222, _⟩
  rw [semiExpPW_psi_pow β hn (by omega : 1 ≤ 2) x]
  have hIcc : Finset.Icc ((2 + 1) / 2) 2 = {1, 2} := by decide
  rw [hIcc]
  norm_num [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), Finset.sum_range_succ,
    h120, h121, h220, h221, h222, Nat.factorial]
  ring

/-- Explicit third central moment
$(P_n^\beta \psi_x^3)(x) =
  \frac{x^3(2 + 3\beta x)}{n^2} + \frac{\beta x^4(6 + 6\beta x + \beta^2 x^2)}{n^3}$
for $n \ge 1$. -/
theorem semiExpPW_psi_pow_three (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    semiExpPW β n (fun t ↦ psi x t ^ 3) x =
      x ^ 3 * (2 + 3 * β * x) / (n : ℝ) ^ 2 +
        β * x ^ 4 * (6 + 6 * β * x + β ^ 2 * x ^ 2) / (n : ℝ) ^ 3 := by
  rcases coeffA_central_vals with
    ⟨_, _, _, _, _, _, _, h230, h231, h232, h330, h331, h332, h333, _⟩
  rw [semiExpPW_psi_pow β hn (by omega : 1 ≤ 3) x]
  have hIcc : Finset.Icc ((3 + 1) / 2) 3 = {2, 3} := by decide
  rw [hIcc]
  norm_num [Finset.sum_pair (by omega : (2 : ℕ) ≠ 3), Finset.sum_range_succ,
    h230, h231, h232, h330, h331, h332, h333, Nat.factorial]
  ring

/-- Explicit fourth central moment
$(P_n^\beta \psi_x^4)(x) =
  \frac{3 x^4}{n^2} + \frac{2 x^4(3 + \beta x)(1 + 3\beta x)}{n^3} +
  \frac{\beta x^5(24 + \beta x(6 + \beta x)^2)}{n^4}$
for $n \ge 1$. -/
theorem semiExpPW_psi_pow_four (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    semiExpPW β n (fun t ↦ psi x t ^ 4) x =
      3 * x ^ 4 / (n : ℝ) ^ 2 +
        2 * x ^ 4 * (3 + β * x) * (1 + 3 * β * x) / (n : ℝ) ^ 3 +
        β * x ^ 5 * (24 + β * x * (6 + β * x) ^ 2) / (n : ℝ) ^ 4 := by
  rcases coeffA_central_vals with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      h240, h241, h242, h340, h341, h342, h343, h440, h441, h442, h443, h444⟩
  rw [semiExpPW_psi_pow β hn (by omega : 1 ≤ 4) x]
  rw [show (4 + 1) / 2 = 2 by omega,
    Finset.sum_Icc_succ_top (by omega : 2 ≤ 4),
    Finset.sum_Icc_succ_top (by omega : 2 ≤ 3),
    Finset.Icc_self, Finset.sum_singleton]
  norm_num [Finset.sum_range_succ,
    h240, h241, h242, h340, h341, h342, h343, h440, h441, h442, h443, h444, Nat.factorial]
  ring

end CentralMoments

end Papers.arxiv_2509_12270

end
