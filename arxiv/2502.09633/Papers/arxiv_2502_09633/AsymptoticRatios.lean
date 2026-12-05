module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas L. Curtright, "Bernoulli
   Partitions", arXiv:2502.09633, https://arxiv.org/abs/2502.09633. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09633.AsymptoticBessel
public import Papers.arxiv_2502_09633.PartitionRecurrence

import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Exact Zeta-Ratio Identity, Asymptotic Ratio Theorem, Partitions of Unity, and Bounds

This module formalizes the Added Note exact zeta-ratio representation, the unconditional proof of
the asymptotic ratio conjecture, the asymptotic approximant equivalence, row-index monotonicity for
columns $n \in \{2, 3, 4, 5\}$, finite and infinite partitions of unity, normalization uniqueness,
the spherical Bessel series identity, and progressive two-sided rational bounds on $|B_{2m}|$ in
Thomas L. Curtright's preprint *Bernoulli Partitions* (`arXiv:2502.09633`, lines 379–406, 450–456,
482–490, 522–556, and 625–626) under standard Lean axioms:

* Added Note exact zeta-ratio identities (`bernoulliPartition_div_abs_bernoulli_eq_sum_zeta_re`,
  `bernoulliPartition_div_abs_bernoulli_eq_monomial_zeta`,
  `bernoulliPartition_div_abs_bernoulli_eq_sum_tsum`) expressing $b_m(n) / |B_{2m}|$ ($2 \le n \le
  m$) by replacing $x^d \mapsto \pi^{2d} \zeta(2m - 2d) / \zeta(2m)$ in $p_n(x)$ (Equation `(9)`);
* asymptotic ratios $a(n) = p_n(\pi^2)$ (Equation `(8)`, `partitionAsymptoticRatio`) and the
  unconditional proof of Conjecture 1 (`tendsto_bernoulliPartition_div_abs_bernoulli`,
  `tendsto_bernoulliPartition_div_abs_bernoulli_eval`):
  $\lim_{m \to \infty} b_m(n) / |B_{2m}| = p_n(\pi^2)$ for all $n \ge 2$;
* growth $|B_{2m}| \sim \frac{2(2m)!}{(2\pi)^{2m}}$ (`tendsto_abs_bernoulli_div_asymptotic`),
  unbounded growth $b_m(n) \to +\infty$ (`tendsto_bernoulliPartition_atTop`), Equation `(14)`
  (`bernoulliPartitionApproximant`, `tendsto_bernoulliPartition_div_approximant`), three-term
  ratio recurrence (`bernoulliPartition_div_abs_bernoulli_recurrence`), and strict row-index
  monotonicity for columns $n \in \{2, 3, 4, 5\}$
  (`bernoulliPartition_div_abs_bernoulli_strictAntiOn_two`,
  `bernoulliPartition_div_abs_bernoulli_strictAntiOn_three`,
  `bernoulliPartition_div_abs_bernoulli_strictMonoOn_four`,
  `bernoulliPartition_div_abs_bernoulli_strictMonoOn_five`; higher columns $n \ge 6$ are noted only
  as an empirical observation in the preprint);
* finite and infinite partitions of unity (`sum_bernoulliPartition_div_abs_bernoulli_eq_one`,
  `hasSum_partitionAsymptoticRatio`, `tsum_partitionAsymptoticRatio`), general sinc series
  (`hasSum_partitionAsymptoticPoly_of_nonneg`), Reference `[11]` Bessel series
  (`hasSum_besselJ_nat_sub_half_pi_eq_zero`, `tsum_besselJ_nat_sub_half_pi_eq_zero`), Remark 1
  normalization uniqueness (`partitionAsymptoticPoly_isPartitionOfOne_iff`), and progressive
  two-sided rational bounds (`bernoulliPartitionPartialSum`,
  `bernoulliPartitionPartialSum_lt_abs_bernoulli_lt`,
  `bernoulliPartitionPartialSum_le_abs_bernoulli_lt_add_self`).

## Main declarations

* `Papers.arxiv_2502_09633.bernoulliPartition_div_abs_bernoulli_eq_sum_zeta_re`,
  `Papers.arxiv_2502_09633.bernoulliPartition_div_abs_bernoulli_eq_monomial_zeta`,
  `Papers.arxiv_2502_09633.bernoulliPartition_div_abs_bernoulli_eq_sum_tsum`.
* `Papers.arxiv_2502_09633.partitionAsymptoticRatio`,
  `Papers.arxiv_2502_09633.tendsto_bernoulliPartition_div_abs_bernoulli`,
  `Papers.arxiv_2502_09633.tendsto_bernoulliPartition_atTop`,
  `Papers.arxiv_2502_09633.bernoulliPartitionApproximant`,
  `Papers.arxiv_2502_09633.tendsto_bernoulliPartition_div_approximant`.
* `Papers.arxiv_2502_09633.bernoulliPartition_div_abs_bernoulli_recurrence`,
  `Papers.arxiv_2502_09633.bernoulliPartition_div_abs_bernoulli_strictAntiOn_two`,
  `Papers.arxiv_2502_09633.bernoulliPartition_div_abs_bernoulli_strictAntiOn_three`,
  `Papers.arxiv_2502_09633.bernoulliPartition_div_abs_bernoulli_strictMonoOn_four`,
  `Papers.arxiv_2502_09633.bernoulliPartition_div_abs_bernoulli_strictMonoOn_five`.
* `Papers.arxiv_2502_09633.sum_bernoulliPartition_div_abs_bernoulli_eq_one`,
  `Papers.arxiv_2502_09633.sum_Icc_partitionAsymptoticPoly_mul_X`,
  `Papers.arxiv_2502_09633.hasSum_partitionAsymptoticPoly_of_nonneg`,
  `Papers.arxiv_2502_09633.hasSum_partitionAsymptoticRatio`,
  `Papers.arxiv_2502_09633.hasSum_besselJ_nat_sub_half_pi_eq_zero`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_isPartitionOfOne_iff`.
* `Papers.arxiv_2502_09633.bernoulliPartitionPartialSum`,
  `Papers.arxiv_2502_09633.bernoulliPartitionPartialSum_strictMonoOn`,
  `Papers.arxiv_2502_09633.bernoulliPartitionPartialSum_lt_abs_bernoulli_lt`,
  `Papers.arxiv_2502_09633.bernoulliPartitionPartialSum_le_abs_bernoulli_lt_add_self`.

## Source correspondence

* `main.tex` (`arXiv:2502.09633`, lines 379–406, 450–456, 482–490,
  522–556, 625–626): Added Note (lines 552–556), Equation `(8)` and Conjecture 1 with Equation
  `(9)` (`\label{punchline}`, lines 385–406), Equation `(14)` (`\label{bAsymptotic}`, lines
  482–490), Remark 1 uniqueness (lines 450–455), partitions of unity and Reference `[11]`
  (`\bibitem{BesselSum}`, lines 522–533, 625–626), and progressive bounds (lines 542–550).

## Formalization Notes

None (see `README.md`).
-/

public section

namespace Papers.arxiv_2502_09633

open Finset Filter Polynomial Real
open scoped Nat BigOperators Topology

/-! ### Exact even-zeta ratio identities -/

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (x : ℝ) :
    (∑ k ∈ s, p k).eval x = ∑ k ∈ s, (p k).eval x :=
  map_sum (evalRingHom x) p s

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (d : ℕ) :
    (∑ k ∈ s, p k).coeff d = ∑ k ∈ s, (p k).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (g i))) :
    Filter.Tendsto (fun m ↦ ∑ i ∈ s, f i m) Filter.atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma descFactorial_mul_sub_factorial {a b : ℕ} (h : b ≤ a) :
    a.descFactorial b * (a - b)! = a ! := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (b !),
    Nat.choose_mul_factorial_mul_factorial h]

private lemma factorial_mul_descFactorial_div_eq {n k : ℕ} (hk : 2 * k + 2 ≤ n) :
    (((n - 2)! : ℕ) : ℝ) * (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℝ) /
        (((2 * n - 3)! : ℕ) : ℝ) =
      ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
        (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) := by
  have h1 := descFactorial_mul_sub_factorial (a := n - 2) (b := 2 * k) (by omega)
  have h2 := descFactorial_mul_sub_factorial (a := 2 * n - 3 - 2 * k) (b := n - 1) (by omega)
  rw [show 2 * n - 3 - 2 * k - (n - 1) = n - 2 - 2 * k by omega] at h2
  have h3 := descFactorial_mul_sub_factorial (a := 2 * n - 3) (b := 2 * k) (by omega)
  have h1r : (((n - 2)! : ℕ) : ℝ) =
      (((n - 2).descFactorial (2 * k) : ℕ) : ℝ) * (((n - 2 - 2 * k)! : ℕ) : ℝ) := by
    exact_mod_cast h1.symm
  have h2r : (((2 * n - 3 - 2 * k)! : ℕ) : ℝ) =
      (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℝ) *
        (((n - 2 - 2 * k)! : ℕ) : ℝ) := by
    exact_mod_cast h2.symm
  have h3r : (((2 * n - 3)! : ℕ) : ℝ) =
      (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ) * (((2 * n - 3 - 2 * k)! : ℕ) : ℝ) := by
    exact_mod_cast h3.symm
  have hd1 : (((n - 2 - 2 * k)! : ℕ) : ℝ) ≠ 0 := by positivity
  have hd2 : (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : n - 1 ≤ 2 * n - 3 - 2 * k)).ne'
  have hd3 : (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : 2 * k ≤ 2 * n - 3)).ne'
  rw [h1r, h3r, h2r]
  field_simp [hd1, hd2, hd3]

private lemma riemannZeta_two_mul_re_eq_tsum {r : ℕ} (hr : 1 ≤ r) :
    (riemannZeta (2 * r)).re = ∑' l : ℕ, 1 / (l : ℝ) ^ (2 * r) := by
  have h1 := abs_bernoulli_two_mul_eq_zeta_re hr
  have h2 := abs_bernoulli_two_mul_eq_tsum_zeta hr
  have hpref : (2 * ((2 * r)! : ℝ) / (2 * Real.pi) ^ (2 * r)) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpref (h1.symm.trans h2)

private lemma riemannZeta_two_mul_re_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < (riemannZeta (2 * r)).re := by
  rw [riemannZeta_two_mul_re_eq_tsum hr]
  exact zero_lt_one.trans (Bernoulli.one_lt_tsum_one_div_nat_pow_even hr)

/-- Exact even-zeta ratio representation of $b_m(n) / |B_{2m}|$ for all $2 \le n \le m$:
$$\frac{b_m(n)}{|B_{2m}|} = \frac{1}{4n^2 - 1} \sum_{k=0}^{\lfloor n/2 \rfloor - 1}
\frac{(-4)^k}{(2k + 1)!} \frac{(n - 2)^{\underline{2k}}}{(2n - 3)^{\underline{2k}}} \cdot
\pi^{2(k + 1)} \frac{\mathrm{Re}\,\zeta(2(m - k - 1))}{\mathrm{Re}\,\zeta(2m)}.$$ -/
theorem bernoulliPartition_div_abs_bernoulli_eq_sum_zeta_re {m n : ℕ} (hn : 2 ≤ n)
    (hnm : n ≤ m) :
    (bernoulliPartition m n : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)| =
      (1 / (4 * (n : ℝ) ^ 2 - 1)) *
        ∑ k ∈ Finset.range (n / 2),
          ((-4 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ)) *
            ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
              (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) *
            (Real.pi ^ (2 * (k + 1)) *
              ((riemannZeta (2 * (m - k - 1))).re / (riemannZeta (2 * m)).re)) := by
  have hm1 : 1 ≤ m := by omega
  rw [signedPartition_eq_bernoulliPartition m n, partitionMatrixInvEntry_def m n,
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  push_cast
  have hzm_ne : (riemannZeta (2 * m)).re ≠ 0 := (riemannZeta_two_mul_re_pos hm1).ne'
  have h2m_fac : ((2 * m)! : ℝ) ≠ 0 := by positivity
  have h4n_ne : 4 * (n : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h2n3_fac : ((2 * n - 3)! : ℝ) ≠ 0 := by positivity
  have h2pi_m : (2 * Real.pi) ^ (2 * m) ≠ 0 := by positivity
  rw [abs_bernoulli_two_mul_eq_zeta_re hm1]
  have hpull :
      ((-1 : ℝ) ^ (m + 1) * (-((n - 2)! : ℝ) / (4 * (4 * (n : ℝ) ^ 2 - 1) * ((2 * n - 3)! : ℝ)) *
        ∑ k ∈ Finset.range (n / 2),
          (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℝ) / (((2 * k + 1)! : ℕ) : ℝ) *
            ((2 * m)! : ℝ) / (((2 * m - 2 * k - 2)! : ℕ) : ℝ) *
              (_root_.bernoulli (2 * m - 2 * k - 2) : ℝ))) /
        (2 * ((2 * m)! : ℝ) / (2 * Real.pi) ^ (2 * m) * (riemannZeta (2 * m)).re) =
      (1 / (4 * (n : ℝ) ^ 2 - 1)) *
        ∑ k ∈ Finset.range (n / 2),
          (-((-1 : ℝ) ^ (m + 1) * (_root_.bernoulli (2 * m - 2 * k - 2) : ℝ))) *
            ((((n - 2)! : ℕ) : ℝ) * (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℝ) /
              (((2 * n - 3)! : ℕ) : ℝ)) /
            (((2 * k + 1)! : ℕ) : ℝ) *
            (((2 * m)! : ℝ) / (((2 * m - 2 * k - 2)! : ℕ) : ℝ)) /
            (4 * (2 * ((2 * m)! : ℝ) / (2 * Real.pi) ^ (2 * m) * (riemannZeta (2 * m)).re)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : (((2 * k + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
    have hk2 : (((2 * m - 2 * k - 2)! : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hzm_ne, h2m_fac, h4n_ne, h2n3_fac, h2pi_m, hk1, hk2]
  rw [hpull]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n / 2 := Finset.mem_range.mp hk
  have hmk1 : 1 ≤ m - k - 1 := by omega
  have h2mk : 2 * m - 2 * k - 2 = 2 * (m - k - 1) := by omega
  have hcast : ((m - k - 1 : ℕ) : ℂ) = (m : ℂ) - (k : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [h2mk, factorial_mul_descFactorial_div_eq (by omega : 2 * k + 2 ≤ n),
    bernoulli_two_mul_eq_neg_one_pow_mul_abs hmk1, abs_bernoulli_two_mul_eq_zeta_re hmk1, hcast]
  have hsgn : -((-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m - k - 1 + 1) *
      (2 * ((2 * (m - k - 1))! : ℝ) / (2 * Real.pi) ^ (2 * (m - k - 1)) *
        (riemannZeta (2 * (m - k - 1))).re))) =
      (-1 : ℝ) ^ k * (2 * ((2 * (m - k - 1))! : ℝ) / (2 * Real.pi) ^ (2 * (m - k - 1)) *
        (riemannZeta (2 * (m - k - 1))).re) := by
    have hexp : m + 1 + (m - k - 1 + 1) = 2 * (m - k) + k + 1 := by omega
    have hp : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m - k - 1 + 1) = -((-1 : ℝ) ^ k) := by
      rw [← pow_add, hexp, pow_succ, pow_add, pow_mul]
      norm_num
    linear_combination (2 * ((2 * (m - k - 1))! : ℝ) / (2 * Real.pi) ^ (2 * (m - k - 1)) *
      (riemannZeta (2 * (m - k - 1))).re) * (-hp)
  rw [hsgn]
  have h2pi_split : (2 * Real.pi) ^ (2 * m) =
      (2 * Real.pi) ^ (2 * (m - k - 1)) * (4 * (4 : ℝ) ^ k * Real.pi ^ (2 * (k + 1))) := by
    have hm_split : 2 * m = 2 * (m - k - 1) + 2 * (k + 1) := by omega
    rw [hm_split, pow_add, mul_pow (2 : ℝ) Real.pi (2 * (k + 1)),
      pow_mul (2 : ℝ) 2 (k + 1), show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ' (4 : ℝ) k]
  have h4pow : (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 : ℝ) ^ k := by
    rw [show (-4 : ℝ) = (-1 : ℝ) * 4 by norm_num, mul_pow]
  have hmk_fac : (((2 * (m - k - 1))! : ℕ) : ℝ) ≠ 0 := by positivity
  have h2k1_fac : (((2 * k + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  have hdesc_ne : (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : 2 * k ≤ 2 * n - 3)).ne'
  have h2pi_mk : (2 * Real.pi) ^ (2 * (m - k - 1)) ≠ 0 := by positivity
  rw [h2pi_split, h4pow]
  field_simp [hzm_ne, h2m_fac, hmk_fac, h2k1_fac, hdesc_ne, h2pi_mk]

/-- Constant term $(p_n).\mathrm{coeff}\,0 = 0$ for every $n \in \mathbb{N}$. -/
theorem coeff_partitionAsymptoticPoly_zero (n : ℕ) :
    (partitionAsymptoticPoly n).coeff 0 = 0 := by
  rw [partitionAsymptoticPoly_def, Polynomial.coeff_C_mul, poly_coeff_sum]
  simp

/-- Degree upper bound $\deg p_n \le \lfloor n / 2 \rfloor$ for every $n \in \mathbb{N}$. -/
theorem natDegree_partitionAsymptoticPoly_le (n : ℕ) :
    (partitionAsymptoticPoly n).natDegree ≤ n / 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
  rw [partitionAsymptoticPoly_def, Polynomial.coeff_C_mul, poly_coeff_sum,
    Finset.sum_eq_zero (fun k hk ↦ ?_), mul_zero]
  have hk_lt : k < n / 2 := Finset.mem_range.mp hk
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega),
    mul_zero]

private lemma coeff_partitionAsymptoticPoly_succ {n k : ℕ} (hk : k < n / 2) :
    (partitionAsymptoticPoly n).coeff (k + 1) =
      (1 / (4 * (n : ℝ) ^ 2 - 1)) *
        ((-4 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
          (((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
            (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) := by
  rw [partitionAsymptoticPoly_def, Polynomial.coeff_C_mul, poly_coeff_sum]
  congr 1
  rw [Finset.sum_eq_single k
    (fun j _ hjk ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ by exfalso; exact hjk (by omega)), mul_zero])
    (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]
  simp

/-- Monomial-replacement zeta-ratio identity for $b_m(n) / |B_{2m}|$ ($2 \le n \le m$):
replacing each monomial $X^d$ ($1 \le d \le \lfloor n / 2 \rfloor$) in $p_n(X)$ by
$\pi^{2d} \frac{\mathrm{Re}\,\zeta(2(m - d))}{\mathrm{Re}\,\zeta(2m)}$ recovers the exact rational
partition ratio. -/
theorem bernoulliPartition_div_abs_bernoulli_eq_monomial_zeta {m n : ℕ} (hn : 2 ≤ n)
    (hnm : n ≤ m) :
    (bernoulliPartition m n : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)| =
      ∑ d ∈ Finset.Icc 1 (n / 2),
        (partitionAsymptoticPoly n).coeff d *
          (Real.pi ^ (2 * d) * ((riemannZeta (2 * (m - d))).re / (riemannZeta (2 * m)).re)) := by
  rw [bernoulliPartition_div_abs_bernoulli_eq_sum_zeta_re hn hnm, Finset.mul_sum]
  refine Finset.sum_nbij' (fun k ↦ k + 1) (fun d ↦ d - 1)
    (fun k hk ↦ by have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun d hd ↦ by have := Finset.mem_Icc.mp hd; exact Finset.mem_range.mpr (by omega))
    (fun _ _ ↦ by omega) (fun d hd ↦ by have := Finset.mem_Icc.mp hd; omega) (fun k hk ↦ ?_)
  have hk_lt : k < n / 2 := Finset.mem_range.mp hk
  have hcd : (m : ℂ) - (k : ℂ) - 1 = (m : ℂ) - ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [coeff_partitionAsymptoticPoly_succ hk_lt, hcd]; ring

/-- Real Dirichlet-series representation of $b_m(n) / |B_{2m}|$ for all $2 \le n \le m$. -/
theorem bernoulliPartition_div_abs_bernoulli_eq_sum_tsum {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    (bernoulliPartition m n : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)| =
      (1 / (4 * (n : ℝ) ^ 2 - 1)) *
        ∑ k ∈ Finset.range (n / 2),
          ((-4 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ)) *
            ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
              (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) *
            (Real.pi ^ (2 * (k + 1)) *
              ((∑' l : ℕ, 1 / (l : ℝ) ^ (2 * (m - k - 1))) /
                (∑' l : ℕ, 1 / (l : ℝ) ^ (2 * m)))) := by
  rw [bernoulliPartition_div_abs_bernoulli_eq_sum_zeta_re hn hnm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n / 2 := Finset.mem_range.mp hk
  have hcast : (m : ℂ) - (k : ℂ) - 1 = ((m - k - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast, riemannZeta_two_mul_re_eq_tsum (by omega : 1 ≤ m - k - 1),
    riemannZeta_two_mul_re_eq_tsum (by omega : 1 ≤ m)]

/-! ### Unconditional proof of the asymptotic ratio limit -/

/-- Asymptotic ratio $a(n) = p_n(\pi^2)$ of column $n$ of the Bernoulli partition table. -/
noncomputable def partitionAsymptoticRatio (n : ℕ) : ℝ :=
  (partitionAsymptoticPoly n).eval (Real.pi ^ 2)

/-- Definitional expansion of `partitionAsymptoticRatio`. -/
theorem partitionAsymptoticRatio_def (n : ℕ) :
    partitionAsymptoticRatio n = (partitionAsymptoticPoly n).eval (Real.pi ^ 2) := by rfl

/-- Evaluation rewrite for `partitionAsymptoticRatio`. -/
@[simp]
theorem partitionAsymptoticRatio_eq_eval (n : ℕ) :
    partitionAsymptoticRatio n = (partitionAsymptoticPoly n).eval (Real.pi ^ 2) := by rfl

/-- Vanishing first-column asymptotic ratio $a(1) = 0$. -/
theorem partitionAsymptoticRatio_one : partitionAsymptoticRatio 1 = 0 := by
  rw [partitionAsymptoticRatio_def, partitionAsymptoticPoly_one, Polynomial.eval_zero]

/-- Explicit closed form $a(2) = \frac{\pi^2}{15}$. -/
theorem partitionAsymptoticRatio_two : partitionAsymptoticRatio 2 = Real.pi ^ 2 / 15 := by
  rw [partitionAsymptoticRatio_def, partitionAsymptoticPoly_two, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]; ring

/-- Explicit closed form $a(3) = \frac{\pi^2}{35}$. -/
theorem partitionAsymptoticRatio_three : partitionAsymptoticRatio 3 = Real.pi ^ 2 / 35 := by
  rw [partitionAsymptoticRatio_def, partitionAsymptoticPoly_three, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]; ring

/-- Explicit closed form $a(4) = \frac{1}{63} \pi^2 \left(1 - \frac{1}{15} \pi^2\right)$. -/
theorem partitionAsymptoticRatio_four :
    partitionAsymptoticRatio 4 =
      (1 / 63 : ℝ) * Real.pi ^ 2 * (1 - (1 / 15 : ℝ) * Real.pi ^ 2) := by
  rw [partitionAsymptoticRatio_def]; exact partitionAsymptoticPoly_four_eval (Real.pi ^ 2)

/-- Explicit closed form $a(5) = \frac{1}{99} \pi^2 \left(1 - \frac{2}{21} \pi^2\right)$. -/
theorem partitionAsymptoticRatio_five :
    partitionAsymptoticRatio 5 =
      (1 / 99 : ℝ) * Real.pi ^ 2 * (1 - (2 / 21 : ℝ) * Real.pi ^ 2) := by
  rw [partitionAsymptoticRatio_def]; exact partitionAsymptoticPoly_five_eval (Real.pi ^ 2)

/-- Spherical Bessel formula for $a(n)$ across all $n \ge 1$:
$$a(n) = \frac{\pi}{\sqrt{2}} \frac{n!}{(2n + 1)!} (2\pi)^n J_{n - 1/2}(\pi).$$ -/
theorem partitionAsymptoticRatio_eq_besselJ {n : ℕ} (hn : 1 ≤ n) :
    partitionAsymptoticRatio n =
      (Real.pi / Real.sqrt 2) * ((n ! : ℝ) / (((2 * n + 1)! : ℕ) : ℝ)) * (2 * Real.pi) ^ n *
        Real.besselJ ((n : ℝ) - 1 / 2) Real.pi := by
  rw [partitionAsymptoticRatio_def]; exact partitionAsymptoticPoly_pi_sq_eq_besselJ hn

/-- Strict positivity $a(n) > 0$ for all $n \ge 2$. -/
theorem partitionAsymptoticRatio_pos {n : ℕ} (hn : 2 ≤ n) : 0 < partitionAsymptoticRatio n := by
  rw [partitionAsymptoticRatio_def]; exact partitionAsymptoticPoly_pi_sq_pos hn

/-- Strict unit upper bound $a(n) < 1$ for all $n \ge 2$. -/
theorem partitionAsymptoticRatio_lt_one {n : ℕ} (hn : 2 ≤ n) :
    partitionAsymptoticRatio n < 1 := by
  rw [partitionAsymptoticRatio_def]; exact partitionAsymptoticPoly_pi_sq_lt_one hn

/-- Strict monotonic decrease of $a(n)$ as a function of the column index $n \ge 2$. -/
theorem partitionAsymptoticRatio_strictAntiOn :
    StrictAntiOn partitionAsymptoticRatio {n | 2 ≤ n} := by
  exact partitionAsymptoticPoly_pi_sq_strictAntiOn

/-- Large-$m$ limit $\lim_{m \to \infty} \sum_{l=0}^\infty \frac{1}{l^{2m}} = 1$. -/
theorem tendsto_tsum_even_zeta_atTop :
    Filter.Tendsto (fun m : ℕ ↦ ∑' l : ℕ, 1 / (l : ℝ) ^ (2 * m)) Filter.atTop (𝓝 1) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hden : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) - 2 * (1 / 4 : ℝ) ^ m) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hpow.const_mul 2)
  have hup : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (1 - 2 * (1 / 4 : ℝ) ^ m))
      Filter.atTop (𝓝 ((1 : ℝ) / 1)) :=
    Filter.Tendsto.div tendsto_const_nhds hden one_ne_zero
  rw [div_one] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (Bernoulli.one_lt_tsum_one_div_nat_pow_even hm).le
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hz : (2 : ℝ) ^ (1 - (2 * (m : ℤ))) = 2 * (1 / 4 : ℝ) ^ m := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
        show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_mul (2 : ℝ) 2 m, show (2 : ℝ) ^ 2 = 4 by norm_num, div_eq_mul_inv, ← inv_pow,
        ← one_div]
    rw [← hz]
    exact (Bernoulli.tsum_one_div_nat_pow_even_lt hm).le

/-- Large-$m$ limit $\lim_{m \to \infty} \mathrm{Re}\,\zeta(2m) = 1$. -/
theorem tendsto_riemannZeta_two_mul_re_atTop :
    Filter.Tendsto (fun m : ℕ ↦ (riemannZeta (2 * m)).re) Filter.atTop (𝓝 1) := by
  refine tendsto_tsum_even_zeta_atTop.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact (riemannZeta_two_mul_re_eq_tsum hm).symm

/-- **Asymptotic ratio theorem** (polynomial evaluation form): for every column $n \ge 2$,
$$\lim_{m \to \infty} \frac{b_m(n)}{|B_{2m}|} = p_n(\pi^2).$$ -/
theorem tendsto_bernoulliPartition_div_abs_bernoulli_eval {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto
      (fun m : ℕ ↦ (bernoulliPartition m n : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|)
      Filter.atTop (𝓝 ((partitionAsymptoticPoly n).eval (Real.pi ^ 2))) := by
  have hev :
      (fun m : ℕ ↦ (bernoulliPartition m n : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|) =ᶠ[
        Filter.atTop]
      fun m : ℕ ↦
        (1 / (4 * (n : ℝ) ^ 2 - 1)) *
          ∑ k ∈ Finset.range (n / 2),
            ((-4 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ)) *
              ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
                (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) *
              (Real.pi ^ (2 * (k + 1)) *
                ((riemannZeta (2 * ((m - k - 1 : ℕ) : ℂ))).re / (riemannZeta (2 * m)).re)) := by
    filter_upwards [Filter.eventually_ge_atTop n] with m hnm
    rw [bernoulliPartition_div_abs_bernoulli_eq_sum_zeta_re hn hnm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n / 2 := Finset.mem_range.mp hk
    have hcast : (m : ℂ) - (k : ℂ) - 1 = ((m - k - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
  refine Filter.Tendsto.congr' hev.symm ?_
  have hval :
      (partitionAsymptoticPoly n).eval (Real.pi ^ 2) =
        (1 / (4 * (n : ℝ) ^ 2 - 1)) *
          ∑ k ∈ Finset.range (n / 2),
            ((-4 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ)) *
              ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
                (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) *
              (Real.pi ^ (2 * (k + 1)) * 1) := by
    rw [partitionAsymptoticPoly_def, Polynomial.eval_mul, Polynomial.eval_C, poly_eval_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← pow_mul]; ring
  rw [hval]
  refine tendsto_const_nhds.mul (tendsto_sum_atTop _ fun k _ ↦ ?_)
  refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
  have hsub : Filter.Tendsto (fun m : ℕ ↦ m - k - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k + 1, fun m hm ↦ by omega⟩
  have hdiv : Filter.Tendsto
      (fun m : ℕ ↦ (riemannZeta (2 * ((m - k - 1 : ℕ) : ℂ))).re / (riemannZeta (2 * m)).re)
      Filter.atTop (𝓝 ((1 : ℝ) / 1)) :=
    Filter.Tendsto.div (tendsto_riemannZeta_two_mul_re_atTop.comp hsub)
      tendsto_riemannZeta_two_mul_re_atTop one_ne_zero
  rwa [div_one] at hdiv

/-- **Asymptotic ratio theorem**: for every column $n \ge 2$,
$$\lim_{m \to \infty} \frac{b_m(n)}{|B_{2m}|} = a(n).$$ -/
theorem tendsto_bernoulliPartition_div_abs_bernoulli {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto
      (fun m : ℕ ↦ (bernoulliPartition m n : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|)
      Filter.atTop (𝓝 (partitionAsymptoticRatio n)) := by
  exact tendsto_bernoulliPartition_div_abs_bernoulli_eval hn

/-! ### Asymptotic growth, Bessel approximant, and row-index monotonicity -/

/-- Asymptotic equivalence $|B_{2m}| \sim \frac{2(2m)!}{(2\pi)^{2m}}$ as $m \to \infty$. -/
theorem tendsto_abs_bernoulli_div_asymptotic :
    Filter.Tendsto
      (fun m : ℕ ↦
        |(_root_.bernoulli (2 * m) : ℝ)| / (2 * ((2 * m)! : ℝ) / (2 * Real.pi) ^ (2 * m)))
      Filter.atTop (𝓝 1) := by
  refine tendsto_tsum_even_zeta_atTop.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hpref : (2 * ((2 * m)! : ℝ) / (2 * Real.pi) ^ (2 * m)) ≠ 0 := by positivity
  rw [abs_bernoulli_two_mul_eq_tsum_zeta hm, mul_div_cancel_left₀ _ hpref]

private lemma tendsto_abs_bernoulli_two_mul_atTop :
    Filter.Tendsto (fun m : ℕ ↦ |(_root_.bernoulli (2 * m) : ℝ)|) Filter.atTop Filter.atTop := by
  have h2m : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have h0 : Filter.Tendsto (fun m : ℕ ↦ (2 * Real.pi) ^ (2 * m) / ((2 * m)! : ℝ))
      Filter.atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (2 * Real.pi)).tendsto_atTop_zero.comp h2m
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  set M : ℝ := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  filter_upwards [(tendsto_order.mp h0).2 (1 / M) (by positivity),
    Filter.eventually_ge_atTop 1] with m hlt hm1
  have hinv : M < ((2 * m)! : ℝ) / (2 * Real.pi) ^ (2 * m) := by
    have hmul : M * ((2 * Real.pi) ^ (2 * m) / ((2 * m)! : ℝ)) < 1 := by
      have h1 := (mul_lt_mul_iff_of_pos_left hM).mpr hlt
      rwa [one_div, mul_inv_cancel₀ hM.ne'] at h1
    have hpow_pos : 0 < (2 * Real.pi) ^ (2 * m) := by positivity
    have hfac_pos : 0 < ((2 * m)! : ℝ) := by positivity
    rw [lt_div_iff₀ hpow_pos]
    rw [mul_div_assoc', div_lt_one hfac_pos] at hmul
    exact hmul
  have hb := Bernoulli.two_mul_factorial_div_two_pi_pow_lt_abs_bernoulli hm1
  have hBM : B ≤ M := le_max_left B 1
  have h2 : M < 2 * (((2 * m)! : ℝ) / (2 * Real.pi) ^ (2 * m)) := by linarith
  have h3 : 2 * (((2 * m)! : ℝ) / (2 * Real.pi) ^ (2 * m)) =
      2 * ((2 * m)! : ℝ) / (2 * Real.pi) ^ (2 * m) := by ring
  linarith

/-- For every fixed column $n \ge 2$, the unsigned Bernoulli partition $b_m(n)$ grows without
bound as $m \to \infty$. -/
theorem tendsto_bernoulliPartition_atTop {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto (fun m : ℕ ↦ (bernoulliPartition m n : ℝ)) Filter.atTop Filter.atTop := by
  have ha : 0 < partitionAsymptoticRatio n := partitionAsymptoticRatio_pos hn
  have hrat := (tendsto_order.mp (tendsto_bernoulliPartition_div_abs_bernoulli hn)).1
    (partitionAsymptoticRatio n / 2) (by linarith)
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  set M : ℝ := max B 0 / (partitionAsymptoticRatio n / 2)
  filter_upwards [hrat, Filter.eventually_ge_atTop 1,
    Filter.tendsto_atTop.mp tendsto_abs_bernoulli_two_mul_atTop M] with m hgt hm1 hB
  have habs_pos : 0 < |(_root_.bernoulli (2 * m) : ℝ)| := by
    exact_mod_cast abs_bernoulli_even_pos hm1
  have hmul : (partitionAsymptoticRatio n / 2) * |(_root_.bernoulli (2 * m) : ℝ)| <
      (bernoulliPartition m n : ℝ) := (lt_div_iff₀ habs_pos).mp hgt
  have hMB : max B 0 ≤ (partitionAsymptoticRatio n / 2) * |(_root_.bernoulli (2 * m) : ℝ)| := by
    have := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ partitionAsymptoticRatio n / 2)
    have hcancel : (partitionAsymptoticRatio n / 2) * M = max B 0 := by
      dsimp [M]; field_simp [ha.ne']
    linarith
  exact (le_max_left B 0).trans (hMB.trans hmul.le)

/-- Spherical Bessel asymptotic approximant for $b_m(n)$:
$$\frac{(2m)!\,n!}{(2n + 1)!} (2\pi)^{n - 2m} \sqrt{2}\,\pi\,J_{n - 1/2}(\pi).$$ -/
noncomputable def bernoulliPartitionApproximant (m n : ℕ) : ℝ :=
  (((2 * m)! : ℝ) * (n ! : ℝ) / (((2 * n + 1)! : ℕ) : ℝ)) *
    (2 * Real.pi) ^ ((n : ℤ) - 2 * (m : ℤ)) *
    Real.sqrt 2 * Real.pi * Real.besselJ ((n : ℝ) - 1 / 2) Real.pi

/-- Definitional expansion of `bernoulliPartitionApproximant`. -/
theorem bernoulliPartitionApproximant_def (m n : ℕ) :
    bernoulliPartitionApproximant m n =
      (((2 * m)! : ℝ) * (n ! : ℝ) / (((2 * n + 1)! : ℕ) : ℝ)) *
        (2 * Real.pi) ^ ((n : ℤ) - 2 * (m : ℤ)) *
        Real.sqrt 2 * Real.pi * Real.besselJ ((n : ℝ) - 1 / 2) Real.pi := by rfl

/-- Factorization of `bernoulliPartitionApproximant` into the leading Bernoulli factor
$\frac{2(2m)!}{(2\pi)^{2m}}$ times the asymptotic column ratio $a(n)$ for all $n \ge 1$. -/
theorem bernoulliPartitionApproximant_eq_mul_asymptoticRatio {m n : ℕ} (hn : 1 ≤ n) :
    bernoulliPartitionApproximant m n =
      (2 * ((2 * m)! : ℝ) / (2 * Real.pi) ^ (2 * m)) * partitionAsymptoticRatio n := by
  rw [bernoulliPartitionApproximant_def, partitionAsymptoticRatio_eq_besselJ hn]
  have h2pi_ne : (2 * Real.pi) ≠ 0 := by positivity
  have hzpow : (2 * Real.pi) ^ ((n : ℤ) - 2 * (m : ℤ)) =
      (2 * Real.pi) ^ n / (2 * Real.pi) ^ (2 * m) := by
    rw [zpow_sub₀ h2pi_ne, zpow_natCast,
      show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hsq_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hpow_ne : (2 * Real.pi) ^ (2 * m) ≠ 0 := by positivity
  have hfac_ne : (((2 * n + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hzpow, show ((n : ℝ) - 1 / 2) = (2 * (n : ℝ) - 1) / 2 by ring]
  field_simp [hsq_ne, hpow_ne, hfac_ne]
  rw [Real.sq_sqrt (by norm_num)]

/-- Strict positivity of `bernoulliPartitionApproximant m n` for all $n \ge 2$. -/
theorem bernoulliPartitionApproximant_pos {m n : ℕ} (hn : 2 ≤ n) :
    0 < bernoulliPartitionApproximant m n := by
  rw [bernoulliPartitionApproximant_eq_mul_asymptoticRatio (by omega)]
  have ha := partitionAsymptoticRatio_pos hn
  positivity

/-- Asymptotic equivalence $b_m(n) \sim \mathrm{bernoulliPartitionApproximant}(m, n)$ as
$m \to \infty$ for every fixed column $n \ge 2$. -/
theorem tendsto_bernoulliPartition_div_approximant {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto
      (fun m : ℕ ↦ (bernoulliPartition m n : ℝ) / bernoulliPartitionApproximant m n)
      Filter.atTop (𝓝 1) := by
  have ha_ne : partitionAsymptoticRatio n ≠ 0 := (partitionAsymptoticRatio_pos hn).ne'
  have hev :
      (fun m : ℕ ↦ (bernoulliPartition m n : ℝ) / bernoulliPartitionApproximant m n) =ᶠ[
        Filter.atTop]
      fun m : ℕ ↦
        ((bernoulliPartition m n : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|) *
          (|(_root_.bernoulli (2 * m) : ℝ)| /
            (2 * ((2 * m)! : ℝ) / (2 * Real.pi) ^ (2 * m))) /
          partitionAsymptoticRatio n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
    have habs_ne : |(_root_.bernoulli (2 * m) : ℝ)| ≠ 0 :=
      (by exact_mod_cast abs_bernoulli_even_pos hm1 : (0 : ℝ) < _).ne'
    have hpref_ne : (2 * ((2 * m)! : ℝ) / (2 * Real.pi) ^ (2 * m)) ≠ 0 := by positivity
    rw [bernoulliPartitionApproximant_eq_mul_asymptoticRatio (by omega : 1 ≤ n)]
    field_simp [habs_ne, hpref_ne, ha_ne]
  refine Filter.Tendsto.congr' hev.symm ?_
  have hlim := ((tendsto_bernoulliPartition_div_abs_bernoulli hn).mul
    tendsto_abs_bernoulli_div_asymptotic).div_const (partitionAsymptoticRatio n)
  rw [mul_one, div_self ha_ne] at hlim
  exact hlim

private noncomputable def evenZetaSum (r : ℕ) : ℝ :=
  ∑' l : ℕ, 1 / (l : ℝ) ^ (2 * r)

private noncomputable def evenZetaPartial (N r : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 N, 1 / (l : ℝ) ^ (2 * r)

private lemma evenZetaSum_pos {r : ℕ} (hr : 1 ≤ r) : 0 < evenZetaSum r :=
  zero_lt_one.trans (Bernoulli.one_lt_tsum_one_div_nat_pow_even hr)

private lemma tendsto_evenZetaPartial {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun N : ℕ ↦ evenZetaPartial N r) Filter.atTop (𝓝 (evenZetaSum r)) := by
  have hs : Summable (fun l : ℕ ↦ 1 / (l : ℝ) ^ (2 * r)) :=
    Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * r)
  have hnat : Filter.Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1), 1 / (i : ℝ) ^ (2 * r))
      Filter.atTop (𝓝 (evenZetaSum r)) :=
    hs.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩)
  refine hnat.congr fun N ↦ ?_
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega : 2 * r ≠ 0),
    div_zero, zero_add]
  rfl

private lemma two_mul_sum_mul_sub (N : ℕ) (f g h k : ℕ → ℝ) :
    2 * ((∑ a ∈ Finset.Icc 1 N, f a) * (∑ b ∈ Finset.Icc 1 N, g b) -
        (∑ a ∈ Finset.Icc 1 N, h a) * (∑ b ∈ Finset.Icc 1 N, k b)) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        (f a * g b + f b * g a - (h a * k b + h b * k a)) := by
  have hp (u v : ℕ → ℝ) :
      (∑ a ∈ Finset.Icc 1 N, u a) * (∑ b ∈ Finset.Icc 1 N, v b) =
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, u a * v b := Finset.sum_mul_sum _ _ _ _
  have hp_sym (u v : ℕ → ℝ) :
      (∑ a ∈ Finset.Icc 1 N, u a) * (∑ b ∈ Finset.Icc 1 N, v b) =
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, u b * v a := by
    rw [hp, Finset.sum_comm]
  have h1 := hp f g; have h2 := hp_sym f g; have h3 := hp h k; have h4 := hp_sym h k
  have hlin :
      2 * ((∑ a ∈ Finset.Icc 1 N, f a) * (∑ b ∈ Finset.Icc 1 N, g b) -
          (∑ a ∈ Finset.Icc 1 N, h a) * (∑ b ∈ Finset.Icc 1 N, k b)) =
        (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, f a * g b) +
          (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, f b * g a) -
        ((∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, h a * k b) +
          (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, h b * k a)) := by
    rw [← h1, ← h2, ← h3, ← h4]; ring
  rw [hlin, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

private lemma two_mul_evenZetaPartial_det0 (N : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    2 * (evenZetaPartial N (m - 1) * evenZetaPartial N (m + 1) - evenZetaPartial N m ^ 2) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        (1 / ((a : ℝ) ^ (2 * m) * (b : ℝ) ^ (2 * m))) *
          (((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by
  dsimp [evenZetaPartial]
  rw [sq, two_mul_sum_mul_sub]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have ha_ne : (a : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; positivity
  have hb_ne : (b : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hb).1; positivity
  rw [show 2 * (m - 1) = 2 * m - 2 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
  have hpa : (a : ℝ) ^ (2 * m) = (a : ℝ) ^ (2 * m - 2) * (a : ℝ) ^ 2 := by
    rw [← pow_add, show 2 * m - 2 + 2 = 2 * m by omega]
  have hpb : (b : ℝ) ^ (2 * m) = (b : ℝ) ^ (2 * m - 2) * (b : ℝ) ^ 2 := by
    rw [← pow_add, show 2 * m - 2 + 2 = 2 * m by omega]
  rw [pow_add (a : ℝ) (2 * m) 2, pow_add (b : ℝ) (2 * m) 2, hpa, hpb]
  field_simp [ha_ne, hb_ne]
  ring

private lemma two_mul_evenZetaPartial_det1 (N : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    2 * (evenZetaPartial N (m - 2) * evenZetaPartial N (m + 1) -
        evenZetaPartial N (m - 1) * evenZetaPartial N m) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        (1 / ((a : ℝ) ^ (2 * m) * (b : ℝ) ^ (2 * m))) *
          (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 2 /
            ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by
  dsimp [evenZetaPartial]
  rw [two_mul_sum_mul_sub]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have ha_ne : (a : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; positivity
  have hb_ne : (b : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hb).1; positivity
  rw [show 2 * (m - 2) = 2 * m - 4 by omega, show 2 * (m - 1) = 2 * m - 2 by omega,
    show 2 * (m + 1) = 2 * m + 2 by omega]
  have hpa2 : (a : ℝ) ^ (2 * m - 2) = (a : ℝ) ^ (2 * m - 4) * (a : ℝ) ^ 2 := by
    rw [← pow_add, show 2 * m - 4 + 2 = 2 * m - 2 by omega]
  have hpb2 : (b : ℝ) ^ (2 * m - 2) = (b : ℝ) ^ (2 * m - 4) * (b : ℝ) ^ 2 := by
    rw [← pow_add, show 2 * m - 4 + 2 = 2 * m - 2 by omega]
  have hpa4 : (a : ℝ) ^ (2 * m) = (a : ℝ) ^ (2 * m - 4) * (a : ℝ) ^ 4 := by
    rw [← pow_add, show 2 * m - 4 + 4 = 2 * m by omega]
  have hpb4 : (b : ℝ) ^ (2 * m) = (b : ℝ) ^ (2 * m - 4) * (b : ℝ) ^ 4 := by
    rw [← pow_add, show 2 * m - 4 + 4 = 2 * m by omega]
  rw [pow_add (a : ℝ) (2 * m) 2, pow_add (b : ℝ) (2 * m) 2, hpa4, hpb4, hpa2, hpb2]
  field_simp [ha_ne, hb_ne]
  ring

private lemma evenZetaSum_sq_lt {m : ℕ} (hm : 2 ≤ m) :
    evenZetaSum m ^ 2 < evenZetaSum (m - 1) * evenZetaSum (m + 1) := by
  have hm1 : 1 ≤ m - 1 := by omega
  have hm0 : 1 ≤ m := by omega
  have hmp : 1 ≤ m + 1 := by omega
  have hlim : Filter.Tendsto (fun N : ℕ ↦
      2 * (evenZetaPartial N (m - 1) * evenZetaPartial N (m + 1) - evenZetaPartial N m ^ 2))
      Filter.atTop (𝓝 (2 * (evenZetaSum (m - 1) * evenZetaSum (m + 1) - evenZetaSum m ^ 2))) :=
    tendsto_const_nhds.mul
      (((tendsto_evenZetaPartial hm1).mul (tendsto_evenZetaPartial hmp)).sub
        ((tendsto_evenZetaPartial hm0).pow 2))
  have hge : (9 : ℝ) / (4 * (4 : ℝ) ^ m) ≤
      2 * (evenZetaSum (m - 1) * evenZetaSum (m + 1) - evenZetaSum m ^ 2) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    rw [two_mul_evenZetaPartial_det0 N hm]
    let f : ℕ → ℕ → ℝ := fun a b ↦
      (1 / ((a : ℝ) ^ (2 * m) * (b : ℝ) ^ (2 * m))) *
        (((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2))
    have hf_nn : ∀ a b : ℕ, 0 ≤ f a b := fun a b ↦ by dsimp [f]; positivity
    have h1 : f 1 2 ≤ ∑ b ∈ Finset.Icc 1 N, f 1 b :=
      Finset.single_le_sum (fun b _ ↦ hf_nn 1 b) (Finset.mem_Icc.mpr ⟨by omega, hN⟩)
    have h2 : (∑ b ∈ Finset.Icc 1 N, f 1 b) ≤ ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, f a b :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hf_nn a b)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hf12 : f 1 2 = (9 : ℝ) / (4 * (4 : ℝ) ^ m) := by
      dsimp [f]; rw [Nat.cast_one, one_pow, one_mul, pow_mul (2 : ℝ) 2 m]; norm_num; ring
    linarith
  have hpos : (0 : ℝ) < (9 : ℝ) / (4 * (4 : ℝ) ^ m) := by positivity
  linarith

private lemma five_mul_evenZetaSum_det0_le_det1 {m : ℕ} (hm : 3 ≤ m) :
    5 * (evenZetaSum (m - 1) * evenZetaSum (m + 1) - evenZetaSum m ^ 2) ≤
      evenZetaSum (m - 2) * evenZetaSum (m + 1) - evenZetaSum (m - 1) * evenZetaSum m := by
  have hm2 : 1 ≤ m - 2 := by omega
  have hm1 : 1 ≤ m - 1 := by omega
  have hm0 : 1 ≤ m := by omega
  have hmp : 1 ≤ m + 1 := by omega
  have h2le : 5 * (2 * (evenZetaSum (m - 1) * evenZetaSum (m + 1) - evenZetaSum m ^ 2)) ≤
      2 * (evenZetaSum (m - 2) * evenZetaSum (m + 1) - evenZetaSum (m - 1) * evenZetaSum m) := by
    refine le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (((tendsto_evenZetaPartial hm1).mul (tendsto_evenZetaPartial hmp)).sub
          ((tendsto_evenZetaPartial hm0).pow 2))))
      (tendsto_const_nhds.mul
        (((tendsto_evenZetaPartial hm2).mul (tendsto_evenZetaPartial hmp)).sub
          ((tendsto_evenZetaPartial hm1).mul (tendsto_evenZetaPartial hm0))))
      (Filter.Eventually.of_forall fun N ↦ ?_)
    dsimp only; rw [two_mul_evenZetaPartial_det0 N (by omega : 2 ≤ m),
      two_mul_evenZetaPartial_det1 N hm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b hb ↦ ?_
    rcases eq_or_ne a b with rfl | hab
    · simp
    · have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have h5 : (5 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
        have h5_nat : 5 ≤ a ^ 2 + b ^ 2 := by
          rcases (by omega : 2 ≤ a ∨ 2 ≤ b) with ha2 | hb2 <;> nlinarith
        exact_mod_cast h5_nat
      have hw : 0 ≤ (1 / ((a : ℝ) ^ (2 * m) * (b : ℝ) ^ (2 * m))) *
          (((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by positivity
      calc 5 * ((1 / ((a : ℝ) ^ (2 * m) * (b : ℝ) ^ (2 * m))) *
              (((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)))
          ≤ ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * ((1 / ((a : ℝ) ^ (2 * m) * (b : ℝ) ^ (2 * m))) *
              (((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_right h5 hw
        _ = (1 / ((a : ℝ) ^ (2 * m) * (b : ℝ) ^ (2 * m))) *
              (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 2 /
                ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by ring
  linarith

private lemma strictAntiOn_nat_of_succ_lt {f : ℕ → ℝ} {k₀ : ℕ}
    (hstep : ∀ m, k₀ ≤ m → f (m + 1) < f m) :
    StrictAntiOn f {m | k₀ ≤ m} := by
  intro a ha b hb hab
  have ha0 : k₀ ≤ a := ha
  obtain ⟨d, hd⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  clear hb hab; subst hd
  induction d with
  | zero => exact hstep a ha0
  | succ r ih =>
    rw [show a + (r + 1 + 1) = (a + (r + 1)) + 1 by omega]
    exact (hstep (a + (r + 1)) (by omega)).trans ih

private lemma strictMonoOn_nat_of_lt_succ {f : ℕ → ℝ} {k₀ : ℕ}
    (hstep : ∀ m, k₀ ≤ m → f m < f (m + 1)) :
    StrictMonoOn f {m | k₀ ≤ m} := by
  intro a ha b hb hab
  have ha0 : k₀ ≤ a := ha
  obtain ⟨d, hd⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  clear hb hab; subst hd
  induction d with
  | zero => exact hstep a ha0
  | succ r ih =>
    rw [show a + (r + 1 + 1) = (a + (r + 1)) + 1 by omega]
    exact ih.trans (hstep (a + (r + 1)) (by omega))

/-- Exact three-term recurrence for the normalized partition ratios
$r_m(n) = \frac{b_m(n)}{|B_{2m}|}$ across all $m \ge 3$ and $n \ge 3$:
$$(2n + 1) \frac{b_m(n)}{|B_{2m}|} =
(2n - 3) \frac{b_m(n - 1)}{|B_{2m}|} -
\frac{15}{2n - 1} \frac{b_m(2)}{|B_{2m}|} \frac{b_{m - 1}(n - 2)}{|B_{2(m - 1)}|}.$$ -/
theorem bernoulliPartition_div_abs_bernoulli_recurrence {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (2 * (n : ℝ) + 1) * ((bernoulliPartition m n : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|) =
      (2 * (n : ℝ) - 3) *
          ((bernoulliPartition m (n - 1) : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|) -
        (15 / (2 * (n : ℝ) - 1)) *
          ((bernoulliPartition m 2 : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|) *
          ((bernoulliPartition (m - 1) (n - 2) : ℝ) /
            |(_root_.bernoulli (2 * (m - 1)) : ℝ)|) := by
  have hcol2 : bernoulliPartition m 2 =
      ((m : ℚ) * (2 * (m : ℚ) - 1) / 30) * |_root_.bernoulli (2 * (m - 1))| := by
    rw [signedPartition_eq_bernoulliPartition m 2, partitionMatrixInvEntry_def m 2,
      ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
    simp only [Nat.reduceDiv, Finset.range_one, Finset.sum_singleton, Nat.mul_zero, Nat.sub_zero,
      Nat.reduceSub, Nat.descFactorial_self, Nat.cast_one, Nat.factorial_zero]
    have h2m2 : 2 * m - 2 = 2 * (m - 1) := by omega
    rw [h2m2]
    have hbr := bernoulli_two_mul_eq_neg_one_pow_mul_abs (by omega : 1 ≤ m - 1)
    have hbr_r : (_root_.bernoulli (2 * (m - 1)) : ℝ) =
        ((-1 : ℚ) ^ (m - 1 + 1) * |_root_.bernoulli (2 * (m - 1))| : ℚ) := by
      push_cast; exact hbr
    have hbr_q : _root_.bernoulli (2 * (m - 1)) =
        (-1 : ℚ) ^ (m - 1 + 1) * |_root_.bernoulli (2 * (m - 1))| := Rat.cast_injective hbr_r
    have hfac_m : (((2 * m)! : ℕ) : ℚ) =
        2 * (m : ℚ) * (2 * (m : ℚ) - 1) * (((2 * (m - 1))! : ℕ) : ℚ) := by
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ (2 * r), show r + 1 - 1 = r by omega]
      push_cast; ring
    have hfac_ne : (((2 * (m - 1))! : ℕ) : ℚ) ≠ 0 := by positivity
    have hmul_sgn : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m - 1 + 1) = -1 := by
      rw [← pow_add, show m + 1 + (m - 1 + 1) = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hbr_q, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_abs, hfac_m]
    calc (-1 : ℚ) ^ (m + 1) *
          (-(0! : ℚ) / (4 * (4 * (2 : ℚ) ^ 2 - 1) * (1! : ℚ)) *
            (1 / 1 * (2 * (m : ℚ) * (2 * (m : ℚ) - 1) * (((2 * (m - 1))! : ℕ) : ℚ)) /
              (((2 * (m - 1))! : ℕ) : ℚ) *
              ((-1 : ℚ) ^ (m - 1 + 1) * |_root_.bernoulli (2 * (m - 1))|)))
        = ((-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m - 1 + 1)) *
            (-(m : ℚ) * (2 * (m : ℚ) - 1) / 30 * |_root_.bernoulli (2 * (m - 1))|) := by
          field_simp [hfac_ne]; ring
      _ = ((m : ℚ) * (2 * (m : ℚ) - 1) / 30) * |_root_.bernoulli (2 * (m - 1))| := by
          rw [hmul_sgn]; ring
  have hrec := partitionMatrixInvEntry_recurrence (by omega : 2 ≤ m) hn
  have hmul := congr_arg ((-1 : ℚ) ^ (m + 1) * ·) hrec
  change (-1 : ℚ) ^ (m + 1) * ((2 * (n : ℚ) + 1) * partitionMatrixInvEntry m n) =
    (-1 : ℚ) ^ (m + 1) * ((2 * (n : ℚ) - 3) * partitionMatrixInvEntry m (n - 1) +
      ((m : ℚ) * (2 * (m : ℚ) - 1) / (2 * (2 * (n : ℚ) - 1))) *
        partitionMatrixInvEntry (m - 1) (n - 2)) at hmul
  have hsgn_m : (-1 : ℚ) ^ (m + 1) = -((-1 : ℚ) ^ ((m - 1) + 1)) := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ (-1 : ℚ) (r + 1)]; ring
  have hrec_b : (2 * (n : ℚ) + 1) * bernoulliPartition m n =
      (2 * (n : ℚ) - 3) * bernoulliPartition m (n - 1) -
        ((m : ℚ) * (2 * (m : ℚ) - 1) / (2 * (2 * (n : ℚ) - 1))) *
          bernoulliPartition (m - 1) (n - 2) := by
    rw [signedPartition_eq_bernoulliPartition m n,
      signedPartition_eq_bernoulliPartition m (n - 1),
      signedPartition_eq_bernoulliPartition (m - 1) (n - 2)]
    linear_combination hmul + ((m : ℚ) * (2 * (m : ℚ) - 1) / (2 * (2 * (n : ℚ) - 1))) *
      partitionMatrixInvEntry (m - 1) (n - 2) * hsgn_m
  have hrec_r := congr_arg (Rat.cast (K := ℝ)) hrec_b; push_cast at hrec_r
  have hcol2_r := congr_arg (Rat.cast (K := ℝ)) hcol2; push_cast at hcol2_r
  have habs_m : |(_root_.bernoulli (2 * m) : ℝ)| ≠ 0 :=
    (by exact_mod_cast abs_bernoulli_even_pos (by omega : 1 ≤ m) : (0 : ℝ) < _).ne'
  have habs_m1 : |(_root_.bernoulli (2 * (m - 1)) : ℝ)| ≠ 0 :=
    (by exact_mod_cast abs_bernoulli_even_pos (by omega : 1 ≤ m - 1) : (0 : ℝ) < _).ne'
  have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n1_ne : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  rw [hcol2_r]
  calc (2 * (n : ℝ) + 1) * ((bernoulliPartition m n : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|)
      = ((2 * (n : ℝ) + 1) * (bernoulliPartition m n : ℝ)) /
          |(_root_.bernoulli (2 * m) : ℝ)| := by ring
    _ = ((2 * (n : ℝ) - 3) * (bernoulliPartition m (n - 1) : ℝ) -
          ((m : ℝ) * (2 * (m : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1))) *
            (bernoulliPartition (m - 1) (n - 2) : ℝ)) / |(_root_.bernoulli (2 * m) : ℝ)| := by
          rw [hrec_r]
    _ = (2 * (n : ℝ) - 3) * ((bernoulliPartition m (n - 1) : ℝ) /
            |(_root_.bernoulli (2 * m) : ℝ)|) -
          15 / (2 * (n : ℝ) - 1) *
            ((m : ℝ) * (2 * (m : ℝ) - 1) / 30 * |(_root_.bernoulli (2 * (m - 1)) : ℝ)| /
              |(_root_.bernoulli (2 * m) : ℝ)|) *
            ((bernoulliPartition (m - 1) (n - 2) : ℝ) /
              |(_root_.bernoulli (2 * (m - 1)) : ℝ)|) := by
          field_simp [habs_m, habs_m1, h2n1_ne]; ring

/-- For column $n = 2$, the normalized ratio $m \mapsto b_m(2) / |B_{2m}|$ strictly decreases
toward $a(2) = \pi^2 / 15$ across all $m \ge 2$. -/
theorem bernoulliPartition_div_abs_bernoulli_strictAntiOn_two :
    StrictAntiOn (fun m : ℕ ↦ (bernoulliPartition m 2 : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|)
      {m | 2 ≤ m} := by
  refine strictAntiOn_nat_of_succ_lt fun m hm ↦ ?_
  have hr_eq : ∀ k : ℕ, 2 ≤ k →
      (bernoulliPartition k 2 : ℝ) / |(_root_.bernoulli (2 * k) : ℝ)| =
        (Real.pi ^ 2 / 15) * (evenZetaSum (k - 1) / evenZetaSum k) := by
    intro k hk
    rw [bernoulliPartition_div_abs_bernoulli_eq_sum_tsum (by omega : 2 ≤ 2) hk]
    simp only [Nat.reduceDiv, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.mul_zero,
      zero_add, Nat.factorial_one, Nat.cast_one, div_one, Nat.descFactorial_zero, one_mul,
      Nat.sub_zero]
    dsimp [evenZetaSum]; norm_num; ring
  rw [hr_eq (m + 1) (by omega), hr_eq m hm, show m + 1 - 1 = m by omega]
  have hz_m : 0 < evenZetaSum m := evenZetaSum_pos (by omega)
  have hz_m1 : 0 < evenZetaSum (m + 1) := evenZetaSum_pos (by omega)
  have hsq := evenZetaSum_sq_lt hm
  have hdiv : evenZetaSum m / evenZetaSum (m + 1) < evenZetaSum (m - 1) / evenZetaSum m := by
    rw [div_lt_div_iff₀ hz_m1 hz_m]; nlinarith
  exact mul_lt_mul_of_pos_left hdiv (by positivity)

/-- For column $n = 3$, the normalized ratio $m \mapsto b_m(3) / |B_{2m}|$ strictly decreases
toward $a(3) = \pi^2 / 35$ across all $m \ge 3$. -/
theorem bernoulliPartition_div_abs_bernoulli_strictAntiOn_three :
    StrictAntiOn (fun m : ℕ ↦ (bernoulliPartition m 3 : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|)
      {m | 3 ≤ m} := by
  intro a ha b hb hab
  have ha3 : 3 ≤ a := ha
  have hb3 : 3 ≤ b := hb
  have hc_a := congr_arg (Rat.cast (K := ℝ)) (bernoulliPartition_col_three_eq ha3)
  have hc_b := congr_arg (Rat.cast (K := ℝ)) (bernoulliPartition_col_three_eq hb3)
  push_cast at hc_a hc_b; dsimp only
  rw [hc_a, hc_b, mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_left
    (bernoulliPartition_div_abs_bernoulli_strictAntiOn_two (by omega : 2 ≤ a) (by omega : 2 ≤ b)
      hab)
    (by norm_num)

/-- For column $n = 4$, the normalized ratio $m \mapsto b_m(4) / |B_{2m}|$ strictly increases
toward $a(4)$ across all $m \ge 4$. -/
theorem bernoulliPartition_div_abs_bernoulli_strictMonoOn_four :
    StrictMonoOn (fun m : ℕ ↦ (bernoulliPartition m 4 : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|)
      {m | 4 ≤ m} := by
  refine strictMonoOn_nat_of_lt_succ fun m hm ↦ ?_
  have hr_eq : ∀ k : ℕ, 4 ≤ k →
      (bernoulliPartition k 4 : ℝ) / |(_root_.bernoulli (2 * k) : ℝ)| =
        (Real.pi ^ 2 / 63) *
          ((evenZetaSum (k - 1) - (Real.pi ^ 2 / 15) * evenZetaSum (k - 2)) / evenZetaSum k) := by
    intro k hk
    rw [bernoulliPartition_div_abs_bernoulli_eq_sum_tsum (by omega : 2 ≤ 4) hk]
    have hd1 : (4 - 2).descFactorial 2 = 2 := by decide
    have hd2 : (2 * 4 - 3).descFactorial 2 = 20 := by decide
    simp only [show (4 : ℕ) / 2 = 2 by decide, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, Nat.mul_zero, Nat.mul_one, Nat.descFactorial_zero, hd1, hd2]
    rw [show k - 0 - 1 = k - 1 by omega, show k - 1 - 1 = k - 2 by omega]
    dsimp [evenZetaSum]; norm_num; ring
  rw [hr_eq m hm, hr_eq (m + 1) (by omega), show m + 1 - 1 = m by omega,
    show m + 1 - 2 = m - 1 by omega]
  have hz_m : 0 < evenZetaSum m := evenZetaSum_pos (by omega)
  have hz_m1 : 0 < evenZetaSum (m + 1) := evenZetaSum_pos (by omega)
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [div_lt_div_iff₀ hz_m hz_m1]
  have hdet0 := evenZetaSum_sq_lt (by omega : 2 ≤ m)
  have hdet1 := five_mul_evenZetaSum_det0_le_det1 (by omega : 3 ≤ m)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hkey : 0 < (Real.pi ^ 2 / 15) *
      (evenZetaSum (m - 2) * evenZetaSum (m + 1) - evenZetaSum (m - 1) * evenZetaSum m) -
      (evenZetaSum (m - 1) * evenZetaSum (m + 1) - evenZetaSum m ^ 2) := by
    have h1 : (Real.pi ^ 2 / 15) * (5 * (evenZetaSum (m - 1) * evenZetaSum (m + 1) -
        evenZetaSum m ^ 2)) ≤ (Real.pi ^ 2 / 15) *
        (evenZetaSum (m - 2) * evenZetaSum (m + 1) - evenZetaSum (m - 1) * evenZetaSum m) :=
      mul_le_mul_of_nonneg_left hdet1 (by positivity)
    have h2 : evenZetaSum (m - 1) * evenZetaSum (m + 1) - evenZetaSum m ^ 2 <
        (Real.pi ^ 2 / 3) * (evenZetaSum (m - 1) * evenZetaSum (m + 1) - evenZetaSum m ^ 2) := by
      have hd_pos : 0 < evenZetaSum (m - 1) * evenZetaSum (m + 1) - evenZetaSum m ^ 2 := by
        linarith
      nlinarith
    linarith
  linarith

/-- For column $n = 5$, the normalized ratio $m \mapsto b_m(5) / |B_{2m}|$ strictly increases
toward $a(5)$ across all $m \ge 5$. -/
theorem bernoulliPartition_div_abs_bernoulli_strictMonoOn_five :
    StrictMonoOn (fun m : ℕ ↦ (bernoulliPartition m 5 : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|)
      {m | 5 ≤ m} := by
  refine strictMonoOn_nat_of_lt_succ fun m hm ↦ ?_
  have hr5 : ∀ k : ℕ, 4 ≤ k →
      11 * ((bernoulliPartition k 5 : ℝ) / |(_root_.bernoulli (2 * k) : ℝ)|) =
        7 * ((bernoulliPartition k 4 : ℝ) / |(_root_.bernoulli (2 * k) : ℝ)|) -
          (5 / 7 : ℝ) * ((bernoulliPartition k 2 : ℝ) / |(_root_.bernoulli (2 * k) : ℝ)|) *
            ((bernoulliPartition (k - 1) 2 : ℝ) /
              |(_root_.bernoulli (2 * (k - 1)) : ℝ)|) := by
    intro k hk
    have hrec := bernoulliPartition_div_abs_bernoulli_recurrence (m := k) (n := 5)
      (by omega) (by omega)
    rw [show (5 : ℕ) - 1 = 4 by omega, show (5 : ℕ) - 2 = 3 by omega] at hrec
    have hc3 := congr_arg (Rat.cast (K := ℝ))
      (bernoulliPartition_col_three_eq (m := k - 1) (by omega : 3 ≤ k - 1))
    push_cast at hc3; rw [hc3] at hrec; norm_num at hrec ⊢; linear_combination hrec
  have h11 : 11 * ((bernoulliPartition m 5 : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)|) <
      11 * ((bernoulliPartition (m + 1) 5 : ℝ) / |(_root_.bernoulli (2 * (m + 1)) : ℝ)|) := by
    rw [hr5 m (by omega), hr5 (m + 1) (by omega), Nat.add_sub_cancel]
    have h4_lt :
        (bernoulliPartition m 4 : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)| <
          (bernoulliPartition (m + 1) 4 : ℝ) / |(_root_.bernoulli (2 * (m + 1)) : ℝ)| :=
      bernoulliPartition_div_abs_bernoulli_strictMonoOn_four (by omega : 4 ≤ m)
        (by omega : 4 ≤ m + 1) (by omega)
    have h2_a :
        (bernoulliPartition (m + 1) 2 : ℝ) / |(_root_.bernoulli (2 * (m + 1)) : ℝ)| <
          (bernoulliPartition m 2 : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)| :=
      bernoulliPartition_div_abs_bernoulli_strictAntiOn_two (by omega : 2 ≤ m)
        (by omega : 2 ≤ m + 1) (by omega)
    have h2_b :
        (bernoulliPartition m 2 : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)| <
          (bernoulliPartition (m - 1) 2 : ℝ) / |(_root_.bernoulli (2 * (m - 1)) : ℝ)| :=
      bernoulliPartition_div_abs_bernoulli_strictAntiOn_two (by omega : 2 ≤ m - 1)
        (by omega : 2 ≤ m) (by omega)
    have hpos2 : ∀ k : ℕ, 2 ≤ k →
        0 < (bernoulliPartition k 2 : ℝ) / |(_root_.bernoulli (2 * k) : ℝ)| := fun k hk ↦
      div_pos (by exact_mod_cast bernoulliPartition_pos le_rfl hk)
        (by exact_mod_cast abs_bernoulli_even_pos (by omega : 1 ≤ k))
    have hprod_lt := mul_lt_mul'' h2_a h2_b (hpos2 (m + 1) (by omega)).le (hpos2 m (by omega)).le
    linarith
  linarith

/-! ### Finite and infinite partitions of unity, Bessel series, and normalization uniqueness -/

/-- Exact rational finite partition of unity $\sum_{n=2}^m \frac{b_m(n)}{|B_{2m}|} = 1$ for every
row $m \ge 2$. -/
theorem sum_bernoulliPartition_div_abs_bernoulli_eq_one_rat {m : ℕ} (hm : 2 ≤ m) :
    ∑ n ∈ Finset.Icc 2 m, bernoulliPartition m n / |_root_.bernoulli (2 * m)| = 1 := by
  rw [← Finset.sum_div, ← abs_bernoulli_eq_sum_bernoulliPartition hm]
  exact div_self (abs_bernoulli_even_pos (by omega : 1 ≤ m)).ne'

/-- Real-valued finite partition of unity $\sum_{n=2}^m \frac{b_m(n)}{|B_{2m}|} = 1$ for every
row $m \ge 2$. -/
theorem sum_bernoulliPartition_div_abs_bernoulli_eq_one {m : ℕ} (hm : 2 ≤ m) :
    ∑ n ∈ Finset.Icc 2 m,
        (bernoulliPartition m n : ℝ) / |(_root_.bernoulli (2 * m) : ℝ)| = 1 := by
  have h := congr_arg (Rat.cast (K := ℝ)) (sum_bernoulliPartition_div_abs_bernoulli_eq_one_rat hm)
  push_cast at h; exact h

private lemma partitionAsymptoticPoly_telescope_step (j : ℕ) :
    X * partitionAsymptoticPoly (j + 1) =
      C (4 * ((j + 2 : ℕ) : ℝ) ^ 2 - 1) * partitionAsymptoticPoly (j + 2) -
        C (4 * ((j + 3 : ℕ) : ℝ) ^ 2 - 1) * partitionAsymptoticPoly (j + 3) := by
  have hrec := partitionAsymptoticPoly_recurrence_poly (n := j + 3) (by omega : 3 ≤ j + 3)
  rw [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega] at hrec
  have hmul := congr_arg (C (2 * ((j + 3 : ℕ) : ℝ) - 1) * ·) hrec
  change C (2 * ((j + 3 : ℕ) : ℝ) - 1) *
      (C (2 * ((j + 3 : ℕ) : ℝ) + 1) * partitionAsymptoticPoly (j + 3)) =
    C (2 * ((j + 3 : ℕ) : ℝ) - 1) *
      (C (2 * ((j + 3 : ℕ) : ℝ) - 3) * partitionAsymptoticPoly (j + 2) -
        X * C (1 / (2 * ((j + 3 : ℕ) : ℝ) - 1)) * partitionAsymptoticPoly (j + 1)) at hmul
  have hj_r : (0 : ℝ) ≤ j := by positivity
  have hden_ne : (2 * ((j + 3 : ℕ) : ℝ) - 1) ≠ 0 := by push_cast; linarith
  have hc1 : C (2 * ((j + 3 : ℕ) : ℝ) - 1) *
      (C (2 * ((j + 3 : ℕ) : ℝ) + 1) * partitionAsymptoticPoly (j + 3)) =
      C (4 * ((j + 3 : ℕ) : ℝ) ^ 2 - 1) * partitionAsymptoticPoly (j + 3) := by
    rw [← mul_assoc, ← C_mul]; congr 1; congr 1; ring
  have hc2 : C (2 * ((j + 3 : ℕ) : ℝ) - 1) *
      (C (2 * ((j + 3 : ℕ) : ℝ) - 3) * partitionAsymptoticPoly (j + 2)) =
      C (4 * ((j + 2 : ℕ) : ℝ) ^ 2 - 1) * partitionAsymptoticPoly (j + 2) := by
    rw [← mul_assoc, ← C_mul]; congr 1; congr 1; push_cast; ring
  have hc3 : C (2 * ((j + 3 : ℕ) : ℝ) - 1) *
      ((X * C (1 / (2 * ((j + 3 : ℕ) : ℝ) - 1))) * partitionAsymptoticPoly (j + 1)) =
      X * partitionAsymptoticPoly (j + 1) := by
    rw [show C (2 * ((j + 3 : ℕ) : ℝ) - 1) *
        ((X * C (1 / (2 * ((j + 3 : ℕ) : ℝ) - 1))) * partitionAsymptoticPoly (j + 1)) =
      (C (2 * ((j + 3 : ℕ) : ℝ) - 1) * C (1 / (2 * ((j + 3 : ℕ) : ℝ) - 1))) *
        (X * partitionAsymptoticPoly (j + 1)) by ring,
      ← C_mul, one_div, mul_inv_cancel₀ hden_ne, C_1, one_mul]
  rw [mul_sub, hc1, hc2, hc3] at hmul; linear_combination hmul

/-- Exact polynomial telescoping identity for the partial sums of $p_n(X)$:
$$X \sum_{n=2}^N p_n(X) = X - (4(N + 2)^2 - 1) p_{N + 2}(X).$$ -/
theorem sum_Icc_partitionAsymptoticPoly_mul_X (N : ℕ) :
    X * (∑ n ∈ Finset.Icc 2 N, partitionAsymptoticPoly n) =
      X - C (4 * ((N + 2 : ℕ) : ℝ) ^ 2 - 1) * partitionAsymptoticPoly (N + 2) := by
  induction N with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero,
      show 0 + 2 = 2 by omega, partitionAsymptoticPoly_two, ← mul_assoc, ← C_mul,
      show (4 * ((2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 15 : ℝ) = 1 by norm_num, C_1, one_mul, sub_self]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero,
        show 0 + 1 + 2 = 3 by omega, partitionAsymptoticPoly_three, ← mul_assoc, ← C_mul,
        show (4 * ((3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 35 : ℝ) = 1 by norm_num, C_1, one_mul, sub_self]
    · have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, ih,
        partitionAsymptoticPoly_telescope_step m]
      ring

private lemma four_pow_mul_descFactorial_le {n k : ℕ} (hk : 2 * k ≤ n - 2) :
    4 ^ k * (n - 2).descFactorial (2 * k) ≤ (2 * n - 3).descFactorial (2 * k) := by
  induction k with
  | zero => simp
  | succ r ih =>
    have ihr := ih (by omega)
    have hd1 : (n - 2).descFactorial (2 * (r + 1)) =
        (n - 2).descFactorial (2 * r) * ((n - 2 - 2 * r) * (n - 3 - 2 * r)) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.descFactorial_succ,
        Nat.descFactorial_succ, show n - 2 - (2 * r + 1) = n - 3 - 2 * r by omega]; ring
    have hd2 : (2 * n - 3).descFactorial (2 * (r + 1)) =
        (2 * n - 3).descFactorial (2 * r) * ((2 * n - 3 - 2 * r) * (2 * n - 4 - 2 * r)) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.descFactorial_succ,
        Nat.descFactorial_succ, show 2 * n - 3 - (2 * r + 1) = 2 * n - 4 - 2 * r by omega]; ring
    have hstep : 4 * ((n - 2 - 2 * r) * (n - 3 - 2 * r)) ≤
        (2 * n - 3 - 2 * r) * (2 * n - 4 - 2 * r) := by
      have hf1 : 2 * (n - 2 - 2 * r) ≤ 2 * n - 4 - 2 * r := by omega
      have hf2 : 2 * (n - 3 - 2 * r) ≤ 2 * n - 3 - 2 * r := by omega
      calc 4 * ((n - 2 - 2 * r) * (n - 3 - 2 * r))
          = (2 * (n - 2 - 2 * r)) * (2 * (n - 3 - 2 * r)) := by ring
        _ ≤ (2 * n - 4 - 2 * r) * (2 * n - 3 - 2 * r) := Nat.mul_le_mul hf1 hf2
        _ = (2 * n - 3 - 2 * r) * (2 * n - 4 - 2 * r) := Nat.mul_comm _ _
    rw [pow_succ, hd1, hd2]
    calc 4 ^ r * 4 * ((n - 2).descFactorial (2 * r) * ((n - 2 - 2 * r) * (n - 3 - 2 * r)))
        = (4 ^ r * (n - 2).descFactorial (2 * r)) *
            (4 * ((n - 2 - 2 * r) * (n - 3 - 2 * r))) := by ring
      _ ≤ (2 * n - 3).descFactorial (2 * r) * ((2 * n - 3 - 2 * r) * (2 * n - 4 - 2 * r)) :=
          Nat.mul_le_mul ihr hstep

private lemma summable_partitionAsymptoticPoly_eval (x : ℝ) :
    Summable (fun k : ℕ ↦ (partitionAsymptoticPoly (k + 2)).eval x) := by
  set y : ℝ := Real.sqrt |x|
  have hy_sq : y ^ 2 = |x| := Real.sq_sqrt (abs_nonneg x)
  have hg_sum : Summable (fun j : ℕ ↦ y * (y ^ (2 * j + 1) / (((2 * j + 1)! : ℕ) : ℝ))) :=
    ((Real.summable_pow_div_factorial y).comp_injective
      (fun _ _ (h : 2 * _ + 1 = 2 * _ + 1) ↦ by omega)).mul_left y
  set C_x : ℝ := ∑' j : ℕ, y * (y ^ (2 * j + 1) / (((2 * j + 1)! : ℕ) : ℝ))
  have hbase : Summable (fun k : ℕ ↦ C_x / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have hs : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2)
    have hs1 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      hs.comp_injective (fun _ _ h ↦ by omega)
    simpa [div_eq_mul_inv, mul_comm C_x] using hs1.mul_left C_x
  refine Summable.of_norm_bounded hbase fun k ↦ ?_
  set n : ℕ := k + 2
  have hn2 : 2 ≤ n := by omega
  have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h4n1_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 2 - 1 := by nlinarith
  have hnum_le : |(4 * (n : ℝ) ^ 2 - 1) * (partitionAsymptoticPoly n).eval x| ≤ C_x := by
    rw [partitionAsymptoticPoly_def, Polynomial.eval_mul, Polynomial.eval_C,
      poly_eval_sum, ← mul_assoc, one_div, mul_inv_cancel₀ h4n1_pos.ne', one_mul]
    calc |∑ j ∈ Finset.range (n / 2),
            ((C ((-4 : ℝ) ^ j / (((2 * j + 1)! : ℕ) : ℝ) *
              (((n - 2).descFactorial (2 * j) : ℕ) : ℝ) /
                (((2 * n - 3).descFactorial (2 * j) : ℕ) : ℝ)) * X ^ (j + 1)).eval x)|
        ≤ ∑ j ∈ Finset.range (n / 2),
            |((C ((-4 : ℝ) ^ j / (((2 * j + 1)! : ℕ) : ℝ) *
              (((n - 2).descFactorial (2 * j) : ℕ) : ℝ) /
                (((2 * n - 3).descFactorial (2 * j) : ℕ) : ℝ)) * X ^ (j + 1)).eval x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n / 2), y * (y ^ (2 * j + 1) / (((2 * j + 1)! : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < n / 2 := Finset.mem_range.mp hj
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X]
          have hdesc_le :
              (4 : ℝ) ^ j * ((((n - 2).descFactorial (2 * j) : ℕ) : ℝ) /
                  (((2 * n - 3).descFactorial (2 * j) : ℕ) : ℝ)) ≤ 1 := by
            have hd_pos : 0 < (((2 * n - 3).descFactorial (2 * j) : ℕ) : ℝ) := by
              exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 2 * j ≤ 2 * n - 3)
            rw [← mul_div_assoc, div_le_one hd_pos]
            exact_mod_cast four_pow_mul_descFactorial_le (by omega : 2 * j ≤ n - 2)
          have h4 : |(-4 : ℝ) ^ j| = (4 : ℝ) ^ j := by
            rw [abs_pow, show |(-4 : ℝ)| = 4 by norm_num]
          have hyj : |x| ^ (j + 1) = y * y ^ (2 * j + 1) := by
            rw [← hy_sq, ← pow_mul, show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ']
          rw [abs_mul, abs_div, abs_mul, abs_div, h4, abs_pow, hyj,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((2 * j + 1)! : ℕ) : ℝ)),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((n - 2).descFactorial (2 * j) : ℕ) : ℝ)),
            abs_of_nonneg
              (by positivity : (0 : ℝ) ≤ (((2 * n - 3).descFactorial (2 * j) : ℕ) : ℝ))]
          calc (4 : ℝ) ^ j / (((2 * j + 1)! : ℕ) : ℝ) *
                (((n - 2).descFactorial (2 * j) : ℕ) : ℝ) /
                (((2 * n - 3).descFactorial (2 * j) : ℕ) : ℝ) * (y * y ^ (2 * j + 1))
              = (y * (y ^ (2 * j + 1) / (((2 * j + 1)! : ℕ) : ℝ))) *
                  ((4 : ℝ) ^ j * ((((n - 2).descFactorial (2 * j) : ℕ) : ℝ) /
                    (((2 * n - 3).descFactorial (2 * j) : ℕ) : ℝ))) := by ring
            _ ≤ (y * (y ^ (2 * j + 1) / (((2 * j + 1)! : ℕ) : ℝ))) * 1 :=
                mul_le_mul_of_nonneg_left hdesc_le (by positivity)
            _ = y * (y ^ (2 * j + 1) / (((2 * j + 1)! : ℕ) : ℝ)) := mul_one _
      _ ≤ C_x := hg_sum.sum_le_tsum (Finset.range (n / 2)) (fun _ _ ↦ by positivity)
  rw [Real.norm_eq_abs]
  have hk1_le : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 - 1 := by
    have hk_r : (0 : ℝ) ≤ k := by positivity
    have hn_eq : (n : ℝ) = (k : ℝ) + 2 := by dsimp [n]; push_cast; ring
    rw [hn_eq]; push_cast; nlinarith
  have hCx_nn : 0 ≤ C_x := (abs_nonneg _).trans hnum_le
  have heval_le : |(partitionAsymptoticPoly n).eval x| ≤ C_x / (4 * (n : ℝ) ^ 2 - 1) := by
    rw [le_div_iff₀ h4n1_pos, mul_comm]
    rwa [abs_mul, abs_of_pos h4n1_pos] at hnum_le
  exact heval_le.trans (div_le_div_of_nonneg_left hCx_nn (by positivity) hk1_le)

/-- Infinite series evaluation $\sum_{n=2}^\infty p_n(x) = 1 - \mathrm{sinc}(\sqrt{x})$ for every
$x \ge 0$. -/
theorem hasSum_partitionAsymptoticPoly_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ ↦ (partitionAsymptoticPoly (k + 2)).eval x)
      (1 - Real.sinc (Real.sqrt x)) := by
  have h0 : ∀ k : ℕ, (partitionAsymptoticPoly (k + 2)).eval 0 = 0 := fun k ↦ by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_partitionAsymptoticPoly_zero]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp_rw [h0, Real.sqrt_zero, Real.sinc_zero, sub_self]; exact hasSum_zero
  · rw [(summable_partitionAsymptoticPoly_eval x).hasSum_iff_tendsto_nat]
    set y : ℝ := Real.sqrt x
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hx_pos
    have hy_sq : y ^ 2 = x := Real.sq_sqrt hx
    have hpart : ∀ M : ℕ, ∑ k ∈ Finset.range M, (partitionAsymptoticPoly (k + 2)).eval x =
        1 - ((4 * ((M + 3 : ℕ) : ℝ) ^ 2 - 1) *
          (partitionAsymptoticPoly (M + 3)).eval x) / x := fun M ↦ by
      have hbij : ∑ k ∈ Finset.range M, (partitionAsymptoticPoly (k + 2)).eval x =
          ∑ n ∈ Finset.Icc 2 (M + 1), (partitionAsymptoticPoly n).eval x :=
        Finset.sum_nbij' (fun k ↦ k + 2) (fun n ↦ n - 2)
          (fun k hk ↦ by
            have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun n hn ↦ by have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega))
          (fun _ _ ↦ by omega) (fun n hn ↦ by have := Finset.mem_Icc.mp hn; omega) (fun _ _ ↦ rfl)
      have htel := congr_arg (Polynomial.eval x) (sum_Icc_partitionAsymptoticPoly_mul_X (M + 1))
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C,
        show M + 1 + 2 = M + 3 by omega] at htel
      rw [poly_eval_sum] at htel; rw [hbij]
      have hx_ne : x ≠ 0 := hx_pos.ne'
      field_simp [hx_ne]; linear_combination htel
    simp_rw [hpart]
    have hshift : Filter.Tendsto (fun M : ℕ ↦ M + 3) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun M hM ↦ by omega⟩
    have hlim :=
      ((tendsto_four_mul_sq_sub_one_mul_partitionAsymptoticPoly y).comp hshift).div_const x
    have hval : y * Real.sin y / x = Real.sinc y := by
      rw [← hy_sq, Real.sinc_of_ne_zero hy_pos.ne']; field_simp [hy_pos.ne']
    rw [hy_sq, hval] at hlim; exact tendsto_const_nhds.sub hlim

/-- Infinite partition of unity $\sum_{n=2}^\infty a(n) = 1$ in `HasSum` form. -/
theorem hasSum_partitionAsymptoticRatio :
    HasSum (fun k : ℕ ↦ partitionAsymptoticRatio (k + 2)) 1 := by
  have hs := hasSum_partitionAsymptoticPoly_of_nonneg (sq_nonneg Real.pi)
  rwa [Real.sqrt_sq Real.pi_pos.le, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div,
    sub_zero] at hs

/-- Infinite partition of unity $\sum_{n=2}^\infty a(n) = 1$ in `tsum` form. -/
theorem tsum_partitionAsymptoticRatio :
    (∑' k : ℕ, partitionAsymptoticRatio (k + 2)) = 1 :=
  hasSum_partitionAsymptoticRatio.tsum_eq

/-- Spherical Bessel series identity
$$\sum_{n=0}^\infty \frac{(2\pi)^n J_{n - 1/2}(\pi) n!}{(2n + 1)!} = 0$$
in `HasSum` form. -/
theorem hasSum_besselJ_nat_sub_half_pi_eq_zero :
    HasSum (fun n : ℕ ↦ (2 * Real.pi) ^ n * Real.besselJ ((n : ℝ) - 1 / 2) Real.pi * (n ! : ℝ) /
      (((2 * n + 1)! : ℕ) : ℝ)) 0 := by
  let f : ℕ → ℝ := fun n ↦
    (2 * Real.pi) ^ n * Real.besselJ ((n : ℝ) - 1 / 2) Real.pi * (n ! : ℝ) /
      (((2 * n + 1)! : ℕ) : ℝ)
  have hf_tail : ∀ k : ℕ,
      f (k + 2) = (Real.sqrt 2 / Real.pi) * partitionAsymptoticRatio (k + 2) := fun k ↦ by
    rw [partitionAsymptoticRatio_eq_besselJ (by omega : 1 ≤ k + 2)]; dsimp [f]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hfac : (((2 * (k + 2) + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpi, hsq, hfac]
  have hs_tail : HasSum (fun k : ℕ ↦ f (k + 2)) (Real.sqrt 2 / Real.pi) := by
    have h := hasSum_partitionAsymptoticRatio.mul_left (Real.sqrt 2 / Real.pi)
    rw [mul_one] at h; exact h.congr_fun fun k ↦ hf_tail k
  have hsqrt_pi : Real.sqrt (2 / (Real.pi * Real.pi)) = Real.sqrt 2 / Real.pi := by
    rw [← sq, Real.sqrt_div (by norm_num), Real.sqrt_sq Real.pi_pos.le]
  have hf0 : f 0 = -(Real.sqrt 2 / Real.pi) := by
    simp only [f, pow_zero, Nat.cast_zero, zero_sub, Nat.factorial_zero, Nat.mul_zero, zero_add,
      Nat.factorial_one, Nat.cast_one, one_mul, mul_one, div_one]
    rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, Real.besselJ_neg_one_half Real.pi_pos, hsqrt_pi,
      Real.cos_pi]; ring
  have hf1 : f 1 = 0 := by
    dsimp [f]
    rw [Nat.cast_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.besselJ_one_half Real.pi_pos,
      Real.sin_pi, mul_zero, mul_zero, zero_mul, zero_div]
  have hfull := (hasSum_nat_add_iff 2).mp hs_tail
  rwa [Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1, add_zero, add_neg_cancel] at hfull

/-- Spherical Bessel series identity
$$\sum_{n=0}^\infty \frac{(2\pi)^n J_{n - 1/2}(\pi) n!}{(2n + 1)!} = 0$$
in `tsum` form. -/
theorem tsum_besselJ_nat_sub_half_pi_eq_zero :
    (∑' n : ℕ, (2 * Real.pi) ^ n * Real.besselJ ((n : ℝ) - 1 / 2) Real.pi * (n ! : ℝ) /
      (((2 * n + 1)! : ℕ) : ℝ)) = 0 :=
  hasSum_besselJ_nat_sub_half_pi_eq_zero.tsum_eq

/-- **Normalization uniqueness**: $x = \pi^2$ is the unique real parameter for which the
polynomials $p_n(x)$ satisfy $0 \le p_n(x) \le 1$ for all $n \ge 2$ and $\sum_{n=2}^\infty p_n(x)
= 1$. -/
theorem partitionAsymptoticPoly_isPartitionOfOne_iff (x : ℝ) :
    ((∀ n : ℕ, 2 ≤ n →
        0 ≤ (partitionAsymptoticPoly n).eval x ∧ (partitionAsymptoticPoly n).eval x ≤ 1) ∧
      HasSum (fun k : ℕ ↦ (partitionAsymptoticPoly (k + 2)).eval x) 1) ↔
    x = Real.pi ^ 2 := by
  constructor
  · rintro ⟨hbds, hsum⟩
    obtain ⟨hp2_nn, hp2_le⟩ := hbds 2 le_rfl
    rw [partitionAsymptoticPoly_two, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hp2_nn hp2_le
    have hx0 : 0 ≤ x := by linarith
    have hx15 : x ≤ 15 := by linarith
    have hsinc0 : Real.sinc (Real.sqrt x) = 0 := by
      linarith [hsum.unique (hasSum_partitionAsymptoticPoly_of_nonneg hx0)]
    set y : ℝ := Real.sqrt x
    have hy_sq : y ^ 2 = x := Real.sq_sqrt hx0
    have hy_ne : y ≠ 0 := fun hyz ↦ by
      rw [hyz, Real.sinc_zero] at hsinc0; exact one_ne_zero hsinc0
    have hy_pos : 0 < y := lt_of_le_of_ne (Real.sqrt_nonneg x) hy_ne.symm
    rw [Real.sinc_of_ne_zero hy_ne, div_eq_zero_iff] at hsinc0
    have hsin0 : Real.sin y = 0 := hsinc0.resolve_right hy_ne
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hy_lt_2pi : y < 2 * Real.pi := by nlinarith
    have hy_eq_pi : y = Real.pi := by
      rcases lt_trichotomy y Real.pi with hlt | heq | hgt
      · exfalso; exact (Real.sin_pos_of_pos_of_lt_pi hy_pos hlt).ne' hsin0
      · exact heq
      · exfalso
        have hpos_sub : 0 < Real.sin (y - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hsin_add : Real.sin y = -Real.sin (y - Real.pi) := by
          conv_lhs => rw [show y = (y - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        linarith
    rw [← hy_sq, hy_eq_pi]
  · rintro rfl
    exact ⟨fun n hn ↦ ⟨(partitionAsymptoticPoly_pi_sq_pos hn).le,
      (partitionAsymptoticPoly_pi_sq_lt_one hn).le⟩, hasSum_partitionAsymptoticRatio⟩

/-! ### Progressive rational partial-sum bounds on $|B_{2m}|$ -/

/-- Partial sum $S_m(K) = \sum_{n=2}^K b_m(n) \in \mathbb{Q}$ of the first $K - 1$ non-zero
entries in row $m$ of the Bernoulli partition table. -/
def bernoulliPartitionPartialSum (m K : ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc 2 K, bernoulliPartition m n

/-- Definitional expansion of `bernoulliPartitionPartialSum`. -/
theorem bernoulliPartitionPartialSum_def (m K : ℕ) :
    bernoulliPartitionPartialSum m K = ∑ n ∈ Finset.Icc 2 K, bernoulliPartition m n := by rfl

private lemma bernoulliPartitionPartialSum_succ (m : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    bernoulliPartitionPartialSum m (K + 1) =
      bernoulliPartitionPartialSum m K + bernoulliPartition m (K + 1) := by
  rw [bernoulliPartitionPartialSum_def, bernoulliPartitionPartialSum_def]
  have hIcc : Finset.Icc 2 (K + 1) = insert (K + 1) (Finset.Icc 2 K) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

/-- Strict monotonic increase of the partial sums $K \mapsto \sum_{n=2}^K b_m(n)$ on
$1 \le K \le m$. -/
theorem bernoulliPartitionPartialSum_strictMonoOn (m : ℕ) :
    StrictMonoOn (bernoulliPartitionPartialSum m) (Finset.Icc 1 m) := by
  intro a ha b hb hab
  rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
  rcases Finset.mem_Icc.mp hb with ⟨_, hbm⟩
  obtain ⟨d, hd⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  clear hb hab; subst hd
  induction d with
  | zero =>
    rw [zero_add, bernoulliPartitionPartialSum_succ m ha1]
    linarith [bernoulliPartition_pos (m := m) (by omega : 2 ≤ a + 1) hbm]
  | succ r ih =>
    have hstep : bernoulliPartitionPartialSum m (a + (r + 1)) <
        bernoulliPartitionPartialSum m ((a + (r + 1)) + 1) := by
      rw [bernoulliPartitionPartialSum_succ m (by omega : 1 ≤ a + (r + 1))]
      linarith [bernoulliPartition_pos (m := m) (by omega : 2 ≤ a + (r + 1) + 1) hbm]
    rw [show a + (r + 1 + 1) = (a + (r + 1)) + 1 by omega]
    exact (ih (by omega) (by omega)).trans hstep

/-- Exact endpoint identity $\sum_{n=2}^m b_m(n) = |B_{2m}|$ for all $m \ge 2$. -/
theorem bernoulliPartitionPartialSum_self {m : ℕ} (hm : 2 ≤ m) :
    bernoulliPartitionPartialSum m m = |_root_.bernoulli (2 * m)| :=
  (abs_bernoulli_eq_sum_bernoulliPartition hm).symm

private lemma abs_bernoulli_sub_partialSum {m K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K) (hKm : K ≤ m) :
    |_root_.bernoulli (2 * m)| - bernoulliPartitionPartialSum m K =
      ∑ n ∈ Finset.Icc (K + 1) m, bernoulliPartition m n := by
  rw [abs_bernoulli_eq_sum_bernoulliPartition hm, bernoulliPartitionPartialSum_def]
  have hunion : Finset.Icc 2 m = Finset.Icc 2 K ∪ Finset.Icc (K + 1) m := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 K) (Finset.Icc (K + 1) m) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2; have := Finset.mem_Icc.mp hn1; have := Finset.mem_Icc.mp hn2; omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Progressive two-sided strict rational bounds on $|B_{2m}|$ for every $2 \le K < m$:
$$\sum_{n=2}^K b_m(n) < |B_{2m}| < \sum_{n=2}^K b_m(n) + 2 b_m(K + 1).$$ -/
theorem bernoulliPartitionPartialSum_lt_abs_bernoulli_lt {m K : ℕ} (hK : 2 ≤ K) (hKm : K < m) :
    bernoulliPartitionPartialSum m K < |_root_.bernoulli (2 * m)| ∧
      |_root_.bernoulli (2 * m)| <
        bernoulliPartitionPartialSum m K + 2 * bernoulliPartition m (K + 1) := by
  have hm : 2 ≤ m := by omega
  refine ⟨?_, ?_⟩
  · rw [← bernoulliPartitionPartialSum_self hm]
    exact bernoulliPartitionPartialSum_strictMonoOn m
      (Finset.mem_Icc.mpr ⟨by omega, hKm.le⟩) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hKm
  · have hrem := abs_bernoulli_sub_partialSum hm (by omega) hKm.le
    have hIcc : Finset.Icc (K + 1) m = insert (K + 1) (Finset.Icc (K + 2) m) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hrem
    linarith [bernoulliPartition_subtotal_lt (m := m) (n := K + 1) (by omega) (by omega)]

/-- Two-sided rational bounds on $|B_{2m}|$ across all $2 \le K \le m$ using only columns up to
$K$:
$$\sum_{n=2}^K b_m(n) \le |B_{2m}| < \sum_{n=2}^K b_m(n) + b_m(K).$$ -/
theorem bernoulliPartitionPartialSum_le_abs_bernoulli_lt_add_self {m K : ℕ} (hK : 2 ≤ K)
    (hKm : K ≤ m) :
    bernoulliPartitionPartialSum m K ≤ |_root_.bernoulli (2 * m)| ∧
      |_root_.bernoulli (2 * m)| <
        bernoulliPartitionPartialSum m K + bernoulliPartition m K := by
  have hrem := abs_bernoulli_sub_partialSum (by omega : 2 ≤ m) (by omega : 1 ≤ K) hKm
  have hnn : 0 ≤ ∑ n ∈ Finset.Icc (K + 1) m, bernoulliPartition m n :=
    Finset.sum_nonneg fun n _ ↦ bernoulliPartition_nonneg m n
  have hsub := bernoulliPartition_subtotal_lt hK hKm
  exact ⟨by linarith, by linarith⟩

private lemma strictAntiOn_Icc_of_succ_lt {f : ℕ → ℚ} {a₀ m : ℕ}
    (hstep : ∀ K : ℕ, a₀ ≤ K → K < m → f (K + 1) < f K) :
    StrictAntiOn f (Finset.Icc a₀ m) := by
  intro a ha b hb hab
  rcases Finset.mem_Icc.mp ha with ⟨ha0, _⟩
  rcases Finset.mem_Icc.mp hb with ⟨_, hbm⟩
  obtain ⟨d, hd⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  clear hb hab; subst hd
  induction d with
  | zero => exact hstep a ha0 (by omega)
  | succ r ih =>
    rw [show a + (r + 1 + 1) = (a + (r + 1)) + 1 by omega]
    exact (hstep (a + (r + 1)) (by omega) (by omega)).trans (ih (by omega) (by omega))

/-- Strict monotonic decrease of the single-column upper bounds
$K \mapsto \sum_{n=2}^K b_m(n) + b_m(K)$ on $2 \le K \le m$. -/
theorem bernoulliPartitionPartialSum_add_strictAntiOn (m : ℕ) :
    StrictAntiOn (fun K : ℕ ↦ bernoulliPartitionPartialSum m K + bernoulliPartition m K)
      (Finset.Icc 2 m) :=
  strictAntiOn_Icc_of_succ_lt fun K hK hKm ↦ by
    rw [bernoulliPartitionPartialSum_succ m (by omega : 1 ≤ K)]
    linarith [two_mul_bernoulliPartition_succ_lt hK hKm]

/-- Strict monotonic decrease of the progressive upper bounds
$K \mapsto \sum_{n=2}^K b_m(n) + 2 b_m(K + 1)$ across $1 \le K \le m$ down to the exact value
$|B_{2m}|$ at $K = m$. -/
theorem bernoulliPartitionUpperBound_strictAntiOn (m : ℕ) :
    StrictAntiOn (fun K : ℕ ↦ bernoulliPartitionPartialSum m K + 2 * bernoulliPartition m (K + 1))
      (Finset.Icc 1 m) :=
  strictAntiOn_Icc_of_succ_lt fun K hK hKm ↦ by
    rw [bernoulliPartitionPartialSum_succ m hK]
    rcases eq_or_lt_of_le (by omega : K + 1 ≤ m) with hkeq | hklt
    · rw [show K + 2 = K + 1 + 1 by omega, hkeq,
        bernoulliPartition_eq_zero_of_lt (by omega : m < m + 1)]
      linarith [bernoulliPartition_pos (m := m) (n := m) (by omega) le_rfl]
    · rw [show K + 2 = (K + 1) + 1 by omega]
      linarith [two_mul_bernoulliPartition_succ_lt (m := m) (n := K + 1) (by omega) hklt]

end Papers.arxiv_2502_09633
