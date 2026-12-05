module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas L. Curtright, "Bernoulli
   Partitions", arXiv:2502.09633, https://arxiv.org/abs/2502.09633. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09633.PartitionMatrix
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Asymptotic Polynomials $p_n(x)$, Hypergeometric ${}_2F_3$, and Spherical Bessel Closed Forms

This module formalizes the asymptotic ratio polynomials $p_n(x)$, their second-order difference
recurrence and uniqueness, their terminating generalized hypergeometric ${}_2F_3$ representation,
and their exact spherical Bessel closed forms in Thomas L. Curtright's preprint *Bernoulli
Partitions* (`arXiv:2502.09633`, lines 389 and 397–482) under standard Lean axioms:

* definition of the polynomial sequence $p_n(X) \in \mathbb{R}[X]$ (`partitionAsymptoticPoly`,
  Equation `(9)`):
  $$p_n(x) = \frac{1}{4n^2 - 1} \sum_{k=0}^{\lfloor n/2 \rfloor - 1}
  \frac{(-4)^k x^{k+1}}{(2k + 1)!} \frac{(n - 2)^{\underline{2k}}}{(2n - 3)^{\underline{2k}}},$$
  together with the literal Gamma expression (`partitionAsymptoticPoly_eq_gamma`), the footnote
  finite-product identity (`partitionAsymptoticPoly_eq_footnote`), and explicit evaluations for
  $n = 0, 1, 2, 3, 4, 5$;
* the homogeneous second-order difference equation (`partitionAsymptoticPoly_recurrence`, Equation
  `(10)`):
  $$(2n + 1) p_n(x) = (2n - 3) p_{n - 1}(x) - \frac{x}{2n - 1} p_{n - 2}(x) \qquad (n \ge 3),$$
  its initial-value uniqueness (`eq_partitionAsymptoticPoly_of_recurrence`), and $7 p_3(x) =
  3 p_2(x)$ (`partitionAsymptoticPoly_seven_mul_three`);
* the terminating generalized hypergeometric ${}_2F_3$ representation (Equation `(11)`,
  `partitionAsymptoticPoly_eq_terminatingGeneralized`) with denominator Pochhammer nonvanishing
  (`ascPochhammer_two_three_lower_ne_zero`), and its large-$n$ $\mathrm{sinc}(\sqrt{x})$ limit
  (Equation `(12)`, `tendsto_terminatingGeneralized_two_three_sinc`,
  `tendsto_terminatingGeneralized_two_three_sin_div_sqrt`);
* the general spherical Bessel identity for all $y > 0$ and $n \ge 1$
  (`partitionAsymptoticPoly_eq_besselJ_general`), its specialization at $y = \pi$ (Equation `(13)`,
  `partitionAsymptoticPoly_pi_sq_eq_besselJ`):
  $$p_n(\pi^2) = \frac{\pi}{\sqrt{2}} \frac{n!}{(2n + 1)!} (2\pi)^n J_{n - 1/2}(\pi),$$
  the large-$n$ limit $\lim_{n \to \infty} (4n^2 - 1) p_n(y^2) = y \sin y$
  (`tendsto_four_mul_sq_sub_one_mul_partitionAsymptoticPoly`), and strict positivity, unit upper
  bound, and strict monotonic decrease of $p_n(\pi^2)$ for $n \ge 2$
  (`besselJ_nat_sub_half_pi_pos`, `partitionAsymptoticPoly_pi_sq_pos`,
  `partitionAsymptoticPoly_pi_sq_lt_one`, `partitionAsymptoticPoly_pi_sq_strictAntiOn`).

## Main declarations

* `Papers.arxiv_2502_09633.partitionAsymptoticPoly`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_def`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_eq_gamma`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_eq_footnote_poly`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_eq_footnote`.
* `Papers.arxiv_2502_09633.partitionAsymptoticPoly_zero`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_one`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_two`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_three`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_four_eval`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_five_eval`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_seven_mul_three`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_recurrence_poly`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_recurrence`,
  `Papers.arxiv_2502_09633.eq_partitionAsymptoticPoly_of_recurrence`.
* `Papers.arxiv_2502_09633.ascPochhammer_two_three_lower_ne_zero`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_eq_terminatingGeneralized`,
  `Papers.arxiv_2502_09633.tendsto_four_mul_sq_sub_one_mul_partitionAsymptoticPoly`,
  `Papers.arxiv_2502_09633.tendsto_terminatingGeneralized_two_three_sinc`,
  `Papers.arxiv_2502_09633.tendsto_terminatingGeneralized_two_three_sin_div_sqrt`.
* `Papers.arxiv_2502_09633.partitionAsymptoticPoly_eq_besselJ_general`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_pi_sq_eq_besselJ`,
  `Papers.arxiv_2502_09633.besselJ_nat_sub_half_pi_pos`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_pi_sq_pos`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_pi_sq_strictAntiOn`,
  `Papers.arxiv_2502_09633.partitionAsymptoticPoly_pi_sq_lt_one`.

## Source correspondence

* `main.tex` (`arXiv:2502.09633`, lines 389, 397–482):
  - Equation `(9)` (`\label{punchline}`, lines 400–405) and footnote (lines 407–420):
    `partitionAsymptoticPoly`, `partitionAsymptoticPoly_eq_gamma`,
    `partitionAsymptoticPoly_eq_footnote_poly`, `partitionAsymptoticPoly_eq_footnote`.
  - Numerical and closed-form examples $p_2, p_3, p_4, p_5$ (lines 423–431):
    `partitionAsymptoticPoly_two`, `partitionAsymptoticPoly_three`,
    `partitionAsymptoticPoly_four_eval`, `partitionAsymptoticPoly_five_eval`.
  - Equation `(10)` (`\label{2nd}`, Remark 1, lines 438–448):
    `partitionAsymptoticPoly_recurrence_poly`, `partitionAsymptoticPoly_recurrence`,
    `eq_partitionAsymptoticPoly_of_recurrence`, `partitionAsymptoticPoly_seven_mul_three`.
  - Equation `(11)` generalized hypergeometric ${}_2F_3$ form (lines 458–464) and Equation `(12)`
    large-$n$ sinc limit (lines 467–471): `ascPochhammer_two_three_lower_ne_zero`,
    `partitionAsymptoticPoly_eq_terminatingGeneralized`,
    `tendsto_four_mul_sq_sub_one_mul_partitionAsymptoticPoly`,
    `tendsto_terminatingGeneralized_two_three_sinc`,
    `tendsto_terminatingGeneralized_two_three_sin_div_sqrt`.
  - Equation `(13)` (`\label{Bessels}`, lines 477–481):
    `partitionAsymptoticPoly_eq_besselJ_general`, `partitionAsymptoticPoly_pi_sq_eq_besselJ`.
  - Strict decrease and positivity at $x = \pi^2$ (lines 389, 450–454):
    `besselJ_nat_sub_half_pi_pos`, `partitionAsymptoticPoly_pi_sq_pos`,
    `partitionAsymptoticPoly_pi_sq_lt_one`, `partitionAsymptoticPoly_pi_sq_strictAntiOn`.

## Formalization Notes

None (see `README.md`).
-/

public section

namespace Papers.arxiv_2502_09633

open Finset Filter MeasureTheory Polynomial Real
open scoped Nat BigOperators Topology

/-! ### Asymptotic polynomials $p_n(x)$, Gamma form, and finite-product identity -/

/-- Asymptotic ratio polynomial $p_n(X) \in \mathbb{R}[X]$:
$$p_n(x) = \frac{1}{4n^2 - 1} \sum_{k=0}^{\lfloor n/2 \rfloor - 1}
\frac{(-4)^k x^{k+1}}{(2k + 1)!} \frac{(n - 2)^{\underline{2k}}}{(2n - 3)^{\underline{2k}}}.$$ -/
noncomputable def partitionAsymptoticPoly (n : ℕ) : ℝ[X] :=
  C (1 / (4 * (n : ℝ) ^ 2 - 1)) *
    ∑ k ∈ Finset.range (n / 2),
      C ((-4 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
        (((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
          (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) * X ^ (k + 1)

/-- Definitional expansion of `partitionAsymptoticPoly`. -/
theorem partitionAsymptoticPoly_def (n : ℕ) :
    partitionAsymptoticPoly n =
      C (1 / (4 * (n : ℝ) ^ 2 - 1)) *
        ∑ k ∈ Finset.range (n / 2),
          C ((-4 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
            (((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
              (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) * X ^ (k + 1) := by rfl

private lemma poly_eval_sum {ι : Type*} {s : Finset ι} {p : ι → ℝ[X]} {x : ℝ} :
    (∑ k ∈ s, p k).eval x = ∑ k ∈ s, (p k).eval x :=
  map_sum (evalRingHom x) p s

private lemma descFactorial_ratio_eq_gamma {n k : ℕ} (hn : 2 ≤ n) (hk : 2 * k ≤ n - 2) :
    (((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
        (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ) =
      Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((2 * n : ℝ) - 2 - 2 * k) /
        (Real.Gamma ((n : ℝ) - 1 - 2 * k) * Real.Gamma ((2 * n : ℝ) - 2)) := by
  have hch1 := Nat.choose_mul_factorial_mul_factorial hk
  have h1 : (n - 2).descFactorial (2 * k) * (n - 2 - 2 * k)! = (n - 2)! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm ((2 * k)!), hch1]
  have hch2 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ 2 * n - 3)
  have h2 : (2 * n - 3).descFactorial (2 * k) * (2 * n - 3 - 2 * k)! = (2 * n - 3)! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm ((2 * k)!), hch2]
  have hn1 : ((n : ℝ) - 1) = (((n - 2 : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have hn2k : ((n : ℝ) - 1 - 2 * k) = (((n - 2 - 2 * k : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hn]; push_cast; ring
  have h2n2 : ((2 * n : ℝ) - 2) = (((2 * n - 3 : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h2n2k : ((2 * n : ℝ) - 2 - 2 * k) = (((2 * n - 3 - 2 * k : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hn2k, h2n2k, hn1, h2n2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have h1_r : (((n - 2).descFactorial (2 * k) : ℕ) : ℝ) *
      (((n - 2 - 2 * k)! : ℕ) : ℝ) = (((n - 2)! : ℕ) : ℝ) := by exact_mod_cast h1
  have h2_r : (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ) *
      (((2 * n - 3 - 2 * k)! : ℕ) : ℝ) = (((2 * n - 3)! : ℕ) : ℝ) := by exact_mod_cast h2
  have ha : (((n - 2 - 2 * k)! : ℕ) : ℝ) ≠ 0 := by positivity
  have hb : (((2 * n - 3 - 2 * k)! : ℕ) : ℝ) ≠ 0 := by positivity
  have hd : (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < (2 * n - 3).descFactorial (2 * k) := Nat.descFactorial_pos.mpr (by omega)
    exact_mod_cast hpos.ne'
  rw [← h1_r, ← h2_r]
  field_simp [ha, hb, hd]

/-- Gamma-function representation of $p_n(x)$ for every $n \ge 2$ and $x \in \mathbb{R}$:
$$p_n(x) = \frac{1}{4n^2 - 1} \sum_{k=0}^{\lfloor n/2 \rfloor - 1}
\frac{(-4)^k x^{k+1}}{(2k + 1)!}
\frac{\Gamma(n - 1)\,\Gamma(2n - 2 - 2k)}{\Gamma(n - 1 - 2k)\,\Gamma(2n - 2)}.$$ -/
theorem partitionAsymptoticPoly_eq_gamma {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (partitionAsymptoticPoly n).eval x =
      (1 / (4 * (n : ℝ) ^ 2 - 1)) *
        ∑ k ∈ Finset.range (n / 2),
          ((-4 : ℝ) ^ k * x ^ (k + 1) / (((2 * k + 1)! : ℕ) : ℝ)) *
            (Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((2 * n : ℝ) - 2 - 2 * k) /
              (Real.Gamma ((n : ℝ) - 1 - 2 * k) * Real.Gamma ((2 * n : ℝ) - 2))) := by
  rw [partitionAsymptoticPoly_def, Polynomial.eval_mul, Polynomial.eval_C, poly_eval_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < n / 2 := Finset.mem_range.mp hk
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mul_div_assoc, descFactorial_ratio_eq_gamma hn (by omega)]
  ring

private lemma prod_Icc_sub_shift (A r : ℕ) (hA : r + 1 ≤ A) :
    (∏ l ∈ Finset.Icc 1 r, ((A - 1 - l : ℕ) : ℝ)) * ((A - 1 : ℕ) : ℝ) =
      (∏ l ∈ Finset.Icc 1 r, ((A - l : ℕ) : ℝ)) * ((A - 1 - r : ℕ) : ℝ) := by
  induction r with
  | zero => simp
  | succ s ih =>
    have ih' := ih (by omega)
    have hsplit : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    calc ((A - 1 - (s + 1) : ℕ) : ℝ) * (∏ l ∈ Finset.Icc 1 s, ((A - 1 - l : ℕ) : ℝ)) *
            ((A - 1 : ℕ) : ℝ)
        = ((A - 1 - (s + 1) : ℕ) : ℝ) *
            ((∏ l ∈ Finset.Icc 1 s, ((A - 1 - l : ℕ) : ℝ)) * ((A - 1 : ℕ) : ℝ)) := by ring
      _ = ((A - 1 - (s + 1) : ℕ) : ℝ) *
            ((∏ l ∈ Finset.Icc 1 s, ((A - l : ℕ) : ℝ)) * ((A - 1 - s : ℕ) : ℝ)) := by rw [ih']
      _ = ((A - (s + 1) : ℕ) : ℝ) * (∏ l ∈ Finset.Icc 1 s, ((A - l : ℕ) : ℝ)) *
            ((A - 1 - (s + 1) : ℕ) : ℝ) := by
          rw [show A - 1 - (s + 1) = A - (s + 1) - 1 by omega,
            show A - 1 - s = A - (s + 1) by omega]
          ring

private lemma descFactorial_ratio_eq_prod {n k : ℕ} (hk : 2 * k + 2 ≤ n) :
    (4 : ℝ) ^ k * ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
        (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) =
      (2 : ℝ) ^ k * ∏ l ∈ Finset.Icc 1 k,
        (((n - k - 1 - l : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ r ih =>
    have ihr := ih (by omega)
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    have hdesc1 : (n - 2).descFactorial (2 * (r + 1)) =
        (n - 2).descFactorial (2 * r) * (n - 2 - 2 * r) * (n - 3 - 2 * r) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.descFactorial_succ,
        Nat.descFactorial_succ, show n - 2 - (2 * r + 1) = n - 3 - 2 * r by omega]
      ring
    have hdesc2 : (2 * n - 3).descFactorial (2 * (r + 1)) =
        (2 * n - 3).descFactorial (2 * r) * (2 * n - 3 - 2 * r) * (2 * n - 4 - 2 * r) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.descFactorial_succ,
        Nat.descFactorial_succ, show 2 * n - 3 - (2 * r + 1) = 2 * n - 4 - 2 * r by omega]
      ring
    have hden1 : (((2 * n - 3).descFactorial (2 * r) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : 2 * r ≤ 2 * n - 3)).ne'
    have hden2 : (((2 * n - 3 - 2 * r : ℕ) : ℝ)) ≠ 0 := by
      exact_mod_cast (by omega : 2 * n - 3 - 2 * r ≠ 0)
    have hden3 : (((2 * n - 4 - 2 * r : ℕ) : ℝ)) ≠ 0 := by
      exact_mod_cast (by omega : 2 * n - 4 - 2 * r ≠ 0)
    have hden4 : (((2 * n - 1 - 2 * (r + 1) : ℕ) : ℝ)) ≠ 0 := by
      exact_mod_cast (by omega : 2 * n - 1 - 2 * (r + 1) ≠ 0)
    have hprod_shift :
        (∏ l ∈ Finset.Icc 1 r, (((n - (r + 1) - 1 - l : ℕ) : ℝ) /
            ((2 * n - 1 - 2 * l : ℕ) : ℝ))) *
          ((n - r - 2 : ℕ) : ℝ) =
        (∏ l ∈ Finset.Icc 1 r, (((n - r - 1 - l : ℕ) : ℝ) /
            ((2 * n - 1 - 2 * l : ℕ) : ℝ))) *
          ((n - 2 - 2 * r : ℕ) : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
      set D : ℝ := ∏ l ∈ Finset.Icc 1 r, ((2 * n - 1 - 2 * l : ℕ) : ℝ)
      have hD : D ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro l hl
        have hl' := Finset.mem_Icc.mp hl
        exact_mod_cast (by omega : 2 * n - 1 - 2 * l ≠ 0)
      have hsub1 : ∀ l, n - (r + 1) - 1 - l = (n - r - 1) - 1 - l := fun l ↦ by omega
      have hsub2 : n - r - 2 = (n - r - 1) - 1 := by omega
      have hsub3 : n - 2 - 2 * r = (n - r - 1) - 1 - r := by omega
      simp_rw [hsub1]
      rw [hsub2, hsub3]
      field_simp [hD]
      exact prod_Icc_sub_shift (n - r - 1) r (by omega)
    have h4_eq : (4 : ℝ) ^ (r + 1) = 4 * (4 : ℝ) ^ r := by ring
    have h2_eq : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by ring
    have htwice : ((2 * n - 4 - 2 * r : ℕ) : ℝ) = 2 * ((n - r - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * n - 4 - 2 * r = 2 * (n - r - 2))
    have hden_nr2 : ((n - r - 2 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : n - r - 2 ≠ 0)
    have hsub_last : n - 3 - 2 * r = n - (r + 1) - 1 - (r + 1) := by omega
    have hden_last : 2 * n - 3 - 2 * r = 2 * n - 1 - 2 * (r + 1) := by omega
    rw [hdesc1, hdesc2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    calc (4 : ℝ) ^ (r + 1) *
          ((((n - 2).descFactorial (2 * r) : ℕ) : ℝ) * ((n - 2 - 2 * r : ℕ) : ℝ) *
              ((n - 3 - 2 * r : ℕ) : ℝ) /
            ((((2 * n - 3).descFactorial (2 * r) : ℕ) : ℝ) * ((2 * n - 3 - 2 * r : ℕ) : ℝ) *
              ((2 * n - 4 - 2 * r : ℕ) : ℝ)))
        = 4 * ((4 : ℝ) ^ r * ((((n - 2).descFactorial (2 * r) : ℕ) : ℝ) /
              (((2 * n - 3).descFactorial (2 * r) : ℕ) : ℝ))) *
            ((n - 2 - 2 * r : ℕ) : ℝ) / ((2 * n - 4 - 2 * r : ℕ) : ℝ) *
            (((n - 3 - 2 * r : ℕ) : ℝ) / ((2 * n - 3 - 2 * r : ℕ) : ℝ)) := by
            field_simp [hden1, hden2, hden3]
            ring
      _ = 4 * ((2 : ℝ) ^ r * ∏ l ∈ Finset.Icc 1 r,
              (((n - r - 1 - l : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ))) *
            ((n - 2 - 2 * r : ℕ) : ℝ) / (2 * ((n - r - 2 : ℕ) : ℝ)) *
            (((n - (r + 1) - 1 - (r + 1) : ℕ) : ℝ) /
              ((2 * n - 1 - 2 * (r + 1) : ℕ) : ℝ)) := by
            rw [ihr, htwice, hsub_last, hden_last]
      _ = (2 : ℝ) ^ (r + 1) *
            ((((n - (r + 1) - 1 - (r + 1) : ℕ) : ℝ) /
                ((2 * n - 1 - 2 * (r + 1) : ℕ) : ℝ)) *
              ∏ l ∈ Finset.Icc 1 r,
                (((n - (r + 1) - 1 - l : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ))) := by
            have hdiv_nr :
                ((∏ l ∈ Finset.Icc 1 r,
                    (((n - r - 1 - l : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ))) *
                  ((n - 2 - 2 * r : ℕ) : ℝ)) / ((n - r - 2 : ℕ) : ℝ) =
                ∏ l ∈ Finset.Icc 1 r,
                  (((n - (r + 1) - 1 - l : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ)) := by
              rw [← hprod_shift, mul_div_cancel_right₀ _ hden_nr2]
            rw [h2_eq, ← hdiv_nr]
            ring

private lemma footnote_term_eq {n k : ℕ} (hn : 2 ≤ n) :
    (if k < n / 2 then
      (-4 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
        ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
          (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ))
    else 0) =
      (-2 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
        ∏ l ∈ Finset.Icc 1 k,
          (((n - k - 1 - l : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ)) := by
  by_cases hlt : k < n / 2
  · rw [ite_eq_left hlt]
    have h4 : (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 : ℝ) ^ k := by
      rw [show (-4 : ℝ) = (-1 : ℝ) * 4 by norm_num, mul_pow]
    have h2 : (-2 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by norm_num, mul_pow]
    have hdesc := descFactorial_ratio_eq_prod (by omega : 2 * k + 2 ≤ n)
    rw [h4, h2]
    linear_combination ((-1 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ)) * hdesc
  · rw [ite_eq_right hlt]
    have hk_pos : 1 ≤ k := by omega
    have hzero :
        (∏ l ∈ Finset.Icc 1 k,
          (((n - k - 1 - l : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hk_pos, le_rfl⟩) ?_
      have hsub0 : n - k - 1 - k = 0 := by omega
      simp [hsub0]
    rw [hzero, mul_zero]

/-- Polynomial finite-product representation of $p_n(X)$ for every $n \ge 2$:
$$p_n(X) = \frac{1}{4n^2 - 1} \sum_{k=0}^{\lfloor (n - 1)/2 \rfloor}
\frac{(-2)^k X^{k+1}}{(2k + 1)!} \prod_{l=1}^k \frac{n - k - 1 - l}{2n - 1 - 2l}.$$ -/
theorem partitionAsymptoticPoly_eq_footnote_poly {n : ℕ} (hn : 2 ≤ n) :
    partitionAsymptoticPoly n =
      C (1 / (4 * (n : ℝ) ^ 2 - 1)) *
        ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          C ((-2 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
            ∏ l ∈ Finset.Icc 1 k,
              (((n - k - 1 - l : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ))) * X ^ (k + 1) := by
  rw [partitionAsymptoticPoly_def]
  congr 1
  have hsub : Finset.range (n / 2) ⊆ Finset.range ((n - 1) / 2 + 1) :=
    Finset.range_mono (by omega)
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (Finset.sum_subset hsub fun k _ hnot ↦ ?_)
  · have hlt : k < n / 2 := Finset.mem_range.mp hk
    have hterm := footnote_term_eq (k := k) hn
    rw [ite_eq_left hlt] at hterm
    rw [mul_div_assoc, hterm]
  · have hlt : ¬ k < n / 2 := fun h ↦ hnot (Finset.mem_range.mpr h)
    have hterm := footnote_term_eq (k := k) hn
    rw [ite_eq_right hlt] at hterm
    rw [← hterm, C_0, zero_mul]

/-- Finite-product evaluation of $p_n(x)$ for all $n \ge 2$ and $x \in \mathbb{R}$:
$$p_n(x) = \frac{1}{4n^2 - 1} \sum_{k=0}^{\lfloor (n - 1)/2 \rfloor}
\frac{(-2)^k x^{k+1}}{(2k + 1)!} \prod_{l=1}^k \frac{n - k - 1 - l}{2n - 1 - 2l}.$$ -/
theorem partitionAsymptoticPoly_eq_footnote {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (partitionAsymptoticPoly n).eval x =
      (1 / (4 * (n : ℝ) ^ 2 - 1)) *
        ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          ((-2 : ℝ) ^ k * x ^ (k + 1) / (((2 * k + 1)! : ℕ) : ℝ)) *
            ∏ l ∈ Finset.Icc 1 k,
              (((n - k - 1 - l : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ)) := by
  rw [partitionAsymptoticPoly_eq_footnote_poly hn, Polynomial.eval_mul, Polynomial.eval_C,
    poly_eval_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-! ### Explicit evaluations and second-order difference recurrence -/

/-- Degenerate base value $p_0(X) = 0$. -/
theorem partitionAsymptoticPoly_zero : partitionAsymptoticPoly 0 = 0 := by
  simp [partitionAsymptoticPoly]

/-- Initial condition $p_1(X) = 0$. -/
theorem partitionAsymptoticPoly_one : partitionAsymptoticPoly 1 = 0 := by
  simp [partitionAsymptoticPoly]

/-- Explicit closed form $p_2(X) = \frac{1}{15} X$. -/
theorem partitionAsymptoticPoly_two :
    partitionAsymptoticPoly 2 = C (1 / 15 : ℝ) * X := by
  rw [partitionAsymptoticPoly_def]; simp; norm_num

/-- Explicit closed form $p_3(X) = \frac{1}{35} X$. -/
theorem partitionAsymptoticPoly_three :
    partitionAsymptoticPoly 3 = C (1 / 35 : ℝ) * X := by
  rw [partitionAsymptoticPoly_def]; simp; norm_num

/-- Explicit evaluation $p_4(x) = \frac{1}{63} x \left(1 - \frac{1}{15} x\right)$. -/
theorem partitionAsymptoticPoly_four_eval (x : ℝ) :
    (partitionAsymptoticPoly 4).eval x = (1 / 63 : ℝ) * x * (1 - (1 / 15 : ℝ) * x) := by
  rw [partitionAsymptoticPoly_def]; simp [Finset.sum_range_succ, Nat.descFactorial]; ring

/-- Explicit evaluation $p_5(x) = \frac{1}{99} x \left(1 - \frac{2}{21} x\right)$. -/
theorem partitionAsymptoticPoly_five_eval (x : ℝ) :
    (partitionAsymptoticPoly 5).eval x = (1 / 99 : ℝ) * x * (1 - (2 / 21 : ℝ) * x) := by
  rw [partitionAsymptoticPoly_def]; simp [Finset.sum_range_succ, Nat.descFactorial]; ring

/-- Initial relation $7 p_3(X) = 3 p_2(X)$. -/
theorem partitionAsymptoticPoly_seven_mul_three :
    C (7 : ℝ) * partitionAsymptoticPoly 3 = C (3 : ℝ) * partitionAsymptoticPoly 2 := by
  rw [partitionAsymptoticPoly_three, partitionAsymptoticPoly_two, ← mul_assoc, ← mul_assoc,
    ← C_mul, ← C_mul]
  norm_num

private noncomputable def asympNum (n k : ℕ) : ℝ :=
  ∏ l ∈ Finset.Icc 1 k, ((n - k - 1 - l : ℕ) : ℝ)

private noncomputable def asympDen (n k : ℕ) : ℝ :=
  ∏ l ∈ Finset.Icc 1 k, ((2 * n - 1 - 2 * l : ℕ) : ℝ)

private lemma asympDen_ne_zero {n k : ℕ} (hk : k ≤ (n - 1) / 2) : asympDen n k ≠ 0 := by
  rw [asympDen, Finset.prod_ne_zero_iff]
  intro l hl
  have hl' := Finset.mem_Icc.mp hl
  exact_mod_cast (by omega : 2 * n - 1 - 2 * l ≠ 0)

private lemma asympNum_eq_step1 {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k + 1 ≤ n) :
    asympNum n k = ((n - k - 2 : ℕ) : ℝ) * asympNum (n - 2) (k - 1) := by
  have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [asympNum, hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
    show n - k - 1 - 1 = n - k - 2 by omega]
  congr 1
  refine Finset.prod_nbij' (fun l ↦ l - 1) (fun l ↦ l + 1)
    (fun l hl ↦ by have := Finset.mem_Icc.mp hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun l hl ↦ by have := Finset.mem_Icc.mp hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun l hl ↦ by have := Finset.mem_Icc.mp hl; omega)
    (fun l hl ↦ by have := Finset.mem_Icc.mp hl; omega)
    (fun l hl ↦ by
      have := Finset.mem_Icc.mp hl
      rw [show n - k - 1 - l = (n - 2) - (k - 1) - 1 - (l - 1) by omega])

private lemma asympNum_eq_step2 {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k + 2 ≤ n) :
    asympNum (n - 1) k = ((n - 2 * k - 2 : ℕ) : ℝ) * asympNum (n - 2) (k - 1) := by
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [asympNum, hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
    show (n - 1) - k - 1 - k = n - 2 * k - 2 by omega]
  congr 1
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_Icc.mp hl
  rw [show (n - 1) - k - 1 - l = (n - 2) - (k - 1) - 1 - l by omega]

private lemma asympNum_recurrence_coeff {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k + 2 ≤ n) :
    asympNum n k / asympDen n k =
      asympNum (n - 1) k / asympDen (n - 1) k +
        ((k : ℝ) * (2 * (k : ℝ) + 1) / ((2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5))) *
          (asympNum (n - 2) (k - 1) / asympDen (n - 2) (k - 1)) := by
  set Q0 : ℝ := ∏ l ∈ Finset.Icc 1 (k - 1), ((2 * n - 3 - 2 * l : ℕ) : ℝ)
  have hQ0 : Q0 ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    have hl' := Finset.mem_Icc.mp hl
    exact_mod_cast (by omega : 2 * n - 3 - 2 * l ≠ 0)
  have hQ1 : asympDen n k = ((2 * n - 3 : ℕ) : ℝ) * Q0 := by
    have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [asympDen, hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
      show 2 * n - 1 - 2 * 1 = 2 * n - 3 by omega]
    congr 1
    refine Finset.prod_nbij' (fun l ↦ l - 1) (fun l ↦ l + 1)
      (fun l hl ↦ by have := Finset.mem_Icc.mp hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun l hl ↦ by have := Finset.mem_Icc.mp hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun l hl ↦ by have := Finset.mem_Icc.mp hl; omega)
      (fun l hl ↦ by have := Finset.mem_Icc.mp hl; omega)
      (fun l hl ↦ by
        have := Finset.mem_Icc.mp hl
        rw [show 2 * n - 1 - 2 * l = 2 * n - 3 - 2 * (l - 1) by omega])
  have hQ2 : asympDen (n - 1) k = ((2 * n - 3 - 2 * k : ℕ) : ℝ) * Q0 := by
    have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [asympDen, hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    have h1 : 2 * (n - 1) - 1 - 2 * k = 2 * n - 3 - 2 * k := by omega
    rw [h1]
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [show 2 * (n - 1) - 1 - 2 * l = 2 * n - 3 - 2 * l by omega]
  have hQ3 : ((2 * n - 5 : ℕ) : ℝ) * asympDen (n - 2) (k - 1) =
      ((2 * n - 3 - 2 * k : ℕ) : ℝ) * Q0 := by
    rcases eq_or_ne k 1 with rfl | hk2'
    · have he1 : 2 * n - 5 = 2 * n - 3 - 2 * 1 := by omega
      simp [asympDen, Q0, he1]
    · have hsplit1 : Finset.Icc 1 (k - 1) = insert (k - 1) (Finset.Icc 1 (k - 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [asympDen, hsplit1, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
        show Q0 = ∏ l ∈ Finset.Icc 1 (k - 1), ((2 * n - 3 - 2 * l : ℕ) : ℝ) from rfl,
        hsplit2, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
        show 2 * (n - 2) - 1 - 2 * (k - 1) = 2 * n - 3 - 2 * k by omega,
        show 2 * n - 3 - 2 * 1 = 2 * n - 5 by omega]
      have hmid :
          (∏ l ∈ Finset.Icc 1 (k - 2), ((2 * (n - 2) - 1 - 2 * l : ℕ) : ℝ)) =
            ∏ l ∈ Finset.Icc 2 (k - 1), ((2 * n - 3 - 2 * l : ℕ) : ℝ) := by
        refine Finset.prod_nbij' (fun l ↦ l + 1) (fun l ↦ l - 1)
          (fun l hl ↦ by
            have := Finset.mem_Icc.mp hl
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun l hl ↦ by
            have := Finset.mem_Icc.mp hl
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun l hl ↦ by have := Finset.mem_Icc.mp hl; omega)
          (fun l hl ↦ by have := Finset.mem_Icc.mp hl; omega)
          (fun l hl ↦ by
            have := Finset.mem_Icc.mp hl
            rw [show 2 * (n - 2) - 1 - 2 * l = 2 * n - 3 - 2 * (l + 1) by omega])
      rw [hmid]
      ring
  rw [asympNum_eq_step1 hk1 (by omega), asympNum_eq_step2 hk1 hk2, hQ1, hQ2]
  have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2_r : 2 * (k : ℝ) + 2 ≤ n := by exact_mod_cast hk2
  have hn5 : (2 * (n : ℝ) - 5) ≠ 0 := by linarith
  have hQ3' : asympDen (n - 2) (k - 1) =
      ((2 * n - 3 - 2 * k : ℕ) : ℝ) * Q0 / (2 * (n : ℝ) - 5) := by
    rw [← hQ3, Nat.cast_sub (by omega)]
    push_cast
    field_simp [show (n : ℝ) * 2 - 5 ≠ 0 by linarith]
  have hc1 : ((n - k - 2 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hc2 : ((n - 2 * k - 2 : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hc3 : ((2 * n - 3 : ℕ) : ℝ) = 2 * (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc4 : ((2 * n - 3 - 2 * k : ℕ) : ℝ) = 2 * (n : ℝ) - 3 - 2 * (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hQ3', hc1, hc2, hc3, hc4]
  field_simp [hQ0, show (n : ℝ) * 2 - 3 ≠ 0 by linarith,
    show (n : ℝ) * 2 - 5 ≠ 0 by linarith,
    show (n : ℝ) * 2 - 3 - (k : ℝ) * 2 ≠ 0 by linarith]
  ring

private lemma asymp_poly_coeff_step {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ (n - 1) / 2) :
    (2 * (n : ℝ) + 1) * (1 / (4 * (n : ℝ) ^ 2 - 1) *
        ((-2 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
          (asympNum n k / asympDen n k))) =
      (2 * (n : ℝ) - 3) * (if k ≤ (n - 2) / 2 then
          1 / (4 * ((n - 1 : ℕ) : ℝ) ^ 2 - 1) *
            ((-2 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
              (asympNum (n - 1) k / asympDen (n - 1) k))
        else 0) -
      (1 / (2 * (n : ℝ) - 1)) * (1 / (4 * ((n - 2 : ℕ) : ℝ) ^ 2 - 1) *
          ((-2 : ℝ) ^ (k - 1) / (((2 * (k - 1) + 1)! : ℕ) : ℝ) *
            (asympNum (n - 2) (k - 1) / asympDen (n - 2) (k - 1)))) := by
  have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hfac : (((2 * k + 1)! : ℕ) : ℝ) =
      (2 * (k : ℝ) + 1) * (2 * (k : ℝ)) * (((2 * (k - 1) + 1)! : ℕ) : ℝ) := by
    rw [show 2 * k + 1 = (2 * (k - 1) + 1) + 1 + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    push_cast; rw [Nat.cast_sub hk1]; push_cast; ring
  have hpow2 : (-2 : ℝ) ^ k = -2 * (-2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hn1_c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hn2_c : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  by_cases hle : k ≤ (n - 2) / 2
  · rw [ite_eq_left hle]
    have hcoeff := asympNum_recurrence_coeff hk1 (by omega : 2 * k + 2 ≤ n)
    have hq0 : 4 * (n : ℝ) ^ 2 - 1 = (2 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1) := by ring
    have hq1 : 4 * ((n : ℝ) - 1) ^ 2 - 1 = (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by ring
    have hq2 : 4 * ((n : ℝ) - 2) ^ 2 - 1 = (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) := by ring
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
    have h2n1' : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
    have h2n3 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
    have h2n5 : 2 * (n : ℝ) - 5 ≠ 0 := by linarith
    have hd1 : asympDen (n - 1) k ≠ 0 := asympDen_ne_zero (by omega)
    have hd2 : asympDen (n - 2) (k - 1) ≠ 0 := asympDen_ne_zero (by omega)
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk_fac : (((2 * (k - 1) + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hn1_c, hn2_c, hcoeff, hfac, hpow2, hq0, hq1, hq2]
    field_simp
    ring
  · rw [ite_eq_right hle, mul_zero, zero_sub]
    have hN1 : asympNum n k = 0 := by
      rw [asympNum]
      refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩) ?_
      have hs0 : n - k - 1 - k = 0 := by omega
      simp [hs0]
    have hN2 : asympNum (n - 2) (k - 1) = 0 := by
      rw [asympNum]
      rcases eq_or_ne k 1 with rfl | hk2'
      · omega
      · refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ?_
        have hs0 : (n - 2) - (k - 1) - 1 - (k - 1) = 0 := by omega
        simp [hs0]
    simp [hN1, hN2]

/-- Polynomial second-order difference recurrence for $p_n(X)$ across all $n \ge 3$:
$$(2n + 1) p_n(X) = (2n - 3) p_{n - 1}(X) - \frac{X}{2n - 1} p_{n - 2}(X).$$ -/
theorem partitionAsymptoticPoly_recurrence_poly {n : ℕ} (hn : 3 ≤ n) :
    C (2 * (n : ℝ) + 1) * partitionAsymptoticPoly n =
      C (2 * (n : ℝ) - 3) * partitionAsymptoticPoly (n - 1) -
        (X * C (1 / (2 * (n : ℝ) - 1))) * partitionAsymptoticPoly (n - 2) := by
  rcases eq_or_ne n 3 with rfl | hn4
  · rw [partitionAsymptoticPoly_three, partitionAsymptoticPoly_two, partitionAsymptoticPoly_one]
    norm_num; ext k; simp [coeff_C_mul]; ring
  · have hn4' : 4 ≤ n := by omega
    rw [partitionAsymptoticPoly_eq_footnote_poly (by omega : 2 ≤ n),
      partitionAsymptoticPoly_eq_footnote_poly (by omega : 2 ≤ n - 1),
      partitionAsymptoticPoly_eq_footnote_poly (by omega : 2 ≤ n - 2)]
    set N : ℕ := (n - 1) / 2
    have hN1 : (n - 1 - 1) / 2 + 1 ≤ N + 1 := by omega
    have hN2 : (n - 2 - 1) / 2 + 1 = N := by omega
    have hterm_fn (m k : ℕ) :
        (-2 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
          ∏ l ∈ Finset.Icc 1 k,
            (((m - k - 1 - l : ℕ) : ℝ) / ((2 * m - 1 - 2 * l : ℕ) : ℝ)) =
          (-2 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) * (asympNum m k / asympDen m k) := by
      rw [asympNum, asympDen, Finset.prod_div_distrib]
    simp_rw [hterm_fn]
    have hsum_mid :
        (∑ k ∈ Finset.range ((n - 1 - 1) / 2 + 1),
          C ((-2 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
            (asympNum (n - 1) k / asympDen (n - 1) k)) * X ^ (k + 1)) =
        ∑ k ∈ Finset.range (N + 1),
          (if k ≤ (n - 2) / 2 then
            C ((-2 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
              (asympNum (n - 1) k / asympDen (n - 1) k)) * X ^ (k + 1)
          else 0) := by
      refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
        (Finset.sum_subset (Finset.range_mono hN1) fun k _ hnot ↦ ?_)
      · have hk' : k ≤ (n - 2) / 2 := by have := Finset.mem_range.mp hk; omega
        rw [ite_eq_left hk']
      · have hk' : ¬ k ≤ (n - 2) / 2 := fun h ↦ hnot (Finset.mem_range.mpr (by omega))
        rw [ite_eq_right hk']
    have hsum_low :
        (X * C (1 / (2 * (n : ℝ) - 1))) *
          (C (1 / (4 * ((n - 2 : ℕ) : ℝ) ^ 2 - 1)) *
            ∑ k ∈ Finset.range ((n - 2 - 1) / 2 + 1),
              C ((-2 : ℝ) ^ k / (((2 * (k : ℕ) + 1)! : ℕ) : ℝ) *
                (asympNum (n - 2) k / asympDen (n - 2) k)) * X ^ (k + 1)) =
        ∑ k ∈ Finset.range (N + 1),
          (if 1 ≤ k then
            C ((1 / (2 * (n : ℝ) - 1)) * (1 / (4 * ((n - 2 : ℕ) : ℝ) ^ 2 - 1) *
              ((-2 : ℝ) ^ (k - 1) / (((2 * (k - 1) + 1)! : ℕ) : ℝ) *
                (asympNum (n - 2) (k - 1) / asympDen (n - 2) (k - 1))))) * X ^ (k + 1)
          else 0) := by
      rw [hN2]
      have hsplit0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit0, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        ite_eq_right (by decide : ¬ 1 ≤ 0), zero_add]
      have hshift :
          (∑ k ∈ Finset.Icc 1 N,
            (if 1 ≤ k then
              C ((1 / (2 * (n : ℝ) - 1)) * (1 / (4 * ((n - 2 : ℕ) : ℝ) ^ 2 - 1) *
                ((-2 : ℝ) ^ (k - 1) / (((2 * (k - 1) + 1)! : ℕ) : ℝ) *
                  (asympNum (n - 2) (k - 1) / asympDen (n - 2) (k - 1))))) * X ^ (k + 1)
            else 0)) =
          ∑ k ∈ Finset.range N,
            C ((1 / (2 * (n : ℝ) - 1)) * (1 / (4 * ((n - 2 : ℕ) : ℝ) ^ 2 - 1) *
              ((-2 : ℝ) ^ k / (((2 * k + 1)! : ℕ) : ℝ) *
                (asympNum (n - 2) k / asympDen (n - 2) k)))) * X ^ (k + 1 + 1) := by
        refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1)
          (fun k hk ↦ by have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega))
          (fun k hk ↦ by
            have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega)
          (fun k hk ↦ by have := Finset.mem_range.mp hk; omega)
          (fun k hk ↦ by
            rw [ite_eq_left (Finset.mem_Icc.mp hk).1,
              show k - 1 + 1 = k by have := Finset.mem_Icc.mp hk; omega])
      rw [hshift, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [C_mul, pow_succ]; ring
    rw [hsum_mid, hsum_low, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases eq_or_ne k 0 with rfl | hk1
    · simp only [zero_add, pow_one, Nat.zero_le, ↓reduceIte, nonpos_iff_eq_zero, one_ne_zero,
        sub_zero, asympNum, asympDen, show Finset.Icc 1 0 = ∅ by simp, Finset.prod_empty,
        div_one, Nat.mul_zero, pow_zero, mul_one, ← mul_assoc, ← C_mul]
      congr 2
      have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4'
      have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
      have h2n1' : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
      have h2n3 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      rw [show 4 * (n : ℝ) ^ 2 - 1 = (2 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1) by ring,
        show 4 * ((n : ℝ) - 1) ^ 2 - 1 = (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) by ring,
        mul_one_div, mul_one_div,
        div_eq_div_iff (mul_ne_zero h2n1 h2n1') (mul_ne_zero h2n1' h2n3)]
      ring
    · have hk1' : 1 ≤ k := by omega
      rw [ite_eq_left hk1']
      have hstep := asymp_poly_coeff_step hn4' hk1' hk'
      by_cases hle : k ≤ (n - 2) / 2
      · rw [ite_eq_left hle] at hstep ⊢
        simp only [← mul_assoc, ← C_mul, ← sub_mul, ← C_sub]
        congr 2; linear_combination hstep
      · rw [ite_eq_right hle] at hstep ⊢
        rw [mul_zero, zero_sub] at hstep ⊢
        simp only [← mul_assoc, ← C_mul, ← neg_mul, ← C_neg]
        congr 2; linarith

/-- Second-order difference recurrence for $p_n(x)$ across all $n \ge 3$ and $x \in \mathbb{R}$:
$$(2n + 1) p_n(x) = (2n - 3) p_{n - 1}(x) - \frac{x}{2n - 1} p_{n - 2}(x).$$ -/
theorem partitionAsymptoticPoly_recurrence {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    (2 * (n : ℝ) + 1) * (partitionAsymptoticPoly n).eval x =
      (2 * (n : ℝ) - 3) * (partitionAsymptoticPoly (n - 1)).eval x -
        (x / (2 * (n : ℝ) - 1)) * (partitionAsymptoticPoly (n - 2)).eval x := by
  have h := congr_arg (Polynomial.eval x) (partitionAsymptoticPoly_recurrence_poly hn)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h
  ring_nf at h ⊢
  exact h

/-- Any sequence of functions $f_n : \mathbb{R} \to \mathbb{R}$ satisfying the initial conditions
$f_1(x) = 0$ and $f_2(x) = x / 15$ together with the second-order difference recurrence
$(2n + 1) f_n(x) = (2n - 3) f_{n - 1}(x) - \frac{x}{2n - 1} f_{n - 2}(x)$ for all $n \ge 3$ agrees
with $p_n(x)$ for every $n \ge 1$ and $x \in \mathbb{R}$. -/
theorem eq_partitionAsymptoticPoly_of_recurrence {f : ℕ → ℝ → ℝ}
    (h1 : ∀ x, f 1 x = 0) (h2 : ∀ x, f 2 x = x / 15)
    (hrec : ∀ n : ℕ, 3 ≤ n → ∀ x,
      (2 * (n : ℝ) + 1) * f n x =
        (2 * (n : ℝ) - 3) * f (n - 1) x - (x / (2 * (n : ℝ) - 1)) * f (n - 2) x)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    f n x = (partitionAsymptoticPoly n).eval x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | hn2
    · rw [h1 x, partitionAsymptoticPoly_one, Polynomial.eval_zero]
    rcases eq_or_ne n 2 with rfl | hn3
    · rw [h2 x, partitionAsymptoticPoly_two, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
    have hn3' : 3 ≤ n := by omega
    have hf := hrec n hn3' x
    have hp := partitionAsymptoticPoly_recurrence hn3' x
    rw [ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega)] at hf
    exact mul_left_cancel₀ (by positivity : (2 * (n : ℝ) + 1) ≠ 0) (hf.trans hp.symm)

/-! ### Generalized hypergeometric ${}_2F_3$ representation -/

private lemma four_pow_mul_ascPochhammer_neg_half_pair {m k : ℕ} (hk : 2 * k ≤ m) :
    (4 : ℝ) ^ k * ((ascPochhammer ℝ k).eval (-((m : ℝ) / 2)) *
        (ascPochhammer ℝ k).eval ((1 - (m : ℝ)) / 2)) =
      ((m.descFactorial (2 * k) : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ r ih =>
    have ihr := ih (by omega)
    have hdesc : m.descFactorial (2 * (r + 1)) =
        m.descFactorial (2 * r) * (m - 2 * r) * (m - 2 * r - 1) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.descFactorial_succ,
        Nat.descFactorial_succ, show m - (2 * r + 1) = m - 2 * r - 1 by omega]
      ring
    rw [hdesc, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * r ≤ m),
      Nat.cast_sub (by omega : 1 ≤ m - 2 * r), Nat.cast_sub (by omega : 2 * r ≤ m)]
    push_cast
    rw [pow_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    linear_combination ((m : ℝ) - 2 * (r : ℝ)) * ((m : ℝ) - 2 * (r : ℝ) - 1) * ihr

private lemma four_pow_mul_factorial_mul_ascPochhammer_three_halves (k : ℕ) :
    (4 : ℝ) ^ k * ((k ! : ℝ) * (ascPochhammer ℝ k).eval (3 / 2)) =
      (((2 * k + 1)! : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval,
      show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    push_cast
    linear_combination (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3) * ih

/-- Every denominator rising-Pochhammer factor of the terminating generalized hypergeometric
representation ${}_2F_3\left(\frac{2-n}{2}, \frac{3-n}{2}; \frac{3}{2}, \frac{3-2n}{2}, 2-n;
-x\right)$ is nonzero for all $n \ge 2$ and $0 \le k < \lfloor n / 2 \rfloor$. -/
theorem ascPochhammer_two_three_lower_ne_zero {n k : ℕ} (hn : 2 ≤ n) (hk : k < n / 2)
    (j : Fin 3) :
    (ascPochhammer ℝ k).eval
      (![(3 : ℝ) / 2, ((3 : ℝ) - 2 * n) / 2, (2 : ℝ) - n] j) ≠ 0 := by
  have hpair := four_pow_mul_ascPochhammer_neg_half_pair (m := 2 * n - 3) (k := k) (by omega)
  rw [Nat.cast_sub (by omega : 3 ≤ 2 * n)] at hpair
  push_cast at hpair
  rw [show -((2 * (n : ℝ) - 3) / 2) = ((3 : ℝ) - 2 * n) / 2 by ring,
    show (1 - (2 * (n : ℝ) - 3)) / 2 = (2 : ℝ) - n by ring] at hpair
  have hdesc_ne : (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : 2 * k ≤ 2 * n - 3)).ne'
  have hprod_ne : (ascPochhammer ℝ k).eval (((3 : ℝ) - 2 * n) / 2) *
      (ascPochhammer ℝ k).eval ((2 : ℝ) - n) ≠ 0 :=
    right_ne_zero_of_mul (hpair.symm ▸ hdesc_ne)
  rcases j with ⟨_ | _ | _ | j, hj⟩
  · exact (ascPochhammer_pos k (3 / 2 : ℝ) (by norm_num)).ne'
  · exact left_ne_zero_of_mul hprod_ne
  · exact right_ne_zero_of_mul hprod_ne
  · omega

/-- Terminating generalized hypergeometric ${}_2F_3$ closed form for $p_n(x)$ across all $n \ge 2$
and $x \in \mathbb{R}$:
$$p_n(x) = \left(\frac{x}{4n^2 - 1}\right)
{}_2F_3\!\left(\frac{2 - n}{2}, \frac{3 - n}{2};
\frac{3}{2}, \frac{3 - 2n}{2}, 2 - n; -x\right).$$ -/
theorem partitionAsymptoticPoly_eq_terminatingGeneralized {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (partitionAsymptoticPoly n).eval x =
      (x / (4 * (n : ℝ) ^ 2 - 1)) *
        Hypergeometric.terminatingGeneralized (n / 2 - 1)
          ![((2 : ℝ) - n) / 2, ((3 : ℝ) - n) / 2]
          ![(3 : ℝ) / 2, ((3 : ℝ) - 2 * n) / 2, (2 : ℝ) - n] (-x) := by
  have hm : n / 2 - 1 + 1 = n / 2 := by omega
  rw [Hypergeometric.terminatingGeneralized_def, hm, partitionAsymptoticPoly_def,
    Polynomial.eval_mul, Polynomial.eval_C, poly_eval_sum,
    div_eq_mul_one_div x, mul_comm x, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < n / 2 := Finset.mem_range.mp hk
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have hup := four_pow_mul_ascPochhammer_neg_half_pair (m := n - 2) (k := k) (by omega)
  rw [Nat.cast_sub hn] at hup
  push_cast at hup
  rw [show -(((n : ℝ) - 2) / 2) = ((2 : ℝ) - n) / 2 by ring,
    show (1 - ((n : ℝ) - 2)) / 2 = ((3 : ℝ) - n) / 2 by ring] at hup
  have hlow12 := four_pow_mul_ascPochhammer_neg_half_pair (m := 2 * n - 3) (k := k) (by omega)
  rw [Nat.cast_sub (by omega : 3 ≤ 2 * n)] at hlow12
  push_cast at hlow12
  rw [show -((2 * (n : ℝ) - 3) / 2) = ((3 : ℝ) - 2 * n) / 2 by ring,
    show (1 - (2 * (n : ℝ) - 3)) / 2 = (2 : ℝ) - n by ring] at hlow12
  have hlow0 := four_pow_mul_factorial_mul_ascPochhammer_three_halves k
  have h4x : (4 : ℝ) ^ k * (-x) ^ k = (-4 : ℝ) ^ k * x ^ k := by
    rw [← mul_pow, ← mul_pow, show (4 : ℝ) * -x = -4 * x by ring]
  have hnum_eq :
      ((4 : ℝ) ^ k * (4 : ℝ) ^ k) *
        (((ascPochhammer ℝ k).eval (((2 : ℝ) - n) / 2) *
            (ascPochhammer ℝ k).eval (((3 : ℝ) - n) / 2)) * (-x) ^ k) =
      (((n - 2).descFactorial (2 * k) : ℕ) : ℝ) * ((-4 : ℝ) ^ k * x ^ k) := by
    rw [← hup, ← h4x]; ring
  have hden_eq :
      ((4 : ℝ) ^ k * (4 : ℝ) ^ k) *
        ((k ! : ℝ) * ((ascPochhammer ℝ k).eval (3 / 2) *
          (ascPochhammer ℝ k).eval (((3 : ℝ) - 2 * n) / 2) *
          (ascPochhammer ℝ k).eval ((2 : ℝ) - n))) =
      (((2 * k + 1)! : ℕ) : ℝ) * (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ) := by
    rw [← hlow0, ← hlow12]; ring
  have hcoeff :
      (((ascPochhammer ℝ k).eval (((2 : ℝ) - n) / 2) *
          (ascPochhammer ℝ k).eval (((3 : ℝ) - n) / 2)) * (-x) ^ k) /
        ((k ! : ℝ) * ((ascPochhammer ℝ k).eval (3 / 2) *
          (ascPochhammer ℝ k).eval (((3 : ℝ) - 2 * n) / 2) *
          (ascPochhammer ℝ k).eval ((2 : ℝ) - n))) =
      ((-4 : ℝ) ^ k * x ^ k * (((n - 2).descFactorial (2 * k) : ℕ) : ℝ)) /
        ((((2 * k + 1)! : ℕ) : ℝ) * (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) := by
    rw [← mul_div_mul_left _ _ (by positivity : (4 : ℝ) ^ k * (4 : ℝ) ^ k ≠ 0), hnum_eq, hden_eq,
      mul_comm (((n - 2).descFactorial (2 * k) : ℕ) : ℝ)]
  rw [hcoeff, ← div_mul_div_comm, pow_succ]
  ring

/-! ### Spherical Bessel closed forms, large-$n$ sinc limits, and monotonicity -/

private noncomputable def besselPosBranch (n : ℕ) (y : ℝ) : ℝ :=
  Real.sqrt (Real.pi * y / 2) * ((n ! : ℝ) / (((2 * n + 1)! : ℕ) : ℝ)) * (2 * y) ^ n *
    Real.besselJ ((n : ℝ) - 1 / 2) y

private noncomputable def besselNegBranch (n : ℕ) (y : ℝ) : ℝ :=
  Real.sqrt (Real.pi * y / 2) * ((n ! : ℝ) / (((2 * n + 1)! : ℕ) : ℝ)) * (2 * y) ^ n *
    Real.besselJ (1 / 2 - (n : ℝ)) y

private noncomputable def besselCombined (n : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n - 1) * besselNegBranch n y * Real.sin y - besselPosBranch n y * Real.cos y

private lemma besselPosBranch_recurrence {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    (2 * (n : ℝ) + 1) * besselPosBranch n y =
      (2 * (n : ℝ) - 3) * besselPosBranch (n - 1) y -
        (y ^ 2 / (2 * (n : ℝ) - 1)) * besselPosBranch (n - 2) y := by
  have hbes := Real.two_mul_self_mul_besselJ ((n : ℝ) - 3 / 2) y
  have hn1_mid : (n : ℝ) - 3 / 2 = (((n - 1 : ℕ) : ℝ) - 1 / 2) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hn2_sub : (n : ℝ) - 3 / 2 - 1 = (((n - 2 : ℕ) : ℝ) - 1 / 2) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have hn_add : (n : ℝ) - 3 / 2 + 1 = (n : ℝ) - 1 / 2 := by ring
  rw [hn2_sub, hn_add, hn1_mid] at hbes
  have hcoef : 2 * (((n - 1 : ℕ) : ℝ) - 1 / 2) = 2 * (n : ℝ) - 3 := by rw [← hn1_mid]; ring
  rw [hcoef] at hbes
  have hJ : y * Real.besselJ ((n : ℝ) - 1 / 2) y =
      (2 * (n : ℝ) - 3) * Real.besselJ (((n - 1 : ℕ) : ℝ) - 1 / 2) y -
        y * Real.besselJ (((n - 2 : ℕ) : ℝ) - 1 / 2) y := by linarith
  have h2n_rel1 : (((2 * n + 1)! : ℕ) : ℝ) = (2 * (n : ℝ) + 1) * (((2 * n)! : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; rfl
  have h2n_rel2 : (((2 * n)! : ℕ) : ℝ) = (2 * (n : ℝ)) * (((2 * (n - 1) + 1)! : ℕ) : ℝ) := by
    rw [show 2 * n = (2 * (n - 1) + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have h2n_rel3 : (((2 * (n - 1) + 1)! : ℕ) : ℝ) =
      (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (((2 * (n - 2) + 1)! : ℕ) : ℝ) := by
    rw [show 2 * (n - 1) + 1 = (2 * (n - 2) + 1) + 1 + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    push_cast; rw [Nat.cast_sub hn]; push_cast; ring
  have hn_rel1 : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    rw [← Nat.mul_factorial_pred (by omega : n ≠ 0), Nat.cast_mul]
  have hn_rel2 : ((n - 1)! : ℝ) = ((n : ℝ) - 1) * ((n - 2)! : ℝ) := by
    rw [← Nat.mul_factorial_pred (by omega : n - 1 ≠ 0), show n - 1 - 1 = n - 2 by omega,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hpow1 : (2 * y) ^ n = (2 * y) * (2 * y) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hpow2 : (2 * y) ^ (n - 1) = (2 * y) * (2 * y) ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2n1_add_ne : (n : ℝ) * 2 + 1 ≠ 0 := by linarith
  have h2n1_ne : (n : ℝ) * 2 - 1 ≠ 0 := by linarith
  have h2n2_ne : (n : ℝ) * 2 - 2 ≠ 0 := by linarith
  have hy_ne : y ≠ 0 := hy.ne'
  dsimp [besselPosBranch]
  rw [h2n_rel1, h2n_rel2, h2n_rel3, hn_rel1, hn_rel2, hpow1, hpow2]
  calc (2 * (n : ℝ) + 1) * (Real.sqrt (Real.pi * y / 2) * ((n : ℝ) * (((n : ℝ) - 1) *
          ((n - 2)! : ℝ)) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) * ((2 * (n : ℝ) - 1) *
          (2 * (n : ℝ) - 2) * (((2 * (n - 2) + 1)! : ℕ) : ℝ))))) *
          ((2 * y) * ((2 * y) * (2 * y) ^ (n - 2))) * Real.besselJ ((n : ℝ) - 1 / 2) y)
      = Real.sqrt (Real.pi * y / 2) * (((n - 2)! : ℝ) / (((2 * (n - 2) + 1)! : ℕ) : ℝ)) *
          (2 * y) ^ (n - 2) * (y * Real.besselJ ((n : ℝ) - 1 / 2) y) *
          (y / (2 * (n : ℝ) - 1)) := by
          field_simp [hn_ne, hn1_ne, h2n1_add_ne, h2n1_ne, h2n2_ne, hy_ne]
    _ = Real.sqrt (Real.pi * y / 2) * (((n - 2)! : ℝ) / (((2 * (n - 2) + 1)! : ℕ) : ℝ)) *
          (2 * y) ^ (n - 2) * ((2 * (n : ℝ) - 3) *
            Real.besselJ (((n - 1 : ℕ) : ℝ) - 1 / 2) y -
            y * Real.besselJ (((n - 2 : ℕ) : ℝ) - 1 / 2) y) *
          (y / (2 * (n : ℝ) - 1)) := by rw [hJ]
    _ = (2 * (n : ℝ) - 3) * (Real.sqrt (Real.pi * y / 2) * (((n : ℝ) - 1) * ((n - 2)! : ℝ) /
          ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (((2 * (n - 2) + 1)! : ℕ) : ℝ))) *
          ((2 * y) * (2 * y) ^ (n - 2)) * Real.besselJ (((n - 1 : ℕ) : ℝ) - 1 / 2) y) -
        (y ^ 2 / (2 * (n : ℝ) - 1)) * (Real.sqrt (Real.pi * y / 2) *
          (((n - 2)! : ℝ) / (((2 * (n - 2) + 1)! : ℕ) : ℝ)) *
          (2 * y) ^ (n - 2) * Real.besselJ (((n - 2 : ℕ) : ℝ) - 1 / 2) y) := by
          field_simp [hn_ne, hn1_ne, h2n1_add_ne, h2n1_ne, h2n2_ne, hy_ne]

private lemma besselNegBranch_recurrence {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    (2 * (n : ℝ) + 1) * besselNegBranch n y =
      -(2 * (n : ℝ) - 3) * besselNegBranch (n - 1) y -
        (y ^ 2 / (2 * (n : ℝ) - 1)) * besselNegBranch (n - 2) y := by
  have hbes := Real.two_mul_self_mul_besselJ (3 / 2 - (n : ℝ)) y
  have hn1_mid : (3 / 2 : ℝ) - (n : ℝ) = 1 / 2 - ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  rw [show (3 / 2 : ℝ) - (n : ℝ) - 1 = 1 / 2 - (n : ℝ) by ring,
    show (3 / 2 : ℝ) - (n : ℝ) + 1 = 1 / 2 - ((n - 2 : ℕ) : ℝ) by
      rw [Nat.cast_sub hn]; push_cast; ring,
    hn1_mid] at hbes
  have hcoef : 2 * (1 / 2 - ((n - 1 : ℕ) : ℝ)) = -(2 * (n : ℝ) - 3) := by
    rw [← hn1_mid]; ring
  rw [hcoef] at hbes
  have hJ : y * Real.besselJ (1 / 2 - (n : ℝ)) y =
      -(2 * (n : ℝ) - 3) * Real.besselJ (1 / 2 - ((n - 1 : ℕ) : ℝ)) y -
        y * Real.besselJ (1 / 2 - ((n - 2 : ℕ) : ℝ)) y := by linarith
  have h2n_rel1 : (((2 * n + 1)! : ℕ) : ℝ) = (2 * (n : ℝ) + 1) * (((2 * n)! : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; rfl
  have h2n_rel2 : (((2 * n)! : ℕ) : ℝ) = (2 * (n : ℝ)) * (((2 * (n - 1) + 1)! : ℕ) : ℝ) := by
    rw [show 2 * n = (2 * (n - 1) + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have h2n_rel3 : (((2 * (n - 1) + 1)! : ℕ) : ℝ) =
      (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (((2 * (n - 2) + 1)! : ℕ) : ℝ) := by
    rw [show 2 * (n - 1) + 1 = (2 * (n - 2) + 1) + 1 + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    push_cast; rw [Nat.cast_sub hn]; push_cast; ring
  have hn_rel1 : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    rw [← Nat.mul_factorial_pred (by omega : n ≠ 0), Nat.cast_mul]
  have hn_rel2 : ((n - 1)! : ℝ) = ((n : ℝ) - 1) * ((n - 2)! : ℝ) := by
    rw [← Nat.mul_factorial_pred (by omega : n - 1 ≠ 0), show n - 1 - 1 = n - 2 by omega,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hpow1 : (2 * y) ^ n = (2 * y) * (2 * y) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hpow2 : (2 * y) ^ (n - 1) = (2 * y) * (2 * y) ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2n1_add_ne : (n : ℝ) * 2 + 1 ≠ 0 := by linarith
  have h2n1_ne : (n : ℝ) * 2 - 1 ≠ 0 := by linarith
  have h2n2_ne : (n : ℝ) * 2 - 2 ≠ 0 := by linarith
  have hy_ne : y ≠ 0 := hy.ne'
  dsimp [besselNegBranch]
  rw [h2n_rel1, h2n_rel2, h2n_rel3, hn_rel1, hn_rel2, hpow1, hpow2]
  calc (2 * (n : ℝ) + 1) * (Real.sqrt (Real.pi * y / 2) * ((n : ℝ) * (((n : ℝ) - 1) *
          ((n - 2)! : ℝ)) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) * ((2 * (n : ℝ) - 1) *
          (2 * (n : ℝ) - 2) * (((2 * (n - 2) + 1)! : ℕ) : ℝ))))) *
          ((2 * y) * ((2 * y) * (2 * y) ^ (n - 2))) * Real.besselJ (1 / 2 - (n : ℝ)) y)
      = Real.sqrt (Real.pi * y / 2) * (((n - 2)! : ℝ) / (((2 * (n - 2) + 1)! : ℕ) : ℝ)) *
          (2 * y) ^ (n - 2) * (y * Real.besselJ (1 / 2 - (n : ℝ)) y) *
          (y / (2 * (n : ℝ) - 1)) := by
          field_simp [hn_ne, hn1_ne, h2n1_add_ne, h2n1_ne, h2n2_ne, hy_ne]
    _ = Real.sqrt (Real.pi * y / 2) * (((n - 2)! : ℝ) / (((2 * (n - 2) + 1)! : ℕ) : ℝ)) *
          (2 * y) ^ (n - 2) * (-(2 * (n : ℝ) - 3) *
            Real.besselJ (1 / 2 - ((n - 1 : ℕ) : ℝ)) y -
            y * Real.besselJ (1 / 2 - ((n - 2 : ℕ) : ℝ)) y) *
          (y / (2 * (n : ℝ) - 1)) := by rw [hJ]
    _ = -(2 * (n : ℝ) - 3) * (Real.sqrt (Real.pi * y / 2) * (((n : ℝ) - 1) * ((n - 2)! : ℝ) /
          ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (((2 * (n - 2) + 1)! : ℕ) : ℝ))) *
          ((2 * y) * (2 * y) ^ (n - 2)) * Real.besselJ (1 / 2 - ((n - 1 : ℕ) : ℝ)) y) -
        (y ^ 2 / (2 * (n : ℝ) - 1)) * (Real.sqrt (Real.pi * y / 2) *
          (((n - 2)! : ℝ) / (((2 * (n - 2) + 1)! : ℕ) : ℝ)) *
          (2 * y) ^ (n - 2) * Real.besselJ (1 / 2 - ((n - 2 : ℕ) : ℝ)) y) := by
          field_simp [hn_ne, hn1_ne, h2n1_add_ne, h2n1_ne, h2n2_ne, hy_ne]

private lemma besselCombined_recurrence {n : ℕ} (hn : 3 ≤ n) {y : ℝ} (hy : 0 < y) :
    (2 * (n : ℝ) + 1) * besselCombined n y =
      (2 * (n : ℝ) - 3) * besselCombined (n - 1) y -
        (y ^ 2 / (2 * (n : ℝ) - 1)) * besselCombined (n - 2) y := by
  have hp := besselPosBranch_recurrence (by omega : 2 ≤ n) hy
  have hneg := besselNegBranch_recurrence (by omega : 2 ≤ n) hy
  have hs1 : (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ (n - 3) := by
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]; norm_num
  have hs2 : (-1 : ℝ) ^ (n - 2) = -((-1 : ℝ) ^ (n - 3)) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']; ring
  dsimp [besselCombined]
  rw [show n - 1 - 1 = n - 2 by omega, show n - 2 - 1 = n - 3 by omega]
  calc (2 * (n : ℝ) + 1) * ((-1 : ℝ) ^ (n - 1) * besselNegBranch n y * Real.sin y -
          besselPosBranch n y * Real.cos y)
      = (-1 : ℝ) ^ (n - 1) * ((2 * (n : ℝ) + 1) * besselNegBranch n y) * Real.sin y -
          ((2 * (n : ℝ) + 1) * besselPosBranch n y) * Real.cos y := by ring
    _ = (-1 : ℝ) ^ (n - 1) * (-(2 * (n : ℝ) - 3) * besselNegBranch (n - 1) y -
          (y ^ 2 / (2 * (n : ℝ) - 1)) * besselNegBranch (n - 2) y) * Real.sin y -
          ((2 * (n : ℝ) - 3) * besselPosBranch (n - 1) y -
            (y ^ 2 / (2 * (n : ℝ) - 1)) * besselPosBranch (n - 2) y) * Real.cos y := by
          rw [hneg, hp]
    _ = (2 * (n : ℝ) - 3) * ((-1 : ℝ) ^ (n - 2) * besselNegBranch (n - 1) y * Real.sin y -
          besselPosBranch (n - 1) y * Real.cos y) -
        (y ^ 2 / (2 * (n : ℝ) - 1)) *
          ((-1 : ℝ) ^ (n - 3) * besselNegBranch (n - 2) y * Real.sin y -
            besselPosBranch (n - 2) y * Real.cos y) := by
          rw [hs1, hs2]; ring

private lemma besselCombined_one {y : ℝ} (hy : 0 < y) : besselCombined 1 y = 0 := by
  dsimp [besselCombined, besselNegBranch, besselPosBranch]
  simp only [pow_zero, one_mul, Nat.cast_one]
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Real.besselJ_one_half hy, Real.besselJ_neg_one_half hy]
  ring

private lemma besselCombined_two {y : ℝ} (hy : 0 < y) : besselCombined 2 y = y ^ 2 / 15 := by
  have h1 : Real.besselJ (3 / 2) y = Real.besselJ (1 / 2) y / y - Real.besselJ (-1 / 2) y := by
    have h := Real.two_mul_self_mul_besselJ (1 / 2) y
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
    field_simp [hy.ne']; linarith
  have h2 : Real.besselJ (-3 / 2) y = -Real.besselJ (-1 / 2) y / y - Real.besselJ (1 / 2) y := by
    have h := Real.two_mul_self_mul_besselJ (-1 / 2) y
    rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
    field_simp [hy.ne']; linarith
  dsimp [besselCombined, besselNegBranch, besselPosBranch]
  rw [show (1 / 2 : ℝ) - 2 = -3 / 2 by norm_num, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
    h1, h2, Real.besselJ_one_half hy, Real.besselJ_neg_one_half hy]
  have hsqrt : Real.sqrt (Real.pi * y / 2) * Real.sqrt (2 / (Real.pi * y)) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi * y / 2 * (2 / (Real.pi * y)) = 1 by field_simp [Real.pi_ne_zero, hy.ne'],
      Real.sqrt_one]
  have hfac5 : (((2 * 2 + 1)! : ℕ) : ℝ) = 120 := by norm_num
  rw [hfac5, pow_one]
  calc (-1 : ℝ) * (Real.sqrt (Real.pi * y / 2) * ((2 : ℝ) / 120) * (2 * y) ^ 2 *
          (-(Real.sqrt (2 / (Real.pi * y)) * Real.cos y) / y -
            Real.sqrt (2 / (Real.pi * y)) * Real.sin y)) * Real.sin y -
        Real.sqrt (Real.pi * y / 2) * ((2 : ℝ) / 120) * (2 * y) ^ 2 *
          (Real.sqrt (2 / (Real.pi * y)) * Real.sin y / y -
            Real.sqrt (2 / (Real.pi * y)) * Real.cos y) * Real.cos y
      = (Real.sqrt (Real.pi * y / 2) * Real.sqrt (2 / (Real.pi * y))) *
          (y ^ 2 / 15) * (Real.sin y ^ 2 + Real.cos y ^ 2) := by
          field_simp [hy.ne']; ring
    _ = y ^ 2 / 15 := by
          rw [hsqrt, Real.sin_sq_add_cos_sq, mul_one, one_mul]

/-- General spherical Bessel closed form for $p_n(y^2)$ across all $y > 0$ and $n \ge 1$:
$$p_n(y^2) = \sqrt{\frac{\pi y}{2}} \frac{n!}{(2n + 1)!} (2y)^n
\left( (-1)^{n - 1} J_{1/2 - n}(y) \sin y - J_{n - 1/2}(y) \cos y \right).$$ -/
theorem partitionAsymptoticPoly_eq_besselJ_general {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    (partitionAsymptoticPoly n).eval (y ^ 2) =
      Real.sqrt (Real.pi * y / 2) * ((n ! : ℝ) / (((2 * n + 1)! : ℕ) : ℝ)) * (2 * y) ^ n *
        ((-1 : ℝ) ^ (n - 1) * Real.besselJ (1 / 2 - (n : ℝ)) y * Real.sin y -
          Real.besselJ ((n : ℝ) - 1 / 2) y * Real.cos y) := by
  have hmain : ∀ m : ℕ, 1 ≤ m →
      (partitionAsymptoticPoly m).eval (y ^ 2) = besselCombined m y := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases eq_or_ne m 1 with rfl | hm2
      · rw [partitionAsymptoticPoly_one, Polynomial.eval_zero, besselCombined_one hy]
      rcases eq_or_ne m 2 with rfl | hm3
      · rw [partitionAsymptoticPoly_two, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, besselCombined_two hy]
        ring
      have hm3' : 3 ≤ m := by omega
      have hrec1 := partitionAsymptoticPoly_recurrence hm3' (y ^ 2)
      have hrec2 := besselCombined_recurrence hm3' hy
      rw [ih (m - 1) (by omega) (by omega), ih (m - 2) (by omega) (by omega)] at hrec1
      exact mul_left_cancel₀ (by positivity : (2 * (m : ℝ) + 1) ≠ 0) (hrec1.trans hrec2.symm)
  have hres := hmain n hn
  dsimp [besselCombined, besselNegBranch, besselPosBranch] at hres
  rw [hres]
  ring

/-- Spherical Bessel evaluation of $p_n(\pi^2)$ for every $n \ge 1$:
$$p_n(\pi^2) = \frac{\pi}{\sqrt{2}} \frac{n!}{(2n + 1)!} (2\pi)^n J_{n - 1/2}(\pi).$$ -/
theorem partitionAsymptoticPoly_pi_sq_eq_besselJ {n : ℕ} (hn : 1 ≤ n) :
    (partitionAsymptoticPoly n).eval (Real.pi ^ 2) =
      (Real.pi / Real.sqrt 2) * ((n ! : ℝ) / (((2 * n + 1)! : ℕ) : ℝ)) * (2 * Real.pi) ^ n *
        Real.besselJ ((n : ℝ) - 1 / 2) Real.pi := by
  rw [partitionAsymptoticPoly_eq_besselJ_general hn Real.pi_pos, Real.sin_pi, mul_zero,
    Real.cos_pi, mul_neg_one, zero_sub, mul_neg]
  have hsqrt : Real.sqrt (Real.pi * Real.pi / 2) = Real.pi / Real.sqrt 2 := by
    rw [← sq, Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
  rw [hsqrt]
  ring

private lemma four_pow_mul_descFactorial_ratio {n k : ℕ} (hk : 2 * k + 2 ≤ n) :
    (4 : ℝ) ^ k * ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
        (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) =
      ∏ l ∈ Finset.Icc 1 k,
        (((2 * (n - k - 1 - l) : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ)) := by
  rw [descFactorial_ratio_eq_prod hk]
  have h2k : (2 : ℝ) ^ k = ∏ _l ∈ Finset.Icc 1 k, (2 : ℝ) := by simp
  rw [h2k, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  push_cast; ring

/-- Large-$n$ sinc limit for the rescaled asymptotic polynomials: for every $y \in \mathbb{R}$,
$$\lim_{n \to \infty} (4n^2 - 1) p_n(y^2) = y \sin y.$$ -/
theorem tendsto_four_mul_sq_sub_one_mul_partitionAsymptoticPoly (y : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (4 * (n : ℝ) ^ 2 - 1) * (partitionAsymptoticPoly n).eval (y ^ 2))
      Filter.atTop (𝓝 (y * Real.sin y)) := by
  let F : ℕ → ℕ → ℝ := fun n k ↦
    if k < n / 2 then
      (-4 : ℝ) ^ k * y ^ (2 * (k + 1)) / (((2 * k + 1)! : ℕ) : ℝ) *
        ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
          (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ))
    else 0
  let g : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ k * y ^ (2 * k + 2) / (((2 * k + 1)! : ℕ) : ℝ)
  let bound : ℕ → ℝ := fun k ↦
    |y| * (|y| ^ (2 * k + 1) / (((2 * k + 1)! : ℕ) : ℝ))
  have hbound_eq (k : ℕ) : bound k = y ^ (2 * k + 2) / (((2 * k + 1)! : ℕ) : ℝ) := by
    dsimp [bound]
    rw [← mul_div_assoc, ← pow_succ', show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul,
      pow_mul, sq_abs]
  have hev_eq : (fun n : ℕ ↦ (4 * (n : ℝ) ^ 2 - 1) * (partitionAsymptoticPoly n).eval (y ^ 2)) =ᶠ[
      Filter.atTop] fun n : ℕ ↦ ∑' k : ℕ, F n k := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h4n1 : (4 * (n : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
    rw [partitionAsymptoticPoly_def, Polynomial.eval_mul, Polynomial.eval_C,
      poly_eval_sum, ← mul_assoc, mul_one_div_cancel h4n1, one_mul]
    rw [tsum_eq_sum (s := Finset.range (n / 2)) (fun k hk ↦ by
      simp [F, Finset.mem_range.not.mp hk])]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      F, Finset.mem_range.mp hk, ↓reduceIte]
    rw [← pow_mul]
    ring
  have hg_sum : HasSum g (y * Real.sin y) := by
    refine ((Real.hasSum_sin y).mul_left y).congr_fun fun k ↦ ?_
    dsimp [g]; ring
  have hbound_sum : Summable bound :=
    ((Real.summable_pow_div_factorial |y|).comp_injective
      (fun _ _ (hab : 2 * _ + 1 = 2 * _ + 1) ↦ by omega)).mul_left |y|
  have hF_le : ∀ n k : ℕ, ‖F n k‖ ≤ bound k := by
    intro n k
    by_cases hk : k < n / 2
    · simp only [F, ite_eq_left hk, Real.norm_eq_abs]
      rw [hbound_eq k]
      have hratio_le :
          (4 : ℝ) ^ k * ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
              (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ)) ≤ 1 := by
        rw [four_pow_mul_descFactorial_ratio (by omega)]
        refine Finset.prod_le_one₀ (fun l _ ↦ by positivity) fun l hl ↦ ?_
        have hl' := Finset.mem_Icc.mp hl
        have hle : ((2 * (n - k - 1 - l) : ℕ) : ℝ) ≤ ((2 * n - 1 - 2 * l : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * (n - k - 1 - l) ≤ 2 * n - 1 - 2 * l)
        exact div_le_one_of_le₀ hle (by positivity)
      have h4pow : (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 : ℝ) ^ k := by
        rw [show (-4 : ℝ) = (-1 : ℝ) * 4 by norm_num, mul_pow]
      rw [h4pow]
      have habs :
          |(-1 : ℝ) ^ k * (4 : ℝ) ^ k * y ^ (2 * (k + 1)) / (((2 * k + 1)! : ℕ) : ℝ) *
              ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
                (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ))| =
            (y ^ (2 * k + 2) / (((2 * k + 1)! : ℕ) : ℝ)) *
              ((4 : ℝ) ^ k * ((((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
                (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ))) := by
        have hy_even : 0 ≤ y ^ (2 * k + 2) := by
          rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; positivity
        rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ k),
          show 2 * (k + 1) = 2 * k + 2 by omega, abs_of_nonneg hy_even,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((2 * k + 1)! : ℕ) : ℝ)),
          abs_of_nonneg (by positivity :
            (0 : ℝ) ≤ (((n - 2).descFactorial (2 * k) : ℕ) : ℝ) /
              (((2 * n - 3).descFactorial (2 * k) : ℕ) : ℝ))]
        ring
      rw [habs]
      have hy2 : 0 ≤ y ^ (2 * k + 2) / (((2 * k + 1)! : ℕ) : ℝ) := by
        rw [← hbound_eq k]; dsimp [bound]; positivity
      exact mul_le_of_le_one_right hy2 hratio_le
    · simp only [F, ite_eq_right hk, norm_zero]
      dsimp [bound]; positivity
  have hF_lim : ∀ k : ℕ, Filter.Tendsto (fun n : ℕ ↦ F n k) Filter.atTop (𝓝 (g k)) := by
    intro k
    have hev : (fun n : ℕ ↦ F n k) =ᶠ[Filter.atTop] fun n : ℕ ↦
        g k * ∏ l ∈ Finset.Icc 1 k,
          (((2 * (n - k - 1 - l) : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (2 * k + 2)] with n hn
      have hk_lt : k < n / 2 := by omega
      dsimp [F, g]
      rw [ite_eq_left hk_lt]
      have h4pow : (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 : ℝ) ^ k := by
        rw [show (-4 : ℝ) = (-1 : ℝ) * 4 by norm_num, mul_pow]
      rw [← four_pow_mul_descFactorial_ratio hn, h4pow, show 2 * (k + 1) = 2 * k + 2 by omega]
      ring
    refine Filter.Tendsto.congr' hev.symm ?_
    have hprod_lim :
        Filter.Tendsto (fun n : ℕ ↦ ∏ l ∈ Finset.Icc 1 k,
          (((2 * (n - k - 1 - l) : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ)))
          Filter.atTop (𝓝 (∏ _l ∈ Finset.Icc 1 k, (1 : ℝ))) := by
      refine tendsto_finsetProd (Finset.Icc 1 k) fun l hl ↦ ?_
      have hl' := Finset.mem_Icc.mp hl
      have hev_l : (fun n : ℕ ↦
          (((2 * (n - k - 1 - l) : ℕ) : ℝ) / ((2 * n - 1 - 2 * l : ℕ) : ℝ))) =ᶠ[Filter.atTop]
          fun n : ℕ ↦ (1 - ((k + 1 + l : ℕ) : ℝ) / (n : ℝ)) /
            (1 - ((2 * l + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) := by
        filter_upwards [Filter.eventually_ge_atTop (2 * k + 2)] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hc_top : ((2 * (n - k - 1 - l) : ℕ) : ℝ) =
            (1 - ((k + 1 + l : ℕ) : ℝ) / (n : ℝ)) * (2 * (n : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
            Nat.cast_sub (by omega)]
          push_cast; field_simp [hn_ne]; ring
        have hc_bot : ((2 * n - 1 - 2 * l : ℕ) : ℝ) =
            (1 - ((2 * l + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) * (2 * (n : ℝ)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; field_simp [hn_ne]; ring
        rw [hc_top, hc_bot, mul_div_mul_right _ _ (mul_ne_zero two_ne_zero hn_ne)]
      refine Filter.Tendsto.congr' hev_l.symm ?_
      have htop : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((k + 1 + l : ℕ) : ℝ) / (n : ℝ))
          Filter.atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hbot : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((2 * l + 1 : ℕ) : ℝ) / (2 * (n : ℝ)))
          Filter.atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
      simpa [Pi.div_def] using htop.div hbot (by norm_num)
    rw [Finset.prod_const_one] at hprod_lim
    simpa using tendsto_const_nhds.mul hprod_lim
  exact (hg_sum.tsum_eq ▸
    tendsto_tsum_of_dominated_convergence hbound_sum hF_lim
      (Filter.Eventually.of_forall hF_le)).congr' hev_eq.symm

/-- Large-$n$ limit of the terminating generalized hypergeometric polynomial
${}_2F_3\left(\frac{2-n}{2}, \frac{3-n}{2}; \frac{3}{2}, \frac{3-2n}{2}, 2-n; -x\right)$ to
$\mathrm{sinc}(\sqrt{x})$ for every $x \ge 0$. -/
theorem tendsto_terminatingGeneralized_two_three_sinc {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto
      (fun n : ℕ ↦ Hypergeometric.terminatingGeneralized (n / 2 - 1)
        ![((2 : ℝ) - n) / 2, ((3 : ℝ) - n) / 2]
        ![(3 : ℝ) / 2, ((3 : ℝ) - 2 * n) / 2, (2 : ℝ) - n] (-x))
      Filter.atTop (𝓝 (Real.sinc (Real.sqrt x))) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [neg_zero, Hypergeometric.terminatingGeneralized_zero_arg, Real.sqrt_zero,
      Real.sinc_zero]
    exact tendsto_const_nhds
  · set y := Real.sqrt x
    have hy : 0 < y := Real.sqrt_pos.mpr hx_pos
    have hy2 : y ^ 2 = x := Real.sq_sqrt hx
    have hlim := (tendsto_four_mul_sq_sub_one_mul_partitionAsymptoticPoly y).div_const x
    have hval : y * Real.sin y / x = Real.sinc y := by
      rw [← hy2, Real.sinc_of_ne_zero hy.ne']
      field_simp [hy.ne']
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h4n1 : (4 * (n : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
    have hx_ne : x ≠ 0 := hx_pos.ne'
    rw [hy2, partitionAsymptoticPoly_eq_terminatingGeneralized hn x]
    field_simp [h4n1, hx_ne]

/-- Large-$n$ limit of the terminating generalized hypergeometric polynomial
${}_2F_3\left(\frac{2-n}{2}, \frac{3-n}{2}; \frac{3}{2}, \frac{3-2n}{2}, 2-n; -x\right)$ to
$\frac{\sin(\sqrt{x})}{\sqrt{x}}$ for every $x > 0$. -/
theorem tendsto_terminatingGeneralized_two_three_sin_div_sqrt {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto
      (fun n : ℕ ↦ Hypergeometric.terminatingGeneralized (n / 2 - 1)
        ![((2 : ℝ) - n) / 2, ((3 : ℝ) - n) / 2]
        ![(3 : ℝ) / 2, ((3 : ℝ) - 2 * n) / 2, (2 : ℝ) - n] (-x))
      Filter.atTop (𝓝 (Real.sin (Real.sqrt x) / Real.sqrt x)) := by
  rw [← Real.sinc_of_ne_zero (Real.sqrt_pos.mpr hx).ne']
  exact tendsto_terminatingGeneralized_two_three_sinc hx.le

/-- Strict positivity $J_{n - 1/2}(\pi) > 0$ for every $n \ge 2$. -/
theorem besselJ_nat_sub_half_pi_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.besselJ ((n : ℝ) - 1 / 2) Real.pi := by
  have hnu : (-1 / 2 : ℝ) < (n : ℝ) - 1 / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Real.besselJ_eq_poisson_integral hnu Real.pi_pos]
  have hpref : 0 < (Real.pi / 2) ^ ((n : ℝ) - 1 / 2) /
      (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) - 1 / 2 + 1 / 2)) := by
    have hG : 0 < Real.Gamma ((n : ℝ) - 1 / 2 + 1 / 2) :=
      Real.Gamma_pos_of_pos (by linarith)
    positivity
  refine mul_pos hpref ?_
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (n - 1) * Real.cos (Real.pi * t)
  have hf_eq :
      (fun t : ℝ ↦ (1 - t ^ 2) ^ ((n : ℝ) - 1 / 2 - 1 / 2) * Real.cos (Real.pi * t)) = f := by
    ext t
    have hn1 : (n : ℝ) - 1 / 2 - 1 / 2 = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    dsimp [f]
    rw [hn1, Real.rpow_natCast]
  rw [hf_eq]
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    (by fun_prop : Continuous f).intervalIntegrable a b
  have hsym : (∫ t in (-1 : ℝ)..0, f t) = ∫ t in (0 : ℝ)..1, f t := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f).symm
    rw [neg_zero] at h
    rw [h]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [f]; rw [neg_sq, mul_neg, Real.cos_neg]
  have hsplit1 : (∫ t in (-1 : ℝ)..1, f t) = 2 * ∫ t in (0 : ℝ)..1, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int (-1) 0) (hf_int 0 1), hsym,
      two_mul]
  have hsplit2 : (∫ t in (0 : ℝ)..1, f t) =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t) + ∫ t in (1 / 2 : ℝ)..1, f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hf_int 0 (1 / 2))
      (hf_int (1 / 2) 1)).symm
  have hfold : (∫ t in (1 / 2 : ℝ)..1, f t) =
      ∫ u in (0 : ℝ)..(1 / 2 : ℝ),
        -((1 - (1 - u) ^ 2) ^ (n - 1) * Real.cos (Real.pi * u)) := by
    have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1 / 2) f 1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [f]
    rw [show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, Real.cos_pi_sub]
    ring
  let g : ℝ → ℝ := fun u ↦
    ((1 - u ^ 2) ^ (n - 1) - (1 - (1 - u) ^ 2) ^ (n - 1)) * Real.cos (Real.pi * u)
  have hcomb : (∫ t in (0 : ℝ)..1, f t) = ∫ u in (0 : ℝ)..(1 / 2 : ℝ), g u := by
    rw [hsplit2, hfold, ← intervalIntegral.integral_add (hf_int 0 (1 / 2))
      ((by fun_prop : Continuous fun u : ℝ ↦
        -((1 - (1 - u) ^ 2) ^ (n - 1) * Real.cos (Real.pi * u))).intervalIntegrable 0 (1 / 2))]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [f, g]; ring
  rw [hsplit1, hcomb]
  refine mul_pos two_pos ?_
  have hg_cont : Continuous g := by fun_prop
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 2) hg_cont.continuousOn
    (fun u hu ↦ ?_) ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
  · have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u ≤ 1 / 2 := hu.2
    have hcos : 0 ≤ Real.cos (Real.pi * u) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hbase0 : 0 ≤ 1 - (1 - u) ^ 2 := by nlinarith
    have hbase_le : 1 - (1 - u) ^ 2 ≤ 1 - u ^ 2 := by nlinarith
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hbase0 hbase_le (n - 1))) hcos
  · have hcos : 0 < Real.cos (Real.pi * (1 / 4 : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hbase0 : (0 : ℝ) ≤ 1 - (1 - 1 / 4 : ℝ) ^ 2 := by norm_num
    have hbase_lt : (1 : ℝ) - (1 - 1 / 4 : ℝ) ^ 2 < 1 - (1 / 4 : ℝ) ^ 2 := by norm_num
    exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hbase_lt hbase0 (by omega : n - 1 ≠ 0))) hcos

/-- Strict positivity $p_n(\pi^2) > 0$ for every $n \ge 2$. -/
theorem partitionAsymptoticPoly_pi_sq_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (partitionAsymptoticPoly n).eval (Real.pi ^ 2) := by
  rw [partitionAsymptoticPoly_pi_sq_eq_besselJ (by omega)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hbes := besselJ_nat_sub_half_pi_pos hn
  positivity

/-- Strict monotonic decrease $p_{n_2}(\pi^2) < p_{n_1}(\pi^2)$ for all $2 \le n_1 < n_2$. -/
theorem partitionAsymptoticPoly_pi_sq_strictAntiOn :
    StrictAntiOn (fun n : ℕ ↦ (partitionAsymptoticPoly n).eval (Real.pi ^ 2)) {n | 2 ≤ n} := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (partitionAsymptoticPoly (n + 1)).eval (Real.pi ^ 2) <
        (partitionAsymptoticPoly n).eval (Real.pi ^ 2) := by
    intro n hn
    have hrec := partitionAsymptoticPoly_recurrence (by omega : 3 ≤ n + 1) (Real.pi ^ 2)
    rw [Nat.add_sub_cancel] at hrec
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h2n3 : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hpn_pos := partitionAsymptoticPoly_pi_sq_pos hn
    have hrem_nn : 0 ≤ (Real.pi ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) - 1)) *
        (partitionAsymptoticPoly (n + 1 - 2)).eval (Real.pi ^ 2) := by
      rcases eq_or_ne n 2 with rfl | hn3
      · simp [partitionAsymptoticPoly_one]
      · have hpn2 := partitionAsymptoticPoly_pi_sq_pos (by omega : 2 ≤ n + 1 - 2)
        have hden : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        positivity
    have hlt1 : (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (partitionAsymptoticPoly (n + 1)).eval (Real.pi ^ 2) ≤
        (2 * ((n + 1 : ℕ) : ℝ) - 3) * (partitionAsymptoticPoly n).eval (Real.pi ^ 2) := by
      linarith
    have hlt2 : (2 * ((n + 1 : ℕ) : ℝ) - 3) * (partitionAsymptoticPoly n).eval (Real.pi ^ 2) <
        (2 * ((n + 1 : ℕ) : ℝ) + 1) * (partitionAsymptoticPoly n).eval (Real.pi ^ 2) := by
      have h4 : (2 * ((n + 1 : ℕ) : ℝ) - 3) < (2 * ((n + 1 : ℕ) : ℝ) + 1) := by linarith
      exact mul_lt_mul_of_pos_right h4 hpn_pos
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hlt1 hlt2) h2n3.le
  intro a ha b hb hab
  have ha2 : 2 ≤ a := ha
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  clear hb hab
  induction d with
  | zero => exact hstep a ha2
  | succ r ih =>
    rw [show a + (r + 1 + 1) = (a + (r + 1)) + 1 by omega]
    exact (hstep (a + (r + 1)) (by omega)).trans ih

/-- Strict unit upper bound $p_n(\pi^2) < 1$ for every $n \ge 2$. -/
theorem partitionAsymptoticPoly_pi_sq_lt_one {n : ℕ} (hn : 2 ≤ n) :
    (partitionAsymptoticPoly n).eval (Real.pi ^ 2) < 1 := by
  have hp2 : (partitionAsymptoticPoly 2).eval (Real.pi ^ 2) < 1 := by
    rw [partitionAsymptoticPoly_two, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  rcases eq_or_ne n 2 with rfl | hn3
  · exact hp2
  · exact (partitionAsymptoticPoly_pi_sq_strictAntiOn (by decide : 2 ∈ {m | 2 ≤ m})
      hn (by omega : 2 < n)).trans hp2

end Papers.arxiv_2502_09633
