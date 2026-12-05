module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat,
"Powers of the arcsine and infinite classes of series involving central binomial coefficients",
arXiv:2511.18032 (v1), https://arxiv.org/abs/2511.18032. Original paper copyright (c) 2025
Karl Dilcher, Christophe Vignat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2511_18032.DifferentialOperator

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2511_18032.PowerSeriesTransform

/-!
# Second-Power Arcsine Moments and Central-Binomial Series

This module formalizes Section 5 of Dilcher and Vignat (`arXiv:2511.18032v1`) on
the second power $f(x) = (\arcsin x)^2$. Specifically, we establish:

1. The closed-form evaluation of the second-power moment integral
   $$I_\nu^{(2)}(x) = \int_0^x t^\nu (\arcsin t)^2\,dt$$
   for all $\nu \in \mathbb{N}$ and $|x| \le 1$ in terms of the auxiliary polynomials
   $f_\nu^{(2)} = f_\nu^{(1)}$, $g_\nu^{(2)} = 2 g_\nu^{(1)}$, and $h_\nu^{(2)}$.
2. Infinite central-binomial series evaluations for
   $$\sum_{k=1}^\infty \frac{(2x)^{2k}}{\binom{2k}{k} k (2k + n)}$$
   for all even $n \ge 0$ and odd $n \ge 1$ on $|x| \le 1$, $x \ne 0$, extending from $|x| < 1$ to
   the boundary $x = \pm 1$ via uniform convergence on $[-1, 1]$.
3. Specializations at $x = 1$ yielding closed-form representations involving $\pi^2$ and $\pi$,
   tail-series identities for $\pi^2$ and $\pi$, explicit evaluations at $x = 1 / 2$ for
   $n = 0, 2, 4, 6$, and power-series tail identities on $(-1, 1)$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2511_18032`.

* `arcsinMoment2`, `arcsinMomentF2`, `arcsinMomentG2`, `arcsinMomentH2`: second-power moment
  integral $I_\nu^{(2)}(x)$ and auxiliary polynomials $f_\nu^{(2)}$, $g_\nu^{(2)}$, $h_\nu^{(2)}$.
* `hasDerivAt_arcsinMomentH2`, `differentiable_arcsinMomentH2`, `continuous_arcsinMomentH2`:
  derivative $(h_\nu^{(2)})' = -g_\nu^{(2)}$ and regularity of $h_\nu^{(2)}$.
* `arcsinMoment2_eq`: closed-form formula for $I_\nu^{(2)}(x)$ when $|x| \le 1$.
* `hasSum_two_mul_pow_div_centralBinom_even`, `tsum_two_mul_pow_div_centralBinom_even`,
  `hasSum_two_mul_pow_div_centralBinom_odd`, `tsum_two_mul_pow_div_centralBinom_odd`:
  series evaluations for even and odd $n$ on $|x| \le 1$, $x \ne 0$.
* `hasSum_four_pow_div_centralBinom_even`, `tsum_four_pow_div_centralBinom_even`,
  `hasSum_four_pow_div_centralBinom_odd`, `tsum_four_pow_div_centralBinom_odd`:
  specializations at $x = 1$.
* `four_pow_div_centralBinom_mul_tsum_eq_pi_sq_sub_tail`,
  `odd_centralBinom_div_four_pow_mul_tsum_eq_pi_sub_tail`: tail-series identities for $\pi^2$
  and $\pi$ deduced at $x = 1$.
* `tsum_inv_centralBinom_mul_two_mul`, `tsum_inv_centralBinom_mul_two_mul_add_two`,
  `tsum_inv_centralBinom_mul_two_mul_add_four`, `tsum_inv_centralBinom_mul_two_mul_add_six`:
  explicit evaluations at $x = 1 / 2$ for $n = 0, 2, 4, 6$.
* `tsum_two_mul_pow_even_eq_tail_sub_tail`, `odd_centralBinom_mul_tsum_pow_odd_eq_tail_sub_tail`:
  repaired power-series tail identities for $|x| < 1$ and $n \in \mathbb{N}$, accompanied by
  concrete counterexamples `not_printed_eq_4_18`, `not_printed_eq_4_20_at_one_one_half`, and
  `not_printed_eq_4_21_at_one_one_half` to the literal printed formulas.

## Source correspondence

* Section 5, eq. `(4.1)` — `arcsinMoment2`, `arcsinMoment2_def`,
  `arcsinMoment2_zero_right`.
* Lemma 5.1, eqs. `(4.2)`–`(4.7)` — `arcsinMomentF2`, `arcsinMomentG2`,
  `arcsinMomentH2`, `hasDerivAt_arcsinMomentH2`, `arcsinMoment2_eq`.
* Theorem 5.2, eqs. `(4.12)`–`(4.13)` —
  `hasSum_two_mul_pow_div_centralBinom_even`, `tsum_two_mul_pow_div_centralBinom_even`,
  `hasSum_two_mul_pow_div_centralBinom_odd`, `tsum_two_mul_pow_div_centralBinom_odd`.
* Corollary 5.3, eqs. `(4.14)`–`(4.15)` —
  `hasSum_four_pow_div_centralBinom_even`, `tsum_four_pow_div_centralBinom_even`,
  `hasSum_four_pow_div_centralBinom_odd`, `tsum_four_pow_div_centralBinom_odd`.
* Corollary 5.4, eqs. `(4.18)`–`(4.19)` —
  `hasSum_four_pow_div_centralBinom_mul_add`,
  `four_pow_div_centralBinom_mul_tsum_eq_pi_sq_sub_tail`, `not_printed_eq_4_18`,
  `hasSum_four_pow_div_centralBinom_two_mul_add_odd`,
  `odd_centralBinom_div_four_pow_mul_tsum_eq_pi_sub_tail`.
* Corollary 5.5 — `hasSum_inv_centralBinom_mul_two_mul`,
  `tsum_inv_centralBinom_mul_two_mul`, `hasSum_inv_centralBinom_mul_two_mul_add_two`,
  `tsum_inv_centralBinom_mul_two_mul_add_two`, `hasSum_inv_centralBinom_mul_two_mul_add_four`,
  `tsum_inv_centralBinom_mul_two_mul_add_four`, `hasSum_inv_centralBinom_mul_two_mul_add_six`,
  `tsum_inv_centralBinom_mul_two_mul_add_six`.
* Corollary 5.6, eqs. `(4.20)`–`(4.21)` —
  `hasSum_two_mul_pow_even_eq_tail_sub_tail`, `tsum_two_mul_pow_even_eq_tail_sub_tail`,
  `not_printed_eq_4_20_at_one_one_half`, `hasSum_odd_centralBinom_mul_pow_odd_eq_tail_sub_tail`,
  `odd_centralBinom_mul_tsum_pow_odd_eq_tail_sub_tail`, `not_printed_eq_4_21_at_one_one_half`.

## Formalization Notes

* **Sign in `(4.18)`**: Combining `(4.14)` at $2n$ with
  $\sum_{j=1}^\infty 4^j / (\binom{2j}{j} j^2) = 2(\arcsin 1)^2 = \pi^2 / 2$ gives
  $\pi^2 / 2 + (\pi^2 / 2 - \sum_{j=n+1}^\infty 4^j / (\binom{2j}{j} j^2)) =
  \pi^2 - \sum_{j=n+1}^\infty 4^j / (\binom{2j}{j} j^2)$ rather than the printed `$+$` sign on the
  right-hand side. We formalize the corrected subtraction identity in
  `four_pow_div_centralBinom_mul_tsum_eq_pi_sq_sub_tail` and record that the printed sign does not
  hold for any $n \in \mathbb{N}$ in `not_printed_eq_4_18`.
* **Omitted tail sum in `(4.20)`**: Substituting `(3.15)` and `(1.1)` into
  `(4.12)` at $2n$ leaves an additional tail term
  $-\frac{1}{2}\binom{2n}{n}\sum_{j=n+1}^\infty \frac{(2x)^{2j}}{\binom{2j}{j} j^2}$ on the
  right-hand side, which is omitted in printed `(4.20)`. We formalize the complete identity in
  `tsum_two_mul_pow_even_eq_tail_sub_tail` and verify at $n = 1$, $x = 1 / 2$ that the literal
  printed formula does not hold (`not_printed_eq_4_20_at_one_one_half`).
* **Denominator factor in `(4.21)`**: In printed `(4.21)`, the left-hand side
  writes $\binom{2j}{j}$ inside the $k$-sum in place of $\binom{2k}{k} k$. We formalize the
  corrected identity with denominator $\binom{2k}{k} k$ in
  `odd_centralBinom_mul_tsum_pow_odd_eq_tail_sub_tail` and verify at $n = 1$, $x = 1 / 2$ that
  replacing $\binom{2j}{j}$ by $\binom{2k}{k}$ alone (without the factor $k$) still disagrees with
  the right-hand side (`not_printed_eq_4_21_at_one_one_half`).
-/

public section

namespace Papers.arxiv_2511_18032

open Filter Finset Real
open scoped Topology

/-! ### Second-power moment integral and auxiliary polynomials -/

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, Finset.sum_range_succ]

private lemma centralBinom_cast_pos (n : ℕ) : (0 : ℝ) < ((2 * n).choose n : ℝ) := by
  exact_mod_cast Nat.centralBinom_pos n

private lemma centralBinom_cast_succ_mul (j : ℕ) :
    ((j : ℝ) + 1) * ((2 * (j + 1)).choose (j + 1) : ℝ) =
      2 * (2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ j
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast h

/-- The second-power arcsine moment integral
$I_\nu^{(2)}(x) = \int_0^x t^\nu (\arcsin t)^2\,dt$. -/
noncomputable def arcsinMoment2 (ν : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t ^ ν * Real.arcsin t ^ 2

/-- Explicit integral unfolding of `Papers.arxiv_2511_18032.arcsinMoment2`. -/
theorem arcsinMoment2_def (ν : ℕ) (x : ℝ) :
    arcsinMoment2 ν x = ∫ t in (0 : ℝ)..x, t ^ ν * Real.arcsin t ^ 2 := by
  rfl

@[simp, grind =]
theorem arcsinMoment2_zero_right (ν : ℕ) : arcsinMoment2 ν 0 = 0 := by
  simp [arcsinMoment2]

/-- The polynomial factor $f_\nu^{(2)}(x) = f_\nu^{(1)}(x)$ multiplying $(\arcsin x)^2$ in the
closed form of $I_\nu^{(2)}(x)$. -/
noncomputable def arcsinMomentF2 (ν : ℕ) (x : ℝ) : ℝ :=
  arcsinMomentF1 ν x

/-- Explicit unfolding of `Papers.arxiv_2511_18032.arcsinMomentF2`. -/
theorem arcsinMomentF2_def (ν : ℕ) (x : ℝ) :
    arcsinMomentF2 ν x = arcsinMomentF1 ν x := by
  rfl

@[simp, grind =]
theorem arcsinMomentF2_eq_arcsinMomentF1 (ν : ℕ) (x : ℝ) :
    arcsinMomentF2 ν x = arcsinMomentF1 ν x := by
  rfl

/-- The polynomial factor $g_\nu^{(2)}(x) = 2 g_\nu^{(1)}(x)$ multiplying $\sqrt{1 - x^2}\arcsin x$
in the closed form of $I_\nu^{(2)}(x)$. -/
noncomputable def arcsinMomentG2 (ν : ℕ) (x : ℝ) : ℝ :=
  2 * arcsinMomentG1 ν x

/-- Explicit unfolding of `Papers.arxiv_2511_18032.arcsinMomentG2`. -/
theorem arcsinMomentG2_def (ν : ℕ) (x : ℝ) :
    arcsinMomentG2 ν x = 2 * arcsinMomentG1 ν x := by
  rfl

@[simp, grind =]
theorem arcsinMomentG2_eq_two_mul_arcsinMomentG1 (ν : ℕ) (x : ℝ) :
    arcsinMomentG2 ν x = 2 * arcsinMomentG1 ν x := by
  rfl

/-- The polynomial term $h_\nu^{(2)}(x)$ in the closed form of $I_\nu^{(2)}(x)$, defined by finite
central-binomial sums according to the parity of $\nu$. -/
noncomputable def arcsinMomentH2 (ν : ℕ) (x : ℝ) : ℝ :=
  if ν % 2 = 0 then
    (let ℓ := ν / 2;
    -4 ^ (ℓ + 1) / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
      ∑ j ∈ Finset.range (ℓ + 1),
        ((2 * j).choose j : ℝ) * ((x / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)))
  else
    (let ℓ := ν / 2;
    -((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
      ∑ j ∈ Finset.Icc 1 (ℓ + 1),
        (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2))

/-- Explicit conditional unfolding of `Papers.arxiv_2511_18032.arcsinMomentH2`. -/
theorem arcsinMomentH2_def (ν : ℕ) (x : ℝ) :
    arcsinMomentH2 ν x =
      if ν % 2 = 0 then
        (let ℓ := ν / 2;
        -4 ^ (ℓ + 1) / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
          ∑ j ∈ Finset.range (ℓ + 1),
            ((2 * j).choose j : ℝ) * ((x / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)))
      else
        (let ℓ := ν / 2;
        -((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
          ∑ j ∈ Finset.Icc 1 (ℓ + 1),
            (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) := by
  rfl

/-- Even-index evaluation of $h_{2\ell}^{(2)}(x)$. -/
@[simp, grind =]
theorem arcsinMomentH2_two_mul (ℓ : ℕ) (x : ℝ) :
    arcsinMomentH2 (2 * ℓ) x =
      -4 ^ (ℓ + 1) / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
        ∑ j ∈ Finset.range (ℓ + 1),
          ((2 * j).choose j : ℝ) * ((x / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
  simp [arcsinMomentH2]

/-- Odd-index evaluation of $h_{2\ell + 1}^{(2)}(x)$. -/
@[simp, grind =]
theorem arcsinMomentH2_two_mul_add_one (ℓ : ℕ) (x : ℝ) :
    arcsinMomentH2 (2 * ℓ + 1) x =
      -((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
        ∑ j ∈ Finset.Icc 1 (ℓ + 1),
          (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2) := by
  have hmod : (2 * ℓ + 1) % 2 = 1 := by omega
  have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
  simp [arcsinMomentH2, hmod, hdiv]

@[simp, grind =]
theorem arcsinMomentH2_zero_right (ν : ℕ) : arcsinMomentH2 ν 0 = 0 := by
  rcases ν.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · simp [arcsinMomentH2_two_mul]
  · rw [arcsinMomentH2_two_mul_add_one]
    have hsum : (∑ j ∈ Finset.Icc 1 (ℓ + 1),
        (2 * (0 : ℝ)) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        simp [zero_pow (by omega : 2 * j ≠ 0)]
    rw [hsum, mul_zero]

/-- For every $\nu \in \mathbb{N}$ and $x \in \mathbb{R}$, $h_\nu^{(2)}$ has derivative
$-g_\nu^{(2)}(x)$ at $x$. -/
theorem hasDerivAt_arcsinMomentH2 (ν : ℕ) (x : ℝ) :
    HasDerivAt (arcsinMomentH2 ν) (-arcsinMomentG2 ν x) x := by
  rcases ν.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · have heq : arcsinMomentH2 (2 * ℓ) = fun y : ℝ ↦
        -4 ^ (ℓ + 1) / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
          ∑ j ∈ Finset.range (ℓ + 1),
            ((2 * j).choose j : ℝ) * ((y / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) :=
      funext (arcsinMomentH2_two_mul ℓ)
    rw [heq, arcsinMomentG2_eq_two_mul_arcsinMomentG1, arcsinMomentG1_two_mul]
    have hsum : HasDerivAt
        (fun y : ℝ ↦ ∑ j ∈ Finset.range (ℓ + 1),
          ((2 * j).choose j : ℝ) * ((y / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)))
        (∑ j ∈ Finset.range (ℓ + 1),
          ((2 * j).choose j : ℝ) * ((1 / 2 : ℝ) * (x / 2) ^ (2 * j))) x := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hp : HasDerivAt (fun y : ℝ ↦ (y / 2) ^ (2 * j + 1))
          (((2 * j + 1 : ℕ) : ℝ) * (x / 2) ^ (2 * j) * (1 / 2)) x := by
        simpa using ((hasDerivAt_id' x).div_const (2 : ℝ)).fun_pow (2 * j + 1)
      have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      refine ((hp.div_const (2 * (j : ℝ) + 1)).const_mul (((2 * j).choose j : ℝ))).congr_deriv ?_
      push_cast; field_simp [h2j1]
    have hsum_eq : (∑ j ∈ Finset.range (ℓ + 1),
        ((2 * j).choose j : ℝ) * ((1 / 2 : ℝ) * (x / 2) ^ (2 * j))) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (ℓ + 1), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine (hsum.const_mul
      (-4 ^ (ℓ + 1) / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)))).congr_deriv ?_
    rw [hsum_eq, pow_succ (4 : ℝ) ℓ]; ring
  · have heq : arcsinMomentH2 (2 * ℓ + 1) = fun y : ℝ ↦
        -((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
          ∑ j ∈ Finset.range (ℓ + 1),
            (2 * y) ^ (2 * (j + 1)) /
              (((2 * (j + 1)).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2) := by
      ext y; rw [arcsinMomentH2_two_mul_add_one, sum_Icc_one_eq_sum_range]
    rw [heq, arcsinMomentG2_eq_two_mul_arcsinMomentG1, arcsinMomentG1_two_mul_add_one]
    have hsum : HasDerivAt
        (fun y : ℝ ↦ ∑ j ∈ Finset.range (ℓ + 1),
          (2 * y) ^ (2 * (j + 1)) /
            (((2 * (j + 1)).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2))
        (∑ j ∈ Finset.range (ℓ + 1),
          2 * ((2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)))) x := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hp : HasDerivAt (fun y : ℝ ↦ (2 * y) ^ (2 * (j + 1)))
          (((2 * (j + 1) : ℕ) : ℝ) * (2 * x) ^ (2 * j + 1) * 2) x := by
        have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        simpa [hsub] using ((hasDerivAt_id' x).const_mul (2 : ℝ)).fun_pow (2 * (j + 1))
      refine (hp.div_const
        (((2 * (j + 1)).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2)).congr_deriv ?_
      have hrel := centralBinom_cast_succ_mul j
      have hden : ((2 * (j + 1)).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2 =
          2 * (2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ) * ((j : ℝ) + 1) := by
        push_cast; linear_combination ((j : ℝ) + 1) * hrel
      have hc0 : ((2 * j).choose j : ℝ) ≠ 0 := (centralBinom_cast_pos j).ne'
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      rw [hden]
      push_cast
      field_simp [hc0, hj1, h2j1]
    refine (hsum.const_mul
      (-((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)))).congr_deriv ?_
    rw [← Finset.mul_sum]; ring

/-- The polynomial $h_\nu^{(2)}$ is differentiable on all of $\mathbb{R}$. -/
theorem differentiable_arcsinMomentH2 (ν : ℕ) : Differentiable ℝ (arcsinMomentH2 ν) :=
  fun x ↦ (hasDerivAt_arcsinMomentH2 ν x).differentiableAt

/-- The polynomial $h_\nu^{(2)}$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_arcsinMomentH2 (ν : ℕ) : Continuous (arcsinMomentH2 ν) :=
  (differentiable_arcsinMomentH2 ν).continuous

/-- Closed-form evaluation of the second-power arcsine moment integral
$I_\nu^{(2)}(x) = \int_0^x t^\nu (\arcsin t)^2\,dt$ for all $\nu \in \mathbb{N}$ and $|x| \le 1$. -/
theorem arcsinMoment2_eq (ν : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    arcsinMoment2 ν x =
      1 / ((ν : ℝ) + 1) *
        (arcsinMomentF2 ν x * Real.arcsin x ^ 2 +
          arcsinMomentG2 ν x * √(1 - x ^ 2) * Real.arcsin x +
          arcsinMomentH2 ν x) := by
  let R : ℝ → ℝ := fun t ↦
    1 / ((ν : ℝ) + 1) * (arcsinMomentF2 ν t * Real.arcsin t ^ 2 +
      arcsinMomentG2 ν t * √(1 - t ^ 2) * Real.arcsin t + arcsinMomentH2 ν t)
  have hF_cont : Continuous (arcsinMomentF2 ν) := (differentiable_arcsinMomentF1 ν).continuous
  have hG_cont : Continuous (arcsinMomentG2 ν) := continuous_const.mul (continuous_arcsinMomentG1 ν)
  have hH_cont : Continuous (arcsinMomentH2 ν) := continuous_arcsinMomentH2 ν
  have hR_cont : Continuous R := by unfold R; fun_prop
  have hR_zero : R 0 = 0 := by simp [R]
  have hx' := abs_le.mp hx
  have hR_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) x) (max (0 : ℝ) x),
      HasDerivAt R (t ^ ν * Real.arcsin t ^ 2) t := by
    intro t ht
    have ht1 : -1 < t := lt_of_le_of_lt (le_min (by norm_num) hx'.1) ht.1
    have ht2 : t < 1 := lt_of_lt_of_le ht.2 (max_le (by norm_num) hx'.2)
    have hpos : 0 < 1 - t ^ 2 := by nlinarith
    have hs : √(1 - t ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
    have harcsin : HasDerivAt Real.arcsin (1 / √(1 - t ^ 2)) t := hasDerivAt_arcsin ht1.ne' ht2.ne
    have harcsin_sq : HasDerivAt (fun y : ℝ ↦ Real.arcsin y ^ 2)
        (2 * Real.arcsin t / √(1 - t ^ 2)) t := by
      convert harcsin.pow 2 using 1; push_cast; ring
    have hsqrt_deriv : HasDerivAt (fun y : ℝ ↦ √(1 - y ^ 2)) (-t / √(1 - t ^ 2)) t := by
      have hp : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_sub 1 using 1; ring
      refine (_root_.HasDerivAt.sqrt hp hpos.ne').congr_deriv ?_; field_simp
    have hd1 : HasDerivAt (fun y : ℝ ↦ arcsinMomentF2 ν y * Real.arcsin y ^ 2)
        (((ν : ℝ) + 1) * t ^ ν * Real.arcsin t ^ 2 +
          arcsinMomentF1 ν t * (2 * Real.arcsin t / √(1 - t ^ 2))) t :=
      (hasDerivAt_arcsinMomentF1 ν t).mul harcsin_sq
    have hdG2 : HasDerivAt (arcsinMomentG2 ν) (2 * deriv (arcsinMomentG1 ν) t) t :=
      ((differentiable_arcsinMomentG1 ν t).hasDerivAt).const_mul 2
    have hd2 : HasDerivAt (fun y : ℝ ↦ arcsinMomentG2 ν y * √(1 - y ^ 2) * Real.arcsin y)
        ((2 * deriv (arcsinMomentG1 ν) t * √(1 - t ^ 2) +
          2 * arcsinMomentG1 ν t * (-t / √(1 - t ^ 2))) * Real.arcsin t +
          2 * arcsinMomentG1 ν t * √(1 - t ^ 2) * (1 / √(1 - t ^ 2))) t :=
      (hdG2.mul hsqrt_deriv).mul harcsin
    have hd_inner := (hd1.add hd2).add (hasDerivAt_arcsinMomentH2 ν t)
    refine (hd_inner.const_mul (1 / ((ν : ℝ) + 1))).congr_deriv ?_
    have hDG : t * arcsinMomentG1 ν t + (t ^ 2 - 1) * deriv (arcsinMomentG1 ν) t =
        arcsinMomentF1 ν t := by simpa [diffOpD_def] using diffOpD_arcsinMomentG1 ν t
    have hnu : ((ν : ℝ) + 1) ≠ 0 := by positivity
    rw [arcsinMomentG2_eq_two_mul_arcsinMomentG1, ← hDG]
    field_simp
    rw [sq_sqrt hpos.le]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ ν * Real.arcsin t ^ 2)
      MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ ν * Real.arcsin t ^ 2).intervalIntegrable 0 x
  rw [arcsinMoment2_def,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hR_cont.continuousOn
      (fun t ht ↦ (hR_deriv t ht).hasDerivWithinAt) hint,
    hR_zero, sub_zero]

/-! ### Shifted central-binomial power series on `[-1, 1]` -/

private lemma summable_inv_succ_rpow_three_halves :
    Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr hp).congr fun k ↦ by rw [one_div]

private lemma four_pow_div_centralBinom_succ_le (k : ℕ) :
    4 ^ (k + 1) / ((2 * (k + 1)).choose (k + 1) : ℝ) ≤ 2 * √((k + 1 : ℕ) : ℝ) := by
  have hlow := inv_two_mul_sqrt_le_centralBinomHalf (m := k + 1) (by omega)
  have hinv : 1 / centralBinomHalf (k + 1) ≤ 2 * √((k + 1 : ℕ) : ℝ) := by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / (2 * √((k + 1 : ℕ) : ℝ))) hlow
    simpa using this
  have h_eq : 4 ^ (k + 1) / ((2 * (k + 1)).choose (k + 1) : ℝ) =
      1 / centralBinomHalf (k + 1) := by
    rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
    have hc : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 := (centralBinom_cast_pos (k + 1)).ne'
    have h4 : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp [hc, h4]
  rwa [h_eq]

private lemma norm_pow_mul_two_mul_pow_div_centralBinom_le (n k : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖y ^ n * ((2 * y) ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))‖ ≤
      1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < ((2 * (k + 1)).choose (k + 1) : ℝ) := centralBinom_cast_pos (k + 1)
  have hterm : y ^ n * ((2 * y) ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) =
      y ^ (n + 2 * (k + 1)) * (4 ^ (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) := by
    rw [pow_add, mul_pow, pow_mul]; norm_num; ring
  have hcoef_pos : (0 : ℝ) < 4 ^ (k + 1) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))) := by positivity
  rw [hterm, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hcoef_pos]
  have hrpow : √((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hk_pos.ne']; norm_num
  calc |y| ^ (n + 2 * (k + 1)) * (4 ^ (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      ≤ 1 * ((4 ^ (k + 1) / ((2 * (k + 1)).choose (k + 1) : ℝ)) *
          (1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2))) := by
        refine mul_le_mul (pow_le_one₀ (abs_nonneg y) hy_abs) ?_ hcoef_pos.le zero_le_one
        rw [div_mul_div_comm, mul_one, mul_assoc]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left
          (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith) hc_pos.le
    _ ≤ (2 * √((k + 1 : ℕ) : ℝ)) * (1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (four_pow_div_centralBinom_succ_le k) (by positivity)
    _ = 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← hrpow]; field_simp [hk_pos.ne', Real.sqrt_ne_zero'.mpr hk_pos]
        rw [Real.sq_sqrt hk_pos.le]

private lemma hasSum_pow_mul_two_mul_pow_div_centralBinom (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
      x ^ n * ((2 * x) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))))
      (Real.arcsin x ^ 2 * x ^ n - (n : ℝ) *
        (1 / (((n - 1 : ℕ) : ℝ) + 1) *
          (arcsinMomentF2 (n - 1) x * Real.arcsin x ^ 2 +
            arcsinMomentG2 (n - 1) x * √(1 - x ^ 2) * Real.arcsin x +
            arcsinMomentH2 (n - 1) x))) := by
  let g : ℕ → ℝ → ℝ := fun k y ↦
    y ^ n * ((2 * y) ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
  let F : ℝ → ℝ := fun y ↦
    Real.arcsin y ^ 2 * y ^ n - (n : ℝ) * (1 / (((n - 1 : ℕ) : ℝ) + 1) *
      (arcsinMomentF2 (n - 1) y * Real.arcsin y ^ 2 +
        arcsinMomentG2 (n - 1) y * √(1 - y ^ 2) * Real.arcsin y + arcsinMomentH2 (n - 1) y))
  have h_open : ∀ y : ℝ, |y| < 1 → HasSum (fun k ↦ g k y) (F y) := by
    intro y hy
    let c : ℕ → ℝ := fun m ↦ 4 ^ m / (((2 * m).choose m : ℝ) * (m : ℝ))
    have hf : ∀ z : ℝ, |z| < 1 →
        HasSum (fun k : ℕ ↦ c (k + 1) * (z ^ (2 * (k + 1)) / ((2 * (k + 1) : ℕ) : ℝ)))
          (Real.arcsin z ^ 2) := by
      intro z hz
      refine (hasSum_arcsin_sq hz.le).congr_fun fun k ↦ ?_
      dsimp only [c]
      have h24 : (2 * z) ^ (2 * (k + 1)) = 4 ^ (k + 1) * z ^ (2 * (k + 1)) := by
        rw [mul_pow, pow_mul]; norm_num
      have hc : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 := (centralBinom_cast_pos (k + 1)).ne'
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [h24]; push_cast at hk1 ⊢; field_simp [hc, hk1]
    have hmain := hasSum_even_mul_pow_div_add_eq_sub_integral n hf hy
    rw [← arcsinMoment2_def (n - 1) y, arcsinMoment2_eq (n - 1) hy.le] at hmain
    refine hmain.congr_fun fun k ↦ ?_
    dsimp only [c, g]
    have h24 : (2 * y) ^ (2 * (k + 1)) = 4 ^ (k + 1) * y ^ (2 * (k + 1)) := by
      rw [mul_pow, pow_mul]; norm_num
    have hc : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 := (centralBinom_cast_pos (k + 1)).ne'
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkn : (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)) ≠ 0 := by positivity
    rw [h24, pow_add y (2 * (k + 1)) n]; push_cast at hk1 hkn ⊢; field_simp [hc, hk1, hkn]
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  let S : ℝ → ℝ := fun y ↦ ∑' k : ℕ, g k y
  have hS_cont : ContinuousOn S (Set.Icc (-1) 1) :=
    continuousOn_tsum (fun k ↦ by dsimp [g]; fun_prop) summable_inv_succ_rpow_three_halves
      fun k y hy ↦ norm_pow_mul_two_mul_pow_div_centralBinom_le n k hy
  have hF2_cont : Continuous (arcsinMomentF2 (n - 1)) :=
    (differentiable_arcsinMomentF1 (n - 1)).continuous
  have hG2_cont : Continuous (arcsinMomentG2 (n - 1)) :=
    continuous_const.mul (continuous_arcsinMomentG1 (n - 1))
  have hH2_cont : Continuous (arcsinMomentH2 (n - 1)) := continuous_arcsinMomentH2 (n - 1)
  have hF_cont : ContinuousOn F (Set.Icc (-1) 1) :=
    (by unfold F; fun_prop : Continuous F).continuousOn
  let seq : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 2)) * x
  have hseq_Ioo : ∀ m : ℕ, seq m ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro m
    have hc_pos : 0 < 1 - 1 / ((m : ℝ) + 2) := by
      have : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hc_lt : 1 - 1 / ((m : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    exact abs_lt.mp <| calc
      |seq m| = (1 - 1 / ((m : ℝ) + 2)) * |x| := by
        dsimp only [seq]; rw [abs_mul, abs_of_pos hc_pos]
      _ ≤ 1 - 1 / ((m : ℝ) + 2) := mul_le_of_le_one_right hc_pos.le hx
      _ < 1 := hc_lt
  have hseq_tendsto : Tendsto seq atTop (𝓝[Set.Icc (-1) 1] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      Eventually.of_forall fun m ↦ Set.Ioo_subset_Icc_self (hseq_Ioo m)⟩
    have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const x
  have hSF_eq : S ∘ seq = F ∘ seq :=
    funext fun m ↦ (h_open (seq m) (abs_lt.mpr (hseq_Ioo m))).tsum_eq
  have hSx : S x = F x :=
    tendsto_nhds_unique ((hS_cont x hx_mem).tendsto.comp hseq_tendsto)
      (hSF_eq ▸ (hF_cont x hx_mem).tendsto.comp hseq_tendsto)
  change HasSum (fun k ↦ g k x) (F x)
  rw [← hSx]
  exact (Summable.of_norm_bounded summable_inv_succ_rpow_three_halves fun k ↦
    norm_pow_mul_two_mul_pow_div_centralBinom_le n k hx_mem).hasSum

private lemma hasSum_pow_mul_two_mul_pow_div_centralBinom_two_mul (m : ℕ) {x : ℝ}
    (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
      x ^ (2 * m) * ((2 * x) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + ((2 * m : ℕ) : ℝ)))))
      (((2 * m).choose m : ℝ) / 2 ^ (2 * m) *
        (Real.arcsin x ^ 2 -
          √(1 - x ^ 2) * Real.arcsin x *
            (∑ j ∈ Finset.range m,
              (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 m,
            (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2))) := by
  convert hasSum_pow_mul_two_mul_pow_div_centralBinom (2 * m) hx using 1
  cases m with
  | zero => simp
  | succ ℓ =>
    have hpred : 2 * (ℓ + 1) - 1 = 2 * ℓ + 1 := by omega
    have h2 : 2 * (ℓ + 1) = 2 * ℓ + 2 := by omega
    rw [hpred, arcsinMomentF2_eq_arcsinMomentF1, arcsinMomentF1_two_mul_add_one,
      arcsinMomentG2_eq_two_mul_arcsinMomentG1, arcsinMomentG1_two_mul_add_one,
      arcsinMomentH2_two_mul_add_one, h2]
    have h4 : (2 : ℝ) ^ (2 * ℓ + 2) = 4 ^ (ℓ + 1) := by
      rw [show 2 * ℓ + 2 = 2 * (ℓ + 1) by omega, pow_mul]; norm_num
    have hsum_comm : (∑ j ∈ Finset.range (ℓ + 1),
        (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) =
        ∑ j ∈ Finset.range (ℓ + 1),
          (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (((2 * j).choose j : ℝ))]
    have hden : (((2 * ℓ + 1 : ℕ) : ℝ) + 1) = ((2 * ℓ + 2 : ℕ) : ℝ) := by push_cast; ring
    have hne : ((2 * ℓ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4ne : (4 : ℝ) ^ (ℓ + 1) ≠ 0 := by positivity
    rw [h4, hsum_comm, hden]; field_simp [hne, h4ne]; ring

private lemma hasSum_pow_mul_two_mul_pow_div_centralBinom_two_mul_add_one (ℓ : ℕ) {x : ℝ}
    (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
      x ^ (2 * ℓ + 1) * ((2 * x) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + ((2 * ℓ + 1 : ℕ) : ℝ)))))
      (2 ^ (2 * ℓ + 1) / (((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ).choose ℓ : ℝ)) *
        (2 * (∑ j ∈ Finset.Icc 0 ℓ,
            ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * (x / 2) ^ (2 * j + 1)) -
          √(1 - x ^ 2) * Real.arcsin x *
            ∑ j ∈ Finset.Icc 0 ℓ, ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j))) := by
  convert hasSum_pow_mul_two_mul_pow_div_centralBinom (2 * ℓ + 1) hx using 1
  have hpred : 2 * ℓ + 1 - 1 = 2 * ℓ := by omega
  rw [hpred, arcsinMomentF2_eq_arcsinMomentF1, arcsinMomentF1_two_mul,
    arcsinMomentG2_eq_two_mul_arcsinMomentG1, arcsinMomentG1_two_mul, arcsinMomentH2_two_mul,
    ← Nat.range_succ_eq_Icc_zero ℓ]
  have h2pow : (2 : ℝ) ^ (2 * ℓ + 1) = 2 * 4 ^ ℓ := by
    rw [pow_add, pow_one, pow_mul]; norm_num; ring
  have h4succ : (4 : ℝ) ^ (ℓ + 1) = 4 * 4 ^ ℓ := by rw [pow_succ]; ring
  have hsum_eq : (∑ j ∈ Finset.range (ℓ + 1),
      ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * (x / 2) ^ (2 * j + 1)) =
      ∑ j ∈ Finset.range (ℓ + 1),
        ((2 * j).choose j : ℝ) * ((x / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden : (((2 * ℓ : ℕ) : ℝ) + 1) = ((2 * ℓ + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2l1 : ((2 * ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2l1' : (2 * (ℓ : ℝ) + 1) = ((2 * ℓ + 1 : ℕ) : ℝ) := by push_cast; ring
  have hc : ((2 * ℓ).choose ℓ : ℝ) ≠ 0 := (centralBinom_cast_pos ℓ).ne'
  rw [h2pow, h4succ, hsum_eq, hden, h2l1']; field_simp [h2l1, hc]; ring

/-- Central-binomial series evaluation (`HasSum` form) for even $n \ge 0$ and $|x| \le 1$,
$x \ne 0$:
$$\sum_{k=1}^\infty \frac{(2x)^{2k}}{\binom{2k}{k} k (2k + n)}
= \frac{\binom{n}{n/2}}{(2x)^n}\left((\arcsin x)^2 - \sqrt{1 - x^2}\arcsin x
\sum_{j=0}^{n/2 - 1} \frac{(2x)^{2j+1}}{\binom{2j}{j}(2j + 1)} +
\frac{1}{2}\sum_{j=1}^{n/2} \frac{(2x)^{2j}}{\binom{2j}{j} j^2}\right).$$ -/
theorem hasSum_two_mul_pow_div_centralBinom_even {n : ℕ} (hn : Even n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    HasSum (fun k : ℕ ↦
      (2 * x) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      ((n.choose (n / 2) : ℝ) / (2 * x) ^ n *
        (Real.arcsin x ^ 2 -
          √(1 - x ^ 2) * Real.arcsin x *
            (∑ j ∈ Finset.range (n / 2),
              (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 (n / 2),
            (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2))) := by
  rcases hn with ⟨m, rfl⟩
  rw [show m + m = 2 * m by omega, show (2 * m) / 2 = m by omega]
  have h := (hasSum_pow_mul_two_mul_pow_div_centralBinom_two_mul m hx).mul_left (x ^ (2 * m))⁻¹
  have hxn : x ^ (2 * m) ≠ 0 := pow_ne_zero _ hx0
  have h2pow : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have hrhs : (x ^ (2 * m))⁻¹ * (((2 * m).choose m : ℝ) / 2 ^ (2 * m)) =
      ((2 * m).choose m : ℝ) / (2 * x) ^ (2 * m) := by rw [mul_pow]; field_simp [hxn, h2pow]
  rw [← mul_assoc, hrhs] at h
  exact h.congr_fun fun k ↦ (inv_mul_cancel_left₀ hxn _).symm

/-- Central-binomial series evaluation (`tsum` form) for even $n \ge 0$ and $|x| \le 1$,
$x \ne 0$. -/
theorem tsum_two_mul_pow_div_centralBinom_even {n : ℕ} (hn : Even n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    (∑' k : ℕ,
      (2 * x) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) =
      (n.choose (n / 2) : ℝ) / (2 * x) ^ n *
        (Real.arcsin x ^ 2 -
          √(1 - x ^ 2) * Real.arcsin x *
            (∑ j ∈ Finset.range (n / 2),
              (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 (n / 2),
            (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) :=
  (hasSum_two_mul_pow_div_centralBinom_even hn hx hx0).tsum_eq

/-- Central-binomial series evaluation (`HasSum` form) for odd $n \ge 1$ and $|x| \le 1$,
$x \ne 0$:
$$\sum_{k=1}^\infty \frac{(2x)^{2k}}{\binom{2k}{k} k (2k + n)}
= \frac{(2 / x)^n}{n \binom{n - 1}{(n - 1)/2}}
\left(2\sum_{j=0}^{(n-1)/2} \frac{\binom{2j}{j}}{2j + 1}\left(\frac{x}{2}\right)^{2j+1} -
\sqrt{1 - x^2}\arcsin x \sum_{j=0}^{(n-1)/2} \binom{2j}{j}\left(\frac{x}{2}\right)^{2j}\right).$$ -/
theorem hasSum_two_mul_pow_div_centralBinom_odd {n : ℕ} (hn : Odd n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    HasSum (fun k : ℕ ↦
      (2 * x) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      ((2 / x) ^ n / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) *
        (2 * (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
            ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * (x / 2) ^ (2 * j + 1)) -
          √(1 - x ^ 2) * Real.arcsin x *
            ∑ j ∈ Finset.Icc 0 ((n - 1) / 2), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j))) := by
  rcases hn with ⟨ℓ, rfl⟩
  rw [show 2 * ℓ + 1 - 1 = 2 * ℓ by omega, show (2 * ℓ) / 2 = ℓ by omega]
  have h := (hasSum_pow_mul_two_mul_pow_div_centralBinom_two_mul_add_one ℓ hx).mul_left
    (x ^ (2 * ℓ + 1))⁻¹
  have hxn : x ^ (2 * ℓ + 1) ≠ 0 := pow_ne_zero _ hx0
  have hden : (((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ).choose ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero (by positivity) (centralBinom_cast_pos ℓ).ne'
  have hrhs : (x ^ (2 * ℓ + 1))⁻¹ *
      (2 ^ (2 * ℓ + 1) / (((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ).choose ℓ : ℝ))) =
      (2 / x) ^ (2 * ℓ + 1) / (((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ).choose ℓ : ℝ)) := by
    rw [div_pow]; field_simp [hxn, hden]
  rw [← mul_assoc, hrhs] at h
  exact h.congr_fun fun k ↦ (inv_mul_cancel_left₀ hxn _).symm

/-- Central-binomial series evaluation (`tsum` form) for odd $n \ge 1$ and $|x| \le 1$,
$x \ne 0$. -/
theorem tsum_two_mul_pow_div_centralBinom_odd {n : ℕ} (hn : Odd n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    (∑' k : ℕ,
      (2 * x) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) =
      (2 / x) ^ n / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) *
        (2 * (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
            ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * (x / 2) ^ (2 * j + 1)) -
          √(1 - x ^ 2) * Real.arcsin x *
            ∑ j ∈ Finset.Icc 0 ((n - 1) / 2), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) :=
  (hasSum_two_mul_pow_div_centralBinom_odd hn hx hx0).tsum_eq

/-! ### Boundary specializations at `x = 1` and tail identities for `π ^ 2` and `π` -/

private lemma two_mul_half_pow_odd (m : ℕ) :
    (2 : ℝ) * ((1 : ℝ) / 2) ^ (2 * m + 1) = 1 / 4 ^ m := by
  rw [one_div_pow, pow_add, pow_one, pow_mul]
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  norm_num; field_simp [h4]

/-- Boundary central-binomial series evaluation (`HasSum` form) at $x = 1$ for even $n \ge 0$:
$$\sum_{k=1}^\infty \frac{4^k}{\binom{2k}{k} k (2k + n)}
= \frac{\binom{n}{n/2}}{2^{n+2}}\left(\pi^2 +
2\sum_{j=1}^{n/2} \frac{4^j}{\binom{2j}{j} j^2}\right).$$ -/
theorem hasSum_four_pow_div_centralBinom_even {n : ℕ} (hn : Even n) :
    HasSum (fun k : ℕ ↦
      4 ^ (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      ((n.choose (n / 2) : ℝ) / 2 ^ (n + 2) *
        (Real.pi ^ 2 + 2 * ∑ j ∈ Finset.Icc 1 (n / 2),
          4 ^ j / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2))) := by
  have h := hasSum_two_mul_pow_div_centralBinom_even hn (x := 1) (by norm_num) one_ne_zero
  have hsum : (∑ j ∈ Finset.Icc 1 (n / 2),
      (2 * (1 : ℝ)) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) =
      ∑ j ∈ Finset.Icc 1 (n / 2), 4 ^ j / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_one, pow_mul]; norm_num
  have hrhs : (n.choose (n / 2) : ℝ) / (2 * (1 : ℝ)) ^ n *
      (Real.arcsin 1 ^ 2 -
        √(1 - (1 : ℝ) ^ 2) * Real.arcsin 1 *
          (∑ j ∈ Finset.range (n / 2),
            (2 * (1 : ℝ)) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 (n / 2),
          (2 * (1 : ℝ)) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) =
      (n.choose (n / 2) : ℝ) / 2 ^ (n + 2) *
        (Real.pi ^ 2 + 2 * ∑ j ∈ Finset.Icc 1 (n / 2),
          4 ^ j / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) := by
    rw [hsum, Real.arcsin_one, one_pow, sub_self, Real.sqrt_zero, zero_mul, zero_mul, sub_zero,
      mul_one, pow_add (2 : ℝ) n 2]; ring
  rw [hrhs] at h
  exact h.congr_fun fun k ↦ by rw [mul_one, pow_mul]; norm_num

/-- Boundary central-binomial series evaluation (`tsum` form) at $x = 1$ for even $n \ge 0$. -/
theorem tsum_four_pow_div_centralBinom_even {n : ℕ} (hn : Even n) :
    (∑' k : ℕ,
      4 ^ (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) =
      (n.choose (n / 2) : ℝ) / 2 ^ (n + 2) *
        (Real.pi ^ 2 + 2 * ∑ j ∈ Finset.Icc 1 (n / 2),
          4 ^ j / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) :=
  (hasSum_four_pow_div_centralBinom_even hn).tsum_eq

/-- Boundary central-binomial series evaluation (`HasSum` form) at $x = 1$ for odd $n \ge 1$:
$$\sum_{k=1}^\infty \frac{4^k}{\binom{2k}{k} k (2k + n)}
= \frac{2^n}{\binom{n - 1}{(n - 1)/2} n}
\sum_{j=0}^{(n-1)/2} \frac{\binom{2j}{j}}{(2j + 1) 4^j}.$$ -/
theorem hasSum_four_pow_div_centralBinom_odd {n : ℕ} (hn : Odd n) :
    HasSum (fun k : ℕ ↦
      4 ^ (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      (2 ^ n / (((n - 1).choose ((n - 1) / 2) : ℝ) * (n : ℝ)) *
        ∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
          ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j)) := by
  have h := hasSum_two_mul_pow_div_centralBinom_odd hn (x := 1) (by norm_num) one_ne_zero
  have hsum : 2 * (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
      ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * ((1 : ℝ) / 2) ^ (2 * j + 1)) =
      ∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
        ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc 2 * (((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * ((1 : ℝ) / 2) ^ (2 * j + 1))
        = (((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1)) * (2 * ((1 : ℝ) / 2) ^ (2 * j + 1)) := by
          ring
      _ = ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) := by
          rw [two_mul_half_pow_odd, div_mul_div_comm, mul_one]
  have hrhs : (2 / (1 : ℝ)) ^ n / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) *
      (2 * (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
          ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * ((1 : ℝ) / 2) ^ (2 * j + 1)) -
        √(1 - (1 : ℝ) ^ 2) * Real.arcsin 1 *
          ∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
            ((2 * j).choose j : ℝ) * ((1 : ℝ) / 2) ^ (2 * j)) =
      2 ^ n / (((n - 1).choose ((n - 1) / 2) : ℝ) * (n : ℝ)) *
        ∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
          ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) := by
    rw [hsum, div_one, one_pow, sub_self, Real.sqrt_zero, zero_mul, zero_mul, sub_zero,
      mul_comm (n : ℝ)]
  rw [hrhs] at h
  exact h.congr_fun fun k ↦ by rw [mul_one, pow_mul]; norm_num

/-- Boundary central-binomial series evaluation (`tsum` form) at $x = 1$ for odd $n \ge 1$. -/
theorem tsum_four_pow_div_centralBinom_odd {n : ℕ} (hn : Odd n) :
    (∑' k : ℕ,
      4 ^ (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) =
      2 ^ n / (((n - 1).choose ((n - 1) / 2) : ℝ) * (n : ℝ)) *
        ∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
          ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) :=
  (hasSum_four_pow_div_centralBinom_odd hn).tsum_eq

private lemma hasSum_two_mul_pow_even_tail (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun j : ℕ ↦
      (2 * x) ^ (2 * (n + 1 + j)) /
        (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2))
      (2 * Real.arcsin x ^ 2 -
        ∑ j ∈ Finset.Icc 1 n, (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) := by
  let g : ℕ → ℝ := fun m ↦
    (2 * x) ^ (2 * (m + 1)) / (((2 * (m + 1)).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2)
  have hg : HasSum g (2 * Real.arcsin x ^ 2) :=
    ((hasSum_arcsin_sq hx).mul_left 2).congr_fun fun m ↦ by dsimp [g]; ring
  have htail := (hasSum_nat_add_iff' (f := g) n).mpr hg
  rw [← sum_Icc_one_eq_sum_range (fun j ↦
    (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) n] at htail
  exact htail.congr_fun fun j ↦ by dsimp only [g]; rw [show j + n + 1 = n + 1 + j by omega]

private lemma hasSum_centralBinom_odd_half_pow_tail (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun j : ℕ ↦
      ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
        (2 * ((n + 1 + j : ℕ) : ℝ) + 1) * (x / 2) ^ (2 * (n + 1 + j) + 1))
      (Real.arcsin x / 2 -
        ∑ j ∈ Finset.Icc 0 n,
          ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * (x / 2) ^ (2 * j + 1)) := by
  let h : ℕ → ℝ := fun j ↦
    ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * (x / 2) ^ (2 * j + 1)
  have hh : HasSum h (Real.arcsin x / 2) := by
    have ha := (hasSum_arcsin hx).mul_left (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * Real.arcsin x = Real.arcsin x / 2 by ring] at ha
    refine ha.congr_fun fun j ↦ ?_
    dsimp only [h]
    rw [div_pow, pow_add (2 : ℝ) (2 * j) 1, pow_one, pow_mul]
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    norm_num; field_simp [h4, h2j1]
  have htail := (hasSum_nat_add_iff' (f := h) (n + 1)).mpr hh
  rw [Nat.range_succ_eq_Icc_zero n] at htail
  exact htail.congr_fun fun j ↦ by dsimp only [h]; rw [show j + (n + 1) = n + 1 + j by omega]

/-- `HasSum` companion for the scaled even series
$\frac{4^n}{\binom{2n}{n}} \sum_{k=1}^\infty \frac{4^k}{\binom{2k}{k} k (k + n)}$ in terms of
$\pi^2$ minus the central-binomial tail sum. -/
theorem hasSum_four_pow_div_centralBinom_mul_add (n : ℕ) :
    HasSum (fun k : ℕ ↦
      4 ^ (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      (((2 * n).choose n : ℝ) / 4 ^ n *
        (Real.pi ^ 2 -
          ∑' j : ℕ,
            4 ^ (n + 1 + j) /
              (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2))) := by
  have hev := (hasSum_four_pow_div_centralBinom_even (n := 2 * n) ⟨n, two_mul n⟩).mul_left 2
  rw [show (2 * n) / 2 = n by omega] at hev
  have htail := hasSum_two_mul_pow_even_tail n (x := 1) (by norm_num)
  have htail_eq : (∑' j : ℕ,
      4 ^ (n + 1 + j) /
        (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2)) =
      Real.pi ^ 2 / 2 - ∑ j ∈ Finset.Icc 1 n,
        4 ^ j / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2) := by
    have hsum : (∑ j ∈ Finset.Icc 1 n,
        (2 * (1 : ℝ)) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) =
        ∑ j ∈ Finset.Icc 1 n, 4 ^ j / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_one, pow_mul]; norm_num
    have hlhs : (∑' j : ℕ,
        (2 * (1 : ℝ)) ^ (2 * (n + 1 + j)) /
          (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2)) =
        ∑' j : ℕ,
          4 ^ (n + 1 + j) /
            (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2) :=
      tsum_congr fun j ↦ by rw [mul_one, pow_mul]; norm_num
    rw [← hlhs, htail.tsum_eq, Real.arcsin_one, hsum]; ring
  have hrhs : 2 * (((2 * n).choose n : ℝ) / 2 ^ (2 * n + 2) *
      (Real.pi ^ 2 + 2 * ∑ j ∈ Finset.Icc 1 n,
        4 ^ j / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2))) =
      ((2 * n).choose n : ℝ) / 4 ^ n *
        (Real.pi ^ 2 -
          ∑' j : ℕ,
            4 ^ (n + 1 + j) /
              (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2)) := by
    have h24 : (2 : ℝ) ^ (2 * n + 2) = 4 * 4 ^ n := by rw [pow_add, pow_mul]; norm_num; ring
    rw [h24, htail_eq]; ring
  rw [hrhs] at hev
  refine hev.congr_fun fun k ↦ ?_
  have hc : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 := (centralBinom_cast_pos (k + 1)).ne'
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkn : (((k + 1 : ℕ) : ℝ) + (n : ℝ)) ≠ 0 := by positivity
  push_cast
  have h2kn : 2 * ((k : ℝ) + 1) + 2 * (n : ℝ) = 2 * (((k : ℝ) + 1) + (n : ℝ)) := by ring
  rw [h2kn]; field_simp [hc, hk1, hkn]

/-- Tail-series identity for $\pi^2$ for all $n \in \mathbb{N}$:
$$\frac{4^n}{\binom{2n}{n}} \sum_{k=1}^\infty \frac{4^k}{\binom{2k}{k} k (k + n)}
= \pi^2 - \sum_{j=n+1}^\infty \frac{4^j}{\binom{2j}{j} j^2}.$$ -/
theorem four_pow_div_centralBinom_mul_tsum_eq_pi_sq_sub_tail (n : ℕ) :
    4 ^ n / ((2 * n).choose n : ℝ) *
      (∑' k : ℕ,
        4 ^ (k + 1) /
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (((k + 1 : ℕ) : ℝ) + (n : ℝ)))) =
      Real.pi ^ 2 -
        ∑' j : ℕ,
          4 ^ (n + 1 + j) /
            (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2) := by
  rw [(hasSum_four_pow_div_centralBinom_mul_add n).tsum_eq]
  have hc : ((2 * n).choose n : ℝ) ≠ 0 := (centralBinom_cast_pos n).ne'
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hc, h4]

/-- For every $n \in \mathbb{N}$, both series in the literal printed `+` version of the $\pi^2$
tail identity are summable, and the `+` version fails because the positive tail series is
subtracted rather than added. -/
theorem not_printed_eq_4_18 (n : ℕ) :
    Summable (fun k : ℕ ↦
      4 ^ (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) + (n : ℝ)))) ∧
    Summable (fun j : ℕ ↦
      4 ^ (n + 1 + j) /
        (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2)) ∧
    4 ^ n / ((2 * n).choose n : ℝ) *
      (∑' k : ℕ,
        4 ^ (k + 1) /
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (((k + 1 : ℕ) : ℝ) + (n : ℝ)))) ≠
      Real.pi ^ 2 +
        ∑' j : ℕ,
          4 ^ (n + 1 + j) /
            (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2) := by
  have hsum_k := (hasSum_four_pow_div_centralBinom_mul_add n).summable
  have hsum_j : Summable (fun j : ℕ ↦
      4 ^ (n + 1 + j) /
        (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2)) :=
    (hasSum_two_mul_pow_even_tail n (x := 1) (by norm_num)).summable.congr fun j ↦ by
      rw [mul_one, pow_mul]; norm_num
  refine ⟨hsum_k, hsum_j, ?_⟩
  rw [four_pow_div_centralBinom_mul_tsum_eq_pi_sq_sub_tail n]
  have hpos : 0 < ∑' j : ℕ,
      4 ^ (n + 1 + j) /
        (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2) :=
    hsum_j.tsum_pos (fun j ↦ by have := centralBinom_cast_pos (n + 1 + j); positivity) 0
      (by simp only [Nat.add_zero]; have := centralBinom_cast_pos (n + 1); positivity)
  linarith

/-- `HasSum` companion for the odd series
$\sum_{k=1}^\infty \frac{4^k}{\binom{2k}{k} k (2k + 2n + 1)}$ in terms of $\pi$ minus twice the
central-binomial tail sum. -/
theorem hasSum_four_pow_div_centralBinom_two_mul_add_odd (n : ℕ) :
    HasSum (fun k : ℕ ↦
      4 ^ (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ) + 1)))
      (4 ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) *
        (Real.pi -
          2 * ∑' j : ℕ,
            ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
              ((2 * ((n + 1 + j : ℕ) : ℝ) + 1) * 4 ^ (n + 1 + j)))) := by
  have hodd := hasSum_four_pow_div_centralBinom_odd (n := 2 * n + 1) ⟨n, rfl⟩
  rw [show 2 * n + 1 - 1 = 2 * n by omega, show (2 * n) / 2 = n by omega] at hodd
  have htail := (hasSum_centralBinom_odd_half_pow_tail n (x := 1) (by norm_num)).mul_left 2
  have htail_congr : HasSum (fun j : ℕ ↦
      ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
        ((2 * ((n + 1 + j : ℕ) : ℝ) + 1) * 4 ^ (n + 1 + j)))
      (Real.pi / 2 - ∑ j ∈ Finset.Icc 0 n,
        ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j)) := by
    have hsum_eq : 2 * ∑ j ∈ Finset.Icc 0 n,
        ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * ((1 : ℝ) / 2) ^ (2 * j + 1) =
        ∑ j ∈ Finset.Icc 0 n, ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc 2 * (((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * ((1 : ℝ) / 2) ^ (2 * j + 1))
          = (((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1)) * (2 * ((1 : ℝ) / 2) ^ (2 * j + 1)) := by
            ring
        _ = ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) := by
            rw [two_mul_half_pow_odd, div_mul_div_comm, mul_one]
    have hr : 2 * (Real.arcsin 1 / 2 - ∑ j ∈ Finset.Icc 0 n,
        ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * ((1 : ℝ) / 2) ^ (2 * j + 1)) =
        Real.pi / 2 - ∑ j ∈ Finset.Icc 0 n,
          ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) := by
      rw [Real.arcsin_one, mul_sub, hsum_eq]; ring
    rw [hr] at htail
    refine htail.congr_fun fun j ↦ (calc
      2 * (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
          (2 * ((n + 1 + j : ℕ) : ℝ) + 1) * ((1 : ℝ) / 2) ^ (2 * (n + 1 + j) + 1))
        = (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) / (2 * ((n + 1 + j : ℕ) : ℝ) + 1)) *
            (2 * ((1 : ℝ) / 2) ^ (2 * (n + 1 + j) + 1)) := by ring
      _ = ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
            ((2 * ((n + 1 + j : ℕ) : ℝ) + 1) * 4 ^ (n + 1 + j)) := by
          rw [two_mul_half_pow_odd, div_mul_div_comm, mul_one]).symm
  have hrhs : 2 ^ (2 * n + 1) / (((2 * n).choose n : ℝ) * ((2 * n + 1 : ℕ) : ℝ)) *
      ∑ j ∈ Finset.Icc 0 n, ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) =
      4 ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) *
        (Real.pi -
          2 * ∑' j : ℕ,
            ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
              ((2 * ((n + 1 + j : ℕ) : ℝ) + 1) * 4 ^ (n + 1 + j))) := by
    have h24 : (2 : ℝ) ^ (2 * n + 1) = 2 * 4 ^ n := by
      rw [pow_add, pow_one, pow_mul]; norm_num; ring
    have hsum_val : ∑ j ∈ Finset.Icc 0 n,
        ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) =
        Real.pi / 2 - ∑' j : ℕ,
          ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
            ((2 * ((n + 1 + j : ℕ) : ℝ) + 1) * 4 ^ (n + 1 + j)) := by linarith [htail_congr.tsum_eq]
    rw [h24, hsum_val]; push_cast; ring
  rw [hrhs] at hodd
  exact hodd.congr_fun fun k ↦ by push_cast; ring_nf

/-- Tail-series identity for $\pi$ for all $n \in \mathbb{N}$:
$$\frac{(2n + 1)\binom{2n}{n}}{4^n}
\sum_{k=1}^\infty \frac{4^k}{\binom{2k}{k} k (2k + 2n + 1)}
= \pi - 2\sum_{j=n+1}^\infty \frac{\binom{2j}{j}}{(2j + 1) 4^j}.$$ -/
theorem odd_centralBinom_div_four_pow_mul_tsum_eq_pi_sub_tail (n : ℕ) :
    (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) / 4 ^ n *
      (∑' k : ℕ,
        4 ^ (k + 1) /
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ) + 1))) =
      Real.pi -
        2 * ∑' j : ℕ,
          ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
            ((2 * ((n + 1 + j : ℕ) : ℝ) + 1) * 4 ^ (n + 1 + j)) := by
  rw [(hasSum_four_pow_div_centralBinom_two_mul_add_odd n).tsum_eq]
  have hc : ((2 * n).choose n : ℝ) ≠ 0 := (centralBinom_cast_pos n).ne'
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hc, h2n1, h4]

/-! ### Explicit specializations at `x = 1 / 2` for `n = 0, 2, 4, 6` -/

private lemma arcsin_one_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma sqrt_one_sub_one_half_sq : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
  have h : (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 := by norm_num
  rw [h, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma hasSum_inv_centralBinom_mul_two_mul_add_two_mul (m : ℕ) {c v : ℝ}
    (hc : ((2 * m : ℕ) : ℝ) = c)
    (hv : ((2 * m).choose m : ℝ) *
      (Real.pi ^ 2 / 36 -
        Real.pi / 12 * √3 *
          (∑ j ∈ Finset.range m, 1 / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range m,
          1 / (((2 * (j + 1)).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2)) = v) :
    HasSum (fun k : ℕ ↦
      1 / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + c)))
      v := by
  have h := hasSum_two_mul_pow_div_centralBinom_even (n := 2 * m) ⟨m, two_mul m⟩
    (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h2x : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  rw [show (2 * m) / 2 = m by omega, h2x, one_pow, div_one, arcsin_one_half,
    sqrt_one_sub_one_half_sq] at h
  have hsum1 : (∑ j ∈ Finset.range m,
      (1 : ℝ) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) =
      ∑ j ∈ Finset.range m, 1 / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1)) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow]
  have hsum2 : (∑ j ∈ Finset.Icc 1 m,
      (1 : ℝ) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) =
      ∑ j ∈ Finset.range m,
        1 / (((2 * (j + 1)).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2) := by
    rw [sum_Icc_one_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow]
  rw [hsum1, hsum2, hc] at h
  have hval : ((2 * m).choose m : ℝ) *
      ((Real.pi / 6) ^ 2 -
        √3 / 2 * (Real.pi / 6) *
          (∑ j ∈ Finset.range m, 1 / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range m,
          1 / (((2 * (j + 1)).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2)) = v := by
    rw [← hv]; ring
  rw [hval] at h
  exact h.congr_fun fun k ↦ by rw [one_pow]

/-- Evaluation (`HasSum` form) of $\sum_{k=1}^\infty \frac{1}{\binom{2k}{k} k (2k + 0)} =
\frac{\pi^2}{36}$. -/
theorem hasSum_inv_centralBinom_mul_two_mul :
    HasSum (fun k : ℕ ↦
      1 / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 0)))
      (Real.pi ^ 2 / 36) :=
  hasSum_inv_centralBinom_mul_two_mul_add_two_mul 0 (by norm_num) (by simp)

/-- Evaluation (`tsum` form) of $\sum_{k=1}^\infty \frac{1}{\binom{2k}{k} k (2k + 0)} =
\frac{\pi^2}{36}$. -/
theorem tsum_inv_centralBinom_mul_two_mul :
    (∑' k : ℕ,
      1 / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 0))) =
      Real.pi ^ 2 / 36 :=
  hasSum_inv_centralBinom_mul_two_mul.tsum_eq

/-- Evaluation (`HasSum` form) of $\sum_{k=1}^\infty \frac{1}{\binom{2k}{k} k (2k + 2)} =
\frac{\pi^2}{18} - \frac{\pi}{6}\sqrt{3} + \frac{1}{2}$. -/
theorem hasSum_inv_centralBinom_mul_two_mul_add_two :
    HasSum (fun k : ℕ ↦
      1 / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 2)))
      (Real.pi ^ 2 / 18 - Real.pi / 6 * √3 + 1 / 2) :=
  hasSum_inv_centralBinom_mul_two_mul_add_two_mul 1 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.choose]; ring)

/-- Evaluation (`tsum` form) of $\sum_{k=1}^\infty \frac{1}{\binom{2k}{k} k (2k + 2)} =
\frac{\pi^2}{18} - \frac{\pi}{6}\sqrt{3} + \frac{1}{2}$. -/
theorem tsum_inv_centralBinom_mul_two_mul_add_two :
    (∑' k : ℕ,
      1 / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 2))) =
      Real.pi ^ 2 / 18 - Real.pi / 6 * √3 + 1 / 2 :=
  hasSum_inv_centralBinom_mul_two_mul_add_two.tsum_eq

/-- Evaluation (`HasSum` form) of $\sum_{k=1}^\infty \frac{1}{\binom{2k}{k} k (2k + 4)} =
\frac{\pi^2}{6} - \frac{7\pi}{12}\sqrt{3} + \frac{13}{8}$. -/
theorem hasSum_inv_centralBinom_mul_two_mul_add_four :
    HasSum (fun k : ℕ ↦
      1 / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 4)))
      (Real.pi ^ 2 / 6 - 7 * Real.pi / 12 * √3 + 13 / 8) :=
  hasSum_inv_centralBinom_mul_two_mul_add_two_mul 2 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.choose]; ring)

/-- Evaluation (`tsum` form) of $\sum_{k=1}^\infty \frac{1}{\binom{2k}{k} k (2k + 4)} =
\frac{\pi^2}{6} - \frac{7\pi}{12}\sqrt{3} + \frac{13}{8}$. -/
theorem tsum_inv_centralBinom_mul_two_mul_add_four :
    (∑' k : ℕ,
      1 / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 4))) =
      Real.pi ^ 2 / 6 - 7 * Real.pi / 12 * √3 + 13 / 8 :=
  hasSum_inv_centralBinom_mul_two_mul_add_four.tsum_eq

/-- Evaluation (`HasSum` form) of $\sum_{k=1}^\infty \frac{1}{\binom{2k}{k} k (2k + 6)} =
\frac{5\pi^2}{9} - 2\pi\sqrt{3} + \frac{197}{36}$. -/
theorem hasSum_inv_centralBinom_mul_two_mul_add_six :
    HasSum (fun k : ℕ ↦
      1 / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 6)))
      (5 * Real.pi ^ 2 / 9 - 2 * Real.pi * √3 + 197 / 36) :=
  hasSum_inv_centralBinom_mul_two_mul_add_two_mul 3 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.choose]; ring)

/-- Evaluation (`tsum` form) of $\sum_{k=1}^\infty \frac{1}{\binom{2k}{k} k (2k + 6)} =
\frac{5\pi^2}{9} - 2\pi\sqrt{3} + \frac{197}{36}$. -/
theorem tsum_inv_centralBinom_mul_two_mul_add_six :
    (∑' k : ℕ,
      1 / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 6))) =
      5 * Real.pi ^ 2 / 9 - 2 * Real.pi * √3 + 197 / 36 :=
  hasSum_inv_centralBinom_mul_two_mul_add_six.tsum_eq

/-! ### Power-series tail identities on `(-1, 1)` and errata counterexamples -/

/-- Even-shift central-binomial power-series tail identity (`HasSum` form) for $|x| < 1$ and
$n \in \mathbb{N}$:
$$\sum_{k=1}^\infty \frac{(2x)^{2k+2n}}{\binom{2k}{k} k (2k + 2n)}
= \binom{2n}{n}\left(\sqrt{1 - x^2}\arcsin x
\sum_{j=n}^\infty \frac{(2x)^{2j+1}}{\binom{2j}{j}(2j + 1)} -
\frac{1}{2}\sum_{j=n+1}^\infty \frac{(2x)^{2j}}{\binom{2j}{j} j^2}\right).$$ -/
theorem hasSum_two_mul_pow_even_eq_tail_sub_tail {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦
      (2 * x) ^ (2 * (k + 1) + 2 * n) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ))))
      (((2 * n).choose n : ℝ) *
        (√(1 - x ^ 2) * Real.arcsin x *
            (∑' j : ℕ,
              (2 * x) ^ (2 * (n + j) + 1) /
                (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1))) -
          (1 / 2 : ℝ) *
            ∑' j : ℕ,
              (2 * x) ^ (2 * (n + 1 + j)) /
                (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2))) := by
  have hbase := (hasSum_pow_mul_two_mul_pow_div_centralBinom_two_mul n hx.le).mul_left
    ((2 : ℝ) ^ (2 * n))
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hs : √(1 - x ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have htailA : HasSum (fun j : ℕ ↦
      (2 * x) ^ (2 * (n + j) + 1) /
        (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1)))
      (2 * Real.arcsin x / √(1 - x ^ 2) -
        ∑ j ∈ Finset.range n,
          (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) := by
    have ha := (hasSum_nat_add_iff' (f := fun j : ℕ ↦
      (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) n).mpr
      (hasSum_two_mul_arcsin_div_sqrt hx)
    exact ha.congr_fun fun j ↦ by rw [Nat.add_comm j n]
  have htailB := hasSum_two_mul_pow_even_tail n hx.le
  have hsumA : ∑ j ∈ Finset.range n,
      (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1)) =
      2 * Real.arcsin x / √(1 - x ^ 2) -
        ∑' j : ℕ, (2 * x) ^ (2 * (n + j) + 1) /
          (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1)) := by
    linarith [htailA.tsum_eq]
  have hsumB : ∑ j ∈ Finset.Icc 1 n,
      (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2) =
      2 * Real.arcsin x ^ 2 -
        ∑' j : ℕ, (2 * x) ^ (2 * (n + 1 + j)) /
          (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2) := by
    linarith [htailB.tsum_eq]
  have hrhs : (2 : ℝ) ^ (2 * n) *
      (((2 * n).choose n : ℝ) / 2 ^ (2 * n) *
        (Real.arcsin x ^ 2 -
          √(1 - x ^ 2) * Real.arcsin x *
            (∑ j ∈ Finset.range n,
              (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n,
            (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2))) =
      ((2 * n).choose n : ℝ) *
        (√(1 - x ^ 2) * Real.arcsin x *
            (∑' j : ℕ,
              (2 * x) ^ (2 * (n + j) + 1) /
                (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1))) -
          (1 / 2 : ℝ) *
            ∑' j : ℕ,
              (2 * x) ^ (2 * (n + 1 + j)) /
                (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2)) := by
    have h2n : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    have hcancel : √(1 - x ^ 2) * Real.arcsin x * (2 * Real.arcsin x / √(1 - x ^ 2)) =
        2 * Real.arcsin x ^ 2 := by field_simp [hs]
    rw [← mul_assoc, mul_div_cancel₀ _ h2n, hsumA, hsumB, mul_sub, hcancel]; ring
  rw [hrhs] at hbase
  refine hbase.congr_fun fun k ↦ ?_
  rw [pow_add (2 * x) (2 * (k + 1)) (2 * n), mul_pow (2 : ℝ) x (2 * n)]
  push_cast; ring

/-- Even-shift central-binomial power-series tail identity (`tsum` form) for $|x| < 1$ and
$n \in \mathbb{N}$. -/
theorem tsum_two_mul_pow_even_eq_tail_sub_tail {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    (∑' k : ℕ,
      (2 * x) ^ (2 * (k + 1) + 2 * n) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ)))) =
      ((2 * n).choose n : ℝ) *
        (√(1 - x ^ 2) * Real.arcsin x *
            (∑' j : ℕ,
              (2 * x) ^ (2 * (n + j) + 1) /
                (((2 * (n + j)).choose (n + j) : ℝ) * (2 * ((n + j : ℕ) : ℝ) + 1))) -
          (1 / 2 : ℝ) *
            ∑' j : ℕ,
              (2 * x) ^ (2 * (n + 1 + j)) /
                (((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * ((n + 1 + j : ℕ) : ℝ) ^ 2)) :=
  (hasSum_two_mul_pow_even_eq_tail_sub_tail hx n).tsum_eq

/-- At $n = 1$ and $x = 1 / 2$ ($|1 / 2| < 1$), both infinite series in the literal printed
even-shift tail formula (which omits the $-\frac{1}{2}\binom{2n}{n}\sum_{j=n+1}^\infty \dots$ tail)
are summable, and the literal printed equality fails. -/
theorem not_printed_eq_4_20_at_one_one_half :
    Summable (fun k : ℕ ↦
      (2 * (1 / 2 : ℝ)) ^ (2 * (k + 1) + 2 * 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + 2 * (1 : ℝ)))) ∧
    Summable (fun j : ℕ ↦
      (2 * (1 / 2 : ℝ)) ^ (2 * (1 + j) + 1) /
        (((2 * (1 + j)).choose (1 + j) : ℝ) * (2 * ((1 + j : ℕ) : ℝ) + 1))) ∧
    (∑' k : ℕ,
      (2 * (1 / 2 : ℝ)) ^ (2 * (k + 1) + 2 * 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + 2 * (1 : ℝ)))) ≠
      √(1 - (1 / 2 : ℝ) ^ 2) * Real.arcsin (1 / 2 : ℝ) * ((2 * 1).choose 1 : ℝ) *
        ∑' j : ℕ,
          (2 * (1 / 2 : ℝ)) ^ (2 * (1 + j) + 1) /
            (((2 * (1 + j)).choose (1 + j) : ℝ) * (2 * ((1 + j : ℕ) : ℝ) + 1)) := by
  have hx : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hsum_k : Summable (fun k : ℕ ↦
      (2 * (1 / 2 : ℝ)) ^ (2 * (k + 1) + 2 * 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + 2 * (1 : ℝ)))) := by
    simpa only [Nat.cast_one] using (hasSum_two_mul_pow_even_eq_tail_sub_tail hx 1).summable
  have hsum_j : Summable (fun j : ℕ ↦
      (2 * (1 / 2 : ℝ)) ^ (2 * (1 + j) + 1) /
        (((2 * (1 + j)).choose (1 + j) : ℝ) * (2 * ((1 + j : ℕ) : ℝ) + 1))) := by
    have ha := (hasSum_nat_add_iff' (f := fun j : ℕ ↦
      (2 * (1 / 2 : ℝ)) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) 1).mpr
      (hasSum_two_mul_arcsin_div_sqrt hx)
    exact ha.summable.congr fun j ↦ by rw [Nat.add_comm j 1]
  refine ⟨hsum_k, hsum_j, ?_⟩
  have hrep := tsum_two_mul_pow_even_eq_tail_sub_tail hx 1
  simp only [Nat.cast_one] at hrep
  rw [hrep]
  have htailB_sum := (hasSum_two_mul_pow_even_tail 1 (x := (1 / 2 : ℝ)) hx.le).summable
  have htailB_pos : 0 < ∑' j : ℕ,
      (2 * (1 / 2 : ℝ)) ^ (2 * (1 + 1 + j)) /
        (((2 * (1 + 1 + j)).choose (1 + 1 + j) : ℝ) * ((1 + 1 + j : ℕ) : ℝ) ^ 2) :=
    htailB_sum.tsum_pos (fun j ↦ by have := centralBinom_cast_pos (1 + 1 + j); positivity) 0
      (by norm_num [Nat.choose])
  have hc2 : (Nat.choose (2 * 1) 1 : ℝ) = 2 := by norm_num
  rw [hc2]
  linarith

/-- Odd-shift central-binomial power-series tail identity (`HasSum` form) for $|x| < 1$ and
$n \in \mathbb{N}$. -/
theorem hasSum_odd_centralBinom_mul_pow_odd_eq_tail_sub_tail {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦
      4 ^ (k + 1) / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
        (x ^ (2 * (k + 1) + 2 * n + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ) + 1)))
      (2 ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) *
        (√(1 - x ^ 2) * Real.arcsin x *
            (∑' j : ℕ,
              ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * (x / 2) ^ (2 * (n + 1 + j))) -
          2 * ∑' j : ℕ,
            ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
              (2 * ((n + 1 + j : ℕ) : ℝ) + 1) * (x / 2) ^ (2 * (n + 1 + j) + 1))) := by
  have hbase := hasSum_pow_mul_two_mul_pow_div_centralBinom_two_mul_add_one n hx.le
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hs : √(1 - x ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have htailC : HasSum (fun j : ℕ ↦
      ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * (x / 2) ^ (2 * (n + 1 + j)))
      (1 / √(1 - x ^ 2) -
        ∑ j ∈ Finset.Icc 0 n, ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) := by
    have hc := (hasSum_nat_add_iff' (f := fun j : ℕ ↦
      ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) (n + 1)).mpr
      (hasSum_centralBinom_mul_half_pow hx)
    rw [Nat.range_succ_eq_Icc_zero n] at hc
    exact hc.congr_fun fun j ↦ by rw [Nat.add_comm j (n + 1)]
  have htailH := hasSum_centralBinom_odd_half_pow_tail n hx.le
  have hsumC : ∑ j ∈ Finset.Icc 0 n, ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j) =
      1 / √(1 - x ^ 2) -
        ∑' j : ℕ, ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * (x / 2) ^ (2 * (n + 1 + j)) := by
    linarith [htailC.tsum_eq]
  have hsumH : ∑ j ∈ Finset.Icc 0 n,
      ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * (x / 2) ^ (2 * j + 1) =
      Real.arcsin x / 2 -
        ∑' j : ℕ, ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
          (2 * ((n + 1 + j : ℕ) : ℝ) + 1) * (x / 2) ^ (2 * (n + 1 + j) + 1) := by
    linarith [htailH.tsum_eq]
  have hrhs : 2 ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℝ) * ((2 * n).choose n : ℝ)) *
      (2 * (∑ j ∈ Finset.Icc 0 n,
          ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * (x / 2) ^ (2 * j + 1)) -
        √(1 - x ^ 2) * Real.arcsin x *
          ∑ j ∈ Finset.Icc 0 n, ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) =
      2 ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) *
        (√(1 - x ^ 2) * Real.arcsin x *
            (∑' j : ℕ,
              ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * (x / 2) ^ (2 * (n + 1 + j))) -
          2 * ∑' j : ℕ,
            ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
              (2 * ((n + 1 + j : ℕ) : ℝ) + 1) * (x / 2) ^ (2 * (n + 1 + j) + 1)) := by
    have hcancel : √(1 - x ^ 2) * Real.arcsin x * (1 / √(1 - x ^ 2)) = Real.arcsin x := by
      field_simp [hs]
    rw [hsumC, hsumH, mul_sub (√(1 - x ^ 2) * Real.arcsin x), hcancel]
    push_cast; ring
  rw [hrhs] at hbase
  refine hbase.congr_fun fun k ↦ ?_
  have h24 : (2 * x) ^ (2 * (k + 1)) = 4 ^ (k + 1) * x ^ (2 * (k + 1)) := by
    rw [mul_pow, pow_mul]; norm_num
  have hc : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 := (centralBinom_cast_pos (k + 1)).ne'
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [h24, show 2 * (k + 1) + 2 * n + 1 = 2 * (k + 1) + (2 * n + 1) by omega,
    pow_add x (2 * (k + 1)) (2 * n + 1)]
  push_cast at hk1 ⊢
  have hden : 2 * ((k : ℝ) + 1) + (2 * (n : ℝ) + 1) =
      2 * ((k : ℝ) + 1) + 2 * (n : ℝ) + 1 := by ring
  rw [hden]; field_simp [hc, hk1]

/-- Odd-shift central-binomial power-series tail identity (`tsum` form) for $|x| < 1$ and
$n \in \mathbb{N}$:
$$\frac{2n + 1}{2^{2n + 1}}\binom{2n}{n}
\sum_{k=1}^\infty \frac{4^k}{\binom{2k}{k} k}\cdot\frac{x^{2k + 2n + 1}}{2k + 2n + 1}
= \sqrt{1 - x^2}\arcsin x \sum_{j=n+1}^\infty \binom{2j}{j}\left(\frac{x}{2}\right)^{2j}
- 2\sum_{j=n+1}^\infty \frac{\binom{2j}{j}}{2j + 1}\left(\frac{x}{2}\right)^{2j + 1}.$$ -/
theorem odd_centralBinom_mul_tsum_pow_odd_eq_tail_sub_tail {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    (2 * (n : ℝ) + 1) / 2 ^ (2 * n + 1) * ((2 * n).choose n : ℝ) *
      (∑' k : ℕ,
        4 ^ (k + 1) / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
          (x ^ (2 * (k + 1) + 2 * n + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ) + 1))) =
      √(1 - x ^ 2) * Real.arcsin x *
          (∑' j : ℕ,
            ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) * (x / 2) ^ (2 * (n + 1 + j))) -
        2 * ∑' j : ℕ,
          ((2 * (n + 1 + j)).choose (n + 1 + j) : ℝ) /
            (2 * ((n + 1 + j : ℕ) : ℝ) + 1) * (x / 2) ^ (2 * (n + 1 + j) + 1) := by
  rw [(hasSum_odd_centralBinom_mul_pow_odd_eq_tail_sub_tail hx n).tsum_eq]
  have hc : ((2 * n).choose n : ℝ) ≠ 0 := (centralBinom_cast_pos n).ne'
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
  field_simp [hc, h2n1, h2pow]

/-- At $n = 1$ and $x = 1 / 2$ ($|1 / 2| < 1$), even after replacing the misprinted index
$\binom{2j}{j}$ by $\binom{2k}{k}$ in the odd-shift tail formula, omitting the denominator factor
$k$ leaves all three series summable while making the left-hand side strictly larger than the
right-hand side. -/
theorem not_printed_eq_4_21_at_one_one_half :
    Summable (fun k : ℕ ↦
      4 ^ (k + 1) / ((2 * (k + 1)).choose (k + 1) : ℝ) *
        ((1 / 2 : ℝ) ^ (2 * (k + 1) + 2 * 1 + 1) /
          (2 * ((k + 1 : ℕ) : ℝ) + 2 * (1 : ℝ) + 1))) ∧
    Summable (fun j : ℕ ↦
      ((2 * (1 + 1 + j)).choose (1 + 1 + j) : ℝ) * ((1 / 2 : ℝ) / 2) ^ (2 * (1 + 1 + j))) ∧
    Summable (fun j : ℕ ↦
      ((2 * (1 + 1 + j)).choose (1 + 1 + j) : ℝ) /
        (2 * ((1 + 1 + j : ℕ) : ℝ) + 1) * ((1 / 2 : ℝ) / 2) ^ (2 * (1 + 1 + j) + 1)) ∧
    (2 * (1 : ℝ) + 1) / 2 ^ (2 * 1 + 1) * ((2 * 1).choose 1 : ℝ) *
      (∑' k : ℕ,
        4 ^ (k + 1) / ((2 * (k + 1)).choose (k + 1) : ℝ) *
          ((1 / 2 : ℝ) ^ (2 * (k + 1) + 2 * 1 + 1) /
            (2 * ((k + 1 : ℕ) : ℝ) + 2 * (1 : ℝ) + 1))) ≠
      √(1 - (1 / 2 : ℝ) ^ 2) * Real.arcsin (1 / 2 : ℝ) *
          (∑' j : ℕ,
            ((2 * (1 + 1 + j)).choose (1 + 1 + j) : ℝ) * ((1 / 2 : ℝ) / 2) ^ (2 * (1 + 1 + j))) -
        2 * ∑' j : ℕ,
          ((2 * (1 + 1 + j)).choose (1 + 1 + j) : ℝ) /
            (2 * ((1 + 1 + j : ℕ) : ℝ) + 1) * ((1 / 2 : ℝ) / 2) ^ (2 * (1 + 1 + j) + 1) := by
  have hx : |(1 / 2 : ℝ)| < 1 := by norm_num
  let p : ℕ → ℝ := fun k ↦
    4 ^ (k + 1) / ((2 * (k + 1)).choose (k + 1) : ℝ) *
      ((1 / 2 : ℝ) ^ (2 * (k + 1) + 2 * 1 + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (1 : ℝ) + 1))
  let r : ℕ → ℝ := fun k ↦
    4 ^ (k + 1) / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
      ((1 / 2 : ℝ) ^ (2 * (k + 1) + 2 * 1 + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (1 : ℝ) + 1))
  have hp_sum : Summable p := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le
      (fun k ↦ by dsimp only [p]; have := centralBinom_cast_pos (k + 1); positivity)
      (fun k ↦ ?_) hgeom
    dsimp only [p]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hsqrt_le : √((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have hsq : (√((k + 1 : ℕ) : ℝ)) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hk_pos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ)]
    have hcoef : 4 ^ (k + 1) / ((2 * (k + 1)).choose (k + 1) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) :=
      (four_pow_div_centralBinom_succ_le k).trans (by linarith)
    have hpow : (1 / 2 : ℝ) ^ (2 * (k + 1) + 2 * 1 + 1) ≤ (1 / 4 : ℝ) ^ k := by
      rw [show 2 * (k + 1) + 2 * 1 + 1 = 2 * k + 5 by omega, pow_add, pow_mul]
      have : (1 / 2 : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ 5 = (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by
        rw [pow_mul]; norm_num; ring
      rw [← pow_mul, this]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    have hdiv_le : (1 / 2 : ℝ) ^ (2 * (k + 1) + 2 * 1 + 1) /
        (2 * ((k + 1 : ℕ) : ℝ) + 2 * (1 : ℝ) + 1) ≤
        (1 / 4 : ℝ) ^ k / (2 * ((k + 1 : ℕ) : ℝ)) :=
      (div_le_div_of_nonneg_right hpow (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    calc 4 ^ (k + 1) / ((2 * (k + 1)).choose (k + 1) : ℝ) *
          ((1 / 2 : ℝ) ^ (2 * (k + 1) + 2 * 1 + 1) /
            (2 * ((k + 1 : ℕ) : ℝ) + 2 * (1 : ℝ) + 1))
        ≤ (2 * ((k + 1 : ℕ) : ℝ)) * ((1 / 4 : ℝ) ^ k / (2 * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul hcoef hdiv_le (by positivity) (by positivity)
      _ = (1 / 4 : ℝ) ^ k := mul_div_cancel₀ _ (by positivity)
  have hsumC : Summable (fun j : ℕ ↦
      ((2 * (1 + 1 + j)).choose (1 + 1 + j) : ℝ) * ((1 / 2 : ℝ) / 2) ^ (2 * (1 + 1 + j))) := by
    have hc := (hasSum_nat_add_iff' (f := fun j : ℕ ↦
      ((2 * j).choose j : ℝ) * ((1 / 2 : ℝ) / 2) ^ (2 * j)) 2).mpr
      (hasSum_centralBinom_mul_half_pow hx)
    exact hc.summable.congr fun j ↦ by rw [show j + 2 = 1 + 1 + j by omega]
  have hsumH := (hasSum_centralBinom_odd_half_pow_tail 1 (x := (1 / 2 : ℝ)) hx.le).summable
  refine ⟨hp_sum, hsumC, hsumH, ?_⟩
  have hrep := odd_centralBinom_mul_tsum_pow_odd_eq_tail_sub_tail hx 1
  simp only [Nat.cast_one] at hrep
  rw [← hrep]
  have hr_sum : Summable r := by
    simpa only [r, Nat.cast_one] using
      (hasSum_odd_centralBinom_mul_pow_odd_eq_tail_sub_tail hx 1).summable
  have hr_le_p : r ≤ p := fun k ↦ by
    dsimp only [r, p]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hc_pos := centralBinom_cast_pos (k + 1)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hc_pos (le_mul_of_one_le_right hc_pos.le hk1))
      (by positivity)
  have hr_lt_p : r 1 < p 1 := by dsimp only [r, p]; norm_num [Nat.choose]
  have htsum_lt : (∑' k : ℕ, r k) < ∑' k : ℕ, p k :=
    hr_sum.tsum_lt_tsum hr_le_p hr_lt_p hp_sum
  have hpref_pos : (0 : ℝ) < (2 * (1 : ℝ) + 1) / 2 ^ (2 * 1 + 1) * ((2 * 1).choose 1 : ℝ) := by
    norm_num
  exact (mul_lt_mul_of_pos_left htsum_lt hpref_pos).ne'

end Papers.arxiv_2511_18032
