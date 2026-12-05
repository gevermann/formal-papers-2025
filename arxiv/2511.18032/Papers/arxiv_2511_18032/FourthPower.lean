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

public import Papers.arxiv_2511_18032.ThirdPower

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourth-Power Arcsine Moments and Even-Harmonic Central-Binomial Series

This module formalizes Section 7 of Dilcher and Vignat (`arXiv:2511.18032v1`) on
the fourth power $f(x) = (\arcsin x)^4$. Specifically, we establish:

1. The closed-form evaluation of the fourth-power moment integral
   $$I_\nu^{(4)}(x) = \int_0^x t^\nu (\arcsin t)^4\,dt$$
   for all $\nu \in \mathbb{N}$ and $|x| \le 1$ in terms of the auxiliary polynomials
   $f_\nu^{(4)} = f_\nu^{(1)}$, $g_\nu^{(4)} = 4 g_\nu^{(1)}$, $h_\nu^{(4)} = 2 h_\nu^{(3)}$,
   $u_\nu^{(4)} = 4 u_\nu^{(3)}$, and $w_\nu^{(4)}$, together with the derivative relation
   $(w_\nu^{(4)})' = -u_\nu^{(4)}$ and $w_\nu^{(4)}(0) = 0$.
2. Infinite central-binomial series evaluations involving the reciprocal even-square partial sums
   $H(k) = \sum_{j=1}^{k-1} \frac{1}{(2j)^2}$ (`evenHarmonicSq`):
   $$\sum_{k=1}^\infty \frac{4^k H(k) x^{2k}}{\binom{2k}{k} k (2k + n)}$$
   for all even $n \ge 0$ and odd $n \ge 1$ on $|x| \le 1$, $x \ne 0$, extending from $|x| < 1$ to
   the boundary $x = \pm 1$ via uniform convergence on $[-1, 1]$.
3. Boundary specializations at $x = 1$ yielding closed-form representations for
   $\sum_{k=1}^\infty \frac{4^k H(k)}{\binom{2k}{k} k (2k + n)}$ in terms of $\pi^4$ and $\pi^2$,
   together with formal verification that the literal printed prefactors in the even-$n$ formulas
   differ by a factor of $1 / 2$.

## Main declarations (in `namespace Papers.arxiv_2511_18032`)

* `arcsinMoment4`, `arcsinMomentF4`, `arcsinMomentG4`, `arcsinMomentH4`,
  `arcsinMomentU4`, `arcsinMomentW4`: fourth-power moment integral $I_\nu^{(4)}(x)$ and
  auxiliary polynomials $f_\nu^{(4)}$, $g_\nu^{(4)}$, $h_\nu^{(4)}$, $u_\nu^{(4)}$, $w_\nu^{(4)}$.
* `hasDerivAt_arcsinMomentW4`, `differentiable_arcsinMomentW4`,
  `continuous_arcsinMomentW4`: derivative $(w_\nu^{(4)})' = -u_\nu^{(4)}$ and regularity of
  $w_\nu^{(4)}$.
* `arcsinMoment4_eq`: closed-form formula for $I_\nu^{(4)}(x)$ when $|x| \le 1$.
* `hasSum_four_pow_evenHarmonicSq_even`, `tsum_four_pow_evenHarmonicSq_even`,
  `hasSum_four_pow_evenHarmonicSq_odd`, `tsum_four_pow_evenHarmonicSq_odd`:
  even-harmonic central-binomial series evaluations for even and odd $n$ on $|x| \le 1$, $x \ne 0$.
* `hasSum_four_pow_evenHarmonicSq_at_one_even`,
  `tsum_four_pow_evenHarmonicSq_at_one_even`,
  `hasSum_four_pow_evenHarmonicSq_at_one_odd`,
  `tsum_four_pow_evenHarmonicSq_at_one_odd`: boundary specializations at $x = 1$.
* `not_printed_eq_6_11`, `not_printed_eq_6_13`: summability, strict positivity, and
  disproof of the literal printed even-$n$ prefactors for every even $n \ge 0$.

## Source correspondence

* Section 7, eq. `(6.2)` — `arcsinMoment4`, `arcsinMoment4_def`,
  `arcsinMoment4_zero_right`.
* Lemma 7.1, eqs. `(6.3)`–`(6.10)` — `arcsinMomentF4`,
  `arcsinMomentG4`, `arcsinMomentH4`, `arcsinMomentU4`, `arcsinMomentW4`,
  `hasDerivAt_arcsinMomentW4`, `arcsinMoment4_eq`.
* Theorem 7.2, eqs. `(6.11)`–`(6.12)` —
  `hasSum_four_pow_evenHarmonicSq_even`, `tsum_four_pow_evenHarmonicSq_even`,
  `not_printed_eq_6_11`, `hasSum_four_pow_evenHarmonicSq_odd`,
  `tsum_four_pow_evenHarmonicSq_odd`.
* Corollary 7.3, eqs. `(6.13)`–`(6.14)` —
  `hasSum_four_pow_evenHarmonicSq_at_one_even`,
  `tsum_four_pow_evenHarmonicSq_at_one_even`, `not_printed_eq_6_13`,
  `hasSum_four_pow_evenHarmonicSq_at_one_odd`,
  `tsum_four_pow_evenHarmonicSq_at_one_odd`.

## Formalization Notes

* **Factor of $1 / 2$ in `(6.11)` and `(6.13)`**: In the
  proof of Theorem 7.2, dividing
  $12 \sum_{k=1}^\infty \frac{4^k H(k) x^{2k}}{\binom{2k}{k} k (2k + n)} =
  (\arcsin x)^4 - x^{-n} n I_{n-1}^{(4)}(x)$ by $12$ for even $n = 2\ell + 2$ produces the
  prefactor $\binom{n}{n/2} / (2 (2x)^n)$ rather than the printed $\binom{n}{n/2} / (2x)^n$ in
  `(6.11)`. Consequently, specializing at $x = 1$ in Corollary 7.3 yields the
  prefactor $\binom{n}{n/2} / 2^{n+4}$ rather than the printed $\binom{n}{n/2} / 2^{n+3}$ in
  `(6.13)` (for instance, at $n = 0$ and $x = 1$ the series equals $(\arcsin 1)^4 / 12 =
  \pi^4 / 192$, whereas printed `(6.11)` and `(6.13)` evaluate to $\pi^4 / 96$). Note that the
  downstream limit `(6.15)` in Section 8 instead requires multiplying by $3 \cdot 2^{n+4} /
  \binom{n}{n/2} = 6 \cdot 2^{n+3} / \binom{n}{n/2}$ on the odd branch; we formalize the corrected
  even-$n$ identities in `hasSum_four_pow_evenHarmonicSq_even`,
  `tsum_four_pow_evenHarmonicSq_even`, `hasSum_four_pow_evenHarmonicSq_at_one_even`, and
  `tsum_four_pow_evenHarmonicSq_at_one_even`, and establish that the literal printed formulas
  differ by a factor of $2$ (and hence do not hold for any even $n \ge 0$ and nonzero
  $x \in [-1, 1]$) in `not_printed_eq_6_11` and `not_printed_eq_6_13`.
-/

public section

namespace Papers.arxiv_2511_18032

open Filter Finset Real
open scoped Topology

/-! ### Fourth-power moment integral and auxiliary polynomials -/

private lemma centralBinom_cast_pos (n : ℕ) : (0 : ℝ) < ((2 * n).choose n : ℝ) := by
  exact_mod_cast Nat.centralBinom_pos n

private lemma centralBinom_cast_succ_mul (j : ℕ) :
    ((j : ℝ) + 1) * ((2 * (j + 1)).choose (j + 1) : ℝ) =
      2 * (2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ j
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast h

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, Finset.sum_range_succ]

/-- The fourth-power arcsine moment integral
$I_\nu^{(4)}(x) = \int_0^x t^\nu (\arcsin t)^4\,dt$. -/
noncomputable def arcsinMoment4 (ν : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t ^ ν * Real.arcsin t ^ 4

/-- Explicit integral unfolding of `arcsinMoment4`. -/
theorem arcsinMoment4_def (ν : ℕ) (x : ℝ) :
    arcsinMoment4 ν x = ∫ t in (0 : ℝ)..x, t ^ ν * Real.arcsin t ^ 4 := by rfl

@[simp, grind =]
theorem arcsinMoment4_zero_right (ν : ℕ) : arcsinMoment4 ν 0 = 0 := by simp [arcsinMoment4]

/-- The polynomial factor $f_\nu^{(4)}(x) = f_\nu^{(1)}(x)$ multiplying $(\arcsin x)^4$ in the
closed form of $I_\nu^{(4)}(x)$. -/
noncomputable def arcsinMomentF4 (ν : ℕ) (x : ℝ) : ℝ := arcsinMomentF1 ν x

/-- Explicit unfolding of `arcsinMomentF4`. -/
theorem arcsinMomentF4_def (ν : ℕ) (x : ℝ) : arcsinMomentF4 ν x = arcsinMomentF1 ν x := by rfl

@[simp, grind =]
theorem arcsinMomentF4_eq_arcsinMomentF1 (ν : ℕ) (x : ℝ) :
    arcsinMomentF4 ν x = arcsinMomentF1 ν x := by rfl

/-- The polynomial factor $g_\nu^{(4)}(x) = 4 g_\nu^{(1)}(x)$ multiplying
$\sqrt{1 - x^2}(\arcsin x)^3$ in the closed form of $I_\nu^{(4)}(x)$. -/
noncomputable def arcsinMomentG4 (ν : ℕ) (x : ℝ) : ℝ := 4 * arcsinMomentG1 ν x

/-- Explicit unfolding of `arcsinMomentG4`. -/
theorem arcsinMomentG4_def (ν : ℕ) (x : ℝ) : arcsinMomentG4 ν x = 4 * arcsinMomentG1 ν x := by rfl

@[simp, grind =]
theorem arcsinMomentG4_eq_four_mul_arcsinMomentG1 (ν : ℕ) (x : ℝ) :
    arcsinMomentG4 ν x = 4 * arcsinMomentG1 ν x := by rfl

/-- The polynomial factor $h_\nu^{(4)}(x) = 2 h_\nu^{(3)}(x)$ multiplying $(\arcsin x)^2$ in the
closed form of $I_\nu^{(4)}(x)$. -/
noncomputable def arcsinMomentH4 (ν : ℕ) (x : ℝ) : ℝ := 2 * arcsinMomentH3 ν x

/-- Explicit unfolding of `arcsinMomentH4`. -/
theorem arcsinMomentH4_def (ν : ℕ) (x : ℝ) : arcsinMomentH4 ν x = 2 * arcsinMomentH3 ν x := by rfl

@[simp, grind =]
theorem arcsinMomentH4_eq_two_mul_arcsinMomentH3 (ν : ℕ) (x : ℝ) :
    arcsinMomentH4 ν x = 2 * arcsinMomentH3 ν x := by rfl

/-- The polynomial factor $u_\nu^{(4)}(x) = 4 u_\nu^{(3)}(x)$ multiplying
$\sqrt{1 - x^2}\arcsin x$ in the closed form of $I_\nu^{(4)}(x)$. -/
noncomputable def arcsinMomentU4 (ν : ℕ) (x : ℝ) : ℝ := 4 * arcsinMomentU3 ν x

/-- Explicit unfolding of `arcsinMomentU4`. -/
theorem arcsinMomentU4_def (ν : ℕ) (x : ℝ) : arcsinMomentU4 ν x = 4 * arcsinMomentU3 ν x := by rfl

@[simp, grind =]
theorem arcsinMomentU4_eq_four_mul_arcsinMomentU3 (ν : ℕ) (x : ℝ) :
    arcsinMomentU4 ν x = 4 * arcsinMomentU3 ν x := by rfl

/-- The polynomial term $w_\nu^{(4)}(x)$ in the closed form of $I_\nu^{(4)}(x)$, defined by nested
harmonic and central-binomial sums according to the parity of $\nu$. -/
noncomputable def arcsinMomentW4 (ν : ℕ) (x : ℝ) : ℝ :=
  if ν % 2 = 0 then
    (let ℓ := ν / 2;
    3 * 4 ^ (ℓ + 2) / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
      ∑ r ∈ Finset.range (ℓ + 1),
        (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
          (((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)))
  else
    (let ℓ := ν / 2;
    6 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 2) *
      ∑ r ∈ Finset.Icc 1 (ℓ + 1),
        (∑ j ∈ Finset.Icc r (ℓ + 1), 1 / (j : ℝ) ^ 2) *
          ((2 * x) ^ (2 * r) / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2)))

/-- Explicit conditional unfolding of `arcsinMomentW4`. -/
theorem arcsinMomentW4_def (ν : ℕ) (x : ℝ) :
    arcsinMomentW4 ν x =
      if ν % 2 = 0 then
        (let ℓ := ν / 2;
        3 * 4 ^ (ℓ + 2) / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
          ∑ r ∈ Finset.range (ℓ + 1),
            (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
              (((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)))
      else
        (let ℓ := ν / 2;
        6 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 2) *
          ∑ r ∈ Finset.Icc 1 (ℓ + 1),
            (∑ j ∈ Finset.Icc r (ℓ + 1), 1 / (j : ℝ) ^ 2) *
              ((2 * x) ^ (2 * r) / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2))) := by
  rfl

/-- Even-index evaluation of $w_{2\ell}^{(4)}(x)$. -/
@[simp, grind =]
theorem arcsinMomentW4_two_mul (ℓ : ℕ) (x : ℝ) :
    arcsinMomentW4 (2 * ℓ) x =
      3 * 4 ^ (ℓ + 2) / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
        ∑ r ∈ Finset.range (ℓ + 1),
          (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
            (((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)) := by
  simp [arcsinMomentW4]

/-- Odd-index evaluation of $w_{2\ell + 1}^{(4)}(x)$. -/
@[simp, grind =]
theorem arcsinMomentW4_two_mul_add_one (ℓ : ℕ) (x : ℝ) :
    arcsinMomentW4 (2 * ℓ + 1) x =
      6 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 2) *
        ∑ r ∈ Finset.Icc 1 (ℓ + 1),
          (∑ j ∈ Finset.Icc r (ℓ + 1), 1 / (j : ℝ) ^ 2) *
            ((2 * x) ^ (2 * r) / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2)) := by
  have hmod : (2 * ℓ + 1) % 2 = 1 := by omega
  have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
  simp [arcsinMomentW4, hmod, hdiv]

@[simp, grind =]
theorem arcsinMomentW4_zero_right (ν : ℕ) : arcsinMomentW4 ν 0 = 0 := by
  rcases ν.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · simp [arcsinMomentW4_two_mul]
  · rw [arcsinMomentW4_two_mul_add_one]
    have hsum : (∑ r ∈ Finset.Icc 1 (ℓ + 1),
        (∑ j ∈ Finset.Icc r (ℓ + 1), 1 / (j : ℝ) ^ 2) *
          ((2 * (0 : ℝ)) ^ (2 * r) / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2))) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        simp [zero_pow (by omega : 2 * r ≠ 0)]
    rw [hsum, mul_zero]

/-- For every $\nu \in \mathbb{N}$ and $x \in \mathbb{R}$, $w_\nu^{(4)}$ has derivative
$-u_\nu^{(4)}(x)$ at $x$. -/
theorem hasDerivAt_arcsinMomentW4 (ν : ℕ) (x : ℝ) :
    HasDerivAt (arcsinMomentW4 ν) (-arcsinMomentU4 ν x) x := by
  rcases ν.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · have heq : arcsinMomentW4 (2 * ℓ) = fun y : ℝ ↦
        3 * 4 ^ (ℓ + 2) / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
          ∑ r ∈ Finset.range (ℓ + 1),
            (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
              (((2 * r).choose r : ℝ) * (y / 2) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)) :=
      funext (arcsinMomentW4_two_mul ℓ)
    rw [heq, arcsinMomentU4_eq_four_mul_arcsinMomentU3, arcsinMomentU3_two_mul]
    have hsum : HasDerivAt
        (fun y : ℝ ↦ ∑ r ∈ Finset.range (ℓ + 1),
          (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
            (((2 * r).choose r : ℝ) * (y / 2) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)))
        (∑ r ∈ Finset.range (ℓ + 1),
          (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
            (((2 * r).choose r : ℝ) * ((1 / 2 : ℝ) * (x / 2) ^ (2 * r)))) x := by
      refine HasDerivAt.fun_sum fun r _ ↦ ?_
      have hp : HasDerivAt (fun y : ℝ ↦ (y / 2) ^ (2 * r + 1))
          (((2 * r + 1 : ℕ) : ℝ) * (x / 2) ^ (2 * r) * (1 / 2)) x := by
        simpa using ((hasDerivAt_id' x).div_const (2 : ℝ)).fun_pow (2 * r + 1)
      have h2r1 : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
      refine (((hp.const_mul (((2 * r).choose r : ℝ))).div_const (2 * (r : ℝ) + 1)).const_mul
        (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2)).congr_deriv ?_
      push_cast; field_simp [h2r1]
    have hsum_eq : (∑ r ∈ Finset.range (ℓ + 1),
        (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
          (((2 * r).choose r : ℝ) * ((1 / 2 : ℝ) * (x / 2) ^ (2 * r)))) =
        (1 / 2 : ℝ) * ∑ r ∈ Finset.range (ℓ + 1),
          (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
            ((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine (hsum.const_mul
      (3 * 4 ^ (ℓ + 2) / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)))).congr_deriv ?_
    have h4 : (4 : ℝ) ^ (ℓ + 2) = 16 * 4 ^ ℓ := by rw [pow_add]; norm_num; ring
    rw [hsum_eq, h4]; ring
  · have heq : arcsinMomentW4 (2 * ℓ + 1) = fun y : ℝ ↦
        6 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 2) *
          ∑ r ∈ Finset.range (ℓ + 1),
            (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
              ((2 * y) ^ (2 * (r + 1)) /
                (((2 * (r + 1)).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2)) := by
      ext y; rw [arcsinMomentW4_two_mul_add_one, sum_Icc_one_eq_sum_range]
    rw [heq, arcsinMomentU4_eq_four_mul_arcsinMomentU3, arcsinMomentU3_two_mul_add_one]
    have hsum : HasDerivAt
        (fun y : ℝ ↦ ∑ r ∈ Finset.range (ℓ + 1),
          (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
            ((2 * y) ^ (2 * (r + 1)) /
              (((2 * (r + 1)).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2)))
        (∑ r ∈ Finset.range (ℓ + 1),
          (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
            (2 * ((2 * x) ^ (2 * r + 1) /
              ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ))))) x := by
      refine HasDerivAt.fun_sum fun r _ ↦ ?_
      have hp : HasDerivAt (fun y : ℝ ↦ (2 * y) ^ (2 * (r + 1)))
          (((2 * (r + 1) : ℕ) : ℝ) * (2 * x) ^ (2 * r + 1) * 2) x := by
        have hsub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
        simpa [hsub] using ((hasDerivAt_id' x).const_mul (2 : ℝ)).fun_pow (2 * (r + 1))
      refine ((hp.div_const
        (((2 * (r + 1)).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2)).const_mul
          (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2)).congr_deriv ?_
      have hrel := centralBinom_cast_succ_mul r
      have hden : ((2 * (r + 1)).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 =
          2 * (2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ) * ((r : ℝ) + 1) := by
        push_cast; linear_combination ((r : ℝ) + 1) * hrel
      have hc0 : ((2 * r).choose r : ℝ) ≠ 0 := (centralBinom_cast_pos r).ne'
      have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
      have h2r1 : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
      rw [hden]
      push_cast
      field_simp [hc0, hr1, h2r1]
    have hsum_eq : (∑ r ∈ Finset.range (ℓ + 1),
        (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
          (2 * ((2 * x) ^ (2 * r + 1) / ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ))))) =
        2 * ∑ r ∈ Finset.range (ℓ + 1),
          (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
            ((2 * x) ^ (2 * r + 1) / ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine (hsum.const_mul
      (6 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 2))).congr_deriv ?_
    rw [hsum_eq]; ring

/-- The polynomial $w_\nu^{(4)}$ is differentiable on all of $\mathbb{R}$. -/
theorem differentiable_arcsinMomentW4 (ν : ℕ) : Differentiable ℝ (arcsinMomentW4 ν) :=
  fun x ↦ (hasDerivAt_arcsinMomentW4 ν x).differentiableAt

/-- The polynomial $w_\nu^{(4)}$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_arcsinMomentW4 (ν : ℕ) : Continuous (arcsinMomentW4 ν) :=
  (differentiable_arcsinMomentW4 ν).continuous

/-- Closed-form evaluation of the fourth-power arcsine moment integral
$I_\nu^{(4)}(x) = \int_0^x t^\nu (\arcsin t)^4\,dt$ for all $\nu \in \mathbb{N}$ and $|x| \le 1$. -/
theorem arcsinMoment4_eq (ν : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    arcsinMoment4 ν x =
      1 / ((ν : ℝ) + 1) *
        (arcsinMomentF4 ν x * Real.arcsin x ^ 4 +
          arcsinMomentG4 ν x * √(1 - x ^ 2) * Real.arcsin x ^ 3 +
          arcsinMomentH4 ν x * Real.arcsin x ^ 2 +
          arcsinMomentU4 ν x * √(1 - x ^ 2) * Real.arcsin x +
          arcsinMomentW4 ν x) := by
  let R : ℝ → ℝ := fun t ↦
    1 / ((ν : ℝ) + 1) *
      (arcsinMomentF4 ν t * Real.arcsin t ^ 4 +
        arcsinMomentG4 ν t * √(1 - t ^ 2) * Real.arcsin t ^ 3 +
        arcsinMomentH4 ν t * Real.arcsin t ^ 2 +
        arcsinMomentU4 ν t * √(1 - t ^ 2) * Real.arcsin t +
        arcsinMomentW4 ν t)
  have hF_cont : Continuous (arcsinMomentF4 ν) := (differentiable_arcsinMomentF1 ν).continuous
  have hG_cont : Continuous (arcsinMomentG4 ν) := continuous_const.mul (continuous_arcsinMomentG1 ν)
  have hH_cont : Continuous (arcsinMomentH4 ν) := continuous_const.mul (continuous_arcsinMomentH3 ν)
  have hU_cont : Continuous (arcsinMomentU4 ν) := continuous_const.mul (continuous_arcsinMomentU3 ν)
  have hW_cont : Continuous (arcsinMomentW4 ν) := continuous_arcsinMomentW4 ν
  have hR_cont : Continuous R := by unfold R; fun_prop
  have hR_zero : R 0 = 0 := by simp [R]
  have hx' := abs_le.mp hx
  have hR_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) x) (max (0 : ℝ) x),
      HasDerivAt R (t ^ ν * Real.arcsin t ^ 4) t := by
    intro t ht
    have ht1 : -1 < t := lt_of_le_of_lt (le_min (by norm_num) hx'.1) ht.1
    have ht2 : t < 1 := lt_of_lt_of_le ht.2 (max_le (by norm_num) hx'.2)
    have hpos : 0 < 1 - t ^ 2 := by nlinarith
    have hs : √(1 - t ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
    have harcsin : HasDerivAt Real.arcsin (1 / √(1 - t ^ 2)) t := hasDerivAt_arcsin ht1.ne' ht2.ne
    have harcsin_sq : HasDerivAt (fun y : ℝ ↦ Real.arcsin y ^ 2)
        (2 * Real.arcsin t / √(1 - t ^ 2)) t := by
      convert harcsin.pow 2 using 1; push_cast; ring
    have harcsin_cube : HasDerivAt (fun y : ℝ ↦ Real.arcsin y ^ 3)
        (3 * Real.arcsin t ^ 2 / √(1 - t ^ 2)) t := by
      convert harcsin.pow 3 using 1; push_cast; ring
    have harcsin_fourth : HasDerivAt (fun y : ℝ ↦ Real.arcsin y ^ 4)
        (4 * Real.arcsin t ^ 3 / √(1 - t ^ 2)) t := by
      convert harcsin.pow 4 using 1; push_cast; ring
    have hsqrt_deriv : HasDerivAt (fun y : ℝ ↦ √(1 - y ^ 2)) (-t / √(1 - t ^ 2)) t := by
      have hp : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_sub 1 using 1; ring
      refine (_root_.HasDerivAt.sqrt hp hpos.ne').congr_deriv ?_; field_simp
    have hd1 : HasDerivAt (fun y : ℝ ↦ arcsinMomentF4 ν y * Real.arcsin y ^ 4)
        (((ν : ℝ) + 1) * t ^ ν * Real.arcsin t ^ 4 +
          arcsinMomentF1 ν t * (4 * Real.arcsin t ^ 3 / √(1 - t ^ 2))) t :=
      (hasDerivAt_arcsinMomentF1 ν t).mul harcsin_fourth
    have hdG4 : HasDerivAt (arcsinMomentG4 ν) (4 * deriv (arcsinMomentG1 ν) t) t :=
      ((differentiable_arcsinMomentG1 ν t).hasDerivAt).const_mul 4
    have hd2 : HasDerivAt (fun y : ℝ ↦ arcsinMomentG4 ν y * √(1 - y ^ 2) * Real.arcsin y ^ 3)
        ((4 * deriv (arcsinMomentG1 ν) t * √(1 - t ^ 2) +
            4 * arcsinMomentG1 ν t * (-t / √(1 - t ^ 2))) * Real.arcsin t ^ 3 +
          4 * arcsinMomentG1 ν t * √(1 - t ^ 2) * (3 * Real.arcsin t ^ 2 / √(1 - t ^ 2))) t :=
      (hdG4.mul hsqrt_deriv).mul harcsin_cube
    have hdH4 : HasDerivAt (arcsinMomentH4 ν) (2 * (-2 * arcsinMomentG3 ν t)) t :=
      (hasDerivAt_arcsinMomentH3 ν t).const_mul 2
    have hd3 : HasDerivAt (fun y : ℝ ↦ arcsinMomentH4 ν y * Real.arcsin y ^ 2)
        (2 * (-2 * arcsinMomentG3 ν t) * Real.arcsin t ^ 2 +
          2 * arcsinMomentH3 ν t * (2 * Real.arcsin t / √(1 - t ^ 2))) t :=
      hdH4.mul harcsin_sq
    have hdU4 : HasDerivAt (arcsinMomentU4 ν) (4 * deriv (arcsinMomentU3 ν) t) t :=
      ((differentiable_arcsinMomentU3 ν t).hasDerivAt).const_mul 4
    have hd4 : HasDerivAt (fun y : ℝ ↦ arcsinMomentU4 ν y * √(1 - y ^ 2) * Real.arcsin y)
        ((4 * deriv (arcsinMomentU3 ν) t * √(1 - t ^ 2) +
            4 * arcsinMomentU3 ν t * (-t / √(1 - t ^ 2))) * Real.arcsin t +
          4 * arcsinMomentU3 ν t * √(1 - t ^ 2) * (1 / √(1 - t ^ 2))) t :=
      (hdU4.mul hsqrt_deriv).mul harcsin
    have hd5 : HasDerivAt (arcsinMomentW4 ν) (-arcsinMomentU4 ν t) t :=
      hasDerivAt_arcsinMomentW4 ν t
    have hd_inner := (((hd1.add hd2).add hd3).add hd4).add hd5
    refine (hd_inner.const_mul (1 / ((ν : ℝ) + 1))).congr_deriv ?_
    have hDG : t * arcsinMomentG1 ν t + (t ^ 2 - 1) * deriv (arcsinMomentG1 ν) t =
        arcsinMomentF1 ν t := by simpa [diffOpD_def] using diffOpD_arcsinMomentG1 ν t
    have hDU : t * arcsinMomentU3 ν t + (t ^ 2 - 1) * deriv (arcsinMomentU3 ν) t =
        arcsinMomentH3 ν t := by simpa [diffOpD_def] using diffOpD_arcsinMomentU3 ν t
    have hnu : ((ν : ℝ) + 1) ≠ 0 := by positivity
    rw [arcsinMomentG3_eq_three_mul_arcsinMomentG1, arcsinMomentU4_eq_four_mul_arcsinMomentU3,
      ← hDG, ← hDU]
    field_simp
    rw [sq_sqrt hpos.le]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ ν * Real.arcsin t ^ 4)
      MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ ν * Real.arcsin t ^ 4).intervalIntegrable 0 x
  rw [arcsinMoment4_def,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hR_cont.continuousOn
      (fun t ht ↦ (hR_deriv t ht).hasDerivWithinAt) hint,
    hR_zero, sub_zero]

/-! ### Shifted even-harmonic central-binomial power series on `[-1, 1]` -/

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

private lemma norm_pow_mul_four_pow_evenHarmonicSq_le (n k : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖y ^ n * (4 ^ (k + 1) * evenHarmonicSq (k + 1) * y ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))‖ ≤
      (Real.pi ^ 2 / 24) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  let c : ℝ := 4 ^ (k + 1) / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
    (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < ((2 * (k + 1)).choose (k + 1) : ℝ) := centralBinom_cast_pos (k + 1)
  have hH0 : 0 ≤ evenHarmonicSq (k + 1) := evenHarmonicSq_nonneg (k + 1)
  have hcoef_pos : 0 < c := by dsimp [c]; positivity
  have hterm : y ^ n * (4 ^ (k + 1) * evenHarmonicSq (k + 1) * y ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) =
      evenHarmonicSq (k + 1) * c * y ^ (n + 2 * (k + 1)) := by dsimp [c]; rw [pow_add]; ring
  rw [hterm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hH0, abs_of_pos hcoef_pos, abs_pow]
  have hrpow : √((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hk_pos.ne']; norm_num
  have hc_bound : c ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    calc c ≤ (4 ^ (k + 1) / ((2 * (k + 1)).choose (k + 1) : ℝ)) *
            (1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
          dsimp [c]; rw [div_mul_div_comm, mul_one, mul_assoc]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith) hc_pos.le)
      _ ≤ (2 * √((k + 1 : ℕ) : ℝ)) * (1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (four_pow_div_centralBinom_succ_le k) (by positivity)
      _ = 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← hrpow]; field_simp [hk_pos.ne', Real.sqrt_ne_zero'.mpr hk_pos]
          rw [Real.sq_sqrt hk_pos.le]
  calc evenHarmonicSq (k + 1) * c * |y| ^ (n + 2 * (k + 1))
      ≤ evenHarmonicSq (k + 1) * c * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg y) hy_abs) (mul_nonneg hH0 hcoef_pos.le)
    _ ≤ (Real.pi ^ 2 / 24) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [mul_one]
        exact mul_le_mul (evenHarmonicSq_le_pi_sq_div_twenty_four (k + 1)) hc_bound
          hcoef_pos.le (by positivity)

private lemma hasSum_pow_mul_four_pow_evenHarmonicSq (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
      x ^ n * (4 ^ (k + 1) * evenHarmonicSq (k + 1) * x ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))))
      ((1 / 12 : ℝ) *
        (Real.arcsin x ^ 4 * x ^ n - (n : ℝ) *
          (1 / (((n - 1 : ℕ) : ℝ) + 1) *
            (arcsinMomentF4 (n - 1) x * Real.arcsin x ^ 4 +
              arcsinMomentG4 (n - 1) x * √(1 - x ^ 2) * Real.arcsin x ^ 3 +
              arcsinMomentH4 (n - 1) x * Real.arcsin x ^ 2 +
              arcsinMomentU4 (n - 1) x * √(1 - x ^ 2) * Real.arcsin x +
              arcsinMomentW4 (n - 1) x)))) := by
  let g : ℕ → ℝ → ℝ := fun k y ↦ y ^ n * (4 ^ (k + 1) * evenHarmonicSq (k + 1) * y ^ (2 * (k + 1)) /
    (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
  let F : ℝ → ℝ := fun y ↦ (1 / 12 : ℝ) * (Real.arcsin y ^ 4 * y ^ n - (n : ℝ) *
    (1 / (((n - 1 : ℕ) : ℝ) + 1) * (arcsinMomentF4 (n - 1) y * Real.arcsin y ^ 4 +
      arcsinMomentG4 (n - 1) y * √(1 - y ^ 2) * Real.arcsin y ^ 3 +
      arcsinMomentH4 (n - 1) y * Real.arcsin y ^ 2 +
      arcsinMomentU4 (n - 1) y * √(1 - y ^ 2) * Real.arcsin y + arcsinMomentW4 (n - 1) y)))
  have h_open : ∀ y : ℝ, |y| < 1 → HasSum (fun k ↦ g k y) (F y) := fun y hy ↦ by
    let c : ℕ → ℝ := fun m ↦ 4 ^ m * evenHarmonicSq m / (((2 * m).choose m : ℝ) * (m : ℝ))
    have hf : ∀ z : ℝ, |z| < 1 → HasSum (fun k : ℕ ↦
        c (k + 1) * (z ^ (2 * (k + 1)) / ((2 * (k + 1) : ℕ) : ℝ)))
        ((1 / 12 : ℝ) * Real.arcsin z ^ 4) := fun z hz ↦ by
      refine ((hasSum_arcsin_fourth hz.le).mul_left (1 / 12 : ℝ)).congr_fun fun k ↦ ?_
      dsimp only [c]
      have hc : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 := (centralBinom_cast_pos (k + 1)).ne'
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hk1 ⊢; field_simp [hc, hk1]; ring
    have hmain := hasSum_even_mul_pow_div_add_eq_sub_integral n hf hy
    have hint_eq : (∫ t in (0 : ℝ)..y, t ^ (n - 1) * ((1 / 12 : ℝ) * Real.arcsin t ^ 4)) =
        (1 / 12 : ℝ) * arcsinMoment4 (n - 1) y := by
      rw [arcsinMoment4_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hint_eq, arcsinMoment4_eq (n - 1) hy.le] at hmain
    have hrhs : (1 / 12 : ℝ) * Real.arcsin y ^ 4 * y ^ n - (n : ℝ) * ((1 / 12 : ℝ) *
        (1 / (((n - 1 : ℕ) : ℝ) + 1) * (arcsinMomentF4 (n - 1) y * Real.arcsin y ^ 4 +
          arcsinMomentG4 (n - 1) y * √(1 - y ^ 2) * Real.arcsin y ^ 3 +
          arcsinMomentH4 (n - 1) y * Real.arcsin y ^ 2 +
          arcsinMomentU4 (n - 1) y * √(1 - y ^ 2) * Real.arcsin y +
          arcsinMomentW4 (n - 1) y))) = F y := by dsimp only [F]; ring
    rw [hrhs] at hmain
    refine hmain.congr_fun fun k ↦ ?_
    dsimp only [c, g]
    have hc : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 := (centralBinom_cast_pos (k + 1)).ne'
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkn : (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)) ≠ 0 := by positivity
    rw [pow_add y (2 * (k + 1)) n]; push_cast at hk1 hkn ⊢; field_simp [hc, hk1, hkn]
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  have hu : Summable (fun k : ℕ ↦ (Real.pi ^ 2 / 24) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) :=
    summable_inv_succ_rpow_three_halves.mul_left (Real.pi ^ 2 / 24)
  let S : ℝ → ℝ := fun y ↦ ∑' k : ℕ, g k y
  have hS_cont : ContinuousOn S (Set.Icc (-1) 1) :=
    continuousOn_tsum (fun k ↦ by dsimp [g]; fun_prop) hu
      fun k y hy ↦ norm_pow_mul_four_pow_evenHarmonicSq_le n k hy
  have hF4_cont : Continuous (arcsinMomentF4 (n - 1)) :=
    (differentiable_arcsinMomentF1 (n - 1)).continuous
  have hG4_cont : Continuous (arcsinMomentG4 (n - 1)) :=
    continuous_const.mul (continuous_arcsinMomentG1 (n - 1))
  have hH4_cont : Continuous (arcsinMomentH4 (n - 1)) :=
    continuous_const.mul (continuous_arcsinMomentH3 (n - 1))
  have hU4_cont : Continuous (arcsinMomentU4 (n - 1)) :=
    continuous_const.mul (continuous_arcsinMomentU3 (n - 1))
  have hW4_cont : Continuous (arcsinMomentW4 (n - 1)) := continuous_arcsinMomentW4 (n - 1)
  have hF_cont : ContinuousOn F (Set.Icc (-1) 1) :=
    (by unfold F; fun_prop : Continuous F).continuousOn
  let seq : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 2)) * x
  have hseq_Ioo : ∀ m : ℕ, seq m ∈ Set.Ioo (-1 : ℝ) 1 := fun m ↦ by
    have hc_pos : 0 < 1 - 1 / ((m : ℝ) + 2) := by
      have : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith); linarith
    have hc_lt : 1 - 1 / ((m : ℝ) + 2) < 1 := by
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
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
  have hSx : S x = F x := tendsto_nhds_unique ((hS_cont x hx_mem).tendsto.comp hseq_tendsto)
    (hSF_eq ▸ (hF_cont x hx_mem).tendsto.comp hseq_tendsto)
  change HasSum (fun k ↦ g k x) (F x)
  rw [← hSx]
  exact (Summable.of_norm_bounded hu fun k ↦
    norm_pow_mul_four_pow_evenHarmonicSq_le n k hx_mem).hasSum

private lemma hasSum_pow_mul_four_pow_evenHarmonicSq_two_mul (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦ x ^ (2 * m) * (4 ^ (k + 1) * evenHarmonicSq (k + 1) * x ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + ((2 * m : ℕ) : ℝ)))))
      (((2 * m).choose m : ℝ) / (2 * 2 ^ (2 * m)) *
        (Real.arcsin x ^ 4 / 6 - √(1 - x ^ 2) / 3 * Real.arcsin x ^ 3 *
            (∑ j ∈ Finset.range m,
              (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          Real.arcsin x ^ 2 / 2 *
            (∑ j ∈ Finset.Icc 1 m,
              ((2 * x) ^ (2 * j) / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) +
          √(1 - x ^ 2) / 2 * Real.arcsin x * (∑ r ∈ Finset.range m,
              (∑ j ∈ Finset.Icc (r + 1) m, 1 / (j : ℝ) ^ 2) *
                ((2 * x) ^ (2 * r + 1) / (((2 * r).choose r : ℝ) * (2 * (r : ℝ) + 1)))) -
          (1 / 4 : ℝ) * ∑ r ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc r m, 1 / (j : ℝ) ^ 2) *
            ((2 * x) ^ (2 * r) / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2)))) := by
  convert hasSum_pow_mul_four_pow_evenHarmonicSq (2 * m) hx using 1
  cases m with
  | zero => simp; ring
  | succ ℓ =>
    have hpred : 2 * (ℓ + 1) - 1 = 2 * ℓ + 1 := by omega
    have h2 : 2 * (ℓ + 1) = 2 * ℓ + 2 := by omega
    rw [hpred, arcsinMomentF4_eq_arcsinMomentF1, arcsinMomentF1_two_mul_add_one,
      arcsinMomentG4_eq_four_mul_arcsinMomentG1, arcsinMomentG1_two_mul_add_one,
      arcsinMomentH4_eq_two_mul_arcsinMomentH3, arcsinMomentH3_two_mul_add_one,
      arcsinMomentH2_two_mul_add_one, arcsinMomentU4_eq_four_mul_arcsinMomentU3,
      arcsinMomentU3_two_mul_add_one, arcsinMomentW4_two_mul_add_one, h2]
    have h4 : (2 : ℝ) ^ (2 * ℓ + 2) = 4 ^ (ℓ + 1) := by
      rw [show 2 * ℓ + 2 = 2 * (ℓ + 1) by omega, pow_mul]; norm_num
    have h42 : (4 : ℝ) ^ (ℓ + 2) = 4 * 4 ^ (ℓ + 1) := by rw [pow_succ]; ring
    have hsum1 : (∑ j ∈ Finset.range (ℓ + 1),
        (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) =
        ∑ j ∈ Finset.range (ℓ + 1),
          (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (((2 * j).choose j : ℝ))]
    have hsum2 : (∑ j ∈ Finset.Icc 1 (ℓ + 1),
        ((2 * x) ^ (2 * j) / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) =
        (∑ j ∈ Finset.Icc 1 (ℓ + 1),
          (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) -
          ∑ j ∈ Finset.Icc 1 (ℓ + 1), 1 / (j : ℝ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_mul, one_mul, div_mul_eq_div_mul_one_div]
    have hsum3 : (∑ r ∈ Finset.range (ℓ + 1),
        (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
          ((2 * x) ^ (2 * r + 1) / (((2 * r).choose r : ℝ) * (2 * (r : ℝ) + 1)))) =
        ∑ r ∈ Finset.range (ℓ + 1), (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
          ((2 * x) ^ (2 * r + 1) / ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ))) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm (((2 * r).choose r : ℝ))]
    have hden : (((2 * ℓ + 1 : ℕ) : ℝ) + 1) = ((2 * ℓ + 2 : ℕ) : ℝ) := by push_cast; ring
    have hne : ((2 * ℓ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4ne : (4 : ℝ) ^ (ℓ + 1) ≠ 0 := by positivity
    rw [h4, h42, hsum1, hsum2, hsum3, hden]; field_simp [hne, h4ne]; ring

private lemma hasSum_pow_mul_four_pow_evenHarmonicSq_two_mul_add_one (ℓ : ℕ) {x : ℝ}
    (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
      x ^ (2 * ℓ + 1) * (4 ^ (k + 1) * evenHarmonicSq (k + 1) * x ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + ((2 * ℓ + 1 : ℕ) : ℝ)))))
      (2 ^ (2 * ℓ + 1) / (((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ).choose ℓ : ℝ)) *
        (-(√(1 - x ^ 2) / 6) * Real.arcsin x ^ 3 *
            (∑ j ∈ Finset.Icc 0 ℓ, ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) +
          Real.arcsin x ^ 2 * (∑ j ∈ Finset.Icc 0 ℓ,
            ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
          √(1 - x ^ 2) * Real.arcsin x * (∑ r ∈ Finset.Icc 0 ℓ,
            (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
              ((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r)) -
          2 * ∑ r ∈ Finset.Icc 0 ℓ, (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
            (((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)))) := by
  convert hasSum_pow_mul_four_pow_evenHarmonicSq (2 * ℓ + 1) hx using 1
  have hpred : 2 * ℓ + 1 - 1 = 2 * ℓ := by omega
  rw [hpred, arcsinMomentF4_eq_arcsinMomentF1, arcsinMomentF1_two_mul,
    arcsinMomentG4_eq_four_mul_arcsinMomentG1, arcsinMomentG1_two_mul,
    arcsinMomentH4_eq_two_mul_arcsinMomentH3, arcsinMomentH3_two_mul, arcsinMomentH2_two_mul,
    arcsinMomentU4_eq_four_mul_arcsinMomentU3, arcsinMomentU3_two_mul,
    arcsinMomentW4_two_mul, ← Nat.range_succ_eq_Icc_zero ℓ]
  have h2pow : (2 : ℝ) ^ (2 * ℓ + 1) = 2 * 4 ^ ℓ := by
    rw [pow_add, pow_one, pow_mul]; norm_num; ring
  have h4succ : (4 : ℝ) ^ (ℓ + 1) = 4 * 4 ^ ℓ := by rw [pow_succ]; ring
  have h42 : (4 : ℝ) ^ (ℓ + 2) = 16 * 4 ^ ℓ := by rw [pow_add]; norm_num; ring
  have hsum_eq : (∑ j ∈ Finset.range (ℓ + 1),
      ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) =
      ∑ j ∈ Finset.range (ℓ + 1),
        ((2 * j).choose j : ℝ) * ((x / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden : (((2 * ℓ : ℕ) : ℝ) + 1) = ((2 * ℓ + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2l1 : ((2 * ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2l1' : (2 * (ℓ : ℝ) + 1) = ((2 * ℓ + 1 : ℕ) : ℝ) := by push_cast; ring
  have hc : ((2 * ℓ).choose ℓ : ℝ) ≠ 0 := (centralBinom_cast_pos ℓ).ne'
  rw [h2pow, h4succ, h42, hsum_eq, hden, h2l1']; field_simp [h2l1, hc]; ring

/-- Even-harmonic central-binomial series evaluation (`HasSum` form) for even $n \ge 0$ and
$|x| \le 1$, $x \ne 0$:
$$\sum_{k=1}^\infty \frac{4^k H(k) x^{2k}}{\binom{2k}{k} k (2k + n)}
= \frac{\binom{n}{n/2}}{2 (2x)^n}
\left(\frac{(\arcsin x)^4}{6} - \frac{\sqrt{1 - x^2}}{3}(\arcsin x)^3
\sum_{j=0}^{n/2 - 1} \frac{(2x)^{2j+1}}{\binom{2j}{j}(2j + 1)} +
\frac{(\arcsin x)^2}{2} \sum_{j=1}^{n/2} \left(\frac{(2x)^{2j}}{\binom{2j}{j}} - 1\right)
\frac{1}{j^2} +
\frac{\sqrt{1 - x^2}}{2}\arcsin x \sum_{r=0}^{n/2 - 1}
\left(\sum_{j=r+1}^{n/2} \frac{1}{j^2}\right)\frac{(2x)^{2r+1}}{\binom{2r}{r}(2r + 1)} -
\frac{1}{4}\sum_{r=1}^{n/2} \left(\sum_{j=r}^{n/2} \frac{1}{j^2}\right)
\frac{(2x)^{2r}}{\binom{2r}{r} r^2}\right).$$ -/
theorem hasSum_four_pow_evenHarmonicSq_even {n : ℕ} (hn : Even n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    HasSum (fun k : ℕ ↦
      4 ^ (k + 1) * evenHarmonicSq (k + 1) * x ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      ((n.choose (n / 2) : ℝ) / (2 * (2 * x) ^ n) *
        (Real.arcsin x ^ 4 / 6 -
          √(1 - x ^ 2) / 3 * Real.arcsin x ^ 3 *
            (∑ j ∈ Finset.range (n / 2),
              (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          Real.arcsin x ^ 2 / 2 *
            (∑ j ∈ Finset.Icc 1 (n / 2),
              ((2 * x) ^ (2 * j) / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) +
          √(1 - x ^ 2) / 2 * Real.arcsin x *
            (∑ r ∈ Finset.range (n / 2),
              (∑ j ∈ Finset.Icc (r + 1) (n / 2), 1 / (j : ℝ) ^ 2) *
                ((2 * x) ^ (2 * r + 1) / (((2 * r).choose r : ℝ) * (2 * (r : ℝ) + 1)))) -
          (1 / 4 : ℝ) *
            ∑ r ∈ Finset.Icc 1 (n / 2),
              (∑ j ∈ Finset.Icc r (n / 2), 1 / (j : ℝ) ^ 2) *
                ((2 * x) ^ (2 * r) / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2)))) := by
  rcases hn with ⟨m, rfl⟩
  rw [show m + m = 2 * m by omega, show (2 * m) / 2 = m by omega]
  have h := (hasSum_pow_mul_four_pow_evenHarmonicSq_two_mul m hx).mul_left (x ^ (2 * m))⁻¹
  have hxn : x ^ (2 * m) ≠ 0 := pow_ne_zero _ hx0
  have h2pow : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have hrhs : (x ^ (2 * m))⁻¹ * (((2 * m).choose m : ℝ) / (2 * 2 ^ (2 * m))) =
      ((2 * m).choose m : ℝ) / (2 * (2 * x) ^ (2 * m)) := by rw [mul_pow]; field_simp [hxn, h2pow]
  rw [← mul_assoc, hrhs] at h
  exact h.congr_fun fun k ↦ (inv_mul_cancel_left₀ hxn _).symm

/-- Even-harmonic central-binomial series evaluation (`tsum` form) for even $n \ge 0$ and
$|x| \le 1$, $x \ne 0$. -/
theorem tsum_four_pow_evenHarmonicSq_even {n : ℕ} (hn : Even n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    (∑' k : ℕ, 4 ^ (k + 1) * evenHarmonicSq (k + 1) * x ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) =
      (n.choose (n / 2) : ℝ) / (2 * (2 * x) ^ n) *
        (Real.arcsin x ^ 4 / 6 - √(1 - x ^ 2) / 3 * Real.arcsin x ^ 3 *
            (∑ j ∈ Finset.range (n / 2),
              (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          Real.arcsin x ^ 2 / 2 * (∑ j ∈ Finset.Icc 1 (n / 2),
            ((2 * x) ^ (2 * j) / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) +
          √(1 - x ^ 2) / 2 * Real.arcsin x * (∑ r ∈ Finset.range (n / 2),
            (∑ j ∈ Finset.Icc (r + 1) (n / 2), 1 / (j : ℝ) ^ 2) *
              ((2 * x) ^ (2 * r + 1) / (((2 * r).choose r : ℝ) * (2 * (r : ℝ) + 1)))) -
          (1 / 4 : ℝ) * ∑ r ∈ Finset.Icc 1 (n / 2), (∑ j ∈ Finset.Icc r (n / 2), 1 / (j : ℝ) ^ 2) *
            ((2 * x) ^ (2 * r) / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2))) :=
  (hasSum_four_pow_evenHarmonicSq_even hn hx hx0).tsum_eq

/-- Even-harmonic central-binomial series evaluation (`HasSum` form) for odd $n \ge 1$ and
$|x| \le 1$, $x \ne 0$:
$$\sum_{k=1}^\infty \frac{4^k H(k) x^{2k}}{\binom{2k}{k} k (2k + n)}
= \frac{(2 / x)^n}{n \binom{n - 1}{(n - 1)/2}}
\left(-\frac{\sqrt{1 - x^2}}{6}(\arcsin x)^3
\sum_{j=0}^{(n-1)/2} \binom{2j}{j}\left(\frac{x}{2}\right)^{2j} +
(\arcsin x)^2 \sum_{j=0}^{(n-1)/2} \frac{\binom{2j}{j}\left(\frac{x}{2}\right)^{2j+1}}{2j + 1} +
\sqrt{1 - x^2}\arcsin x \sum_{r=0}^{(n-1)/2}
\left(\sum_{j=r}^{(n-1)/2} \frac{1}{(2j + 1)^2}\right)\binom{2r}{r}\left(\frac{x}{2}\right)^{2r} -
2\sum_{r=0}^{(n-1)/2} \left(\sum_{j=r}^{(n-1)/2} \frac{1}{(2j + 1)^2}\right)
\frac{\binom{2r}{r}\left(\frac{x}{2}\right)^{2r+1}}{2r + 1}\right).$$ -/
theorem hasSum_four_pow_evenHarmonicSq_odd {n : ℕ} (hn : Odd n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    HasSum (fun k : ℕ ↦ 4 ^ (k + 1) * evenHarmonicSq (k + 1) * x ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      ((2 / x) ^ n / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) *
        (-(√(1 - x ^ 2) / 6) * Real.arcsin x ^ 3 *
            (∑ j ∈ Finset.Icc 0 ((n - 1) / 2), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) +
          Real.arcsin x ^ 2 * (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
            ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
          √(1 - x ^ 2) * Real.arcsin x * (∑ r ∈ Finset.Icc 0 ((n - 1) / 2),
            (∑ j ∈ Finset.Icc r ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) *
              ((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r)) -
          2 * ∑ r ∈ Finset.Icc 0 ((n - 1) / 2),
            (∑ j ∈ Finset.Icc r ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) *
              (((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)))) := by
  rcases hn with ⟨ℓ, rfl⟩
  rw [show 2 * ℓ + 1 - 1 = 2 * ℓ by omega, show (2 * ℓ) / 2 = ℓ by omega]
  have h := (hasSum_pow_mul_four_pow_evenHarmonicSq_two_mul_add_one ℓ hx).mul_left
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

/-- Even-harmonic central-binomial series evaluation (`tsum` form) for odd $n \ge 1$ and
$|x| \le 1$, $x \ne 0$. -/
theorem tsum_four_pow_evenHarmonicSq_odd {n : ℕ} (hn : Odd n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    (∑' k : ℕ, 4 ^ (k + 1) * evenHarmonicSq (k + 1) * x ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) =
      (2 / x) ^ n / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) *
        (-(√(1 - x ^ 2) / 6) * Real.arcsin x ^ 3 *
            (∑ j ∈ Finset.Icc 0 ((n - 1) / 2), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) +
          Real.arcsin x ^ 2 * (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
            ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
          √(1 - x ^ 2) * Real.arcsin x * (∑ r ∈ Finset.Icc 0 ((n - 1) / 2),
            (∑ j ∈ Finset.Icc r ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) *
              ((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r)) -
          2 * ∑ r ∈ Finset.Icc 0 ((n - 1) / 2),
            (∑ j ∈ Finset.Icc r ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) *
              (((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r + 1) / (2 * (r : ℝ) + 1))) :=
  (hasSum_four_pow_evenHarmonicSq_odd hn hx hx0).tsum_eq

/-! ### Boundary specializations at `x = 1` and errata counterexamples -/

private lemma two_mul_half_pow_odd (m : ℕ) :
    (2 : ℝ) * ((1 : ℝ) / 2) ^ (2 * m + 1) = 1 / 4 ^ m := by
  rw [one_div_pow, pow_add, pow_one, pow_mul]
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  norm_num; field_simp [h4]

/-- Boundary even-harmonic central-binomial series evaluation (`HasSum` form) at $x = 1$ for even
$n \ge 0$:
$$\sum_{k=1}^\infty \frac{4^k H(k)}{\binom{2k}{k} k (2k + n)}
= \frac{\binom{n}{n/2}}{2^{n+4}}\left(\frac{\pi^4}{12} +
\pi^2 \sum_{j=1}^{n/2} \left(\frac{4^j}{\binom{2j}{j}} - 1\right)\frac{1}{j^2} -
2\sum_{r=1}^{n/2} \left(\sum_{j=r}^{n/2} \frac{1}{j^2}\right)\frac{4^r}{\binom{2r}{r} r^2}\right).$$
-/
theorem hasSum_four_pow_evenHarmonicSq_at_one_even {n : ℕ} (hn : Even n) :
    HasSum (fun k : ℕ ↦ 4 ^ (k + 1) * evenHarmonicSq (k + 1) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      ((n.choose (n / 2) : ℝ) / 2 ^ (n + 4) *
        (Real.pi ^ 4 / 12 + Real.pi ^ 2 * (∑ j ∈ Finset.Icc 1 (n / 2),
            (4 ^ j / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) -
          2 * ∑ r ∈ Finset.Icc 1 (n / 2), (∑ j ∈ Finset.Icc r (n / 2), 1 / (j : ℝ) ^ 2) *
            (4 ^ r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2)))) := by
  convert (hasSum_four_pow_evenHarmonicSq_even hn (x := 1) (by norm_num) one_ne_zero).congr_fun
    (fun k ↦ by rw [one_pow, mul_one]) using 1
  have hsum1 : (∑ j ∈ Finset.Icc 1 (n / 2),
      ((2 * (1 : ℝ)) ^ (2 * j) / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) =
      ∑ j ∈ Finset.Icc 1 (n / 2),
        (4 ^ j / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [mul_one, pow_mul]; norm_num
  have hsum2 : (∑ r ∈ Finset.Icc 1 (n / 2),
      (∑ j ∈ Finset.Icc r (n / 2), 1 / (j : ℝ) ^ 2) *
        ((2 * (1 : ℝ)) ^ (2 * r) / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2))) =
      ∑ r ∈ Finset.Icc 1 (n / 2), (∑ j ∈ Finset.Icc r (n / 2), 1 / (j : ℝ) ^ 2) *
        (4 ^ r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2)) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [mul_one, pow_mul]; norm_num
  rw [hsum1, hsum2, Real.arcsin_one, one_pow, sub_self, Real.sqrt_zero, mul_one,
    pow_add (2 : ℝ) n 4]; ring

/-- Boundary even-harmonic central-binomial series evaluation (`tsum` form) at $x = 1$ for even
$n \ge 0$. -/
theorem tsum_four_pow_evenHarmonicSq_at_one_even {n : ℕ} (hn : Even n) :
    (∑' k : ℕ, 4 ^ (k + 1) * evenHarmonicSq (k + 1) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) =
      (n.choose (n / 2) : ℝ) / 2 ^ (n + 4) *
        (Real.pi ^ 4 / 12 + Real.pi ^ 2 * (∑ j ∈ Finset.Icc 1 (n / 2),
            (4 ^ j / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) -
          2 * ∑ r ∈ Finset.Icc 1 (n / 2), (∑ j ∈ Finset.Icc r (n / 2), 1 / (j : ℝ) ^ 2) *
            (4 ^ r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2))) :=
  (hasSum_four_pow_evenHarmonicSq_at_one_even hn).tsum_eq

/-- Boundary even-harmonic central-binomial series evaluation (`HasSum` form) at $x = 1$ for odd
$n \ge 1$:
$$\sum_{k=1}^\infty \frac{4^k H(k)}{\binom{2k}{k} k (2k + n)}
= \frac{2^n}{n \binom{n - 1}{(n - 1)/2}}
\sum_{r=0}^{(n-1)/2} \left(\frac{\pi^2}{8} -
\sum_{j=r}^{(n-1)/2} \frac{1}{(2j + 1)^2}\right)\frac{\binom{2r}{r}}{(2r + 1) 4^r}.$$ -/
theorem hasSum_four_pow_evenHarmonicSq_at_one_odd {n : ℕ} (hn : Odd n) :
    HasSum (fun k : ℕ ↦ 4 ^ (k + 1) * evenHarmonicSq (k + 1) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      (2 ^ n / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) *
        ∑ r ∈ Finset.Icc 0 ((n - 1) / 2),
          (Real.pi ^ 2 / 8 - ∑ j ∈ Finset.Icc r ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) *
            (((2 * r).choose r : ℝ) / ((2 * (r : ℝ) + 1) * 4 ^ r))) := by
  convert (hasSum_four_pow_evenHarmonicSq_odd hn (x := 1) (by norm_num) one_ne_zero).congr_fun
    (fun k ↦ by rw [one_pow, mul_one]) using 1
  have hterm : ∀ r : ℕ,
      ((2 * r).choose r : ℝ) * ((1 : ℝ) / 2) ^ (2 * r + 1) / (2 * (r : ℝ) + 1) =
        (1 / 2 : ℝ) * (((2 * r).choose r : ℝ) / ((2 * (r : ℝ) + 1) * 4 ^ r)) := fun r ↦ by
    have hhalf : ((1 : ℝ) / 2) ^ (2 * r + 1) = (1 / 2 : ℝ) * (1 / 4 ^ r) := by
      linarith [two_mul_half_pow_odd r]
    rw [hhalf]
    have h2r1 : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [h2r1, h4]
  have hcomb : (Real.pi / 2) ^ 2 * (∑ r ∈ Finset.Icc 0 ((n - 1) / 2),
        ((2 * r).choose r : ℝ) * ((1 : ℝ) / 2) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)) -
      2 * (∑ r ∈ Finset.Icc 0 ((n - 1) / 2),
        (∑ j ∈ Finset.Icc r ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) *
          (((2 * r).choose r : ℝ) * ((1 : ℝ) / 2) ^ (2 * r + 1) / (2 * (r : ℝ) + 1))) =
      ∑ r ∈ Finset.Icc 0 ((n - 1) / 2),
        (Real.pi ^ 2 / 8 - ∑ j ∈ Finset.Icc r ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) *
          (((2 * r).choose r : ℝ) / ((2 * (r : ℝ) + 1) * 4 ^ r)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hterm r]; ring
  rw [Real.arcsin_one, one_pow, sub_self, Real.sqrt_zero, div_one]
  linear_combination -2 ^ n / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) * hcomb

/-- Boundary even-harmonic central-binomial series evaluation (`tsum` form) at $x = 1$ for odd
$n \ge 1$. -/
theorem tsum_four_pow_evenHarmonicSq_at_one_odd {n : ℕ} (hn : Odd n) :
    (∑' k : ℕ, 4 ^ (k + 1) * evenHarmonicSq (k + 1) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) =
      2 ^ n / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) *
        ∑ r ∈ Finset.Icc 0 ((n - 1) / 2),
          (Real.pi ^ 2 / 8 - ∑ j ∈ Finset.Icc r ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) *
            (((2 * r).choose r : ℝ) / ((2 * (r : ℝ) + 1) * 4 ^ r)) :=
  (hasSum_four_pow_evenHarmonicSq_at_one_odd hn).tsum_eq

private lemma tsum_four_pow_evenHarmonicSq_pos {n : ℕ} (hn : Even n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    0 < ∑' k : ℕ, 4 ^ (k + 1) * evenHarmonicSq (k + 1) * x ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))) := by
  refine (hasSum_four_pow_evenHarmonicSq_even hn hx hx0).summable.tsum_pos (fun k ↦ ?_) 1 ?_
  · have hH : 0 ≤ evenHarmonicSq (k + 1) := evenHarmonicSq_nonneg (k + 1)
    have hx_even : 0 ≤ x ^ (2 * (k + 1)) := by rw [pow_mul']; exact sq_nonneg (x ^ (k + 1))
    have hc : (0 : ℝ) < ((2 * (k + 1)).choose (k + 1) : ℝ) := centralBinom_cast_pos (k + 1)
    positivity
  · have hH2 : evenHarmonicSq 2 = 1 / 4 := by
      rw [evenHarmonicSq_succ (k := 1) le_rfl, evenHarmonicSq_one]; norm_num
    have hx4 : 0 < x ^ 4 := by positivity
    have hc2 : (0 : ℝ) < ((2 * (1 + 1)).choose (1 + 1) : ℝ) := centralBinom_cast_pos 2
    rw [show 1 + 1 = 2 from rfl, hH2, show 2 * 2 = 4 from rfl]; positivity

/-- For every even $n \ge 0$ and nonzero $x \in [-1, 1]$, the even-harmonic central-binomial series
$\sum_{k=1}^\infty \frac{4^k H(k) x^{2k}}{\binom{2k}{k} k (2k + n)}$ is summable and strictly
positive, while the literal printed formula with prefactor $\binom{n}{n/2} / (2x)^n$ (omitting the
denominator factor $2$) equals twice the series sum and therefore fails to hold. -/
theorem not_printed_eq_6_11 {n : ℕ} (hn : Even n) {x : ℝ} (hx : |x| ≤ 1) (hx0 : x ≠ 0) :
    Summable (fun k : ℕ ↦ 4 ^ (k + 1) * evenHarmonicSq (k + 1) * x ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) ∧
    0 < (∑' k : ℕ, 4 ^ (k + 1) * evenHarmonicSq (k + 1) * x ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) ∧
    (∑' k : ℕ, 4 ^ (k + 1) * evenHarmonicSq (k + 1) * x ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) ≠
      (n.choose (n / 2) : ℝ) / (2 * x) ^ n *
        (Real.arcsin x ^ 4 / 6 - √(1 - x ^ 2) / 3 * Real.arcsin x ^ 3 *
            (∑ j ∈ Finset.range (n / 2),
              (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          Real.arcsin x ^ 2 / 2 * (∑ j ∈ Finset.Icc 1 (n / 2),
            ((2 * x) ^ (2 * j) / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) +
          √(1 - x ^ 2) / 2 * Real.arcsin x * (∑ r ∈ Finset.range (n / 2),
            (∑ j ∈ Finset.Icc (r + 1) (n / 2), 1 / (j : ℝ) ^ 2) *
              ((2 * x) ^ (2 * r + 1) / (((2 * r).choose r : ℝ) * (2 * (r : ℝ) + 1)))) -
          (1 / 4 : ℝ) * ∑ r ∈ Finset.Icc 1 (n / 2), (∑ j ∈ Finset.Icc r (n / 2), 1 / (j : ℝ) ^ 2) *
            ((2 * x) ^ (2 * r) / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2))) := by
  refine ⟨(hasSum_four_pow_evenHarmonicSq_even hn hx hx0).summable,
    tsum_four_pow_evenHarmonicSq_pos hn hx hx0, fun hprinted ↦ ?_⟩
  have htsum := tsum_four_pow_evenHarmonicSq_even hn hx hx0
  have hpos := tsum_four_pow_evenHarmonicSq_pos hn hx hx0
  have h2 : (n.choose (n / 2) : ℝ) / (2 * (2 * x) ^ n) =
      (1 / 2 : ℝ) * ((n.choose (n / 2) : ℝ) / (2 * x) ^ n) := by ring
  rw [h2, mul_assoc] at htsum; linarith

/-- For every even $n \ge 0$, the boundary series
$\sum_{k=1}^\infty \frac{4^k H(k)}{\binom{2k}{k} k (2k + n)}$ at $x = 1$ is summable and strictly
positive, while the literal printed formula with prefactor $\binom{n}{n/2} / 2^{n+3}$ (instead of
$\binom{n}{n/2} / 2^{n+4}$) equals twice the series sum and therefore fails to hold. -/
theorem not_printed_eq_6_13 {n : ℕ} (hn : Even n) :
    Summable (fun k : ℕ ↦ 4 ^ (k + 1) * evenHarmonicSq (k + 1) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) ∧
    0 < (∑' k : ℕ, 4 ^ (k + 1) * evenHarmonicSq (k + 1) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) ∧
    (∑' k : ℕ, 4 ^ (k + 1) * evenHarmonicSq (k + 1) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ)))) ≠
      (n.choose (n / 2) : ℝ) / 2 ^ (n + 3) *
        (Real.pi ^ 4 / 12 + Real.pi ^ 2 * (∑ j ∈ Finset.Icc 1 (n / 2),
            (4 ^ j / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) -
          2 * ∑ r ∈ Finset.Icc 1 (n / 2), (∑ j ∈ Finset.Icc r (n / 2), 1 / (j : ℝ) ^ 2) *
            (4 ^ r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2))) := by
  have hsum := (hasSum_four_pow_evenHarmonicSq_at_one_even hn).summable
  have hpos : 0 < ∑' k : ℕ, 4 ^ (k + 1) * evenHarmonicSq (k + 1) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))) := by
    simpa only [one_pow, mul_one] using
      tsum_four_pow_evenHarmonicSq_pos hn (x := 1) (by norm_num) one_ne_zero
  refine ⟨hsum, hpos, fun hprinted ↦ ?_⟩
  have htsum := tsum_four_pow_evenHarmonicSq_at_one_even hn
  have h2 : (n.choose (n / 2) : ℝ) / 2 ^ (n + 4) =
      (1 / 2 : ℝ) * ((n.choose (n / 2) : ℝ) / 2 ^ (n + 3)) := by
    rw [show n + 4 = (n + 3) + 1 by omega, pow_succ]; ring
  rw [h2, mul_assoc] at htsum; linarith

end Papers.arxiv_2511_18032
