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

public import Papers.arxiv_2511_18032.PowerSeriesTransform
public import Papers.arxiv_2511_18032.SecondPower

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Third-Power Arcsine Moments and Odd-Harmonic Central-Binomial Series

This module formalizes Section 6 of Dilcher and Vignat (`arXiv:2511.18032v1`) on
the third power $f(x) = (\arcsin x)^3$. Specifically, we establish:

1. The closed-form evaluation of the third-power moment integral
   $$I_\nu^{(3)}(x) = \int_0^x t^\nu (\arcsin t)^3\,dt$$
   for all $\nu \in \mathbb{N}$ and $|x| \le 1$ in terms of the auxiliary polynomials
   $f_\nu^{(3)} = f_\nu^{(1)}$, $g_\nu^{(3)} = 3 g_\nu^{(1)}$, $h_\nu^{(3)}$, $u_\nu^{(3)}$, and
   constant term $w_\nu^{(3)} = -u_\nu^{(3)}(0)$, together with $(h_\nu^{(3)})' = -2 g_\nu^{(3)}$
   and the polynomial differential equation $(\mathcal{D} u_\nu^{(3)})(x) = h_\nu^{(3)}(x)$.
2. Infinite central-binomial series evaluations involving the reciprocal odd-square partial sums
   $G(k) = \sum_{j=0}^{k-1} \frac{1}{(2j + 1)^2}$ (`oddHarmonicSq`):
   $$\sum_{k=0}^\infty \frac{\binom{2k}{k} G(k) x^{2k + 1}}{4^k (2k + 1 + n)}$$
   for all even $n \ge 0$ and odd $n \ge 1$ on $|x| \le 1$, $x \ne 0$, extending from $|x| < 1$ to
   the boundary $x = \pm 1$ via uniform convergence on $[-1, 1]$.
3. Boundary specializations at $x = 1$ yielding closed-form representations for
   $\sum_{k=0}^\infty \frac{\binom{2k}{k} G(k)}{4^k (2k + 1 + n)}$ in terms of $\pi^3$ and $\pi$.

## Main declarations (in `namespace Papers.arxiv_2511_18032`)

* `arcsinMoment3`, `arcsinMomentF3`, `arcsinMomentG3`, `arcsinMomentH3`,
  `arcsinMomentU3`, `arcsinMomentW3`: third-power moment integral $I_\nu^{(3)}(x)$,
  auxiliary polynomials $f_\nu^{(3)}$, $g_\nu^{(3)}$, $h_\nu^{(3)}$, $u_\nu^{(3)}$, and constant
  term $w_\nu^{(3)}$.
* `hasDerivAt_arcsinMomentH3`, `differentiable_arcsinMomentH3`,
  `continuous_arcsinMomentH3`: derivative $(h_\nu^{(3)})' = -2 g_\nu^{(3)}$ and regularity of
  $h_\nu^{(3)}$.
* `differentiable_arcsinMomentU3`, `continuous_arcsinMomentU3`,
  `diffOpD_arcsinMomentU3`: regularity of $u_\nu^{(3)}$ and the polynomial differential
  equation $(\mathcal{D} u_\nu^{(3)})(x) = h_\nu^{(3)}(x)$.
* `arcsinMoment3_eq`: closed-form formula for $I_\nu^{(3)}(x)$ when $|x| \le 1$.
* `hasSum_centralBinom_oddHarmonicSq_even`, `tsum_centralBinom_oddHarmonicSq_even`,
  `hasSum_centralBinom_oddHarmonicSq_odd`, `tsum_centralBinom_oddHarmonicSq_odd`:
  odd-harmonic central-binomial series evaluations for even and odd $n$ on $|x| \le 1$, $x \ne 0$.
* `hasSum_centralBinom_oddHarmonicSq_at_one_even`,
  `tsum_centralBinom_oddHarmonicSq_at_one_even`,
  `hasSum_centralBinom_oddHarmonicSq_at_one_odd`,
  `tsum_centralBinom_oddHarmonicSq_at_one_odd`: boundary specializations at $x = 1$.

## Source correspondence

* Section 6, eq. `(5.2)` — `arcsinMoment3`, `arcsinMoment3_def`,
  `arcsinMoment3_zero_right`.
* Lemma 6.1, eqs. `(5.3)`–`(5.11)` — `arcsinMomentF3`,
  `arcsinMomentG3`, `arcsinMomentH3`, `hasDerivAt_arcsinMomentH3`,
  `arcsinMomentU3`, `diffOpD_arcsinMomentU3`, `arcsinMomentW3`,
  `arcsinMoment3_eq`.
* Theorem 6.2, eqs. `(5.16)`–`(5.17)` —
  `hasSum_centralBinom_oddHarmonicSq_even`, `tsum_centralBinom_oddHarmonicSq_even`,
  `hasSum_centralBinom_oddHarmonicSq_odd`, `tsum_centralBinom_oddHarmonicSq_odd`.
* Corollary 6.3, eqs. `(5.18)`–`(5.19)` —
  `hasSum_centralBinom_oddHarmonicSq_at_one_even`,
  `tsum_centralBinom_oddHarmonicSq_at_one_even`,
  `hasSum_centralBinom_oddHarmonicSq_at_one_odd`,
  `tsum_centralBinom_oddHarmonicSq_at_one_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_18032

open Filter Finset Real
open scoped Topology

/-! ### Third-power moment integral and auxiliary polynomials -/

private lemma centralBinom_cast_pos (n : ℕ) : (0 : ℝ) < ((2 * n).choose n : ℝ) := by
  exact_mod_cast Nat.centralBinom_pos n

private lemma sum_Icc_succ_shift (f : ℕ → ℝ) (r ℓ : ℕ) :
    ∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), f j = ∑ j ∈ Finset.Icc r ℓ, f (j + 1) := by
  induction ℓ with
  | zero =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]; simp
  | succ ℓ ih =>
    by_cases hr : r ≤ ℓ + 1
    · rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top hr, ih]
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]; simp

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ j ∈ Finset.range m, f (j + 1) := by
  cases m with
  | zero => simp
  | succ ℓ => rw [sum_Icc_succ_shift f 0 ℓ, ← Nat.range_succ_eq_Icc_zero ℓ]

private lemma sum_range_sum_Icc_swap (ℓ : ℕ) (a b : ℕ → ℝ) :
    ∑ r ∈ Finset.range (ℓ + 1), (∑ j ∈ Finset.Icc r ℓ, a j) * b r =
      ∑ j ∈ Finset.range (ℓ + 1), a j * ∑ r ∈ Finset.range (j + 1), b r := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    nth_rw 1 [Finset.sum_range_succ]
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hsplit : (∑ r ∈ Finset.range (ℓ + 1), (∑ j ∈ Finset.Icc r (ℓ + 1), a j) * b r) =
        (∑ r ∈ Finset.range (ℓ + 1), (∑ j ∈ Finset.Icc r ℓ, a j) * b r) +
          ∑ r ∈ Finset.range (ℓ + 1), a (ℓ + 1) * b r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r ≤ ℓ + 1 := by have := Finset.mem_range.mp hr; omega
      rw [Finset.sum_Icc_succ_top hr', add_mul]
    rw [hsplit, ih, ← Finset.mul_sum, add_assoc, ← mul_add, ← Finset.sum_range_succ,
      ← Finset.sum_range_succ]

private lemma diffOpD_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (x : ℝ)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    diffOpD (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, diffOpD (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun y : ℝ ↦ ∑ i ∈ insert a s, F i y) = fun y ↦ F a y + ∑ i ∈ s, F i y := by
      ext y; exact Finset.sum_insert ha
    have ha_diff : DifferentiableAt ℝ (F a) x := hF a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, F i y) x :=
      DifferentiableAt.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [heq, diffOpD_add ha_diff hs_diff,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- The third-power arcsine moment integral
$I_\nu^{(3)}(x) = \int_0^x t^\nu (\arcsin t)^3\,dt$. -/
noncomputable def arcsinMoment3 (ν : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t ^ ν * Real.arcsin t ^ 3

/-- Explicit integral unfolding of `arcsinMoment3`. -/
theorem arcsinMoment3_def (ν : ℕ) (x : ℝ) :
    arcsinMoment3 ν x = ∫ t in (0 : ℝ)..x, t ^ ν * Real.arcsin t ^ 3 := by
  rfl

@[simp, grind =]
theorem arcsinMoment3_zero_right (ν : ℕ) : arcsinMoment3 ν 0 = 0 := by
  simp [arcsinMoment3]

/-- The polynomial factor $f_\nu^{(3)}(x) = f_\nu^{(1)}(x)$ multiplying $(\arcsin x)^3$ in the
closed form of $I_\nu^{(3)}(x)$. -/
noncomputable def arcsinMomentF3 (ν : ℕ) (x : ℝ) : ℝ :=
  arcsinMomentF1 ν x

/-- Explicit unfolding of `arcsinMomentF3`. -/
theorem arcsinMomentF3_def (ν : ℕ) (x : ℝ) :
    arcsinMomentF3 ν x = arcsinMomentF1 ν x := by
  rfl

@[simp, grind =]
theorem arcsinMomentF3_eq_arcsinMomentF1 (ν : ℕ) (x : ℝ) :
    arcsinMomentF3 ν x = arcsinMomentF1 ν x := by
  rfl

/-- The polynomial factor $g_\nu^{(3)}(x) = 3 g_\nu^{(1)}(x)$ multiplying
$\sqrt{1 - x^2}(\arcsin x)^2$ in the closed form of $I_\nu^{(3)}(x)$. -/
noncomputable def arcsinMomentG3 (ν : ℕ) (x : ℝ) : ℝ :=
  3 * arcsinMomentG1 ν x

/-- Explicit unfolding of `arcsinMomentG3`. -/
theorem arcsinMomentG3_def (ν : ℕ) (x : ℝ) :
    arcsinMomentG3 ν x = 3 * arcsinMomentG1 ν x := by
  rfl

@[simp, grind =]
theorem arcsinMomentG3_eq_three_mul_arcsinMomentG1 (ν : ℕ) (x : ℝ) :
    arcsinMomentG3 ν x = 3 * arcsinMomentG1 ν x := by
  rfl

/-- The polynomial factor $h_\nu^{(3)}(x)$ multiplying $\arcsin x$ in the closed form of
$I_\nu^{(3)}(x)$: equal to $3 h_\nu^{(2)}(x)$ for even $\nu = 2\ell$, and to
$3 h_\nu^{(2)}(x) + \frac{3\binom{2\ell + 2}{\ell + 1}}{2 \cdot 4^{\ell + 1}}
\sum_{j=1}^{\ell + 1} \frac{1}{j^2}$ for odd $\nu = 2\ell + 1$. -/
noncomputable def arcsinMomentH3 (ν : ℕ) (x : ℝ) : ℝ :=
  if ν % 2 = 0 then
    3 * arcsinMomentH2 ν x
  else
    (let ℓ := ν / 2;
    3 * arcsinMomentH2 ν x +
      3 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
        ∑ j ∈ Finset.Icc 1 (ℓ + 1), 1 / (j : ℝ) ^ 2)

/-- Explicit conditional unfolding of `arcsinMomentH3`. -/
theorem arcsinMomentH3_def (ν : ℕ) (x : ℝ) :
    arcsinMomentH3 ν x =
      if ν % 2 = 0 then
        3 * arcsinMomentH2 ν x
      else
        (let ℓ := ν / 2;
        3 * arcsinMomentH2 ν x +
          3 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
            ∑ j ∈ Finset.Icc 1 (ℓ + 1), 1 / (j : ℝ) ^ 2) := by
  rfl

/-- Even-index evaluation $h_{2\ell}^{(3)}(x) = 3 h_{2\ell}^{(2)}(x)$. -/
@[simp, grind =]
theorem arcsinMomentH3_two_mul (ℓ : ℕ) (x : ℝ) :
    arcsinMomentH3 (2 * ℓ) x = 3 * arcsinMomentH2 (2 * ℓ) x := by
  simp [arcsinMomentH3]

/-- Odd-index evaluation of $h_{2\ell + 1}^{(3)}(x)$ in terms of $h_{2\ell + 1}^{(2)}(x)$ and the
harmonic square sum $\sum_{j=1}^{\ell + 1} 1 / j^2$. -/
@[simp, grind =]
theorem arcsinMomentH3_two_mul_add_one (ℓ : ℕ) (x : ℝ) :
    arcsinMomentH3 (2 * ℓ + 1) x =
      3 * arcsinMomentH2 (2 * ℓ + 1) x +
        3 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
          ∑ j ∈ Finset.Icc 1 (ℓ + 1), 1 / (j : ℝ) ^ 2 := by
  have hmod : (2 * ℓ + 1) % 2 = 1 := by omega
  have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
  simp [arcsinMomentH3, hmod, hdiv]

/-- For every $\nu \in \mathbb{N}$ and $x \in \mathbb{R}$, $h_\nu^{(3)}$ has derivative
$-2 g_\nu^{(3)}(x)$ at $x$. -/
theorem hasDerivAt_arcsinMomentH3 (ν : ℕ) (x : ℝ) :
    HasDerivAt (arcsinMomentH3 ν) (-2 * arcsinMomentG3 ν x) x := by
  have hd2 : HasDerivAt (fun y : ℝ ↦ 3 * arcsinMomentH2 ν y) (-2 * arcsinMomentG3 ν x) x := by
    refine ((hasDerivAt_arcsinMomentH2 ν x).const_mul 3).congr_deriv ?_
    rw [arcsinMomentG2_eq_two_mul_arcsinMomentG1, arcsinMomentG3_eq_three_mul_arcsinMomentG1]
    ring
  rcases ν.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · have heq : arcsinMomentH3 (2 * ℓ) = fun y : ℝ ↦ 3 * arcsinMomentH2 (2 * ℓ) y :=
      funext (arcsinMomentH3_two_mul ℓ)
    rwa [heq]
  · have heq : arcsinMomentH3 (2 * ℓ + 1) = fun y : ℝ ↦
        3 * arcsinMomentH2 (2 * ℓ + 1) y +
          3 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
            ∑ j ∈ Finset.Icc 1 (ℓ + 1), 1 / (j : ℝ) ^ 2 :=
      funext (arcsinMomentH3_two_mul_add_one ℓ)
    rw [heq]
    exact hd2.add_const _

/-- The polynomial $h_\nu^{(3)}$ is differentiable on all of $\mathbb{R}$. -/
theorem differentiable_arcsinMomentH3 (ν : ℕ) : Differentiable ℝ (arcsinMomentH3 ν) :=
  fun x ↦ (hasDerivAt_arcsinMomentH3 ν x).differentiableAt

/-- The polynomial $h_\nu^{(3)}$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_arcsinMomentH3 (ν : ℕ) : Continuous (arcsinMomentH3 ν) :=
  (differentiable_arcsinMomentH3 ν).continuous

/-- The polynomial factor $u_\nu^{(3)}(x)$ multiplying $\sqrt{1 - x^2}$ in the closed form of
$I_\nu^{(3)}(x)$, defined by nested harmonic and central-binomial sums according to the parity of
$\nu$. -/
noncomputable def arcsinMomentU3 (ν : ℕ) (x : ℝ) : ℝ :=
  if ν % 2 = 0 then
    (let ℓ := ν / 2;
    -6 * 4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
      ∑ r ∈ Finset.range (ℓ + 1),
        (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
          ((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r))
  else
    (let ℓ := ν / 2;
    -3 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 2) *
      ∑ r ∈ Finset.range (ℓ + 1),
        (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
          ((2 * x) ^ (2 * r + 1) / ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ))))

/-- Explicit conditional unfolding of `arcsinMomentU3`. -/
theorem arcsinMomentU3_def (ν : ℕ) (x : ℝ) :
    arcsinMomentU3 ν x =
      if ν % 2 = 0 then
        (let ℓ := ν / 2;
        -6 * 4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
          ∑ r ∈ Finset.range (ℓ + 1),
            (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
              ((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r))
      else
        (let ℓ := ν / 2;
        -3 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 2) *
          ∑ r ∈ Finset.range (ℓ + 1),
            (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
              ((2 * x) ^ (2 * r + 1) / ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ)))) := by
  rfl

/-- Even-index evaluation of $u_{2\ell}^{(3)}(x)$. -/
@[simp, grind =]
theorem arcsinMomentU3_two_mul (ℓ : ℕ) (x : ℝ) :
    arcsinMomentU3 (2 * ℓ) x =
      -6 * 4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
        ∑ r ∈ Finset.range (ℓ + 1),
          (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
            ((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r) := by
  simp [arcsinMomentU3]

/-- Odd-index evaluation of $u_{2\ell + 1}^{(3)}(x)$. -/
@[simp, grind =]
theorem arcsinMomentU3_two_mul_add_one (ℓ : ℕ) (x : ℝ) :
    arcsinMomentU3 (2 * ℓ + 1) x =
      -3 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / 4 ^ (ℓ + 2) *
        ∑ r ∈ Finset.range (ℓ + 1),
          (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
            ((2 * x) ^ (2 * r + 1) / ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ))) := by
  have hmod : (2 * ℓ + 1) % 2 = 1 := by omega
  have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
  simp [arcsinMomentU3, hmod, hdiv]

/-- The polynomial $u_\nu^{(3)}$ is differentiable on all of $\mathbb{R}$. -/
theorem differentiable_arcsinMomentU3 (ν : ℕ) : Differentiable ℝ (arcsinMomentU3 ν) := by
  rcases ν.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · rw [funext (arcsinMomentU3_two_mul ℓ)]; fun_prop
  · rw [funext (arcsinMomentU3_two_mul_add_one ℓ)]; fun_prop

/-- The polynomial $u_\nu^{(3)}$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_arcsinMomentU3 (ν : ℕ) : Continuous (arcsinMomentU3 ν) :=
  (differentiable_arcsinMomentU3 ν).continuous

private lemma arcsinMomentU3_two_mul_eq_sum_G1 (ℓ : ℕ) (x : ℝ) :
    arcsinMomentU3 (2 * ℓ) x =
      -6 * 4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
        ∑ j ∈ Finset.range (ℓ + 1),
          ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) *
            arcsinMomentG1 (2 * j) x := by
  rw [arcsinMomentU3_two_mul]
  congr 1
  have hassoc : (∑ r ∈ Finset.range (ℓ + 1),
      (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
        ((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r)) =
      ∑ r ∈ Finset.range (ℓ + 1),
        (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
          (((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r)) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hassoc, sum_range_sum_Icc_swap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [arcsinMomentG1_two_mul]
  have hc : ((2 * j).choose j : ℝ) ≠ 0 := (centralBinom_cast_pos j).ne'
  have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [hc, h2j1, h4]

private lemma arcsinMomentU3_two_mul_add_one_eq_sum_G1 (ℓ : ℕ) (x : ℝ) :
    arcsinMomentU3 (2 * ℓ + 1) x =
      -3 * ((2 * ℓ + 2).choose (ℓ + 1) : ℝ) / (2 * 4 ^ (ℓ + 1)) *
        ∑ j ∈ Finset.range (ℓ + 1),
          4 ^ (j + 1) / (((2 * j + 2).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2) *
            arcsinMomentG1 (2 * j + 1) x := by
  rw [arcsinMomentU3_two_mul_add_one]
  have hshift : (∑ r ∈ Finset.range (ℓ + 1),
      (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
        ((2 * x) ^ (2 * r + 1) / ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ)))) =
      ∑ r ∈ Finset.range (ℓ + 1),
        (∑ j ∈ Finset.Icc r ℓ, 1 / ((j + 1 : ℕ) : ℝ) ^ 2) *
          ((2 * x) ^ (2 * r + 1) / ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ))) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [sum_Icc_succ_shift (fun j ↦ 1 / (j : ℝ) ^ 2) r ℓ]
  rw [hshift, sum_range_sum_Icc_swap]
  have hsum : (∑ j ∈ Finset.range (ℓ + 1),
      1 / ((j + 1 : ℕ) : ℝ) ^ 2 *
        ∑ r ∈ Finset.range (j + 1),
          (2 * x) ^ (2 * r + 1) / ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ))) =
      2 * ∑ j ∈ Finset.range (ℓ + 1),
        4 ^ (j + 1) / (((2 * j + 2).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2) *
          arcsinMomentG1 (2 * j + 1) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [arcsinMomentG1_two_mul_add_one]
    have hc : ((2 * j + 2).choose (j + 1) : ℝ) ≠ 0 := by
      simpa [Nat.mul_add] using (centralBinom_cast_pos (j + 1)).ne'
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    field_simp [hc, hj1, h4]
  rw [hsum, show (4 : ℝ) ^ (ℓ + 2) = 4 * 4 ^ (ℓ + 1) by rw [pow_succ]; ring]
  ring

/-- The auxiliary polynomial $u_\nu^{(3)}$ satisfies the first-order linear differential equation
$(\mathcal{D} u_\nu^{(3)})(x) = h_\nu^{(3)}(x)$ for every $\nu \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem diffOpD_arcsinMomentU3 (ν : ℕ) (x : ℝ) :
    diffOpD (arcsinMomentU3 ν) x = arcsinMomentH3 ν x := by
  rcases ν.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · rw [funext (arcsinMomentU3_two_mul_eq_sum_G1 ℓ), diffOpD_const_mul,
      diffOpD_finset_sum _ _ _ (fun j _ ↦ (differentiable_arcsinMomentG1 (2 * j) x).const_mul _),
      arcsinMomentH3_two_mul, arcsinMomentH2_two_mul]
    have hsum : (∑ j ∈ Finset.range (ℓ + 1),
        diffOpD (fun y ↦ ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) *
          arcsinMomentG1 (2 * j) y) x) =
        2 * ∑ j ∈ Finset.range (ℓ + 1),
          ((2 * j).choose j : ℝ) * ((x / 2) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [diffOpD_const_mul, diffOpD_arcsinMomentG1, arcsinMomentF1_two_mul, div_pow,
        show (2 : ℝ) ^ (2 * j + 1) = 2 * 4 ^ j by rw [pow_add, pow_one, pow_mul]; norm_num; ring]
      have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h2j1, h4]
    rw [hsum, pow_succ (4 : ℝ) ℓ]; ring
  · rw [funext (arcsinMomentU3_two_mul_add_one_eq_sum_G1 ℓ), diffOpD_const_mul,
      diffOpD_finset_sum _ _ _
        (fun j _ ↦ (differentiable_arcsinMomentG1 (2 * j + 1) x).const_mul _),
      arcsinMomentH3_two_mul_add_one, arcsinMomentH2_two_mul_add_one]
    have hsum : (∑ j ∈ Finset.range (ℓ + 1),
        diffOpD (fun y ↦ 4 ^ (j + 1) /
          (((2 * j + 2).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2) *
            arcsinMomentG1 (2 * j + 1) y) x) =
        (∑ j ∈ Finset.Icc 1 (ℓ + 1),
          (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) -
          ∑ j ∈ Finset.Icc 1 (ℓ + 1), 1 / (j : ℝ) ^ 2 := by
      rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [diffOpD_const_mul, diffOpD_arcsinMomentG1, arcsinMomentF1_two_mul_add_one,
        show 2 * (j + 1) = 2 * j + 2 by omega, mul_pow,
        show (2 : ℝ) ^ (2 * j + 2) = 4 ^ (j + 1) by
          rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul]; norm_num]
      have hc : ((2 * j + 2).choose (j + 1) : ℝ) ≠ 0 := by
        simpa [Nat.mul_add] using (centralBinom_cast_pos (j + 1)).ne'
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      field_simp [hc, hj1, h4]
    rw [hsum]; ring

/-- The constant term $w_\nu^{(3)} = -u_\nu^{(3)}(0)$ in the closed form of $I_\nu^{(3)}(x)$. -/
noncomputable def arcsinMomentW3 (ν : ℕ) : ℝ :=
  -arcsinMomentU3 ν 0

/-- Explicit unfolding of `arcsinMomentW3`. -/
theorem arcsinMomentW3_def (ν : ℕ) :
    arcsinMomentW3 ν = -arcsinMomentU3 ν 0 := by
  rfl

/-- Even-index evaluation
$w_{2\ell}^{(3)} = \frac{6 \cdot 4^\ell}{(2\ell + 1)\binom{2\ell}{\ell}}
\sum_{j=0}^\ell \frac{1}{(2j + 1)^2}$. -/
@[simp, grind =]
theorem arcsinMomentW3_two_mul (ℓ : ℕ) :
    arcsinMomentW3 (2 * ℓ) =
      6 * 4 ^ ℓ / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).choose ℓ : ℝ)) *
        ∑ j ∈ Finset.range (ℓ + 1), 1 / (2 * (j : ℝ) + 1) ^ 2 := by
  rw [arcsinMomentW3_def, arcsinMomentU3_two_mul]
  have hsum : (∑ r ∈ Finset.range (ℓ + 1),
      (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
        ((2 * r).choose r : ℝ) * ((0 : ℝ) / 2) ^ (2 * r)) =
      ∑ j ∈ Finset.range (ℓ + 1), 1 / (2 * (j : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_eq_single 0]
    · simp [← Nat.range_succ_eq_Icc_zero ℓ]
    · intro r _ hr
      simp [zero_pow (by omega : 2 * r ≠ 0)]
    · simp
  rw [hsum]; ring

/-- Odd-index evaluation $w_{2\ell + 1}^{(3)} = 0$. -/
@[simp, grind =]
theorem arcsinMomentW3_two_mul_add_one (ℓ : ℕ) :
    arcsinMomentW3 (2 * ℓ + 1) = 0 := by
  rw [arcsinMomentW3_def, arcsinMomentU3_two_mul_add_one]
  simp

/-- Closed-form evaluation of the third-power arcsine moment integral
$I_\nu^{(3)}(x) = \int_0^x t^\nu (\arcsin t)^3\,dt$ for all $\nu \in \mathbb{N}$ and $|x| \le 1$. -/
theorem arcsinMoment3_eq (ν : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    arcsinMoment3 ν x =
      1 / ((ν : ℝ) + 1) *
        (arcsinMomentF3 ν x * Real.arcsin x ^ 3 +
          arcsinMomentG3 ν x * √(1 - x ^ 2) * Real.arcsin x ^ 2 +
          arcsinMomentH3 ν x * Real.arcsin x +
          arcsinMomentU3 ν x * √(1 - x ^ 2) +
          arcsinMomentW3 ν) := by
  let R : ℝ → ℝ := fun t ↦
    1 / ((ν : ℝ) + 1) *
      (arcsinMomentF3 ν t * Real.arcsin t ^ 3 +
        arcsinMomentG3 ν t * √(1 - t ^ 2) * Real.arcsin t ^ 2 +
        arcsinMomentH3 ν t * Real.arcsin t +
        arcsinMomentU3 ν t * √(1 - t ^ 2) +
        arcsinMomentW3 ν)
  have hF_cont : Continuous (arcsinMomentF3 ν) := (differentiable_arcsinMomentF1 ν).continuous
  have hG_cont : Continuous (arcsinMomentG3 ν) := continuous_const.mul (continuous_arcsinMomentG1 ν)
  have hH_cont : Continuous (arcsinMomentH3 ν) := continuous_arcsinMomentH3 ν
  have hU_cont : Continuous (arcsinMomentU3 ν) := continuous_arcsinMomentU3 ν
  have hR_cont : Continuous R := by unfold R; fun_prop
  have hR_zero : R 0 = 0 := by simp [R, arcsinMomentW3_def]
  have hx' := abs_le.mp hx
  have hR_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) x) (max (0 : ℝ) x),
      HasDerivAt R (t ^ ν * Real.arcsin t ^ 3) t := by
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
    have hsqrt_deriv : HasDerivAt (fun y : ℝ ↦ √(1 - y ^ 2)) (-t / √(1 - t ^ 2)) t := by
      have hp : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_sub 1 using 1; ring
      refine (_root_.HasDerivAt.sqrt hp hpos.ne').congr_deriv ?_; field_simp
    have hd1 : HasDerivAt (fun y : ℝ ↦ arcsinMomentF3 ν y * Real.arcsin y ^ 3)
        (((ν : ℝ) + 1) * t ^ ν * Real.arcsin t ^ 3 +
          arcsinMomentF1 ν t * (3 * Real.arcsin t ^ 2 / √(1 - t ^ 2))) t :=
      (hasDerivAt_arcsinMomentF1 ν t).mul harcsin_cube
    have hdG3 : HasDerivAt (arcsinMomentG3 ν) (3 * deriv (arcsinMomentG1 ν) t) t :=
      ((differentiable_arcsinMomentG1 ν t).hasDerivAt).const_mul 3
    have hd2 : HasDerivAt (fun y : ℝ ↦ arcsinMomentG3 ν y * √(1 - y ^ 2) * Real.arcsin y ^ 2)
        ((3 * deriv (arcsinMomentG1 ν) t * √(1 - t ^ 2) +
            3 * arcsinMomentG1 ν t * (-t / √(1 - t ^ 2))) * Real.arcsin t ^ 2 +
          3 * arcsinMomentG1 ν t * √(1 - t ^ 2) * (2 * Real.arcsin t / √(1 - t ^ 2))) t :=
      (hdG3.mul hsqrt_deriv).mul harcsin_sq
    have hd3 : HasDerivAt (fun y : ℝ ↦ arcsinMomentH3 ν y * Real.arcsin y)
        ((-2 * arcsinMomentG3 ν t) * Real.arcsin t +
          arcsinMomentH3 ν t * (1 / √(1 - t ^ 2))) t :=
      (hasDerivAt_arcsinMomentH3 ν t).mul harcsin
    have hd4 : HasDerivAt (fun y : ℝ ↦ arcsinMomentU3 ν y * √(1 - y ^ 2))
        (deriv (arcsinMomentU3 ν) t * √(1 - t ^ 2) +
          arcsinMomentU3 ν t * (-t / √(1 - t ^ 2))) t :=
      ((differentiable_arcsinMomentU3 ν t).hasDerivAt).mul hsqrt_deriv
    have hd_inner := (((hd1.add hd2).add hd3).add hd4).add_const (arcsinMomentW3 ν)
    refine (hd_inner.const_mul (1 / ((ν : ℝ) + 1))).congr_deriv ?_
    have hDG : t * arcsinMomentG1 ν t + (t ^ 2 - 1) * deriv (arcsinMomentG1 ν) t =
        arcsinMomentF1 ν t := by simpa [diffOpD_def] using diffOpD_arcsinMomentG1 ν t
    have hDU : t * arcsinMomentU3 ν t + (t ^ 2 - 1) * deriv (arcsinMomentU3 ν) t =
        arcsinMomentH3 ν t := by simpa [diffOpD_def] using diffOpD_arcsinMomentU3 ν t
    have hnu : ((ν : ℝ) + 1) ≠ 0 := by positivity
    rw [arcsinMomentG3_eq_three_mul_arcsinMomentG1, ← hDG, ← hDU]
    field_simp
    rw [sq_sqrt hpos.le]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ ν * Real.arcsin t ^ 3)
      MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ ν * Real.arcsin t ^ 3).intervalIntegrable 0 x
  rw [arcsinMoment3_def,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hR_cont.continuousOn
      (fun t ht ↦ (hR_deriv t ht).hasDerivWithinAt) hint,
    hR_zero, sub_zero]

/-! ### Shifted odd-harmonic central-binomial power series on `[-1, 1]` -/

private lemma summable_inv_succ_rpow_three_halves :
    Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr hp).congr fun k ↦ by rw [one_div]

private lemma norm_pow_mul_centralBinom_oddHarmonicSq_le (n k : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖y ^ n * (((2 * k).choose k : ℝ) * oddHarmonicSq k * y ^ (2 * k + 1) /
      (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ))))‖ ≤
      (Real.pi ^ 2 / 8) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hG0 : 0 ≤ oddHarmonicSq k := oddHarmonicSq_nonneg k
  have hc0 : 0 ≤ centralBinomHalf k / (2 * (k : ℝ) + 1 + (n : ℝ)) :=
    div_nonneg (centralBinomHalf_pos k).le (by positivity)
  have hterm : y ^ n * (((2 * k).choose k : ℝ) * oddHarmonicSq k * y ^ (2 * k + 1) /
      (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ)))) =
      oddHarmonicSq k * (centralBinomHalf k / (2 * (k : ℝ) + 1 + (n : ℝ))) *
        y ^ (2 * k + 1 + n) := by
    rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, pow_add y (2 * k + 1) n]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hkn : (2 * (k : ℝ) + 1 + (n : ℝ)) ≠ 0 := by positivity
    field_simp [h4, hkn]
  rw [hterm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hG0, abs_of_nonneg hc0, abs_pow]
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hrpow : √((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hk_pos.ne']; norm_num
  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) + 1 := by push_cast; linarith
  have hc_bound : centralBinomHalf k / (2 * (k : ℝ) + 1 + (n : ℝ)) ≤
      1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    calc centralBinomHalf k / (2 * (k : ℝ) + 1 + (n : ℝ))
        ≤ centralBinomHalf k / (2 * (k : ℝ) + 1) :=
          div_le_div_of_nonneg_left (centralBinomHalf_pos k).le (by positivity)
            (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      _ ≤ (1 / √(2 * (k : ℝ) + 1)) / (2 * (k : ℝ) + 1) :=
          div_le_div_of_nonneg_right (centralBinomHalf_le_inv_sqrt k) (by positivity)
      _ = 1 / (√(2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by rw [div_div]
      _ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← hrpow]
          exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul (Real.sqrt_le_sqrt hk_le) hk_le hk_pos.le (Real.sqrt_nonneg _))
  calc oddHarmonicSq k * (centralBinomHalf k / (2 * (k : ℝ) + 1 + (n : ℝ))) * |y| ^ (2 * k + 1 + n)
      ≤ oddHarmonicSq k * (centralBinomHalf k / (2 * (k : ℝ) + 1 + (n : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg y) hy_abs) (mul_nonneg hG0 hc0)
    _ ≤ (Real.pi ^ 2 / 8) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [mul_one]
        exact mul_le_mul (oddHarmonicSq_le_pi_sq_div_eight k) hc_bound hc0 (by positivity)

private lemma hasSum_pow_mul_centralBinom_oddHarmonicSq (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
      x ^ n * (((2 * k).choose k : ℝ) * oddHarmonicSq k * x ^ (2 * k + 1) /
        (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ)))))
      ((1 / 6 : ℝ) *
        (Real.arcsin x ^ 3 * x ^ n - (n : ℝ) *
          (1 / (((n - 1 : ℕ) : ℝ) + 1) *
            (arcsinMomentF3 (n - 1) x * Real.arcsin x ^ 3 +
              arcsinMomentG3 (n - 1) x * √(1 - x ^ 2) * Real.arcsin x ^ 2 +
              arcsinMomentH3 (n - 1) x * Real.arcsin x +
              arcsinMomentU3 (n - 1) x * √(1 - x ^ 2) +
              arcsinMomentW3 (n - 1))))) := by
  let g : ℕ → ℝ → ℝ := fun k y ↦
    y ^ n * (((2 * k).choose k : ℝ) * oddHarmonicSq k * y ^ (2 * k + 1) /
      (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ))))
  let F : ℝ → ℝ := fun y ↦
    (1 / 6 : ℝ) *
      (Real.arcsin y ^ 3 * y ^ n - (n : ℝ) *
        (1 / (((n - 1 : ℕ) : ℝ) + 1) *
          (arcsinMomentF3 (n - 1) y * Real.arcsin y ^ 3 +
            arcsinMomentG3 (n - 1) y * √(1 - y ^ 2) * Real.arcsin y ^ 2 +
            arcsinMomentH3 (n - 1) y * Real.arcsin y +
            arcsinMomentU3 (n - 1) y * √(1 - y ^ 2) +
            arcsinMomentW3 (n - 1))))
  have h_open : ∀ y : ℝ, |y| < 1 → HasSum (fun k ↦ g k y) (F y) := by
    intro y hy
    let c : ℕ → ℝ := fun k ↦ ((2 * k).choose k : ℝ) * oddHarmonicSq k / 4 ^ k
    have hf : ∀ z : ℝ, |z| < 1 →
        HasSum (fun k : ℕ ↦ c k * (z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)))
          ((1 / 6 : ℝ) * Real.arcsin z ^ 3) := by
      intro z hz
      refine ((hasSum_arcsin_cube hz.le).mul_left (1 / 6 : ℝ)).congr_fun fun k ↦ ?_
      dsimp only [c]
      have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
      have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [h4, h2k1]
    have hmain := hasSum_odd_mul_pow_div_add_eq_sub_integral n hf hy
    have hint_eq : (∫ t in (0 : ℝ)..y, t ^ (n - 1) * ((1 / 6 : ℝ) * Real.arcsin t ^ 3)) =
        (1 / 6 : ℝ) * arcsinMoment3 (n - 1) y := by
      rw [arcsinMoment3_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hint_eq, arcsinMoment3_eq (n - 1) hy.le] at hmain
    have hrhs : (1 / 6 : ℝ) * Real.arcsin y ^ 3 * y ^ n -
        (n : ℝ) * ((1 / 6 : ℝ) * (1 / (((n - 1 : ℕ) : ℝ) + 1) *
          (arcsinMomentF3 (n - 1) y * Real.arcsin y ^ 3 +
            arcsinMomentG3 (n - 1) y * √(1 - y ^ 2) * Real.arcsin y ^ 2 +
            arcsinMomentH3 (n - 1) y * Real.arcsin y +
            arcsinMomentU3 (n - 1) y * √(1 - y ^ 2) +
            arcsinMomentW3 (n - 1)))) = F y := by dsimp only [F]; ring
    rw [hrhs] at hmain
    refine hmain.congr_fun fun k ↦ ?_
    dsimp only [c, g]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hkn : (2 * (k : ℝ) + 1 + (n : ℝ)) ≠ 0 := by positivity
    rw [pow_add y (2 * k + 1) n]; push_cast; field_simp [h4, hkn]
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  have hu : Summable (fun k : ℕ ↦ (Real.pi ^ 2 / 8) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) :=
    summable_inv_succ_rpow_three_halves.mul_left (Real.pi ^ 2 / 8)
  let S : ℝ → ℝ := fun y ↦ ∑' k : ℕ, g k y
  have hS_cont : ContinuousOn S (Set.Icc (-1) 1) :=
    continuousOn_tsum (fun k ↦ by dsimp [g]; fun_prop) hu
      fun k y hy ↦ norm_pow_mul_centralBinom_oddHarmonicSq_le n k hy
  have hF3_cont : Continuous (arcsinMomentF3 (n - 1)) :=
    (differentiable_arcsinMomentF1 (n - 1)).continuous
  have hG3_cont : Continuous (arcsinMomentG3 (n - 1)) :=
    continuous_const.mul (continuous_arcsinMomentG1 (n - 1))
  have hH3_cont : Continuous (arcsinMomentH3 (n - 1)) := continuous_arcsinMomentH3 (n - 1)
  have hU3_cont : Continuous (arcsinMomentU3 (n - 1)) := continuous_arcsinMomentU3 (n - 1)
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
  exact (Summable.of_norm_bounded hu fun k ↦
    norm_pow_mul_centralBinom_oddHarmonicSq_le n k hx_mem).hasSum

private lemma hasSum_pow_mul_centralBinom_oddHarmonicSq_two_mul (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
      x ^ (2 * m) * (((2 * k).choose k : ℝ) * oddHarmonicSq k * x ^ (2 * k + 1) /
        (4 ^ k * (2 * (k : ℝ) + 1 + ((2 * m : ℕ) : ℝ)))))
      (((2 * m).choose m : ℝ) / (4 * 2 ^ (2 * m)) *
        ((2 / 3 : ℝ) * Real.arcsin x ^ 3 -
          √(1 - x ^ 2) * Real.arcsin x ^ 2 *
            (∑ j ∈ Finset.range m,
              (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          Real.arcsin x *
            (∑ j ∈ Finset.Icc 1 m,
              ((2 * x) ^ (2 * j) / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) +
          √(1 - x ^ 2) / 2 *
            ∑ r ∈ Finset.range m,
              (∑ j ∈ Finset.Icc (r + 1) m, 1 / (j : ℝ) ^ 2) *
                ((2 * x) ^ (2 * r + 1) / (((2 * r).choose r : ℝ) * (2 * (r : ℝ) + 1))))) := by
  convert hasSum_pow_mul_centralBinom_oddHarmonicSq (2 * m) hx using 1
  cases m with
  | zero => simp; ring
  | succ ℓ =>
    have hpred : 2 * (ℓ + 1) - 1 = 2 * ℓ + 1 := by omega
    have h2 : 2 * (ℓ + 1) = 2 * ℓ + 2 := by omega
    rw [hpred, arcsinMomentF3_eq_arcsinMomentF1, arcsinMomentF1_two_mul_add_one,
      arcsinMomentG3_eq_three_mul_arcsinMomentG1, arcsinMomentG1_two_mul_add_one,
      arcsinMomentH3_two_mul_add_one, arcsinMomentH2_two_mul_add_one,
      arcsinMomentU3_two_mul_add_one, arcsinMomentW3_two_mul_add_one, h2]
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
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_mul, one_mul, div_mul_eq_div_mul_one_div]
    have hsum3 : (∑ r ∈ Finset.range (ℓ + 1),
        (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
          ((2 * x) ^ (2 * r + 1) / (((2 * r).choose r : ℝ) * (2 * (r : ℝ) + 1)))) =
        ∑ r ∈ Finset.range (ℓ + 1),
          (∑ j ∈ Finset.Icc (r + 1) (ℓ + 1), 1 / (j : ℝ) ^ 2) *
            ((2 * x) ^ (2 * r + 1) / ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ))) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm (((2 * r).choose r : ℝ))]
    have hden : (((2 * ℓ + 1 : ℕ) : ℝ) + 1) = ((2 * ℓ + 2 : ℕ) : ℝ) := by push_cast; ring
    have hne : ((2 * ℓ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4ne : (4 : ℝ) ^ (ℓ + 1) ≠ 0 := by positivity
    rw [h4, h42, hsum1, hsum2, hsum3, hden]; field_simp [hne, h4ne]; ring

private lemma hasSum_pow_mul_centralBinom_oddHarmonicSq_two_mul_add_one (ℓ : ℕ) {x : ℝ}
    (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
      x ^ (2 * ℓ + 1) * (((2 * k).choose k : ℝ) * oddHarmonicSq k * x ^ (2 * k + 1) /
        (4 ^ k * (2 * (k : ℝ) + 1 + ((2 * ℓ + 1 : ℕ) : ℝ)))))
      (2 ^ (2 * ℓ + 1) / (2 * ((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ).choose ℓ : ℝ)) *
        (-(√(1 - x ^ 2) * Real.arcsin x ^ 2 / 2) *
            (∑ j ∈ Finset.Icc 0 ℓ, ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) +
          2 * Real.arcsin x *
            (∑ j ∈ Finset.Icc 0 ℓ,
              ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * (x / 2) ^ (2 * j + 1)) +
          √(1 - x ^ 2) *
            (∑ r ∈ Finset.Icc 0 ℓ,
              (∑ j ∈ Finset.Icc r ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2) *
                ((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r)) -
          ∑ j ∈ Finset.Icc 0 ℓ, 1 / (2 * (j : ℝ) + 1) ^ 2)) := by
  convert hasSum_pow_mul_centralBinom_oddHarmonicSq (2 * ℓ + 1) hx using 1
  have hpred : 2 * ℓ + 1 - 1 = 2 * ℓ := by omega
  rw [hpred, arcsinMomentF3_eq_arcsinMomentF1, arcsinMomentF1_two_mul,
    arcsinMomentG3_eq_three_mul_arcsinMomentG1, arcsinMomentG1_two_mul,
    arcsinMomentH3_two_mul, arcsinMomentH2_two_mul, arcsinMomentU3_two_mul,
    arcsinMomentW3_two_mul, ← Nat.range_succ_eq_Icc_zero ℓ]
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

/-- Odd-harmonic central-binomial series evaluation (`HasSum` form) for even $n \ge 0$ and
$|x| \le 1$, $x \ne 0$:
$$\sum_{k=0}^\infty \frac{\binom{2k}{k} G(k) x^{2k+1}}{4^k (2k + 1 + n)}
= \frac{\binom{n}{n/2}}{4 (2x)^n}
\left(\frac{2}{3}(\arcsin x)^3 - \sqrt{1 - x^2}(\arcsin x)^2
\sum_{j=0}^{n/2 - 1} \frac{(2x)^{2j+1}}{\binom{2j}{j}(2j + 1)} +
\arcsin x \sum_{j=1}^{n/2} \left(\frac{(2x)^{2j}}{\binom{2j}{j}} - 1\right)\frac{1}{j^2} +
\frac{\sqrt{1 - x^2}}{2} \sum_{r=0}^{n/2 - 1} \left(\sum_{j=r+1}^{n/2} \frac{1}{j^2}\right)
\frac{(2x)^{2r+1}}{\binom{2r}{r}(2r + 1)}\right).$$ -/
theorem hasSum_centralBinom_oddHarmonicSq_even {n : ℕ} (hn : Even n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    HasSum (fun k : ℕ ↦
      ((2 * k).choose k : ℝ) * oddHarmonicSq k * x ^ (2 * k + 1) /
        (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ))))
      ((n.choose (n / 2) : ℝ) / (4 * (2 * x) ^ n) *
        ((2 / 3 : ℝ) * Real.arcsin x ^ 3 -
          √(1 - x ^ 2) * Real.arcsin x ^ 2 *
            (∑ j ∈ Finset.range (n / 2),
              (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          Real.arcsin x *
            (∑ j ∈ Finset.Icc 1 (n / 2),
              ((2 * x) ^ (2 * j) / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) +
          √(1 - x ^ 2) / 2 *
            ∑ r ∈ Finset.range (n / 2),
              (∑ j ∈ Finset.Icc (r + 1) (n / 2), 1 / (j : ℝ) ^ 2) *
                ((2 * x) ^ (2 * r + 1) / (((2 * r).choose r : ℝ) * (2 * (r : ℝ) + 1))))) := by
  rcases hn with ⟨m, rfl⟩
  rw [show m + m = 2 * m by omega, show (2 * m) / 2 = m by omega]
  have h := (hasSum_pow_mul_centralBinom_oddHarmonicSq_two_mul m hx).mul_left (x ^ (2 * m))⁻¹
  have hxn : x ^ (2 * m) ≠ 0 := pow_ne_zero _ hx0
  have h2pow : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have hrhs : (x ^ (2 * m))⁻¹ * (((2 * m).choose m : ℝ) / (4 * 2 ^ (2 * m))) =
      ((2 * m).choose m : ℝ) / (4 * (2 * x) ^ (2 * m)) := by rw [mul_pow]; field_simp [hxn, h2pow]
  rw [← mul_assoc, hrhs] at h
  exact h.congr_fun fun k ↦ (inv_mul_cancel_left₀ hxn _).symm

/-- Odd-harmonic central-binomial series evaluation (`tsum` form) for even $n \ge 0$ and
$|x| \le 1$, $x \ne 0$. -/
theorem tsum_centralBinom_oddHarmonicSq_even {n : ℕ} (hn : Even n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    (∑' k : ℕ,
      ((2 * k).choose k : ℝ) * oddHarmonicSq k * x ^ (2 * k + 1) /
        (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ)))) =
      (n.choose (n / 2) : ℝ) / (4 * (2 * x) ^ n) *
        ((2 / 3 : ℝ) * Real.arcsin x ^ 3 -
          √(1 - x ^ 2) * Real.arcsin x ^ 2 *
            (∑ j ∈ Finset.range (n / 2),
              (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          Real.arcsin x *
            (∑ j ∈ Finset.Icc 1 (n / 2),
              ((2 * x) ^ (2 * j) / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) +
          √(1 - x ^ 2) / 2 *
            ∑ r ∈ Finset.range (n / 2),
              (∑ j ∈ Finset.Icc (r + 1) (n / 2), 1 / (j : ℝ) ^ 2) *
                ((2 * x) ^ (2 * r + 1) / (((2 * r).choose r : ℝ) * (2 * (r : ℝ) + 1)))) :=
  (hasSum_centralBinom_oddHarmonicSq_even hn hx hx0).tsum_eq

/-- Odd-harmonic central-binomial series evaluation (`HasSum` form) for odd $n \ge 1$ and
$|x| \le 1$, $x \ne 0$:
$$\sum_{k=0}^\infty \frac{\binom{2k}{k} G(k) x^{2k+1}}{4^k (2k + 1 + n)}
= \frac{(2 / x)^n}{2n \binom{n - 1}{(n - 1)/2}}
\left(-\frac{\sqrt{1 - x^2}(\arcsin x)^2}{2}
\sum_{j=0}^{(n-1)/2} \binom{2j}{j}\left(\frac{x}{2}\right)^{2j} +
2\arcsin x \sum_{j=0}^{(n-1)/2} \frac{\binom{2j}{j}}{2j + 1}\left(\frac{x}{2}\right)^{2j+1} +
\sqrt{1 - x^2} \sum_{r=0}^{(n-1)/2} \left(\sum_{j=r}^{(n-1)/2} \frac{1}{(2j + 1)^2}\right)
\binom{2r}{r}\left(\frac{x}{2}\right)^{2r} -
\sum_{j=0}^{(n-1)/2} \frac{1}{(2j + 1)^2}\right).$$ -/
theorem hasSum_centralBinom_oddHarmonicSq_odd {n : ℕ} (hn : Odd n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    HasSum (fun k : ℕ ↦
      ((2 * k).choose k : ℝ) * oddHarmonicSq k * x ^ (2 * k + 1) /
        (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ))))
      ((2 / x) ^ n / (2 * (n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) *
        (-(√(1 - x ^ 2) * Real.arcsin x ^ 2 / 2) *
            (∑ j ∈ Finset.Icc 0 ((n - 1) / 2), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) +
          2 * Real.arcsin x *
            (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
              ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * (x / 2) ^ (2 * j + 1)) +
          √(1 - x ^ 2) *
            (∑ r ∈ Finset.Icc 0 ((n - 1) / 2),
              (∑ j ∈ Finset.Icc r ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) *
                ((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r)) -
          ∑ j ∈ Finset.Icc 0 ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2)) := by
  rcases hn with ⟨ℓ, rfl⟩
  rw [show 2 * ℓ + 1 - 1 = 2 * ℓ by omega, show (2 * ℓ) / 2 = ℓ by omega]
  have h := (hasSum_pow_mul_centralBinom_oddHarmonicSq_two_mul_add_one ℓ hx).mul_left
    (x ^ (2 * ℓ + 1))⁻¹
  have hxn : x ^ (2 * ℓ + 1) ≠ 0 := pow_ne_zero _ hx0
  have hden : (2 * ((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ).choose ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero (by positivity) (centralBinom_cast_pos ℓ).ne'
  have hrhs : (x ^ (2 * ℓ + 1))⁻¹ *
      (2 ^ (2 * ℓ + 1) / (2 * ((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ).choose ℓ : ℝ))) =
      (2 / x) ^ (2 * ℓ + 1) / (2 * ((2 * ℓ + 1 : ℕ) : ℝ) * ((2 * ℓ).choose ℓ : ℝ)) := by
    rw [div_pow]; field_simp [hxn, hden]
  rw [← mul_assoc, hrhs] at h
  exact h.congr_fun fun k ↦ (inv_mul_cancel_left₀ hxn _).symm

/-- Odd-harmonic central-binomial series evaluation (`tsum` form) for odd $n \ge 1$ and
$|x| \le 1$, $x \ne 0$. -/
theorem tsum_centralBinom_oddHarmonicSq_odd {n : ℕ} (hn : Odd n) {x : ℝ} (hx : |x| ≤ 1)
    (hx0 : x ≠ 0) :
    (∑' k : ℕ,
      ((2 * k).choose k : ℝ) * oddHarmonicSq k * x ^ (2 * k + 1) /
        (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ)))) =
      (2 / x) ^ n / (2 * (n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) *
        (-(√(1 - x ^ 2) * Real.arcsin x ^ 2 / 2) *
            (∑ j ∈ Finset.Icc 0 ((n - 1) / 2), ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) +
          2 * Real.arcsin x *
            (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
              ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * (x / 2) ^ (2 * j + 1)) +
          √(1 - x ^ 2) *
            (∑ r ∈ Finset.Icc 0 ((n - 1) / 2),
              (∑ j ∈ Finset.Icc r ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) *
                ((2 * r).choose r : ℝ) * (x / 2) ^ (2 * r)) -
          ∑ j ∈ Finset.Icc 0 ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) :=
  (hasSum_centralBinom_oddHarmonicSq_odd hn hx hx0).tsum_eq

/-! ### Boundary specializations at `x = 1` -/

private lemma two_mul_half_pow_odd (m : ℕ) :
    (2 : ℝ) * ((1 : ℝ) / 2) ^ (2 * m + 1) = 1 / 4 ^ m := by
  rw [one_div_pow, pow_add, pow_one, pow_mul]
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  norm_num; field_simp [h4]

/-- Boundary odd-harmonic central-binomial series evaluation (`HasSum` form) at $x = 1$ for even
$n \ge 0$:
$$\sum_{k=0}^\infty \frac{\binom{2k}{k} G(k)}{4^k (2k + 1 + n)}
= \frac{\binom{n}{n/2}}{2^{n+3}}\left(\frac{\pi^3}{6} +
\pi \sum_{j=1}^{n/2} \left(\frac{4^j}{\binom{2j}{j}} - 1\right)\frac{1}{j^2}\right).$$ -/
theorem hasSum_centralBinom_oddHarmonicSq_at_one_even {n : ℕ} (hn : Even n) :
    HasSum (fun k : ℕ ↦
      ((2 * k).choose k : ℝ) * oddHarmonicSq k / (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ))))
      ((n.choose (n / 2) : ℝ) / 2 ^ (n + 3) *
        (Real.pi ^ 3 / 6 +
          Real.pi * ∑ j ∈ Finset.Icc 1 (n / 2),
            (4 ^ j / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2))) := by
  convert (hasSum_centralBinom_oddHarmonicSq_even hn (x := 1) (by norm_num) one_ne_zero).congr_fun
    (fun k ↦ by rw [one_pow, mul_one]) using 1
  have hsum : (∑ j ∈ Finset.Icc 1 (n / 2),
      ((2 * (1 : ℝ)) ^ (2 * j) / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) =
      ∑ j ∈ Finset.Icc 1 (n / 2),
        (4 ^ j / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_one, pow_mul]; norm_num
  rw [hsum, Real.arcsin_one, one_pow, sub_self, Real.sqrt_zero, mul_one, pow_add (2 : ℝ) n 3]
  ring

/-- Boundary odd-harmonic central-binomial series evaluation (`tsum` form) at $x = 1$ for even
$n \ge 0$. -/
theorem tsum_centralBinom_oddHarmonicSq_at_one_even {n : ℕ} (hn : Even n) :
    (∑' k : ℕ,
      ((2 * k).choose k : ℝ) * oddHarmonicSq k / (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ)))) =
      (n.choose (n / 2) : ℝ) / 2 ^ (n + 3) *
        (Real.pi ^ 3 / 6 +
          Real.pi * ∑ j ∈ Finset.Icc 1 (n / 2),
            (4 ^ j / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) :=
  (hasSum_centralBinom_oddHarmonicSq_at_one_even hn).tsum_eq

/-- Boundary odd-harmonic central-binomial series evaluation (`HasSum` form) at $x = 1$ for odd
$n \ge 1$:
$$\sum_{k=0}^\infty \frac{\binom{2k}{k} G(k)}{4^k (2k + 1 + n)}
= \frac{2^{n-1}}{n \binom{n - 1}{(n - 1)/2}}
\left(\frac{\pi}{2}\sum_{j=0}^{(n-1)/2} \frac{\binom{2j}{j}}{(2j + 1) 4^j} -
\sum_{j=0}^{(n-1)/2} \frac{1}{(2j + 1)^2}\right).$$ -/
theorem hasSum_centralBinom_oddHarmonicSq_at_one_odd {n : ℕ} (hn : Odd n) :
    HasSum (fun k : ℕ ↦
      ((2 * k).choose k : ℝ) * oddHarmonicSq k / (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ))))
      (2 ^ (n - 1) / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) *
        (Real.pi / 2 *
            (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
              ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j)) -
          ∑ j ∈ Finset.Icc 0 ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2)) := by
  have hn1 : 1 ≤ n := by rcases hn with ⟨ℓ, rfl⟩; omega
  convert (hasSum_centralBinom_oddHarmonicSq_odd hn (x := 1) (by norm_num) one_ne_zero).congr_fun
    (fun k ↦ by rw [one_pow, mul_one]) using 1
  have hsum : 2 * (Real.pi / 2) * (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
      ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * ((1 : ℝ) / 2) ^ (2 * j + 1)) =
      Real.pi / 2 * ∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
        ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) := by
    have h2 : (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
        ((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1) * ((1 : ℝ) / 2) ^ (2 * j + 1)) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
          ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hhalf' : ((1 : ℝ) / 2) ^ (2 * j + 1) = (1 / 2 : ℝ) * (1 / 4 ^ j) := by
        linarith [two_mul_half_pow_odd j]
      rw [hhalf', ← mul_assoc, mul_comm (((2 * j).choose j : ℝ) / (2 * (j : ℝ) + 1)), mul_assoc,
        div_mul_div_comm, mul_one]
    rw [h2]; ring
  have h2pow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn1]
  rw [Real.arcsin_one, one_pow, sub_self, Real.sqrt_zero, div_one, h2pow]
  linear_combination -2 ^ (n - 1) / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) * hsum

/-- Boundary odd-harmonic central-binomial series evaluation (`tsum` form) at $x = 1$ for odd
$n \ge 1$. -/
theorem tsum_centralBinom_oddHarmonicSq_at_one_odd {n : ℕ} (hn : Odd n) :
    (∑' k : ℕ,
      ((2 * k).choose k : ℝ) * oddHarmonicSq k / (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ)))) =
      2 ^ (n - 1) / ((n : ℝ) * ((n - 1).choose ((n - 1) / 2) : ℝ)) *
        (Real.pi / 2 *
            (∑ j ∈ Finset.Icc 0 ((n - 1) / 2),
              ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j)) -
          ∑ j ∈ Finset.Icc 0 ((n - 1) / 2), 1 / (2 * (j : ℝ) + 1) ^ 2) :=
  (hasSum_centralBinom_oddHarmonicSq_at_one_odd hn).tsum_eq

end Papers.arxiv_2511_18032
