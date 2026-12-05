module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hariprasad M, "Convex Holder bound and its
   applications", arXiv:2511.21765 (v1), https://arxiv.org/abs/2511.21765. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21765.ConvexHolderBound

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Dinu's Inequality and Its $n$-Variable Generalization

This module formalizes Section 2.1 (and its convex Hölder derivation in Section 2.2) of
Hariprasad M, *Convex Holder bound and its applications* (`arXiv:2511.21765v1`), including:

1. The elementary symmetric bounds $ab + bc + ca \le \frac{1}{2}(1 - \frac{1}{3}) = \frac{1}{3}$
   and $\max(ab, bc, ca) \le \frac{1}{4}$ for $a, b, c \ge 0$ with $a + b + c = 1$.
2. The four-step discrete Hölder splitting and back-substitution chain establishing
   $(ab)^{5/4} + (bc)^{5/4} + (ca)^{5/4} \le \frac{1}{3}(1/4)^{1/4} < \frac{1}{4}$.
3. The direct derivation via Theorem 2.1 at $l = 1$, $m = \infty$, $s = 5/4$.
4. The $n$-variable generalization ($n \ge 3$, $m > 0$) and counterexamples at $n = 1, 2$.

## Main declarations

* `Papers.arxiv_2511_21765.sum_sq_sub_eq_two_mul_pairwise`: algebraic expansion
  $(a + b + c)^2 = a^2 + b^2 + c^2 + 2(ab + bc + ca)$.
* `Papers.arxiv_2511_21765.one_third_le_sum_sq`: $\frac{1}{3} \le a^2 + b^2 + c^2$ for
  $a + b + c = 1$.

* `Papers.arxiv_2511_21765.pairwise_prod_sum_le_third`: $ab + bc + ca \le \frac{1}{3}$ for
  $a + b + c = 1$.
* `Papers.arxiv_2511_21765.pairwise_prod_le_quarter`: $\max(ab, bc, ca) \le \frac{1}{4}$ for
  $a, b, c \ge 0$ with $a + b + c = 1$.
* `Papers.arxiv_2511_21765.dinu_holder_step1`, `dinu_holder_step2`, `dinu_holder_step3`,
  `dinu_holder_step4`: the four discrete Hölder steps in Subsection 2.1.
* `Papers.arxiv_2511_21765.dinu_back_sub`: the combined back-substitution bound
  $(ab)^{5/4} + (bc)^{5/4} + (ca)^{5/4} \le \frac{1}{3}(1/4)^{1/4}$.
* `Papers.arxiv_2511_21765.dinu_inequality`, `dinu_inequality_lt`,
  `dinu_inequality_witness`: Dinu's inequality
  $(ab)^{5/4} + (bc)^{5/4} + (ca)^{5/4} \le \frac{1}{4}$, strict bound $< \frac{1}{4}$, and
  non-vacuity witness.
* `Papers.arxiv_2511_21765.dinu_back_sub_via_convex_holder`,
  `dinu_inequality_via_convex_holder`: deduction of Dinu's inequality from Theorem 2.1 at
  $l = 1$, $m = \infty$, $s = 5/4$.
* `Papers.arxiv_2511_21765.general_dinu_inequality`, `general_dinu_inequality_nonvacuous`:
  the $n$-variable generalization for $n \ge 3$ and $m > 0$ and its non-vacuity witness.
* `Papers.arxiv_2511_21765.general_dinu_inequality_counterexample_one`,
  `general_dinu_inequality_counterexample_two`,
  `general_dinu_inequality_counterexample_neg_m`: counterexamples at $n = 1$, $n = 2$, and $m < 0$.

## Source correspondence

* `dinus_inequality_1_.tex` (lines 69–138, 183):
  * Symmetric identities/bounds (lines 79–81): `sum_sq_sub_eq_two_mul_pairwise`,
    `one_third_le_sum_sq`, `pairwise_prod_sum_le_third`.
  * Four-step discrete Hölder proof & back substitution (lines 88–130):
    `dinu_holder_step1`, `dinu_holder_step2`, `dinu_holder_step3`, `dinu_holder_step4`,
    `dinu_back_sub`, `third_mul_quarter_rpow_quarter_lt_quarter`, `dinu_inequality`,
    `dinu_inequality_lt`, `dinu_inequality_witness`.
  * General $n$-variable bound (lines 132–136): `general_dinu_inequality`,
    `general_dinu_inequality_nonvacuous`, `general_dinu_inequality_counterexample_one`,
    `general_dinu_inequality_counterexample_two`, `general_dinu_inequality_counterexample_neg_m`.
  * Deduction from Theorem 2.1 at $l = 1, m = \infty, s = 5/4$ (line 183):
    `dinu_back_sub_via_convex_holder`, `dinu_inequality_via_convex_holder`.

## Formalization Notes

* Line 80 omits the factor $\frac{1}{2}$ before $1 - \min\{a^2 + b^2 + c^2\}$; line 81 states the
  intended inequality $ab + bc + ca \le \frac{1}{2}(1 - \frac{1}{3}) = \frac{1}{3}$.
* Lines 132–136 state the $n$-variable bound without explicitly writing $n \ge 3$ and $m > 0$; at
  $n = 1$, $n = 2$, and $m < 0$ the bound fails (`general_dinu_inequality_counterexample_one`,
  `general_dinu_inequality_counterexample_two`, `general_dinu_inequality_counterexample_neg_m`).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2511_21765

/-! ### 1. Elementary Symmetric Bounds on the Simplex -/

/-- Algebraic expansion `(a + b + c)^2 = a^2 + b^2 + c^2 + 2*(a*b + b*c + c*a)` (line 79). -/
theorem sum_sq_sub_eq_two_mul_pairwise (a b c : ℝ) :
    (a + b + c) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b + b * c + c * a) := by
  ring

/-- Lower bound `1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2` whenever `a + b + c = 1` (line 81). -/
theorem one_third_le_sum_sq {a b c : ℝ} (hsum : a + b + c = 1) :
    1 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Upper bound `a * b + b * c + c * a ≤ (1 / 2) * (1 - 1 / 3) = 1 / 3` whenever `a + b + c = 1`
(lines 80–81). -/
theorem pairwise_prod_sum_le_third {a b c : ℝ} (hsum : a + b + c = 1) :
    a * b + b * c + c * a ≤ 1 / 3 := by
  have h1 := sum_sq_sub_eq_two_mul_pairwise a b c
  have h2 := one_third_le_sum_sq hsum
  linarith [show (a + b + c) ^ 2 = 1 by rw [hsum]; norm_num]

/-- Upper bound `max (a * b) (max (b * c) (c * a)) ≤ 1 / 4` for `a, b, c ≥ 0` with
`a + b + c = 1`. -/
theorem pairwise_prod_le_quarter {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    a * b ≤ 1 / 4 ∧ b * c ≤ 1 / 4 ∧ c * a ≤ 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (a - b), mul_nonneg (add_nonneg ha hb) hc]
  · nlinarith [sq_nonneg (b - c), mul_nonneg (add_nonneg hb hc) ha]
  · nlinarith [sq_nonneg (c - a), mul_nonneg (add_nonneg hc ha) hb]

/-! ### 2. Four-Step Discrete Hölder Proof of Dinu's Inequality (Lines 88–130) -/

private lemma triple_rpow_step {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    x ^ (1 + 1 / q) + y ^ (1 + 1 / q) + z ^ (1 + 1 / q) ≤
      (x ^ p + y ^ p + z ^ p) ^ (1 / p) * (x + y + z) ^ (1 / q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hconj : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpq⟩
  let u : Fin 3 → ℝ := ![x, y, z]
  let v : Fin 3 → ℝ := ![x ^ (1 / q), y ^ (1 / q), z ^ (1 / q)]
  have h_holder := Real.inner_le_Lp_mul_Lq (univ : Finset (Fin 3)) u v hconj
  simp only [Fin.sum_univ_three, u, v, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h_holder
  change x * x ^ (1 / q) + y * y ^ (1 / q) + z * z ^ (1 / q) ≤
    (|x| ^ p + |y| ^ p + |z| ^ p) ^ (1 / p) *
      (|x ^ (1 / q)| ^ q + |y ^ (1 / q)| ^ q + |z ^ (1 / q)| ^ q) ^ (1 / q) at h_holder
  have h_abs_u : ∀ {t : ℝ}, 0 ≤ t → |t| ^ p = t ^ p := fun ht ↦ by rw [abs_of_nonneg ht]
  have h_abs_v : ∀ {t : ℝ}, 0 ≤ t → |t ^ (1 / q)| ^ q = t := fun ht ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg ht _), ← Real.rpow_mul ht, one_div_mul_cancel hq0.ne',
      Real.rpow_one]
  have h_prod : ∀ {t : ℝ}, 0 ≤ t → t * t ^ (1 / q) = t ^ (1 + 1 / q) := fun ht ↦ by
    rw [Real.rpow_add_of_nonneg ht zero_le_one (by positivity), Real.rpow_one]
  rw [h_prod hx, h_prod hy, h_prod hz, h_abs_u hx, h_abs_u hy, h_abs_u hz,
    h_abs_v hx, h_abs_v hy, h_abs_v hz] at h_holder
  exact h_holder

/-- Step 1 of Subsection 2.1 (lines 89–95): discrete Hölder with $p = 4/3$, $q = 4$ applied to
$f_1 = (ab, bc, ca)$ and $g_1 = ((ab)^{1/4}, (bc)^{1/4}, (ca)^{1/4})$. -/
theorem dinu_holder_step1 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    (a * b) ^ (5 / 4 : ℝ) + (b * c) ^ (5 / 4 : ℝ) + (c * a) ^ (5 / 4 : ℝ) ≤
      ((a * b) ^ (4 / 3 : ℝ) + (b * c) ^ (4 / 3 : ℝ) + (c * a) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) *
        (1 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
  have h := triple_rpow_step (mul_nonneg ha hb) (mul_nonneg hb hc) (mul_nonneg hc ha)
    (p := 4 / 3) (q := 4) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (x := (a * b) ^ (4 / 3 : ℝ) + (b * c) ^ (4 / 3 : ℝ) + (c * a) ^ (4 / 3 : ℝ))
      (by positivity) (3 / 4 : ℝ)))
  exact Real.rpow_le_rpow (by positivity) (pairwise_prod_sum_le_third hsum) (by norm_num)

/-- Step 2 of Subsection 2.1 (lines 96–100): discrete Hölder with $p = 3/2$, $q = 3$. -/
theorem dinu_holder_step2 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    (a * b) ^ (4 / 3 : ℝ) + (b * c) ^ (4 / 3 : ℝ) + (c * a) ^ (4 / 3 : ℝ) ≤
      ((a * b) ^ (3 / 2 : ℝ) + (b * c) ^ (3 / 2 : ℝ) + (c * a) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
        (1 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
  have h := triple_rpow_step (mul_nonneg ha hb) (mul_nonneg hb hc) (mul_nonneg hc ha)
    (p := 3 / 2) (q := 3) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (x := (a * b) ^ (3 / 2 : ℝ) + (b * c) ^ (3 / 2 : ℝ) + (c * a) ^ (3 / 2 : ℝ))
      (by positivity) (2 / 3 : ℝ)))
  exact Real.rpow_le_rpow (by positivity) (pairwise_prod_sum_le_third hsum) (by norm_num)

/-- Step 3 of Subsection 2.1 (lines 102–106): discrete Hölder with $p = 2$, $q = 2$. -/
theorem dinu_holder_step3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    (a * b) ^ (3 / 2 : ℝ) + (b * c) ^ (3 / 2 : ℝ) + (c * a) ^ (3 / 2 : ℝ) ≤
      ((a * b) ^ (2 : ℝ) + (b * c) ^ (2 : ℝ) + (c * a) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
  have h := triple_rpow_step (mul_nonneg ha hb) (mul_nonneg hb hc) (mul_nonneg hc ha)
    (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  refine h.trans (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (x := (a * b) ^ 2 + (b * c) ^ 2 + (c * a) ^ 2)
      (by positivity) (1 / 2 : ℝ)))
  exact Real.rpow_le_rpow (by positivity) (pairwise_prod_sum_le_third hsum) (by norm_num)

/-- Step 4 of Subsection 2.1 (lines 108–112): $\ell^\infty$–$\ell^1$ Hölder bound
$\|f_4 g_4\|_1 \le \frac{1}{3} \cdot \frac{1}{4}$. -/
theorem dinu_holder_step4 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    (a * b) ^ (2 : ℝ) + (b * c) ^ (2 : ℝ) + (c * a) ^ (2 : ℝ) ≤ (1 / 3 : ℝ) * (1 / 4 : ℝ) := by
  obtain ⟨hab, hbc, hca⟩ := pairwise_prod_le_quarter ha hb hc hsum
  have hsum3 := pairwise_prod_sum_le_third hsum
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have hbc0 : 0 ≤ b * c := mul_nonneg hb hc
  have hca0 : 0 ≤ c * a := mul_nonneg hc ha
  norm_num
  nlinarith

/-- Combined back-substitution bound from Steps 1–4 (lines 114–129):
$(ab)^{5/4} + (bc)^{5/4} + (ca)^{5/4} \le \frac{1}{3} \left(\frac{1}{4}\right)^{1/4}$. -/
theorem dinu_back_sub {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    (a * b) ^ (5 / 4 : ℝ) + (b * c) ^ (5 / 4 : ℝ) + (c * a) ^ (5 / 4 : ℝ) ≤
      (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
  have h4 := dinu_holder_step4 ha hb hc hsum
  have h3 : (a * b) ^ (3 / 2 : ℝ) + (b * c) ^ (3 / 2 : ℝ) + (c * a) ^ (3 / 2 : ℝ) ≤
      (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ ((a * b) ^ (2 : ℝ) + (b * c) ^ (2 : ℝ) + (c * a) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := dinu_holder_step3 ha hb hc hsum
      _ ≤ ((1 / 3 : ℝ) * (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by norm_num), mul_right_comm,
            ← Real.rpow_add (by norm_num)]
          norm_num
  have h2 : (a * b) ^ (4 / 3 : ℝ) + (b * c) ^ (4 / 3 : ℝ) + (c * a) ^ (4 / 3 : ℝ) ≤
      (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ ((a * b) ^ (3 / 2 : ℝ) + (b * c) ^ (3 / 2 : ℝ) + (c * a) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
            (1 / 3 : ℝ) ^ (1 / 3 : ℝ) := dinu_holder_step2 ha hb hc hsum
      _ ≤ ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
          gcongr
      _ = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
            mul_right_comm, ← Real.rpow_add (by norm_num)]
          norm_num
  calc
    _ ≤ ((a * b) ^ (4 / 3 : ℝ) + (b * c) ^ (4 / 3 : ℝ) + (c * a) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) *
          (1 / 3 : ℝ) ^ (1 / 4 : ℝ) := dinu_holder_step1 ha hb hc hsum
    _ ≤ ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 / 4 : ℝ) * (1 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
        gcongr
    _ = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
          mul_right_comm, ← Real.rpow_add (by norm_num)]
        norm_num

/-- Strict numerical comparison $\frac{1}{3} (1/4)^{1/4} < \frac{1}{4}$ (line 129). -/
theorem third_mul_quarter_rpow_quarter_lt_quarter :
    (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 4 : ℝ) < 1 / 4 := by
  have hpow : ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) < (1 / 4 : ℝ) ^ (4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra! hge
  exact hpow.not_ge (Real.rpow_le_rpow (by norm_num) hge (by norm_num))

/-- **Dinu's inequality (line 69 & line 129)**: for $a, b, c > 0$ with $a + b + c = 1$,
\[
  (ab)^{5/4} + (bc)^{5/4} + (ca)^{5/4} \le \frac{1}{4}
\]
(in fact strictly $< \frac{1}{4}$). -/
theorem dinu_inequality {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) :
    (a * b) ^ (5 / 4 : ℝ) + (b * c) ^ (5 / 4 : ℝ) + (c * a) ^ (5 / 4 : ℝ) ≤ 1 / 4 :=
  (dinu_back_sub ha.le hb.le hc.le hsum).trans third_mul_quarter_rpow_quarter_lt_quarter.le

/-- Strict form of Dinu's inequality (line 129): for $a, b, c > 0$ with $a + b + c = 1$,
$(ab)^{5/4} + (bc)^{5/4} + (ca)^{5/4} < \frac{1}{4}$. -/
theorem dinu_inequality_lt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) :
    (a * b) ^ (5 / 4 : ℝ) + (b * c) ^ (5 / 4 : ℝ) + (c * a) ^ (5 / 4 : ℝ) < 1 / 4 :=
  (dinu_back_sub ha.le hb.le hc.le hsum).trans_lt third_mul_quarter_rpow_quarter_lt_quarter

/-- Direct deduction of Dinu's sharp bound from Theorem 2.1 at $l = 1$, $m = \infty$, $s = 5/4$
(line 183). -/
theorem dinu_back_sub_via_convex_holder {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    (a * b) ^ (5 / 4 : ℝ) + (b * c) ^ (5 / 4 : ℝ) + (c * a) ^ (5 / 4 : ℝ) ≤
      (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
  let g : Fin 3 → ℝ := ![a * b, b * c, c * a]
  obtain ⟨hab, hbc, hca⟩ := pairwise_prod_le_quarter ha hb hc hsum
  have hg : ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ g i := by
    intro i _; fin_cases i <;> simp [g, mul_nonneg, ha, hb, hc]
  have hgM : ∀ i ∈ (univ : Finset (Fin 3)), g i ≤ 1 / 4 := by
    intro i _
    fin_cases i
    · simpa [g] using hab
    · simpa [g] using hbc
    · simpa [g] using hca
  have h := convex_holder_bound_finset_top (univ : Finset (Fin 3)) hg hgM
    (l := 1) (s := 5 / 4) zero_lt_one (by norm_num)
  simp only [Fin.sum_univ_three, g, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Real.rpow_one] at h
  change (a * b) ^ (5 / 4 : ℝ) + (b * c) ^ (5 / 4 : ℝ) + (c * a) ^ (5 / 4 : ℝ) ≤
      (a * b + b * c + c * a) * (1 / 4 : ℝ) ^ (5 / 4 - 1 : ℝ) at h
  norm_num at h
  refine h.trans (mul_le_mul_of_nonneg_right (pairwise_prod_sum_le_third hsum) (by positivity))

/-- Deduction of Dinu's inequality $(ab)^{5/4} + (bc)^{5/4} + (ca)^{5/4} \le \frac{1}{4}$ from
Theorem 2.1 at $l = 1$, $m = \infty$, $s = 5/4$ (line 183). -/
theorem dinu_inequality_via_convex_holder {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) :
    (a * b) ^ (5 / 4 : ℝ) + (b * c) ^ (5 / 4 : ℝ) + (c * a) ^ (5 / 4 : ℝ) ≤ 1 / 4 :=
  (dinu_back_sub_via_convex_holder ha.le hb.le hc.le hsum).trans
    third_mul_quarter_rpow_quarter_lt_quarter.le

/-! ### 3. General $n$-Variable Inequality (Lines 132–136) -/

private lemma prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i ^ r) = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc
      f a * ∏ i ∈ s, f i ≤ 1 * 1 :=
        mul_le_mul (hf1 a (Finset.mem_insert_self a s))
          (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)) zero_le_one
      _ = 1 := one_mul 1

/-- **General $n$-variable inequality (lines 132–136)**: for $n \ge 3$, $m > 0$, and positive reals
$a_1, \dots, a_n > 0$ with $\sum_{k=1}^n a_k = 1$,
\[
  \Biggl(\prod_{i=1}^n a_i^{1 + 1/m}\Biggr) \sum_{k=1}^n \Bigl(\frac{1}{a_k}\Bigr)^{1 + 1/m}
  \le \frac{n - 1}{2n} \Bigl(\frac{1}{4}\Bigr)^{1/m}.
\]
-/
theorem general_dinu_inequality {n : ℕ} (hn : 3 ≤ n) {m : ℝ} (hm : 0 < m)
    {a : Fin n → ℝ} (ha : ∀ k, 0 < a k) (hsum : ∑ k, a k = 1) :
    (∏ i, a i ^ (1 + 1 / m)) * ∑ k, (1 / a k) ^ (1 + 1 / m) ≤
      ((n : ℝ) - 1) / (2 * (n : ℝ)) * (1 / 4 : ℝ) ^ (1 / m) := by
  have _ : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm1 : 0 < 1 + 1 / m := by positivity
  have h_le_one : ∀ i, a i ≤ 1 := fun i ↦ by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ (ha j).le) (mem_univ i)
  let b : Fin n → ℝ := fun k ↦ ∏ i ∈ univ.erase k, a i
  have hb_pos : ∀ k, 0 < b k := fun k ↦ Finset.prod_pos fun i _ ↦ ha i
  have h_step_ne : ∀ k : Fin n, k + 1 ≠ k ∧ k + 1 + 1 ≠ k ∧ k + 1 + 1 ≠ k + 1 := by
    intro k
    have h10 : (1 : Fin n) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at this
    have hk1 : k + 1 ≠ k := fun h ↦ h10 (add_left_cancel (h.trans (add_zero k).symm))
    refine ⟨hk1, ?_, fun h ↦ hk1 (add_right_cancel h)⟩
    intro h
    have h20 : (1 : Fin n) + 1 = 0 := by
      apply add_left_cancel (a := k)
      calc
        k + ((1 : Fin n) + 1) = k + 1 + 1 := (add_assoc k 1 1).symm
        _ = k := h
        _ = k + 0 := (add_zero k).symm
    have hval := congrArg Fin.val h20
    have h0 : (0 : Fin n).val = 0 := rfl
    have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
    rw [Fin.val_add, h1val, h0, Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hval
    omega
  have hb_le_adj : ∀ k : Fin n, b k ≤ a (k + 1) * a (k + 1 + 1) := by
    intro k
    obtain ⟨hk1, hk2, hk12⟩ := h_step_ne k
    have hk1_mem : k + 1 ∈ univ.erase k := mem_erase.mpr ⟨hk1, mem_univ _⟩
    have hk2_mem : k + 1 + 1 ∈ (univ.erase k).erase (k + 1) :=
      mem_erase.mpr ⟨hk12, mem_erase.mpr ⟨hk2, mem_univ _⟩⟩
    have h_split : b k = a (k + 1) * (a (k + 1 + 1) *
        ∏ i ∈ ((univ.erase k).erase (k + 1)).erase (k + 1 + 1), a i) := by
      dsimp [b]
      rw [← Finset.mul_prod_erase (univ.erase k) a hk1_mem,
        ← Finset.mul_prod_erase ((univ.erase k).erase (k + 1)) a hk2_mem]
    rw [h_split, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (ha (k + 1)).le (ha (k + 1 + 1)).le)
      (finset_prod_le_one _ a (fun i _ ↦ (ha i).le) (fun i _ ↦ h_le_one i))
  have hb_le_quarter : ∀ k : Fin n, b k ≤ 1 / 4 := by
    intro k
    obtain ⟨_, _, hk12⟩ := h_step_ne k
    have h12_sum : a (k + 1) + a (k + 1 + 1) ≤ 1 := by
      rw [← hsum, ← Finset.add_sum_erase univ a (mem_univ (k + 1)),
        ← Finset.add_sum_erase (univ.erase (k + 1)) a (mem_erase.mpr ⟨hk12, mem_univ _⟩),
        ← add_assoc]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ (ha i).le)
    calc
      b k ≤ a (k + 1) * a (k + 1 + 1) := hb_le_adj k
      _ ≤ 1 / 4 := by
          nlinarith [sq_nonneg (a (k + 1) - a (k + 1 + 1)),
            mul_nonneg (add_nonneg (ha (k + 1)).le (ha (k + 1 + 1)).le)
              (sub_nonneg.mpr h12_sum)]
  have h_sum_b : ∑ k, b k ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    have h_adj_sum : ∑ k : Fin n, a (k + 1) * a (k + 1 + 1) = ∑ k : Fin n, a k * a (k + 1) :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ fun _ ↦ rfl
    have h_two_adj :
        2 * ∑ k : Fin n, a k * a (k + 1) ≤ (∑ k : Fin n, a k) ^ 2 - ∑ k : Fin n, a k ^ 2 := by
      rw [sq, Fintype.sum_mul_sum]
      have h_diag : (∑ i : Fin n, ∑ j : Fin n, a i * a j) =
          (∑ k : Fin n, a k ^ 2) + ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
            a p.1 * a p.2 := by
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not univ
          (fun p : Fin n × Fin n ↦ p.1 = p.2)]
        congr 1
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [sq]
      rw [h_diag, add_sub_cancel_left]
      let f₁ : Fin n → Fin n × Fin n := fun k ↦ (k, k + 1)
      let f₂ : Fin n → Fin n × Fin n := fun k ↦ (k + 1, k)
      have hf₁_inj : Function.Injective f₁ := fun k₁ k₂ h ↦ (Prod.mk.inj h).1
      have hf₂_inj : Function.Injective f₂ := fun k₁ k₂ h ↦ (Prod.mk.inj h).2
      have h_disj : Disjoint (univ.image f₁) (univ.image f₂) := by
        rw [Finset.disjoint_left]
        rintro _ hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨k₂, _, h_eq⟩
        have h1 : k₂ + 1 = k₁ := (Prod.mk.inj h_eq).1
        have h2 : k₂ = k₁ + 1 := (Prod.mk.inj h_eq).2
        have h_two : k₂ + 1 + 1 = k₂ := by rw [h1, ← h2]
        exact (h_step_ne k₂).2.1 h_two
      have h_sub : univ.image f₁ ∪ univ.image f₂ ⊆
          univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp₁ | hp₂
        · rcases Finset.mem_image.mp hp₁ with ⟨k, _, rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, (h_step_ne k).1.symm⟩
        · rcases Finset.mem_image.mp hp₂ with ⟨k, _, rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, (h_step_ne k).1⟩
      calc
        2 * ∑ k : Fin n, a k * a (k + 1) =
            (∑ k : Fin n, a (f₁ k).1 * a (f₁ k).2) + (∑ k : Fin n, a (f₂ k).1 * a (f₂ k).2) := by
          simp only [f₁, f₂, two_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        _ = (∑ p ∈ univ.image f₁, a p.1 * a p.2) + (∑ p ∈ univ.image f₂, a p.1 * a p.2) := by
          rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hf₁_inj h),
            Finset.sum_image (fun k₁ _ k₂ _ h ↦ hf₂_inj h)]
        _ = ∑ p ∈ univ.image f₁ ∪ univ.image f₂, a p.1 * a p.2 :=
          (Finset.sum_union h_disj).symm
        _ ≤ ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), a p.1 * a p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sub fun p _ _ ↦ mul_nonneg (ha p.1).le (ha p.2).le
    have h_cs : (1 : ℝ) ≤ (n : ℝ) * ∑ k : Fin n, a k ^ 2 := by
      have h_sq_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h_id : ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
          2 * ((n : ℝ) * ∑ k : Fin n, a k ^ 2 - (∑ k : Fin n, a k) ^ 2) := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [h_id, hsum, one_pow] at h_sq_nn
      linarith
    calc
      ∑ k : Fin n, b k ≤ ∑ k : Fin n, a (k + 1) * a (k + 1 + 1) :=
        Finset.sum_le_sum fun k _ ↦ hb_le_adj k
      _ = ∑ k : Fin n, a k * a (k + 1) := h_adj_sum
      _ ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
          rw [hsum, one_pow] at h_two_adj
          rw [le_div_iff₀ (by positivity)]
          nlinarith
  have h_rewrite :
      (∏ i, a i ^ (1 + 1 / m)) * ∑ k, (1 / a k) ^ (1 + 1 / m) = ∑ k, b k ^ (1 + 1 / m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h_prod_rpow : (∏ i, a i ^ (1 + 1 / m)) = (∏ i, a i) ^ (1 + 1 / m) :=
      prod_rpow_eq_rpow_prod univ a (fun i _ ↦ (ha i).le) (1 + 1 / m)
    have h_inv_rpow : (1 / a k) ^ (1 + 1 / m) = (a k)⁻¹ ^ (1 + 1 / m) := by rw [one_div]
    rw [h_prod_rpow, h_inv_rpow,
      ← Real.mul_rpow (Finset.prod_nonneg fun i _ ↦ (ha i).le) (inv_nonneg.mpr (ha k).le)]
    congr 1
    dsimp [b]
    rw [← Finset.mul_prod_erase univ a (mem_univ k), mul_comm (a k),
      mul_inv_cancel_right₀ (ha k).ne']
  rw [h_rewrite]
  have h_interp := convex_holder_bound_finset_top (univ : Finset (Fin n))
    (fun k _ ↦ (hb_pos k).le) (fun k _ ↦ hb_le_quarter k)
    (l := 1) (s := 1 + 1 / m) zero_lt_one (by linarith [div_pos one_pos hm])
  simp only [Real.rpow_one, add_sub_cancel_left] at h_interp
  exact h_interp.trans (mul_le_mul_of_nonneg_right h_sum_b (Real.rpow_nonneg (by norm_num) _))

/-- Non-vacuity witness for `dinu_inequality` at `(a, b, c) = (1/2, 1/3, 1/6)`. -/
theorem dinu_inequality_witness :
    let a : ℝ := 1 / 2
    let b : ℝ := 1 / 3
    let c : ℝ := 1 / 6
    (0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1) ∧
      (a * b) ^ (5 / 4 : ℝ) + (b * c) ^ (5 / 4 : ℝ) + (c * a) ^ (5 / 4 : ℝ) ≤ 1 / 4 := by
  dsimp only
  have hpos : (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 3 ∧ (0 : ℝ) < 1 / 6 ∧
      (1 / 2 : ℝ) + 1 / 3 + 1 / 6 = 1 := by
    norm_num
  exact ⟨hpos, dinu_inequality hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2⟩

/-- Counterexample showing that `general_dinu_inequality` fails at $n = 2$ (take $m = 1$,
$a = (1/2, 1/2)$, where LHS $= 1/2 > 1/16 =$ RHS). -/
theorem general_dinu_inequality_counterexample_two :
    let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ k, 0 < a k) ∧ (∑ k, a k = 1) ∧
      ¬ ((∏ i, a i ^ (1 + 1 / (1 : ℝ))) * ∑ k, (1 / a k) ^ (1 + 1 / (1 : ℝ)) ≤
        ((2 : ℝ) - 1) / (2 * (2 : ℝ)) * (1 / 4 : ℝ) ^ (1 / (1 : ℝ))) := by
  dsimp only
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, by simp [Fin.sum_univ_two]; norm_num, ?_⟩
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Counterexample showing that the unconditioned $n$-variable formula (lines 132–136) also
fails at $n = 1$ (take $m = 1$, $a = (1)$, where LHS $= 1 > 0 =$ RHS). -/
theorem general_dinu_inequality_counterexample_one :
    let a : Fin 1 → ℝ := ![1]
    (∀ k, 0 < a k) ∧ (∑ k, a k = 1) ∧
      ¬ ((∏ i, a i ^ (1 + 1 / (1 : ℝ))) * ∑ k, (1 / a k) ^ (1 + 1 / (1 : ℝ)) ≤
        ((1 : ℝ) - 1) / (2 * (1 : ℝ)) * (1 / 4 : ℝ) ^ (1 / (1 : ℝ))) := by
  dsimp only
  refine ⟨fun k ↦ by fin_cases k; norm_num, by simp, ?_⟩
  simp

/-- Counterexample showing that `general_dinu_inequality` also fails for negative $m$ even when
$n \ge 3$ (take $n = 3$, $m = -1$, $a = (1/3, 1/3, 1/3)$, where LHS $= 3 > 4/3 =$ RHS). -/
theorem general_dinu_inequality_counterexample_neg_m :
    let m : ℝ := -1
    let a : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    (∀ k, 0 < a k) ∧ (∑ k, a k = 1) ∧
      ¬ ((∏ i, a i ^ (1 + 1 / m)) * ∑ k, (1 / a k) ^ (1 + 1 / m) ≤
        ((3 : ℝ) - 1) / (2 * (3 : ℝ)) * (1 / 4 : ℝ) ^ (1 / m)) := by
  dsimp only
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  · simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

/-- Non-vacuity witness showing that the joint hypotheses of `general_dinu_inequality`
(`3 ≤ n`, `0 < m`, `∀ k, 0 < a k`, `∑ k, a k = 1`) hold on the non-degenerate point
`n = 3`, `m = 4`, `a = ![1 / 2, 1 / 3, 1 / 6]`. -/
theorem general_dinu_inequality_nonvacuous :
    let n : ℕ := 3
    let m : ℝ := 4
    let a : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    3 ≤ n ∧ 0 < m ∧ (∀ k, 0 < a k) ∧ (∑ k, a k = 1) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

end Papers.arxiv_2511_21765
