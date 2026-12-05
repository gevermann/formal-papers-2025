module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kinkar Chandra Das, Akbar Ali, "On the
   Augmented Sombor Index of Graphs", arXiv:2512.00618 (v1), https://arxiv.org/abs/2512.00618.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00618.ExtremalJoin

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Analytic ASO Index Bounds for Vertex and Edge Connectivity

Analytic derivative, monotonicity, and strict inequality bounds comparing two-component clique joins
$(K_t \cup K_s) \vee K_k$ (`Papers.arxiv_2512_00618.connTwoCompJoinGraph`) and the extremal
upper-bound function $g(x)$ (`Papers.arxiv_2512_00618.connAsoRealBound`) for vertex-connectivity
and edge-connectivity extremal theorems on `SimpleGraph.augmentedSomborIndex` (built on
`SimpleGraph.augmentedSomborRatio`).

## Main declarations

- **Analytic bounds for vertex connectivity**:
  - `Papers.arxiv_2512_00618.conn_ineq_connectivity_01`,
    `Papers.arxiv_2512_00618.augmentedSomborIndex_connTwoCompJoinGraph_lt`.
- **Analytic monotonicity for edge connectivity**:
  - `Papers.arxiv_2512_00618.sqrt_augmentedSomborRatio_gt_point_nine_sqrt`,
    `Papers.arxiv_2512_00618.strictMonoOn_connAsoRealBound`,
    `Papers.arxiv_2512_00618.connAsoUpperBound_lt_of_lt`.

## Source correspondence

Corresponds to `arXiv_version.tex` (`arXiv:2512.00618v1`, Section 4,
lines 530–648):
- Lines 530–552:
  `Papers.arxiv_2512_00618.augmentedSomborIndex_connTwoCompJoinGraph_lt`.
- Lines 553–596:
  `Papers.arxiv_2512_00618.conn_ineq_connectivity_01`.
- Lines 615–616, 618–621:
  `Papers.arxiv_2512_00618.sqrt_augmentedSomborRatio_gt_point_nine_sqrt`.
- Lines 637–648:
  `Papers.arxiv_2512_00618.strictMonoOn_connAsoRealBound`,
  `Papers.arxiv_2512_00618.connAsoUpperBound_lt_of_lt`.

## Source discrepancies

1. **Endpoint ratio comparison at $n = 7, 8$ (`arXiv:2512.00618v1`, `arXiv_version.tex`, lines
   588–589, `\eqref{Eq-con-last}`)**: Citing `\label{ee1}` (stated for $n > 8$), lines 588–589
   assert $\sqrt{h(n - 2, n - 2)} > \sqrt{h(n - 4, n - 1)}$ for $n \ge 7$, whereas this
   inequality reverses at $n = 7$ ($h(5, 5) = 25 / 4 < 45 / 7 = h(3, 6)$) and $n = 8$
   ($h(6, 6) = 36 / 5 < 65 / 9 = h(4, 7)$) for `SimpleGraph.augmentedSomborRatio`. (The earlier
   bounds on lines 513–519 for $n \ge 5$ and line 561 for $n \ge 7$ remain true as written and
   are proved directly here.) The target inequality $\phi(n - 4) > 0$ still holds for all
   $n \ge 7$ (`Papers.arxiv_2512_00618.conn_ineq_connectivity_01`), and is proved uniformly by
   rationalizing $\sqrt{h(2, n - 1)} - \sqrt{h(n - 4, n - 1)}$.
2. **Denominator and numerator replacements at $n = 7$ (`arXiv:2512.00618v1`, `arXiv_version.tex`,
   lines 581, 583)**:
   Replacing $(2n - 7)^{3/2}$ by $(2n - 8)^{3/2}$ in line 581 (and $\sqrt{2(n - 3)}$ by
   $2\sqrt{n - 4}$ in line 583) reverses the strict inequality at $n = 7$ because
   $2n^2 - 20n + 39 = -3 < 0$ when $n = 7$. The bound $\phi'(n - 4) < 0$ remains valid for all
   $n \ge 7$: at $n = 7$ the first term is already negative, and for $n \ge 8$ direct comparison
   with $(n - 2) / \sqrt{n - 3}$ establishes the inequality without replacing $2n - 7$ by $2n - 8$.
-/

public section

namespace Papers.arxiv_2512_00618

open SimpleGraph

/-! ### 1. Analytic Bounds and Strict Inequality for Theorem 3 -/

section AnalyticVertexBounds

private lemma two_mul_choose_two_local (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma add_div_sub_add_div_local {a b c d e f : ℝ} (hc : c ≠ 0) (hf : f ≠ 0) :
    (a + b / c) - (d + e / f) = ((a - d) * c * f + b * f - e * c) / (c * f) := by
  rw [eq_div_iff (mul_ne_zero hc hf), sub_mul, add_mul, add_mul,
    div_mul_eq_mul_div, mul_left_comm b, mul_div_cancel_left₀ _ hc,
    div_mul_eq_mul_div, mul_comm c f, mul_left_comm e, mul_div_cancel_left₀ _ hf]
  ring

private lemma ratio_sub_one_pos {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    0 < augmentedSomborRatio x ((n : ℝ) - 1) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact augmentedSomborRatio_pos (by linarith) (Or.inr (by linarith))

private lemma ratio_line_hasDerivAt {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (fun t : ℝ ↦ augmentedSomborRatio t ((n : ℝ) - 1))
      ((x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + x - 3) ^ 2) x := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (n : ℝ) + x - 3 ≠ 0 := by linarith
  have hfun : (fun t : ℝ ↦ augmentedSomborRatio t ((n : ℝ) - 1)) =
      fun t : ℝ ↦ (t ^ 2 + ((n : ℝ) - 1) ^ 2) / (t + ((n : ℝ) - 3)) := by
    ext t; rw [augmentedSomborRatio_def]; congr 1; ring
  rw [hfun]
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ((n : ℝ) - 1) ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (((n : ℝ) - 1) ^ 2)
  have hd : HasDerivAt (fun t : ℝ ↦ t + ((n : ℝ) - 3)) 1 x :=
    (hasDerivAt_id x).add_const ((n : ℝ) - 3)
  have hdiv := HasDerivAt.fun_div hnum hd (by linarith : x + ((n : ℝ) - 3) ≠ 0)
  convert hdiv using 1
  rw [show x + ((n : ℝ) - 3) = (n : ℝ) + x - 3 by ring]
  field_simp [hden]
  ring

private noncomputable def sqrtRatioDeriv (n : ℕ) (x : ℝ) : ℝ :=
  (x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2) /
    (2 * ((n : ℝ) + x - 3) ^ 2 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)))

private lemma sqrt_ratio_hasDerivAt {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (augmentedSomborRatio t ((n : ℝ) - 1)))
      (sqrtRatioDeriv n x) x := by
  have hpos : 0 < augmentedSomborRatio x ((n : ℝ) - 1) := ratio_sub_one_pos hn (by linarith)
  have hsqrt := HasDerivAt.sqrt (ratio_line_hasDerivAt hn hx) hpos.ne'
  convert hsqrt using 1
  rw [sqrtRatioDeriv,
    show 2 * ((n : ℝ) + x - 3) ^ 2 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) =
      ((n : ℝ) + x - 3) ^ 2 * (2 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))) by ring,
    ← div_div]

private lemma sqrtRatioDeriv_hasDerivAt {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (sqrtRatioDeriv n)
      ((2 * (((n : ℝ) - 3) ^ 2 + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + x - 3) ^ 3 *
          (2 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))) -
        ((x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + x - 3) ^ 2) *
          (2 * sqrtRatioDeriv n x)) /
        (2 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))) ^ 2) x := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hvpos : 0 < (n : ℝ) + x - 3 := by linarith
  have hpos : 0 < augmentedSomborRatio x ((n : ℝ) - 1) := ratio_sub_one_pos hn (by linarith)
  have hwpos : 0 < Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) := Real.sqrt_pos.mpr hpos
  let C : ℝ := ((n : ℝ) - 3) ^ 2 + ((n : ℝ) - 1) ^ 2
  have hfun : sqrtRatioDeriv n =
      fun t : ℝ ↦ (1 - C / (t + ((n : ℝ) - 3)) ^ 2) /
        (2 * Real.sqrt (augmentedSomborRatio t ((n : ℝ) - 1))) := by
    ext t
    rw [sqrtRatioDeriv]
    by_cases ht : (n : ℝ) + t - 3 = 0
    · have h0 : augmentedSomborRatio t ((n : ℝ) - 1) = 0 := by
        rw [augmentedSomborRatio_def, show t + ((n : ℝ) - 1) - 2 = 0 by linarith, div_zero]
      rw [ht, h0]
      simp
    · have ht' : t + ((n : ℝ) - 3) ≠ 0 := by intro h; apply ht; linarith
      have hsq : t ^ 2 + 2 * ((n : ℝ) - 3) * t - ((n : ℝ) - 1) ^ 2 =
          (t + ((n : ℝ) - 3)) ^ 2 - C := by
        simp only [C]; ring
      have hid : (t ^ 2 + 2 * ((n : ℝ) - 3) * t - ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + t - 3) ^ 2 =
          1 - C / (t + ((n : ℝ) - 3)) ^ 2 := by
        rw [hsq, show (n : ℝ) + t - 3 = t + ((n : ℝ) - 3) by ring, sub_div,
          div_self (pow_ne_zero 2 ht')]
      rw [show 2 * ((n : ℝ) + t - 3) ^ 2 * Real.sqrt (augmentedSomborRatio t ((n : ℝ) - 1)) =
            ((n : ℝ) + t - 3) ^ 2 * (2 * Real.sqrt (augmentedSomborRatio t ((n : ℝ) - 1)))
          by ring,
        ← div_div, hid]
  have hlin : HasDerivAt (fun t : ℝ ↦ t + ((n : ℝ) - 3)) 1 x :=
    (hasDerivAt_id x).add_const ((n : ℝ) - 3)
  have hden_deriv :
      HasDerivAt (fun t : ℝ ↦ (t + ((n : ℝ) - 3)) ^ 2) (2 * (x + ((n : ℝ) - 3))) x := by
    convert HasDerivAt.fun_pow hlin 2 using 1
    ring
  have hquot_deriv : HasDerivAt (fun t : ℝ ↦ C / (t + ((n : ℝ) - 3)) ^ 2)
      (-(2 * C / ((n : ℝ) + x - 3) ^ 3)) x := by
    have hd := HasDerivAt.fun_div (hasDerivAt_const x C) hden_deriv (pow_ne_zero 2 (by linarith))
    convert hd using 1
    rw [show x + ((n : ℝ) - 3) = (n : ℝ) + x - 3 by ring]
    field_simp [hvpos.ne']
    ring
  have htop_deriv : HasDerivAt (fun t : ℝ ↦ 1 - C / (t + ((n : ℝ) - 3)) ^ 2)
      (2 * C / ((n : ℝ) + x - 3) ^ 3) x := by
    simpa using hquot_deriv.const_sub (1 : ℝ)
  have hbot_deriv : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (augmentedSomborRatio t ((n : ℝ) - 1)))
      (2 * sqrtRatioDeriv n x) x :=
    (sqrt_ratio_hasDerivAt hn hx).const_mul 2
  have hdiv := HasDerivAt.fun_div htop_deriv hbot_deriv (by positivity)
  have hdiv' : HasDerivAt (sqrtRatioDeriv n)
      ((2 * C / ((n : ℝ) + x - 3) ^ 3 *
          (2 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))) -
        (1 - C / (x + ((n : ℝ) - 3)) ^ 2) * (2 * sqrtRatioDeriv n x)) /
        (2 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))) ^ 2) x :=
    hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ congrFun hfun t)
  convert hdiv' using 1
  have hsub : 1 - C / (x + ((n : ℝ) - 3)) ^ 2 =
      (x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + x - 3) ^ 2 := by
    have hsqx : x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2 =
        (x + ((n : ℝ) - 3)) ^ 2 - C := by
      simp only [C]; ring
    rw [hsqx, show (n : ℝ) + x - 3 = x + ((n : ℝ) - 3) by ring, sub_div,
      div_self (pow_ne_zero 2 (by linarith))]
  rw [hsub]

private lemma sqrtRatioDeriv_deriv_pos {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx1 : 1 ≤ x)
    (hx2 : x ≤ (n : ℝ) - 1) :
    0 < (2 * (((n : ℝ) - 3) ^ 2 + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + x - 3) ^ 3 *
          (2 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))) -
        ((x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + x - 3) ^ 2) *
          (2 * sqrtRatioDeriv n x)) /
        (2 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))) ^ 2 := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hvpos : 0 < (n : ℝ) + x - 3 := by linarith
  have hrpos : 0 < augmentedSomborRatio x ((n : ℝ) - 1) := ratio_sub_one_pos hn (by linarith)
  have hwpos : 0 < Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) := Real.sqrt_pos.mpr hrpos
  let w : ℝ := Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))
  have hwsq : w ^ 2 = (x ^ 2 + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + x - 3) := by
    rw [Real.sq_sqrt hrpos.le, augmentedSomborRatio_def]; congr 1; ring
  let psi : ℝ :=
    (((n : ℝ) - 1) ^ 2 * ((n : ℝ) * (7 * (n : ℝ) - 30) + 39) - x ^ 4) +
      4 * x * ((n : ℝ) - 3) * (((n : ℝ) - 1) ^ 2 - x ^ 2) +
      6 * ((n : ℝ) - 1) ^ 2 * x ^ 2
  have hpoly1 : 0 < ((n : ℝ) - 1) ^ 2 * ((n : ℝ) * (7 * (n : ℝ) - 30) + 39) - x ^ 4 := by
    have h6 : 0 < 6 * (n : ℝ) ^ 2 - 28 * (n : ℝ) + 38 := by nlinarith [sq_nonneg ((n : ℝ) - 4)]
    have hpow : ((n : ℝ) - 1) ^ 4 <
        ((n : ℝ) - 1) ^ 2 * ((n : ℝ) * (7 * (n : ℝ) - 30) + 39) := by
      nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1)]
    have hxpow : x ^ 4 ≤ ((n : ℝ) - 1) ^ 4 := pow_le_pow_left₀ (by linarith) hx2 4
    linarith
  have hpoly2 : 0 ≤ 4 * x * ((n : ℝ) - 3) * (((n : ℝ) - 1) ^ 2 - x ^ 2) := by
    have hsq : x ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := pow_le_pow_left₀ (by linarith) hx2 2
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
      (by linarith)
  have hpsi : 0 < psi := by nlinarith [sq_nonneg ((n : ℝ) - 1), sq_nonneg x]
  have hid :
      (2 * (((n : ℝ) - 3) ^ 2 + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + x - 3) ^ 3 * (2 * w) -
        ((x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + x - 3) ^ 2) *
          (2 * sqrtRatioDeriv n x)) =
      psi / (((n : ℝ) + x - 3) ^ 4 * w) := by
    rw [sqrtRatioDeriv]
    change 2 * (((n : ℝ) - 3) ^ 2 + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + x - 3) ^ 3 * (2 * w) -
      ((x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + x - 3) ^ 2) *
        (2 * ((x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2) /
          (2 * ((n : ℝ) + x - 3) ^ 2 * w))) = _
    field_simp [hvpos.ne', hwpos.ne']
    rw [hwsq]
    field_simp [hvpos.ne']
    simp only [psi]
    ring
  change 0 < _ / (2 * w) ^ 2
  rw [hid]
  exact div_pos (div_pos hpsi (mul_pos (pow_pos hvpos 4) hwpos))
    (sq_pos_of_pos (mul_pos two_pos hwpos))

private lemma ratio_two_gt_ratio_k {n k : ℕ} (hn : 7 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ n - 4) :
    augmentedSomborRatio (k : ℝ) ((n : ℝ) - 1) <
      augmentedSomborRatio (2 : ℝ) ((n : ℝ) - 1) := by
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hk4R : (k : ℝ) ≤ (n : ℝ) - 4 := by
    have : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    exact this ▸ Nat.cast_le.mpr hk4
  have hd1 : 0 < (n : ℝ) - 1 := by linarith
  have hd2 : 0 < (n : ℝ) + (k : ℝ) - 3 := by linarith
  have hid : augmentedSomborRatio 2 ((n : ℝ) - 1) - augmentedSomborRatio (k : ℝ) ((n : ℝ) - 1) =
      ((k : ℝ) - 2) * (((n : ℝ) - 1) ^ 2 - ((n : ℝ) - 1) * ((k : ℝ) + 2) + 4) /
        (((n : ℝ) - 1) * ((n : ℝ) + (k : ℝ) - 3)) := by
    rw [augmentedSomborRatio_def, augmentedSomborRatio_def,
      show (2 : ℝ) + ((n : ℝ) - 1) - 2 = (n : ℝ) - 1 by ring,
      show (k : ℝ) + ((n : ℝ) - 1) - 2 = (n : ℝ) + (k : ℝ) - 3 by ring,
      div_sub_div _ _ hd1.ne' hd2.ne']
    congr 1; ring
  have hfac : 0 < ((n : ℝ) - 1) ^ 2 - ((n : ℝ) - 1) * ((k : ℝ) + 2) + 4 := by
    have hmul : ((n : ℝ) - 1) * ((k : ℝ) + 2) ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hd1.le
    nlinarith
  have hpos : 0 < ((k : ℝ) - 2) * (((n : ℝ) - 1) ^ 2 - ((n : ℝ) - 1) * ((k : ℝ) + 2) + 4) /
      (((n : ℝ) - 1) * ((n : ℝ) + (k : ℝ) - 3)) :=
    div_pos (mul_pos (by linarith) hfac) (mul_pos hd1 hd2)
  linarith

private lemma phi_endpoint_pos {n : ℕ} (hn : 7 ≤ n) :
    0 < ((n : ℝ) - 4) * (Real.sqrt (augmentedSomborRatio ((n : ℝ) - 4) ((n : ℝ) - 1)) -
        Real.sqrt (augmentedSomborRatio 2 ((n : ℝ) - 1))) +
      Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)) := by
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : 0 < (n : ℝ) - 1 := by linarith
  have hd2 : 0 < 2 * (n : ℝ) - 7 := by linarith
  have hd3 : 0 < (n : ℝ) - 3 := by linarith
  let a := Real.sqrt (augmentedSomborRatio 2 ((n : ℝ) - 1))
  let b := Real.sqrt (augmentedSomborRatio ((n : ℝ) - 4) ((n : ℝ) - 1))
  let c := Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2))
  have ha_gt : (n : ℝ) - 2 < augmentedSomborRatio 2 ((n : ℝ) - 1) := by
    rw [augmentedSomborRatio_def, show (2 : ℝ) + ((n : ℝ) - 1) - 2 = (n : ℝ) - 1 by ring]
    have hnum : (2 : ℝ) ^ 2 + ((n : ℝ) - 1) ^ 2 =
        ((n : ℝ) - 2) * ((n : ℝ) - 1) + ((n : ℝ) + 3) := by ring
    rw [hnum, add_div, mul_div_cancel_right₀ _ hd1.ne']
    linarith [div_pos (by linarith : (0 : ℝ) < (n : ℝ) + 3) hd1]
  have hb_gt : (n : ℝ) - 2 < augmentedSomborRatio ((n : ℝ) - 4) ((n : ℝ) - 1) := by
    rw [augmentedSomborRatio_def, show (n : ℝ) - 4 + ((n : ℝ) - 1) - 2 = 2 * (n : ℝ) - 7 by ring]
    have hnum : ((n : ℝ) - 4) ^ 2 + ((n : ℝ) - 1) ^ 2 =
        ((n : ℝ) - 2) * (2 * (n : ℝ) - 7) + ((n : ℝ) + 3) := by ring
    rw [hnum, add_div, mul_div_cancel_right₀ _ hd2.ne']
    linarith [div_pos (by linarith : (0 : ℝ) < (n : ℝ) + 3) hd2]
  have hc_gt : (n : ℝ) - 2 < augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) := by
    rw [augmentedSomborRatio_sub_two_self (by linarith)]
    linarith [div_pos zero_lt_one hd3]
  have hsq_c : Real.sqrt ((n : ℝ) - 2) < c := Real.sqrt_lt_sqrt (by linarith) hc_gt
  have hsq_a : Real.sqrt ((n : ℝ) - 2) < a := Real.sqrt_lt_sqrt (by linarith) ha_gt
  have hsq_b : Real.sqrt ((n : ℝ) - 2) < b := Real.sqrt_lt_sqrt (by linarith) hb_gt
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hprod : 2 * ((n : ℝ) - 2) < c * (a + b) := by
    have h1 : 2 * Real.sqrt ((n : ℝ) - 2) < a + b := by linarith
    have h2 : Real.sqrt ((n : ℝ) - 2) * (2 * Real.sqrt ((n : ℝ) - 2)) < c * (a + b) :=
      mul_lt_mul'' hsq_c h1 (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg ((n : ℝ) - 2)])
    rw [mul_left_comm, Real.mul_self_sqrt (by linarith)] at h2
    exact h2
  have hdiff : augmentedSomborRatio 2 ((n : ℝ) - 1) -
      augmentedSomborRatio ((n : ℝ) - 4) ((n : ℝ) - 1) =
      ((n : ℝ) - 6) * ((n : ℝ) + 3) / (((n : ℝ) - 1) * (2 * (n : ℝ) - 7)) := by
    rw [augmentedSomborRatio_def, augmentedSomborRatio_def,
      show (2 : ℝ) + ((n : ℝ) - 1) - 2 = (n : ℝ) - 1 by ring,
      show (n : ℝ) - 4 + ((n : ℝ) - 1) - 2 = 2 * (n : ℝ) - 7 by ring,
      div_sub_div _ _ hd1.ne' hd2.ne']
    congr 1; ring
  have hfrac_lt : ((n : ℝ) - 4) * (augmentedSomborRatio 2 ((n : ℝ) - 1) -
      augmentedSomborRatio ((n : ℝ) - 4) ((n : ℝ) - 1)) < 2 * ((n : ℝ) - 2) := by
    rw [hdiff, mul_div_assoc', div_lt_iff₀ (mul_pos hd1 hd2)]
    nlinarith [sq_nonneg ((n : ℝ) - 7)]
  have hmul_ab : (a - b) * (a + b) =
      augmentedSomborRatio 2 ((n : ℝ) - 1) -
        augmentedSomborRatio ((n : ℝ) - 4) ((n : ℝ) - 1) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hbound : ((n : ℝ) - 4) * (a - b) * (a + b) < c * (a + b) := by
    rw [mul_assoc, hmul_ab]
    exact hfrac_lt.trans hprod
  have hlt_c : ((n : ℝ) - 4) * (a - b) < c :=
    lt_of_mul_lt_mul_right hbound (add_pos_of_pos_of_nonneg ha_pos (Real.sqrt_nonneg _)).le
  change 0 < ((n : ℝ) - 4) * (b - a) + c
  linarith

private lemma phi_deriv_endpoint_neg {n : ℕ} (hn : 7 ≤ n) :
    ((n : ℝ) - 4) * sqrtRatioDeriv n ((n : ℝ) - 4) -
      Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)) < 0 := by
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hvpos : 0 < (n : ℝ) + ((n : ℝ) - 4) - 3 := by linarith
  have hqpos : 0 < 2 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 17 := by nlinarith [sq_nonneg ((n : ℝ) - 3)]
  have hpos2 : 0 < augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) := by
    rw [augmentedSomborRatio_sub_two_self (by linarith)]
    exact add_pos (by linarith) (div_pos zero_lt_one (by linarith))
  have hsq2_pos : 0 < Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)) :=
    Real.sqrt_pos.mpr hpos2
  let P : ℝ := ((n : ℝ) - 4) ^ 2 + 2 * ((n : ℝ) - 3) * ((n : ℝ) - 4) - ((n : ℝ) - 1) ^ 2
  have hP_eq : P = 2 * (n : ℝ) ^ 2 - 20 * (n : ℝ) + 39 := by simp only [P]; ring
  by_cases hP : P ≤ 0
  · have hterm1 : ((n : ℝ) - 4) * sqrtRatioDeriv n ((n : ℝ) - 4) ≤ 0 := by
      rw [sqrtRatioDeriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (div_nonpos_of_nonpos_of_nonneg hP (by positivity))
    linarith
  · push Not at hP
    have hnum_lt : ((n : ℝ) - 4) * P < 2 * ((n : ℝ) - 4) * ((n : ℝ) - 2) ^ 2 := by
      have : P < 2 * ((n : ℝ) - 2) ^ 2 := by rw [hP_eq]; linarith
      nlinarith [show (0 : ℝ) < (n : ℝ) - 4 by linarith]
    have hw1_gt : ((n : ℝ) - 2) < Real.sqrt (2 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 17) := by
      refine Real.lt_sqrt_of_sq_lt ?_; nlinarith [sq_nonneg ((n : ℝ) - 3)]
    have hsqv_gt : Real.sqrt ((n : ℝ) - 3) <
        Real.sqrt ((n : ℝ) + ((n : ℝ) - 4) - 3) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hsqrt1_eq : Real.sqrt (augmentedSomborRatio ((n : ℝ) - 4) ((n : ℝ) - 1)) =
        Real.sqrt (2 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 17) /
          Real.sqrt ((n : ℝ) + ((n : ℝ) - 4) - 3) := by
      rw [augmentedSomborRatio_def, ← Real.sqrt_div hqpos.le]
      congr 2 <;> ring
    have hsqrt2_eq : Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)) =
        ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) - 3) := by
      rw [augmentedSomborRatio_sub_two_self (by linarith)]
      have hsq : (n : ℝ) - 1 + 1 / ((n : ℝ) - 3) = ((n : ℝ) - 2) ^ 2 / ((n : ℝ) - 3) := by
        rw [eq_div_iff (by linarith : (n : ℝ) - 3 ≠ 0), add_mul,
          one_div_mul_cancel (by linarith : (n : ℝ) - 3 ≠ 0)]
        ring
      rw [hsq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have hden_cmp : 2 * ((n : ℝ) - 4) * ((n : ℝ) - 2) * Real.sqrt ((n : ℝ) - 3) <
        2 * ((n : ℝ) + ((n : ℝ) - 4) - 3) * Real.sqrt ((n : ℝ) + ((n : ℝ) - 4) - 3) *
          Real.sqrt (2 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 17) := by
      have hA : 2 * ((n : ℝ) - 4) * Real.sqrt ((n : ℝ) - 3) <
          2 * ((n : ℝ) + ((n : ℝ) - 4) - 3) * Real.sqrt ((n : ℝ) + ((n : ℝ) - 4) - 3) :=
        mul_lt_mul'' (by linarith) hsqv_gt (by linarith) (Real.sqrt_nonneg _)
      have hB := mul_lt_mul'' hA hw1_gt
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by linarith)
      linarith
    have hden_eq : 2 * ((n : ℝ) + ((n : ℝ) - 4) - 3) ^ 2 *
        Real.sqrt (augmentedSomborRatio ((n : ℝ) - 4) ((n : ℝ) - 1)) =
        2 * ((n : ℝ) + ((n : ℝ) - 4) - 3) * Real.sqrt ((n : ℝ) + ((n : ℝ) - 4) - 3) *
          Real.sqrt (2 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 17) := by
      rw [hsqrt1_eq]
      have hne : Real.sqrt ((n : ℝ) + ((n : ℝ) - 4) - 3) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
      have hdiv_sq : ((n : ℝ) + ((n : ℝ) - 4) - 3) / Real.sqrt ((n : ℝ) + ((n : ℝ) - 4) - 3) =
          Real.sqrt ((n : ℝ) + ((n : ℝ) - 4) - 3) := by
        nth_rw 1 [← Real.sq_sqrt hvpos.le, sq]
        exact mul_div_cancel_right₀ _ hne
      calc 2 * ((n : ℝ) + ((n : ℝ) - 4) - 3) ^ 2 *
            (Real.sqrt (2 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 17) /
              Real.sqrt ((n : ℝ) + ((n : ℝ) - 4) - 3))
          = 2 * ((n : ℝ) + ((n : ℝ) - 4) - 3) *
              (((n : ℝ) + ((n : ℝ) - 4) - 3) /
                Real.sqrt ((n : ℝ) + ((n : ℝ) - 4) - 3)) *
              Real.sqrt (2 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 17) := by ring
        _ = 2 * ((n : ℝ) + ((n : ℝ) - 4) - 3) * Real.sqrt ((n : ℝ) + ((n : ℝ) - 4) - 3) *
              Real.sqrt (2 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 17) := by rw [hdiv_sq]
    have hden1_pos : 0 < 2 * ((n : ℝ) - 4) * ((n : ℝ) - 2) * Real.sqrt ((n : ℝ) - 3) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    have hfrac_cmp : ((n : ℝ) - 4) * P /
        (2 * ((n : ℝ) + ((n : ℝ) - 4) - 3) ^ 2 *
          Real.sqrt (augmentedSomborRatio ((n : ℝ) - 4) ((n : ℝ) - 1))) <
        (2 * ((n : ℝ) - 4) * ((n : ℝ) - 2) ^ 2) /
          (2 * ((n : ℝ) - 4) * ((n : ℝ) - 2) * Real.sqrt ((n : ℝ) - 3)) := by
      rw [hden_eq]
      exact div_lt_div₀ hnum_lt hden_cmp.le
        (mul_nonneg (by linarith) (sq_nonneg _)) hden1_pos
    have hrhs_eq : (2 * ((n : ℝ) - 4) * ((n : ℝ) - 2) ^ 2) /
        (2 * ((n : ℝ) - 4) * ((n : ℝ) - 2) * Real.sqrt ((n : ℝ) - 3)) =
        ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) - 3) := by
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (Real.sqrt_pos.mpr (by linarith)).ne')
        (Real.sqrt_pos.mpr (by linarith)).ne']
      ring
    rw [sqrtRatioDeriv, mul_div_assoc', hsqrt2_eq, ← hrhs_eq]
    exact sub_neg.mpr hfrac_cmp

/-- Analytic ratio-weight inequality for `5 ≤ n` and `1 ≤ k ≤ n - 4`:
`0 < k * (√h(k, n - 1) - √h(2, n - 1)) + (n - k - 3) * √h(n - 2, n - 2)`. -/
theorem conn_ineq_connectivity_01 {n k : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hk4 : k ≤ n - 4) :
    0 < (k : ℝ) * (Real.sqrt (augmentedSomborRatio k (n - 1)) -
        Real.sqrt (augmentedSomborRatio 2 (n - 1))) +
      ((n : ℝ) - (k : ℝ) - 3) * Real.sqrt (augmentedSomborRatio (n - 2) (n - 2)) := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk4R : (k : ℝ) ≤ (n : ℝ) - 4 := by
    have : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    exact this ▸ Nat.cast_le.mpr hk4
  have hcoef : 0 < (n : ℝ) - (k : ℝ) - 3 := by linarith
  have hself_pos : 0 < Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)) := by
    rw [Real.sqrt_pos, augmentedSomborRatio_sub_two_self (by linarith)]
    exact add_pos (by linarith) (div_pos zero_lt_one (by linarith))
  have hterm2_pos : 0 < ((n : ℝ) - (k : ℝ) - 3) *
      Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)) :=
    mul_pos hcoef hself_pos
  rcases Nat.lt_trichotomy k 2 with hk_lt | rfl | hk_gt
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    have h12 : augmentedSomborRatio 2 ((n : ℝ) - 1) < augmentedSomborRatio 1 ((n : ℝ) - 1) := by
      rw [augmentedSomborRatio_comm 2, augmentedSomborRatio_comm 1,
        augmentedSomborRatio_sub_one_two (by linarith),
        augmentedSomborRatio_sub_one_one (by linarith)]
      have hd1 : 0 < (n : ℝ) - 1 := by linarith
      have hd2 : 0 < (n : ℝ) - 2 := by linarith
      have hid := add_div_sub_add_div_local hd2.ne' hd1.ne' (a := (n : ℝ)) (b := 2)
        (d := (n : ℝ) - 1) (e := 4)
      have hnum : 0 < ((n : ℝ) - ((n : ℝ) - 1)) * ((n : ℝ) - 2) * ((n : ℝ) - 1) +
          2 * ((n : ℝ) - 1) - 4 * ((n : ℝ) - 2) := by nlinarith
      linarith [div_pos hnum (mul_pos hd2 hd1)]
    have hsqrt_lt : Real.sqrt (augmentedSomborRatio 2 ((n : ℝ) - 1)) <
        Real.sqrt (augmentedSomborRatio 1 ((n : ℝ) - 1)) :=
      Real.sqrt_lt_sqrt (ratio_sub_one_pos (by omega) (by norm_num)).le h12
    push_cast at hterm2_pos ⊢
    linarith
  · simp only [Nat.cast_ofNat, sub_self, mul_zero, zero_add]
    exact hterm2_pos
  · have hn7 : 7 ≤ n := by omega
    have hk3 : 3 ≤ k := hk_gt
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    let d : ℝ := (n : ℝ) - 4
    let c₀ : ℝ := Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2))
    let w : ℝ → ℝ := fun x ↦ Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))
    let phi : ℝ → ℝ := fun x ↦ d * (w x - w 2) + ((n : ℝ) - x - 3) * c₀
    have hw'_mono : ∀ x ∈ Set.Icc (3 : ℝ) d, sqrtRatioDeriv n x ≤ sqrtRatioDeriv n d := by
      intro x hx
      rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · exact le_rfl
      · have hdiff : DifferentiableOn ℝ (sqrtRatioDeriv n) (interior (Set.Icc (3 : ℝ) d)) :=
          fun z hz ↦ (sqrtRatioDeriv_hasDerivAt (n := n) (by omega)
            (by linarith [(interior_subset hz).1])).differentiableAt.differentiableWithinAt
        have hcont : ContinuousOn (sqrtRatioDeriv n) (Set.Icc (3 : ℝ) d) :=
          fun z hz ↦ (sqrtRatioDeriv_hasDerivAt (n := n) (by omega)
            (by linarith [hz.1])).continuousAt.continuousWithinAt
        have hpos_d : ∀ z ∈ interior (Set.Icc (3 : ℝ) d),
            0 ≤ deriv (sqrtRatioDeriv n) z := fun z hz ↦ by
          have hz' := interior_subset hz
          rw [(sqrtRatioDeriv_hasDerivAt (n := n) (by omega) (by linarith [hz'.1])).deriv]
          exact (sqrtRatioDeriv_deriv_pos (n := n) (by omega) (by linarith [hz'.1])
            (by linarith [hz'.2])).le
        have hsub := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (3 : ℝ) d) hcont hdiff
          hpos_d x hx d (Set.right_mem_Icc.mpr (by linarith : (3 : ℝ) ≤ d)) hxd.le
        linarith
    have hphi_deriv : ∀ x ∈ Set.Icc (3 : ℝ) d,
        HasDerivAt phi (d * sqrtRatioDeriv n x - c₀) x := fun x hx ↦ by
      have hw_d := sqrt_ratio_hasDerivAt (n := n) (x := x) (by omega) (by linarith [hx.1])
      have h1 : HasDerivAt (fun t ↦ d * (w t - w 2)) (d * sqrtRatioDeriv n x) x :=
        (hw_d.sub_const (w 2)).const_mul d
      have h2 : HasDerivAt (fun t ↦ ((n : ℝ) - t - 3) * c₀) ((-1) * c₀) x :=
        ((((hasDerivAt_id x).const_sub (n : ℝ)).sub_const 3)).mul_const c₀
      convert h1.add h2 using 1
      ring
    have hphi_cont : ContinuousOn phi (Set.Icc (3 : ℝ) d) :=
      fun x hx ↦ (hphi_deriv x hx).continuousAt.continuousWithinAt
    have hphi_diff : DifferentiableOn ℝ phi (interior (Set.Icc (3 : ℝ) d)) :=
      fun x hx ↦ (hphi_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    have hphi_deriv_le : ∀ x ∈ interior (Set.Icc (3 : ℝ) d), deriv phi x ≤ 0 := fun x hx ↦ by
      have hx' := interior_subset hx
      rw [(hphi_deriv x hx').deriv]
      have hle : d * sqrtRatioDeriv n x - c₀ ≤ d * sqrtRatioDeriv n d - c₀ :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left (hw'_mono x hx') (by linarith : 0 ≤ d)) c₀
      exact hle.trans (phi_deriv_endpoint_neg hn7).le
    have hphi_le : phi d ≤ phi (k : ℝ) := by
      have hk_mem : (k : ℝ) ∈ Set.Icc (3 : ℝ) d := ⟨hk3R, hk4R⟩
      have hd_mem : d ∈ Set.Icc (3 : ℝ) d := Set.right_mem_Icc.mpr (by linarith : (3 : ℝ) ≤ d)
      have hsub := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (3 : ℝ) d) hphi_cont
        hphi_diff hphi_deriv_le (k : ℝ) hk_mem d hd_mem hk4R
      linarith
    have hphi_d_pos : 0 < phi d := by
      have hsimp : (n : ℝ) - d - 3 = 1 := by simp only [d]; ring
      dsimp only [phi]
      rw [hsimp, one_mul]
      exact phi_endpoint_pos hn7
    have hphi_k_pos : 0 < phi (k : ℝ) := hphi_d_pos.trans_le hphi_le
    have hw_lt : w (k : ℝ) < w 2 :=
      Real.sqrt_lt_sqrt (ratio_sub_one_pos (by omega) (by linarith)).le
        (ratio_two_gt_ratio_k hn7 hk3 hk4)
    have hmul_le : d * (w (k : ℝ) - w 2) ≤ (k : ℝ) * (w (k : ℝ) - w 2) :=
      mul_le_mul_of_nonpos_right hk4R (sub_neg.mpr hw_lt).le
    change 0 < (k : ℝ) * (w (k : ℝ) - w 2) + ((n : ℝ) - (k : ℝ) - 3) * c₀
    linarith

private lemma ratio_self_lt_sub_two_self {n d : ℕ} (hn : 5 ≤ n) (hd2 : 2 ≤ d)
    (hd3 : d ≤ n - 3) :
    augmentedSomborRatio (d : ℝ) (d : ℝ) <
      augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hd3R : (d : ℝ) ≤ (n : ℝ) - 3 := by
    have : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    exact this ▸ Nat.cast_le.mpr hd3
  have hd_sub : 0 < (d : ℝ) - 1 := by linarith
  have hn_sub : 0 < (n : ℝ) - 3 := by linarith
  have h1 : augmentedSomborRatio (d : ℝ) (d : ℝ) = (d : ℝ) ^ 2 / ((d : ℝ) - 1) := by
    rw [augmentedSomborRatio_def, div_eq_div_iff (by linarith) hd_sub.ne']; ring
  have h2 : augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) =
      ((n : ℝ) - 2) ^ 2 / ((n : ℝ) - 3) := by
    rw [augmentedSomborRatio_def, div_eq_div_iff (by linarith) hn_sub.ne']; ring
  have hid : ((n : ℝ) - 2) ^ 2 / ((n : ℝ) - 3) - (d : ℝ) ^ 2 / ((d : ℝ) - 1) =
      (((n : ℝ) - 2 - (d : ℝ)) * (((n : ℝ) - 3) * ((d : ℝ) - 1) - 1)) /
        (((n : ℝ) - 3) * ((d : ℝ) - 1)) := by
    rw [div_sub_div _ _ hn_sub.ne' hd_sub.ne']; congr 1; ring
  have hprod : 2 ≤ ((n : ℝ) - 3) * ((d : ℝ) - 1) := by nlinarith
  have hpos : 0 < (((n : ℝ) - 2 - (d : ℝ)) * (((n : ℝ) - 3) * ((d : ℝ) - 1) - 1)) /
      (((n : ℝ) - 3) * ((d : ℝ) - 1)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hn_sub hd_sub)
  linarith

private lemma ratio_sub_one_le_sub_one_two {n d : ℕ} (hn : 5 ≤ n) (hd2 : 2 ≤ d)
    (hd3 : d ≤ n - 3) :
    augmentedSomborRatio ((n : ℝ) - 1) (d : ℝ) ≤ augmentedSomborRatio ((n : ℝ) - 1) 2 := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hd3R : (d : ℝ) ≤ (n : ℝ) - 3 := by
    have : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    exact this ▸ Nat.cast_le.mpr hd3
  have hd1 : 0 < (n : ℝ) - 1 := by linarith
  have hd2' : 0 < (n : ℝ) - 1 + (d : ℝ) - 2 := by linarith
  have hid : augmentedSomborRatio ((n : ℝ) - 1) 2 - augmentedSomborRatio ((n : ℝ) - 1) (d : ℝ) =
      ((d : ℝ) - 2) * (((n : ℝ) - 1) ^ 2 - ((n : ℝ) - 1) * ((d : ℝ) + 2) + 4) /
        (((n : ℝ) - 1) * ((n : ℝ) - 1 + (d : ℝ) - 2)) := by
    rw [augmentedSomborRatio_def, augmentedSomborRatio_def,
      show (n : ℝ) - 1 + 2 - 2 = (n : ℝ) - 1 by ring, div_sub_div _ _ hd1.ne' hd2'.ne']
    congr 1; ring
  have hfac : 0 < ((n : ℝ) - 1) ^ 2 - ((n : ℝ) - 1) * ((d : ℝ) + 2) + 4 := by
    have hmul : ((n : ℝ) - 1) * ((d : ℝ) + 2) ≤ ((n : ℝ) - 1) * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hd1.le
    nlinarith
  have hnn : 0 ≤ ((d : ℝ) - 2) * (((n : ℝ) - 1) ^ 2 - ((n : ℝ) - 1) * ((d : ℝ) + 2) + 4) /
      (((n : ℝ) - 1) * ((n : ℝ) - 1 + (d : ℝ) - 2)) :=
    div_nonneg (mul_nonneg (by linarith) hfac.le) (mul_pos hd1 hd2').le
  linarith

private lemma choose_two_add_choose_two_le (t s n k : ℕ) (ht2 : 2 ≤ t)
    (ht : 2 * t ≤ n - k) (hs : s = n - k - t) :
    t.choose 2 + s.choose 2 + (n - k - 3) ≤ (n - k - 1).choose 2 := by
  subst hs
  have hs2 : 2 ≤ n - k - t := by omega
  suffices 2 * (t.choose 2 + (n - k - t).choose 2 + (n - k - 3)) ≤ 2 * (n - k - 1).choose 2 by omega
  have hm2 : n - k - 1 - 1 = n - k - 2 := by omega
  rw [mul_add, mul_add, two_mul_choose_two_local, two_mul_choose_two_local,
    two_mul_choose_two_local, hm2]
  have hm_cast : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
  zify [show 1 ≤ t by omega, show 1 ≤ n - k - t by omega, show t ≤ n - k by omega,
    show 3 ≤ n - k by omega, show 1 ≤ n - k by omega, show 2 ≤ n - k by omega]
  rw [hm_cast]
  have hid : ((n : ℤ) - k - 1) * ((n : ℤ) - k - 2) -
      (t * (t - 1) + ((n : ℤ) - k - t) * ((n : ℤ) - k - t - 1) + 2 * ((n : ℤ) - k - 3)) =
      2 * ((t : ℤ) - 2) * ((n : ℤ) - k - t - 2) := by ring
  have hprod : 0 ≤ 2 * ((t : ℤ) - 2) * ((n : ℤ) - k - t - 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by omega)
  linarith

/-- Strict augmented Sombor index inequality comparing two-component clique joins: for `5 ≤ n`,
`1 ≤ k ≤ n - 4`, and `2 ≤ t ≤ (n - k) / 2`,
`augmentedSomborIndex (connTwoCompJoinGraph t (n - k - t) k) < connAsoUpperBound n k`. -/
theorem augmentedSomborIndex_connTwoCompJoinGraph_lt {n k t : ℕ}
    (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hk4 : k ≤ n - 4) (ht2 : 2 ≤ t) (ht : 2 * t ≤ n - k) :
    augmentedSomborIndex (connTwoCompJoinGraph t (n - k - t) k) < connAsoUpperBound n k := by
  let s : ℕ := n - k - t
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have hsum : 4 ≤ t + s + k := by dsimp [s]; omega
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast_n : (t : ℝ) + (s : ℝ) + (k : ℝ) - 1 = (n : ℝ) - 1 := by
    have hn_nat : t + s + k = n := by dsimp [s]; omega
    have hR : ((t + s + k : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast hn_nat
    push_cast at hR; linarith
  have hcast_tk : (t : ℝ) + (k : ℝ) - 1 = ((t + k - 1 : ℕ) : ℝ) := by
    have hR := congrArg (Nat.cast (R := ℝ)) (by omega : (t + k - 1) + 1 = t + k)
    push_cast at hR; linarith
  have hcast_sk : (s : ℝ) + (k : ℝ) - 1 = ((s + k - 1 : ℕ) : ℝ) := by
    have hR := congrArg (Nat.cast (R := ℝ)) (by omega : (s + k - 1) + 1 = s + k)
    push_cast at hR; linarith
  have hlt_s : Real.sqrt (augmentedSomborRatio ((s : ℝ) + (k : ℝ) - 1) ((s : ℝ) + (k : ℝ) - 1)) <
      Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)) := by
    rw [hcast_sk]
    exact Real.sqrt_lt_sqrt (augmentedSomborRatio_nonneg (by
      exact_mod_cast (by dsimp [s]; omega : 2 < (s + k - 1) + (s + k - 1))))
      (ratio_self_lt_sub_two_self hn (by omega) (by dsimp [s]; omega))
  have hlt_t : Real.sqrt (augmentedSomborRatio ((t : ℝ) + (k : ℝ) - 1) ((t : ℝ) + (k : ℝ) - 1)) <
      Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)) := by
    rw [hcast_tk]
    exact Real.sqrt_lt_sqrt (augmentedSomborRatio_nonneg (by
      exact_mod_cast (by omega : 2 < (t + k - 1) + (t + k - 1))))
      (ratio_self_lt_sub_two_self hn (by omega) (by omega))
  have hle_tk : Real.sqrt (augmentedSomborRatio ((n : ℝ) - 1) ((t : ℝ) + (k : ℝ) - 1)) ≤
      Real.sqrt (augmentedSomborRatio ((n : ℝ) - 1) 2) := by
    rw [hcast_tk]
    exact Real.sqrt_le_sqrt (ratio_sub_one_le_sub_one_two hn (by omega) (by omega))
  have hle_sk : Real.sqrt (augmentedSomborRatio ((n : ℝ) - 1) ((s : ℝ) + (k : ℝ) - 1)) ≤
      Real.sqrt (augmentedSomborRatio ((n : ℝ) - 1) 2) := by
    rw [hcast_sk]
    exact Real.sqrt_le_sqrt (ratio_sub_one_le_sub_one_two hn (by omega) (by dsimp [s]; omega))
  have ht_ch : (1 : ℝ) ≤ ((t.choose 2 : ℕ) : ℝ) := by
    have : 2 ≤ t * (t - 1) := Nat.mul_le_mul ht2 (by omega : 1 ≤ t - 1)
    have : 1 ≤ t.choose 2 := by have := two_mul_choose_two_local t; omega
    exact_mod_cast this
  have hs_ch : (1 : ℝ) ≤ ((s.choose 2 : ℕ) : ℝ) := by
    have : 2 ≤ s * (s - 1) := Nat.mul_le_mul hs2 (by omega : 1 ≤ s - 1)
    have : 1 ≤ s.choose 2 := by have := two_mul_choose_two_local s; omega
    exact_mod_cast this
  have hstep1 :
      augmentedSomborIndex (connTwoCompJoinGraph t s k) <
        ((k.choose 2 : ℕ) : ℝ) * Real.sqrt ((n : ℝ) + 1 / ((n : ℝ) - 2)) +
          (((s.choose 2 : ℕ) : ℝ) + ((t.choose 2 : ℕ) : ℝ)) *
            Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)) +
          (k : ℝ) * ((n : ℝ) - (k : ℝ)) *
            Real.sqrt (augmentedSomborRatio 2 ((n : ℝ) - 1)) := by
    rw [augmentedSomborIndex_connTwoCompJoinGraph hk1 (by omega) (by omega) hsum, hcast_n,
      augmentedSomborRatio_sub_one_self (by linarith)]
    have hts : (t : ℝ) + (s : ℝ) = (n : ℝ) - (k : ℝ) := by
      have hts_R : ((t + s + k : ℕ) : ℝ) = (n : ℝ) :=
        congrArg Nat.cast (by dsimp [s]; omega : t + s + k = n)
      push_cast at hts_R; linarith
    have h1 := mul_lt_mul_of_pos_left hlt_s (by linarith : 0 < ((s.choose 2 : ℕ) : ℝ))
    have h2 := mul_lt_mul_of_pos_left hlt_t (by linarith : 0 < ((t.choose 2 : ℕ) : ℝ))
    have h3 := mul_le_mul_of_nonneg_left hle_tk (by positivity : 0 ≤ (k : ℝ) * (t : ℝ))
    have h4 := mul_le_mul_of_nonneg_left hle_sk (by positivity : 0 ≤ (k : ℝ) * (s : ℝ))
    rw [augmentedSomborRatio_comm 2 ((n : ℝ) - 1)]
    have hid : (k : ℝ) * (t : ℝ) * Real.sqrt (augmentedSomborRatio ((n : ℝ) - 1) 2) +
        (k : ℝ) * (s : ℝ) * Real.sqrt (augmentedSomborRatio ((n : ℝ) - 1) 2) =
        (k : ℝ) * ((n : ℝ) - (k : ℝ)) * Real.sqrt (augmentedSomborRatio ((n : ℝ) - 1) 2) := by
      rw [← add_mul, ← mul_add, hts]
    linarith
  have hchoose_le : (((s.choose 2 : ℕ) : ℝ) + ((t.choose 2 : ℕ) : ℝ)) ≤
      (((n - k - 1).choose 2 : ℕ) : ℝ) - ((n : ℝ) - (k : ℝ) - 3) := by
    have hR : ((t.choose 2 + s.choose 2 + (n - k - 3) : ℕ) : ℝ) ≤
        (((n - k - 1).choose 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (choose_two_add_choose_two_le t s n k ht2 ht rfl)
    have hcast3 : ((n - k - 3 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat]
    push_cast at hR; rw [hcast3] at hR; linarith
  have hstep2 :
      (((s.choose 2 : ℕ) : ℝ) + ((t.choose 2 : ℕ) : ℝ)) *
          Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)) ≤
        (((n - k - 1).choose 2 : ℕ) : ℝ) * Real.sqrt ((n : ℝ) - 1 + 1 / ((n : ℝ) - 3)) -
          ((n : ℝ) - (k : ℝ) - 3) *
            Real.sqrt (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)) := by
    have hmul := mul_le_mul_of_nonneg_right hchoose_le
      (Real.sqrt_nonneg (augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2)))
    rw [augmentedSomborRatio_sub_two_self (by linarith)] at hmul ⊢
    linarith
  have h2_le_12 : Real.sqrt (augmentedSomborRatio 2 ((n : ℝ) - 1)) ≤
      Real.sqrt ((n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5))) := by
    refine Real.sqrt_le_sqrt ?_
    rw [augmentedSomborRatio_comm, augmentedSomborRatio_sub_one_two (by linarith)]
    have hd1 : 0 < (n : ℝ) - 1 := by linarith
    have hd25 : 0 < 2 * (2 * (n : ℝ) - 5) := by linarith
    have hid := add_div_sub_add_div_local hd25.ne' hd1.ne'
      (a := (n : ℝ) - 1 / 2) (b := 5) (d := (n : ℝ) - 1) (e := 4)
    have hnum : 0 ≤ (((n : ℝ) - 1 / 2) - ((n : ℝ) - 1)) * (2 * (2 * (n : ℝ) - 5)) * ((n : ℝ) - 1) +
        5 * ((n : ℝ) - 1) - 4 * (2 * (2 * (n : ℝ) - 5)) := by
      have hfac : 0 ≤ 2 * ((n : ℝ) - 4) * ((n : ℝ) - 5) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith [div_nonneg hnum (mul_pos hd25 hd1).le]
  have hcast_n1 : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hstep3 :
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) * Real.sqrt (augmentedSomborRatio 2 ((n : ℝ) - 1)) ≤
        (k : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
          Real.sqrt ((n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5))) +
          (k : ℝ) * Real.sqrt (augmentedSomborRatio 2 ((n : ℝ) - 1)) := by
    have hsplit : (k : ℝ) * ((n : ℝ) - (k : ℝ)) *
          Real.sqrt (augmentedSomborRatio 2 ((n : ℝ) - 1)) =
        (k : ℝ) * ((n - k - 1 : ℕ) : ℝ) * Real.sqrt (augmentedSomborRatio 2 ((n : ℝ) - 1)) +
          (k : ℝ) * Real.sqrt (augmentedSomborRatio 2 ((n : ℝ) - 1)) := by
      rw [hcast_n1]; ring
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left h2_le_12
      (by positivity : 0 ≤ (k : ℝ) * ((n - k - 1 : ℕ) : ℝ))
    linarith [hmul]
  have nineq := conn_ineq_connectivity_01 hn hk1 hk4
  have hcast_k_self : augmentedSomborRatio (k : ℝ) ((n : ℝ) - 1) =
      (((n : ℝ) - 1) ^ 2 + (k : ℝ) ^ 2) / ((n : ℝ) + (k : ℝ) - 3) := by
    rw [augmentedSomborRatio_def]; congr 1 <;> ring
  rw [connAsoUpperBound_def, ← hcast_k_self]
  change augmentedSomborIndex (connTwoCompJoinGraph t s k) < _
  linarith

end AnalyticVertexBounds

/-! ### 2. Analytic Monotonicity for Theorem 4 -/

section AnalyticEdgeBounds

/-- Uniform lower bound for `4 ≤ n` and `1 ≤ x`:
`(9 / 10 : ℝ) * Real.sqrt n < Real.sqrt (augmentedSomborRatio x (n - 1))`. -/
theorem sqrt_augmentedSomborRatio_gt_point_nine_sqrt {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    (9 / 10 : ℝ) * Real.sqrt n < Real.sqrt (augmentedSomborRatio x (n - 1)) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) + x - 3 := by linarith
  have hpoly : 0 < 100 * (((n : ℝ) - 1) ^ 2 + x ^ 2) - 81 * (n : ℝ) * ((n : ℝ) + x - 3) := by
    have hid : 4 * (100 * (((n : ℝ) - 1) ^ 2 + x ^ 2) - 81 * (n : ℝ) * ((n : ℝ) + x - 3)) =
        (20 * x - 81 / 10 * (n : ℝ)) ^ 2 +
          1039 / 100 * (n : ℝ) ^ 2 + 172 * (n : ℝ) + 400 := by ring
    have hsq : 0 ≤ (20 * x - 81 / 10 * (n : ℝ)) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (n : ℝ)]
  have hlt : ((9 / 10 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 < augmentedSomborRatio x ((n : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt (by linarith), augmentedSomborRatio_def]
    have hden' : x + ((n : ℝ) - 1) - 2 = (n : ℝ) + x - 3 := by ring
    rw [hden', lt_div_iff₀ hden]
    linarith
  exact Real.lt_sqrt_of_sq_lt hlt

private lemma mul_sqrtRatioDeriv_gt {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx1 : 1 ≤ x)
    (hx2 : x ≤ (n : ℝ) - 2) :
    -(9 / 10 : ℝ) * Real.sqrt n < x * sqrtRatioDeriv n x := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hvpos : 0 < (n : ℝ) + x - 3 := by linarith
  have hrpos : 0 < augmentedSomborRatio x ((n : ℝ) - 1) := ratio_sub_one_pos hn (by linarith)
  have hwpos : 0 < Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) := Real.sqrt_pos.mpr hrpos
  have hv_ge : (n : ℝ) - 2 ≤ (n : ℝ) + x - 3 := by linarith
  have hsqrt_gt : ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 2) <
      ((n : ℝ) + x - 3) * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) := by
    have h1 : (((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 2)) ^ 2 <
        (((n : ℝ) + x - 3) * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt hrpos.le,
        augmentedSomborRatio_def]
      have hden' : x + ((n : ℝ) - 1) - 2 = (n : ℝ) + x - 3 := by ring
      rw [hden', mul_div_assoc', mul_comm (((n : ℝ) + x - 3) ^ 2), ← mul_div_assoc',
        show ((n : ℝ) + x - 3) ^ 2 / ((n : ℝ) + x - 3) = (n : ℝ) + x - 3 by
          rw [sq, mul_div_cancel_right₀ _ hvpos.ne']]
      have hrad : ((n : ℝ) - 1) ^ 2 < x ^ 2 + ((n : ℝ) - 1) ^ 2 := by nlinarith
      calc ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2)
          ≤ ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + x - 3) :=
            mul_le_mul_of_nonneg_left hv_ge (sq_nonneg _)
        _ < (x ^ 2 + ((n : ℝ) - 1) ^ 2) * ((n : ℝ) + x - 3) :=
            mul_lt_mul_of_pos_right hrad hvpos
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  have h18 : (n : ℝ) - 1 < (9 / 5 : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2) := by
    have hsq : ((n : ℝ) - 1) ^ 2 <
        ((9 / 5 : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hsq
  have hmain1 : x * ((n : ℝ) - 1) ^ 2 ≤ ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
  have hmain2 : ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 <
      (9 / 5 : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) + x - 3) ^ 2 *
        Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) := by
    have hA : ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 <
        (9 / 5 : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) - 2) *
          (((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 2)) := by
      nlinarith [mul_lt_mul_of_pos_left h18 (mul_pos (by linarith : 0 < (n : ℝ) - 2)
        (by linarith : 0 < (n : ℝ) - 1))]
    have hB : (9 / 5 : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) - 2) *
          (((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 2)) ≤
        (9 / 5 : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) + x - 3) *
          (((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_ge (by positivity))
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    have hC : (9 / 5 : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) + x - 3) *
          (((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 2)) <
        (9 / 5 : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) + x - 3) ^ 2 *
          Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) := by
      have hpos_coeff : 0 < (9 / 5 : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) + x - 3) :=
        mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))) hvpos
      have hC' := mul_lt_mul_of_pos_left hsqrt_gt hpos_coeff
      linarith
    linarith
  have hmain3 : -x * ((n : ℝ) - 1) ^ 2 <
      x * (x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2) := by
    nlinarith [mul_pos (by linarith : 0 < x) (by nlinarith : 0 < x ^ 2 + 2 * ((n : ℝ) - 3) * x)]
  have hnum_pos : 0 < (9 / 5 : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) + x - 3) ^ 2 *
      Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) +
      x * (x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2) := by linarith
  have hdiv_pos : 0 < ((9 / 5 : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) + x - 3) ^ 2 *
      Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) +
      x * (x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2)) /
      (2 * ((n : ℝ) + x - 3) ^ 2 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))) :=
    div_pos hnum_pos (by positivity)
  have hsplit : ((9 / 5 : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) + x - 3) ^ 2 *
      Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) +
      x * (x ^ 2 + 2 * ((n : ℝ) - 3) * x - ((n : ℝ) - 1) ^ 2)) /
      (2 * ((n : ℝ) + x - 3) ^ 2 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1))) =
      (9 / 10 : ℝ) * Real.sqrt (n : ℝ) + x * sqrtRatioDeriv n x := by
    rw [sqrtRatioDeriv]; field_simp [hvpos.ne', hwpos.ne']; ring
  linarith

private lemma tail_weights_chain {n : ℕ} (hn : 4 ≤ n) :
    0 < Real.sqrt ((n : ℝ) - 1 + 1 / ((n : ℝ) - 3)) ∧
      Real.sqrt ((n : ℝ) - 1 + 1 / ((n : ℝ) - 3)) <
        Real.sqrt ((n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5))) ∧
      Real.sqrt ((n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5))) <
        Real.sqrt ((n : ℝ) + 1 / ((n : ℝ) - 2)) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos1 : 0 < (n : ℝ) - 1 + 1 / ((n : ℝ) - 3) :=
    add_pos (by linarith) (div_pos zero_lt_one (by linarith))
  have h12 : (n : ℝ) - 1 + 1 / ((n : ℝ) - 3) <
      (n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5)) := by
    have hd3 : 0 < (n : ℝ) - 3 := by linarith
    have hd25 : 0 < 2 * (2 * (n : ℝ) - 5) := by linarith
    have hid := add_div_sub_add_div_local hd25.ne' hd3.ne'
      (a := (n : ℝ) - 1 / 2) (b := 5) (d := (n : ℝ) - 1) (e := 1)
    have hnum : 0 < (((n : ℝ) - 1 / 2) - ((n : ℝ) - 1)) * (2 * (2 * (n : ℝ) - 5)) * ((n : ℝ) - 3) +
        5 * ((n : ℝ) - 3) - 1 * (2 * (2 * (n : ℝ) - 5)) := by
      have hfac : 0 < 2 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 10 := by nlinarith [sq_nonneg ((n : ℝ) - 4)]
      linarith
    linarith [div_pos hnum (mul_pos hd25 hd3)]
  have h23 : (n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5)) < (n : ℝ) + 1 / ((n : ℝ) - 2) := by
    rw [← augmentedSomborRatio_sub_one_sub_two (by linarith),
      ← augmentedSomborRatio_sub_one_self (by linarith)]
    exact augmentedSomborRatio_sub_one_sub_two_lt_sub_one_self hnR
  exact ⟨Real.sqrt_pos.mpr hpos1, Real.sqrt_lt_sqrt hpos1.le h12,
    Real.sqrt_lt_sqrt (hpos1.le.trans h12.le) h23⟩

/-- Strict monotonicity of `connAsoRealBound n` on `[1, n - 2]` for `4 ≤ n`. -/
theorem strictMonoOn_connAsoRealBound {n : ℕ} (hn : 4 ≤ n) :
    StrictMonoOn (connAsoRealBound n) (Set.Icc 1 ((n : ℝ) - 2)) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let A : ℝ := Real.sqrt ((n : ℝ) + 1 / ((n : ℝ) - 2))
  let B : ℝ := Real.sqrt ((n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5)))
  let C : ℝ := Real.sqrt ((n : ℝ) - 1 + 1 / ((n : ℝ) - 3))
  obtain ⟨_, hCB, hBA⟩ := tail_weights_chain hn
  let g' : ℝ → ℝ := fun x ↦
    Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) + x * sqrtRatioDeriv n x +
      (x - 1 / 2) * A + ((n : ℝ) - 2 * x - 1) * B - (((n : ℝ) - x - 1) - 1 / 2) * C
  have hderiv : ∀ x ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 2),
      HasDerivAt (connAsoRealBound n) (g' x) x := fun x hx ↦ by
    have hfun : connAsoRealBound n = fun t : ℝ ↦
        t * Real.sqrt (augmentedSomborRatio t ((n : ℝ) - 1)) +
          t * (t - 1) / 2 * A + t * ((n : ℝ) - t - 1) * B +
          ((n : ℝ) - t - 1) * ((n : ℝ) - t - 2) / 2 * C := by
      ext t
      simp only [connAsoRealBound_def, A, B, C, augmentedSomborRatio_def]
      rw [show t + ((n : ℝ) - 1) - 2 = (n : ℝ) + t - 3 by ring,
        show t ^ 2 + ((n : ℝ) - 1) ^ 2 = ((n : ℝ) - 1) ^ 2 + t ^ 2 by ring]
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (augmentedSomborRatio t ((n : ℝ) - 1)))
        (1 * Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) + x * sqrtRatioDeriv n x) x :=
      (hasDerivAt_id x).fun_mul (sqrt_ratio_hasDerivAt hn hx.1)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * (t - 1) / 2 * A) ((x - 1 / 2) * A) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t * (t - 1)) (1 * (x - 1) + x * 1) x :=
        (hasDerivAt_id x).fun_mul ((hasDerivAt_id x).sub_const 1)
      convert (hp.div_const 2).mul_const A using 1; ring
    have h3 : HasDerivAt (fun t : ℝ ↦ t * ((n : ℝ) - t - 1) * B)
        (((n : ℝ) - 2 * x - 1) * B) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t * ((n : ℝ) - t - 1))
          (1 * ((n : ℝ) - x - 1) + x * (-1)) x :=
        (hasDerivAt_id x).fun_mul (((hasDerivAt_id x).const_sub (n : ℝ)).sub_const 1)
      convert hp.mul_const B using 1; ring
    have h4 : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) - t - 1) * ((n : ℝ) - t - 2) / 2 * C)
        (-(((n : ℝ) - x - 1) - 1 / 2) * C) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ (n : ℝ) - t - 1) (-1) x :=
        ((hasDerivAt_id x).const_sub (n : ℝ)).sub_const 1
      have hb : HasDerivAt (fun t : ℝ ↦ (n : ℝ) - t - 2) (-1) x :=
        ((hasDerivAt_id x).const_sub (n : ℝ)).sub_const 2
      convert ((ha.fun_mul hb).div_const 2).mul_const C using 1; ring
    convert ((h1.fun_add h2).fun_add h3).fun_add h4 using 1
    simp only [g']; ring
  have hg'_pos : ∀ x ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 2), 0 < g' x := fun x hx ↦ by
    have hterm1 :
        0 < Real.sqrt (augmentedSomborRatio x ((n : ℝ) - 1)) + x * sqrtRatioDeriv n x := by
      linarith [sqrt_augmentedSomborRatio_gt_point_nine_sqrt hn hx.1,
        mul_sqrtRatioDeriv_gt hn hx.1 hx.2]
    have hx12 : 0 < x - 1 / 2 := by linarith [hx.1]
    have hnx : 0 < (n : ℝ) - x - 1 - 1 / 2 := by linarith [hx.2]
    have hcoef_sum : (x - 1 / 2) + ((n : ℝ) - 2 * x - 1) - (((n : ℝ) - x - 1) - 1 / 2) = 0 := by
      ring
    have hterm2 : 0 < (x - 1 / 2) * A + ((n : ℝ) - 2 * x - 1) * B -
        (((n : ℝ) - x - 1) - 1 / 2) * C := by
      rcases le_or_gt x (((n : ℝ) - 1) / 2) with hle | hgt
      · have hB_ge : ((n : ℝ) - 2 * x - 1) * C ≤ ((n : ℝ) - 2 * x - 1) * B :=
          mul_le_mul_of_nonneg_left hCB.le (by linarith)
        have hA_gt : (x - 1 / 2) * C < (x - 1 / 2) * A :=
          mul_lt_mul_of_pos_left (hCB.trans hBA) hx12
        linarith [show ((x - 1 / 2) + ((n : ℝ) - 2 * x - 1) - (((n : ℝ) - x - 1) - 1 / 2)) * C = 0
          by rw [hcoef_sum, zero_mul]]
      · have hB_gt : ((n : ℝ) - 2 * x - 1) * A < ((n : ℝ) - 2 * x - 1) * B :=
          mul_lt_mul_of_neg_left hBA (by linarith)
        have hC_gt : -(((n : ℝ) - x - 1) - 1 / 2) * A < -(((n : ℝ) - x - 1) - 1 / 2) * C := by
          have := mul_lt_mul_of_pos_left (hCB.trans hBA) hnx
          linarith
        linarith [show ((x - 1 / 2) + ((n : ℝ) - 2 * x - 1) - (((n : ℝ) - x - 1) - 1 / 2)) * A = 0
          by rw [hcoef_sum, zero_mul]]
    dsimp only [g']; linarith
  have hcont : ContinuousOn (connAsoRealBound n) (Set.Icc (1 : ℝ) ((n : ℝ) - 2)) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff :
      DifferentiableOn ℝ (connAsoRealBound n) (interior (Set.Icc (1 : ℝ) ((n : ℝ) - 2))) :=
    fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hderiv_pos : ∀ x ∈ interior (Set.Icc (1 : ℝ) ((n : ℝ) - 2)),
      (0 : ℝ) < deriv (connAsoRealBound n) x := fun x hx ↦ by
    have hx' := interior_subset hx
    rw [(hderiv x hx').deriv]
    exact hg'_pos x hx'
  intro x hx y hy hxy
  have hsub := Convex.mul_sub_lt_image_sub_of_lt_deriv (convex_Icc (1 : ℝ) ((n : ℝ) - 2))
    hcont hdiff hderiv_pos x hx y hy hxy
  linarith

/-- Strict monotonicity of `connAsoUpperBound n` on integers `1 ≤ k < k' ≤ n - 2` for
`4 ≤ n`. -/
theorem connAsoUpperBound_lt_of_lt {n k k' : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hkk : k < k')
    (hk' : k' ≤ n - 2) :
    connAsoUpperBound n k < connAsoUpperBound n k' := by
  rw [connAsoUpperBound_eq_connAsoRealBound (by omega),
    connAsoUpperBound_eq_connAsoRealBound (by omega)]
  have hk_mem : (k : ℝ) ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 2) := by
    refine ⟨by exact_mod_cast hk1, ?_⟩
    have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    exact this ▸ Nat.cast_le.mpr (by omega)
  have hk'_mem : (k' : ℝ) ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 2) := by
    refine ⟨by exact_mod_cast (by omega : 1 ≤ k'), ?_⟩
    have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    exact this ▸ Nat.cast_le.mpr hk'
  exact strictMonoOn_connAsoRealBound hn hk_mem hk'_mem (Nat.cast_lt.mpr hkk)

end AnalyticEdgeBounds

end Papers.arxiv_2512_00618
