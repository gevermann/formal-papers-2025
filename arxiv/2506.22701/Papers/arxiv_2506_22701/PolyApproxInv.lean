module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jie Yu, "Lower bounds for trace
   estimation via Block Krylov and other methods", arXiv:2506.22701,
   https://arxiv.org/abs/2506.22701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Polynomial.Pochhammer
import Papers.arxiv_2506_22701.PolyApproxMonomial

/-!
# Polynomial Approximation Bounds for $x^{-1/2}$ and $x^{-1}$

Unconditional formalization of the inverse square-root and inverse polynomial approximation bounds
in Section 3 (`\label{sec:upperbk}`) of Shi Jie Yu, *Lower bounds for trace estimation via Block
Krylov and other methods* (`arXiv:2506.22701`):

1. **Polynomial approximation of $x^{-1/2}$** (`exists_poly_approx_inv_sqrt_explicit` and
   `exists_poly_approx_inv_sqrt`, `\label{prop:inverse_square_root_polyapprox}`): for any
   $\kappa \ge 2$ and $0 < \delta < 1/2$, there exists a polynomial $q_{\kappa, \delta}$ of degree
   $O(\sqrt{\kappa} \ln(\kappa / \delta))$ such that $|q_{\kappa, \delta}(x) - x^{-1/2}| \le
   \delta / \sqrt{\kappa}$ for all $x \in [1, \kappa]$.
2. **Polynomial approximation of $x^{-1}$** (`exists_poly_approx_inv_explicit` and
   `exists_poly_approx_inv`, Theorem in Section 3.2): for any $\kappa \ge 2$ and $0 < \delta < 1/2$,
   there exists a polynomial $p_{\kappa, \delta}$ of degree $O(\sqrt{\kappa} \ln(\kappa / \delta))$
   such that $|p_{\kappa, \delta}(x) - x^{-1}| \le \delta / \kappa$ for all $x \in [1, \kappa]$.

## Main declarations

- `Papers.«arxiv-2506.22701».exists_poly_approx_inv_sqrt_explicit`
- `Papers.«arxiv-2506.22701».exists_poly_approx_inv_sqrt`
- `Papers.«arxiv-2506.22701».exists_poly_approx_inv_explicit`
- `Papers.«arxiv-2506.22701».exists_poly_approx_inv`

## Source correspondence

- `main.tex` (`arXiv:2506.22701`, Section `\label{sec:upperbk}`):
  - `\label{prop:inverse_square_root_polyapprox}`: `exists_poly_approx_inv_sqrt_explicit`,
    `exists_poly_approx_inv_sqrt`.
  - Theorem ("Polynomial approximation of $X^{-1}$", lines 174–176):
    `exists_poly_approx_inv_explicit`, `exists_poly_approx_inv`.
-/

public section

noncomputable section

open Polynomial Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2506_22701

/-! ### Degree bound arithmetic and inverse / inverse-square-root approximation -/

section InverseApprox

/-- Upper bound `T = ⌈κ * ln(2κ / δ)⌉ ≤ 3 * κ * ln(κ / δ)` and `1 < ln(κ / δ)` for `κ ≥ 2` and
`0 < δ < 1 / 2`. -/
private lemma ceil_kappa_log_le {κ δ : ℝ} (hκ : 2 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 < Real.log (κ / δ) ∧
      (Nat.ceil (κ * Real.log (2 * κ / δ)) : ℝ) ≤ 3 * κ * Real.log (κ / δ) := by
  have hκ_pos : 0 < κ := by linarith
  have he_lt4 : Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9
    linarith
  have h4_lt : 4 < κ / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hL : 1 < Real.log (κ / δ) := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    exact Real.log_lt_log (Real.exp_pos 1) (he_lt4.trans h4_lt)
  have hM : Real.log (2 * κ / δ) ≤ 2 * Real.log (κ / δ) := by
    rw [show 2 * κ / δ = 2 * (κ / δ) by ring, Real.log_mul two_ne_zero (by positivity)]
    have h2 : Real.log 2 < 1 := by
      rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
      exact Real.log_lt_log zero_lt_two (by linarith [Real.exp_one_gt_d9])
    linarith
  have h1 : (Nat.ceil (κ * Real.log (2 * κ / δ)) : ℝ) ≤ κ * Real.log (2 * κ / δ) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hκ_pos.le
      (Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)))).le
  have h2 : κ * Real.log (2 * κ / δ) ≤ κ * (2 * Real.log (κ / δ)) :=
    mul_le_mul_of_nonneg_left hM hκ_pos.le
  exact ⟨hL, by nlinarith⟩

/-- Unified degree bound: if `κ ≥ 2`, `0 < δ < 1 / 2`, `1 ≤ s ≤ 3 * κ * ln(κ / δ)`, and
`0 < δs` with `2 / δs ≤ 288 * (κ / δ) ^ 4`, then
`⌈√(2 * s * ln(2 / δs))⌉ ≤ 12 * √κ * ln(κ / δ)`. -/
private lemma ceil_sqrt_two_mul_log_le {κ δ δs : ℝ} (hκ : 2 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {s : ℕ} (hs1 : 1 ≤ s) (hs_le : (s : ℝ) ≤ 3 * κ * Real.log (κ / δ))
    (hδs0 : 0 < δs) (h2_div : 2 / δs ≤ 288 * (κ / δ) ^ 4) :
    (Nat.ceil (Real.sqrt (2 * (s : ℝ) * Real.log (2 / δs))) : ℝ) ≤
      12 * Real.sqrt κ * Real.log (κ / δ) := by
  have hκ_pos : 0 < κ := by linarith
  obtain ⟨hL, _⟩ := ceil_kappa_log_le hκ hδ0 hδ1
  set L : ℝ := Real.log (κ / δ)
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hlog288 : Real.log 288 ≤ 6 := by
    rw [show (6 : ℝ) = Real.log (Real.exp 6) by rw [Real.log_exp]]
    refine Real.log_le_log (by norm_num) ?_
    have he2 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h6 : (27 / 10 : ℝ) ^ 6 ≤ Real.exp 6 := by
      calc (27 / 10 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he2 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hlog_arg : Real.log (2 / δs) ≤ 10 * L := by
    calc Real.log (2 / δs)
        ≤ Real.log (288 * (κ / δ) ^ 4) := Real.log_le_log (by positivity) h2_div
      _ = Real.log 288 + 4 * L := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          simp only [Nat.cast_ofNat, L]
      _ ≤ 6 * L + 4 * L := by nlinarith
      _ = 10 * L := by ring
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  by_cases h2_div_ge : 1 ≤ 2 / δs
  · have hprod : 2 * (s : ℝ) * Real.log (2 / δs) ≤ (8 * Real.sqrt κ * L) ^ 2 := by
      have h1 : 2 * (s : ℝ) * Real.log (2 / δs) ≤ 2 * (3 * κ * L) * (10 * L) :=
        mul_le_mul (by linarith) hlog_arg (Real.log_nonneg h2_div_ge) (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hκ_pos.le]
      nlinarith
    have hsqrt_le : Real.sqrt (2 * (s : ℝ) * Real.log (2 / δs)) ≤ 8 * Real.sqrt κ * L :=
      (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
    have hceil_lt : (Nat.ceil (Real.sqrt (2 * (s : ℝ) * Real.log (2 / δs))) : ℝ) ≤
        8 * Real.sqrt κ * L + 1 :=
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (by linarith)
    have hsqrtκ : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr (by linarith)
    have hone : 1 ≤ Real.sqrt κ * L := by nlinarith
    linarith
  · push Not at h2_div_ge
    have hneg : Real.log (2 / δs) < 0 := Real.log_neg (by positivity) h2_div_ge
    have hprod_neg : 2 * (s : ℝ) * Real.log (2 / δs) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    have hsqrt0 : Real.sqrt (2 * (s : ℝ) * Real.log (2 / δs)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos hprod_neg.le
    rw [hsqrt0, Nat.ceil_zero, Nat.cast_zero]
    positivity

/-- Truncation bound for `T = ⌈κ * ln(2κ / δ)⌉`: `κ * (1 - 1 / κ) ^ (T + 1) ≤ δ / 2`. -/
private lemma kappa_one_sub_inv_pow_le {κ δ : ℝ} (hκ : 2 ≤ κ) (hδ0 : 0 < δ) :
    κ * (1 - 1 / κ) ^ (Nat.ceil (κ * Real.log (2 * κ / δ)) + 1) ≤ δ / 2 := by
  have hκ_pos : 0 < κ := by linarith
  have h1k_nn : 0 ≤ 1 - 1 / κ := by
    rw [sub_nonneg, div_le_one hκ_pos]; linarith
  have h1k_le_one : 1 - 1 / κ ≤ 1 := by linarith [show 0 < 1 / κ by positivity]
  set T : ℕ := Nat.ceil (κ * Real.log (2 * κ / δ))
  have hexp_step : 1 - 1 / κ ≤ Real.exp (-(1 / κ)) := by
    simpa [sub_eq_neg_add] using Real.add_one_le_exp (-(1 / κ))
  have hT_ge : κ * Real.log (2 * κ / δ) ≤ T := Nat.le_ceil _
  calc κ * (1 - 1 / κ) ^ (T + 1)
      = κ * (1 - 1 / κ) ^ T * (1 - 1 / κ) := by ring
    _ ≤ κ * (1 - 1 / κ) ^ T * 1 := mul_le_mul_of_nonneg_left h1k_le_one (by positivity)
    _ = κ * (1 - 1 / κ) ^ T := mul_one _
    _ ≤ κ * (Real.exp (-(1 / κ))) ^ T :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1k_nn hexp_step T) hκ_pos.le
    _ = κ * Real.exp (-(T : ℝ) / κ) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
    _ ≤ κ * Real.exp (-Real.log (2 * κ / δ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hκ_pos.le
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ hκ_pos]
          linarith
    _ = δ / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- The generalized binomial coefficients `c_t = Ring.choose (-1/2) t` satisfy `|c_t| ≤ 1`. -/
private lemma abs_ring_choose_neg_half_le_one (t : ℕ) :
    |Ring.choose (-(1 / 2 : ℝ)) t| ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hchoose_step :
        Ring.choose (-(1 / 2 : ℝ)) (t + 1) =
          Ring.choose (-(1 / 2 : ℝ)) t * ((-(1 / 2 : ℝ) - (t : ℝ)) / ((t : ℝ) + 1)) := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-(1 / 2 : ℝ)) (t + 1)
      have h0 := Ring.descPochhammer_eq_factorial_smul_choose (-(1 / 2 : ℝ)) t
      have hp : (descPochhammer ℤ (t + 1)).smeval (-(1 / 2 : ℝ)) =
          (descPochhammer ℤ t).smeval (-(1 / 2 : ℝ)) * (-(1 / 2 : ℝ) - (t : ℝ)) := by
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C]
        simp
      rw [hp, h0, nsmul_eq_mul, nsmul_eq_mul, Nat.factorial_succ] at h1
      push_cast at h1
      have hfac : ((t.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
      have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
      have hmul : Ring.choose (-(1 / 2 : ℝ)) (t + 1) * ((t : ℝ) + 1) =
          Ring.choose (-(1 / 2 : ℝ)) t * (-(1 / 2 : ℝ) - (t : ℝ)) := by
        apply mul_left_cancel₀ hfac
        linear_combination -h1
      rw [mul_div_assoc', eq_div_iff ht1, hmul]
    rw [hchoose_step, abs_mul, abs_div]
    have hnum : |-(1 / 2 : ℝ) - (t : ℝ)| = (t : ℝ) + 1 / 2 := by
      rw [show -(1 / 2 : ℝ) - (t : ℝ) = -((t : ℝ) + 1 / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
    have hden : |(t : ℝ) + 1| = (t : ℝ) + 1 := abs_of_pos (by positivity)
    rw [hnum, hden]
    have hfrac : ((t : ℝ) + 1 / 2) / ((t : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc |Ring.choose (-(1 / 2 : ℝ)) t| * (((t : ℝ) + 1 / 2) / ((t : ℝ) + 1))
        ≤ 1 * 1 := mul_le_mul ih hfrac (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-- Binomial Taylor truncation bound for `(1 + y) ^ (-1 / 2)`:
for `κ ≥ 2` and `|y| ≤ 1 - 1 / κ`,
`|(1 + y) ^ (-1 / 2) - ∑ t ∈ range (T + 1), Ring.choose (-1 / 2) t * y ^ t|`
is at most `κ * (1 - 1 / κ) ^ (T + 1)`. -/
private lemma abs_one_add_rpow_neg_half_sub_partial_sum_le {κ y : ℝ} (hκ : 2 ≤ κ)
    (hy : |y| ≤ 1 - 1 / κ) (T : ℕ) :
    |(1 + y) ^ (-(1 / 2 : ℝ)) -
        ∑ t ∈ Finset.range (T + 1), Ring.choose (-(1 / 2 : ℝ)) t * y ^ t| ≤
      κ * (1 - 1 / κ) ^ (T + 1) := by
  have hκ_pos : 0 < κ := by linarith
  have h1k_nn : 0 ≤ 1 - 1 / κ := by
    rw [sub_nonneg, div_le_one hκ_pos]; linarith
  have hy_lt_one : |y| < 1 := hy.trans_lt (by linarith [show 0 < 1 / κ by positivity])
  have hy_ball : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr hy_lt_one
  have hhasSum : HasSum (fun t : ℕ ↦ Ring.choose (-(1 / 2 : ℝ)) t * y ^ t)
      ((1 + y) ^ (-(1 / 2 : ℝ))) := by
    have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℝ))).hasSum hy_ball
    simp only [zero_add] at h
    refine h.congr_fun fun n ↦ ?_
    rw [binomialSeries_apply, smul_eq_mul]
    congr 1
    simp
  have hgeom : HasSum (fun k : ℕ ↦ |y| ^ (k + (T + 1))) (|y| ^ (T + 1) / (1 - |y|)) := by
    have h0 := hasSum_geometric_of_lt_one (abs_nonneg y) hy_lt_one
    have hmul := h0.mul_left (|y| ^ (T + 1))
    simpa [pow_add, mul_comm, div_eq_mul_inv] using hmul
  have hsplit : ∑ t ∈ Finset.range (T + 1), Ring.choose (-(1 / 2 : ℝ)) t * y ^ t +
      ∑' k : ℕ, Ring.choose (-(1 / 2 : ℝ)) (k + (T + 1)) * y ^ (k + (T + 1)) =
      (1 + y) ^ (-(1 / 2 : ℝ)) := by
    rw [hhasSum.summable.sum_add_tsum_nat_add (T + 1), hhasSum.tsum_eq]
  have hdiff_eq : (1 + y) ^ (-(1 / 2 : ℝ)) -
      ∑ t ∈ Finset.range (T + 1), Ring.choose (-(1 / 2 : ℝ)) t * y ^ t =
      ∑' k : ℕ, Ring.choose (-(1 / 2 : ℝ)) (k + (T + 1)) * y ^ (k + (T + 1)) := by
    linarith
  have htail_norm :
      ‖∑' k : ℕ, Ring.choose (-(1 / 2 : ℝ)) (k + (T + 1)) * y ^ (k + (T + 1))‖ ≤
        |y| ^ (T + 1) / (1 - |y|) := by
    have hsumm : Summable
        (fun k : ℕ ↦ ‖Ring.choose (-(1 / 2 : ℝ)) (k + (T + 1)) * y ^ (k + (T + 1))‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom.summable
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg y) _)
        (abs_ring_choose_neg_half_le_one (k + (T + 1)))
    refine (norm_tsum_le_tsum_norm hsumm).trans ?_
    rw [← hgeom.tsum_eq]
    refine hsumm.tsum_le_tsum (fun k ↦ ?_) hgeom.summable
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg y) _)
      (abs_ring_choose_neg_half_le_one (k + (T + 1)))
  rw [hdiff_eq, ← Real.norm_eq_abs]
  refine htail_norm.trans ?_
  have h1y_ge : 1 / κ ≤ 1 - |y| := by linarith
  calc |y| ^ (T + 1) / (1 - |y|)
      ≤ (1 - 1 / κ) ^ (T + 1) / (1 / κ) :=
        div_le_div₀ (pow_nonneg h1k_nn _)
          (pow_le_pow_left₀ (abs_nonneg y) hy (T + 1)) (by positivity) h1y_ge
    _ = κ * (1 - 1 / κ) ^ (T + 1) := by field_simp [hκ_pos.ne']

/-- Telescoping bound
`∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((N : ℝ) + 1)`. -/
private lemma sum_inv_succ_sq_le (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hstep : 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) - 1 / ((N : ℝ) + 2) ^ 2 =
        1 / (((N : ℝ) + 1) * ((N : ℝ) + 2) ^ 2) := by
      field_simp [hN1.ne', hN2.ne']; ring
    have hpos : (0 : ℝ) ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2) ^ 2) := by positivity
    rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
    calc ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 2) ^ 2
        ≤ (2 - 1 / ((N : ℝ) + 1)) + 1 / ((N : ℝ) + 2) ^ 2 := by gcongr
      _ = 2 - 1 / ((N : ℝ) + 2) -
            (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) - 1 / ((N : ℝ) + 2) ^ 2) := by ring
      _ ≤ 2 - 1 / ((N : ℝ) + 2) := by linarith

/-- **Polynomial approximation of $x^{-1/2}$ (explicit constant)**
(`\label{prop:inverse_square_root_polyapprox}`): for any $\kappa \ge 2$ and $0 < \delta < 1/2$,
there exists a polynomial $q \in \mathbb{R}[X]$ of degree at most
$12 \sqrt{\kappa} \ln(\kappa / \delta)$ such that $|q(x) - x^{-1/2}| \le \delta / \sqrt{\kappa}$
for all $x \in [1, \kappa]$. -/
theorem exists_poly_approx_inv_sqrt_explicit {κ δ : ℝ} (hκ : 2 ≤ κ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    ∃ q : ℝ[X],
      (q.natDegree : ℝ) ≤ 12 * Real.sqrt κ * Real.log (κ / δ) ∧
      ∀ x ∈ Set.Icc (1 : ℝ) κ, |q.eval x - x ^ (-(1 / 2 : ℝ))| ≤ δ / Real.sqrt κ := by
  have hκ_pos : 0 < κ := by linarith
  have h1k_le : 1 / κ ≤ 1 := by rw [div_le_one hκ_pos]; linarith
  have hsqrtκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  obtain ⟨hL, hT_le⟩ := ceil_kappa_log_le hκ hδ0 hδ1
  set T : ℕ := Nat.ceil (κ * Real.log (2 * κ / δ))
  have hT_ge_one : 1 ≤ T := by
    have hkd : 4 < 2 * κ / δ := by rw [lt_div_iff₀ hδ0]; linarith
    have hlog : 0 < Real.log (2 * κ / δ) := Real.log_pos (by linarith)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hdeg_nonneg : 0 ≤ 12 * Real.sqrt κ * Real.log (κ / δ) := by positivity
  have hL_le_kd : Real.log (κ / δ) ≤ κ / δ :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hT_le_kd2 : (T : ℝ) ≤ 3 * κ ^ 2 / δ := by
    calc (T : ℝ) ≤ 3 * κ * Real.log (κ / δ) := hT_le
      _ ≤ 3 * κ * (κ / δ) := mul_le_mul_of_nonneg_left hL_le_kd (by positivity)
      _ = 3 * κ ^ 2 / δ := by ring
  have hchoose_poly : ∀ t ∈ Finset.range (T + 1), ∃ pt : ℝ[X],
      (pt.natDegree : ℝ) ≤ 12 * Real.sqrt κ * Real.log (κ / δ) ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, |pt.eval y - y ^ t| ≤ δ / (4 * ((t : ℝ) + 1) ^ 2) := by
    intro t ht
    have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    cases t with
    | zero =>
      refine ⟨1, ?_, fun y _ ↦ ?_⟩
      · simpa using hdeg_nonneg
      · simp only [Polynomial.eval_one, pow_zero, sub_self, abs_zero, Nat.cast_zero, zero_add]
        positivity
    | succ t =>
      set δt : ℝ := δ / (4 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2)
      have hδt0 : 0 < δt := by positivity
      have hδt1 : δt < 1 := by
        rw [div_lt_one (by positivity)]
        have ht1 : (2 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        nlinarith
      obtain ⟨pt, hdeg, herr⟩ := exists_poly_approx_monomial (s := t + 1) (by omega) hδt0 hδt1
      refine ⟨pt, ?_, herr⟩
      rw [hdeg]
      have ht_le : ((t + 1 : ℕ) : ℝ) ≤ 3 * κ * Real.log (κ / δ) :=
        (show ((t + 1 : ℕ) : ℝ) ≤ T by exact_mod_cast htT).trans hT_le
      have ht_le_kd2 : ((t + 1 : ℕ) : ℝ) ≤ 3 * κ ^ 2 / δ :=
        (show ((t + 1 : ℕ) : ℝ) ≤ T by exact_mod_cast htT).trans hT_le_kd2
      have h2_div : 2 / δt ≤ 288 * (κ / δ) ^ 4 := by
        have ht1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + 1)
        have hstep1 : 2 / δt = 8 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 / δ := by
          simp only [δt]; field_simp [hδ0.ne']; ring
        have hstep2 : 8 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 / δ ≤
            32 * ((t + 1 : ℕ) : ℝ) ^ 2 / δ := by
          refine div_le_div_of_nonneg_right ?_ hδ0.le
          nlinarith
        have hstep3 : ((t + 1 : ℕ) : ℝ) ^ 2 ≤ (3 * κ ^ 2 / δ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht_le_kd2 2
        have hstep4 : 32 * ((t + 1 : ℕ) : ℝ) ^ 2 / δ ≤ 288 * κ ^ 4 / δ ^ 3 := by
          calc 32 * ((t + 1 : ℕ) : ℝ) ^ 2 / δ
              ≤ 32 * (3 * κ ^ 2 / δ) ^ 2 / δ :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep3 (by norm_num)) hδ0.le
            _ = 288 * κ ^ 4 / δ ^ 3 := by field_simp [hδ0.ne']; ring
        have hstep5 : 288 * κ ^ 4 / δ ^ 3 ≤ 288 * (κ / δ) ^ 4 := by
          rw [div_pow, ← mul_div_assoc,
            div_le_div_iff₀ (by positivity : (0 : ℝ) < δ ^ 3) (by positivity : (0 : ℝ) < δ ^ 4)]
          have hδ_le1 : δ ≤ 1 := by linarith
          have hpow : δ ^ 4 ≤ δ ^ 3 := by
            calc δ ^ 4 = δ ^ 3 * δ := by ring
              _ ≤ δ ^ 3 * 1 := mul_le_mul_of_nonneg_left hδ_le1 (by positivity)
              _ = δ ^ 3 := mul_one _
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
        linarith
      exact ceil_sqrt_two_mul_log_le hκ hδ0 hδ1 (by omega) ht_le hδt0 h2_div
  choose pt hpt_deg hpt_err using fun t (ht : t ∈ Finset.range (T + 1)) ↦ hchoose_poly t ht
  set phat : ℝ[X] := ∑ t ∈ Finset.attach (Finset.range (T + 1)),
    Polynomial.C (Ring.choose (-(1 / 2 : ℝ)) t.1) * pt t.1 t.2
  have hphat_deg : (phat.natDegree : ℝ) ≤ 12 * Real.sqrt κ * Real.log (κ / δ) := by
    have hnat : phat.natDegree ≤ Nat.floor (12 * Real.sqrt κ * Real.log (κ / δ)) := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun ⟨t, ht⟩ _ ↦ ?_⟩
      refine Polynomial.natDegree_C_mul_le _ _ |>.trans ?_
      exact (Nat.le_floor_iff hdeg_nonneg).mpr (hpt_deg t ht)
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hdeg_nonneg)
  have hphat_err : ∀ y : ℝ, |y| ≤ 1 - 1 / κ →
      |phat.eval y - (1 + y) ^ (-(1 / 2 : ℝ))| ≤ δ := fun y hy ↦ by
    have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (hy.trans (by linarith [show 0 < 1 / κ by positivity]))
    have htrunc := abs_one_add_rpow_neg_half_sub_partial_sum_le hκ hy T
    have htail_le : κ * (1 - 1 / κ) ^ (T + 1) ≤ δ / 2 := kappa_one_sub_inv_pow_le hκ hδ0
    have hphat_eval : phat.eval y = ∑ t ∈ Finset.range (T + 1),
        Ring.choose (-(1 / 2 : ℝ)) t *
          if ht : t ∈ Finset.range (T + 1) then (pt t ht).eval y else 0 := by
      change (∑ t ∈ Finset.attach (Finset.range (T + 1)),
        Polynomial.C (Ring.choose (-(1 / 2 : ℝ)) t.1) * pt t.1 t.2).eval y = _
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
      rw [← Finset.sum_attach (Finset.range (T + 1))
        (fun t ↦ Ring.choose (-(1 / 2 : ℝ)) t *
          if ht : t ∈ Finset.range (T + 1) then (pt t ht).eval y else 0)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [x.2]
    have hsum_diff : phat.eval y -
          ∑ t ∈ Finset.range (T + 1), Ring.choose (-(1 / 2 : ℝ)) t * y ^ t =
        ∑ t ∈ Finset.range (T + 1), Ring.choose (-(1 / 2 : ℝ)) t *
          ((if ht : t ∈ Finset.range (T + 1) then (pt t ht).eval y else 0) - y ^ t) := by
      rw [hphat_eval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hpoly_err :
        |phat.eval y - ∑ t ∈ Finset.range (T + 1), Ring.choose (-(1 / 2 : ℝ)) t * y ^ t| ≤
          δ / 2 := by
      rw [hsum_diff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ Finset.range (T + 1),
              |Ring.choose (-(1 / 2 : ℝ)) t *
                ((if ht : t ∈ Finset.range (T + 1) then (pt t ht).eval y else 0) - y ^ t)|
          ≤ ∑ t ∈ Finset.range (T + 1), δ / (4 * ((t : ℝ) + 1) ^ 2) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hite : (if ht : t ∈ Finset.range (T + 1) then (pt t ht).eval y else 0) =
                (pt t ht).eval y := dite_eq_left_of_eq_true (eq_true ht)
            rw [abs_mul, hite]
            calc |Ring.choose (-(1 / 2 : ℝ)) t| * |(pt t ht).eval y - y ^ t|
                ≤ 1 * (δ / (4 * ((t : ℝ) + 1) ^ 2)) :=
                  mul_le_mul (abs_ring_choose_neg_half_le_one t) (hpt_err t ht y hy_Icc)
                    (abs_nonneg _) zero_le_one
              _ = δ / (4 * ((t : ℝ) + 1) ^ 2) := one_mul _
        _ = (δ / 4) * ∑ t ∈ Finset.range (T + 1), 1 / ((t : ℝ) + 1) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
            field_simp [ht1]
        _ ≤ (δ / 4) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (sum_inv_succ_sq_le T).trans
              (by linarith [show 0 < 1 / ((T : ℝ) + 1) by positivity])
        _ = δ / 2 := by ring
    calc |phat.eval y - (1 + y) ^ (-(1 / 2 : ℝ))|
        = |(phat.eval y - ∑ t ∈ Finset.range (T + 1), Ring.choose (-(1 / 2 : ℝ)) t * y ^ t) -
            ((1 + y) ^ (-(1 / 2 : ℝ)) -
              ∑ t ∈ Finset.range (T + 1), Ring.choose (-(1 / 2 : ℝ)) t * y ^ t)| := by ring_nf
      _ ≤ |phat.eval y - ∑ t ∈ Finset.range (T + 1), Ring.choose (-(1 / 2 : ℝ)) t * y ^ t| +
            |(1 + y) ^ (-(1 / 2 : ℝ)) -
              ∑ t ∈ Finset.range (T + 1), Ring.choose (-(1 / 2 : ℝ)) t * y ^ t| :=
          abs_sub _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hpoly_err (htrunc.trans htail_le)
      _ = δ := add_halves δ
  set aff : ℝ[X] := Polynomial.C (κ⁻¹) * X - 1
  set q : ℝ[X] := Polynomial.C ((Real.sqrt κ)⁻¹) * phat.comp aff
  refine ⟨q, ?_, fun x hx ↦ ?_⟩
  · have haff_deg : aff.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simpa using (Polynomial.natDegree_C_mul_X_pow_le κ⁻¹ 1)
    have hcomp_deg : (phat.comp aff).natDegree ≤ phat.natDegree := by
      refine Polynomial.natDegree_comp_le.trans ?_
      simpa using Nat.mul_le_mul_left phat.natDegree haff_deg
    have hq_deg : q.natDegree ≤ phat.natDegree :=
      (Polynomial.natDegree_C_mul_le _ _).trans hcomp_deg
    exact (Nat.cast_le.mpr hq_deg).trans hphat_deg
  · have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    set y : ℝ := x / κ - 1
    have hy_abs : |y| ≤ 1 - 1 / κ := by
      rw [abs_le]
      constructor
      · have h1 : 1 / κ ≤ x / κ := div_le_div_of_nonneg_right hx.1 hκ_pos.le
        simp only [y]; linarith
      · have h2 : x / κ ≤ 1 := (div_le_one hκ_pos).mpr hx.2
        simp only [y]; linarith
    have hq_eval : q.eval x = (Real.sqrt κ)⁻¹ * phat.eval y := by
      simp [q, aff, y, Polynomial.eval_comp, div_eq_inv_mul]
    have h1y_eq : 1 + y = x / κ := by simp [y]
    have hrpow_eq : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt κ)⁻¹ * (1 + y) ^ (-(1 / 2 : ℝ)) := by
      rw [h1y_eq, Real.div_rpow hx_pos.le hκ_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_neg hκ_pos.le, div_eq_mul_inv, mul_comm]
      exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos hκ_pos _).ne').symm
    rw [hq_eval, hrpow_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hsqrtκ_pos),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hphat_err y hy_abs) hsqrtκ_pos.le

/-- **Polynomial approximation of $x^{-1/2}$** (`\label{prop:inverse_square_root_polyapprox}`):
for any $\kappa \ge 2$ and $0 < \delta < 1/2$, there exists a polynomial $q_{\kappa, \delta}$ of
degree $O(\sqrt{\kappa} \ln(\kappa / \delta))$ such that $|q_{\kappa, \delta}(x) - x^{-1/2}| \le
\delta / \sqrt{\kappa}$ for all $1 \le x \le \kappa$. -/
theorem exists_poly_approx_inv_sqrt :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ δ : ℝ}, 2 ≤ κ → 0 < δ → δ < 1 / 2 →
        ∃ q : ℝ[X],
          (q.natDegree : ℝ) ≤ C * Real.sqrt κ * Real.log (κ / δ) ∧
          ∀ x ∈ Set.Icc (1 : ℝ) κ, |q.eval x - x ^ (-(1 / 2 : ℝ))| ≤ δ / Real.sqrt κ :=
  ⟨12, by norm_num, fun hκ hδ0 hδ1 ↦ exists_poly_approx_inv_sqrt_explicit hκ hδ0 hδ1⟩

/-- Alternating geometric partial sum identity:
`1 - (-y) ^ (T + 1) = (1 + y) * ∑ t ∈ Finset.range (T + 1), (-1 : ℝ) ^ t * y ^ t`. -/
private lemma one_sub_neg_pow_eq_one_add_mul_sum (y : ℝ) (T : ℕ) :
    1 - (-y) ^ (T + 1) = (1 + y) * ∑ t ∈ Finset.range (T + 1), (-1 : ℝ) ^ t * y ^ t := by
  induction T with
  | zero => norm_num
  | succ T ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    ring

/-- **Polynomial approximation of $x^{-1}$ (explicit constant)** (Theorem in Section 3.2):
for any $\kappa \ge 2$ and $0 < \delta < 1/2$, there exists a polynomial $p \in \mathbb{R}[X]$ of
degree at most $12 \sqrt{\kappa} \ln(\kappa / \delta)$ such that $|p(x) - x^{-1}| \le \delta /
\kappa$ for all $x \in [1, \kappa]$. -/
theorem exists_poly_approx_inv_explicit {κ δ : ℝ} (hκ : 2 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ p : ℝ[X],
      (p.natDegree : ℝ) ≤ 12 * Real.sqrt κ * Real.log (κ / δ) ∧
      ∀ x ∈ Set.Icc (1 : ℝ) κ, |p.eval x - x⁻¹| ≤ δ / κ := by
  have hκ_pos : 0 < κ := by linarith
  have h1k_le : 1 / κ ≤ 1 := by rw [div_le_one hκ_pos]; linarith
  obtain ⟨hL, hT_le⟩ := ceil_kappa_log_le hκ hδ0 hδ1
  set T : ℕ := Nat.ceil (κ * Real.log (2 * κ / δ))
  have hT_ge_one : 1 ≤ T := by
    have hkd : 4 < 2 * κ / δ := by rw [lt_div_iff₀ hδ0]; linarith
    have hlog : 0 < Real.log (2 * κ / δ) := Real.log_pos (by linarith)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hdeg_nonneg : 0 ≤ 12 * Real.sqrt κ * Real.log (κ / δ) := by positivity
  have hL_le_kd : Real.log (κ / δ) ≤ κ / δ :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hT_le_kd2 : (T : ℝ) ≤ 3 * κ ^ 2 / δ := by
    calc (T : ℝ) ≤ 3 * κ * Real.log (κ / δ) := hT_le
      _ ≤ 3 * κ * (κ / δ) := mul_le_mul_of_nonneg_left hL_le_kd (by positivity)
      _ = 3 * κ ^ 2 / δ := by ring
  set δt : ℝ := δ / (2 * (T : ℝ))
  have hδt0 : 0 < δt := by positivity
  have hδt1 : δt < 1 := by
    rw [div_lt_one (by positivity)]
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT_ge_one
    linarith
  have hchoose_poly : ∀ t ∈ Finset.range (T + 1), ∃ pt : ℝ[X],
      (pt.natDegree : ℝ) ≤ 12 * Real.sqrt κ * Real.log (κ / δ) ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, |pt.eval y - y ^ t| ≤ if t = 0 then 0 else δt := by
    intro t ht
    have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    cases t with
    | zero =>
      refine ⟨1, ?_, fun y _ ↦ by simp⟩
      simpa using hdeg_nonneg
    | succ t =>
      obtain ⟨pt, hdeg, herr⟩ := exists_poly_approx_monomial (s := t + 1) (by omega) hδt0 hδt1
      refine ⟨pt, ?_, fun y hy ↦ ?_⟩
      · rw [hdeg]
        have ht_le : ((t + 1 : ℕ) : ℝ) ≤ 3 * κ * Real.log (κ / δ) :=
          (show ((t + 1 : ℕ) : ℝ) ≤ T by exact_mod_cast htT).trans hT_le
        have h2_div : 2 / δt ≤ 288 * (κ / δ) ^ 4 := by
          have hstep1 : 2 / δt = 4 * (T : ℝ) / δ := by
            simp only [δt]; field_simp [hδ0.ne']; ring
          have hstep2 : 4 * (T : ℝ) / δ ≤ 12 * (κ / δ) ^ 2 := by
            calc 4 * (T : ℝ) / δ
                ≤ 4 * (3 * κ ^ 2 / δ) / δ :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT_le_kd2 (by norm_num))
                    hδ0.le
              _ = 12 * (κ / δ) ^ 2 := by field_simp [hδ0.ne']; ring
          have hkd1 : 1 ≤ κ / δ := by rw [le_div_iff₀ hδ0]; linarith
          have hpow : (κ / δ) ^ 2 ≤ (κ / δ) ^ 4 := by
            calc (κ / δ) ^ 2 = (κ / δ) ^ 2 * 1 := (mul_one _).symm
              _ ≤ (κ / δ) ^ 2 * (κ / δ) ^ 2 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ hkd1) (by positivity)
              _ = (κ / δ) ^ 4 := by ring
          nlinarith
        exact ceil_sqrt_two_mul_log_le hκ hδ0 hδ1 (by omega) ht_le hδt0 h2_div
      · simpa using herr y hy
  choose pt hpt_deg hpt_err using fun t (ht : t ∈ Finset.range (T + 1)) ↦ hchoose_poly t ht
  set P : ℝ[X] := ∑ t ∈ Finset.attach (Finset.range (T + 1)),
    Polynomial.C ((-1 : ℝ) ^ t.1) * pt t.1 t.2
  have hP_deg : (P.natDegree : ℝ) ≤ 12 * Real.sqrt κ * Real.log (κ / δ) := by
    have hnat : P.natDegree ≤ Nat.floor (12 * Real.sqrt κ * Real.log (κ / δ)) := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun ⟨t, ht⟩ _ ↦ ?_⟩
      refine Polynomial.natDegree_C_mul_le _ _ |>.trans ?_
      exact (Nat.le_floor_iff hdeg_nonneg).mpr (hpt_deg t ht)
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hdeg_nonneg)
  have hP_err : ∀ y : ℝ, |y| ≤ 1 - 1 / κ → |P.eval y - (1 + y)⁻¹| ≤ δ := fun y hy ↦ by
    have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (hy.trans (by linarith [show 0 < 1 / κ by positivity]))
    have h1y_ge : 1 / κ ≤ 1 + y := by linarith [(abs_le.mp hy).1]
    have h1y_pos : 0 < 1 + y := lt_of_lt_of_le (by positivity) h1y_ge
    have hgeom : (1 + y)⁻¹ - ∑ t ∈ Finset.range (T + 1), (-1 : ℝ) ^ t * y ^ t =
        (-y) ^ (T + 1) / (1 + y) := by
      rw [eq_div_iff h1y_pos.ne', sub_mul, inv_mul_cancel₀ h1y_pos.ne',
        mul_comm _ (1 + y), ← one_sub_neg_pow_eq_one_add_mul_sum]
      ring
    have htrunc : |(1 + y)⁻¹ - ∑ t ∈ Finset.range (T + 1), (-1 : ℝ) ^ t * y ^ t| ≤ δ / 2 := by
      rw [hgeom, abs_div, abs_of_pos h1y_pos, abs_pow, abs_neg]
      calc |y| ^ (T + 1) / (1 + y)
          ≤ (1 - 1 / κ) ^ (T + 1) / (1 / κ) :=
            div_le_div₀ (pow_nonneg (by linarith) _)
              (pow_le_pow_left₀ (abs_nonneg y) hy (T + 1)) (by positivity) h1y_ge
        _ = κ * (1 - 1 / κ) ^ (T + 1) := by field_simp [hκ_pos.ne']
        _ ≤ δ / 2 := kappa_one_sub_inv_pow_le hκ hδ0
    have hP_eval : P.eval y = ∑ t ∈ Finset.range (T + 1),
        (-1 : ℝ) ^ t * if ht : t ∈ Finset.range (T + 1) then (pt t ht).eval y else 0 := by
      change (∑ t ∈ Finset.attach (Finset.range (T + 1)),
        Polynomial.C ((-1 : ℝ) ^ t.1) * pt t.1 t.2).eval y = _
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
      rw [← Finset.sum_attach (Finset.range (T + 1))
        (fun t ↦ (-1 : ℝ) ^ t *
          if ht : t ∈ Finset.range (T + 1) then (pt t ht).eval y else 0)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [x.2]
    have hsum_diff : P.eval y - ∑ t ∈ Finset.range (T + 1), (-1 : ℝ) ^ t * y ^ t =
        ∑ t ∈ Finset.range (T + 1), (-1 : ℝ) ^ t *
          ((if ht : t ∈ Finset.range (T + 1) then (pt t ht).eval y else 0) - y ^ t) := by
      rw [hP_eval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hpoly_err :
        |P.eval y - ∑ t ∈ Finset.range (T + 1), (-1 : ℝ) ^ t * y ^ t| ≤ δ / 2 := by
      rw [hsum_diff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ Finset.range (T + 1),
              |(-1 : ℝ) ^ t *
                ((if ht : t ∈ Finset.range (T + 1) then (pt t ht).eval y else 0) - y ^ t)|
          ≤ ∑ t ∈ Finset.range (T + 1), if t = 0 then (0 : ℝ) else δt := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hite : (if ht : t ∈ Finset.range (T + 1) then (pt t ht).eval y else 0) =
                (pt t ht).eval y := dite_eq_left_of_eq_true (eq_true ht)
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hite]
            exact hpt_err t ht y hy_Icc
        _ = (T : ℝ) * δt := by
            rw [Finset.sum_range_succ']
            simp [nsmul_eq_mul]
        _ = δ / 2 := by
            simp only [δt]
            field_simp [show (T : ℝ) ≠ 0 by exact_mod_cast (by omega : T ≠ 0)]
    calc |P.eval y - (1 + y)⁻¹|
        = |(P.eval y - ∑ t ∈ Finset.range (T + 1), (-1 : ℝ) ^ t * y ^ t) -
            ((1 + y)⁻¹ - ∑ t ∈ Finset.range (T + 1), (-1 : ℝ) ^ t * y ^ t)| := by ring_nf
      _ ≤ |P.eval y - ∑ t ∈ Finset.range (T + 1), (-1 : ℝ) ^ t * y ^ t| +
            |(1 + y)⁻¹ - ∑ t ∈ Finset.range (T + 1), (-1 : ℝ) ^ t * y ^ t| := abs_sub _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hpoly_err htrunc
      _ = δ := add_halves δ
  set aff : ℝ[X] := Polynomial.C (κ⁻¹) * X - 1
  set r : ℝ[X] := Polynomial.C (κ⁻¹) * P.comp aff
  refine ⟨r, ?_, fun x hx ↦ ?_⟩
  · have haff_deg : aff.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simpa using (Polynomial.natDegree_C_mul_X_pow_le κ⁻¹ 1)
    have hcomp_deg : (P.comp aff).natDegree ≤ P.natDegree := by
      refine Polynomial.natDegree_comp_le.trans ?_
      simpa using Nat.mul_le_mul_left P.natDegree haff_deg
    have hr_deg : r.natDegree ≤ P.natDegree :=
      (Polynomial.natDegree_C_mul_le _ _).trans hcomp_deg
    exact (Nat.cast_le.mpr hr_deg).trans hP_deg
  · have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    set y : ℝ := x / κ - 1
    have hy_abs : |y| ≤ 1 - 1 / κ := by
      rw [abs_le]
      constructor
      · have h1 : 1 / κ ≤ x / κ := div_le_div_of_nonneg_right hx.1 hκ_pos.le
        simp only [y]; linarith
      · have h2 : x / κ ≤ 1 := (div_le_one hκ_pos).mpr hx.2
        simp only [y]; linarith
    have hr_eval : r.eval x = κ⁻¹ * P.eval y := by
      simp [r, aff, y, Polynomial.eval_comp, div_eq_inv_mul]
    have hinv_eq : x⁻¹ = κ⁻¹ * (1 + y)⁻¹ := by
      have h1y : 1 + y = x / κ := by simp [y]
      rw [h1y]
      field_simp [hκ_pos.ne', hx_pos.ne']
    rw [hr_eval, hinv_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hκ_pos), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hP_err y hy_abs) hκ_pos.le

/-- **Polynomial approximation of $x^{-1}$** (Theorem in Section 3.2):
for any $\kappa \ge 2$ and $0 < \delta < 1/2$, there exists a polynomial $p_{\kappa, \delta}$ of
degree $O(\sqrt{\kappa} \ln(\kappa / \delta))$ such that $|p_{\kappa, \delta}(x) - x^{-1}| \le
\delta / \kappa$ for all $1 \le x \le \kappa$. -/
theorem exists_poly_approx_inv :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ δ : ℝ}, 2 ≤ κ → 0 < δ → δ < 1 / 2 →
        ∃ p : ℝ[X],
          (p.natDegree : ℝ) ≤ C * Real.sqrt κ * Real.log (κ / δ) ∧
          ∀ x ∈ Set.Icc (1 : ℝ) κ, |p.eval x - x⁻¹| ≤ δ / κ :=
  ⟨12, by norm_num, fun hκ hδ0 hδ1 ↦ exists_poly_approx_inv_explicit hκ hδ0 hδ1⟩

end InverseApprox

end Papers.arxiv_2506_22701
