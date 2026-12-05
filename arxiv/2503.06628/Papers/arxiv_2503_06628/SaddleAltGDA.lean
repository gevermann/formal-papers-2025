module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Vasin, Valery Krivchenko, Dmitry
   Kovalev, Fedyor Stonyakin, Nazarii Tupitsa, Pavel Dvurechensky, Mohammad Alkousa, Nikita
   Kornilov, Alexander Gasnikov, "On Solving Minimization and Min-Max Problems by First-Order
   Methods with Relative Error in Gradients", arXiv:2503.06628,
   https://arxiv.org/abs/2503.06628. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06628.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Convergence and Lower Bounds for Inexact Alt-GDA on Saddle Point Problems

This module formalizes the theoretical results for Inexact Alternating Gradient Descent-Ascent
(Alt-GDA, Algorithm 3) from Section 3 and Appendix B.3 of Vasin et al.,
*On Solving Minimization and Min-Max Problems by First-Order Methods with Relative Error in
Gradients* (`arXiv:2503.06628`), proved under standard Lean axioms.

## Main results

* `altGda_contraction_strongly_monotone_lip`: one-step contraction inequality for Inexact Alt-GDA
  on `μ`-strongly monotone, `L`-Lipschitz saddle point problems (Lemma B.3).
* `altGda_contraction_explicit_step` and `altGda_upper_bound_strongly_monotone_lip`: explicit
  step-size geometric contraction and iteration complexity bound for `α < μ / (√2 L)` (Theorem 5).
* `altGda_lower_bound_alpha` and `altGda_lower_bound_alpha_no_linear_convergence`: lower bound
  showing Inexact Alt-GDA fails to converge linearly for any constant step size when `α ≥ μ / L`
  (Theorem 6).
* `altGda_nonvacuity_witness`: concrete quadratic saddle point instance witnessing joint
  satisfiability of the hypotheses of Lemma B.3 and Theorem 5.
-/

public section

namespace Papers.arxiv_2503_06628

open scoped RealInnerProductSpace
open Set

/-! ### Private algebraic and inner-product helpers -/

private theorem withLp_prod_inner_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (u v : WithLp 2 (E₁ × E₂)) : ⟪u, v⟫ = ⟪u.fst, v.fst⟫ + ⟪u.snd, v.snd⟫ := by
  rw [WithLp.prod_inner_apply]; rfl

private theorem withLp_prod_sub_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (u v : WithLp 2 (E₁ × E₂)) : (u - v).fst = u.fst - v.fst := rfl

private theorem withLp_prod_sub_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (u v : WithLp 2 (E₁ × E₂)) : (u - v).snd = u.snd - v.snd := rfl

private theorem withLp_toLp_fst {E₁ E₂ : Type*} (a : E₁) (b : E₂) :
    (WithLp.toLp 2 (a, b)).fst = a := rfl

private theorem withLp_toLp_snd {E₁ E₂ : Type*} (a : E₁) (b : E₂) :
    (WithLp.toLp 2 (a, b)).snd = b := rfl

private theorem norm_sub_sq_expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (η : ℝ) : ‖u - η • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * η * ⟪v, u⟫ + η ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]; ring

private theorem norm_add_sq_expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (η : ℝ) : ‖u + η • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * η * ⟪v, u⟫ + η ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]; ring

private theorem hasFDerivAt_real_innerSL {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasFDerivAt f (innerSL ℝ d) x := by
  convert h.hasFDerivAt using 1; ext; simp [innerSL_apply_apply]

private theorem geom_induction (a : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ k : ℕ, a (k + 1) ≤ q * a k) (N : ℕ) : a N ≤ q ^ N * a 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    calc a (k + 1) ≤ q * a k := hstep k
      _ ≤ q * (q ^ k * a 0) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (k + 1) * a 0 := by ring

private theorem sqrt_two_ge_141 : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg 2); rw [Real.sq_sqrt (by norm_num)]; norm_num

private theorem quad_nonpos_of_disc {A B C X : ℝ}
    (hA : A < 0) (hD : 0 ≤ 4 * A * C - B ^ 2) : A * X ^ 2 + B * X + C ≤ 0 := by
  have h : 0 ≤ (2 * A * X + B) ^ 2 + (4 * A * C - B ^ 2) := by positivity
  nlinarith only [hA, h]

private theorem mono_in_t_le {c0 c1 c2 t t_lo : ℝ}
    (ht_lo : 0 ≤ t_lo) (ht : t_lo ≤ t) (hc1 : c1 ≤ 0) (hc2 : c2 ≤ 0) :
    c0 + c1 * t + c2 * t ^ 2 ≤ c0 + c1 * t_lo + c2 * t_lo ^ 2 := by
  have h1 := mul_le_mul_of_nonpos_left ht hc1
  have h2 := mul_le_mul_of_nonpos_left (by nlinarith only [ht_lo, ht] : t_lo ^ 2 ≤ t ^ 2) hc2
  linarith

private theorem const_term_le {a P k : ℝ} (ha0 : 0 ≤ a) (hk : 0 < k) (hP2 : P ^ 2 ≤ 1) :
    a * (1 + a * P ^ 2) / (k * (1 + a)) ≤ a / k := by
  have h1a : 0 < 1 + a := by linarith
  have hnum := mul_le_mul_of_nonneg_left (by nlinarith only [ha0, hP2] : 1 + a * P ^ 2 ≤ 1 + a) ha0
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
    (by field_simp [ne_of_gt h1a, ne_of_gt hk])

private theorem const_term_add_eq {a P Q k : ℝ} (h1a : 0 < 1 + a) (hk : 0 < k)
    (hPQ : P ^ 2 + Q ^ 2 = 1) :
    a * (1 + a * P ^ 2) / (k * (1 + a)) + a ^ 2 * Q ^ 2 / (k * (1 + a)) = a / k := by
  field_simp [ne_of_gt h1a, ne_of_gt hk]
  rw [show a * (1 + a * P ^ 2 + a * Q ^ 2) = a * (1 + a * (P ^ 2 + Q ^ 2)) by ring, hPQ]; ring

private theorem s_comp_neg {a k s t Q : ℝ} (h1a : 0 < 1 + a) (hk : 0 < k) :
    -((1 + a) / k * s ^ 2) * t ^ 2 + 2 * (a / k) * t * s * Q ≤
      a ^ 2 * Q ^ 2 / (k * (1 + a)) := by
  have hnn : 0 ≤ (1 + a) / k * (t * s - a * Q / (1 + a)) ^ 2 := by positivity
  linarith [show a ^ 2 * Q ^ 2 / (k * (1 + a)) -
      (-((1 + a) / k * s ^ 2) * t ^ 2 + 2 * (a / k) * t * s * Q) =
    (1 + a) / k * (t * s - a * Q / (1 + a)) ^ 2 by field_simp [ne_of_gt hk, ne_of_gt h1a]; ring]

private theorem tilde_eq_zero_of_saddleOp_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {α : ℝ} {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
    (hrel : HasPartialRelativeError α gx gy gxTilde gyTilde)
    {u : WithLp 2 (E₁ × E₂)} (h0 : saddleOp gx gy u = 0) :
    gxTilde u.fst u.snd = 0 ∧ gyTilde u.fst u.snd = 0 := by
  have hgx : gx u.fst u.snd = 0 := by simpa [saddleOp_fst] using congrArg WithLp.fst h0
  have hgy : gy u.fst u.snd = 0 := by simpa [saddleOp_snd] using congrArg WithLp.snd h0
  have hbd := hrel.rel_bound_sq u.fst u.snd
  rw [hgx, hgy] at hbd; simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, mul_zero] at hbd
  have h1 : ‖gxTilde u.fst u.snd‖ ^ 2 = 0 := by
    nlinarith only [hbd, sq_nonneg ‖gxTilde u.fst u.snd‖, sq_nonneg ‖gyTilde u.fst u.snd‖]
  have h2 : ‖gyTilde u.fst u.snd‖ ^ 2 = 0 := by
    nlinarith only [hbd, sq_nonneg ‖gxTilde u.fst u.snd‖, sq_nonneg ‖gyTilde u.fst u.snd‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩

/-! ### Elementary polynomial bounds for Lemma B.3 -/

/-- Part A algebraic bound for `0 < t ≤ 3 / 10`. -/
private theorem altGda_partA_alg {a t P Q c s r : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (ht0 : 0 < t) (ht1 : t ≤ 3 / 10)
    (hQ0 : 0 ≤ Q) (hPQ : P ^ 2 + Q ^ 2 = 1)
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 ≤ 1)
    (hr0 : 0 ≤ r) (hr : r ≤ c + a) :
    2 * a * t * (P + Q) + 2 * (1 + a) * t ^ 2 * r * Q + t ^ 2 * r ^ 2 +
      t ^ 2 * (1 + a) * ((s + t * r) ^ 2 + a * (1 + t * r) ^ 2) ≤
      2 * Real.sqrt 2 * a * t + 4 * (1 + a) ^ 2 * t ^ 2 + (1 + a) ^ 4 * t ^ 4 := by
  have hsq2 : (141 / 100 : ℝ) ≤ Real.sqrt 2 := sqrt_two_ge_141
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc1 : c ≤ 1 := by nlinarith only [hc0, hs0, hcs]
  set r0 : ℝ := c + a
  have hr0_nn : 0 ≤ r0 := by linarith
  have hr0_le : r0 ≤ 1 + a := by linarith
  have hmono_r : 2 * (1 + a) * t ^ 2 * r * Q + t ^ 2 * r ^ 2 +
        t ^ 2 * (1 + a) * ((s + t * r) ^ 2 + a * (1 + t * r) ^ 2) ≤
      2 * (1 + a) * t ^ 2 * r0 * Q + t ^ 2 * r0 ^ 2 +
        t ^ 2 * (1 + a) * ((s + t * r0) ^ 2 + a * (1 + t * r0) ^ 2) := by
    have h2 := pow_le_pow_left₀ (by positivity)
      (by nlinarith only [ht0, hr] : s + t * r ≤ s + t * r0) 2
    have h3 := pow_le_pow_left₀ (by positivity)
      (by nlinarith only [ht0, hr] : 1 + t * r ≤ 1 + t * r0) 2
    have h4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * (1 + a) * t ^ 2)) hQ0
    have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr 2) (sq_nonneg t)
    have h6 := mul_le_mul_of_nonneg_left (by nlinarith only [ha0, h2, h3] :
      (s + t * r) ^ 2 + a * (1 + t * r) ^ 2 ≤ (s + t * r0) ^ 2 + a * (1 + t * r0) ^ 2)
      (by positivity : 0 ≤ t ^ 2 * (1 + a))
    linarith
  have hcore : ∀ c1 : ℝ,
      2 * a * t * (P + Q) + 2 * (1 + a) * t ^ 2 * r0 * Q ≤
        2 * Real.sqrt 2 * a * t + 2 * c1 * (1 + a) * t ^ 2 * r0 →
      2 * c1 * (1 + a) * r0 + r0 ^ 2 + (5 / 2) * (1 + a) * (1 - c ^ 2) +
        a * (1 + a) - 4 * (1 + a) ^ 2 + (3 / 5) * (1 + a) * a * r0 +
        (3 / 50) * (1 + a) * r0 ^ 2 ≤ 0 →
      2 * a * t * (P + Q) + 2 * (1 + a) * t ^ 2 * r0 * Q + t ^ 2 * r0 ^ 2 +
        t ^ 2 * (1 + a) * ((s + t * r0) ^ 2 + a * (1 + t * r0) ^ 2) ≤
        2 * Real.sqrt 2 * a * t + 4 * (1 + a) ^ 2 * t ^ 2 + (1 + a) ^ 4 * t ^ 4 := by
    intro c1 hlin hpoly
    have hstep_div : 2 * c1 * (1 + a) * r0 + r0 ^ 2 +
        (1 + a) * ((s + t * r0) ^ 2 + a * (1 + t * r0) ^ 2) -
        4 * (1 + a) ^ 2 - (1 + a) ^ 4 * t ^ 2 ≤ 0 := by
      rw [show 2 * c1 * (1 + a) * r0 + r0 ^ 2 +
          (1 + a) * ((s + t * r0) ^ 2 + a * (1 + t * r0) ^ 2) -
          4 * (1 + a) ^ 2 - (1 + a) ^ 4 * t ^ 2 =
        2 * c1 * (1 + a) * r0 + r0 ^ 2 + (1 + a) * s ^ 2 + a * (1 + a) - 4 * (1 + a) ^ 2 +
          2 * (1 + a) * r0 * (s + a) * t + ((1 + a) ^ 2 * r0 ^ 2 - (1 + a) ^ 4) * t ^ 2 by ring]
      have h1 := mul_nonpos_of_nonpos_of_nonneg
        (by have hsq : r0 ^ 2 ≤ (1 + a) ^ 2 := by nlinarith only [hr0_nn, hr0_le]
            nlinarith only [hsq, sq_nonneg (1 + a)] : (1 + a) ^ 2 * r0 ^ 2 - (1 + a) ^ 4 ≤ 0)
        (sq_nonneg t)
      have hct : 2 * (1 + a) * r0 * (s + a) * t ≤ (3 / 5) * (1 + a) * r0 * (s + a) := by
        have hnn : 0 ≤ (1 + a) * r0 * (s + a) := by positivity
        nlinarith only [ht1, hnn]
      have h2 := mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg ((3 / 2 : ℝ) * s - (3 / 10) * r0)] :
          (3 / 5) * r0 * s ≤ (3 / 2) * s ^ 2 + (3 / 50) * r0 ^ 2) (by linarith : 0 ≤ 1 + a)
      have h3 := mul_le_mul_of_nonneg_left (by linarith [hcs] : s ^ 2 ≤ 1 - c ^ 2)
        (by positivity : 0 ≤ (5 / 2 : ℝ) * (1 + a))
      linarith
    have hmul := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hstep_div
    linarith
  by_cases ha_split : a ≤ 7 / 10
  · refine le_trans (by linarith) (hcore 1 ?_ ?_)
    · have hPQ_le : P + Q ≤ Real.sqrt 2 :=
        le_of_sq_le_sq (by rw [hsq2_sq]; nlinarith only [hPQ, sq_nonneg (P - Q)])
          (Real.sqrt_nonneg 2)
      have h1 := mul_le_mul_of_nonneg_right hPQ_le (by positivity : 0 ≤ 2 * a * t)
      have h2 := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg P, hQ0, hPQ] : Q ≤ 1)
        (by positivity : 0 ≤ 2 * (1 + a) * t ^ 2 * r0)
      linarith
    · set A : ℝ := 1 - (61 / 25 : ℝ) * (1 + a)
      set B : ℝ := 2 * (1 + a) + 2 * a + (18 / 25 : ℝ) * (1 + a) * a
      set C : ℝ := 2 * (1 + a) * a + a ^ 2 + (5 / 2 : ℝ) * (1 + a) + a * (1 + a) -
        4 * (1 + a) ^ 2 + (33 / 50 : ℝ) * (1 + a) * a ^ 2
      rw [show 2 * 1 * (1 + a) * r0 + r0 ^ 2 + (5 / 2) * (1 + a) * (1 - c ^ 2) +
          a * (1 + a) - 4 * (1 + a) ^ 2 + (3 / 5) * (1 + a) * a * r0 +
          (3 / 50) * (1 + a) * r0 ^ 2 = A * c ^ 2 + B * c + C by simp only [A, B, C, r0]; ring]
      refine quad_nonpos_of_disc (by dsimp [A]; linarith) ?_
      have hv : 0 ≤ 7 / 10 - a := by linarith
      rw [show 4 * A * C - B ^ 2 =
          (46400 / 2401 : ℝ) * (7 / 10 - a) ^ 4 + (256720 / 2401) * a * (7 / 10 - a) ^ 3 +
          (469416 / 2401) * a ^ 2 * (7 / 10 - a) ^ 2 + (1479124 / 12005) * a ^ 3 * (7 / 10 - a) +
          (500446 / 60025) * a ^ 4 by simp only [A, B, C]; ring]; positivity
  · push Not at ha_split
    refine le_trans (by linarith) (hcore (17 / 20) ?_ ?_)
    · set x : ℝ := (1 + a) * t * r0
      have hx0 : 0 ≤ x := by positivity
      have hx_le : x ≤ (3 / 10 : ℝ) * (1 + a) ^ 2 := by
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left ht1 (by linarith : 0 ≤ 1 + a))
          hr0_le hr0_nn (by positivity)
        linarith [show (1 + a) * (3 / 10) * (1 + a) = (3 / 10 : ℝ) * (1 + a) ^ 2 by ring]
      have hcs : a * P + (a + x) * Q ≤ Real.sqrt 2 * a + (17 / 20) * x := by
        have hsq1 : (a * P + (a + x) * Q) ^ 2 ≤ a ^ 2 + (a + x) ^ 2 := by
          nlinarith only [hPQ, sq_nonneg (a * Q - (a + x) * P)]
        have hsq2_ineq : a ^ 2 + (a + x) ^ 2 ≤ (Real.sqrt 2 * a + (17 / 20) * x) ^ 2 := by
          have hdiff : (Real.sqrt 2 * a + (17 / 20) * x) ^ 2 - (a ^ 2 + (a + x) ^ 2) =
              ((17 / 10 : ℝ) * Real.sqrt 2 - 2) * a * x - (111 / 400 : ℝ) * x ^ 2 := by
            have := congrArg (· * a ^ 2) hsq2_sq
            linarith [show (Real.sqrt 2 * a + (17 / 20) * x) ^ 2 - (a ^ 2 + (a + x) ^ 2) =
              Real.sqrt 2 ^ 2 * a ^ 2 - 2 * a ^ 2 + ((17 / 10 : ℝ) * Real.sqrt 2 - 2) * a * x -
                (111 / 400 : ℝ) * x ^ 2 by ring]
          have hax : (111 / 400 : ℝ) * x ≤ (397 / 1000 : ℝ) * a := by
            have hu : 0 ≤ a - 7 / 10 := by linarith
            have hv : 0 ≤ 1 - a := by linarith
            have hnn : 0 ≤ (14923 / 36000 : ℝ) * (1 - a) ^ 2 +
                (272 / 225) * (a - 7 / 10) * (1 - a) + (32 / 45) * (a - 7 / 10) ^ 2 := by positivity
            linarith [show (397 / 1000 : ℝ) * a - (111 / 400 : ℝ) * ((3 / 10 : ℝ) * (1 + a) ^ 2) =
              (14923 / 36000 : ℝ) * (1 - a) ^ 2 + (272 / 225) * (a - 7 / 10) * (1 - a) +
                (32 / 45) * (a - 7 / 10) ^ 2 by ring]
          have hm1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith : (397 / 1000 : ℝ) ≤
              (17 / 10 : ℝ) * Real.sqrt 2 - 2) ha0) hx0
          have hm2 := mul_le_mul_of_nonneg_right hax hx0
          linarith [show (111 / 400 : ℝ) * x * x = (111 / 400 : ℝ) * x ^ 2 by ring]
        exact le_of_sq_le_sq (le_trans hsq1 hsq2_ineq) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * t)
      linarith [show 2 * a * t * (P + Q) + 2 * (1 + a) * t ^ 2 * r0 * Q =
          2 * t * (a * P + (a + x) * Q) by simp only [x]; ring,
        show 2 * Real.sqrt 2 * a * t + 2 * (17 / 20) * (1 + a) * t ^ 2 * r0 =
          2 * t * (Real.sqrt 2 * a + (17 / 20) * x) by simp only [x]; ring]
    · set A : ℝ := 1 - (61 / 25 : ℝ) * (1 + a)
      set B : ℝ := (17 / 10 : ℝ) * (1 + a) + 2 * a + (18 / 25 : ℝ) * (1 + a) * a
      set C : ℝ := (17 / 10 : ℝ) * (1 + a) * a + a ^ 2 + (5 / 2 : ℝ) * (1 + a) + a * (1 + a) -
        4 * (1 + a) ^ 2 + (33 / 50 : ℝ) * (1 + a) * a ^ 2
      rw [show 2 * (17 / 20) * (1 + a) * r0 + r0 ^ 2 + (5 / 2) * (1 + a) * (1 - c ^ 2) +
          a * (1 + a) - 4 * (1 + a) ^ 2 + (3 / 5) * (1 + a) * a * r0 +
          (3 / 50) * (1 + a) * r0 ^ 2 = A * c ^ 2 + B * c + C by simp only [A, B, C, r0]; ring]
      refine quad_nonpos_of_disc (by dsimp [A]; linarith) ?_
      have hu : 0 ≤ a - 7 / 10 := by linarith
      have hv : 0 ≤ 1 - a := by linarith
      rw [show 4 * A * C - B ^ 2 =
          (3001741 / 2025 : ℝ) * (1 - a) ^ 4 + (2261282 / 405) * (a - 7 / 10) * (1 - a) ^ 3 +
          (198341 / 27) * (a - 7 / 10) ^ 2 * (1 - a) ^ 2 +
          (304600 / 81) * (a - 7 / 10) ^ 3 * (1 - a) +
          (41200 / 81) * (a - 7 / 10) ^ 4 by simp only [A, B, C]; ring]; positivity

private noncomputable abbrev partBBase (a t P Q s k : ℝ) : ℝ :=
  a * (1 + a * P ^ 2) / (k * (1 + a)) + 2 * a * (P - 141 / 100) * t +
    (-3 * (1 + a) ^ 2 + k * (1 + a) ^ 2 * Q ^ 2 + a * (1 + a) * (1 + a * P ^ 2) +
      (1 + a) ^ 2 / k - (1 + a) / k * s ^ 2) * t ^ 2 +
    (k - (1 + a)) * (1 + a) ^ 2 * s ^ 2 * t ^ 4

/-- Sub-case B1 (`t ≥ 7 / 10`, `k = (1 + a) / 2`) algebraic bound. -/
private theorem altGda_partB1_alg {a t P Q s q : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (ht : 7 / 10 ≤ t) (hPQ : P ^ 2 + Q ^ 2 = 1) :
    let k := (1 + a) / 2
    partBBase a t P Q s k + (if 0 ≤ q then 2 * (k - a) * (1 + a) ^ 2 * t ^ 3 * s * Q
      else 2 * (a / k) * t * s * Q) ≤ 0 := by
  intro k; dsimp only [partBBase]
  have h1a : 0 < 1 + a := by linarith
  have hk_pos : 0 < k := by dsimp [k]; linarith
  have hP2_le : P ^ 2 ≤ 1 := by nlinarith only [hPQ, sq_nonneg Q]
  have hP1 : P ≤ 1 := by nlinarith only [hP2_le]
  have hQ2 : Q ^ 2 = 1 - P ^ 2 := by linarith
  have hmain : 2 * a / (1 + a) + 2 * a * (P - 141 / 100) * t -
      (1 + a) * (P ^ 2 + a * (2 - a)) * t ^ 2 ≤ 0 := by
    have hmon := mono_in_t_le (c0 := 2 * a / (1 + a)) (c1 := 2 * a * (P - 141 / 100))
      (c2 := -((1 + a) * (P ^ 2 + a * (2 - a)))) (by norm_num) ht (by nlinarith only [ha0, hP1])
      (by have : 0 ≤ P ^ 2 + a * (2 - a) := by nlinarith only [ha0, ha1, sq_nonneg P]
          nlinarith only [h1a, this])
    have hbase : (1 + a) * (2 * a / (1 + a) + 2 * a * (P - 141 / 100) * (7 / 10) -
        (1 + a) * (P ^ 2 + a * (2 - a)) * (7 / 10) ^ 2) ≤ 0 := by
      rw [show (1 + a) * (2 * a / (1 + a) + 2 * a * (P - 141 / 100) * (7 / 10) -
          (1 + a) * (P ^ 2 + a * (2 - a)) * (7 / 10) ^ 2) =
          (-(49 / 100 : ℝ) * (1 + a) ^ 2) * P ^ 2 + ((7 / 5 : ℝ) * a * (1 + a)) * P +
          (2 * a - (987 / 500 : ℝ) * a * (1 + a) -
            (49 / 100 : ℝ) * (1 + a) ^ 2 * a * (2 - a)) by field_simp [ne_of_gt h1a]; ring]
      refine quad_nonpos_of_disc (by nlinarith only [h1a]) ?_
      have hv : 0 ≤ 1 - a := by linarith
      rw [show 4 * (-(49 / 100 : ℝ) * (1 + a) ^ 2) *
            (2 * a - (987 / 500 : ℝ) * a * (1 + a) -
              (49 / 100 : ℝ) * (1 + a) ^ 2 * a * (2 - a)) - ((7 / 5 : ℝ) * a * (1 + a)) ^ 2 =
          (49 / 25 : ℝ) * a * (1 + a) ^ 2 * ((477 / 500 : ℝ) * (1 - a) ^ 3 +
            (2653 / 500) * a * (1 - a) ^ 2 + (31 / 4) * a ^ 2 * (1 - a) + (727 / 250) * a ^ 3) by
        ring]; positivity
    nlinarith only [h1a, hmon, hbase]
  have hc2_id : -3 * (1 + a) ^ 2 + k * (1 + a) ^ 2 * Q ^ 2 + a * (1 + a) * (1 + a * P ^ 2) +
      (1 + a) ^ 2 / k = -(1 + a) * (P ^ 2 + a * (2 - a)) - (1 + a) * (1 - a) ^ 2 / 2 * Q ^ 2 := by
    dsimp [k]; field_simp [ne_of_gt h1a]; rw [hQ2]; ring
  rw [show (-3 * (1 + a) ^ 2 + k * (1 + a) ^ 2 * Q ^ 2 + a * (1 + a) * (1 + a * P ^ 2) +
      (1 + a) ^ 2 / k - (1 + a) / k * s ^ 2) * t ^ 2 =
      (-(1 + a) * (P ^ 2 + a * (2 - a)) - (1 + a) * (1 - a) ^ 2 / 2 * Q ^ 2) * t ^ 2 -
      ((1 + a) / k * s ^ 2) * t ^ 2 by rw [← hc2_id]; ring]
  split_ifs with hq
  · have hconst := (const_term_le ha0 hk_pos hP2_le).trans_eq
      (by dsimp [k]; field_simp [ne_of_gt h1a] : a / k = 2 * a / (1 + a))
    have hnn : 0 ≤ (1 + a) / 2 * t ^ 2 * ((1 + a) * t * s - (1 - a) * Q) ^ 2 := by positivity
    have hsq_comp : (k - (1 + a)) * (1 + a) ^ 2 * s ^ 2 * t ^ 4 +
        2 * (k - a) * (1 + a) ^ 2 * t ^ 3 * s * Q ≤ (1 + a) * (1 - a) ^ 2 / 2 * Q ^ 2 * t ^ 2 := by
      linarith [show (1 + a) * (1 - a) ^ 2 / 2 * Q ^ 2 * t ^ 2 -
          ((k - (1 + a)) * (1 + a) ^ 2 * s ^ 2 * t ^ 4 +
            2 * (k - a) * (1 + a) ^ 2 * t ^ 3 * s * Q) =
        (1 + a) / 2 * t ^ 2 * ((1 + a) * t * s - (1 - a) * Q) ^ 2 by dsimp [k]; ring]
    have hs2_le : 0 ≤ (1 + a) / k * s ^ 2 * t ^ 2 := by positivity
    linarith
  · have ht4_le : (k - (1 + a)) * (1 + a) ^ 2 * s ^ 2 * t ^ 4 ≤ 0 := by
      have : 0 ≤ ((1 + a) - k) * (1 + a) ^ 2 * s ^ 2 * t ^ 4 := by
        have : 0 ≤ (1 + a) - k := by dsimp [k]; linarith
        positivity
      linarith
    have hs_comp := s_comp_neg (s := s) (t := t) (Q := Q) h1a hk_pos
    have hconst : a * (1 + a * P ^ 2) / (k * (1 + a)) + a ^ 2 * Q ^ 2 / (k * (1 + a)) =
        2 * a / (1 + a) := by
      rw [const_term_add_eq h1a hk_pos hPQ]; dsimp [k]; field_simp [ne_of_gt h1a]
    have hQ2_drop : 0 ≤ (1 + a) * (1 - a) ^ 2 / 2 * Q ^ 2 * t ^ 2 := by positivity
    linarith

/-- Sub-case B2 (`21 / 50 ≤ t ≤ 7 / 10`, `k = 1`) algebraic bound. -/
private theorem altGda_partB2_alg {a t P Q s q : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (ht_lo : 21 / 50 ≤ t) (ht_hi : t ≤ 7 / 10)
    (hPQ : P ^ 2 + Q ^ 2 = 1) :
    let k : ℝ := 1
    partBBase a t P Q s k + (if 0 ≤ q then 2 * (k - a) * (1 + a) ^ 2 * t ^ 3 * s * Q
      else 2 * (a / k) * t * s * Q) ≤ 0 := by
  intro k; dsimp only [partBBase]
  have h1a : 0 < 1 + a := by linarith
  have hP2_le : P ^ 2 ≤ 1 := by nlinarith only [hPQ, sq_nonneg Q]
  have hP1 : P ≤ 1 := by nlinarith only [hP2_le]
  have hQ2 : Q ^ 2 = 1 - P ^ 2 := by linarith
  have ht4_le : (1 - (1 + a)) * (1 + a) ^ 2 * s ^ 2 * t ^ 4 ≤ 0 := by
    have : 0 ≤ a * (1 + a) ^ 2 * s ^ 2 * t ^ 4 := by positivity
    linarith
  have hc2_id : -3 * (1 + a) ^ 2 + 1 * (1 + a) ^ 2 * Q ^ 2 + a * (1 + a) * (1 + a * P ^ 2) +
      (1 + a) ^ 2 / 1 = -(1 + a) - (1 + a) * (1 + a - a ^ 2) * P ^ 2 := by rw [hQ2]; ring
  have hunif : a + 2 * a * (P - 141 / 100) * t +
      (-(1 + a) - (1 + a) * (1 + a - a ^ 2) * P ^ 2) * t ^ 2 +
      (1 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 4 ≤ 0 := by
    have h1ma2_sq : (1 - a) ^ 2 * (1 + a) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 1 - a ^ 2 := by nlinarith only [ha0, ha1]
      rw [show (1 - a) ^ 2 * (1 + a) ^ 2 = (1 - a ^ 2) ^ 2 by ring]
      nlinarith only [h0, sq_nonneg a]
    have hcap : (1 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 4 ≤
        (1 / 2 : ℝ) * (1 + a) * Q ^ 2 * t ^ 2 := by
      have h1 : (1 - a) ^ 2 * (1 + a) ^ 3 ≤ 1 + a := by
        have := mul_le_mul_of_nonneg_right h1ma2_sq (le_of_lt h1a)
        linarith [show (1 - a) ^ 2 * (1 + a) ^ 2 * (1 + a) = (1 - a) ^ 2 * (1 + a) ^ 3 by ring]
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul h1 (by nlinarith only [ht_lo, ht_hi] : t ^ 2 ≤ 1 / 2)
          (sq_nonneg t) (le_of_lt h1a)) (by positivity : 0 ≤ Q ^ 2 * t ^ 2)
      linarith [show (1 - a) ^ 2 * (1 + a) ^ 3 * t ^ 2 * (Q ^ 2 * t ^ 2) =
          (1 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 4 by ring,
        show (1 + a) * (1 / 2) * (Q ^ 2 * t ^ 2) = (1 / 2 : ℝ) * (1 + a) * Q ^ 2 * t ^ 2 by ring]
    have hdrop_a : 0 ≤ (1 + a) * (a * (1 - a)) * P ^ 2 * t ^ 2 := by
      have : 0 ≤ 1 - a := by linarith
      positivity
    have hc2_le : (-(1 + a) - (1 + a) * (1 + a - a ^ 2) * P ^ 2) * t ^ 2 +
        (1 / 2 : ℝ) * (1 + a) * Q ^ 2 * t ^ 2 ≤
        -(1 + a) * (1 / 2 + (3 / 2 : ℝ) * P ^ 2) * t ^ 2 := by rw [hQ2]; linarith
    have hmon := mono_in_t_le (c0 := a) (c1 := 2 * a * (P - 141 / 100))
      (c2 := -(1 + a) * (1 / 2 + (3 / 2 : ℝ) * P ^ 2)) (by norm_num) ht_lo
      (by nlinarith only [ha0, hP1])
      (by have : 0 ≤ (1 + a) * (1 / 2 + (3 / 2 : ℝ) * P ^ 2) := by positivity
          linarith)
    have hquad : a + 2 * a * (P - 141 / 100) * (21 / 50) +
        (-(1 + a) * (1 / 2 + (3 / 2 : ℝ) * P ^ 2)) * (21 / 50) ^ 2 ≤ 0 := by
      set A : ℝ := -(3 / 2 : ℝ) * (21 / 50) ^ 2 * (1 + a)
      set B : ℝ := 2 * (21 / 50 : ℝ) * a
      set C : ℝ := (1 - 2 * (141 / 100 : ℝ) * (21 / 50)) * a -
        (1 / 2 : ℝ) * (21 / 50) ^ 2 * (1 + a)
      rw [show a + 2 * a * (P - 141 / 100) * (21 / 50) +
          (-(1 + a) * (1 / 2 + (3 / 2 : ℝ) * P ^ 2)) * (21 / 50) ^ 2 =
          A * P ^ 2 + B * P + C by simp only [A, B, C]; ring]
      refine quad_nonpos_of_disc (by dsimp [A]; linarith) ?_
      have hv : 0 ≤ 1 - a := by linarith
      rw [show 4 * A * C - B ^ 2 = (583443 / 6250000 : ℝ) * (1 - a) ^ 2 +
          (1776789 / 3125000) * a * (1 - a) + (45423 / 781250) * a ^ 2 by
        simp only [A, B, C]; ring]; positivity
    linarith
  dsimp only [k]
  rw [show (-3 * (1 + a) ^ 2 + 1 * (1 + a) ^ 2 * Q ^ 2 + a * (1 + a) * (1 + a * P ^ 2) +
      (1 + a) ^ 2 / 1 - (1 + a) / 1 * s ^ 2) * t ^ 2 =
      (-(1 + a) - (1 + a) * (1 + a - a ^ 2) * P ^ 2) * t ^ 2 -
      ((1 + a) / 1 * s ^ 2) * t ^ 2 by rw [← hc2_id]; ring]
  split_ifs with hq
  · have hconst := const_term_le (k := 1) ha0 (by norm_num) hP2_le
    have hnn : 0 ≤ (1 + a) * (t * s - (1 - a) * (1 + a) * t ^ 2 * Q) ^ 2 := by positivity
    have hs_comp : -((1 + a) / 1 * s ^ 2) * t ^ 2 + 2 * (1 - a) * (1 + a) ^ 2 * t ^ 3 * s * Q ≤
        (1 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 4 := by
      linarith [show (1 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 4 -
          (-((1 + a) / 1 * s ^ 2) * t ^ 2 + 2 * (1 - a) * (1 + a) ^ 2 * t ^ 3 * s * Q) =
        (1 + a) * (t * s - (1 - a) * (1 + a) * t ^ 2 * Q) ^ 2 by ring]
    linarith
  · have hs_comp := s_comp_neg (k := 1) (s := s) (t := t) (Q := Q) h1a (by norm_num)
    have hconst := const_term_add_eq (k := 1) h1a (by norm_num) hPQ
    have hdrop : 0 ≤ (1 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 4 := by positivity
    linarith

/-- Sub-case B3 (`3 / 10 ≤ t ≤ 21 / 50`, `k = 3 / 2`, `q ≥ 0`) algebraic bound. -/
private theorem altGda_partB3_pos_alg {a t P Q s : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (ht_lo : 3 / 10 ≤ t) (ht_hi : t ≤ 21 / 50)
    (hPQ : P ^ 2 + Q ^ 2 = 1) :
    let k : ℝ := 3 / 2
    partBBase a t P Q s k + 2 * (k - a) * (1 + a) ^ 2 * t ^ 3 * s * Q ≤ 0 := by
  intro k; dsimp only [partBBase]
  have h1a : 0 < 1 + a := by linarith
  have hP2_le : P ^ 2 ≤ 1 := by nlinarith only [hPQ, sq_nonneg Q]
  have hP1 : P ≤ 1 := by nlinarith only [hP2_le]
  have hQ2 : Q ^ 2 = 1 - P ^ 2 := by linarith
  have ht2_le : t ^ 2 ≤ (21 / 50 : ℝ) ^ 2 := by nlinarith only [ht_lo, ht_hi]
  have hc2_id : -3 * (1 + a) ^ 2 + (3 / 2 : ℝ) * (1 + a) ^ 2 * Q ^ 2 +
      a * (1 + a) * (1 + a * P ^ 2) + (1 + a) ^ 2 / (3 / 2) =
      (-(5 / 6 : ℝ) * (1 + a) ^ 2 + a * (1 + a)) +
        (-(3 / 2 : ℝ) * (1 + a) ^ 2 + a ^ 2 * (1 + a)) * P ^ 2 := by rw [hQ2]; ring
  have hs2_bound :
      -((1 + a) / (3 / 2) * s ^ 2) * t ^ 2 + (3 / 2 - (1 + a)) * (1 + a) ^ 2 * s ^ 2 * t ^ 4 ≤
      -(5 / 9 : ℝ) * (1 + a) * s ^ 2 * t ^ 2 := by
    have hmid : (1 / 2 - a) * (1 + a) * t ^ 2 ≤ 1 / 9 := by
      by_cases hsign : 0 ≤ 1 / 2 - a
      · have h2 : 0 ≤ (1 / 2 - a) * (1 + a) := by positivity
        nlinarith only [ha0, h2, ht2_le]
      · have := mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [h1a, hsign] :
          (1 / 2 - a) * (1 + a) ≤ 0) (sq_nonneg t)
        linarith
    have hnn := mul_nonneg (by positivity : 0 ≤ (1 + a) * s ^ 2 * t ^ 2) (by linarith :
      0 ≤ 1 / 9 - (1 / 2 - a) * (1 + a) * t ^ 2)
    linarith [show -(5 / 9 : ℝ) * (1 + a) * s ^ 2 * t ^ 2 - (-((1 + a) / (3 / 2) * s ^ 2) * t ^ 2 +
        (3 / 2 - (1 + a)) * (1 + a) ^ 2 * s ^ 2 * t ^ 4) =
      (1 + a) * s ^ 2 * t ^ 2 * (1 / 9 - (1 / 2 - a) * (1 + a) * t ^ 2) by ring]
  have hs_comp : -(5 / 9 : ℝ) * (1 + a) * s ^ 2 * t ^ 2 +
      2 * (3 / 2 - a) * (1 + a) ^ 2 * t ^ 3 * s * Q ≤
      (9 / 5 : ℝ) * (3 / 2 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 4 := by
    have hnn : 0 ≤ (5 / 9 : ℝ) * (1 + a) *
        (t * s - (9 / 5 : ℝ) * (3 / 2 - a) * (1 + a) * t ^ 2 * Q) ^ 2 := by positivity
    linarith [show (9 / 5 : ℝ) * (3 / 2 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 4 -
        (-(5 / 9 : ℝ) * (1 + a) * s ^ 2 * t ^ 2 + 2 * (3 / 2 - a) * (1 + a) ^ 2 * t ^ 3 * s * Q) =
      (5 / 9 : ℝ) * (1 + a) * (t * s - (9 / 5 : ℝ) * (3 / 2 - a) * (1 + a) * t ^ 2 * Q) ^ 2 by
      ring]
  have hconst := (const_term_le (k := 3 / 2) ha0 (by norm_num) hP2_le).trans_eq
    (by ring : a / (3 / 2) = (2 / 3 : ℝ) * a)
  set U : ℝ := 39 / 50 - (3 / 5 : ℝ) * (a - 1 / 4) ^ 2
  have hU_ge : (9 / 5 : ℝ) * (21 / 50) ^ 2 * (3 / 2 - a) ^ 2 * (1 + a) ^ 2 ≤ U := by
    set u : ℝ := (a - 1 / 4) ^ 2
    have hu0 : 0 ≤ u := sq_nonneg _
    have hv : 0 ≤ 9 / 16 - u := by nlinarith only [ha0, ha1, show u = (a - 1 / 4) ^ 2 by rfl]
    have hnn : 0 ≤ U - (9 / 5 : ℝ) * (21 / 50) ^ 2 * (3 / 2 - a) ^ 2 * (1 + a) ^ 2 := by
      rw [show U - (9 / 5 : ℝ) * (21 / 50) ^ 2 * (3 / 2 - a) ^ 2 * (1 + a) ^ 2 =
          (41 / 2700 : ℝ) * (9 / 16 - u) ^ 2 + (2456 / 3375) * u * (9 / 16 - u) +
          (33328 / 84375) * u ^ 2 by dsimp [U, u]; ring]; positivity
    linarith
  have hgap_nn : 0 ≤ 5 / 6 - a / 6 - U := by
    rw [show 5 / 6 - a / 6 - U = (3 / 5 : ℝ) * (a - 7 / 18) ^ 2 + 1 / 10800 by dsimp [U]; ring]
    positivity
  have hK_le : 11 / 5 + (1 / 5 : ℝ) * a ≤ 3 / 2 + (3 / 2 : ℝ) * a - a ^ 2 + U := by
    have : 0 ≤ 1 - a := by linarith
    have hnn : 0 ≤ 17 / 400 + (8 / 5 : ℝ) * a * (1 - a) := by positivity
    linarith [show 3 / 2 + (3 / 2 : ℝ) * a - a ^ 2 + U - (11 / 5 + (1 / 5 : ℝ) * a) =
      17 / 400 + (8 / 5 : ℝ) * a * (1 - a) by dsimp [U]; ring]
  have hc2_eff_le :
      ((-(5 / 6 : ℝ) * (1 + a) ^ 2 + a * (1 + a)) +
        (-(3 / 2 : ℝ) * (1 + a) ^ 2 + a ^ 2 * (1 + a)) * P ^ 2) * t ^ 2 +
        (9 / 5 : ℝ) * (3 / 2 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 4 ≤
      (-(1 + a) * (5 / 6 - a / 6 - U) - (1 + a) * (11 / 5 + (1 / 5 : ℝ) * a) * P ^ 2) *
        t ^ 2 := by
    have h1 : (9 / 5 : ℝ) * (3 / 2 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 4 ≤
        (1 + a) * U * Q ^ 2 * t ^ 2 := by
      have ht4 := mul_le_mul_of_nonneg_left ht2_le
        (by positivity : 0 ≤ (9 / 5 : ℝ) * (3 / 2 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 2)
      have hUm := mul_le_mul_of_nonneg_right hU_ge (by positivity : 0 ≤ (1 + a) * Q ^ 2 * t ^ 2)
      linarith [show (9 / 5 : ℝ) * (3 / 2 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 2 * t ^ 2 =
          (9 / 5 : ℝ) * (3 / 2 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 4 by ring,
        show (9 / 5 : ℝ) * (21 / 50) ^ 2 * (3 / 2 - a) ^ 2 * (1 + a) ^ 2 *
            ((1 + a) * Q ^ 2 * t ^ 2) =
          (9 / 5 : ℝ) * (3 / 2 - a) ^ 2 * (1 + a) ^ 3 * Q ^ 2 * t ^ 2 * (21 / 50) ^ 2 by ring,
        show U * ((1 + a) * Q ^ 2 * t ^ 2) = (1 + a) * U * Q ^ 2 * t ^ 2 by ring]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK_le (le_of_lt h1a)) (sq_nonneg P)) (sq_nonneg t)
    rw [hQ2] at h1 ⊢; linarith
  have hmon := mono_in_t_le (c0 := (2 / 3 : ℝ) * a) (c1 := 2 * a * (P - 141 / 100))
    (c2 := -(1 + a) * (5 / 6 - a / 6 - U) - (1 + a) * (11 / 5 + (1 / 5 : ℝ) * a) * P ^ 2)
    (by norm_num) ht_lo (by nlinarith only [ha0, hP1])
    (by have := mul_nonneg (le_of_lt h1a) hgap_nn
        have : 0 ≤ (1 + a) * (11 / 5 + (1 / 5 : ℝ) * a) * P ^ 2 := by positivity
        linarith)
  have hquad : (2 / 3 : ℝ) * a + 2 * a * (P - 141 / 100) * (3 / 10) +
      (-(1 + a) * (5 / 6 - a / 6 - U) -
        (1 + a) * (11 / 5 + (1 / 5 : ℝ) * a) * P ^ 2) * (3 / 10) ^ 2 ≤ 0 := by
    set A : ℝ := -(3 / 10 : ℝ) ^ 2 * (1 + a) * (11 / 5 + (1 / 5 : ℝ) * a)
    set B : ℝ := 2 * (3 / 10 : ℝ) * a
    set C : ℝ := (2 / 3 - 2 * (141 / 100 : ℝ) * (3 / 10)) * a -
      (3 / 10 : ℝ) ^ 2 * (1 + a) * (5 / 6 - a / 6 - U)
    rw [show (2 / 3 : ℝ) * a + 2 * a * (P - 141 / 100) * (3 / 10) +
        (-(1 + a) * (5 / 6 - a / 6 - U) -
          (1 + a) * (11 / 5 + (1 / 5 : ℝ) * a) * P ^ 2) * (3 / 10) ^ 2 =
        A * P ^ 2 + B * P + C by simp only [A, B, C]; ring]
    refine quad_nonpos_of_disc (by dsimp [A]; nlinarith only [ha0]) ?_
    have hv : 0 ≤ 1 - a := by linarith
    rw [show 4 * A * C - B ^ 2 =
        (32373 / 5000000 : ℝ) * (1 - a) ^ 5 + (386697 / 2500000) * a * (1 - a) ^ 4 +
        (329781 / 1000000) * a ^ 2 * (1 - a) ^ 3 + (59259 / 312500) * a ^ 3 * (1 - a) ^ 2 +
        (29721 / 1250000) * a ^ 4 * (1 - a) + (6129 / 312500) * a ^ 5 by
      simp only [A, B, C, U]; ring]; positivity
  dsimp only [k]
  rw [show (-3 * (1 + a) ^ 2 + (3 / 2 : ℝ) * (1 + a) ^ 2 * Q ^ 2 +
      a * (1 + a) * (1 + a * P ^ 2) + (1 + a) ^ 2 / (3 / 2) -
      (1 + a) / (3 / 2) * s ^ 2) * t ^ 2 =
      ((-(5 / 6 : ℝ) * (1 + a) ^ 2 + a * (1 + a)) +
        (-(3 / 2 : ℝ) * (1 + a) ^ 2 + a ^ 2 * (1 + a)) * P ^ 2) * t ^ 2 -
      ((1 + a) / (3 / 2) * s ^ 2) * t ^ 2 by rw [← hc2_id]; ring]
  linarith

/-- Sub-case B3 (`3 / 10 ≤ t ≤ 21 / 50`, `k = 3 / 2`, `q < 0`) algebraic bound. -/
private theorem altGda_partB3_neg_alg {a t P Q s : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (ht_lo : 3 / 10 ≤ t) (ht_hi : t ≤ 21 / 50)
    (hPQ : P ^ 2 + Q ^ 2 = 1) (hs1 : s ^ 2 ≤ 1) :
    let k : ℝ := 3 / 2
    partBBase a t P Q s k + 2 * (a / k) * t * s * Q ≤ 0 := by
  intro k; dsimp only [partBBase]
  have h1a : 0 < 1 + a := by linarith
  have hP1 : P ≤ 1 := by nlinarith only [hPQ, sq_nonneg Q]
  have hQ2 : Q ^ 2 = 1 - P ^ 2 := by linarith
  have ht2_le : t ^ 2 ≤ (21 / 50 : ℝ) ^ 2 := by nlinarith only [ht_lo, ht_hi]
  have hc2_id : -3 * (1 + a) ^ 2 + (3 / 2 : ℝ) * (1 + a) ^ 2 * Q ^ 2 +
      a * (1 + a) * (1 + a * P ^ 2) + (1 + a) ^ 2 / (3 / 2) =
      (-(5 / 6 : ℝ) * (1 + a) ^ 2 + a * (1 + a)) +
        (-(3 / 2 : ℝ) * (1 + a) ^ 2 + a ^ 2 * (1 + a)) * P ^ 2 := by rw [hQ2]; ring
  have hs_comp := s_comp_neg (k := 3 / 2) (s := s) (t := t) (Q := Q) h1a (by norm_num)
  have hconst : a * (1 + a * P ^ 2) / ((3 / 2 : ℝ) * (1 + a)) +
      a ^ 2 * Q ^ 2 / ((3 / 2 : ℝ) * (1 + a)) = (2 / 3 : ℝ) * a := by
    rw [const_term_add_eq h1a (by norm_num : (0 : ℝ) < 3 / 2) hPQ]; ring
  have ht4_le : (3 / 2 - (1 + a)) * (1 + a) ^ 2 * s ^ 2 * t ^ 4 ≤
      (1 / 2 : ℝ) * (21 / 50) ^ 2 * t ^ 2 := by
    have h1 : (3 / 2 - (1 + a)) * (1 + a) ^ 2 * s ^ 2 ≤ 1 / 2 := by
      by_cases hsign : 0 ≤ (3 / 2 - (1 + a)) * (1 + a) ^ 2
      · have : 0 ≤ (3 / 2 : ℝ) * a ^ 2 + a ^ 3 := by positivity
        have hcub : (3 / 2 - (1 + a)) * (1 + a) ^ 2 ≤ 1 / 2 := by
          linarith [show (3 / 2 - (1 + a)) * (1 + a) ^ 2 =
            1 / 2 - ((3 / 2 : ℝ) * a ^ 2 + a ^ 3) by ring]
        nlinarith only [hcub, hsign, hs1]
      · have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) (sq_nonneg s)
        linarith
    have h2 : (3 / 2 - (1 + a)) * (1 + a) ^ 2 * s ^ 2 * t ^ 2 ≤ (1 / 2 : ℝ) * (21 / 50) ^ 2 := by
      have ha' := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
      have hb' := mul_le_mul_of_nonneg_left ht2_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
    linarith [show (3 / 2 - (1 + a)) * (1 + a) ^ 2 * s ^ 2 * t ^ 2 * t ^ 2 =
        (3 / 2 - (1 + a)) * (1 + a) ^ 2 * s ^ 2 * t ^ 4 by ring]
  have hP2_drop : (-(3 / 2 : ℝ) * (1 + a) ^ 2 + a ^ 2 * (1 + a)) * P ^ 2 * t ^ 2 ≤
      -(1 + a) * (3 / 2 + (1 / 2 : ℝ) * a) * P ^ 2 * t ^ 2 := by
    have : 0 ≤ 1 - a := by linarith
    have : 0 ≤ (1 + a) * (a * (1 - a)) * P ^ 2 * t ^ 2 := by positivity
    linarith
  have hmon := mono_in_t_le (c0 := (2 / 3 : ℝ) * a) (c1 := 2 * a * (P - 141 / 100))
    (c2 := (-(5 / 6 : ℝ) * (1 + a) ^ 2 + a * (1 + a) + (1 / 2 : ℝ) * (21 / 50) ^ 2) -
      (1 + a) * (3 / 2 + (1 / 2 : ℝ) * a) * P ^ 2)
    (by norm_num) ht_lo (by nlinarith only [ha0, hP1])
    (by have h1 : 0 ≤ (1 + a) * (3 / 2 + (1 / 2 : ℝ) * a) * P ^ 2 := by positivity
        nlinarith only [ha0, ha1, h1])
  have hquad : (2 / 3 : ℝ) * a + 2 * a * (P - 141 / 100) * (3 / 10) +
      ((-(5 / 6 : ℝ) * (1 + a) ^ 2 + a * (1 + a) + (1 / 2 : ℝ) * (21 / 50) ^ 2) -
        (1 + a) * (3 / 2 + (1 / 2 : ℝ) * a) * P ^ 2) * (3 / 10) ^ 2 ≤ 0 := by
    set A : ℝ := -(3 / 10 : ℝ) ^ 2 * (1 + a) * (3 / 2 + (1 / 2 : ℝ) * a)
    set B : ℝ := 2 * (3 / 10 : ℝ) * a
    set C : ℝ := (2 / 3 - 2 * (141 / 100 : ℝ) * (3 / 10)) * a +
      (-(5 / 6 : ℝ) * (1 + a) ^ 2 + a * (1 + a) + (1 / 2 : ℝ) * (21 / 50) ^ 2) * (3 / 10) ^ 2
    rw [show (2 / 3 : ℝ) * a + 2 * a * (P - 141 / 100) * (3 / 10) +
        ((-(5 / 6 : ℝ) * (1 + a) ^ 2 + a * (1 + a) + (1 / 2 : ℝ) * (21 / 50) ^ 2) -
          (1 + a) * (3 / 2 + (1 / 2 : ℝ) * a) * P ^ 2) * (3 / 10) ^ 2 =
        A * P ^ 2 + B * P + C by simp only [A, B, C]; ring]
    refine quad_nonpos_of_disc (by dsimp [A]; nlinarith only [ha0]) ?_
    have hv : 0 ≤ 1 - a := by linarith
    rw [show 4 * A * C - B ^ 2 =
        (905337 / 25000000 : ℝ) * (1 - a) ^ 4 + (1007433 / 3125000) * a * (1 - a) ^ 3 +
        (14153649 / 25000000) * a ^ 2 * (1 - a) ^ 2 + (4278627 / 12500000) * a ^ 3 * (1 - a) +
        (186279 / 3125000) * a ^ 4 by simp only [A, B, C]; ring]; positivity
  dsimp only [k]
  rw [show (-3 * (1 + a) ^ 2 + (3 / 2 : ℝ) * (1 + a) ^ 2 * Q ^ 2 +
      a * (1 + a) * (1 + a * P ^ 2) + (1 + a) ^ 2 / (3 / 2) -
      (1 + a) / (3 / 2) * s ^ 2) * t ^ 2 =
      ((-(5 / 6 : ℝ) * (1 + a) ^ 2 + a * (1 + a)) +
        (-(3 / 2 : ℝ) * (1 + a) ^ 2 + a ^ 2 * (1 + a)) * P ^ 2) * t ^ 2 -
      ((1 + a) / (3 / 2) * s ^ 2) * t ^ 2 by rw [← hc2_id]; ring]
  linarith

/-- Unified Part B algebraic step (`t > 3 / 10`) combining the master `w`-inequality with
sub-cases B1, B2, and B3. -/
private theorem altGda_partB_master {α μ0 t P Q c s r q A B X1 Y1 M : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ht_big : 3 / 10 < t)
    (hPQ : P ^ 2 + Q ^ 2 = 1) (hcs : c ^ 2 + s ^ 2 ≤ 1)
    (hr0 : 0 ≤ r) (hr_le : r ≤ c + α) (hq_abs : |q| ≤ s * Q) (hY1_0 : 0 ≤ Y1)
    (hAB_le : A ^ 2 + B ^ 2 ≤ 1 - 2 * μ0 * t + t ^ 2)
    (hB2 : B ^ 2 = Q ^ 2 + 2 * t * q + t ^ 2 * s ^ 2)
    (hA2_le_q : A ^ 2 ≤ P ^ 2 - 2 * t * q + t ^ 2 * c ^ 2)
    (hX1_out : X1 ^ 2 ≤ A ^ 2 + 2 * α * t * P + 2 * α * t ^ 2 * c + α ^ 2 * t ^ 2)
    (hX1_in : X1 ^ 2 ≤ (1 + α) * A ^ 2 + α * (1 + α) * t ^ 2)
    (hM2_le : M ^ 2 ≤ X1 ^ 2 + Q ^ 2)
    (hY1_tri : Y1 ≤ B + (t ^ 2 * r + α * t * M)) :
    X1 ^ 2 + Y1 ^ 2 ≤
      1 - 2 * μ0 * t + 2 * Real.sqrt 2 * α * t + 4 * (1 + α) ^ 2 * t ^ 2 +
        (1 + α) ^ 4 * t ^ 4 := by
  have ht_pos : 0 < t := by linarith
  have h1α_pos : 0 < 1 + α := by linarith
  have hc1 : c ≤ 1 := by nlinarith only [hcs, sq_nonneg s]
  have hs1 : s ^ 2 ≤ 1 := by nlinarith only [hcs, sq_nonneg c]
  set S2 : ℝ := (1 + α) * (t ^ 4 * (c + α) ^ 2 +
    α * t ^ 2 * ((1 + α) * A ^ 2 + α * (1 + α) * t ^ 2 + Q ^ 2))
  have hS2_ge : (t ^ 2 * r + α * t * M) ^ 2 ≤ S2 := by
    have h1 : (t ^ 2 * r + α * t * M) ^ 2 ≤ (1 + α) * ((t ^ 2 * r) ^ 2 + α * (t * M) ^ 2) := by
      nlinarith only [hα0, sq_nonneg (t ^ 2 * r - t * M)]
    have h2 : (t ^ 2 * r) ^ 2 ≤ t ^ 4 * (c + α) ^ 2 := by
      rw [show (t ^ 2 * r) ^ 2 = t ^ 4 * r ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr_le 2) (by positivity)
    have h3 : α * (t * M) ^ 2 ≤ α * t ^ 2 * ((1 + α) * A ^ 2 + α * (1 + α) * t ^ 2 + Q ^ 2) := by
      rw [show α * (t * M) ^ 2 = α * t ^ 2 * M ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1α_pos))
  have hS2_bd : S2 ≤ (1 + α) * (t ^ 4 * ((1 + α) ^ 3 - (1 + α) ^ 2 * s ^ 2) +
      α * t ^ 2 * (1 + α * P ^ 2 - 2 * (1 + α) * t * q)) := by
    have hc_elim : (c + α) ^ 2 + α * (1 + α) * (c ^ 2 + α) ≤ (1 + α) ^ 3 - (1 + α) ^ 2 * s ^ 2 := by
      have : 0 ≤ 1 - c ^ 2 - s ^ 2 := by linarith
      have : 0 ≤ α * (1 - c) ^ 2 + (1 + α) ^ 2 * (1 - c ^ 2 - s ^ 2) := by positivity
      linarith [show (1 + α) ^ 3 - (1 + α) ^ 2 * s ^ 2 -
          ((c + α) ^ 2 + α * (1 + α) * (c ^ 2 + α)) =
        α * (1 - c) ^ 2 + (1 + α) ^ 2 * (1 - c ^ 2 - s ^ 2) by ring]
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hA2_le_q (le_of_lt h1α_pos)) (by positivity : 0 ≤ α * t ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hc_elim (by positivity : 0 ≤ t ^ 4)
    have hid : t ^ 4 * (c + α) ^ 2 +
        α * t ^ 2 * ((1 + α) * (P ^ 2 - 2 * t * q + t ^ 2 * c ^ 2) + α * (1 + α) * t ^ 2 + Q ^ 2) =
        t ^ 4 * ((c + α) ^ 2 + α * (1 + α) * (c ^ 2 + α)) +
          α * t ^ 2 * (1 + α * P ^ 2 - 2 * (1 + α) * t * q) := by
      rw [show (1 + α) * P ^ 2 + Q ^ 2 = 1 + α * P ^ 2 by linarith [hPQ] |> Eq.symm]; ring
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1α_pos)
  have hmaster : ∀ k : ℝ, 0 < k → α ≤ k →
      (partBBase α t P Q s k + (if 0 ≤ q then 2 * (k - α) * (1 + α) ^ 2 * t ^ 3 * s * Q
        else 2 * (α / k) * t * s * Q) ≤ 0) →
      X1 ^ 2 + Y1 ^ 2 ≤
        1 - 2 * μ0 * t + 2 * Real.sqrt 2 * α * t + 4 * (1 + α) ^ 2 * t ^ 2 +
          (1 + α) ^ 4 * t ^ 4 := by
    intro k hk_pos hα_le_k halg
    set w : ℝ := k * (1 + α) ^ 2 * t ^ 2
    have hw_pos : 0 < w := by positivity
    have hY1_w : Y1 ^ 2 ≤ (1 + w) * B ^ 2 + (1 + 1 / w) * S2 := by
      set S := t ^ 2 * r + α * t * M
      have hsq1 : Y1 ^ 2 ≤ (B + S) ^ 2 := pow_le_pow_left₀ hY1_0 hY1_tri 2
      have hnn : 0 ≤ (w * B - S) ^ 2 / w := by positivity
      have hcs_w : (B + S) ^ 2 ≤ (1 + w) * B ^ 2 + (1 + 1 / w) * S ^ 2 := by
        linarith [show (1 + w) * B ^ 2 + (1 + 1 / w) * S ^ 2 - (B + S) ^ 2 =
          (w * B - S) ^ 2 / w by field_simp [ne_of_gt hw_pos]; ring]
      have hS2_mul := mul_le_mul_of_nonneg_left hS2_ge (by positivity : 0 ≤ 1 + 1 / w)
      linarith
    have hq_term : (w - (1 + 1 / w) * α * (1 + α) ^ 2 * t ^ 2) * (2 * t * q) ≤
        (if 0 ≤ q then 2 * (k - α) * (1 + α) ^ 2 * t ^ 3 * s * Q
          else 2 * (α / k) * t * s * Q) := by
      rw [show w - (1 + 1 / w) * α * (1 + α) ^ 2 * t ^ 2 =
          (k - α) * (1 + α) ^ 2 * t ^ 2 - α / k by
        dsimp only [w]; field_simp [ne_of_gt hk_pos, ne_of_gt h1α_pos, ne_of_gt ht_pos]; ring]
      have hka : 0 ≤ k - α := by linarith
      have h1 : 0 ≤ (k - α) * (1 + α) ^ 2 * t ^ 2 * (2 * t) := by positivity
      split_ifs with hq
      · have h2 : 0 ≤ (α / k) * (2 * t * q) := by positivity
        have h3 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self q) hq_abs) h1
        linarith
      · have h2 := mul_le_mul_of_nonneg_left (le_trans (neg_le_abs q) hq_abs)
          (by positivity : 0 ≤ α / k * (2 * t))
        have h3 : (k - α) * (1 + α) ^ 2 * t ^ 2 * (2 * t * q) ≤ 0 := by
          nlinarith only [h1, le_of_not_ge hq]
        linarith
    have hdiff_id :
        (A ^ 2 + B ^ 2) + 2 * α * t * P + 2 * α * t ^ 2 * c + α ^ 2 * t ^ 2 +
          w * (Q ^ 2 + t ^ 2 * s ^ 2) +
          (1 + 1 / w) * ((1 + α) * (t ^ 4 * ((1 + α) ^ 3 - (1 + α) ^ 2 * s ^ 2) +
            α * t ^ 2 * (1 + α * P ^ 2))) +
          (w - (1 + 1 / w) * α * (1 + α) ^ 2 * t ^ 2) * (2 * t * q) -
          (1 - 2 * μ0 * t + 2 * (141 / 100) * α * t + 4 * (1 + α) ^ 2 * t ^ 2 +
            (1 + α) ^ 4 * t ^ 4) =
        (A ^ 2 + B ^ 2 - (1 - 2 * μ0 * t + t ^ 2)) + 2 * α * t ^ 2 * (c - 1) +
          (partBBase α t P Q s k + (w - (1 + 1 / w) * α * (1 + α) ^ 2 * t ^ 2) * (2 * t * q)) := by
      dsimp only [w, partBBase]
      field_simp [ne_of_gt hk_pos, ne_of_gt h1α_pos, ne_of_gt ht_pos]; ring
    have hS2_mul := mul_le_mul_of_nonneg_left hS2_bd (by positivity : 0 ≤ 1 + 1 / w)
    have hB_exp : w * B ^ 2 = w * (Q ^ 2 + t ^ 2 * s ^ 2) + w * (2 * t * q) := by rw [hB2]; ring
    have hS2_split :
        (1 + 1 / w) * ((1 + α) * (t ^ 4 * ((1 + α) ^ 3 - (1 + α) ^ 2 * s ^ 2) +
          α * t ^ 2 * (1 + α * P ^ 2 - 2 * (1 + α) * t * q))) =
        (1 + 1 / w) * ((1 + α) * (t ^ 4 * ((1 + α) ^ 3 - (1 + α) ^ 2 * s ^ 2) +
          α * t ^ 2 * (1 + α * P ^ 2))) -
        (1 + 1 / w) * α * (1 + α) ^ 2 * t ^ 2 * (2 * t * q) := by ring
    have hsqrt_slack := mul_le_mul_of_nonneg_right sqrt_two_ge_141 (by positivity : 0 ≤ 2 * α * t)
    have hc_drop := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 2 * α * t ^ 2) (by linarith : c - 1 ≤ 0)
    linarith [hX1_out, hY1_w, hS2_mul, hB_exp, hS2_split, hdiff_id, hAB_le, hq_term, halg,
      hsqrt_slack, hc_drop]
  by_cases ht7 : 7 / 10 ≤ t
  · exact hmaster ((1 + α) / 2) (by linarith) (by linarith) (altGda_partB1_alg hα0 hα1 ht7 hPQ)
  · push Not at ht7
    by_cases ht42 : 21 / 50 ≤ t
    · exact hmaster 1 (by norm_num) (le_of_lt hα1)
        (altGda_partB2_alg hα0 hα1 ht42 (le_of_lt ht7) hPQ)
    · push Not at ht42
      refine hmaster (3 / 2) (by norm_num) (by linarith) ?_
      split_ifs with hq
      · exact altGda_partB3_pos_alg hα0 hα1 (le_of_lt ht_big) (le_of_lt ht42) hPQ
      · exact altGda_partB3_neg_alg hα0 hα1 (le_of_lt ht_big) (le_of_lt ht42) hPQ hs1

/-! ### Lemma B.3: One-step contraction for Inexact Alt-GDA -/

/-- Lemma B.3 (`lem:contraction_stongly_monotone_Lipshitz_ALT`): one-step contraction inequality
for Inexact Alt-GDA (Algorithm 3) with equal step sizes `η ≥ 0` on a `μ`-strongly monotone,
`L`-Lipschitz saddle point problem with relative error `α ∈ [0, 1)`. -/
theorem altGda_contraction_strongly_monotone_lip {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {μ L α η : ℝ} {f : E₁ → E₂ → ℝ}
    {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
    {zStar z₀ : WithLp 2 (E₁ × E₂)}
    (hf : IsStronglyMonotoneLipSaddle μ L f gx gy)
    (hopt : saddleOp gx gy zStar = 0)
    (hrel : HasPartialRelativeError α gx gy gxTilde gyTilde)
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hη : 0 ≤ η) (k : ℕ) :
    ‖altGdaSeq η η gxTilde gyTilde z₀ (k + 1) - zStar‖ ^ 2 ≤
      (1 - 2 * (μ - Real.sqrt 2 * α * L) * η +
        4 * (1 + α) ^ 2 * L ^ 2 * η ^ 2 +
        (1 + α) ^ 4 * L ^ 4 * η ^ 4) *
      ‖altGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2 := by
  set z := altGdaSeq η η gxTilde gyTilde z₀ k
  set x := z.fst; set y := z.snd; set xStar := zStar.fst; set yStar := zStar.snd
  set vx := x - xStar; set vy := y - yStar; set Z := ‖z - zStar‖
  have hα0 : 0 ≤ α := hrel.alpha_nonneg; have hα1 : α < 1 := hrel.alpha_lt_one
  have hZ2 : Z ^ 2 = ‖vx‖ ^ 2 + ‖vy‖ ^ 2 := by
    dsimp only [Z, vx, vy, x, y, xStar, yStar]; rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hrel_op := (hasPartialRelativeError_iff_hasRelativeError).mp hrel
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · have hstep_eq : altGdaSeq 0 0 gxTilde gyTilde z₀ (k + 1) = z := by
      apply WithLp.ofLp_injective; ext <;> simp [z]
    rw [hstep_eq]; simp [Z, z]
  rcases eq_or_lt_of_le (norm_nonneg (z - zStar)) with hZ0 | hZ_pos
  · have hz_eq : altGdaSeq η η gxTilde gyTilde z₀ k = zStar :=
      sub_eq_zero.mp (norm_eq_zero.mp hZ0.symm)
    have htilde0 := tilde_eq_zero_of_saddleOp_zero hrel hopt
    have hstep_eq : altGdaSeq η η gxTilde gyTilde z₀ (k + 1) = zStar := by
      apply WithLp.ofLp_injective; ext <;> simp [hz_eq, htilde0.1, htilde0.2]
    rw [hstep_eq]; simp [Z, z, hz_eq]
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hlip0 : ∀ u : WithLp 2 (E₁ × E₂), saddleOp gx gy u = 0 := fun u ↦ by
      have h := hf.lipschitz zStar u; rw [hopt, sub_zero, zero_mul] at h
      exact norm_le_zero_iff.mp h
    have htilde_z := tilde_eq_zero_of_saddleOp_zero hrel (hlip0 z)
    have hμ0 : μ = 0 := by
      have hm := hf.stronglyMonotone zStar z
      rw [hlip0 z, hopt, sub_zero, inner_zero_left] at hm
      nlinarith only [hm, hμ, sq_pos_of_pos hZ_pos]
    have hstep_eq : altGdaSeq η η gxTilde gyTilde z₀ (k + 1) = z := by
      apply WithLp.ofLp_injective; ext <;> simp [z, htilde_z.1, htilde_z.2]
    rw [hstep_eq, hμ0]; simp [Z, z]
  have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos; have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hZ2_pos : 0 < Z ^ 2 := sq_pos_of_pos hZ_pos
  have hLZ_pos : 0 < L * Z := mul_pos hL_pos hZ_pos
  have hLZ2_pos : 0 < L * Z ^ 2 := mul_pos hL_pos hZ2_pos
  set gx0 := gx x y; set gy0 := gy x y; set ex := gxTilde x y - gx0; set gxT := gxTilde x y
  set x1 := x - η • gxT; set vx1 := x1 - xStar; set gyM := gy x1 y; set eyM := gyTilde x1 y - gyM
  set zMid : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (x1, y); set gyTM := gyTilde x1 y
  set vy1 := vy + η • gyTM
  have hnext_norm_sq :
      ‖altGdaSeq η η gxTilde gyTilde z₀ (k + 1) - zStar‖ ^ 2 = ‖vx1‖ ^ 2 + ‖vy1‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hfst : (altGdaSeq η η gxTilde gyTilde z₀ (k + 1) - zStar).fst = vx1 := by
      simp [z, vx1, x1, x, y, xStar, gxT]
    have hsnd : (altGdaSeq η η gxTilde gyTilde z₀ (k + 1) - zStar).snd = vy1 := by
      simp only [withLp_prod_sub_snd, altGdaSeq_succ_snd, altGdaSeq_succ_fst, z, vy1, vy, y,
        yStar, x1, x, gxT, gyTM]; abel
    rw [hfst, hsnd]
  set t : ℝ := L * η; set μ0 : ℝ := μ / L; set P : ℝ := ‖vx‖ / Z; set Q : ℝ := ‖vy‖ / Z
  set c : ℝ := ‖gx0‖ / (L * Z); set s : ℝ := ‖gy0‖ / (L * Z); set r : ℝ := ‖gxT‖ / (L * Z)
  set p : ℝ := ⟪gx0, vx⟫ / (L * Z ^ 2); set q : ℝ := ⟪gy0, vy⟫ / (L * Z ^ 2)
  have ht_pos : 0 < t := mul_pos hL_pos hη_pos
  have hQ0 : 0 ≤ Q := div_nonneg (norm_nonneg _) (le_of_lt hZ_pos)
  have hPQ : P ^ 2 + Q ^ 2 = 1 := by dsimp only [P, Q]; field_simp [hZ_ne]; linarith [hZ2]
  have hc0 : 0 ≤ c := div_nonneg (norm_nonneg _) (le_of_lt hLZ_pos)
  have hs0 : 0 ≤ s := div_nonneg (norm_nonneg _) (le_of_lt hLZ_pos)
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) (le_of_lt hLZ_pos)
  have hgz_le : ‖saddleOp gx gy z‖ ≤ L * Z := by simpa [hopt, Z] using hf.lipschitz zStar z
  have hgz_sq : ‖gx0‖ ^ 2 + ‖gy0‖ ^ 2 ≤ (L * Z) ^ 2 := by
    have h1 : ‖saddleOp gx gy z‖ ^ 2 = ‖gx0‖ ^ 2 + ‖gy0‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [gx0, gy0, x, y]
    rw [← h1]; exact pow_le_pow_left₀ (norm_nonneg _) hgz_le 2
  have hcs : c ^ 2 + s ^ 2 ≤ 1 := by
    dsimp only [c, s]; rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hLZ_pos)]
    exact hgz_sq
  have hex_le : ‖ex‖ ≤ α * L * Z := by
    have h1 : ‖ex‖ ^ 2 ≤ α ^ 2 * (‖gx0‖ ^ 2 + ‖gy0‖ ^ 2) := by
      nlinarith only [hrel.rel_bound_sq x y, sq_nonneg ‖gyTilde x y - gy x y‖]
    have h2 : ‖ex‖ ^ 2 ≤ (α * L * Z) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hgz_sq (sq_nonneg α)
      linarith [show α ^ 2 * (L * Z) ^ 2 = (α * L * Z) ^ 2 by ring]
    exact le_of_sq_le_sq h2 (by positivity)
  have hr_le : r ≤ c + α := by
    have htri : ‖gxT‖ ≤ ‖gx0‖ + ‖ex‖ := by simpa [gxT, ex, add_comm] using norm_add_le gx0 ex
    dsimp only [r, c]; rw [div_le_iff₀ hLZ_pos]
    calc ‖gxT‖ ≤ ‖gx0‖ + α * L * Z := by linarith
      _ = (‖gx0‖ / (L * Z) + α) * (L * Z) := by field_simp [ne_of_gt hLZ_pos]
  have hq_abs : |q| ≤ s * Q := by
    dsimp only [q, s, Q]; rw [abs_div, abs_of_pos hLZ2_pos, div_mul_div_comm]
    rw [show L * Z * Z = L * Z ^ 2 by ring]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm gy0 vy) (le_of_lt hLZ2_pos)
  have hmon_inner : μ * Z ^ 2 ≤ ⟪gx0, vx⟫ - ⟪gy0, vy⟫ := by
    have hm := hf.stronglyMonotone zStar z
    rw [hopt, sub_zero, withLp_prod_inner_eq] at hm
    simp only [saddleOp_fst, saddleOp_snd, withLp_prod_sub_fst, withLp_prod_sub_snd,
      inner_neg_left] at hm
    simpa [Z, gx0, gy0, vx, vy, x, y, xStar, yStar, sub_eq_add_neg] using hm
  have hpq : μ0 ≤ p - q := by
    dsimp only [μ0, p, q]; rw [← sub_div, le_div_iff₀ hLZ2_pos]
    calc μ / L * (L * Z ^ 2) = μ * Z ^ 2 := by field_simp [hL_ne]
      _ ≤ ⟪gx0, vx⟫ - ⟪gy0, vy⟫ := hmon_inner
  have hzMid_sub_z : ‖zMid - z‖ = t * r * Z := by
    have hsq : ‖zMid - z‖ ^ 2 = (t * r * Z) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hf1 : (zMid - z).fst = -(η • gxT) := by simp [zMid, x1, x]
      have hs1 : (zMid - z).snd = 0 := by simp [zMid, y]
      rw [hf1, hs1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, norm_zero]
      dsimp only [t, r]; field_simp [hL_ne, hZ_ne]; ring
    exact le_antisymm (le_of_sq_le_sq (le_of_eq hsq) (by positivity))
      (le_of_sq_le_sq (le_of_eq hsq.symm) (norm_nonneg _))
  have hlip_mid_z : ‖saddleOp gx gy zMid - saddleOp gx gy z‖ ≤ t * r * L * Z := by
    have h := hf.lipschitz z zMid; rw [hzMid_sub_z] at h; linarith
  have hgy_diff : ‖gyM - gy0‖ ≤ t * r * L * Z := by
    have hsq : ‖gyM - gy0‖ ^ 2 ≤ ‖saddleOp gx gy zMid - saddleOp gx gy z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hsnd : ‖(saddleOp gx gy zMid - saddleOp gx gy z).snd‖ = ‖gyM - gy0‖ := by
        rw [show (saddleOp gx gy zMid - saddleOp gx gy z).snd = -(gyM - gy0) by
          simp only [withLp_prod_sub_snd, saddleOp_snd, withLp_toLp_fst, withLp_toLp_snd,
            zMid, gyM, gy0, x, y]; abel, norm_neg]
      rw [hsnd]; linarith [sq_nonneg ‖(saddleOp gx gy zMid - saddleOp gx gy z).fst‖]
    exact le_trans (le_of_sq_le_sq hsq (norm_nonneg _)) hlip_mid_z
  have hgyM_le : ‖gyM‖ ≤ (s + t * r) * L * Z := by
    have htri : ‖gyM‖ ≤ ‖gy0‖ + ‖gyM - gy0‖ := by simpa [add_comm] using norm_add_le gy0 (gyM - gy0)
    have hgy0_eq : ‖gy0‖ = s * L * Z := by dsimp only [s]; field_simp [ne_of_gt hLZ_pos]
    linarith
  have hgzMid_le_add : ‖saddleOp gx gy zMid‖ ≤ (1 + t * r) * L * Z := by
    have htri : ‖saddleOp gx gy zMid‖ ≤
        ‖saddleOp gx gy z‖ + ‖saddleOp gx gy zMid - saddleOp gx gy z‖ := by
      simpa [add_comm] using norm_add_le (saddleOp gx gy z) (saddleOp gx gy zMid - saddleOp gx gy z)
    linarith
  have heyM_le_gzMid : ‖eyM‖ ≤ α * ‖saddleOp gx gy zMid‖ := by
    have h1 : ‖eyM‖ ^ 2 ≤ ‖saddleOp gxTilde gyTilde zMid - saddleOp gx gy zMid‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hsnd : ‖(saddleOp gxTilde gyTilde zMid - saddleOp gx gy zMid).snd‖ = ‖eyM‖ := by
        rw [show (saddleOp gxTilde gyTilde zMid - saddleOp gx gy zMid).snd = -eyM by
          simp only [withLp_prod_sub_snd, saddleOp_snd, withLp_toLp_fst, withLp_toLp_snd,
            zMid, eyM, gyM]; abel, norm_neg]
      rw [hsnd]; linarith [sq_nonneg ‖(saddleOp gxTilde gyTilde zMid - saddleOp gx gy zMid).fst‖]
    exact le_trans (le_of_sq_le_sq h1 (norm_nonneg _)) (hrel_op.rel_bound zMid)
  have hnorm_target :
      (‖vx1‖ ^ 2 + ‖vy1‖ ^ 2) / Z ^ 2 ≤
        1 - 2 * μ0 * t + 2 * Real.sqrt 2 * α * t + 4 * (1 + α) ^ 2 * t ^ 2 +
          (1 + α) ^ 4 * t ^ 4 := by
    by_cases ht_small : t ≤ 3 / 10
    · have hvx1_sq : ‖vx1‖ ^ 2 = ‖vx‖ ^ 2 - 2 * η * ⟪gx0, vx⟫ - 2 * η * ⟪ex, vx⟫ +
          η ^ 2 * ‖gxT‖ ^ 2 := by
        rw [show vx1 = vx - η • gxT by dsimp only [vx1, vx, x1]; abel, norm_sub_sq_expand,
          show ⟪gxT, vx⟫ = ⟪gx0, vx⟫ + ⟪ex, vx⟫ by
            rw [show gxT = gx0 + ex by dsimp only [gxT, ex]; abel, inner_add_left]]; ring
      have hvy1_sq : ‖vy1‖ ^ 2 = ‖vy‖ ^ 2 + 2 * η * ⟪gy0, vy⟫ + 2 * η * ⟪gyM - gy0, vy⟫ +
          2 * η * ⟪eyM, vy⟫ + η ^ 2 * ‖gyTM‖ ^ 2 := by
        dsimp only [vy1]; rw [norm_add_sq_expand,
          show ⟪gyTM, vy⟫ = ⟪gy0, vy⟫ + ⟪gyM - gy0, vy⟫ + ⟪eyM, vy⟫ by
            rw [show gyTM = gy0 + (gyM - gy0) + eyM by dsimp only [gyTM, eyM]; abel,
              inner_add_left, inner_add_left]]; ring
      have hterm1 : -2 * η * (⟪gx0, vx⟫ - ⟪gy0, vy⟫) ≤ -2 * μ0 * t * Z ^ 2 := by
        have heq : μ0 * t * Z ^ 2 = μ * η * Z ^ 2 := by dsimp only [μ0, t]; field_simp [hL_ne]
        have := mul_le_mul_of_nonneg_left hmon_inner (by positivity : 0 ≤ 2 * η); linarith
      have hPeq : ‖vx‖ = P * Z := by dsimp only [P]; field_simp [hZ_ne]
      have hQeq : ‖vy‖ = Q * Z := by dsimp only [Q]; field_simp [hZ_ne]
      have hterm2 : -2 * η * ⟪ex, vx⟫ ≤ 2 * α * t * P * Z ^ 2 := by
        have h1 : -⟪ex, vx⟫ ≤ (α * L * Z) * (P * Z) := by
          rw [← hPeq]
          exact le_trans (by linarith [neg_le_of_abs_le (abs_real_inner_le_norm ex vx)])
            (mul_le_mul_of_nonneg_right hex_le (norm_nonneg _))
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * η)
        linarith [show 2 * η * (α * L * Z * (P * Z)) = 2 * α * t * P * Z ^ 2 by
          dsimp only [t]; ring]
      have hterm3 : 2 * η * ⟪gyM - gy0, vy⟫ ≤ 2 * t ^ 2 * r * Q * Z ^ 2 := by
        have h1 : ⟪gyM - gy0, vy⟫ ≤ (t * r * L * Z) * (Q * Z) := by
          rw [← hQeq]
          exact (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hgy_diff (norm_nonneg _))
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * η)
        linarith [show 2 * η * (t * r * L * Z * (Q * Z)) = 2 * t ^ 2 * r * Q * Z ^ 2 by
          dsimp only [t]; ring]
      have heyM_bd : ‖eyM‖ ≤ α * (1 + t * r) * L * Z := by
        have := mul_le_mul_of_nonneg_left hgzMid_le_add hα0; linarith
      have hterm4 : 2 * η * ⟪eyM, vy⟫ ≤ 2 * α * t * (1 + t * r) * Q * Z ^ 2 := by
        have h1 : ⟪eyM, vy⟫ ≤ (α * (1 + t * r) * L * Z) * (Q * Z) := by
          rw [← hQeq]
          exact (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right heyM_bd (norm_nonneg _))
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * η)
        linarith [show 2 * η * (α * (1 + t * r) * L * Z * (Q * Z)) =
          2 * α * t * (1 + t * r) * Q * Z ^ 2 by dsimp only [t]; ring]
      have hterm5 : η ^ 2 * ‖gxT‖ ^ 2 = t ^ 2 * r ^ 2 * Z ^ 2 := by
        dsimp only [t, r]; field_simp [hL_ne, hZ_ne]
      have hterm6 : η ^ 2 * ‖gyTM‖ ^ 2 ≤
          t ^ 2 * (1 + α) * ((s + t * r) ^ 2 + α * (1 + t * r) ^ 2) * Z ^ 2 := by
        have htri : ‖gyTM‖ ≤ ‖gyM‖ + ‖eyM‖ := by
          rw [show gyTM = gyM + eyM by dsimp only [gyTM, eyM]; abel]; exact norm_add_le _ _
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖gyTM‖ ≤
          ((s + t * r) + α * (1 + t * r)) * L * Z) 2
        have hcs_a : ((s + t * r) + α * (1 + t * r)) ^ 2 ≤
            (1 + α) * ((s + t * r) ^ 2 + α * (1 + t * r) ^ 2) := by
          nlinarith only [hα0, sq_nonneg ((s + t * r) - (1 + t * r))]
        have hm1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg η)
        have hm2 := mul_le_mul_of_nonneg_left hcs_a (by positivity : 0 ≤ t ^ 2 * Z ^ 2)
        linarith [show η ^ 2 * (((s + t * r) + α * (1 + t * r)) * L * Z) ^ 2 =
            t ^ 2 * Z ^ 2 * ((s + t * r) + α * (1 + t * r)) ^ 2 by dsimp only [t]; ring,
          show t ^ 2 * Z ^ 2 * ((1 + α) * ((s + t * r) ^ 2 + α * (1 + t * r) ^ 2)) =
            t ^ 2 * (1 + α) * ((s + t * r) ^ 2 + α * (1 + t * r) ^ 2) * Z ^ 2 by ring]
      have halg := mul_le_mul_of_nonneg_right
        (altGda_partA_alg hα0 hα1 ht_pos ht_small hQ0 hPQ hc0 hs0 hcs hr0 hr_le) (le_of_lt hZ2_pos)
      rw [div_le_iff₀ hZ2_pos]
      linarith [hZ2, hvx1_sq, hvy1_sq, hterm1, hterm2, hterm3, hterm4, hterm5, hterm6, halg]
    · push Not at ht_small
      set A := ‖vx - η • gx0‖ / Z; set B := ‖vy + η • gy0‖ / Z
      set X1 := ‖vx1‖ / Z; set Y1 := ‖vy1‖ / Z; set M := ‖saddleOp gx gy zMid‖ / (L * Z)
      have hA2 : A ^ 2 = P ^ 2 - 2 * t * p + t ^ 2 * c ^ 2 := by
        dsimp only [A, P, t, p, c]; rw [div_pow, norm_sub_sq_expand]; field_simp [hZ_ne, hL_ne]
      have hB2 : B ^ 2 = Q ^ 2 + 2 * t * q + t ^ 2 * s ^ 2 := by
        dsimp only [B, Q, t, q, s]; rw [div_pow, norm_add_sq_expand]; field_simp [hZ_ne, hL_ne]
      have hAB_le : A ^ 2 + B ^ 2 ≤ 1 - 2 * μ0 * t + t ^ 2 := by
        have h1 : A ^ 2 + B ^ 2 = (P ^ 2 + Q ^ 2) - 2 * t * (p - q) + t ^ 2 * (c ^ 2 + s ^ 2) := by
          linarith [hA2, hB2]
        rw [h1, hPQ]; nlinarith only [ht_pos, hpq, hcs]
      have hA2_le_q : A ^ 2 ≤ P ^ 2 - 2 * t * q + t ^ 2 * c ^ 2 := by
        nlinarith only [hA2, hpq, div_nonneg hμ (le_of_lt hL_pos), ht_pos]
      have hvx1_split : vx1 = (vx - η • gx0) - η • ex := by
        dsimp only [vx1, vx, x1, gxT, ex]; module
      have hX1_out : X1 ^ 2 ≤ A ^ 2 + 2 * α * t * P + 2 * α * t ^ 2 * c + α ^ 2 * t ^ 2 := by
        have hsq : ‖vx1‖ ^ 2 = ‖vx - η • gx0‖ ^ 2 - 2 * η * ⟪ex, vx - η • gx0⟫ +
            η ^ 2 * ‖ex‖ ^ 2 := by rw [hvx1_split, norm_sub_sq_expand]
        have hin_le : -⟪ex, vx - η • gx0⟫ ≤ ‖ex‖ * (‖vx‖ + η * ‖gx0‖) := by
          have h1 : -⟪ex, vx - η • gx0⟫ ≤ ‖ex‖ * ‖vx - η • gx0‖ := by
            linarith [neg_le_of_abs_le (abs_real_inner_le_norm ex (vx - η • gx0))]
          have h2 : ‖vx - η • gx0‖ ≤ ‖vx‖ + η * ‖gx0‖ := by
            have := norm_sub_le vx (η • gx0)
            rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos] at this
          exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        have hmul_in : -2 * η * ⟪ex, vx - η • gx0⟫ ≤
            (2 * α * t * P + 2 * α * t ^ 2 * c) * Z ^ 2 := by
          have hPeq : ‖vx‖ = P * Z := by dsimp only [P]; field_simp [hZ_ne]
          have hceq : η * ‖gx0‖ = t * c * Z := by dsimp only [t, c]; field_simp [hL_ne, hZ_ne]
          have h1 : ‖ex‖ * (‖vx‖ + η * ‖gx0‖) ≤ (α * L * Z) * (P * Z + t * c * Z) := by
            rw [hPeq, hceq]; exact mul_le_mul_of_nonneg_right hex_le (by positivity)
          have := mul_le_mul_of_nonneg_left (le_trans hin_le h1) (by positivity : 0 ≤ 2 * η)
          linarith [show 2 * η * (α * L * Z * (P * Z + t * c * Z)) =
            (2 * α * t * P + 2 * α * t ^ 2 * c) * Z ^ 2 by dsimp only [t]; ring]
        have hex_sq : η ^ 2 * ‖ex‖ ^ 2 ≤ α ^ 2 * t ^ 2 * Z ^ 2 := by
          have := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hex_le 2) (sq_nonneg η)
          linarith [show η ^ 2 * (α * L * Z) ^ 2 = α ^ 2 * t ^ 2 * Z ^ 2 by dsimp only [t]; ring]
        dsimp only [X1, A]; rw [div_pow, div_pow, div_le_iff₀ hZ2_pos]
        have hA_mul : ‖vx - η • gx0‖ ^ 2 / Z ^ 2 * Z ^ 2 = ‖vx - η • gx0‖ ^ 2 := by
          field_simp [hZ_ne]
        linarith
      have hX1_in : X1 ^ 2 ≤ (1 + α) * A ^ 2 + α * (1 + α) * t ^ 2 := by
        have htri : ‖vx1‖ ≤ ‖vx - η • gx0‖ + η * ‖ex‖ := by
          rw [hvx1_split]; have := norm_sub_le (vx - η • gx0) (η • ex)
          rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos] at this
        have hX1_le : X1 ≤ A + α * t := by
          dsimp only [X1, A]; rw [div_le_iff₀ hZ_pos]
          have hAeq : ‖vx - η • gx0‖ / Z * Z = ‖vx - η • gx0‖ := by field_simp [hZ_ne]
          have := mul_le_mul_of_nonneg_left hex_le (le_of_lt hη_pos)
          linarith [show α * t * Z = η * (α * L * Z) by dsimp only [t]; ring]
        have hsq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (le_of_lt hZ_pos)) hX1_le 2
        nlinarith only [hα0, hsq, sq_nonneg (A - t)]
      have hM2_le : M ^ 2 ≤ X1 ^ 2 + Q ^ 2 := by
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [hopt] using hf.lipschitz zStar zMid :
            ‖saddleOp gx gy zMid‖ ≤ L * ‖zMid - zStar‖) 2
        have hmid_sq : ‖zMid - zStar‖ ^ 2 = ‖vx1‖ ^ 2 + ‖vy‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp [zMid, vx1, vy, y, xStar, yStar]
        dsimp only [M, X1, Q]
        rw [div_pow, div_pow, div_pow, ← add_div, div_le_div_iff₀ (sq_pos_of_pos hLZ_pos) hZ2_pos]
        rw [mul_pow, hmid_sq] at hsq1
        have := mul_le_mul_of_nonneg_right hsq1 (le_of_lt hZ2_pos)
        linarith [show L ^ 2 * (‖vx1‖ ^ 2 + ‖vy‖ ^ 2) * Z ^ 2 =
          (‖vx1‖ ^ 2 + ‖vy‖ ^ 2) * (L * Z) ^ 2 by ring]
      have hY1_tri : Y1 ≤ B + (t ^ 2 * r + α * t * M) := by
        have h1 : ‖vy1‖ ≤ ‖vy + η • gy0‖ + η * ‖gyM - gy0‖ + η * ‖eyM‖ := by
          rw [show vy1 = (vy + η • gy0) + η • (gyM - gy0) + η • eyM by
            dsimp only [vy1, gyTM, eyM]; module]
          have ha := norm_add_le ((vy + η • gy0) + η • (gyM - gy0)) (η • eyM)
          have hb := norm_add_le (vy + η • gy0) (η • (gyM - gy0))
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos] at ha hb; linarith
        have h2 : η * ‖gyM - gy0‖ ≤ t ^ 2 * r * Z := by
          have := mul_le_mul_of_nonneg_left hgy_diff (le_of_lt hη_pos)
          linarith [show η * (t * r * L * Z) = t ^ 2 * r * Z by dsimp only [t]; ring]
        have h3 : η * ‖eyM‖ ≤ α * t * M * Z := by
          have := mul_le_mul_of_nonneg_left heyM_le_gzMid (le_of_lt hη_pos)
          linarith [show η * (α * ‖saddleOp gx gy zMid‖) = α * t * M * Z by
            dsimp only [t, M]; field_simp [hL_ne, hZ_ne]]
        dsimp only [Y1, B]; rw [div_le_iff₀ hZ_pos]
        have hBeq : ‖vy + η • gy0‖ / Z * Z = ‖vy + η • gy0‖ := by field_simp [hZ_ne]
        linarith
      have hmaster_res := altGda_partB_master hα0 hα1 ht_small hPQ hcs hr0 hr_le hq_abs
        (div_nonneg (norm_nonneg _) (le_of_lt hZ_pos)) hAB_le hB2 hA2_le_q hX1_out hX1_in
        hM2_le hY1_tri
      have hlhs : (‖vx1‖ ^ 2 + ‖vy1‖ ^ 2) / Z ^ 2 = X1 ^ 2 + Y1 ^ 2 := by
        dsimp only [X1, Y1]; rw [div_pow, div_pow, add_div]
      linarith
  rw [hnext_norm_sq]
  have hscaled := (div_le_iff₀ hZ2_pos).mp hnorm_target
  have hrhs_eq : (1 - 2 * μ0 * t + 2 * Real.sqrt 2 * α * t + 4 * (1 + α) ^ 2 * t ^ 2 +
        (1 + α) ^ 4 * t ^ 4) * Z ^ 2 =
      (1 - 2 * (μ - Real.sqrt 2 * α * L) * η + 4 * (1 + α) ^ 2 * L ^ 2 * η ^ 2 +
        (1 + α) ^ 4 * L ^ 4 * η ^ 4) * ‖z - zStar‖ ^ 2 := by
    dsimp only [μ0, t, Z]; field_simp [hL_ne]; ring
  linarith

/-! ### Theorem 5: Explicit step-size contraction and iteration complexity -/

private theorem mu_le_L_of_ne {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {μ L : ℝ} {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    {zStar z : WithLp 2 (E₁ × E₂)}
    (hf : IsStronglyMonotoneLipSaddle μ L f gx gy) (hne : z ≠ zStar) : μ ≤ L := by
  have hpos : 0 < ‖z - zStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hmul := mul_le_mul_of_nonneg_right (hf.lipschitz zStar z) (le_of_lt hpos)
  nlinarith only [hf.stronglyMonotone zStar z,
    real_inner_le_norm (saddleOp gx gy z - saddleOp gx gy zStar) (z - zStar),
    hmul, sq_pos_of_pos hpos, show L * ‖z - zStar‖ * ‖z - zStar‖ = L * ‖z - zStar‖ ^ 2 by ring]

private theorem altGdaSeq_fixed_at_opt {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {α η : ℝ} {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
    {zStar : WithLp 2 (E₁ × E₂)}
    (hopt : saddleOp gx gy zStar = 0)
    (hrel : HasPartialRelativeError α gx gy gxTilde gyTilde) (N : ℕ) :
    altGdaSeq η η gxTilde gyTilde zStar N = zStar := by
  have htilde0 := tilde_eq_zero_of_saddleOp_zero hrel hopt
  induction N with
  | zero => simp
  | succ k ih => apply WithLp.ofLp_injective; ext <;> simp [ih, htilde0.1, htilde0.2]

/-- Explicit step-size geometric contraction for Inexact Alt-GDA (Theorem 5,
`corollary:upper_bound_stongly_monotone_Lipshitz_ALT`): when `α < μ / (√2 L)`, choosing
`η = (μ - √2 α L) / (5 (1 + α)² L²)` yields linear convergence with squared contraction factor
`1 - (μ - √2 α L)² / (5 (1 + α)² L²)`. -/
theorem altGda_contraction_explicit_step {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {μ L α : ℝ} {f : E₁ → E₂ → ℝ}
    {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
    {zStar : WithLp 2 (E₁ × E₂)}
    (hf : IsStronglyMonotoneLipSaddle μ L f gx gy)
    (hL : 0 < L) (hopt : saddleOp gx gy zStar = 0)
    (hrel : HasPartialRelativeError α gx gy gxTilde gyTilde)
    (hα : α < μ / (Real.sqrt 2 * L))
    (z₀ : WithLp 2 (E₁ × E₂)) (N : ℕ) :
    let η := (μ - Real.sqrt 2 * α * L) / (5 * (1 + α) ^ 2 * L ^ 2)
    ‖altGdaSeq η η gxTilde gyTilde z₀ N - zStar‖ ^ 2 ≤
      (1 - (μ - Real.sqrt 2 * α * L) ^ 2 / (5 * (1 + α) ^ 2 * L ^ 2)) ^ N *
        ‖z₀ - zStar‖ ^ 2 := by
  intro η
  by_cases hz : z₀ = zStar
  · subst hz; rw [altGdaSeq_fixed_at_opt hopt hrel N]; simp
  · have hμL : μ ≤ L := mu_le_L_of_ne hf hz
    have hα0 : 0 ≤ α := hrel.alpha_nonneg
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hδ_pos : 0 < μ - Real.sqrt 2 * α * L := by
      have := (lt_div_iff₀ (mul_pos hsq2_pos hL)).mp hα; linarith
    have hμ_pos : 0 < μ := by
      have : 0 ≤ Real.sqrt 2 * α * L := by positivity
      linarith
    set δ : ℝ := μ - Real.sqrt 2 * α * L; set A : ℝ := (1 + α) * L
    have hA_pos : 0 < A := by positivity
    have hratio_le : δ / A ≤ 1 := (div_le_one hA_pos).mpr (by
      have : 0 ≤ Real.sqrt 2 * α * L := by positivity
      dsimp only [δ, A]; nlinarith only [hμL, hα0, hL, this])
    have hratio_nn : 0 ≤ δ / A := div_nonneg (le_of_lt hδ_pos) (le_of_lt hA_pos)
    have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
    have h1α_ne : 1 + α ≠ 0 := ne_of_gt (by linarith)
    have hcoef_le : 1 - 2 * δ * η + 4 * (1 + α) ^ 2 * L ^ 2 * η ^ 2 +
        (1 + α) ^ 4 * L ^ 4 * η ^ 4 ≤ 1 - δ ^ 2 / (5 * (1 + α) ^ 2 * L ^ 2) := by
      have hηA : A * η = (1 / 5 : ℝ) * (δ / A) := by
        dsimp only [η, δ, A]; field_simp [ne_of_gt hL, h1α_ne]
      have hlhs : 1 - 2 * δ * η + 4 * (1 + α) ^ 2 * L ^ 2 * η ^ 2 + (1 + α) ^ 4 * L ^ 4 * η ^ 4 =
          1 - (6 / 25 : ℝ) * (δ / A) ^ 2 + (1 / 625 : ℝ) * (δ / A) ^ 4 := by
        have h1 : 2 * δ * η = (2 / 5 : ℝ) * (δ / A) ^ 2 := by
          dsimp only [η, δ, A]; field_simp [ne_of_gt hL, h1α_ne]
        rw [h1, show 4 * (1 + α) ^ 2 * L ^ 2 * η ^ 2 = 4 * (A * η) ^ 2 by dsimp only [A]; ring,
          show (1 + α) ^ 4 * L ^ 4 * η ^ 4 = (A * η) ^ 4 by dsimp only [A]; ring, hηA]; ring
      rw [hlhs, show 1 - δ ^ 2 / (5 * (1 + α) ^ 2 * L ^ 2) = 1 - (1 / 5 : ℝ) * (δ / A) ^ 2 by
        dsimp only [A]; field_simp [ne_of_gt hL, h1α_ne]]
      have h2 : (δ / A) ^ 2 ≤ 1 := by nlinarith only [hratio_nn, hratio_le]
      nlinarith only [h2, sq_nonneg (δ / A)]
    have hq_nn : 0 ≤ 1 - δ ^ 2 / (5 * (1 + α) ^ 2 * L ^ 2) := by
      rw [show δ ^ 2 / (5 * (1 + α) ^ 2 * L ^ 2) = (1 / 5 : ℝ) * (δ / A) ^ 2 by
        dsimp only [A]; field_simp [ne_of_gt hL, h1α_ne]]
      nlinarith only [hratio_nn, hratio_le]
    simpa [δ] using geom_induction (fun k ↦ ‖altGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2)
      hq_nn (fun k ↦ (altGda_contraction_strongly_monotone_lip hf hopt hrel
        (le_of_lt hμ_pos) (le_of_lt hL) hη_nn k (z₀ := z₀)).trans
        (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _))) N

/-- Theorem 5 (`corollary:upper_bound_stongly_monotone_Lipshitz_ALT`): explicit iteration
complexity bound for Inexact Alt-GDA with step size
`η = (μ - √2 α L) / (5 (1 + α)² L²)` when `α < μ / (√2 L)`. -/
theorem altGda_upper_bound_strongly_monotone_lip {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {μ L α ε : ℝ} {f : E₁ → E₂ → ℝ}
    {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
    {zStar : WithLp 2 (E₁ × E₂)}
    (hf : IsStronglyMonotoneLipSaddle μ L f gx gy)
    (hμ : 0 < μ) (hL : 0 < L)
    (hopt : saddleOp gx gy zStar = 0)
    (hrel : HasPartialRelativeError α gx gy gxTilde gyTilde)
    (hα : α < μ / (Real.sqrt 2 * L))
    (hε : 0 < ε) (z₀ : WithLp 2 (E₁ × E₂)) (N : ℕ)
    (hN : 40 * (L ^ 2 / μ ^ 2) * (1 - α * Real.sqrt 2 * L / μ)⁻¹ ^ 2 *
      Real.log (‖z₀ - zStar‖ / ε) ≤ (N : ℝ)) :
    let η := (μ - Real.sqrt 2 * α * L) / (5 * (1 + α) ^ 2 * L ^ 2)
    ‖altGdaSeq η η gxTilde gyTilde z₀ N - zStar‖ ≤ ε := by
  intro η
  have hα0 : 0 ≤ α := hrel.alpha_nonneg
  have hα1 : α < 1 := hrel.alpha_lt_one
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hδ_pos : 0 < μ - Real.sqrt 2 * α * L := by
    have := (lt_div_iff₀ (mul_pos hsq2_pos hL)).mp hα; linarith
  have hden_pos : 0 < 5 * (1 + α) ^ 2 * L ^ 2 := by positivity
  set t : ℝ := (μ - Real.sqrt 2 * α * L) ^ 2 / (5 * (1 + α) ^ 2 * L ^ 2)
  have ht_pos : 0 < t := div_pos (sq_pos_of_pos hδ_pos) hden_pos
  have hgeom := altGda_contraction_explicit_step hf hL hopt hrel hα z₀ N
  by_cases hz : z₀ = zStar
  · subst hz; rw [altGdaSeq_fixed_at_opt hopt hrel N, sub_self, norm_zero]; exact le_of_lt hε
  · have hμL : μ ≤ L := mu_le_L_of_ne hf hz
    have hq_nn : 0 ≤ 1 - t := by
      have hle : μ - Real.sqrt 2 * α * L ≤ (1 + α) * L := by
        have : 0 ≤ Real.sqrt 2 * α * L := by positivity
        nlinarith only [hμL, hα0, hL, this]
      have hsq : (μ - Real.sqrt 2 * α * L) ^ 2 ≤ 5 * (1 + α) ^ 2 * L ^ 2 := by
        nlinarith only [pow_le_pow_left₀ (le_of_lt hδ_pos) hle 2, sq_nonneg ((1 + α) * L)]
      linarith [(div_le_one hden_pos).mpr hsq]
    by_cases h0 : ‖z₀ - zStar‖ ≤ ε
    · have h1 := mul_le_mul_of_nonneg_right (pow_le_one₀ hq_nn (by linarith) : (1 - t) ^ N ≤ 1)
        (sq_nonneg ‖z₀ - zStar‖)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
      exact le_of_sq_le_sq (by linarith) (le_of_lt hε)
    · push Not at h0
      have hr_gt : 1 < ‖z₀ - zStar‖ / ε := (one_lt_div hε).mpr h0
      have hr_pos : 0 < ‖z₀ - zStar‖ / ε := by linarith
      have hlog_pos : 0 < Real.log (‖z₀ - zStar‖ / ε) := Real.log_pos hr_gt
      have h1ma_pos : 0 < 1 - α * Real.sqrt 2 * L / μ := by
        linarith [(div_lt_one hμ).mpr (by linarith : α * Real.sqrt 2 * L < μ)]
      have ht_lower : μ ^ 2 * (1 - α * Real.sqrt 2 * L / μ) ^ 2 / (20 * L ^ 2) ≤ t := by
        have hden_le : 5 * (1 + α) ^ 2 * L ^ 2 ≤ 20 * L ^ 2 := by
          have : (1 + α) ^ 2 ≤ 4 := by nlinarith only [hα0, hα1]
          nlinarith only [this, sq_nonneg L]
        dsimp only [t]
        rw [show μ - Real.sqrt 2 * α * L = μ * (1 - α * Real.sqrt 2 * L / μ) by
          field_simp [ne_of_gt hμ], mul_pow]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hNt : 2 * Real.log (‖z₀ - zStar‖ / ε) ≤ (N : ℝ) * t := by
        have hprod_id : 40 * (L ^ 2 / μ ^ 2) * (1 - α * Real.sqrt 2 * L / μ)⁻¹ ^ 2 *
            (μ ^ 2 * (1 - α * Real.sqrt 2 * L / μ) ^ 2 / (20 * L ^ 2)) = 2 := by
          have h1 : (L ^ 2 / μ ^ 2) * (μ ^ 2 / (20 * L ^ 2)) = 1 / 20 := by
            field_simp [ne_of_gt hμ, ne_of_gt hL]
          have h2 : (1 - α * Real.sqrt 2 * L / μ)⁻¹ ^ 2 *
              (1 - α * Real.sqrt 2 * L / μ) ^ 2 = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt h1ma_pos), one_pow]
          calc _ = 40 * ((L ^ 2 / μ ^ 2) * (μ ^ 2 / (20 * L ^ 2))) *
                ((1 - α * Real.sqrt 2 * L / μ)⁻¹ ^ 2 * (1 - α * Real.sqrt 2 * L / μ) ^ 2) := by
                ring
            _ = 2 := by rw [h1, h2]; norm_num
        have hcoef_nn : 0 ≤ 40 * (L ^ 2 / μ ^ 2) * (1 - α * Real.sqrt 2 * L / μ)⁻¹ ^ 2 *
            Real.log (‖z₀ - zStar‖ / ε) := by positivity
        calc 2 * Real.log (‖z₀ - zStar‖ / ε)
            = 40 * (L ^ 2 / μ ^ 2) * (1 - α * Real.sqrt 2 * L / μ)⁻¹ ^ 2 *
                Real.log (‖z₀ - zStar‖ / ε) *
                (μ ^ 2 * (1 - α * Real.sqrt 2 * L / μ) ^ 2 / (20 * L ^ 2)) := by
              rw [mul_right_comm _ (Real.log _), hprod_id]
          _ ≤ 40 * (L ^ 2 / μ ^ 2) * (1 - α * Real.sqrt 2 * L / μ)⁻¹ ^ 2 *
                Real.log (‖z₀ - zStar‖ / ε) * t := mul_le_mul_of_nonneg_left ht_lower hcoef_nn
          _ ≤ (N : ℝ) * t := mul_le_mul_of_nonneg_right hN (le_of_lt ht_pos)
      have hpow_exp : (1 - t) ^ N ≤ Real.exp (-(N : ℝ) * t) := by
        have h1 : 1 - t ≤ Real.exp (-t) := by
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)
        calc (1 - t) ^ N ≤ (Real.exp (-t)) ^ N := pow_le_pow_left₀ hq_nn h1 N
          _ = Real.exp ((N : ℝ) * (-t)) := (Real.exp_nat_mul (-t) N).symm
          _ = Real.exp (-(N : ℝ) * t) := by ring_nf
      have hexp_bound : Real.exp (-(N : ℝ) * t) ≤ (ε / ‖z₀ - zStar‖) ^ 2 := by
        refine (Real.exp_le_exp.mpr (by linarith : -(N : ℝ) * t ≤
          -(2 * Real.log (‖z₀ - zStar‖ / ε)))).trans_eq ?_
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (‖z₀ - zStar‖ / ε) =
            ((2 : ℕ) : ℝ) * Real.log (‖z₀ - zStar‖ / ε) by norm_num,
          Real.exp_nat_mul, Real.exp_log hr_pos, ← inv_pow, inv_div]
      have hz0_ne : ‖z₀ - zStar‖ ≠ 0 := ne_of_gt (lt_trans hε h0)
      refine le_of_sq_le_sq ?_ (le_of_lt hε)
      calc ‖altGdaSeq η η gxTilde gyTilde z₀ N - zStar‖ ^ 2
            ≤ (1 - t) ^ N * ‖z₀ - zStar‖ ^ 2 := hgeom
        _ ≤ Real.exp (-(N : ℝ) * t) * ‖z₀ - zStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg _)
        _ ≤ (ε / ‖z₀ - zStar‖) ^ 2 * ‖z₀ - zStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hexp_bound (sq_nonneg _)
        _ = ε ^ 2 := by field_simp [hz0_ne]

/-! ### Theorem 6: Lower bound on the relative error for Inexact Alt-GDA -/

/-- Shared 1D quadratic saddle point helper: `f(x, y) = (μ / 2) x² + c x y - (μ / 2) y²` is
`μ`-strongly monotone and `L`-Lipschitz whenever `0 ≤ μ`, `0 ≤ L`, and `μ² + c² = L²`. -/
private theorem quad_saddle_isStronglyMonotoneLip {μ L c : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hc2 : μ ^ 2 + c ^ 2 = L ^ 2) :
    IsStronglyMonotoneLipSaddle μ L
      (fun x y ↦ μ / 2 * x ^ 2 + c * x * y - μ / 2 * y ^ 2)
      (fun x y ↦ μ * x + c * y) (fun x y ↦ c * x - μ * y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; rw [show b = 1 - a by linarith]
    have : 0 ≤ 1 - a := by linarith
    have : 0 ≤ μ / 2 * a * (1 - a) * (x₁ - x₂) ^ 2 := by positivity
    linarith [show a * (μ / 2 * x₁ ^ 2 + c * x₁ * y - μ / 2 * y ^ 2) +
        (1 - a) * (μ / 2 * x₂ ^ 2 + c * x₂ * y - μ / 2 * y ^ 2) -
        (μ / 2 * (a * x₁ + (1 - a) * x₂) ^ 2 + c * (a * x₁ + (1 - a) * x₂) * y - μ / 2 * y ^ 2) =
      μ / 2 * a * (1 - a) * (x₁ - x₂) ^ 2 by ring]
  · intro x; refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; rw [show b = 1 - a by linarith]
    have : 0 ≤ 1 - a := by linarith
    have : 0 ≤ μ / 2 * a * (1 - a) * (y₁ - y₂) ^ 2 := by positivity
    linarith [show (μ / 2 * x ^ 2 + c * x * (a * y₁ + (1 - a) * y₂) -
          μ / 2 * (a * y₁ + (1 - a) * y₂) ^ 2) -
        (a * (μ / 2 * x ^ 2 + c * x * y₁ - μ / 2 * y₁ ^ 2) +
         (1 - a) * (μ / 2 * x ^ 2 + c * x * y₂ - μ / 2 * y₂ ^ 2)) =
      μ / 2 * a * (1 - a) * (y₁ - y₂) ^ 2 by ring]
  · intro x y; apply hasFDerivAt_real_innerSL
    have h2 : HasDerivAt (fun x' : ℝ ↦ c * x' * y) (c * y) x := by
      simpa [mul_one] using ((hasDerivAt_id x).const_mul c).mul_const y
    convert (((hasDerivAt_pow 2 x).const_mul (μ / 2)).add h2).sub
      (hasDerivAt_const x (μ / 2 * y ^ 2)) using 1; ring
  · intro x y; apply hasFDerivAt_real_innerSL
    have h2 : HasDerivAt (fun y' : ℝ ↦ c * x * y') (c * x) y := by
      simpa [mul_one] using (hasDerivAt_id y).const_mul (c * x)
    convert ((hasDerivAt_const y (μ / 2 * x ^ 2)).add h2).sub
      ((hasDerivAt_pow 2 y).const_mul (μ / 2)) using 1; ring
  · intro z₀ z₁; rw [WithLp.prod_norm_sq_eq_of_L2, withLp_prod_inner_eq]
    simp only [withLp_prod_sub_fst, withLp_prod_sub_snd, saddleOp_fst, saddleOp_snd,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; linarith
  · intro z₀ z₁; refine le_of_sq_le_sq ?_ (mul_nonneg hL (norm_nonneg _))
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [withLp_prod_sub_fst, withLp_prod_sub_snd, saddleOp_fst, saddleOp_snd,
      Real.norm_eq_abs, sq_abs]
    rw [show (μ * z₁.fst + c * z₁.snd - (μ * z₀.fst + c * z₀.snd)) ^ 2 +
        (-(c * z₁.fst - μ * z₁.snd) - -(c * z₀.fst - μ * z₀.snd)) ^ 2 =
      (μ ^ 2 + c ^ 2) * ((z₁.fst - z₀.fst) ^ 2 + (z₁.snd - z₀.snd) ^ 2) by ring, hc2]

/-- Theorem 6 (`teo:alt_gda_lower_bound_alpha`): for any `0 < μ < L` and `μ / L ≤ α < 1`, there
exists a `1`-dimensional `μ`-strongly monotone, `L`-Lipschitz saddle point problem and an
`α`-relative-error oracle such that for every constant step size `η : ℝ`, there is a non-optimal
starting point `z₀ ≠ zStar` whose Inexact Alt-GDA iterates remain bounded away from `zStar`. -/
theorem altGda_lower_bound_alpha {μ L α : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hα_ge : μ / L ≤ α) (hα_lt : α < 1) :
    ∃ (f : ℝ → ℝ → ℝ) (gx gy gxTilde gyTilde : ℝ → ℝ → ℝ) (zStar : WithLp 2 (ℝ × ℝ)),
      IsStronglyMonotoneLipSaddle μ L f gx gy ∧
      saddleOp gx gy zStar = 0 ∧
      HasPartialRelativeError α gx gy gxTilde gyTilde ∧
      ∀ η : ℝ, ∃ z₀ : WithLp 2 (ℝ × ℝ), z₀ ≠ zStar ∧
        ∃ c₀ : ℝ, 0 < c₀ ∧
          ∀ k : ℕ, c₀ ≤ ‖altGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2 := by
  have hL : 0 < L := lt_trans hμ hμL
  have hL2μ2 : 0 < L ^ 2 - μ ^ 2 := by nlinarith only [hμ, hμL]
  set c : ℝ := Real.sqrt (L ^ 2 - μ ^ 2)
  have hc2 : c ^ 2 = L ^ 2 - μ ^ 2 := Real.sq_sqrt (le_of_lt hL2μ2)
  let f : ℝ → ℝ → ℝ := fun x y ↦ μ / 2 * x ^ 2 + c * x * y - μ / 2 * y ^ 2
  let gx : ℝ → ℝ → ℝ := fun x y ↦ μ * x + c * y; let gy : ℝ → ℝ → ℝ := fun x y ↦ c * x - μ * y
  let gxTilde : ℝ → ℝ → ℝ := fun _ y ↦ c * y; let gyTilde : ℝ → ℝ → ℝ := fun x _ ↦ c * x
  let zStar : WithLp 2 (ℝ × ℝ) := 0
  refine ⟨f, gx, gy, gxTilde, gyTilde, zStar,
    quad_saddle_isStronglyMonotoneLip (le_of_lt hμ) (le_of_lt hL) (by linarith [hc2]),
    ?_, ?_, ?_⟩
  · apply WithLp.ofLp_injective; ext <;> simp [zStar, gx, gy]
  · refine ⟨le_trans (div_nonneg (le_of_lt hμ) (le_of_lt hL)) hα_ge, hα_lt, fun x y ↦ ?_⟩
    simp only [gx, gy, gxTilde, gyTilde, Real.norm_eq_abs, sq_abs]
    rw [show (c * y - (μ * x + c * y)) ^ 2 + (c * x - (c * x - μ * y)) ^ 2 =
        μ ^ 2 * (x ^ 2 + y ^ 2) by ring,
      show (μ * x + c * y) ^ 2 + (c * x - μ * y) ^ 2 = (μ ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2) by ring,
      hc2, show μ ^ 2 + (L ^ 2 - μ ^ 2) = L ^ 2 by ring]
    have hμ2 : μ ^ 2 ≤ α ^ 2 * L ^ 2 := by
      have := pow_le_pow_left₀ (le_of_lt hμ) ((div_le_iff₀ hL).mp hα_ge) 2
      linarith [show (α * L) ^ 2 = α ^ 2 * L ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_right hμ2 (by positivity : 0 ≤ x ^ 2 + y ^ 2)
    linarith [show α ^ 2 * L ^ 2 * (x ^ 2 + y ^ 2) = α ^ 2 * (L ^ 2 * (x ^ 2 + y ^ 2)) by ring]
  · intro η; set t : ℝ := η * c
    have hstep_fst : ∀ z₀ k, (altGdaSeq η η gxTilde gyTilde z₀ (k + 1)).fst =
        (altGdaSeq η η gxTilde gyTilde z₀ k).fst -
          t * (altGdaSeq η η gxTilde gyTilde z₀ k).snd := by
      intro z₀ k; simp only [altGdaSeq_succ_fst, gxTilde, smul_eq_mul, t]; ring
    have hstep_snd : ∀ z₀ k, (altGdaSeq η η gxTilde gyTilde z₀ (k + 1)).snd =
        t * (altGdaSeq η η gxTilde gyTilde z₀ k).fst +
        (1 - t ^ 2) * (altGdaSeq η η gxTilde gyTilde z₀ k).snd := by
      intro z₀ k
      simp only [altGdaSeq_succ_snd, altGdaSeq_succ_fst, gxTilde, gyTilde, smul_eq_mul, t]; ring
    by_cases ht_lt : |t| < 2
    · let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
      refine ⟨z₀, fun h ↦ by have := congrArg WithLp.fst h; simp [z₀, zStar] at this,
        1 / 2, by norm_num, fun k ↦ ?_⟩
      have hinv : ∀ m : ℕ, (altGdaSeq η η gxTilde gyTilde z₀ m).fst ^ 2 -
          t * (altGdaSeq η η gxTilde gyTilde z₀ m).fst * (altGdaSeq η η gxTilde gyTilde z₀ m).snd +
          (altGdaSeq η η gxTilde gyTilde z₀ m).snd ^ 2 = 1 := by
        intro m; induction m with
        | zero => simp [z₀]
        | succ m ih =>
          rw [hstep_fst, hstep_snd]
          set xm := (altGdaSeq η η gxTilde gyTilde z₀ m).fst
          set ym := (altGdaSeq η η gxTilde gyTilde z₀ m).snd
          linarith [show (xm - t * ym) ^ 2 - t * (xm - t * ym) * (t * xm + (1 - t ^ 2) * ym) +
              (t * xm + (1 - t ^ 2) * ym) ^ 2 = xm ^ 2 - t * xm * ym + ym ^ 2 by ring]
      set xk := (altGdaSeq η η gxTilde gyTilde z₀ k).fst
      set yk := (altGdaSeq η η gxTilde gyTilde z₀ k).snd
      have hQ_le : xk ^ 2 - t * xk * yk + yk ^ 2 ≤ 2 * (xk ^ 2 + yk ^ 2) := by
        have h1 : -t * xk * yk ≤ |t| * |xk| * |yk| := by
          have := le_abs_self (-t * xk * yk); rwa [abs_mul, abs_mul, abs_neg] at this
        have h2 : |xk| * |yk| ≤ (xk ^ 2 + yk ^ 2) / 2 := by
          nlinarith only [sq_nonneg (|xk| - |yk|), sq_abs xk, sq_abs yk]
        have := mul_le_mul (le_of_lt ht_lt) h2 (by positivity) (by norm_num); linarith
      have hnorm : ‖altGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2 = xk ^ 2 + yk ^ 2 := by
        simp only [zStar, sub_zero]; rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [xk, yk, Real.norm_eq_abs, sq_abs]
      linarith [hinv k]
    · push Not at ht_lt
      have ht2_ge : 4 ≤ t ^ 2 := by
        have hsq : (2 : ℝ) ^ 2 ≤ t ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht_lt 2
        linarith
      have hdisc_nn : 0 ≤ t ^ 4 - 4 * t ^ 2 := by nlinarith only [ht2_ge, sq_nonneg t]
      set lam : ℝ := (2 - t ^ 2 - Real.sqrt (t ^ 4 - 4 * t ^ 2)) / 2
      have hlam_le : lam ≤ -1 := by
        have := Real.sqrt_nonneg (t ^ 4 - 4 * t ^ 2); dsimp only [lam]; linarith
      have hlam_sq : lam ^ 2 - (2 - t ^ 2) * lam + 1 = 0 := by
        have hsr2 := Real.sq_sqrt hdisc_nn; dsimp only [lam]; nlinarith only [hsr2]
      let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (t, 1 - lam)
      have hiter : ∀ k : ℕ, (altGdaSeq η η gxTilde gyTilde z₀ k).fst = lam ^ k * t ∧
          (altGdaSeq η η gxTilde gyTilde z₀ k).snd = lam ^ k * (1 - lam) := by
        intro k; induction k with
        | zero => simp [z₀]
        | succ k ih =>
          rw [hstep_fst, hstep_snd, ih.1, ih.2]; refine ⟨by ring, ?_⟩
          have h2 : t * (lam ^ k * t) + (1 - t ^ 2) * (lam ^ k * (1 - lam)) -
              lam ^ (k + 1) * (1 - lam) = lam ^ k * (lam ^ 2 - (2 - t ^ 2) * lam + 1) := by ring
          rw [hlam_sq, mul_zero] at h2; linarith
      refine ⟨z₀, fun h ↦ by
          have h1 : t = 0 := by simpa [z₀, zStar] using congrArg WithLp.fst h
          nlinarith only [ht2_ge, h1],
        4, by norm_num, fun k ↦ ?_⟩
      have hnorm : ‖altGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2 =
          (lam ^ 2) ^ k * (t ^ 2 + (1 - lam) ^ 2) := by
        simp only [zStar, sub_zero]; rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [(hiter k).1, (hiter k).2, Real.norm_eq_abs, sq_abs, mul_pow]
        rw [← pow_mul, mul_comm k 2, pow_mul]; ring
      rw [hnorm]
      nlinarith only [one_le_pow₀ (by nlinarith only [hlam_le] : (1 : ℝ) ≤ lam ^ 2) (n := k),
        ht2_ge, sq_nonneg (1 - lam)]

/-- Explicit no-linear-convergence corollary of Theorem 6 (`teo:alt_gda_lower_bound_alpha`):
when `μ / L ≤ α < 1`, there is a `1`-dimensional saddle point problem and `α`-relative-error
oracle for which no constant step size `η : ℝ` achieves linear convergence from all initial
points. -/
theorem altGda_lower_bound_alpha_no_linear_convergence {μ L α : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hα_ge : μ / L ≤ α) (hα_lt : α < 1) :
    ∃ (f : ℝ → ℝ → ℝ) (gx gy gxTilde gyTilde : ℝ → ℝ → ℝ) (zStar : WithLp 2 (ℝ × ℝ)),
      IsStronglyMonotoneLipSaddle μ L f gx gy ∧
      saddleOp gx gy zStar = 0 ∧
      HasPartialRelativeError α gx gy gxTilde gyTilde ∧
      ∀ η : ℝ, ¬ (∀ z₀ : WithLp 2 (ℝ × ℝ),
        ∃ C : ℝ, 0 < C ∧ ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
          ∀ k : ℕ, ‖altGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2 ≤
            C * ρ ^ k * ‖z₀ - zStar‖ ^ 2) := by
  obtain ⟨f, gx, gy, gxTilde, gyTilde, zStar, hf, hopt, hrel, hlb⟩ :=
    altGda_lower_bound_alpha hμ hμL hα_ge hα_lt
  refine ⟨f, gx, gy, gxTilde, gyTilde, zStar, hf, hopt, hrel, fun η hlin ↦ ?_⟩
  obtain ⟨z₀, _, c₀, hc₀, hbound⟩ := hlb η
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hrate⟩ := hlin z₀
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · have h1 := hbound 1; have h2 := hrate 1
    simp only [pow_one, mul_zero, zero_mul] at h2; linarith
  · have h1mρ : 0 < 1 - ρ := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (C * ‖z₀ - zStar‖ ^ 2 * ρ / (c₀ * (1 - ρ)))
    have hbern := one_add_mul_le_pow
      (by linarith [div_nonneg (le_of_lt h1mρ) (le_of_lt hρ_pos)] : (-2 : ℝ) ≤ (1 - ρ) / ρ) k
    rw [show 1 + (1 - ρ) / ρ = ρ⁻¹ by field_simp [ne_of_gt hρ_pos]; ring, inv_pow] at hbern
    have hρk_pos : 0 < ρ ^ k := pow_pos hρ_pos k
    have hρk_le : ρ ^ k * (1 + (k : ℝ) * ((1 - ρ) / ρ)) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hbern (le_of_lt hρk_pos)
      rwa [mul_inv_cancel₀ (ne_of_gt hρk_pos)] at hmul
    have hc_le : c₀ ≤ C * ρ ^ k * ‖z₀ - zStar‖ ^ 2 := le_trans (hbound k) (hrate k)
    have hbig : C * ‖z₀ - zStar‖ ^ 2 < c₀ * (1 + (k : ℝ) * ((1 - ρ) / ρ)) := by
      have hk' := (div_lt_iff₀ (mul_pos hc₀ h1mρ)).mp hk
      have hk'' : C * ‖z₀ - zStar‖ ^ 2 < c₀ * ((k : ℝ) * ((1 - ρ) / ρ)) := by
        rw [show c₀ * ((k : ℝ) * ((1 - ρ) / ρ)) = (k : ℝ) * (c₀ * (1 - ρ)) / ρ by ring]
        exact (lt_div_iff₀ hρ_pos).mpr hk'
      linarith
    have hmul_big := mul_lt_mul_of_pos_left hbig hρk_pos
    have hmul_le := mul_le_mul_of_nonneg_left hρk_le (le_of_lt hc₀)
    linarith [show ρ ^ k * (c₀ * (1 + (k : ℝ) * ((1 - ρ) / ρ))) =
        c₀ * (ρ ^ k * (1 + (k : ℝ) * ((1 - ρ) / ρ))) by ring,
      show ρ ^ k * (C * ‖z₀ - zStar‖ ^ 2) = C * ρ ^ k * ‖z₀ - zStar‖ ^ 2 by ring]

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness for Lemma B.3 and Theorem 5: concrete strongly-monotone Lipschitz saddle
point problem `f(x, y) = x² + x y - y²` on `WithLp 2 (ℝ × ℝ)` with `μ = 2`, `L = √5`, relative
error `α = 1 / 4 ∈ (0, μ / (√2 L))`, saddle point `zStar = 0`, and non-optimal starting point
`z₀ = (1, 0) ≠ zStar`. -/
theorem altGda_nonvacuity_witness :
    ∃ (f : ℝ → ℝ → ℝ) (gx gy gxTilde gyTilde : ℝ → ℝ → ℝ)
      (zStar z₀ : WithLp 2 (ℝ × ℝ)),
      IsStronglyMonotoneLipSaddle 2 (Real.sqrt 5) f gx gy ∧
      saddleOp gx gy zStar = 0 ∧
      HasPartialRelativeError (1 / 4) gx gy gxTilde gyTilde ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < Real.sqrt 5 ∧ (0 : ℝ) < 1 / 4 ∧
      (1 / 4 : ℝ) < 2 / (Real.sqrt 2 * Real.sqrt 5) ∧
      z₀ ≠ zStar := by
  let f : ℝ → ℝ → ℝ := fun x y ↦ (2 : ℝ) / 2 * x ^ 2 + 1 * x * y - (2 : ℝ) / 2 * y ^ 2
  let gx : ℝ → ℝ → ℝ := fun x y ↦ 2 * x + 1 * y
  let gy : ℝ → ℝ → ℝ := fun x y ↦ 1 * x - 2 * y
  let zStar : WithLp 2 (ℝ × ℝ) := 0; let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨f, gx, gy, fun x y ↦ (5 / 4 : ℝ) * gx x y, fun x y ↦ (5 / 4 : ℝ) * gy x y, zStar, z₀,
    quad_saddle_isStronglyMonotoneLip (by norm_num) (Real.sqrt_nonneg 5) (by linarith),
    ?_, ?_, by norm_num, Real.sqrt_pos.mpr (by norm_num), by norm_num, ?_, ?_⟩
  · apply WithLp.ofLp_injective; ext <;> simp [zStar, gx, gy]
  · refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
    simp only [gx, gy, Real.norm_eq_abs, sq_abs]
    linarith [show ((5 / 4 : ℝ) * (2 * x + 1 * y) - (2 * x + 1 * y)) ^ 2 +
        ((5 / 4 : ℝ) * (1 * x - 2 * y) - (1 * x - 2 * y)) ^ 2 =
        (1 / 4 : ℝ) ^ 2 * ((2 * x + 1 * y) ^ 2 + (1 * x - 2 * y) ^ 2) by ring]
  · have hden := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))
    rw [lt_div_iff₀ hden]
    have hsq : ((1 / 4 : ℝ) * (Real.sqrt 2 * Real.sqrt 5)) ^ 2 < 2 ^ 2 := by
      rw [show ((1 / 4 : ℝ) * (Real.sqrt 2 * Real.sqrt 5)) ^ 2 =
          (1 / 16 : ℝ) * (Real.sqrt 2 ^ 2 * Real.sqrt 5 ^ 2) by ring,
        Real.sq_sqrt (by norm_num), hsq5]; norm_num
    nlinarith only [hsq, hden]
  · intro h; have := congrArg WithLp.fst h; simp [z₀, zStar] at this

end Papers.arxiv_2503_06628

end
