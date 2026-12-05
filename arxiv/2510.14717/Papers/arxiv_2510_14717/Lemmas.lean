module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Meterez, Depen Morwani, Jingfeng
   Wu, Costin-Andrei Oncescu, Cengiz Pehlevan, Sham Kakade, "Seesaw: Accelerating Training by
   Balancing Learning Rate and Batch Size Scheduling", arXiv:2510.14717 (v1),
   https://arxiv.org/abs/2510.14717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14717.Defs

/-!
# Contraction Inequalities and Multi-Phase SGD Unrolling Lemmas

This module proves the scalar contraction bounds, inverse-eigenvalue geometric-series estimates,
single-step bounded-risk bounds, block-level noise comparisons, and multi-phase trajectory
comparisons used in the convergence equivalence analysis for mini-batch SGD on noisy linear
regression.

## Main declarations

- `inv_lambda_lower`, `inv_lambda_upper`: upper and lower bounds on
  `λ_i / (1 - (1 - (η / α^k) λ_i)^2)` (`lem:inv_lambda`).
- `contraction_rhs`, `contraction_lhs`, `contraction_rhs_nat`, `contraction_lhs_nat`: two-sided
  comparison of block contraction factors `(1 - η / α_1^k λ_i)^(2 β_2^k)` and
  `(1 - η / α_2^k λ_i)^(2 β_1^k)` under `α_1 β_1 = α_2 β_2` and `α_1 ≤ α_2` (`lem:contractions`).
- `sgdDiagStep_le_of_boundedRisk`, `sgdDiagStep_ge_of_nonneg`: single-step coordinatewise upper and
  lower bounds on the diagonal SGD recursion under bounded risk.
- `iter_sgdDiagStep_le`, `iter_sgdDiagStep_ge`: constant-schedule geometric-series unrolling over
  a block of steps.
- `block_noise_upper`, `block_noise_lower`: regime-uniform comparison of single-block stationary
  noise terms across coupled schedules.
- `runPhases_upper_bound`, `runPhases_lower_bound`: coordinatewise multi-phase trajectory
  comparisons across all phases `0, …, k`.

## Source correspondence

- Appendix A.1 (`arxiv.tex:434-516`): Lemmas `lem:inv_lambda` and `lem:contractions`.
- Appendix A.2 (`arxiv.tex:521-637`): single-step bounded-risk inequality, block geometric-series
  unrolling, and multi-phase upper and lower inductions in the proof of Theorem
  `thm:sgd_bounded_risks`.
-/

public section

namespace Papers.arxiv_2510_14717

open scoped BigOperators

section ScalarBounds

private lemma one_le_pow_of_one_le {a : ℝ} (ha : 1 ≤ a) (k : ℕ) : 1 ≤ a ^ k :=
  one_le_pow₀ ha

private lemma pos_pow_of_one_le {a : ℝ} (ha : 1 ≤ a) (k : ℕ) : 0 < a ^ k :=
  lt_of_lt_of_le zero_lt_one (one_le_pow_of_one_le ha k)

private lemma step_pos_of_pos {eta lam_i alpha : ℝ} (heta : 0 < eta) (hlam : 0 < lam_i)
    (halpha : 1 ≤ alpha) (k : ℕ) :
    0 < (eta / alpha ^ k) * lam_i :=
  mul_pos (div_pos heta (pos_pow_of_one_le halpha k)) hlam

private lemma step_le_base {eta lam_i alpha : ℝ} (heta : 0 < eta) (hlam : 0 < lam_i)
    (halpha : 1 ≤ alpha) (k : ℕ) :
    (eta / alpha ^ k) * lam_i ≤ eta * lam_i :=
  mul_le_mul_of_nonneg_right (div_le_self heta.le (one_le_pow_of_one_le halpha k)) hlam.le

private lemma inv_quad_upper {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 / (1 - (1 - u) ^ 2) ≤ 1 / u := by
  have hden_eq : 1 - (1 - u) ^ 2 = u * (2 - u) := by ring
  have hden_pos : 0 < 1 - (1 - u) ^ 2 := by rw [hden_eq]; nlinarith
  rw [div_le_div_iff₀ hden_pos hu0, hden_eq]
  nlinarith

private lemma inv_quad_lower {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 / (2 * u) ≤ 1 / (1 - (1 - u) ^ 2) := by
  have hden_eq : 1 - (1 - u) ^ 2 = u * (2 - u) := by ring
  have hden_pos : 0 < 1 - (1 - u) ^ 2 := by rw [hden_eq]; nlinarith
  rw [div_le_div_iff₀ (by positivity) hden_pos, hden_eq]
  nlinarith

/-- Lower bound `(α^k) / (2 η) ≤ λ_i / (1 - (1 - (η / α^k) λ_i)^2)` (`lem:inv_lambda`). -/
theorem inv_lambda_lower {eta lam_i alpha : ℝ} (heta : 0 < eta) (hlam : 0 < lam_i)
    (hstep : eta * lam_i ≤ 0.01) (halpha : 1 ≤ alpha) (k : ℕ) :
    (alpha ^ k) / (2 * eta) ≤ lam_i / (1 - (1 - (eta / alpha ^ k) * lam_i) ^ 2) := by
  set u := (eta / alpha ^ k) * lam_i
  have hu_pos : 0 < u := step_pos_of_pos heta hlam halpha k
  have hu_le : u ≤ 1 := by linarith [step_le_base heta hlam halpha k]
  have hak_pos : 0 < alpha ^ k := pos_pow_of_one_le halpha k
  have hq := mul_le_mul_of_nonneg_left (inv_quad_lower hu_pos hu_le) hlam.le
  have hlhs : lam_i * (1 / (2 * u)) = (alpha ^ k) / (2 * eta) := by dsimp [u]; field_simp
  have hrhs : lam_i * (1 / (1 - (1 - u) ^ 2)) = lam_i / (1 - (1 - u) ^ 2) := by ring
  linarith

/-- Upper bound `λ_i / (1 - (1 - (η / α^k) λ_i)^2) ≤ (α^k) / η` (`lem:inv_lambda`). -/
theorem inv_lambda_upper {eta lam_i alpha : ℝ} (heta : 0 < eta) (hlam : 0 < lam_i)
    (hstep : eta * lam_i ≤ 0.01) (halpha : 1 ≤ alpha) (k : ℕ) :
    lam_i / (1 - (1 - (eta / alpha ^ k) * lam_i) ^ 2) ≤ (alpha ^ k) / eta := by
  set u := (eta / alpha ^ k) * lam_i
  have hu_pos : 0 < u := step_pos_of_pos heta hlam halpha k
  have hu_le : u ≤ 1 := by linarith [step_le_base heta hlam halpha k]
  have hak_pos : 0 < alpha ^ k := pos_pow_of_one_le halpha k
  have hq := mul_le_mul_of_nonneg_left (inv_quad_upper hu_pos hu_le) hlam.le
  have hlhs : lam_i * (1 / (1 - (1 - u) ^ 2)) = lam_i / (1 - (1 - u) ^ 2) := by ring
  have hrhs : lam_i * (1 / u) = (alpha ^ k) / eta := by dsimp [u]; field_simp
  linarith

private lemma mul_log_one_sub_div_mono {x y1 y2 : ℝ} (hx : 0 < x) (hy1 : x < y1)
    (hy12 : y1 ≤ y2) :
    y1 * Real.log (1 - x / y1) ≤ y2 * Real.log (1 - x / y2) := by
  have hy1_pos : 0 < y1 := lt_trans hx hy1
  have hy2_pos : 0 < y2 := lt_of_lt_of_le hy1_pos hy12
  set u := x / y1
  set v := x / y2
  have hu_pos : 0 < u := div_pos hx hy1_pos
  have hv_pos : 0 < v := div_pos hx hy2_pos
  have hu_lt_one : u < 1 := (div_lt_one hy1_pos).mpr hy1
  have hv_le_u : v ≤ u := div_le_div_of_nonneg_left hx.le hy1_pos hy12
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt_one
  have h1v_pos : 0 < 1 - v := sub_pos.mpr (lt_of_le_of_lt hv_le_u hu_lt_one)
  set w := (u - v) / (1 - v)
  have h1w_eq : 1 - w = (1 - u) / (1 - v) := by dsimp [w]; field_simp; ring
  have h1w_pos : 0 < 1 - w := by rw [h1w_eq]; exact div_pos h1u_pos h1v_pos
  have h1u_prod : 1 - u = (1 - v) * (1 - w) := by rw [h1w_eq]; field_simp
  have hlog_u : Real.log (1 - u) = Real.log (1 - v) + Real.log (1 - w) := by
    rw [h1u_prod, Real.log_mul h1v_pos.ne' h1w_pos.ne']
  have hlog_w : Real.log (1 - w) ≤ -w := by linarith [Real.log_le_sub_one_of_pos h1w_pos]
  have hlog_v_lower : -v / (1 - v) ≤ Real.log (1 - v) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1v_pos
    have h2 : 1 - (1 - v)⁻¹ = -v / (1 - v) := by field_simp; ring
    linarith
  have h_scaled : -w ≤ ((u - v) / v) * Real.log (1 - v) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_v_lower
      (div_nonneg (sub_nonneg.mpr hv_le_u) hv_pos.le)
    have hid : ((u - v) / v) * (-v / (1 - v)) = -w := by dsimp [w]; field_simp
    linarith
  have hlog_comb : Real.log (1 - u) ≤ (u / v) * Real.log (1 - v) := by
    have hid : Real.log (1 - v) + ((u - v) / v) * Real.log (1 - v) =
        (u / v) * Real.log (1 - v) := by field_simp; ring
    linarith
  have hy1_eq : y1 = x / u := by dsimp [u]; field_simp
  have hy2_eq : y2 = x / v := by dsimp [v]; field_simp
  rw [hy1_eq, hy2_eq]
  have hdiv_u := div_le_div_of_nonneg_right hlog_comb hu_pos.le
  have hcancel : (u / v) * Real.log (1 - v) / u = Real.log (1 - v) / v := by field_simp
  rw [hcancel] at hdiv_u
  simpa only [div_mul_eq_mul_div, mul_comm x] using mul_le_mul_of_nonneg_left hdiv_u hx.le

private lemma quad_lower_le_log_one_sub {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 0.01) :
    -b - (3 / 5) * b ^ 2 ≤ Real.log (1 - b) := by
  have h1b_pos : 0 < 1 - b := by linarith
  set u := b + (3 / 5) * b ^ 2
  have hu_nonneg : 0 ≤ u := by positivity
  have hexp := Real.sum_le_exp_of_nonneg hu_nonneg 3
  norm_num [Finset.sum_range_succ] at hexp
  have hpoly : 1 ≤ (1 - b) * (1 + u + u ^ 2 / 2) := by
    dsimp [u]; nlinarith [sq_nonneg b, sq_nonneg (b ^ 2)]
  have hprod : 1 ≤ (1 - b) * Real.exp u :=
    le_trans hpoly (mul_le_mul_of_nonneg_left hexp h1b_pos.le)
  have hexp_neg : Real.exp (-u) ≤ 1 - b := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos u) h1b_pos]
    exact (inv_le_iff_one_le_mul₀' h1b_pos).mpr hprod
  have hlog := (Real.le_log_iff_exp_le h1b_pos).mpr hexp_neg
  have hu_neg : -u = -b - (3 / 5) * b ^ 2 := by dsimp [u]; ring
  rwa [hu_neg] at hlog

/-- Right-hand contraction comparison
`(1 - η / α_1^k λ_i)^(2 β_2^k) ≤ (1 - η / α_2^k λ_i)^(2 β_1^k)` (`lem:contractions`). -/
theorem contraction_rhs {eta lam_i alpha1 alpha2 beta1 beta2 : ℝ}
    (heta : 0 < eta) (hlam : 0 < lam_i) (hstep : eta * lam_i ≤ 0.01)
    (halpha1 : 1 ≤ alpha1) (halpha2 : 1 ≤ alpha2) (hbeta1 : 1 ≤ beta1)
    (hbal : alpha1 * beta1 = alpha2 * beta2) (halpha_le : alpha1 ≤ alpha2) (k : ℕ) :
    ((1 - eta / alpha1 ^ k * lam_i) ^ (2 * beta2 ^ k : ℝ)) ≤
      ((1 - eta / alpha2 ^ k * lam_i) ^ (2 * beta1 ^ k : ℝ)) := by
  set x := eta * lam_i
  set y1 := alpha1 ^ k
  set y2 := alpha2 ^ k
  have hx_pos : 0 < x := mul_pos heta hlam
  have hy1_ge : 1 ≤ y1 := one_le_pow_of_one_le halpha1 k
  have hy2_ge : 1 ≤ y2 := one_le_pow_of_one_le halpha2 k
  have hy12 : y1 ≤ y2 := pow_le_pow_left₀ (by linarith) halpha_le k
  have hy2_pos : 0 < y2 := by linarith
  have hb1k_pos : 0 < beta1 ^ k := pos_pow_of_one_le hbeta1 k
  have hbase1_eq : 1 - eta / alpha1 ^ k * lam_i = 1 - x / y1 := by dsimp [x, y1]; ring
  have hbase2_eq : 1 - eta / alpha2 ^ k * lam_i = 1 - x / y2 := by dsimp [x, y2]; ring
  have hbase1_pos : 0 < 1 - x / y1 := by
    have : x / y1 ≤ 0.01 := le_trans (div_le_self hx_pos.le hy1_ge) hstep; linarith
  have hbase2_pos : 0 < 1 - x / y2 := by
    have : x / y2 ≤ 0.01 := le_trans (div_le_self hx_pos.le hy2_ge) hstep; linarith
  rw [hbase1_eq, hbase2_eq, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hbase1_pos _)
    (Real.rpow_pos_of_pos hbase2_pos _), Real.log_rpow hbase1_pos, Real.log_rpow hbase2_pos]
  have hbal_k : y1 * beta1 ^ k = y2 * beta2 ^ k := by
    dsimp [y1, y2]; rw [← mul_pow, ← mul_pow, hbal]
  have hscaled := mul_le_mul_of_nonneg_left
    (mul_log_one_sub_div_mono hx_pos (by linarith) hy12)
    (div_pos (by positivity : 0 < 2 * beta1 ^ k) hy2_pos).le
  have hlhs_id : ((2 * beta1 ^ k) / y2) * (y1 * Real.log (1 - x / y1)) =
      (2 * beta2 ^ k) * Real.log (1 - x / y1) := by
    calc
      ((2 * beta1 ^ k) / y2) * (y1 * Real.log (1 - x / y1))
        = (2 * (y1 * beta1 ^ k) / y2) * Real.log (1 - x / y1) := by ring
      _ = (2 * (y2 * beta2 ^ k) / y2) * Real.log (1 - x / y1) := by rw [hbal_k]
      _ = (2 * beta2 ^ k) * Real.log (1 - x / y1) := by field_simp
  have hrhs_id : ((2 * beta1 ^ k) / y2) * (y2 * Real.log (1 - x / y2)) =
      (2 * beta1 ^ k) * Real.log (1 - x / y2) := by field_simp
  linarith

/-- Left-hand contraction comparison
`(1 - 1.01 η / α_2^k λ_i)^(2 β_1^k) ≤ (1 - η / α_1^k λ_i)^(2 β_2^k)` (`lem:contractions`). -/
theorem contraction_lhs {eta lam_i alpha1 alpha2 beta1 beta2 : ℝ}
    (heta : 0 < eta) (hlam : 0 < lam_i) (hstep : eta * lam_i ≤ 0.01)
    (halpha1 : 1 ≤ alpha1) (halpha2 : 1 ≤ alpha2) (hbeta1 : 1 ≤ beta1)
    (hbal : alpha1 * beta1 = alpha2 * beta2) (halpha_le : alpha1 ≤ alpha2) (k : ℕ) :
    ((1 - 1.01 * eta / alpha2 ^ k * lam_i) ^ (2 * beta1 ^ k : ℝ)) ≤
      ((1 - eta / alpha1 ^ k * lam_i) ^ (2 * beta2 ^ k : ℝ)) := by
  set x := eta * lam_i
  set y1 := alpha1 ^ k
  set y2 := alpha2 ^ k
  have hx_pos : 0 < x := mul_pos heta hlam
  have hy1_ge : 1 ≤ y1 := one_le_pow_of_one_le halpha1 k
  have hy12 : y1 ≤ y2 := pow_le_pow_left₀ (by linarith) halpha_le k
  have hy2_ge : 1 ≤ y2 := le_trans hy1_ge hy12
  have hy1_pos : 0 < y1 := by linarith
  have hy2_pos : 0 < y2 := lt_of_lt_of_le zero_lt_one (one_le_pow_of_one_le halpha2 k)
  have hb1k_pos : 0 < beta1 ^ k := pos_pow_of_one_le hbeta1 k
  have hbase1_eq : 1 - eta / alpha1 ^ k * lam_i = 1 - x / y1 := by dsimp [x, y1]; ring
  have hbase2_eq : 1 - 1.01 * eta / alpha2 ^ k * lam_i = 1 - 1.01 * x / y2 := by dsimp [x, y2]; ring
  have hbase1_pos : 0 < 1 - x / y1 := by
    have : x / y1 ≤ 0.01 := le_trans (div_le_self hx_pos.le hy1_ge) hstep; linarith
  have hbase2_pos : 0 < 1 - 1.01 * x / y2 := by
    have : 1.01 * x / y2 ≤ 1.01 * x := div_le_self (by positivity) hy2_ge; linarith
  rw [hbase1_eq, hbase2_eq, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hbase2_pos _)
    (Real.rpow_pos_of_pos hbase1_pos _), Real.log_rpow hbase2_pos, Real.log_rpow hbase1_pos]
  have hbal_k : y1 * beta1 ^ k = y2 * beta2 ^ k := by
    dsimp [y1, y2]; rw [← mul_pow, ← mul_pow, hbal]
  have hlog2 : y2 * Real.log (1 - 1.01 * x / y2) ≤ -1.01 * x := by
    have h1 : Real.log (1 - 1.01 * x / y2) ≤ -(1.01 * x / y2) := by
      linarith [Real.log_le_sub_one_of_pos hbase2_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 hy2_pos.le
    have h3 : y2 * -(1.01 * x / y2) = -1.01 * x := by field_simp
    linarith
  have hlog1 : -x - (3 / 5) * x ^ 2 ≤ y1 * Real.log (1 - x / y1) := by
    set b := x / y1
    have hb1 : b ≤ 0.01 := le_trans (div_le_self hx_pos.le hy1_ge) hstep
    have hmul := mul_le_mul_of_nonneg_left
      (quad_lower_le_log_one_sub (div_nonneg hx_pos.le hy1_pos.le) hb1) hy1_pos.le
    have hid : y1 * (-b - (3 / 5) * b ^ 2) = -x - (3 / 5) * x ^ 2 / y1 := by dsimp [b]; field_simp
    have hy1_div : (3 / 5) * x ^ 2 / y1 ≤ (3 / 5) * x ^ 2 := div_le_self (by positivity) hy1_ge
    linarith
  have hcmp : y2 * Real.log (1 - 1.01 * x / y2) ≤ y1 * Real.log (1 - x / y1) := by nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hcmp
    (div_pos (by positivity : 0 < 2 * beta1 ^ k) hy2_pos).le
  have hlhs_id : ((2 * beta1 ^ k) / y2) * (y2 * Real.log (1 - 1.01 * x / y2)) =
      (2 * beta1 ^ k) * Real.log (1 - 1.01 * x / y2) := by field_simp
  have hrhs_id : ((2 * beta1 ^ k) / y2) * (y1 * Real.log (1 - x / y1)) =
      (2 * beta2 ^ k) * Real.log (1 - x / y1) := by
    calc
      ((2 * beta1 ^ k) / y2) * (y1 * Real.log (1 - x / y1))
        = (2 * (y1 * beta1 ^ k) / y2) * Real.log (1 - x / y1) := by ring
      _ = (2 * (y2 * beta2 ^ k) / y2) * Real.log (1 - x / y1) := by rw [hbal_k]
      _ = (2 * beta2 ^ k) * Real.log (1 - x / y1) := by field_simp
  linarith

/-- Natural-number exponent specialization of `contraction_rhs`. -/
theorem contraction_rhs_nat {eta lam_i alpha1 alpha2 : ℝ} {b1 b2 : ℕ}
    (heta : 0 < eta) (hlam : 0 < lam_i) (hstep : eta * lam_i ≤ 0.01)
    (halpha1 : 1 ≤ alpha1) (halpha2 : 1 ≤ alpha2) (hb1 : 1 ≤ b1)
    (hbal : alpha1 * (b1 : ℝ) = alpha2 * (b2 : ℝ)) (halpha_le : alpha1 ≤ alpha2) (k : ℕ) :
    (1 - eta / alpha1 ^ k * lam_i) ^ (2 * b2 ^ k) ≤
      (1 - eta / alpha2 ^ k * lam_i) ^ (2 * b1 ^ k) := by
  have hb1r : (1 : ℝ) ≤ (b1 : ℝ) := Nat.one_le_cast.mpr hb1
  have h := contraction_rhs heta hlam hstep halpha1 halpha2 hb1r hbal halpha_le k
  rw [← Real.rpow_natCast, ← Real.rpow_natCast] at h
  norm_cast at h

/-- Natural-number exponent specialization of `contraction_lhs`. -/
theorem contraction_lhs_nat {eta lam_i alpha1 alpha2 : ℝ} {b1 b2 : ℕ}
    (heta : 0 < eta) (hlam : 0 < lam_i) (hstep : eta * lam_i ≤ 0.01)
    (halpha1 : 1 ≤ alpha1) (halpha2 : 1 ≤ alpha2) (hb1 : 1 ≤ b1)
    (hbal : alpha1 * (b1 : ℝ) = alpha2 * (b2 : ℝ)) (halpha_le : alpha1 ≤ alpha2) (k : ℕ) :
    (1 - 1.01 * eta / alpha2 ^ k * lam_i) ^ (2 * b1 ^ k) ≤
      (1 - eta / alpha1 ^ k * lam_i) ^ (2 * b2 ^ k) := by
  have hb1r : (1 : ℝ) ≤ (b1 : ℝ) := Nat.one_le_cast.mpr hb1
  have h := contraction_lhs heta hlam hstep halpha1 halpha2 hb1r hbal halpha_le k
  rw [← Real.rpow_natCast, ← Real.rpow_natCast] at h
  norm_cast at h

end ScalarBounds

section SingleStepAndBlock

variable {ι : Type*} [Fintype ι]

/-- Single-step coordinatewise upper bound on `sgdDiagStep` under the bounded-risk condition
`excessRiskDiag lam m + sigmaSq / 2 ≤ c * sigmaSq`. -/
theorem sgdDiagStep_le_of_boundedRisk {lam m : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hm : ∀ j, 0 ≤ m j) {sigmaSq eta_k B_k c : ℝ} (hsigma : 0 ≤ sigmaSq) (hB : 0 < B_k)
    (hrisk : excessRiskDiag lam m + sigmaSq / 2 ≤ c * sigmaSq) (i : ι) :
    sgdDiagStep lam sigmaSq eta_k B_k m i ≤
      (1 - eta_k * lam i) ^ 2 * m i + (1 + 4 * c) * (eta_k ^ 2 * sigmaSq / B_k) * lam i := by
  rw [sgdDiagStep_apply, sgdDiagOperator_apply, excessRiskDiag_def] at *
  have hsum_sigma : ∑ j, lam j * m j + sigmaSq ≤ 2 * c * sigmaSq := by linarith
  have hsum_le : ∑ j, lam j * m j ≤ 2 * c * sigmaSq := by linarith
  have hterm_le : lam i * m i ≤ 2 * c * sigmaSq :=
    le_trans (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hlam j) (hm j)) (Finset.mem_univ i))
      hsum_le
  have hdecomp :
      (1 - 2 * eta_k * lam i + eta_k ^ 2 * (1 + 1 / B_k) * lam i ^ 2) * m i +
          (eta_k ^ 2 / B_k) * (∑ j, lam j * m j) * lam i +
          (eta_k ^ 2 * sigmaSq / B_k) * lam i =
        (1 - eta_k * lam i) ^ 2 * m i +
          ((eta_k ^ 2 / B_k) * lam i) * (lam i * m i + ∑ j, lam j * m j + sigmaSq) := by ring
  rw [hdecomp]
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : lam i * m i + ∑ j, lam j * m j + sigmaSq ≤ (1 + 4 * c) * sigmaSq)
    (mul_nonneg (div_nonneg (sq_nonneg eta_k) hB.le) (hlam i))
  calc
    (1 - eta_k * lam i) ^ 2 * m i +
        ((eta_k ^ 2 / B_k) * lam i) * (lam i * m i + ∑ j, lam j * m j + sigmaSq)
      ≤ (1 - eta_k * lam i) ^ 2 * m i +
          ((eta_k ^ 2 / B_k) * lam i) * ((1 + 4 * c) * sigmaSq) := by linarith
    _ = (1 - eta_k * lam i) ^ 2 * m i +
          (1 + 4 * c) * (eta_k ^ 2 * sigmaSq / B_k) * lam i := by ring

/-- Single-step coordinatewise lower bound on `sgdDiagStep` for nonnegative iterates. -/
theorem sgdDiagStep_ge_of_nonneg {lam m : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hm : ∀ j, 0 ≤ m j)
    {sigmaSq eta_k B_k : ℝ} (hB : 0 < B_k) (i : ι) :
    (1 - eta_k * lam i) ^ 2 * m i + (eta_k ^ 2 * sigmaSq / B_k) * lam i ≤
      sgdDiagStep lam sigmaSq eta_k B_k m i := by
  rw [sgdDiagStep_apply, sgdDiagOperator_apply]
  have hdecomp :
      (1 - 2 * eta_k * lam i + eta_k ^ 2 * (1 + 1 / B_k) * lam i ^ 2) * m i +
          (eta_k ^ 2 / B_k) * (∑ j, lam j * m j) * lam i +
          (eta_k ^ 2 * sigmaSq / B_k) * lam i =
        (1 - eta_k * lam i) ^ 2 * m i + (eta_k ^ 2 * sigmaSq / B_k) * lam i +
          (eta_k ^ 2 / B_k) * (lam i * m i + ∑ j, lam j * m j) * lam i := by ring
  rw [hdecomp]
  have hextra : 0 ≤ (eta_k ^ 2 / B_k) * (lam i * m i + ∑ j, lam j * m j) * lam i :=
    mul_nonneg
      (mul_nonneg (div_nonneg (sq_nonneg _) hB.le)
        (add_nonneg (mul_nonneg (hlam i) (hm i))
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (hm j))))
      (hlam i)
  linarith

private lemma iterate_sgdDiagStep_nonneg {lam m : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hm : ∀ j, 0 ≤ m j) {sigmaSq eta_k B_k : ℝ} (hsigma : 0 ≤ sigmaSq) (hB : 0 < B_k)
    (t : ℕ) (i : ι) :
    0 ≤ ((sgdDiagStep lam sigmaSq eta_k B_k)^[t] m) i := by
  induction t generalizing m with
  | zero => exact hm i
  | succ t ih =>
      rw [Function.iterate_succ_apply]
      exact ih (fun j ↦ sgdDiagStep_nonneg hlam hm hsigma hB j)

private lemma scalar_iter_le {q d : ℝ} (hq : 0 ≤ q) :
    ∀ (t : ℕ) (x : ℕ → ℝ), (∀ j < t, x (j + 1) ≤ q * x j + d) →
      x t ≤ q ^ t * x 0 + d * ∑ j ∈ Finset.range t, q ^ j
  | 0, x, _ => by simp
  | t + 1, x, hstep => by
      have ih := scalar_iter_le hq t x (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
      have ht := hstep t (Nat.lt_succ_self t)
      have hmul := mul_le_mul_of_nonneg_left ih hq
      rw [Finset.sum_range_succ']
      calc
        x (t + 1) ≤ q * x t + d := ht
        _ ≤ q * (q ^ t * x 0 + d * ∑ j ∈ Finset.range t, q ^ j) + d := by linarith
        _ = q ^ (t + 1) * x 0 + d * (∑ j ∈ Finset.range t, q ^ (j + 1) + 1) := by
            have hsum : q * (d * ∑ j ∈ Finset.range t, q ^ j) =
                d * ∑ j ∈ Finset.range t, q ^ (j + 1) := by
              rw [← mul_assoc, mul_comm q d, mul_assoc, Finset.mul_sum]
              exact congrArg (d * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
            linarith [show q * (q ^ t * x 0) = q ^ (t + 1) * x 0 by ring]

private lemma scalar_iter_ge {q d : ℝ} (hq : 0 ≤ q) :
    ∀ (t : ℕ) (x : ℕ → ℝ), (∀ j < t, q * x j + d ≤ x (j + 1)) →
      q ^ t * x 0 + d * ∑ j ∈ Finset.range t, q ^ j ≤ x t
  | 0, x, _ => by simp
  | t + 1, x, hstep => by
      have ih := scalar_iter_ge hq t x (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
      have ht := hstep t (Nat.lt_succ_self t)
      have hmul := mul_le_mul_of_nonneg_left ih hq
      rw [Finset.sum_range_succ']
      calc
        q ^ (t + 1) * x 0 + d * (∑ j ∈ Finset.range t, q ^ (j + 1) + 1)
          = q * (q ^ t * x 0 + d * ∑ j ∈ Finset.range t, q ^ j) + d := by
            have hsum : q * (d * ∑ j ∈ Finset.range t, q ^ j) =
                d * ∑ j ∈ Finset.range t, q ^ (j + 1) := by
              rw [← mul_assoc, mul_comm q d, mul_assoc, Finset.mul_sum]
              exact congrArg (d * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
            linarith [show q * (q ^ t * x 0) = q ^ (t + 1) * x 0 by ring]
        _ ≤ q * x t + d := by linarith
        _ ≤ x (t + 1) := ht

private lemma geom_sum_one_sub_sq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((1 - u) ^ 2) ^ j =
      (1 - (1 - u) ^ (2 * n)) / (1 - (1 - u) ^ 2) := by
  have hden : 0 < 1 - (1 - u) ^ 2 := by
    have : 1 - (1 - u) ^ 2 = u * (2 - u) := by ring
    rw [this]; nlinarith
  have hne : (1 - u) ^ 2 ≠ 1 := by nlinarith
  rw [geom_sum_eq hne, ← pow_mul, div_eq_div_iff (sub_ne_zero.mpr hne) hden.ne']
  ring

/-- Constant-schedule geometric-series upper bound over `n` steps under `PhaseBoundedRisk`. -/
theorem iter_sgdDiagStep_le {lam m : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) {i : ι} (hlami : 0 < lam i)
    (hm : ∀ j, 0 ≤ m j) {sigmaSq eta_k B_k c : ℝ} (hsigma : 0 ≤ sigmaSq) (heta : 0 < eta_k)
    (hB : 0 < B_k) (hstep : eta_k * lam i < 1) (n : ℕ)
    (hrisk : PhaseBoundedRisk lam sigmaSq eta_k B_k n m c) :
    ((sgdDiagStep lam sigmaSq eta_k B_k)^[n] m) i ≤
      (1 - eta_k * lam i) ^ (2 * n) * m i +
        (1 + 4 * c) * (eta_k ^ 2 * sigmaSq / B_k) *
          (lam i / (1 - (1 - eta_k * lam i) ^ 2)) * (1 - (1 - eta_k * lam i) ^ (2 * n)) := by
  set q := (1 - eta_k * lam i) ^ 2
  set d := (1 + 4 * c) * (eta_k ^ 2 * sigmaSq / B_k) * lam i
  have hrec := scalar_iter_le (sq_nonneg _) n
    (fun j ↦ ((sgdDiagStep lam sigmaSq eta_k B_k)^[j] m) i)
    (fun j hj ↦ by
      rw [Function.iterate_succ_apply']
      exact sgdDiagStep_le_of_boundedRisk hlam (iterate_sgdDiagStep_nonneg hlam hm hsigma hB j)
        hsigma hB (hrisk j hj) i)
  simp only [Function.iterate_zero_apply] at hrec
  rw [← pow_mul, geom_sum_one_sub_sq (mul_pos heta hlami) hstep n] at hrec
  have halg : d * ((1 - (1 - eta_k * lam i) ^ (2 * n)) / (1 - (1 - eta_k * lam i) ^ 2)) =
      (1 + 4 * c) * (eta_k ^ 2 * sigmaSq / B_k) *
        (lam i / (1 - (1 - eta_k * lam i) ^ 2)) * (1 - (1 - eta_k * lam i) ^ (2 * n)) := by
    dsimp [d]; ring
  linarith

/-- Constant-schedule geometric-series lower bound over `n` steps for nonnegative iterates. -/
theorem iter_sgdDiagStep_ge {lam m : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) {i : ι} (hlami : 0 < lam i)
    (hm : ∀ j, 0 ≤ m j) {sigmaSq eta_k B_k : ℝ} (hsigma : 0 ≤ sigmaSq) (heta : 0 < eta_k)
    (hB : 0 < B_k) (hstep : eta_k * lam i < 1) (n : ℕ) :
    (1 - eta_k * lam i) ^ (2 * n) * m i +
        (eta_k ^ 2 * sigmaSq / B_k) *
          (lam i / (1 - (1 - eta_k * lam i) ^ 2)) * (1 - (1 - eta_k * lam i) ^ (2 * n)) ≤
      ((sgdDiagStep lam sigmaSq eta_k B_k)^[n] m) i := by
  set q := (1 - eta_k * lam i) ^ 2
  set d := (eta_k ^ 2 * sigmaSq / B_k) * lam i
  have hrec := scalar_iter_ge (sq_nonneg _) n
    (fun j ↦ ((sgdDiagStep lam sigmaSq eta_k B_k)^[j] m) i)
    (fun j _ ↦ by
      rw [Function.iterate_succ_apply']
      exact sgdDiagStep_ge_of_nonneg hlam (iterate_sgdDiagStep_nonneg hlam hm hsigma hB j) hB i)
  simp only [Function.iterate_zero_apply] at hrec
  rw [← pow_mul, geom_sum_one_sub_sq (mul_pos heta hlami) hstep n] at hrec
  have halg : d * ((1 - (1 - eta_k * lam i) ^ (2 * n)) / (1 - (1 - eta_k * lam i) ^ 2)) =
      (eta_k ^ 2 * sigmaSq / B_k) *
        (lam i / (1 - (1 - eta_k * lam i) ^ 2)) * (1 - (1 - eta_k * lam i) ^ (2 * n)) := by
    dsimp [d]; ring
  linarith

private lemma one_sub_scaled_pow_le_two_mul {v : ℝ} (hv0 : 0 ≤ v) (hv1 : 1.01 * v ≤ 1) (N : ℕ) :
    1 - (1 - 1.01 * v) ^ N ≤ 2 * (1 - (1 - v) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h1 : 0 ≤ 1 - 1.01 * v := by linarith
      have hpow := pow_le_pow_left₀ h1 (by linarith : 1 - 1.01 * v ≤ 1 - v) N
      have hpow_nn := pow_nonneg h1 N
      rw [pow_succ, pow_succ]
      nlinarith

/-- Regime-uniform upper comparison of single-block stationary noise terms between `(α_1, b_1)`
and `(α_2, b_2)` (`block_noise_upper`). -/
theorem block_noise_upper {sigmaSq eta B lam_i alpha1 alpha2 : ℝ} {b1 b2 : ℕ}
    (hsigma : 0 ≤ sigmaSq) (heta : 0 < eta) (hB : 0 < B) (hlam : 0 < lam_i)
    (hstep : eta * lam_i ≤ 0.01) (halpha1 : 1 ≤ alpha1) (halpha2 : 1 ≤ alpha2)
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hbal : alpha1 * (b1 : ℝ) = alpha2 * (b2 : ℝ)) (halpha_le : alpha1 ≤ alpha2) (k : ℕ) :
    ((eta / alpha1 ^ k) ^ 2 * sigmaSq / (B * (b1 : ℝ) ^ k)) *
        (lam_i / (1 - (1 - (eta / alpha1 ^ k) * lam_i) ^ 2)) *
        (1 - (1 - (eta / alpha1 ^ k) * lam_i) ^ (2 * b2 ^ k)) ≤
      4 * (((eta / alpha2 ^ k) ^ 2 * sigmaSq / (B * (b2 : ℝ) ^ k)) *
        (lam_i / (1 - (1 - (eta / alpha2 ^ k) * lam_i) ^ 2)) *
        (1 - (1 - (eta / alpha2 ^ k) * lam_i) ^ (2 * b1 ^ k))) := by
  have hb1r : (1 : ℝ) ≤ (b1 : ℝ) := Nat.one_le_cast.mpr hb1
  have hb2r : (1 : ℝ) ≤ (b2 : ℝ) := Nat.one_le_cast.mpr hb2
  have ha1k : 0 < alpha1 ^ k := pos_pow_of_one_le halpha1 k
  have ha2k : 0 < alpha2 ^ k := pos_pow_of_one_le halpha2 k
  have hb1k : 0 < (b1 : ℝ) ^ k := pos_pow_of_one_le hb1r k
  have hb2k : 0 < (b2 : ℝ) ^ k := pos_pow_of_one_le hb2r k
  have hinv1 := inv_lambda_upper heta hlam hstep halpha1 k
  have hinv2 := inv_lambda_lower heta hlam hstep halpha2 k
  have hcon_lhs := contraction_lhs_nat heta hlam hstep halpha1 halpha2 hb1 hbal halpha_le k
  have hu2_pos : 0 < (eta / alpha2 ^ k) * lam_i := step_pos_of_pos heta hlam halpha2 k
  have hu2_le : (eta / alpha2 ^ k) * lam_i ≤ 0.01 :=
    le_trans (step_le_base heta hlam halpha2 k) hstep
  have hbern := one_sub_scaled_pow_le_two_mul hu2_pos.le (by linarith) (2 * b1 ^ k)
  have h1u1_nn : 0 ≤ 1 - (1 - (eta / alpha1 ^ k) * lam_i) ^ (2 * b2 ^ k) := by
    have := step_pos_of_pos heta hlam halpha1 k
    have := le_trans (step_le_base heta hlam halpha1 k) hstep
    linarith [pow_le_one₀ (by linarith : 0 ≤ 1 - (eta / alpha1 ^ k) * lam_i)
      (by linarith : 1 - (eta / alpha1 ^ k) * lam_i ≤ 1) (n := 2 * b2 ^ k)]
  have h1u2_nn : 0 ≤ 1 - (1 - (eta / alpha2 ^ k) * lam_i) ^ (2 * b1 ^ k) := by
    linarith [pow_le_one₀ (by linarith : 0 ≤ 1 - (eta / alpha2 ^ k) * lam_i)
      (by linarith : 1 - (eta / alpha2 ^ k) * lam_i ≤ 1) (n := 2 * b1 ^ k)]
  have hfactor_le : 1 - (1 - (eta / alpha1 ^ k) * lam_i) ^ (2 * b2 ^ k) ≤
      2 * (1 - (1 - (eta / alpha2 ^ k) * lam_i) ^ (2 * b1 ^ k)) := by
    have hcon' : (1 - 1.01 * ((eta / alpha2 ^ k) * lam_i)) ^ (2 * b1 ^ k) ≤
        (1 - (eta / alpha1 ^ k) * lam_i) ^ (2 * b2 ^ k) := by convert hcon_lhs using 2; ring
    linarith
  have hpre1_nn : 0 ≤ (eta / alpha1 ^ k) ^ 2 * sigmaSq / (B * (b1 : ℝ) ^ k) := by positivity
  have hpre2_nn : 0 ≤ (eta / alpha2 ^ k) ^ 2 * sigmaSq / (B * (b2 : ℝ) ^ k) := by positivity
  have hbal_k : alpha1 ^ k * (b1 : ℝ) ^ k = alpha2 ^ k * (b2 : ℝ) ^ k := by
    rw [← mul_pow, ← mul_pow, hbal]
  have hstep1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv1 hpre1_nn) h1u1_nn
  have hstep1' := mul_le_mul_of_nonneg_left hfactor_le
    (mul_nonneg hpre1_nn (div_nonneg ha1k.le heta.le))
  have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv2 hpre2_nn) h1u2_nn
  have hid :
      ((eta / alpha1 ^ k) ^ 2 * sigmaSq / (B * (b1 : ℝ) ^ k)) *
          (alpha1 ^ k / eta) * (2 * (1 - (1 - (eta / alpha2 ^ k) * lam_i) ^ (2 * b1 ^ k))) =
        4 * (((eta / alpha2 ^ k) ^ 2 * sigmaSq / (B * (b2 : ℝ) ^ k)) *
          (alpha2 ^ k / (2 * eta)) * (1 - (1 - (eta / alpha2 ^ k) * lam_i) ^ (2 * b1 ^ k))) := by
    have h1 : ((eta / alpha1 ^ k) ^ 2 * sigmaSq / (B * (b1 : ℝ) ^ k)) * (alpha1 ^ k / eta) =
        (eta * sigmaSq / B) / (alpha1 ^ k * (b1 : ℝ) ^ k) := by field_simp
    have h2 : ((eta / alpha2 ^ k) ^ 2 * sigmaSq / (B * (b2 : ℝ) ^ k)) * (alpha2 ^ k / (2 * eta)) =
        (eta * sigmaSq / (2 * B)) / (alpha2 ^ k * (b2 : ℝ) ^ k) := by field_simp
    rw [h1, h2, hbal_k]; ring
  linarith

/-- Regime-uniform lower comparison of single-block stationary noise terms between
`(1.01 η, α_2, b_2)` and `(η, α_1, b_1)` (`block_noise_lower`). -/
theorem block_noise_lower {sigmaSq eta B lam_i alpha1 alpha2 : ℝ} {b1 b2 : ℕ}
    (hsigma : 0 ≤ sigmaSq) (heta : 0 < eta) (hB : 0 < B) (hlam : 0 < lam_i)
    (hstep : eta * lam_i ≤ 0.01) (halpha1 : 1 ≤ alpha1) (halpha2 : 1 ≤ alpha2)
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hbal : alpha1 * (b1 : ℝ) = alpha2 * (b2 : ℝ)) (halpha_le : alpha1 ≤ alpha2) (k : ℕ) :
    ((1.01 * eta / alpha2 ^ k) ^ 2 * sigmaSq / (B * (b2 : ℝ) ^ k)) *
        (lam_i / (1 - (1 - (1.01 * eta / alpha2 ^ k) * lam_i) ^ 2)) *
        (1 - (1 - (1.01 * eta / alpha2 ^ k) * lam_i) ^ (2 * b1 ^ k)) ≤
      4 * 1.01 * (((eta / alpha1 ^ k) ^ 2 * sigmaSq / (B * (b1 : ℝ) ^ k)) *
        (lam_i / (1 - (1 - (eta / alpha1 ^ k) * lam_i) ^ 2)) *
        (1 - (1 - (eta / alpha1 ^ k) * lam_i) ^ (2 * b2 ^ k))) := by
  have hb1r : (1 : ℝ) ≤ (b1 : ℝ) := Nat.one_le_cast.mpr hb1
  have hb2r : (1 : ℝ) ≤ (b2 : ℝ) := Nat.one_le_cast.mpr hb2
  have ha1k : 0 < alpha1 ^ k := pos_pow_of_one_le halpha1 k
  have ha2k : 0 < alpha2 ^ k := pos_pow_of_one_le halpha2 k
  have hb1k : 0 < (b1 : ℝ) ^ k := pos_pow_of_one_le hb1r k
  have hb2k : 0 < (b2 : ℝ) ^ k := pos_pow_of_one_le hb2r k
  have hinv1 := inv_lambda_lower heta hlam hstep halpha1 k
  have hcon_rhs := contraction_rhs_nat heta hlam hstep halpha1 halpha2 hb1 hbal halpha_le k
  have hu2_pos : 0 < (eta / alpha2 ^ k) * lam_i := step_pos_of_pos heta hlam halpha2 k
  have hu2_le : (eta / alpha2 ^ k) * lam_i ≤ 0.01 :=
    le_trans (step_le_base heta hlam halpha2 k) hstep
  have hbern := one_sub_scaled_pow_le_two_mul hu2_pos.le (by linarith) (2 * b1 ^ k)
  have hu2_101_pos : 0 < (1.01 * eta / alpha2 ^ k) * lam_i :=
    step_pos_of_pos (by positivity) hlam halpha2 k
  have hu2_101_le : (1.01 * eta / alpha2 ^ k) * lam_i ≤ 0.0101 := by
    have := step_le_base (by positivity : 0 < 1.01 * eta) hlam halpha2 k; linarith
  have hinv2_101 :
      lam_i / (1 - (1 - (1.01 * eta / alpha2 ^ k) * lam_i) ^ 2) ≤ alpha2 ^ k / (1.01 * eta) := by
    have hq := mul_le_mul_of_nonneg_left (inv_quad_upper hu2_101_pos (by linarith)) hlam.le
    have hrhs : lam_i * (1 / ((1.01 * eta / alpha2 ^ k) * lam_i)) = alpha2 ^ k / (1.01 * eta) := by
      field_simp
    linarith [show lam_i * (1 / (1 - (1 - (1.01 * eta / alpha2 ^ k) * lam_i) ^ 2)) =
      lam_i / (1 - (1 - (1.01 * eta / alpha2 ^ k) * lam_i) ^ 2) by ring]
  have h1u2_nn : 0 ≤ 1 - (1 - (1.01 * eta / alpha2 ^ k) * lam_i) ^ (2 * b1 ^ k) := by
    linarith [pow_le_one₀ (by linarith : 0 ≤ 1 - (1.01 * eta / alpha2 ^ k) * lam_i)
      (by linarith : 1 - (1.01 * eta / alpha2 ^ k) * lam_i ≤ 1) (n := 2 * b1 ^ k)]
  have h1u1_nn : 0 ≤ 1 - (1 - (eta / alpha1 ^ k) * lam_i) ^ (2 * b2 ^ k) := by
    have := step_pos_of_pos heta hlam halpha1 k
    have := le_trans (step_le_base heta hlam halpha1 k) hstep
    linarith [pow_le_one₀ (by linarith : 0 ≤ 1 - (eta / alpha1 ^ k) * lam_i)
      (by linarith : 1 - (eta / alpha1 ^ k) * lam_i ≤ 1) (n := 2 * b2 ^ k)]
  have hfactor_le : 1 - (1 - (1.01 * eta / alpha2 ^ k) * lam_i) ^ (2 * b1 ^ k) ≤
      2 * (1 - (1 - (eta / alpha1 ^ k) * lam_i) ^ (2 * b2 ^ k)) := by
    have hbern' : 1 - (1 - (1.01 * eta / alpha2 ^ k) * lam_i) ^ (2 * b1 ^ k) ≤
        2 * (1 - (1 - (eta / alpha2 ^ k) * lam_i) ^ (2 * b1 ^ k)) := by convert hbern using 3; ring
    linarith
  have hpre1_nn : 0 ≤ (eta / alpha1 ^ k) ^ 2 * sigmaSq / (B * (b1 : ℝ) ^ k) := by positivity
  have hpre2_nn :
      0 ≤ (1.01 * eta / alpha2 ^ k) ^ 2 * sigmaSq / (B * (b2 : ℝ) ^ k) := by positivity
  have hbal_k : alpha1 ^ k * (b1 : ℝ) ^ k = alpha2 ^ k * (b2 : ℝ) ^ k := by
    rw [← mul_pow, ← mul_pow, hbal]
  have hstep1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv2_101 hpre2_nn) h1u2_nn
  have hstep1' := mul_le_mul_of_nonneg_left hfactor_le
    (mul_nonneg hpre2_nn (div_nonneg ha2k.le (by positivity : (0 : ℝ) ≤ 1.01 * eta)))
  have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv1 hpre1_nn) h1u1_nn
  have hid :
      ((1.01 * eta / alpha2 ^ k) ^ 2 * sigmaSq / (B * (b2 : ℝ) ^ k)) *
          (alpha2 ^ k / (1.01 * eta)) *
          (2 * (1 - (1 - (eta / alpha1 ^ k) * lam_i) ^ (2 * b2 ^ k))) =
        4 * 1.01 * (((eta / alpha1 ^ k) ^ 2 * sigmaSq / (B * (b1 : ℝ) ^ k)) *
          (alpha1 ^ k / (2 * eta)) * (1 - (1 - (eta / alpha1 ^ k) * lam_i) ^ (2 * b2 ^ k))) := by
    have h1 : ((1.01 * eta / alpha2 ^ k) ^ 2 * sigmaSq / (B * (b2 : ℝ) ^ k)) *
        (alpha2 ^ k / (1.01 * eta)) =
        (1.01 * eta * sigmaSq / B) / (alpha2 ^ k * (b2 : ℝ) ^ k) := by field_simp
    have h2 : ((eta / alpha1 ^ k) ^ 2 * sigmaSq / (B * (b1 : ℝ) ^ k)) * (alpha1 ^ k / (2 * eta)) =
        (eta * sigmaSq / (2 * B)) / (alpha1 ^ k * (b1 : ℝ) ^ k) := by field_simp
    rw [h1, h2, hbal_k]; ring
  linarith

end SingleStepAndBlock

section MultiPhaseUnrolling

variable {ι : Type*} [Fintype ι]

private lemma runPhases_nonneg {lam m0 : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hm0 : ∀ j, 0 ≤ m0 j)
    {sigmaSq eta B alpha beta : ℝ} (hsigma : 0 ≤ sigmaSq) (hB : 0 < B) (hbeta : 1 ≤ beta)
    (steps : ℕ → ℕ) (k : ℕ) :
    ∀ i, 0 ≤ runPhases lam sigmaSq eta B alpha beta steps m0 k i := by
  induction k with
  | zero =>
      intro i
      rw [runPhases_zero, runSinglePhase_def]
      exact iterate_sgdDiagStep_nonneg hlam hm0 hsigma
        (mul_pos hB (pos_pow_of_one_le hbeta 0)) (steps 0) i
  | succ k ih =>
      intro i
      rw [runPhases_succ, runSinglePhase_def]
      exact iterate_sgdDiagStep_nonneg hlam ih hsigma
        (mul_pos hB (pos_pow_of_one_le hbeta (k + 1))) (steps (k + 1)) i

private lemma affine_block_comparison {q1 q2 d1 d2 C : ℝ}
    (hC : 0 ≤ C) (hq1 : 0 ≤ q1) (hq12 : q1 ≤ q2) (hd1 : d1 ≤ C * d2) :
    ∀ (p : ℕ) (x y : ℕ → ℝ),
      x 0 ≤ C * y 0 →
      (∀ r < p, x (r + 1) ≤ q1 * x r + d1) →
      (∀ r < p, q2 * y r + d2 ≤ y (r + 1)) →
      (∀ r ≤ p, 0 ≤ x r) →
      (∀ r ≤ p, 0 ≤ y r) →
      x p ≤ C * y p
  | 0, x, y, hx0, _, _, _, _ => hx0
  | p + 1, x, y, hx0, hx, hy, hx_nn, hy_nn => by
      have ih := affine_block_comparison hC hq1 hq12 hd1 p x y hx0
        (fun r hr ↦ hx r (Nat.lt_succ_of_lt hr))
        (fun r hr ↦ hy r (Nat.lt_succ_of_lt hr))
        (fun r hr ↦ hx_nn r (Nat.le_succ_of_le hr))
        (fun r hr ↦ hy_nn r (Nat.le_succ_of_le hr))
      have hmul1 := mul_le_mul_of_nonneg_right hq12 (hx_nn p (Nat.le_succ p))
      have hmul2 := mul_le_mul_of_nonneg_left ih (le_trans hq1 hq12)
      have hmul3 : q2 * (C * y p) = C * (q2 * y p) := by ring
      have hmul4 := mul_le_mul_of_nonneg_left (hy p (Nat.lt_succ_self p)) hC
      linarith [hx p (Nat.lt_succ_self p)]

private lemma single_phase_block_comparison {lam mA mB : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    (hmA : ∀ j, 0 ≤ mA j) (hmB : ∀ j, 0 ≤ mB j)
    {sigmaSq etaA BA etaB BB c C : ℝ} (hsigma : 0 ≤ sigmaSq)
    (hetaA : 0 < etaA) (hetaB : 0 < etaB) (hBA : 0 < BA) (hBB : 0 < BB)
    (hC : 0 ≤ C) (nA nB P : ℕ)
    (hriskA : PhaseBoundedRisk lam sigmaSq etaA BA (nA * P) mA c)
    (hinit : ∀ i, mA i ≤ C * mB i)
    (hparam : ∀ i,
      etaA * lam i < 1 ∧ etaB * lam i < 1 ∧
      0 ≤ (1 - etaA * lam i) ^ (2 * nA) ∧
      (1 - etaA * lam i) ^ (2 * nA) ≤ (1 - etaB * lam i) ^ (2 * nB) ∧
      (1 + 4 * c) * ((etaA ^ 2 * sigmaSq / BA) *
        (lam i / (1 - (1 - etaA * lam i) ^ 2)) * (1 - (1 - etaA * lam i) ^ (2 * nA))) ≤
        C * ((etaB ^ 2 * sigmaSq / BB) *
          (lam i / (1 - (1 - etaB * lam i) ^ 2)) * (1 - (1 - etaB * lam i) ^ (2 * nB))))
    (i : ι) :
    runSinglePhase lam sigmaSq etaA BA (nA * P) mA i ≤
      C * runSinglePhase lam sigmaSq etaB BB (nB * P) mB i := by
  obtain ⟨huA, huB, hqA_nn, hqAB, hdAB⟩ := hparam i
  set FA := sgdDiagStep lam sigmaSq etaA BA
  set FB := sgdDiagStep lam sigmaSq etaB BB
  rw [runSinglePhase_def, runSinglePhase_def, Function.iterate_mul, Function.iterate_mul]
  exact affine_block_comparison hC hqA_nn hqAB hdAB P
    (fun r ↦ ((FA^[nA])^[r] mA) i) (fun r ↦ ((FB^[nB])^[r] mB) i) (hinit i)
    (fun r hr ↦ by
      rw [Function.iterate_succ_apply']
      have hbr : PhaseBoundedRisk lam sigmaSq etaA BA nA ((FA^[nA])^[r] mA) c := by
        intro j hj
        rw [← Function.iterate_mul, ← Function.iterate_add_apply]
        apply hriskA
        calc
          j + nA * r < nA + nA * r := Nat.add_lt_add_right hj _
          _ = nA * (r + 1) := by ring
          _ ≤ nA * P := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hr)
      have hbnn : ∀ l, 0 ≤ ((FA^[nA])^[r] mA) l := by
        intro l; rw [← Function.iterate_mul]
        exact iterate_sgdDiagStep_nonneg (fun j ↦ (hlam j).le) hmA hsigma hBA _ l
      have hle := iter_sgdDiagStep_le (fun j ↦ (hlam j).le) (hlam i) hbnn hsigma hetaA hBA
        huA nA hbr
      change (sgdDiagStep lam sigmaSq etaA BA)^[nA] ((FA^[nA])^[r] mA) i ≤ _
      linarith)
    (fun r _ ↦ by
      rw [Function.iterate_succ_apply']
      have hbnn : ∀ l, 0 ≤ ((FB^[nB])^[r] mB) l := by
        intro l; rw [← Function.iterate_mul]
        exact iterate_sgdDiagStep_nonneg (fun j ↦ (hlam j).le) hmB hsigma hBB _ l
      have hge := iter_sgdDiagStep_ge (fun j ↦ (hlam j).le) (hlam i) hbnn hsigma hetaB hBB
        huB nB
      change _ ≤ (sgdDiagStep lam sigmaSq etaB BB)^[nB] ((FB^[nB])^[r] mB) i
      linarith)
    (fun r _ ↦ by
      rw [← Function.iterate_mul]
      exact iterate_sgdDiagStep_nonneg (fun j ↦ (hlam j).le) hmA hsigma hBA _ i)
    (fun r _ ↦ by
      rw [← Function.iterate_mul]
      exact iterate_sgdDiagStep_nonneg (fun j ↦ (hlam j).le) hmB hsigma hBB _ i)

/-- Coordinatewise multi-phase upper bound comparing schedule `(η / α_1^s, B b_1^s)` with
`(η / α_2^s, B b_2^s)` across phases `0, …, k`. -/
theorem runPhases_upper_bound {lam m0 : ι → ℝ} (hlam : ∀ j, 0 < lam j) (hm0 : ∀ j, 0 ≤ m0 j)
    {sigmaSq eta B alpha1 alpha2 c : ℝ} {b1 b2 : ℕ}
    (hsigma : 0 ≤ sigmaSq) (heta : 0 < eta) (hstep : ∀ j, eta * lam j ≤ 0.01)
    (hB : 0 < B) (halpha1 : 1 ≤ alpha1) (halpha2 : 1 ≤ alpha2)
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hbal : alpha1 * (b1 : ℝ) = alpha2 * (b2 : ℝ)) (halpha_le : alpha1 ≤ alpha2)
    (hc : 0 ≤ c) (P : ℕ → ℕ) (k : ℕ)
    (hrisk1 : AllPhasesBoundedRisk lam sigmaSq eta B alpha1 (b1 : ℝ)
      (fun s ↦ b2 ^ s * P s) m0 c k) :
    ∀ i, runPhases lam sigmaSq eta B alpha1 (b1 : ℝ) (fun s ↦ b2 ^ s * P s) m0 k i ≤
      4 * (1 + 4 * c) *
        runPhases lam sigmaSq eta B alpha2 (b2 : ℝ) (fun s ↦ b1 ^ s * P s) m0 k i := by
  have hb1r : (1 : ℝ) ≤ (b1 : ℝ) := Nat.one_le_cast.mpr hb1
  have hb2r : (1 : ℝ) ≤ (b2 : ℝ) := Nat.one_le_cast.mpr hb2
  have hstep_call : ∀ (s : ℕ) (m1 m2 : ι → ℝ), (∀ j, 0 ≤ m1 j) → (∀ j, 0 ≤ m2 j) →
      PhaseBoundedRisk lam sigmaSq (phaseLR eta alpha1 s) (phaseBatch B (b1 : ℝ) s)
        (b2 ^ s * P s) m1 c →
      (∀ j, m1 j ≤ 4 * (1 + 4 * c) * m2 j) →
      ∀ i, runSinglePhase lam sigmaSq (phaseLR eta alpha1 s) (phaseBatch B (b1 : ℝ) s)
          (b2 ^ s * P s) m1 i ≤
        4 * (1 + 4 * c) *
          runSinglePhase lam sigmaSq (phaseLR eta alpha2 s) (phaseBatch B (b2 : ℝ) s)
            (b1 ^ s * P s) m2 i := by
    intro s m1 m2 hm1 hm2 hr1 hinit i
    refine single_phase_block_comparison hlam hm1 hm2 hsigma
      (div_pos heta (pos_pow_of_one_le halpha1 s)) (div_pos heta (pos_pow_of_one_le halpha2 s))
      (mul_pos hB (pos_pow_of_one_le hb1r s)) (mul_pos hB (pos_pow_of_one_le hb2r s))
      (by positivity) (b2 ^ s) (b1 ^ s) (P s) hr1 hinit (fun j ↦ ?_) i
    have hu1_le : eta / alpha1 ^ s * lam j ≤ 0.01 :=
      le_trans (step_le_base heta (hlam j) halpha1 s) (hstep j)
    have hu2_le : eta / alpha2 ^ s * lam j ≤ 0.01 :=
      le_trans (step_le_base heta (hlam j) halpha2 s) (hstep j)
    have hbn := mul_le_mul_of_nonneg_left
      (block_noise_upper hsigma heta hB (hlam j) (hstep j) halpha1 halpha2 hb1 hb2 hbal halpha_le s)
      (by linarith : (0 : ℝ) ≤ 1 + 4 * c)
    refine ⟨by linarith, by linarith, pow_nonneg (by linarith) _,
      contraction_rhs_nat heta (hlam j) (hstep j) halpha1 halpha2 hb1 hbal halpha_le s, ?_⟩
    simpa only [phaseLR_def, phaseBatch_def, mul_assoc, mul_left_comm] using hbn
  induction k with
  | zero =>
      rw [runPhases_zero, runPhases_zero]
      exact hstep_call 0 m0 m0 hm0 hm0 (hrisk1.1 0 le_rfl) (fun j ↦ by nlinarith [hm0 j])
  | succ k ih =>
      have hprev : AllPhasesBoundedRisk lam sigmaSq eta B alpha1 (b1 : ℝ)
          (fun s ↦ b2 ^ s * P s) m0 c k := by
        refine ⟨fun s hs ↦ hrisk1.1 s (Nat.le_succ_of_le hs), ?_⟩
        by_cases hP0 : P (k + 1) = 0
        · have hrun_eq : runPhases lam sigmaSq eta B alpha1 (b1 : ℝ)
              (fun s ↦ b2 ^ s * P s) m0 (k + 1) =
              runPhases lam sigmaSq eta B alpha1 (b1 : ℝ) (fun s ↦ b2 ^ s * P s) m0 k := by
            rw [runPhases_succ, hP0, mul_zero, runSinglePhase_def, Function.iterate_zero_apply]
          rw [← hrun_eq]; exact hrisk1.2
        · simpa using hrisk1.1 (k + 1) le_rfl 0
            (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pos_of_ne_zero hP0))
      rw [runPhases_succ, runPhases_succ]
      exact hstep_call (k + 1) _ _
        (runPhases_nonneg (fun j ↦ (hlam j).le) hm0 hsigma hB hb1r _ k)
        (runPhases_nonneg (fun j ↦ (hlam j).le) hm0 hsigma hB hb2r _ k)
        (hrisk1.1 (k + 1) le_rfl) (ih hprev)

/-- Coordinatewise multi-phase lower bound comparing schedule `(1.01 η / α_2^s, B b_2^s)` with
`(η / α_1^s, B b_1^s)` across phases `0, …, k`. -/
theorem runPhases_lower_bound {lam m0 : ι → ℝ} (hlam : ∀ j, 0 < lam j) (hm0 : ∀ j, 0 ≤ m0 j)
    {sigmaSq eta B alpha1 alpha2 c : ℝ} {b1 b2 : ℕ}
    (hsigma : 0 ≤ sigmaSq) (heta : 0 < eta) (hstep : ∀ j, eta * lam j ≤ 0.01)
    (hB : 0 < B) (halpha1 : 1 ≤ alpha1) (halpha2 : 1 ≤ alpha2)
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hbal : alpha1 * (b1 : ℝ) = alpha2 * (b2 : ℝ)) (halpha_le : alpha1 ≤ alpha2)
    (hc : 0 ≤ c) (P : ℕ → ℕ) (k : ℕ)
    (hrisk2 : AllPhasesBoundedRisk lam sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ)
      (fun s ↦ b1 ^ s * P s) m0 c k) :
    ∀ i, runPhases lam sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ) (fun s ↦ b1 ^ s * P s) m0 k i ≤
      4 * 1.01 * (1 + 4 * c) *
        runPhases lam sigmaSq eta B alpha1 (b1 : ℝ) (fun s ↦ b2 ^ s * P s) m0 k i := by
  have hb1r : (1 : ℝ) ≤ (b1 : ℝ) := Nat.one_le_cast.mpr hb1
  have hb2r : (1 : ℝ) ≤ (b2 : ℝ) := Nat.one_le_cast.mpr hb2
  have hstep_call : ∀ (s : ℕ) (m1 m2 : ι → ℝ), (∀ j, 0 ≤ m1 j) → (∀ j, 0 ≤ m2 j) →
      PhaseBoundedRisk lam sigmaSq (phaseLR (1.01 * eta) alpha2 s) (phaseBatch B (b2 : ℝ) s)
        (b1 ^ s * P s) m2 c →
      (∀ j, m2 j ≤ 4 * 1.01 * (1 + 4 * c) * m1 j) →
      ∀ i, runSinglePhase lam sigmaSq (phaseLR (1.01 * eta) alpha2 s) (phaseBatch B (b2 : ℝ) s)
          (b1 ^ s * P s) m2 i ≤
        4 * 1.01 * (1 + 4 * c) *
          runSinglePhase lam sigmaSq (phaseLR eta alpha1 s) (phaseBatch B (b1 : ℝ) s)
            (b2 ^ s * P s) m1 i := by
    intro s m1 m2 hm1 hm2 hr2 hinit i
    refine single_phase_block_comparison hlam hm2 hm1 hsigma
      (div_pos (by positivity) (pos_pow_of_one_le halpha2 s))
      (div_pos heta (pos_pow_of_one_le halpha1 s))
      (mul_pos hB (pos_pow_of_one_le hb2r s)) (mul_pos hB (pos_pow_of_one_le hb1r s))
      (by positivity) (b1 ^ s) (b2 ^ s) (P s) hr2 hinit (fun j ↦ ?_) i
    have hu1_le : eta / alpha1 ^ s * lam j ≤ 0.01 :=
      le_trans (step_le_base heta (hlam j) halpha1 s) (hstep j)
    have hu2_le : 1.01 * eta / alpha2 ^ s * lam j ≤ 0.0101 := by
      have := step_le_base (by positivity : 0 < 1.01 * eta) (hlam j) halpha2 s
      linarith [hstep j]
    have hcon := contraction_lhs_nat heta (hlam j) (hstep j) halpha1 halpha2 hb1 hbal halpha_le s
    have hbn := mul_le_mul_of_nonneg_left
      (block_noise_lower hsigma heta hB (hlam j) (hstep j) halpha1 halpha2 hb1 hb2 hbal halpha_le s)
      (by linarith : (0 : ℝ) ≤ 1 + 4 * c)
    refine ⟨by linarith, by linarith, pow_nonneg (by linarith) _, hcon, ?_⟩
    simpa only [phaseLR_def, phaseBatch_def, mul_assoc, mul_left_comm] using hbn
  induction k with
  | zero =>
      rw [runPhases_zero, runPhases_zero]
      exact hstep_call 0 m0 m0 hm0 hm0 (hrisk2.1 0 le_rfl) (fun j ↦ by nlinarith [hm0 j])
  | succ k ih =>
      have hprev : AllPhasesBoundedRisk lam sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ)
          (fun s ↦ b1 ^ s * P s) m0 c k := by
        refine ⟨fun s hs ↦ hrisk2.1 s (Nat.le_succ_of_le hs), ?_⟩
        by_cases hP0 : P (k + 1) = 0
        · have hrun_eq : runPhases lam sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ)
              (fun s ↦ b1 ^ s * P s) m0 (k + 1) =
              runPhases lam sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ)
                (fun s ↦ b1 ^ s * P s) m0 k := by
            rw [runPhases_succ, hP0, mul_zero, runSinglePhase_def, Function.iterate_zero_apply]
          rw [← hrun_eq]; exact hrisk2.2
        · simpa using hrisk2.1 (k + 1) le_rfl 0
            (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pos_of_ne_zero hP0))
      rw [runPhases_succ, runPhases_succ]
      exact hstep_call (k + 1) _ _
        (runPhases_nonneg (fun j ↦ (hlam j).le) hm0 hsigma hB hb1r _ k)
        (runPhases_nonneg (fun j ↦ (hlam j).le) hm0 hsigma hB hb2r _ k)
        (hrisk2.1 (k + 1) le_rfl) (ih hprev)

end MultiPhaseUnrolling

end Papers.arxiv_2510_14717
