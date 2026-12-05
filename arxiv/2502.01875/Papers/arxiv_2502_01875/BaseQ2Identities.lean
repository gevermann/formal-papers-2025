module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a formula of the $q$-series $_{2k+4}\phi_{2k+3}$ and its applications", arXiv:2502.01875
   (v1), https://arxiv.org/abs/2502.01875. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01875.GeneralIdentity

import PaperLib.Analysis.QCalculus.QGauss

/-!
# Base-$q^2$ Single and Double $q$-Series Identities

Formalization of the base-$q^2$ univariate $q$-series identities and their
double-sum analogues from George E. Andrews and Mohamed El Bachraoui,
*On a formula of the $q$-series ${}_{2k+4}\phi_{2k+3}$ and its applications*
(`main.tex`, arXiv:2502.01875v1).

## Main declarations

* Base-$q^2$ univariate identities:
  `Papers.arxiv_2502_01875.summable_norm_baseQ2_{a,b,c,d}`,
  `Papers.arxiv_2502_01875.hasSum_baseQ2_{a,b,c,d}`,
  `Papers.arxiv_2502_01875.tsum_baseQ2_{a,b,c,d}`.
* Base-$q^2$ double-series identities:
  `Papers.arxiv_2502_01875.summable_norm_baseQ2_double_{a,b,c,d}`,
  `Papers.arxiv_2502_01875.hasSum_baseQ2_double_{a,b,c,d}`,
  `Papers.arxiv_2502_01875.tsum_baseQ2_double_{a,b,c,d}`,
  `Papers.arxiv_2502_01875.tsum_tsum_baseQ2_double_{a,b,c,d}`, and
  concrete non-vacuity witness `Papers.arxiv_2502_01875.baseQ2_witness`.

## Source correspondence

* `main.tex`:
  - Section 2, `\label{thm B'}`(a)--(d) (lines 417--435):
    `Papers.arxiv_2502_01875.summable_norm_baseQ2_{a,b,c,d}`,
    `Papers.arxiv_2502_01875.hasSum_baseQ2_{a,b,c,d}`, and
    `Papers.arxiv_2502_01875.tsum_baseQ2_{a,b,c,d}`.
  - Section 2, `\label{thm DS-4}`(a)--(d) (lines 438--464):
    `Papers.arxiv_2502_01875.summable_norm_baseQ2_double_{a,b,c,d}`,
    `Papers.arxiv_2502_01875.hasSum_baseQ2_double_{a,b,c,d}`,
    `Papers.arxiv_2502_01875.tsum_baseQ2_double_{a,b,c,d}`,
    `Papers.arxiv_2502_01875.tsum_tsum_baseQ2_double_{a,b,c,d}`, and
    `Papers.arxiv_2502_01875.baseQ2_witness`.

## Formalization Notes

* Motivating remark (`main.tex:414`): the unnumbered display preceding `\label{thm B'}` writes
  $(-q^{2+2n}; q^2)_\infty$, omitting the exponent $2$ compared with $(-q^{n+1}; q)_\infty^2$ in
  `\eqref{A'-id}`.
* `\label{thm B'}` (`main.tex:417--435`): all four stated identities hold verbatim for
  $\lVert q \rVert < 1$ (including $q = 0$); the proof sketch at `main.tex:701--722` writes
  $q^{2n}$ in place of $q^{2n-1}$, introducing an extraneous factor of $q$.
* `\label{thm DS-4}` (`main.tex:438--464`): formalization includes the explicit domain
  hypothesis $q \ne 0$ (guarding $q^{-1}$), and corrects three statement discrepancies in the
  printed RHS expressions:
  - Part (a) (`main.tex:445`): the middle RHS term is printed as
    $+ \frac{q(q^6; q^6)_\infty}{(1 + q^3)(q^2; q^2)_\infty (q^3; q^2)_\infty^2}$ instead of
    $- \frac{q(q^6; q^6)_\infty}{(1 - q^3)(q^2; q^2)_\infty (q^3; q^2)_\infty^2}$.
  - Part (b) (`main.tex:450`): the first RHS denominator is printed as
    $(-q^2; q^2)_\infty (q^4; q^4)_\infty$ instead of $(q^2; q^2)_\infty (q^4; q^4)_\infty$.
  - Part (d) (`main.tex:460`): the first RHS term is printed as
    $\frac{1}{3} \frac{(q^6; q^6)_\infty}{(q^2; q^2)_\infty^3}$ instead of
    $\frac{1}{3} \frac{(q, q^3; q^2)_\infty}{(q^2; q^2)_\infty^2}$, and the second RHS term
    omits `\fr` in `{q(q; q)_\infty (q^{-1}; q^2)_\infty}{(1 + q + q^2)(q^6; q^6)_\infty}`.
  - Proof sketch (`main.tex:728--729`): attributes all four parameter triples $(1, q, \omega)$,
    $(1, q, -\omega)$, $(1, -\omega, q)$, and $(1, \omega, q)$ to Part (a) rather than
    Parts (a)--(d) respectively.
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf)

/-! ### Private domain, cyclotomic, and $q$-Pochhammer splitting helpers -/

section Helpers

private lemma norm_pow_lt_one_of {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 :=
  norm_pow_lt_one_of hq two_ne_zero

private lemma one_sub_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : 1 - q ≠ 0 := by
  intro h; have h1 : q = 1 := by linear_combination -h
  rw [h1, norm_one] at hq; exact lt_irrefl 1 hq

private lemma one_add_q_add_sq_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : 1 + q + q ^ 2 ≠ 0 := by
  intro h; have h3 : q ^ 3 = 1 := by linear_combination (q - 1) * h
  have hn : ‖q ^ 3‖ = 1 := by rw [h3, norm_one]
  exact (norm_pow_lt_one_of hq (by norm_num)).ne hn

private lemma one_sub_q_add_sq_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : 1 - q + q ^ 2 ≠ 0 := by
  have h := one_add_q_add_sq_ne_zero (q := -q) (by rwa [norm_neg])
  simpa [neg_sq, sub_eq_add_neg] using h

private lemma q_ne_one {q : ℂ} (hq : ‖q‖ < 1) : q ≠ 1 :=
  fun h ↦ lt_irrefl (1 : ℝ) (by rw [h, norm_one] at hq; exact hq)

private lemma q_add_inv_ne_omega3 {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q + q⁻¹ ≠ omega3 + omega3⁻¹ := by
  rw [omega3_add_inv]; intro h; apply one_add_q_add_sq_ne_zero hq
  linear_combination q * h - (mul_inv_cancel₀ hq0)

private lemma q_add_inv_ne_neg_omega3 {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q + q⁻¹ ≠ (-omega3) + (-omega3)⁻¹ := by
  rw [neg_omega3_add_inv]; intro h; apply one_sub_q_add_sq_ne_zero hq
  linear_combination q * h - (mul_inv_cancel₀ hq0)

private lemma one_add_one_ne_of_ne_one {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    (1 : ℂ) + (1 : ℂ)⁻¹ ≠ w + w⁻¹ := by
  intro h; have hsq : (w - 1) ^ 2 = 0 := by
    rw [inv_one] at h; linear_combination -w * h - (mul_inv_cancel₀ hw0)
  exact hw1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma qPochhammerInf_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf q (q ^ 2) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq) hq

private lemma qPochhammerInf_q2_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq) (norm_sq_lt_one hq)

private lemma qPochhammerInf_neg_q2_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q ^ 2) (q ^ 2) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq)
    (by rw [norm_neg]; exact norm_sq_lt_one hq)

private lemma qPochhammerInf_q3_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 3) (q ^ 2) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq)
    (norm_pow_lt_one_of hq (by norm_num))

private lemma qPochhammerInf_q6_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 6) (q ^ 6) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_of hq (by norm_num))
    (norm_pow_lt_one_of hq (by norm_num))

private lemma qPochhammerInf_q_sq_mul_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    qPochhammerInf (q ^ 2 * c) (q ^ 2) ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq) ?_
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans_lt (norm_sq_lt_one hq)

private lemma qPochhammerInf_q2_omega3_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2 * omega3) (q ^ 2) ≠ 0 := qPochhammerInf_q_sq_mul_ne_zero hq norm_omega3.le
private lemma qPochhammerInf_q2_omega3_inv_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2 * omega3⁻¹) (q ^ 2) ≠ 0 :=
  qPochhammerInf_q_sq_mul_ne_zero hq (by rw [norm_inv, norm_omega3, inv_one])
private lemma qPochhammerInf_q2_neg_omega3_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2 * (-omega3)) (q ^ 2) ≠ 0 :=
  qPochhammerInf_q_sq_mul_ne_zero hq (by rw [norm_neg, norm_omega3])
private lemma qPochhammerInf_q2_neg_omega3_inv_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2 * (-omega3)⁻¹) (q ^ 2) ≠ 0 :=
  qPochhammerInf_q_sq_mul_ne_zero hq (by rw [norm_inv, norm_neg, norm_omega3, inv_one])

private lemma qPochhammer_ne_zero_of_inf {a Q : ℂ} (hQ : ‖Q‖ < 1) (ha : qPochhammerInf a Q ≠ 0)
    (m : ℕ) : qPochhammer a Q m ≠ 0 :=
  left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ a m ▸ ha)

private lemma qPoch_q_ne {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : qPochhammer q (q ^ 2) k ≠ 0 :=
  qPochhammer_ne_zero_of_inf (norm_sq_lt_one hq) (qPochhammerInf_q_ne_zero hq) k
private lemma qPoch_q2_ne {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : qPochhammer (q ^ 2) (q ^ 2) k ≠ 0 :=
  qPochhammer_ne_zero_of_inf (norm_sq_lt_one hq) (qPochhammerInf_q2_ne_zero hq) k
private lemma qPoch_neg_q2_ne {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (-q ^ 2) (q ^ 2) k ≠ 0 :=
  qPochhammer_ne_zero_of_inf (norm_sq_lt_one hq) (qPochhammerInf_neg_q2_ne_zero hq) k
private lemma qPoch_q3_ne {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : qPochhammer (q ^ 3) (q ^ 2) k ≠ 0 :=
  qPochhammer_ne_zero_of_inf (norm_sq_lt_one hq) (qPochhammerInf_q3_ne_zero hq) k

private lemma qPoch_q2_mul_ne {q c : ℂ} (hq : ‖q‖ < 1) (hc : ‖c‖ ≤ 1) (k : ℕ) :
    qPochhammer (q ^ 2 * c) (q ^ 2) k ≠ 0 :=
  qPochhammer_ne_zero_of_inf (norm_sq_lt_one hq) (qPochhammerInf_q_sq_mul_ne_zero hq hc) k
private lemma qPoch_q2_omega3_ne {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q ^ 2 * omega3) (q ^ 2) k ≠ 0 := qPoch_q2_mul_ne hq norm_omega3.le k
private lemma qPoch_q2_omega3_inv_ne {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q ^ 2 * omega3⁻¹) (q ^ 2) k ≠ 0 :=
  qPoch_q2_mul_ne hq (by rw [norm_inv, norm_omega3, inv_one]) k
private lemma qPoch_q2_neg_omega3_ne {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q ^ 2 * (-omega3)) (q ^ 2) k ≠ 0 :=
  qPoch_q2_mul_ne hq (by rw [norm_neg, norm_omega3]) k
private lemma qPoch_q2_neg_omega3_inv_ne {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q ^ 2 * (-omega3)⁻¹) (q ^ 2) k ≠ 0 :=
  qPoch_q2_mul_ne hq (by rw [norm_inv, norm_neg, norm_omega3, inv_one]) k

private lemma qPochhammerInf_shift_div {a Q : ℂ} (hQ : ‖Q‖ < 1) (k : ℕ)
    (hk : qPochhammer a Q k ≠ 0) :
    qPochhammerInf (a * Q ^ k) Q = qPochhammerInf a Q / qPochhammer a Q k := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ a k, mul_div_cancel_left₀ _ hk]

private lemma qPochhammerInf_q_cube_mul_q {q : ℂ} (hq : ‖q‖ < 1) :
    (1 - q) * qPochhammerInf (q ^ 3) (q ^ 2) = qPochhammerInf q (q ^ 2) := by
  rw [TauCeti.qPochhammerInf_eq_mul_shift (norm_sq_lt_one hq) q, show q * q ^ 2 = q ^ 3 by ring]

private lemma qPochhammer_q_inv_succ {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    qPochhammer q⁻¹ (q ^ 2) (n + 1) = (1 - q⁻¹) * qPochhammer q (q ^ 2) n := by
  rw [TauCeti.qPochhammer_succ_left q⁻¹ (q ^ 2) n, show q⁻¹ * q ^ 2 = q by field_simp [hq0]]

private lemma qPochhammerInf_q_inv {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInf q⁻¹ (q ^ 2) = -(1 - q) / q * qPochhammerInf q (q ^ 2) := by
  rw [TauCeti.qPochhammerInf_eq_mul_shift (norm_sq_lt_one hq) q⁻¹,
    show q⁻¹ * q ^ 2 = q by field_simp [hq0]]
  field_simp [hq0]; ring

private lemma one_sub_neg_omega3_mul : (1 - (-omega3)) * (1 - (-omega3)⁻¹) = 1 := by
  rw [inv_neg]; linear_combination one_add_omega3_mul_one_add_inv

private lemma qPochhammer_omega3_pair_succ (q : ℂ) (k : ℕ) :
    qPochhammer omega3 (q ^ 2) (k + 1) * qPochhammer omega3⁻¹ (q ^ 2) (k + 1) =
      3 * (qPochhammer (q ^ 2 * omega3) (q ^ 2) k * qPochhammer (q ^ 2 * omega3⁻¹) (q ^ 2) k) := by
  rw [TauCeti.qPochhammer_succ_left omega3, TauCeti.qPochhammer_succ_left omega3⁻¹,
    mul_comm omega3 (q ^ 2), mul_comm omega3⁻¹ (q ^ 2)]
  linear_combination (qPochhammer (q ^ 2 * omega3) (q ^ 2) k *
    qPochhammer (q ^ 2 * omega3⁻¹) (q ^ 2) k) * one_sub_omega3_mul_one_sub_inv

private lemma qPochhammer_neg_omega3_pair_succ (q : ℂ) (k : ℕ) :
    qPochhammer (-omega3) (q ^ 2) (k + 1) * qPochhammer (-omega3)⁻¹ (q ^ 2) (k + 1) =
      qPochhammer (q ^ 2 * (-omega3)) (q ^ 2) k * qPochhammer (q ^ 2 * (-omega3)⁻¹) (q ^ 2) k := by
  rw [TauCeti.qPochhammer_succ_left (-omega3), TauCeti.qPochhammer_succ_left (-omega3)⁻¹,
    mul_comm (-omega3) (q ^ 2), mul_comm (-omega3)⁻¹ (q ^ 2)]
  linear_combination (qPochhammer (q ^ 2 * (-omega3)) (q ^ 2) k *
    qPochhammer (q ^ 2 * (-omega3)⁻¹) (q ^ 2) k) * one_sub_neg_omega3_mul

private lemma qPochhammer_six_eq (q : ℂ) (k : ℕ) : qPochhammer (q ^ 6) (q ^ 6) k =
    qPochhammer (q ^ 2) (q ^ 2) k *
      (qPochhammer (q ^ 2 * omega3) (q ^ 2) k * qPochhammer (q ^ 2 * omega3⁻¹) (q ^ 2) k) := by
  have h := qPochhammer_mul_omega3 (q ^ 2) (q ^ 2) k
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring] at h; linear_combination h

private lemma qPochhammer_neg_six_eq (q : ℂ) (k : ℕ) : qPochhammer (-q ^ 6) (q ^ 6) k =
    qPochhammer (-q ^ 2) (q ^ 2) k * (qPochhammer (q ^ 2 * (-omega3)) (q ^ 2) k *
      qPochhammer (q ^ 2 * (-omega3)⁻¹) (q ^ 2) k) := by
  have h := qPochhammer_mul_neg_omega3 (q ^ 2) (q ^ 2) k
  rw [show -(q ^ 2) ^ 3 = -q ^ 6 by ring, show (q ^ 2) ^ 3 = q ^ 6 by ring] at h
  linear_combination h

private lemma qPochhammerInf_six_eq {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf (q ^ 6) (q ^ 6) =
    qPochhammerInf (q ^ 2) (q ^ 2) * (qPochhammerInf (q ^ 2 * omega3) (q ^ 2) *
      qPochhammerInf (q ^ 2 * omega3⁻¹) (q ^ 2)) := by
  have h := qPochhammerInf_mul_omega3 (q ^ 2) (norm_sq_lt_one hq)
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring] at h; linear_combination h

private lemma qPochhammerInf_neg_six_eq {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf (-q ^ 6) (q ^ 6) =
    qPochhammerInf (-q ^ 2) (q ^ 2) * (qPochhammerInf (q ^ 2 * (-omega3)) (q ^ 2) *
      qPochhammerInf (q ^ 2 * (-omega3)⁻¹) (q ^ 2)) := by
  have h := qPochhammerInf_mul_neg_omega3 (q ^ 2) (norm_sq_lt_one hq)
  rw [show -(q ^ 2) ^ 3 = -q ^ 6 by ring, show (q ^ 2) ^ 3 = q ^ 6 by ring] at h
  linear_combination h

private lemma qPochhammerInf_omega3_pair {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf omega3 (q ^ 2) * qPochhammerInf omega3⁻¹ (q ^ 2) =
      3 * (qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have hq2 := norm_sq_lt_one hq
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 omega3,
    TauCeti.qPochhammerInf_eq_mul_shift hq2 omega3⁻¹, mul_comm omega3 (q ^ 2),
    mul_comm omega3⁻¹ (q ^ 2), qPochhammerInf_six_eq hq]
  set P := qPochhammerInf (q ^ 2 * omega3) (q ^ 2) * qPochhammerInf (q ^ 2 * omega3⁻¹) (q ^ 2)
  rw [show (1 - omega3) * qPochhammerInf (q ^ 2 * omega3) (q ^ 2) *
      ((1 - omega3⁻¹) * qPochhammerInf (q ^ 2 * omega3⁻¹) (q ^ 2)) = 3 * P by
    linear_combination P * one_sub_omega3_mul_one_sub_inv]
  field_simp [qPochhammerInf_q2_ne_zero hq]

private lemma qPochhammerInf_neg_omega3_pair {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-omega3) (q ^ 2) * qPochhammerInf (-omega3)⁻¹ (q ^ 2) =
      qPochhammerInf (-q ^ 6) (q ^ 6) / qPochhammerInf (-q ^ 2) (q ^ 2) := by
  have hq2 := norm_sq_lt_one hq
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 (-omega3),
    TauCeti.qPochhammerInf_eq_mul_shift hq2 (-omega3)⁻¹, mul_comm (-omega3) (q ^ 2),
    mul_comm (-omega3)⁻¹ (q ^ 2), qPochhammerInf_neg_six_eq hq]
  set P := qPochhammerInf (q ^ 2 * (-omega3)) (q ^ 2) *
    qPochhammerInf (q ^ 2 * (-omega3)⁻¹) (q ^ 2)
  rw [show (1 - (-omega3)) * qPochhammerInf (q ^ 2 * (-omega3)) (q ^ 2) *
      ((1 - (-omega3)⁻¹) * qPochhammerInf (q ^ 2 * (-omega3)⁻¹) (q ^ 2)) = P by
    linear_combination P * one_sub_neg_omega3_mul]
  field_simp [qPochhammerInf_neg_q2_ne_zero hq]

private lemma qC_omega3_q {q : ℂ} (hq0 : q ≠ 0) : qC omega3 q = -q / (1 + q + q ^ 2) := by
  rw [qC_def, omega3_add_inv, show -1 - q - q⁻¹ = -(1 + q + q ^ 2) / q by field_simp [hq0]; ring,
    inv_div, div_neg]; ring

private lemma qC_neg_omega3_q {q : ℂ} (hq0 : q ≠ 0) : qC (-omega3) q = -q / (1 - q + q ^ 2) := by
  rw [qC_def, neg_omega3_add_inv, show 1 - q - q⁻¹ = -(1 - q + q ^ 2) / q by field_simp [hq0]; ring,
    inv_div, div_neg]; ring

private lemma qC_q_omega3 {q : ℂ} (hq0 : q ≠ 0) : qC q omega3 = q / (1 + q + q ^ 2) := by
  rw [qC_swap, qC_omega3_q hq0]; ring

private lemma qC_q_neg_omega3 {q : ℂ} (hq0 : q ≠ 0) : qC q (-omega3) = q / (1 - q + q ^ 2) := by
  rw [qC_swap, qC_neg_omega3_q hq0]; ring

private lemma qD_mul_qC_mul_sub_qC_one {y z : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hyz : y + y⁻¹ ≠ z + z⁻¹) :
    qD y z * qC z y * (qC y 1 - qC z 1) = 1 := by
  have h1y := one_add_one_ne_of_ne_one hy0 hy1
  have h1z := one_add_one_ne_of_ne_one hz0 hz1
  have hfac : ∀ {w : ℂ}, w ≠ 0 → (1 : ℂ) + (1 : ℂ)⁻¹ ≠ w + w⁻¹ →
      (1 - w) * (1 - w⁻¹) * qC 1 w = 1 := fun {w} hw0 h1w ↦ by
    rw [show (1 - w) * (1 - w⁻¹) = (1 : ℂ) + (1 : ℂ)⁻¹ - w - w⁻¹ by field_simp [hw0]; ring,
      mul_comm]; exact qC_mul_sub h1w
  have hsub : qC z y * (qC y 1 - qC z 1) = qC 1 z * qC 1 y := by
    rw [qC_swap y 1, qC_swap z 1, show -qC 1 y - -qC 1 z = qC 1 z - qC 1 y by ring]
    exact qC_mul_sub_qC h1y h1z hyz.symm
  rw [qD_def, mul_assoc, hsub]
  calc (1 - z) * (1 - z⁻¹) * (1 - y) * (1 - y⁻¹) * (qC 1 z * qC 1 y)
      = ((1 - y) * (1 - y⁻¹) * qC 1 y) * ((1 - z) * (1 - z⁻¹) * qC 1 z) := by ring
    _ = 1 := by rw [hfac hy0 h1y, hfac hz0 h1z, mul_one]

end Helpers

/-! ### Core engines reducing base-$q^2$ identities to `cor_k_two` and `cor_k_three` -/

section Engines

private lemma baseQ2_univariate_split {f : ℕ → ℂ} {S : ℂ} (q : ℂ)
    (h0 : q = 0 → (∀ n : ℕ, f n = 0) ∧ S = 0)
    (hne : q ≠ 0 → (Summable fun n : ℕ ↦ ‖f n‖) ∧ HasSum f S) :
    (Summable fun n : ℕ ↦ ‖f n‖) ∧ HasSum f S := by
  by_cases hq0 : q = 0
  · obtain ⟨hf0, hS0⟩ := h0 hq0; rw [hS0]
    exact ⟨(summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)).congr fun n ↦ by simp [hf0 n],
      hasSum_zero.congr_fun fun n ↦ hf0 n⟩
  · exact hne hq0

private lemma baseQ2_univariate_of_cor_k_two {f : ℕ → ℂ} {y z q c S : ℂ} (hq : ‖q‖ < 1)
    (hy : y ≠ 0) (hz : z ≠ 0) (hyz : y + y⁻¹ ≠ z + z⁻¹)
    (hy1 : qPochhammerInf (q ^ 2 * y) (q ^ 2) ≠ 0)
    (hy2 : qPochhammerInf (q ^ 2 / y) (q ^ 2) ≠ 0)
    (hf : ∀ n : ℕ, f n = c * ((q ^ 2) ^ (n + 1) *
        (qPochhammer z (q ^ 2) (n + 1) * qPochhammer z⁻¹ (q ^ 2) (n + 1)) /
        (qPochhammer (q ^ 2 * y) (q ^ 2) (n + 1) * qPochhammer (q ^ 2 / y) (q ^ 2) (n + 1))))
    (hS : c * (qC z y * ((1 - y) * (1 - y⁻¹) -
        qPochhammerInf z (q ^ 2) * qPochhammerInf z⁻¹ (q ^ 2) /
          (qPochhammerInf (q ^ 2 * y) (q ^ 2) * qPochhammerInf (q ^ 2 / y) (q ^ 2))) - 1) = S) :
    (Summable fun n : ℕ ↦ ‖f n‖) ∧ HasSum f S := by
  have hq2 := norm_sq_lt_one hq
  let g : ℕ → ℂ := fun k ↦ (q ^ 2) ^ k *
    (qPochhammer z (q ^ 2) k * qPochhammer z⁻¹ (q ^ 2) k) /
    (qPochhammer (q ^ 2 * y) (q ^ 2) k * qPochhammer (q ^ 2 / y) (q ^ 2) k)
  have hf_norm : Summable fun n : ℕ ↦ ‖f n‖ :=
    (((summable_nat_add_iff 1 (f := fun k : ℕ ↦ ‖g k‖)).mpr
      (summable_norm_cor_k_two hq2 hy1 hy2)).mul_left ‖c‖).congr
      fun n ↦ by rw [← norm_mul, ← hf n]
  have hg1 : HasSum (fun n : ℕ ↦ g (n + 1)) (qC z y * ((1 - y) * (1 - y⁻¹) -
      qPochhammerInf z (q ^ 2) * qPochhammerInf z⁻¹ (q ^ 2) /
        (qPochhammerInf (q ^ 2 * y) (q ^ 2) * qPochhammerInf (q ^ 2 / y) (q ^ 2))) - 1) := by
    have hshift := (hasSum_nat_add_iff' 1 (f := g)).mpr (hasSum_cor_k_two hq2 hy hz hyz hy1 hy2)
    simpa only [Finset.sum_range_one, show g 0 = 1 by simp [g]] using hshift
  refine ⟨hf_norm, ?_⟩; rw [← hS]; exact (hg1.mul_left c).congr_fun fun n ↦ hf n

private lemma baseQ2_double_of_cor_k_three {f : ℕ × ℕ → ℂ} {y z q c S : ℂ} (hq : ‖q‖ < 1)
    (hy : y ≠ 0) (hy1 : y ≠ 1) (hz : z ≠ 0) (hz1 : z ≠ 1) (hyz : y + y⁻¹ ≠ z + z⁻¹)
    (hyq1 : qPochhammerInf (q ^ 2 * y) (q ^ 2) ≠ 0)
    (hyq2 : qPochhammerInf (q ^ 2 / y) (q ^ 2) ≠ 0)
    (hf : ∀ p : ℕ × ℕ, f p = c * ((q ^ 2) ^ (2 * (p.1 + 1) + p.2) *
        (qPochhammer y (q ^ 2) (p.1 + 1) * qPochhammer y⁻¹ (q ^ 2) (p.1 + 1) *
          (qPochhammer z (q ^ 2) (p.1 + 1 + p.2) * qPochhammer z⁻¹ (q ^ 2) (p.1 + 1 + p.2))) /
        (qPochhammer (q ^ 2 * 1) (q ^ 2) (p.1 + 1) * qPochhammer (q ^ 2 / 1) (q ^ 2) (p.1 + 1) *
          (qPochhammer (q ^ 2 * y) (q ^ 2) (p.1 + 1 + p.2) *
            qPochhammer (q ^ 2 / y) (q ^ 2) (p.1 + 1 + p.2)))))
    (hS : c * (qPochhammerInf (q ^ 2 * z) (q ^ 2) * qPochhammerInf (q ^ 2 / z) (q ^ 2) /
          qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 -
        qC z y * ((1 - y) * (1 - y⁻¹) -
          qPochhammerInf z (q ^ 2) * qPochhammerInf z⁻¹ (q ^ 2) /
            (qPochhammerInf (q ^ 2 * y) (q ^ 2) * qPochhammerInf (q ^ 2 / y) (q ^ 2)))) = S) :
    (Summable fun p : ℕ × ℕ ↦ ‖f p‖) ∧ HasSum f S := by
  have hq2 := norm_sq_lt_one hq
  have hx1 : qPochhammerInf (q ^ 2 * 1) (q ^ 2) ≠ 0 := by simpa using qPochhammerInf_q2_ne_zero hq
  have hx2 : qPochhammerInf (q ^ 2 / 1) (q ^ 2) ≠ 0 := by simpa using qPochhammerInf_q2_ne_zero hq
  let G : ℕ × ℕ → ℂ := fun p ↦ (q ^ 2) ^ (2 * p.1 + p.2) *
    (qPochhammer y (q ^ 2) p.1 * qPochhammer y⁻¹ (q ^ 2) p.1 *
      (qPochhammer z (q ^ 2) (p.1 + p.2) * qPochhammer z⁻¹ (q ^ 2) (p.1 + p.2))) /
    (qPochhammer (q ^ 2 * 1) (q ^ 2) p.1 * qPochhammer (q ^ 2 / 1) (q ^ 2) p.1 *
      (qPochhammer (q ^ 2 * y) (q ^ 2) (p.1 + p.2) * qPochhammer (q ^ 2 / y) (q ^ 2) (p.1 + p.2)))
  have hinj : Function.Injective fun p : ℕ × ℕ ↦ (p.1 + 1, p.2) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
  have hG_shift_norm : Summable fun p : ℕ × ℕ ↦ ‖G (p.1 + 1, p.2)‖ :=
    (summable_norm_cor_k_three hq2 hx1 hx2 hyq1 hyq2).comp_injective hinj
  let L₃ : ℂ := qPochhammerInf (q ^ 2 * z) (q ^ 2) * qPochhammerInf (q ^ 2 / z) (q ^ 2) /
    qPochhammerInf (q ^ 2) (q ^ 2) ^ 2
  let L₂ : ℂ := qC z y * ((1 - y) * (1 - y⁻¹) -
    qPochhammerInf z (q ^ 2) * qPochhammerInf z⁻¹ (q ^ 2) /
      (qPochhammerInf (q ^ 2 * y) (q ^ 2) * qPochhammerInf (q ^ 2 / y) (q ^ 2)))
  have hG_sum : HasSum G L₃ := by
    have h := hasSum_cor_k_three hq2 one_ne_zero hy hz
      (one_add_one_ne_of_ne_one hy hy1) (one_add_one_ne_of_ne_one hz hz1) hyz hx1 hx2 hyq1 hyq2
    have hL₃ : qD 1 y * qC z y * qC z 1 - qD 1 z * qC z y * qC y 1 *
          ((qPochhammerInf (q ^ 2 * z) (q ^ 2) * qPochhammerInf (q ^ 2 / z) (q ^ 2)) /
            (qPochhammerInf (q ^ 2 * y) (q ^ 2) * qPochhammerInf (q ^ 2 / y) (q ^ 2))) +
        qD y z * qC z y * (qC y 1 - qC z 1) *
          ((qPochhammerInf (q ^ 2 * z) (q ^ 2) * qPochhammerInf (q ^ 2 / z) (q ^ 2)) /
            (qPochhammerInf (q ^ 2 * 1) (q ^ 2) * qPochhammerInf (q ^ 2 / 1) (q ^ 2))) = L₃ := by
      rw [qD_one_left, qD_mul_qC_mul_sub_qC_one hy hy1 hz hz1 hyz]; simp [L₃, sq]
    rwa [hL₃] at h
  have hG0_sum : HasSum (fun n : ℕ ↦ G (0, n)) L₂ :=
    (hasSum_cor_k_two hq2 hy hz hyz hyq1 hyq2).congr_fun fun n ↦ by simp [G]
  have hshift_m : HasSum (fun m : ℕ ↦ ∑' n : ℕ, G (m + 1, n)) (L₃ - L₂) := by
    have hfib := hG_sum.prod_fiberwise fun m ↦ (hG_sum.summable.prod_factor m).hasSum
    simpa only [Finset.sum_range_one, hG0_sum.tsum_eq] using
      (hasSum_nat_add_iff' 1 (f := fun m : ℕ ↦ ∑' n : ℕ, G (m, n))).mpr hfib
  have hG1_sum : HasSum (fun p : ℕ × ℕ ↦ G (p.1 + 1, p.2)) (L₃ - L₂) :=
    (show (∑' p : ℕ × ℕ, G (p.1 + 1, p.2)) = L₃ - L₂ by
      rw [hG_shift_norm.of_norm.tsum_prod, hshift_m.tsum_eq]) ▸ hG_shift_norm.of_norm.hasSum
  refine ⟨(hG_shift_norm.mul_left ‖c‖).congr fun p ↦ by rw [← norm_mul, ← hf p], ?_⟩
  rw [← hS]; exact (hG1_sum.mul_left c).congr_fun fun p ↦ hf p

end Engines

/-! ### Base-$q^2$ univariate identities -/

section BaseQ2Univariate

private noncomputable abbrev b2TermA (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n + 1) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
    qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 5)) (q ^ 2) *
    qPochhammer (q ^ 6) (q ^ 6) n
private noncomputable abbrev b2RhsA (q : ℂ) : ℂ :=
  qPochhammerInf (q ^ 6) (q ^ 6) / (1 + q + q ^ 2) -
    qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) ^ 2 / (1 - q ^ 3)

private lemma baseQ2_a_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖b2TermA q n‖) ∧ HasSum (b2TermA q) (b2RhsA q) := by
  refine baseQ2_univariate_split q (fun hq0 ↦ by
    subst hq0; exact ⟨fun n ↦ by simp [zero_pow (Nat.succ_ne_zero _)], by simp [b2RhsA]⟩)
    fun hq0 ↦ ?_
  let c : ℂ := qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) ^ 2 / (3 * q * (1 - q))
  refine baseQ2_univariate_of_cor_k_two (y := q) (z := omega3) (c := c) hq hq0 omega3_ne_zero
    (q_add_inv_ne_omega3 hq hq0)
    (by simpa [show q ^ 2 * q = q ^ 3 by ring] using qPochhammerInf_q3_ne_zero hq)
    (by simpa [show q ^ 2 / q = q by field_simp [hq0]] using qPochhammerInf_q_ne_zero hq) ?_ ?_
  · intro n; dsimp only [b2TermA, c]
    rw [show q ^ (2 * n + 3) = q * (q ^ 2) ^ (n + 1) by ring,
      show q ^ (2 * n + 2) = q ^ 2 * (q ^ 2) ^ n by ring,
      show q ^ (2 * n + 5) = q ^ 3 * (q ^ 2) ^ (n + 1) by ring,
      qPochhammerInf_shift_div (norm_sq_lt_one hq) (n + 1) (qPoch_q_ne hq (n + 1)),
      qPochhammerInf_shift_div (norm_sq_lt_one hq) n (qPoch_q2_ne hq n),
      qPochhammerInf_shift_div (norm_sq_lt_one hq) (n + 1) (qPoch_q3_ne hq (n + 1)),
      qPochhammer_six_eq, qPochhammer_omega3_pair_succ, show q ^ 2 * q = q ^ 3 by ring,
      show q ^ 2 / q = q by field_simp [hq0], ← qPochhammerInf_q_cube_mul_q hq,
      show (q ^ 2) ^ (n + 1) = q * q ^ (2 * n + 1) by ring]
    field_simp [hq0, one_sub_q_ne_zero hq, qPoch_q_ne hq (n + 1), qPoch_q2_ne hq n,
      qPoch_q3_ne hq (n + 1)]
  · dsimp only [b2RhsA, c]
    rw [qC_omega3_q hq0, qPochhammerInf_omega3_pair hq, show q ^ 2 * q = q ^ 3 by ring,
      show q ^ 2 / q = q by field_simp [hq0], ← qPochhammerInf_q_cube_mul_q hq,
      show 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) by ring]
    field_simp [hq0, one_sub_q_ne_zero hq, one_add_q_add_sq_ne_zero hq,
      qPochhammerInf_q_ne_zero hq, qPochhammerInf_q2_ne_zero hq, qPochhammerInf_q3_ne_zero hq]; ring

/-- Absolute summability for `\label{thm B'}`(a) when $\lVert q \rVert < 1$. -/
theorem summable_norm_baseQ2_a {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ (2 * n + 1) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
      qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 5)) (q ^ 2) *
      qPochhammer (q ^ 6) (q ^ 6) n‖ := (baseQ2_a_core hq).1

/-- Univariate identity (`\label{thm B'}`(a), `HasSum` form) for $\lVert q \rVert < 1$. -/
theorem hasSum_baseQ2_a {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (2 * n + 1) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
        qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 5)) (q ^ 2) *
        qPochhammer (q ^ 6) (q ^ 6) n)
      (qPochhammerInf (q ^ 6) (q ^ 6) / (1 + q + q ^ 2) -
        qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) ^ 2 / (1 - q ^ 3)) :=
  (baseQ2_a_core hq).2

/-- Base-$q^2$ univariate identity (`\label{thm B'}`(a), `tsum` form) for $\lVert q \rVert < 1$. -/
theorem tsum_baseQ2_a {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n + 1) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
        qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 5)) (q ^ 2) *
        qPochhammer (q ^ 6) (q ^ 6) n) =
      qPochhammerInf (q ^ 6) (q ^ 6) / (1 + q + q ^ 2) -
        qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) ^ 2 /
          (1 - q ^ 3) := (hasSum_baseQ2_a hq).tsum_eq

private noncomputable abbrev b2TermB (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n + 1) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
    qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 5)) (q ^ 2) *
    qPochhammer (-q ^ 6) (q ^ 6) n
private noncomputable abbrev b2RhsB (q : ℂ) : ℂ :=
  (qPochhammerInf (-q ^ 6) (q ^ 6) - qPochhammerInf (-q ^ 2) (q ^ 2) *
    qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf q (q ^ 2)) / (1 - q + q ^ 2)

private lemma baseQ2_b_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖b2TermB q n‖) ∧ HasSum (b2TermB q) (b2RhsB q) := by
  refine baseQ2_univariate_split q (fun hq0 ↦ by
    subst hq0; exact ⟨fun n ↦ by simp [zero_pow (Nat.succ_ne_zero _)], by simp⟩)
    fun hq0 ↦ ?_
  let c : ℂ := qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) *
    qPochhammerInf q (q ^ 2) / q
  refine baseQ2_univariate_of_cor_k_two (y := q) (z := -omega3) (c := c) hq hq0
    (neg_ne_zero.mpr omega3_ne_zero) (q_add_inv_ne_neg_omega3 hq hq0)
    (by simpa [show q ^ 2 * q = q ^ 3 by ring] using qPochhammerInf_q3_ne_zero hq)
    (by simpa [show q ^ 2 / q = q by field_simp [hq0]] using qPochhammerInf_q_ne_zero hq) ?_ ?_
  · intro n; dsimp only [b2TermB, c]
    rw [show q ^ (2 * n + 3) = q * (q ^ 2) ^ (n + 1) by ring,
      show -q ^ (2 * n + 2) = (-q ^ 2) * (q ^ 2) ^ n by ring,
      show q ^ (2 * n + 5) = q ^ 3 * (q ^ 2) ^ (n + 1) by ring,
      qPochhammerInf_shift_div (norm_sq_lt_one hq) (n + 1) (qPoch_q_ne hq (n + 1)),
      qPochhammerInf_shift_div (norm_sq_lt_one hq) n (qPoch_neg_q2_ne hq n),
      qPochhammerInf_shift_div (norm_sq_lt_one hq) (n + 1) (qPoch_q3_ne hq (n + 1)),
      qPochhammer_neg_six_eq, qPochhammer_neg_omega3_pair_succ, show q ^ 2 * q = q ^ 3 by ring,
      show q ^ 2 / q = q by field_simp [hq0],
      show (q ^ 2) ^ (n + 1) = q * q ^ (2 * n + 1) by ring]
    field_simp [hq0, qPoch_q_ne hq (n + 1), qPoch_neg_q2_ne hq n, qPoch_q3_ne hq (n + 1)]
  · dsimp only [b2RhsB, c]
    rw [qC_neg_omega3_q hq0, qPochhammerInf_neg_omega3_pair hq,
      show q ^ 2 * q = q ^ 3 by ring, show q ^ 2 / q = q by field_simp [hq0]]
    field_simp [hq0, one_sub_q_add_sq_ne_zero hq, qPochhammerInf_q_ne_zero hq,
      qPochhammerInf_neg_q2_ne_zero hq, qPochhammerInf_q3_ne_zero hq]; ring

/-- Absolute summability for `\label{thm B'}`(b) when $\lVert q \rVert < 1$. -/
theorem summable_norm_baseQ2_b {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ (2 * n + 1) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
      qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 5)) (q ^ 2) *
      qPochhammer (-q ^ 6) (q ^ 6) n‖ := (baseQ2_b_core hq).1

/-- Univariate identity (`\label{thm B'}`(b), `HasSum` form) for $\lVert q \rVert < 1$. -/
theorem hasSum_baseQ2_b {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (2 * n + 1) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
        qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 5)) (q ^ 2) *
        qPochhammer (-q ^ 6) (q ^ 6) n)
      ((qPochhammerInf (-q ^ 6) (q ^ 6) - qPochhammerInf (-q ^ 2) (q ^ 2) *
        qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf q (q ^ 2)) /
        (1 - q + q ^ 2)) := (baseQ2_b_core hq).2

/-- Base-$q^2$ univariate identity (`\label{thm B'}`(b), `tsum` form) for $\lVert q \rVert < 1$. -/
theorem tsum_baseQ2_b {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n + 1) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
        qPochhammerInf (-q ^ (2 * n + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 5)) (q ^ 2) *
        qPochhammer (-q ^ 6) (q ^ 6) n) =
      (qPochhammerInf (-q ^ 6) (q ^ 6) - qPochhammerInf (-q ^ 2) (q ^ 2) *
        qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf q (q ^ 2)) /
        (1 - q + q ^ 2) := (hasSum_baseQ2_b hq).tsum_eq

private noncomputable abbrev b2TermC (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n + 1) / (qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) *
    qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) *
    qPochhammer (q ^ 6) (q ^ 6) (n + 1))
private noncomputable abbrev b2RhsC (q : ℂ) : ℂ :=
  ((1 - q) / (qPochhammerInf q (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) -
    1 / qPochhammerInf (q ^ 6) (q ^ 6)) / (1 + q + q ^ 2)

private lemma baseQ2_c_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖b2TermC q n‖) ∧ HasSum (b2TermC q) (b2RhsC q) := by
  refine baseQ2_univariate_split q (fun hq0 ↦ by
    subst hq0; exact ⟨fun n ↦ by simp [zero_pow (Nat.succ_ne_zero _)], by simp⟩)
    fun hq0 ↦ ?_
  let c : ℂ := -1 / ((1 - q) * qPochhammerInf q (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2))
  refine baseQ2_univariate_of_cor_k_two (y := omega3) (z := q) (c := c) hq omega3_ne_zero hq0
    (q_add_inv_ne_omega3 hq hq0).symm (qPochhammerInf_q2_omega3_ne_zero hq)
    (by rw [div_eq_mul_inv]; exact qPochhammerInf_q2_omega3_inv_ne_zero hq) ?_ ?_
  · intro n; dsimp only [b2TermC, c]
    rw [show q ^ (2 * n + 1) = q * (q ^ 2) ^ n by ring,
      show q ^ (2 * n + 3) = q * (q ^ 2) ^ (n + 1) by ring,
      show q ^ (2 * n + 4) = q ^ 2 * (q ^ 2) ^ (n + 1) by ring,
      qPochhammerInf_shift_div (norm_sq_lt_one hq) n (qPoch_q_ne hq n),
      qPochhammerInf_shift_div (norm_sq_lt_one hq) (n + 1) (qPoch_q_ne hq (n + 1)),
      qPochhammerInf_shift_div (norm_sq_lt_one hq) (n + 1) (qPoch_q2_ne hq (n + 1)),
      qPochhammer_six_eq, qPochhammer_q_inv_succ hq0 n,
      show (q ^ 2) ^ (n + 1) = q * q ^ (2 * n + 1) by ring, div_eq_mul_inv (q ^ 2) omega3]
    field_simp [hq0, one_sub_q_ne_zero hq, qPochhammerInf_q_ne_zero hq,
      qPochhammerInf_q2_ne_zero hq, qPoch_q_ne hq n, qPoch_q_ne hq (n + 1),
      qPoch_q2_ne hq (n + 1), qPoch_q2_omega3_ne hq (n + 1),
      qPoch_q2_omega3_inv_ne hq (n + 1)]; ring
  · dsimp only [b2RhsC, c]
    rw [qC_q_omega3 hq0, one_sub_omega3_mul_one_sub_inv, qPochhammerInf_q_inv hq hq0,
      div_eq_mul_inv (q ^ 2) omega3, qPochhammerInf_six_eq hq]
    field_simp [hq0, one_sub_q_ne_zero hq, one_add_q_add_sq_ne_zero hq,
      qPochhammerInf_q_ne_zero hq, qPochhammerInf_q2_ne_zero hq, qPochhammerInf_q6_ne_zero hq,
      qPochhammerInf_q2_omega3_ne_zero hq, qPochhammerInf_q2_omega3_inv_ne_zero hq]; ring

/-- Absolute summability for `\label{thm B'}`(c) when $\lVert q \rVert < 1$. -/
theorem summable_norm_baseQ2_c {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ (2 * n + 1) /
      (qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
        qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) * qPochhammer (q ^ 6) (q ^ 6) (n + 1))‖ :=
  (baseQ2_c_core hq).1

/-- Univariate identity (`\label{thm B'}`(c), `HasSum` form) for $\lVert q \rVert < 1$. -/
theorem hasSum_baseQ2_c {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (2 * n + 1) /
        (qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
          qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) * qPochhammer (q ^ 6) (q ^ 6) (n + 1)))
      (((1 - q) / (qPochhammerInf q (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) -
        1 / qPochhammerInf (q ^ 6) (q ^ 6)) / (1 + q + q ^ 2)) := (baseQ2_c_core hq).2

/-- Base-$q^2$ univariate identity (`\label{thm B'}`(c), `tsum` form) for $\lVert q \rVert < 1$. -/
theorem tsum_baseQ2_c {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n + 1) /
        (qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
          qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) * qPochhammer (q ^ 6) (q ^ 6) (n + 1))) =
      ((1 - q) / (qPochhammerInf q (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) -
        1 / qPochhammerInf (q ^ 6) (q ^ 6)) / (1 + q + q ^ 2) := (hasSum_baseQ2_c hq).tsum_eq

private noncomputable abbrev b2TermD (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n + 1) / (qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) *
    qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) * qPochhammerInf (-q ^ (2 * n + 4)) (q ^ 2) *
    qPochhammer (-q ^ 6) (q ^ 6) (n + 1))
private noncomputable abbrev b2RhsD (q : ℂ) : ℂ :=
  (1 / (qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) *
    qPochhammerInf q (q ^ 2)) - 1 / qPochhammerInf (-q ^ 6) (q ^ 6)) / (1 - q + q ^ 2)

private lemma baseQ2_d_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖b2TermD q n‖) ∧ HasSum (b2TermD q) (b2RhsD q) := by
  refine baseQ2_univariate_split q (fun hq0 ↦ by
    subst hq0; exact ⟨fun n ↦ by simp [zero_pow (Nat.succ_ne_zero _)], by simp⟩)
    fun hq0 ↦ ?_
  let c : ℂ := -1 / ((1 - q) ^ 2 * qPochhammerInf (-q ^ 2) (q ^ 2) *
    qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf q (q ^ 2))
  refine baseQ2_univariate_of_cor_k_two (y := -omega3) (z := q) (c := c) hq
    (neg_ne_zero.mpr omega3_ne_zero) hq0 (q_add_inv_ne_neg_omega3 hq hq0).symm
    (qPochhammerInf_q2_neg_omega3_ne_zero hq)
    (by rw [div_eq_mul_inv]; exact qPochhammerInf_q2_neg_omega3_inv_ne_zero hq) ?_ ?_
  · intro n; dsimp only [b2TermD, c]
    rw [show q ^ (2 * n + 1) = q * (q ^ 2) ^ n by ring,
      show q ^ (2 * n + 3) = q * (q ^ 2) ^ (n + 1) by ring,
      show -q ^ (2 * n + 4) = (-q ^ 2) * (q ^ 2) ^ (n + 1) by ring,
      qPochhammerInf_shift_div (norm_sq_lt_one hq) n (qPoch_q_ne hq n),
      qPochhammerInf_shift_div (norm_sq_lt_one hq) (n + 1) (qPoch_q_ne hq (n + 1)),
      qPochhammerInf_shift_div (norm_sq_lt_one hq) (n + 1) (qPoch_neg_q2_ne hq (n + 1)),
      qPochhammer_neg_six_eq, qPochhammer_q_inv_succ hq0 n,
      show (q ^ 2) ^ (n + 1) = q * q ^ (2 * n + 1) by ring,
      div_eq_mul_inv (q ^ 2) (-omega3), ← qPochhammerInf_q_cube_mul_q hq]
    field_simp [hq0, one_sub_q_ne_zero hq, qPochhammerInf_neg_q2_ne_zero hq,
      qPochhammerInf_q3_ne_zero hq, qPoch_q_ne hq n, qPoch_q_ne hq (n + 1),
      qPoch_neg_q2_ne hq (n + 1), qPoch_q2_neg_omega3_ne hq (n + 1),
      qPoch_q2_neg_omega3_inv_ne hq (n + 1)]; ring
  · dsimp only [b2RhsD, c]
    rw [qC_q_neg_omega3 hq0, qPochhammerInf_q_inv hq hq0, div_eq_mul_inv (q ^ 2) (-omega3),
      qPochhammerInf_neg_six_eq hq, one_sub_neg_omega3_mul, ← qPochhammerInf_q_cube_mul_q hq]
    field_simp [hq0, one_sub_q_ne_zero hq, one_sub_q_add_sq_ne_zero hq,
      qPochhammerInf_neg_q2_ne_zero hq, qPochhammerInf_q3_ne_zero hq,
      qPochhammerInf_q2_neg_omega3_ne_zero hq, qPochhammerInf_q2_neg_omega3_inv_ne_zero hq]; ring

/-- Absolute summability for `\label{thm B'}`(d) when $\lVert q \rVert < 1$. -/
theorem summable_norm_baseQ2_d {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ (2 * n + 1) /
      (qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
        qPochhammerInf (-q ^ (2 * n + 4)) (q ^ 2) * qPochhammer (-q ^ 6) (q ^ 6) (n + 1))‖ :=
  (baseQ2_d_core hq).1

/-- Univariate identity (`\label{thm B'}`(d), `HasSum` form) for $\lVert q \rVert < 1$. -/
theorem hasSum_baseQ2_d {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (2 * n + 1) /
        (qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
          qPochhammerInf (-q ^ (2 * n + 4)) (q ^ 2) * qPochhammer (-q ^ 6) (q ^ 6) (n + 1)))
      ((1 / (qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) *
        qPochhammerInf q (q ^ 2)) - 1 / qPochhammerInf (-q ^ 6) (q ^ 6)) /
        (1 - q + q ^ 2)) := (baseQ2_d_core hq).2

/-- Base-$q^2$ univariate identity (`\label{thm B'}`(d), `tsum` form) for $\lVert q \rVert < 1$. -/
theorem tsum_baseQ2_d {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n + 1) /
        (qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
          qPochhammerInf (-q ^ (2 * n + 4)) (q ^ 2) * qPochhammer (-q ^ 6) (q ^ 6) (n + 1))) =
      (1 / (qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) *
        qPochhammerInf q (q ^ 2)) - 1 / qPochhammerInf (-q ^ 6) (q ^ 6)) /
        (1 - q + q ^ 2) := (hasSum_baseQ2_d hq).tsum_eq

end BaseQ2Univariate

/-! ### Base-$q^2$ double-series identities -/

section BaseQ2Double

private noncomputable abbrev b2DoubleTermA (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  q ^ (4 * (p.1 + 1) + 2 * p.2) *
    (qPochhammer q (q ^ 2) (p.1 + 1) * qPochhammer q⁻¹ (q ^ 2) (p.1 + 1) *
      qPochhammer (q ^ 6) (q ^ 6) (p.1 + p.2)) /
    (qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2) *
      qPochhammer (q ^ 3) (q ^ 2) (p.1 + 1 + p.2) * qPochhammer q (q ^ 2) (p.1 + 1 + p.2))
private noncomputable abbrev b2DoubleRhsA (q : ℂ) : ℂ :=
  (1 / 3) * (qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 2) (q ^ 2) ^ 3) -
    q * qPochhammerInf (q ^ 6) (q ^ 6) /
      ((1 - q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) -
    (1 - q) ^ 2 / (3 * (1 + q + q ^ 2))

private lemma baseQ2_double_a_core {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (Summable fun p : ℕ × ℕ ↦ ‖b2DoubleTermA q p‖) ∧ HasSum (b2DoubleTermA q) (b2DoubleRhsA q) := by
  refine baseQ2_double_of_cor_k_three (y := q) (z := omega3) (c := 1 / 3) hq hq0 (q_ne_one hq)
    omega3_ne_zero omega3_ne_one (q_add_inv_ne_omega3 hq hq0)
    (by simpa [show q ^ 2 * q = q ^ 3 by ring] using qPochhammerInf_q3_ne_zero hq)
    (by simpa [show q ^ 2 / q = q by field_simp [hq0]] using qPochhammerInf_q_ne_zero hq) ?_ ?_
  · intro p; dsimp only [b2DoubleTermA]
    rw [show p.1 + 1 + p.2 = p.1 + p.2 + 1 by omega, qPochhammer_omega3_pair_succ,
      qPochhammer_six_eq, mul_one, div_one, show q ^ 2 * q = q ^ 3 by ring,
      show q ^ 2 / q = q by field_simp [hq0],
      show (q ^ 2) ^ (2 * (p.1 + 1) + p.2) = q ^ (4 * (p.1 + 1) + 2 * p.2) by
        rw [← pow_mul]; congr 1; ring]
    field_simp [qPoch_q_ne hq (p.1 + p.2 + 1), qPoch_q3_ne hq (p.1 + p.2 + 1),
      qPoch_q2_ne hq (p.1 + 1), qPoch_q2_ne hq (p.1 + p.2)]
  · dsimp only [b2DoubleRhsA]
    rw [div_eq_mul_inv (q ^ 2) omega3, qC_omega3_q hq0, qPochhammerInf_omega3_pair hq,
      qPochhammerInf_six_eq hq, show q ^ 2 * q = q ^ 3 by ring,
      show q ^ 2 / q = q by field_simp [hq0], ← qPochhammerInf_q_cube_mul_q hq,
      show 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) by ring]
    field_simp [hq0, one_sub_q_ne_zero hq, one_add_q_add_sq_ne_zero hq,
      qPochhammerInf_q2_ne_zero hq, qPochhammerInf_q3_ne_zero hq]; ring

/-- Absolute summability for `\label{thm DS-4}`(a) when $\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem summable_norm_baseQ2_double_a {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (4 * (p.1 + 1) + 2 * p.2) *
      (qPochhammer q (q ^ 2) (p.1 + 1) * qPochhammer q⁻¹ (q ^ 2) (p.1 + 1) *
        qPochhammer (q ^ 6) (q ^ 6) (p.1 + p.2)) /
      (qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2) *
        qPochhammer (q ^ 3) (q ^ 2) (p.1 + 1 + p.2) * qPochhammer q (q ^ 2) (p.1 + 1 + p.2))‖ :=
  (baseQ2_double_a_core hq hq0).1

/-- Double-series (`\label{thm DS-4}`(a), `HasSum`) for $\lVert q \rVert < 1$, $q \ne 0$. -/
theorem hasSum_baseQ2_double_a {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (4 * (p.1 + 1) + 2 * p.2) *
        (qPochhammer q (q ^ 2) (p.1 + 1) * qPochhammer q⁻¹ (q ^ 2) (p.1 + 1) *
          qPochhammer (q ^ 6) (q ^ 6) (p.1 + p.2)) /
        (qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2) *
          qPochhammer (q ^ 3) (q ^ 2) (p.1 + 1 + p.2) * qPochhammer q (q ^ 2) (p.1 + 1 + p.2)))
      ((1 / 3) * (qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 2) (q ^ 2) ^ 3) -
        q * qPochhammerInf (q ^ 6) (q ^ 6) /
          ((1 - q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) -
        (1 - q) ^ 2 / (3 * (1 + q + q ^ 2))) := (baseQ2_double_a_core hq hq0).2

/-- Double-series identity (`\label{thm DS-4}`(a), `tsum`) for $\lVert q \rVert < 1$, $q \ne 0$. -/
theorem tsum_baseQ2_double_a {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' p : ℕ × ℕ, q ^ (4 * (p.1 + 1) + 2 * p.2) *
        (qPochhammer q (q ^ 2) (p.1 + 1) * qPochhammer q⁻¹ (q ^ 2) (p.1 + 1) *
          qPochhammer (q ^ 6) (q ^ 6) (p.1 + p.2)) /
        (qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2) *
          qPochhammer (q ^ 3) (q ^ 2) (p.1 + 1 + p.2) * qPochhammer q (q ^ 2) (p.1 + 1 + p.2))) =
      (1 / 3) * (qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 2) (q ^ 2) ^ 3) -
        q * qPochhammerInf (q ^ 6) (q ^ 6) /
          ((1 - q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) -
        (1 - q) ^ 2 / (3 * (1 + q + q ^ 2)) := (hasSum_baseQ2_double_a hq hq0).tsum_eq

/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-4}`(a) for $\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem tsum_tsum_baseQ2_double_a {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (4 * (m + 1) + 2 * n) *
        (qPochhammer q (q ^ 2) (m + 1) * qPochhammer q⁻¹ (q ^ 2) (m + 1) *
          qPochhammer (q ^ 6) (q ^ 6) (m + n)) /
        (qPochhammer (q ^ 2) (q ^ 2) (m + 1) ^ 2 * qPochhammer (q ^ 2) (q ^ 2) (m + n) *
          qPochhammer (q ^ 3) (q ^ 2) (m + 1 + n) * qPochhammer q (q ^ 2) (m + 1 + n))) =
      (1 / 3) * (qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 2) (q ^ 2) ^ 3) -
        q * qPochhammerInf (q ^ 6) (q ^ 6) /
          ((1 - q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) -
        (1 - q) ^ 2 / (3 * (1 + q + q ^ 2)) := by
  rw [← (hasSum_baseQ2_double_a hq hq0).summable.tsum_prod]; exact tsum_baseQ2_double_a hq hq0

private noncomputable abbrev b2DoubleTermB (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  q ^ (4 * (p.1 + 1) + 2 * p.2) *
    (qPochhammer q (q ^ 2) (p.1 + 1) * qPochhammer q⁻¹ (q ^ 2) (p.1 + 1) *
      qPochhammer (-q ^ 6) (q ^ 6) (p.1 + p.2)) /
    (qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 * qPochhammer (-q ^ 2) (q ^ 2) (p.1 + p.2) *
      qPochhammer (q ^ 3) (q ^ 2) (p.1 + 1 + p.2) * qPochhammer q (q ^ 2) (p.1 + 1 + p.2))
private noncomputable abbrev b2DoubleRhsB (q : ℂ) : ℂ :=
  qPochhammerInf (-q ^ 6) (q ^ 6) /
      (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 4)) -
    q * qPochhammerInf (-q ^ 6) (q ^ 6) /
      ((1 - q + q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) *
        qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf q (q ^ 2)) -
    (1 - q) ^ 2 / (1 - q + q ^ 2)

private lemma baseQ2_double_b_core {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (Summable fun p : ℕ × ℕ ↦ ‖b2DoubleTermB q p‖) ∧ HasSum (b2DoubleTermB q) (b2DoubleRhsB q) := by
  refine baseQ2_double_of_cor_k_three (y := q) (z := -omega3) (c := 1) hq hq0 (q_ne_one hq)
    (neg_ne_zero.mpr omega3_ne_zero) (fun h ↦ omega3_ne_neg_one (neg_eq_iff_eq_neg.mp h))
    (q_add_inv_ne_neg_omega3 hq hq0)
    (by simpa [show q ^ 2 * q = q ^ 3 by ring] using qPochhammerInf_q3_ne_zero hq)
    (by simpa [show q ^ 2 / q = q by field_simp [hq0]] using qPochhammerInf_q_ne_zero hq) ?_ ?_
  · intro p; dsimp only [b2DoubleTermB]
    rw [show p.1 + 1 + p.2 = p.1 + p.2 + 1 by omega, qPochhammer_neg_omega3_pair_succ,
      qPochhammer_neg_six_eq, mul_one, div_one, one_mul, show q ^ 2 * q = q ^ 3 by ring,
      show q ^ 2 / q = q by field_simp [hq0],
      show (q ^ 2) ^ (2 * (p.1 + 1) + p.2) = q ^ (4 * (p.1 + 1) + 2 * p.2) by
        rw [← pow_mul]; congr 1; ring]
    field_simp [qPoch_q_ne hq (p.1 + p.2 + 1), qPoch_q3_ne hq (p.1 + p.2 + 1),
      qPoch_q2_ne hq (p.1 + 1), qPoch_neg_q2_ne hq (p.1 + p.2)]
  · have h4 : qPochhammerInf (q ^ 4) (q ^ 4) =
        qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) := by
      have hs := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) (norm_sq_lt_one hq)
      rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hs; exact hs
    dsimp only [b2DoubleRhsB]
    rw [div_eq_mul_inv (q ^ 2) (-omega3), qC_neg_omega3_q hq0, qPochhammerInf_neg_omega3_pair hq,
      qPochhammerInf_neg_six_eq hq, show q ^ 2 * q = q ^ 3 by ring,
      show q ^ 2 / q = q by field_simp [hq0], h4]
    field_simp [hq0, one_sub_q_add_sq_ne_zero hq, qPochhammerInf_q2_ne_zero hq,
      qPochhammerInf_neg_q2_ne_zero hq, qPochhammerInf_q3_ne_zero hq,
      qPochhammerInf_q_ne_zero hq]; ring

/-- Absolute summability for `\label{thm DS-4}`(b) when $\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem summable_norm_baseQ2_double_b {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (4 * (p.1 + 1) + 2 * p.2) *
      (qPochhammer q (q ^ 2) (p.1 + 1) * qPochhammer q⁻¹ (q ^ 2) (p.1 + 1) *
        qPochhammer (-q ^ 6) (q ^ 6) (p.1 + p.2)) /
      (qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 * qPochhammer (-q ^ 2) (q ^ 2) (p.1 + p.2) *
        qPochhammer (q ^ 3) (q ^ 2) (p.1 + 1 + p.2) * qPochhammer q (q ^ 2) (p.1 + 1 + p.2))‖ :=
  (baseQ2_double_b_core hq hq0).1

/-- Double-series (`\label{thm DS-4}`(b), `HasSum`) for $\lVert q \rVert < 1$, $q \ne 0$. -/
theorem hasSum_baseQ2_double_b {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (4 * (p.1 + 1) + 2 * p.2) *
        (qPochhammer q (q ^ 2) (p.1 + 1) * qPochhammer q⁻¹ (q ^ 2) (p.1 + 1) *
          qPochhammer (-q ^ 6) (q ^ 6) (p.1 + p.2)) /
        (qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 * qPochhammer (-q ^ 2) (q ^ 2) (p.1 + p.2) *
          qPochhammer (q ^ 3) (q ^ 2) (p.1 + 1 + p.2) * qPochhammer q (q ^ 2) (p.1 + 1 + p.2)))
      (qPochhammerInf (-q ^ 6) (q ^ 6) /
          (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 4)) -
        q * qPochhammerInf (-q ^ 6) (q ^ 6) /
          ((1 - q + q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) *
            qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf q (q ^ 2)) -
        (1 - q) ^ 2 / (1 - q + q ^ 2)) := (baseQ2_double_b_core hq hq0).2

/-- Double-series identity (`\label{thm DS-4}`(b), `tsum`) for $\lVert q \rVert < 1$, $q \ne 0$. -/
theorem tsum_baseQ2_double_b {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' p : ℕ × ℕ, q ^ (4 * (p.1 + 1) + 2 * p.2) *
        (qPochhammer q (q ^ 2) (p.1 + 1) * qPochhammer q⁻¹ (q ^ 2) (p.1 + 1) *
          qPochhammer (-q ^ 6) (q ^ 6) (p.1 + p.2)) /
        (qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 * qPochhammer (-q ^ 2) (q ^ 2) (p.1 + p.2) *
          qPochhammer (q ^ 3) (q ^ 2) (p.1 + 1 + p.2) * qPochhammer q (q ^ 2) (p.1 + 1 + p.2))) =
      qPochhammerInf (-q ^ 6) (q ^ 6) /
          (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 4)) -
        q * qPochhammerInf (-q ^ 6) (q ^ 6) /
          ((1 - q + q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) *
            qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf q (q ^ 2)) -
        (1 - q) ^ 2 / (1 - q + q ^ 2) := (hasSum_baseQ2_double_b hq hq0).tsum_eq

/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-4}`(b) for $\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem tsum_tsum_baseQ2_double_b {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (4 * (m + 1) + 2 * n) *
        (qPochhammer q (q ^ 2) (m + 1) * qPochhammer q⁻¹ (q ^ 2) (m + 1) *
          qPochhammer (-q ^ 6) (q ^ 6) (m + n)) /
        (qPochhammer (q ^ 2) (q ^ 2) (m + 1) ^ 2 * qPochhammer (-q ^ 2) (q ^ 2) (m + n) *
          qPochhammer (q ^ 3) (q ^ 2) (m + 1 + n) * qPochhammer q (q ^ 2) (m + 1 + n))) =
      qPochhammerInf (-q ^ 6) (q ^ 6) /
          (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 4)) -
        q * qPochhammerInf (-q ^ 6) (q ^ 6) /
          ((1 - q + q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) *
            qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf q (q ^ 2)) -
        (1 - q) ^ 2 / (1 - q + q ^ 2) := by
  rw [← (hasSum_baseQ2_double_b hq hq0).summable.tsum_prod]; exact tsum_baseQ2_double_b hq hq0

private noncomputable abbrev b2DoubleTermC (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  q ^ (4 * (p.1 + 1) + 2 * p.2) *
    (qPochhammer (-q ^ 6) (q ^ 6) p.1 * qPochhammer q (q ^ 2) (p.1 + 1 + p.2) *
      qPochhammer q⁻¹ (q ^ 2) (p.1 + 1 + p.2) *
      qPochhammer (-q ^ 2) (q ^ 2) (p.1 + 1 + p.2)) /
    (qPochhammer (-q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
      qPochhammer (-q ^ 6) (q ^ 6) (p.1 + 1 + p.2))
private noncomputable abbrev b2DoubleRhsC (q : ℂ) : ℂ :=
  qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 +
    q * (qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) *
      qPochhammerInf q⁻¹ (q ^ 2)) / ((1 - q + q ^ 2) * qPochhammerInf (-q ^ 6) (q ^ 6)) -
    q / (1 - q + q ^ 2)

private lemma baseQ2_double_c_core {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (Summable fun p : ℕ × ℕ ↦ ‖b2DoubleTermC q p‖) ∧ HasSum (b2DoubleTermC q) (b2DoubleRhsC q) := by
  have hy2 : qPochhammerInf (q ^ 2 / (-omega3)) (q ^ 2) ≠ 0 := by
    rw [div_eq_mul_inv]; exact qPochhammerInf_q2_neg_omega3_inv_ne_zero hq
  refine baseQ2_double_of_cor_k_three (y := -omega3) (z := q) (c := 1) hq
    (neg_ne_zero.mpr omega3_ne_zero) (fun h ↦ omega3_ne_neg_one (neg_eq_iff_eq_neg.mp h))
    hq0 (q_ne_one hq) (q_add_inv_ne_neg_omega3 hq hq0).symm
    (qPochhammerInf_q2_neg_omega3_ne_zero hq) hy2 ?_ ?_
  · intro p; dsimp only [b2DoubleTermC]
    rw [qPochhammer_neg_omega3_pair_succ, qPochhammer_neg_six_eq (k := p.1),
      qPochhammer_neg_six_eq (k := p.1 + 1 + p.2), mul_one, div_one, one_mul,
      div_eq_mul_inv (q ^ 2) (-omega3),
      show (q ^ 2) ^ (2 * (p.1 + 1) + p.2) = q ^ (4 * (p.1 + 1) + 2 * p.2) by
        rw [← pow_mul]; congr 1; ring]
    set N1 := qPochhammer (q ^ 2 * (-omega3)) (q ^ 2) (p.1 + 1 + p.2)
    set N2 := qPochhammer (q ^ 2 * (-omega3)⁻¹) (q ^ 2) (p.1 + 1 + p.2)
    field_simp [qPoch_q2_ne hq (p.1 + 1), qPoch_neg_q2_ne hq p.1,
      qPoch_neg_q2_ne hq (p.1 + 1 + p.2), qPoch_q2_neg_omega3_ne hq (p.1 + 1 + p.2),
      qPoch_q2_neg_omega3_inv_ne hq (p.1 + 1 + p.2)]
  · dsimp only [b2DoubleRhsC]
    rw [div_eq_mul_inv (q ^ 2) (-omega3), qPochhammerInf_neg_six_eq hq, qC_q_neg_omega3 hq0,
      one_sub_neg_omega3_mul, show q ^ 2 * q = q ^ 3 by ring,
      show q ^ 2 / q = q by field_simp [hq0]]
    set W1 := qPochhammerInf (q ^ 2 * (-omega3)) (q ^ 2)
    set W2 := qPochhammerInf (q ^ 2 * (-omega3)⁻¹) (q ^ 2)
    field_simp [one_sub_q_add_sq_ne_zero hq, qPochhammerInf_q2_ne_zero hq,
      qPochhammerInf_neg_q2_ne_zero hq, qPochhammerInf_q2_neg_omega3_ne_zero hq,
      qPochhammerInf_q2_neg_omega3_inv_ne_zero hq]; ring

/-- Absolute summability for `\label{thm DS-4}`(c) when $\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem summable_norm_baseQ2_double_c {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (4 * (p.1 + 1) + 2 * p.2) *
      (qPochhammer (-q ^ 6) (q ^ 6) p.1 * qPochhammer q (q ^ 2) (p.1 + 1 + p.2) *
        qPochhammer q⁻¹ (q ^ 2) (p.1 + 1 + p.2) * qPochhammer (-q ^ 2) (q ^ 2) (p.1 + 1 + p.2)) /
      (qPochhammer (-q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
        qPochhammer (-q ^ 6) (q ^ 6) (p.1 + 1 + p.2))‖ :=
  (baseQ2_double_c_core hq hq0).1

/-- Double-series (`\label{thm DS-4}`(c), `HasSum`) for $\lVert q \rVert < 1$, $q \ne 0$. -/
theorem hasSum_baseQ2_double_c {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (4 * (p.1 + 1) + 2 * p.2) *
        (qPochhammer (-q ^ 6) (q ^ 6) p.1 * qPochhammer q (q ^ 2) (p.1 + 1 + p.2) *
          qPochhammer q⁻¹ (q ^ 2) (p.1 + 1 + p.2) * qPochhammer (-q ^ 2) (q ^ 2) (p.1 + 1 + p.2)) /
        (qPochhammer (-q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
          qPochhammer (-q ^ 6) (q ^ 6) (p.1 + 1 + p.2)))
      (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) /
          qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 +
        q * (qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) *
          qPochhammerInf q⁻¹ (q ^ 2)) / ((1 - q + q ^ 2) * qPochhammerInf (-q ^ 6) (q ^ 6)) -
        q / (1 - q + q ^ 2)) := (baseQ2_double_c_core hq hq0).2

/-- Double-series identity (`\label{thm DS-4}`(c), `tsum`) for $\lVert q \rVert < 1$, $q \ne 0$. -/
theorem tsum_baseQ2_double_c {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' p : ℕ × ℕ, q ^ (4 * (p.1 + 1) + 2 * p.2) *
        (qPochhammer (-q ^ 6) (q ^ 6) p.1 * qPochhammer q (q ^ 2) (p.1 + 1 + p.2) *
          qPochhammer q⁻¹ (q ^ 2) (p.1 + 1 + p.2) * qPochhammer (-q ^ 2) (q ^ 2) (p.1 + 1 + p.2)) /
        (qPochhammer (-q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
          qPochhammer (-q ^ 6) (q ^ 6) (p.1 + 1 + p.2))) =
      qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) /
          qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 +
        q * (qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) *
          qPochhammerInf q⁻¹ (q ^ 2)) / ((1 - q + q ^ 2) * qPochhammerInf (-q ^ 6) (q ^ 6)) -
        q / (1 - q + q ^ 2) := (hasSum_baseQ2_double_c hq hq0).tsum_eq

/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-4}`(c) for $\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem tsum_tsum_baseQ2_double_c {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (4 * (m + 1) + 2 * n) *
        (qPochhammer (-q ^ 6) (q ^ 6) m * qPochhammer q (q ^ 2) (m + 1 + n) *
          qPochhammer q⁻¹ (q ^ 2) (m + 1 + n) * qPochhammer (-q ^ 2) (q ^ 2) (m + 1 + n)) /
        (qPochhammer (-q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) (m + 1) ^ 2 *
          qPochhammer (-q ^ 6) (q ^ 6) (m + 1 + n))) =
      qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) /
          qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 +
        q * (qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) *
          qPochhammerInf q⁻¹ (q ^ 2)) / ((1 - q + q ^ 2) * qPochhammerInf (-q ^ 6) (q ^ 6)) -
        q / (1 - q + q ^ 2) := by
  rw [← (hasSum_baseQ2_double_c hq hq0).summable.tsum_prod]; exact tsum_baseQ2_double_c hq hq0

private noncomputable abbrev b2DoubleTermD (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  q ^ (4 * (p.1 + 1) + 2 * p.2) *
    (qPochhammer (q ^ 6) (q ^ 6) p.1 * qPochhammer q (q ^ 2) (p.1 + 1 + p.2) *
      qPochhammer q⁻¹ (q ^ 2) (p.1 + 1 + p.2) * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1 + p.2)) /
    (qPochhammer (q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
      qPochhammer (q ^ 6) (q ^ 6) (p.1 + 1 + p.2))
private noncomputable abbrev b2DoubleRhsD (q : ℂ) : ℂ :=
  (1 / 3) * (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) /
      qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) +
    (1 / 3) * (q * qPochhammerInf q q * qPochhammerInf q⁻¹ (q ^ 2)) /
      ((1 + q + q ^ 2) * qPochhammerInf (q ^ 6) (q ^ 6)) - q / (1 + q + q ^ 2)

private lemma baseQ2_double_d_core {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (Summable fun p : ℕ × ℕ ↦ ‖b2DoubleTermD q p‖) ∧ HasSum (b2DoubleTermD q) (b2DoubleRhsD q) := by
  have hy2 : qPochhammerInf (q ^ 2 / omega3) (q ^ 2) ≠ 0 := by
    rw [div_eq_mul_inv]; exact qPochhammerInf_q2_omega3_inv_ne_zero hq
  refine baseQ2_double_of_cor_k_three (y := omega3) (z := q) (c := 1 / 3) hq
    omega3_ne_zero omega3_ne_one hq0 (q_ne_one hq) (q_add_inv_ne_omega3 hq hq0).symm
    (qPochhammerInf_q2_omega3_ne_zero hq) hy2 ?_ ?_
  · intro p; dsimp only [b2DoubleTermD]
    rw [qPochhammer_omega3_pair_succ, qPochhammer_six_eq (k := p.1),
      qPochhammer_six_eq (k := p.1 + 1 + p.2), mul_one, div_one, div_eq_mul_inv (q ^ 2) omega3,
      show (q ^ 2) ^ (2 * (p.1 + 1) + p.2) = q ^ (4 * (p.1 + 1) + 2 * p.2) by
        rw [← pow_mul]; congr 1; ring]
    field_simp [qPoch_q2_ne hq p.1, qPoch_q2_ne hq (p.1 + 1), qPoch_q2_ne hq (p.1 + 1 + p.2),
      qPoch_q2_omega3_ne hq (p.1 + 1 + p.2), qPoch_q2_omega3_inv_ne hq (p.1 + 1 + p.2)]
  · have hqq : qPochhammerInf q q =
        qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) := by
      have hs := QCalculus.qPochhammerInf_eq_mul_even_odd q hq; rwa [← sq] at hs
    dsimp only [b2DoubleRhsD]
    rw [div_eq_mul_inv (q ^ 2) omega3, qPochhammerInf_six_eq hq, qC_q_omega3 hq0,
      one_sub_omega3_mul_one_sub_inv, hqq, show q ^ 2 * q = q ^ 3 by ring,
      show q ^ 2 / q = q by field_simp [hq0]]
    field_simp [one_add_q_add_sq_ne_zero hq, qPochhammerInf_q2_ne_zero hq,
      qPochhammerInf_q2_omega3_ne_zero hq, qPochhammerInf_q2_omega3_inv_ne_zero hq]; ring

/-- Absolute summability for `\label{thm DS-4}`(d) when $\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem summable_norm_baseQ2_double_d {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (4 * (p.1 + 1) + 2 * p.2) *
      (qPochhammer (q ^ 6) (q ^ 6) p.1 * qPochhammer q (q ^ 2) (p.1 + 1 + p.2) *
        qPochhammer q⁻¹ (q ^ 2) (p.1 + 1 + p.2) * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1 + p.2)) /
      (qPochhammer (q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
        qPochhammer (q ^ 6) (q ^ 6) (p.1 + 1 + p.2))‖ := (baseQ2_double_d_core hq hq0).1

/-- Double-series (`\label{thm DS-4}`(d), `HasSum`) for $\lVert q \rVert < 1$, $q \ne 0$. -/
theorem hasSum_baseQ2_double_d {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (4 * (p.1 + 1) + 2 * p.2) *
        (qPochhammer (q ^ 6) (q ^ 6) p.1 * qPochhammer q (q ^ 2) (p.1 + 1 + p.2) *
          qPochhammer q⁻¹ (q ^ 2) (p.1 + 1 + p.2) * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1 + p.2)) /
        (qPochhammer (q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
          qPochhammer (q ^ 6) (q ^ 6) (p.1 + 1 + p.2)))
      ((1 / 3) * (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) /
          qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) +
        (1 / 3) * (q * qPochhammerInf q q * qPochhammerInf q⁻¹ (q ^ 2)) /
          ((1 + q + q ^ 2) * qPochhammerInf (q ^ 6) (q ^ 6)) -
        q / (1 + q + q ^ 2)) := (baseQ2_double_d_core hq hq0).2

/-- Double-series identity (`\label{thm DS-4}`(d), `tsum`) for $\lVert q \rVert < 1$, $q \ne 0$. -/
theorem tsum_baseQ2_double_d {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' p : ℕ × ℕ, q ^ (4 * (p.1 + 1) + 2 * p.2) *
        (qPochhammer (q ^ 6) (q ^ 6) p.1 * qPochhammer q (q ^ 2) (p.1 + 1 + p.2) *
          qPochhammer q⁻¹ (q ^ 2) (p.1 + 1 + p.2) * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1 + p.2)) /
        (qPochhammer (q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
          qPochhammer (q ^ 6) (q ^ 6) (p.1 + 1 + p.2))) =
      (1 / 3) * (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) /
          qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) +
        (1 / 3) * (q * qPochhammerInf q q * qPochhammerInf q⁻¹ (q ^ 2)) /
          ((1 + q + q ^ 2) * qPochhammerInf (q ^ 6) (q ^ 6)) -
        q / (1 + q + q ^ 2) := (hasSum_baseQ2_double_d hq hq0).tsum_eq

/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-4}`(d) for $\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem tsum_tsum_baseQ2_double_d {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (4 * (m + 1) + 2 * n) *
        (qPochhammer (q ^ 6) (q ^ 6) m * qPochhammer q (q ^ 2) (m + 1 + n) *
          qPochhammer q⁻¹ (q ^ 2) (m + 1 + n) * qPochhammer (q ^ 2) (q ^ 2) (m + 1 + n)) /
        (qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) (m + 1) ^ 2 *
          qPochhammer (q ^ 6) (q ^ 6) (m + 1 + n))) =
      (1 / 3) * (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) /
          qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) +
        (1 / 3) * (q * qPochhammerInf q q * qPochhammerInf q⁻¹ (q ^ 2)) /
          ((1 + q + q ^ 2) * qPochhammerInf (q ^ 6) (q ^ 6)) - q / (1 + q + q ^ 2) := by
  rw [← (hasSum_baseQ2_double_d hq hq0).summable.tsum_prod]; exact tsum_baseQ2_double_d hq hq0

/-- Concrete joint non-vacuity witness for `\label{thm B'}`(a) and `\label{thm DS-4}`(a) at
$q = 1 / 2$, showing $\lVert q \rVert < 1$, $q \ne 0$, and both identities hold simultaneously. -/
theorem baseQ2_witness :
    let q : ℂ := 1 / 2
    (‖q‖ < 1 ∧ q ≠ 0) ∧
    (∑' n : ℕ, q ^ (2 * n + 1) * qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
        qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * n + 5)) (q ^ 2) *
        qPochhammer (q ^ 6) (q ^ 6) n) =
      qPochhammerInf (q ^ 6) (q ^ 6) / (1 + q + q ^ 2) -
        qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) ^ 2 / (1 - q ^ 3) ∧
    (∑' p : ℕ × ℕ, q ^ (4 * (p.1 + 1) + 2 * p.2) *
        (qPochhammer q (q ^ 2) (p.1 + 1) * qPochhammer q⁻¹ (q ^ 2) (p.1 + 1) *
          qPochhammer (q ^ 6) (q ^ 6) (p.1 + p.2)) /
        (qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2) *
          qPochhammer (q ^ 3) (q ^ 2) (p.1 + 1 + p.2) * qPochhammer q (q ^ 2) (p.1 + 1 + p.2))) =
      (1 / 3) * (qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 2) (q ^ 2) ^ 3) -
        q * qPochhammerInf (q ^ 6) (q ^ 6) /
          ((1 - q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) -
        (1 - q) ^ 2 / (3 * (1 + q + q ^ 2)) := by
  intro q; have hq : ‖q‖ < 1 := by norm_num [q]
  exact ⟨⟨hq, by norm_num [q]⟩, tsum_baseQ2_a hq, tsum_baseQ2_double_a hq (by norm_num [q])⟩

end BaseQ2Double

end Papers.arxiv_2502_01875
