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

import PaperLib.Analysis.QCalculus.Summation

/-!
# Single-Sum $q$-Series Identities via Cubic Splitting

Formalization of the univariate $q$-series identities (`\label{thm A'-1}` and `\label{thm A'-2}`)
from George E. Andrews and Mohamed El Bachraoui, *On a formula of the $q$-series
${}_{2k+4}\phi_{2k+3}$ and its applications* (`main.tex`,
arXiv:2502.01875v1).

All eight identities hold for every complex parameter `q : ℂ` satisfying `‖q‖ < 1` (including
`q = 0`) and are proved uniformly by factoring the `m = 0` term from
`Papers.arxiv_2502_01875.hasSum_cor_k_two` together with `qPochhammerInf` shift identities,
cubic cube-root splitting, and Euler's analytic partition identity.

## Main declarations

* First univariate family (`\label{thm A'-1}`, `\eqref{A'-id}`--`\eqref{Comp-2}`):
  - `Papers.arxiv_2502_01875.summable_norm_thmA'_1_a`,
    `Papers.arxiv_2502_01875.hasSum_thmA'_1_a`, `Papers.arxiv_2502_01875.tsum_thmA'_1_a`,
  - `Papers.arxiv_2502_01875.summable_norm_thmA'_1_b`,
    `Papers.arxiv_2502_01875.hasSum_thmA'_1_b`, `Papers.arxiv_2502_01875.tsum_thmA'_1_b`,
  - `Papers.arxiv_2502_01875.summable_norm_thmA'_1_c`,
    `Papers.arxiv_2502_01875.hasSum_thmA'_1_c`, `Papers.arxiv_2502_01875.tsum_thmA'_1_c`,
  - `Papers.arxiv_2502_01875.summable_norm_thmA'_1_d`,
    `Papers.arxiv_2502_01875.hasSum_thmA'_1_d`, `Papers.arxiv_2502_01875.tsum_thmA'_1_d`.
* Second univariate family (`\label{thm A'-2}`, parts `(a)`--`(d)`):
  - `Papers.arxiv_2502_01875.summable_norm_thmA'_2_a`,
    `Papers.arxiv_2502_01875.hasSum_thmA'_2_a`, `Papers.arxiv_2502_01875.tsum_thmA'_2_a`,
  - `Papers.arxiv_2502_01875.summable_norm_thmA'_2_b`,
    `Papers.arxiv_2502_01875.hasSum_thmA'_2_b`, `Papers.arxiv_2502_01875.tsum_thmA'_2_b`,
  - `Papers.arxiv_2502_01875.summable_norm_thmA'_2_c`,
    `Papers.arxiv_2502_01875.hasSum_thmA'_2_c`, `Papers.arxiv_2502_01875.tsum_thmA'_2_c`,
  - `Papers.arxiv_2502_01875.summable_norm_thmA'_2_d`,
    `Papers.arxiv_2502_01875.hasSum_thmA'_2_d`, `Papers.arxiv_2502_01875.tsum_thmA'_2_d`.

## Source correspondence

* `main.tex`:
  - Section 2, `\label{thm A'-1}`:
    * `\eqref{A'-id}` (lines 274--275): `Papers.arxiv_2502_01875.summable_norm_thmA'_1_a`,
      `Papers.arxiv_2502_01875.hasSum_thmA'_1_a`, `Papers.arxiv_2502_01875.tsum_thmA'_1_a`.
    * `\eqref{A''-id}` (lines 279--280): `Papers.arxiv_2502_01875.summable_norm_thmA'_1_b`,
      `Papers.arxiv_2502_01875.hasSum_thmA'_1_b`, `Papers.arxiv_2502_01875.tsum_thmA'_1_b`.
    * `\eqref{Comp-1}` (lines 283--284): `Papers.arxiv_2502_01875.summable_norm_thmA'_1_c`,
      `Papers.arxiv_2502_01875.hasSum_thmA'_1_c`, `Papers.arxiv_2502_01875.tsum_thmA'_1_c`.
    * `\eqref{Comp-2}` (lines 287--288): `Papers.arxiv_2502_01875.summable_norm_thmA'_1_d`,
      `Papers.arxiv_2502_01875.hasSum_thmA'_1_d`, `Papers.arxiv_2502_01875.tsum_thmA'_1_d`.
  - Section 2, `\label{thm A'-2}`:
    * Part `(a)` (lines 299--300): `Papers.arxiv_2502_01875.summable_norm_thmA'_2_a`,
      `Papers.arxiv_2502_01875.hasSum_thmA'_2_a`, `Papers.arxiv_2502_01875.tsum_thmA'_2_a`.
    * Part `(b)` (lines 302--303): `Papers.arxiv_2502_01875.summable_norm_thmA'_2_b`,
      `Papers.arxiv_2502_01875.hasSum_thmA'_2_b`, `Papers.arxiv_2502_01875.tsum_thmA'_2_b`.
    * Part `(c)` (lines 305--306): `Papers.arxiv_2502_01875.summable_norm_thmA'_2_c`,
      `Papers.arxiv_2502_01875.hasSum_thmA'_2_c`, `Papers.arxiv_2502_01875.tsum_thmA'_2_c`.
    * Part `(d)` (lines 308--309): `Papers.arxiv_2502_01875.summable_norm_thmA'_2_d`,
      `Papers.arxiv_2502_01875.hasSum_thmA'_2_d`, `Papers.arxiv_2502_01875.tsum_thmA'_2_d`.
  - Sections 3--4 (`\label{sec proof A'-1}`, lines 466--545; `\label{sec proof A'-2}`, lines
    546--589): proofs via `\label{cor k-2,3}`(a) at `(-1, \omega)`, `(1, \omega)`, `(-1, -\omega)`,
    `(1, -\omega)`, `(\omega, -1)`, `(-\omega, -1)`, `(-\omega, \omega)`, and `(\omega, -\omega)`.

## Formalization Notes

* `\label{thm A'-1}`, `\eqref{A'-id}` (`main.tex:275`): the numerator `(q^2; q^2)` omits the
  subscript `_\infty` (confirmed by the proof at `main.tex:492--494`, which obtains
  `(q, -q, -q; q)_\infty - (q^3; q^3)_\infty =`
  `(q^2; q^2)_\infty / (q; q^2)_\infty - (q^3; q^3)_\infty`).
* `\label{thm A'-2}`, Part `(b)` (`main.tex:303`): the second fraction on the right-hand side omits
  the cube exponent on `(-q; q)_\infty`, printing `1 / (-q; q)_\infty` instead of
  `1 / (-q; q)_\infty^3`.
* Proof-display typesetting notes (`main.tex:466--589`): line 474 prints Latin `w` for `\omega` in
  `(w, w^{-1}; q)_n`; line 484 omits a leading `=`; line 502 repeats the left-hand side.
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf)

/-! ### Private nonvanishing, `qC`, `qPochhammer` splitting, and tail-splitting helpers -/

section Helpers

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma norm_cube_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 3‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private lemma norm_neg_one : ‖(-1 : ℂ)‖ = 1 := by simp

private lemma norm_neg_omega3 : ‖(-omega3 : ℂ)‖ = 1 := by rw [norm_neg, norm_omega3]

private lemma one_add_inv_ne_omega3 : (1 : ℂ) + (1 : ℂ)⁻¹ ≠ omega3 + omega3⁻¹ := by
  rw [omega3_add_inv]; norm_num

private lemma one_add_inv_ne_neg_omega3 : (1 : ℂ) + (1 : ℂ)⁻¹ ≠ (-omega3) + (-omega3)⁻¹ := by
  rw [neg_omega3_add_inv]; norm_num

private lemma neg_one_add_inv_ne_omega3 : (-1 : ℂ) + (-1 : ℂ)⁻¹ ≠ omega3 + omega3⁻¹ := by
  rw [omega3_add_inv]; norm_num

private lemma neg_one_add_inv_ne_neg_omega3 :
    (-1 : ℂ) + (-1 : ℂ)⁻¹ ≠ (-omega3) + (-omega3)⁻¹ := by
  rw [neg_omega3_add_inv]; norm_num

private lemma omega3_add_inv_ne_neg_omega3 :
    omega3 + omega3⁻¹ ≠ (-omega3) + (-omega3)⁻¹ := by
  rw [omega3_add_inv, neg_omega3_add_inv]; norm_num

private lemma qPochhammerInf_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf q q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq

private lemma qPochhammerInf_neg_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf (-q) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [norm_neg])

private lemma qPochhammerInf_q_sq_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q (q ^ 2) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq) hq

private lemma qPochhammerInf_q3_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_cube_lt_one hq) (norm_cube_lt_one hq)

private lemma qPochhammerInf_neg_q3_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q ^ 3) (q ^ 3) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_cube_lt_one hq)
    (by rw [norm_neg]; exact norm_cube_lt_one hq)

private lemma qPochhammerInf_mul_unit_ne_zero {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ = 1) :
    qPochhammerInf (q * u) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [norm_mul, hu, mul_one])

private lemma qPochhammerInf_div_unit_ne_zero {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ = 1) :
    qPochhammerInf (q / u) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [norm_div, hu, div_one])

private lemma qPochhammer_ne_zero_of_inf {a r : ℂ} (hr : ‖r‖ < 1)
    (ha : qPochhammerInf a r ≠ 0) (k : ℕ) : qPochhammer a r k ≠ 0 :=
  left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hr a k ▸ ha)

private lemma qPochhammer_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : qPochhammer q q k ≠ 0 :=
  qPochhammer_ne_zero_of_inf hq (qPochhammerInf_q_ne_zero hq) k

private lemma qPochhammer_neg_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (-q) q k ≠ 0 :=
  qPochhammer_ne_zero_of_inf hq (qPochhammerInf_neg_q_ne_zero hq) k

private lemma qPochhammer_q3_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q ^ 3) (q ^ 3) k ≠ 0 :=
  qPochhammer_ne_zero_of_inf (norm_cube_lt_one hq) (qPochhammerInf_q3_ne_zero hq) k

private lemma qPochhammer_neg_q3_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (-q ^ 3) (q ^ 3) k ≠ 0 :=
  qPochhammer_ne_zero_of_inf (norm_cube_lt_one hq) (qPochhammerInf_neg_q3_ne_zero hq) k

private lemma qC_omega3_neg_one : qC omega3 (-1) = 1 := by
  rw [qC_def, omega3_add_inv]; norm_num

private lemma qC_omega3_one : qC omega3 1 = -(1 / 3) := by
  rw [qC_def, omega3_add_inv]; norm_num

private lemma qC_neg_omega3_neg_one : qC (-omega3) (-1) = 1 / 3 := by
  rw [qC_def, neg_omega3_add_inv]; norm_num

private lemma qC_neg_omega3_one : qC (-omega3) 1 = -1 := by
  rw [qC_def, neg_omega3_add_inv]; norm_num

private lemma qC_neg_one_omega3 : qC (-1) omega3 = -1 := by
  rw [qC_swap, qC_omega3_neg_one]

private lemma qC_neg_one_neg_omega3 : qC (-1) (-omega3) = -(1 / 3) := by
  rw [qC_swap, qC_neg_omega3_neg_one]

private lemma qC_omega3_neg_omega3 : qC omega3 (-omega3) = -(1 / 2) := by
  rw [qC_def, sub_sub, omega3_add_inv, neg_omega3_add_inv]; norm_num

private lemma qC_neg_omega3_omega3 : qC (-omega3) omega3 = 1 / 2 := by
  rw [qC_swap, qC_omega3_neg_omega3]; norm_num

private lemma one_sub_one_mul : (1 - (1 : ℂ)) * (1 - (1 : ℂ)⁻¹) = 0 := by norm_num

private lemma one_sub_neg_one_mul : (1 - (-1 : ℂ)) * (1 - (-1 : ℂ)⁻¹) = 4 := by norm_num

private lemma one_sub_neg_omega3_mul : (1 - (-omega3)) * (1 - (-omega3)⁻¹) = 1 := by
  rw [inv_neg]; linear_combination one_add_omega3_mul_one_add_inv

private lemma qPochhammerInf_q_pow_succ {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInf (q ^ (n + 1)) q = qPochhammerInf q q / qPochhammer q q n := by
  rw [pow_succ', TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n,
    mul_div_cancel_left₀ _ (qPochhammer_q_ne_zero hq n)]

private lemma qPochhammerInf_neg_q_pow_succ {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInf (-q ^ (n + 1)) q = qPochhammerInf (-q) q / qPochhammer (-q) q n := by
  rw [pow_succ', ← neg_mul, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) n,
    mul_div_cancel_left₀ _ (qPochhammer_neg_q_ne_zero hq n)]

private lemma qPochhammer_pair_mul_div_one (q : ℂ) (k : ℕ) :
    qPochhammer (q * 1) q k * qPochhammer (q / 1) q k = qPochhammer q q k ^ 2 := by
  rw [mul_one, div_one, sq]

private lemma qPochhammer_pair_mul_div_neg_one (q : ℂ) (k : ℕ) :
    qPochhammer (q * (-1)) q k * qPochhammer (q / (-1)) q k = qPochhammer (-q) q k ^ 2 := by
  rw [mul_neg_one, div_neg, div_one, sq]

private lemma qPochhammer_pair_neg_one_succ (q : ℂ) (k : ℕ) :
    qPochhammer (-1) q (k + 1) * qPochhammer (-1 : ℂ)⁻¹ q (k + 1) =
      4 * qPochhammer (-q) q k ^ 2 := by
  rw [TauCeti.qPochhammer_succ_left (-1) q k, TauCeti.qPochhammer_succ_left (-1 : ℂ)⁻¹ q k,
    inv_neg, inv_one, neg_one_mul]
  ring

private lemma qPochhammer_pair_mul_div_omega3 {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q * omega3) q k * qPochhammer (q / omega3) q k =
      qPochhammer (q ^ 3) (q ^ 3) k / qPochhammer q q k := by
  have h := qPochhammer_mul_omega3 q q k
  rw [div_eq_mul_inv q omega3]
  exact (eq_div_iff (qPochhammer_q_ne_zero hq k)).mpr (by linear_combination -h)

private lemma qPochhammer_pair_omega3_succ {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer omega3 q (k + 1) * qPochhammer omega3⁻¹ q (k + 1) =
      3 * (qPochhammer (q ^ 3) (q ^ 3) k / qPochhammer q q k) := by
  rw [TauCeti.qPochhammer_succ_left omega3 q k, TauCeti.qPochhammer_succ_left omega3⁻¹ q k,
    mul_mul_mul_comm, one_sub_omega3_mul_one_sub_inv, mul_comm omega3 q, mul_comm omega3⁻¹ q,
    ← div_eq_mul_inv q omega3, qPochhammer_pair_mul_div_omega3 hq k]

private lemma qPochhammer_pair_mul_div_neg_omega3 {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q * (-omega3)) q k * qPochhammer (q / (-omega3)) q k =
      qPochhammer (-q ^ 3) (q ^ 3) k / qPochhammer (-q) q k := by
  have h := qPochhammer_mul_neg_omega3 q q k
  rw [div_eq_mul_inv q (-omega3)]
  exact (eq_div_iff (qPochhammer_neg_q_ne_zero hq k)).mpr (by linear_combination -h)

private lemma qPochhammer_pair_neg_omega3_succ {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (-omega3) q (k + 1) * qPochhammer (-omega3)⁻¹ q (k + 1) =
      qPochhammer (-q ^ 3) (q ^ 3) k / qPochhammer (-q) q k := by
  rw [TauCeti.qPochhammer_succ_left (-omega3) q k,
    TauCeti.qPochhammer_succ_left (-omega3)⁻¹ q k, mul_mul_mul_comm, one_sub_neg_omega3_mul,
    one_mul, mul_comm (-omega3) q, mul_comm (-omega3)⁻¹ q, ← div_eq_mul_inv q (-omega3),
    qPochhammer_pair_mul_div_neg_omega3 hq k]

private lemma qPochhammerInf_pair_mul_div_one (q : ℂ) :
    qPochhammerInf (q * 1) q * qPochhammerInf (q / 1) q = qPochhammerInf q q ^ 2 := by
  rw [mul_one, div_one, sq]

private lemma qPochhammerInf_pair_mul_div_neg_one (q : ℂ) :
    qPochhammerInf (q * (-1)) q * qPochhammerInf (q / (-1)) q = qPochhammerInf (-q) q ^ 2 := by
  rw [mul_neg_one, div_neg, div_one, sq]

private lemma qPochhammerInf_pair_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-1) q * qPochhammerInf (-1 : ℂ)⁻¹ q = 4 * qPochhammerInf (-q) q ^ 2 := by
  have h := TauCeti.qPochhammerInf_eq_mul_shift hq (-1)
  rw [inv_neg, inv_one, h, neg_one_mul]
  ring

private lemma qPochhammerInf_pair_mul_div_omega3 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q * omega3) q * qPochhammerInf (q / omega3) q =
      qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q := by
  have h := qPochhammerInf_mul_omega3 q hq
  rw [div_eq_mul_inv q omega3]
  exact (eq_div_iff (qPochhammerInf_q_ne_zero hq)).mpr (by linear_combination -h)

private lemma qPochhammerInf_pair_omega3 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf omega3 q * qPochhammerInf omega3⁻¹ q =
      3 * (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q) := by
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq omega3,
    TauCeti.qPochhammerInf_eq_mul_shift hq omega3⁻¹, mul_mul_mul_comm,
    one_sub_omega3_mul_one_sub_inv, mul_comm omega3 q, mul_comm omega3⁻¹ q,
    ← div_eq_mul_inv q omega3, qPochhammerInf_pair_mul_div_omega3 hq]

private lemma qPochhammerInf_pair_mul_div_neg_omega3 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q * (-omega3)) q * qPochhammerInf (q / (-omega3)) q =
      qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q := by
  have h := qPochhammerInf_mul_neg_omega3 q hq
  rw [div_eq_mul_inv q (-omega3)]
  exact (eq_div_iff (qPochhammerInf_neg_q_ne_zero hq)).mpr (by linear_combination -h)

private lemma qPochhammerInf_pair_neg_omega3 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-omega3) q * qPochhammerInf (-omega3)⁻¹ q =
      qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q := by
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq (-omega3),
    TauCeti.qPochhammerInf_eq_mul_shift hq (-omega3)⁻¹, mul_mul_mul_comm,
    one_sub_neg_omega3_mul, one_mul, mul_comm (-omega3) q, mul_comm (-omega3)⁻¹ q,
    ← div_eq_mul_inv q (-omega3), qPochhammerInf_pair_mul_div_neg_omega3 hq]

private lemma qPochhammerInf_q_mul_neg_q_sq {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q * qPochhammerInf (-q) q ^ 2 =
      qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) := by
  have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have heul := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have hq2 := qPochhammerInf_q_sq_ne_zero hq
  calc qPochhammerInf q q * qPochhammerInf (-q) q ^ 2
      = (qPochhammerInf q q * qPochhammerInf (-q) q) * qPochhammerInf (-q) q := by ring
    _ = qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q) q := by rw [← hsq]
    _ = qPochhammerInf (q ^ 2) (q ^ 2) * (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2)) /
          qPochhammerInf q (q ^ 2) := by field_simp [hq2]
    _ = qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) := by rw [heul, mul_one]

private noncomputable def corTwoTerm (y z q : ℂ) (n : ℕ) : ℂ :=
  q ^ n * (qPochhammer z q n * qPochhammer z⁻¹ q n) /
    (qPochhammer (q * y) q n * qPochhammer (q / y) q n)

private noncomputable def corTwoRhs (y z q : ℂ) : ℂ :=
  qC z y * ((1 - y) * (1 - y⁻¹) -
    qPochhammerInf z q * qPochhammerInf z⁻¹ q /
      (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q))

private lemma single_of_cor_k_two {f : ℕ → ℂ} {y z q c S : ℂ} (hq : ‖q‖ < 1)
    (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hyz : y + y⁻¹ ≠ z + z⁻¹)
    (hf : ∀ n : ℕ, f n = c * corTwoTerm y z q (n + 1))
    (hS : c * (corTwoRhs y z q - 1) = S) :
    (Summable fun n : ℕ ↦ ‖f n‖) ∧ HasSum f S := by
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hy1 := qPochhammerInf_mul_unit_ne_zero hq hy
  have hy2 := qPochhammerInf_div_unit_ne_zero hq hy
  have hnorm : Summable fun n : ℕ ↦ ‖f n‖ :=
    (((summable_nat_add_iff 1 (f := fun k : ℕ ↦ ‖corTwoTerm y z q k‖)).mpr
      (summable_norm_cor_k_two hq hy1 hy2)).mul_left ‖c‖).congr
      fun n ↦ by rw [hf n, norm_mul]
  have htail : HasSum (fun n : ℕ ↦ corTwoTerm y z q (n + 1)) (corTwoRhs y z q - 1) := by
    have hshift := (hasSum_nat_add_iff' 1 (f := corTwoTerm y z q)).mpr
      (hasSum_cor_k_two hq hy0 hz0 hyz hy1 hy2)
    simpa only [corTwoRhs, Finset.sum_range_one,
      show corTwoTerm y z q 0 = 1 by simp [corTwoTerm]] using hshift
  refine ⟨hnorm, ?_⟩
  rw [← hS]
  exact (htail.mul_left c).congr_fun fun n ↦ hf n

end Helpers

/-! ### First univariate family -/

section TheoremA1

private noncomputable abbrev termA1A (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n + 1) * qPochhammerInf (q ^ (n + 1)) q * qPochhammerInf (-q ^ (n + 2)) q ^ 2 *
    qPochhammer (q ^ 3) (q ^ 3) n

private noncomputable abbrev rhsA1A (q : ℂ) : ℂ :=
  qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) - qPochhammerInf (q ^ 3) (q ^ 3)

private lemma thmA'_1_a_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖termA1A q n‖) ∧ HasSum (termA1A q) (rhsA1A q) := by
  let c : ℂ := (1 / 3) * qPochhammerInf q q * qPochhammerInf (-q) q ^ 2
  refine single_of_cor_k_two (y := -1) (z := omega3) (c := c) hq norm_neg_one norm_omega3
    neg_one_add_inv_ne_omega3 (fun n ↦ ?_) ?_
  · dsimp only [termA1A, corTwoTerm, c]
    rw [qPochhammerInf_q_pow_succ hq n, qPochhammerInf_neg_q_pow_succ hq (n + 1),
      qPochhammer_pair_omega3_succ hq n, qPochhammer_pair_mul_div_neg_one]
    field_simp [qPochhammer_q_ne_zero hq n, qPochhammer_neg_q_ne_zero hq (n + 1)]
  · dsimp only [rhsA1A, corTwoRhs, c]
    rw [qC_omega3_neg_one, one_sub_neg_one_mul, qPochhammerInf_pair_omega3 hq,
      qPochhammerInf_pair_mul_div_neg_one, ← qPochhammerInf_q_mul_neg_q_sq hq]
    field_simp [qPochhammerInf_q_ne_zero hq, qPochhammerInf_neg_q_ne_zero hq]
    ring

/-- Absolute summability for `\label{thm A'-1}` (`\eqref{A'-id}`) when `‖q‖ < 1`. -/
theorem summable_norm_thmA'_1_a {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖q ^ (n + 1) * qPochhammerInf (q ^ (n + 1)) q * qPochhammerInf (-q ^ (n + 2)) q ^ 2 *
        qPochhammer (q ^ 3) (q ^ 3) n‖ :=
  (thmA'_1_a_core hq).1

/-- Univariate $q$-series identity `\eqref{A'-id}` (`HasSum` form) for all `q : ℂ` with
`‖q‖ < 1` (including `q = 0`):
$\sum_{n \ge 0} q^{n+1} (q^{n+1}; q)_\infty (-q^{n+2}; q)_\infty^2 (q^3; q^3)_n =
\frac{(q^2; q^2)_\infty}{(q; q^2)_\infty} - (q^3; q^3)_\infty$. -/
theorem hasSum_thmA'_1_a {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (n + 1) * qPochhammerInf (q ^ (n + 1)) q * qPochhammerInf (-q ^ (n + 2)) q ^ 2 *
          qPochhammer (q ^ 3) (q ^ 3) n)
      (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) -
        qPochhammerInf (q ^ 3) (q ^ 3)) :=
  (thmA'_1_a_core hq).2

/-- Univariate $q$-series identity `\eqref{A'-id}` (`tsum` form) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_thmA'_1_a {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        q ^ (n + 1) * qPochhammerInf (q ^ (n + 1)) q * qPochhammerInf (-q ^ (n + 2)) q ^ 2 *
          qPochhammer (q ^ 3) (q ^ 3) n) =
      qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) - qPochhammerInf (q ^ 3) (q ^ 3) :=
  (hasSum_thmA'_1_a hq).tsum_eq

private noncomputable abbrev termA1B (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n + 1) * qPochhammerInf (q ^ (n + 1)) q * qPochhammerInf (q ^ (n + 2)) q ^ 2 *
    qPochhammer (q ^ 3) (q ^ 3) n

private noncomputable abbrev rhsA1B (q : ℂ) : ℂ :=
  (1 / 3) * (qPochhammerInf (q ^ 3) (q ^ 3) - qPochhammerInf q q ^ 3)

private lemma thmA'_1_b_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖termA1B q n‖) ∧ HasSum (termA1B q) (rhsA1B q) := by
  let c : ℂ := (1 / 3) * qPochhammerInf q q ^ 3
  refine single_of_cor_k_two (y := 1) (z := omega3) (c := c) hq norm_one norm_omega3
    one_add_inv_ne_omega3 (fun n ↦ ?_) ?_
  · dsimp only [termA1B, corTwoTerm, c]
    rw [qPochhammerInf_q_pow_succ hq n, qPochhammerInf_q_pow_succ hq (n + 1),
      qPochhammer_pair_omega3_succ hq n, qPochhammer_pair_mul_div_one]
    field_simp [qPochhammer_q_ne_zero hq n, qPochhammer_q_ne_zero hq (n + 1)]
  · dsimp only [rhsA1B, corTwoRhs, c]
    rw [qC_omega3_one, one_sub_one_mul, qPochhammerInf_pair_omega3 hq,
      qPochhammerInf_pair_mul_div_one]
    field_simp [qPochhammerInf_q_ne_zero hq]
    ring

/-- Absolute summability for `\label{thm A'-1}` (`\eqref{A''-id}`) when `‖q‖ < 1`. -/
theorem summable_norm_thmA'_1_b {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖q ^ (n + 1) * qPochhammerInf (q ^ (n + 1)) q * qPochhammerInf (q ^ (n + 2)) q ^ 2 *
        qPochhammer (q ^ 3) (q ^ 3) n‖ :=
  (thmA'_1_b_core hq).1

/-- Univariate $q$-series identity `\eqref{A''-id}` (`HasSum` form) for all `q : ℂ` with
`‖q‖ < 1` (including `q = 0`):
$\sum_{n \ge 0} q^{n+1} (q^{n+1}; q)_\infty (q^{n+2}; q)_\infty^2 (q^3; q^3)_n =
\frac{1}{3} ((q^3; q^3)_\infty - (q; q)_\infty^3)$. -/
theorem hasSum_thmA'_1_b {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (n + 1) * qPochhammerInf (q ^ (n + 1)) q * qPochhammerInf (q ^ (n + 2)) q ^ 2 *
          qPochhammer (q ^ 3) (q ^ 3) n)
      ((1 / 3) * (qPochhammerInf (q ^ 3) (q ^ 3) - qPochhammerInf q q ^ 3)) :=
  (thmA'_1_b_core hq).2

/-- Univariate $q$-series identity `\eqref{A''-id}` (`tsum` form) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_thmA'_1_b {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        q ^ (n + 1) * qPochhammerInf (q ^ (n + 1)) q * qPochhammerInf (q ^ (n + 2)) q ^ 2 *
          qPochhammer (q ^ 3) (q ^ 3) n) =
      (1 / 3) * (qPochhammerInf (q ^ 3) (q ^ 3) - qPochhammerInf q q ^ 3) :=
  (hasSum_thmA'_1_b hq).tsum_eq

private noncomputable abbrev termA1C (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n + 1) * qPochhammerInf (-q ^ (n + 1)) q * qPochhammerInf (-q ^ (n + 2)) q ^ 2 *
    qPochhammer (-q ^ 3) (q ^ 3) n

private noncomputable abbrev rhsA1C (q : ℂ) : ℂ :=
  (1 / 3) * (qPochhammerInf (-q) q ^ 3 - qPochhammerInf (-q ^ 3) (q ^ 3))

private lemma thmA'_1_c_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖termA1C q n‖) ∧ HasSum (termA1C q) (rhsA1C q) := by
  let c : ℂ := qPochhammerInf (-q) q ^ 3
  refine single_of_cor_k_two (y := -1) (z := -omega3) (c := c) hq norm_neg_one norm_neg_omega3
    neg_one_add_inv_ne_neg_omega3 (fun n ↦ ?_) ?_
  · dsimp only [termA1C, corTwoTerm, c]
    rw [qPochhammerInf_neg_q_pow_succ hq n, qPochhammerInf_neg_q_pow_succ hq (n + 1),
      qPochhammer_pair_neg_omega3_succ hq n, qPochhammer_pair_mul_div_neg_one]
    field_simp [qPochhammer_neg_q_ne_zero hq n, qPochhammer_neg_q_ne_zero hq (n + 1)]
  · dsimp only [rhsA1C, corTwoRhs, c]
    rw [qC_neg_omega3_neg_one, one_sub_neg_one_mul, qPochhammerInf_pair_neg_omega3 hq,
      qPochhammerInf_pair_mul_div_neg_one]
    field_simp [qPochhammerInf_neg_q_ne_zero hq]
    ring

/-- Absolute summability for `\label{thm A'-1}` (`\eqref{Comp-1}`) when `‖q‖ < 1`. -/
theorem summable_norm_thmA'_1_c {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖q ^ (n + 1) * qPochhammerInf (-q ^ (n + 1)) q * qPochhammerInf (-q ^ (n + 2)) q ^ 2 *
        qPochhammer (-q ^ 3) (q ^ 3) n‖ :=
  (thmA'_1_c_core hq).1

/-- Univariate $q$-series identity `\eqref{Comp-1}` (`HasSum` form) for all `q : ℂ` with
`‖q‖ < 1` (including `q = 0`):
$\sum_{n \ge 0} q^{n+1} (-q^{n+1}; q)_\infty (-q^{n+2}; q)_\infty^2 (-q^3; q^3)_n =
\frac{1}{3} ((-q; q)_\infty^3 - (-q^3; q^3)_\infty)$. -/
theorem hasSum_thmA'_1_c {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (n + 1) * qPochhammerInf (-q ^ (n + 1)) q * qPochhammerInf (-q ^ (n + 2)) q ^ 2 *
          qPochhammer (-q ^ 3) (q ^ 3) n)
      ((1 / 3) * (qPochhammerInf (-q) q ^ 3 - qPochhammerInf (-q ^ 3) (q ^ 3))) :=
  (thmA'_1_c_core hq).2

/-- Univariate $q$-series identity `\eqref{Comp-1}` (`tsum` form) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_thmA'_1_c {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        q ^ (n + 1) * qPochhammerInf (-q ^ (n + 1)) q * qPochhammerInf (-q ^ (n + 2)) q ^ 2 *
          qPochhammer (-q ^ 3) (q ^ 3) n) =
      (1 / 3) * (qPochhammerInf (-q) q ^ 3 - qPochhammerInf (-q ^ 3) (q ^ 3)) :=
  (hasSum_thmA'_1_c hq).tsum_eq

private noncomputable abbrev termA1D (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n + 1) * qPochhammerInf (-q ^ (n + 1)) q * qPochhammerInf (q ^ (n + 2)) q ^ 2 *
    qPochhammer (-q ^ 3) (q ^ 3) n

private noncomputable abbrev rhsA1D (q : ℂ) : ℂ :=
  qPochhammerInf (-q ^ 3) (q ^ 3) - qPochhammerInf (-q) q * qPochhammerInf q q ^ 2

private lemma thmA'_1_d_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖termA1D q n‖) ∧ HasSum (termA1D q) (rhsA1D q) := by
  let c : ℂ := qPochhammerInf (-q) q * qPochhammerInf q q ^ 2
  refine single_of_cor_k_two (y := 1) (z := -omega3) (c := c) hq norm_one norm_neg_omega3
    one_add_inv_ne_neg_omega3 (fun n ↦ ?_) ?_
  · dsimp only [termA1D, corTwoTerm, c]
    rw [qPochhammerInf_neg_q_pow_succ hq n, qPochhammerInf_q_pow_succ hq (n + 1),
      qPochhammer_pair_neg_omega3_succ hq n, qPochhammer_pair_mul_div_one]
    field_simp [qPochhammer_neg_q_ne_zero hq n, qPochhammer_q_ne_zero hq (n + 1)]
  · dsimp only [rhsA1D, corTwoRhs, c]
    rw [qC_neg_omega3_one, one_sub_one_mul, qPochhammerInf_pair_neg_omega3 hq,
      qPochhammerInf_pair_mul_div_one]
    field_simp [qPochhammerInf_neg_q_ne_zero hq, qPochhammerInf_q_ne_zero hq]
    ring

/-- Absolute summability for `\label{thm A'-1}` (`\eqref{Comp-2}`) when `‖q‖ < 1`. -/
theorem summable_norm_thmA'_1_d {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖q ^ (n + 1) * qPochhammerInf (-q ^ (n + 1)) q * qPochhammerInf (q ^ (n + 2)) q ^ 2 *
        qPochhammer (-q ^ 3) (q ^ 3) n‖ :=
  (thmA'_1_d_core hq).1

/-- Univariate $q$-series identity `\eqref{Comp-2}` (`HasSum` form) for all `q : ℂ` with
`‖q‖ < 1` (including `q = 0`):
$\sum_{n \ge 0} q^{n+1} (-q^{n+1}; q)_\infty (q^{n+2}; q)_\infty^2 (-q^3; q^3)_n =
(-q^3; q^3)_\infty - (-q; q)_\infty (q; q)_\infty^2$. -/
theorem hasSum_thmA'_1_d {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (n + 1) * qPochhammerInf (-q ^ (n + 1)) q * qPochhammerInf (q ^ (n + 2)) q ^ 2 *
          qPochhammer (-q ^ 3) (q ^ 3) n)
      (qPochhammerInf (-q ^ 3) (q ^ 3) - qPochhammerInf (-q) q * qPochhammerInf q q ^ 2) :=
  (thmA'_1_d_core hq).2

/-- Univariate $q$-series identity `\eqref{Comp-2}` (`tsum` form) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_thmA'_1_d {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        q ^ (n + 1) * qPochhammerInf (-q ^ (n + 1)) q * qPochhammerInf (q ^ (n + 2)) q ^ 2 *
          qPochhammer (-q ^ 3) (q ^ 3) n) =
      qPochhammerInf (-q ^ 3) (q ^ 3) - qPochhammerInf (-q) q * qPochhammerInf q q ^ 2 :=
  (hasSum_thmA'_1_d hq).tsum_eq

end TheoremA1

/-! ### Second univariate family -/

section TheoremA2

private noncomputable abbrev termA2A (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n + 1) /
    (qPochhammerInf (q ^ (n + 2)) q * qPochhammerInf (-q ^ (n + 1)) q ^ 2 *
      qPochhammer (q ^ 3) (q ^ 3) (n + 1))

private noncomputable abbrev rhsA2A (q : ℂ) : ℂ :=
  1 / qPochhammerInf (q ^ 3) (q ^ 3) - qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)

private lemma thmA'_2_a_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖termA2A q n‖) ∧ HasSum (termA2A q) (rhsA2A q) := by
  let c : ℂ := 1 / (4 * qPochhammerInf q q * qPochhammerInf (-q) q ^ 2)
  refine single_of_cor_k_two (y := omega3) (z := -1) (c := c) hq norm_omega3 norm_neg_one
    neg_one_add_inv_ne_omega3.symm (fun n ↦ ?_) ?_
  · dsimp only [termA2A, corTwoTerm, c]
    rw [qPochhammerInf_q_pow_succ hq (n + 1), qPochhammerInf_neg_q_pow_succ hq n,
      qPochhammer_pair_neg_one_succ, qPochhammer_pair_mul_div_omega3 hq (n + 1)]
    field_simp [qPochhammerInf_q_ne_zero hq, qPochhammerInf_neg_q_ne_zero hq,
      qPochhammer_q_ne_zero hq (n + 1), qPochhammer_neg_q_ne_zero hq n,
      qPochhammer_q3_ne_zero hq (n + 1)]
  · dsimp only [rhsA2A, corTwoRhs, c]
    rw [qC_neg_one_omega3, one_sub_omega3_mul_one_sub_inv, qPochhammerInf_pair_neg_one hq,
      qPochhammerInf_pair_mul_div_omega3 hq,
      show qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) =
          1 / (qPochhammerInf q q * qPochhammerInf (-q) q ^ 2) by
        rw [qPochhammerInf_q_mul_neg_q_sq hq, one_div_div]]
    field_simp [qPochhammerInf_q_ne_zero hq, qPochhammerInf_neg_q_ne_zero hq,
      qPochhammerInf_q3_ne_zero hq]
    ring

/-- Absolute summability for `\label{thm A'-2}`(a) when `‖q‖ < 1`. -/
theorem summable_norm_thmA'_2_a {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖q ^ (n + 1) /
        (qPochhammerInf (q ^ (n + 2)) q * qPochhammerInf (-q ^ (n + 1)) q ^ 2 *
          qPochhammer (q ^ 3) (q ^ 3) (n + 1))‖ :=
  (thmA'_2_a_core hq).1

/-- Univariate $q$-series identity `\label{thm A'-2}`(a) (`HasSum` form) for all `q : ℂ` with
`‖q‖ < 1` (including `q = 0`):
$\sum_{n \ge 0} \frac{q^{n+1}}{(q^{n+2}; q)_\infty (-q^{n+1}; q)_\infty^2 (q^3; q^3)_{n+1}} =
\frac{1}{(q^3; q^3)_\infty} - \frac{(q; q^2)_\infty}{(q^2; q^2)_\infty}$. -/
theorem hasSum_thmA'_2_a {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (n + 1) /
          (qPochhammerInf (q ^ (n + 2)) q * qPochhammerInf (-q ^ (n + 1)) q ^ 2 *
            qPochhammer (q ^ 3) (q ^ 3) (n + 1)))
      (1 / qPochhammerInf (q ^ 3) (q ^ 3) -
        qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) :=
  (thmA'_2_a_core hq).2

/-- Univariate $q$-series identity `\label{thm A'-2}`(a) (`tsum` form) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_thmA'_2_a {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        q ^ (n + 1) /
          (qPochhammerInf (q ^ (n + 2)) q * qPochhammerInf (-q ^ (n + 1)) q ^ 2 *
            qPochhammer (q ^ 3) (q ^ 3) (n + 1))) =
      1 / qPochhammerInf (q ^ 3) (q ^ 3) -
        qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) :=
  (hasSum_thmA'_2_a hq).tsum_eq

private noncomputable abbrev termA2B (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n + 1) /
    (qPochhammerInf (-q ^ (n + 2)) q * qPochhammerInf (-q ^ (n + 1)) q ^ 2 *
      qPochhammer (-q ^ 3) (q ^ 3) (n + 1))

private noncomputable abbrev rhsA2B (q : ℂ) : ℂ :=
  (1 / 3) * (1 / qPochhammerInf (-q ^ 3) (q ^ 3) - 1 / qPochhammerInf (-q) q ^ 3)

private lemma thmA'_2_b_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖termA2B q n‖) ∧ HasSum (termA2B q) (rhsA2B q) := by
  let c : ℂ := 1 / (4 * qPochhammerInf (-q) q ^ 3)
  refine single_of_cor_k_two (y := -omega3) (z := -1) (c := c) hq norm_neg_omega3 norm_neg_one
    neg_one_add_inv_ne_neg_omega3.symm (fun n ↦ ?_) ?_
  · dsimp only [termA2B, corTwoTerm, c]
    rw [qPochhammerInf_neg_q_pow_succ hq (n + 1), qPochhammerInf_neg_q_pow_succ hq n,
      qPochhammer_pair_neg_one_succ, qPochhammer_pair_mul_div_neg_omega3 hq (n + 1)]
    field_simp [qPochhammerInf_neg_q_ne_zero hq, qPochhammer_neg_q_ne_zero hq n,
      qPochhammer_neg_q_ne_zero hq (n + 1), qPochhammer_neg_q3_ne_zero hq (n + 1)]
  · dsimp only [rhsA2B, corTwoRhs, c]
    rw [qC_neg_one_neg_omega3, one_sub_neg_omega3_mul, qPochhammerInf_pair_neg_one hq,
      qPochhammerInf_pair_mul_div_neg_omega3 hq]
    field_simp [qPochhammerInf_neg_q_ne_zero hq, qPochhammerInf_neg_q3_ne_zero hq]
    ring

/-- Absolute summability for `\label{thm A'-2}`(b) when `‖q‖ < 1`. -/
theorem summable_norm_thmA'_2_b {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖q ^ (n + 1) /
        (qPochhammerInf (-q ^ (n + 2)) q * qPochhammerInf (-q ^ (n + 1)) q ^ 2 *
          qPochhammer (-q ^ 3) (q ^ 3) (n + 1))‖ :=
  (thmA'_2_b_core hq).1

/-- Univariate $q$-series identity `\label{thm A'-2}`(b) (`HasSum` form, with the missing cube
exponent on `(-q; q)_\infty` restored relative to `main.tex:303`) for all `q : ℂ` with
`‖q‖ < 1` (including `q = 0`):
$\sum_{n \ge 0} \frac{q^{n+1}}{(-q^{n+2}; q)_\infty (-q^{n+1}; q)_\infty^2 (-q^3; q^3)_{n+1}} =
\frac{1}{3} \left(\frac{1}{(-q^3; q^3)_\infty} - \frac{1}{(-q; q)_\infty^3}\right)$. -/
theorem hasSum_thmA'_2_b {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (n + 1) /
          (qPochhammerInf (-q ^ (n + 2)) q * qPochhammerInf (-q ^ (n + 1)) q ^ 2 *
            qPochhammer (-q ^ 3) (q ^ 3) (n + 1)))
      ((1 / 3) * (1 / qPochhammerInf (-q ^ 3) (q ^ 3) - 1 / qPochhammerInf (-q) q ^ 3)) :=
  (thmA'_2_b_core hq).2

/-- Univariate $q$-series identity `\label{thm A'-2}`(b) (`tsum` form) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_thmA'_2_b {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        q ^ (n + 1) /
          (qPochhammerInf (-q ^ (n + 2)) q * qPochhammerInf (-q ^ (n + 1)) q ^ 2 *
            qPochhammer (-q ^ 3) (q ^ 3) (n + 1))) =
      (1 / 3) * (1 / qPochhammerInf (-q ^ 3) (q ^ 3) - 1 / qPochhammerInf (-q) q ^ 3) :=
  (hasSum_thmA'_2_b hq).tsum_eq

private noncomputable abbrev termA2C (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n + 1) * (qPochhammerInf (q ^ (n + 1)) q * qPochhammer (q ^ 3) (q ^ 3) n) /
    (qPochhammerInf (-q ^ (n + 2)) q * qPochhammer (-q ^ 3) (q ^ 3) (n + 1))

private noncomputable abbrev rhsA2C (q : ℂ) : ℂ :=
  (1 / 2) *
    (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf (-q ^ 3) (q ^ 3) -
      qPochhammerInf q q / qPochhammerInf (-q) q)

private lemma thmA'_2_c_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖termA2C q n‖) ∧ HasSum (termA2C q) (rhsA2C q) := by
  let c : ℂ := qPochhammerInf q q / (3 * qPochhammerInf (-q) q)
  refine single_of_cor_k_two (y := -omega3) (z := omega3) (c := c) hq norm_neg_omega3 norm_omega3
    omega3_add_inv_ne_neg_omega3.symm (fun n ↦ ?_) ?_
  · dsimp only [termA2C, corTwoTerm, c]
    rw [qPochhammerInf_q_pow_succ hq n, qPochhammerInf_neg_q_pow_succ hq (n + 1),
      qPochhammer_pair_omega3_succ hq n, qPochhammer_pair_mul_div_neg_omega3 hq (n + 1)]
    field_simp [qPochhammerInf_neg_q_ne_zero hq, qPochhammer_q_ne_zero hq n,
      qPochhammer_neg_q_ne_zero hq (n + 1), qPochhammer_neg_q3_ne_zero hq (n + 1)]
  · dsimp only [rhsA2C, corTwoRhs, c]
    rw [qC_omega3_neg_omega3, one_sub_neg_omega3_mul, qPochhammerInf_pair_omega3 hq,
      qPochhammerInf_pair_mul_div_neg_omega3 hq]
    field_simp [qPochhammerInf_q_ne_zero hq, qPochhammerInf_neg_q_ne_zero hq,
      qPochhammerInf_neg_q3_ne_zero hq]
    ring

/-- Absolute summability for `\label{thm A'-2}`(c) when `‖q‖ < 1`. -/
theorem summable_norm_thmA'_2_c {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖q ^ (n + 1) * (qPochhammerInf (q ^ (n + 1)) q * qPochhammer (q ^ 3) (q ^ 3) n) /
        (qPochhammerInf (-q ^ (n + 2)) q * qPochhammer (-q ^ 3) (q ^ 3) (n + 1))‖ :=
  (thmA'_2_c_core hq).1

/-- Univariate $q$-series identity `\label{thm A'-2}`(c) (`HasSum` form) for all `q : ℂ` with
`‖q‖ < 1` (including `q = 0`):
$\sum_{n \ge 0} q^{n+1} \frac{(q^{n+1}; q)_\infty (q^3; q^3)_n}
{(-q^{n+2}; q)_\infty (-q^3; q^3)_{n+1}} =
\frac{1}{2} \left(\frac{(q^3; q^3)_\infty}{(-q^3; q^3)_\infty} -
\frac{(q; q)_\infty}{(-q; q)_\infty}\right)$. -/
theorem hasSum_thmA'_2_c {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (n + 1) * (qPochhammerInf (q ^ (n + 1)) q * qPochhammer (q ^ 3) (q ^ 3) n) /
          (qPochhammerInf (-q ^ (n + 2)) q * qPochhammer (-q ^ 3) (q ^ 3) (n + 1)))
      ((1 / 2) *
        (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf (-q ^ 3) (q ^ 3) -
          qPochhammerInf q q / qPochhammerInf (-q) q)) :=
  (thmA'_2_c_core hq).2

/-- Univariate $q$-series identity `\label{thm A'-2}`(c) (`tsum` form) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_thmA'_2_c {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        q ^ (n + 1) * (qPochhammerInf (q ^ (n + 1)) q * qPochhammer (q ^ 3) (q ^ 3) n) /
          (qPochhammerInf (-q ^ (n + 2)) q * qPochhammer (-q ^ 3) (q ^ 3) (n + 1))) =
      (1 / 2) *
        (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf (-q ^ 3) (q ^ 3) -
          qPochhammerInf q q / qPochhammerInf (-q) q) :=
  (hasSum_thmA'_2_c hq).tsum_eq

private noncomputable abbrev termA2D (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n + 1) * (qPochhammerInf (-q ^ (n + 1)) q * qPochhammer (-q ^ 3) (q ^ 3) n) /
    (qPochhammerInf (q ^ (n + 2)) q * qPochhammer (q ^ 3) (q ^ 3) (n + 1))

private noncomputable abbrev rhsA2D (q : ℂ) : ℂ :=
  (-1 / 2) *
    (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (q ^ 3) (q ^ 3) -
      qPochhammerInf (-q) q / qPochhammerInf q q)

private lemma thmA'_2_d_core {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖termA2D q n‖) ∧ HasSum (termA2D q) (rhsA2D q) := by
  let c : ℂ := qPochhammerInf (-q) q / qPochhammerInf q q
  refine single_of_cor_k_two (y := omega3) (z := -omega3) (c := c) hq norm_omega3 norm_neg_omega3
    omega3_add_inv_ne_neg_omega3 (fun n ↦ ?_) ?_
  · dsimp only [termA2D, corTwoTerm, c]
    rw [qPochhammerInf_neg_q_pow_succ hq n, qPochhammerInf_q_pow_succ hq (n + 1),
      qPochhammer_pair_neg_omega3_succ hq n, qPochhammer_pair_mul_div_omega3 hq (n + 1)]
    field_simp [qPochhammerInf_q_ne_zero hq, qPochhammer_neg_q_ne_zero hq n,
      qPochhammer_q_ne_zero hq (n + 1), qPochhammer_q3_ne_zero hq (n + 1)]
  · dsimp only [rhsA2D, corTwoRhs, c]
    rw [qC_neg_omega3_omega3, one_sub_omega3_mul_one_sub_inv, qPochhammerInf_pair_neg_omega3 hq,
      qPochhammerInf_pair_mul_div_omega3 hq]
    field_simp [qPochhammerInf_q_ne_zero hq, qPochhammerInf_neg_q_ne_zero hq,
      qPochhammerInf_q3_ne_zero hq]
    ring

/-- Absolute summability for `\label{thm A'-2}`(d) when `‖q‖ < 1`. -/
theorem summable_norm_thmA'_2_d {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖q ^ (n + 1) * (qPochhammerInf (-q ^ (n + 1)) q * qPochhammer (-q ^ 3) (q ^ 3) n) /
        (qPochhammerInf (q ^ (n + 2)) q * qPochhammer (q ^ 3) (q ^ 3) (n + 1))‖ :=
  (thmA'_2_d_core hq).1

/-- Univariate $q$-series identity `\label{thm A'-2}`(d) (`HasSum` form) for all `q : ℂ` with
`‖q‖ < 1` (including `q = 0`):
$\sum_{n \ge 0} q^{n+1} \frac{(-q^{n+1}; q)_\infty (-q^3; q^3)_n}
{(q^{n+2}; q)_\infty (q^3; q^3)_{n+1}} =
-\frac{1}{2} \left(\frac{(-q^3; q^3)_\infty}{(q^3; q^3)_\infty} -
\frac{(-q; q)_\infty}{(q; q)_\infty}\right)$. -/
theorem hasSum_thmA'_2_d {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        q ^ (n + 1) * (qPochhammerInf (-q ^ (n + 1)) q * qPochhammer (-q ^ 3) (q ^ 3) n) /
          (qPochhammerInf (q ^ (n + 2)) q * qPochhammer (q ^ 3) (q ^ 3) (n + 1)))
      ((-1 / 2) *
        (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (q ^ 3) (q ^ 3) -
          qPochhammerInf (-q) q / qPochhammerInf q q)) :=
  (thmA'_2_d_core hq).2

/-- Univariate $q$-series identity `\label{thm A'-2}`(d) (`tsum` form) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_thmA'_2_d {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        q ^ (n + 1) * (qPochhammerInf (-q ^ (n + 1)) q * qPochhammer (-q ^ 3) (q ^ 3) n) /
          (qPochhammerInf (q ^ (n + 2)) q * qPochhammer (q ^ 3) (q ^ 3) (n + 1))) =
      (-1 / 2) *
        (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (q ^ 3) (q ^ 3) -
          qPochhammerInf (-q) q / qPochhammerInf q q) :=
  (hasSum_thmA'_2_d hq).tsum_eq

end TheoremA2

end Papers.arxiv_2502_01875
