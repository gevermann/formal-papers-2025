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
# Double $q$-Series Identities (Theorems 4 and 5)

Formalization of the intermediate identities (`ds1-a1`, `ds1-a2`, `ds2-a1`, `ds2-a2`, `ds2-b1`,
`ds2-b2`), Theorem 4, and Theorem 5 from
George E. Andrews and Mohamed El Bachraoui, *On a formula of the $q$-series
${}_{2k+4}\phi_{2k+3}$ and its applications* (`main.tex`,
arXiv:2502.01875v1).

All results hold for all complex parameters `q : ℂ` satisfying `‖q‖ < 1` (including `q = 0`).

## Main declarations

* Intermediate identities: `Papers.arxiv_2502_01875.summable_norm_ds1_a1`,
  `Papers.arxiv_2502_01875.hasSum_ds1_a1`, `Papers.arxiv_2502_01875.tsum_ds1_a1`,
  `Papers.arxiv_2502_01875.summable_norm_ds1_a2`, `Papers.arxiv_2502_01875.hasSum_ds1_a2`,
  `Papers.arxiv_2502_01875.tsum_ds1_a2`, `Papers.arxiv_2502_01875.tsum_tsum_ds1_a2`,
  `Papers.arxiv_2502_01875.summable_norm_ds2_a1`, `Papers.arxiv_2502_01875.hasSum_ds2_a1`,
  `Papers.arxiv_2502_01875.tsum_ds2_a1`, `Papers.arxiv_2502_01875.tsum_ds2_a1_omega3`,
  `Papers.arxiv_2502_01875.summable_norm_ds2_a2`, `Papers.arxiv_2502_01875.hasSum_ds2_a2`,
  `Papers.arxiv_2502_01875.tsum_ds2_a2`, `Papers.arxiv_2502_01875.tsum_tsum_ds2_a2`,
  `Papers.arxiv_2502_01875.tsum_ds2_a2_omega3`,
  `Papers.arxiv_2502_01875.summable_norm_ds2_b1`, `Papers.arxiv_2502_01875.hasSum_ds2_b1`,
  `Papers.arxiv_2502_01875.tsum_ds2_b1`, `Papers.arxiv_2502_01875.summable_norm_ds2_b2`,
  `Papers.arxiv_2502_01875.hasSum_ds2_b2`, `Papers.arxiv_2502_01875.tsum_ds2_b2`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds2_b2`.
* Theorem 4 (`\label{thm DS-1}`, (a)--(d)): `Papers.arxiv_2502_01875.summable_norm_ds1_a`,
  `Papers.arxiv_2502_01875.hasSum_ds1_a`, `Papers.arxiv_2502_01875.tsum_ds1_a`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds1_a`, `Papers.arxiv_2502_01875.summable_norm_ds1_b`,
  `Papers.arxiv_2502_01875.hasSum_ds1_b`, `Papers.arxiv_2502_01875.tsum_ds1_b`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds1_b`, `Papers.arxiv_2502_01875.summable_norm_ds1_c`,
  `Papers.arxiv_2502_01875.hasSum_ds1_c`, `Papers.arxiv_2502_01875.tsum_ds1_c`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds1_c`, `Papers.arxiv_2502_01875.summable_norm_ds1_d`,
  `Papers.arxiv_2502_01875.hasSum_ds1_d`, `Papers.arxiv_2502_01875.tsum_ds1_d`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds1_d`.
* Theorem 5 (`\label{thm DS-2}`, (a)--(d)): `Papers.arxiv_2502_01875.summable_norm_ds2_a`,
  `Papers.arxiv_2502_01875.hasSum_ds2_a`, `Papers.arxiv_2502_01875.tsum_ds2_a`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds2_a`, `Papers.arxiv_2502_01875.summable_norm_ds2_b`,
  `Papers.arxiv_2502_01875.hasSum_ds2_b`, `Papers.arxiv_2502_01875.tsum_ds2_b`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds2_b`, `Papers.arxiv_2502_01875.summable_norm_ds2_c`,
  `Papers.arxiv_2502_01875.hasSum_ds2_c`, `Papers.arxiv_2502_01875.tsum_ds2_c`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds2_c`, `Papers.arxiv_2502_01875.summable_norm_ds2_d`,
  `Papers.arxiv_2502_01875.hasSum_ds2_d`, `Papers.arxiv_2502_01875.tsum_ds2_d`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds2_d`.

## Source correspondence

* `main.tex`:
  - Section 5 (`\label{sec proof DS-1}`, lines 593--604): `\eqref{ds1-a1}`, `\eqref{ds1-a2}`.
  - Section 2, `\label{thm DS-1}` (lines 328--354): parts (a)--(d).
  - Section 6 (`\label{sec proof DS-2-3}`, lines 625--675): `\eqref{ds2-a1}`, `\eqref{ds2-a2}`,
    `\eqref{ds2-b1}`, `\eqref{ds2-b2}`.
  - Section 2, `\label{thm DS-2}` (lines 356--382): parts (a)--(d).

## Formalization Notes

None in the formalized statements (in `main.tex`, the intermediate proof displays at lines 651
and 681 omit a leading `=` sign, which does not affect any theorem or equation statement).
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf)

/-! ### Private algebraic, nonvanishing, and summation-shift helpers -/

section Helpers

private noncomputable def corTwoTerm (y z q : ℂ) (n : ℕ) : ℂ :=
  q ^ n * (qPochhammer z q n * qPochhammer z⁻¹ q n) /
    (qPochhammer (q * y) q n * qPochhammer (q / y) q n)
private noncomputable def corThreeTerm (x y z q : ℂ) (p : ℕ × ℕ) : ℂ :=
  q ^ (2 * p.1 + p.2) * (qPochhammer y q p.1 * qPochhammer y⁻¹ q p.1 *
      (qPochhammer z q (p.1 + p.2) * qPochhammer z⁻¹ q (p.1 + p.2))) /
    (qPochhammer (q * x) q p.1 * qPochhammer (q / x) q p.1 *
      (qPochhammer (q * y) q (p.1 + p.2) * qPochhammer (q / y) q (p.1 + p.2)))
private lemma corThreeTerm_zero_left (x y z q : ℂ) (n : ℕ) :
    corThreeTerm x y z q (0, n) = corTwoTerm y z q n := by simp [corThreeTerm, corTwoTerm]
private lemma norm_neg_one : ‖(-1 : ℂ)‖ = 1 := by simp
private lemma norm_neg_omega3 : ‖(-omega3 : ℂ)‖ = 1 := by rw [norm_neg, norm_omega3]
private lemma neg_one_inv : (-1 : ℂ)⁻¹ = -1 := by norm_num
private lemma one_add_inv : (1 : ℂ) + (1 : ℂ)⁻¹ = 2 := by norm_num
private lemma neg_one_add_inv : (-1 : ℂ) + (-1 : ℂ)⁻¹ = -2 := by norm_num
private lemma one_sub_neg_one_mul : (1 - (-1 : ℂ)) * (1 - (-1 : ℂ)⁻¹) = 4 := by norm_num
private lemma one_sub_neg_omega3_mul : (1 - (-omega3)) * (1 - (-omega3)⁻¹) = 1 := by
  rw [inv_neg]; simpa [sub_neg_eq_add] using one_add_omega3_mul_one_add_inv
private lemma ne_add_inv_one_w : (1 : ℂ) + (1 : ℂ)⁻¹ ≠ omega3 + omega3⁻¹ := by
  rw [one_add_inv, omega3_add_inv]; norm_num
private lemma ne_add_inv_one_nw : (1 : ℂ) + (1 : ℂ)⁻¹ ≠ (-omega3) + (-omega3)⁻¹ := by
  rw [one_add_inv, neg_omega3_add_inv]; norm_num
private lemma ne_add_inv_n1_w : (-1 : ℂ) + (-1 : ℂ)⁻¹ ≠ omega3 + omega3⁻¹ := by
  rw [neg_one_add_inv, omega3_add_inv]; norm_num
private lemma ne_add_inv_n1_nw : (-1 : ℂ) + (-1 : ℂ)⁻¹ ≠ (-omega3) + (-omega3)⁻¹ := by
  rw [neg_one_add_inv, neg_omega3_add_inv]; norm_num
private lemma ne_add_inv_w_nw : omega3 + omega3⁻¹ ≠ (-omega3) + (-omega3)⁻¹ := by
  rw [omega3_add_inv, neg_omega3_add_inv]; norm_num
private lemma qC_eq_inv_sub (z y : ℂ) : qC z y = ((z + z⁻¹) - (y + y⁻¹))⁻¹ := by
  rw [qC_def]; ring_nf
private lemma qD_eq_mul (z y : ℂ) : qD z y = ((1 - y) * (1 - y⁻¹)) * ((1 - z) * (1 - z⁻¹)) := by
  rw [qD_def]; ring
private lemma norm_cube_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 3‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
private lemma mul_neg_omega3 (q : ℂ) : q * (-omega3) = -q * omega3 := by ring
private lemma div_neg_omega3 (q : ℂ) : q / (-omega3) = -q / omega3 := by ring
private lemma qPochhammerInf_mul_unit_ne_zero {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ = 1) :
    qPochhammerInf (q * u) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [norm_mul, hu, mul_one])
private lemma qPochhammerInf_div_unit_ne_zero {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ = 1) :
    qPochhammerInf (q / u) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [norm_div, hu, div_one])
private lemma qPochhammerInf_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf q q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
private lemma qPochhammerInf_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf (-q) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [norm_neg])
private lemma qPochhammerInf_cube_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_cube_lt_one hq) (norm_cube_lt_one hq)
private lemma qPochhammerInf_neg_cube_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q ^ 3) (q ^ 3) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_cube_lt_one hq)
    (by rw [norm_neg]; exact norm_cube_lt_one hq)
private lemma qPochhammer_ne_zero_of_inf {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0) (k : ℕ) : qPochhammer a q k ≠ 0 := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a k] at ha; exact left_ne_zero_of_mul ha
private lemma qPochhammer_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) : qPochhammer q q m ≠ 0 :=
  qPochhammer_ne_zero_of_inf hq (qPochhammerInf_self_ne_zero hq) m
private lemma qPochhammer_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    qPochhammer (-q) q m ≠ 0 := qPochhammer_ne_zero_of_inf hq (qPochhammerInf_neg_ne_zero hq) m
private lemma qPochhammer_cube_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    qPochhammer (q ^ 3) (q ^ 3) m ≠ 0 :=
  qPochhammer_ne_zero_of_inf (norm_cube_lt_one hq) (qPochhammerInf_cube_ne_zero hq) m
private lemma qPochhammer_neg_cube_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    qPochhammer (-q ^ 3) (q ^ 3) m ≠ 0 :=
  qPochhammer_ne_zero_of_inf (norm_cube_lt_one hq) (qPochhammerInf_neg_cube_ne_zero hq) m
private lemma qPochhammer_mul_div_omega3 {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q * omega3) q k * qPochhammer (q / omega3) q k =
      qPochhammer (q ^ 3) (q ^ 3) k / qPochhammer q q k := by
  rw [div_eq_mul_inv q omega3, qPochhammer_mul_omega3 q q k]
  field_simp [qPochhammer_self_ne_zero hq k]
private lemma qPochhammer_mul_div_neg_omega3 {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q * (-omega3)) q k * qPochhammer (q / (-omega3)) q k =
      qPochhammer (-q ^ 3) (q ^ 3) k / qPochhammer (-q) q k := by
  rw [div_eq_mul_inv q (-omega3), qPochhammer_mul_neg_omega3 q q k]
  field_simp [qPochhammer_neg_ne_zero hq k]
private lemma qPochhammer_omega3_pair_succ {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer omega3 q (k + 1) * qPochhammer omega3⁻¹ q (k + 1) =
      3 * (qPochhammer (q ^ 3) (q ^ 3) k / qPochhammer q q k) := by
  rw [TauCeti.qPochhammer_succ_left omega3 q k, TauCeti.qPochhammer_succ_left omega3⁻¹ q k,
    mul_mul_mul_comm, one_sub_omega3_mul_one_sub_inv, mul_comm omega3 q, mul_comm omega3⁻¹ q,
    ← div_eq_mul_inv q omega3, qPochhammer_mul_div_omega3 hq k]
private lemma qPochhammer_neg_omega3_pair_succ {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (-omega3) q (k + 1) * qPochhammer (-omega3)⁻¹ q (k + 1) =
      qPochhammer (-q ^ 3) (q ^ 3) k / qPochhammer (-q) q k := by
  rw [TauCeti.qPochhammer_succ_left (-omega3) q k, TauCeti.qPochhammer_succ_left (-omega3)⁻¹ q k,
    mul_mul_mul_comm, one_sub_neg_omega3_mul, one_mul, mul_comm (-omega3) q,
    mul_comm (-omega3)⁻¹ q, ← div_eq_mul_inv q (-omega3), qPochhammer_mul_div_neg_omega3 hq k]
private lemma qPochhammer_neg_one_pair_succ (q : ℂ) (k : ℕ) :
    qPochhammer (-1) q (k + 1) * qPochhammer (-1 : ℂ)⁻¹ q (k + 1) = 4 * qPochhammer (-q) q k ^ 2 :=
  by rw [neg_one_inv, TauCeti.qPochhammer_succ_left (-1) q k, neg_one_mul]; ring
private lemma qPochhammer_mul_div_one (q : ℂ) (k : ℕ) :
    qPochhammer (q * 1) q k * qPochhammer (q / 1) q k = qPochhammer q q k ^ 2 :=
  by rw [mul_one, div_one, sq]
private lemma qPochhammer_mul_div_neg_one (q : ℂ) (k : ℕ) :
    qPochhammer (q * (-1)) q k * qPochhammer (q / (-1)) q k = qPochhammer (-q) q k ^ 2 :=
  by rw [mul_neg, mul_one, div_neg, div_one, sq]
private lemma qPochhammerInf_mul_div_omega3 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q * omega3) q * qPochhammerInf (q / omega3) q =
      qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q := by
  rw [div_eq_mul_inv q omega3, qPochhammerInf_mul_omega3 q hq]
  field_simp [qPochhammerInf_self_ne_zero hq]
private lemma qPochhammerInf_mul_div_neg_omega3 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q * (-omega3)) q * qPochhammerInf (q / (-omega3)) q =
      qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q := by
  rw [div_eq_mul_inv q (-omega3), qPochhammerInf_mul_neg_omega3 q hq]
  field_simp [qPochhammerInf_neg_ne_zero hq]
private lemma qPochhammerInf_omega3_pair {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf omega3 q * qPochhammerInf omega3⁻¹ q =
      3 * (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q) := by
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq omega3,
    TauCeti.qPochhammerInf_eq_mul_shift hq omega3⁻¹, mul_mul_mul_comm,
    one_sub_omega3_mul_one_sub_inv, mul_comm omega3 q, mul_comm omega3⁻¹ q,
    ← div_eq_mul_inv q omega3, qPochhammerInf_mul_div_omega3 hq]
private lemma qPochhammerInf_neg_omega3_pair {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-omega3) q * qPochhammerInf (-omega3)⁻¹ q =
      qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q := by
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq (-omega3),
    TauCeti.qPochhammerInf_eq_mul_shift hq (-omega3)⁻¹, mul_mul_mul_comm, one_sub_neg_omega3_mul,
    one_mul, mul_comm (-omega3) q, mul_comm (-omega3)⁻¹ q, ← div_eq_mul_inv q (-omega3),
    qPochhammerInf_mul_div_neg_omega3 hq]
private lemma qPochhammerInf_neg_one_pair {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-1) q * qPochhammerInf (-1 : ℂ)⁻¹ q = 4 * qPochhammerInf (-q) q ^ 2 := by
  rw [neg_one_inv, TauCeti.qPochhammerInf_eq_mul_shift hq (-1), neg_one_mul]; ring
private lemma qPochhammerInf_mul_div_one (q : ℂ) :
    qPochhammerInf (q * 1) q * qPochhammerInf (q / 1) q = qPochhammerInf q q ^ 2 :=
  by rw [mul_one, div_one, sq]
private lemma qPochhammerInf_mul_div_neg_one (q : ℂ) :
    qPochhammerInf (q * (-1)) q * qPochhammerInf (q / (-1)) q = qPochhammerInf (-q) q ^ 2 :=
  by rw [mul_neg, mul_one, div_neg, div_one, sq]
private lemma summable_norm_cor_k_two_unit {y z q : ℂ} (hq : ‖q‖ < 1) (hy : ‖y‖ = 1) :
    Summable fun n : ℕ ↦ ‖corTwoTerm y z q n‖ :=
  summable_norm_cor_k_two hq (qPochhammerInf_mul_unit_ne_zero hq hy)
    (qPochhammerInf_div_unit_ne_zero hq hy)
private lemma hasSum_cor_k_two_unit {y z q : ℂ} (hq : ‖q‖ < 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hyz : y + y⁻¹ ≠ z + z⁻¹) :
    HasSum (corTwoTerm y z q) (qC z y * ((1 - y) * (1 - y⁻¹) -
      qPochhammerInf z q * qPochhammerInf z⁻¹ q /
        (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q))) :=
  hasSum_cor_k_two hq (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero))
    (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)) hyz
    (qPochhammerInf_mul_unit_ne_zero hq hy) (qPochhammerInf_div_unit_ne_zero hq hy)
private lemma summable_norm_cor_k_three_unit {x y z q : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) : Summable fun p : ℕ × ℕ ↦ ‖corThreeTerm x y z q p‖ :=
  summable_norm_cor_k_three hq (qPochhammerInf_mul_unit_ne_zero hq hx)
    (qPochhammerInf_div_unit_ne_zero hq hx) (qPochhammerInf_mul_unit_ne_zero hq hy)
    (qPochhammerInf_div_unit_ne_zero hq hy)
private lemma hasSum_cor_k_three_unit {x y z q : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hxy : x + x⁻¹ ≠ y + y⁻¹) (hxz : x + x⁻¹ ≠ z + z⁻¹)
    (hyz : y + y⁻¹ ≠ z + z⁻¹) :
    HasSum (corThreeTerm x y z q) (qD x y * qC z y * qC z x - qD x z * qC z y * qC y x *
        ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
          (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)) +
      qD y z * qC z y * (qC y x - qC z x) * ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
        (qPochhammerInf (q * x) q * qPochhammerInf (q / x) q))) :=
  hasSum_cor_k_three hq (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
    (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero))
    (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)) hxy hxz hyz
    (qPochhammerInf_mul_unit_ne_zero hq hx) (qPochhammerInf_div_unit_ne_zero hq hx)
    (qPochhammerInf_mul_unit_ne_zero hq hy) (qPochhammerInf_div_unit_ne_zero hq hy)
private def prodSuccEquiv : ℕ ⊕ (ℕ × ℕ) ≃ ℕ × ℕ where
  toFun := Sum.elim (fun n ↦ (0, n)) (fun p ↦ (p.1 + 1, p.2))
  invFun p := match p.1 with | 0 => Sum.inl p.2 | m + 1 => Sum.inr (m, p.2)
  left_inv x := by rcases x with n | ⟨m, n⟩ <;> rfl
  right_inv p := by rcases p with ⟨_ | m, n⟩ <;> rfl
private lemma summable_norm_shifted_scaled {F G : ℕ × ℕ → ℂ} {c : ℂ}
    (hF : Summable fun p ↦ ‖F p‖) (hG : ∀ p, G p = c * F (p.1 + 1, p.2)) :
    Summable fun p ↦ ‖G p‖ := by
  have hs : Summable fun p : ℕ × ℕ ↦ ‖F (p.1 + 1, p.2)‖ :=
    (prodSuccEquiv.summable_iff.mpr hF).comp_injective Sum.inr_injective
  exact (hs.mul_left ‖c‖).congr fun p ↦ by rw [hG p, norm_mul]
private lemma hasSum_shifted_scaled {F G : ℕ × ℕ → ℂ} {c S S₀ R : ℂ}
    (hF : HasSum F S) (hF0 : HasSum (fun n ↦ F (0, n)) S₀)
    (hG : ∀ p, G p = c * F (p.1 + 1, p.2)) (hR : c * (S - S₀) = R) : HasSum G R := by
  have hFeq : HasSum (fun x : ℕ ⊕ (ℕ × ℕ) ↦ F (prodSuccEquiv x)) S :=
    prodSuccEquiv.hasSum_iff.mpr hF
  have hs1 : Summable fun p : ℕ × ℕ ↦ F (p.1 + 1, p.2) :=
    hFeq.summable.comp_injective Sum.inr_injective
  have hval : (∑' p : ℕ × ℕ, F (p.1 + 1, p.2)) = S - S₀ := by
    linear_combination -(hFeq.unique (hF0.sum hs1.hasSum))
  rw [← hR]; exact ((hval ▸ hs1.hasSum).mul_left c).congr_fun hG
private lemma hasSum_of_eq_rhs {α : Type*} {f : α → ℂ} {a b : ℂ} (h : HasSum f a)
    (hab : a = b) : HasSum f b := hab ▸ h
private lemma qC_neg_omega3_omega3 : qC (-omega3) omega3 = 1 / 2 :=
  by rw [qC_eq_inv_sub, neg_omega3_add_inv, omega3_add_inv]; norm_num
private lemma qC_omega3_neg_omega3 : qC omega3 (-omega3) = -1 / 2 :=
  by rw [qC_swap, qC_neg_omega3_omega3]; norm_num
private lemma qC_omega3_one : qC omega3 1 = -1 / 3 :=
  by rw [qC_eq_inv_sub, omega3_add_inv, one_add_inv]; norm_num
private lemma qC_neg_omega3_one : qC (-omega3) 1 = -1 :=
  by rw [qC_eq_inv_sub, neg_omega3_add_inv, one_add_inv]; norm_num
private lemma qC_omega3_neg_one : qC omega3 (-1) = 1 :=
  by rw [qC_eq_inv_sub, omega3_add_inv, neg_one_add_inv]; norm_num
private lemma qC_neg_omega3_neg_one : qC (-omega3) (-1) = 1 / 3 :=
  by rw [qC_eq_inv_sub, neg_omega3_add_inv, neg_one_add_inv]; norm_num
private lemma qC_neg_one_omega3 : qC (-1) omega3 = -1 := by rw [qC_swap, qC_omega3_neg_one]
private lemma qC_neg_one_neg_omega3 : qC (-1) (-omega3) = -1 / 3 :=
  by rw [qC_swap, qC_neg_omega3_neg_one]; norm_num
private lemma qD_omega3_neg_omega3 : qD omega3 (-omega3) = 3 :=
  by rw [qD_eq_mul, one_sub_omega3_mul_one_sub_inv, one_sub_neg_omega3_mul]; norm_num
private lemma qD_neg_omega3_omega3 : qD (-omega3) omega3 = 3 :=
  by rw [qD_comm, qD_omega3_neg_omega3]
private lemma qD_neg_one_omega3 : qD (-1) omega3 = 12 :=
  by rw [qD_neg_one_left, mul_assoc, one_sub_omega3_mul_one_sub_inv]; norm_num
private lemma qD_neg_one_neg_omega3 : qD (-1) (-omega3) = 4 :=
  by rw [qD_neg_one_left, mul_assoc, one_sub_neg_omega3_mul]; norm_num
private lemma qD_omega3_neg_one : qD omega3 (-1) = 12 := by rw [qD_comm, qD_neg_one_omega3]
private lemma qD_neg_omega3_neg_one : qD (-omega3) (-1) = 4 :=
  by rw [qD_comm, qD_neg_one_neg_omega3]
private lemma add_one_add (a b : ℕ) : a + 1 + b = a + b + 1 := by omega

end Helpers

/-! ### Intermediate single- and double-series evaluations -/

section IntermediateIdentities

/-- Absolute summability of the single series in `\eqref{ds1-a1}` for `‖q‖ < 1`. -/
theorem summable_norm_ds1_a1 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ n * (qPochhammer (-omega3) q n * qPochhammer (-omega3)⁻¹ q n) /
      (qPochhammer (q * omega3) q n * qPochhammer (q / omega3) q n)‖ :=
  summable_norm_cor_k_two_unit hq norm_omega3
/-- Evaluation of `\eqref{ds1-a1}` (`HasSum` form) for `‖q‖ < 1` (including `q = 0`). -/
theorem hasSum_ds1_a1 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ n * (qPochhammer (-omega3) q n * qPochhammer (-omega3)⁻¹ q n) /
        (qPochhammer (q * omega3) q n * qPochhammer (q / omega3) q n))
      (3 / 2 - 1 / 2 * (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q /
        (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q))) := by
  refine hasSum_of_eq_rhs
    (hasSum_cor_k_two_unit hq norm_omega3 norm_neg_omega3 ne_add_inv_w_nw) ?_
  rw [qC_neg_omega3_omega3, one_sub_omega3_mul_one_sub_inv, qPochhammerInf_neg_omega3_pair hq,
    qPochhammerInf_mul_div_omega3 hq]
  field_simp [qPochhammerInf_cube_ne_zero hq, qPochhammerInf_neg_ne_zero hq]
/-- Evaluation of `\eqref{ds1-a1}` (`tsum` form) for `‖q‖ < 1` (including `q = 0`). -/
theorem tsum_ds1_a1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ n * (qPochhammer (-omega3) q n * qPochhammer (-omega3)⁻¹ q n) /
        (qPochhammer (q * omega3) q n * qPochhammer (q / omega3) q n)) =
      3 / 2 - 1 / 2 * (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q /
        (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q)) := (hasSum_ds1_a1 hq).tsum_eq

/-- Absolute summability of the double series in `\eqref{ds1-a2}` on `ℕ × ℕ` for `‖q‖ < 1`. -/
theorem summable_norm_ds1_a2 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (2 * p.1 + p.2) * (qPochhammer omega3 q p.1 *
        qPochhammer omega3⁻¹ q p.1 * (qPochhammer (-omega3) q (p.1 + p.2) *
          qPochhammer (-omega3)⁻¹ q (p.1 + p.2))) / (qPochhammer q q p.1 ^ 2 *
        (qPochhammer (q * omega3) q (p.1 + p.2) * qPochhammer (q / omega3) q (p.1 + p.2)))‖ :=
  (summable_norm_cor_k_three_unit (x := 1) (y := omega3) (z := -omega3) hq norm_one
    norm_omega3).congr fun p ↦ by dsimp only [corThreeTerm]; rw [qPochhammer_mul_div_one]
/-- Evaluation of `\eqref{ds1-a2}` (`HasSum` form on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem hasSum_ds1_a2 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (2 * p.1 + p.2) * (qPochhammer omega3 q p.1 *
          qPochhammer omega3⁻¹ q p.1 * (qPochhammer (-omega3) q (p.1 + p.2) *
            qPochhammer (-omega3)⁻¹ q (p.1 + p.2))) / (qPochhammer q q p.1 ^ 2 *
          (qPochhammer (q * omega3) q (p.1 + p.2) * qPochhammer (q / omega3) q (p.1 + p.2))))
      (qPochhammerInf (-q ^ 3) (q ^ 3) / (qPochhammerInf (-q) q * qPochhammerInf q q ^ 2)) := by
  refine hasSum_of_eq_rhs ((hasSum_cor_k_three_unit hq norm_one norm_omega3 norm_neg_omega3
      ne_add_inv_one_w ne_add_inv_one_nw ne_add_inv_w_nw).congr_fun fun p ↦ by
    dsimp only [corThreeTerm]; rw [qPochhammer_mul_div_one]) ?_
  simp only [qD_one_left, qD_omega3_neg_omega3, qC_neg_omega3_omega3, qC_omega3_one,
    qC_neg_omega3_one, qPochhammerInf_mul_div_neg_omega3 hq, qPochhammerInf_mul_div_one]
  field_simp [qPochhammerInf_self_ne_zero hq, qPochhammerInf_neg_ne_zero hq]; ring
/-- Evaluation of `\eqref{ds1-a2}` (`tsum` form on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem tsum_ds1_a2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * p.1 + p.2) * (qPochhammer omega3 q p.1 * qPochhammer omega3⁻¹ q p.1 *
          (qPochhammer (-omega3) q (p.1 + p.2) * qPochhammer (-omega3)⁻¹ q (p.1 + p.2))) /
        (qPochhammer q q p.1 ^ 2 * (qPochhammer (q * omega3) q (p.1 + p.2) *
          qPochhammer (q / omega3) q (p.1 + p.2)))) = qPochhammerInf (-q ^ 3) (q ^ 3) /
      (qPochhammerInf (-q) q * qPochhammerInf q q ^ 2) := (hasSum_ds1_a2 hq).tsum_eq
/-- Iterated `∑' m, ∑' n` evaluation of `\eqref{ds1-a2}` for `‖q‖ < 1`. -/
theorem tsum_tsum_ds1_a2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (2 * m + n) * (qPochhammer omega3 q m * qPochhammer omega3⁻¹ q m *
          (qPochhammer (-omega3) q (m + n) * qPochhammer (-omega3)⁻¹ q (m + n))) /
        (qPochhammer q q m ^ 2 * (qPochhammer (q * omega3) q (m + n) *
          qPochhammer (q / omega3) q (m + n)))) = qPochhammerInf (-q ^ 3) (q ^ 3) /
      (qPochhammerInf (-q) q * qPochhammerInf q q ^ 2) := by
  rw [← (hasSum_ds1_a2 hq).summable.tsum_prod]; exact tsum_ds1_a2 hq

/-- Absolute summability of the single series in `\eqref{ds2-a1}` for `‖q‖ < 1`. -/
theorem summable_norm_ds2_a1 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ n * (qPochhammer omega3 q n * qPochhammer omega3⁻¹ q n) /
      qPochhammer (-q) q n ^ 2‖ :=
  (summable_norm_cor_k_two_unit (y := -1) (z := omega3) hq norm_neg_one).congr fun n ↦ by
    dsimp only [corTwoTerm]; rw [qPochhammer_mul_div_neg_one]
/-- Evaluation of `\eqref{ds2-a1}` (`HasSum` form) for `‖q‖ < 1` (including `q = 0`). -/
theorem hasSum_ds2_a1 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ n * (qPochhammer omega3 q n * qPochhammer omega3⁻¹ q n) /
        qPochhammer (-q) q n ^ 2)
      (4 - 3 * (qPochhammerInf (q ^ 3) (q ^ 3) /
        (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2)))) := by
  refine hasSum_of_eq_rhs ((hasSum_cor_k_two_unit hq norm_neg_one norm_omega3
      ne_add_inv_n1_w).congr_fun fun n ↦ by
    dsimp only [corTwoTerm]; rw [qPochhammer_mul_div_neg_one]) ?_
  rw [qC_omega3_neg_one, one_sub_neg_one_mul, qPochhammerInf_omega3_pair hq,
    qPochhammerInf_mul_div_neg_one, QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]
  field_simp [qPochhammerInf_self_ne_zero hq, qPochhammerInf_neg_ne_zero hq]
/-- Evaluation of `\eqref{ds2-a1}` (`tsum` form) for `‖q‖ < 1` (including `q = 0`). -/
theorem tsum_ds2_a1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ n * (qPochhammer omega3 q n * qPochhammer omega3⁻¹ q n) /
        qPochhammer (-q) q n ^ 2) = 4 - 3 * (qPochhammerInf (q ^ 3) (q ^ 3) /
        (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2))) := (hasSum_ds2_a1 hq).tsum_eq
/-- Intermediate `ω`-product form of `\eqref{ds2-a1}` for `‖q‖ < 1`. -/
theorem tsum_ds2_a1_omega3 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ n * (qPochhammer omega3 q n * qPochhammer omega3⁻¹ q n) /
        qPochhammer (-q) q n ^ 2) =
      4 - qPochhammerInf omega3 q * qPochhammerInf omega3⁻¹ q / qPochhammerInf (-q) q ^ 2 := by
  rw [tsum_ds2_a1 hq, qPochhammerInf_omega3_pair hq, QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]
  field_simp [qPochhammerInf_self_ne_zero hq, qPochhammerInf_neg_ne_zero hq]

/-- Absolute summability of the double series in `\eqref{ds2-a2}` on `ℕ × ℕ` for `‖q‖ < 1`. -/
theorem summable_norm_ds2_a2 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (2 * p.1 + p.2) * (qPochhammer (-1) q p.1 ^ 2 *
        (qPochhammer omega3 q (p.1 + p.2) * qPochhammer omega3⁻¹ q (p.1 + p.2))) /
      (qPochhammer (-q * omega3) q p.1 * qPochhammer (-q / omega3) q p.1 *
        qPochhammer (-q) q (p.1 + p.2) ^ 2)‖ :=
  (summable_norm_cor_k_three_unit (x := -omega3) (y := -1) (z := omega3) hq norm_neg_omega3
    norm_neg_one).congr fun p ↦ by
      dsimp only [corThreeTerm]
      rw [qPochhammer_mul_div_neg_one, neg_one_inv, ← sq, mul_neg_omega3, div_neg_omega3]
/-- Evaluation of `\eqref{ds2-a2}` (`HasSum` form on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem hasSum_ds2_a2 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (2 * p.1 + p.2) * (qPochhammer (-1) q p.1 ^ 2 *
          (qPochhammer omega3 q (p.1 + p.2) * qPochhammer omega3⁻¹ q (p.1 + p.2))) /
        (qPochhammer (-q * omega3) q p.1 * qPochhammer (-q / omega3) q p.1 *
          qPochhammer (-q) q (p.1 + p.2) ^ 2))
      (2 * (qPochhammerInf (-q) q * qPochhammerInf (q ^ 3) (q ^ 3) /
          (qPochhammerInf q q * qPochhammerInf (-q ^ 3) (q ^ 3))) +
        qPochhammerInf (q ^ 3) (q ^ 3) /
          (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2)) - 2) := by
  refine hasSum_of_eq_rhs ((hasSum_cor_k_three_unit hq norm_neg_omega3 norm_neg_one norm_omega3
      ne_add_inv_n1_nw.symm ne_add_inv_w_nw.symm ne_add_inv_n1_w).congr_fun fun p ↦ by
    dsimp only [corThreeTerm]
    rw [qPochhammer_mul_div_neg_one, neg_one_inv, ← sq, mul_neg_omega3, div_neg_omega3]) ?_
  rw [qD_neg_omega3_neg_one, qD_neg_omega3_omega3, qD_neg_one_omega3, qC_omega3_neg_one,
    qC_omega3_neg_omega3, qC_neg_one_neg_omega3, qPochhammerInf_mul_div_omega3 hq,
    qPochhammerInf_mul_div_neg_omega3 hq, qPochhammerInf_mul_div_neg_one,
    QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]
  field_simp [qPochhammerInf_self_ne_zero hq, qPochhammerInf_neg_ne_zero hq,
    qPochhammerInf_neg_cube_ne_zero hq]; ring
/-- Evaluation of `\eqref{ds2-a2}` (`tsum` form on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem tsum_ds2_a2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * p.1 + p.2) * (qPochhammer (-1) q p.1 ^ 2 *
          (qPochhammer omega3 q (p.1 + p.2) * qPochhammer omega3⁻¹ q (p.1 + p.2))) /
        (qPochhammer (-q * omega3) q p.1 * qPochhammer (-q / omega3) q p.1 *
          qPochhammer (-q) q (p.1 + p.2) ^ 2)) = 2 * (qPochhammerInf (-q) q *
        qPochhammerInf (q ^ 3) (q ^ 3) / (qPochhammerInf q q * qPochhammerInf (-q ^ 3) (q ^ 3))) +
      qPochhammerInf (q ^ 3) (q ^ 3) / (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2)) -
      2 := (hasSum_ds2_a2 hq).tsum_eq
/-- Intermediate `ω`-product form of `\eqref{ds2-a2}` for `‖q‖ < 1`. -/
theorem tsum_ds2_a2_omega3 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * p.1 + p.2) * (qPochhammer (-1) q p.1 ^ 2 *
          (qPochhammer omega3 q (p.1 + p.2) * qPochhammer omega3⁻¹ q (p.1 + p.2))) /
        (qPochhammer (-q * omega3) q p.1 * qPochhammer (-q / omega3) q p.1 *
          qPochhammer (-q) q (p.1 + p.2) ^ 2)) = 2 * (qPochhammerInf (q * omega3) q *
        qPochhammerInf (q / omega3) q / (qPochhammerInf (-q * omega3) q *
          qPochhammerInf (-q / omega3) q)) + qPochhammerInf (q * omega3) q *
        qPochhammerInf (q / omega3) q / qPochhammerInf (-q) q ^ 2 - 2 := by
  rw [tsum_ds2_a2 hq, ← mul_neg_omega3, ← div_neg_omega3, qPochhammerInf_mul_div_omega3 hq,
    qPochhammerInf_mul_div_neg_omega3 hq, QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]
  field_simp [qPochhammerInf_self_ne_zero hq, qPochhammerInf_neg_ne_zero hq,
    qPochhammerInf_neg_cube_ne_zero hq]
/-- Iterated `∑' m, ∑' n` evaluation of `\eqref{ds2-a2}` for `‖q‖ < 1`. -/
theorem tsum_tsum_ds2_a2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (2 * m + n) * (qPochhammer (-1) q m ^ 2 *
          (qPochhammer omega3 q (m + n) * qPochhammer omega3⁻¹ q (m + n))) /
        (qPochhammer (-q * omega3) q m * qPochhammer (-q / omega3) q m *
          qPochhammer (-q) q (m + n) ^ 2)) = 2 * (qPochhammerInf (-q) q *
        qPochhammerInf (q ^ 3) (q ^ 3) / (qPochhammerInf q q * qPochhammerInf (-q ^ 3) (q ^ 3))) +
      qPochhammerInf (q ^ 3) (q ^ 3) / (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2)) -
      2 := by rw [← (hasSum_ds2_a2 hq).summable.tsum_prod]; exact tsum_ds2_a2 hq

/-- Absolute summability of the single series in `\eqref{ds2-b1}` for `‖q‖ < 1`. -/
theorem summable_norm_ds2_b1 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ n * (qPochhammer (-omega3) q n * qPochhammer (-omega3)⁻¹ q n) /
      qPochhammer (-q) q n ^ 2‖ :=
  (summable_norm_cor_k_two_unit (y := -1) (z := -omega3) hq norm_neg_one).congr fun n ↦ by
    dsimp only [corTwoTerm]; rw [qPochhammer_mul_div_neg_one]
/-- Evaluation of `\eqref{ds2-b1}` (`HasSum` form) for `‖q‖ < 1` (including `q = 0`). -/
theorem hasSum_ds2_b1 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ n * (qPochhammer (-omega3) q n * qPochhammer (-omega3)⁻¹ q n) /
        qPochhammer (-q) q n ^ 2)
      (4 / 3 - 1 / 3 * (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3)) := by
  refine hasSum_of_eq_rhs ((hasSum_cor_k_two_unit hq norm_neg_one norm_neg_omega3
      ne_add_inv_n1_nw).congr_fun fun n ↦ by
    dsimp only [corTwoTerm]; rw [qPochhammer_mul_div_neg_one]) ?_
  rw [qC_neg_omega3_neg_one, one_sub_neg_one_mul, qPochhammerInf_neg_omega3_pair hq,
    qPochhammerInf_mul_div_neg_one]
  field_simp [qPochhammerInf_neg_ne_zero hq]
/-- Evaluation of `\eqref{ds2-b1}` (`tsum` form) for `‖q‖ < 1` (including `q = 0`). -/
theorem tsum_ds2_b1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ n * (qPochhammer (-omega3) q n * qPochhammer (-omega3)⁻¹ q n) /
        qPochhammer (-q) q n ^ 2) =
      4 / 3 - 1 / 3 * (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3) :=
  (hasSum_ds2_b1 hq).tsum_eq

/-- Absolute summability of the double series in `\eqref{ds2-b2}` on `ℕ × ℕ` for `‖q‖ < 1`. -/
theorem summable_norm_ds2_b2 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (2 * p.1 + p.2) * (qPochhammer (-1) q p.1 ^ 2 *
        (qPochhammer (-omega3) q (p.1 + p.2) * qPochhammer (-omega3)⁻¹ q (p.1 + p.2))) /
      (qPochhammer (q * omega3) q p.1 * qPochhammer (q / omega3) q p.1 *
        qPochhammer (-q) q (p.1 + p.2) ^ 2)‖ :=
  (summable_norm_cor_k_three_unit (x := omega3) (y := -1) (z := -omega3) hq norm_omega3
    norm_neg_one).congr fun p ↦ by
      dsimp only [corThreeTerm]; rw [qPochhammer_mul_div_neg_one, neg_one_inv, ← sq]
/-- Evaluation of `\eqref{ds2-b2}` (`HasSum` form on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem hasSum_ds2_b2 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (2 * p.1 + p.2) * (qPochhammer (-1) q p.1 ^ 2 *
          (qPochhammer (-omega3) q (p.1 + p.2) * qPochhammer (-omega3)⁻¹ q (p.1 + p.2))) /
        (qPochhammer (q * omega3) q p.1 * qPochhammer (q / omega3) q p.1 *
          qPochhammer (-q) q (p.1 + p.2) ^ 2))
      (-2 * (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q /
          (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q)) +
        qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3 + 2) := by
  refine hasSum_of_eq_rhs ((hasSum_cor_k_three_unit hq norm_omega3 norm_neg_one norm_neg_omega3
      ne_add_inv_n1_w.symm ne_add_inv_w_nw ne_add_inv_n1_nw).congr_fun fun p ↦ by
    dsimp only [corThreeTerm]; rw [qPochhammer_mul_div_neg_one, neg_one_inv, ← sq]) ?_
  rw [qD_omega3_neg_one, qD_omega3_neg_omega3, qD_neg_one_neg_omega3, qC_neg_omega3_neg_one,
    qC_neg_omega3_omega3, qC_neg_one_omega3, qPochhammerInf_mul_div_omega3 hq,
    qPochhammerInf_mul_div_neg_omega3 hq, qPochhammerInf_mul_div_neg_one]
  field_simp [qPochhammerInf_cube_ne_zero hq, qPochhammerInf_neg_ne_zero hq]; ring
/-- Evaluation of `\eqref{ds2-b2}` (`tsum` form on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem tsum_ds2_b2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * p.1 + p.2) * (qPochhammer (-1) q p.1 ^ 2 *
          (qPochhammer (-omega3) q (p.1 + p.2) * qPochhammer (-omega3)⁻¹ q (p.1 + p.2))) /
        (qPochhammer (q * omega3) q p.1 * qPochhammer (q / omega3) q p.1 *
          qPochhammer (-q) q (p.1 + p.2) ^ 2)) = -2 * (qPochhammerInf (-q ^ 3) (q ^ 3) *
        qPochhammerInf q q / (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q)) +
      qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3 + 2 := (hasSum_ds2_b2 hq).tsum_eq
/-- Iterated `∑' m, ∑' n` evaluation of `\eqref{ds2-b2}` for `‖q‖ < 1`. -/
theorem tsum_tsum_ds2_b2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (2 * m + n) * (qPochhammer (-1) q m ^ 2 *
          (qPochhammer (-omega3) q (m + n) * qPochhammer (-omega3)⁻¹ q (m + n))) /
        (qPochhammer (q * omega3) q m * qPochhammer (q / omega3) q m *
          qPochhammer (-q) q (m + n) ^ 2)) = -2 * (qPochhammerInf (-q ^ 3) (q ^ 3) *
        qPochhammerInf q q / (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q)) +
      qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3 + 2 := by
  rw [← (hasSum_ds2_b2 hq).summable.tsum_prod]; exact tsum_ds2_b2 hq

end IntermediateIdentities

/-! ### Private specializations and term conversions for Theorems 4 and 5 -/

section TheoremHelpers

private lemma hasSum_cor2_neg_omega3_omega3 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (corTwoTerm (-omega3) omega3 q) (-1 / 2 + 3 / 2 *
      (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q /
        (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q))) := by
  refine hasSum_of_eq_rhs
    (hasSum_cor_k_two_unit hq norm_neg_omega3 norm_omega3 ne_add_inv_w_nw.symm) ?_
  rw [qC_omega3_neg_omega3, one_sub_neg_omega3_mul, qPochhammerInf_omega3_pair hq,
    qPochhammerInf_mul_div_neg_omega3 hq]
  field_simp [qPochhammerInf_self_ne_zero hq, qPochhammerInf_neg_cube_ne_zero hq]; ring
private lemma ds1_a_term {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 *
        qPochhammer q q (p.1 + 1 + p.2) * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer q q p.1 * qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2) *
        qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2)) =
      (1 / 3) * corThreeTerm 1 omega3 (-omega3) q (p.1 + 1, p.2) := by
  dsimp only [corThreeTerm]
  rw [qPochhammer_omega3_pair_succ hq, add_one_add p.1 p.2, qPochhammer_neg_omega3_pair_succ hq,
    ← add_one_add p.1 p.2, qPochhammer_mul_div_one, qPochhammer_mul_div_omega3 hq]
  field_simp [qPochhammer_self_ne_zero hq, qPochhammer_neg_ne_zero hq, qPochhammer_cube_ne_zero hq]
private lemma ds1_b_term {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 *
        qPochhammer (-q) q (p.1 + 1 + p.2) * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer (-q) q p.1 * qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer q q (p.1 + p.2) *
        qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2)) =
      (1 / 3) * corThreeTerm 1 (-omega3) omega3 q (p.1 + 1, p.2) := by
  dsimp only [corThreeTerm]
  rw [qPochhammer_neg_omega3_pair_succ hq, add_one_add p.1 p.2, qPochhammer_omega3_pair_succ hq,
    ← add_one_add p.1 p.2, qPochhammer_mul_div_one, qPochhammer_mul_div_neg_omega3 hq]
  field_simp [qPochhammer_self_ne_zero hq, qPochhammer_neg_ne_zero hq,
    qPochhammer_neg_cube_ne_zero hq]
private lemma ds1_c_term {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 *
        qPochhammer q q (p.1 + 1 + p.2) * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer q q p.1 * qPochhammer (-q) q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2) *
        qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2)) =
      (1 / 3) * corThreeTerm (-1) omega3 (-omega3) q (p.1 + 1, p.2) := by
  dsimp only [corThreeTerm]
  rw [qPochhammer_omega3_pair_succ hq, add_one_add p.1 p.2, qPochhammer_neg_omega3_pair_succ hq,
    ← add_one_add p.1 p.2, qPochhammer_mul_div_neg_one, qPochhammer_mul_div_omega3 hq]
  field_simp [qPochhammer_self_ne_zero hq, qPochhammer_neg_ne_zero hq, qPochhammer_cube_ne_zero hq]
private lemma ds1_d_term {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 *
        qPochhammer (-q) q (p.1 + 1 + p.2) * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer (-q) q p.1 * qPochhammer (-q) q (p.1 + 1) ^ 2 * qPochhammer q q (p.1 + p.2) *
        qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2)) =
      (1 / 3) * corThreeTerm (-1) (-omega3) omega3 q (p.1 + 1, p.2) := by
  dsimp only [corThreeTerm]
  rw [qPochhammer_neg_omega3_pair_succ hq, add_one_add p.1 p.2, qPochhammer_omega3_pair_succ hq,
    ← add_one_add p.1 p.2, qPochhammer_mul_div_neg_one, qPochhammer_mul_div_neg_omega3 hq]
  field_simp [qPochhammer_self_ne_zero hq, qPochhammer_neg_ne_zero hq,
    qPochhammer_neg_cube_ne_zero hq]
private lemma ds2_a_term {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q) q (p.1 + 1) * qPochhammer (-q) q p.1 ^ 2 *
        qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) / (qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1) *
        qPochhammer q q (p.1 + p.2) * qPochhammer (-q) q (p.1 + 1 + p.2) ^ 2) =
      (1 / 12) * corThreeTerm (-omega3) (-1) omega3 q (p.1 + 1, p.2) := by
  dsimp only [corThreeTerm]
  rw [qPochhammer_neg_one_pair_succ, add_one_add p.1 p.2, qPochhammer_omega3_pair_succ hq,
    ← add_one_add p.1 p.2, qPochhammer_mul_div_neg_omega3 hq, qPochhammer_mul_div_neg_one]
  field_simp [qPochhammer_self_ne_zero hq, qPochhammer_neg_ne_zero hq,
    qPochhammer_neg_cube_ne_zero hq]; ring
private lemma ds2_b_term {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer q q (p.1 + 1) * qPochhammer (-q) q p.1 ^ 2 *
        qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) / (qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1) *
        qPochhammer (-q) q (p.1 + p.2) * qPochhammer (-q) q (p.1 + 1 + p.2) ^ 2) =
      (1 / 4) * corThreeTerm omega3 (-1) (-omega3) q (p.1 + 1, p.2) := by
  dsimp only [corThreeTerm]
  rw [qPochhammer_neg_one_pair_succ, add_one_add p.1 p.2, qPochhammer_neg_omega3_pair_succ hq,
    ← add_one_add p.1 p.2, qPochhammer_mul_div_omega3 hq, qPochhammer_mul_div_neg_one]
  field_simp [qPochhammer_self_ne_zero hq, qPochhammer_neg_ne_zero hq, qPochhammer_cube_ne_zero hq]
private lemma ds2_c_term {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 * qPochhammer (-q) q (p.1 + 1) *
        qPochhammer (-q) q (p.1 + p.2) ^ 2 * qPochhammer q q (p.1 + 1 + p.2)) /
      (qPochhammer q q p.1 * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1) *
        qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2)) =
      (1 / 12) * corThreeTerm (-omega3) omega3 (-1) q (p.1 + 1, p.2) := by
  dsimp only [corThreeTerm]
  rw [qPochhammer_omega3_pair_succ hq, add_one_add p.1 p.2, qPochhammer_neg_one_pair_succ,
    ← add_one_add p.1 p.2, qPochhammer_mul_div_neg_omega3 hq, qPochhammer_mul_div_omega3 hq]
  field_simp [qPochhammer_self_ne_zero hq, qPochhammer_cube_ne_zero hq,
    qPochhammer_neg_cube_ne_zero hq]; ring
private lemma ds2_d_term {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 * qPochhammer q q (p.1 + 1) *
        qPochhammer (-q) q (p.1 + p.2) ^ 2 * qPochhammer (-q) q (p.1 + 1 + p.2)) /
      (qPochhammer (-q) q p.1 * qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1) *
        qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2)) =
      (1 / 4) * corThreeTerm omega3 (-omega3) (-1) q (p.1 + 1, p.2) := by
  dsimp only [corThreeTerm]
  rw [qPochhammer_neg_omega3_pair_succ hq, add_one_add p.1 p.2, qPochhammer_neg_one_pair_succ,
    ← add_one_add p.1 p.2, qPochhammer_mul_div_omega3 hq, qPochhammer_mul_div_neg_omega3 hq]
  field_simp [qPochhammer_neg_ne_zero hq, qPochhammer_cube_ne_zero hq,
    qPochhammer_neg_cube_ne_zero hq]

end TheoremHelpers

/-! ### Theorem 4 -/

section TheoremDS1

/-- Absolute summability of `\label{thm DS-1}`(a) on `ℕ × ℕ` for `‖q‖ < 1`. -/
theorem summable_norm_ds1_a {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 *
        qPochhammer q q (p.1 + 1 + p.2) * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer q q p.1 * qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2) *
        qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2))‖ :=
  summable_norm_shifted_scaled (summable_norm_cor_k_three_unit (x := 1) (y := omega3)
    (z := -omega3) hq norm_one norm_omega3) (ds1_a_term hq)
/-- Double-series identity `\label{thm DS-1}`(a) (`HasSum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem hasSum_ds1_a {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 *
          qPochhammer q q (p.1 + 1 + p.2) * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer q q p.1 * qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2) *
          qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2)))
      (1 / 3 * (qPochhammerInf (-q ^ 3) (q ^ 3) / (qPochhammerInf (-q) q * qPochhammerInf q q ^ 2))
        + 1 / 6 * (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q /
          (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q)) - 1 / 2) :=
  hasSum_shifted_scaled ((hasSum_ds1_a2 hq).congr_fun fun p ↦ by
      dsimp only [corThreeTerm]; rw [qPochhammer_mul_div_one])
    (by simpa only [corThreeTerm_zero_left, corTwoTerm] using hasSum_ds1_a1 hq)
    (ds1_a_term hq) (by ring)
/-- Double-series identity `\label{thm DS-1}`(a) (`tsum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem tsum_ds1_a {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 *
          qPochhammer q q (p.1 + 1 + p.2) * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer q q p.1 * qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2) *
          qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2))) = 1 / 3 * (qPochhammerInf (-q ^ 3) (q ^ 3) /
        (qPochhammerInf (-q) q * qPochhammerInf q q ^ 2)) + 1 / 6 * (qPochhammerInf (-q ^ 3)
        (q ^ 3) * qPochhammerInf q q / (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q)) -
      1 / 2 := (hasSum_ds1_a hq).tsum_eq
/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-1}`(a) for `‖q‖ < 1`. -/
theorem tsum_tsum_ds1_a {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (2 * (m + 1) + n) * (qPochhammer (q ^ 3) (q ^ 3) m *
          qPochhammer q q (m + 1 + n) * qPochhammer (-q ^ 3) (q ^ 3) (m + n)) /
        (qPochhammer q q m * qPochhammer q q (m + 1) ^ 2 * qPochhammer (-q) q (m + n) *
          qPochhammer (q ^ 3) (q ^ 3) (m + 1 + n))) = 1 / 3 * (qPochhammerInf (-q ^ 3) (q ^ 3) /
        (qPochhammerInf (-q) q * qPochhammerInf q q ^ 2)) + 1 / 6 * (qPochhammerInf (-q ^ 3)
        (q ^ 3) * qPochhammerInf q q / (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q)) -
      1 / 2 := by rw [← (hasSum_ds1_a hq).summable.tsum_prod]; exact tsum_ds1_a hq

/-- Absolute summability of `\label{thm DS-1}`(b) on `ℕ × ℕ` for `‖q‖ < 1`. -/
theorem summable_norm_ds1_b {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 *
        qPochhammer (-q) q (p.1 + 1 + p.2) * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer (-q) q p.1 * qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer q q (p.1 + p.2) *
        qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2))‖ :=
  summable_norm_shifted_scaled (summable_norm_cor_k_three_unit (x := 1) (y := -omega3)
    (z := omega3) hq norm_one norm_neg_omega3) (ds1_b_term hq)
/-- Double-series identity `\label{thm DS-1}`(b) (`HasSum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem hasSum_ds1_b {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 *
          qPochhammer (-q) q (p.1 + 1 + p.2) * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer (-q) q p.1 * qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer q q (p.1 + p.2) *
          qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2)))
      (1 / 3 * (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q ^ 3) -
        1 / 2 * (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q /
          (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q)) + 1 / 6) := by
  have h3 : HasSum (corThreeTerm 1 (-omega3) omega3 q)
      (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q ^ 3) := by
    refine hasSum_of_eq_rhs (hasSum_cor_k_three_unit hq norm_one norm_neg_omega3 norm_omega3
      ne_add_inv_one_nw ne_add_inv_one_w ne_add_inv_w_nw.symm) ?_
    simp only [qD_one_left, qD_neg_omega3_omega3, qC_omega3_neg_omega3, qC_neg_omega3_one,
      qC_omega3_one, qPochhammerInf_mul_div_omega3 hq, qPochhammerInf_mul_div_one]
    field_simp [qPochhammerInf_self_ne_zero hq]; ring
  exact hasSum_shifted_scaled h3
    (by simpa only [corThreeTerm_zero_left] using hasSum_cor2_neg_omega3_omega3 hq)
    (ds1_b_term hq) (by ring)
/-- Double-series identity `\label{thm DS-1}`(b) (`tsum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem tsum_ds1_b {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 *
          qPochhammer (-q) q (p.1 + 1 + p.2) * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer (-q) q p.1 * qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer q q (p.1 + p.2) *
          qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2))) = 1 / 3 * (qPochhammerInf (q ^ 3) (q ^ 3) /
        qPochhammerInf q q ^ 3) - 1 / 2 * (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q /
        (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q)) + 1 / 6 := (hasSum_ds1_b hq).tsum_eq
/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-1}`(b) for `‖q‖ < 1`. -/
theorem tsum_tsum_ds1_b {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (2 * (m + 1) + n) * (qPochhammer (-q ^ 3) (q ^ 3) m *
          qPochhammer (-q) q (m + 1 + n) * qPochhammer (q ^ 3) (q ^ 3) (m + n)) /
        (qPochhammer (-q) q m * qPochhammer q q (m + 1) ^ 2 * qPochhammer q q (m + n) *
          qPochhammer (-q ^ 3) (q ^ 3) (m + 1 + n))) = 1 / 3 * (qPochhammerInf (q ^ 3) (q ^ 3) /
        qPochhammerInf q q ^ 3) - 1 / 2 * (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q /
        (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q)) + 1 / 6 := by
  rw [← (hasSum_ds1_b hq).summable.tsum_prod]; exact tsum_ds1_b hq

/-- Absolute summability of `\label{thm DS-1}`(c) on `ℕ × ℕ` for `‖q‖ < 1`. -/
theorem summable_norm_ds1_c {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 *
        qPochhammer q q (p.1 + 1 + p.2) * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer q q p.1 * qPochhammer (-q) q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2) *
        qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2))‖ :=
  summable_norm_shifted_scaled (summable_norm_cor_k_three_unit (x := -1) (y := omega3)
    (z := -omega3) hq norm_neg_one norm_omega3) (ds1_c_term hq)
/-- Double-series identity `\label{thm DS-1}`(c) (`HasSum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem hasSum_ds1_c {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 *
          qPochhammer q q (p.1 + 1 + p.2) * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer q q p.1 * qPochhammer (-q) q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2) *
          qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2)))
      (1 / 3 * (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3) -
        1 / 2 * (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q /
          (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q)) + 1 / 6) := by
  have h3 : HasSum (corThreeTerm (-1) omega3 (-omega3) q)
      (2 - 2 * (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q /
          (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q)) +
        qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3) := by
    refine hasSum_of_eq_rhs (hasSum_cor_k_three_unit hq norm_neg_one norm_omega3 norm_neg_omega3
      ne_add_inv_n1_w ne_add_inv_n1_nw ne_add_inv_w_nw) ?_
    rw [qD_neg_one_omega3, qD_neg_one_neg_omega3, qD_omega3_neg_omega3, qC_neg_omega3_omega3,
      qC_neg_omega3_neg_one, qC_omega3_neg_one, qPochhammerInf_mul_div_omega3 hq,
      qPochhammerInf_mul_div_neg_omega3 hq, qPochhammerInf_mul_div_neg_one]
    field_simp [qPochhammerInf_cube_ne_zero hq, qPochhammerInf_neg_ne_zero hq]; ring
  exact hasSum_shifted_scaled h3
    (by simpa only [corThreeTerm_zero_left, corTwoTerm] using hasSum_ds1_a1 hq)
    (ds1_c_term hq) (by ring)
/-- Double-series identity `\label{thm DS-1}`(c) (`tsum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem tsum_ds1_c {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 *
          qPochhammer q q (p.1 + 1 + p.2) * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer q q p.1 * qPochhammer (-q) q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2) *
          qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2))) = 1 / 3 * (qPochhammerInf (-q ^ 3) (q ^ 3) /
        qPochhammerInf (-q) q ^ 3) - 1 / 2 * (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q /
        (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q)) + 1 / 6 :=
  (hasSum_ds1_c hq).tsum_eq
/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-1}`(c) for `‖q‖ < 1`. -/
theorem tsum_tsum_ds1_c {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (2 * (m + 1) + n) * (qPochhammer (q ^ 3) (q ^ 3) m *
          qPochhammer q q (m + 1 + n) * qPochhammer (-q ^ 3) (q ^ 3) (m + n)) /
        (qPochhammer q q m * qPochhammer (-q) q (m + 1) ^ 2 * qPochhammer (-q) q (m + n) *
          qPochhammer (q ^ 3) (q ^ 3) (m + 1 + n))) = 1 / 3 * (qPochhammerInf (-q ^ 3) (q ^ 3) /
        qPochhammerInf (-q) q ^ 3) - 1 / 2 * (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q /
        (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q)) + 1 / 6 := by
  rw [← (hasSum_ds1_c hq).summable.tsum_prod]; exact tsum_ds1_c hq

/-- Absolute summability of `\label{thm DS-1}`(d) on `ℕ × ℕ` for `‖q‖ < 1`. -/
theorem summable_norm_ds1_d {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 *
        qPochhammer (-q) q (p.1 + 1 + p.2) * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer (-q) q p.1 * qPochhammer (-q) q (p.1 + 1) ^ 2 * qPochhammer q q (p.1 + p.2) *
        qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2))‖ :=
  summable_norm_shifted_scaled (summable_norm_cor_k_three_unit (x := -1) (y := -omega3)
    (z := omega3) hq norm_neg_one norm_neg_omega3) (ds1_d_term hq)
/-- Double-series identity `\label{thm DS-1}`(d) (`HasSum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem hasSum_ds1_d {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 *
          qPochhammer (-q) q (p.1 + 1 + p.2) * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer (-q) q p.1 * qPochhammer (-q) q (p.1 + 1) ^ 2 * qPochhammer q q (p.1 + p.2) *
          qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2)))
      (1 / 3 * (qPochhammerInf (q ^ 3) (q ^ 3) /
          (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2))) +
        1 / 6 * (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q /
          (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q)) - 1 / 2) := by
  have h3 : HasSum (corThreeTerm (-1) (-omega3) omega3 q)
      (-2 + 2 * (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q /
          (qPochhammerInf (-q ^ 3) (q ^ 3) * qPochhammerInf q q)) +
        qPochhammerInf (q ^ 3) (q ^ 3) /
          (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2))) := by
    refine hasSum_of_eq_rhs (hasSum_cor_k_three_unit hq norm_neg_one norm_neg_omega3 norm_omega3
      ne_add_inv_n1_nw ne_add_inv_n1_w ne_add_inv_w_nw.symm) ?_
    rw [qD_neg_one_neg_omega3, qD_neg_one_omega3, qD_neg_omega3_omega3, qC_omega3_neg_omega3,
      qC_omega3_neg_one, qC_neg_omega3_neg_one, qPochhammerInf_mul_div_omega3 hq,
      qPochhammerInf_mul_div_neg_omega3 hq, qPochhammerInf_mul_div_neg_one,
      QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]
    field_simp [qPochhammerInf_self_ne_zero hq, qPochhammerInf_neg_cube_ne_zero hq]; ring
  exact hasSum_shifted_scaled h3
    (by simpa only [corThreeTerm_zero_left] using hasSum_cor2_neg_omega3_omega3 hq)
    (ds1_d_term hq) (by ring)
/-- Double-series identity `\label{thm DS-1}`(d) (`tsum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem tsum_ds1_d {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 *
          qPochhammer (-q) q (p.1 + 1 + p.2) * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer (-q) q p.1 * qPochhammer (-q) q (p.1 + 1) ^ 2 * qPochhammer q q (p.1 + p.2) *
          qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2))) = 1 / 3 * (qPochhammerInf (q ^ 3) (q ^ 3) /
        (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2))) + 1 / 6 * (qPochhammerInf
        (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q / (qPochhammerInf (-q ^ 3) (q ^ 3) *
        qPochhammerInf q q)) - 1 / 2 := (hasSum_ds1_d hq).tsum_eq
/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-1}`(d) for `‖q‖ < 1`. -/
theorem tsum_tsum_ds1_d {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (2 * (m + 1) + n) * (qPochhammer (-q ^ 3) (q ^ 3) m *
          qPochhammer (-q) q (m + 1 + n) * qPochhammer (q ^ 3) (q ^ 3) (m + n)) /
        (qPochhammer (-q) q m * qPochhammer (-q) q (m + 1) ^ 2 * qPochhammer q q (m + n) *
          qPochhammer (-q ^ 3) (q ^ 3) (m + 1 + n))) = 1 / 3 * (qPochhammerInf (q ^ 3) (q ^ 3) /
        (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2))) + 1 / 6 * (qPochhammerInf
        (q ^ 3) (q ^ 3) * qPochhammerInf (-q) q / (qPochhammerInf (-q ^ 3) (q ^ 3) *
        qPochhammerInf q q)) - 1 / 2 := by
  rw [← (hasSum_ds1_d hq).summable.tsum_prod]; exact tsum_ds1_d hq

end TheoremDS1

/-! ### Theorem 5 -/

section TheoremDS2

/-- Absolute summability of `\label{thm DS-2}`(a) on `ℕ × ℕ` for `‖q‖ < 1`. -/
theorem summable_norm_ds2_a {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q) q (p.1 + 1) *
        qPochhammer (-q) q p.1 ^ 2 * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer q q (p.1 + p.2) *
        qPochhammer (-q) q (p.1 + 1 + p.2) ^ 2)‖ :=
  summable_norm_shifted_scaled (summable_norm_cor_k_three_unit (x := -omega3) (y := -1)
    (z := omega3) hq norm_neg_omega3 norm_neg_one) (ds2_a_term hq)
/-- Double-series identity `\label{thm DS-2}`(a) (`HasSum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem hasSum_ds2_a {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q) q (p.1 + 1) *
          qPochhammer (-q) q p.1 ^ 2 * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer q q (p.1 + p.2) *
          qPochhammer (-q) q (p.1 + 1 + p.2) ^ 2))
      (1 / 6 * (qPochhammerInf (-q) q * qPochhammerInf (q ^ 3) (q ^ 3) /
          (qPochhammerInf q q * qPochhammerInf (-q ^ 3) (q ^ 3))) +
        1 / 3 * (qPochhammerInf (q ^ 3) (q ^ 3) /
          (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2))) - 1 / 2) :=
  hasSum_shifted_scaled ((hasSum_ds2_a2 hq).congr_fun fun p ↦ by
      dsimp only [corThreeTerm]
      rw [qPochhammer_mul_div_neg_one, neg_one_inv, ← sq, mul_neg_omega3, div_neg_omega3])
    (by simpa only [corThreeTerm_zero_left, corTwoTerm] using
          (hasSum_ds2_a1 hq).congr_fun fun n ↦ by rw [qPochhammer_mul_div_neg_one])
    (ds2_a_term hq) (by ring)
/-- Double-series identity `\label{thm DS-2}`(a) (`tsum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem tsum_ds2_a {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q) q (p.1 + 1) *
          qPochhammer (-q) q p.1 ^ 2 * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer q q (p.1 + p.2) *
          qPochhammer (-q) q (p.1 + 1 + p.2) ^ 2)) = 1 / 6 * (qPochhammerInf (-q) q *
        qPochhammerInf (q ^ 3) (q ^ 3) / (qPochhammerInf q q * qPochhammerInf (-q ^ 3) (q ^ 3))) +
      1 / 3 * (qPochhammerInf (q ^ 3) (q ^ 3) / (qPochhammerInf (-q) q *
        qPochhammerInf (q ^ 2) (q ^ 2))) - 1 / 2 := (hasSum_ds2_a hq).tsum_eq
/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-2}`(a) for `‖q‖ < 1`. -/
theorem tsum_tsum_ds2_a {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (2 * (m + 1) + n) * (qPochhammer (-q) q (m + 1) *
          qPochhammer (-q) q m ^ 2 * qPochhammer (q ^ 3) (q ^ 3) (m + n)) /
        (qPochhammer (-q ^ 3) (q ^ 3) (m + 1) * qPochhammer q q (m + n) *
          qPochhammer (-q) q (m + 1 + n) ^ 2)) = 1 / 6 * (qPochhammerInf (-q) q *
        qPochhammerInf (q ^ 3) (q ^ 3) / (qPochhammerInf q q * qPochhammerInf (-q ^ 3) (q ^ 3))) +
      1 / 3 * (qPochhammerInf (q ^ 3) (q ^ 3) / (qPochhammerInf (-q) q *
        qPochhammerInf (q ^ 2) (q ^ 2))) - 1 / 2 := by
  rw [← (hasSum_ds2_a hq).summable.tsum_prod]; exact tsum_ds2_a hq

/-- Absolute summability of `\label{thm DS-2}`(b) on `ℕ × ℕ` for `‖q‖ < 1`. -/
theorem summable_norm_ds2_b {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer q q (p.1 + 1) *
        qPochhammer (-q) q p.1 ^ 2 * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer (-q) q (p.1 + p.2) *
        qPochhammer (-q) q (p.1 + 1 + p.2) ^ 2)‖ :=
  summable_norm_shifted_scaled (summable_norm_cor_k_three_unit (x := omega3) (y := -1)
    (z := -omega3) hq norm_omega3 norm_neg_one) (ds2_b_term hq)
/-- Double-series identity `\label{thm DS-2}`(b) (`HasSum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem hasSum_ds2_b {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer q q (p.1 + 1) *
          qPochhammer (-q) q p.1 ^ 2 * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer (-q) q (p.1 + p.2) *
          qPochhammer (-q) q (p.1 + 1 + p.2) ^ 2))
      (-1 / 2 * (qPochhammerInf q q * qPochhammerInf (-q ^ 3) (q ^ 3) /
          (qPochhammerInf (-q) q * qPochhammerInf (q ^ 3) (q ^ 3))) +
        1 / 3 * (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3) + 1 / 6) :=
  hasSum_shifted_scaled ((hasSum_ds2_b2 hq).congr_fun fun p ↦ by
      dsimp only [corThreeTerm]; rw [qPochhammer_mul_div_neg_one, neg_one_inv, ← sq])
    (by simpa only [corThreeTerm_zero_left, corTwoTerm] using (hasSum_ds2_b1 hq).congr_fun fun n ↦
      by rw [qPochhammer_mul_div_neg_one])
    (ds2_b_term hq) (by ring)
/-- Double-series identity `\label{thm DS-2}`(b) (`tsum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem tsum_ds2_b {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer q q (p.1 + 1) *
          qPochhammer (-q) q p.1 ^ 2 * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
        (qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer (-q) q (p.1 + p.2) *
          qPochhammer (-q) q (p.1 + 1 + p.2) ^ 2)) = -1 / 2 * (qPochhammerInf q q *
        qPochhammerInf (-q ^ 3) (q ^ 3) / (qPochhammerInf (-q) q * qPochhammerInf (q ^ 3) (q ^ 3)))
      + 1 / 3 * (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3) + 1 / 6 :=
    (hasSum_ds2_b hq).tsum_eq
/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-2}`(b) for `‖q‖ < 1`. -/
theorem tsum_tsum_ds2_b {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (2 * (m + 1) + n) * (qPochhammer q q (m + 1) *
          qPochhammer (-q) q m ^ 2 * qPochhammer (-q ^ 3) (q ^ 3) (m + n)) /
        (qPochhammer (q ^ 3) (q ^ 3) (m + 1) * qPochhammer (-q) q (m + n) *
          qPochhammer (-q) q (m + 1 + n) ^ 2)) = -1 / 2 * (qPochhammerInf q q *
        qPochhammerInf (-q ^ 3) (q ^ 3) / (qPochhammerInf (-q) q * qPochhammerInf (q ^ 3) (q ^ 3)))
      + 1 / 3 * (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3) + 1 / 6 := by
  rw [← (hasSum_ds2_b hq).summable.tsum_prod]; exact tsum_ds2_b hq

/-- Absolute summability of `\label{thm DS-2}`(c) on `ℕ × ℕ` for `‖q‖ < 1`. -/
theorem summable_norm_ds2_c {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 *
        qPochhammer (-q) q (p.1 + 1) * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
        qPochhammer q q (p.1 + 1 + p.2)) / (qPochhammer q q p.1 *
        qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2))‖ :=
  summable_norm_shifted_scaled (summable_norm_cor_k_three_unit (x := -omega3) (y := omega3)
    (z := -1) hq norm_neg_omega3 norm_omega3) (ds2_c_term hq)
/-- Double-series identity `\label{thm DS-2}`(c) (`HasSum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem hasSum_ds2_c {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 *
          qPochhammer (-q) q (p.1 + 1) * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
          qPochhammer q q (p.1 + 1 + p.2)) / (qPochhammer q q p.1 *
          qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2)))
      (1 / 6 * (qPochhammerInf (-q) q ^ 3 / qPochhammerInf (-q ^ 3) (q ^ 3)) -
        1 / 2 * (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) /
          qPochhammerInf (q ^ 3) (q ^ 3)) + 1 / 3) := by
  have h3 : HasSum (corThreeTerm (-omega3) omega3 (-1) q)
      (1 - 2 * (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) /
          qPochhammerInf (q ^ 3) (q ^ 3)) +
        2 * (qPochhammerInf (-q) q ^ 3 / qPochhammerInf (-q ^ 3) (q ^ 3))) := by
    refine hasSum_of_eq_rhs (hasSum_cor_k_three_unit hq norm_neg_omega3 norm_omega3 norm_neg_one
      ne_add_inv_w_nw.symm ne_add_inv_n1_nw.symm ne_add_inv_n1_w.symm) ?_
    rw [qD_neg_omega3_omega3, qD_neg_omega3_neg_one, qD_omega3_neg_one, qC_neg_one_omega3,
      qC_neg_one_neg_omega3, qC_omega3_neg_omega3, qPochhammerInf_mul_div_neg_one,
      qPochhammerInf_mul_div_omega3 hq, qPochhammerInf_mul_div_neg_omega3 hq,
      QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]
    field_simp [qPochhammerInf_cube_ne_zero hq, qPochhammerInf_neg_cube_ne_zero hq]; ring
  have h2 : HasSum (fun n ↦ corThreeTerm (-omega3) omega3 (-1) q (0, n))
      (-3 + 4 * (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) /
        qPochhammerInf (q ^ 3) (q ^ 3))) := by
    refine hasSum_of_eq_rhs ((hasSum_cor_k_two_unit hq norm_omega3 norm_neg_one
      ne_add_inv_n1_w.symm).congr_fun fun n ↦ corThreeTerm_zero_left _ _ _ _ n) ?_
    rw [qC_neg_one_omega3, one_sub_omega3_mul_one_sub_inv, qPochhammerInf_neg_one_pair hq,
      qPochhammerInf_mul_div_omega3 hq, QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]
    field_simp [qPochhammerInf_cube_ne_zero hq]; ring
  exact hasSum_shifted_scaled h3 h2 (ds2_c_term hq) (by ring)
/-- Double-series identity `\label{thm DS-2}`(c) (`tsum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem tsum_ds2_c {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (q ^ 3) (q ^ 3) p.1 *
          qPochhammer (-q) q (p.1 + 1) * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
          qPochhammer q q (p.1 + 1 + p.2)) / (qPochhammer q q p.1 *
          qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1 + p.2))) =
      1 / 6 * (qPochhammerInf (-q) q ^ 3 / qPochhammerInf (-q ^ 3) (q ^ 3)) - 1 / 2 *
        (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf (q ^ 3) (q ^ 3)) +
      1 / 3 := (hasSum_ds2_c hq).tsum_eq
/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-2}`(c) for `‖q‖ < 1`. -/
theorem tsum_tsum_ds2_c {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (2 * (m + 1) + n) * (qPochhammer (q ^ 3) (q ^ 3) m *
          qPochhammer (-q) q (m + 1) * qPochhammer (-q) q (m + n) ^ 2 *
          qPochhammer q q (m + 1 + n)) / (qPochhammer q q m *
          qPochhammer (-q ^ 3) (q ^ 3) (m + 1) * qPochhammer (q ^ 3) (q ^ 3) (m + 1 + n))) =
      1 / 6 * (qPochhammerInf (-q) q ^ 3 / qPochhammerInf (-q ^ 3) (q ^ 3)) - 1 / 2 *
        (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf (q ^ 3) (q ^ 3)) +
      1 / 3 := by rw [← (hasSum_ds2_c hq).summable.tsum_prod]; exact tsum_ds2_c hq
/-- Absolute summability of `\label{thm DS-2}`(d) on `ℕ × ℕ` for `‖q‖ < 1`. -/
theorem summable_norm_ds2_d {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 *
        qPochhammer q q (p.1 + 1) * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
        qPochhammer (-q) q (p.1 + 1 + p.2)) / (qPochhammer (-q) q p.1 *
        qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2))‖ :=
  summable_norm_shifted_scaled (summable_norm_cor_k_three_unit (x := omega3) (y := -omega3)
    (z := -1) hq norm_omega3 norm_neg_omega3) (ds2_d_term hq)
/-- Double-series identity `\label{thm DS-2}`(d) (`HasSum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem hasSum_ds2_d {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 *
          qPochhammer q q (p.1 + 1) * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
          qPochhammer (-q) q (p.1 + 1 + p.2)) / (qPochhammer (-q) q p.1 *
          qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2)))
      (-1 / 2 * (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) /
          qPochhammerInf (q ^ 3) (q ^ 3)) +
        1 / 6 * (qPochhammerInf (-q) q ^ 3 / qPochhammerInf (-q ^ 3) (q ^ 3)) + 1 / 3) := by
  have h3 : HasSum (corThreeTerm omega3 (-omega3) (-1) q)
      (1 + 2 * (qPochhammerInf (-q) q ^ 3 / qPochhammerInf (-q ^ 3) (q ^ 3)) - 2 *
        (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) /
          qPochhammerInf (q ^ 3) (q ^ 3))) := by
    refine hasSum_of_eq_rhs (hasSum_cor_k_three_unit hq norm_omega3 norm_neg_omega3 norm_neg_one
      ne_add_inv_w_nw ne_add_inv_n1_w.symm ne_add_inv_n1_nw.symm) ?_
    rw [qD_omega3_neg_omega3, qD_omega3_neg_one, qD_neg_omega3_neg_one, qC_neg_one_neg_omega3,
      qC_neg_one_omega3, qC_neg_omega3_omega3, qPochhammerInf_mul_div_neg_one,
      qPochhammerInf_mul_div_omega3 hq, qPochhammerInf_mul_div_neg_omega3 hq,
      QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]
    field_simp [qPochhammerInf_cube_ne_zero hq, qPochhammerInf_neg_cube_ne_zero hq]; ring
  have h2 : HasSum (fun n ↦ corThreeTerm omega3 (-omega3) (-1) q (0, n))
      (-1 / 3 + 4 / 3 * (qPochhammerInf (-q) q ^ 3 / qPochhammerInf (-q ^ 3) (q ^ 3))) := by
    refine hasSum_of_eq_rhs ((hasSum_cor_k_two_unit hq norm_neg_omega3 norm_neg_one
      ne_add_inv_n1_nw.symm).congr_fun fun n ↦ corThreeTerm_zero_left _ _ _ _ n) ?_
    rw [qC_neg_one_neg_omega3, one_sub_neg_omega3_mul, qPochhammerInf_neg_one_pair hq,
      qPochhammerInf_mul_div_neg_omega3 hq]
    field_simp [qPochhammerInf_neg_cube_ne_zero hq]; ring
  exact hasSum_shifted_scaled h3 h2 (ds2_d_term hq) (by ring)
/-- Double-series identity `\label{thm DS-2}`(d) (`tsum` on `ℕ × ℕ`) for `‖q‖ < 1`. -/
theorem tsum_ds2_d {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, q ^ (2 * (p.1 + 1) + p.2) * (qPochhammer (-q ^ 3) (q ^ 3) p.1 *
          qPochhammer q q (p.1 + 1) * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
          qPochhammer (-q) q (p.1 + 1 + p.2)) / (qPochhammer (-q) q p.1 *
          qPochhammer (q ^ 3) (q ^ 3) (p.1 + 1) * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + 1 + p.2))) =
      -1 / 2 * (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) /
        qPochhammerInf (q ^ 3) (q ^ 3)) + 1 / 6 * (qPochhammerInf (-q) q ^ 3 /
        qPochhammerInf (-q ^ 3) (q ^ 3)) + 1 / 3 := (hasSum_ds2_d hq).tsum_eq
/-- Iterated `∑' m, ∑' n` form of `\label{thm DS-2}`(d) for `‖q‖ < 1`. -/
theorem tsum_tsum_ds2_d {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, q ^ (2 * (m + 1) + n) * (qPochhammer (-q ^ 3) (q ^ 3) m *
          qPochhammer q q (m + 1) * qPochhammer (-q) q (m + n) ^ 2 *
          qPochhammer (-q) q (m + 1 + n)) / (qPochhammer (-q) q m *
          qPochhammer (q ^ 3) (q ^ 3) (m + 1) * qPochhammer (-q ^ 3) (q ^ 3) (m + 1 + n))) =
      -1 / 2 * (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) /
        qPochhammerInf (q ^ 3) (q ^ 3)) + 1 / 6 * (qPochhammerInf (-q) q ^ 3 /
        qPochhammerInf (-q ^ 3) (q ^ 3)) + 1 / 3 :=
  by rw [← (hasSum_ds2_d hq).summable.tsum_prod]; exact tsum_ds2_d hq

end TheoremDS2

end Papers.arxiv_2502_01875
