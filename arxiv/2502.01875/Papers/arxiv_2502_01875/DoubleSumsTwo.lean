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

/-!
# Double $q$-Series Sums via Cubic Splitting

Formalization of the third family of double-sum $q$-series identities (`\label{thm DS-3}`,
parts `(a)`--`(d)`) from George E. Andrews and Mohamed El Bachraoui, *On a formula of the
$q$-series ${}_{2k+4}\phi_{2k+3}$ and its applications*
(`main.tex`, arXiv:2502.01875v1).

For all `q : ℂ` with `‖q‖ < 1` (including `q = 0`), each identity is derived by splitting off
the `m = 0` slice of `Papers.arxiv_2502_01875.hasSum_cor_k_three` via
`Papers.arxiv_2502_01875.hasSum_cor_k_two` at `(x, y, z) = (1, -1, omega3)`,
`(1, omega3, -1)`, `(1, -1, -omega3)`, and `(1, -omega3, -1)` and applying the cubic
`qPochhammer` / `qPochhammerInf` splitting identities.

## Main declarations

* Part `(a)`: `Papers.arxiv_2502_01875.summable_norm_ds3_a`,
  `Papers.arxiv_2502_01875.hasSum_ds3_a`, `Papers.arxiv_2502_01875.tsum_ds3_a`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds3_a`.
* Part `(b)`: `Papers.arxiv_2502_01875.summable_norm_ds3_b`,
  `Papers.arxiv_2502_01875.hasSum_ds3_b`, `Papers.arxiv_2502_01875.tsum_ds3_b`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds3_b`.
* Part `(c)`: `Papers.arxiv_2502_01875.summable_norm_ds3_c`,
  `Papers.arxiv_2502_01875.hasSum_ds3_c`, `Papers.arxiv_2502_01875.tsum_ds3_c`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds3_c`.
* Part `(d)`: `Papers.arxiv_2502_01875.summable_norm_ds3_d`,
  `Papers.arxiv_2502_01875.hasSum_ds3_d`, `Papers.arxiv_2502_01875.tsum_ds3_d`,
  `Papers.arxiv_2502_01875.tsum_tsum_ds3_d`.

## Source correspondence

* `main.tex`:
  - Section 2, `\label{thm DS-3}`(a) (lines 388--392):
    `Papers.arxiv_2502_01875.summable_norm_ds3_a`, `Papers.arxiv_2502_01875.hasSum_ds3_a`,
    `Papers.arxiv_2502_01875.tsum_ds3_a`, `Papers.arxiv_2502_01875.tsum_tsum_ds3_a`.
  - Section 2, `\label{thm DS-3}`(b) (lines 393--397):
    `Papers.arxiv_2502_01875.summable_norm_ds3_b`, `Papers.arxiv_2502_01875.hasSum_ds3_b`,
    `Papers.arxiv_2502_01875.tsum_ds3_b`, `Papers.arxiv_2502_01875.tsum_tsum_ds3_b`.
  - Section 2, `\label{thm DS-3}`(c) (lines 398--402):
    `Papers.arxiv_2502_01875.summable_norm_ds3_c`, `Papers.arxiv_2502_01875.hasSum_ds3_c`,
    `Papers.arxiv_2502_01875.tsum_ds3_c`, `Papers.arxiv_2502_01875.tsum_tsum_ds3_c`.
  - Section 2, `\label{thm DS-3}`(d) (lines 403--407):
    `Papers.arxiv_2502_01875.summable_norm_ds3_d`, `Papers.arxiv_2502_01875.hasSum_ds3_d`,
    `Papers.arxiv_2502_01875.tsum_ds3_d`, `Papers.arxiv_2502_01875.tsum_tsum_ds3_d`.
  - Section 6, proof outline (lines 689--692): specialization of `\label{cor k-2,3}`(a)--(b)
    at `(1, -1, \omega)`, `(1, \omega, -1)`, `(1, -1, -\omega)`, and `(1, -\omega, -1)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf)

/-! ### Private nonvanishing, `qC`/`qD`, `qPochhammer` splitting, and `m = 0` tail helpers -/

section Helpers

private lemma norm_q_cube_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 3‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private lemma qPochInf_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf q q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq

private lemma qPochInf_neg_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf (-q) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa only [norm_neg] using hq)

private lemma qPochInf_q_cube_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_q_cube_lt_one hq) (norm_q_cube_lt_one hq)

private lemma qPochInf_neg_q_cube_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q ^ 3) (q ^ 3) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_q_cube_lt_one hq)
    (by simpa only [norm_neg] using norm_q_cube_lt_one hq)

private lemma qPoch_ne_zero_of_inf {a r : ℂ} (hr : ‖r‖ < 1) (ha : qPochhammerInf a r ≠ 0)
    (k : ℕ) : qPochhammer a r k ≠ 0 :=
  left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hr a k ▸ ha)

private lemma qPoch_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : qPochhammer q q k ≠ 0 :=
  qPoch_ne_zero_of_inf hq (qPochInf_q_ne_zero hq) k

private lemma qPoch_neg_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : qPochhammer (-q) q k ≠ 0 :=
  qPoch_ne_zero_of_inf hq (qPochInf_neg_q_ne_zero hq) k

private lemma qPoch_q_cube_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q ^ 3) (q ^ 3) k ≠ 0 :=
  qPoch_ne_zero_of_inf (norm_q_cube_lt_one hq) (qPochInf_q_cube_ne_zero hq) k

private lemma qPoch_neg_q_cube_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (-q ^ 3) (q ^ 3) k ≠ 0 :=
  qPoch_ne_zero_of_inf (norm_q_cube_lt_one hq) (qPochInf_neg_q_cube_ne_zero hq) k

private lemma qPochInf_mul_div_ne_zero {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ = 1) :
    qPochhammerInf (q * u) q ≠ 0 ∧ qPochhammerInf (q / u) q ≠ 0 :=
  ⟨TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa only [norm_mul, hu, mul_one]),
   TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa only [norm_div, hu, div_one])⟩

private lemma qC_omega3_neg_one : qC omega3 (-1) = 1 := by
  rw [qC_def, omega3_add_inv]; norm_num

private lemma qC_neg_one_omega3 : qC (-1) omega3 = -1 := by
  rw [qC_swap, qC_omega3_neg_one]

private lemma qC_neg_omega3_neg_one : qC (-omega3) (-1) = 1 / 3 := by
  rw [qC_def, neg_omega3_add_inv]; norm_num

private lemma qC_neg_one_neg_omega3 : qC (-1) (-omega3) = -(1 / 3) := by
  rw [qC_swap, qC_neg_omega3_neg_one]

private lemma one_sub_pair_eq_two_sub {y : ℂ} (hy : y ≠ 0) :
    (1 - y) * (1 - y⁻¹) = 2 - (y + y⁻¹) := by
  have hyinv : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  linear_combination hyinv

private lemma qD_qC_one_cancel {y z : ℂ} (hy : y ≠ 0) (hz : z ≠ 0)
    (h1y : (1 : ℂ) + 1⁻¹ ≠ y + y⁻¹) (h1z : (1 : ℂ) + 1⁻¹ ≠ z + z⁻¹)
    (hyz : y + y⁻¹ ≠ z + z⁻¹) :
    qD y z * qC z y * (qC y 1 - qC z 1) = 1 := by
  let A : ℂ := 2 - (y + y⁻¹)
  let B : ℂ := 2 - (z + z⁻¹)
  have hA : A ≠ 0 := fun h ↦ h1y (by dsimp only [A] at h; norm_num; linear_combination h)
  have hB : B ≠ 0 := fun h ↦ h1z (by dsimp only [B] at h; norm_num; linear_combination h)
  have hAB : A - B ≠ 0 := fun h ↦ hyz (by dsimp only [A, B] at h; linear_combination -h)
  rw [qD_def, qC_def, qC_def, qC_def, mul_assoc ((1 - z) * (1 - z⁻¹)) (1 - y) (1 - y⁻¹),
    show (1 - y) * (1 - y⁻¹) = A from one_sub_pair_eq_two_sub hy,
    show (1 - z) * (1 - z⁻¹) = B from one_sub_pair_eq_two_sub hz,
    show z + z⁻¹ - y - y⁻¹ = A - B by dsimp only [A, B]; ring,
    show y + y⁻¹ - 1 - 1⁻¹ = -A by dsimp only [A]; norm_num; ring,
    show z + z⁻¹ - 1 - 1⁻¹ = -B by dsimp only [B]; norm_num; ring]
  change B * A * (A - B)⁻¹ * ((-A)⁻¹ - (-B)⁻¹) = 1
  field_simp [hA, hB, hAB]; ring

private lemma qPochhammer_pair_succ_left (u q : ℂ) (k : ℕ) :
    qPochhammer u q (k + 1) * qPochhammer u⁻¹ q (k + 1) =
      (1 - u) * (1 - u⁻¹) * (qPochhammer (q * u) q k * qPochhammer (q / u) q k) := by
  rw [TauCeti.qPochhammer_succ_left u q k, TauCeti.qPochhammer_succ_left u⁻¹ q k,
    mul_comm u q, mul_comm u⁻¹ q, ← div_eq_mul_inv q u]
  ring

private lemma qPochhammerInf_pair_eq_mul_shift (u : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf u q * qPochhammerInf u⁻¹ q =
      (1 - u) * (1 - u⁻¹) * (qPochhammerInf (q * u) q * qPochhammerInf (q / u) q) := by
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq u, TauCeti.qPochhammerInf_eq_mul_shift hq u⁻¹,
    mul_comm u q, mul_comm u⁻¹ q, ← div_eq_mul_inv q u]
  ring

private lemma qPochhammer_pair_q_neg_one (q : ℂ) (k : ℕ) :
    qPochhammer (q * (-1)) q k * qPochhammer (q / (-1)) q k = qPochhammer (-q) q k ^ 2 := by
  rw [mul_neg_one, div_neg, div_one, sq]

private lemma qPochhammerInf_pair_q_neg_one (q : ℂ) :
    qPochhammerInf (q * (-1)) q * qPochhammerInf (q / (-1)) q = qPochhammerInf (-q) q ^ 2 := by
  rw [mul_neg_one, div_neg, div_one, sq]

private lemma qPochhammer_pair_neg_one (q : ℂ) (k : ℕ) :
    qPochhammer (-1) q (k + 1) * qPochhammer (-1 : ℂ)⁻¹ q (k + 1) =
      4 * qPochhammer (-q) q k ^ 2 := by
  rw [qPochhammer_pair_succ_left, qPochhammer_pair_q_neg_one]
  norm_num

private lemma qPochhammerInf_pair_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-1) q * qPochhammerInf (-1 : ℂ)⁻¹ q = 4 * qPochhammerInf (-q) q ^ 2 := by
  rw [qPochhammerInf_pair_eq_mul_shift (-1) hq, qPochhammerInf_pair_q_neg_one]
  norm_num

private lemma qPochhammer_pair_omega3 {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q * omega3) q k * qPochhammer (q / omega3) q k =
      qPochhammer (q ^ 3) (q ^ 3) k / qPochhammer q q k := by
  have h := qPochhammer_mul_omega3 q q k
  rw [div_eq_mul_inv q omega3]
  exact (eq_div_iff (qPoch_q_ne_zero hq k)).mpr (by linear_combination -h)

private lemma qPochhammerInf_pair_omega3 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q * omega3) q * qPochhammerInf (q / omega3) q =
      qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q := by
  have h := qPochhammerInf_mul_omega3 q hq
  rw [div_eq_mul_inv q omega3]
  exact (eq_div_iff (qPochInf_q_ne_zero hq)).mpr (by linear_combination -h)

private lemma qPochhammer_pair_omega3_succ {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer omega3 q (k + 1) * qPochhammer omega3⁻¹ q (k + 1) =
      3 * (qPochhammer (q ^ 3) (q ^ 3) k / qPochhammer q q k) := by
  rw [qPochhammer_pair_succ_left, one_sub_omega3_mul_one_sub_inv, qPochhammer_pair_omega3 hq]

private lemma qPochhammerInf_pair_omega3_full {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf omega3 q * qPochhammerInf omega3⁻¹ q =
      3 * (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q) := by
  rw [qPochhammerInf_pair_eq_mul_shift omega3 hq, one_sub_omega3_mul_one_sub_inv,
    qPochhammerInf_pair_omega3 hq]

private lemma qPochhammer_pair_neg_omega3 {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q * (-omega3)) q k * qPochhammer (q / (-omega3)) q k =
      qPochhammer (-q ^ 3) (q ^ 3) k / qPochhammer (-q) q k := by
  have h := qPochhammer_mul_neg_omega3 q q k
  rw [div_eq_mul_inv q (-omega3)]
  exact (eq_div_iff (qPoch_neg_q_ne_zero hq k)).mpr (by linear_combination -h)

private lemma qPochhammerInf_pair_neg_omega3 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q * (-omega3)) q * qPochhammerInf (q / (-omega3)) q =
      qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q := by
  have h := qPochhammerInf_mul_neg_omega3 q hq
  rw [div_eq_mul_inv q (-omega3)]
  exact (eq_div_iff (qPochInf_neg_q_ne_zero hq)).mpr (by linear_combination -h)

private lemma qPochhammer_pair_neg_omega3_succ {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (-omega3) q (k + 1) * qPochhammer (-omega3)⁻¹ q (k + 1) =
      qPochhammer (-q ^ 3) (q ^ 3) k / qPochhammer (-q) q k := by
  rw [qPochhammer_pair_succ_left, sub_neg_eq_add, inv_neg, sub_neg_eq_add,
    one_add_omega3_mul_one_add_inv, one_mul, qPochhammer_pair_neg_omega3 hq]

private lemma qPochhammerInf_pair_neg_omega3_full {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-omega3) q * qPochhammerInf (-omega3)⁻¹ q =
      qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q := by
  rw [qPochhammerInf_pair_eq_mul_shift (-omega3) hq, sub_neg_eq_add, inv_neg, sub_neg_eq_add,
    one_add_omega3_mul_one_add_inv, one_mul, qPochhammerInf_pair_neg_omega3 hq]

private def prodFstSplitEquiv : ℕ ⊕ (ℕ × ℕ) ≃ ℕ × ℕ where
  toFun
    | .inl n => (0, n)
    | .inr p => (p.1 + 1, p.2)
  invFun p := match p.1 with
    | 0 => .inl p.2
    | m + 1 => .inr (m, p.2)
  left_inv x := by rcases x with n | ⟨m, n⟩ <;> rfl
  right_inv p := by rcases p with ⟨_ | m, n⟩ <;> rfl

private lemma hasSum_shift_fst {F : ℕ × ℕ → ℂ} {S3 S2 : ℂ}
    (h3 : HasSum F S3) (h2 : HasSum (fun n : ℕ ↦ F (0, n)) S2) :
    HasSum (fun p : ℕ × ℕ ↦ F (p.1 + 1, p.2)) (S3 - S2) := by
  have hf : HasSum (F ∘ prodFstSplitEquiv) S3 := prodFstSplitEquiv.hasSum_iff.mpr h3
  have hs_inr : Summable (fun p : ℕ × ℕ ↦ F (p.1 + 1, p.2)) :=
    hf.summable.comp_injective Sum.inr_injective
  have hsum : HasSum (F ∘ prodFstSplitEquiv) (S2 + ∑' p : ℕ × ℕ, F (p.1 + 1, p.2)) :=
    h2.sum hs_inr.hasSum
  have heq : S2 + ∑' p : ℕ × ℕ, F (p.1 + 1, p.2) = S3 := hsum.unique hf
  rw [show S3 - S2 = ∑' p : ℕ × ℕ, F (p.1 + 1, p.2) by linear_combination -heq]
  exact hs_inr.hasSum

private noncomputable def cor3OneTerm (y z q : ℂ) (p : ℕ × ℕ) : ℂ :=
  q ^ (2 * p.1 + p.2) *
    (qPochhammer y q p.1 * qPochhammer y⁻¹ q p.1 *
      (qPochhammer z q (p.1 + p.2) * qPochhammer z⁻¹ q (p.1 + p.2))) /
    (qPochhammer (q * 1) q p.1 * qPochhammer (q / 1) q p.1 *
      (qPochhammer (q * y) q (p.1 + p.2) * qPochhammer (q / y) q (p.1 + p.2)))

private noncomputable def shiftedCor3Term (y z q : ℂ) (p : ℕ × ℕ) : ℂ :=
  q ^ (2 * (p.1 + 1) + p.2) *
    (qPochhammer y q (p.1 + 1) * qPochhammer y⁻¹ q (p.1 + 1) *
      (qPochhammer z q (p.1 + p.2 + 1) * qPochhammer z⁻¹ q (p.1 + p.2 + 1))) /
    (qPochhammer q q (p.1 + 1) ^ 2 *
      (qPochhammer (q * y) q (p.1 + p.2 + 1) * qPochhammer (q / y) q (p.1 + p.2 + 1)))

private lemma shiftedCor3Term_eq (y z q : ℂ) (p : ℕ × ℕ) :
    shiftedCor3Term y z q p = cor3OneTerm y z q (p.1 + 1, p.2) := by
  rw [shiftedCor3Term, cor3OneTerm, mul_one, div_one, sq, add_right_comm p.1 1 p.2]

private lemma summable_norm_cor3_one_shift {y z q : ℂ} (hq : ‖q‖ < 1)
    (hy_norm : ‖y‖ = 1) :
    Summable fun p : ℕ × ℕ ↦ ‖shiftedCor3Term y z q p‖ := by
  have hx12 := qPochInf_mul_div_ne_zero hq norm_one
  have hy12 := qPochInf_mul_div_ne_zero hq hy_norm
  have hs := (summable_norm_cor_k_three (x := 1) (y := y) (z := z) hq
    hx12.1 hx12.2 hy12.1 hy12.2).comp_injective
    (prodFstSplitEquiv.injective.comp Sum.inr_injective)
  refine hs.congr fun p ↦ ?_
  change ‖cor3OneTerm y z q (p.1 + 1, p.2)‖ = ‖shiftedCor3Term y z q p‖
  rw [← shiftedCor3Term_eq]

private lemma hasSum_cor3_one_shift {y z q : ℂ} (hq : ‖q‖ < 1)
    (hy_norm : ‖y‖ = 1) (hz_norm : ‖z‖ = 1)
    (h1y : (1 : ℂ) + 1⁻¹ ≠ y + y⁻¹) (h1z : (1 : ℂ) + 1⁻¹ ≠ z + z⁻¹)
    (hyz : y + y⁻¹ ≠ z + z⁻¹) :
    HasSum (shiftedCor3Term y z q)
      ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) / qPochhammerInf q q ^ 2 -
        qC z y * ((1 - y) * (1 - y⁻¹) -
          qPochhammerInf z q * qPochhammerInf z⁻¹ q /
            (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q))) := by
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy_norm
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_norm
  have hx12 := qPochInf_mul_div_ne_zero hq norm_one
  have hy12 := qPochInf_mul_div_ne_zero hq hy_norm
  have h3 := hasSum_cor_k_three hq one_ne_zero hy0 hz0 h1y h1z hyz
    hx12.1 hx12.2 hy12.1 hy12.2
  have h3_rhs : qD 1 y * qC z y * qC z 1 -
      qD 1 z * qC z y * qC y 1 *
        ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
          (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)) +
      qD y z * qC z y * (qC y 1 - qC z 1) *
        ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
          (qPochhammerInf (q * 1) q * qPochhammerInf (q / 1) q)) =
      (qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) / qPochhammerInf q q ^ 2 := by
    rw [qD_one_left, qD_one_left, zero_mul, zero_mul, zero_mul, zero_mul, sub_zero, zero_add,
      qD_qC_one_cancel hy0 hz0 h1y h1z hyz, one_mul, mul_one, div_one, sq]
  rw [h3_rhs] at h3
  have h2 := hasSum_cor_k_two (y := y) (z := z) hq hy0 hz0 hyz hy12.1 hy12.2
  have h2' : HasSum (fun n : ℕ ↦ cor3OneTerm y z q (0, n))
      (qC z y * ((1 - y) * (1 - y⁻¹) -
        qPochhammerInf z q * qPochhammerInf z⁻¹ q /
          (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q))) := by
    refine h2.congr_fun fun n ↦ ?_
    simp [cor3OneTerm]
  exact (hasSum_shift_fst (F := cor3OneTerm y z q) h3 h2').congr_fun
    (shiftedCor3Term_eq y z q)

private lemma summable_norm_scaled {G F : ℕ × ℕ → ℂ} (c : ℂ)
    (hF : Summable fun p : ℕ × ℕ ↦ ‖F p‖) (hG : ∀ p, G p = c * F p) :
    Summable fun p : ℕ × ℕ ↦ ‖G p‖ :=
  (hF.mul_left ‖c‖).congr fun p ↦ by rw [hG p, norm_mul]

private lemma hasSum_scaled {G F : ℕ × ℕ → ℂ} {S T : ℂ} (c : ℂ)
    (hF : HasSum F S) (hG : ∀ p, G p = c * F p) (hT : c * S = T) :
    HasSum G T :=
  hT ▸ (hF.mul_left c).congr_fun hG

private lemma term_ds3_a {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) *
      (qPochhammer (-q) q p.1 ^ 2 * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2 + 1) ^ 2 *
        qPochhammer q q (p.1 + p.2)) =
      (1 / 12 : ℂ) * shiftedCor3Term (-1) omega3 q p := by
  rw [shiftedCor3Term, qPochhammer_pair_neg_one, qPochhammer_pair_omega3_succ hq,
    qPochhammer_pair_q_neg_one]
  field_simp [qPoch_q_ne_zero hq, qPoch_neg_q_ne_zero hq]; ring

private lemma rhs_ds3_a {q : ℂ} (hq : ‖q‖ < 1) :
    (1 / 12 : ℂ) *
      ((qPochhammerInf (q * omega3) q * qPochhammerInf (q / omega3) q) /
          qPochhammerInf q q ^ 2 -
        qC omega3 (-1) * ((1 - (-1 : ℂ)) * (1 - (-1 : ℂ)⁻¹) -
          qPochhammerInf omega3 q * qPochhammerInf omega3⁻¹ q /
            (qPochhammerInf (q * (-1)) q * qPochhammerInf (q / (-1)) q))) =
      1 / 12 * (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q ^ 3) +
        1 / 4 * (qPochhammerInf (q ^ 3) (q ^ 3) /
          (qPochhammerInf q q * qPochhammerInf (-q) q ^ 2)) - 1 / 3 := by
  rw [qC_omega3_neg_one, qPochhammerInf_pair_omega3 hq, qPochhammerInf_pair_omega3_full hq,
    qPochhammerInf_pair_q_neg_one]
  field_simp [qPochInf_q_ne_zero hq, qPochInf_neg_q_ne_zero hq]; ring

private lemma term_ds3_b {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) *
      (qPochhammer (q ^ 3) (q ^ 3) p.1 * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
        qPochhammer q q (p.1 + p.2 + 1)) /
      (qPochhammer q q p.1 * qPochhammer q q (p.1 + 1) ^ 2 *
        qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2 + 1)) =
      (1 / 12 : ℂ) * shiftedCor3Term omega3 (-1) q p := by
  rw [shiftedCor3Term, qPochhammer_pair_omega3_succ hq, qPochhammer_pair_neg_one,
    qPochhammer_pair_omega3 hq]
  field_simp [qPoch_q_ne_zero hq, qPoch_q_cube_ne_zero hq]; ring

private lemma rhs_ds3_b {q : ℂ} (hq : ‖q‖ < 1) :
    (1 / 12 : ℂ) *
      ((qPochhammerInf (q * (-1)) q * qPochhammerInf (q / (-1)) q) / qPochhammerInf q q ^ 2 -
        qC (-1) omega3 * ((1 - omega3) * (1 - omega3⁻¹) -
          qPochhammerInf (-1) q * qPochhammerInf (-1 : ℂ)⁻¹ q /
            (qPochhammerInf (q * omega3) q * qPochhammerInf (q / omega3) q))) =
      1 / 12 * (qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q ^ 2) -
        1 / 3 * (qPochhammerInf (-q) q ^ 2 * qPochhammerInf q q /
          qPochhammerInf (q ^ 3) (q ^ 3)) + 1 / 4 := by
  rw [qC_neg_one_omega3, one_sub_omega3_mul_one_sub_inv, qPochhammerInf_pair_q_neg_one,
    qPochhammerInf_pair_neg_one hq, qPochhammerInf_pair_omega3 hq]
  field_simp [qPochInf_q_ne_zero hq, qPochInf_q_cube_ne_zero hq]; ring

private lemma term_ds3_c {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) *
      (qPochhammer (-q) q p.1 ^ 2 * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
      (qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2 + 1) ^ 2 *
        qPochhammer (-q) q (p.1 + p.2)) =
      (1 / 4 : ℂ) * shiftedCor3Term (-1) (-omega3) q p := by
  rw [shiftedCor3Term, qPochhammer_pair_neg_one, qPochhammer_pair_neg_omega3_succ hq,
    qPochhammer_pair_q_neg_one]
  field_simp [qPoch_q_ne_zero hq, qPoch_neg_q_ne_zero hq]

private lemma rhs_ds3_c {q : ℂ} (hq : ‖q‖ < 1) :
    (1 / 4 : ℂ) *
      ((qPochhammerInf (q * (-omega3)) q * qPochhammerInf (q / (-omega3)) q) /
          qPochhammerInf q q ^ 2 -
        qC (-omega3) (-1) * ((1 - (-1 : ℂ)) * (1 - (-1 : ℂ)⁻¹) -
          qPochhammerInf (-omega3) q * qPochhammerInf (-omega3)⁻¹ q /
            (qPochhammerInf (q * (-1)) q * qPochhammerInf (q / (-1)) q))) =
      1 / 4 * (qPochhammerInf (-q ^ 3) (q ^ 3) /
          (qPochhammerInf (-q) q * qPochhammerInf q q ^ 2)) +
        1 / 12 * (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3) - 1 / 3 := by
  rw [qC_neg_omega3_neg_one, qPochhammerInf_pair_neg_omega3 hq,
    qPochhammerInf_pair_neg_omega3_full hq, qPochhammerInf_pair_q_neg_one]
  field_simp [qPochInf_q_ne_zero hq, qPochInf_neg_q_ne_zero hq]; ring

private lemma term_ds3_d {q : ℂ} (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    q ^ (2 * (p.1 + 1) + p.2) *
      (qPochhammer (-q ^ 3) (q ^ 3) p.1 * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
        qPochhammer (-q) q (p.1 + p.2 + 1)) /
      (qPochhammer (-q) q p.1 * qPochhammer q q (p.1 + 1) ^ 2 *
        qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2 + 1)) =
      (1 / 4 : ℂ) * shiftedCor3Term (-omega3) (-1) q p := by
  rw [shiftedCor3Term, qPochhammer_pair_neg_omega3_succ hq, qPochhammer_pair_neg_one,
    qPochhammer_pair_neg_omega3 hq]
  field_simp [qPoch_q_ne_zero hq, qPoch_neg_q_ne_zero hq, qPoch_neg_q_cube_ne_zero hq]

private lemma rhs_ds3_d {q : ℂ} (hq : ‖q‖ < 1) :
    (1 / 4 : ℂ) *
      ((qPochhammerInf (q * (-1)) q * qPochhammerInf (q / (-1)) q) / qPochhammerInf q q ^ 2 -
        qC (-1) (-omega3) * ((1 - (-omega3)) * (1 - (-omega3)⁻¹) -
          qPochhammerInf (-1) q * qPochhammerInf (-1 : ℂ)⁻¹ q /
            (qPochhammerInf (q * (-omega3)) q * qPochhammerInf (q / (-omega3)) q))) =
      1 / 4 * (qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q ^ 2) -
        1 / 3 * (qPochhammerInf (-q) q ^ 3 / qPochhammerInf (-q ^ 3) (q ^ 3)) + 1 / 12 := by
  rw [qC_neg_one_neg_omega3, sub_neg_eq_add, inv_neg, sub_neg_eq_add,
    one_add_omega3_mul_one_add_inv, qPochhammerInf_pair_q_neg_one, qPochhammerInf_pair_neg_one hq,
    qPochhammerInf_pair_neg_omega3 hq]
  field_simp [qPochInf_q_ne_zero hq, qPochInf_neg_q_cube_ne_zero hq]; ring

private lemma one_add_inv_ne_neg_one : (1 : ℂ) + 1⁻¹ ≠ -1 + (-1)⁻¹ := by norm_num

private lemma one_add_inv_ne_omega3 : (1 : ℂ) + 1⁻¹ ≠ omega3 + omega3⁻¹ := by
  rw [omega3_add_inv]; norm_num

private lemma one_add_inv_ne_neg_omega3 : (1 : ℂ) + 1⁻¹ ≠ -omega3 + (-omega3)⁻¹ := by
  rw [neg_omega3_add_inv]; norm_num

private lemma neg_one_add_inv_ne_omega3 : (-1 : ℂ) + (-1)⁻¹ ≠ omega3 + omega3⁻¹ := by
  rw [omega3_add_inv]; norm_num

private lemma neg_one_add_inv_ne_neg_omega3 : (-1 : ℂ) + (-1)⁻¹ ≠ -omega3 + (-omega3)⁻¹ := by
  rw [neg_omega3_add_inv]; norm_num

private lemma norm_neg_one : ‖(-1 : ℂ)‖ = 1 := by simp

private lemma norm_neg_omega3 : ‖-omega3‖ = 1 := by rw [norm_neg, norm_omega3]

end Helpers

/-! ### Part (a) (`\label{thm DS-3}`(a)) -/

section PartA

/-- Absolute summability on `ℕ × ℕ` (via `(p.1 + 1, p.2)`) for the double series in
`\label{thm DS-3}`(a) when `‖q‖ < 1`. -/
theorem summable_norm_ds3_a {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      ‖q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (-q) q p.1 ^ 2 * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
          (qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2 + 1) ^ 2 *
            qPochhammer q q (p.1 + p.2))‖ :=
  summable_norm_scaled (1 / 12) (summable_norm_cor3_one_shift hq norm_neg_one) (term_ds3_a hq)

/-- `HasSum` form on `ℕ × ℕ` (via `(p.1 + 1, p.2)`) of `\label{thm DS-3}`(a) for all `q : ℂ`
with `‖q‖ < 1` (including `q = 0`). -/
theorem hasSum_ds3_a {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun p : ℕ × ℕ ↦
        q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (-q) q p.1 ^ 2 * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
          (qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2 + 1) ^ 2 *
            qPochhammer q q (p.1 + p.2)))
      (1 / 12 * (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q ^ 3) +
        1 / 4 * (qPochhammerInf (q ^ 3) (q ^ 3) /
          (qPochhammerInf q q * qPochhammerInf (-q) q ^ 2)) - 1 / 3) :=
  hasSum_scaled (1 / 12)
    (hasSum_cor3_one_shift hq norm_neg_one norm_omega3 one_add_inv_ne_neg_one
      one_add_inv_ne_omega3 neg_one_add_inv_ne_omega3)
    (term_ds3_a hq) (rhs_ds3_a hq)

/-- `tsum` form on `ℕ × ℕ` of `\label{thm DS-3}`(a) for all `q : ℂ` with `‖q‖ < 1`. -/
theorem tsum_ds3_a {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (-q) q p.1 ^ 2 * qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2)) /
          (qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2 + 1) ^ 2 *
            qPochhammer q q (p.1 + p.2))) =
      1 / 12 * (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q ^ 3) +
        1 / 4 * (qPochhammerInf (q ^ 3) (q ^ 3) /
          (qPochhammerInf q q * qPochhammerInf (-q) q ^ 2)) - 1 / 3 :=
  (hasSum_ds3_a hq).tsum_eq

/-- Iterated `∑' m : ℕ, ∑' n : ℕ` form of `\label{thm DS-3}`(a) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_tsum_ds3_a {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ,
        q ^ (2 * (m + 1) + n) *
          (qPochhammer (-q) q m ^ 2 * qPochhammer (q ^ 3) (q ^ 3) (m + n)) /
          (qPochhammer q q (m + 1) ^ 2 * qPochhammer (-q) q (m + n + 1) ^ 2 *
            qPochhammer q q (m + n))) =
      1 / 12 * (qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf q q ^ 3) +
        1 / 4 * (qPochhammerInf (q ^ 3) (q ^ 3) /
          (qPochhammerInf q q * qPochhammerInf (-q) q ^ 2)) - 1 / 3 := by
  rw [← (hasSum_ds3_a hq).summable.tsum_prod]
  exact tsum_ds3_a hq

end PartA

/-! ### Part (b) (`\label{thm DS-3}`(b)) -/

section PartB

/-- Absolute summability on `ℕ × ℕ` (via `(p.1 + 1, p.2)`) for the double series in
`\label{thm DS-3}`(b) when `‖q‖ < 1`. -/
theorem summable_norm_ds3_b {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      ‖q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (q ^ 3) (q ^ 3) p.1 * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
            qPochhammer q q (p.1 + p.2 + 1)) /
          (qPochhammer q q p.1 * qPochhammer q q (p.1 + 1) ^ 2 *
            qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2 + 1))‖ :=
  summable_norm_scaled (1 / 12) (summable_norm_cor3_one_shift hq norm_omega3) (term_ds3_b hq)

/-- `HasSum` form on `ℕ × ℕ` (via `(p.1 + 1, p.2)`) of `\label{thm DS-3}`(b) for all `q : ℂ`
with `‖q‖ < 1` (including `q = 0`). -/
theorem hasSum_ds3_b {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun p : ℕ × ℕ ↦
        q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (q ^ 3) (q ^ 3) p.1 * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
            qPochhammer q q (p.1 + p.2 + 1)) /
          (qPochhammer q q p.1 * qPochhammer q q (p.1 + 1) ^ 2 *
            qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2 + 1)))
      (1 / 12 * (qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q ^ 2) -
        1 / 3 * (qPochhammerInf (-q) q ^ 2 * qPochhammerInf q q /
          qPochhammerInf (q ^ 3) (q ^ 3)) + 1 / 4) :=
  hasSum_scaled (1 / 12)
    (hasSum_cor3_one_shift hq norm_omega3 norm_neg_one one_add_inv_ne_omega3
      one_add_inv_ne_neg_one neg_one_add_inv_ne_omega3.symm)
    (term_ds3_b hq) (rhs_ds3_b hq)

/-- `tsum` form on `ℕ × ℕ` of `\label{thm DS-3}`(b) for all `q : ℂ` with `‖q‖ < 1`. -/
theorem tsum_ds3_b {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (q ^ 3) (q ^ 3) p.1 * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
            qPochhammer q q (p.1 + p.2 + 1)) /
          (qPochhammer q q p.1 * qPochhammer q q (p.1 + 1) ^ 2 *
            qPochhammer (q ^ 3) (q ^ 3) (p.1 + p.2 + 1))) =
      1 / 12 * (qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q ^ 2) -
        1 / 3 * (qPochhammerInf (-q) q ^ 2 * qPochhammerInf q q /
          qPochhammerInf (q ^ 3) (q ^ 3)) + 1 / 4 :=
  (hasSum_ds3_b hq).tsum_eq

/-- Iterated `∑' m : ℕ, ∑' n : ℕ` form of `\label{thm DS-3}`(b) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_tsum_ds3_b {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ,
        q ^ (2 * (m + 1) + n) *
          (qPochhammer (q ^ 3) (q ^ 3) m * qPochhammer (-q) q (m + n) ^ 2 *
            qPochhammer q q (m + n + 1)) /
          (qPochhammer q q m * qPochhammer q q (m + 1) ^ 2 *
            qPochhammer (q ^ 3) (q ^ 3) (m + n + 1))) =
      1 / 12 * (qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q ^ 2) -
        1 / 3 * (qPochhammerInf (-q) q ^ 2 * qPochhammerInf q q /
          qPochhammerInf (q ^ 3) (q ^ 3)) + 1 / 4 := by
  rw [← (hasSum_ds3_b hq).summable.tsum_prod]
  exact tsum_ds3_b hq

end PartB

/-! ### Part (c) (`\label{thm DS-3}`(c)) -/

section PartC

/-- Absolute summability on `ℕ × ℕ` (via `(p.1 + 1, p.2)`) for the double series in
`\label{thm DS-3}`(c) when `‖q‖ < 1`. -/
theorem summable_norm_ds3_c {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      ‖q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (-q) q p.1 ^ 2 * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
          (qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2 + 1) ^ 2 *
            qPochhammer (-q) q (p.1 + p.2))‖ :=
  summable_norm_scaled (1 / 4) (summable_norm_cor3_one_shift hq norm_neg_one) (term_ds3_c hq)

/-- `HasSum` form on `ℕ × ℕ` (via `(p.1 + 1, p.2)`) of `\label{thm DS-3}`(c) for all `q : ℂ`
with `‖q‖ < 1` (including `q = 0`). -/
theorem hasSum_ds3_c {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun p : ℕ × ℕ ↦
        q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (-q) q p.1 ^ 2 * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
          (qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2 + 1) ^ 2 *
            qPochhammer (-q) q (p.1 + p.2)))
      (1 / 4 * (qPochhammerInf (-q ^ 3) (q ^ 3) /
          (qPochhammerInf (-q) q * qPochhammerInf q q ^ 2)) +
        1 / 12 * (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3) - 1 / 3) :=
  hasSum_scaled (1 / 4)
    (hasSum_cor3_one_shift hq norm_neg_one norm_neg_omega3 one_add_inv_ne_neg_one
      one_add_inv_ne_neg_omega3 neg_one_add_inv_ne_neg_omega3)
    (term_ds3_c hq) (rhs_ds3_c hq)

/-- `tsum` form on `ℕ × ℕ` of `\label{thm DS-3}`(c) for all `q : ℂ` with `‖q‖ < 1`. -/
theorem tsum_ds3_c {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (-q) q p.1 ^ 2 * qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2)) /
          (qPochhammer q q (p.1 + 1) ^ 2 * qPochhammer (-q) q (p.1 + p.2 + 1) ^ 2 *
            qPochhammer (-q) q (p.1 + p.2))) =
      1 / 4 * (qPochhammerInf (-q ^ 3) (q ^ 3) /
          (qPochhammerInf (-q) q * qPochhammerInf q q ^ 2)) +
        1 / 12 * (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3) - 1 / 3 :=
  (hasSum_ds3_c hq).tsum_eq

/-- Iterated `∑' m : ℕ, ∑' n : ℕ` form of `\label{thm DS-3}`(c) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_tsum_ds3_c {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ,
        q ^ (2 * (m + 1) + n) *
          (qPochhammer (-q) q m ^ 2 * qPochhammer (-q ^ 3) (q ^ 3) (m + n)) /
          (qPochhammer q q (m + 1) ^ 2 * qPochhammer (-q) q (m + n + 1) ^ 2 *
            qPochhammer (-q) q (m + n))) =
      1 / 4 * (qPochhammerInf (-q ^ 3) (q ^ 3) /
          (qPochhammerInf (-q) q * qPochhammerInf q q ^ 2)) +
        1 / 12 * (qPochhammerInf (-q ^ 3) (q ^ 3) / qPochhammerInf (-q) q ^ 3) - 1 / 3 := by
  rw [← (hasSum_ds3_c hq).summable.tsum_prod]
  exact tsum_ds3_c hq

end PartC

/-! ### Part (d) (`\label{thm DS-3}`(d)) -/

section PartD

/-- Absolute summability on `ℕ × ℕ` (via `(p.1 + 1, p.2)`) for the double series in
`\label{thm DS-3}`(d) when `‖q‖ < 1`. -/
theorem summable_norm_ds3_d {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      ‖q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (-q ^ 3) (q ^ 3) p.1 * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
            qPochhammer (-q) q (p.1 + p.2 + 1)) /
          (qPochhammer (-q) q p.1 * qPochhammer q q (p.1 + 1) ^ 2 *
            qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2 + 1))‖ :=
  summable_norm_scaled (1 / 4) (summable_norm_cor3_one_shift hq norm_neg_omega3) (term_ds3_d hq)

/-- `HasSum` form on `ℕ × ℕ` (via `(p.1 + 1, p.2)`) of `\label{thm DS-3}`(d) for all `q : ℂ`
with `‖q‖ < 1` (including `q = 0`). -/
theorem hasSum_ds3_d {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun p : ℕ × ℕ ↦
        q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (-q ^ 3) (q ^ 3) p.1 * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
            qPochhammer (-q) q (p.1 + p.2 + 1)) /
          (qPochhammer (-q) q p.1 * qPochhammer q q (p.1 + 1) ^ 2 *
            qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2 + 1)))
      (1 / 4 * (qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q ^ 2) -
        1 / 3 * (qPochhammerInf (-q) q ^ 3 / qPochhammerInf (-q ^ 3) (q ^ 3)) + 1 / 12) :=
  hasSum_scaled (1 / 4)
    (hasSum_cor3_one_shift hq norm_neg_omega3 norm_neg_one one_add_inv_ne_neg_omega3
      one_add_inv_ne_neg_one neg_one_add_inv_ne_neg_omega3.symm)
    (term_ds3_d hq) (rhs_ds3_d hq)

/-- `tsum` form on `ℕ × ℕ` of `\label{thm DS-3}`(d) for all `q : ℂ` with `‖q‖ < 1`. -/
theorem tsum_ds3_d {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (2 * (p.1 + 1) + p.2) *
          (qPochhammer (-q ^ 3) (q ^ 3) p.1 * qPochhammer (-q) q (p.1 + p.2) ^ 2 *
            qPochhammer (-q) q (p.1 + p.2 + 1)) /
          (qPochhammer (-q) q p.1 * qPochhammer q q (p.1 + 1) ^ 2 *
            qPochhammer (-q ^ 3) (q ^ 3) (p.1 + p.2 + 1))) =
      1 / 4 * (qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q ^ 2) -
        1 / 3 * (qPochhammerInf (-q) q ^ 3 / qPochhammerInf (-q ^ 3) (q ^ 3)) + 1 / 12 :=
  (hasSum_ds3_d hq).tsum_eq

/-- Iterated `∑' m : ℕ, ∑' n : ℕ` form of `\label{thm DS-3}`(d) for all `q : ℂ` with
`‖q‖ < 1`. -/
theorem tsum_tsum_ds3_d {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ,
        q ^ (2 * (m + 1) + n) *
          (qPochhammer (-q ^ 3) (q ^ 3) m * qPochhammer (-q) q (m + n) ^ 2 *
            qPochhammer (-q) q (m + n + 1)) /
          (qPochhammer (-q) q m * qPochhammer q q (m + 1) ^ 2 *
            qPochhammer (-q ^ 3) (q ^ 3) (m + n + 1))) =
      1 / 4 * (qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q ^ 2) -
        1 / 3 * (qPochhammerInf (-q) q ^ 3 / qPochhammerInf (-q ^ 3) (q ^ 3)) + 1 / 12 := by
  rw [← (hasSum_ds3_d hq).summable.tsum_prod]
  exact tsum_ds3_d hq

end PartD

end Papers.arxiv_2502_01875
