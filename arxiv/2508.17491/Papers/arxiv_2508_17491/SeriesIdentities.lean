module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E Andrews, Moshe Newman, "A
   Refinement of the Crank-Mex Theorem", arXiv:2508.17491, https://arxiv.org/abs/2508.17491,
   DOI: https://doi.org/10.1007/s11139-025-01236-x. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17491.Defs
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss

/-!
# Generating Function Series Identities and Lemma 3

Formalization of the Section 2 series rearrangements and finite $q$-binomial identity (`Lemma 3`)
from Andrews--Newman (`arXiv:2508.17491`):

1. Algebraic rearrangements and summability of the odd-mex generating function `mexGenFun`.
2. Andrews--Garvan crank generating function expansion via the $q$-binomial theorem and Euler's
   first $q$-exponential.
3. Telescoping identity, absolute double-series summability, and rearranged forms of
   `crankGenFun`.
4. Finite alternating $q$-binomial summation identity (`lemma3_qBinom` and `lemma3`).

## Main declarations

* `Papers.arxiv_2508_17491.gaussianBinom_eq_qPochhammer_div`
* `Papers.arxiv_2508_17491.gaussianBinom_eq_qPochhammer_div_of_norm_lt_one`
* `Papers.arxiv_2508_17491.summable_mexGenFun_term`
* `Papers.arxiv_2508_17491.summable_mexGenFun_alt_term`
* `Papers.arxiv_2508_17491.mexGenFun_eq_inv_qPochhammerInf_mul_grouped`
* `Papers.arxiv_2508_17491.mexGenFun_eq_inv_qPochhammerInf_mul`
* `Papers.arxiv_2508_17491.andrewsGarvan_crankGenFun_eq`
* `Papers.arxiv_2508_17491.one_sub_add_tsum_div_qPochhammer`
* `Papers.arxiv_2508_17491.summable_crankGenFun_double`
* `Papers.arxiv_2508_17491.crankGenFun_eq_double_tsum`
* `Papers.arxiv_2508_17491.crankGenFun_eq_tail_tsum`
* `Papers.arxiv_2508_17491.crankGenFun_eq_inv_qPochhammerInf_add`
* `Papers.arxiv_2508_17491.lemma3_qBinom`
* `Papers.arxiv_2508_17491.lemma3`

## Source correspondence

* `Crank-Mex_Theorem.tex`:
  - Gaussian $q$-binomial quotient formula: `gaussianBinom_eq_qPochhammer_div`,
    `gaussianBinom_eq_qPochhammer_div_of_norm_lt_one`.
  - Display: `summable_mexGenFun_term`, `summable_mexGenFun_alt_term`,
    `mexGenFun_eq_inv_qPochhammerInf_mul_grouped`, `mexGenFun_eq_inv_qPochhammerInf_mul`.
  - Andrews--Garvan crank expansion: `andrewsGarvan_crankGenFun_eq`.
  - Crank generating function rearrangement: `one_sub_add_tsum_div_qPochhammer`,
    `summable_crankGenFun_double`, `crankGenFun_eq_double_tsum`, `crankGenFun_eq_tail_tsum`,
    `crankGenFun_eq_inv_qPochhammerInf_add`.
  - Lemma 3: `lemma3_qBinom`, `lemma3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_17491

open scoped Finset

/-! ### Gaussian $q$-binomial quotient formula -/

/-- Quotient representation of `gaussianBinom q A B` over a field `K` when `0 ≤ B ≤ A` and
the denominator $q$-Pochhammer symbols are nonzero:
$\genfrac{[}{]}{0pt}{}{A}{B}_q = \frac{(q; q)_A}{(q; q)_B (q; q)_{A - B}}$. -/
theorem gaussianBinom_eq_qPochhammer_div {K : Type*} [Field K] (q : K) {A B : ℤ}
    (hB0 : 0 ≤ B) (hBA : B ≤ A) (hB : TauCeti.qPochhammer q q B.toNat ≠ 0)
    (hAB : TauCeti.qPochhammer q q (A - B).toNat ≠ 0) :
    gaussianBinom q A B =
      TauCeti.qPochhammer q q A.toNat /
        (TauCeti.qPochhammer q q B.toNat * TauCeti.qPochhammer q q (A - B).toNat) := by
  have hle : B.toNat ≤ A.toNat := by omega
  have hsub : A.toNat - B.toNat = (A - B).toNat := by omega
  rw [gaussianBinom_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hB0, hBA⟩ h,
    QCalculus.qBinom_eq_qPochhammer_div hle hB (hsub.symm ▸ hAB), hsub]

/-- Quotient representation of `gaussianBinom q A B` in a normed field `𝕜` with `‖q‖ < 1` when
`0 ≤ B ≤ A`. -/
theorem gaussianBinom_eq_qPochhammer_div_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {A B : ℤ} (hB0 : 0 ≤ B) (hBA : B ≤ A) :
    gaussianBinom q A B =
      TauCeti.qPochhammer q q A.toNat /
        (TauCeti.qPochhammer q q B.toNat * TauCeti.qPochhammer q q (A - B).toNat) := by
  have hle : B.toNat ≤ A.toNat := by omega
  have hsub : A.toNat - B.toNat = (A - B).toNat := by omega
  rw [gaussianBinom_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hB0, hBA⟩ h,
    QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hle, hsub]

/-! ### Algebraic rearrangements and summability for `mexGenFun` -/

private lemma choose_two_even (n : ℕ) : (2 * n + 3).choose 2 = (n + 1) * (2 * n + 3) := by
  rw [Nat.choose_two_right, show 2 * n + 3 - 1 = 2 * (n + 1) by omega,
    mul_comm (2 * n + 3), mul_assoc]
  exact Nat.mul_div_cancel_left ((n + 1) * (2 * n + 3)) (by omega)

private lemma choose_two_odd (n : ℕ) :
    (2 * n + 4).choose 2 = (n + 1) * (2 * n + 3) + (2 * n + 3) := by
  rw [Nat.choose_two_right]
  have h : 2 * n + 4 - 1 = 2 * n + 3 := by omega
  have h2 : 2 * n + 4 = 2 * (n + 2) := by omega
  rw [h, h2, Nat.mul_assoc, Nat.mul_div_right _ (by omega)]
  ring

private lemma mexGenFun_alt_term_even_add_odd (z q : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ (2 * n + 2) * z ^ (2 * n + 1) * q ^ ((2 * n + 3).choose 2) / (1 - q) +
        (-1 : ℂ) ^ (2 * n + 1 + 2) * z ^ (2 * n + 1 + 1) * q ^ ((2 * n + 1 + 3).choose 2) /
          (1 - q) =
      z ^ (2 * n + 1) * q ^ ((n + 1) * (2 * n + 3)) * (1 - z * q ^ (2 * n + 3)) /
        (1 - q) := by
  have he : (-1 : ℂ) ^ (2 * n + 2) = 1 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]
  have ho : (-1 : ℂ) ^ (2 * n + 1 + 2) = -1 := by
    rw [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul]
  rw [show 2 * n + 1 + 3 = 2 * n + 4 by omega, choose_two_even, choose_two_odd, he, ho, pow_add,
    pow_succ z (2 * n + 1)]
  ring

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), f k = ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma tsum_eq_tsum_even_add_odd {f : ℕ → ℂ} (hf : Summable f)
    (he : Summable fun n : ℕ ↦ f (2 * n) + f (2 * n + 1)) :
    ∑' n : ℕ, f n = ∑' n : ℕ, (f (2 * n) + f (2 * n + 1)) := by
  have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have h1 : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), f k)
      Filter.atTop (nhds (∑' n : ℕ, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp h2N
  have h2 : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)))
      Filter.atTop (nhds (∑' n : ℕ, (f (2 * n) + f (2 * n + 1)))) :=
    he.hasSum.tendsto_sum_nat
  have h1' : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)))
      Filter.atTop (nhds (∑' n : ℕ, f n)) :=
    h1.congr fun N ↦ sum_range_two_mul f N
  exact tendsto_nhds_unique h1' h2

/-- Summability of the alternating form of the series in `mexGenFun z q` for `‖q‖ < 1`. -/
theorem summable_mexGenFun_alt_term (z q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : ℂ) ^ (n + 2) * z ^ (n + 1) * q ^ ((n + 3).choose 2) / (1 - q) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 3) * ‖z‖) Filter.atTop (nhds 0) := by
    have hqpow : Filter.Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 3)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
        (Filter.tendsto_add_atTop_nat 3)
    simpa using hqpow.mul_const ‖z‖
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have hch : (n + 1 + 3).choose 2 = (n + 3).choose 2 + (n + 3) := by
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.choose_succ_succ', Nat.choose_one_right,
      add_comm]
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hch, pow_add ‖q‖ ((n + 3).choose 2) (n + 3), pow_succ ‖z‖ (n + 1)]
  calc
    ‖z‖ ^ (n + 1) * ‖z‖ * (‖q‖ ^ ((n + 3).choose 2) * ‖q‖ ^ (n + 3)) / ‖1 - q‖
        = (‖q‖ ^ (n + 3) * ‖z‖) * (‖z‖ ^ (n + 1) * ‖q‖ ^ ((n + 3).choose 2) / ‖1 - q‖) := by
          ring
    _ ≤ (1 / 2) * (‖z‖ ^ (n + 1) * ‖q‖ ^ ((n + 3).choose 2) / ‖1 - q‖) :=
          mul_le_mul_of_nonneg_right hn.le (by positivity)

private lemma summable_mexGenFun_grouped_inner (z q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      z ^ (2 * n + 1) * q ^ ((n + 1) * (2 * n + 3)) * (1 - z * q ^ (2 * n + 3)) / (1 - q) := by
  have hs := summable_mexGenFun_alt_term z q hq
  have he := hs.comp_injective
    (fun _ _ (hab : 2 * _ = 2 * _) ↦ by omega : Function.Injective (2 * ·))
  have ho := hs.comp_injective
    (fun _ _ (hab : 2 * _ + 1 = 2 * _ + 1) ↦ by omega : Function.Injective fun n : ℕ ↦ 2 * n + 1)
  exact (he.add ho).congr fun n ↦ mexGenFun_alt_term_even_add_odd z q n

/-- Summability of the grouped series appearing in `mexGenFun z q` for `‖q‖ < 1`. -/
theorem summable_mexGenFun_term (z q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      z ^ (2 * n + 1) * q ^ ((n + 1) * (2 * n + 3)) * (1 - z * q ^ (2 * n + 3)) /
        ((1 - q) * TauCeti.qPochhammerInf (z * q ^ 2) q) := by
  refine ((summable_mexGenFun_grouped_inner z q hq).mul_left
    (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹).congr fun n ↦ ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Grouped factorization of `mexGenFun z q` pulling out `(z * q ^ 2; q)_∞⁻¹`. -/
theorem mexGenFun_eq_inv_qPochhammerInf_mul_grouped (z q : ℂ) (hq : ‖q‖ < 1) :
    mexGenFun z q =
      (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ *
        (1 + ∑' n : ℕ,
          z ^ (2 * n + 1) * q ^ ((n + 1) * (2 * n + 3)) * (1 - z * q ^ (2 * n + 3)) /
            (1 - q)) := by
  rw [mexGenFun_def]
  have hterm :
      (∑' n : ℕ,
        z ^ (2 * n + 1) * q ^ ((n + 1) * (2 * n + 3)) * (1 - z * q ^ (2 * n + 3)) /
          ((1 - q) * TauCeti.qPochhammerInf (z * q ^ 2) q)) =
      (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ *
        ∑' n : ℕ,
          z ^ (2 * n + 1) * q ^ ((n + 1) * (2 * n + 3)) * (1 - z * q ^ (2 * n + 3)) /
            (1 - q) := by
    rw [← (summable_mexGenFun_grouped_inner z q hq).tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hterm]
  ring

/-- Alternating series factorization of `mexGenFun z q` pulling out `(z * q ^ 2; q)_∞⁻¹`. -/
theorem mexGenFun_eq_inv_qPochhammerInf_mul (z q : ℂ) (hq : ‖q‖ < 1) :
    mexGenFun z q =
      (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ *
        (1 + ∑' n : ℕ,
          (-1 : ℂ) ^ (n + 2) * z ^ (n + 1) * q ^ ((n + 3).choose 2) / (1 - q)) := by
  rw [mexGenFun_eq_inv_qPochhammerInf_mul_grouped z q hq]
  have heq :
      (∑' n : ℕ,
        z ^ (2 * n + 1) * q ^ ((n + 1) * (2 * n + 3)) * (1 - z * q ^ (2 * n + 3)) / (1 - q)) =
      ∑' n : ℕ, (-1 : ℂ) ^ (n + 2) * z ^ (n + 1) * q ^ ((n + 3).choose 2) / (1 - q) := by
    symm
    have hsplit := tsum_eq_tsum_even_add_odd (summable_mexGenFun_alt_term z q hq)
      ((summable_mexGenFun_grouped_inner z q hq).congr fun n ↦
        (mexGenFun_alt_term_even_add_odd z q n).symm)
    refine hsplit.trans (tsum_congr fun n ↦ mexGenFun_alt_term_even_add_odd z q n)
  rw [heq]

/-! ### Andrews--Garvan crank generating function expansion -/

/-- Andrews--Garvan expansion of `(q; q)_∞ / ((y * q; q)_∞ * (q / y; q)_∞)`. -/
theorem andrewsGarvan_crankGenFun_eq {y q : ℂ} (hq : ‖q‖ < 1) (hy0 : y ≠ 0)
    (hyq : ‖y * q‖ < 1) (hqy : ‖q / y‖ < 1) :
    TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammerInf (y * q) q * TauCeti.qPochhammerInf (q / y) q) =
      (1 - q) +
        (∑' n : ℕ, y ^ (n + 1) * q ^ (n + 1) / TauCeti.qPochhammer (q ^ 2) q n) +
        ∑' n : ℕ,
          q ^ (n + 1) * y ^ (-(n + 1 : ℤ)) / TauCeti.qPochhammer (q ^ 2) q n *
            ∑' m : ℕ, y ^ m * q ^ (m * (n + 2)) / TauCeti.qPochhammer q q m := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq
    exact lt_irrefl 1 hq
  have hPyq : TauCeti.qPochhammerInf (y * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hyq
  have hqBin := QCalculus.tsum_qBinomial (y * q) hq hqy
  have hyq_mul : y * q * (q / y) = q ^ 2 := by
    field_simp [hy0]
  rw [hyq_mul] at hqBin
  have hleft :
      TauCeti.qPochhammerInf q q /
          (TauCeti.qPochhammerInf (y * q) q * TauCeti.qPochhammerInf (q / y) q) =
        ((1 - q) / TauCeti.qPochhammerInf (y * q) q) *
          (TauCeti.qPochhammerInf (q ^ 2) q / TauCeti.qPochhammerInf (q / y) q) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq q, show q * q = q ^ 2 by ring, div_mul_div_comm]
  rw [hleft, ← hqBin]
  have hs_bin := QCalculus.summable_qBinomial_term (y * q) hq hqy
  rw [hs_bin.tsum_eq_zero_add]
  simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one]
  rw [mul_one_add]
  have hs_euler := (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hyq).summable
  have hpieceA :
      (1 - q) / TauCeti.qPochhammerInf (y * q) q =
        (1 - q) + ∑' n : ℕ, y ^ (n + 1) * q ^ (n + 1) / TauCeti.qPochhammer (q ^ 2) q n := by
    rw [div_eq_mul_one_div, ← QCalculus.tsum_inv_qPochhammer_mul_pow hq hyq,
      hs_euler.tsum_eq_zero_add]
    simp only [pow_zero, TauCeti.qPochhammer_zero, div_one]
    rw [mul_one_add, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [TauCeti.qPochhammer_succ_left q q n, show q * q = q ^ 2 by ring, mul_pow]
    field_simp [h1q]
  have hpieceB :
      (1 - q) / TauCeti.qPochhammerInf (y * q) q *
          ∑' n : ℕ,
            TauCeti.qPochhammer (y * q) q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
              (q / y) ^ (n + 1) =
        ∑' n : ℕ,
          q ^ (n + 1) * y ^ (-(n + 1 : ℤ)) / TauCeti.qPochhammer (q ^ 2) q n *
            ∑' m : ℕ, y ^ m * q ^ (m * (n + 2)) / TauCeti.qPochhammer q q m := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hyq_norm : ‖y * q * q ^ (n + 1)‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hyq
    have hfac :
        TauCeti.qPochhammerInf (y * q) q =
          TauCeti.qPochhammer (y * q) q (n + 1) *
            TauCeti.qPochhammerInf (y * q * q ^ (n + 1)) q :=
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (y * q) (n + 1)
    have hpoch_ne : TauCeti.qPochhammer (y * q) q (n + 1) ≠ 0 := by
      rw [hfac] at hPyq
      exact left_ne_zero_of_mul hPyq
    have heuler_n := QCalculus.tsum_inv_qPochhammer_mul_pow hq hyq_norm
    have hterm_eq :
        (∑' m : ℕ, (y * q * q ^ (n + 1)) ^ m / TauCeti.qPochhammer q q m) =
          ∑' m : ℕ, y ^ m * q ^ (m * (n + 2)) / TauCeti.qPochhammer q q m := by
      refine tsum_congr fun m ↦ ?_
      rw [show y * q * q ^ (n + 1) = y * q ^ (n + 2) by rw [mul_assoc, ← pow_succ'],
        mul_pow, ← pow_mul, mul_comm (n + 2) m]
    calc
      (1 - q) / TauCeti.qPochhammerInf (y * q) q *
          (TauCeti.qPochhammer (y * q) q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
            (q / y) ^ (n + 1))
          = (q ^ (n + 1) * y ^ (-(n + 1 : ℤ)) / TauCeti.qPochhammer (q ^ 2) q n) *
              (1 / TauCeti.qPochhammerInf (y * q * q ^ (n + 1)) q) := by
            have hpoch_ne' : TauCeti.qPochhammer (q * y) q (n + 1) ≠ 0 := by rwa [mul_comm]
            rw [hfac, TauCeti.qPochhammer_succ_left q q n, show q * q = q ^ 2 by ring, div_pow,
              zpow_neg, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by norm_cast, zpow_natCast]
            field_simp [h1q, hpoch_ne, hpoch_ne', hy0]
      _ = q ^ (n + 1) * y ^ (-(n + 1 : ℤ)) / TauCeti.qPochhammer (q ^ 2) q n *
            ∑' m : ℕ, y ^ m * q ^ (m * (n + 2)) / TauCeti.qPochhammer q q m := by
          rw [← heuler_n, hterm_eq]
  rw [hpieceB, hpieceA]

/-! ### Telescoping identity and double-sum forms of `crankGenFun` -/

private lemma exists_norm_inv_qPochhammer_le {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖(TauCeti.qPochhammer a q k)⁻¹‖ ≤ C := by
  have hainf : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (TauCeti.qPochhammer a q k)⁻¹)
      Filter.atTop (nhds (TauCeti.qPochhammerInf a q)⁻¹) :=
    (TauCeti.tendsto_qPochhammer hq a).inv₀ hainf
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      ‖(TauCeti.qPochhammer a q k)⁻¹‖ ≤ ‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1 := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ one_pos)] with k hk
    change dist _ _ < 1 at hk
    rw [dist_eq_norm] at hk
    linarith [norm_le_norm_sub_add (TauCeti.qPochhammer a q k)⁻¹ (TauCeti.qPochhammerInf a q)⁻¹]
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun k ↦ ‖(TauCeti.qPochhammer a q k)⁻¹‖
  refine ⟨max (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1) B, by positivity, fun k ↦ ?_⟩
  rcases le_or_gt N k with hle | hlt
  · exact (hN k hle).trans (le_max_left _ _)
  · exact (Finset.le_sup' (fun j ↦ ‖(TauCeti.qPochhammer a q j)⁻¹‖)
      (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

private lemma qPochhammer_ne_zero_of_norm_lt_one {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    (k : ℕ) : TauCeti.qPochhammer a q k ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ h
  have hlt : ‖a * q ^ j‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma sum_range_telescope_qPochhammer {w q : ℂ} (hw : ‖w‖ < 1) (hq : ‖q‖ < 1) (M : ℕ) :
    1 + ∑ k ∈ Finset.range M, w * q ^ k / TauCeti.qPochhammer w q (k + 1) =
      (TauCeti.qPochhammer w q M)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hM : TauCeti.qPochhammer w q M ≠ 0 := qPochhammer_ne_zero_of_norm_lt_one hw hq M
    have hM1 : TauCeti.qPochhammer w q (M + 1) ≠ 0 :=
      qPochhammer_ne_zero_of_norm_lt_one hw hq (M + 1)
    have hfac : 1 - w * q ^ M ≠ 0 := by
      rw [TauCeti.qPochhammer_succ] at hM1
      exact right_ne_zero_of_mul hM1
    rw [Finset.sum_range_succ, ← add_assoc, ih, TauCeti.qPochhammer_succ]
    field_simp [hM, hfac]
    ring

/-- Telescoping evaluation `(1 - z * q) + ∑' n, z * q ^ (n + 1) / (z * q ^ 2; q)_n =
(z * q ^ 2; q)_∞⁻¹` for `‖z‖ < 1` and `‖q‖ < 1`. -/
theorem one_sub_add_tsum_div_qPochhammer {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    (1 - z * q) + (∑' n : ℕ, z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) =
      (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ := by
  have hw : ‖z * q ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_inv_qPochhammer_le hw hq
  have hs : Summable fun n : ℕ ↦ z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖z * q‖ * C)) fun n ↦ ?_
    rw [div_eq_mul_inv, show z * q ^ (n + 1) = (z * q) * q ^ n by ring, norm_mul, norm_mul,
      norm_pow]
    calc
      ‖z * q‖ * ‖q‖ ^ n * ‖(TauCeti.qPochhammer (z * q ^ 2) q n)⁻¹‖
          ≤ ‖z * q‖ * ‖q‖ ^ n * C :=
            mul_le_mul_of_nonneg_left (hC n) (by positivity)
      _ = ‖z * q‖ * C * ‖q‖ ^ n := by ring
  rw [hs.tsum_eq_zero_add]
  simp only [zero_add, pow_one, TauCeti.qPochhammer_zero, div_one]
  have hcongr :
      (∑' n : ℕ, z * q ^ (n + 1 + 1) / TauCeti.qPochhammer (z * q ^ 2) q (n + 1)) =
        ∑' n : ℕ, z * q ^ 2 * q ^ n / TauCeti.qPochhammer (z * q ^ 2) q (n + 1) := by
    refine tsum_congr fun n ↦ ?_
    rw [show z * q ^ (n + 1 + 1) = z * q ^ 2 * q ^ n by ring]
  rw [hcongr, ← add_assoc, sub_add_cancel]
  have hs_shift :
      Summable fun n : ℕ ↦ z * q ^ 2 * q ^ n / TauCeti.qPochhammer (z * q ^ 2) q (n + 1) := by
    refine (hs.comp_injective Nat.succ_injective).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [show z * q ^ (n + 1 + 1) = z * q ^ 2 * q ^ n by ring]
  have hL :
      Filter.Tendsto
        (fun M : ℕ ↦ 1 + ∑ k ∈ Finset.range M,
          z * q ^ 2 * q ^ k / TauCeti.qPochhammer (z * q ^ 2) q (k + 1))
        Filter.atTop
        (nhds (1 + ∑' n : ℕ, z * q ^ 2 * q ^ n / TauCeti.qPochhammer (z * q ^ 2) q (n + 1))) :=
    tendsto_const_nhds.add hs_shift.hasSum.tendsto_sum_nat
  have hR :
      Filter.Tendsto (fun M : ℕ ↦ (TauCeti.qPochhammer (z * q ^ 2) q M)⁻¹)
        Filter.atTop (nhds (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹) :=
    (TauCeti.tendsto_qPochhammer hq (z * q ^ 2)).inv₀
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hw)
  have hL' :
      Filter.Tendsto (fun M : ℕ ↦ (TauCeti.qPochhammer (z * q ^ 2) q M)⁻¹)
        Filter.atTop
        (nhds (1 + ∑' n : ℕ, z * q ^ 2 * q ^ n / TauCeti.qPochhammer (z * q ^ 2) q (n + 1))) :=
    hL.congr fun M ↦ sum_range_telescope_qPochhammer hw hq M
  exact tendsto_nhds_unique hL' hR

/-- Absolute summability over `ℕ × ℕ` of the double series appearing in `crankGenFun z q` for
`‖z‖ < 1` and `‖q‖ < 1`. -/
theorem summable_crankGenFun_double {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ ((p.2 + 1) + (p.1 + p.2 + 1) * (p.2 + 2)) * z ^ (p.1 + p.2 + 1) /
        (TauCeti.qPochhammer (z * q ^ 2) q p.2 * TauCeti.qPochhammer q q (p.1 + p.2 + 1)) := by
  have hw : ‖z * q ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz
  obtain ⟨C₁, hC₁, hle₁⟩ := exists_norm_inv_qPochhammer_le hw hq
  obtain ⟨C₂, hC₂, hle₂⟩ := exists_norm_inv_qPochhammer_le hq hq
  have hprod : Summable fun p : ℕ × ℕ ↦ (C₁ * C₂) * (‖z‖ ^ p.1 * ‖q‖ ^ p.2) :=
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
      (fun n ↦ pow_nonneg (norm_nonneg z) n)
      (fun n ↦ pow_nonneg (norm_nonneg q) n)).mul_left (C₁ * C₂)
  refine Summable.of_norm_bounded hprod fun p ↦ ?_
  have hpowq :
      ‖q‖ ^ ((p.2 + 1) + (p.1 + p.2 + 1) * (p.2 + 2)) ≤ ‖q‖ ^ p.2 :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have hpowz : ‖z‖ ^ (p.1 + p.2 + 1) ≤ ‖z‖ ^ p.1 :=
    pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega)
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  calc
    ‖q‖ ^ ((p.2 + 1) + (p.1 + p.2 + 1) * (p.2 + 2)) * ‖z‖ ^ (p.1 + p.2 + 1) *
        (‖(TauCeti.qPochhammer (z * q ^ 2) q p.2)⁻¹‖ *
          ‖(TauCeti.qPochhammer q q (p.1 + p.2 + 1))⁻¹‖)
        ≤ (‖q‖ ^ p.2 * ‖z‖ ^ p.1) * (C₁ * C₂) := by
          gcongr
          · exact hle₁ p.2
          · exact hle₂ (p.1 + p.2 + 1)
    _ = C₁ * C₂ * (‖z‖ ^ p.1 * ‖q‖ ^ p.2) := by ring

/-- Double-sum expansion of `crankGenFun z q` over `ℕ × ℕ` for `‖z‖ < 1` and `‖q‖ < 1`. -/
theorem crankGenFun_eq_double_tsum {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    crankGenFun z q =
      (1 - z * q) +
        (∑' n : ℕ, z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) +
        ∑' p : ℕ × ℕ,
          q ^ ((p.2 + 1) + (p.1 + p.2 + 1) * (p.2 + 2)) * z ^ (p.1 + p.2 + 1) /
            (TauCeti.qPochhammer (z * q ^ 2) q p.2 * TauCeti.qPochhammer q q (p.1 + p.2 + 1)) := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    q ^ ((p.2 + 1) + (p.1 + p.2 + 1) * (p.2 + 2)) * z ^ (p.1 + p.2 + 1) /
      (TauCeti.qPochhammer (z * q ^ 2) q p.2 * TauCeti.qPochhammer q q (p.1 + p.2 + 1))
  have hs : Summable F := summable_crankGenFun_double hz hq
  have h1 : ∀ m : ℕ, Summable fun n : ℕ ↦ F (m, n) :=
    fun m ↦ hs.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
  have h2 : ∀ n : ℕ, Summable fun m : ℕ ↦ F (m, n) :=
    fun n ↦ hs.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
  have hprod : (∑' p : ℕ × ℕ, F p) = ∑' n : ℕ, ∑' m : ℕ, F (m, n) := by
    rw [hs.tsum_prod' h1, (hs : Summable (Function.uncurry fun m n ↦ F (m, n))).tsum_comm' h1 h2]
  rw [crankGenFun_def]
  congr 1
  change (∑' n : ℕ, q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n *
      ∑' m : ℕ, z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) /
        TauCeti.qPochhammer q q (m + n + 1)) = ∑' p : ℕ × ℕ, F p
  rw [hprod]
  refine tsum_congr fun n ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  dsimp [F]
  rw [div_mul_div_comm, pow_add q (n + 1)]
  ring

/-- Tail-indexed form of `crankGenFun z q` matching the $m \ge n$ inner sum in Section 2 before
shifting $m \mapsto m + n$. -/
theorem crankGenFun_eq_tail_tsum (z q : ℂ) :
    crankGenFun z q =
      (1 - z * q) +
        (∑' n : ℕ, z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) +
        ∑' n : ℕ,
          q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n *
            ∑' m : ℕ,
              if n + 1 ≤ m then
                z ^ m * q ^ (m * (n + 2)) / TauCeti.qPochhammer q q m
              else 0 := by
  rw [crankGenFun_def]
  congr 1
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hts := (add_left_injective (n + 1)).tsum_eq
    (f := fun m : ℕ ↦
      if n + 1 ≤ m then z ^ m * q ^ (m * (n + 2)) / TauCeti.qPochhammer q q m else 0)
    fun m hm ↦ by
      rw [Function.mem_support, ne_eq] at hm
      by_contra hnot
      exact hm (ite_eq_right_iff.mpr fun hle ↦ absurd ⟨m - (n + 1), by dsimp only; omega⟩ hnot)
  rw [← hts]
  refine tsum_congr fun m ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n + 1 ≤ m + (n + 1)) h,
    show m + (n + 1) = m + n + 1 by omega]

/-- Simplified form of `crankGenFun z q` substituting the telescoping infinite-product identity for
the single-sum prefix. -/
theorem crankGenFun_eq_inv_qPochhammerInf_add {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    crankGenFun z q =
      (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ +
        ∑' n : ℕ,
          q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n *
            ∑' m : ℕ,
              z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) /
                TauCeti.qPochhammer q q (m + n + 1) := by
  rw [crankGenFun_def, one_sub_add_tsum_div_qPochhammer hz hq]

/-! ### Lemma 3: Finite alternating $q$-binomial sum -/

/-- Finite alternating $q$-binomial sum identity on `QAnalogue.qBinom` over an arbitrary commutative
ring `R`:
$\sum_{m=0}^H (-1)^m q^{\binom{m}{2}} \binom{n+1}{m}_q =
(-1)^H q^{\binom{H+1}{2}} \binom{n}{H}_q$. -/
theorem lemma3_qBinom {R : Type*} [CommRing R] (q : R) (n H : ℕ) :
    ∑ m ∈ Finset.range (H + 1),
        (-1 : R) ^ m * q ^ (m.choose 2) * QAnalogue.qBinom q (n + 1) m =
      (-1 : R) ^ H * q ^ ((H + 1).choose 2) * QAnalogue.qBinom q n H := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hch : (H + 2).choose 2 = (H + 1).choose 2 + (H + 1) := by
      rw [Nat.choose_succ_succ' (H + 1) 1, Nat.choose_one_right, add_comm]
    rw [Finset.sum_range_succ, ih, QAnalogue.qBinom_succ_succ, hch, pow_add]
    ring

/-- Finite alternating $q$-binomial sum identity on `gaussianBinom` over an arbitrary commutative
ring `R` for $1 \le N$:
$\sum_{m=0}^H (-1)^m q^{\binom{m}{2}} \genfrac{[}{]}{0pt}{}{N}{m}_q =
(-1)^H q^{\binom{H+1}{2}} \genfrac{[}{]}{0pt}{}{N-1}{H}_q$. -/
theorem lemma3 {R : Type*} [CommRing R] (q : R) {N : ℕ} (hN : 1 ≤ N) (H : ℕ) :
    ∑ m ∈ Finset.range (H + 1),
        (-1 : R) ^ m * q ^ (m.choose 2) * gaussianBinom q (N : ℤ) (m : ℤ) =
      (-1 : R) ^ H * q ^ ((H + 1).choose 2) * gaussianBinom q ((N : ℤ) - 1) (H : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [hsub, gaussianBinom_natCast]
  simp_rw [gaussianBinom_natCast]
  exact lemma3_qBinom q n H

end Papers.arxiv_2508_17491
