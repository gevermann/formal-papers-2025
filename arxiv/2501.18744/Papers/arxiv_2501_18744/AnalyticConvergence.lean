module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Schneider, Andrew V. Sills, Hunter
   Waldron, "On the $q$-factorization of power series", arXiv:2501.18744v2,
   https://arxiv.org/abs/2501.18744, DOI: https://doi.org/10.1007/s11139-025-01140-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18744.PowerSeriesProduct
public import Papers.arxiv_2501_18744.Recurrences

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Analytic Convergence of $q$-Factorizations on the Open Unit Disc

This module proves absolute summability, infinite-product multipliability, and analytic equality
for $q$-factorizations
$$1 + \sum_{n=1}^{\infty} r(n)\, q^n = \prod_{n=1}^{\infty} \frac{1}{(1 - q^n)^{a_n}}$$
on the open unit disc over $\mathbb{C}$ and $\mathbb{R}$, together with non-vacuity and separation
witnesses.

## Main declarations

- `Papers.arxiv_2501_18744.summable_coeff_qFactorSeries_mul_pow_complex`,
  `Papers.arxiv_2501_18744.multipliable_one_div_one_sub_pow_cpow`,
  `Papers.arxiv_2501_18744.tsum_coeff_qFactorSeries_mul_pow_eq_tprod_complex`,
  `Papers.arxiv_2501_18744.one_add_tsum_qFactorSeries_eq_tprod_complex`: absolute summability,
  multipliability, and analytic convergence over $\mathbb{C}$ for $\lVert q \rVert < 1$.
- `Papers.arxiv_2501_18744.summable_coeff_qFactorSeries_mul_pow_real`,
  `Papers.arxiv_2501_18744.multipliable_one_div_one_sub_pow_rpow`,
  `Papers.arxiv_2501_18744.tsum_coeff_qFactorSeries_mul_pow_eq_tprod_real`,
  `Papers.arxiv_2501_18744.one_add_tsum_qFactorSeries_eq_tprod_real`: real open-unit-interval
  analogs for $|q| < 1$.
- `Papers.arxiv_2501_18744.witness_half_exponent_real`,
  `Papers.arxiv_2501_18744.witness_partition_exponent_real`,
  `Papers.arxiv_2501_18744.witness_zero_index_independence_and_separation`: concrete real and
  fractional-exponent non-vacuity and separation witnesses.

## Source correspondence

Anchored to Robert Schneider, Andrew V. Sills, and Hunter Waldron,
*"On the $q$-factorization of power series"* (arXiv:2501.18744v2),
`PowerSeriesFactorizations-Revision-2.tex`:
- Eq. `\eqref{ps}` (1.1): analytic evaluation over $\mathbb{R}$ and $\mathbb{C}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18744

open PowerSeries

open scoped BigOperators PowerSeries

section AnalyticConvergence

private lemma norm_multichoose_le_multichoose_norm_complex (α : ℂ) (k : ℕ) :
    ‖Ring.multichoose α k‖ ≤ Ring.multichoose ‖α‖ k := by
  have hkpos : (0 : ℝ) < k.factorial := by positivity
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer α k
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ‖α‖ k
  have hnorm : ‖k.factorial • Ring.multichoose α k‖ =
      (k.factorial : ℝ) * ‖Ring.multichoose α k‖ := by
    rw [nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  rw [← mul_le_mul_iff_right₀ hkpos, ← hnorm, h1, ← nsmul_eq_mul, h2,
    smeval_ascPochhammer_eq_prod, smeval_ascPochhammer_eq_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
    (norm_add_le _ _).trans_eq (by simp)

private lemma multichoose_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ Ring.multichoose x k := by
  have hkpos : (0 : ℝ) < k.factorial := by positivity
  rw [← mul_nonneg_iff_of_pos_left hkpos, ← nsmul_eq_mul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer, smeval_ascPochhammer_eq_prod]
  exact Finset.prod_nonneg fun i _ ↦ add_nonneg hx (Nat.cast_nonneg _)

private lemma coeff_invOneSubXPowSeries_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (hm : m ≠ 0)
    (k : ℕ) :
    0 ≤ coeff k (invOneSubXPowSeries x m hm) := by
  rw [coeff_invOneSubXPowSeries]; split_ifs
  · exact multichoose_nonneg_of_nonneg hx _
  · exact le_rfl

private lemma coeff_invOneSubXPowSeries_norm_le (α : ℂ) (m : ℕ) (hm : m ≠ 0) (k : ℕ) :
    ‖coeff k (invOneSubXPowSeries α m hm)‖ ≤ coeff k (invOneSubXPowSeries ‖α‖ m hm) := by
  rw [coeff_invOneSubXPowSeries, coeff_invOneSubXPowSeries]; split_ifs
  · exact norm_multichoose_le_multichoose_norm_complex α (k / m)
  · simp

private lemma hasSum_invOneSubXPowSeries_of_hasSum_multichoose
    {𝕂 : Type*} [NormedField 𝕂] [CharZero 𝕂]
    {α q s : 𝕂} {m : ℕ} (hm : m ≠ 0)
    (hpow : HasSum (fun k : ℕ ↦ Ring.multichoose α k * (q ^ m) ^ k) s) :
    HasSum (fun n ↦ coeff n (invOneSubXPowSeries α m hm) * q ^ n) s := by
  rw [← (Function.Injective.hasSum_iff (mul_right_injective₀ hm) (f := fun n ↦
      coeff n (invOneSubXPowSeries α m hm) * q ^ n) _)]
  · refine hpow.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, coeff_invOneSubXPowSeries, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm), pow_mul]
  · intro n hn
    have hndvd : ¬ m ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [coeff_invOneSubXPowSeries, hndvd]

private lemma hasSum_coeff_invOneSubXPowSeries_complex {α q : ℂ} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : m ≠ 0) :
    HasSum (fun n ↦ coeff n (invOneSubXPowSeries α m hm) * q ^ n) (1 / (1 - q ^ m) ^ α) := by
  have hball : q ^ m ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_pow]
    exact pow_lt_one₀ (by positivity) (by rw [← ofReal_norm, ENNReal.ofReal_lt_one]; exact hq) hm
  have hpow := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α).hasSum hball
  simp only [zero_add] at hpow
  refine hasSum_invOneSubXPowSeries_of_hasSum_multichoose hm (hpow.congr_fun fun k ↦ ?_)
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← Ring.multichoose_eq, mul_comm]

private lemma hasSum_coeff_invOneSubXPowSeries_real {x ρ : ℝ} (hρ : |ρ| < 1)
    {m : ℕ} (hm : m ≠ 0) :
    HasSum (fun n ↦ coeff n (invOneSubXPowSeries x m hm) * ρ ^ n) (1 / (1 - ρ ^ m) ^ x) := by
  have hball : ρ ^ m ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_pow]
    exact pow_lt_one₀ (by positivity)
      (by rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_lt_one]; exact hρ) hm
  have hpow := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero x).hasSum hball
  simp only [zero_add] at hpow
  refine hasSum_invOneSubXPowSeries_of_hasSum_multichoose hm (hpow.congr_fun fun k ↦ ?_)
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← Ring.multichoose_eq, mul_comm]

private noncomputable def prodFactor {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : ℕ → A) (N : ℕ) : A⟦X⟧ :=
  ∏ m ∈ Finset.range N, invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m)

private lemma coeff_qProdSeries_eq_coeff_prodFactor {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : ℕ → A) {n N : ℕ} (hn : n ≤ N) :
    coeff n (qProdSeries a) = coeff n (prodFactor a N) :=
  coeff_qProdSeries_eq_coeff_prod a hn

private lemma prodFactorReal_nonneg {β : ℕ → ℝ} (hβ : ∀ m, 0 ≤ β m) (N k : ℕ) :
    0 ≤ coeff k (prodFactor β N) := by
  induction N generalizing k with
  | zero => simp [prodFactor, coeff_one]; split_ifs <;> norm_num
  | succ N ih =>
    rw [prodFactor, Finset.prod_range_succ, coeff_mul]
    exact Finset.sum_nonneg fun p _ ↦
      mul_nonneg (ih p.1) (coeff_invOneSubXPowSeries_nonneg (hβ _) _ _ p.2)

private lemma prodFactorReal_mono {β : ℕ → ℝ} (hβ : ∀ m, 0 ≤ β m) {N M : ℕ} (hNM : N ≤ M)
    (k : ℕ) :
    coeff k (prodFactor β N) ≤ coeff k (prodFactor β M) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  induction d with
  | zero => simp
  | succ d ih =>
    refine (ih (Nat.le_add_right N d)).trans ?_
    rw [← add_assoc]; unfold prodFactor; rw [Finset.prod_range_succ, coeff_mul]
    have hmem : (k, 0) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (add_zero k)
    have hle := Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ coeff p.1 (prodFactor β (N + d)) *
        coeff p.2 (invOneSubXPowSeries (β (N + d + 1)) (N + d + 1) (Nat.succ_ne_zero (N + d))))
      (fun p _ ↦ mul_nonneg (prodFactorReal_nonneg hβ (N + d) p.1)
        (coeff_invOneSubXPowSeries_nonneg (hβ _) _ _ p.2)) hmem
    rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_invOneSubXPowSeries, mul_one] at hle

private lemma prodFactorReal_le_qProdSeries {β : ℕ → ℝ} (hβ : ∀ m, 0 ≤ β m) (N k : ℕ) :
    coeff k (prodFactor β N) ≤ coeff k (qProdSeries β) := by
  have hle := prodFactorReal_mono hβ (le_max_left N k) k
  rwa [← coeff_qProdSeries_eq_coeff_prodFactor β (le_max_right N k)] at hle

private lemma norm_coeff_prodFactor_le (a : ℕ → ℂ) (N k : ℕ) :
    ‖coeff k (prodFactor a N)‖ ≤ coeff k (prodFactor (fun m ↦ ‖a m‖) N) := by
  induction N generalizing k with
  | zero => simp [prodFactor, coeff_one]; split_ifs <;> norm_num
  | succ N ih =>
    rw [prodFactor, prodFactor, Finset.prod_range_succ, Finset.prod_range_succ,
      coeff_mul, coeff_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (ih p.1) (coeff_invOneSubXPowSeries_norm_le _ _ _ p.2) (norm_nonneg _)
      (prodFactorReal_nonneg (fun _ ↦ norm_nonneg _) N p.1)

private lemma hasSum_prod_coeff_mul_pow {𝕂 : Type*} [NormedCommRing 𝕂] [NormOneClass 𝕂]
    [CompleteSpace 𝕂] (f : ℕ → 𝕂⟦X⟧) (v : ℕ → 𝕂) (q : 𝕂)
    (hf : ∀ m, HasSum (fun n ↦ coeff n (f m) * q ^ n) (v m) ∧
      Summable (fun n ↦ ‖coeff n (f m) * q ^ n‖))
    (N : ℕ) :
    HasSum (fun n ↦ coeff n (∏ m ∈ Finset.range N, f m) * q ^ n) (∏ m ∈ Finset.range N, v m) ∧
    Summable (fun n ↦ ‖coeff n (∏ m ∈ Finset.range N, f m) * q ^ n‖) := by
  induction N with
  | zero =>
    simp only [Finset.prod_range_zero]
    have h0 : (fun n : ℕ ↦ coeff n (1 : 𝕂⟦X⟧) * q ^ n) = Pi.single 0 1 := by
      ext n; simp only [coeff_one, Pi.single_apply]; split_ifs with hn <;> simp [hn]
    have h1 : (fun n : ℕ ↦ ‖coeff n (1 : 𝕂⟦X⟧) * q ^ n‖) = Pi.single 0 1 := by
      ext n; simp only [coeff_one, Pi.single_apply]; split_ifs with hn <;> simp [hn]
    exact ⟨h0 ▸ hasSum_pi_single 0 1, h1 ▸ (hasSum_pi_single 0 (1 : ℝ)).summable⟩
  | succ N ih =>
    obtain ⟨ihSum, ihNorm⟩ := ih
    obtain ⟨hfac, hfacNorm⟩ := hf N
    have hcauchy := hasSum_sum_range_mul_of_summable_norm ihNorm hfacNorm
    rw [ihSum.tsum_eq, hfac.tsum_eq, ← Finset.prod_range_succ] at hcauchy
    have heq : (fun n ↦ coeff n (∏ m ∈ Finset.range (N + 1), f m) * q ^ n) =
        fun n ↦ ∑ k ∈ Finset.range (n + 1),
          (coeff k (∏ m ∈ Finset.range N, f m) * q ^ k) *
            (coeff (n - k) (f N) * q ^ (n - k)) := by
      ext n
      rw [Finset.prod_range_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc coeff k (∏ m ∈ Finset.range N, f m) * coeff (n - k) (f N) * q ^ n
          = coeff k (∏ m ∈ Finset.range N, f m) * coeff (n - k) (f N) * (q ^ k * q ^ (n - k)) := by
            rw [← pow_add, Nat.add_sub_cancel' hk_le]
        _ = (coeff k (∏ m ∈ Finset.range N, f m) * q ^ k) *
              (coeff (n - k) (f N) * q ^ (n - k)) := by ring
    have heq' : ∀ n, coeff n (∏ m ∈ Finset.range (N + 1), f m) * q ^ n =
        ∑ k ∈ Finset.range (n + 1),
          (coeff k (∏ m ∈ Finset.range N, f m) * q ^ k) *
            (coeff (n - k) (f N) * q ^ (n - k)) := congrFun heq
    refine ⟨?_, ?_⟩
    · rw [heq]; exact hcauchy
    · simp_rw [heq']
      exact summable_norm_sum_mul_range_of_summable_norm
        (f := fun k ↦ coeff k (∏ m ∈ Finset.range N, f m) * q ^ k)
        (g := fun l ↦ coeff l (f N) * q ^ l) ihNorm hfacNorm

private lemma hasSum_prodFactorComplex {a : ℕ → ℂ} {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    HasSum (fun n ↦ coeff n (prodFactor a N) * q ^ n)
      (∏ m ∈ Finset.range N, 1 / (1 - q ^ (m + 1)) ^ a (m + 1)) := by
  refine (hasSum_prod_coeff_mul_pow
    (fun m ↦ invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m))
    (fun m ↦ 1 / (1 - q ^ (m + 1)) ^ a (m + 1)) q (fun m ↦ ?_) N).1
  refine ⟨hasSum_coeff_invOneSubXPowSeries_complex hq (Nat.succ_ne_zero m), ?_⟩
  have hmaj := hasSum_coeff_invOneSubXPowSeries_real
    (x := ‖a (m + 1)‖) (ρ := ‖q‖) (by simpa [abs_norm] using hq) (Nat.succ_ne_zero m)
  refine hmaj.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (coeff_invOneSubXPowSeries_norm_le _ _ _ n) (by positivity)

private lemma hasSum_prodFactorReal {β : ℕ → ℝ} (hβ : ∀ m, 0 ≤ β m) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    HasSum (fun n ↦ coeff n (prodFactor β N) * ρ ^ n)
      (∏ m ∈ Finset.range N, 1 / (1 - ρ ^ (m + 1)) ^ β (m + 1)) := by
  have hρ_abs : |ρ| < 1 := by rwa [abs_of_nonneg hρ0]
  refine (hasSum_prod_coeff_mul_pow
    (fun m ↦ invOneSubXPowSeries (β (m + 1)) (m + 1) (Nat.succ_ne_zero m))
    (fun m ↦ 1 / (1 - ρ ^ (m + 1)) ^ β (m + 1)) ρ (fun m ↦ ?_) N).1
  have hfac := hasSum_coeff_invOneSubXPowSeries_real (x := β (m + 1)) hρ_abs (Nat.succ_ne_zero m)
  refine ⟨hfac, hfac.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (mul_nonneg (coeff_invOneSubXPowSeries_nonneg (hβ _) _ _ n)
    (pow_nonneg hρ0 n))]

private lemma prod_one_div_one_sub_rpow_bounded {β : ℕ → ℝ} (hβ : ∀ m, 0 ≤ β m) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hsum : Summable fun m ↦ β (m + 1) * ρ ^ (m + 1)) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, ∏ m ∈ Finset.range N, (1 / (1 - ρ ^ (m + 1)) ^ β (m + 1)) ≤ M := by
  let u : ℕ → ℝ := fun m ↦ β (m + 1) * (-Real.log (1 - ρ ^ (m + 1)))
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hu_bound : ∀ m, 0 ≤ u m ∧ u m ≤ (1 - ρ)⁻¹ * (β (m + 1) * ρ ^ (m + 1)) := by
    intro m
    have hpow_le : ρ ^ (m + 1) ≤ ρ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hρ0 hρ1.le (Nat.succ_pos m)
    have hpow0 : 0 ≤ ρ ^ (m + 1) := pow_nonneg hρ0 _
    have hpos : 0 < 1 - ρ ^ (m + 1) := by linarith
    have hlog_nonneg : 0 ≤ -Real.log (1 - ρ ^ (m + 1)) :=
      neg_nonneg.mpr (Real.log_nonpos hpos.le (by linarith))
    have hinv_le : (1 - ρ ^ (m + 1))⁻¹ ≤ Real.exp (ρ ^ (m + 1) / (1 - ρ)) := by
      have hid : (1 - ρ ^ (m + 1))⁻¹ = 1 + ρ ^ (m + 1) / (1 - ρ ^ (m + 1)) := by
        field_simp [hpos.ne']; ring
      have hdiv : ρ ^ (m + 1) / (1 - ρ ^ (m + 1)) ≤ ρ ^ (m + 1) / (1 - ρ) :=
        div_le_div_of_nonneg_left hpow0 h1ρ (by linarith)
      rw [hid, add_comm 1]
      exact (add_le_add_left hdiv 1).trans (Real.add_one_le_exp _)
    have hlog_le : -Real.log (1 - ρ ^ (m + 1)) ≤ ρ ^ (m + 1) / (1 - ρ) := by
      rw [← Real.log_inv]
      exact (Real.log_le_log (inv_pos.mpr hpos) hinv_le).trans_eq (Real.log_exp _)
    refine ⟨mul_nonneg (hβ _) hlog_nonneg, ?_⟩
    calc u m ≤ β (m + 1) * (ρ ^ (m + 1) / (1 - ρ)) := mul_le_mul_of_nonneg_left hlog_le (hβ _)
      _ = (1 - ρ)⁻¹ * (β (m + 1) * ρ ^ (m + 1)) := by rw [div_eq_inv_mul]; ring
  have hu_sum : Summable u :=
    (hsum.mul_left (1 - ρ)⁻¹).of_nonneg_of_le (fun m ↦ (hu_bound m).1) (fun m ↦ (hu_bound m).2)
  refine ⟨Real.exp (∑' m, u m), Real.exp_pos _, fun N ↦ ?_⟩
  have hprod_eq : ∏ m ∈ Finset.range N, (1 / (1 - ρ ^ (m + 1)) ^ β (m + 1)) =
      Real.exp (∑ m ∈ Finset.range N, u m) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hpow_le : ρ ^ (m + 1) ≤ ρ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hρ0 hρ1.le (Nat.succ_pos m)
    have hpos : 0 < 1 - ρ ^ (m + 1) := by linarith
    rw [one_div, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos]
    congr 1; simp [u, mul_comm]
  rw [hprod_eq]
  exact Real.exp_le_exp.mpr (hu_sum.sum_le_tsum _ fun m _ ↦ (hu_bound m).1)

private lemma summable_qProdSeries_majorant {β : ℕ → ℝ} (hβ : ∀ m, 0 ≤ β m) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hsum : Summable fun m ↦ β (m + 1) * ρ ^ (m + 1)) :
    Summable fun n ↦ coeff n (qProdSeries β) * ρ ^ n := by
  obtain ⟨M, _, hM⟩ := prod_one_div_one_sub_rpow_bounded hβ hρ0 hρ1 hsum
  refine summable_of_sum_range_le (c := M) (fun n ↦ ?_) fun K ↦ ?_
  · have hnonneg := prodFactorReal_nonneg hβ n n
    rw [← coeff_qProdSeries_eq_coeff_prodFactor β le_rfl] at hnonneg
    exact mul_nonneg hnonneg (pow_nonneg hρ0 n)
  · have hsumK : ∑ n ∈ Finset.range K, coeff n (qProdSeries β) * ρ ^ n =
        ∑ n ∈ Finset.range K, coeff n (prodFactor β K) * ρ ^ n :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [coeff_qProdSeries_eq_coeff_prodFactor β (Finset.mem_range.mp hn).le]
    rw [hsumK]
    have hK := hasSum_prodFactorReal hβ hρ0 hρ1 K
    have hle := hK.summable.sum_le_tsum (Finset.range K) fun n _ ↦
      mul_nonneg (prodFactorReal_nonneg hβ K n) (pow_nonneg hρ0 n)
    rw [hK.tsum_eq] at hle
    exact hle.trans (hM K)

/-- Absolute summability of $\sum_{n=0}^{\infty} [X^n]F(X)\, q^n$ on the open unit disc
$\Vert q \Vert < 1$ in $\mathbb{C}$ when $F = \prod_{n \ge 1} (1 - X^n)^{-a_n}$ and
$\sum_{m \ge 1} \Vert a_m \Vert \Vert q \Vert^m < \infty$. -/
theorem summable_coeff_qFactorSeries_mul_pow_complex {r a : ℕ → ℂ}
    (h : qFactorSeries r = qProdSeries a) {q : ℂ} (hq : ‖q‖ < 1)
    (ha : Summable fun m ↦ ‖a (m + 1)‖ * ‖q‖ ^ (m + 1)) :
    Summable fun n ↦ coeff n (qFactorSeries r) * q ^ n := by
  have hmaj := summable_qProdSeries_majorant (fun _ ↦ norm_nonneg _) (norm_nonneg q) hq ha
  refine hmaj.of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_pow, h, coeff_qProdSeries_eq_coeff_prodFactor a le_rfl]
  exact mul_le_mul_of_nonneg_right ((norm_coeff_prodFactor_le a n n).trans
    (prodFactorReal_le_qProdSeries (fun _ ↦ norm_nonneg _) n n)) (by positivity)

/-- Multipliability of $\prod_{m=1}^{\infty} (1 - q^m)^{-a_m}$ on the open unit disc
$\Vert q \Vert < 1$ in $\mathbb{C}$ when $\sum_{m \ge 1} \Vert a_m \Vert \Vert q \Vert^m < \infty$.
-/
theorem multipliable_one_div_one_sub_pow_cpow {a : ℕ → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (ha : Summable fun m ↦ ‖a (m + 1)‖ * ‖q‖ ^ (m + 1)) :
    Multipliable fun m : ℕ ↦ 1 / (1 - q ^ (m + 1)) ^ a (m + 1) := by
  let w : ℕ → ℂ := fun m ↦ Complex.log (1 - q ^ (m + 1)) * (-a (m + 1))
  have hw_bound : ∀ᶠ m in Filter.cofinite, ‖w m‖ ≤ (3 / 2) * (‖a (m + 1)‖ * ‖q‖ ^ (m + 1)) := by
    rw [Nat.cofinite_eq_atTop]
    have htend : Filter.Tendsto (fun m : ℕ ↦ ‖q‖ ^ (m + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
        (Filter.tendsto_add_atTop_nat 1)
    filter_upwards [htend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with m hm
    have hnorm : ‖-q ^ (m + 1)‖ ≤ 1 / 2 := by simpa [norm_pow] using hm
    have hlog := Complex.norm_log_one_add_half_le_self hnorm
    rw [show 1 + -q ^ (m + 1) = 1 - q ^ (m + 1) from sub_eq_add_neg _ _, norm_neg, norm_pow] at hlog
    calc ‖w m‖ = ‖Complex.log (1 - q ^ (m + 1))‖ * ‖a (m + 1)‖ := by simp [w]
      _ ≤ ((3 / 2) * ‖q‖ ^ (m + 1)) * ‖a (m + 1)‖ :=
          mul_le_mul_of_nonneg_right hlog (norm_nonneg _)
      _ = (3 / 2) * (‖a (m + 1)‖ * ‖q‖ ^ (m + 1)) := by ring
  have hw_sum : Summable w := (ha.mul_left (3 / 2)).of_norm_bounded_eventually hw_bound
  refine ⟨Complex.exp (∑' m, w m), hw_sum.hasSum.cexp.congr_fun fun m ↦ ?_⟩
  have hne : 1 - q ^ (m + 1) ≠ 0 := by
    intro h0
    have hnorm1 : ‖q ^ (m + 1)‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_pow] at hnorm1
    exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)).ne hnorm1
  dsimp only [Function.comp_apply, w]
  rw [one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hne]

/-- **Analytic convergence on the complex open unit disc**: if $1 + \sum_{n \ge 1}
r(n) X^n = \prod_{n \ge 1} (1 - X^n)^{-a_n}$ formally, $\Vert q \Vert < 1$, and
$\sum_{m \ge 1} \Vert a_m \Vert \Vert q \Vert^m < \infty$, then
$\sum_{n=0}^{\infty} [X^n]F(X)\, q^n = \prod_{m=1}^{\infty} (1 - q^m)^{-a_m}$. -/
theorem tsum_coeff_qFactorSeries_mul_pow_eq_tprod_complex {r a : ℕ → ℂ}
    (h : qFactorSeries r = qProdSeries a) {q : ℂ} (hq : ‖q‖ < 1)
    (ha : Summable fun m ↦ ‖a (m + 1)‖ * ‖q‖ ^ (m + 1)) :
    ∑' n : ℕ, coeff n (qFactorSeries r) * q ^ n =
      ∏' m : ℕ, 1 / (1 - q ^ (m + 1)) ^ a (m + 1) := by
  have hmaj := summable_qProdSeries_majorant (fun _ ↦ norm_nonneg _) (norm_nonneg q) hq ha
  have htannery := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
    (f := fun N n ↦ coeff n (prodFactor a N) * q ^ n)
    (g := fun n ↦ coeff n (qFactorSeries r) * q ^ n)
    hmaj
    (fun n ↦ tendsto_atTop_of_eventually_const (i₀ := n) fun N hN ↦ by
      rw [h, coeff_qProdSeries_eq_coeff_prodFactor a hN])
    (Filter.Eventually.of_forall fun N n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right ((norm_coeff_prodFactor_le a N n).trans
        (prodFactorReal_le_qProdSeries (fun _ ↦ norm_nonneg _) N n)) (by positivity))
  have htannery' : Filter.Tendsto
      (fun N ↦ ∏ m ∈ Finset.range N, 1 / (1 - q ^ (m + 1)) ^ a (m + 1))
      Filter.atTop (nhds (∑' n, coeff n (qFactorSeries r) * q ^ n)) :=
    htannery.congr fun N ↦ (hasSum_prodFactorComplex hq N).tsum_eq
  exact tendsto_nhds_unique htannery'
    (multipliable_one_div_one_sub_pow_cpow hq ha).tendsto_prod_tprod_nat

/-- Analytic convergence identity over $\mathbb{C}$ in the explicit
$1 + \sum_{n=1}^{\infty} r(n) q^n$ form. -/
theorem one_add_tsum_qFactorSeries_eq_tprod_complex {r a : ℕ → ℂ}
    (h : qFactorSeries r = qProdSeries a) {q : ℂ} (hq : ‖q‖ < 1)
    (ha : Summable fun m ↦ ‖a (m + 1)‖ * ‖q‖ ^ (m + 1)) :
    1 + ∑' n : ℕ, r (n + 1) * q ^ (n + 1) =
      ∏' m : ℕ, 1 / (1 - q ^ (m + 1)) ^ a (m + 1) := by
  have hsum := summable_coeff_qFactorSeries_mul_pow_complex h hq ha
  have heq := tsum_coeff_qFactorSeries_mul_pow_eq_tprod_complex h hq ha
  rw [hsum.tsum_eq_zero_add] at heq
  simpa using heq

/-- Summability of $\sum_{n=0}^{\infty} [X^n]F(X)\, q^n$ for $|q| < 1$ over $\mathbb{R}$. -/
theorem summable_coeff_qFactorSeries_mul_pow_real {r a : ℕ → ℝ}
    (h : qFactorSeries r = qProdSeries a) {q : ℝ} (hq : |q| < 1)
    (ha : Summable fun m ↦ |a (m + 1)| * |q| ^ (m + 1)) :
    Summable fun n ↦ coeff n (qFactorSeries r) * q ^ n := by
  have hC : qFactorSeries (fun n ↦ (r n : ℂ)) = qProdSeries (fun n ↦ (a n : ℂ)) := by
    simpa using congrArg (map Complex.ofRealHom) h
  have hsumC := summable_coeff_qFactorSeries_mul_pow_complex hC (q := (q : ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hq)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using ha)
  rw [← Complex.summable_ofReal]
  exact hsumC.congr fun n ↦ by rcases n with _ | n <;> simp

/-- Multipliability of $\prod_{m=1}^{\infty} (1 - q^m)^{-a_m}$ for $|q| < 1$ over $\mathbb{R}$. -/
theorem multipliable_one_div_one_sub_pow_rpow {a : ℕ → ℝ} {q : ℝ} (hq : |q| < 1)
    (ha : Summable fun m ↦ |a (m + 1)| * |q| ^ (m + 1)) :
    Multipliable fun m : ℕ ↦ 1 / (1 - q ^ (m + 1)) ^ a (m + 1) := by
  let w : ℕ → ℝ := fun m ↦ Real.log (1 - q ^ (m + 1)) * (-a (m + 1))
  have hq_lt : ∀ m : ℕ, 0 < 1 - q ^ (m + 1) := fun m ↦ by
    have hlt1 : |q ^ (m + 1)| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero m)
    linarith [(abs_lt.mp hlt1).2]
  have hw_bound : ∀ᶠ m in Filter.cofinite, ‖w m‖ ≤ (3 / 2) * (|a (m + 1)| * |q| ^ (m + 1)) := by
    rw [Nat.cofinite_eq_atTop]
    have htend : Filter.Tendsto (fun m : ℕ ↦ |q| ^ (m + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg q) hq).comp
        (Filter.tendsto_add_atTop_nat 1)
    filter_upwards [htend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with m hm
    have hnorm : ‖(-(q : ℂ) ^ (m + 1))‖ ≤ 1 / 2 := by
      simpa [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs] using hm
    have hlog := Complex.norm_log_one_add_half_le_self hnorm
    have hlog_real : |Real.log (1 - q ^ (m + 1))| =
        ‖Complex.log (1 + (-(q : ℂ) ^ (m + 1)))‖ := by
      rw [show 1 + (-(q : ℂ) ^ (m + 1)) = ((1 - q ^ (m + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (hq_lt m).le, Complex.norm_real, Real.norm_eq_abs]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, hlog_real]
    calc ‖Complex.log (1 + (-(q : ℂ) ^ (m + 1)))‖ * |a (m + 1)|
        ≤ ((3 / 2) * ‖(-(q : ℂ) ^ (m + 1))‖) * |a (m + 1)| :=
          mul_le_mul_of_nonneg_right hlog (abs_nonneg _)
      _ = (3 / 2) * (|a (m + 1)| * |q| ^ (m + 1)) := by
          simp [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring
  have hw_sum : Summable w := (ha.mul_left (3 / 2)).of_norm_bounded_eventually hw_bound
  refine ⟨Real.exp (∑' m, w m), hw_sum.hasSum.rexp.congr_fun fun m ↦ ?_⟩
  dsimp only [Function.comp_apply, w]
  rw [one_div, ← Real.rpow_neg (hq_lt m).le, Real.rpow_def_of_pos (hq_lt m)]

/-- **Analytic convergence on the real open unit interval**: if $1 + \sum_{n \ge 1}
r(n) X^n = \prod_{n \ge 1} (1 - X^n)^{-a_n}$ formally, $|q| < 1$, and
$\sum_{m \ge 1} |a_m| |q|^m < \infty$, then
$\sum_{n=0}^{\infty} [X^n]F(X)\, q^n = \prod_{m=1}^{\infty} (1 - q^m)^{-a_m}$. -/
theorem tsum_coeff_qFactorSeries_mul_pow_eq_tprod_real {r a : ℕ → ℝ}
    (h : qFactorSeries r = qProdSeries a) {q : ℝ} (hq : |q| < 1)
    (ha : Summable fun m ↦ |a (m + 1)| * |q| ^ (m + 1)) :
    ∑' n : ℕ, coeff n (qFactorSeries r) * q ^ n =
      ∏' m : ℕ, 1 / (1 - q ^ (m + 1)) ^ a (m + 1) := by
  have hC : qFactorSeries (fun n ↦ (r n : ℂ)) = qProdSeries (fun n ↦ (a n : ℂ)) := by
    simpa using congrArg (map Complex.ofRealHom) h
  have heqC := tsum_coeff_qFactorSeries_mul_pow_eq_tprod_complex hC (q := (q : ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hq)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using ha)
  have hprodC :
      ((∏' m : ℕ, 1 / (1 - q ^ (m + 1)) ^ a (m + 1) : ℝ) : ℂ) =
        ∏' m : ℕ, 1 / (1 - (q : ℂ) ^ (m + 1)) ^ (a (m + 1) : ℂ) := by
    have hmap := ((multipliable_one_div_one_sub_pow_rpow hq ha).hasProd.map
      Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe] at hmap
    rw [← hmap]
    refine tprod_congr fun m ↦ ?_
    have hnonneg : 0 ≤ 1 - q ^ (m + 1) := by
      have hlt1 : |q ^ (m + 1)| < 1 := by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero m)
      linarith [(abs_lt.mp hlt1).2]
    simp only [Complex.ofReal_div, Complex.ofReal_one]
    rw [Complex.ofReal_cpow hnonneg]; push_cast; rfl
  have hsumC :
      ((∑' n : ℕ, coeff n (qFactorSeries r) * q ^ n : ℝ) : ℂ) =
        ∑' n : ℕ, coeff n (qFactorSeries fun k ↦ (r k : ℂ)) * (q : ℂ) ^ n := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by rcases n with _ | n <;> simp
  exact Complex.ofReal_inj.mp (by rw [hsumC, hprodC, heqC])

/-- Analytic convergence identity over $\mathbb{R}$ in the explicit
$1 + \sum_{n=1}^{\infty} r(n) q^n$ form. -/
theorem one_add_tsum_qFactorSeries_eq_tprod_real {r a : ℕ → ℝ}
    (h : qFactorSeries r = qProdSeries a) {q : ℝ} (hq : |q| < 1)
    (ha : Summable fun m ↦ |a (m + 1)| * |q| ^ (m + 1)) :
    1 + ∑' n : ℕ, r (n + 1) * q ^ (n + 1) =
      ∏' m : ℕ, 1 / (1 - q ^ (m + 1)) ^ a (m + 1) := by
  have hsum := summable_coeff_qFactorSeries_mul_pow_real h hq ha
  have heq := tsum_coeff_qFactorSeries_mul_pow_eq_tprod_real h hq ha
  rw [hsum.tsum_eq_zero_add] at heq
  simpa using heq

end AnalyticConvergence

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma qFactorSeries_coeff_qProdSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : ℕ → A) :
    qFactorSeries (fun n ↦ coeff n (qProdSeries a)) = qProdSeries a := by
  ext n; rcases n with _ | n <;> simp

private lemma coeff_two_qProdSeries {A : Type*} [CommRing A] [Algebra ℚ A] [BinomialRing A]
    (a : ℕ → A) :
    coeff 2 (qProdSeries a) = Ring.multichoose (a 1) 2 + a 2 := by
  rw [coeff_qProdSeries_eq_coeff_prod a (le_refl 2), Finset.prod_range_succ,
    Finset.prod_range_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [show ¬ (2 : ℕ) ∣ 1 by decide, add_comm]

/-- Non-vacuity witness with fractional real exponent $a_n = 1/2$ for $n \ge 1$: computes
$r(1) = 1/2$, $r(2) = 7/8$, $D_1 = 1/2$, $D_2 = 3/2$, and establishes analytic convergence of
$1 + \sum_{n=1}^{\infty} r(n) (1/2)^n = \prod_{m=1}^{\infty} (1 - (1/2)^m)^{-1/2}$. -/
theorem witness_half_exponent_real :
    let a : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let r : ℕ → ℝ := fun n ↦ coeff n (qProdSeries a)
    qFactorSeries r = qProdSeries a ∧
      r 1 = 1 / 2 ∧ r 2 = 7 / 8 ∧
      bressoudD r 1 = 1 / 2 ∧ bressoudD r 2 = 3 / 2 ∧
      Summable (fun n : ℕ ↦ coeff n (qFactorSeries r) * (1 / 2 : ℝ) ^ n) ∧
      Multipliable (fun m : ℕ ↦ 1 / (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ)) ∧
      1 + ∑' n : ℕ, r (n + 1) * (1 / 2 : ℝ) ^ (n + 1) =
        ∏' m : ℕ, 1 / (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ) := by
  dsimp only
  have hEq := qFactorSeries_coeff_qProdSeries (fun _ ↦ (1 / 2 : ℝ))
  have hmult2 : Ring.multichoose (1 / 2 : ℝ) 2 = 3 / 8 := by
    have hfac := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) 2
    rw [smeval_ascPochhammer_eq_prod, Finset.prod_range_succ, Finset.prod_range_one] at hfac
    norm_num [nsmul_eq_mul] at hfac
    linarith
  have hr1 : coeff 1 (qProdSeries fun _ ↦ (1 / 2 : ℝ)) = 1 / 2 := by
    rw [coeff_qProdSeries_eq_coeff_prod _ (le_refl 1), Finset.prod_range_one,
      coeff_invOneSubXPowSeries_one, Ring.multichoose_one_right]
  have hr2 : coeff 2 (qProdSeries fun _ ↦ (1 / 2 : ℝ)) = 7 / 8 := by
    rw [coeff_two_qProdSeries, hmult2]; norm_num
  have hD1 : bressoudD (fun n ↦ coeff n (qProdSeries fun _ ↦ (1 / 2 : ℝ))) 1 = 1 / 2 := by
    rw [bressoudD_one, hr1]
  have hD2 : bressoudD (fun n ↦ coeff n (qProdSeries fun _ ↦ (1 / 2 : ℝ))) 2 = 3 / 2 := by
    rw [bressoudD_eq _ (by norm_num), show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
      bressoudD_one, hr1, hr2]
    norm_num
  have hq : |(1 / 2 : ℝ)| < 1 := by norm_num
  have ha : Summable fun m ↦ |(1 / 2 : ℝ)| * |(1 / 2 : ℝ)| ^ (m + 1) := by
    have hgeom := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hfun : (fun m : ℕ ↦ |(1 / 2 : ℝ)| * |(1 / 2 : ℝ)| ^ (m + 1)) =
        fun m ↦ (1 / 2 : ℝ) ^ m * (1 / 4 : ℝ) := by
      ext m; rw [abs_of_pos (by norm_num), pow_succ]; ring
    rw [hfun]
    exact hgeom.mul_right _
  refine ⟨hEq, hr1, hr2, hD1, hD2, ?_, ?_, ?_⟩
  · exact summable_coeff_qFactorSeries_mul_pow_real
      (r := fun n ↦ coeff n (qProdSeries fun _ ↦ (1 / 2 : ℝ)))
      (a := fun _ ↦ (1 / 2 : ℝ)) hEq (q := (1 / 2 : ℝ)) hq ha
  · exact multipliable_one_div_one_sub_pow_rpow (a := fun _ ↦ (1 / 2 : ℝ)) (q := (1 / 2 : ℝ)) hq ha
  · exact one_add_tsum_qFactorSeries_eq_tprod_real
      (r := fun n ↦ coeff n (qProdSeries fun _ ↦ (1 / 2 : ℝ)))
      (a := fun _ ↦ (1 / 2 : ℝ)) hEq (q := (1 / 2 : ℝ)) hq ha

/-- Non-vacuity witness with partition exponent $a_n = 1$ for $n \ge 1$: computes
$r(1) = 1$, $r(2) = 2$, $D_1 = 1$, $D_2 = 3$, and evaluates the Euler product at $q = 1/2$. -/
theorem witness_partition_exponent_real :
    let a : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    let r : ℕ → ℝ := fun n ↦ coeff n (qProdSeries a)
    qFactorSeries r = qProdSeries a ∧
      r 1 = 1 ∧ r 2 = 2 ∧
      bressoudD r 1 = 1 ∧ bressoudD r 2 = 3 ∧
      1 + ∑' n : ℕ, r (n + 1) * (1 / 2 : ℝ) ^ (n + 1) =
        ∏' m : ℕ, 1 / (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (1 : ℝ) := by
  dsimp only
  have hEq := qFactorSeries_coeff_qProdSeries (fun _ ↦ (1 : ℝ))
  have hr1 : coeff 1 (qProdSeries fun _ ↦ (1 : ℝ)) = 1 := by
    rw [coeff_qProdSeries_eq_coeff_prod _ (le_refl 1), Finset.prod_range_one,
      coeff_invOneSubXPowSeries_one, Ring.multichoose_one]
  have hr2 : coeff 2 (qProdSeries fun _ ↦ (1 : ℝ)) = 2 := by
    rw [coeff_two_qProdSeries]; norm_num
  have hD1 : bressoudD (fun n ↦ coeff n (qProdSeries fun _ ↦ (1 : ℝ))) 1 = 1 := by
    rw [bressoudD_one, hr1]
  have hD2 : bressoudD (fun n ↦ coeff n (qProdSeries fun _ ↦ (1 : ℝ))) 2 = 3 := by
    rw [bressoudD_eq _ (by norm_num), show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
      bressoudD_one, hr1, hr2]
    norm_num
  have hq : |(1 / 2 : ℝ)| < 1 := by norm_num
  have ha : Summable fun m ↦ |(1 : ℝ)| * |(1 / 2 : ℝ)| ^ (m + 1) := by
    have hgeom := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa [abs_of_pos, pow_succ] using hgeom.mul_right (1 / 2 : ℝ)
  exact ⟨hEq, hr1, hr2, hD1, hD2, one_add_tsum_qFactorSeries_eq_tprod_real
    (r := fun n ↦ coeff n (qProdSeries fun _ ↦ (1 : ℝ)))
    (a := fun _ ↦ (1 : ℝ)) hEq (q := (1 / 2 : ℝ)) hq ha⟩

/-- Separation witness: `qFactorSeries` and `bressoudD` are independent of `r 0`, and
`qProdSeries (fun _ ↦ (1 / 2 : ℝ)) ≠ 1`. -/
theorem witness_zero_index_independence_and_separation :
    (∃ r₁ r₂ : ℕ → ℝ, r₁ 0 ≠ r₂ 0 ∧ (∀ n, 1 ≤ n → r₁ n = r₂ n) ∧
      qFactorSeries r₁ = qFactorSeries r₂ ∧ ∀ m, bressoudD r₁ m = bressoudD r₂ m) ∧
      qProdSeries (fun _ : ℕ ↦ (1 / 2 : ℝ)) ≠ 1 := by
  refine ⟨⟨fun n ↦ if n = 0 then 0 else 1, fun n ↦ if n = 0 then 42 else 1,
    by norm_num, fun n hn ↦ by simp [Nat.pos_iff_ne_zero.mp hn],
    qFactorSeries_congr fun n hn ↦ by simp [Nat.pos_iff_ne_zero.mp hn],
    fun m ↦ bressoudD_congr fun k hk _ ↦ by simp [Nat.pos_iff_ne_zero.mp hk]⟩, ?_⟩
  intro h1
  have hc := congrArg (coeff 1) h1
  rw [coeff_qProdSeries_eq_coeff_prod _ (le_refl 1), Finset.prod_range_one,
    coeff_invOneSubXPowSeries_one, Ring.multichoose_one_right, coeff_one] at hc
  norm_num at hc

end Witnesses

end Papers.arxiv_2501_18744
